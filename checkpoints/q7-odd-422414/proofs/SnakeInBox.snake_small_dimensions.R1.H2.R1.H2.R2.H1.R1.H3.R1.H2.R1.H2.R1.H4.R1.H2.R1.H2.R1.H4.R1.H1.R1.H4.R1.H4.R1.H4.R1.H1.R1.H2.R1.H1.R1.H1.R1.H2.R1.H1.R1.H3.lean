import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14362001443) (lf 155655) (lf 155655)) (lf 127005338443943) (lf 132506252353681) (lf 136905641074869)) (node (node (lf 1140973575) (lf 128657222615126) (lf 1140973575) (lf 1140973575)) (lf 3288719377) (lf 66526426882073) (lf 3506479)) (node (lf 47832447000599) (lf 8120639529) (lf 123709823778976) (lf 3260771)) (node (lf 18144022454295) (lf 14027399367) (lf 1630362445917470762) (lf 9664503824))) (node (node (node (lf 2617434119) (lf 16644333688) (lf 2617434119) (lf 2617434119)) (lf 7046897705) (lf 133605092925651) (lf 136905574121656)) (node (node (lf 783705509597364358) (lf 133055940280416) (lf 783705509597364358) (lf 783705509597364358)) (lf 1080961229026295952) (lf 12765570287405265141786) (lf 3440961)) (node (lf 118208171532423) (lf 1532087) (lf 860261) (lf 3244397)) (node (lf 53328528793617) (lf 120410282221707) (lf 132507057873101) (lf 123155503644696))) (node (node (node (lf 92919001391241) (lf 117659958689846) (lf 92919001391241) (lf 92919001391241)) (lf 102816082665643) (lf 7852433491) (lf 3350935)) (node (node (lf 1204243) (lf 136355146301546) (lf 1204243) (lf 1204243)) (lf 16443154611) (lf 123709890978005) (lf 3244363)) (node (lf 828750302635262088) (lf 11953940565911115726914) (lf 1044962122311188646) (lf 3342709)) (node (lf 1008894837821505688) (lf 14832771277) (lf 132506789224625) (lf 14631010394))) (node (node (node (lf 10403045515) (lf 15436562534) (lf 10403045515) (lf 10403045515)) (lf 1433647) (lf 12617996333166656897046) (lf 3522847)) (node (lf 99516071190675) (lf 101717107957911) (lf 6376087639) (lf 3539287)) (node (lf 120409073901723) (lf 127008023060679) (lf 132506789404873) (lf 3408255)) (node (lf 1876137) (lf 6510223437) (lf 134706483716275) (lf 119857371365406)))) (node (node (node (node (lf 1335431) (lf 15033172003) (lf 1335431) (lf 1335431)) (lf 127005338427527) (lf 1728595) (lf 2039929)) (node (node (lf 25840603750411) (lf 123159932829786) (lf 25840603750411) (lf 25840603750411)) (lf 7583703081) (lf 66526963769417) (lf 3162419)) (node (lf 30238650327047) (lf 136901614297241) (lf 123709823778976) (lf 3424615)) (node (lf 10551960966121102983190) (lf 14027399305) (lf 130307900334251) (lf 131951059927056))) (node (node (node (lf 13355786375) (lf 117659421818926) (lf 13355786375) (lf 13355786375)) (lf 15637749927) (lf 133605361377491) (lf 958573)) (node (node (lf 26940249612303) (lf 15704342629) (lf 26940249612303) (lf 26940249612303)) (lf 1378164161560985618) (lf 120960977617050) (lf 3547567)) (node (lf 7896026205551422750854) (lf 1499295) (lf 1908965) (lf 3408241)) (node (lf 6509830161) (lf 119860459298954) (lf 1080994218402152652) (lf 128653061865496))) (node (node (node (lf 900812294652502150) (lf 15369420854) (lf 900812294652502150) (lf 900812294652502150)) (lf 129204227498123) (lf 16443416787) (lf 3547567)) (node (lf 3422773267) (lf 1098979476296319124) (lf 121510733389981) (lf 3440975)) (node (lf 1270031589404983306) (lf 1745101) (lf 1908841) (lf 3449251)) (node (lf 417827) (lf 14832738445) (lf 132506722107568) (lf 15436316774))) (node (node (node (lf 13624369291) (lf 16644522104) (lf 13624369291) (lf 13624369291)) (lf 25841409253391) (lf 14430126278) (lf 3260709)) (node (lf 117110136316053) (lf 12282388647) (lf 6376054815) (lf 3473755)) (node (lf 8043618172539877081226) (lf 126458200129735) (lf 136905372803273) (lf 3539327)) (node (lf 1026919682631073954) (lf 7584096337) (lf 134156727894194) (lf 126454441230366)))) (node (node (node (node (lf 89070240874630) (lf 15435874339) (lf 89070240874630) (lf 89070240874630)) (lf 8486285992611741450374) (lf 63228026216531) (lf 1693419988130267224)) (node (node (lf 2080497671) (lf 128657491050586) (lf 2080497671) (lf 2080497671)) (lf 97318524493969) (lf 1794139) (lf 3359031)) (node (lf 87421443301523) (lf 1116994424628740264) (lf 106994141352965631956762658) (lf 3178857)) (node (lf 88521357615255) (lf 6107537483) (lf 129758144315562) (lf 86871619387416))) (node (node (node (lf 11208417415) (lf 15369355310) (lf 11208417415) (lf 11208417415)) (lf 12416524425) (lf 1089990970954121427) (lf 3129438)) (node (node (lf 97316511015049) (lf 16241279077) (lf 97316511015049) (lf 97316511015049)) (lf 133602810945683) (lf 1810525) (lf 3260741)) (node (lf 101715094462613) (lf 466977) (lf 56631493189671) (lf 3539313)) (node (lf 88521357598865) (lf 6241755211) (lf 62129722695761) (lf 10604478494))) (node (node (node (lf 2885804043) (lf 133053121708086) (lf 2885804043) (lf 2885804043)) (lf 6862972516324592599178) (lf 16443416725) (lf 3457297)) (node (lf 10403111059) (lf 31339772698647) (lf 1008927827197329564) (lf 3162451)) (node (lf 120407194837147) (lf 1630279) (lf 66527500755017) (lf 3219847)) (node (lf 1466531) (lf 5436432399) (lf 64329148555315) (lf 16644276344))) (node (node (node (lf 95118293082253) (lf 1876035) (lf 95118293082253) (lf 95118293082253)) (lf 1360112928808026126) (lf 14430027926) (lf 3260711)) (node (lf 1237015) (lf 828762948696850582) (lf 53332555800609) (lf 3375457)) (node (lf 121506572181645) (lf 5973286983) (lf 8855486620552901755048) (lf 9663963152)) (node (lf 56628540153895) (lf 62128917192777) (lf 8121131123) (lf 136350046027806)))) (node (node (node (node (lf 4764803079) (lf 16107462768) (lf 4764803079) (lf 4764803079)) (lf 2751782921) (lf 102157552558725185994768402) (lf 136905641238713)) (node (node (lf 96216999387275) (lf 15369764960) (lf 96216999387275) (lf 96216999387275)) (lf 132503030800529) (lf 50033349713947) (lf 3506487)) (node (lf 118207768879239) (lf 12550824091) (lf 1089997568963535010) (lf 3359083)) (node (lf 18144022437905) (lf 7181262859) (lf 7584194667) (lf 12483493912))) (node (node (node (lf 9740205152083657170950) (lf 133052584837166) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1400875) (lf 1089990970954113170) (lf 3260675)) (node (node (lf 7674638247921714299016) (lf 128658296356966) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 6863008549520194945170) (lf 6241869909) (lf 3342663)) (node (lf 720660063086346376) (lf 581699) (lf 1612345298024710182) (lf 3506547)) (node (lf 123705863938201) (lf 14027432139) (lf 1657386792527921200) (lf 12215091254))) (node (node (node (lf 5033517067) (lf 14631256154) (lf 5033517067) (lf 5033517067)) (lf 11879686285) (lf 48934106587159) (lf 3408159)) (node (lf 14161240211) (lf 1396146674501730326) (lf 6510338139) (lf 3359063)) (node (lf 120407060603019) (lf 6912925767) (lf 108807456308923179341512744) (lf 3441021)) (node (lf 1417379) (lf 1504253957957566478) (lf 1666395641519816754) (lf 100066161770526))) (node (node (node (lf 918828892453732493) (lf 123159664394326) (lf 918828892453732493) (lf 918828892453732493)) (lf 11745452199) (lf 53332287348809) (lf 3326251)) (node (lf 17044108140551) (lf 8120639543) (lf 12986944728738600452128) (lf 3514795)) (node (lf 990879889489084556) (lf 7047159881) (lf 59930565173323) (lf 12483428368)) (node (lf 56628540137479) (lf 132505178579089) (lf 13724918087124272316500) (lf 12215148598))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14362632278) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875314855) (lf 1080987069898653896) (lf 1117027414004498644)) (node (node (lf 25840603766799) (lf 131955757547606) (lf 25840603766799) (lf 25840603766799)) (lf 7583703087) (lf 66526963769429) (lf 3522863)) (node (lf 30238650327059) (lf 8120639513) (lf 15101296800) (lf 3309923)) (node (lf 18144022454287) (lf 15638012103) (lf 1630362445917274154) (lf 15369109520))) (node (node (node (lf 4764917767) (lf 100067235512366) (lf 4764917767) (lf 4764917767)) (lf 11879653543) (lf 118211795902611) (lf 16712007864)) (node (node (lf 783713206245908618) (lf 136354475212896) (lf 783713206245908618) (lf 783713206245908618)) (lf 1466419) (lf 121510733439179) (lf 3473729)) (node (lf 118209782210711) (lf 1532079) (lf 893029) (lf 3309933)) (node (lf 6509830175) (lf 129206375243915) (lf 132507057873069) (lf 10201374744))) (node (node (node (lf 110511187435657) (lf 119858981978166) (lf 110511187435657) (lf 110511187435657)) (lf 129204361732267) (lf 6241853525) (lf 3449251)) (node (node (lf 1812127763) (lf 133057014022256) (lf 1812127763) (lf 1812127763)) (lf 12416622741) (lf 123709890977997) (lf 3342667)) (node (lf 1269787) (lf 1679561) (lf 1044962122311188646) (lf 3252619)) (node (lf 1335331) (lf 15906513101) (lf 132506990739664) (lf 15033663584))) (node (node (node (lf 11476787339) (lf 15704997994) (lf 11476787339) (lf 11476787339)) (lf 26941189349415) (lf 12617996333166656798742) (lf 3178789)) (node (lf 117108257235091) (lf 12416639143) (lf 778331) (lf 3359067)) (node (lf 120409073868947) (lf 118210990497927) (lf 132506789404841) (lf 3441023)) (node (lf 1482925) (lf 7583965261) (lf 134706483585203) (lf 123155906297886)))) (node (node (node (node (lf 1204363) (lf 15033720928) (lf 1204363) (lf 1204363)) (lf 127005875298439) (lf 50033618231379) (lf 66528306077785)) (node (node (lf 2080497675) (lf 14630559834) (lf 2080497675) (lf 2080497675)) (lf 7583703057) (lf 53332287234073) (lf 3277107)) (node (lf 47830836371463) (lf 136901614280857) (lf 1859683) (lf 3457383)) (node (lf 10551960966121102983182) (lf 15638012041) (lf 130307900137643) (lf 133050571571216))) (node (node (node (lf 10134610055) (lf 119858445107246) (lf 10134610055) (lf 10134610055)) (lf 12416589993) (lf 120410953375891) (lf 958557)) (node (node (lf 82209907429036952849072140) (lf 15705350250) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 133602945179827) (lf 120960977551514) (lf 3178821)) (node (lf 1253401) (lf 1433759) (lf 1941733) (lf 3457393)) (node (lf 88521357631641) (lf 128656552321162) (lf 1067481769849749676) (lf 131951596797976))) (node (node (node (lf 1138699) (lf 126456051843126) (lf 1138699) (lf 1138699)) (lf 129205167055019) (lf 14295916693) (lf 3383707)) (node (lf 5570256915) (lf 1499191) (lf 123709890928797) (lf 3457359)) (node (lf 1270064574753816586) (lf 1876173) (lf 66528037642343) (lf 3506553)) (node (lf 811043) (lf 15906480269) (lf 1085497268139327664) (lf 15704752234))) (node (node (node (lf 13624500363) (lf 14362001475) (lf 13624500363) (lf 13624500363)) (lf 1360113478899417126) (lf 118211594469526) (lf 3309861)) (node (lf 954848893111279762) (lf 12282388631) (lf 778271) (lf 3490139)) (node (lf 121506840682651) (lf 117661167575174) (lf 136905372803241) (lf 83572547584016)) (node (lf 1368103) (lf 6510223377) (lf 134156727763122) (lf 128653464518686)))) (node (node (node (node (lf 1105927) (lf 15436374118) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 50033618214931) (lf 1693419988130267192)) (node (node (lf 3154239495) (lf 131956025983066) (lf 3154239495) (lf 3154239495)) (lf 132503030849705) (lf 51133398278219) (lf 3408183)) (node (lf 118207768879251) (lf 1116994424628740248) (lf 106994141370980030466244642) (lf 3211625)) (node (lf 10805829787) (lf 7181279307) (lf 1062978719843958954) (lf 10200834072))) (node (node (node (lf 13355901063) (lf 126455514972206) (lf 13355901063) (lf 13355901063)) (lf 15637881001) (lf 981902380739747986) (lf 3162371)) (node (node (lf 114909770817677) (lf 16242221170) (lf 114909770817677) (lf 114909770817677)) (lf 133603213631667) (lf 53332555817045) (lf 3293509)) (node (lf 101715631349911) (lf 401441) (lf 1612345848116297798) (lf 3359091)) (node (lf 123705863954585) (lf 6241787981) (lf 62129722695729) (lf 1277987))) (node (node (node (lf 5033287691) (lf 136351656640566) (lf 5033287691) (lf 5033287691)) (lf 8633859947400709554314) (lf 1098999269653364884) (lf 3244315)) (node (lf 12013723795) (lf 30239992635415) (lf 1008927827197264028) (lf 3277139)) (node (lf 102814874558611) (lf 5839069255) (lf 66527500754985) (lf 3375485)) (node (lf 1859747) (lf 5436399631) (lf 64329148424243) (lf 10603487262))) (node (node (node (lf 112710479126669) (lf 15704342595) (lf 112710479126669) (lf 112710479126669)) (lf 97318524510375) (lf 118211594469526) (lf 3309863)) (node (lf 17044108140563) (lf 1515577) (lf 53332287299617) (lf 3408225)) (node (lf 720662262378037388) (lf 7047028807) (lf 9150634525732254580904) (lf 10939924496)) (node (lf 30239724199943) (lf 62128917192721) (lf 66528306159701) (lf 11677319203)))) (node (node (node (node (lf 1543626759) (lf 16241279011) (lf 1543626759) (lf 1543626759)) (lf 7046766631) (lf 102158438002440724053245970) (lf 16712106216)) (node (node (lf 87420906365063) (lf 126458870415456) (lf 87420906365063) (lf 87420906365063)) (lf 797232803100295312) (lf 12765570287955625001034) (lf 3522871)) (node (lf 118209782161559) (lf 12550758555) (lf 1089999767986790562) (lf 3391851)) (node (lf 2214846489) (lf 58829979607051) (lf 7315742797) (lf 10201096216))) (node (node (node (lf 84122371432583) (lf 136351119769646) (lf 84122371432583) (lf 84122371432583)) (lf 58827026554891) (lf 1744981) (lf 3285391)) (node (node (lf 7674638256168252850316) (lf 131956831289446) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8929043885775664726162) (lf 6241869901) (lf 3424585)) (node (lf 828750302635278484) (lf 614467) (lf 128108608643271) (lf 3539315)) (node (lf 123705863938193) (lf 14832738507) (lf 1657386792527724592) (lf 1523868))) (node (node (node (lf 9597722763) (lf 15033909344) (lf 9597722763) (lf 9597722763)) (lf 15906250925) (lf 48934106488855) (lf 3440927)) (node (lf 14161436819) (lf 1396146124410372118) (lf 6510338135) (lf 3424599)) (node (lf 120409073885339) (lf 5839052807) (lf 108807751456828358694338600) (lf 3539325)) (node (lf 1482915) (lf 1504253957957533710) (lf 1666395641519685682) (lf 12483543070))) (node (node (node (lf 1171471) (lf 14362124374) (lf 1171471) (lf 1171471)) (lf 792729753094504590) (lf 66526963769431) (lf 3359023)) (node (lf 30238650343447) (lf 66524279136297) (lf 12986944728738332016672) (lf 3539297)) (node (lf 990878240020267148) (lf 5973286921) (lf 59930564976683) (lf 117657408552976)) (node (lf 88858040197222780681601030) (lf 132506252353737) (lf 136905641320661) (lf 1523747))))) (node (node (node (node (node (lf 1138823) (lf 14630469667) (lf 1138823) (lf 1138823)) (lf 127004935774343) (lf 1008921229187940496) (lf 1103514964915290292)) (node (node (lf 2080514063) (lf 133055269191766) (lf 2080514063) (lf 2080514063)) (lf 62125695688721) (lf 53332287332377) (lf 3211569)) (node (lf 47830836371475) (lf 136901614297269) (lf 123709823778976) (lf 3342691)) (node (lf 18144022421519) (lf 13490512009) (lf 1630361895557480490) (lf 126453501706256))) (node (node (node (lf 10134560903) (lf 12483674158) (lf 10134560903) (lf 10134560903)) (lf 12416524455) (lf 133605361361107) (lf 136905574121656)) (node (node (lf 783713206245908614) (lf 15435874405) (lf 783713206245908614) (lf 783713206245908614)) (lf 63225610002451) (lf 120960977617098) (lf 3506497)) (node (lf 118209782145159) (lf 1532063) (lf 958565) (lf 3285391)) (node (lf 2214797329) (lf 129207314768011) (lf 130307900154029) (lf 15369175064))) (node (node (node (lf 110512261177481) (lf 123157516910646) (lf 110512261177481) (lf 110512261177481)) (lf 102815948431499) (lf 7852466261) (lf 3482023)) (node (node (lf 3422740499) (lf 136355548954736) (lf 3422740499) (lf 3422740499)) (lf 16443187381) (lf 123709890977949) (lf 3359055)) (node (lf 50029859659795) (lf 1745097) (lf 127558852591782) (lf 3375481)) (node (lf 319523) (lf 14027432077) (lf 132506990739632) (lf 1278053))) (node (node (node (lf 13624270987) (lf 16107651184) (lf 13624270987) (lf 13624270987)) (lf 26941189349391) (lf 12617996332616565440534) (lf 3195173)) (node (lf 99516339658901) (lf 12416639127) (lf 6376087583) (lf 3391835)) (node (lf 120409073868939) (lf 127007083520135) (lf 136904835915977) (lf 3473791)) (node (lf 1876141) (lf 6510223433) (lf 133605898215603) (lf 10604027934)))) (node (node (node (node (lf 1335435) (lf 1876003) (lf 1335435) (lf 1335435)) (lf 6715398561535624495238) (lf 63227757764691) (lf 66528305946681)) (node (node (lf 3154239499) (lf 15369715802) (lf 3154239499) (lf 3154239499)) (lf 11216124826914795094032) (lf 66526963769369) (lf 3309875)) (node (lf 47832447049751) (lf 136901614182553) (lf 63229100089443) (lf 3506535)) (node (lf 10551960966121102950414) (lf 1044949476249747592) (lf 129758144512202) (lf 136349106503696))) (node (node (node (lf 11208351879) (lf 123156980039726) (lf 11208351879) (lf 11208351879)) (lf 11879653513) (lf 133605092909203) (lf 893021)) (node (node (lf 82209907429036952849072136) (lf 16107044965) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 102816485367955) (lf 990912328639266970) (lf 3195205)) (node (lf 31338296188951) (lf 102266796621982) (lf 2007269) (lf 3482023)) (node (lf 88521357631633) (lf 1679437) (lf 1080994217999302828) (lf 133051108442136))) (node (node (node (lf 1812045835) (lf 128655075131446) (lf 1812045835) (lf 1812045835)) (lf 129204361715851) (lf 16443482325) (lf 3326217)) (node (lf 5570453523) (lf 31339772796967) (lf 123709890863261) (lf 3490127)) (node (lf 87421711769747) (lf 1876181) (lf 62129454243913) (lf 3539321)) (node (lf 1368227) (lf 8707854109071898132620) (lf 1990771) (lf 16107405424))) (node (node (node (lf 7453250302387237781643) (lf 14630469699) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1360113478899417102) (lf 14430126230) (lf 3326245)) (node (lf 954862087250813074) (lf 100617327796375) (lf 1843297) (lf 3539291)) (node (lf 86322065875085) (lf 126457260597382) (lf 132506789159081) (lf 10470162448)) (node (lf 30239724216359) (lf 7583965201) (lf 133605831098546) (lf 131951999451166)))) (node (node (node (node (lf 1006706695) (lf 15704342563) (lf 1006706695) (lf 1006706695)) (lf 3288670247) (lf 63227757748243) (lf 1693419988130136120)) (node (node (lf 3154370575) (lf 136354072559706) (lf 3154370575) (lf 3154370575)) (lf 132503030849681) (lf 51133398278171) (lf 3424567)) (node (lf 87421443301511) (lf 1116994424628641944) (lf 133606435250403) (lf 3309929)) (node (lf 720663361889681550) (lf 7181393995) (lf 129207784521898) (lf 95667712540696))) (node (node (node (lf 13356032135) (lf 128654538260526) (lf 13356032135) (lf 13356032135)) (lf 15637749897) (lf 1089988771796639890) (lf 3187075)) (node (node (lf 6493974569610265067656) (lf 16643981413) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 133602945163411) (lf 53332555817037) (lf 3342661)) (node (lf 101715094462601) (lf 3825606689) (lf 1612345848116297766) (lf 3391859)) (node (lf 123705863954577) (lf 7315529805) (lf 62129454063665) (lf 1335452))) (node (node (node (lf 2885902347) (lf 1523779) (lf 2885902347) (lf 2885902347)) (lf 11879686315) (lf 1761367) (lf 3326235)) (node (lf 14161207443) (lf 1396146674501828646) (lf 995415378645057692) (lf 3293523)) (node (lf 120407060603027) (lf 6912811079) (lf 66528037642313) (lf 3391869)) (node (lf 160535408869410) (lf 5033746447) (lf 63228563054643) (lf 10940039198))) (node (node (node (lf 112711552966797) (lf 16241279043) (lf 112711552966797) (lf 112711552966797)) (lf 11879702699) (lf 53332287348821) (lf 3162411)) (node (lf 30238247673875) (lf 3825655849) (lf 12986944728738600517712) (lf 3440993)) (node (lf 8117288054694580748428) (lf 5973352521) (lf 9150666052578913616040) (lf 95667175669776)) (node (lf 56628540203047) (lf 132506252353741) (lf 7852679253) (lf 11678277678)))) (node (node (node (node (lf 2617368583) (lf 16241680498) (lf 2617368583) (lf 2617368583)) (lf 3825606697) (lf 102158438020455122562727954) (lf 136905574121656)) (node (node (lf 96216999387271) (lf 128657893703776) (lf 96216999387271) (lf 96216999387271)) (lf 1080961229026328744) (lf 12765570287955625000986) (lf 3350935)) (node (lf 118208171532435) (lf 102816351084699) (lf 1876069) (lf 3457387)) (node (lf 53328528793625) (lf 99740291233316286277107722) (lf 7584194637) (lf 117657945423896))) (node (node (node (lf 92919001325703) (lf 12483739702) (lf 92919001325703) (lf 92919001325703)) (lf 1342097980609806346) (lf 5973385299) (lf 3293443)) (node (node (lf 7674638256168252850312) (lf 136354877866086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8929061901273685835922) (lf 6510321749) (lf 3162443)) (node (lf 828746454143238280) (lf 680003) (lf 127558852821190) (lf 3277173)) (node (lf 123705863905425) (lf 15906480331) (lf 1657386792259289136) (lf 1278019))) (node (node (node (lf 11476770955) (lf 1523813) (lf 11476770955) (lf 11476770955)) (lf 15906218125) (lf 47834326425623) (lf 3473695)) (node (lf 7748434236364146507923) (lf 12416639155) (lf 794719) (lf 3473751)) (node (lf 120407194820755) (lf 6912794631) (lf 108807751488355205353373736) (lf 3359103)) (node (lf 1417385) (lf 1504253957554880526) (lf 1666395090623021106) (lf 10603749406))) (node (node (node (lf 17043571204107) (lf 15369683030) (lf 17043571204107) (lf 17043571204107)) (lf 1450033) (lf 53332287348761) (lf 3440943)) (node (lf 47830836387863) (lf 66524279136281) (lf 123709890896033) (lf 3162467)) (node (lf 990879889489035404) (lf 7047028745) (lf 58830516477995) (lf 119856431841296)) (node (lf 88859811084653856798556166) (lf 123709085524113) (lf 136905641320629) (lf 1523875))))) (node (node (node (node (node (lf 1204359) (lf 14631067738) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 1080978823225868432) (lf 1117027413064843444)) (node (node (lf 3154255887) (lf 136353804124246) (lf 3154255887) (lf 3154255887)) (lf 3288670225) (lf 66526426865689) (lf 3244337)) (node (lf 47832446984211) (lf 136901614297257) (lf 15101198496) (lf 3359079)) (node (lf 17044242358287) (lf 15638077641) (lf 130307900334283) (lf 128652524994576))) (node (node (node (lf 11208302727) (lf 11677491246) (lf 11208302727) (lf 11208302727)) (lf 11342766217) (lf 120410819158163) (lf 7852630109)) (node (node (lf 1187857) (lf 15436914790) (lf 1187857) (lf 1187857)) (lf 1378131176212152338) (lf 990912328639266970) (lf 3522881)) (node (lf 6715326495144419672198) (lf 1499311) (lf 1876195) (lf 3375473)) (node (lf 6509830169) (lf 128657491853515) (lf 132507057627309) (lf 126454038577176))) (node (node (node (lf 110512261243017) (lf 12214640694) (lf 110512261243017) (lf 110512261243017)) (lf 129205167038635) (lf 14832804051) (lf 3514795)) (node (lf 5570224147) (lf 16443154581) (lf 121510733455517) (lf 3408207)) (node (lf 50029859659787) (lf 1876169) (lf 127008761233574) (lf 3424633)) (node (lf 352291) (lf 15906611405) (lf 132506990543024) (lf 1876124))) (node (node (node (lf 11476885643) (lf 16241868914) (lf 11476885643) (lf 11476885643)) (lf 26941189316623) (lf 118211661586583) (lf 3227941)) (node (lf 117108525703317) (lf 101717107859607) (lf 778327) (lf 3440987)) (node (lf 6862900449933387776138) (lf 127008023044231) (lf 136904835915945) (lf 3506559)) (node (lf 1876149) (lf 7583965257) (lf 134156727894226) (lf 15369224222)))) (node (node (node (node (lf 1335443) (lf 1335397) (lf 1335443) (lf 1335443)) (lf 8486322024707362447522) (lf 63228026200147) (lf 66527500640313)) (node (node (lf 25840603750407) (lf 126458467762266) (lf 25840603750407) (lf 25840603750407)) (lf 132503030849709) (lf 66526426767385) (lf 3326259)) (node (lf 47832446984199) (lf 833265998702641304) (lf 106993846205060452603936802) (lf 3539303)) (node (lf 10551960965571011592206) (lf 1663051) (lf 129758144512170) (lf 10470227992))) (node (node (node (lf 13355835527) (lf 11677769774) (lf 13355835527) (lf 13355835527)) (lf 15637815465) (lf 133605361344659) (lf 208914994790492)) (node (node (lf 79724190736521) (lf 16108003440) (lf 79724190736521) (lf 79724190736521)) (lf 133603213615283) (lf 120410617757850) (lf 3227973)) (node (lf 84122774184073) (lf 466993) (lf 1892455) (lf 3506545)) (node (lf 123705863954589) (lf 5436448843) (lf 1974385) (lf 136349643374616))) (node (node (node (lf 1812062219) (lf 131953610063926) (lf 1812062219) (lf 1812062219)) (lf 129205167022219) (lf 14832803989) (lf 3375377)) (node (lf 14161191059) (lf 31339772796951) (lf 1008927827197329612) (lf 3539279)) (node (lf 87421711769739) (lf 125358554317000) (lf 62129454243881) (lf 3187075)) (node (lf 1400995) (lf 5436432455) (lf 64329148555347) (lf 16241623154))) (node (node (node (lf 86321394720907) (lf 15033172035) (lf 86321394720907) (lf 86321394720907)) (lf 1360113478899384334) (lf 118211594469526) (lf 3162407)) (node (lf 954862087519248530) (lf 12282290327) (lf 53332555800657) (lf 3318163)) (node (lf 121506840682637) (lf 1646665) (lf 136904835670185) (lf 86871082516496)) (node (lf 56628003282983) (lf 62128917192781) (lf 2007157) (lf 133051511095326)))) (node (node (node (node (lf 1543577607) (lf 16107044899) (lf 1543577607) (lf 1543577607)) (lf 3825541159) (lf 63228026183699) (lf 1693419987324829752)) (node (node (lf 87420906365067) (lf 15033213024) (lf 87420906365067) (lf 87420906365067)) (lf 132503030833297) (lf 51133398212635) (lf 3473719)) (node (lf 118208171548823) (lf 12550824107) (lf 1053968771944571042) (lf 3342697)) (node (lf 1318945) (lf 6107521035) (lf 1941613) (lf 100065759117336))) (node (node (node (lf 7305658333200028598407) (lf 131953073193006) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560118009301034123400) (lf 1089990970819895442) (lf 3227907)) (node (node (lf 7674566190327676371080) (lf 16644874360) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 133603213598867) (lf 6510321755) (lf 3211591)) (node (lf 6789122479188201341064) (lf 175925618933792) (lf 1612345848116068390) (lf 3424627)) (node (lf 88521223381137) (lf 7315628109) (lf 1657386792527921232) (lf 11678220334))) (node (node (node (lf 5033385995) (lf 14362820694) (lf 5033385995) (lf 5033385995)) (lf 15906218155) (lf 48934106587207) (lf 3359007)) (node (lf 12013756563) (lf 1396146674501828630) (lf 1008927826794610844) (lf 3342675)) (node (lf 102814874558603) (lf 56630687899719) (lf 66528037642281) (lf 3416479)) (node (lf 1384611) (lf 1504253957957566534) (lf 1666395641519816786) (lf 95668115193886))) (node (node (node (lf 918828892453707914) (lf 119861129461846) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879702695) (lf 66526426882133) (lf 3309867)) (node (lf 47830433718291) (lf 3825655833) (lf 12986944728738600517664) (lf 3490145)) (node (lf 990879889489084564) (lf 7047094345) (lf 1925227) (lf 100065222246416)) (node (lf 56628003266567) (lf 123709085556881) (lf 8121131093) (lf 12214255651)))) (node (node (node (node (lf 4764852231) (lf 16643981347) (lf 4764852231) (lf 4764852231)) (lf 7046832169) (lf 120410953392339) (lf 16712106168)) (node (node (lf 711647915559436422) (lf 131956428636256) (lf 711647915559436422) (lf 711647915559436422)) (lf 1080961229026328720) (lf 12765570287955624935450) (lf 3375425)) (node (lf 118209782145171) (lf 102816283967642) (lf 827491) (lf 3506539)) (node (lf 2214846481) (lf 129207314784459) (lf 13429734148749317144652) (lf 119856968712216))) (node (node (node (lf 110511187370119) (lf 12214362166) (lf 110511187370119) (lf 110511187370119)) (lf 1342130965958639626) (lf 6241820755) (lf 3326211)) (node (node (lf 7674638256168252833928) (lf 131957099724906) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12416622771) (lf 6510321741) (lf 3195211)) (node (lf 828750302635278472) (lf 811075) (lf 127558852821158) (lf 3309941)) (node (lf 725166411895472272) (lf 13758980237) (lf 132507057856721) (lf 14362574934))) (node (node (node (lf 13624254603) (lf 1876154) (lf 13624254603) (lf 13624254603)) (lf 1062946280693907596) (lf 12617996333166656897094) (lf 3490079)) (node (lf 86321931657363) (lf 101717107957927) (lf 6510338079) (lf 3490135)) (node (lf 120407194820747) (lf 98531217821732469624815622) (lf 136905372803303) (lf 3383707)) (node (lf 1482921) (lf 1712209) (lf 134706483716307) (lf 117658348077086))) (node (node (node (lf 17043571204103) (lf 126458199326806) (lf 17043571204103) (lf 17043571204103)) (lf 3288719401) (lf 66526426882121) (lf 3457327)) (node (lf 30238247673863) (lf 3825541145) (lf 15101296848) (lf 3228003)) (node (lf 1302559) (lf 99135754527527676485877768) (lf 1630362445917470794) (lf 123154966773776)) (node (lf 88859811120682653817520134) (lf 132505178546321) (lf 134706483601589) (lf 1335363))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dd2463c42908d1 0xf5a464c28b0506 0x14d2465c3e909ba 0x16f2466c1c50396) (w 0x1d7c38348cf9192 0x195e3af865691a3 0x1d2433e48d38d3e 0x14e4135870911ab)) (q (w 0x22f4429883b03ea 0x1a9e32486a691af 0x1d2432d48d9866e 0x191c35248db8e12) (w 0x1d1a46ec65f066e 0x184c35088df8e92 0xa2c19b48e1866e 0x239628a853c91c7))) (q (q (w 0x1bd233dc75f0cf5 0x185427d87470e92 0x1d1e2a586108deb 0x634473c6570de1) (w 0x192c3ae863091d3 0x23b63af874491d7 0x1bc4477c75f0eb9 0x13ec479c63111e3)) (q (w 0x23de322870a91eb 0xa0c46b48f98a72 0x1d1246bc8c51076 0x23ee31888ef91de) (w 0x15d247ec7450c25 0x1d7c39348ff8452 0x240e32486609203 0x1632482c1f504d5)))) (q (q (q (w 0x19ec39349078bbe 0x242e14183369213 0x1da2486c7670c61 0x198633086310c92) (w 0x243e33f872d0cb9 0x1f6a488c35108bd 0x46423849138496 0x233e2a588ce922b)) (q (w 0x245e0d1819f0efd 0x4248cc60f0b79 0x1a2248dc1d1056e 0xbe416a46898e9e) (w 0x247e1628606923b 0x1c1a490c38108e1 0xe041b647079202 0x249615f82b89247))) (q (q (w 0x42493c67d04dd 0x192c3a949299006 0x24ae37c86f68c97 0x1cb4365492d8d4a) (w 0x141a498c765125f 0x1be4366493387f6 0x1a52340c681126b 0x239c27c46438c86)) (q (w 0x5540ac801091cf 0x24e63af86e2926f 0x24ee3fe893710b1 0x55c403c8070021) (w 0x24ee49d815b02a6 0x42405c80b0021 0x190435a47fd8ffa 0x18c249ec66d0682))))) (q (q (q (q (w 0x191433f493f8ec6 0x13ac27387de9283 0x1a463af86909287 0x1a624a2c2d90d3e) (w 0x197c16c86998c8e 0x25263a486da928f 0x2536231894b8cb6 0x1d144a7c75f0db1)) (q (w 0x254e321865a92a3 0x25562de86490e61 0x1a6632f869905b5 0x1d923fcc7f90021) (w 0x19fe318867f0e5a 0x1924341495784de 0x210417c88868c93 0x210423d885292b3))) (q (q (w 0x253c378495b908a 0x257e3ab875492bb 0x228a323c6470cbd 0x1a2a32fc84505f2) (w 0x18ee33482a90c76 0x19a643e880303d1 0x19b2401c6ab0681 0x12a2320c1d50c82)) (q (w 0x14b42f4466d81aa 0x19ec37849618a4e 0x2596192883c92c7 0x16424b3c42b08d9) (w 0x35c00849698496 0x25b6033801092d7 0x1b124b7c5150b1d 0x25ce37889718ebe)))) (q (q (q (w 0x19724bac7570dc9 0x25e61ed8977925e 0x25ee441855f10fd 0x63234ac8d50d29) (w 0xf6a46ac7d712f2 0x25340c646cd8d9a 0x25f627587d6929b 0x1fc24bfc54b0a6d)) (q (w 0x23740c6498189d6 0x260e3fa801091bb 0x1fbc4c2c50d0fd5 0x149c29685e6930f) (w 0x9bc487818c9313 0x263649185c89317 0x8424c7c5a70b85 0x8a42e44211839a))) (q (q (w 0xe1c2b949918446 0x1d9a4c9c5c70b8a 0x19840c647678df2 0x14a4296861c932b) (w 0x2666322872a932f 0x266e414847b1075 0xc4a38cc75f0e31 0xcda189c31503be)) (q (w 0x13ac3f143158502 0x267e48485b8933b 0x2d239bc7490e6d 0x1cca4d0c05d00c6) (w 0xf0c2d549a38ebe 0x78411985c90b8a 0x7740f18310934b 0x269e115829a8623)))))) (q (q (q (q (q (w 0xd3a4d4c225041d 0x1d5c34949ab883e 0x192c39946938e6a 0x1cce119838c8c97) (w 0x26b6090811d0021 0x9c24d7c52b0b55 0x1d3c31946958d2a 0x75400186631363)) (q (w 0x184a4dac23b1367 0x17cc30a49b78a92 0x26e62f887f08be7 0x267239ac7570e69) (w 0x18cc001499d89ba 0x257c39446338c6a 0x26ee2f885da8c6b 0x26f617b82f90f5d))) (q (q (w 0x208a107c1cd041d 0xd4423549bf85f2 0x270e0fa85389383 0x14660e985270a31) (w 0x16524e2c6450d2d 0x16524e3c06700d2 0xcda4e4c06300ca 0x152c30b49cb85f2)) (q (w 0x240648086c4939b 0x191639586450d45 0x1c724e7c1630951 0x2714385471d8e5a) (w 0x1c6e3ab871a938b 0x9b24e8c4490869 0x7ac2a049099212 0x274e2cb85c28a83)))) (q (q (q (w 0x1aac368c74f0da1 0x1af63a786bc93ab 0x275e41b82810f11 0x275a4ecc2610506) (w 0x152430d49d79192 0x27764a7872693b7 0x16ea4efc429095d 0x1d2438449e18b32)) (q (w 0x267e4cf826e93c7 0x11ca4f2c4c3069d 0x1b124f3c031006a 0xeec25448ed91da) (w 0x27ae1c384fe93d3 0x170c2e3822f0ae5 0x27be223834e93db 0x186c31182c50c09))) (q (q (w 0x279626089e493e3 0xa7e15081dd053d 0xa8629b89c505b1 0x188a4f9c5ef0c35) (w 0x15c24fac2f30a92 0x27de30d861f0466 0x1a0a484c9090b75 0x26c4355468392aa)) (q (w 0x140a4aac3410006 0x424d8c46d088e 0xfec1a741d783ae 0x186c29689f093f3) (w 0x27f61c3834e93f7 0x140a4ffc50b0bd1 0x21f2500c5070782 0x24f40ea4a0389ce))))) (q (q (q (q (w 0x28162738828927b 0x281e41484e11055 0x282641182f70f29 0xd3a28bc5270a2d) (w 0x134a022c1e1008a 0x1cba268c4d10692 0x10a423644d38df2 0x283622685e69417)) (q (w 0x12a2507c4250952 0x8cc30f4a11898a 0x20c3bb4a138c36 0x18ee31d81d4942b) (w 0x6224f4c9e9095d 0x196250bc4e901fa 0x23bc30a4a198eae 0x286e2f888ef8c62))) (q (q (w 0x1d8250ec8f309ed 0x18c424d8a1f92ea 0x288e26c84b71443 0x28961c8839712a9) (w 0xeaa513c5150bcd 0x28a625484a500d2 0x254e16b89530319 0x13fc28181bb080d)) (q (w 0x16aa515c349068a 0x17bc30845ab878e 0x28b629e85e70a92 0x1722517c5990afd) (w 0x257427d4a318abe 0x2864372495d88c6 0x28ce20589549433 0x28d6231845f020a)))) (q (q (q (w 0x18c2519c4131465 0x28e63968a378eca 0x15242e4470b8e16 0x27e61fa89f89477) (w 0x17242e1825b0b55 0x13dc19886148b57 0xd3c20f83a8947b 0x290625b849e947f)) (q (w 0x28f623d85f11479 0x1bda521c8c9066d 0xa242dc44d389a6 0x291e15985e8948b) (w 0x29262a683f10b6d 0x2912525c3e90b75 0xfa427c4a458aae 0x7a42d18574949b))) (q (q (w 0x17aa527c5ff0bf6 0x25cc1eb4a518546 0x17bc5284a5389f6 0x295607387b694a3) (w 0xafc52bc5a303d1 0x296630f8a1313ee 0x296e230894b0319 0x14fa52ec3e90b6d)) (q (w 0x29861018a5f8ac6 0x2872531c3e509f5 0x144c2994a65896e 0x6743ca4a678e06) (w 0x29ae0bd87b694d3 0x1d9e31887670dbd 0x1d843184a6d88c6 0x1d543ab876094df))))))) (q (q (q (q (q (q (w 0x12dc538c62f0c62 0x1ad41a04a738bde 0x29d609d87948d6b 0x1eda53bc4b709ed) (w 0x81452f4a7982b6 0x14fa52fc1e90b5a 0x774527853d006a 0x14542f385ff14be)) (q (w 0x1c2c2994a7b8692 0x29f641b854b0e17 0x295e5098a5713ed 0x249430f4a7f855e) (w 0x2a0e2df861a9503 0x2a1627181a714c9 0x1c244edc9db0a65 0x2a1e31887630e92))) (q (q (w 0x17aa544c83113ed 0x20c43fa85fb14b2 0x16dc383853294b3 0x2a2e2a583e90e0f) (w 0x29b236fc6f90dbd 0xc944124a6d821a 0x29b4547c7d7151b 0x29b61ac84e31046)) (q (w 0x29b4548c2b31049 0x165c2718a730bd6 0x2a56127891a9527 0x2a5e414899b1525) (w 0x20ca54cc1af0f6d 0xc844124a6d94da 0x29f653e88329537 0x29b2548ca910bd5)))) (q (q (q (w 0xdb423488291536 0x142c3854a9d9056 0x152c12b8595153f 0xd2441888370b5a) (w 0x2a8e0dc87b69543 0x141a552c44d0a06 0x29542294aa7837a 0x14cc305862f0962)) (q (w 0x1d7c3a487530e12 0x142c318875d0ec6 0x12043ca8aa50bce 0xd642718597153a) (w 0x296454b882d1076 0x20ac1b684691052 0x2c1284a559066 0xf7c1eb4a598572))) (q (q (w 0x21408688d4952f 0x6cc1ef87750fae 0x140c27f8197037a 0x18bc305853291ab) (w 0x1d7c3a487530e12 0x11a254ec75d0ec6 0x24dc3db4aa986da 0x24de52a84af0fea)) (q (w 0x295602f806914d5 0x113422883490752 0x12a2555c5870bce 0x113455583a512d6) (w 0x161c3fa85e70bda 0x1aa434d4937926e 0x18c416b87690d37 0x11a4019846c8d53))))) (q (q (q (q (w 0x1be404286cc92d7 0x100448687d70eea 0x2a8427f832907be 0x20ec549882d06b2) (w 0x1b3641985fb089a 0x2a42549c1a71439 0x25ac4148a070d9a 0x20a453689371056)) (q (w 0x1b3649b882b12d6 0x1fd4536ca7f1501 0x187a53fc5fb1062 0x17ac53f8a818612) (w 0x266c23e85fb0f2a 0x24dc4b58829000e 0x1204552879494ff 0x18c2550c5fb1076))) (q (q (w 0x1e5446a84b1153a 0xd64536883b0902 0x2a842f385eb0a16 0x165c41887f51046) (w 0x24dc4b58829000e 0x235653f882d1066 0x20b446a8aa11521 0x20a450386cd14fe)) (q (w 0xd241d4893712d6 0x59a366c937000a 0x1c0028319151a 0x1294263844d0bd6) (w 0x23563668937095e 0x17b450783191049 0x1b3636688d50b0e 0x23562db84d309e9)))) (q (q (q (w 0x16da18ec31d04a1 0x24de1f488cb1202 0x16b40f48a610571 0x29b628a8257152a) (w 0x445368a550b29 0x29ec1a4846d01a6 0x11442ff87f51062 0x14542f385ed089a)) (q (w 0xdac29e4a558d9a 0x14540ee8a4f14db 0x7a42b18a6c949f 0xd2452a8a4f0b5a) (w 0x17fc3fa883114f6 0x1b3636685150bce 0x1dd2527c96b1551 0x2a40cb827d0176))) (q (q (w 0x13e42dd80a980f6 0x20a41ac83e907b6 0x1bcc3638729149e 0x17bc31787550eae) (w 0x11a2363c8330bce 0x20ec5458a5586a2 0x29ee41988371512 0xd645458a891075)) (q (w 0x20cc41b8a7b1052 0x188a53dc50b0bc2 0x17bc5384a7f860e 0x1b1c53d85eb1517) (w 0x20dc1e583c30b2e 0xd3c25b84d90b42 0x1f5a363c8310d9a 0x20b253dc7b7035e)))))) (q (q (q (q (q (w 0xf1c1e186c709fe 0x1b1e3668831069e 0x13fa548c8fb0e8d 0xd3c54ec3c3078e) (w 0xc76033831c9543 0xef436384a51055 0x20c4366834f078e 0x2a960d987d68d8f)) (q (w 0xd41018a9514b1 0x181c2b3853d0a7e 0x17b42ca82c103d2 0x169436385150bce) (w 0x1fd4366834f077a 0x2a2c54446c79062 0x1b3626c84b70b2e 0x29661a7844913ed))) (q (q (w 0x16dc51cca390e55 0x13642cb83e91517 0x1b34419883b0a96 0x117a366c837105a) (w 0xfa41ac85b713ba 0x4b60968a7493bb 0xc2c3ca847d1509 0x20c43fa861f14ae)) (q (w 0x5dc3db4a579052 0x29dc24e81970286 0x1d7c3a486f10dce 0xd6422f86d90db6) (w 0x111c4148a571336 0x12dc210844b0892 0x20c436685a1069e 0x136441986c70812)))) (q (q (q (w 0x152c4ee46cd905a 0x117a373c83b1336 0x2a41ed49dd86b2 0x1c9c36484fb0b76) (w 0x1b6c3af87490de2 0xfa426d845f0db2 0x19c53c82508153 0x12ac3fa85df0b2a)) (q (w 0xd3c1de85a5078e 0x1b344158831084a 0x4340c446c98d8e 0x168436489f694af) (w 0x1b344158425069e 0x20dc37388310d8e 0x20a41a784db0b42 0x1b344158429084a))) (q (q (w 0x10242cb8831105a 0x2a82364c8330d8e 0x2a7452c46cd8842 0x1b9e41886c70d92) (w 0x11242238a8309fd 0x20c437385a1069e 0x1aaa373c6c90d8e 0x1aae1a086fd0e9e)) (q (w 0x13fa52cca9d0d91 0x2964418834f088e 0x1aaa53ac6c70d92 0x117c1c8851308fe) (w 0x1b141ac83d70e0e 0x1c9c396875f0dba 0x29d41ef85b70e56 0x10844158a071052))))) (q (q (q (q (w 0x29641a7843b084a 0x1fcc41388370a96 0x15dc2e68831105e 0x20ec36384090b2e) (w 0x1e52355c8330dce 0xf6c2408085154a 0x1cb436d86cb08be 0x18c43b187650e92)) (q (w 0xf7c20083590eea 0x281c41484ff0a06 0xd3c2128421088e 0x1b9c41d86ab0b42) (w 0x1b1c20488310d92 0x152c29946ab9066 0xf740c384a08d93 0x11940858105144a))) (q (q (w 0x1cb437286db0d96 0x1d8c3b287570e92 0xb7c49246e78ec2 0xe3c2ca47078c42) (w 0x14fc112862294b3 0xc5c4924a758ace 0x7a42fe85e90c3e 0x20c43fa8a9b14ea)) (q (w 0xd3c1de85a50b2a 0xd3c2d281e894ef 0x187c541c4490bfa 0x1652542c51514ea) (w 0xb742f44aa584a2 0x159c101853e9553 0x17f415585e89557 0x65c05f8774955b)))) (q (q (q (w 0x1bcc27a84f707e6 0x12dc31787550eae 0x25b425543f389b2 0x88c1f9882b085e) (w 0x14fc2ca8205044e 0xef41e383c30796 0x1124541834f0ace 0x165c41887f50bde)) (q (w 0xfce35585150d8e 0x14fc1b38a950e0d 0xfa446a85490a7a 0xd3c21983bd0b2a) (w 0x36c2cb88310fea 0x1aac28a83f30bd2 0xfa427a47078d8e 0x126c371875f0de2))) (q (q (w 0x16b412b8595071e 0x136425b87070692 0x1b1c20488310922 0x1c1e41b86ab0a2a) (w 0x16942ca831d0955 0x10941a783bd078e 0x17a4415831d8a2a 0x1aac28a83f30e0e)) (q (w 0x1fd441886c7106e 0x159c0038a6c87e7 0x1fd42248a830866 0x1b3424886ab0a2a) (w 0xc3a383c8310d8e 0x2a140f182dd1546 0x111c2d6850314ea 0x17a406d84330692)))))))) (q (q (q (q (q (q (q (w 0x1fd428a84910e0e 0xfcc41686cd0d56 0x9421f9c8310d8e 0x165425580670636) (w 0xd3c1de83c70b4a 0x1fd41f9882b084a 0x1aac28a86c71062 0x1abe357834087e7)) (q (w 0x1aac28a8a751505 0x1c1e3fa88310d8e 0x20c4355851514ed 0x1eda46ac6c701b6) (w 0xfbc27c819702fa 0x1cf439286b10682 0x1bc43a9862f0bf2 0xe3c24d86e30ebe))) (q (q (w 0x95c12e84790b2a 0x112c22385ad1052 0x23541a4843b0842 0x136425b87070bd2) (w 0x165c2e6882f104e 0x20dc35585150812 0x20c436383f30c12 0xc6412e8a6a82fb)) (q (w 0xae40f4844b088e 0x36c16e82bf0866 0x29d45428a830bd2 0x12440be882d0d9a) (w 0x20c436386ab0a2a 0x814008417d8fea 0x12ac2b380670a7e 0xef41e38a830b2a)))) (q (q (q (w 0x10bc18e834f0bd2 0x1fd40be882b084a 0x1aac28a86c71062 0xc7647984f482fb) (w 0x12dc26c83f387d2 0x13e40cb813a8dc7 0x1d5c29e86f308ce 0x18bc0ef87550aea)) (q (w 0x17bc48f8607058e 0x16dc31a862e8de7 0xaac1b3820c8c6b 0x15d40f4853d0a7e) (w 0x2a6c18b82b88e0f 0x17a438381df0fea 0x10b43ca83e90de6 0x12dc371899b091a))) (q (q (w 0xd3c1de85a50b2a 0x1b1c2cb88310fea 0x20ec41b86ab0a2a 0xdaa371c4d902fa) (w 0x14f4379c53f006a 0x1cf60ee85750e0f 0xd4439686dd08bd 0x8a42db85470e56)) (q (w 0xfa438385490aea 0x1b8c21088291336 0x1b1c20485971062 0x5f441b86ab0a2a) (w 0x23fc2a346e389b2 0xf2c054472b8a7a 0x20a44cd834f0786 0x1b8c4158429084a))))) (q (q (q (q (w 0x20dc36384090b2e 0x14540be872b06a2 0x1b32054c8310d56 0x20b2366c6c71062) (w 0x1b8e41880a91542 0x1b8c1a4873d0b59 0x1454054882d0d9a 0x2a60be86ab1062)) (q (w 0x2a920bec55f0c35 0x8342a346cd8752 0xabc366800506d6 0x1c1c2b181e90556) (w 0x108422485e90a2a 0x168c2d0834f084a 0x1b1c41887f50152 0x1f5a054c6ab0a2a))) (q (q (w 0x26b408986ab94d2 0x1642363c7f50022 0x1b8e11c86cd871e 0x119239ec1a90ee9) (w 0x7e45198a25020e 0x1bbc38185130a72 0x11d41cb83410d66 0x1b2c27a88cb08f2)) (q (w 0x1cb437886db0e12 0x1d8c3b2875f0e92 0xfa41ac84db0eba 0x1fcc41384b70c62) (w 0xd3c1d68577105e 0x208c41988371062 0x2da3aac82909b6 0x13243db48d58076)))) (q (q (q (w 0x1d54415839f094a 0x1eda3aac831069e 0x25b627f88ff899a 0x25b41e08a990a05) (w 0x18bc2f78a8892db 0x163428585330b62 0xf7c27f84b10776 0x1d743af875306b2)) (q (w 0x18c43b187490e12 0x26b605488371066 0x28cc232810d151d 0x14cc29c854d03f2) (w 0xe3c1cb858d0a16 0x1c2436589ad07ae 0x1d943a4872d0db6 0x1fcc41386310ec6))) (q (q (w 0x208c1a783ad105e 0x1d544168359140a 0x293c41488310b9a 0x26b641980a9106e) (w 0x29a61cf84c30949 0x1d5441689ad1056 0x293c418834f0b9a 0x15343778a668eab)) (q (w 0x6c0018a330c7a 0x117c23183970826 0x1b1436c88cb07b6 0x1bc437c875f0e1a) (w 0xd6426d84f50dee 0x51c24f46d987d2 0x102c0858a35144a 0x1b9422f84630826)))))) (q (q (q (q (q (w 0x1d2436d87610eae 0x6ec3ba46e58ec6 0x17f415585ea8eaf 0x1d5654d87548ec3) (w 0x14224d6c50b0a65 0x1d5e1ef83ed0eae 0xd5451ac6b30681 0x142c33585330dde)) (q (w 0x17dc10e85e703aa 0x1d1c30b85bd0bde 0x1be43a5870d0e5e 0xfa42a584f50dee) (w 0x299e27286308def 0x181a535c50b0bcd 0x29b62f385ed0582 0x1c2a47dc8fb0c2d))) (q (q (w 0x20ec2a584e106b2 0x29b42858833106e 0x293c41488310eaa 0x28144cd86f68e17) (w 0x129425884c3105a 0x293c385882b073e 0x20cc41787f3104e 0x20dc418834f075a)) (q (w 0x2a3a37bc7551076 0x209c27a83e50dca 0x12dc271882f0fe6 0x1b963ae875f0de2) (w 0x14cc29c821b0ab9 0x1c0c38a85130437 0x11d41a086b30dde 0x1d2438486e508f2)))) (q (q (q (w 0x20a41ac86310ec6 0x20bc3f98827149e 0x16bc1d685770b9a 0x1bdc27188330c12) (w 0x942359c831069e 0x163c18b83a304aa 0xd6454f85ed0b1a 0x171c2a48a4f1052)) (q (w 0x1acc41683f50b86 0x20cc05487f509c6 0x1ace37b8831069e 0x123423681130f29) (w 0x27b41ef831c8dcb 0x12dc527899b063b 0x1bdc054882d09b2 0x27b2385c8310d66))) (q (q (w 0x1acc385875587ea 0x1bdc418834f0152 0xf644b984f88d67 0x9542e3470b810a) (w 0xc6c03383c104a2 0x16443fa89e9094a 0x27541a0475d873e 0x1acc3ae882a8feb)) (q (w 0x2a4418834f0dee 0x1bde18b88248d67 0x12ba375c6f90dd5 0x281454346f982ca) (w 0x20cc527882906b2 0x1acc2fd85e70a16 0x275608682d68ebb 0x1b6625b859d0db1))))) (q (q (q (q (w 0x29cc36c831d106d 0x209c52788291336 0x1734418882f0fe6 0x20cc3ae80a90aee) (w 0x23b43a3431d896e 0x3c409646d99196 0x1b7430a846305e6 0x65c3af872d0e8a)) (q (w 0xf5c52986c50d96 0x1b6441b89ed07be 0x293c414899b06b2 0xc7441584a5071e) (w 0x1d7441d80a91062 0x113422885ef1066 0x28ac3db412d8d66 0xf6c0428a7a863b))) (q (q (w 0x18c43b2872d0d96 0xd6418e84010eea 0x140c1ef8a4f1052 0x20cc096882d09fe) (w 0x2812096c6b3089a 0x4b609686b3949e 0x1b2c1eb86f70d99 0x1d944f6872d07be)) (q (w 0x20c41ac863114fa 0x1d7405488331076 0x4b42f3850b0bd6 0x4b63598a4f1052) (w 0x163c2c6806b0751 0x20cc36488368d67 0x299c47884f88d8b 0x287c24e46d9896e)))) (q (q (q (w 0x15242e246dd8c62 0xd641eb475d84fa 0x23b61ac88ca8ebf 0xeec478c3b909fd) (w 0x294e2a48610943f 0x25bc28a86f70bd9 0x170a096c0a9025a 0x24c431846f78abe)) (q (w 0x299e042818a9263 0x11c4365835107b5 0x26543b280f10e5a 0xbdc19b46cb8c62) (w 0x29ce04286ca8ecb 0x25e604289790315 0x1dd253bc5e50d65 0x10041ed8a7d810a))) (q (q (w 0x2a453b4a8387be 0x1b9c5474a77825a 0x1c2422f853306f2 0x18c43b187490db6) (w 0x20bc3f9882706b2 0x281c41484091066 0x142c418834f0876 0x112453b85e91056)) (q (w 0x1b6e0968831069e 0x83228bc1d30a2d 0x14b4301420d839a 0x181629686048c07) (w 0xaea28dc1d30a35 0x73c12842bb83a2 0x94e0e7825284a3 0xae215ec1d10579))))))) (q (q (q (q (q (q (w 0x14b448f42b983a2 0x181e29686068dcf 0x15d22b8c5290ae1 0x14ac2d645758a52) (w 0x16a629585a88b5b 0x24922b9c5290ae5 0x7344d4470983a2 0x156629085588ec7)) (q (w 0xe721afc33906bd 0x71c11f439d8676 0x156e290855a847f 0x17e22aec5210ab9) (w 0x72415445f98a4a 0xa9e0e482a68553 0x167a0fdc1c503f5 0xcf420e459f8a46))) (q (q (w 0x106619e8418883b 0x8f220dc33d0835 0x7140ff423d838e 0x7f60e281fc83ff) (w 0x143a288c1cb0a21 0x72c289450f8396 0x247e26c8a408a27 0x26d2492c4cb1455)) (q (w 0x136c4ae49a9838e 0x26d619d8a2492bb 0x28ca26cc4d914c9 0x13ac4bc4a25867a) (w 0x1b6626f86d892f3 0xa515c00914bd 0x18fc001463d8c7a 0x18de31b80028c7f)))) (q (q (q (w 0x752001c6390005 0x19940ea46398cc6 0x199633381d48cc7 0xd020eac66b03a9) (w 0x1ac41a046678d5a 0xdfe35d837e8683 0xdfa318c7690c61 0x1cb4328437f8e92)) (q (w 0x19ae3a786fc8ca3 0x19d2337c74f0cdd 0x1d4435f46758e9e 0x198e3a886628d5b) (w 0x1bfa333c7510ccd 0x1d0c31b46b18e86 0x19963a186648c6f 0x1c02357c7430d5d))) (q (q (w 0x1c9433846bb8e4a 0xe39280028ce3 0x1b521a0c7250681 0x1bbc31e46bf8dde) (w 0x1b563778a348c7b 0x1952326c69d0c99 0x1a7433c46558d3a 0x1a3e34e868e8cf3)) (q (w 0x4231fc69d0c7d 0x76c00841cd839a 0x74e0e9801083b7 0x420e1c1c30021) (w 0x74400841cf839e 0x7660ec801083a3 0x4234ec7ff0021 0x1f5400846ef901e))))) (q (q (q (q (w 0x1bfe40980108dfb 0x42380c81d0021 0x1ed400847259032 0x1d0e41080108e5b) (w 0x7a2008c7730021 0x340f440098012 0x3e00781e8801b 0x143a0f4c33f0a21)) (q (w 0xcfc289450f867e 0x7a628f81e88a23 0x1442287c51f0a1d 0x149c28d45118a3e) (w 0x146e2748a568a27 0x1b6a3a4c52b1455 0x4b41a78421084a 0x1d5436246db9062))) (q (q (w 0x14cc2a4861b1076 0x17a4285893f13c6 0x20cc36d80a91062 0x177c50f858c8d8b) (w 0x4b436d80a90d8a 0x11fc23b86d48d8b 0x36c1ac86c48e9f 0x4b450388290866)) (q (w 0x1b1636d83491066 0x65c3ba8a73151d 0x13fc28183df07ee 0x1b1427186db11fe) (w 0x61c1ee46c59056 0x252449784a108ca 0x29bc49f8a3712ea 0x12ac18d88248ea3)))) (q (q (q (w 0x1b141cf85910986 0xea2362c6db0152 0x1b6e035834f084a 0x1b6a3aac20b0571) (w 0x20c4096896f143e 0x1b1405485150b1a 0x1b6e1ca875e8d8b 0x1b6a3afc5990b6d)) (q (w 0x15cc2e4476987be 0x1dce4d7825b03ba 0x179a3dac2e10e11 0x1da23eac6c50a2e) (w 0x281c3b4ca37125e 0x13fc419882b1052 0xd3c3ea844d149e 0x1f5636288351062))) (q (q (w 0x16e43ffc32f0c25 0x28dc47589990e8a 0x1b143b48834901f 0x20c41a784211052) (w 0x111c41584ff1066 0xd3c3ea8421140e 0x130451447699062 0x20c41a78769084a)) (q (w 0x240e847698d8a 0x138c41547d5801a 0x20661ca8a209027 0x207621980db0bd1) (w 0x24f2410c3c70b8d 0xc0c19b4a0786ea 0x15442a9893c9443 0x28ce475869e9457)))))) (q (q (q (q (q (w 0x138c4648a390b75 0xfdc1fa88370b32 0x1da447f84ff07be 0x28d636288351056) (w 0x29063eb83291045 0x129252bc63d0d19 0x118252fc4c311e2 0x1f5a4a8c61512a2)) (q (w 0x50c1ac819312f2 0xfdc1dc87750956 0x280427f819707be 0x10a441484c31066) (w 0x1da63b48a3514be 0x28324bcc0850319 0x11242f64a0d888e 0x132c3db4a358bd2))) (q (q (w 0x1b5433b823c94bf 0x1dd40428a8e94cb 0xc74497840107b2 0xe5427f83df146e) (w 0x297c41a8a291056 0xc763628831069e 0x170c2e4825b135d 0x28bc38e8a3694ef)) (q (w 0x2992542c835106e 0x126c0288353076e 0xf641eb857f0b0a 0x2434497871d0dd6) (w 0xe54413882f146e 0x18f40a28a7a94cb 0x1284381835b009e 0x1bac0f483d907ae)))) (q (q (q (w 0x28dc4868a65125e 0x17341ca87f3104e 0x20a421d852f106a 0x297c28184ff07be) (w 0x102421284211056 0x1da4418834f063a 0x28a4415431d8d8a 0xc7450284e30842)) (q (w 0x20c41a786c514be 0x29962fd817c863b 0x2a1e1ad835312a9 0xf7c2008a7d07b1) (w 0x29ae2048a6a94fb 0x25c4393828b0b75 0x25b43eb808507b2 0xfd43ba88370b32))) (q (q (w 0x23fc27f83df07ee 0x1b1441a831d072a 0x2a263ab87b692db 0xcda54fc1bb0a09) (w 0x10244884aa19466 0x2a9633081889223 0x260a557c63f0dad 0x2ac6006800f0012)) (q (w 0x2ace2a481eb0a89 0x3c40ca4ab586a2 0x2ae61f685ba956f 0x16aa4ffc2a313fd) (w 0x1c9c4f04abb8abe 0x20d44648abd91d6 0xfdc1fa88370d8a 0x260a362c31d07be))))) (q (q (q (q (w 0x13fa55fc47306ce 0xc744b6882b0986 0xee425246c58d8a 0x130c27f842912db) (w 0x11ce1b384729583 0x25f40ae89830242 0x10a44f484a50742 0x1b1440984c3140a)) (q (w 0x28a218ec769063a 0x165c35946c5884a 0x2b0e20b89b48ed3 0xd3a562c5970c5d) (w 0x254252fc83114be 0x24bc1ee49518202 0x2b262cb858c958f 0x20c41a789250f6d))) (q (q (w 0x2b2e0c487d6924b 0x1654566c2570b59 0x2b460dd88c8959f 0x11c2569ca5f0a05) (w 0xbf44a84ad581e2 0x2b5e1a989b492a3 0x17bc2eb4ad986b6 0x1b5438a4adb8a16)) (q (w 0x3f40cc8a5a95bb 0x2a6c4114a5b8902 0x2b862f8895115bf 0x2b8e2408aa30f29) (w 0x2b8c5518ae10f29 0x1b543914aa38822 0x1c4c2ac4ae38b3e 0x29cc53d4ae58cc6)))) (q (q (q (w 0x10043ba83df032e 0x297c551882909fe 0x2494569831d1072 0x5842554aa39076) (w 0x25ac068898282c3 0x12a40348ae788da 0x2bae20f8ae9894a 0x62c32e892f14f9)) (q (w 0x65c0c987d7010a 0x13fc20087750a06 0x12a41c7814314be 0x296a576ca5f094a) (w 0x19845334a5b810a 0x65c0d987d70cc3 0x1e542408ae095df 0x10240a18aef15c3))) (q (q (w 0x243449a8a7c95df 0x2b840d987d714fb 0x102457784ab071e 0x140c18e883915da) (w 0x297c27f84010eea 0x2b84575882895c3 0x297c418834f124a 0x2a8e551882b1076)) (q (w 0x204e4098aeb1409 0x297c418834f1546 0x2a8e2ce893c940b 0x116c4da8145031d) (w 0x24d4541835b06a6 0x18c44868a7d1206 0x1dd404287f3105e 0x41456b4a838802))))))))) (q (q (q (q (q (q (q (q (w 0x26544a4845f0046 0x20bc49f8a7d1506 0x10043ba80850fe6 0x65c21d88290822) (w 0x249418e883915a6 0xd3c52f84ff1056 0x1f5c04286cb1062 0x1dd41ef8ad3032e)) (q (w 0x297c27f89250802 0x50c25446cb951a 0x2a360a184aa9507 0x1dd453e8a67071e) (w 0x2a3c31889030802 0x13fc5698925032e 0x1292365ca5f0d96 0xf5c2048925871e))) (q (q (w 0x24344a4893508ca 0x10242364a7d927e 0xb9e173846c95a7 0xd3a570c5ef0c69) (w 0x297c36588311026 0x1b2a409ca010d97 0x28843ca48ff91fe 0x28860cb81b91192)) (q (w 0x18c43538a5f8f6e 0x1b2c1fb83f5106e 0x296c3ca4aed9076 0x296e0dd81b90eea) (w 0x204c47f8aed09fd 0x23fe0dd8a209027 0x1844510c5490b85 0xd44204846895db)))) (q (q (q (w 0x24e4465849b15df 0x20c45584af192e2 0x2bce3fa841a9563 0x117c24d83cf09e9) (w 0x24344a489751256 0xd7a57ac93f14de 0x2444aa435f803e 0x2be6110855895ef)) (q (w 0x2bf64778afb8c22 0x11b257fc41115e9 0x60c3eb4b01822e 0x127c1ec84f91602) (w 0x25d449a892b0812 0xe54537890d1032 0x2c16204849a9607 0x2c1e2c6838f0935))) (q (q (w 0x2c2609685150812 0x2ac2585c83113da 0x1adc1af4b0d852e 0x13bc33383d907ae) (w 0x69c3ca4b0f8912 0x20e42f88a709623 0x184a589c5970152 0x2c562ab85bd043a)) (q (w 0x18bc2ce86d503aa 0x257c4cc84890906 0x29bc51b83f311be 0x2c5e1f485f1127e) (w 0x16f429a821503a9 0x1c0c2a585111633 0xe4458486d51066 0x25d44cc84890906))))) (q (q (q (q (w 0x28dc1f98a2313c6 0x2c4c1f4893f14de 0x2c5c41c812d0812 0x209c3f984b7106e) (w 0x2c4e41d8835105e 0x2c5a58dc5990c5d 0x209c3f9883b096e 0x35421b4b1d905e)) (q (w 0xd8458fc47108d2 0xd1435985191643 0x2c960d18a8e9647 0x17c4593c59f0c5d) (w 0x13e41f086af0e42 0x257c413882f164a 0x20ec241848914de 0x167e390859e9653))) (q (q (w 0x1c861b085610a79 0x51c1ee80910c7d 0x2c0423487d706a2 0x127c49a87f3104e) (w 0x102448686eb072a 0xf8435a8819082e 0x12343ca8b291606 0x20bc4cd84890906)) (q (w 0x24344958b1d104e 0x15244e94b299076 0x237c2f886110c5e 0xf7c537895f127e) (w 0x2ca4486892b09ea 0x2c7658e88371076 0x1272590c3451641 0x1d7419b4b298812)))) (q (q (q (w 0x209419089bf0c26 0x26fe078846c8ebb 0x2c720d5c1ab0f6d 0xd8429e4b1d896e) (w 0x152c41985151657 0x266441a85b70a92 0x2cb61f48a371606 0x11c2597c11b08e1)) (q (w 0x152c58c4b3186c2 0x278c3f9882f1066 0x20dc51b8999127e 0x2c6428a86b29633) (w 0x167436a87030a22 0x2c4c1a18b2d0b2e 0x209c4178b03106a 0x266c24184890922))) (q (q (w 0x12343ca8b1d1072 0x2c4e41b83e91076 0x106a58cc3430d65 0xd043eb81450da6) (w 0x25d41f08b01093e 0x20645378b030812 0x2c0e413882f072a 0x106a596c5150e41)) (q (w 0x288c48f8b338196 0x1c0c2888533079e 0xf841a086d50da6 0x18bc3058b2509f2) (w 0x278c4ba895f1256 0x20bc49f8a6f121a 0x2cb44198597104e 0x1e5458188350152)))))) (q (q (q (q (q (w 0x122423d8483091a 0xe042e14b359072 0xfe439e4b378706 0x4b45858421069e) (w 0xe1c2e2473d9062 0x45c2384b398b8e 0x2cdc0d187d71677 0x85c0ea473d8e7a)) (q (w 0x20cc2888535066e 0x2cb413e85490e06 0x2c2c2e385c30daa 0x1cf427c83df07c2) (w 0x1a9c4f189751256 0x18c449f8a6f121a 0x20e43f98827105e 0x12343ca8b03106a))) (q (q (w 0x2cd4244847b0906 0x20ec58e899b1626 0x2c2e59680a89607 0x126a589c27d066d) (w 0xf5a599c91f1666 0x24521afc3d906be 0x2c645844b3586ce 0xfca584c4910a2a)) (q (w 0x154c0ea4b199606 0x2ccc28883cf0a66 0xd0436a86d30e06 0x18bc27a85f707c2) (w 0x278c4ba895f1256 0xdbc49f8a6f121a 0x15dc58580a91066 0x20e43f98827105e)))) (q (q (q (w 0x18ba585c59708aa 0xf8457985970882 0x127c27a80cb07ca 0x24344ba895f1256) (w 0x20d41ca881914de 0x1154413882f1616 0x1cf41948a089617 0x68c2a487d70c2e)) (q (w 0x13d41ef883b0b86 0x287446f89751256 0x20e449f8a6f121a 0x2c0c58c88371616) (w 0x2bb239ec83b163a 0xf941f08af30882 0x127c27a80cb07be 0x243446f89751256))) (q (q (w 0xe5440c893f14de 0x1154585873d106a 0x2c7441d8827105e 0x1cf658c88371606) (w 0xf72504c51514d9 0x26d4319849f009e 0x144423185390042 0xf8436a88030e06)) (q (w 0x25d449a892b09ea 0x29bc486894913c6 0x2bd42058413127e 0x28244198aed86b2) (w 0x15dc054834506de 0x1fcc413882f1062 0x2bd42048b1d1072 0x2c2e581873d1052))))) (q (q (q (q (w 0xd6c231801b07b9 0xf941f08a251633 0x127c2c184f500aa 0x25d438d89351256) (w 0x24fc537890d1292 0x165c5858835072a 0x20a457a87f3105e 0x20ca585cb030e7a)) (q (w 0xdbc3598aed0a2a 0x20bc2bb812d0686 0x20e424887f3104e 0x7a2576caf50812) (w 0x1541ee858506b2 0x1c0c58c8633009e 0xf941f086d51006 0x24d4495849f09ea))) (q (q (w 0x24344a489750e36 0x20d41ca893f14de 0x104c2058b0b15da 0x20bc39e882915ea) (w 0x2c0c58e87f3104e 0x2bb628a858c8e7b 0x7ea39ec4b70e79 0x185c10c801505a2)) (q (w 0x15441bf83db0a6e 0x20bc338834107ca 0x5646f89e3104e 0x184411085511279) (w 0x1b4c20e85f11436 0x209c41784bf002a 0x243449a88df0fe6 0x117c23180c7087e)))) (q (q (q (w 0x561ac893f1292 0x8661d983b107ad 0xf5c029801b0c7d 0x5441d437f87b6) (w 0x564cd88290e7a 0x2392338c3510a79 0x158453b8a091222 0x1072488c343068a)) (q (w 0x2bd622f8463018e 0x2a441a857f079e 0x20c441c81e91222 0x24461ef85971066) (w 0x24442f88afb1435 0x200c38987030da2 0xf8425e86670daa 0x20ec413882f07ca))) (q (q (w 0x16bc4cd88290e7a 0x24fc46f8949002a 0x2902488ca6f0e36 0x652520c107020a) (w 0x2bee0c287d702a2 0x31c20e837f0dad 0x15fa581c45f08c6 0x28b428a8835124a)) (q (w 0x1c6c49f88df0812 0xd4441c882b14de 0x2a42b088e4924b 0x20d41cc857e945b) (w 0x1184520863f145a 0x1ad438181e9124a 0xd441a9835b0daa 0x209c41788391606))))))) (q (q (q (q (q (q (w 0x24fc4a488330fe6 0x243449a8a6f0e36 0xcc450d4b0b8b2e 0x13ec25f84bd1616) (w 0x12c439e883b1222 0x24ac00a899b1052 0x15fc41a4911921a 0x2bd41a883cf145a)) (q (w 0x200c38186d103d2 0x209c41783e50daa 0x28b641c85971066 0x2c2e1f283531605) (w 0x170c2a4862b0c21 0x2c7649f88df07be 0x2bf649f88df15f9 0x3c40cb807b15f5))) (q (q (w 0xe64520863e95f7 0xf641c78aed106a 0x189c492846115f6 0xd6c58e84fb15fa) (w 0x1b440f48af50f6e 0x1ad440187130e06 0x12c441786670daa 0x20e449588330b5e)) (q (w 0x243449a8b0b1056 0x209c3f9893f1292 0x1c4c57e4925897e 0x2bec1ed4a418cce) (w 0xf941a984fb08c6 0x12fc2f887b71482 0x20ec413882f124a 0x266c414873d1056)))) (q (q (q (w 0x24fc4a480150b5e 0x2444486892b126a 0xe942554015897a 0x2bd2492c1591223) (w 0xdbc1a04afb8fea 0x2bd420486d3025a 0x20e4413882f08be 0xd3c212812c963b)) (q (w 0x2be430a4b339062 0xc941284af98c22 0x175c285858f04aa 0x12a42558409074a) (w 0x13ec0d187d702a2 0x2cf62e185c507be 0x2c5430885551279 0x266449f88df0be2))) (q (q (w 0x189c3084b3f946e 0x20bc0ea4b418b6e 0x15545a1c6d50fe6 0x12fc25e8b410aae) (w 0x24fc46f8827105e 0x20dc1f48a371332 0x5641d899b002a 0x10625a0c4090bcd)) (q (w 0x2d162ec85d7019a 0x2d1e2148b2d0259 0x129425483a515cd 0x16841cf858c9693) (w 0xd9c4f385449697 0x12a41d281551306 0x16844d549e7894a 0x26ae4188b3d13ce))))) (q (q (q (q (w 0x12ac21581591305 0x14f41b389e7894a 0xf5c1c789ab0a26 0xdbc1f2854906e6) (w 0x17342f88a410c22 0x237c39b8827105e 0x24344958935127e 0x2b9a4d5c52f0b5e)) (q (w 0x28a425284a90742 0x26ac41c8429168e 0x20ac00a84b11076 0x1edc25e84bf0e7a) (w 0xf5c029839c9357 0x15445a1439d87b6 0x20bc2f886110aa6 0x12fc49f88df104e))) (q (q (w 0xefc05b4b3d897a 0x2ba62148ae8877f 0x2cf45204b438962 0x209c41783e507d2) (w 0x29062f884bd097e 0x20ec4d58b3d1065 0x20ac00a8b431072 0x2cfc41b49ab8e7a)) (q (w 0x2d0c41c8a411356 0x209c41784bf097a 0x1cf4415883b0fe6 0x46435549ab802a) (w 0x11ca355c6c70242 0x2cd44f34473824a 0x20bc4198b0f071e 0x1e542418455104e)))) (q (q (q (w 0x260a363c4b1091a 0xe945a489150856 0x290408c89e69483 0x20d41ce835108e2) (w 0x1b0427786c70a1a 0x120c413882f0d5e 0x12c424687950912 0x2d143db84bf1056)) (q (w 0x24fc4868737126a 0x12fc2f888030da2 0x122422a8827105e 0x45c56546c78906) (w 0xec42bf4acb81e2 0x1b1c00a4b0f876e 0x20e441d89ab0e7a 0x20ac258801515d2))) (q (q (w 0x24ac51e40158e7a 0x20ec49f890d11be 0x1c5a363c0151052 0xe7c59949ab8c82) (w 0x184411089aa947b 0x24fc46f88ef15fa 0x1524180861695fb 0x28b436a81d50b86)) (q (w 0x209c4178afd0bee 0x20a439e883b0fe6 0x252436383f3106e 0x29bc38d893f11be) (w 0x13d41f083e507be 0x2bf600a890d1256 0x2bea59ec33111dd 0x2bf41ac8b3d0bee)))))) (q (q (q (q (q (w 0x1cf441d8827105e 0x252450e86c71052 0x13d41f083e5127e 0x1b1e00a890d1256) (w 0xe8406b86ab157d 0x2afe51484a50952 0x2afc2d5853b08d1 0x2afe2148831168e)) (q (w 0x2bf64ef815909ad 0x11b435583a51692 0x145c0968343068a 0x10a42f385eb157e) (w 0x2cf42f785f11072 0x13d41ef8a1d09da 0x11a255fc90d1256 0x2afc41b4b3d86c2))) (q (q (w 0x1b1c00a883b07e6 0x4b2363c73d1056 0x2afe4188a09068a 0x1eda59fcb3d0259) (w 0x260c1d284af02b2 0x2d125a1c6e512d6 0x1b442878b270c96 0x1b5440187030e46)) (q (w 0xffc0d08774968f 0x45c1c684f90fae 0x83439c80471256 0x11c42a285d70236) (w 0xd842b0850b122a 0xeb41f0834f0e42 0x2d0c204841f168e 0x209c41788310aee)))) (q (q (q (w 0x20ac241847b0912 0x17c42d7848d0f2a 0x131c3db40478a5e 0x50c25489e9069e) (w 0x1e54418846d1596 0x17c43ae4739891a 0x24fc46f86310d4e 0x2d142bc835f09e6)) (q (w 0x199c40186b70da2 0x24d431785970b36 0x29bc486873712be 0x14bc0238835127e) (w 0x11ec2448827105e 0x11e41c85f10906 0x28fc4c183631481 0x20c45a1842b0946))) (q (q (w 0xe941cf848d0f2a 0x17c431785970b1a 0x166c3fa8b448d6f 0x18bc35b88350a1a) (w 0x24fc537873712be 0x17c402388330a32 0x20ac413882f1072 0x11e241847b0912)) (q (w 0xe941a1834515f9 0x1ce235bc429025a 0x1e5458087d70346 0xd843188903091a) (w 0x2834536473988d2 0x260c35b87390a2e 0x10a457486e512d6 0x542768831008e))))) (q (q (q (q (w 0x1b1c39e882b1336 0x20bc58b40479076 0x5441d87f3104e 0x1b9641c8047106e) (w 0x277a39cc5f11635 0x232c1c787b702b2 0x11b423486ab06a2 0x24ac27c86e50852)) (q (w 0x20dc1f4890d126a 0x20ac4cd8015008e 0x244200ac6c70e7a 0xd0c2d6404782ca) (w 0x2bb42ca80a904ae 0xe0c29f46c78a2a 0x288429946e58a8e 0x1d7604589548e7b))) (q (q (w 0x145457683bb0d65 0x266e1b384708feb 0xd3a510c36308e1 0x239c0c44acb86c6) (w 0x2bf615182d691cf 0xcda58bc5df0d65 0x44c4c14b438d3e 0x36421a4b478232)) (q (w 0xe7c5348b498956 0x13fa5a6c3490986 0x2d464188b4f93f2 0x2d444164b53868a) (w 0x20b25a8c345002a 0x1f5a5aac0151026 0xc7252dc1af14b6 0x296c2834b5396a6)))) (q (q (q (w 0x2c161c78b0496af 0x10ca5acc6c7157e 0x140a5adc3a90016 0x165c2e54b5d8962) (w 0x2d8626287b696bf 0x2d5400a882d16a2 0x2d445ab84d496c7 0x20a45b1882b0822)) (q (w 0xfec1a1883b1072 0x2d541a28015105a 0x2d5e08589b496a3 0x20b45a88b6116a5) (w 0x24cc18e4b53802a 0x2d8e00a882d16a2 0x1f5c04281011329 0x6e40d787750f2a))) (q (q (w 0x65c27f84d50376 0x20a4190882316c6 0xfec1a28343104a 0x544168b51063a) (w 0x5145ab4b5196a6 0x2d4e24e84650936 0x140a5b1cb6109fd 0xff45b0883714be)) (q (w 0x2d9631886a716c6 0x20b441d8a5b0f6d 0x296e4148411002a 0x1ce431787691069) (w 0x142c52d85030962 0x2d9441584110bae 0x544168b550686 0x257c49f87371052)))))))) (q (q (q (q (q (q (q (w 0x17c45a8883714de 0x297a52dc83b1072 0x20ec28184ff07fa 0x2d4441b86310d4e) (w 0x544168a5b063a 0x544168b6114bf 0x2d962cc883496ab 0x232441985bb16b2)) (q (w 0x141c1ef83fd119e 0x266453789751076 0x20b418e8837146e 0x23944194b59802a) (w 0x12c45a88b5896cf 0x2d544158a5b14be 0x297c5aa84d511fe 0x20dc31886a71076))) (q (q (w 0xc741a2834316a2 0x296e00a882d14b6 0x20cc2dd88e516c9 0xe1c1c088cf1192) (w 0x233e18e83df07fa 0x20d247fc8ff0f6d 0xf6c1ca835916ce 0xe043ba808507b2)) (q (w 0x297e1ef83fd070e 0x2d461f1859d0b6d 0x13fc1fd83f50d95 0x20dc47f850296ab) (w 0x20b431886a716aa 0x2d8447fc83b002a 0x2c7a5acc015105a 0x204a5b2c3450702)))) (q (q (q (w 0x15245af4b699266 0xcdc309862f04fa 0x29bc35388df12be 0x1e541818631127e) (w 0xd0c1a284d50372 0x2da40cb84fd1026 0x20e42f88015105a 0x2812409c4b11076)) (q (w 0x1edc2cb84cd1646 0x257c39c862f106a 0x12c4409883714de 0x20e42f88b5911fe) (w 0x544168a5b1076 0x141c51c88ce9027 0xc7441d8933106e 0x20ee00a882d1026))) (q (q (w 0x233e4ca80fb15bd 0x28161a1856114ed 0x233a52dc0f115a5 0x1dd43ca87d7010a) (w 0x13540dd81b9035e 0xc741a2834316b2 0x23fc41d81971026 0x176a00ac015105a)) (q (w 0x3c44ca48138812 0x3641d584aa9077 0xeae51484350016 0x16f2467ca730fad) (w 0xc7247fc3ed0516 0x5443db4a5f94be 0x3c41ed807b032a 0xd6451b8a7d125e))))) (q (q (q (q (w 0x1edc26389f095a7 0xd3a56fc8310abe 0x27c2591c4c9098e 0xf1c5664b598aca) (w 0x266a566c58d0b2a 0x23cc27c4b5f8242 0xe7435e880291e7 0x11e41ac83b10d7b)) (q (w 0x2da622183e911da 0x12fc5b5cadd0ab5 0x13ec10f8379097a 0x24ac2db85bb09f2) (w 0x2db651b890d1332 0x14fc29e80350419 0xfa455d883696df 0x2dba5b8c83107be))) (q (q (w 0xbcc30f4b7394ea 0x5f422489f096eb 0xb8c5b74b778abe 0xb8e29f8a750c46) (w 0x170c1158b0d0809 0x12942c38b798b8a 0x2ddc1a283490c02 0xb8c0be89f10c46)) (q (w 0x2dde00a88310abe 0x177410582a51045 0x143c06084151306 0xd4c401866b0c66) (w 0x10ec57585471052 0xd3c1a8801f0116 0xe7c1d288cb07b2 0x2d442cb858d071e)))) (q (q (q (w 0xb8c2a485650b6e 0x1fcc413882f1062 0x2dee1f4852f0aee 0x29e62548a791049) (w 0x189c5bec1a309f1 0x16dc53c84090bae 0x266449f87370a92 0xfa4486892b146e)) (q (w 0x112453c4b7f8a16 0x2dec5bf89f10c36 0x1cdc41c80151062 0x28dc4cc892f127e) (w 0x29e64168b77106e 0x2dde20a810508c9 0x200c25e85f5164d 0x2ddc31e86330e46))) (q (q (w 0xf941f0808b0122 0x20a41ac83d707ba 0x12a41c783a515ce 0x1fcc413882f094a) (w 0x84417847238aee 0x27442b582c1000e 0x187c31184490c0a 0x4343ca88230612)) (q (w 0x117c232847d01e2 0x1024419882906b2 0x27462b4834e8423 0x1c8c1088aeb13e2) (w 0x16bc41988391062 0x1d72391c5191696 0xf7420683e507c2 0x2c645bb845f07ae)))))) (q (q (q (q (q (w 0x2da427c475d86b2 0x29f41ed818509f6 0x28dc497857706b2 0x29f61f4890d1256) (w 0x200c2ed82a50c65 0x49424286271046 0x1aac4c184fb09f2 0x11c43ca84090856)) (q (w 0xd540458a4108d2 0x232c1ec835106ba 0x165c2c6838f074a 0x27c42a485b716a2) (w 0x209c417883115d6 0x20a41f488390fe6 0x1464391883714fa 0x26644958a791066))) (q (q (w 0x252439b895f125e 0x24fc5378a37121a 0x20b400a8827105e 0x942391c82b151e) (w 0x16542d28a4180ce 0x15945954a798b1a 0x2b9e092899a94fb 0x2c9e25e847509e9)) (q (w 0x2a0e2048a830a35 0xf7423a808b15ed 0xf941ac8b770eba 0x2b7c00a475d87c2) (w 0x2bde22689f095bf 0x2902595c55f02fa 0x165425785a30636 0x8443ae838f0b1a)))) (q (q (q (w 0x1fcc413882f1052 0x84628c88331072 0x1d761a2856913e1 0x1d74520c9ef149d) (w 0x14645a588310422 0x24bc49f8949002a 0x12c45be8adf146e 0x170a108c90d1256)) (q (w 0x24ac5be4adf8b42 0x20dc1f48b7b921a 0x1c8c258882d0422 0x2ac2108c82b151e) (w 0x2b6c30d47238456 0x2d265a484a496ff 0x2ce61798b131671 0x14fc5b7841f05cd))) (q (q (w 0x29d44f887070c46 0x2db2173c55f0eba 0x1824413882f0346 0x87c5b54b6d8a5e) (w 0x20dc1f48b6c9703 0x2e0e00a883105ce 0x260c21581550951 0x2e0a4f3c9e70742)) (q (w 0x20c417388370b32 0x279c3db4b83802a 0x20d42898b8293cf 0xd242248a289707) (w 0x2e1641889f10c36 0x2a94064808b0c65 0x144f34b87932a 0x17d44018b870d56))))) (q (q (q (q (w 0x3c42eb85dd075a 0x2bac2388409069e 0xd741aa882908d2 0x1524299835106b2) (w 0x20bc418875d170a 0x143400a87f3104e 0x20cc49f873713c6 0x20d441c882d1706)) (q (w 0x1fcc417864093cf 0x12f42fa862e95d7 0x16dc2a78aeb0d6a 0xfa42cc83931492) (w 0x209c4178837150a 0x23ac3a987270a1a 0x20cc4f38393906a 0x20b441588391706))) (q (q (w 0xb8a4f3c211151e 0xa8c1784a498abe 0x7ec31e867295d7 0x20dc2cc8b6c83f7) (w 0x544188b7105ce 0x1eda173c8350a26 0x20cc1c9875d1646 0x20e400a883105ce)) (q (w 0x20b4415821113ce 0x16dc41b4211951e 0x27c2173c5490ad2 0x1dd21c9c345070e) (w 0x1b2c5a683f714e6 0xf7c0cb88310726 0x140c54c87d709fe 0x279e00a82111056)))) (q (q (q (w 0x1cc44818a6714f5 0x12ac2a481430b6e 0xfdc1dc89f10eea 0x20c41c986cb0692) (w 0x13fc1ef8503032e 0x279c41a8599002a 0x8444158b55106e 0x24431f86c293cf)) (q (w 0x2ddc1ed839d0116 0x2d844f346c386b2 0x8f2108c2111056 0x175a4f3c6390cea) (w 0x2372539c93f0e6e 0x5144da4a7b810a 0x1bac5a9849d06b6 0x24345118a8f0dbe))) (q (q (w 0x11e420887f3105e 0x84425b8aff08ea 0x2c0254cc82d1072 0x2b145bc4aff8812) (w 0x188c2f786010692 0x20c42af817d13e2 0x20dc1f48b7c958b 0x2a3c5908ac5169b)) (q (w 0x20a447587530de2 0x124441684b71532 0x26d2562c0150422 0x260c36c801307ca) (w 0xd3c2fa84230346 0x165c2d0824f0c5e 0x5142c68595104a 0x1024511849d071e))))))) (q (q (q (w 0x20bc418875d149e 0x1d4c00a84b70fe6 0x84448686eb11d6 0x2b145a685191072) (w 0x20a454788eb0de2 0x84441684b71532 0x2a66182861e8db3 0x4fa366c2550d99)) (q (w 0x2c42562c30d0082 0xa6a5a6cab1061a 0x12c45aa4b6d84aa 0x146448686eb160e) (w 0xd242d089f10abe 0x1b64418875d0d96 0x84441c8411002a 0xd141a486ca96fb))) (w 0x1194062837e9707 0x1c0c38286d506a6 0x170b 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,136351119556654),(34,954875282531164297),(35,1058466873409495179),(84,8966185102140568354862),(150,8966176081197418266670),(176,990912328102273183),(190,136905574195431),(213,783714856520065070),(225,80273610948643),(230,91819019944070),(231,94018043199622),(232,98416089710726),(233,124804368777350),(234,222108060024866),(235,92918531571846),(236,95117554827398),(237,99515601338502),(244,194621209362531),(253,1338772745269375909803418336706566),(254,10847144907794660253702),(255,10847144912192706764806),(262,819750800968704134),(263,1035927981531660455),(264,1089966773644247086),(268,1504253958830006342),(269,7302553858654636807934968194465862),(286,163830319898634),(287,163834346430474),(296,837765199746654346),(297,1053937981860438154),(335,131953275027600),(336,31435871654542306642804758),(339,168228903346194),(340,168232929878034),(348,837769598330101906),(349,1089971177462849682),(350,1089973376620322962),(369,1121523866068074670),(371,911199133143398950530393440302),(392,136351858475181),(393,136351858475160),(394,1441182670238515217),(398,1094498417932353582),(416,14794739153262386675778),(431,827042477460491792596444201032),(447,8296332500252484392701897606357010),(457,1121529363424747721),(462,827043686533885362014318592070),(469,73148646153823890047664332),(479,62871706699349633019265160),(505,508960090515800152),(524,12470404365078758055954),(525,12470512451469814947858),(526,12470512453668838203410),(569,1040449725516931207),(616,123160135155868),(617,3023201),(620,53332421574688),(647,194620672491619),(648,194621209395299),(649,16242262243),(651,15705358563),(652,16242229475),(653,10551929453568162258970),(672,1044962122311188519),(684,13282160193960348811304),(685,13282196222757367775272),(686,13282196226605859799080),(696,1080992019110232232),(697,1117020816129196200),(698,1117024664621220008),(719,1783487032405606476),(724,131957302051020),(725,8892384613399460028624),(726,131957301805228),(761,13872496542212319518776),(764,1675405039932162132),(769,136355885498580),(770,134706416484532),(771,136355885252788),(792,3539038),(793,14351864145614343323654),(794,4280153591239116816464),(795,14647012050793696149510),(796,213311967002658),(797,4206308036808745959442),(798,14942159955973048975366),(799,15089733908562725388294),(800,224856839094306),(801,3449143),(802,3023169),(803,3514655),(804,3547439),(805,3121523),(806,3350793),(808,3481873),(810,3350811),(811,3383583),(815,1117015865104793657),(816,423355959239458833),(817,216060746072098),(818,218259769327650),(819,14499591248083033849922),(820,963869287847886934),(821,3187043),(822,990912324880752787),(823,3186983),(824,127558852821063),(826,3186987),(828,3350827),(829,3383599),(831,2482270),(832,2744623),(833,1364652816480206896),(836,3186995),(839,3350835),(840,3383607),(841,3039543),(842,1400645325454360590),(844,1292563332980850710),(845,3547447),(846,80273610948675),(851,3547457),(852,423369154989801494),(853,64986182951343385609617441),(854,3219787),(855,14647165200672710262850),(856,3252579),(857,1062978719844090060),(858,15052993570294320398402),(859,4929207433213820387454725628452910),(861,3285347),(862,454634856505791657618867499522093308493890),(863,3318099),(865,31243321878943707634565192200279116969665020313631),(866,8966171583096624423116),(867,73451099037217022530666542),(868,13208413754460270772294),(869,1013422079767593006),(870,1062978716555386955),(872,3187027),(874,14942313105852063088706),(876,8929282600744835072046),(877,100949254004975754705297488),(878,423388948615282714),(879,3514711),(881,129758143275051),(882,127008761258150),(883,136355885252793),(885,3514715),(887,80273610948709),(889,8560329705974331408583),(890,299616551934922587820161171488),(891,1121528814205984976),(892,986403780672577675),(894,711649014735487006),(895,1035908187906162790),(896,1089951383434608754),(899,1044962122311319752),(900,837771247731761298),(901,240188780772685955332860796945),(908,3383659),(909,3416427),(910,3481963),(912,1085494518957662409),(913,6826106052523918196782),(914,1080944184179867760),(917,74962256293719262832951494),(918,85771705991302),(921,7674750867052342616200),(922,3416435),(923,3449203),(924,14020070494803673833564),(926,108207753249116707321823302),(929,1116972981198831736),(931,13872496542763753201752),(932,71637378225854510466957447),(935,122408203798455938494070850),(936,28413114460223453268590623),(938,69822329082286605218234503),(939,68010194704427977689145390),(942,1121529364297318601),(943,1657386792460812368),(944,1121529911972389045),(945,1035929631336022183),(946,1441182120549810201),(947,2809950),(948,1058470171877408877),(953,614091106010991057466671333576),(986,837771247530205330),(1002,8412526043962317013138),(1018,8966180598543021744346),(1020,819735405792378934),(1022,102264380407942),(1023,1693419988130267185),(1025,14315123807345938333762),(1027,981864992377716826),(1029,1008886590141939808),(1031,4464634545524142047326),(1033,1666447868389384242),(1036,481936843349909586),(1038,73753441132045579415355603),(1040,1085489020191482032),(1053,680095222927187982),(1123,133605361377478),(1124,95667176218673),(1125,1504264404458881094),(1126,196819561537571),(1127,532366810995461264216466653201),(1128,3383655),(1129,2629919),(1130,62870046267194771252543623),(1131,5030631862444421274047190158327850),(1132,238048025903136),(1133,2941215),(1134,28411823012470417455759374),(1135,3449209),(1136,4464634540572849602592),(1137,1441214006923886609),(1138,1094503917638443206),(1139,240188780772685932243049463830),(1140,13023824671998182866958),(1141,3383390),(1142,12322934004627232448586),(1143,544999332895195192),(1144,123709823754443),(1145,436900847076114464),(1146,436900846807679008),(1147,3481959),(1148,1914086473058533414),(1149,544992735825428536),(1150,1855549574715605048),(1151,202317723664401),(1152,3023183),(1153,3547423),(1154,11142297321521979711530),(1155,9039999100585275711690),(1156,34156139261147557071765518),(1157,1441214006924009504),(1158,3506270),(1159,2482463),(1160,1058466873409224843),(1161,1058442131176407070),(1162,118210788794503),(1163,123154966257695),(1164,111225640025567413313937456),(1165,1094477525801844870),(1166,1396182408629731366),(1167,1558298803491651610),(1168,118211527385238),(1169,126457864577158),(1170,1058466873409249419),(1171,1891538234929102862),(1172,963850593868234838),(1173,3514721),(1174,2892097),(1175,3481935),(1176,2744414),(1177,132506252288160),(1178,3514703),(1179,4169450606599229489222),(1180,3383643),(1181,86322065752154),(1182,30226244885683271100596258),(1183,3440734),(1184,3481903),(1185,14362591327),(1186,1445686270402805782),(1187,1292563883072208918),(1188,3449175),(1189,2810143),(1190,232759326963731751916523405326),(1191,3383639),(1192,299616551824215101230518034457),(1193,232749654376493142173167042574),(1194,2028448957264014187361744988487686),(1195,423364756406321166),(1196,1117010367546572857),(1197,9150593984536427307062),(1198,29319698144468883111936022),(1199,3416445),(1200,16309330098),(1201,2892079),(1202,12215115830),(1203,120410952876179),(1204,1062978718233223343),(1205,14430126215),(1206,990912328639324365),(1207,1094504467595583658),(1208,3383631),(1209,2892111),(1210,3416411),(1211,2744607),(1212,10551960966121102950417),(1213,9187528005075795230806),(1214,95668115595310),(1215,13208413754460270542886),(1216,136350046027871),(1217,783706608773414958),(1218,8633787858466026315806),(1219,8929278060856559296542),(1220,16309330130),(1221,232747236229651964539936358414),(1222,8892375605098747134086),(1223,1085495067505434797),(1224,132505111175335),(1225,74962293209726508034556072),(1226,423355959239426062),(1227,16711983288),(1228,3481969),(1229,127008022642823),(1230,15033679967),(1231,34156139369233948128624654),(1232,6494024117452704669832),(1233,3383667),(1234,8892384587557446713513),(1235,833263249520951440),(1236,264949393987743655112111964166),(1237,198468560027682),(1238,1612413468148555846),(1239,130307833036972),(1240,1013428127953846422),(1241,30225580640746137029001222),(1242,247615514018863101733507317766),(1243,1693481561117065272),(1244,1116979576859156510),(1245,1666398390298755122),(1246,136349642858551),(1247,14430126103),(1248,118211594076231),(1249,13208332681418425950255),(1250,2941239),(1251,129207784136843),(1252,129207784038539),(1253,1441218404903419936),(1254,13872496541113814548536),(1255,990912328639144083),(1256,9187564044325960188108),(1257,132506722107501),(1258,11437373169657520209951),(1259,131953073455153),(1260,131951059410991),(1261,13208990287230585815110),(1262,12618036868861905264722),(1263,1094495120404332698),(1264,1657386792460615728),(1265,3449191),(1266,1026944424931451080),(1267,3689556003966953996298),(1268,120410617782426),(1269,128108205932745),(1270,74962293209726508034818248),(1271,1026942225236984008),(1272,1121529363693338836),(1273,16712007797),(1274,16710967353),(1275,9187577558973267345608),(1276,1085492869623087313),(1277,136905439903956),(1278,1049464071731683532),(1279,134156726853683),(1280,15101173920),(1281,15369683039),(1282,1085496168560591049),(1283,247614909555980318217855107106),(1284,74962366992199753001500882),(1285,133605361377430),(1286,133605831188693),(1287,1094498968963555482),(1288,1013430326775750810),(1289,16712106153),(1290,6715263390866586460175),(1291,10551929440923711389721),(1292,2842911),(1293,544998783139381304),(1294,436900847076180000),(1295,15101173963),(1296,118210990096519),(1297,53332421525578),(1298,2028466291749516060052333485178886),(1299,1099011915513651410),(1300,1053963273782313164),(1301,299613227610306595872917962786),(1302,18180583259938992494884435251912248526217659813596875088035886),(1303,1630365194696540234),(1304,1121528813870252208),(1305,2629726),(1306,133605831123122),(1307,3473502),(1308,3022942),(1309,132505111232617),(1310,73450914497703298100215854),(1311,68916704768357243251392650),(1312,8486529216131899162824),(1313,11806699912681696460832),(1314,1657391190910009385),(1315,1099011914909311159),(1316,1121528813870399662),(1317,1657386792527863856),(1318,12987016787982040137760),(1319,126458267320520),(1320,133604756594739),(1321,1693481561117065304),(1322,14430126151),(1323,11326598117525976858630),(1324,129207784259659),(1325,14429085719),(1326,1657386792527921249),(1327,55500198006690115522033278077265887263),(1328,1085494518957400233),(1329,12986944728738331959328),(1330,1121529914053157077),(1331,10551960966121102983185),(1332,1058469622188753101),(1333,134156726853715),(1334,9150679560628882538706),(1335,3407966),(1336,63778922938460),(1337,522480785271013458),(1338,136904701657257),(1339,1085496168627699916),(1340,71032730754029767500349595),(1341,28411823012470417455759377),(1342,1121523315976626377),(1343,136904768413865),(1344,136905573720217),(1345,708168201471382084932696539167),(1346,72544183036784464093593646),(1347,2028456387322249135360833805762570),(1348,8302025720752415318062),(1349,508966138500857936),(1350,120960977551387),(1351,11677319198),(1352,4464634545523806421080),(1353,436900847076179993),(1354,8966176068551625236614),(1355,1504317180815687750),(1356,136905573720245),(1357,12282347566),(1358,15906644173),(1359,1013430876397346961),(1360,51680804995104),(1361,279807395796807597469670375458),(1362,423355959239458838),(1363,123709018022033),(1364,1099011914909294775),(1365,1121523315976364201),(1366,1121529913046130869),(1367,12507189738243388162054),(1368,810743601982406702),(1369,127006881423399),(1370,127000640020519),(1371,720663361889615895),(1372,1657386792527462417),(1373,75264524655623515829674192),(1374,508965588073840688),(1375,74962366992199751793229870),(1376,1094498419207758029),(1377,2332724719933960997886116241883142),(1378,9187239745015581425809),(1379,1914081523645595662),(1380,129207784521837),(1381,8412683688093364576391),(1382,1080993118353596618),(1383,8855504637700056121546),(1384,8301818548025683746865),(1385,36558212162639882791302997321766797358),(1386,14430027799),(1387,2028466291749552949036331521163270),(1388,247615514129584100224161562642),(1389,1666466567536140370),(1390,13318999627365622546498),(1391,1085496718383513805),(1392,9039413562256181133392),(1393,277331515939669829996165791810),(1394,33853797224887238302957602),(1395,127008022913159),(1396,8966108532151816667182),(1397,828762947891413043),(1398,1094504467595583690),(1399,14429085767),(1400,1022603456381929454890251935818),(1401,2312442308819152052944432278290450),(1402,6937420966373282454330931436748870),(1403,9187582063672540561629),(1404,931039717331005828323848421448),(1405,3813582614325309221811945441273082303073534018),(1406,1396214294534086678),(1407,118208171548755),(1408,118211594150041),(1409,3813882065134348640283395988509286813479223330),(1410,12766097270135124099163),(1411,856725842479827993193997885522),(1412,57494040027610030316783963827784605742),(1413,3813882065134409497416331757620409314539225122),(1414,72844422256880746046300206),(1415,1630361895557636173),(1416,783709904556113953),(1417,175933739171872),(1418,113652604392412726822567977),(1419,74055672631994579100000460),(1420,103375480425478781741383687),(1421,1711431637659377756),(1422,3813747323286663575134931386451626389903294510),(1423,1089990971021230278),(1424,1089998118048161993),(1425,1026942225773822109),(1426,95664021553185),(1427,12986944728738264948816),(1428,12766097210211606159386),(1429,9187568552323835527389),(1430,8966203116541158547657),(1431,118210789040281),(1432,127008023060630),(1433,73450914497703847856029742),(1434,127008022667399),(1435,132506990485703),(1436,11807001704440171798560),(1437,118210788843673),(1438,127008023134409),(1439,73450914551753091369517102),(1440,134156727894099),(1441,226503153811488),(1442,916177787583101432530488442964),(1443,7932883662153043755054),(1444,8929215044004330766538),(1445,1085496717980950733),(1446,616550059024888140934204997665),(1447,1085492869623152852),(1448,202317723664461),(1449,31608786470838291406244760182510323046045716856863),(1450,1085491220019789870),(1451,16617195862012337758510131421869432850),(1452,9187568546826075930825),(1453,8043744303020015976651),(1454,15100805213),(1455,127008022716551),(1456,1013431426891497518),(1457,1013430326641672238),(1458,1089990971021205705),(1459,73450914556247342731542574),(1460,3724378273398822608778589611492425490376613954),(1461,2434149150677748508063339809095720),(1462,797232803033186448),(1463,8560329705972183711912),(1464,616564870247957985941967740974),(1465,9187523510829667762350),(1466,16712106041),(1467,103367400751573946060759059),(1468,40047780596158938066934509745103814702),(1469,436900847076114463),(1470,73148904475770169326231598),(1471,13651712138410866925650),(1472,2434149150677748508063339809095729),(1473,123709353738286),(1474,32430881460342216697284488169757439769460525654050),(1475,7890090088497043191084043139727366)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84169839703f5 0x14dc1eb80c5042a 0x2e14287835908ca 0x16dc31385d70bb6) (w 0x12e43db87570b7a 0x1fcc413882f0962 0x16da0fdcb510822 0x1c9c2cb83c71512)) (q (w 0x2d4c547462791d6 0x1fcc41783e7079e 0xf6a3abc4110936 0x18cc1a984650036) (w 0x16dc14486391546 0x17d406487570b7a 0x163428585d70bba 0x15c3f98827105e))) (q (q (w 0x104424d838f093a 0x1bac5ac86cb0c4e 0x24fc4f1873703f6 0x1c9c48689350dbe) (w 0x20c44f8854911d6 0x545be88371706 0x20e410885770db2 0x17d41f389b48c4f)) (q (w 0x84564862f0b6e 0xd6423285370186 0xe3c31388330a32 0x1cdc0fd849d0936) (w 0x24d436f86eb13c6 0x243449f87270ea6 0x27c441b854911d6 0x1fcc417883116fa)))) (q (q (q (w 0x1b645c180150aee 0x7ee10888390822 0x16841dd85190b19 0xe0c3658b550abe) (w 0x287c29d858c8c4f 0x2c7c1c186cb153a 0x20c44f882110922 0x540fd88291706)) (q (w 0x77c30246cb8db2 0x1b2c3abc9f70ae2 0x27c458f83830c4e 0x124441881fb1052) (w 0x1b645c180150422 0x189e285858e83f7 0xfa42cc85cf0c69 0x20641ca8837150a))) (q (q (w 0x20d441c8211096e 0x1542cd89548c6b 0x16142bf835d06aa 0x157c419850d0a66) (w 0x278c38d891f0c6a 0x29bc20784170dd6 0x20bc40c890d127e 0x20e400a87f3104e)) (q (w 0x84425b8835072a 0x2de441b44178a92 0x180431785970b32 0x188c1a283490bde) (w 0x23ac3a989f10c36 0x12dc41a80151062 0x7ec41684170422 0x18d62588a88882f))))) (q (q (q (q (w 0x18d440c85cf0c5d 0x2a1439387530b6e 0x8441ca883911d6 0x20d441b8599082e) (w 0x27c42a4855f03f6 0x105c5c180151062 0xd6458f88288b9f 0x15fc2cb873d06a2)) (q (w 0x2a144f1871b13f2 0x20cc286893f14de 0x20e424888310b9e 0x8440fd8835072a) (w 0x2b0a0fdc4171706 0x10444ee4211881e 0x173e0d384fa882f 0x105a31ac9f915bd))) (q (q (w 0xe0c23744178ece 0xe0c234446f825a 0x17f454c46cb825a 0x171c14b87748db3) (w 0x1b2a39ec3df07d6 0x28f436346cb8852 0x10bc2f647678aca 0x28f628a82e293bb)) (q (w 0x1292542c2970b95 0x2b82544c3c7077a 0x14ec41b85e70b32 0xe0c5278b710abe) (w 0x11a425888350a92 0x2b0e1e0834e9533 0x173a564c3611576 0x173e184879508fa)))) (q (q (q (w 0x1d7a546c4b11519 0x12f45814adf87d2 0x24341f989350dbe 0x17aa570c3e906b2) (w 0x2e025a9c5fd055e 0x2c9c2dd84bf1616 0x166456f8ae107e6 0x23ac39386f107d2)) (q (w 0x2c2e48686df126a 0x274a5accb271605 0x1d4c27a862f07be 0x23ac4e9c4b70de2) (w 0x20dc2af817d0bde 0x20b425b801507e6 0x20d42cb8b0896e3 0x1bac1f48adf0b6e))) (q (q (w 0x23ac48688370e4e 0x7ec00a85490abe 0xf5a5bcc82d096e 0x32c57983e506e2) (w 0x20642cd891f087a 0x165c5848835072a 0x1bac30d85ef0c5e 0x23ac4868753126a)) (q (w 0x7ec2e68827105e 0x2dc441684b7002a 0x2d0440c4b7196f2 0x208a5a0c8350a2e) (w 0x3c4170c2e10d52 0xbcc2f5846f0546 0xc2c588446f83f6 0x91c4124b119562)))))) (q (q (q (q (q (w 0x2df658888258b22 0x11bc204849b071e 0xb9c27c88350b2e 0x20dc2b883e915be) (w 0x1bc4414882d096e 0x243437588eb0e4e 0x284c30f854916e2 0x2df427c42e7802a)) (q (w 0x16342858533079e 0x2a4204849b071e 0xb9c2b48b41025a 0x540fd861f1426) (w 0x23ac378882d096e 0x24fc4f1890d0dd6 0x2a62a48b711066 0xfa42de833309f1))) (q (q (w 0x10242ef8b0685cf 0x293a2b8c12d08df 0x20d440c8b078812 0xb9c41b85690ae2) (w 0x2a42f7862f0b2e 0x20b425b801503f6 0x1d4c39386f11052 0x2dc448686eb11d6)) (q (w 0x1bac23740a98a92 0x166441a8597121a 0x23ac3a985ef0c5e 0x11be0fd882d096e) (w 0x2bcc06680c70d51 0x20945a64b41887a 0xdbc5a0849b071e 0x2a6c411846f025a)))) (q (q (q (w 0x16642ce84f9106a 0x209c41783e907e6 0x17f448686eb0b9a 0x18bc2cb862305e6) (w 0x7ec054861b0bde 0x20b425b80150de2 0x2ce2237c8eb0ea6 0x7ec25b8571164a)) (q (w 0x10f41b88af2904b 0x2c3259cc4f507ae 0xfac2e587750456 0x32c59c8b0d87be) (w 0xe5440c859b123e 0x11bc41b8825106a 0x17bc2fe862f0b2e 0x1bac054861b0c46))) (q (q (w 0x1a7c3788753126a 0x209c41788eb121a 0x12dc00a81fb0b9a 0xe4436a40a9905a) (w 0x117c24d847908ea 0x14442f387030812 0x11be28585cd0aee 0xf84027801d12a9)) (q (w 0xf74205841307ca 0xe5440c86db123e 0x24343758935096e 0x15a42b84b3986b2) (w 0x15c417388368ae3 0x11bc2f7862f0b2e 0x14cc29b8b39106a 0x1b7c37589e306b2))))) (q (q (q (q (w 0x20cc37887270ea6 0x2de4475890d127e 0x1fcc413882f0a92 0x20b425b801503f6) (w 0x11be30d801485cf 0x1444299854f1545 0x2c9c23c86d50e06 0x20dc1f483f30b3a)) (q (w 0x209c4178623104a 0x1a7c00a85cd0fe6 0x15dc49f89e30de2 0x7ec584883306b2) (w 0x11bc2f7862f0b2e 0x12dc475875305ce 0x15c648686eb105a 0x274c2e18457152d))) (q (q (w 0x12dc3a9862f0b2e 0xe5440c8599106e 0x17bc3178571106a 0x24343a9893508de) (w 0xb9c41684b711d6 0x1b2c54c40a98152 0x200a173c42915d2 0x1f5c24281f9170e)) (q (w 0x1e5416b82d907c2 0x208c27b84f9023a 0x260c5a3836f1066 0x4b459f8a9b0d56) (w 0x1fcc413882f0d6e 0x25ac574893f0c86 0xbcc214846d01e2 0x2a441582e70c46)))) (q (q (q (w 0x7ec41688eb0de2 0xa8c170412d802a 0x20dc56485170bda 0x18bc09688350b32) (w 0x188c2f785fb05e6 0x11b407882e70c36 0x20c4574842908d2 0x2a4415882d002a)) (q (w 0x4b6475875303f6 0x2ccc1ac89ad1695 0x15242af85691066 0xd643b3883285c3) (w 0x11e435786c1073a 0xfa41f98b51164e 0x20bc2bb82e1106e 0x20ac4168015104e))) (q (q (w 0x1c9c37881fb0152 0x278c486893511d6 0x15240968829127e 0x208c0f8864085cf) (w 0xeb435a87950612 0xd3c23c847508fa 0x179c204842508be 0x209c41788310c3e)) (q (w 0x20ac41680150fe6 0x11be1ac81fb0152 0x165c2bc873d07ad 0x17bc2fe862f1562) (w 0xd64299853708de 0x15ac2b488330a2e 0x20d456f88370abe 0x7ec00a854905ce))))))) (q (q (q (q (q (q (w 0x23ac3a98727105a 0x278c48686df126a 0xb9e0968829127e 0x15c61a8835916cd) (w 0x17bc317859d0d79 0xfcc59384790c36 0x54413882f07d2 0x1d4c37880a9105a)) (q (w 0x15dc486893511d6 0x4b441482e70ae2 0x1b3458846ab83f6 0xf7c11584f907ae) (w 0x18bc2cb85c30b8a 0x20dc30d86230bde 0x20b400a85710d56 0x23ac3a986f103f6))) (q (q (w 0x4b4414890d126a 0x27cc317412d85ce 0x23ac3a980150b32 0x4b6096883505ce) (w 0x165c5868b2509f1 0x188c2f785fd0c5e 0xb9c09688370c36 0x7ec47586f10ea6)) (q (w 0x2b82096c82d002a 0x20d43b3883316d2 0x209c41785af15be 0x1c9c41685cd0fe6) (w 0x20a4486893511d6 0x5409684b115d2 0x15240fd80a91056 0x1f5c0d58ad285cf)))) (q (q (q (w 0xf341fc8775010a 0xf6c23e838f0f2a 0x1fcc4138b0307ae 0x1edc03a84bd0b9a) (w 0x17f455885a7105a 0x14dc23785fb069e 0xb8428b854906b2 0x157c419893f13c6)) (q (w 0x12c457488290ad6 0x243449a86df025a 0x15a40fd80a91056 0x20c400a82e7106e) (w 0xf942778afa8357 0x157c41983590356 0x209c41782e7106e 0x12f448686df0b9a))) (q (q (w 0x2ba4414882d097e 0x20ac00a812d0962 0x1aba0d5c1fb0152 0xe7458e86c108f2) (w 0x209c41785770ae2 0x87c32042e18b9a 0x2c2c1bc85bb0d6a 0xb8441a8adf0b32)) (q (w 0x1fcc413882f07d2 0x23ac39385cd0c12 0x12f448686df126a 0x2ba4414882d097e) (w 0x20ac00a812d0962 0xb9e0d581fb0152 0x15c417084ef1639 0xee42e142e18b9a))))) (q (q (q (q (w 0x177c2528a291512 0x2d3441981dd16de 0x209c5ac84fb06b2 0x17f441585cd0fe6) (w 0x41c154446f8b9e 0x190410a82d505b2 0x13c435a868f066e 0x173c411846f08f2)) (q (w 0x17343f98827105e 0x190c47586f10d3e 0x188c179861b127e 0x6ac17082e7106e) (w 0x12fc2588ae91052 0x243449a86df097a 0x2a400a882b025a 0x170a170c1fb105a))) (q (q (w 0x1b4c57a8359145a 0xf7c1f284ef0682 0x6ac173883705c2 0x12f425f8ae91052) (w 0x4b436f871b0962 0x209c417890d14de 0x2a4415882d0b9a 0x1c405a40a983f6)) (q (w 0x2ac43db8043036e 0x4b613e830d1192 0x170c2e485a30e45 0x141c56884d48357) (w 0x20742f342e189fe 0x1c9c17085bc85cf 0xd0c5c1849111d6 0x2a418e83870a92)))) (q (q (q (w 0x2d8c41542e183f6 0x2a418e838705c2 0x6ec26a42e183f6 0x1eda1a0c4ff0a0e) (w 0xfb43ba85070376 0xc741c382e108df 0x11a2170c1fb0152 0x29f22e7c343162e)) (q (w 0x173c18e46ab8a2a 0x23ac3a9862f0b2e 0x173e05481fb0bde 0x1dd40cb81af119d) (w 0x13fc1a0850709aa 0xd0c5c185cf0702 0x1d4c3178599106a 0xb8430d85ef11d6))) (q (q (w 0x5405481fb063a 0x119407b863c8683 0x14443ca8a250e06 0x14dc299812d003a) (w 0x1fcc413882f0b7a 0xcda096c07b06de 0x297c54745cf832e 0x4b42d985cf0a0e)) (q (w 0x15c41eb83db072e 0x2c2441983411052 0x165c2ce8599106a 0x1b7c37589e30c5e) (w 0x1a7c3938753126a 0x20ac475890d127e 0x186c2fe85ef0b9a 0xc74170862305e6)))))) (q (q (q (q (q (w 0x4b600a81fb0152 0x19921a0cb6115d1 0x20cc28885330a9e 0xe3c36086c70d62) (w 0x20a42b883d7073a 0x16742cc88350682 0x1d4c49a89e30c5e 0x1244475890d127e)) (q (w 0x17343f9882f025a 0xb8430d85ef0b5e 0x4b600a81fb0152 0x2a409683df08dd) (w 0xb860cb8a42825b 0x188c2fe81ab14ed 0x20dc4fc85690c36 0xd0c5c18831025a))) (q (q (w 0x5405481fb063a 0x7ec4f5831c825b 0xff417041ab8152 0x23ac34f84ff0a06) (w 0x12c40d5862305e6 0x7ec054831d025a 0x12c45aa8837002a 0x94200ac0a9025a)) (q (w 0x198c34240a984ae 0x2c8c255412d851a 0x38e07180dc8357 0x14d20fdc2890c81) (w 0x632170c55303e2 0x1cfc2fc4341821a 0x11b2237c4450daa 0x179a2b8c42d023e)))) (q (q (q (w 0x198e21085cf8bf6 0x170a237c46f0c5d 0x10b42364685877a 0x1ade2af8a3c8d63) (w 0x1b1e31c80c90c65 0x1dca365c22b0b91 0x1a1453b46cd877a 0x1b3636689ec8d0b)) (q (w 0xa9a391c3bb13dd 0x1d14308473d8d16 0x159c18686228e7f 0x185c2da83368ecf) (w 0x24ac46f869f09f6 0x1dce486893f11d6 0x11823bac4d30b79 0x5340ca47f38822))) (q (q (w 0x2096208845e903b 0x2664416c3e90b79 0x20c628a872a905f 0x20ce30381e30b59) (w 0x20d601880d50399 0x233e31c8675047d 0x16524c1c30310a5 0xe5424f49ad8a2a)) (q (w 0x28b6246885293a7 0x290e2aa85571545 0x18e2322c64513c1 0x51c31e4a5f84fe) (w 0x132c1a74a8f828a 0x9fc0ea4a97899a 0x3c00687f89533 0x13343dc4a9b9092))))) (q (q (q (q (w 0x236646c875a9563 0x1f6254dc0091535 0x3642524ac98656 0x3f44a64ad18956) (w 0x2b4e100853e929b 0xea2570c3950b09 0x2a6a574c58f077a 0x14545674a9b9092)) (q (w 0x246c4ee4acf95da 0x17f42f449dd8ff2 0x182c3174afb855e 0x29ae5358a2e9613) (w 0x27c257bcaf70c35 0x165c2dd47578eae 0x175c34982d89617 0x188c2f782f30d27))) (q (q (w 0x20d42384b0d8c36 0x271429c4b1188d2 0x1a0c13749c585b2 0x2c5e1dc84048d07) (w 0x7424a2c945066d 0x111c5614b1d81a6 0xae2561c4af0956 0x17b42f38b258582)) (q (w 0x2ce621485ec9667 0x10a42f382c10bd9 0x2cfc15c85ec967f 0xbdc4a24b418852) (w 0x151c114820c928b 0x6944714b478a7a 0xb6403d8ab6969b 0xbc48a4ab784de)))) (q (q (q (w 0x2674192885a96ab 0x2d661e385ac933b 0x2a62ca80a90b19 0xd3a4cec4dd1339) (w 0x7bc4d94b6186c2 0x14342eb4b6383ee 0x2da62cb859096cf 0x18e25b8c997116d)) (q (w 0x1cd42ed4b798cea 0x1cd6324826a8bb7 0x26ca3b2c2830ec9 0x11c219fc33f0a3e) (w 0xbc2a34b7d8706 0x17c4309402d805a 0x2e0e5be834e9703 0x226a5c2c4470869))) (q (q (w 0x157c29f4b8783ea 0x28ee1ef8a3a9713 0x16525c5c5690b85 0x1dba5c6c58f077a) (w 0x525c7c087012a 0xfb42de4b9192fa 0x2e5604a89949727 0x1dfa5c3cb871089)) (q (w 0xa0c46e4b9787da 0xe7c26184aa9733 0x2e762d1858e9737 0xea4002836b168d) (w 0xd3c33184250646 0x16545c68b9d13ee 0xafc3ea8709048e 0x186c2948a130c3e)))))))) (q (q (q (q (q (q (q (w 0x198e2f485e701b6 0x1fa43f18359126d 0x245a49bc7df0fda 0x23725cfc197017e) (w 0x28c4eb803701e2 0x2e864a182f3171e 0x16e442783411105 0x1a7c35186571332)) (q (w 0x4344a94ba3866e 0x2e8c141884f1106 0xbcc5d080b900f6 0x2e7c3b189431722) (w 0xc8c27f81d1126e 0xb9c25183a5064a 0x179c06d87090546 0x1d8e2cb838f0bd2))) (q (q (w 0x26745cf89d711b9 0x1f8451187e2926f 0x267400a8b8f126e 0x3c40998507017e) (w 0xc941918b7d061e 0x10a41c3838b05e6 0xe0c1c583870ec6 0x96c33183450aca)) (q (w 0x16542c7838f04ba 0x91c5ce85490812 0x187c15f87d50e12 0x36c30d85291426) (w 0x135215fc5e90bce 0x198e27f850702d6 0x1c023b1c3e907b1 0x24de459800d0012)))) (q (q (q (w 0x217c00680090ff9 0xd643f449d7801e 0x2400686fc973f 0x24041ec4ba18fce) (w 0x1f9c0078ba09747 0x17a451a86e69743 0x2e9e1e189ae974b 0xdaa5d4c5c50b92)) (q (w 0x14542a34bab8dca 0x2ebe28a853e975b 0x10ca5d8c3510a8d 0xfc09c4bb3888e) (w 0x2ed61a48404807f 0xf625dbc9f90b91 0x1c140f44bb992e2 0xe541eb4bbb8c82))) (q (q (w 0x2efe1ca83d8977b 0x126c1a88ac70dd1 0x140c50084d4958f 0x2f0e286884a9783) (w 0x2f161cb83911449 0x2f1e1a1834509a9 0x16643f54bc98a06 0x11b44b581269797)) (q (w 0xfdc1fe834e979b 0x2f3e12b8ba087ef 0x16dc10e83b3140d 0x141a10ec5b90c5e) (w 0x2f460cb8a0787be 0x13fa5dac3451769 0x152c2dc4bd3941a 0x26425ebc28317ab))))) (q (q (q (q (w 0x15b429f853d0702 0xa5c14c8ba097b3 0x2f76021813897b7 0x28161a289f91409) (w 0xf6c1bd80190071 0x661f580ad09f6 0x59a01cc55f0b89 0xffc1a7437b80d2)) (q (w 0x2f860ad84a897bf 0x10dc58f800706d9 0x2a2e2cc8a8a963f 0x17a45f1c2dd0c3d) (w 0xafa5f2c587057e 0x1f6a554c5151552 0x12dc3f04be78642 0xae400580a897d3))) (q (q (w 0x14fa5f5c2030402 0x5ec3d84bed8ace 0x158c5f5853e97df 0x2b3c12b8a951742) (w 0x2fae28a8aed0b2a 0x1f6a5f8c46d06d5 0x1c2194bf3862e 0x10b437e4bf586d6)) (q (w 0xe7c5fa4bf786ce 0x10bc37e4bf9869e 0x2fe41a183650d66 0x2fcc2f68a3517ee) (w 0x14543f3858b00d6 0x10bc1d286fc97e7 0x1a041374b5b96b6 0xd945ad8a6c8d03)))) (q (q (q (w 0x2e343f3834506c2 0x2fc25fdc51517e6 0x15d25f8c00701a6 0x1d2438381dd173a) (w 0x17fc5f886fd06ce 0x163c1d284250bce 0x2e345fd834f146a 0x2fc628a87e717e6)) (q (w 0x10842f3845117dd 0x1402f806906d6 0xd3c5068bf10752 0x1f9c5f98b8d17f6) (w 0x17fc5f54bef8a2a 0xd2451a84210bce 0x93c3ed4beb8a2a 0x2fc628a8bef0b2a))) (q (q (w 0xd9c5fb8beb14d9 0x2fae5f785150fce 0x2fce28a8bf514d9 0x1d245fac2af0fb5) (w 0xd242ca8aed04ae 0xdac5f98515146a 0x2fbc3f38bf117d6 0x179c2ff874897e7)) (q (w 0x1aba5fdc349084a 0x117c360847708fe 0x1c9c4b8894f073a 0x2e43b783ed0b6e) (w 0x15d4536822f0812 0x2d2c1e583c30fda 0xa45fd834f075a 0x1c1c1b58549005a)))))) (q (q (q (q (q (w 0x1f743f387df1286 0x1fc41a885770fca 0x165457682570b2e 0x2fcc248851517de) (w 0x277c0338bea8797 0x2fbc2ca8bf30796 0x10bc53643cb8a2a 0x1b0624089508d5f)) (q (w 0x1f6410383210151 0x4f43c8848112a2 0x1b9c2048835019e 0x1abc17385ef14da) (w 0x1f7c4a18bf10dfa 0xd841b283850dca 0x1fc45f783cb068a 0x2e8209ec5150fce))) (q (q (w 0x165412b83cb94ea 0xd0c1b28b5b15da 0x4f42fe85fb0a2a 0x2bb42b38bce8d5f) (w 0xd3c5fc8707171a 0x14543f38bf70d5e 0x1abe09e85fd0bf6 0xd41008a9504a1)) (q (w 0x14545d085670a7e 0x91c3ed46e7827a 0x1f9c1a78b8d0dce 0x17b409e85fd0bf6) (w 0x246c3ed46e78a2a 0x1abc2f686e706ca 0xaac15f46af8a2a 0x254628a86e78bd2)))) (q (q (q (w 0x17a406d8be30571 0xafa5e7c5150bce 0x17a44a88bcf0566 0x1abe09e85150d5e) (w 0x9242c78be50b29 0x254628a813d0d5e 0x159437282df0c45 0x2e344a885fb069e)) (q (w 0xaac5558ba10492 0x145409e86af0fce 0x2aae1918b7292a3 0x2a545c6834f0aca) (w 0x1f9c2fd85fd0572 0x1abc00580050a2a 0x254415f8951027a 0x2d6a4a8c13d0a2a))) (q (q (w 0x16545c6834f06c2 0x17b435780050fce 0x2a5628a8951146a 0xf2a5adc4ff1339) (w 0x17a42fe8a950492 0x145409e86af12a2 0x16842b0834e827b 0x15d41a18ace8797)) (q (w 0x28d42fe86af8796 0x2d1c5d082ab0bd2 0x1ac126824915da 0x151c11487e7000a) (w 0x254609e88e50a2a 0x94406d82090df9 0x17f457d85e70bd2 0x1bf41048250952b))))) (q (q (q (q (w 0x179c2f480db055e 0xabc2ff86ae855f 0x95c2c58ba1152a 0x14542a382290fce) (w 0x1abe4a8813d11ca 0x9425b9c6890c71 0x9aa5e7c2070642 0x314154868914be)) (q (w 0x192434d82d905aa 0x1f4c17c86130e9a 0x15242e687d70fca 0x17bc11c81eb11ca) (w 0xabc5e787d90fe2 0x151c4a881e3152a 0xabe4898515027a 0x10cc0038be7168d))) (q (q (w 0xabc5d082430892 0x4f42a388e50452 0x1d5437e474d8a2a 0x1d32489c0db0eab) (w 0x15941a7839f1622 0x244c2f48a350c0e 0x1abc57689510fce 0x8a41578ba1048e)) (q (w 0x4f447285150a8e 0x1c15a8b468d5f 0x17b23a6c5470eaa 0x90c123874d0d5e) (w 0x8a44a882af1742 0x4f447285150a8e 0x81c19182b88487 0xa144cf420783c6)))) (q (q (q (w 0x272405c876f171e 0x7ac47285490e9a 0x163c2cb813d0a8e 0xabe3eb85150486) (w 0x14411f82fb16f1 0x1a6c135826f05aa 0xa142dc87310c92 0x2d1c01680b90ede)) (q (w 0x1f5c15782b30fb2 0x181c2f482a3040e 0x15d41a283870716 0x15dc3f287d30fe2) (w 0x151c11481eb0a92 0x1fb42cb813d11ca 0x16b412e825b03c6 0x1454121858f171a))) (q (q (w 0xd3c2fd82be805b 0x2e3409e88e50aca 0x81e3f385150486 0x28d410382b30fb5) (w 0x1f9c0168565069e 0x90c5c6813d11ca 0x2fd451a402d8a2a 0xb45ce83cb1742)) (q (w 0x23942a382290fce 0x1454121858f027a 0x2e841588a34805b 0x8a43f38b9d0796) (w 0x163c09e88e50a8e 0x81e01685150486 0xabe1a285fb1061 0x29b41e5c565069d))))))) (q (q (q (q (q (q (w 0x1f9c06d85e7055e 0x90c5c6813d11ca 0xb6103802d0a2a 0x28d41a785651065) (w 0x2e34103802d0bd2 0x4f447282430b1e 0x11c2016c7e70a2a 0xbdc55040db85de)) (q (w 0x23e451b413d834e 0x12043cc42078a1a 0x12043cb424390d2 0xe1c2ba42af90a6) (w 0x11ec24087a08d5f 0x1ebc23e88a28e63 0x12343ce474d8e62 0xd6429b475590f2))) (q (q (w 0x1d343aa88868faf 0x11a41c18a4e8e9b 0x23e62008b8e9067 0x179c06982eb1649) (w 0x244e51a842108da 0x2ea24a8c02d0fdd 0xe0c311499f8ad6 0xd4c5b54a9588d2)) (q (w 0x1f8a588c5210672 0x245e48b876f0352 0x20b2592c3e9109d 0x1972416c8eb0e4e) (w 0x1314281482f905e 0x2f8e072814096d7 0x2f8a5f2c0950319 0x1cc43aa4be78616)))) (q (q (q (w 0x1d5600787d48e63 0x1b6a3eac4e10fe5 0x13ac53346db89c6 0x136e26d8b268fe7) (w 0x2dda3aec3470eb9 0x13a41a04a6789d2 0x2c9e26f890c8683 0x29b219fc1cb067d)) (q (w 0xcf45794a6d9312 0x105e271841695e7 0x2c424cfc1dd133d 0x139c58c4b1186b2) (w 0x2a8e2918aa29633 0x2d8a521c5211485 0x14845154b63838a 0x13a6274894c9457))) (q (q (w 0x1d42178cbcf05e1 0x13ac361475189d6 0x6626e80188d87 0x28e05180050149) (w 0x1d8a052c4e11049 0x137452644e189ba 0xfce26e83f28ec7 0x275a40cc4e31031)) (q (w 0x181c2f4482590be 0x12c4254494d946a 0x239428a86f293af 0x293628685348de7) (w 0x14424d7c343135d 0x14ac3594b778e0a 0x2fae293834b179f 0x2fbe294852b0b89))))) (q (q (q (q (w 0x15d22b9c9af0ae5 0x9424d7c53f0dca 0x2fc62c7858d00d6 0x16b25f9c9ab0ab5) (w 0x1d0a5fac58f171a 0x22dc004800d001e 0x2eae5d5854697ef 0x49a5fcc5f11109)) (q (w 0xe2c0244bfb81a2 0x2ffe20885d697fb 0x300645b85f11165 0x3c3a185f1126d) (w 0x1d0e6008009001a 0x24006800f03a5 0x3c0e64c018a4e 0x112622486049807))) (q (q (w 0x2102602c5f110a5 0x11343ab42af855e 0x30262a58612980f 0x25aa605c4290bcd) (w 0x3e431f4c0d8852 0x303e0ad84aa81f3 0x304605e80411741 0x188a609c3a50df1)) (q (w 0xa143b74c15870e 0x15ce2b98ba8982f 0x14e24ebc40913ad 0xd645814c1986b2) (w 0x1fbc01687ea9607 0xc141838c00805b 0x243449a83dc860f 0x3076262878e9837)))) (q (q (q (w 0x1e4460fc3250f31 0x240e74c2189d6 0x157c5b74c23801e 0x2b7656e855c984b) (w 0x25aa613c3951111 0x3ec3ce49ef93de 0x7d41504c29821a 0x1e642468a1c8543)) (q (w 0x202a615c99d10b6 0x30b6006800f0012 0x215a5dec4e31779 0x30be3cc87db01fa) (w 0x30a43cb80fd1081 0x7d407d87a69863 0x2efe5df884c9867 0x30b261ac00d0021))) (q (q (w 0x2437f4c2d9132 0x30de453800d001e 0x18c249bc00f126d 0x7d445e47358e6a) (w 0xe0c4634c3990a6 0x30f61c088c69877 0x2834463853b1065 0x12a44f48c3b069e)) (q (w 0x2544744c3b8852 0x43416c48e98ec6 0x9ac02889b2987f 0x2c742364c4184de) (w 0x14d42f789fe9887 0x190c4f18613123a 0x2543f149ff91be 0x311e11c826a988b)))))) (q (q (q (q (q (w 0x31260898119039d 0x141858305024d 0x2544c54c4b8016 0x5cc03984ce989b) (w 0xde42ac4c4f82ee 0xa0404188dc98a3 0x14b4294861a98a7 0x315e115829c98ab)) (q (w 0xa7262cc00b0571 0x8b605d80b7045a 0x316e3d3819b0fd1 0x17aa62ec2f91541) (w 0x34c23642b38566 0x31861ac83da98bf 0x2472631c0830fbd 0x12f436a4c658d36))) (q (q (w 0x31a6028823e98cf 0x31ae25f84bd0d69 0x9ba636c3a50b29 0x298a634c26b18d2) (w 0x12fc6334a638912 0x31be141882898cf 0x1c1a5ddc5f11775 0x7f2638c53d0702)) (q (w 0x2c2427a4c738042 0x31d606282a89613 0x24a263bc4a510ed 0x32c5794c7982a6) (w 0x184c31485b898f7 0x31fe0ab81d298fb 0x2dba640c71d0b01 0x10f420d4c838446)))) (q (q (q (w 0x18762af861c990b 0x2fb2643c3e911e9 0x19942cf4bed8402 0x20ee042883a8b3f) (w 0x2ea601c82571751 0x31da644c1b90a05 0x164263bc4b1096e 0x1422645c5a1073e)) (q (w 0x132c1fb4c8d8962 0x1efc647c5070a06 0x17bc0be4c918ef6 0x67c64888789927) (w 0x324643e81970346 0x32562f68a350865 0x141a64bca6513f1 0x4243194c9987ee))) (q (q (w 0x1fce3f9877a9937 0x3276186856b0c45 0x142264fc7050a1d 0x17bc40945098802) (w 0x32862b48bb69027 0x1572651c401154d 0x329629a853906e6 0x141a653c51105c1)) (q (w 0x237c4db4ca98802 0xbec0f682d4936f 0x326e0818c9a9957 0x18f2656c48909e9) (w 0x141a657c08f0112 0x6d42844cb1832e 0x32d60cb85029967 0x1f7a65bc401153d))))) (q (q (q (q (w 0x243c1364cb99862 0x32f628a8baa9977 0x32fe12a825b0b21 0x171c2e485a713a1) (w 0x27461fc8bde8b4f 0xa5c3344bdf8b4e 0x1c405d4cc18532 0x331628685dc9987)) (q (w 0x1722663c0870ef5 0x5e2664c56107fe 0xbcc3114ccb836e 0x333e38b8ca4999b) (w 0x131454f4cd18c82 0x334e0dd8506953f 0x1ffe2a587ff17a9 0x141a66ac1bd0a05))) (q (q (w 0x9b266bc4cb13f2 0xbe43dc4cd9810e 0x295e52b82a899b7 0x272a66ec4b71129) (w 0xd442a24cdf8502 0x18dc329814a99c3 0x634487827099c7 0x339631e8a98921f)) (q (w 0x339e54d856b109d 0x295e0e480c914ad 0xcda674c3b50c5d 0x5ea675c2f5050e) (w 0x16942c84ced80ba 0x33be2ef861e8b4b 0x338a678c3591385 0xe2679c08b0122)))) (q (q (q (w 0x179415f4cf58b0e 0xf944ae4cf78bc6 0x16924aec35308f2 0xfa43c445a5848e) (w 0x159c2a24cf987d6 0x33f60478a8e99f7 0x1f6267fc073069d 0x260c3cb4d01812a)) (q (w 0x7ac6704983937a 0x33864028ce2937b 0x115461881010f21 0x34161238b9c9a07) (w 0x2f92683c2f31625 0x3461140fd81fa 0x3426185861e9847 0x16f2685c10d109d))) (q (q (w 0x7d44ab4d0d9472 0xa5c14c875492af 0x7d41ac82069a1f 0x24de45989369a23) (w 0x344e3c682f90eed 0x1d8a525c2831495 0x1d8a269ca4b09a6 0x34561f487758eea)) (q (w 0x1df248fc395123d 0x24b44854d17896e 0x2064439492d8ec6 0x3182439c33d10da) (w 0x1842340c1f50d02 0x188a68cc5250a42 0x4344214d1b8abe 0x5144aa4d1d90ee))))))))) (q (q (q (q (q (q (q (q (w 0x18bc1da8ae29a3f 0x330e14b8cc295c7 0x2da63cc15718f1 0x19046354d2187be) (w 0x240078c349a47 0x34961608754986b 0x131e26380e702e9 0x32ba09bc0e5026d)) (q (w 0x326c52f4d278192 0x34ae072813a9a53 0x202a696c28318b9 0xb6a697c15702a6) (w 0x1bc05b46958d2a 0x2ec62858bb09a63 0x1c412385a304bd 0x18dc32981489a67))) (q (q (w 0x1db231bc0cb0293 0xf9465646538352 0x127c108849c995b 0xc2c2fe861e8423) (w 0x1f5e0fa87d69a6b 0x34de17c847b0c2d 0x1f4269cc66b14bd 0xbe45fb4cdb99b6)) (q (w 0x3c3964d3b9536 0x24f269ec00d0012 0x34fe445880510da 0x1bda6a0c25b0169) (w 0x10344aa4d43962e 0x51c1cd84a09a8b 0x95612a8c228737 0x7d45264d47845e)))) (q (q (q (w 0x219460488689a93 0x8344d74d4b90c2 0x305e60b87ec9a9b 0x20623aac7551929) (w 0x2543ed4d4f8812 0x8e42cb89089aa3 0x354e1d281d69213 0x35560d181a70f21)) (q (w 0x1d560078c010ea9 0x3c0068009100d 0x355e1ac88ba900f 0x21a2403c88d100d) (w 0x1e0c61a448d891a 0x12362468798986b 0x9ba6acc0870ef9 0x224c3be8d59050a))) (q (q (w 0x5e422780ec9ab7 0xd6427440ed82e6 0xf04267444f812a 0x9c402a818a89d3) (w 0x243431886470c92 0xfac5dc4d5d8112 0x93c2ca4bb98de2 0x340048c029abf)) (q (w 0x35861f487ec9807 0x28e61428a391725 0x34326b1c7270b79 0x16645384d0d8a96) (w 0x80c117853e9acb 0x34f63e38d3c9acf 0xd241cf8acd1691 0x1e6423e88569ad3))))) (q (q (q (q (w 0x30ae61588689ad7 0x2d405d83890091 0x2ff611a8bfc9adb 0x340a61dc5291875) (w 0xd1c5024d038596 0x31862738c60940b 0x18d21cdc4e50735 0x13ac62644e58696)) (q (w 0x298e26e8a628c6b 0x264a626c2971a65 0xd1c1c9499397de 0xe4e2908bf2868f) (w 0x2eea4f3c1c713cd 0x148c2cf4bbb8396 0x2fce1a28ca08b3f 0x3f2650c1b7191d))) (q (q (w 0x21b467040fd89ce 0x314e0cf8c5299c3 0x23a226fc4df11cd 0x7942d348e789ba) (w 0x23a60f28bde8b4f 0x34425cac4eb1729 0x138c60d4bdf89ce 0x198627586609837)) (q (w 0x274a26ec4dd1959 0x14945dd49d389c6 0x23a614b88e89777 0x842656cb4b1ad1) (w 0x139c581421189c6 0x344612b8c229607 0x215a699c5991139 0xfb46304d698486)))) (q (q (q (w 0x215c23d885a9adf 0x1cf6001873c9ae3 0x2b522b9c5731325 0x30f4283499386a2) (w 0x10a45274d739792 0x876551821c9aeb 0x12926bbc38f00d9 0x26c41fb4d798852)) (q (w 0x2cf659e834e9363 0x30b26bdca0d14d9 0x2fde3348bf708f6 0x2fd26becd7110d1) (w 0x47c4b34d7f839e 0x360e141826a9b03 0x28726c2c1a70f31 0x1bc6654d878962))) (q (q (w 0x362e6918a1c9b13 0x16e442a87fb1545 0x1a7c485860f0602 0x122424188eb0e4e) (w 0x17c44334d8d8506 0x18b45eb88609b1f 0x2f5e4758a1d0e4e 0x20b26c8c3290fd1)) (q (w 0x68c6c8882d8a96 0xc8400a828317ae 0x2f5e1908865064e 0x13cc0d18d0d1b21) (w 0x2f5c00a8d8d0506 0xc8443283270642 0x11ec236885697af 0x20b6141882c9b1b)))))) (q (q (q (q (q (w 0x12326c8c3030629 0x9346364d938236 0x36560db817298db 0x1fa26cbc1a30f61) (w 0x68c37e4d998346 0x36766cb81531b37 0x2f5e5eb832110d1 0x24343758b2908d9)) (q (w 0xc52594caa501e2 0xa3c4034a339466 0x7240e585dc900f 0x33162088cc49b3f) (w 0x184418085511b15 0x24fc46f85f11436 0x368623d84d89b17 0x35441ee4da390ae))) (q (q (w 0x243449a8863072a 0x13646c9847106a2 0xc846d180150652 0x2a6419b4da3864e) (w 0xebc57186d50c1a 0x1a7c25b8a2311e6 0x122424188eb0ea6 0x364c6c684091b4b)) (q (w 0x21543fd84d91afa 0x15dc2d784ed10ba 0xc846d1801517ae 0x7444a64da3864e) (w 0x21620edc1d303b6 0x1c026d1c3211b46 0x1bfc0e1869d1b16 0xd3436641c38dde)))) (q (q (q (w 0x23d41ef8435068a 0xc0c31588ee886b 0x1a7608d8799143a 0x1a7453b85291705) (w 0x2c1d08435083e 0x23d41ef8bd71b46 0x7246c544358642 0xce443088671376)) (q (w 0x243436f885708be 0x1d1468c893f0e6e 0x10ac0e1469d91d6 0x12ac20484350d3a) (w 0xc8450e84b10952 0xd6443044359b46 0x12a4204845f0d3b 0x243450e86df0962))) (q (q (w 0xe940e146cd90ae 0x361c25484ab0856 0x368c19084350d9a 0x219c5b388628387) (w 0x24fc39b8d8f10c2 0x10246c98d8c886b 0x10d623d8857086a 0x12c43a98d8f0c5d)) (q (w 0x23ac2c684ab0b2e 0x360421a87fd074a 0x14640e1847b10ae 0x1de20e1cda30642) (w 0x1a7442b443587d6 0x11ec48686df08be 0x1024214832110ae 0x1a766d181c30952))))) (q (q (q (q (w 0x215c2148d9308d9 0x70c1908a1d08f6 0x70e34e84b11b46 0x1162b680450719) (w 0x56c0b181650e59 0x1a760ac87ba8adb 0x1a743fe81550f75 0x5560e18da30ada)) (q (w 0x35e06b80d90bd9 0x3660d481a70ed5 0x2fa40e1c9d30fd5 0x68c3ed456d8fc2) (w 0x55419483210d3b 0x365c0ab8d9c82ab 0x1bbe50684ce8d9b 0x351237fc1a30fcd))) (q (q (w 0x139c42b4b83882a 0x138c27587e089cf 0x351627587e69a33 0x25ac238841f1595) (w 0x361e27587e89597 0x1fb26c5c4eb0fb5 0xc846c54d8f89d6 0x152c47f4d938652)) (q (w 0x368e27586fc9b3b 0x2344393874518f9 0x36a62fd89f69b4f 0x36ae15a842d0bd9) (w 0x2d9a471c8e30ef1 0x23444d186c915de 0x2bbe39c850d0ea6 0x261a6d6c3a10949)))) (q (q (q (w 0x1c9c38c8a2f09d6 0x1faa4c3c5990b6e 0x13ac3f74daf89d6 0x268c2048b669b63) (w 0x16dc1c78727094a 0x16642a585f1130e 0x293a4c3cdb11b5e 0xd1c3ab8db3883e)) (q (w 0x13fc1ef89871302 0x363c6c38d45133a 0x2bbe2f88aee930f 0x192e317864b16cd) (w 0x101a225c44b0271 0x14ac2e14db5868e 0x5942554db78a52 0xc843dd43a18742))) (q (q (w 0x138e27188589b73 0x273a6ddc28304dd 0xe861d08da30856 0x16e24e7cdad1451) (w 0x36c2a24dad8506 0x1dba6dec56106c2 0xe942524dbf89d6 0x13ac3ec4dc19452)) (q (w 0x15242a044eb9b26 0xe841b3872a9b87 0x1cae6a289430686 0x14f24b6c96d1451) (w 0x1cac1a78361070e 0x35144ce89f91286 0xd9c01885468e57 0x36d41d08dc59336))))))) (q (q (q (q (q (q (w 0x27e428989870e56 0x250c4b6841f07ee 0x362c4ce8b5b1a8a 0x37040688da28743) (w 0x25ac236872b8952 0x26741fa89f9083e 0x1caa4c3cd451286 0x26744b5846d14d2)) (q (w 0xbe4275472b9286 0x2e6c18d85909b8f 0x37264ce83b9153a 0x7d430988df124d) (w 0x361c5c782850a96 0x20d4191854512fa 0xd3c56583870702 0x362c0238da31b92))) (q (q (w 0x36c44c085f11b8e 0x10ac4c38d8f09d6 0x1cac20f83f71b7e 0x2d6c6a289430742) (w 0xc6c6c54927933a 0xee454e8b9b0b22 0x107c1fb89271b6a 0x250c4ce89870e56)) (q (w 0xe861d08b5b1a8a 0x12a423680d11799 0xe8468c472b9b26 0x11b40898da28743) (w 0x12940348c0d0e56 0x250c1d084290952 0x1cae4b684fe8743 0x1caa493cd031971)))) (q (q (q (w 0x3462395c99d0852 0x192c6c343a18742 0x10242f785650b32 0x2a5430f86231b1e) (w 0x12c46e389810eba 0x25f61798db10742 0x237c16c8dc30c25 0x3c43ad87590d36)) (q (w 0xd846c784710e72 0xe84258899d140a 0x261e2f88daf09d6 0xe84261883314ed) (w 0x152453b4acb933a 0x2d9c4d187450c26 0x2bbc6c78acb0812 0x26742f884c30962))) (q (q (w 0x261c6d78d870742 0x130c6a284c1069e 0x362a565c99d0742 0x1dc05c829d0646) (w 0x364c0df830f03c6 0xe844ce84c50986 0x4cc09380050056 0x10ac32585ef0c3e)) (q (w 0x15bc2cc8d870812 0x15944198b7d0716 0x26043ae89f11b1e 0x12c46c985071596) (w 0x36bc4be85131b62 0x130c6a284c1069e 0x2b322b7c3a1133a 0x188c25185650a32))))) (q (q (q (q (w 0x371c4c0875d152a 0xe8426084c3069e 0xbcc2b78d45133a 0x9dc013820c8c97) (w 0x17242a2838d1322 0x2acc30940278ac2 0x268c34d874505b2 0x2b3428585d70e76)) (q (w 0x102425180f1004e 0x364c1b0846908e2 0x9f446c862e8e77 0x20cc59b898d0b2e) (w 0x23660cb846912d6 0x184c2a48b130b91 0x1d6c3ac86a711be 0x128c2c685970c5e))) (q (q (w 0x141c0cb84b111b2 0x13041a785f10e76 0x13ac4ce84c31a8a 0xc8c5c847598742) (w 0xd44150875b9b16 0x128c236846901e2 0x152c1d084eb159a 0x361c28c87591b1e)) (q (w 0x130c1a784eb0e76 0x192c2b78d450982 0x36c41d0899d0be2 0x14642518acc8543) (w 0x1d744f885651066 0x130c1a782a11302 0x35144ce83a10982 0x4cc5e642a18ade)))) (q (q (q (w 0x2ce453680d3152a 0xd3c6b9846d1b26 0x10a44c484c10986 0x15be4ce83a1098a) (w 0x3446d18c131b15 0x11b459b858713be 0xd842b78517181a 0x1304261834f118e)) (q (w 0x10a44c4899d0742 0x2944309464b8542 0x234434d874505ae 0x371c2a586c90e1e) (w 0x7d43ad473b89d6 0x260454a82f3138a 0x142c3258d8f0e76 0x13ac23680f10ade))) (q (q (w 0x231c1b08d8706a2 0xe8426084c3069e 0xa842148989133a 0x36c428989868543) (w 0x7ac28586928adf 0xe842b78545159a 0x17c4234840909d6 0x2b346d7456f9b62)) (q (w 0x15bc6c3851915de 0x3c44c084a305f2 0x12c4490834708d2 0x27e46c784eb1b62) (w 0x130c1a78381070e 0x35144ce83a10982 0x26241a744eb8542 0xa842758429187a)))))) (q (q (q (q (q (w 0x26741d084c10986 0x1c8c56642a19286 0x27da1d0ca0d14da 0x6e45e344eb980e) (w 0xa861508d188adf 0x24720c9c4ab0326 0xfb4322464b83ea 0x1e3c3e5828b169a)) (q (w 0xd3a322c7cd0eda 0x130c26084c50f8e 0x1b161a486c48d27 0x22ea39dc1a50ed9) (w 0x1ac2325c84f0c96 0x7646bf4759823a 0x7340eb89ae8eb7 0x250e0d787ba91b3))) (q (q (w 0xc944bec99d0542 0xd8c23549818542 0x1d6e0e9875a88d7 0x141a488c15f1221) (w 0x1da4c0c99d1302 0x1de05b80bd04b2 0x2ae24c3c3250541 0x192c41b498d8516)) (q (w 0x20de5b088c68c97 0x26463bb88ff109d 0x157c29f8223133d 0xcac150499f984a) (w 0x27c64c384e2938b 0x140a528c5031339 0xa844ce8ab38366 0x2b2e2108a4e9573)))) (q (q (q (w 0xc3c3114aef94ca 0x5f453a855f0c02 0x2cde54b85029627 0x13f44fc841f12d9) (w 0x1f344ce89f11302 0x1f1c4ce82a1035e 0x25b6150899d035e 0xfec5a6c9e50a05)) (q (w 0x1f325adc981133a 0x29445b0c99d098a 0x2d6e4b689f116b6 0x140c4ce84c50f8d) (w 0x27c44ce896d16b6 0x2d6e1c0846892db 0x364c322c9830c89 0xa840da81b3035e))) (q (q (w 0x2d9e4b685af133a 0xfdc1c08b3b0c89 0x267426084c513ca 0x27c44c082a11b26) (w 0x2d9c528896d0b5e 0x25b6192885e8c8b 0xd1a322c2a10c8a 0x31544c089e5187a)) (q (w 0x2c4c1a74a51933a 0x6442538a1f080e 0x26046c98a4f08da 0x140c0da8ab918aa) (w 0x6464ce82a114a2 0xd3c1dc81930a05 0xd1c0c8841f18aa 0x294439585131302))))) (q (q (q (q (w 0x6464ce864513e2 0x139a0c9c32510ad 0x279436241918322 0x6464c38190894f) (w 0x26044f28c3d09cd 0x302c5014645933a 0x191632285270a5a 0x267426089f916c1)) (q (w 0x9ac411472b9302 0xa7c11b81eb128a 0xb244e282491846 0xaf40758239039e) (w 0x10ac07881210b22 0x364c23489210946 0xe1c4fc81910542 0x1cec4f283890702))) (q (q (w 0x13144c084c107ee 0x26645858c21133a 0x1a7c351828b0cf6 0x1cac39d88e30eda) (w 0x30844c083df07ee 0x13146c983131306 0x1f1c4ce84c10c06 0x138c262864509ce)) (q (w 0x294427340eb933a 0x140a075c0eb09c6 0xc94075899d12fa 0xaf655c80eb8542) (w 0x2794293852b0b19 0xaf458089210946 0x2604150899d022e 0x3ba075c19101d6)))) (q (q (q (w 0x3be09c813f0586 0x261c4f880eb09cd 0x64639d878e81d7 0x21a2150c3bb074d) (w 0x644075883d18ba 0xac23842bd8502 0x67c3b64313805e 0x212407d87a4874f)) (q (w 0x1f8440c87ea89c7 0x3ec17b8a7a89cf 0x6ec3cc87790516 0x180e07581970372) (w 0x6ec5be883b0ef1 0x27e449985ab032e 0x217c54b87db0996 0x2e8c4f0464581d6))) (q (q (w 0x2544ab472b87da 0x3ac3f5884d1172 0x20ee0d1889c8e77 0x1faa471c1a30fc1) (w 0x514579497d9076 0x261e49c89d29303 0x28724cec19b0f1d 0x6bc49949c581d6)) (q (w 0x283426a49f1952e 0x280e3fa8515078e 0x16442e3856b16d9 0x2a741dd84e513da) (w 0x135427e81b50696 0x280c52784471782 0x2f3a272c32b178e 0xd1426744fd8a4e)))))))) (q (q (q (q (q (q (q (w 0x2ee427c4a1f8686 0x294607583eb010e 0x288a53dc5fd02f9 0x6943bf4ab98812) (w 0x293a06cc0d90f42 0x28644e94b0b9a9e 0x7d433f82709433 0x238c444467f81d6)) (q (w 0x14541e386ee96c3 0x168c5d046ef8fea 0x2d9e2e485c70ad6 0x133c5c8c447149d) (w 0x20861e088209737 0x13a25d1c50b1af5 0x27b2274cabb14ca 0x133c4f6c3c1078e))) (q (q (w 0x2f3e2b58a7e9773 0x2a2a603c9891679 0xfa41f98d650c16 0x2c1456743f381d6) (w 0x141a582c0eb1412 0xbb44a64c2187fa 0x16b4372847103c6 0x30963fa851506c2)) (q (w 0x32e617d81f105b1 0x133462a83cb0c35 0xf9457943cb8996 0x1ed268cc43d07c2) (w 0x31544fb47b581a6 0x186c29d85e693ef 0x2f2e5e587ec9a8b 0x11346bdcd4508d1)))) (q (q (q (w 0x3ac4794d7f888e 0x235618988d49b0f 0x2bc26c5c1971781 0x6ec6104af181d6) (w 0x34ce699889e9b1f 0x2cca6c9c395145d 0x48e3ac846d0246 0x2a9a3acc3811675)) (q (w 0x10240914aa787fa 0x24561b189148247 0x2fba6d1c0eb11d5 0x14a45b74daf84fa) (w 0x1f0a6d8c52703c2 0x34c2f64d979b2e 0x33226dac46d1666 0x44c09c4dbf852a))) (q (q (w 0x4945104dc381be 0x11c40188b469b8f 0x14546e4c3610dca 0x1fb436487e89b97) (w 0x353c4554dcd8fe2 0x260c19b49899312 0x2ac462e87d09a9f 0x208413e8dcf81d6)) (q (w 0x65c26a87bb0642 0x1de26e8c4d11782 0xcac1928015057a 0x171215ec0eb024e) (w 0x1b403c825d04b2 0xc8c18c83170146 0x100415e8b010f76 0x34c29d8a7705d6))))) (q (q (q (q (w 0x11b42348a4f163a 0x113450689ef0bd6 0x37441a68349088e 0x1e626882a1178e) (w 0x9763e682831b9d 0xc8c18e84d50642 0x134403c8bc70f76 0xaf64ce87b080f3)) (q (w 0x29aa175c8190f95 0x359440c871b0bde 0x1e24cec39514de 0x1ee203cc4d11b16) (w 0xacc0758cdb0d52 0x17ac07882a30f76 0x1e4223844d08da 0x2fac4f68a4080f3))) (q (q (w 0xc840cb825c8567 0xf1c1dd8969063a 0xacc2688bc709aa 0x1e45018b910f76) (w 0x280c5c88bc1178e 0x1e603c8bc709a2 0x358a12ec0eb1339 0x1df433d83ed050a)) (q (w 0xbaa159c8931ab6 0x2aec3e08a4f0812 0x12c45778c5513f2 0xbae5e384d100f2) (w 0x1eea4cec3230f75 0xe5439549ef864a 0x3ac3e587cd0eda 0x213a395c9d9171e)))) (q (q (q (w 0x2e62520c7ab05ee 0x1e3c04a80fb05ee 0x3ac3d887b90f9a 0x1eec39581bd0642) (w 0x2f1c4ce831d13de 0x1f04268819705d6 0x26760758a6e8e57 0x27be62a8d7f1b51)) (q (w 0xbac4f7872b1781 0xbae2688079178e 0x1f24395c0950cfd 0xc7418387b10f72) (w 0x177c65f82750c3e 0x16442c688210472 0x3154527872309ca 0x280c5c884d5078e))) (q (q (w 0x134403c8bc705d6 0x1e140fa8776860f 0x139648389f6863b 0x1c8c26a83c7060e) (w 0xbac5018a4f1722 0x1e65e3807918aa 0x1de442d839514a1 0xbae0758863002a)) (q (w 0x2f32183c3eb0e15 0x315427444d598be 0x241e19188588e17 0x27be07588f30fc5) (w 0x217a501c0fb1729 0x28141a78a518646 0x18da535c4cb099a 0x126c4e9804f0102)))))) (q (q (q (q (q (w 0x1bc44b8893907b2 0x3ac1ca83eb09f2 0xc1e07583068103 0xf84579814513a5) (w 0x206424184890dd6 0x3ac26c8b2711e6 0x18dc27488688c6f 0x12c422a832b0fb6)) (q (w 0x216c42e885f0b9a 0x1f6a274c86314d6 0x216c27481a30656 0x1dba274c07914d6) (w 0x1fac3ee87d30102 0x15b42418c7a94d7 0x15b63f887e509ce 0x13a6483832309d1))) (q (q (w 0x36c255dca05152d 0x1334502834f0642 0x2bfc40c4aef8996 0x2e664318c2b15ff) (w 0x28660758a190315 0x2f1e14b82991049 0x21a45cc86370fb5 0x21742e684b108aa)) (q (w 0x217c55d885b10c6 0x217c55d870b00f2 0x51c672463780f2 0x2e5450c80cb0212) (w 0x211404a8c5d1032 0x202444e88a30fc6 0x21be075889710de 0x29bc2b6c9750ad9)))) (q (q (q (w 0x27bc1f083e5143a 0x10244e049ef81d6 0x3ac1ca881907ba 0x2bce2418af29383) (w 0x205445488c11b4a 0x3c40c581451382 0xdd41f0892f0c8e 0x28dc4868b9510e6)) (q (w 0x173422a8a1d11e6 0x13da5ccc0eb012a 0x1bc424d83d91a32 0x197432b8975125e) (w 0x2b1a62fc0eb0cb2 0x3ac23684710812 0x11545cc89ee958f 0x5443785af0b9a))) (q (q (w 0x13a431b8aef064a 0x21be07584b100f2 0x29bc24483e10ad9 0x3ac3f88a1d11e6) (w 0x18dc190886e8adb 0x1e431b8aef0e16 0xf8469f463789d2 0x23cc13f84830912)) (q (w 0x22544218c5d143a 0x20ac42c832101d6 0x223455d88890e16 0x13a403c84b10c6e) (w 0x2bbc42f8aba8c6f 0x361457f87da90df 0x12c4431885b0346 0x25452a83dc9577))))) (q (q (q (q (w 0x24bc20483250fc6 0x22741ca8a371032 0x544378abb0962 0x740a44a5581d6) (w 0xd4416c804b07ba 0x11a407881131b36 0x1f746aa846d12d6 0x274c06580eb0fa6)) (q (w 0x25d4321892f0812 0x29bc49f8a371032 0x1fc43ec839505f2 0x2bbe07581a30fd6) (w 0x2aec2588a55064a 0x1e4274863710de 0x21bc31b8abb0642 0x238a52ac07909d2))) (q (q (w 0x21644448abb864a 0x18dc437870b14aa 0x218a274c07909d2 0x1c2e19186379032) (w 0x20ea437c8191139 0x12c4385483b9032 0x145c5068a6d0812 0x1e1a52ac4e90e17)) (q (w 0x544c18a331032 0x6e40dd819701d6 0xc844c48a971266 0x102452a863700f2) (w 0x13a428b8a0d14da 0x2e6443749898962 0x145c536840909ce 0x2bfe19280eb002a)))) (q (q (q (w 0xc9441dc83b09cd 0x295431b898915fe 0x16bc2588a6d0812 0x26262748517141a) (w 0x202322c32b0c89 0xa543bc81a9060e 0x1914267885b1042 0x1fec4318855072a)) (q (w 0x145c50680790962 0x314a040c32309d2 0x2b1c322c2f301e2 0x1f6c6a886230ef2) (w 0x141c4f885690376 0x217c2588a9713f2 0x48c5114a5581d6 0x216c43183950a2e))) (q (q (w 0x1fec69489568247 0x28640a3885510ba 0x3ac25881a310c6 0x2ab45e3882095ff) (w 0x317c5f28aff107a 0x68c50c82eb028a 0x216c09187db1aa2 0x541ca8a55099e)) (q (w 0x1154431885d10c2 0x283403c85cd0962 0x2044c484e90a2e 0x15a453b412381d6) (w 0x133462a8a9713f2 0x2956192812285d7 0x34a2437cb0710dd 0x22a4426873b00ae))))))) (q (q (q (q (w 0x288c24e8b95102a 0x293c20484e71032 0x3ac537887312ea 0x12c4075801510de) (w 0x1e44c482eb143e 0x29542748517141a 0x102441d40818102 0x287c2588081149e)) (q (w 0x283403c898905d6 0xc8452a84e90a2e 0x154c5b940818246 0x17a42f786130552) (w 0x247416c82a3018a 0xbe40fa87450c86 0xc8442188eb127e 0x173444a83231056))) (q (q (w 0x223c42c88051116 0x15ac403412381d6 0xf1c1e085c31042 0x40c0848ce2900f) (w 0x2546ae8b950316 0x191c19287e111c6 0x201443681f5121a 0x210a402c0eb10b2)) (q (w 0x201c41588050642 0x2bec17584cf1112 0x20442c888f0246 0x1e42748517141a) (w 0x18bc5228bba8103 0x266438e87531b26 0xe5424d86e91272 0x301a091c0eb0b32)))) (q (q (q (w 0x2b7a175c4cb099a 0x24ac39387531612 0xfa42cc871f0e32 0x2e8c6c944e981d6) (w 0x1024175885b09d2 0x218c43288690246 0x22da274c52f0962 0x48e45588af0246)) (q (w 0x9b40a18239063d 0xa0c4a08647031e 0x22fc51b890d012a 0x5419288190fd6) (w 0x3ac2f284090962 0xbac1b0847101e2 0xbae1918527152e 0xbac1918dc9152d))) (q (q (w 0x102429784b10246 0xc8426582eb14da 0xbae0a981d28247 0x1f8a403c32309d1) (w 0x173422a8b9513de 0x1b363668d2e9077 0x21b644e825d113d 0x24bc1f489c1117d)) (q (w 0x28dc47980f1012a 0x21b4577883b0ada 0x17342588455064a 0x13a40918807002a) (w 0xc8407580790102 0x48e03c808109d2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,11677712430),(12,479173073410974450646344410554907928698894),(19,8892371089404626256054),(22,1040418382992457758),(28,1121528814205984944),(31,7416311777694326096007),(34,596751179678757247349001887889),(35,1058466873409495179),(59,515044717463179285298995609736),(60,1094496220117393564),(64,8966203115990731669719),(81,95668115996815),(82,12618090910408166268998),(84,8670987639222433071242),(107,133605830647955),(108,123155504037921),(109,118210789040295),(113,64383048328715367900954771),(117,95),(118,54407565547911714012545164),(119,64078972100324597892792456),(124,1012654900665982928595003260938),(126,10551929449170115747865),(145,614091710363206884592988119131),(150,33853612518726031995322384),(155,55617266144289887205113992),(158,436900844592824345),(164,19948530537361227068293126),(170,74961887142613322434355294),(176,990912328102273183),(190,136905574195431),(200,85772108693537),(201,14362599510),(213,8412701696994047139994),(225,104580717184511244448808986),(230,91819019944070),(231,94018043199622),(232,98416089710726),(233,124804368777350),(234,222108060024866),(235,92918531571846),(236,95117554827398),(237,1117026308049682566),(244,194621209362531),(253,1842034376712790050),(254,10847144907794660253702),(255,10847144912192706764806),(259,4243233078744483151910),(262,819750800968704134),(263,1035927981531660455),(264,7017998479299053705291418459914246),(268,1504253958830006342),(269,7302553858654636807934968194465862),(270,34714767381635269648369680022214137009249588674594),(278,594274089419844137426158207116),(286,163830319898634),(287,163834346430474),(289,1116994972370542679),(296,837765199746654346),(297,1053937981860438154),(298,1026919682966642856),(302,1094436839039402075),(335,131953275027600),(336,128657693294795),(339,168228903346194),(340,168232929878034),(343,9150548930945954291766),(345,72543592605869414833053734),(348,837769598330101906),(349,1089971177462849682),(350,86871888822305),(351,9187577560622870315190),(368,13208413748962376736809),(369,1121523866068074670),(371,9003105606939157643476),(373,8375664068916520501382),(376,571983915489858026226276548746),(387,3579082722149449064465),(392,136351858475181),(393,14429577351),(394,1441182670238515217),(398,8486322008206566809616),(415,445878354550276102),(416,10551929453568162258958),(419,136905439715529),(431,827042477460491792596444201032),(445,7490215850328657715346),(447,8296332500252484392701897606357010),(457,4427691511731091472418),(461,12765628834200420605963),(462,827043686533885362014318592070),(464,614091710584585831724839837896),(467,85771570913311),(469,73148646153823890047664332),(479,62871706699349633019265160),(485,9187577554025129418909),(505,544997684500242524),(507,1026944424327389329),(523,517970588104065111),(524,12470404365078758055954),(525,12470512451469814947858),(526,12470512453668838203410),(538,102264245854289),(548,134706416476340),(549,7859263322892843270280),(551,31133086873872682381991961),(565,968389382095683719),(567,63140763971218915807341201539184787522),(569,1040449725516931207),(582,1116994972370608217),(595,73450877644759643230740680),(611,66196547657538609962229900),(616,123160135155868),(617,4169450602750603026464),(618,7933045807684426907800),(620,53332421574688),(621,1585320400987529296),(622,1585333595798208585),(623,29319845686869884500394006),(624,1504264404458881038),(625,1031424380426772503),(626,5050921702712615728929378366210248),(627,8634058098082430205982),(629,75264561576132711257186504),(638,129207985979596),(644,1085491220019675281),(647,194620672491619),(648,194621209395299),(649,16242262243),(651,15705358563),(652,16242229475),(653,10551929453568162258970),(672,1044962122311188519),(684,13282160193960348811304),(685,13282196222757367775272),(686,13282196226605859799080),(695,8302030248547204735129),(696,133605092679827),(697,74962293200719305290121384),(698,1117024664621220008),(719,4132561623149539819554),(722,1058458625931436205),(723,9187564032779745624237),(724,131957302051020),(725,8892384613399460028624),(726,131957301805228),(743,1121529913046376658),(749,1878064824006098994),(761,13872496542212319518776),(764,1675405039932162132),(769,68008940267284170283606047),(770,134706416484532),(771,136355885252788),(782,1121530463808970936),(787,129758144053347),(792,3539038),(793,14351864145614343323654),(794,1771099121151472033814),(795,1053944573560840274),(796,213311967002658),(797,4206308036808745959442),(798,14942159955973048975366),(799,15089733908562725388294),(800,224856839094306),(801,3449143),(802,6825975402496467918865),(803,3514655),(804,3547439),(805,767595368392434672892147269682),(806,3350793),(808,3481873),(809,85771571437601),(810,3350811),(811,3383583),(815,1117015865104793657),(816,17594266632209),(817,8302016734450257854619),(818,218259769327650),(819,14499591248083033849922),(820,963869287847886934),(821,3187043),(822,990912324880752787),(823,3186983),(824,127558852821063),(826,3186987),(828,3350827),(829,3383599),(831,463901001343385614),(832,255044061059643067450268180494),(833,34155991687194967395319822),(834,1085496168627699915),(836,3186995),(839,3350835),(840,3383607),(841,123709890977992),(842,16624574905800796888285198),(844,1292563332980850710),(845,3547447),(846,102265185378337),(851,3547457),(852,423369154989801494),(853,9187573052624927908041),(854,3219787),(855,1117024664621293736),(856,133605092409491),(857,1062978719844090060),(858,15052993570294320398402),(859,9187573055923731357870),(861,3285347),(862,454634856505791657618867499522093308493890),(863,3318099),(864,36574286111353832382849049),(865,3813882065300745560858799776979027927192846367),(866,1094503367077224661),(867,247607957014847754558186274822),(868,13208413754460270772294),(869,1085495067505270953),(870,67706745692357864346140705),(872,3187027),(874,14942313105852063088706),(876,136905506611381),(877,12322906983029065572432),(878,423388948615282714),(879,3514711),(881,129758143275051),(882,127008761258150),(883,9187577560622870315189),(885,3514715),(887,8966176092743901356250),(889,8966176093294126874824),(890,299616551934922587820161171488),(891,1121528814205984976),(892,986403780672577675),(894,711649014735487006),(895,125904685375521),(896,1089951383434608754),(899,1044962122311319752),(900,837771247731761298),(901,74962366987695603148251227),(908,3383659),(909,3416427),(910,3481963),(912,1085494518957662409),(913,1026942225236975816),(914,1080944184179867760),(917,463901001343385631),(918,85771705991302),(920,1008923974476701785),(921,7674750867052342616200),(922,423364756406353958),(923,3449203),(924,14020070494803673833564),(925,70730646769471713828012079),(926,19949268501703615915835398),(927,1855549574715605080),(929,9150675030637351862389),(931,13872496542763753201752),(932,71637378225854510466957447),(934,1117015867252736089),(935,122408203798455938494070850),(936,3357699279667662995487),(938,73450656238788712510881960),(939,75264561576132711257112776),(940,968388832339943577),(941,1080993112984207494),(942,136905439977673),(943,1657386792460812368),(944,1121529911972389045),(945,1585329197751697440),(946,11806425144171730042905),(947,136904701190297),(948,1058470171877408877),(953,36574175444404037701009440),(954,34155991763780352531103776),(986,102266997989527),(1002,12618090910408166268950),(1003,13208337187767973240879),(1017,86446091957475161168666650),(1018,8966180598543021744346),(1020,819735405792378934),(1022,102264380407942),(1023,113652604392412726822797415),(1025,14315123807345938333762),(1026,8043244340231337861167),(1029,1008886590141939808),(1031,4464634545524142047326),(1033,1666466566462398514),(1036,58830046847058),(1038,5903674262249538740366),(1040,132505983885488),(1042,102266662387880),(1046,4464621029226963517487),(1047,1292595222442418224),(1048,614091710584585833374241325254),(1049,128108541436114),(1050,116009685147786),(1051,73450766964291902170104012),(1123,133605361377478),(1124,95667176218673),(1125,1504264404458881094),(1126,196819561537571),(1127,3911160127231346622474),(1128,3383655),(1129,2629919),(1130,64987437370481044064665735),(1131,5030631862444421274047190158327850),(1132,74962256293718157952106630),(1133,2941215),(1134,28411823012470417455759374),(1135,3449209),(1136,4464634540572849602592),(1137,981871586695659553),(1138,1094503917638443206),(1139,34155733486820580227538966),(1140,1121528812594897041),(1141,3383390),(1142,12322934004627232448586),(1143,544999332895195192),(1144,123709823754443),(1145,436900847076114464),(1146,436900846807679008),(1147,3481959),(1148,8892344068353730928655),(1149,544992735825428536),(1150,1855549574715605048),(1151,202317723664401),(1152,3023183),(1153,3547423),(1154,11142297321521979711530),(1155,14631166042),(1156,71635164107590728847581198),(1157,1441214006924009504),(1158,3506270),(1159,232746933813729620145547165710),(1160,1058466873409265803),(1161,1094498968695120058),(1162,118210990121095),(1163,123155906691105),(1164,111225640025567413313937456),(1165,1094477525801844870),(1166,1396182408629731366),(1167,1558304301452582938),(1168,118211527385238),(1169,126457864577158),(1170,1058466873409249419),(1171,7896026205551489114135),(1172,963850593868234838),(1173,3514721),(1174,4169401060403506962464),(1175,3481935),(1176,2744414),(1177,132506252288160),(1178,3514703),(1179,1089970077414260850),(1181,86322065752154),(1182,30226244885683271100596258),(1183,3440734),(1184,3481903),(1185,123707541692575),(1186,2029358041783033077782),(1187,1292563883072208918),(1188,3449175),(1189,2810143),(1190,1117026313418735794),(1191,3383639),(1192,1058472916629209118),(1193,232749654376493142173167042574),(1194,2028448957264014187361744988487686),(1195,3800452647788931833870),(1196,1117010367546572857),(1197,9150593984536427307062),(1198,436896997509955606),(1199,3416445),(1200,16309330098),(1201,2892079),(1202,12215115830),(1203,120410952876179),(1204,1062978718233223343),(1205,14430126215),(1206,1876127),(1207,1094504467595583658),(1208,3383631),(1209,2892111),(1210,3416411),(1211,2744607),(1212,10551960966121102950417),(1213,9187528005075795230806),(1214,1053965468711075873),(1215,13208413754460270542886),(1216,18943527406226498510409414831570673691),(1217,136351656902713),(1218,8633787858466026315806),(1219,1860045476150861850),(1221,232747236229651964539936358414),(1222,202317723697169),(1223,1085495067505434797),(1224,13577884602226021564470),(1225,14428987415),(1226,423355959239426062),(1227,16711983288),(1228,3481969),(1229,127008022642823),(1230,416),(1231,75264524655623515695136942),(1232,6494024117452704669832),(1233,3383667),(1234,8892384587557446713513),(1235,833263249520951440),(1236,264949393987743655112111964166),(1237,198468560027682),(1238,1094503917571096746),(1239,9150666051479267508390),(1240,68917073721255861844885649),(1241,30225580640746137029001222),(1242,247615514018863101733507317766),(1243,1896143544348737592),(1244,1116979576859156510),(1245,1666398390298755122),(1246,127558851551271),(1247,14430126103),(1249,13208332681418425950255),(1250,53332488683552),(1251,129207784136843),(1252,129207784038539),(1253,1441218404903419936),(1254,13872496541113814548536),(1255,1053963273782313099),(1256,1085492868750647441),(1257,1558304301117038618),(1258,11437373169657520209951),(1259,120406858768467),(1260,131951059410991),(1261,13208990287230585815110),(1262,601707171482019217629267410998),(1263,1094495120404332698),(1264,1657386792460615728),(1265,3449191),(1266,1026944424931451080),(1267,450385254390497290),(1268,120410617782426),(1269,128108205932745),(1270,74962293182703810289180872),(1272,8892357587952934838429),(1273,16712007797),(1274,16710967353),(1275,1121530463741853896),(1276,1085492869623087313),(1277,136905439903956),(1278,1049464071731683532),(1279,1042418959786412277014991396902),(1280,15101173920),(1281,247723820176367641),(1282,1085496168560730313),(1283,15100805201),(1284,74962366992199753001500882),(1285,133605361377430),(1286,133605831188693),(1287,1094498968963555482),(1288,1013430326775750810),(1289,16712106153),(1290,6715263390866586460175),(1291,10551929440923711389721),(1292,32342160285446053338234894),(1293,544998783139381304),(1294,436900847076180000),(1295,123160135155913),(1296,118210990096519),(1297,53332421525578),(1298,2028466291749516060052333485178886),(1299,1099011915513651410),(1300,1053963273782313164),(1301,36573880323514957749043234),(1302,9150404769024406110233),(1303,1630365194696540234),(1304,1121528813870252208),(1305,423369154452783121),(1306,133605831123122),(1307,3473502),(1308,508963938806128657),(1309,132502963167313),(1310,9187573052624995147950),(1311,68916704768357243251392650),(1312,1080963976328511545),(1313,36574175498453280275054626),(1315,1099011914909311159),(1316,1121528813870399662),(1317,1657386792527863855),(1318,13208386729564038815782),(1319,126458267320520),(1320,1876143),(1321,1693481561117065304),(1323,4206154914420542750726),(1324,129207784259659),(1325,14429085719),(1326,1657386792527921249),(1327,1747451634289860642),(1328,1085494518957400233),(1329,1585333595798052896),(1330,1121529914053157077),(1331,12618090908207934595091),(1332,1058469622188753101),(1333,579403696268531939481038880798),(1334,1117026313418997970),(1335,3407966),(1336,63778922938460),(1337,522480785271013458),(1338,136904701657257),(1339,1085496168627699916),(1340,71032730754029767500349595),(1341,1121529914053157045),(1342,1121523315976626377),(1343,136904768413865),(1344,136905573720217),(1345,708168201471382084932696539167),(1346,8892393620597372199057),(1347,2028456387322249135360833805762570),(1348,130306826453197),(1349,508965588745044048),(1350,120410079993883),(1351,122407096840658888262115334),(1352,4464634545523806421080),(1353,436900847076179993),(1354,1121514518809747640),(1355,1026944424931295389),(1356,1819509228327788578),(1357,819754099772031030),(1358,15906644173),(1359,1013430326641533073),(1360,51680804995104),(1361,34156176172663298414936098),(1362,423355959239458838),(1363,123708548259985),(1364,9187577560622870356153),(1365,9187523510829667803318),(1367,12507189738243388162054),(1368,1013431425952038966),(1369,123709823377561),(1370,127000640020519),(1371,51513710520554665933991331654632071206),(1372,116004987035722),(1373,981887529614262305),(1374,508965588073840688),(1375,74962366992199751793229870),(1376,1094498419207758029),(1377,8412701700842472407194),(1378,9187239745015581425809),(1379,7932775542222855159822),(1380,100067302621214),(1381,1094501167718375624),(1382,1080993118353596618),(1383,8966198612941531087050),(1384,120960977551507),(1385,1044962122311000233),(1386,14430027799),(1387,2028466291749552949036331521163270),(1388,247615514129584100224161562642),(1389,1666466567536140370),(1390,2434166482744992868098160277864488),(1392,1630361895557619754),(1393,63140682836628136580608174587552268354),(1394,33853797224887238302957602),(1395,127008022913159),(1396,8670987648019666911370),(1397,828762947891413043),(1398,1094504467595583690),(1400,124829523484122247777181770),(1401,20106885878558996460207921833785753618),(1402,6937420966373282454330931436748870),(1403,1121529363693338845),(1404,931039717331005828323848421448),(1405,1121529913046163637),(1406,1396214294534086678),(1408,118211594150041),(1409,465561775529117575924051373723523234676770),(1410,470992006815667981764498695314364328280155),(1413,8486470657784622579803),(1414,616564261504849560192244039702),(1415,1630361895557636173),(1416,36271648796553706417479720),(1417,75264524642109967161540760),(1418,113652604392412726822567977),(1419,1008921229120831632),(1420,12619077197077225750535),(1421,1711431637659377756),(1422,98416425255046),(1423,73148498570861901959028936),(1424,1089998118048161993),(1425,1026942225773822109),(1426,1080963972637270070),(1427,28723388447),(1428,64983231206553371181047834),(1429,9187568552323835527389),(1430,8966203116541158547657),(1431,118210789040281),(1432,127008023060630),(1433,8966135548799832473746),(1434,127008022667399),(1435,1026944423521681565),(1436,1094498968963571890),(1437,118210788843673),(1438,8523422700980582105292),(1439,1094498968963571893),(1440,73450582456316567458594962),(1441,226503153811488),(1442,916177787583101432530488442964),(1443,8523413684433464967302),(1444,8929215044004330766538),(1445,1085496717980950733),(1446,1026944424797077664),(1447,1085492869623152852),(1448,202317723664461),(1449,1121529911972421813),(1450,118207768813703),(1451,16617195862012337758510131421869432850),(1452,131957301944492),(1453,118211594559689),(1454,15100805213),(1455,127008022716551),(1456,1008926173902356513),(1457,31133529501154859706105866),(1458,1089990971021205705),(1459,616566986015657720641381187614),(1460,129206173646957),(1461,123709756276893),(1462,797232803033186448),(1463,8560329705972183711912),(1464,15369437304),(1466,16712106041),(1467,224308023345251),(1468,164383699566626),(1469,436900847076114463),(1470,128107534688406),(1471,13651712138410866925650),(1472,1693419988063158328),(1473,19109680895795185690677187267669344262),(1474,1089992620221554834),(1475,8486511180284925698087),(1476,1121528813870399654),(1477,1121528814205796553),(1478,129207784546474),(1479,86871082655759),(1480,1035949424760234184),(1481,1657386792259026961),(1482,25840670990358),(1483,1008885488952279121),(1485,69521499764601578271113416),(1486,1085496717980573866),(1487,1035914781552861214),(1488,810742502202261534),(1490,1117026313418776754),(1491,130307833077932),(1492,75264524655624065786445995),(1493,1040455773099180166),(1494,1094503917571063974),(1495,1094503917638443174),(1496,127004733890631),(1497,995415378779332754),(1498,123159598211216),(1499,8892375604000980631728),(1500,5030634338326197170498035995279560),(1501,544999883187970088),(1502,1504261105521393734),(1503,827014675118119710667733123086),(1504,1013429777154179228),(1505,8486321992267675230262),(1506,247615514129579596624601300998),(1507,1085469776858718353),(1508,1013429776415981724),(1509,1080992564033462302),(1510,7933045807683017572498),(1511,136905372393641),(1512,15100157985),(1513,1094498969366208720),(1514,13577348635934797389872),(1515,9150666050926625431646),(1516,1085494518957547689),(1517,8892141388778314014750),(1518,7416311777694326096017),(1519,4243233078744013266991),(1520,990912328639144093),(1521,6789217058629136621704),(1522,10551960974367507341334),(1523,9187293788211378331784),(1524,981871586695684126),(1525,15772459226),(1526,1121523315976298665),(1527,16175112368),(1528,8707921672960638042284),(1529,9187564041576979701936),(1530,1080993118353195178),(1531,74961665921321318558793817),(1532,1089988765688963158),(1533,6715326496793754263686),(1534,128103306305670),(1535,13651113095330339184727),(1536,124806650757288),(1537,1026919682631073959),(1538,1116992770998689846),(1539,8966158069548493455564),(1540,13872496542763753201720),(1541,1099011914909573335),(1542,133605361377415),(1543,990912328102273181),(1544,34563579159943353538542336342077063198),(1545,1058466323049701515),(1546,136903225057464),(1547,8855148803289835233310),(1548,1612345298024849446),(1549,50032745693198),(1550,1013431426891317272),(1551,10671554584),(1552,123708548317329),(1553,1026919682631098536),(1554,337600488154303129093792619716657397964983),(1555,1008926170479853643),(1556,963853886832238615),(1557,9150593969141251276832),(1558,1008905284121591904),(1559,963872585443115031),(1560,963870386016215063),(1561,69518842685763405895426071),(1562,810742502202146832),(1563,1035926881885814886),(1564,9150620988537844391975),(1565,1094502817254269082),(1566,1094495120404390089),(1567,11437373169657520111647),(1568,50180385245263533398840790894287929350),(1569,968389380619190406),(1570,1008893184392421391),(1571,1360181098931675174),(1572,968367938397724810),(1573,9187311814154826997899),(1574,8892389092256384262289),(1575,554663031879159509960057061521),(1576,13282160193960348950568),(1577,3468240113277132259345),(1578,2040037),(1579,1080965627274182828),(1580,837769598330101899),(1581,1035914785915191329),(1582,544987235649716256),(1584,1504258906229702670),(1585,7895918079570966880271),(1586,1950125162796302374),(1587,14942313113000029519938),(1588,11143175551486863466534),(1589,15052993577442286829634),(1590,1058470171944280203),(1591,963865985352908849),(1592,1044962122311319761),(1593,10847144907794660253719),(1594,168232929878039),(1595,7896152330526620622934),(1596,7896048723000072126550),(1598,113652604392411076950949936),(1599,8375664068916520566918),(1600,1914089222441812010),(1601,70126220951324129169359015),(1602,12470512453119216607250),(1603,508960090515767328),(1604,123709823361177),(1605,1085496717511073962),(1606,123709018079325),(1607,1026944420837302417),(1608,117653515804703),(1609,136905372786805),(1610,8966135553199758000274),(1611,75264598474125008059506897),(1612,1026944424326987921),(1613,117570471175457090184601610),(1614,136905372278937),(1615,224307486441571),(1616,1026944420635943057),(1617,132506251894929),(1618,891425031574052344718489354278),(1619,886472062527993705985995104297),(1620,132506251952273),(1621,11437526291494759424041),(1622,8929282601847367581901),(1623,122406174417886809864421391),(1624,15101198369),(1625,1085491220019667089),(1626,15101296673),(1627,1085491220019650705),(1628,11437526317883373985814),(1629,1292559484488859662),(1630,8966176092743229816966),(1631,129206173704365),(1632,8892294512816187121750),(1633,72845455256526777952116878),(1634,111829881547431942942285874),(1635,963849490866233359),(1636,1085494517279621265),(1637,8117274542246364061836),(1638,16712007737),(1639,1010267275345448851108805279782),(1640,7261399777570449931941734301089826),(1641,123709018054801),(1642,123709823328401),(1643,8892357587952934846621),(1644,1360113478899417105),(1646,1117012562409168989),(1647,11806461172968749006865),(1648,8043185754948442865670),(1649,27203266064684118037315590),(1651,75264229273503114548084790),(1652,1711431636249878605),(1653,1441182120080048145),(1654,8117337594290481823883),(1655,1121529913113469112),(1656,13208332681419566800943),(1657,27203266064686317664616463),(1658,75264524660127115389788336),(1659,9187573052623585460403),(1660,131951059804241),(1661,1121523314097201318),(1662,1002758937318736161087940681743),(1663,8412670170694258139277),(1664,819741997224288271),(1665,711652309847171095),(1666,1085496717980688557),(1667,175934277034016),(1668,136905573703833),(1669,8855256872091256086551),(1670,4464621029226762076208),(1671,8892357563211104788625),(1672,1067478468093370536),(1673,1116992772810154000),(1674,4169432588352093552672),(1675,981863890114289680),(1677,136905372786872),(1678,8043744286519219970071),(1679,136128068440738034159215693611858126782470),(1680,5903611203607747166289),(1681,30226724577590381214236706),(1682,1103507265045233832),(1683,1002751380978961247444312219663),(1685,6789217058629136621718),(1686,4464621024276342235168),(1688,62870046285209169762017416),(1689,1080992568462647392),(1690,136905506594969),(1691,13872496536165609562167),(1692,1598832846586634274),(1693,9150404814659709632569),(1694,98967590600860),(1695,8043185786288417079336),(1696,71635238106271946609098888),(1697,616566986052654815771297906832),(1698,9187577560622601748679),(1699,1049464069583937707),(1700,108203104088588605979025455),(1701,113648177709826069249294392),(1702,614090803558139169737283010694),(1703,11807033199947459985440),(1704,102265184968719),(1705,8670956114573656211590),(1706,86871619936289),(1707,1080990361923018823),(1708,981863889644150799),(1711,1058470170803527819),(1712,1080950778497736734),(1714,522479686363365468),(1715,1040455771018895529),(1716,1117010367815549017),(1717,963872585040011353),(1718,435805674616520401644369838214),(1719,12322934004626560786446),(1720,1008923976758403161),(1721,8966131047949990625436),(1722,1094501167986827464),(1723,6272586617478584557643),(1724,1094495670428688586),(1725,9187577560622601789650),(1726,1117015867253014617),(1728,120410953146515),(1729,1360149213027319846),(1730,102264782725153),(1731,53332488618016),(1732,8117274542246364061835),(1734,7748470262960195641433),(1735,123708548292753),(1736,11806461168569695805457),(1737,1630365194696540251),(1738,5792971277609987088524),(1739,123155906789409),(1740,1035914782559707169),(1741,5829828728713110102049),(1742,1657391190909968401),(1743,203417369329699),(1744,544988887333396512),(1745,413),(1746,11053855118342411925863004292466258407670468067360),(1747,13245307242607756640304),(1748,75264598469620858676224200),(1749,1094498968694874259),(1750,1657386792527921199),(1751,16175112241),(1752,127008962429102),(1753,1035948325248606408),(1754,8966135551550222188726),(1755,16175112400),(1756,1499292),(1757,1360149213027287054),(1758,1085494518219350199),(1759,1085494517279613073),(1760,990912328639283339),(1761,7932820613957418115208),(1762,127008761372807),(1763,118210990366855),(1765,73450914551753090765602990),(1766,886440030384621453999480553502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a5a274c3e9117d 0x301c62a85df14fa 0xf2e26584cd0796 0x1c9c3b1833313c1) (w 0xfa438f87191256 0x1544c387268adb 0x19e40fd823d13c2 0x28bc2c181e90e0a)) (q (w 0xe542cc83e90ada 0x218c42e886510b6 0x8f6130852f0ff6 0x246a100c20119f5) (w 0x151a2c1c5ed12d6 0x8f2104c3670412 0x2042e684b10646 0x8f603c81230796))) (q (q (w 0x219442d856d1b25 0x94c18f456d90c6 0x1d9c5e6800b02a6 0x31fc0b947199802) (w 0xc3c09981310226 0x133c1e4871903ba 0x35ec311844d0bc2 0x11a4190853b064a)) (q (w 0x15b45a9846d12d6 0x1e41e5823d0a16 0x178609184b10102 0x13a2175c15705d5) (w 0x3ac1ee83db072a 0x3004625847089d3 0x186c509861f0a76 0x74c18f8325048a)))) (q (q (q (w 0x29ac3f142eb85d6 0x245c5c789030316 0x5ac24e80b70dda 0x1c6607584b10286) (w 0x284c30f81e3061d 0x9438c831f04a6 0x2d7c4cd83130232 0xc840758015000a)) (q (w 0x133c1e083c905d6 0x10b422385e50bbe 0x142c2b685e10812 0x1e409183cb047a) (w 0x1c9a012c4b10102 0xa0c1f489e115e2 0x219442d8015072a 0xf72129c0eb10c6))) (q (q (w 0x15241a885b91202 0xa0c04a82e3168e 0x227c3f18d33072a 0xbae0758015113a) (w 0x1b3439282831a29 0xc7a2b6c15702a6 0x160c48d842d039e 0x1ec49884e88b07)) (q (w 0x160c006824500da 0x29d42a483510ada 0xc9417582e3168e 0xf2c1298afb0792) (w 0x3ac00a834b0962 0xf2c12983211b8a 0x3ec5f242538962 0x3ac42787ed0f56))))) (q (q (q (q (w 0x283412984ce85c7 0x48c1e5823d004a 0x9604082a100f2 0x210c6968bd11579) (w 0x3ac14188950642 0x224c44883231056 0x22241f988948247 0x224442c84b10246)) (q (w 0x2aec26941239126 0xf2c44483231056 0x224444985990246 0x1e4258802510b2) (w 0x68418340258102 0x8f625886368247 0x22fa129c0250e15 0x2064175c73b0506))) (q (q (w 0x12c41298321002a 0x29b4204823d064a 0x2040128517141a 0x255c421423d81d6) (w 0x20ac19080950506 0x224c19283230fc2 0x8f442c80eb111e 0x97211ec0250102)) (q (w 0x94e43288630962 0x3c41ec8bd117c9 0x1ba45638903125e 0x139c24d80950dda) (w 0xe04283425d81d6 0x135423481b9060f 0xe5412e84090bda 0xc8c00a832505d6)))) (q (q (q (w 0x94c62a8a970a2e 0x1e40408025047a 0x94c19080eb0962 0xc8c129423d8102) (w 0x2c2c175425d8102 0x9740758015064a 0x8f450f82530962 0x94c1908081004a)) (q (w 0x94e483823d8102 0xc944ab80950fc1 0xa0c07583211086 0x94c415888f10b2) (w 0x204012823d1126 0x191c07d8978804b 0x6ec48687990ef2 0x1f6c41e81970372))) (q (q (w 0x27e419583270a0e 0x206075885f0996 0x1ad43358ca70c81 0x28741f084831006) (w 0xcac3ed81a311e6 0x24fc49589e309ba 0x1734258883d121a 0x215442e87fb0aee)) (q (w 0x1bbc430885b10d2 0x14d211ec0eb004a 0x190419b8511042a 0x200c35a860d0cd6) (w 0xf842418a2b15c6 0x278c4798a63143a 0x68c4af892b0d3e 0x29bc48688eb127e)))))) (q (q (q (q (q (w 0x218411e83290fb6 0x12c404086ef10b6 0x942bb80790b9a 0x21a442a885d0ff6) (w 0x1ad2040c0eb0b5e 0x152c5ea81fb16a2 0x352c43085f70c52 0x25d43938745160a)) (q (w 0x20f417c8a6f11d6 0x215442e87fb10be 0x94e075886510d2 0x133454b836f064e) (w 0x217c03c84b10996 0x1f6a12ec081004a 0x8f41f4832916f6 0x2194258825d10b6))) (q (q (w 0xcb2040c0eb0102 0x132c258825313e2 0x217c54b836f099a 0x1de434f8d90847b) (w 0x6e40dd88eb0f32 0x3ac4348933032e 0x976612802484a7 0x9bc11f81ef16f1)) (q (w 0x28dc6a8894104da 0xa0c12e88610652 0x1ff4025825310ca 0x2a5c11e8dc70ae2) (w 0x942bb8079099a 0x5442e87fb10be 0x2a211ec0eb0102 0x14e400282538a16)))) (q (q (q (w 0x11c4391835106da 0x278c50f885f149e 0x21840fa82d901e2 0x1bbc49f864305f2) (w 0x21a400a8025047a 0x97641e80eb0102 0xf8424189811b49 0x68c4798a1d1652)) (q (w 0x1fec22a83290fb6 0x24ac26e885510ba 0x21a42588015121a 0x17342d7825d01d6) (w 0x8f4012885b0aee 0x20b4432425d8102 0x1bbc42d886104ba 0x544348025047a))) (q (q (w 0x25a2040c0eb0102 0x1d8a11ec3c70776 0xc8c040425d8346 0x179452c849a85d7) (w 0x3ac18f84d50812 0x1ddc6198b948adb 0x9c44c18a330ede 0x25d44a0856d0472)) (q (w 0x3ac5c78a6f146e 0x540cb81b90376 0xc946e589330cc6 0x13f41908a9713f2) (w 0xbac04080250962 0x3ac03c84cd0996 0x36c46e583a08adb 0x32843d545838a2a))))) (q (q (q (q (w 0xb644ab80fb13b2 0x1fb417c81f5012a 0x178607588bb109e 0x212c650854b1321) (w 0x1c9c34f8d2d1a9e 0x1796075828311d6 0x1e1431bc19f0fd1 0x141c1ef83f71a1a)) (q (w 0x178414185e5032e 0x1786075893f0c86 0x231461c80951b75 0x28dc4a085e10fe2) (w 0x132c040832501d6 0x1e4012856d0b06 0x15b607582eb002a 0x15b22c1c2f913fd))) (q (q (w 0x1e4266802509fa 0x2ee227ec0810642 0x13f43778a1f1722 0x30cc3f4456d804a) (w 0x190c35482d503ea 0x2a4a2f0c0eb127e 0x17844228797145a 0x1f622f2c0eb1306)) (q (w 0x976427884504ba 0x295a2f2ca570bc9 0x242a366c0570676 0x23ac34f86a90302) (w 0x1b3432582f901d6 0x11c41a88dcd11ae 0x15c00985e51892 0x126c24e875b0676)))) (q (q (q (w 0x17345278409085a 0x190c5378975002a 0x24ac12e893f13c6 0x93c0758239121a) (w 0x12c41d085910a16 0x133c1e383bb064a 0x1bbc50f80811722 0xbac27e856d004a)) (q (w 0xd2c1a684ce84bb 0xbac190825c85d7 0x341a040c08109fa 0x24cc5f98623032e) (w 0x237212ecc550ad2 0xa2c042834b833e 0x24843bc82f301e2 0x180c28383f7182a))) (q (q (w 0xcac3ed825d10ca 0x1de21d0c0eb18aa 0x354404381af1842 0x974432828312ae) (w 0x18c435383a1002a 0x132c43080eb107a 0x1e462a8a970796 0x6ec2d189a684bb)) (q (w 0x24cc5c58bf30c46 0xe8662a89f90ad2 0xcdc1798cef1529 0xea433d8acd0d3e) (w 0x2e3c11c824f04da 0x5ac0dd831f13b2 0xc7a0b5c4cd032e 0xea42d6825702ae))))))) (q (q (q (q (q (q (w 0x11a42ef8acd0d66 0x141c1c383810c36 0xc9400a84cd02d6 0x132c62a8a970742) (w 0x1e4012825d0646 0x15bc183416b81d6 0x5ac67b84d508d2 0x97462a8a97064a)) (q (w 0x5ae03c80250102 0xd2a12ec3270741 0x24843bc82f301e2 0x3ac62a83f7182a) (w 0x2b1c1248d76860f 0x188c53f82e5104a 0x1de40518a390a92 0x141c331816f0376))) (q (q (w 0x9744328283060e 0x1b6426684cb0962 0x1f6c54b8dc70ffa 0x9419380151aa2) (w 0x15c403c8c550652 0xc84075808102d6 0x1d8c43240a382d6 0x1f6c13a81a31042)) (q (w 0xf1c258832b0b22 0x9f4623416b8776 0xeec1e388210b22 0x9762728a4e82df) (w 0x5ac00a81f502de 0x218442d83bb078e 0x23ac32486f101d6 0x133c040883d0c62)))) (q (q (q (w 0x287c01286ef1722 0x2a820b5c0eb0146 0xbcc1618c4f032e 0x308c2fe861f01d6) (w 0x9f42b5831b16da 0x20842e185a50b22 0xeec1e383c105d6 0x213a0b7c4cf047a)) (q (w 0x27da172c8bb03ea 0x972175ca4f0bbe 0xf1c040807902de 0x2e44267816b0776) (w 0x940518a1f0dde 0x213c39587ec82d7 0x11344fb416f9176 0x209212eca1f099e))) (q (q (w 0x170c65f856b0db2 0xf041e383bb1042 0x287c0408b91099e 0x940b580a30dde) (w 0x9b44b18762860f 0x1f6c6a882390346 0x12c417583290b26 0x219419380150506)) (q (w 0x9741e383bb01d6 0x287c040885b060e 0x28c0b580250dde 0x314a040c16b0642) (w 0x1f843cf877d01f6 0x24cc4f881b90376 0x28e075888d152e 0x224c2a58d8f0565))))) (q (q (q (q (w 0x20ac44781f50146 0x1e454b83231b96 0xbe442c888d004a 0x24b2051c0811086) (w 0xc94415889311c6 0x2e44267823d13da 0x287c42c888d0962 0x20444480250dde)) (q (w 0x225442182f90146 0x19143be40a38102 0x22341fb8c151242 0x1d943cf416b81d6) (w 0x5ac28381970372 0x254137867b0d3e 0xc9444987e10506 0x223c41583a103ea))) (q (q (w 0x132c1e58a970646 0x2164446802500f2 0x1e604080a31086 0x216411e88051055) (w 0x1bbc444888f1736 0x210c0128079143e 0x20442c83210102 0x1e6075893e804b)) (q (w 0x206075894717c9 0x3ac042828b11b9 0x5ae0758c5c8147 0x8f645181a30fe1) (w 0x97642281a30fb1 0x1ec2159c0eb0db9 0x141c20082eb874e 0x2e4458f4307832e)))) (q (q (q (w 0x2a5a1a5c025149e 0x7ac13d43a19642 0x63416c827d00f6 0x1a9c481869b066e) (w 0x3ac0c443a781d6 0x636075818c8313 0x13ea1e5c0eb08bd 0x3ac27b445f81d6)) (q (w 0x62e075818a899b 0x127a0c7c0eb031d 0x3ac24e449f81d6 0x126e075849a893b) (w 0x13d2272c0eb09f1 0x3ac23144f581d6 0x1196075846488c7 0x1282230c0eb08c1))) (q (q (w 0x3ac1ec44a181d6 0xf6e07583da87b3 0xf721ebc0eb07ad 0x3ac4ca43dd81d6) (w 0x13e6075898a89ef 0x254a27dc0eb11b9 0x3ac50d44fd81d6 0x15be07586a88adb)) (q (w 0x203a2b8c0eb11dd 0x3ac318459381d6 0x18c6075890c8bcb 0xe72322c0eb146d) (w 0x3ac1af439d81d6 0x192e07586c086bf 0x2bd21bfc0eb06fd 0x3ac552466381d6)))))) (q (q (q (q (q (w 0x86607582188d53 0x5235ec0eb0d79 0x3ac47a401581d6 0x1b360758a8a8d83) (w 0x29ca103c0eb040d 0x3ac37a46dd81d6 0x4f6075813c8dd3 0x2efa376c0eb1521)) (q (w 0x3ac53846ef81d6 0x1c2e0758abc8deb 0x255a38cc0eb0e69 0x3ac340471f81d6) (w 0x1cd60758c528d03 0x359239dc0eb1a59 0x3ac487476581d6 0x201e07588fa900b))) (q (q (w 0x552407c0eb17c9 0x3ac519415581d6 0x20b60758bd69057 0x1dca41dc0eb190d) (w 0x3ac686477381d6 0x21b6193801481d7 0x118a1a5c9e50695 0x249c3ec486f8dbe)) (q (w 0xb7438448739862 0x1c26195801485bb 0xd3a448c35908c9 0xd6461b48a99042) (w 0xfd42df86b291af 0x2376631877a8b7f 0x97a471c0850319 0x264c1ed42418482)))) (q (q (q (w 0x23be141870891d7 0x5f468d82c50891 0x23d6191801491e7 0xe8247dcca10f9d) (w 0x122c35a43a1898a 0xb14187448b890a 0x9bc55a83da861f 0x9bc4de83da920f)) (q (w 0x13941db85ba921b 0xede1f786f10e4e 0x13ea487c09507b5 0x12d42724927812a) (w 0xee4201493187c2 0x31ac02b863e9273 0x63249fc4e507b2 0xfa422f49479976))) (q (q (w 0x255e1d883d892a7 0x15401082171365 0x62c137826d0186 0x864818649031a) (w 0x28c24b1c97309c9 0xe212dc6f704b6 0x8841c949698b46 0x1a9c010833692e7)) (q (w 0x13d46d186f08043 0x26064e880b692f3 0x1fbc4c3c32510cd 0x26024c5c1a31313) (w 0x25e2097c12f01ce 0x2540c7497988f6 0x265632386309303 0x67c4c449b3831e))))) (q (q (q (q (w 0x22cc47d49bd8f16 0x26f44c588a111f7 0x270635385e4937b 0x65c45984cb1931) (w 0x6943c5898b1142 0x140c4de87ad0f9e 0x262e4c588a1032e 0x30fa4dec1df0ae9)) (q (w 0x12824f6c65b0c86 0x104415949ef92ea 0x27fe1ef83d693e3 0x62a509c50d1181) (w 0x189250dc6cf1206 0x252c23046258616 0x3f60cd80fc9297 0x2860ca832b0141))) (q (q (w 0x10c250ec00b0751 0x286c1ec4431963e 0x287e2af87069437 0x20f2516cda31685) (w 0x1192519c8610e3e 0x6944154a378822 0x16341dc86b29473 0x295625884e4948b)) (q (w 0x246252cc9990c89 0x24663228a2d1332 0xf72535c6df08c9 0x117649a818f08ba) (w 0x347a2edc5db1339 0x12ec25c84a10736 0x20641ad835312ea 0xe6e1ca8751133a)))) (q (q (q (w 0x29be292851f0db9 0x29c60e381cb0b09 0x1d4453783390735 0x267438d8a710822) (w 0xf54232439b872a 0x1f7a537c4a1031e 0x1c5c6284a71864a 0x29ce320856d0c26)) (q (w 0x2214400887b17f2 0x21f454b87be94ff 0x1f7c0d18d869517 0x23d2548c3df064a) (w 0x23740c54315862a 0xec05e4a938fbe 0x29c442b4a95813a 0x2cda550cc9114e3))) (q (q (w 0x12dc2664aa59266 0x2a8407886a8955b 0x2aee0a181930fbe 0x1fce55087f30fbd) (w 0x1fcc05a816d0271 0x1f7c550818b00f6 0x31e401e81930286 0x1dea3f9c22b10ae)) (q (w 0xf455080b5062a 0x195c34f822b05e6 0x2b7e5508314957b 0x2744414890b1105) (w 0x2b7c3bd80bf013a 0x4e4073816d157a 0x8ac3f986570d3e 0xf4550887d05e6)))))))) (q (q (q (q (q (q (q (w 0x1fce42b8abb18f2 0x2af64418cc1017d 0xf455d87f3027d 0x19a201ec85718f2) (w 0x4e4072816d1a82 0x62c0c4807b01e2 0x523f9c1431542 0x9f413f8a95952a)) (q (w 0x1ad432082f5066e 0x10f41ef8375075e 0x127c24e8aad09ca 0xac09c449d896e) (w 0xec05f80bd02da 0x2b7e63788829577 0x25d434f86f10939 0x21ec3f986590cae))) (q (q (w 0x1f7c550886b1002 0x64c0ad88770286 0x31e401d803d1082 0x21f4650887910ae) (w 0xac69084de893b 0x1ec69047f381e2 0x195c495818b09ca 0xbcc19b869f0d4a)) (q (w 0x5b425b87f3027e 0x56c43b81431542 0x6223f9cc790076 0xbcc078833711a6) (w 0x2a843f981410272 0x1f7c63c803b0286 0x328443c88570326 0x274456f47f390fa)))) (q (q (q (w 0x5b433480bf0482 0xec43e80e701ca 0x137a120c27d18f2 0x2aec07883df096e) (w 0x1fcc13e82410272 0x50c3ef8aa1093a 0xf40c9815b10ee 0x21e442b8c790076)) (q (w 0x48a01ec87d1942 0x3282091c4b7072a 0x6dc01e424190fa 0x17c467486b4893b) (w 0x139415484890906 0x19042588689099a 0x257c37881770c72 0x4a432c86570182))) (q (q (w 0xac443818d09fa 0x4e4179830d01e2 0x21ac400887b0282 0x1f7c10988411542) (w 0x1cec44147f380f6 0x20a444388d393a2 0x264186822b017e 0x4a40eb813f00de)) (q (w 0x39c4208aa110fa 0x10424e87f301be 0x2660db824110f2 0x234c05f838d19fd) (w 0xc341158233110e 0xac0178829027e 0x1fcc0738099013a 0x6dc4208aa110fa))))) (q (q (q (q (w 0x1274020824110f2 0x2762b185c88133 0x8ce03983f9017d 0x820bac0df02e9) (w 0x188c4ac47f3812a 0x23d2469caa11216 0x13c3634abb901e 0x63416b82d9003a)) (q (w 0x137c37d89030d36 0x1b1e0bb84b109ca 0x8ac07880bd07be 0x21ec0a0813905e6) (w 0x2104550886b1002 0x84c1208879036e 0x2643ef849d0082 0xd3c1c0803695bf))) (q (q (w 0x2d4037807303ae 0x6dc098822b044a 0x4c606f80e70082 0x2d411b807313f9) (w 0x1a7c32b880e846f 0xa44117882911a6 0x3c40948031046e 0x27444418131027e)) (q (w 0x1040db8aa110fa 0x37c07380990fbe 0xcc1c6413195be 0x1cc09f81d7069e) (w 0x2dc115822f00de 0x39c06f8131017a 0x6dc43e809915be 0x215a04cc1930082)))) (q (q (q (w 0xbcc49641318646 0x2744441813f046f 0xd3c02180b70523 0x4a4122806d0776) (w 0x39c06f84b11252 0x21f4038817302f2 0x215c0c988791542 0x904098803d1052)) (q (w 0x2a4405e406d836e 0x2f9c4ac8a2d04fa 0x5dc25888791542 0x90401e866901ca) (w 0x1b442b8099036e 0xb2409a80dc871b 0x10c1a7844d088e 0x1bc49482ad071a))) (q (q (w 0x3940bb81730792 0x26443e806d0cd2 0x1b60db803d10ae 0x1a9c19b827f0d8d) (w 0x249a09ac4e50df6 0x4d41ef80bd04fa 0x21ac400887b05e6 0x64c3ef88411542)) (q (w 0xec25880f11052 0x4c401e817700da 0x2f8c1208879036e 0x2640b980710cd2) (w 0x1b401d81b7007a 0x12c44738882826b 0x19a40388179025e 0x21f4078813501ca)))))) (q (q (q (q (q (w 0x64c3ef88791542 0x4c401e88290132 0xa42097c1b70482 0x1c40bc80b70962) (w 0x21f407380e50cd2 0x4bc09c81b71542 0x26443c806d0076 0x904098803d1052)) (q (w 0x7d453f403d836e 0xfbc154828d0b9a 0x199436a86890d0e 0xb6410a81d50c72) (w 0x1224241833705ae 0x221c4ac84cd09ca 0x1c4057866917ce 0x1bc40bb81730962))) (q (q (w 0x37c46f86430d3e 0x4a432d86570182 0x3c4015818d18f2 0x2a84435880110f6) (w 0x21e40db8841014e 0x2640c987df0482 0xae01e807b10ae 0x6dc0b980af0271)) (q (w 0x2af2015c02b007a 0x361a036c3df07d2 0x10c454412f9542 0xfa403688830162) (w 0x1c40bc84b1025e 0xac07380e50cd2 0x21e404c803d093a 0xae43e81b70482)))) (q (q (q (w 0x1e7201ec53b0c35 0x78c14e406d8056 0x2540c5409983be 0x186c18786228163) (w 0x4d638e8644825f 0x1c2a120c26705b1 0xbdc036428d87d2 0x2a84516806d8f7e)) (q (w 0x842f242919082 0x2a84435880110f6 0x20a414181930fbe 0x64c3ef8829012a) (w 0x21cc17b84fa8593 0x1f7c4208aa10f3a 0xe361418a2c861f 0xb641e4c0c50c75))) (q (q (w 0xa2434d82d5093b 0xb22332ca2d0bca 0x2b92164c8570646 0x6e45524687843e) (w 0x25646d188fc8d8f 0x24d431848a98c12 0x9f42a488e091a7 0x2a4a470c5c70b86)) (q (w 0x56c25648fd8286 0x12540268ce2895b 0x2a4c2eb80ab09ca 0x194449581090206) (w 0x1a9439a86571346 0x1f7c46e869f0d46 0x1dec0c9828119be 0x21e437487310056))))) (q (q (q (q (w 0x2214550886b1002 0xbe428581311052 0x1363df8bf91082 0x2a84200882b0ef5) (w 0x220c1ef804d0157 0xbe409888290592 0x9f40b5404d9082 0x23842d18669013a)) (q (w 0x2a8417c8bf9009a 0xb2444185130a32 0xc9447e409d9082 0x20a45508857063e) (w 0x269c01c41938262 0xa8c0c982470b12 0x1a7c32b89a30bb2 0x2214550877b062a))) (q (q (w 0x215c09885130a16 0x146404e88871a36 0x31da0c9c2c91106 0x1b7437a88790812) (w 0x28c42cb85870156 0x22140c98cc10072 0x144c28c850b1052 0x221c16488830262)) (q (w 0x346c1798c93013a 0xb24441809d110e 0x2374187409d8a32 0x157c311830b064a) (w 0x215c28c82c91106 0x20a43bd8281013a 0x26dc35040ab8262 0x2fe40268cdf0b92)))) (q (q (q (w 0xa6c055888712b2 0x20a44208aa10ef6 0x77c16488830262 0x22a2055c09d03c6) (w 0x9f414841938a92 0x2fe402681930b92 0x2ac1648883110e 0x2a840368336809b)) (q (w 0xb140be406d9082 0x134055c55f0c46 0xb244418519013a 0x1e74320848a809b) (w 0x21ec25f87bf0056 0x20a413f886b1002 0xb24441840110f2 0x1b046c38291013b))) (q (q (w 0xb24441840110f2 0x64e09883df1542 0x2a84255816111f9 0x9c42a0887e82c3) (w 0x16542df82390cfe 0x58443b83951102 0x1dec04383fb1516 0x4f400c4161871e)) (q (w 0x1ad4326828119d6 0x1b0422183b106e2 0xd440b088791b0e 0x1dec04383d907b6) (w 0x192448189350326 0x18c434f864f0de2 0x21ec42b8da30bca 0x220c4208aa110d6))))))) (q (q (q (q (q (q (w 0x13409888290592 0x331c136401987be 0x64e5fc88a882c3 0x3c43ce803b006d) (w 0x24a416a82db05ee 0x1dec19f80c1054a 0x234049808704fe 0x83c135853500f6)) (q (w 0x15a40fa867f06d2 0x221c2b5897b0abe 0x220c42085490326 0x1a6c32488850592) (w 0x20a432288f70bca 0xa440b040378262 0xdc2e4827d02c3 0x220c42b8239049e))) (q (q (w 0x20a42f286490592 0x20a2107c0190262 0x114a0b0c13102c2 0x6f4074860109a2) (w 0x2ff4334834f0056 0x2e405d856b0ad2 0xe9402f88870872 0x64c002800b1392)) (q (w 0x17243bd8549006e 0x21f40b0827d0502 0x4c441485e50c92 0xb244418b9d0032) (w 0x1341078b8d0b2a 0x174419782d4806f 0xf6436a83b30dea 0x179434d82651532)))) (q (q (q (w 0x1c7a074c631126a 0x3a40b0c291198e 0x14dc29a843b06aa 0x25ec2b481f5069e) (w 0x21ec2a48193110e 0x21f4420886b1002 0x23dc44282c91106 0x3a609888290c8a)) (q (w 0x1dec043802114e1 0x9ae2e4827d0522 0x200443d803701d2 0x20a42f28aa110d6) (w 0xb2444180190262 0x165c2ca838f171a 0xde026820f0b1e 0x64c6a4897b110d))) (q (q (w 0x221416488410a92 0x4c432288f71052 0xdc44085e504d6 0x2a84435880110f6) (w 0x4c441482c91106 0xc6425440198032 0x1aec34540378bc6 0x14d406282a90a22)) (q (w 0x1360fa82d505b2 0xac3bd89c119bd 0x20a44208aa10f7e 0x15ba015c8570646) (w 0x3a635484f71a4e 0x2a62098c0c90295 0x295a074cd4f01d2 0xb5c16c804f003a))))) (q (q (q (q (w 0x195c3488189031a 0xac43980e90d3e 0xc9419187df1052 0x2a84435880110f6) (w 0x215c00c85cd1082 0xcda015c959110e 0x1c3c34486a714be 0xb54062804d0552)) (q (w 0x1442026c1f505b2 0x14d419b80e99a72 0x1a5c34888f70d3e 0x2a84400887b009a) (w 0x303a026c57703ea 0x2dd4026414b873e 0x17342a4802b12f6 0x13642082c90032))) (q (q (w 0x168c2d383c504bd 0x17ec334834f048e 0x64026887d0bfa 0x220c2b4856b10ae) (w 0xb52026c2c90056 0x21042f482a316ea 0x23a43bd41938032 0xc9446e420f8502)) (q (w 0x83c036826b8e3e 0x220c2b586691082 0x17ec164897b10ae 0x179434f869b0326) (w 0x13428b8da315f6 0x215c00c884103ea 0xac4bd88830abe 0x13642b88f50592)))) (q (q (q (w 0x14d4036c8f70c89 0x9aa0c9cafb0a16 0x20a40fa81931982 0x64420897b0646) (w 0x13413e854910ae 0xae01582c91106 0x5ac5168ccd110d 0x9f401588411542)) (q (w 0x5860b08840809b 0x2a846c3809d0d81 0x100443c83df04c2 0xb2444182810ef6) (w 0xb2444181610b92 0xf6204ec04d0056 0xa040104161871e 0x21ec19287df11ba))) (q (q (w 0x29c550886b1002 0x12b2053c8570bca 0x21dc3df838f084a 0x1c7425884b70afe) (w 0x142c44086451b0e 0x274463888790de6 0x29c3bd84011992 0x17142e4859707be)) (q (w 0x21f4550809d10fe 0x215c16488830032 0x20a200cc04d0056 0x6642b80190646) (w 0xae23a84790d69 0x13642989cd1095 0x1ad204ec8d30db5 0x18c2053c3e707c6)))))) (q (q (q (q (q (w 0x83e1ac819390de 0x2792135c5f10de9 0x28941e5429187f6 0x12941bd84a88537) (w 0xc3e1a584fe8593 0x1f8209ac1350b09 0xc5605284631a3a 0xa7219fc2f910d1)) (q (w 0x28a20ebc1d903ae 0xee41df41d9883e 0xda6068866c853b 0x5ca1bdc1b717b9) (w 0x2541ee43b982a6 0xfee4078014877f 0x1dba21cc38f1519 0x1f8a229c7ed1726))) (q (q (w 0x12566aa87a10336 0x25244e289d708c1 0xa0c4f044ad80f2 0x15061ac8a3689a3) (w 0x169e44f8d331b59 0x1f8a2e8c3a30b21 0x25dc1df45e397d2 0x1fa2328c80f0c9b)) (q (w 0x1bfc44c466d812a 0x33e45cb889e8d17 0x1a8e1c389388d43 0x13e2125c24b0b1d) (w 0x315464c46bb971e 0x1ba653288e88db7 0x1bfe0f28c9704b5 0x1dda387c37712e5)))) (q (q (q (w 0x17f430e4731810a 0xc243114305860a 0x1e7608084628ef7 0x1332400c94900f1) (w 0x14ac688482988f6 0x9bc14188649083 0x16ae6db85aa90d7 0x36a2437cc5515ed)) (q (w 0xd145c84877868a 0x1a1e290868690f3 0xc52022c3450089 0xcf45c1431588aa) (w 0x1d5e62a8756867b 0x552275cc5509d5 0xd3443b41558c12 0x28e0cf80a290ef))) (q (q (w 0xd02022c3ff0089 0x2e9a43fcce3009e 0x1ba601c8a310dd2 0x242c352892b12a5) (w 0x221617c87d89103 0x11a2443c10d1121 0xe3c4ff48918bbe 0x30d40428ba09153)) (q (w 0x1fa45cf897e91bb 0x23863ef87f10fda 0x17aa47ec8d31add 0x361442d49298f6a) (w 0x24e62fd8d44925b 0x170a4acc5ad0d65 0x168452285c71a8e 0x3ec42145c3971a))))) (q (q (q (q (w 0xc0c43449778f3e 0xbf42b8497b8f32 0x26de62c82509347 0x270621682b70bd9) (w 0x27a030c06102d1 0x361a04fc0070016 0xfac6c341698bc6 0x60c1ec41a18342)) (q (w 0x273644287f08bc7 0x231219fc33f1079 0x1fc24ebc84f05f2 0x2c24fec7e91812) (w 0x1f8a058c6310c8e 0x2543f649ff82d2 0x37608980dc9453 0x18602d806102f5))) (q (q (w 0x5e251bc3590795 0x2e142574a7180e6 0x21042ca4a7f8956 0x36dc36348418b1a) (w 0x212c08687e89517 0x1a5c49783be951b 0x1bc44b883d68d2f 0x194e32987c29523)) (q (w 0x2102549c3e910c9 0x1b9a55ec51514ea 0x67422746e78bfa 0x3440e985ec833b) (w 0xe9423684a9163a 0x113e6bc842912d6 0x6c601d81b10271 0xf5c1d8833b0d79)))) (q (q (q (w 0x2b7e37388408d7b 0x11841e583591519 0x117c1f28c6a95df 0x2eec2c0445f899a) (w 0xee606f83b88b03 0x2bc63f38a970f61 0x152c63089010b79 0xe3c2858acc9203)) (q (w 0x24bc47b83d70a66 0x1ddc340878495eb 0x21c142868095ef 0x21344e588c095ff) (w 0x2c161ca83d89397 0xb0e09f82c30271 0x1dda22ec64708b9 0x67c3be4b07833e))) (q (q (w 0x1f4437687c89613 0x11744f74b0b8f9a 0x2541ca899d0c62 0x27be14185ba88bb) (w 0xa7e12c80b7053d 0x1e3a58fc9df0049 0x17343ae43038606 0xebc1da857e8ebb)) (q (w 0xe41e18a30875f 0x35e28a80d6876b 0x28d2590c42108d9 0x170a594c4211886) (w 0x69c3e145c39696 0x14344304b438f1e 0x2f0c4264b5390c6 0x2dce23d86c096db))))))))) (q (q (q (q (q (q (q (q (w 0xf725bac7170ab9 0x278c6784b79926a 0xf7433f80790afa 0x8fa2bec35911a6) (w 0x2a9c4f24b7b8cee 0xf6c1b884f49707 0x361c497892b0306 0x2e161f286450c62)) (q (w 0x16525c5c4c50f91 0x1fb2484c58d1212 0x1f625c8c789033e 0xc8c3bc4b07960e) (w 0x1e0c3634b93833e 0x1e0e0cd819f0ed6 0x1c9c3a2833318f9 0x2eba199c54b1b46))) (q (q (w 0x364c137878703d6 0x190438281e9171e 0x1c7463e85490aae 0x191439387451282) (w 0x2e4c00a88c91b46 0x1e3468983330f0a 0x2e440cf87810ee2 0x245c2628b090f06)) (q (w 0x25e2199c5cd05d6 0x4540ca4771896e 0x1bc0bc41158136 0x232652c85bc8f03) (w 0x1e2c52cc0830041 0x29625c9c8750fde 0x13142804a598502 0x2e6613e8a2c972f)))) (q (q (q (w 0x222c4588bff10f5 0x1f8243dc5250a3e 0x26e44fe488b9612 0x1ebc0cd87f093fb) (w 0x1fb40d1889e9737 0x8e413e87189747 0x2ee652c85e4974f 0x97a5ddc6df08c1)) (q (w 0x5e25dfc33704fa 0x1d603a825f078e 0x127a12fcaa71699 0xd6457a43c78bc6) (w 0x1f2c51387c90a96 0x25d449783c7072a 0x1ec43e8899d0c8a 0x1f2a2f1c7cd0962))) (q (q (w 0x186c51385490d9a 0x113422385e313ee 0x2a9c2838bc107be 0xbac15e819719aa) (w 0x365c18387cd0f82 0xa0c48c86c08bc7 0xe2c11a857495eb 0x15c4221862e8717)) (q (w 0x1d4c32086b50bee 0x1c9c2dc85551b46 0x183c10e4b4d9b46 0x10244dd421d8602) (w 0x13d42d8826a9787 0x348a2d8cda30de2 0x1f1430882210aaa 0x1d142f887bd0f66))))) (q (q (q (q (w 0x122410e4bcd9b46 0x368c3938753179a 0x17c43de87b30f8a 0x15b43e84bcd897a) (w 0x184c2ab864097ab 0x12246358da30e8a 0x1ecc3e28bcd17aa 0x1f0c3e885f10f7a)) (q (w 0x17c45218612979b 0x9ac3938753043a 0x1ef43d987c51b46 0x368c3a28bd58be2) (w 0x1f0c3e884830912 0x16c439f4bd7979a 0x1f0c5e68bd71b46 0x2cf22d8c7d10be2))) (q (q (w 0x10343e087bf14d2 0x143c36e8409081e 0x290c320843b0e0a 0x1ecc3e287c704d6) (w 0x17c43b287cb0f7a 0x1bb430a86110442 0x368c3a2440d8be2 0x16c42d78b0b081a)) (q (w 0x16f2206c7d10be2 0x15541ba8613065e 0x19ac6ce850e881f 0xf7c3b68b150c72) (w 0x1f1c2838bc104be 0x1eda39fc7b30f8a 0x1db452c87bb0496 0x65c0d981bd0f62)))) (q (q (q (w 0x1e3c36e850b0e7e 0x2f5421d8487087a 0x1c9c3a28597081e 0x10346d185e504d6) (w 0x1ecc3e287650f96 0x16c43e885f10f7a 0x1db4316898c8497 0x2d746d18727037a)) (q (w 0xd7a206c5b10496 0x7ec35c86b50762 0x1ecc3e282cb1a9e 0x18c449a869f0f7a) (w 0x1d14604848f090e 0x140c0cb85f11b46 0x1e3c24084ff07be 0xc0c2b6824b0962))) (q (q (w 0x92e2d887d1081a 0x92e1258db90f71 0xc0e0a780970329 0x10365a384671665) (w 0xd3c1c088910e41 0x5f41a786ab14ee 0x157c5f783b514ca 0x300c6008b88881f)) (q (w 0x1cfe641853e8b63 0x17ec23689290c3d 0x1b2c31147b38842 0xd1456546cb8ad6) (w 0x1ef65ad8a4e8f6f 0x48408e815f03a5 0x1efe2148a0b13d2 0x11a2181c1ad0605)))))) (q (q (q (q (q (w 0x24a4310403d807a 0x2d043df82c88c43 0x24e423442c98852 0x14ec6da47bf869e) (w 0x14ec4e047c388d2 0x1b723e1c4690f86 0x26d438185f50a1e 0x17d61cb83950c7a)) (q (w 0x71c0e58ae11029 0x20560dd8c8e8f8b 0x224628182910a0d 0x102e25c840b1031) (w 0x2142494c32310cd 0x261c19087ef1406 0x1eb40d3883910ce 0x12cc1f286b48f5b))) (q (q (w 0x24c424589c50d82 0x28b2428c6311256 0x1f3a17fc27f05fe 0x29643c588b3102a) (w 0x21d445889870fde 0x22844c585e51036 0x1e2a3d6c8390f5a 0xa0c14088c31946)) (q (w 0x219e47d87ac8fdf 0x206c43389871725 0x262c2f288391162 0x1fbe3d688390fde) (w 0x219e35480c70941 0x206c14187f30bc9 0x262c41c88b110ea 0x1bac0a288668fe7)))) (q (q (q (w 0x11449b48678c62 0x2fc1a7802f00e2 0x22cc01d8233017a 0x1d449b4045836e) (w 0x18c0218041069e 0x1c0403780bb017e 0x39c07289d1008a 0x1160db88b301be)) (q (w 0x1904627843b0d69 0x2c8c6c38b8507c2 0x1141bd81770962 0x22843d688b3036e) (w 0x2e5407887f31186 0x21d4010827f04fa 0x50c458881b0bca 0x262c41c80950316))) (q (q (w 0x1f3c31886470fde 0x12c44b183d8808b 0x1d625784a9071e 0xe3c3788a550949) (w 0x50c0c58a1b0cae 0x206c5dc40bb80ea 0x262c41c88b110ea 0x2b72022c0450f16)) (q (w 0x2fe11083790c1e 0x11649480451311 0x1e72119c2fd05b1 0x41453744818902) (w 0x116c1ed460f8826 0x96c2af8c708e03 0x1e762af8ba88f17 0x201c1ba84831279))))) (q (q (q (q (w 0x8bc11185448f5b 0x157c6388a30845f 0x6660cc88e28f9f 0x1e423f7c87f0311) (w 0x1e4c0cb81af1772 0x1dac55287a30f36 0x1e943ca878f102a 0x154c1e447f38646)) (q (w 0x1ef240dc91d05b2 0x20e627f8b4f0842 0x923f9c7f30f31 0x234c5de4875983a) (w 0x9461e89e490ff 0x1ed63da86229143 0x842458c65111e9 0x7bc0fb81d5151e))) (q (q (w 0x1e54141809504de 0x179437586490646 0x1141d087a70c62 0x2a5c3cf836f10ea) (w 0x1e6c3c9878f098a 0x1fcc3d587a50f46 0x12c43cc8c1f0f22 0x1e4c5dc88f483df)) (q (w 0x1e3a1d0c7a30f36 0x1e941d0876b102a 0x65c3cc8c1f0f22 0x238a0f7c1ef0a06) (w 0x1121d0c08511d6 0x2f141eb478f975a 0x83c232847909e6 0x18c436f893506b2)))) (q (q (q (w 0x12cc25a880289e7 0x3554192892c8967 0xd3a3cac7a1096b 0x2ce4022479b8f66) (w 0x1974497890e8f4b 0x7be07d81ee8f67 0x1c4465247f390e6 0x22ce2968d2490eb)) (q (w 0x1122f6c5ed0089 0x17542f644a7894e 0x1122eac4090a16 0x7bc61447f58fea) (w 0x230e1f68afe83df 0x112475c39507b9 0x9466a46b18d62 0x29ec2d848fb84be))) (q (q (w 0x97c2f1492984b6 0x365c17582bd0f8e 0x65c47d8aa1032e 0x365c15e82eb0f8e) (w 0xf1e1ca83c684bf 0xf9c2de8335100d 0x24de5788cd48bc7 0x368c39385550bc5)) (q (w 0x24ce49989368bc7 0x24e6431828d10c9 0x1daa49ec19f0f09 0x1e423b5c76f0336) (w 0x1dae3b581a5033e 0x258e28a85bf0de5 0x71c0e481c50d29 0x10442f886dc8d2b))))))) (q (q (q (q (q (q (w 0x12ec2ce86f4930f 0x51c1cb84a09313 0x183e0a2860e9317 0x1b2643286c910c1) (w 0x289a4f2cad907b1 0x1122ffca090bfe 0x1454373496f92de 0x10a621480449437)) (q (w 0x112155c2ab0089 0x17f402242b18562 0x17a62f480448bfb 0x1122f3c5e70089) (w 0x145402245eb8bd6 0x18162e686048a2b 0x144a48dc91b0089 0x177c02245138b9a))) (q (q (w 0xaee2e682ba8bbf 0x11221bc5cd086d 0x109402244218842 0x10be2178044884b) (w 0x112216c42d0089 0xadc02245fb8bf6 0xad615a8044856f 0x14624efc9df0089)) (q (w 0x17344fd45198b9a 0x283e507804493f7 0x112513ca6d0089 0x2b0402247618ec2) (w 0x282650480449487 0x11252aca650089 0x23940224a59965a 0x299655f804491cb)))) (q (q (q (w 0x112506ca0d0089 0x17345954a35946a 0x1aae355804494d3 0x11235bc6b70089) (w 0x231c0224a6d95da 0xeae2e683aa918f 0x112537c5cd1691 0x17341a34a3d947a)) (q (w 0x29ee2e68b64868f 0x112173c2e70089 0x20c402246d98db2 0x2a965a080449063) (w 0x11255fcb3f0089 0x2b3c02242bf857e 0x1d5e2e687569583 0x112565cafb0089))) (q (q (w 0x173443749dd93ba 0x2aa6554804490df 0x112567cbd30089 0x25340224ad9974a) (w 0x1bce3798044929b 0x11256ecc0d0089 0x17343a14ae19816 0x291e52380448e87)) (q (w 0x112489c9130089 0x30ec0224aed9666 0x2bfe61e804495f7 0x112505ca0b0089) (w 0x26b40224b0b992a 0x2c566ba8044935b 0x32b2595cd730089 0x21dc0224b2d8b9a))))) (q (q (q (q (w 0x2cce6d5804490ef 0x1120edc1db0089 0x1b140224025804a 0x2ce66bc80448d8b) (w 0x11241bc8370089 0x173427545838b06 0x2cf667b804489d7 0x112479c5cd11e5)) (q (w 0x173421847558eaa 0x11262e684488863 0x11259fcbaf0089 0xc140224037806e) (w 0x1ba63748044860b 0x11237fc6ff0089 0x173c022496192c2 0x29fe2e68a7e8b9f))) (q (q (w 0x112227c44f0089 0x2af40224b1f963e 0x1b9e3738044957b 0x1124e0c9c10089) (w 0xb240224adf95be 0x35e06b80448593 0x21ea3dfc7bf0089 0x103402245cd8b9a)) (q (w 0x18863108044881b 0x11243dcb290089 0x103c0224b219642 0xcce1998044881f) (w 0x1123dbc7b70089 0x32f402247c38f86 0x20e641c80449653 0x112450c8a10089)))) (q (q (q (w 0x23ec022479b8f36 0x24a6494804491f7 0x1125a0cd350089 0x258c022425f84be) (w 0x17fe2ff804492c7 0x3352022ca1b0089 0x7744d24a1b9706 0x2d260338cec934b)) (q (w 0x2d6e322850d1901 0x2d76444847b1129 0x21825b2cc650bc9 0x16e25c1c863040e) (w 0x216a2ddc5bb0e1e 0x29ba387c8651076 0x13da537c349073e 0x6bc5b54b858e62))) (q (q (w 0x2e9640087d49727 0x2d405b89d118ad 0x32844b2825c9753 0x2c1a12ec7b91092) (w 0x232212ec25d12ca 0x6943bb49658a92 0x2c1e1a38b36834b 0x257c58d838713e5)) (q (w 0x140c39484b1152e 0x6924f0c3df13c2 0x140c2838a9707fa 0x1e5c3dc81971092) (w 0x10242f341a584ba 0x6940d3884487fb 0x1320d2c25d0f2e 0x1366d187451306)))))) (q (q (q (q (q (w 0x20f212ec8491029 0x2b2441149f38646 0x208a564c087010a 0x2cde0438b1b8656) (w 0x17d25d6c25d0eee 0x2f14472846101ee 0xabc1ad88fd009a 0x20fc3fb88470032)) (q (w 0xf6c1ec86df0f2e 0x92026c631126a 0x24d4377804d14f6 0xf7c12e87770c62) (w 0x210c1c3836f0702 0x132c4fc884f098a 0x141c4248503152e 0x212a026cbad035e))) (q (q (w 0x3de37788fd11ca 0x27c44dd80c90be9 0x23f407b835b0822 0x6459b83d907b6) (w 0x13449a87370eb2 0x210c427863100f2 0xe044fc836f070e 0x2a5c26284cb07be)) (q (w 0x211c28185070962 0x6bc424883f0fee 0x136429825d0eee 0x21344f082851635) (w 0x213c12e877714da 0x6bc283850319ae 0x23f207bc04d1092 0x16a407b42859592)))) (q (q (q (w 0xa144258a011582 0x335c42780250032 0x1ddc4248b930a06 0xa8207bc1af04ba) (w 0xa1442580f711ca 0xe04012884f0032 0x140c54b8cd7070e 0x141c12e87771726)) (q (w 0x141c5838849035e 0x13642481af009a 0x211c5dc89f31045 0x1f640d2883f0fee) (w 0x13612e804d0eee 0x9207bc2f31459 0xc8c5b7425d898a 0xa8625b8d86850b))) (q (q (w 0x172a110c2211a45 0x2a12157c3d707be 0x3dc311438787fe 0x1762265c27d07ff) (w 0x15a41c345a9859a 0x1bbe13f8cd0870f 0x1d6616b8c7305a9 0x1792411c1191015)) (q (w 0xca40d248fd8d36 0x252e4a5818c93c3 0x2a943d280d31415 0x1ddc68780b881a7) (w 0x21241f483eb109e 0x27cc54884e493e7 0x1343dc49f3834a 0x27cc548c845150b))))) (q (q (q (q (w 0xd441c2806500be 0x2bfc56e88c70ff2 0x27a41a784b1071e 0x10a450784a913be) (w 0x34c3d282b7157e 0x2b8202fc8490a2e 0xde06987a5006e 0x20dc3fc8c1300bd)) (q (w 0xadc21489e915ba 0x17e42480d30f4a 0x34c0b28add13b9 0xadc506805e856f) (w 0x3445054037806e 0x12a40348add0ff2 0x20f202fc4291672 0x2b7406887f91826))) (q (q (w 0x2b8a034c4291416 0x13942668763090a 0x211c6d186f10ea6 0x17c25881a5107e) (w 0x14541b6836f0aee 0x74c0898797118e 0x2c742f585ef006e 0x282c03489df074a)) (q (w 0x1a6548842915ba 0x145c1b08b230f71 0x17c42488c7006e 0x142c4ed403780d2) (w 0x1a621f8a3680bf 0xade1bb83570a65 0xed21abc5a10799 0x17c432543b5852a)))) (q (q (q (w 0x10fe1858824879b 0x4600881a91015 0x16c2242cbb10bb9 0xa3c68d817d058a) (w 0x3374451428f8526 0x17ae20885da8527 0x1ff2325c75d143d 0x1f1a0aec15d02be)) (q (w 0x16645ad483f8372 0x27762a9861293b7 0xa042e584011869 0x7940f081e704fa) (w 0xa0c457852b0a52 0x287e15185e893e7 0x1e0a552c32110bd 0x2e840cb87c71952))) (q (q (w 0x1f1e0f381e503c2 0x61c0de8c8d13a5 0x190c4ba82d909c6 0x2ef403c899d07be) (w 0x79446e888d1156 0x21240f0817f03ce 0x315469d8beb11a6 0x7ac0f281e703c2)) (q (w 0x149c2948aa50a7e 0x19c629485270ce2 0x315469d8ad505b1 0x21240f281e703c2) (w 0xbcc4cb8d3a91bb 0x265e0f281e103ce 0x2234453867111d5 0x36bc3e3816a8ce3)))))))) (q (q (q (q (q (q (q (w 0x1f1e62a88b71092 0x25fc3388beb1155 0x278c49787c7115e 0x23741a880790c8a) (w 0x265c47e8c3f10fa 0x2a944248c55116e 0x150c46b467182fe 0x79c208846506a2)) (q (w 0x14a40f281e10a4e 0x149c173894903d6 0x434446834d0a5a 0x7840f381e50cd2) (w 0x19c4552884900f2 0x19a601285028a87 0x2a942a184e3107e 0x138c50f82d689c7))) (q (q (w 0x21244cb852d0a4e 0x14fc45344e3954a 0x149c27187431812 0x79c0f089970a52) (w 0x237c33881eb03ca 0x22bc62a88b700f2 0x190c552817f0f8e 0x25b43f344e380f2)) (q (w 0x27cc47a44e389c6 0x315445b885f02d6 0x19c62628be08a87 0x217c2a183211091) (w 0x140c2628d3c8a87 0x138c0f281e103ce 0x1402271c543032e 0x7d45b2454387be)))) (q (q (q (w 0x149c00a8b6f186e 0x7940f381e10a52 0x3dc5b847439092 0x2fbc345874304fa) (w 0xa8c27183250646 0x149c2968a4712c2 0x2e9c1c782ae8a5b 0x81c455858f1082)) (q (w 0xb64078847106a2 0x7d4321892f17ee 0x30dc03c86450ada 0x34ec191801516de) (w 0x14ac2948527116e 0x14b4190884909c6 0x27ec0f381e503c2 0x786294834d0a5a))) (q (q (w 0x217a0f2c3250d15 0x138c0f241e183c2 0x166426941e590be 0x1d8c44c41e7896e) (w 0x368c37881e509c6 0x882157c1e1115e 0x18b44f785b907e2 0x2264438880d0a3a)) (q (w 0x7941c6828309c6 0x294400a8da30e4e 0x78615781e1115e 0x11820f2cd9b1015) (w 0x1f7c3f8847b1002 0xabe53586308443 0xd366c384b710b1 0x134e3f689cd0719))))) (q (q (q (q (w 0x92271c4a31765 0x78440a451d886e 0xd24264851c8a4f 0x14ae0f085c28a53) (w 0x28fa1a7c1e1069d 0x7844fc452d83c2 0x170e0f08a088b1f 0x32007c1e1001d)) (q (w 0x784004400d83c2 0x18b60f08a688013 0x20c2345c1e11645 0x784561474383c2) (w 0xfde0f083f68f8f 0x1c8a3f3c1e1169d 0x7845db472383c2 0x20360f08ca09017))) (q (q (w 0x26c240ac1e11845 0x7840d5483183c2 0x20de0f088368357 0x274241fc1e1152d) (w 0x7843aa484983c2 0xd2e0f0834a8eab 0x952363c1e10d8d 0x784187425583c2)) (q (w 0xa460f08290861f 0x323a42fc1e11805 0x7843df487183c2 0x16c60f085b08f7f) (w 0x286a43ec1e11121 0x784253488d83c2 0x20e60f08838894f 0x1e6a448c1e111f5)))) (q (q (q (w 0x78466b479b83c2 0x22860f088a09133 0x24a22ffc1e10bfd 0x7845d448a783c2) (w 0x7860f0828e9157 0x8ca147c3c10b55 0x26942b942338202 0x32c557841c8783)) (q (w 0xd6410782af087a 0x13dc354804f0122 0x107632f89d48197 0x28b22b9c9e507b5) (w 0xc8c42a48af85a2 0x235e2008cd2916f 0xcec19c88d3077d 0x113a19cc8b7104e))) (q (q (w 0x2d2c570834f089a 0x215219dc51514b2 0xce619c87dd064a 0x34a3eec06d0a71) (w 0x173a413c5150646 0x2b6417845cf884a 0x20e2178c1e30556 0x14b42544855804a)) (q (w 0x2ba442048b7873e 0x17b457682c1062e 0x1447282290bce 0x1e3c1058515000e) (w 0x2cf42df87428583 0x14541a28a35159e 0x266c21945bf91ca 0x1c01882c10b7e)))))) (q (q (q (q (q (w 0x27aa105c78f0416 0x244c5c6834f004a 0x23943c7832304f2 0xb061058515168e) (w 0x2c57685bf0865 0x9e44d68b8d0752 0x14545a3878f0646 0x17b2160c2c10416)) (q (w 0x16fe3c7851505d2 0x1e3c28a82e91469 0x36c21947438582 0xb043c785bf0e86) (w 0x1c8c47840db8016 0x2b7c17485ed069e 0x8a611485150aca 0xbbc17482f11299))) (q (q (w 0x23943c785150452 0x732114c0db0582 0x26b215aca35056a 0x36c15a822915d2) (w 0x14543c7820b0582 0xb7c31185c281b7 0x14545c6834f0dca 0x2bb455585c28417)) (q (w 0x2c58584330416 0xd3c1c183610752 0x36c28a8b8d135a 0x17ec554861e8417) (w 0x15d437942298416 0xdaa15ac5ad03ba 0x26b421083a9000a 0x82c1a280db171a)))) (q (q (q (w 0x19340c642c18a2a 0x3c40cb895111f2 0x11b4281832509fe 0x2b4c1b58aed14ca) (w 0x22cc3a48a610ac6 0xe3c4b78351173a 0xd1406d8b8d135a 0x179c1058a35141a)) (q (w 0x8a416085ff0a2a 0xbb41428aec85bf 0x77423689af0aea 0x25bc16f85ad056a) (w 0x82c51a8345171a 0x287416082290a2a 0x82e28a8b8d135a 0x145452287f509fd))) (q (q (w 0xa1628a8ace8453 0xa144b183171225 0xd141a48a351582 0x82c114858b0a2a) (w 0x77c1558b6e850b 0x80c15c42b58a2a 0x145459f82b51082 0x8a454e834e8407)) (q (w 0x2c12842b5850a 0x22cc5b78b0b0642 0x202c173822304e6 0x1b941c183611582) (w 0x162c06d85150686 0xa14105822904ae 0x51c0c540db856a 0x3cc07c420b8116))))) (q (q (q (q (w 0xfdc27f40f38672 0x88e42485c681f3 0x8a6145819f1459 0x190212bc601069d) (w 0xe7c1a7427384fe 0x107c43c84a8850b 0xb061fb8500856b 0x1da16fc4a308d9)) (q (w 0x149c3b540778382 0x1254173c2bd0383 0x38e21180e285d3 0xbb6267844708d9) (w 0xd0416d804f14ad 0xce4481869b0a36 0x214417f864085df 0xbfe19c81a705e3))) (q (q (w 0xd3a18bc5151299 0x21ec2e143839662 0x128e28a800b085a 0x15d615c89bd0405) (w 0x15d44a681df1a99 0xd0c5c683bd049a 0x145457684210706 0x15d64cd84a30eb6)) (q (w 0x15d21c1cb210705 0x16843ad83bd1abe 0x266c25183830a2a 0x2e3c4848864877b) (w 0x8d405c86a113b2 0x253400682031ace 0x5428a89c901b6 0xb1c5a487ba8173)))) (q (q (q (w 0xca405c82ab0bd2 0x17458f85a1077a 0x9241278a6d0786 0x73c033806b049a) (w 0xe0c5c6899b0946 0x1b9c55e405d8a2a 0x17428a83830746 0x8340ee89b680bb)) (q (w 0x17b459f82b104f2 0x10b44e08b330f86 0x2e344cd805d039e 0x17650585150706) (w 0x71445788470041 0x17945ca809504de 0x19e19c86451282 0x2a9c66a8ab1069d))) (q (q (w 0x264421d8b8700d7 0x3ac2a580a707d2 0x5ac423884b0c82 0x9bc0e282171872) (w 0xa0c32289411332 0x2e619c838d1306 0x1b54422843b00d5 0x7541f183e907ce)) (q (w 0x214c425830101d6 0x260c14187f7108e 0xc94434406b8672 0x21c689806b0e76) (w 0xa0c03389cd0172 0x234319406b871a 0x326a05cc3390126 0x3ae19c80b100aa))))))) (q (q (q (q (w 0x3ac101c3250fd9 0x297c05c827110ca 0xb6416a816b018a 0x213c17288c513ae) (w 0x190c03588ad102e 0x1ae322894100f2 0xbc210bc1ad1039 0x99c17742358672)) (q (w 0x13dc2f28a2d011e 0x33f40c44249821a 0x1842126c339031a 0xaae2a8853306e2) (w 0xac624d84ef07ad 0xb1e15185ef0bd1 0x1284027821912a9 0x11dc4da8c1b0936))) (q (q (w 0xbc619c841108fe 0x7140e58c191021 0xef65da89fa8707 0xf941058c9b0965) (w 0x18c436089c50c8e 0xce454343e38672 0xc41b3878e87cf 0x125417140319336)) (q (w 0x1f341918527002a 0x1eac19081990f12 0x46409089950fda 0x243a0ccc99b01e2) (w 0x59439244a391a6 0x58c432453382c6 0x1546058801482c7 0x1b022bac4c5113d)))) (q (w 0x227a0c9c19307a6 0x1fb43e681a30ce2 0x16fe03588f48b17 0x28a42f3c10d09ed) (w 0x68c3f6464d8fda 0x1c8e089846c8ce3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,8264798949741574537249),(10,1425454),(12,14362787926),(16,8782530966338077492384473463119886),(18,121510666362994),(19,8892371089404626256054),(21,123314123386405015691821122),(22,1040418382992457758),(24,1058472920454586482),(27,986406528108871734),(28,1121528814205984944),(30,9187577554025263587538),(31,7416311777694326096007),(34,1121525515335147634),(35,1058466873409495179),(38,123707273224246),(46,1058472920454709362),(47,13208990287238907355206),(48,4462669910881376409422315299922059),(51,819681523614875679),(52,12618036868312149450837),(53,9150666050926557913120),(54,359),(58,66196436950019579624816654),(59,37222603128302498343133486592224739464),(60,420),(64,16926990828142991851642902),(76,131953543487662),(78,481941791085092944),(79,86871284777103),(80,48362899542837422277607558),(81,508937546298998801),(82,12618090910408166268998),(83,15053052125886106181698),(84,8670987639222433071242),(85,136905372786869),(88,25840670990362),(92,1751926095852224527),(93,66196436693305051794628622),(95,277330306792439746886575341625),(101,2312449737668424188720867010928662),(105,8338914727845095194738),(107,1058472916428152946),(108,123155504037921),(109,1058472921126355058),(110,64987511238522682488291475),(113,64987621918987124745617555),(116,34458297019174949755412514),(117,963133975028233171429191049239),(118,54407565547911714012545164),(119,64078972100324597892792456),(121,15089589791725851959306),(123,12415533088),(124,123709823811729),(126,1288077325338140697),(138,5903674260600472608903),(145,481938492549750801),(150,33853612518726031995322384),(151,1121523862779265176),(152,1270064576364503050),(154,58830449360938),(155,55617266144289887205113992),(158,53330005327897),(164,19948530537361227068293126),(165,8670960626971792859293),(170,1035928528602734689),(174,986390583647101062),(176,183632065593358),(177,1080984317495238768),(180,67707889390457443955507230),(181,66524144861216),(183,72544035498893657992716330),(186,66496823744058005826723980),(190,136905574195431),(196,1288047087694594070),(197,1288047087694594062),(198,1288047087694561294),(199,1288046537603203086),(200,85772108693537),(201,3579064714897765089295),(204,8855477605104557809776),(206,31133418919791600020480025),(208,53332488216593),(210,12214255649),(213,986399382491603098),(216,5866753748655930482823),(224,1013396788114292769),(225,104580717184511244448808986),(230,91819019944070),(231,94018043199622),(232,98416089710726),(233,124804368777350),(234,222108060024866),(235,8855234388181939994758),(236,8634067138825045057740),(237,1116972981198831730),(240,1121528813869998255),(242,8264852994036614610977),(243,4169446099150908547104),(244,194621209362531),(247,1013393482733314071),(253,1842034376712790050),(254,10847144907794660253702),(255,10847144912192706764806),(256,1121523314097250473),(257,131953945608222),(259,517972787932479526),(260,1040455773166362759),(261,1288079523354763275),(262,819750800968704134),(263,56630755123222),(264,7017998479299053705291418459914246),(267,5866771763054372855950),(268,183624683593798),(269,7302553858654636807934968194465862),(270,4237642503471852493875556038549682849250222114),(272,74961296734192629461532694),(273,1085497266796888209),(276,62126165319697),(278,594274089419844137426158207116),(279,127006882013353),(281,11437526309087280939033),(282,30226724568569435916599321),(283,6825804267362915311648),(286,1117015863494377505),(287,163834346430474),(288,93693817303194937204064271),(289,1116994972370542679),(292,34457595844717575797997599),(293,136349911769201),(294,1002817873374779577945752330262),(296,837765199746654346),(297,8670879544034477555811),(298,98967926169768),(299,1121531011081502901),(301,1121528813870252205),(302,1013431426622922866),(303,86871888511009),(309,66528171884636),(313,1842027226464641058),(322,1058466323184050376),(326,62129588412464),(327,1085496168627806413),(328,1085491220087267537),(329,1117015867520909405),(333,465522895143708307142464802077541291606022),(334,7564079388915934544008),(335,594274089530533616215502471304),(336,53332421509152),(339,168228903346194),(340,168232929878034),(341,113652235457531251960594505),(343,47834259308566),(344,856755456070499198565796626502),(345,50583642456090),(346,1035948325248606362),(347,13208332681419567013961),(348,837769598330101906),(349,819754100241612915),(350,86871888822305),(351,9187577556224219463794),(352,1013430876665806993),(353,815239503753166984),(355,124252666609715),(356,4462672395527901296954936875171954),(366,102266997989522),(367,995415928602189974),(368,13208413748962376736809),(369,708174244735740890134583042080),(370,8855473083357954695207),(371,123705662570529),(372,10604445729),(373,86871888756769),(374,8265136760400725508246),(375,8782565635006296249892509514383366),(376,3858483556694910338239653052797115670122872838),(383,3689785713936698720281),(385,716158662482206859),(386,9187564043223428407410),(387,1085491215858892833),(391,1035951623783448776),(392,136351858475181),(393,14429577351),(394,846816880043695580120248672326),(395,9150643533478043730034),(398,8486322008206566809616),(409,614085059352408815355757338655),(412,67),(413,8892389116448727556210),(414,2332724718724998253256490438705158),(415,136351925583929),(416,10551929453568162258958),(419,136903225057395),(421,1035951624186159304),(422,981886979858366496),(423,14228750536),(427,72846451592402332255076492),(431,100957333674372041076719688),(436,120960977133715),(445,7416298266895443984529),(447,1012735900393173226457181380626),(449,196828017123363),(451,9187564045973415370897),(453,136355549880457),(454,62126165450784),(457,4427691511731091472418),(461,517972787127312415),(462,100957481266341228285886534),(464,100955858443749600448995345),(467,1072108970797892674968132771862),(469,70730278001254219290083443),(471,1630361895557537869),(474,9187564043224904753297),(475,15200626076826045120544),(476,6899802945829683224716),(478,9187523506980235903091),(479,1504242962169978911),(480,74962293200719305894133932),(483,856755456439438584738992103455),(484,4206308036808745959447),(485,1540279456911474758),(486,4464630027629118283801),(491,183623811153990),(492,183623811153934),(493,183623811121166),(494,183623408467982),(497,2028481148239097677074515515138071),(499,247614305093047990154204168202),(505,544997684500242524),(507,123709286916241),(509,1288125153087315990),(510,134155586125907),(511,136904767307808),(517,58829979705429),(518,38386042735230309766337391595998986354),(519,9187564043225575850098),(523,517970588104065111),(524,12470404365078758055954),(525,12470512451469814947858),(526,6288161063098064325695458599387167),(528,118211795902578),(530,120410819158130),(532,120410953375858),(534,118211661160562),(535,120410684416114),(536,8486484175187554664563),(538,102264245854289),(539,981901281160478835),(540,120402764980251),(543,9187316319954417287321),(548,134704335847539),(549,7859263322892843270280),(551,1058466873409724530),(553,111230030553349177599197214),(558,3948013107171844939802),(559,123323420558933362301485088),(560,1540279456911474710),(561,1540279456911376406),(562,1540278906820018198),(565,968389382095683719),(567,63140763971218915807341201539184787522),(569,1040449725516931207),(576,12618117929805699014681),(578,111834161457776018038775858),(581,123314123386405014953541657),(582,1116994972370608217),(586,123155906756641),(589,1558296054712647754),(590,6287829257686186671554329472974882),(591,1558296054712582170),(592,1558295504352788506),(593,43985163116575),(595,8634089656823047585906),(598,66194370657973198062354454),(601,117269494288334069109948482),(602,123155503652897),(611,66196547657538609962229900),(613,136904768364576),(614,1585320401323098144),(616,1657386792460615727),(617,74962256073004386170961950),(618,7933045807684426907800),(620,53332421574688),(621,1585320400987529296),(622,1585333595798208585),(623,29319845686869884500394006),(624,1504264404458881038),(625,995413179554685074),(626,1585320401323032608),(627,8634058098082430205982),(628,100954161428872561898864654),(629,9187559539076595515507),(633,2089335806503787954629580826001414),(634,1585320401323098192),(635,17594266599438),(636,14508844000472858901004302),(637,2066251526631850164238),(638,16926990841650492131688462),(644,1085491220019675281),(647,194620672491619),(648,194621209395299),(649,15705333875),(650,129208120270962),(651,15705358563),(652,15436898419),(653,10551929453568162258970),(654,8154442783510117376146),(659,15100780689),(660,8154429270511741804690),(661,1085496717980836020),(662,7933050323380293140618),(665,8855423546513719083120),(672,12618090917005437362198),(673,123709823385681),(680,95659659354138),(684,13282160193960348811304),(685,13282196222757367775272),(686,13282196226605859799080),(694,66528171720760),(695,30790016974870),(696,66528238829624),(697,6774572423133787505701352387002382),(698,8855432571305293906016),(702,3948067150367910387726),(704,896305162765683222398009425960),(705,127243907139973097386860582),(709,72543629796640771955097633),(711,132506252378321),(713,544999334170427496),(719,4132561623149539819554),(722,1058458625931436205),(723,111230030895666729744859183),(724,111829918476946136319320103),(725,1085496168627806416),(726,131957301805228),(728,9187564043223227007144),(733,911160140858078926698029908002),(735,9150666050926894563360),(737,9150643533480191475826),(742,1666451723256750181),(743,1121520566727778418),(744,1062978718434410635),(746,97863179329587),(749,63779392602162),(751,134705409843314),(752,69519064483546403141206063),(753,544997683224977441),(754,432),(755,391843406298734606),(756,134155586650226),(757,522480784801194034),(758,124258908258418),(761,13872496542212319518776),(762,156546838469044241108595462569802571333638),(764,1675405039932162132),(765,136905641074802),(766,136905640812658),(767,9150643533480057020530),(769,68008940267284170283606047),(770,134704402956403),(771,136355885252788),(775,104584702257691367991140371),(782,1121530463808970936),(784,75264635327069211141005426),(786,1121530463204581529),(787,129758144053347),(790,1121528813870358643),(792,428),(793,14351864145614343323654),(794,1771099121151472033814),(795,1035914782559182865),(796,213311967002658),(797,4206308036808745959442),(798,14942159955973048975366),(799,15089733908562725388294),(800,224856839094306),(801,3449143),(802,424),(803,3514655),(804,3547439),(805,9187564043226314358899),(806,72541378852456033413357600),(808,2730433400723600564246),(809,123155772473377),(810,3350811),(811,3383583),(815,1117015865104793657),(816,17594266632209),(817,846853145309220565352855535686),(818,282284484801071862511349022752),(819,14499591248083033849922),(820,1013429777355505778),(821,3187043),(822,1035914782559297551),(823,3186983),(824,1080950779504500769),(826,3186987),(828,3350827),(829,3383599),(831,463901001343385614),(832,31133049948863736691679246),(833,34155991687194967395319822),(834,1085496168627699915),(835,4132543606551738720290),(836,3186995),(837,121510733349021),(839,3350835),(840,3383607),(841,123709890977992),(842,247723820377620494),(843,1400660170740457503),(844,1292563332980850710),(845,3547447),(846,102265185378337),(848,131956428898385),(849,1080992018707652811),(851,3547457),(852,17594266632214),(853,9187537021627811831922),(854,3219787),(855,1117024664621293736),(856,118207567519858),(857,1062978719844090060),(858,15052993570294320398402),(859,9187564045425672831090),(861,391232575514785414669884710934),(862,6774587281134563412350251209130054),(863,3318099),(864,53332220182560),(865,3813882065300745560858799776979027927192846367),(866,1053963273782337650),(867,132506251927705),(868,108207716328594868718551110),(869,136905372598441),(870,62129588469840),(872,3187027),(874,14942313105852063088706),(876,136901480063090),(877,1121520016501768337),(878,63779392733266),(879,3514711),(881,129758143275051),(882,127008761258150),(883,1121525514999603314),(884,75264524655623512339390578),(885,3514715),(886,544999334170386520),(887,59485386977857125842466692342934192162),(889,8671014676764995158130),(890,7785513052),(891,1121528814205984976),(892,986403780672577675),(894,711649014735487006),(895,9187564043226246914162),(896,12322825909438941159438),(899,1044962122311319752),(900,1302574),(901,62129588273200),(903,1080987068354199584),(908,26391433527334),(909,3416427),(910,3481963),(911,463901001410535438),(912,1085494518957662409),(913,118211594100883),(914,1080944184179867760),(917,463901001343385631),(918,85771705991302),(920,819734300642762767),(921,7674750867052342616200),(922,252227419736555537),(923,3449203),(924,14020070494803673833564),(925,544997681010171936),(926,19949268501703615915835398),(927,8560329705972183736494),(931,13872496542763753201752),(934,1117015867252736089),(935,122408203798455938494070850),(936,3357699279667662995487),(938,8043744285425212391538),(939,9187559539075991535731),(940,767611684168065468537604784168),(941,1080993112984207494),(942,136905372541043),(943,1657386792460812368),(944,1121511768218574962),(945,1585329197751697440),(946,63779258589276),(947,136904701190297),(948,1058470171877408877),(949,86871620321313),(952,544988887333396560),(953,4464621025927824343072),(954,34155991763780352531103776),(957,136904768413849),(960,8117288054694580723851),(961,8892344039765488967711),(965,9187564043226314358957),(970,123155503128600),(973,9187446934790850691186),(974,9187564044875917033643),(978,1017933926738837618),(982,20106683054462959648310731838455087138),(985,1292577078218448927),(986,1121523863047790743),(987,126458267345010),(990,126458267320529),(991,75264155635162102235725938),(994,199027308847139),(995,986403230916870298),(999,9187564043226314358960),(1002,12618090910408166268950),(1003,13208337187767973240879),(1006,56631426072614),(1011,132506252443860),(1015,389297983337239242732536258241463918411782),(1017,68008792679818029053501463),(1020,819735405792378934),(1022,102264380407942),(1023,113652604392412726822797415),(1024,343),(1025,14315123807345938333762),(1026,14206428078128464511811598),(1027,66527433523256),(1029,1085495068646342832),(1030,123705595469969),(1031,1288055334098952214),(1033,1666466566462398514),(1034,98967590625448),(1036,58830046847058),(1037,51510039290509598987455077833026879522),(1040,132505983885488),(1041,67707778687504694805348448),(1042,102266662387880),(1043,71032915284528045936205938),(1044,12987052816778924843040),(1045,30789479956497),(1046,1117024664419754081),(1047,1292595222442418224),(1048,8302003221998886633617),(1049,128108541436114),(1050,116009685147786),(1051,8523382168583935721586),(1052,8892366595152122929266),(1053,62128917250080),(1055,123709890822301),(1060,132505379938449),(1064,123314123386406113793802265),(1066,8892366595151988711538),(1071,98967590600871),(1075,409868250168680467),(1077,11142914386688873906190),(1078,1499182),(1079,136904768725107),(1080,123705796829329),(1081,963870386419859479),(1082,960749673774033640112840310822),(1083,1121528264047370354),(1084,126458670014677),(1086,132506252435616),(1087,58829979648070),(1088,4169401058204483706912),(1090,819742001720664094),(1091,12618036865013211652127),(1093,981871589849776161),(1094,123709756219537),(1096,8302003195060381950066),(1100,1085491220086784157),(1104,1013431426623348850),(1107,9187564043225106022514),(1108,183632469254214),(1109,4300328926383309274431919636971656),(1111,247724370401951767),(1112,6899415588424852430870),(1115,581898317464849823625718743178),(1121,4169428079252425007121),(1123,120410953269362),(1124,62129386946608),(1125,1504264404458881094),(1126,196819561537571),(1127,3911160127231346622474),(1128,3383655),(1130,64987437370481044064665735),(1131,132506251927697),(1132,74962256293718157952106630),(1133,2941215),(1135,3449209),(1136,886440030384621484789832400926),(1137,1288047087694561297),(1138,1058473471284658290),(1139,34155733486820580227538966),(1140,1121528812594897041),(1142,12322934004627232448586),(1143,10671235121),(1145,1121528813870276723),(1146,1531950),(1147,3481959),(1148,8892344068353730928655),(1150,311),(1151,202317723664401),(1152,36574175471421786637598734),(1153,3547423),(1154,11142297321521979711530),(1155,827035228664883612133678768142),(1156,581900130225930512271197724686),(1157,1441214006924009504),(1158,827035228702344553834146553870),(1160,1058466873409265803),(1162,118210990121095),(1163,123155906691105),(1164,4464621021529240895520),(1165,842271545871089778),(1166,1396182408629731366),(1167,1558304301452582938),(1168,118211527385238),(1169,126457864577158),(1170,1058466873409249419),(1171,2066251534878254555158),(1173,3514721),(1174,123157785804833),(1175,3481935),(1176,1585320401255899168),(1177,72846082387277389140992030),(1178,3514703),(1179,8301935639966459764766),(1180,1080992565912412208),(1181,86322065752154),(1182,1035907085977788447),(1183,32156760381857084095141031881339835385907098271750),(1184,3481903),(1185,123707541692575),(1186,2029358041783033077782),(1187,14508844018487257410486286),(1188,3449175),(1189,26599578134303431016497166),(1190,1117016964482875506),(1191,3383639),(1192,1058472916629209118),(1193,1585329197751664672),(1195,1504253408201777166),(1196,8855495625552462184620),(1197,9150593984536427307062),(1198,436896997509955606),(1199,3416445),(1202,128100688592944),(1203,120410952876179),(1204,9187564045425672847533),(1205,14430126215),(1207,1062978720179241074),(1208,3383631),(1209,4427691511731091611682),(1210,3416411),(1211,8043600154838469697559),(1212,544988887400505424),(1213,136351925338169),(1214,1053965468711075873),(1215,13208413754460270542886),(1216,1288055334031802390),(1217,136351656902713),(1218,8633787858466026315806),(1219,544998783407841367),(1220,63779258458189),(1221,1558295504352436235),(1222,202317723697169),(1223,1085495067505434797),(1225,14428987415),(1228,3481969),(1229,127008022642823),(1230,416),(1231,75264524655623515695136942),(1232,6494024117452704669832),(1233,544999332492271641),(1235,833263249520951440),(1236,264949393987743655112111964166),(1237,198468560027682),(1239,9150666051479267508390),(1241,17044175241230),(1242,247615514018863101733507317766),(1244,1116979576859156510),(1245,1666398390298755122),(1247,14430126103),(1248,1017931725836279922),(1249,13208332681418425950255),(1250,53332488683552),(1251,129207784136843),(1252,129207784038539),(1253,96723216208173269390852128),(1254,1116992773749678110),(1255,1053963273782313099),(1257,1558304301117038618),(1258,11437373169657520209951),(1259,1117024661197946937),(1260,131951059410991),(1261,517976086736068650),(1262,13872496542763081728041),(1263,986406529451376754),(1264,10670751777),(1265,3449191),(1267,450385254390497290),(1268,120410617782426),(1270,10588822942266880737311),(1272,517964540790104090),(1274,16710967353),(1275,1121530463741853896),(1277,136904768651379),(1278,931005871429635979609993838622),(1279,8265123216607433457694),(1280,15101173920),(1281,247723820176367641),(1282,1085496168560730313),(1283,15100805201),(1285,120410952876146),(1286,124259646742642),(1287,1017933926604423282),(1288,1013430326775750810),(1289,9150638968851158327395),(1290,6715263390866586460175),(1291,10551929440923711389721),(1292,32342160285446053338234894),(1296,118210990096519),(1297,53332421525578),(1298,2028466291749516060052333485178886),(1299,1117016966630621298),(1300,1080950779504091151),(1301,36573880323514957749043234),(1302,3758489632),(1303,1630365194696540234),(1304,1121528813870252208),(1305,8486340043495864393742),(1306,124259109585010),(1307,1540287703315832914),(1308,30789479899153),(1309,132502963167313),(1310,9187537022178641166450),(1312,1080963976328511545),(1313,1013430327111688306),(1316,1121528813870399662),(1317,1657386792527863855),(1318,13208386729564038815782),(1319,126458267320520),(1321,1693481561117065304),(1322,1121528813870293106),(1323,4206154914420542750726),(1325,14429085719),(1326,1657386792527921249),(1327,1747451634289860642),(1329,1585333595798052896),(1331,12618090908207934595091),(1335,8670960626972396986483),(1336,8117490718327281238161),(1337,62476170260689937742652468468222591010),(1338,136904701657257),(1339,1085496168627699916),(1340,71032730754029767500349595),(1341,981902930294153331),(1342,1121523315976626377),(1343,8080637785666051260531),(1344,136905573720217),(1345,708168201471382084932696539167),(1346,15100985398),(1348,130306826453197),(1349,1085491219214344345),(1350,8486322015906839584791),(1351,122407096840658888262115334),(1352,12214599734),(1353,131953878376529),(1354,62870636594534725597585454),(1356,1819509228327788578),(1357,819754099772031030),(1359,1013430326641533073),(1360,14362001441),(1361,34156176172663298414936098),(1363,123708548259985),(1366,1585320401255989280),(1369,123709823377561),(1370,127000640020519),(1371,51513710520554665933991331654632071206),(1372,116004987035722),(1373,1288132299912896534),(1375,1017933926738862194),(1378,9187239745015581425809),(1379,7932775542222855159822),(1381,1121520564580032626),(1382,1080993118353596618),(1384,120960977551507),(1387,2028466291749552949036331521163270),(1388,1117016964818419826),(1389,1666466567536140370),(1390,120410952753266),(1391,9187537018878160076914),(1392,1099002568590942322),(1393,63140682836628136580608174587552268354),(1394,33853797224887238302957602),(1395,127008022913159),(1397,828762947891413043),(1398,8338874179505261527154),(1399,103371643899066700337438802),(1400,1013431425616298014),(1401,20106885878558996460207921833785753618),(1402,4464621025927287398432),(1403,4665404862538723675837768451358734),(1404,931039717331005828323848421448),(1405,1049459124130234482),(1406,1396214294534086678),(1407,986406529921523826),(1408,118211594150041),(1409,465561775529117575924051373723523234676770),(1410,1504261105521393678),(1412,981863889644036127),(1413,8338910223695174844530),(1414,616564261504849560192244039702),(1415,1630361895557636173),(1416,36271648796553706417479720),(1417,75264524642109967161540760),(1418,1035948325248499826),(1419,1008921229120831632),(1420,12619077197077225750535),(1424,118211795402866),(1426,1080963972637270070),(1427,28723388447),(1428,8671010163816297185394),(1429,8302003217600840171634),(1430,8670987648570161209459),(1431,118210789040281),(1432,127008023060630),(1434,127008022667399),(1436,990912328974811250),(1437,118210788843673),(1438,9187537010630480781426),(1439,1058473471284396146),(1440,136901345615986),(1441,123155772538913),(1442,916177787583101432530488442964),(1443,8523413684433464967302),(1445,1085496717980950733),(1446,20106865615957339651762860502519447586),(1448,202317723664461),(1449,1053968769125081187),(1450,118207768813703),(1451,16617195862012337758510131421869432850),(1452,131957301944492),(1453,517973337956999210),(1454,9150593986729276547159),(1455,127008022716551),(1456,1008926173902356513),(1457,31133529501154859706105866),(1459,616566986015657720641381187614),(1460,129206173646957),(1461,123709756276893),(1462,8634112154473641828406),(1463,8560329705972183711912),(1465,544988887064903712),(1466,15053083657681976754216),(1467,224308023345251),(1468,235850210787342),(1469,222108462702602),(1470,128107534688406),(1471,13651712138410866925650),(1472,1693419988063158328),(1473,8634112156672664846374),(1474,6715263390865579827222),(1475,8486511180284925698087),(1476,1121528813870399654),(1477,1035951624186191974),(1478,129207784546474),(1479,86871082655759),(1480,1080950781652107297),(1482,25840670990358),(1483,1013430326641557661),(1484,11878727712),(1485,1116979579208007713),(1487,1035914781552861214),(1488,810742502202261534),(1489,1080987066475348001),(1490,517963990832963606),(1493,1040455773099180166),(1496,127004733890631),(1497,995415378779332754),(1498,123159598211216),(1500,30225580672271335360290833),(1501,1932092624492707862),(1503,96722773211589328304013344),(1505,1666447868724928562),(1506,247615514129579596624601300998),(1507,1085469776858718353),(1508,1013429776415981724),(1509,1080992564033462302),(1511,136905372393641),(1512,15100157985),(1516,1085494518957547689),(1517,8892141388778314014750),(1519,4243233078744013266991),(1521,6789217058629136621704),(1523,9187293788211378331784),(1524,981871586695684126),(1526,1121523315976298665),(1528,8707921672960638042284),(1530,1080993118353195178),(1533,6715326496793754263686),(1534,128103306305670),(1536,124806650757288),(1538,1116992770998689846),(1540,13872496542763753201720),(1543,990912328102273181),(1544,34563579159943353538542336342077063198),(1545,1058466323049701515),(1546,136903225057464),(1547,8855148803289835233310),(1555,1008926170479853643),(1557,9150593969141251276832),(1558,1008905284121591904),(1559,963872585443115031),(1560,963870386016215063),(1561,69518842685763405895426071),(1563,1035926881885814886),(1564,9150620988537844391975),(1567,11437373169657520111647),(1568,50180385245263533398840790894287929350),(1570,1008893184392421391),(1574,8892389092256384262289),(1575,554663031879159509960057061521),(1581,1035914785915191329),(1584,1504258906229702670),(1587,14942313113000029519938),(1588,11143175551486863466534),(1589,15052993577442286829634),(1590,1058470171944280203),(1592,1044962122311319761),(1594,168232929878039),(1602,12470512453119216607250),(1604,123709823361177),(1605,1085496717511073962),(1609,136905372786805),(1613,117570471175457090184601610),(1614,136905372278937),(1615,224307486441571),(1618,891425031574052344718489354278),(1620,132506251952273),(1621,11437526291494759424041),(1623,122406174417886809864421391),(1624,15101198369),(1625,1085491220019667089),(1626,15101296673),(1627,1085491220019650705),(1628,11437526317883373985814),(1631,129206173704365),(1633,72845455256526777952116878),(1634,111829881547431942942285874),(1637,8117274542246364061836),(1638,16712007737),(1639,1010267275345448851108805279782),(1640,7261399777570449931941734301089826),(1642,123709823328401),(1644,1360113478899417105),(1647,11806461172968749006865),(1648,8043185754948442865670),(1649,27203266064684118037315590),(1651,75264229273503114548084790),(1653,1441182120080048145),(1656,13208332681419566800943),(1657,27203266064686317664616463),(1658,75264524660127115389788336),(1664,819741997224288271),(1665,711652309847171095),(1666,1085496717980688557),(1668,136905573703833),(1669,8855256872091256086551),(1673,1116992772810154000),(1675,981863890114289680),(1677,136905372786872),(1681,30226724577590381214236706),(1685,6789217058629136621718),(1688,62870046285209169762017416),(1689,1080992568462647392),(1691,13872496536165609562167),(1695,8043185786288417079336),(1697,616566986052654815771297906832),(1700,108203104088588605979025455),(1701,113648177709826069249294392),(1704,102265184968719),(1705,8670956114573656211590),(1707,1080990361923018823),(1708,981863889644150799),(1711,1058470170803527819),(1712,1080950778497736734),(1716,1117010367815549017),(1717,963872585040011353),(1718,435805674616520401644369838214),(1720,1008923976758403161),(1726,1117015867253014617),(1728,120410953146515),(1729,1360149213027319846),(1731,53332488618016),(1732,8117274542246364061835),(1734,7748470262960195641433),(1738,5792971277609987088524),(1739,123155906789409),(1740,1035914782559707169),(1743,203417369329699),(1744,544988887333396512),(1745,413),(1747,13245307242607756640304),(1750,1657386792527921199),(1753,1035948325248606408),(1758,1085494518219350199),(1759,1085494517279613073),(1760,990912328639283339),(1761,7932820613957418115208)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc84427858b0c99 0x220c1918015064a 0x19c42ba81768e87 0x193419281970f9a) (w 0x213c4418743019e 0xc8c00a83250642 0x3c45ca416382c6 0x58c215846d0b16)) (q (w 0xc9419187ed002a 0x15d65ca886c82c7 0xd3a326c50d117d 0x1a2c2548a6f084e) (w 0x19c617b8a2c884f 0x58c432474393b2 0x18c449a857282c7 0x1e3e08e805c8e93))) (q (q (w 0x8ca3a4c3df0e91 0x44c35847c383ea 0x207625889f08feb 0x1aa2418c8310a0d) (w 0xc9c2a84841821a 0x37621680dc8aa3 0x1d3a43dc3391351 0xce4001474f8672)) (q (w 0x18f619c863c8007 0x1b5231fc3390c7d 0xce440146d58672 0x1ad619c86b49007) (w 0x18ca333c3390ccd 0xce41bf46338672 0x11be19c846e86ff 0x2a8a361c3390d85)))) (q (q (q (w 0xce454748838672 0x231619c8b629167 0x319a469c3391455 0xce462048dd8672) (w 0x23c619c8b0291d7 0x32ba47dc33918d5 0xce464d490f8672 0x24a619c8ce29227)) (q (w 0x295a4aac33915c5 0xce467949618672 0x52619c814892c7 0x122a010c3390041) (w 0xce449f448b8672 0xae19c802a927f 0x117a053c339014d 0xce45dc445f8672))) (q (q (w 0x87619c821c92db 0x2fa428c33910a1 0xce45a640bf8672 0x17d619c85f49323) (w 0x1eb239ec3390e79 0xce43f747ad8672 0x265619c8d228fdf 0x32a259c3390965)) (q (w 0x31d416c40cb8672 0x11a41a888b08673 0xe3c19287ed0b16 0x14cc50584af01e2) (w 0xb8a257c42915ba 0x543188647064a 0x1e22171c3210646 0x33541ef87ed0742))))) (q (q (q (q (w 0x24d4299c4ff1566 0xb8c01286310c8e 0x9465a42e3895e 0x80a171c4af05c6) (w 0x23d2101c89f0346 0x24d427483251452 0x224c1b6805d0c62 0x11c41a8889f095e)) (q (w 0x20b42df44e985c6 0x11bc1278b688b17 0x257c1c78391117e 0x22b44ce8a231032) (w 0x136425b86090812 0x13a41b783610b16 0x80c44f88930e4a 0xb8c238846d085a))) (q (q (w 0x244c5ca442d895e 0x543f6871f14be 0xa841e88323064a 0x22b426c82b1072e) (w 0x80c44f8893102e 0x18c437589351176 0x664190884f095e 0x11b41a88409085a)) (q (w 0x1fb20ccc2e308e2 0xbfc5ca87ab022e 0x205c456889f0406 0x66407884af1126) (w 0x1d0a158c323002a 0x14cc3f687ab036a 0xac42818197172a 0x3c43188647126a)))) (q (q (q (w 0x213c25780250332 0x6661908323002a 0x2fa0dac4ed0969 0x14745d940bf8a42) (w 0xb8e0bf87f28563 0x672216c8990a05 0x2c030419d88fa 0xcce0bf833280c3)) (q (w 0x11f648b878305d5 0x1a1a257c2a505b5 0x2dcc4038a2d07ca 0x10a425444b58346) (w 0x13b6319880289d3 0x280228ec9c101a5 0xa0466c4533832e 0x1b60368a4c8b17))) (q (q (w 0x2c20acc1590355 0x86401545bf8286 0x41c22d837f0e87 0x18c42e98bba8f07) (w 0xbf408089a30ade 0x18542e982d68f13 0x64c27b45d385f2 0x28b418086388327)) (q (w 0x1f6c07e87988fe7 0xd64533896281fb 0x17bc1fe482d8a82 0x1eaa1fec747146e) (w 0x68c0cd889f101a 0x1d1e3f687cd1722 0x2b62458c6330c71 0x145457649978a2a)))))) (q (q (q (q (q (w 0x44608882169347 0x5f464e86010b61 0xc8e191869c934b 0x2544d4c3e90175) (w 0x13c627889f0935b 0x11e44d8c4751369 0x105c208860f0ea2 0x1bac36f864706b2)) (q (w 0x2de431847518c62 0xde44b949b786b2 0x1a7c378833712a6 0x27463438612937b) (w 0x1aa404881450c7d 0x211c42880f309ee 0x18c4323820b0fee 0xf641d88d8681e7))) (q (q (w 0xec6318893507c2 0x8460c580910421 0x21b22dec9bd0b79 0x18cc25948519532) (w 0xf5c1ec801f06e2 0x26f61058145092e 0x244c1f184831005 0xf8e31886470416)) (q (w 0xb0a411c1131045 0x7524f2c1190076 0x14545b749eb921e 0x20fc53d825c93df) (w 0x92e12587cc93e7 0x3be077844b08d9 0xd3a01fc119007d 0x7444a649f986c2)))) (q (q (q (w 0x112c21b4a0983a6 0x1c238802912d6 0x2d540ca865302a2 0xae221bc1970242) (w 0x1dfa09bc2dd026e 0x356404382b31a2e 0xf7c4c786a085bb 0x186400482dd07b6)) (q (w 0xd3c2ef894d061a 0x18662048631126a 0xf7c350838f06ad 0x145c16e83db07ba) (w 0x4e40b686190bd2 0x25ac20482c3027e 0xa43188935026e 0x1c0cb835106ce))) (q (q (w 0xd3c01286530286 0x10dc23889151642 0xcac00a865302a2 0x2d540ca83250652) (w 0xd2a09bc1970242 0xb7648a8ab316be 0x21942a780c511d5 0xb5416c81cb0a3e)) (q (w 0xd5e0fa85390a6e 0xd5c447887f1171 0x1e4324869b13c6 0xf7c13e8cbf0bca) (w 0x2d414e831111d2 0x5441a788ab016e 0x112c1a8816d05e6 0x11c40d8813f01de))))) (q (q (q (q (w 0x65400980071602 0xb7409b803b122a 0x694192832b002a 0x65c0908b550652) (w 0x2f41e280b4826f 0x4de5af813682db 0x3640d8c83f0a05 0x20c43dd8a21032e)) (q (w 0x4841928137125a 0xd8c3994137832e 0x1cc038834f0012 0xd5e0cb88d485bb) (w 0x65c1ab8507122d 0x141c24a4357826e 0x4dc0cb8357078b 0x4dc0cb83c486af))) (q (q (w 0x20fc0b8803e878b 0x39c16e403f8a02 0xec4f2813f0272 0xf1408c803f122e) (w 0xfe09b819706ae 0x65c01f85071b2d 0x366444d403f826e 0xb7634e885a82e3)) (q (w 0x65c48b81b105d5 0x6c601f8389026e 0xec24a85270579 0xb9a0d8c1370362) (w 0xac423542e7826e 0x39c28184c5107e 0xb9c08c8139000e 0x46407781b1032e)))) (q (q (q (w 0x6c4003819705ce 0x1c2c2c8897c81df 0x9f41e1829d07be 0x279409f822b04aa) (w 0xc4c48a834f02da 0x4e407388490e8e 0x365c24a81b10232 0x3bc0cb8917007e)) (q (w 0x131465a403f826e 0x223417540e785ba 0xb7407380ef857a 0x46608e896681cf) (w 0xfc0ae8a110f75 0x57601f815c826f 0x6c608c803f0e59 0x11c428383810f8d))) (q (q (w 0x8ae08b819500ca 0x8ac0c883f70a0d 0x5745b581970362 0x4de0cb8137083e) (w 0x39c08c803f0ff9 0xc444d383c082bb 0x146409f86a11392 0xd441b0838507b6)) (q (w 0x18c459d89fb126a 0x19420f81ab16fa 0x654236830300f6 0xcac08b83291416) (w 0x4dc0ae892d032e 0x25c396415d81ce 0x2d0c3298117032a 0x65c08c803f02ba))))))) (q (q (q (q (q (q (w 0x1cb209bc0e7026e 0x46409b815f02a2 0x1ff2073c03f01ce 0x4de01f846d0846) (w 0x4dc0aec1170369 0x574181413790b6 0x4de42d87bb026e 0x5d20d8c14f0f01)) (q (w 0x37c6ca4175829a 0xfc0da87fd029a 0x1eec039815d0606 0x1ff40ba892c836b) (w 0x2bc6e14175832e 0x1ff44968175042e 0x574181803f032e 0x39c0da84cf0f76))) (q (q (w 0x282057c85b026e 0x4401f8197029a 0x4606c8117007e 0x2c17685291601) (w 0x28606c81170022 0x45c0ca805b02f1 0x53c07380a101b2 0x1eec0cb80af0022)) (q (w 0x140a02dc5330023 0x111c1a740a193e6 0x64408b8b011242 0x141c0cb85030142) (w 0x44073819700b6 0x2be43887ba80b7 0x4402d80d9832e 0x16e50084068023)))) (q (q (q (w 0xbac07381970141 0x1e1a06cc01101b2 0xb72073c02d033e 0x5206cc01101b2) (w 0x364658413784f6 0x188a008c01105ba 0x19469840d99066 0x1a2c0f2804315fe)) (q (w 0x10a427489df0e46 0x125401f819702b6 0x10e00889171b2e 0x55c037802502f1) (w 0x372032c011032e 0x79448d815301be 0x365c24a8011007e 0x245c021806481bb))) (q (q (w 0x5ca021cd9701ba 0xaec18f406581ca 0x914072c32101bb 0x1c41dc81e502ae) (w 0x4401f819703c6 0x10c48b8d97092a 0x4403280e482bb 0x55c0058043032e)) (q (w 0x10e00884951b2e 0xa6410183df0e15 0x26844be80b704fa 0x104021824f00c6) (w 0x65c0ab8065001a 0x245c6cb84950022 0x10409c404382ba 0x44c06f8065001e))))) (q (q (q (q (w 0x65c02181e502a6 0x365c24a8011007e 0x38a021c15d122e 0x1041a7800f055a) (w 0x54c08980df06f6 0x1bc03981e51b86 0x365c48b815d0086 0x4401f8197092a)) (q (w 0xfe5b580a0801f 0x14ec3e587690b6d 0x186c1e384690a92 0x24d4375872713ee) (w 0x11343188da30496 0xfdc57887c1088e 0xc1c3e68aa7111a 0xf7c2588a0105d6))) (q (q (w 0xba428385031142 0x141c01f800f032e 0x44192800f032e 0x4619287fc801f) (w 0x128429c838f04a5 0x25ac238840906a2 0x278c31886eb0242 0x9f41fc893900f2)) (q (w 0xd3c039816d016e 0x50c0a888590842 0x48404d81ad032a 0xca441e886103ea) (w 0xfe1b18029002a 0xfc576850b0fb9 0x21840fa847106a2 0xca441e812116be)))) (q (q (q (w 0xa741d4403f802a 0xd440148b830152 0x7d401f84710a32 0x20f442d8b5f10c2) (w 0x26c090819502a2 0xc9419481ad0022 0x313a008c32b002a 0x108c0a681ad0232)) (q (w 0x4742368011019e 0x8c409740118022 0x4ba014cbfd0c46 0x2d405b82990b82) (w 0x12c461540298052 0x441818117001e 0x6b40d8403f864a 0x6b40148011007e))) (q (q (w 0x1bc04b80050652 0xa60088303022e 0x2c0a7806f01d9 0xfe1818117035a) (w 0xfc0ef80991ad9 0xc0c03781170052 0xcac0088005012e 0x842f24011835a)) (q (w 0x218a01fc2830053 0xaca021c97d064a 0xaa031c6a914b6 0x3c450540658c7e) (w 0x1b0451d880680e7 0x26e1a28836812f 0xa8c2b740a18f7e 0x2de0a286a8816b)))))) (q (q (q (q (q (w 0x7e00e801f040d 0x33e02a80570269 0xdfa071c8b31531 0x52072c10508b6) (w 0x1b5438140ed8402 0xb6c15185d4822f 0x225208cc1f519e2 0x240c1fd411d8faa)) (q (w 0x18fc5bb82b68243 0x174c2304139978a 0x53646f86431292 0x62a0a7c6870c21) (w 0xf9c14d4153819e 0x83c0c9889a82af 0x1fa420b87e082bb 0x9f4518416d8fbe))) (q (q (w 0x1b44401417387be 0x86425e83e50cc6 0x27143608949125e 0x23a20c8c0790c8a) (w 0x15c4db419594aa 0x28dc19e808b0316 0x2524497821907ca 0x2714360810b1206)) (q (w 0x83c2f280790c8a 0x18f433941ad86b2 0x6d61858d2a8363 0x4764a4814d0239) (w 0x21743fd8d7d0359 0x1d8a0f2c8570fb6 0x26d2100c0e50e86 0x20742804203888a)))) (q (q (q (w 0x10440cb82af0302 0x71c0e28270842f 0x8c61a1836a8457 0x642122c10d1079) (w 0x3940154253908e 0x2c9c1d886c1126a 0x211c3bb873107d6 0xd02072c10d0fee)) (q (w 0x1d3c381425593da 0x2d44285851107fa 0x144431f870484f7 0xa760868b948537) (w 0x127a156c2a305a9 0x13b2158cd8707a2 0x25c27b84830122 0x28b4531827d07c6))) (q (q (w 0x21743fd833f10d2 0x216c0a2883d1262 0x18c4323820b1256 0x20f453183e2812f) (w 0x24ac498885d10d2 0x298c4e842b78c62 0xcfc43485f1145a 0x18c4495885b0ff6)) (q (w 0xac2173cda30e8a 0x18c4323818b096e 0x14bc17342b190b6 0xb7419382e98b5e) (w 0x120c35a42ed82fe 0x8413f84d90c82 0x2174434893114c6 0x8ac318892b10b6))))) (q (q (q (q (w 0x19241768015012a 0x21640bf82dd0bca 0x216c48f886285db 0xade15b885a8607) (w 0x25d41588327012d 0x2bcc40c4097933a 0x21a4431882909ba 0x24c425b8aad10ba)) (q (w 0x35f2158c85b028a 0xac407884d900ba 0x540588b9510b6 0xbb4318892b012e) (w 0x214204bc17f05ba 0x25c42c42b191ba 0xbb62938778812f 0x1a1a189ccd50ef1))) (q (q (w 0x28b42b68613091e 0x1d143fd879912f6 0xcae43485f11b46 0xcac1abc6c70f75) (w 0xd8e04b85af0a5e 0xdee0cb8ca908f9 0xd8e04b817f06c6 0x1aa42b7809112c1)) (q (w 0xc9c41e81ef09ee 0x82c3dd86c712f6 0x1eea1bfc6310c8e 0xdfc00a896d05da) (w 0x267438d87c510ba 0xdec04b836301b6 0x1e7a04bc09702fe 0xbb63e0819b0d8e)))) (q (q (q (w 0x215a04bc09710b1 0xd8e078810d00ba 0x4ec01d80d50251 0xbb45b040d58282) (w 0xcfc2b6412982fe 0xd84013413b90d2 0x1f403f8960804f 0x1fe27b86a90ade)) (q (w 0xdfe42d8d7d1559 0x21941f48af510d9 0xa821c2c86910b6 0x216c432838987d2) (w 0xf0648986388773 0xee642c80970771 0x5c1be84990be9 0x2b447188ff07b2))) (q (q (w 0x1c9c042828b07da 0x21b200bc1451b46 0x15442ba8187007e 0x2b642e87fb10ca) (w 0x125c354428b812e 0x1d3c489835f04d6 0x1ae42aa85b50b66 0x262430981d50c72)) (q (w 0x82c09d85f10c82 0x191c49a82890e8a 0x2194318816b1b46 0x1fec434883d067e) (w 0x14bc04b828b10ba 0x25b4436435f90b2 0x5fc3a3437d8ef2 0xf161af80970787)))))))) (q (q (q (q (q (q (q (w 0xd7c1e3c17f05b9 0x18f41ad80a487b7 0x262c28787030e9e 0xe6c4c389890c1e) (w 0x240c36f86eb0be2 0x1fec43485e50c62 0x2602052c41110ba 0xf121fdc5e51206)) (q (w 0xd7c0078aa1014a 0x20343cf40a58a5e 0x5fc05287c11116 0x2961ed835f0336) (w 0x16f204bc09710c9 0x18f4346435f87d2 0xe261c4885a878b 0x15bc3ac81090361))) (q (q (w 0xe5414488670c76 0xcfc431816b0e76 0x1a6c42e8869107a 0x1f142f289030416) (w 0xa2c42c899d0e36 0x14bc04b83b901b6 0x148c2dc4097814a 0x20343cc41b18a42)) (q (w 0x5fc12f82dd0ef2 0x25c0cd819f014a 0x2e6c406878c812f 0xf8425f84e4814b) (w 0xee6245845e8517 0x21221edc28b0c82 0x6dc0388cc3098e 0x167c46e826a87fb)))) (q (q (q (w 0x841d8827f1532 0x298c19380151aa2 0x21743fd886910b6 0x17942d7857702fe) (w 0x35f2203cda30de2 0x18f433b44219b02 0x240c49a83a08847 0xba221bc5e50c62)) (q (w 0x22dc0d54407880e 0x7ec47d4447924a 0x361c24489190897 0x219442d83e91076) (w 0x101c42e87fb10d2 0xf941588020880f 0xac65b985e5138a 0x5fc19380151aa2))) (q (q (w 0x116e43487fb10ba 0x35f422d833f0969 0x14bc2d7833b10ae 0x21a43fd8407012e) (w 0x1b3c270433b90b6 0xa0c4848021071e 0x1fec42e817f1aa2 0x35f4360445b87d2)) (q (w 0x116c00a8327104e 0x216c19d886507d2 0xcee2038515012e 0xaa203c1430aa1) (w 0x25401f445b8516 0x536086814c88c3 0x1a4c3f3841f0949 0x26fc5ca446b9b7a))))) (q (q (q (q (w 0xe7c1d28dbd0a5a 0x11ae193846b002a 0x12aa245c4c50f75 0x25c19d848b080e) (w 0x74c0e689ae880f 0xe946c08ae71aa6 0x25c19d846b080e 0x25b41898c2e880f)) (q (w 0x1fec42e817f172a 0x101c19380150916 0x2e5a189c0970676 0x9c349440787be) (w 0x1b1c0b340278522 0x11b46e0836917f6 0xd2420f84a912d6 0x2a0a013c0270fce))) (q (q (w 0x1e640a683cd0cb6 0x20f43dd86c70486 0x9c434848b10ae 0x25c19d817f0626) (w 0x2d1421d83f6804f 0x1c1436b85010a1e 0x1eec0fd87790c06 0x28b411485f10e6e)) (q (w 0x20f419f848b00f2 0x124442e87fb10ca 0x9c43480970676 0x115429785770626) (w 0x59e1528962804f 0x43435484f70ade 0x12443fd883d067e 0x25c189802710ae)))) (q (q (q (w 0x2b3427185c2804f 0x202a114c5150982 0x13042b086e504ee 0x35c4d142778d26) (w 0x35e28a8a0f084a 0x14543f382770659 0x2a7c3dd427781ae 0xcfc051877907ee)) (q (w 0x35c13b809710ca 0x14540698857048a 0x5fc04b80270626 0x28e1e380278676) (w 0x65c0bf850908f9 0x66c66a879884ef 0x28c07784c50ef2 0x5fc013819f012e))) (q (q (w 0x21941f48d86804f 0x20a442d40a390b6 0x215c6d186f110d2 0x4ea148c5130e42) (w 0x9c14843139afa 0x1d8c39c88a28523 0x1bc43a9886510c6 0x1eec34582911b46)) (q (w 0xb742588027012e 0x1c841d5429182fe 0x36243fe433b868a 0x684210877915ce) (w 0x15440a1885b138a 0x12c09889ba8757 0x363457387fd0812 0x195438a8af90842)))))) (q (q (q (q (q (w 0x46c1d588fb11ba 0x216c42e84910a5e 0x368c3a285510be2 0x12e43480790e6e) (w 0x12c6be8a530e0d 0x24ac3a28a630656 0x216c59385f11b46 0x144c2d7852f10d2)) (q (w 0x25c01382910f76 0x12c1a1833a8097 0xa440138513012e 0x4c61f584368097) (w 0xfa025c04b05d1 0x12c1c24291988a 0x298c225816a85d3 0x216c432883d0146))) (q (q (w 0x368c378885d0ff6 0x14842918a5c8147 0xba405188688657 0x12e0bf82dd0096) (w 0x298c35a848308bd 0xfac05d40a38516 0xcee505885685d3 0x133419381210df5)) (q (w 0x3c408d84b1091a 0x11cc49d8a0b09d2 0x52090c4910852 0x64c19381870562) (w 0x48442b8d7d0aa2 0x21a404b804b0f76 0x48642d87fb10ba 0x2ec158cd5110d9)))) (q (q (q (w 0x821c2c17f0852 0x74c3d243ab8506 0x5fc14843cd83a2 0x482148c8971012) (w 0x2472090c17f05ba 0x28c10a868f0672 0x4c44958643025a 0x16bc0b58b2700f2)) (q (w 0x4b641e87fb10ba 0x4b442b8d7d0969 0x21a429787fb067e 0x9842d7804b0242) (w 0xce6084818c825b 0x2e5412480f10675 0xcb2210c83d067e 0x216c090817f025a))) (q (q (w 0x8542448994825b 0x19940b583f30ee6 0x218c41e833f10ca 0x21a4025885d0ff6) (w 0x216c013812d0242 0x12b2025c17f05ba 0x205a090c6a90286 0x12a096c1c51b06)) (q (w 0x76210ac0970916 0x76627f87e707ea 0x13da1f9c8f910d9 0x13fc1ef83f30e02) (w 0xfce318893502fe 0x1d141f985f10c21 0x215c38385491b46 0x21a4502821503b2))))) (q (q (q (q (w 0x25c013804b0a26 0x21946a8803e83b3 0x8560bf885d0ff6 0x20da0ecc1d90159) (w 0x1f9a1f9c4c10986 0xfd650284a70d26 0x7640258027015a 0x281434941d9812e)) (q (w 0x2dac125427784ee 0x9c04b8277032e 0x1de213bc1d90096 0x67c0cb850507ee) (w 0x9dc12f84c50d8a 0x5fc04b804b03b2 0x1fec0b341d9804e 0x59e2b784f70d52))) (q (q (w 0xbe40b38c8903dd 0x1eec262804d10d2 0x76402580970922 0x12c01383f4809b) (w 0xaa20b3c097009a 0x1a243ac81fd0002 0x199414486390cde 0x20f419f842102d6)) (q (w 0x14bc42e87fb10d2 0x1e4321804d012e 0x60ec816710ca 0x1e62026c4e910ad) (w 0x67c0cd8779111a 0x604b804b0002 0x2552025c0a70b6d 0xa8426c8a630906)))) (q (q (q (w 0x21a442c85f1096e 0x368c3a986f110ba 0x2f0a04bc5af10b6 0x50c06184a9054e) (w 0x2a416f8b950162 0xc9c0028125002a 0x1628c82cb02aa 0x1419f89dd0c81)) (q (w 0x7942f880a30d1e 0x21743fd886910c2 0x368c3a286f102fe 0x25c00080790e6e) (w 0x2552002c85b0aee 0xa8426c84830912 0x25e6d18753096e 0x120c244821d0c25))) (q (q (w 0x1bb439387450ea6 0x21842a585f11b46 0x21743fd886910ca 0x1642d80050002) (w 0x361a0b3c68f0145 0x265424188d3075e 0xbe4170813b0c26 0x3340b382a70596)) (q (w 0x1cdc38d82ab0bb2 0x2674495874513c6 0x18c436e8da300f2 0x218c4308b530be2) (w 0x442e87fb10d2 0x1e9a002c85b000a 0x9aa0b3c7c90d8e 0xf7c2cb808512ae))))))) (q (q (q (q (q (q (w 0x149c2e485c50ef2 0x9f4243854911a6 0x28b42b686130f76 0x1d14002897b0f32) (w 0x368c2f88631126a 0xd5c00088610ff6 0x25ea002c00510d2 0x2c3c135408586ae)) (q (w 0x184c21e88d30b36 0x1d1438d80850ada 0x2d4c6d1899d0dba 0x17c43fd886110c6) (w 0x26ec0f58aea810b 0x11b41a8840912fe 0x1d3c42b811b165e 0x25ec180859d03aa))) (q (q (w 0x184c2c982f3067e 0x152c3a289e30e6e 0x21943768da300f2 0x17c442e87fb10c2) (w 0x16000800510d2 0x46e1f489bd0ec5 0x226a0ecc1f11239 0x61c065416782ce)) (q (w 0x4940aa41e5936e 0x18fc36b41259416 0x273c0e841fd8836 0x12c422741d18bda) (w 0x4c31f426b8ec6 0xdf20aac1550146 0x2b43fd885d196e 0x514378815510b6)))) (q (q (q (w 0x1fec42c8da3028e 0x154401287bb10ba 0x556000800510d2 0xa2c65c860b0f59) (w 0xe2426c82a1012e 0x190c378885b056e 0x1fec42e82f900f2 0x9de6d1883d10b2)) (q (w 0x7ec2fb86290095 0x20e44328d4b0a96 0x1c9c2bb802504ee 0x217417c816b0e8a) (w 0x368c41e88610ff6 0x40aa800510d2 0x15d43638c2e8097 0x9ea13bc7bb02fe))) (q (q (w 0x9dc43286c90a96 0x218442c837f06b2 0x1d1439386f110ba 0x278c31886df1b46) (w 0x142bb885700f2 0x9de43480010096 0x27540a381f912c1 0x20f419f851b187e)) (q (w 0x14000886110b2 0x191c321827704f7 0x12c42b863100f2 0x128425c81fc8097) (w 0x22c1ca89d310ce 0x191c0c5801b0dd6 0x21920fec6a90c62 0x90c053c0a70d8e))))) (q (q (q (q (w 0x61c048820f0c7e 0x2741ca840b136e 0x5140a387fb10ba 0x29a13bc8590f76) (w 0x82c20587bb0c7e 0x1e643fd885d013a 0x1aa4082810b142e 0x2164431837f04ee)) (q (w 0x368c378885710c2 0x40aa86310c8e 0x18ec16b409d8096 0x76431c40a79972) (w 0x29c084891312c2 0x18a053c147028a 0x29c0fe4063896e 0x218442c883d067e))) (q (q (w 0x190c42e87fb10d2 0x12c000886300f2 0x12e0028455013a 0x190c025827b10ad) (w 0x27431880790c8e 0x494245885a8097 0x24a204ec86909d2 0x32c02b80c30216)) (q (w 0x215c053c49103ca 0x140258143013a 0x27600088610ff6 0x243c3198a990fe5) (w 0xac40c541258112 0x5fc3188647013a 0x13dc0648962813b 0x20f43fd81558ade)))) (q (q (q (w 0x12c2488a0b01e2 0x76604e833f000a 0x190c0648cb90c75 0x215c08680790ade) (w 0x1fec42e800503b2 0x20f4000886110d2 0x1aa40ecc09d067e 0x16025800500e6)) (q (w 0x764002884110ad 0x912002c09d107a 0x124406580b110da 0x150408582f08097) (w 0x191c20b83590c1e 0x18c437586df126a 0x8f4000817100e7 0x68c44b880902fe))) (q (q (w 0x2d84002800f1542 0x216204ec00502fe 0x6040ecc8610a82 0x3c31886df1542) (w 0x110c0c2874883cb 0x15043078417042e 0x22f444a835913e2 0x1b7c3238aa1103e)) (q (w 0x1cdc2e686310dd6 0x316a10bc00f00f2 0x24f43e48277901a 0x4002817f013a) (w 0x11fc23b821c84f7 0x224c2f886ed1812 0xe0c13d807305da 0x1d4c3a287271542)))))) (q (q (q (q (q (w 0x1cdc2e689e31b46 0x79410b800f00f2 0x1ce0008005013a 0x289204ec395136d) (w 0x244045820f08fe 0x2a8425089b7030a 0x11fc5ab408b801e 0x22c2498a37055e)) (q (w 0x1b7c30784bb0972 0xd6431886eb0c8e 0x22a0f2c00f1542 0xd644e983950432) (w 0x25fa045c00f1542 0x115c0c78a25003a 0x1200ec45908fe 0x11fc2f1418f878e))) (q (q (w 0x24f210bc00f1542 0x97c000821984ee 0x63c002817f00e6 0x97c0cf80a4843b) (w 0x140c7817f00e6 0x26dc24c8464814b 0x2a840c0818306b2 0x3c31886df043a)) (q (w 0x4e46304181800a 0x83c1cb81850216 0x1bac49a83830116 0x104c03c89e30c62) (w 0xdea045c00f1542 0x140c783c302fe 0xe5c00e808a8273 0x1c9c0078aa116a2)))) (q (q (q (w 0x152c46686471b46 0x127c159807913c6 0x2940c086310dd6 0x40028073043a) (w 0x23340c081e50272 0x87405281390a96 0x76002807913c6 0x7429285230ffd)) (q (w 0x368c3a287270272 0x7642c821d014a 0x3ba039cb6b01dd 0x140c7817f0432) (w 0x1292000c001003a 0x11942048b971152 0x101c630408b898a 0x65c1ac808b030a))) (q (q (w 0x1b7c49a800f1542 0x5fc07780010c62 0x600e8005031e 0x28c2002c55f0779) (w 0x157c002801d8996 0x157c00e40058002 0x5dc059817a803b 0x114435487bb0286)) (q (w 0x23cc236817d01e2 0x22e000862d1092 0x17bc2eb841110b1 0x142c03c873702fa) (w 0x74045885718e2 0x16000855f000a 0x28c468d81e1134d 0x762af8c710f16))))) (q (q (q (q (w 0x1acc53a85a310bd 0x11428a8b3f0a56 0x1b2c453408b8abe 0x2ce2fe8624814b) (w 0x216a077c0a50001 0x1407783df069a 0x19241158020800b 0x4e6144833681df)) (q (w 0x216c0bdca930699 0xe72002c0050303 0x199c1b883790ebe 0xbd409c41838d5a) (w 0x24604883388273 0x215c1e88ab9149d 0x1b7c150854109ee 0x4c4da41858c62))) (q (q (w 0x2b1c218836d0876 0x1d42009ca4f08e2 0x61c00988570216 0x1d740a2818501e2) (w 0x191c37583e50422 0x218425b86310542 0x4009c85d0ff6 0x2f3c36c8824830b)) (q (w 0x165c5e385c6831f 0xf9423787790db2 0x6843a983df07c2 0x12dc6d182a109b2) (w 0x140c2860910ba 0x15a43cd41858002 0x7962e385c90b42 0x216208fc11f0d61)))) (q (q (q (w 0x7920c2c0ad030a 0x61442d420f9092 0x5ec0098858830b 0x83a009c0050002) (w 0x4c43bc820f852a 0x1940ae42118f6e 0x84442b810d0c1e 0x1bac498820b0122)) (q (w 0x18c437886470dbe 0x1fec42c883d1b46 0x140bf832d10ba 0x5ec0098001030a) (w 0x13646428a2280cb 0xac231415d88aa 0x57442b8359021a 0x244001863f0da6))) (q (q (w 0x1b7c43389310416 0x18c41ca86f10c8e 0x218441e88631b46 0xe42c885d0ff6) (w 0x61400280650026 0x23cc254400590b6 0x2b9c49d40138c5a 0x424880130f76)) (q (w 0x30bc1848d1a80cb 0x540bf8065172a 0x11b2032c001064e 0x10d20aec17d0892) (w 0xc142078385178e 0x2ec2ef817c830b 0xa2105c3df18e2 0xa63fd885d04fa))))))))) (q (q (q (q (q (q (q (q (w 0x614014820b1461 0x19419380151aa2 0x2b4000817f0abe 0xbcc68d4029800a) (w 0x61656684aa80cb 0xd3a04dc3430135 0x82e43c875d1042 0x2d2c15a875d069d)) (q (w 0xd7439e42198a32 0x10241c785dd077e 0x2d4c06784a90956 0x9f4105821910c6) (w 0x2e5401081430186 0xc9c00a8d510162 0x1fec42e82cb02fe 0x1cdc31889350bca))) (q (q (w 0x2552105c86100f2 0x86c28686c309de 0x199c54087130bde 0xd6423a8d6b08f2) (w 0xa2c1058857035a 0x1d4c49a86df13c6 0x368c31880790de2 0x182442e87fb10c2)) (q (w 0x1400085af0922 0x20ea056c0ad0052 0x2a4c1ac80cb0402 0x1bc442e886110ca) (w 0xe0c31889351b46 0x1ed20d6c07913c6 0x293a100ca0b15f6 0x18bc2cb818f070e)))) (q (q (q (w 0x12c456e81d0831f 0x62c32c895f031e 0x17b42f782010286 0x2f1c0f2851715c2) (w 0x21941ef83eb0ef2 0x47c3b089a90176 0x29c058411f8852 0x218408f8857031f)) (q (w 0x231a08fc0950ff6 0x47c00a41e586a2 0x2b40148001064e 0x3c40ae4029800a) (w 0xa442d40ad8156 0x3c40aa86a88053 0x346c055815d05e6 0x4a08fc83d0ff6))) (q (q (w 0x47c42b851b0286 0x124441e86310c8e 0x20b428d411f8002 0x218441e810d0682) (w 0x18c436f86470ff6 0xe640f889e682ab 0x15245ad857f00da 0xa5411185c90b2e)) (q (w 0x7c6424885d04c2 0x2e5413f80eb10e9 0x35440fa867f00ce 0x218c5a981f1002a) (w 0xd3c0988b4b0ef2 0x5fc3fd8861107a 0x1e44f185af0c12 0x3ae3ae8db30a32))))) (q (q (q (q (w 0x3ac0aac15510ad 0x408f899d0e36 0x16f2075c029000a 0x2c3208fcda30e4e) (w 0x11a407881eb0812 0x15941b08b310a8a 0xda46e081d283e3 0xf4236896b089a)) (q (w 0x15941a7403d883e 0xf601e89fb0403 0x124345840300ed 0x34408984a913d2) (w 0x10ac4d4846d00f6 0x1260bf8c6d0eb6 0x266a03bc0291079 0x50c49d86a901e2))) (q (q (w 0x1eec25881f1088e 0x1bc424888650ec6 0x44e289850b1b46 0x218c36683790ab5) (w 0x60c53e87130092 0x5425e8bed0412 0x1de414581390ec6 0x1c3c4328a93042a)) (q (w 0x14bc248860910ba 0x368c39386f10d3e 0x3ac0898631126a 0x1dc0008131000a) (w 0x47c0fd802a8093 0x1fec4328a930516 0x44e6d186f110ba 0x20f4098c10d0326)))) (q (q (q (w 0x1824297804910ae 0x12607580290002 0x26541b78db30ead 0x1fec43281390ec6) (w 0x368c378869f10ba 0x3ac0248155107a 0x12601480050002 0x2a2459c83b51a85)) (q (w 0x157c3df828f065a 0x34c28a809b0852 0x137c25882c882ab 0x27a40a1893b01a2) (w 0x14ec31085fb106e 0x282c56e88c701e2 0x2a4c06984290922 0xa4002817f02aa))) (q (q (w 0x1ba2068c0010092 0x157c14a8dbf0de6 0x3960728b8482ab 0x784179879d074d) (w 0x145408685e51a36 0xcb40aa801d01ca 0x4024802902fe 0x48200ec0d110ae)) (q (w 0x7441e810d0226 0x182429780d110ae 0x760008029000a 0xa62148a430141) (w 0x11b4238841f13f1 0x34623d81208143 0x27ba072c5fb0c3d 0x1e62089c56117b2)))))) (q (q (q (q (q (w 0x145408941218f12 0x35c5a5834e8227 0x110420c417f8a2a 0x223a0c1c5dd0bb2) (w 0x72c14d419380c6 0x2a8408683fa8397 0x1320f8c1a5001e 0x46c2588859035a)) (q (w 0x1fec42e883b0ec6 0x24d43238da30de2 0x1360a188650c62 0x43442b80d30005) (w 0xb6a08dc517107a 0x13c0fa808f12c2 0x6b631e8b7a809f 0x4240c3867f00aa))) (q (q (w 0x13c0c641fb8206 0x13e481869b0312 0x62607882450675 0x762105c2fd0c2d) (w 0x230c3bc42199002 0x238c3bc421b90c2 0x25a10ec6310c8e 0x104451142238be2)) (q (w 0x9de1bf8858848b 0x361c4ad83df0149 0x1af213dc845138a 0xfa43b183590656) (w 0x26c2144c47908ea 0x1364511810f020e 0x1b7c1a681d907ca 0x1cdc2088d9f0c62)))) (q (q (q (w 0xe9453f428f80f2 0x5a214ac00b02be 0x10ac39141699ac2 0x10ac1b4846c8537) (w 0x64626c81908557 0x82e3cc820b10d1 0x305c158cb8f0e3d 0x1e6408081d88567)) (q (w 0x2c542628b2a8203 0x152c3eb42b5889e 0xade432886110d2 0x140c43e8bc915e1) (w 0x48443442c9885a 0x2362090c8571ad2 0xb3c3ea42d783a6 0x143c381874f0ada))) (q (q (w 0x17c44c389890bd6 0x1b7c432886910b2 0x98410642cf8c62 0x9461308250841b) (w 0x5216fc2610659 0x9d400a427984f2 0xbb613086b684eb 0x2dba178c2611479)) (q (w 0x98453c42fd84c2 0xc161308a488603 0x2d1a054c2610151 0x984116432784c2) (w 0xcae1308bf0845b 0x267a196cc6d0029 0x2fb400a433984c2 0x82610480148677))))) (q (q (q (q (w 0x75a04cc2610131 0x98414f41d784c2 0xd86130840c853f 0x521b4c2610e7d) (w 0x9844f741e183c2 0xc8e191801486db 0x52089c2610225 0x84400a415582aa)) (q (w 0x5610780148423 0xd3a107c00f1541 0x8c41d442618ad2 0x8ca118c0a9064e) (w 0x90c1058481156a 0x23c2105c8690f32 0x254c27a820f00d2 0x1d2c4b8894f1256))) (q (q (w 0x1a62a586170e8a 0x35f2119c0010fb5 0x154c3bc88070022 0x1eec0518641050e) (w 0x21840b58da30de2 0x8cc17c87fb10ba 0x127448e424390b6 0x15b434d881a850f)) (q (w 0x21840fa85e5100e 0xdee17c87fb10ba 0x90c384820f08f6 0x90e434885b0466) (w 0xb521bec7090465 0x1cec1be42c7858e 0x1de444c8cb286ff 0x20ac1c1c7bb035e)))) (q (q (q (w 0xdfc43282f9070b 0xdfe119824306fa 0xdf403c89e3056d 0x1e6215bc37f041e) (w 0x1a6c3e1838786ae 0xdfc10782430bca 0x1e1215bc2b706fa 0xdfe14085070802)) (q (w 0xade43482b710c1 0x188c30f88131065 0x6d45628ba08713 0xe9e02888ce873b) (w 0x1fec430871f120a 0x8fc0628422876b 0xb64028801b038e 0x7d438f890505aa))) (q (q (w 0x50406f81d68037 0x75e141801a8283 0x621dec7090fb5 0xed21c4c2f30712) (w 0x217443282830272 0x17943248da30d3e 0x216c02487da876b 0xed41e1c7090093)) (q (w 0x1c2416e83c78aee 0x136c2a6888287a3 0xbd454987d71496 0x216c430886503ae) (w 0xf1c10785770ff6 0x19246d187270de2 0x1e44f185e50d36 0xd1c27543c787a2))))))) (q (q (q (q (q (q (w 0x1eea1e8c5070a06 0x1f6c1e883f58c06 0x1c2415b83c710ca 0xf464388778878f) (w 0x65c3ed87bb033e 0x15dc1da83c68807 0x75e19881d6880f 0x1a6c324886110ca)) (q (w 0x15dc1e384070bca 0x146c1358018878f 0x191c495804d02f6 0x216c43287db0c62) (w 0x1f8a026c3c70596 0xad400c416982d2 0x12440c483f50196 0x21843fd83c70596))) (q (q (w 0x19a400c40cb90ca 0xf420bdc2cb021a 0xfd40bd87bb11c6 0xf1c43287db0196) (w 0x1362f28903009a 0x3c40868a0b0031 0xed4384804c8197 0x17c15f404d8aee)) (q (w 0x1c2416e804c80bf 0x360c2cb86e282f7 0x21940fa8a4b11da 0x368c393885b10c2) (w 0x18c449a85e50c92 0x5ee0bd804d041e 0x142c15f85fb0db5 0x2184432821b19e2)))) (q (q (q (w 0x1e44f1820f032e 0xb2c02684030e12 0x1361e382b702f6 0x5ee07282610c45) (w 0x86e42d824510b1 0x3ae42d80eb0fb5 0x9163ae8db3069d 0x1c2416e80eb0099)) (q (w 0x64053804a84c3 0x216c43087db0422 0x98416587090ff6 0x1f6a025c2b7009a) (w 0x16384804b000a 0x30b2025c7090645 0x2d0464e85fb11d2 0x1e44f182cb00be))) (q (q (w 0x245c24a83590096 0x1c24002820f02e2 0x1615b804d04c2 0x12e00282cb05bd) (w 0x28b402fc475017d 0x172419e827d146e 0x2342a483df07ca 0x1f5c14583d70126)) (q (w 0x21744308359136e 0x368c37885af0ff6 0x278c31886df126a 0x2a41c7885b00f2) (w 0x2d2c1228019052a 0x13428c82b70596 0x1eea05fc04b000a 0x64108c7790022))))) (q (q (q (q (w 0x21641a6828f07d6 0x2fc42d82cb10ba 0x1ec088404b8096 0x4541c787fd07ba) (w 0xa541ac81510152 0xb7443087bb0ef2 0x83c00781970a32 0x1e540d48631126a)) (q (w 0x2fe0258005034e 0x43c083814913e1 0x86c0ec84b7072e 0x68c05f87fb10b2) (w 0x12c10786310dbe 0x7944e1404b90b6 0x1e44f180d30a16 0x44643080bf8596))) (q (q (w 0x216415083eb0421 0x12c165811105be 0x45a088c85b000a 0x644288837908ea) (w 0xd6467887d70516 0x1bc442e885b10c2 0x15dc03c89e31b46 0x44400c804b000a)) (q (w 0x33c443041118596 0x2f1c42485c8822f 0x152415f86e70bf6 0x6a43eb850b0ef2) (w 0x13442d8861022e 0xb2c15b807913c6 0x140258111041e 0x12e4a187da800b)))) (q (q (q (w 0xf7c20087790742 0x1d741a5830f0a06 0x24453387ee8223 0x1b7c2f28903021a) (w 0x12c24887fb0c62 0xd5c080404b90fa 0x44400c83590096 0x13400282cb10c2)) (q (w 0x1b7c49a85e51206 0x872025c2b70c62 0x20e400a80250312 0x235c3bc40158f6e) (w 0x6408688e30f76 0xb2c38487db002a 0x1402585e51206 0x9200ac2b7009a))) (q (q (w 0x202a05fc839017e 0x188c2fd82f31732 0x1f5c2858549057e 0x5405f8019022e) (w 0x134430807913c6 0x12c16582b7000a 0x12e21687ba802b 0x140268015032e)) (q (w 0x1401387da800b 0x11ec2b640158e12 0x65c654876a809b 0x1b1c49982ea817f) (w 0x1cec43240bf817e 0x15b2080c01510d2 0xbe4080800f1afa 0x1eec5b582ce8223)))))) (q (q (q (q (q (w 0x65c002852f0aee 0x21740888101041e 0xb2c173410190d2 0x4042d780050a5e) (w 0xcfc1c287da8223 0x5400280270596 0x6aa00ac1110202 0x3c189411182a2)) (q (w 0x4820c4c0150596 0x54007810106ae 0x1e3c1b040158312 0x40628a803100ba) (w 0x6423d888110c9 0x40417c885b0596 0x544a882cb0e12 0x4864348005004e))) (q (q (w 0xbf40ef82b9062d 0x5fc2e18561085e 0x2544384851501ae 0x1bc413b417f804e) (w 0x254438481011b46 0x54090817f004e 0x13fa090c2cb000a 0xd9410288e50d5e)) (q (w 0x76c1cf834f0dca 0x10bc11489110152 0x36c06b817f0b86 0x254438481010242) (w 0xb2c0028515004e 0x1a6c1634027802a 0x2cfa080c5e50ae2 0x40440381eb0a92)))) (q (q (q (w 0x89c17e41018a2a 0x48628a838b167e 0xb0c188822510bd 0x11ec080413f827e) (w 0x9c17c885b041e 0x4064348005002a 0x170c21782290a05 0x40406d80d702fe)) (q (w 0x540138197001e 0x216a00ac0050596 0x1429787db0262 0x216a013c0150c12) (w 0x8243ad81631196 0xcb416580270032 0x18c449a800506a2 0x125454a8baa8203))) (q (q (w 0x4040cb800f122e 0xe3c29f85470d46 0x1634384827904ea 0x145fa85ad0656) (w 0xaac4e381cc8203 0x192c01a862d0026 0x4042af8b890a7a 0x73a01ac005002a)) (q (w 0x2b444e383010412 0x2e345968185159a 0x1401a8b4b073e 0x2a4c141811e806b) (w 0x9a080c7fb10ca 0xf400c870905ba 0x541658005006a 0x7b40838b0c8263))))) (q (q (q (q (w 0x152458883e7067a 0x1674046809306a6 0x138446584db1192 0x216c54982831496) (w 0x18243fd885d10ca 0xe3c1658019002a 0xb7c14a82510b22 0x1bc439389350262)) (q (w 0x16b42858da30c62 0x1400a8035007a 0xb74024403d8596 0x23cc31684a48263) (w 0x5f20c4c58702ff 0xa641a78c010c02 0x1bdc01c8347080a 0x1400a8035007a))) (q (q (w 0x1400a803d0312 0x4443dd4035806a 0x9a01ec00f0092 0x29bc26487091b2e) (w 0xd0c165803d0032 0x1eea013c035073e 0xd0c2c8825102b2 0xf60138035073e)) (q (w 0x368c3938a4b10c9 0x9c01e859710b6 0x5401a839f02fe 0x1c2416e4027800a) (w 0xf63848130806b 0x1c5463481ed0ab5 0x11e401586d50cf2 0x136c27a88c90722)))) (q (q (q (w 0x2a4c10d8283096e 0x1734432885b10b2 0x1cdc0c0800f041e 0x179403c86f10c92) (w 0x14bc2bb803d1b46 0x44600a8609000a 0x26944fd4159804e 0xf0c38484950abe)) (q (w 0x60600a800502b2 0x346c3b3830b0b61 0x346c21f87988313 0x361c1ef82350d96) (w 0x217442d8859096e 0x9c00a80050ff6 0x24b2013c18102b2 0x140ac80270312))) (q (q (w 0x18a42d44027802a 0x1cdc33a85bb18d2 0x1e431c87270c92 0xa0c17a8da30bca) (w 0x1fec42e8865071a 0x1824002852f0aee 0x23bc08f4159802a 0x219442d8a930092)) (q (w 0x54304852f0ff6 0x3dc30e4049800a 0x9f414b8bb50c0a 0x54024825b12d2) (w 0x12601381e3000a 0x21ba07bc5970b75 0x232403881750a92 0x5441418779022a)))))))) (q (q (q (q (q (q (w 0x1eec01e81a9052a 0x216c54982dd125a 0x54007819710ca 0x32fa024c049004e) (w 0x25a41a38297162e 0x54024811584b6 0x4540888027000a 0x9e0028015004e)) (q (w 0x1f6c1fa8b6b0f75 0x1982024c02710ca 0x2bc3bc4017802e 0x240c49a8017015f) (w 0x179431883f50c9e 0x219442c87db1b46 0x1429787fb10ba 0x5e3848049004e))) (q (q (w 0x5c3208c9f02b1 0x21946d1869f0272 0x14bc2bb87fb10ba 0x27c3fe4017800a) (w 0x129409b802f00c2 0x3b40df85890b0e 0x16c40c4833b044a 0x346c0f089690072)) (q (w 0xbc1408066805f 0x23cc16587db0ef2 0x10044fd84510a06 0x346c162886f09fe) (w 0x54013817d0abe 0x140c4a18005002e 0x1400b855f10de 0x16a00bc015004e)))) (q (q (q (w 0x65c2838871068e 0x5c00a80270f76 0x157c4378502805f 0x9c00b8197005e) (w 0x216a00bc005002a 0x15dc016801d803a 0x9e3848005002e 0x14bc013810110b5)) (q (w 0x9e00280150c12 0x223401683630439 0x1594178812f0e12 0x29d456f839f069e) (w 0x15dc01380db01ae 0xb2c00280150a2a 0x16b41954027802e 0xbe01a8026805b))) (q (q (w 0x36c3848b6b04bd 0x5c0138197005e 0x57c0c2402f800a 0x7740164049874a) (w 0xe7c1a7856506da 0x145406b80490152 0xd240f18958805b 0x268c58584330572)) (q (w 0x2c11840498a2a 0x1e28a8049000e 0xbc003802d05bd 0x1400a8027001e) (w 0x292003c0170596 0x14ac2fd834f0702 0x157c02282bf11ca 0x5400b8515000e))))) (q (q (q (q (w 0x279a002c2cb000a 0x4e44ed8a2f00b2 0x21845a9886310ca 0x1c6c6d1869f10ba) (w 0x22ea003c005133a 0xb4c5c1400b8c9a 0x216410c8359198a 0x56002886110c6)) (q (w 0x166400bc98d015d 0x368c393886310ca 0x1c0cb803d000a 0x67c4388786800f) (w 0x9e0cb87eb0f96 0x270c51783d510d5 0x2d4c431886503ea 0x278c2f2864910c2))) (q (q (w 0x144ce871b00f2 0xfd400b4007800e 0x218c2cc8da30e4e 0x1f6c0988017800a) (w 0xd2016c70910ca 0x71c096402f8806 0x11610a87da807b 0x1cec024c5990b75)) (q (w 0x218c43282831216 0x1a7c003852f0ff6 0x140168da30e4e 0x22fc14189ca800f) (w 0x27e49c885a80c3 0x2194002802d0506 0x219426883df1962 0x1c6d1872710c6)))) (q (q (q (w 0x17e2003c02d000a 0xb63b289c5088a 0xfc436083790d99 0x19043a0802d132a) (w 0x1fec42d837d0c12 0x5c3ed402d90ba 0x4e44318007005a 0x21940028da30d3e)) (q (w 0x21c44c68778802f 0xb43dd8017035e 0x368c34f87270272 0x218c4328599000e) (w 0x40c4754017800a 0x13c17a8649011e 0xe342f2803f03ea 0xa0c42e87fb10c2))) (q (q (w 0x368c39385ba805b 0x2a639d8283071a 0x1d4c4ca846f1389 0x368c1f883ef05ea) (w 0x1cec141870b071a 0x1c42d80af8b32 0x14431885d0ff6 0x141a06bc01710ca)) (q (w 0x1f6c1ef87bb035e 0xa0c431802d0e16 0x14bc054402d800a 0x5c06b8599005a) (w 0x1443187fb000e 0x1c24017400790ca 0xfbc4c84017800e 0xa0c002809e805b)))))) (q (q (q (q (w 0xf62017c865002e 0x263404383ed0af6 0x2f44385409f8b16 0x1c00b8283005e) (w 0x1e002886310ca 0x1b6a00bcc1500b5 0x2d4c08b402f81ca 0x35e4d5855c80b7)) (q (w 0x3b636081731459 0x40666f82111af9 0xdf416588690276 0x368c34f80010fb6) (w 0x240c03e81528223 0xa942b7407d8bca 0x32940fc863d1226 0x19040ea86390e2e))) (q (q (w 0x1a08ac07913c6 0x28b2075c70901d6 0x45e03c89e30dde 0x45e08b82f519a1) (w 0x21745a9886103ea 0x278c00385af0ff6 0x3ac096c00500f2 0xd2088c1110c12)) (q (w 0x278c088820f00b6 0x452088c00500f2 0x6ec3bc8ceb00fa 0x1c2d787bb085a) (w 0x21743fd8da30d3e 0x4304800510c6 0x1f617b83868003 0x1c08887db0002)))) (w 0x1c24430800516a6 0x3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8486340006662694617120),(1,4746653365565882331640631226794015),(2,15772106807),(3,16107651127),(4,98967590600839),(5,8855491124144945102947),(6,98967590600843),(7,1761313),(8,1008924524702572689),(9,9187564043225844105331),(10,111834124798514086120448055),(11,75264487721590874183041168),(12,14362787926),(13,767614102167490320118208397359),(14,1040454671707406367),(15,517972787932028935),(16,1072086298937728802744458010638),(18,121510666362994),(19,1053966018466889761),(20,9187519003931036016754),(21,15052993577442018517068),(22,20106865615957340426593665592731172898),(23,9187491959789323427954),(24,1058472920454586482),(26,123157784936481),(27,986406528108871734),(28,1121528814205984944),(30,166042362306595),(31,34155843964615892427595790),(33,128657893703713),(34,1080966175753887776),(35,1058466873409495179),(36,911160140858074423098402537506),(37,132506252165280),(38,544998783340699704),(39,1072090532207275337998464704534),(45,886435798775119739299335430191),(46,1058472920454709362),(47,33853797202363193859080249),(48,792356587398950580700332810272),(49,7932536850888888934426),(50,136905372786745),(51,819681523614875679),(52,20106885910747251165523153251834724386),(53,9150666050926557913120),(54,517972787999858726),(57,1013430323420315681),(58,66196436950019579624816654),(59,1008908574736515103),(60,420),(62,1085491217737130039),(63,34456452142068760720883729),(64,16926990828142991851642902),(66,614091105900292575875648397427),(69,9187564045425673191538),(72,1288059732145463303),(75,299616552488378959825187069984),(76,131953543487535),(77,1040451924875878514),(78,481941791085092878),(79,111233499189736339107340305),(80,1040451924875903126),(81,15054128497742993694752),(82,1121528813870252146),(83,542252195393276688382889811995),(84,34156139360230597164548128),(85,136905372786869),(86,9187564043225575350295),(87,2312474501607624384657589761490976),(88,25840670990362),(89,1121523862712033394),(90,98410049232918),(91,409845160357314579),(92,1751926095852224527),(93,66196436693305051794628622),(95,8892344041415695933470),(101,8080493622092819062807),(103,58830448975883),(104,66193153172863779785138198),(105,8338914727845095194738),(106,4340958121495338938979303585644689),(107,36271907132044327468204066),(108,1121522765482574008),(109,1058472921126355058),(110,56523997492568145945313395),(113,247615512727464894893350150150),(114,136903493353586),(115,70730683554865774146175009),(116,34458297019174949755412514),(117,8264979077778179997728),(118,75264524642039040271908896),(119,130869909538296972857040910),(121,55009703870673182154547225),(123,911195502196579589631460638754),(124,123709823811729),(126,10552375366564174290991),(128,53174150423631699047489464667472257056),(136,1035951072080715831),(137,72846451641938078321229871),(139,487304290122605574901487170694914666414112),(140,886458763679773548573985464342),(141,4746653355894327894516883280617495),(142,1042420474522404676952757035030),(143,297139765346468063434265346080),(144,614090803705735640322612805679),(145,481938492549750801),(146,2454419164255842100553733996929030),(148,1085487363003785247),(150,69520097357131778393235488),(154,58830449360938),(156,1441214006856851488),(157,1116994974384021592),(158,53330005327897),(159,74960116183138948078551176),(160,39880572275193684827248186347142299695),(164,1254513719845685641222),(165,8670960626971792859293),(166,127243907144467899847467039),(167,7626485627525516440342994413297698),(170,75264524642103365527814190),(171,3813563557017258452113489657841407308654002182),(174,75264524642103917632733299),(176,183632065593358),(177,131956093378672),(179,1085493960879374360),(180,8855446081554486657054),(181,66524144861216),(182,69521278372114504304230430),(183,72544035498893657992716330),(184,1035951070201561121),(189,1121528812058116210),(190,136905574195431),(191,9187564043225844498547),(193,916177787546131378791088799762),(194,8855495625552529277082),(196,1121528813869957273),(197,1288047087694594062),(198,1288047087694561294),(199,542252195393276695529849618463),(200,34458075644729221595054112),(201,569518312461003295929179299866),(202,9187564043222757023858),(204,1080982120619196528),(206,3800466176179932749849),(208,53332488216593),(210,12214255649),(214,3910903417103307587590),(216,202317723639856),(218,9187293788211378331798),(224,1013396788114292769),(225,104580717184511244448808986),(229,4206335084793312657414),(230,91819019944070),(232,579424250811919991410277793906),(233,124804368777350),(234,222108060024866),(235,767614102425758273787547476001),(237,1116972981198831730),(240,1121528813869998126),(243,4169446099150908547104),(244,194621209362531),(247,1013393482733314071),(248,819680972919529498),(253,262474420197709230964178378775),(254,282282671080436143684361379866),(255,10847144912192706764806),(256,1121524415823773900),(257,2373289539141448770144299003297798),(259,517972787932479526),(261,7627032855660800925140297167069239),(262,819747502366441519),(263,704545),(267,66528037380129),(272,74961296734192629461532694),(273,299616250256924056167893393440),(277,166029410197518),(278,594274089346003109689253003311),(279,127006882013353),(281,16644522142),(283,6825804267362915311648),(286,1117015863494377505),(287,163834346430474),(288,93693817303194937204064271),(289,1117019166458986551),(290,75264524637602519377870963),(292,34457595844717575797997599),(293,136355549249651),(294,1002817873374779577945752330262),(297,3691680827513333019813702602768416),(298,26296202859673312393682958),(299,1121531011081502901),(302,1013431426622922866),(303,86871888511009),(313,1842027226464641058),(317,4888632710485944342458882945630240),(322,1058466323184050376),(323,6287846593079600353513665263353890),(324,500954136914040568625366293156229422964768),(325,193520556679200),(326,62129588412464),(328,8264650304559484502047),(329,1117015867520909405),(333,120410952900755),(334,391843407305375775),(335,594274089530529105467841511471),(336,53332421509152),(339,168228903346194),(340,168232929878034),(341,120960977658003),(342,1396214294534086694),(343,47834259308566),(344,5829819702267099873327),(345,72541378996580017582235678),(349,819754100241612915),(350,86871888822305),(351,9187577556224219463794),(352,1013430876665806993),(356,1085491215993126942),(363,9150666051473898553478),(366,123157785853985),(368,13208413748962376736809),(369,8301854571868054609943),(370,8855473083357954695207),(372,66196436693278663448338446),(373,86871888756769),(374,9187564045425672339503),(375,8782565635006296249892509514383366),(382,8560329705972183662639),(383,3689785713936698720281),(385,12766200864477599719450),(386,1121528813870399535),(387,1085491215858892833),(391,1035951623783448776),(394,846816880043695580120248672326),(395,9150643533478043730034),(398,8486322008206566809616),(403,8523413684433464639535),(409,74961555096721893122908191),(412,75264524655623515695136815),(415,136351925583929),(416,10551929453568162258958),(423,14228750536),(427,132506252165273),(431,8357263916845346266568618412359712),(436,8560329705972183736367),(438,71032952232041246001872943),(445,8486340009963444166703),(446,16644522030),(447,72846267147453198103879727),(449,1085491217737965584),(452,916150893189774406357742985266),(454,62126165450784),(457,4427691511731091472418),(461,517972787127312415),(462,5050745891045642769239154279718942),(467,3911160127231346622479),(469,1072090229865103933955069173774),(471,1630361895557537869),(472,53331481591822),(475,15200626076826045120544),(476,123323420558933361495900185),(478,12482625566),(479,1504242962169978911),(480,30225174812376516291387402),(482,1382623778508455942),(484,4206308036808745959447),(485,1540279456911474758),(486,8080642258478279213170),(491,183623811153990),(492,183623811153934),(493,106389161911773265653923865),(497,164713282907300587378293729459386179641367),(499,247614305093047990154204168202),(505,8523409193480704680050),(507,123709286916241),(509,25840603840534),(510,596753294007457792766359249038),(511,136904767307808),(517,58829979705429),(519,9187564043225575850098),(524,12470404365078758055954),(526,6288161063098064325695458599387167),(531,581898015048859899945064489075),(532,120410953375858),(534,132506251952285),(535,120410684416114),(540,120402764980251),(548,134704335847539),(551,1058466873409724530),(553,111230030553349177599197214),(557,123323420558933362368765984),(558,3948013107171844939802),(559,15054128486197920202784),(560,4169414546461900931103),(561,1540279456911376406),(562,1540278906820018198),(567,7707612789455434058513330266013768),(574,1085454381278830623),(578,111834161457776018038775858),(586,123155906756641),(589,1558296054712647754),(593,43985163116575),(599,11437499269896189689875),(601,14315123814493904920648),(613,136904768364576),(614,1585320401323098144),(616,1657386792460615727),(617,74962256073004386170961950),(618,7933045807684426907800),(620,53332421574688),(621,1585320400987529296),(624,1504264404458881038),(627,8634058098082430205982),(628,990912328974418034),(632,34760196392147388622708762),(633,2089335806503787954629580826001414),(635,17594266599438),(636,14508844000472858901004302),(637,2066251526631850164238),(638,16926990841650492131688462),(647,194620672491619),(648,194621209395299),(649,15705333875),(650,129208120270962),(651,15705358563),(652,15436898419),(654,8338914727844826472562),(659,15100780689),(661,1085496717980836020),(673,123709823385681),(684,13282160193960348811304),(694,66528171720760),(695,30790016974870),(696,66528238829624),(697,6774572423133787505701352387002382),(702,3948067150367910387726),(704,896305162765683222398009425960),(705,127243907139973097386860582),(711,132506252378321),(719,4132561623149539819554),(722,1058458625931436205),(723,111230030895666729744859183),(725,1085496168627806416),(735,85215305531423),(737,9150643533480191475826),(742,1666451723256750181),(743,1121520566727778418),(744,1062978718434410635),(749,63779392602162),(752,69519064483546403141206063),(754,432),(755,391843406298734606),(758,124258908258418),(761,13872496542212319518776),(762,19109721492803252088451594549830238214),(765,136905641074802),(767,9150643533480057020530),(771,136355885252788),(775,104584702257691367991140371),(787,129758144053347),(790,1121528813870358643),(792,428),(794,1771099121151472033814),(795,1035914782559182865),(796,213311967002658),(797,4206308036808745959442),(798,1823976541990764550),(799,1841990940500246534),(800,224856839094306),(801,3449143),(802,424),(803,3514655),(804,3547439),(805,9187564043226314358899),(808,2730433400723600564246),(811,3383583),(815,1117015865104793657),(817,846853145309220565352855535686),(821,3187043),(822,1035914782559297551),(823,3186983),(824,30239791251481),(826,3186987),(829,3383599),(831,463901001343385614),(832,31133049948863736691679246),(833,34155991687194967395319822),(834,1085496168627699915),(835,4132543606551738720290),(836,3186995),(837,121510733349021),(840,3383607),(842,247723820377620494),(843,1400660170740457503),(844,1292563332980850710),(845,3547447),(848,131956428898385),(851,3547457),(852,17594266632214),(853,9187537021627811831922),(861,391232575514785414669884710934),(863,3318099),(864,53332220182560),(867,132506251927705),(872,3187027),(874,1824012830304206920),(877,1121520016501768337),(879,3514711),(882,127008761258150),(884,75264524655623512339390578),(885,3514715),(887,59485386977857125842466692342934192162),(889,8671014676764995158130),(890,7785513052),(892,986403780672577675),(894,711649014735487006),(895,9187564043226246914162),(900,1302574),(901,62129588273200),(908,26391433527334),(909,3416427),(910,3481963),(911,463901001410535438),(912,1085494518957662409),(914,1080944184179867760),(917,463901001343385631),(922,252227419736555537),(923,3449203),(926,1992478062234533183494),(931,131951999451169),(934,1117015867252736089),(938,8043744285425212391538),(941,1080993112984207494),(942,136905372541043),(945,1585329197751697440),(947,136904701190297),(949,86871620321313),(952,544988887333396560),(954,34155991763780352531103776),(957,136904768413849),(961,55497297305169081291358455222612803607),(978,1017933926738837618),(982,2454429083796748003944180461404194),(985,1292577078218448927),(990,126458267320529),(991,75264155635162102235725938),(993,93696215596118192817561625),(999,9187564043226314358960),(1003,13208337187767973240879),(1011,132506252443860),(1018,118207768846450),(1020,819735405792378934),(1025,1747451636638908488),(1026,14206428078128464511811598),(1027,66527433523256),(1029,1085495068646342832),(1030,123705595469969),(1031,1288055334098952214),(1034,98967590625448),(1036,58830046847058),(1037,51510039290509598987455077833026879522),(1041,8265109703064537874528),(1044,12987052816778924843040),(1045,30789479956497),(1047,1292595222442418224),(1050,116009685147786),(1052,8892366595152122929266),(1060,132505379938449),(1066,8892366595151988711538),(1071,98967590600871),(1078,1499182),(1079,136904768725107),(1080,123705796829329),(1081,963870386419859479),(1083,1121528264047370354),(1085,32342455235198897004625926),(1086,132506252435616),(1090,819742001720664094),(1091,12618036865013211652127),(1094,123709756219537),(1096,8302003195060381950066),(1104,1013431426623348850),(1111,247724370401951767),(1112,3689528977419910856710),(1113,14942272545964605792262),(1122,3800479664988045328394),(1123,120410953269362),(1124,62129386946608),(1125,1504264404458881094),(1127,3911160127231346622474),(1128,3383655),(1133,2941215),(1134,1824012831176761416),(1135,3449209),(1136,886440030384621484789832400926),(1138,1058473471284658290),(1139,34155733486820580227538966),(1141,6125535302819505553570406605144070),(1145,1121528813870276723),(1146,1531950),(1147,3481959),(1148,8892344068353730928655),(1150,311),(1152,36574175471421786637598734),(1153,3547423),(1154,11142297321521979711530),(1155,827035228664883612133678768142),(1157,1441214006924009504),(1158,827035228702344553834146553870),(1159,14942074387581001416719),(1161,14351814606019314769930),(1163,123155906691105),(1165,842271545871089778),(1166,1396182408629731366),(1169,126457864577158),(1171,2066251534878254555158),(1172,3320567070499664904198),(1173,3514721),(1174,123157785804833),(1175,3481935),(1177,72846082387277389140992030),(1178,3514703),(1179,8301935639966459764766),(1181,86322065752154),(1182,1035907085977788447),(1183,3925385788800913585832644312726985958207111174),(1184,3481903),(1186,2029358041783033077782),(1187,14508844018487257410486286),(1188,3449175),(1189,26599578134303431016497166),(1192,1058472916629209118),(1193,1585329197751664672),(1196,8855495625552462184620),(1197,9150593984536427307062),(1198,436896997509955606),(1199,3416445),(1202,128100688592944),(1204,9187564045425672847533),(1205,14430126215),(1206,3689560502618242146321),(1207,1062978720179241074),(1209,4427691511731091611682),(1210,3416411),(1211,8043600154838469697559),(1212,544988887400505424),(1214,1053965468711075873),(1216,1288055334031802390),(1217,136351656902713),(1218,8633787858466026315806),(1220,63779258458189),(1225,14428987415),(1226,3689785715037888118818),(1227,9150643533478379274354),(1228,3481969),(1229,127008022642823),(1230,416),(1238,66196436765371992688033823),(1241,17044175241230),(1243,56630687907854),(1244,1116979576859156510),(1248,1017931725836279922),(1249,13208332681418425950255),(1250,53332488683552),(1251,129207784136843),(1254,1116992773749678110),(1255,1053963273782313099),(1259,1117024661197946937),(1260,131951059410991),(1263,986406529451376754),(1264,10670751777),(1265,3449191),(1268,120410617782426),(1269,30224879664471336938520591),(1274,16710967353),(1278,931005871429635979609993838622),(1279,8265123216607433457694),(1280,15101173920),(1281,247723820176367641),(1283,15100805201),(1284,9150395788766475239538),(1285,120410952876146),(1286,124259646742642),(1287,1017933926604423282),(1289,9150638968851158327395),(1290,6715263390866586460175),(1292,32342160285446053338234894),(1297,53332421525578),(1299,1117016966630621298),(1300,1080950779504091151),(1302,3758489632),(1303,1630365194696540234),(1305,8486340043495864393742),(1306,124259109585010),(1308,30789479899153),(1312,1080963976328511545),(1317,1657386792527863855),(1322,1121528813870293106),(1327,1747451634289860642),(1329,1585333595798052896),(1331,12618090908207934595091),(1336,8117490718327281238161),(1337,62476170260689937742652468468222591010),(1338,136904701657257),(1339,1085496168627699916),(1343,8080637785666051260531),(1344,136905573720217),(1346,15100985398),(1349,1085491219214344345),(1350,8486322015906839584791),(1352,12214599734),(1356,1819509228327788578),(1357,819754099772031030),(1363,123708548259985),(1371,51513710520554665933991331654632071206),(1373,1288132299912896534),(1375,1017933926738862194),(1379,7932775542222855159822),(1381,1121520564580032626),(1387,2028466291749552949036331521163270),(1389,1666466567536140370),(1390,120410952753266),(1391,9187537018878160076914),(1392,1099002568590942322),(1394,33853797224887238302957602),(1399,103371643899066700337438802),(1400,1013431425616298014),(1402,4464621025927287398432),(1403,4665404862538723675837768451358734),(1405,1049459124130234482),(1406,1396214294534086678),(1410,1504261105521393678),(1412,981863889644036127),(1413,8338910223695174844530),(1416,36271648796553706417479720),(1417,75264524642109967161540760),(1420,12619077197077225750535),(1424,118211795402866),(1426,1080963972637270070),(1428,8671010163816297185394),(1434,127008022667399),(1438,9187537010630480781426),(1439,1058473471284396146),(1440,136901345615986),(1445,1085496717980950733),(1452,131957301944492),(1454,9150593986729276547159),(1456,1008926173902356513),(1459,616566986015657720641381187614),(1461,123709756276893),(1462,8634112154473641828406),(1466,15053083657681976754216),(1471,13651712138410866925650),(1472,1693419988063158328),(1475,8486511180284925698087),(1476,1121528813870399654),(1477,1035951624186191974),(1478,129207784546474),(1479,86871082655759),(1480,1080950781652107297),(1482,25840670990358),(1485,1116979579208007713),(1487,1035914781552861214),(1488,810742502202261534),(1489,1080987066475348001),(1490,517963990832963606),(1496,127004733890631),(1503,96722773211589328304013344),(1507,1085469776858718353),(1509,1080992564033462302),(1517,8892141388778314014750),(1519,4243233078744013266991),(1521,6789217058629136621704),(1523,9187293788211378331784),(1524,981871586695684126),(1530,1080993118353195178),(1536,124806650757288),(1538,1116992770998689846),(1543,990912328102273181),(1544,34563579159943353538542336342077063198),(1545,1058466323049701515),(1555,1008926170479853643),(1558,1008905284121591904),(1560,963870386016215063),(1561,69518842685763405895426071),(1563,1035926881885814886),(1564,9150620988537844391975),(1567,11437373169657520111647),(1570,1008893184392421391),(1574,8892389092256384262289),(1592,1044962122311319761),(1604,123709823361177),(1605,1085496717511073962),(1609,136905372786805),(1614,136905372278937),(1618,891425031574052344718489354278),(1621,11437526291494759424041),(1637,8117274542246364061836),(1638,16712007737),(1639,1010267275345448851108805279782),(1642,123709823328401),(1647,11806461172968749006865),(1648,8043185754948442865670),(1651,75264229273503114548084790),(1653,1441182120080048145),(1656,13208332681419566800943),(1658,75264524660127115389788336),(1664,819741997224288271),(1665,711652309847171095),(1666,1085496717980688557),(1668,136905573703833),(1669,8855256872091256086551),(1673,1116992772810154000),(1677,136905372786872),(1689,1080992568462647392),(1691,13872496536165609562167),(1695,8043185786288417079336),(1700,108203104088588605979025455),(1707,1080990361923018823),(1711,1058470170803527819),(1712,1080950778497736734),(1720,1008923976758403161),(1729,1360149213027319846),(1731,53332488618016),(1739,123155906789409),(1740,1035914782559707169),(1744,544988887333396512),(1745,413),(1747,13245307242607756640304),(1750,1657386792527921199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x65c003887d0029 0x1e439b8001041e 0x182404240018222 0x140038111025a) (w 0x278c02d40158002 0x83c000800500f2 0x29c00c4001802a 0x46c00186a901a6)) (q (w 0x400285170596 0x216c001c8610ff6 0x1fc3bc4015877a 0x10b436381bb03de) (w 0x1f400080070f76 0x541de805b800e 0x21a4080837a802b 0xb6413f83c880fb))) (q (q (w 0x179434d8a2d05aa 0x1de4008801880ff 0x28cc22f80870056 0x5ec1d687bb065e) (w 0x216c00187db00fa 0x1bc434f80070596 0xbd432082f31b46 0x442e81f500fe)) (q (w 0xe3fd8861002a 0x16c50081b30fb5 0x1e64001833f02f6 0x7d403f82f305ee) (w 0x1fec42e8861002a 0xe00080070596 0x21242d586850955 0x522008c5cf02a2)))) (q (q (q (w 0x13cc1818819018e 0x15240088859096e 0x15f43eb808d0126 0x1eec0d181a90ef2) (w 0xd4430885b05ba 0x145c00387fb10ba 0x278c31886eb0002 0x14021820f00f2)) (q (w 0x1a000c2430006 0xc0cb80010096 0x9fc32080a28003 0x2174434885b02d6) (w 0xdf46d186f10ff6 0x21a466f83828007 0xdf40038da30d3e 0x1c62001c0030466))) (q (q (w 0xbec0f68807043e 0x1afc1b986628023 0x2ada00aca990d0e 0x25e41bb8ae503da) (w 0x12440a880150c56 0x1b7c2f2869b0c92 0x18542fb8d370c62 0x566d1874505f2)) (q (w 0x43c08383af02ad 0xbf416c823b0a16 0x2b9410981ed0022 0x5442c877106ee) (w 0x4ec30a85490bee 0x216c3dd8d711a6e 0xb2c3fd885d05ba 0x1d14000852f0b5e))))) (q (q (q (q (w 0x1b7c2f2869b1b46 0x1c4ce871b0c62 0xdf4107800f032e 0xbe400180050086) (w 0xd5c105401590d2 0x1a6c6d187450002 0x1c31886df0bca 0xe00a8003041e)) (q (w 0x560aa8709122d 0x144c075800f0c95 0x1c0018001000a 0x11e46758994806b) (w 0x643bc85970c5e 0x103c37480390bde 0x3b4516827d02fa 0xc00080070596))) (q (q (w 0x146d187530d3e 0x216c032885d0ff6 0x1c00080030087 0x3c00a404b806a) (w 0x1c00080350096 0x144c02140158006 0x400380150672 0xd600280030596)) (q (w 0x2cc3bc8bc70dd1 0x157c42d892d0352 0x1c00a83390a26 0x1400182cb0002) (w 0x4cc0ae4015806a 0x346c40580ab1626 0x140c0f0855f0f9e 0xb2c289862d0672)))) (q (q (q (w 0x1400080150006 0x163c0524005800e 0xc002803594aa 0x600a80070002) (w 0xe0e981cd1711 0x1332002c41f08d1 0x24ac4af800788de 0x1cbc39483f107de)) (q (w 0x1a00ac5b90eea 0x1e3788753076e 0x21b4021c0011079 0xe344fa88c88097) (w 0x207c08f405b8506 0x1f61f4828315ea 0x21643b802501f1 0x13fa043caa7126d))) (q (q (w 0x12a052c4290f7a 0x1160218329008a 0x1140d283290465 0xb7402240a78002) (w 0x335422686da8157 0x2ac43882bd1502 0x1140d280a7032e 0xc2400b40ab8002)) (q (w 0x65c48b876b0a0e 0x402281a5014e 0x44f040178156 0x24ca00bc045002e) (w 0x403b4045837a 0x1de00b83570003 0xc3c12e856910dd 0x1eec1ef801709fe)))))) (q (q (q (q (q (w 0x3c423883510946 0x8cc000804b172a 0x18c432380fc8003 0x215c0258077014f) (w 0xee2000c7db0002 0x7400040778516 0xd443d9818c803b 0x23e4236846901e2)) (q (w 0x18b427f88f307be 0x8cc000801d0096 0x29c42b40ab802e 0x12c021877b0156) (w 0x5c00082330abe 0x4119801d006a 0xb74000c7db002e 0x7429387ba803b))) (q (q (w 0x1f6c000801708fa 0x419480428003 0x5e1ac82528003 0x200ec2470001) (w 0x246c0004035849e 0x12e0b280008087 0x2053c15b0001 0xc8400040ab863e)) (q (w 0x3ae47a800081a7 0x2076c3250001 0xc6c00040f98632 0x11e023800081fb) (w 0x2080c6f90001 0x304c00041119596 0x46e2d28000822b 0x208fcc4d0001)))) (q (q (q (w 0x357c000412d981e 0x4c66828000825f 0x209bc9c10001 0x664000413b8296) (w 0x54655d80008297 0x1772000c0dd0001 0x40c06280c716da 0x2afc4b58a0881bb)) (q (w 0x1a20a9c4290a3a 0x1fc46b089cd08f6 0x1a63f687d30fd2 0x54c3038a0d139d) (w 0x54e55f8ae10852 0x11ec3f888871179 0x55600c8aef12b6 0x55e5b68c050bad))) (q (q (w 0x210a0acca131179 0x1f620adcb250542 0xa244a9415d82d6 0x149429186f482bf) (w 0x5ce0ae87f082cb 0x246086809105dd 0x191c00c83411509 0x152c6d341758c62)) (q (w 0x1aa40868a848303 0x149c19985028333 0x3620d3c25f032e 0x4cc26a40d98852) (w 0x1e9406c88a10a0e 0x29605284291416 0x256c208810d055d 0x1b7c00c831516ba))))) (q (q (q (q (w 0x18fc05140d98c62 0x6a620e88448267 0x9520d5c1230eed 0x1ac07541af85f2) (w 0xb944eb8c3e8367 0x241433641bf8fda 0x5bc0e6c28304da 0x19140d98941034a)) (q (w 0x62a0b7c23901d6 0x1c7a0e7c4f703f6 0x77e14181d9812a 0x15bc0f0c2a30155) (w 0x4340ef88bd05f2 0x27f20efc1a5041e 0x6940df81df139a 0x1d1432181b3041e))) (q (q (w 0x3ac0b78da300f2 0x406088ea82df 0x73a0d9c23904d2 0x25040e641bf9452) (w 0x23c0d981cd8c8a 0xf409c81b1007e 0x368c393869f0506 0xfa0d9c6451282)) (q (w 0x1fdc42381df9a02 0x9ba0d9c1b303cb 0xa0c09c8d83074e 0x1f640fcc1f503df) (w 0x6cc3e987e50fd2 0x368c322869f1282 0x12445c41b38aee 0x8e40608000840b)))) (q (q (q (w 0x8140fa890511d6 0x4e40d88021011e 0x1794141838d007a 0x25046d187270d3e) (w 0x28ba000c1e50c8a 0x261410384d1079e 0x1fa43ec87eb03ea 0x368c38d87270002)) (q (w 0x630481b3133a 0x1fb440b8577037d 0x2e00581168043 0x191432388f70042) (w 0x213c45d82e50c62 0x3ac0008817115a 0x2aa000c16f0c12 0x149c3e441178472))) (q (q (w 0x3ac0fa831d170e 0x45e15181168273 0x67c09c82db1b06 0x694107810d0346) (w 0x1e432186451282 0x75c3f4416f81d6 0x1d1c0d2857702de 0x1e432186451282)) (q (w 0x9c4be416f81d6 0xa94047887b004f 0x360c16d826f05ea 0x67c0d88139187e) (w 0x3ac08682830346 0x368c39381a5041e 0x1e432186451282 0x7d45cf82068273))))))) (q (q (q (q (q (q (w 0x4e40cfc7e90fd6 0x69410780eb02de 0x21ea000c0010e8e 0x42413f806d0a42) (w 0x13dc38f81cf01ba 0x1e439b86310c8e 0x32743d341b3838e 0x75e61b8a03037f)) (q (w 0x73a0f2c72b01d5 0x3ac0f281c7012a 0x79631886470aee 0x18c4323822b039d) (w 0x2540e7c6451282 0x82e1bc8ae48413 0x17c417c821314e5 0x204445288bd186e))) (q (q (w 0x16bc6d1874503ca 0x84628c80010262 0x1d14309820b0c29 0x2e433f420b85f2) (w 0xa8c15280ab0472 0x190c31c891d042b 0x2e840fa821300f2 0x1f4c3f287e90fe2)) (q (w 0x409880eb0422 0x15c1df42118a32 0x86642388c50a62 0x86e1388055047d) (w 0x1a2415385d90432 0x3bc0618a5f0cea 0x1fdc2bb84f70316 0x24d432385e5108e)))) (q (q (q (w 0x1cdc32289410c62 0x301410ccd0100f2 0x3ac108884b0fb2 0xb8429081d48423) (w 0x8ec2868d490c7a 0x19fc0e780dd0212 0x23dc4a084f70456 0x25403c87370c8a)) (q (w 0x18fc667421d81d6 0x374084821f0476 0x1cdc27b871f0cfe 0x23dc0fa853500f2) (w 0x230404a82258c8a 0x16bc10e881f02b2 0x22cc20c415981d6 0x156438887150da2))) (q (q (w 0x184c2ed843d06f2 0x7b416882d30ada 0x4242f88da30e8a 0xbec10f8612843b) (w 0x874137827110f6 0xd040c580dd0212 0x1d14318864709ee 0x1cdc32289411b46)) (q (w 0x22e4452881100f2 0x56445e80950be2 0x184a0acc5af01d6 0x14c458421d8a42) (w 0x14e33f8135003e 0xa94029835d10f5 0x261417089c30bb2 0x1fa44dc87f10fd6))))) (q (q (q (q (w 0x23dc0ac87d30fca 0x3ac03c87370c8a 0x336066873c80a7 0x3340fb8023040d) (w 0x191c27b818b019e 0x1e439b85d90c62 0x30144268d01019b 0x212c3ec815716da)) (q (w 0x1e439b80530fee 0x4d600080eb0422 0x6fa0acc5770411 0x75a0dfc4f701f6) (w 0x4d409880eb03ca 0x5820ebc5190002 0x8e45b3859507be 0x1fa438f867f04fa))) (q (q (w 0x9143c1801882c3 0x31144ff8d870d82 0x2f6c5b383df11f2 0x1f943e9852b171e) (w 0x75c318893502c2 0x3ac28c8001026a 0x58466682d882c3 0x7d42b580790c86)) (q (w 0x4c40eb87e91742 0x409a851901d6 0x73c286822482c3 0x25432289410456) (w 0x3ac30481d78b5e 0x5e4345888e83cb 0x2a640db80711166 0x25b451687850f92)))) (q (q (q (w 0x11b4224861f05e6 0x3ec00c87a70eba 0x62c61b80f10212 0x191c0df84f70682) (w 0x229440880eb0c62 0x6fe075809503ca 0x35e38f821f01ad 0xfe447c824513fd)) (q (w 0x642bf85970b96 0x2e7c5ed83d507a6 0x15241b980d7171e 0x1fac4c28d491386) (w 0x6fc3e987e50fd2 0x58432288f70e3a 0x4d430485af01d6 0x8c49f41618002))) (q (q (w 0x1004251884506aa 0x3bc13e85c907be 0x179427b818b0186 0x18c449589350c8e) (w 0x1fdc423896d0eee 0x4c46738d01037f 0x23120f2c7d90b5e 0x18fc5ba4209908e)) (q (w 0x9bc0118373043e 0x824036c20700da 0x13dc0c580dd019e 0x191c3fb86090b5e) (w 0x1cdc32289410c62 0x21345b6884b00f2 0x212c3ec81e51a02 0x1464075813502c2)))))) (q (q (q (q (q (w 0xcd438f41358002 0x36640cd816682c3 0xb6404a816082cf 0x83c0d2810d03ea) (w 0x59c07580790c86 0xc1a0b0c1350002 0x1e4402687e30d8e 0x83c3f887c3110a)) (q (w 0x1fa403c8643034a 0x327424a419b81d6 0x4c45d0819b0592 0x1faa0cdc1970a32) (w 0x1fa40cd81e597be 0x4d410781a502c2 0x2fd2000c00101d6 0x191c010413583c6))) (q (q (w 0x8e40e688bb0c62 0x3ac0008519026a 0x1f640ef884e8043 0x8409ac7f7108e) (w 0x71c230402181d6 0x191447b8d490a42 0x58404488ce82c3 0xbd46c181b30362)) (q (w 0x1a7c141890b007a 0x19144a08da30e4e 0x22b4005416183ea 0x1ac3048161102e) (w 0x2e32288f703ea 0xa0c48582f90409 0x1a7c00588111176 0x1772005cda30e4e)))) (q (q (q (w 0x21ec15282db018e 0xa0c6c1871f003e 0x26140fa8d490a9e 0x1f943f487ed0fd6) (w 0x191447b89410016 0x4d403c87370c86 0x1c62005c0eb0042 0x2504136401f83ea)) (q (w 0x1d7412b40218c8a 0x58603380ea818f 0x22cc0c1419b8fd2 0xd040c5810305a6) (w 0x1afc0f9826709ee 0x1e439b86310c8e 0x243c48984ae8307 0x190c0c182710112))) (q (q (w 0x143c32280791282 0x66c54c8a5f0cd6 0x2294408857701d6 0x31c68440898fd2) (w 0x19c413284f6818f 0x2e3406387a701f6 0x146407580890472 0x2263f4800b0002)) (q (w 0x60e044816b1179 0x60c13f8da30415 0x2c2d780eb0be2 0x22445e88a51022) (w 0x60e08184ae8113 0x56607581590111 0xbdc5c680c70f21 0x3ac00f8a2d0472))))) (q (q (q (q (w 0xbdc0f085e08337 0x3ac5c680c70f22 0x41c1c441b18a32 0x2e415282db05aa) (w 0x297c0d882390cfe 0x2c00085190336 0x1e439b864303ea 0x1f943e980eb0112)) (q (w 0x85452f419b82b2 0x66c3f88173123a 0x7d40ac87d30fca 0x3ac04480790c86) (w 0x211c68080ee8113 0x56607585e50fb2 0x2d2c12289b70031 0x231445980571086))) (q (q (w 0x1fdc28c80eb03ee 0x30c10d884b108e 0x191c2bb84f70316 0x3ac32289410c62) (w 0x2a6452f86751a02 0x211c3fb800b02b2 0x56607580890fb2 0x301407582190fb1)) (q (w 0x226044884b02b2 0x13dc11d81ed0781 0x19144a0802104de 0x229440880eb012a) (w 0x1f240db81b482b3 0x13dc07880fb0f4e 0x99c0c1890e8337 0x25b454c87850336)))) (q (q (q (w 0x2c000805302b2 0x204407580790c86 0x22445c87e9114a 0x35242a483fe82b3) (w 0x23dc38f80950fd6 0x14c07581590c8a 0x1bba0c1c00b0112 0x75c3e987e5130a)) (q (w 0x16bc02986090306 0x22432288f70016 0x14e075815903ea 0x16bc30488c500d9) (w 0x332036c8470fee 0x33c0368157180a 0x340427b818b01ba 0x19144a086310c8e))) (q (q (w 0x212c3fb80790e6e 0x14c4268b6d0fb2 0x2e075800b0112 0x14e07581d902cd) (w 0x65c16480c70929 0x1b44e6801a80db 0x8e44a08643171a 0x1fa400f864500f2)) (q (w 0x69428c80eb00a6 0x6e000800b0aee 0x3ac1078053033d 0x6e00581a50036) (w 0x1e43218335187d 0x83c075816703ea 0x1fc200fc00b034a 0x1f8c6cb804d036a)))))))) (q (q (q (q (q (q (q (w 0xb640788873008a 0xcd403c876f0c86 0x7c3f481f50502 0x3c0cb800101d6) (w 0x6c00581a5041e 0x40b7800a8003 0x1fa409c88ba8037 0x7e00580010036)) (q (w 0x79400d81390015 0x7c10780010e8e 0x2c0d280eb0036 0x2e05887d88003) (w 0x6e07585bf0001 0x3aa00fc5f10415 0x1ec2029c1430162 0x2e342ca83a9014e))) (q (q (w 0x44e3867f0472 0x6c07587e90a32 0x22608c846480db 0x18fc3f1845b08bd) (w 0x1f4c6818107008a 0x2e7c04480458fca 0x9141d440c78fd2 0x271c07e8b8d0b2a)) (q (w 0xa9431e40cd8a32 0x5cc4e68a9905aa 0x24c0638019019a 0x190c0368b8f011a) (w 0x1e436f892b11ee 0x1fa40fa86310c8a 0x3ac00d87d30fca 0x50c075800b0002)))) (q (q (q (w 0x7e43f6406d8002 0x6c3e987e50fd2 0x25046d1869f0aee 0x4d4075806d0c8a) (w 0x57a036c0eb00da 0x31e49a892b0e4e 0xb842ec82a510f5 0x1cdc33f80d70be2)) (q (w 0x7d4103837300f2 0x33632288f71a92 0x334442802305b1 0x1f943e9864301ae) (w 0x7d4103837300f2 0x8e32288f71a92 0x161413283ff02e5 0x1c742d7802307aa))) (q (q (w 0x23dc6a48549130a 0x7d43f582070c8a 0xf5438f40238fd2 0x8c3f68283145e) (w 0x1fac4c281f5040e 0x191438e801b0fd2 0x50c00580eb00da 0x9ba005c0eb0002)) (q (w 0x1fdc01f401b915e 0x8e42780eb108e 0xfe1d280350b21 0x3aa036c5e70031) (w 0xd42e840cd972a 0x46c0238b59006b 0x2cd40508725073e 0x6c14181630f56))))) (q (q (q (q (w 0x13dc32480f101f6 0x224a06bc0eb0bca 0x62c14188ad01c6 0x240c084803d0036) (w 0x35c2f284f70c92 0x2c07585e70032 0x8e431385d881af 0x18a4010826f059a)) (q (w 0x2a4141838d0b2e 0x1e439b85e50c92 0x3ac06b87d30fda 0x13da06bc00b0a5e) (w 0x9645df40ad815a 0xbcc00e85a312d2 0x175a06ec6230312 0x1b208cc4111926))) (q (q (w 0xb4c2ee40ad815a 0x142c11c840904e2 0x19245a58c8b13d2 0x28403c87370bca) (w 0x225208dc0f101d6 0x7a09ac8b501c6 0x4e617c85f1043a 0x46c13f8745026a)) (q (w 0x62c00d822b0286 0x368c08486470c92 0x3ac27b86310bca 0x2b403685af0a5e) (w 0x7e13f801e80db 0x1b606b806d0015 0x322c1b38005069d 0xaac02380fd0dfa)))) (q (q (q (w 0x163ae862d0026 0x1f8c009c5270f61 0xbdc51c82ff0ede 0x11e07587e50fa6) (w 0x1e42056c55f01b9 0x143f080ad008e 0x1600585e50d4e 0xe405385890155)) (q (w 0x15bc13e87b10546 0x62201cc2f7145a 0x1dbc3d88047823e 0x1e44056c0651056) (w 0x1f8201cc0eb0072 0x1e439b80390232 0x340a01cc50b0fbe 0x1f7c3258039015a))) (q (q (w 0x1b400580d7000a 0x7c0b940ad81d6 0x1fc46d187e50fa6 0x16bc03680ad003f) (w 0x2c29780eb01ae 0x2b6075809500db 0xa0c293835f1889 0x2e3c29786090f62)) (q (w 0x134c39380eb0fa6 0x2c0758da31452 0x192c022803881af 0x2345c780050fbe) (w 0x3ac318892b0126 0x1b405680d70016 0x2b406b85af003e 0x2c29780eb00da)))))) (q (q (q (q (q (w 0xe641ca8928800b 0x22fc2388351077e 0x3c4115801b0506 0x62c49a81090206) (w 0x18c432383410032 0x142f2864909ee 0xe6075809501d6 0x1f440db868b14e1)) (q (w 0x1b643d8270808b 0x11405040ad85a2 0x1e3454c88b3112a 0x3c411588b50f5e) (w 0x62c0a1810901f6 0x6c14086310c8e 0x3ac2f2864909ee 0x14bc00d827f0272))) (q (q (w 0x8ac27b8da30e8a 0x6e2f2864901d6 0x22541498395158d 0xce42d7801a808b) (w 0xd0400c872101d6 0x25428986310c8e 0x14075800b0072 0x1fb45e580a88037)) (q (w 0x1f4c075800b0a5e 0x7a01cc01b000a 0x14bc01c85af0672 0x1407585130016) (w 0x42445940058036 0x2b6c0be401b83aa 0x1ee200fc411060a 0x1d8c1c784b1025a)))) (q (q (q (w 0xe637d86cf09c2 0x10ac2d080350ff1 0xd6236899b0142 0x2863258cf502fd) (w 0x30144ad8a63029d 0x9f401a80a110a6 0x19c078892b0e8a 0x14bc5ca86311b46)) (q (w 0x21142d780eb0fee 0x35e4b687768143 0x30c4050887d037a 0x1fdc5ca80f1006a) (w 0x1dda01ac0eb108e 0x1e5c3dc8853008e 0x211c07982230342 0x211425b85af0aee))) (q (q (w 0x8c01a8843150a 0x2861398066806b 0x211c3fb80dd8146 0x18c449587d910a6) (w 0x8c54885130672 0x2c0758d01006a 0x20a2002c0050fb2 0xfc40248557132a)) (q (w 0xa0c268890b1b5a 0x179435386311256 0x2e2cc8da30e4e 0xfa45ca89930945) (w 0xe3439380488047 0x34c00240359b46 0x18c449583da800b 0x3f613980768093))))) (q (q (q (q (w 0x7fc03641198de2 0x1b613f8a5f0cde 0x22b208dc08f0249 0x49629085231b5a) (w 0x299a05bc105016d 0x24a41528415090a 0x9bc02a81eb03e6 0x43462289810042)) (q (w 0x192431886df0c8e 0x83c03c87370bca 0x192401e807300ab 0x68c0cb84910bca) (w 0x3ac00287470506 0x51c0f981ac825b 0x2604307802104de 0x191c0868b61188a))) (q (q (w 0x192431886eb0dbe 0x2c2209ac20f0bca 0xf7c4b241398a4e 0x4d4281850710de) (w 0x4b42f28649007a 0x65c3a381a30506 0x15dc0758005034a 0x1ebc446878c825b)) (q (w 0x11dc4c483e6826b 0x17c41fd860f028e 0x1d1c1418054829f 0x192401e81a3034a) (w 0x12441258b6b0bca 0x1409680eb032e 0x1d1c0a78b6082af 0x191c007823d01b2)))) (q (q (q (w 0xf431886eb0dbe 0x1e408e85e50c92 0x4346d18727024a 0x150a06cc20f034a) (w 0x17d424d83d90962 0x183c157837106b6 0x65c04a81390822 0x1bac36f89350c8e)) (q (w 0x1794324803d0c62 0x3ac6d18727024a 0x83c0868079023a 0x4b40ab824b01b2) (w 0x3ac2978005034a 0x124402a81a481b3 0x65c3a3828300e6 0x1794324803d0346))) (q (q (w 0x2d8202ac0eb000a 0x13441ef85070736 0x1c9c0cb8747004e 0x14075820f1b46) (w 0x144a013c0d900aa 0x2b92023c64b008e 0x2e0461f847f03da 0x11c11e865f029a)) (q (w 0x3c6cb8495112e 0x11f40d185af0a5e 0x83c0d2810d0d2a 0x1a6c3a28073012a) (w 0x65c2f28da300f2 0x1560758027000a 0x126a00fc01f01d5 0xf9c56b85730766))))))) (q (q (q (q (q (q (w 0x2a2c3e8407386b6 0x11dc424823d1736 0x173400f80730876 0x1cdc0a28147055e) (w 0x10445d289350dd6 0x4a431880791366 0x11f404a869500aa 0x43400780eb004e)) (q (w 0x7e002820f034a 0x50c07581f10009 0x7e069801f0002 0x200a013c01d0155) (w 0x30421380b906de 0x8bc6004055814e 0x1ce05e8369053e 0x1514013821310bd))) (q (q (w 0x232c15d83511622 0x29fc01d838f17ce 0x182448680550dfa 0x14107800f032e) (w 0x3ac00f87e50fa6 0x13202ac549014e 0xfc02a87f1139a 0x136c52585970b3a)) (q (w 0x24d449586490e4e 0x17946d188c90fd6 0x1f8c107828d0c62 0x1424a8d97122e) (w 0xfe075801f0506 0xf5c1b782a50405 0xdac2eb85dd0796 0xbf42a2850b06a2)))) (q (q (q (w 0x1b7c49a8411041a 0x13603c87370c62 0x8b405e806f0281 0x31c202ac19701d6) (w 0x1f84208800f16fe 0x83c03c8737003e 0x10402a40c1800a 0x3c02681dd061a)) (q (w 0x365c48b87e50fa6 0x30403d87e1092a 0x1794324890d0126 0x23242a48631126a) (w 0x358401f8283041e 0x1f8c07587ed034a 0xe72020c01f000a 0x26414f80730066))) (q (q (w 0x304020803b017a 0x12546cb8917032e 0x1794324890d00f6 0x23242a48631126a) (w 0x1f8c6b08005007e 0x3ac00f87ed0506 0x12cc05c85728067 0x11ec4bc85f3020e)) (q (w 0x1fc44e68221042e 0x368c49a87450066 0xfc3f084110c62 0x14107800f034a) (w 0x3ac3f687e50fa6 0x34c00f87e31ac2 0x1f84278816c8067 0x83c0078143014e))))) (q (q (q (q (w 0xec06980008077 0x14000cd970fc6 0x2212019c033003e 0x1fc423d856d01a6) (w 0x1f8c107800f008e 0x12546cb8917003e 0x7c0008033000a 0x21c1754001800a)) (q (w 0xf7c4834033857a 0x149c2838b8f08a6 0xa0c00081970066 0x17943248631126a) (w 0x3ac3f68da30e4e 0x69201dc01f000a 0xcc29380d30566 0x1fa4002800101d6))) (q (q (w 0x405f801f0076 0x600f8005032e 0x14bc1c6807d0cbd 0xce4075400580d6) (w 0xce1ac8088803f 0x1db2000c0ed0001 0x27c4eb403b9056 0x27640308a2d1a26)) (q (w 0x19243538631126a 0xfe6d187270bca 0x145402e8137024d 0x244680818c8083) (w 0xd4423186e11206 0x2544594832703d6 0x6400080eb0a2a 0x1060188040808f)))) (q (q (q (w 0x21cc026c283124d 0x13ec32b811880ab 0x22b440b884f0682 0x154514889f0f56) (w 0x25ba02ac8730032 0x71411c899901ee 0x203c31a89470cba 0xa0c2978001012a)) (q (w 0x3ac02a8a4101d6 0x4020887312a2 0x3ac30482ed092a 0x125402a40618002) (w 0x242b186f280ab 0x4c451385ff068a 0x2544a540098a2a 0x11c02a80090812))) (q (q (w 0x125403089830e9a 0x21cc00c895101d6 0xa12004c0010082 0x29d41b68adf0aca) (w 0x40668950808f 0x131450782c080ab 0x65c12f876b014e 0x15400080db0a2a)) (q (w 0x402088730012 0x1e4417b87d88013 0x1e9c45280fc8083 0x13ec0408b8703ea) (w 0x203c32b86f1012a 0x211407e879680c3 0x8ac0308073908e 0x197432b89410de2)))))) (q (q (q (q (q (w 0x18604a84fb101e 0x3ec03ec1cf0f4d 0x3cc4bb409181d6 0x2444228797006e) (w 0x3ac03080950002 0x1a4408c40918aee 0x12204cc94505b2 0x3ac3f287d304fe)) (q (w 0x1dc046863e8093 0x1a9433d892b04de 0x3fc02483370d3e 0x1fa40fa809901ea) (w 0x1f943c887e30fb2 0x12607580910fa6 0x1e5a03bc2f700f9 0x25dc03b884501e6))) (q (q (w 0x15dc06680f11416 0x10407580950002 0x12600484950092 0x262030c06101d5) (w 0x1f8c3ec87e903ea 0x1843e987e50f22 0xcc3d3406181d6 0x252432180eb05ee)) (q (w 0x674425407793c6 0x196c03b88450f2e 0x18402080eb101e 0x1254024801910e6) (w 0x6ec1bf40498012 0xb940fa831d0f92 0x1cd427d8a850102 0x2a12026c095009a)))) (q (q (q (w 0x3ac026806185c6 0x1fa026c0090092 0x1f6403bc7e903ea 0x402687d30fca) (w 0x332004c00901d6 0x104024804d80c2 0x70412f40098012 0x402480090083)) (q (w 0x2340e5400981a6 0x18643980cc8093 0x1e843d181330f5d 0x25dc07d8109028e) (w 0x3c41158a0b00e6 0x2e5449586490186 0x25431885e50162 0x3ac141814b081e))) (q (q (w 0x12540b0827d0002 0x1fa039c49500c2 0x19c324827f015a 0x1e8c3c987a90bca) (w 0x40c07d81091866 0x3ac04a8001172a 0xdc079884280fb 0x403e8797108a)) (q (w 0x18403984950012 0x46409e4009892a 0x3ac3f287d31b46 0x1e443ec87e3092a) (w 0x13602680098012 0x1c0c1f381e9075d 0x4020804c80c3 0x4c3b740418012))))) (q (q (q (q (w 0x1e4417b80eb1472 0x34c00480410fb2 0x56c422400981da 0xd0c2b386f28027) (w 0x44400e8959102a 0xfcc274401d8a2a 0x442a40418002 0x13e02785e4809b)) (q (w 0x1794393812501dd 0x17ec10040739b46 0x1f6000861f0c46 0x2b2048c1fb00c5) (w 0x1f4c03f409985ea 0x1f6400080eb0fca 0x207c61c807e813f 0x2b600080eb116a))) (q (q (w 0x3aa019c03301d5 0x1efa027c001009e 0x404d842913d2 0x3ac2e780468137) (w 0x11e000851501a6 0x1e9401881150085 0x2e600085150852 0x2f650780f91469)) (q (w 0x254402a810d0f71 0x2fe05c80190002 0x3ac5a58113069d 0x3060008515017a) (w 0x1a8427c86831a15 0x4fc0db8b8f13b2 0x23940f588350a92 0xb5c1a783650dca)))) (q (q (q (w 0x10bc0c283a5073e 0x48405f85c3014e 0x2e400c80bd0182 0x34c4a88515008e) (w 0x2f6004800101d6 0x208c25888e70df9 0x52c227811501e2 0x2b742148a0b0536)) (q (w 0x2fe000800901d6 0x311444f828309f1 0x270a061c7e3170e 0x355c45d834111b6) (w 0x13e206cc7ed1452 0x20bc0a840e981d2 0xbcc311854901e7 0x3d60758283124e))) (q (q (w 0x31e38688d1018d 0x1c0c31188dd046d 0x33c43eb85110a92 0x1f943f4895d018e) (w 0x12442bb80c301ea 0x2fc00c80eb0002 0x12467840f5817a 0x358414180c70d02)) (q (w 0x2a34083810f0fc6 0x15dc00080f5021a 0x6405e80eb0922 0x4340744049817e) (w 0x205c17288ad01b2 0x3ac00087ed1452 0x366264813a818f 0x642bb8049018d))))))))) (q (q (q (q (q (q (q (q (w 0xe2024c0bd017e 0x21144278d010756 0x1243ec87f7108e 0x4541e6403981d6) (w 0x2456e84290536 0xcc3e440498002 0x196c321894913c6 0x3a600c810d02a2)) (q (w 0x47c61b40f58092 0x1cd404081f5063a 0x3640bd82f3061a 0x434004800101d6) (w 0x3d607a80490032 0x2e3c3b783eb00e9 0x2e84013811f167a 0x29c06c817b061a))) (q (q (w 0x2d0407a87e30f62 0x3ac01c80090002 0x1dda03ac0bd01a6 0x9c08f8b3d05d2) (w 0x3640bd830d1536 0x211468087b9014e 0xe45a080750fb2 0x2400080eb01a6)) (q (w 0xbe461c86348073 0x43403ac283124e 0x1f8a06cc01901d6 0x6406380d900d2) (w 0x12442bb8001017e 0x62034c039017a 0x34041418b251202 0xdc429884f1096)))) (q (q (q (w 0x40758069108a 0x76a034c039017a 0x10a43fa811515ba 0x249a05fc0090002) (w 0x22f417c8d370d0e 0x237c04a869512ba 0x366086880f0cb6 0x1f5c040805f08c5)) (q (w 0xf8406c81f506b2 0x278c0aa84090176 0x254407865b1292 0x16bc00c810d01d6) (w 0x2f401c8069017e 0x197c5c3808080bf 0x64075810d00be 0x17e05e8039017e))) (q (q (w 0x1f4c3f289cd00ed 0xe4075800100be 0x5c425405f817a 0x6402f884512b6) (w 0x2f42488001017e 0x25ca00bc0d30072 0x257407986950d02 0xa0c086809507d2)) (q (w 0x31c0618283124e 0x18240758577021a 0xe8c56f40398032 0x4dc3b3834f0eb6) (w 0x145400486ab0062 0x8041b6405f8002 0x3ac00e8a75171a 0x145415f85fb00be))))) (q (q (q (q (w 0x17e00b801d8002 0x40a5802301d5 0x40a582910047 0x4a034c16901d6) (w 0x5c0b480690072 0x43402a401380be 0xd441c786508073 0x4c00280ea80ab)) (q (w 0x17e1248018800b 0x1fb40a5884f13ae 0x13a034c0eb0002 0x207c45188950122) (w 0x1a203bc0eb117a 0x160698013000a 0x9a009c0010115 0x15dc0e78c3700a6))) (q (q (w 0x11b459e809501d6 0x32745a080cd01e2 0x1400980010012 0x332013c0eb002e) (w 0x1a600c8053821a 0x47c6734027804e 0x6fc5a087770f72 0x211c4258d0112da)) (q (w 0x2400080270fee 0x5c00280130b5e 0x167c237402781d6 0xbcc17a817b075a) (w 0x27144af807f06ea 0x1fa45f4899d03ea 0x1f943ec89ff0fc6 0x182400980270fa6)))) (q (q (q (w 0x5c2bb800101d6 0xb6a009c0050b5e 0x158c59f81eb0d2e 0x17b41c7800d0546) (w 0xd44233812f0bfe 0x4dc078832703b6 0x4c4075805d0062 0x62006c0010a2a)) (q (w 0x3ac0068027853a 0x1eb2006c013000a 0xec4306860b04fe 0xa8404b84d900ce) (w 0x211442188531a02 0x3ac00687f7108e 0x142d780170aee 0x37444d40058026))) (q (q (w 0x18ea006c8a51022 0x160c48e85210392 0x9fc006803183ea 0x5ac49586430206) (w 0x1dc3188079019a 0x3600080eb0aee 0x18c4050892b0145 0x1fdc423884510a6)) (q (w 0x174006806880bb 0x4c002801701d6 0x226c6d0888e800b 0x36086804f117a) (w 0x25443f481f5013d 0x4c00287d9139a 0x16069800101d6 0x4e000804701b5)))))) (q (q (q (q (q (w 0x245c58c890f91 0x3ac4ec86ba802f 0x1de0028009111a 0xbcc11c8c8b02f5) (w 0x1dc5c78255100a 0x3ac086801703ea 0x2444680130002 0x640028a85000a)) (q (w 0x2e3c03940498092 0x40a58283010a 0x134009807381d6 0x1402480690026) (w 0x31a024c005150a 0x1d608680eb00ea 0x2e400c80391509 0xa0409a4039800a))) (q (q (w 0x1f240fa81af09f2 0x1d4363888d171e 0x3ac004812b021a 0xe405f8019150a) (w 0xe602480050aee 0x3ac012883900d5 0x36c034806b8002 0x12400280010072)) (q (w 0x30e201cc005150a 0x1fd4004404985f2 0xa0c0c040758002 0x2bc43f3407791c2) (w 0x39431187ed0ad2 0x250417989cd03de 0x368c322807f0d3e 0x1f644a887e903ea)))) (q (q (q (w 0x3ac01c87d30fca 0x34c00285770002 0x25244f18088800b 0xbb4023801c8073) (w 0x2f8a00ec00101d6 0x15bc1518317132e 0x65c00480eb0242 0x694107810d04be)) (q (w 0x68c00e865f0002 0x38406a4047800a 0xc5c4cb85ed1616 0x2d400085150012) (w 0x7432f80470182 0x43448b800f032e 0x140d181a5041e 0x19f43218038803b))) (q (q (w 0x83c622835904de 0x83c086828301d6 0x5c40d18b87034a 0xe60758005003a) (w 0x464e8b411859 0xe45d1811f0012 0x68c48b800104be 0x23f461f4039800a)) (q (w 0x745c380390cbe 0x83c0d280eb0346 0x41c0e5401d800a 0x3ac0198cf10126) (w 0x360c38f80510002 0x3ac0fa820f0506 0xcc078839c8073 0x44a887e90012))))) (q (q (q (q (w 0x250401c87ed023e 0x1914321894913c6 0x97c0cb857700f2 0x1410781a5122e) (w 0x400e89510fd2 0x201c321881a8073 0x8f44e6847b00f2 0x1f8c3f481f50072)) (q (w 0x743e987e512a2 0x83c00080eb034a 0x1a0431b401d800a 0x2e3c4ec83df15ee) (w 0x3ac00988710a0e 0x1b1c0d2820f032e 0x97c00480d3003a 0x69c009c001000a))) (q (q (w 0x1400080d3003a 0x1fc40fa80768073 0x25443f489cd0fda 0x7436380130072) (w 0x3c12f80d3034a 0x2400080eb000a 0x26c0258002800b 0x40048add0536)) (q (w 0x52c4d680ea8007 0x3ac01380010852 0x34cc054889e801f 0x3ac00780139012) (w 0xc013400f8a5e 0x135a001c0eb001e 0x10c0e881010776 0x2b74214829b0f4a)))) (q (q (q (w 0x3e00085cf0012 0x76001851701d2 0x3ac463805513bd 0x2c45d40398002) (w 0x2294408889b1172 0x32c01c8019009e 0x4075801d014e 0x2bec53b400b8006)) (q (w 0x3c49d89e91246 0x124456e8429118e 0x1a4007c0010a2e 0xe00280030016) (w 0x182442782830069 0x14bc075884d0fee 0x65414c8c008017 0x157c059801f0dd2))) (q (q (w 0x35c00ec0090002 0x3ac42387f70016 0x2c0c7884a8017 0xc3fb80370032) (w 0xe002800101d6 0x4c0758023004d 0x2e297800501d6 0x157c00084cb081d)) (q (w 0x2e075800b004e 0x19fa009cb8f09ed 0xefc4478ce100b2 0x7e25b80950162) (w 0x8ac52f80571225 0x2540588067077e 0x594322892f1282 0x4242388351003e))))))) (q (q (q (q (q (q (w 0x24bc06680f10206 0x26200fc0eb0c8a 0x40c08482f513d6 0x226c5c3804f00fe) (w 0x7c44b8809113a 0x3ac00086451282 0x1a4001800b000a 0x210c0f3884e8017)) (q (w 0x7e0758005109a 0x210c00f801d0355 0x1a00fc005109a 0x166400a854d1b46) (w 0x44278283096e 0x3ac42188470c12 0x1c466540079096 0x2a6c01287b90286))) (q (q (w 0x210c0048c9d00c6 0x27200ac0010222 0x1ddc00a80191a02 0x210c42387f712da) (w 0x145c003884b01d6 0x2c422801f109a 0x1fb2001c0050006 0x3ac3f287d3015e)) (q (w 0x1f8c3ec80078002 0x2e00280030fd6 0x1dbc14080651459 0xc075800b003a) (w 0x1c3f1400b800a 0x642003c0050fd6 0x3c00c802b173e 0x3e3f180010fca)))) (q (q (q (w 0x1b542bc843d1445 0x27fc26c837508de 0x329400787e117d2 0x75432083ad0e2e) (w 0x278c17982f502f6 0x267403c807f12be 0x1fa40fa80070b5e 0x1f643f187eb0016)) (q (w 0x182400187d30fca 0xe002800101d6 0x368c393812508c1 0x1e3228941007a) (w 0x1c4eb814b00bd 0x1e001800101d6 0x214c4278b2515e9 0x3ac0018007108a))) (q (q (w 0x40658b94800f 0x1b4077400b81d6 0x250408581050236 0x6432285e501a2) (w 0x21144268853006e 0x3ac00587f7108e 0x14bc00180050002 0x230404a80448017)) (q (w 0x14941f18d3e801f 0x1a1c40386130906 0x1d1437883b114c6 0x5ac13f82f91b46) (w 0x25432289410456 0x222407181fc802b 0x5444b8809113a 0x3c4084800f02d6))))) (q (q (q (q (w 0x14bc00180eb172a 0x2c00385af0002 0x3ac0138455000a 0x37c59a87f8801f) (w 0x6dc0bc817700de 0x48c50c87770286 0x12dc00480eb1a02 0x9ec4218001004a)) (q (w 0x213442184b70f72 0x1c005800f108a 0x203a003c0050002 0x12427e400b8d32) (w 0xa8c07580950016 0x1428b80010f4a 0x1c00180010196 0x10e4058400b80d2))) (q (q (w 0x3ac68089c5136e 0x64003884b108a 0x2c000803712b6 0xbe445e400b8006) (w 0x4086804f0492 0xbd400d400f81d6 0x2254056804f00c6 0x22d445e881f1146)) (q (w 0x13da00ac00d0032 0x38c0c9401b8482 0x7e4528811111e 0x190c000803101d5) (w 0x8c00f889a8047 0x9fc00d81030212 0x6400a82f902d6 0x2c03c8643001a)))) (q (q (q (w 0x174001800701d6 0x1602003c00301d6 0x98c38d820b0c52 0x368c1c681ed03ea) (w 0x1f4c04f815d133a 0x27343ec80eb0fca 0x2e00287eb0fe2 0xe0698003000e)) (q (w 0xe4a003c03302e1 0x2024622826f03da 0xddc32289410346 0x2e8c2d3828309a2) (w 0x182448b852f003a 0x25f40d18da30e4e 0x3ac00181a5000a 0x2524321810d000e))) (q (q (w 0x83c0d2807913c6 0x358426840078006 0x1f8c48b801d1746 0x25f40038da30e4e) (w 0x360758003000a 0x8e419882ad0155 0x304200ac0eb1b06 0x2f6c2be807b07fa)) (q (w 0x7d400a87ed1092 0x145c0b881110b9e 0x65c00480a7001a 0x245c4be800104be) (w 0x19144a080790c86 0xc10781a5000e 0x52200ac00501d6 0x104c22c8b19011a)))))) (q (q (q (q (q (w 0x70c1ca80330afa 0x25d43e9897d09ce 0x278c4a48643133a 0x83c322892f00f2) (w 0xc5b0800501d6 0x340b887e317d2 0xc0d28007002a 0x33c5d883be800f)) (q (w 0x260406489290732 0x7cc5c38645125e 0x20240d48c3f03d6 0x25f424881a305f2) (w 0x190c0868007047a 0x3ac318864700f2 0xc10781a5000a 0x51c4598060801b))) (q (q (w 0x102c3078b05077e 0x46228c2708ba 0x1c6c4ba897d041e 0x24bc03c8949133a) (w 0x3ac31886470c8a 0x225c0018b61000a 0x30fc0f981f51012 0x190c00681a305f2)) (q (w 0x83c0d280eb00f2 0x360018007047a 0xa0c26885570059 0x1f943e98ba31796) (w 0x83c3f1847b100e 0x564be8da30e4e 0x2b9465581170021 0x29c315897906ee)))) (q (q (q (w 0x1e4321880701d6 0xf1200dc47b0ae2 0x314154823b021e 0x7b4655801105b2) (w 0x1e4321800101d6 0x1dc41bb8ae48023 0x412f801b16c2 0x542d788070fca)) (q (w 0x27343f1847b0022 0x1c11e800d0fa6 0x144be80eb034a 0xa1a00ac003041e) (w 0x190c008801503ea 0x1f8c4e6847b00f2 0x8f400687d30fca 0x83c00081a5000e))) (q (q (w 0x14075800312fa 0x211c06b400381a6 0x4c07540078fee 0x2a140868009111a) (w 0xc00080290032 0x6412487b8801b 0x149c017889105e6 0x2400080eb037a)) (q (w 0x346c0a540118006 0x3ac01d805b05e6 0x140c1ef81b90002 0x24000802509fe) (w 0x4e00680110006 0xf43be824d03a9 0x20c0c382f5024a 0x66439389410c8e))))) (q (q (q (q (w 0x18c40ba8a85145a 0x1bfc4ec8da30c8a 0x4400980190eaa 0x3ac5a08767001a) (w 0x3600080030012 0x1d4020804b03a5 0x240008153166a 0xc0298a848027)) (q (w 0x1400980158032 0x332009c00d0006 0x14041fb8b2101e2 0xc0048025037a) (w 0x1f9a00dc0010026 0x13dc01f80f11642 0x4c0128005001a 0x3ac00d8b8f0002))) (q (q (w 0xc54280690006 0x4e00080a4801b 0x1c086804f002d 0x145c00180130032) (w 0x4400280eb001a 0xc0268072800f 0xbba003c00d000e 0x2854047831d021a)) (q (w 0x1c00c81750106 0xc00080110bca 0x52003c0eb001a 0x1428b800102a6) (w 0x1ac008c00d000e 0x4e001800d000e 0x214c42180b70235 0x5d400787f7108e)))) (q (q (q (w 0x1c00880130032 0x1e00180eb001a 0x2e8437f80350fd9 0x18243e9852f0ece) (w 0x1dbc14080011682 0x360758009010e 0xa0400682b10fd1 0x1fac00580870ede)) (q (w 0x2407580070fb2 0x2aa003c003000a 0xbcc11c864315fa 0x1f401080790286) (w 0x2e3c50089d91366 0x97c363819710e2 0x43407580030012 0x4003820f034a))) (q (q (w 0x1c406825e8017 0x3600080030012 0xccc073854309a1 0x368c393800d1722) (w 0x97c36381970016 0x3ac00180090002 0x1c7a005c007000a 0x21c45c7893d13b2)) (q (w 0x1b1c0d2819701d6 0x24000800704be 0x1c2a005c00b0006 0x1fac3f68283140e) (w 0x65c12f86c70016 0x2400080eb000e 0x3b40698003000a 0x0)))))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h30 h32 h39 h55 h59 h61 h62 h95 h96 h97 h108 h126
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3995,(R u1 Z9 1),(R u1 Z9 1)⟩,Z950,Z2057,Z3007⟩,⟨⟨(R u39 Z307 39),Z4119,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u32 Z1190 32),Z2233,Z3542⟩,⟨Z522,(R u32 Z1412 32),(R (R Z2483 u108 108) u111 111),Z3771⟩,⟨Z725,(R u98 Z1826 98),(R (R Z2722 u55 55) u61 61),Z3910⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4014,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z985 18),Z2093,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨(R Z349 u103 103),Z4138,(R Z349 u103 103),(R Z349 u103 103)⟩,(R Z1233 u96 96),(R Z2302 u61 61),Z3616⟩,⟨Z556,(R u127 (R u95 Z1592 95) 127),(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨Z786,Z1887,Z2782,Z3931⟩⟩,⟨⟨⟨Z184,Z4039,Z184,Z184⟩,Z1051,(R u34 Z2125 34),Z3328⟩,⟨⟨Z406,Z4160,Z406,Z406⟩,(R u82 Z1323 82),Z2356,Z3665⟩,⟨(R Z617 u108 108),(R u34 (R Z1729 u2 2) 34),(R Z2643 u119 119),Z3849⟩,⟨(R Z826 u96 96),(R u98 Z1942 98),Z2904,(R Z3951 u14 14)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4059 u29 29),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1129,(R Z2193 u59 59),Z3467⟩,⟨Z488,Z1370,(R u63 Z2394 63),Z3724⟩,⟨Z660,Z1780,Z2679,Z3882⟩,⟨(R u82 Z909 82),(R u39 Z2013 39),Z2947,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3999,(R u65 Z26 65),(R u65 Z26 65)⟩,Z962,Z2064,Z3071⟩,⟨⟨Z314,Z4124,Z314,Z314⟩,(R u32 Z1200 32),Z2240,Z3553⟩,⟨Z529,Z1430,(R (R Z2487 u108 108) u128 128),Z3787⟩,⟨(R Z747 u31 31),(R u98 Z1838 98),Z2733,Z3914⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4023,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1000 82),Z2102,(R u62 (R u30 Z3195 30) 62)⟩,⟨⟨Z361,Z4143,Z361,Z361⟩,(R (R Z1260 u26 26) u29 29),(R (R Z2325 u111 111) u125 125),Z3620⟩,⟨Z564,(R u127 (R u95 Z1598 95) 127),(R u98 (R u82 Z2583 82) 98),Z3827⟩,⟨(R u32 Z797 32),(R (R Z1900 u97 97) u103 103),(R Z2800 u126 126),Z3935⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4043,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1059,(R u98 Z2151 98),Z3339⟩,⟨(R u1 Z423 1),(R Z1337 u94 94),Z2364,Z3683⟩,⟨(R (R Z639 u14 14) u29 29),(R u98 Z1739 98),Z2647,Z3861⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1949 98),(R (R Z2910 u119 119) u128 128),(R Z3955 u14 14)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4063 u29 29),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1141,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3493⟩,⟨Z501,(R u95 Z1378 95),(R u63 Z2401 63),Z3738⟩,⟨Z670,(R (R Z1793 u97 97) u103 103),Z2690,Z3886⟩,⟨(R u82 (R Z916 u66 66) 82),(R u39 Z2019 39),(R (R Z2960 u123 123) u125 125),Z3975⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4005,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z966,Z2076,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u39 Z318 39),Z4128,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1214,Z2276,Z3572⟩,⟨Z539,(R Z1442 u96 96),Z2512,Z3793⟩,⟨Z751,(R u39 Z1854 39),(R (R Z2750 u119 119) u125 125),Z3919⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4027,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1010 82),(R Z2111 u97 97),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z385,Z4147,Z385,Z385⟩,Z1271,Z2329,Z3637⟩,⟨Z594,(R u32 (R u30 Z1618 30) 32),Z2610,Z3832⟩,⟨Z808,(R u34 Z1910 34),Z2871,(R Z3940 u14 14)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4047,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1070,(R u98 Z2163 98),Z3395⟩,⟨(R u65 Z443 65),Z1349,(R Z2378 u126 126),Z3697⟩,⟨Z648,Z1746,Z2655,Z3868⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1962 39),Z2921,(R Z3959 u14 14)⟩⟩,⟨⟨⟨Z287,Z4088,Z287,Z287⟩,(R (R Z1155 u31 31) u55 55),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3503⟩,⟨Z512,(R Z1391 u123 123),Z2448,Z3758⟩,⟨Z715,(R u34 Z1801 34),Z2696,Z3898⟩,⟨Z926,Z2028,(R u62 Z2966 62),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4010,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z973 18),Z2086,Z3112⟩,⟨⟨Z329,Z4134,Z329,Z329⟩,Z1227,Z2294,Z3578⟩,⟨Z547,(R u95 Z1485 95),(R Z2538 u97 97),Z3801⟩,⟨Z782,(R u39 Z1868 39),(R u62 Z2755 62),(R Z3924 u29 29)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4031,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1023,(R Z2116 u97 97),Z3323⟩,⟨⟨Z402,Z4153,Z402,Z402⟩,Z1282,(R u62 Z2335 62),Z3651⟩,⟨(R Z613 u108 108),(R u34 (R u1 Z1663 1) 34),(R (R Z2620 u55 55) u59 59),Z3840⟩,⟨Z816,(R u98 Z1932 98),(R (R Z2881 u55 55) u64 64),(R Z3944 u14 14)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4055 u29 29),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1114 82),Z2174,Z3462⟩,⟨(R u65 Z450 65),(R (R Z1366 u31 31) u59 59),(R u63 Z2385 63),Z3716⟩,⟨Z653,(R u39 Z1763 39),Z2670,Z3876⟩,⟨(R u82 Z902 82),(R (R u39 Z1982 39) u55 55),(R (R Z2934 u59 59) u61 61),Z3964⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4115,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u95 Z1166 95),Z2228,Z3525⟩,⟨Z517,(R u32 Z1401 32),(R Z2459 u64 64),Z3763⟩,⟨(R Z721 u94 94),(R u34 Z1813 34),Z2706,(R Z3902 u29 29)⟩,⟨Z937,Z2053,(R Z2989 u26 26),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3996,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z952,(R Z2058 u103 103),(R Z3012 u126 126)⟩,⟨⟨Z308,Z4120,Z308,Z308⟩,(R u32 Z1191 32),Z2235,Z3543⟩,⟨Z524,(R u32 Z1413 32),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3773⟩,⟨Z726,(R u98 Z1828 98),(R (R Z2724 u55 55) u61 61),Z3911⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4017,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z997 82),Z2094,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z350 u103 103),Z4139,(R Z350 u103 103),(R Z350 u103 103)⟩,Z1235,Z2307,Z3617⟩,⟨Z557,(R u127 (R u95 Z1594 95) 127),(R u34 (R u18 Z2560 18) 34),Z3816⟩,⟨(R u32 Z787 32),Z1888,Z2783,Z3932⟩⟩,⟨⟨⟨Z185,Z4040,Z185,Z185⟩,Z1053,(R u34 Z2128 34),Z3333⟩,⟨⟨(R u1 Z417 1),Z4162,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1328 82),Z2357,Z3670⟩,⟨Z618,(R u98 Z1735 98),(R Z2644 u123 123),Z3854⟩,⟨Z830,(R u98 Z1943 98),(R (R Z2906 u119 119) u128 128),(R Z3952 u14 14)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4060 u29 29),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1130,(R Z2195 u59 59),Z3488⟩,⟨Z489,(R u95 Z1372 95),(R u63 (R u39 Z2396 39) 63),Z3733⟩,⟨Z663,Z1781,Z2680,Z3883⟩,⟨(R u82 Z910 82),(R u39 Z2014 39),Z2948,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4000,(R u65 Z28 65),(R u65 Z28 65)⟩,Z963,Z2065,Z3085⟩,⟨⟨(R u39 Z315 39),Z4125,(R u39 Z315 39),(R u39 Z315 39)⟩,(R u32 Z1202 32),Z2241,Z3559⟩,⟨Z530,Z1436,Z2488,Z3789⟩,⟨(R Z748 u31 31),(R u98 Z1841 98),Z2736,Z3915⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4024,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1007 82),Z2103,(R u62 (R u30 Z3196 30) 62)⟩,⟨⟨Z377,Z4144,Z377,Z377⟩,Z1265,(R (R Z2326 u111 111) u125 125),Z3632⟩,⟨Z565,(R u127 (R u95 Z1599 95) 127),(R u98 (R u82 Z2586 82) 98),Z3829⟩,⟨Z804,(R (R Z1901 u97 97) u103 103),(R Z2804 u126 126),Z3936⟩⟩,⟨⟨⟨Z194,Z4044,Z194,Z194⟩,Z1064,(R u98 Z2152 98),Z3341⟩,⟨(R u1 Z424 1),Z1341,Z2368,Z3684⟩,⟨(R (R Z643 u14 14) u29 29),(R u98 Z1740 98),Z2652,Z3863⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1950 98),(R Z2911 u128 128),(R Z3956 u14 14)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4081,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2218 u108 108) u111 111),Z3495⟩,⟨(R Z507 u66 66),(R u95 Z1379 95),(R u63 (R u39 Z2402 39) 63),Z3739⟩,⟨Z701,(R (R Z1794 u97 97) u103 103),Z2691,Z3895⟩,⟨Z917,(R u39 Z2020 39),(R (R Z2961 u123 123) u125 125),Z3976⟩⟩⟩,⟨⟨⟨⟨Z88,Z4006,Z88,Z88⟩,Z970,Z2077,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u39 Z319 39),Z4129,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1215,Z2281,Z3574⟩,⟨Z542,(R Z1443 u96 96),Z2513,Z3794⟩,⟨(R u95 Z753 95),(R u39 Z1855 39),(R Z2751 u125 125),Z3920⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4028,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1011 82),(R Z2112 u97 97),Z3317⟩,⟨⟨Z394,Z4148,Z394,Z394⟩,Z1274,Z2330,Z3639⟩,⟨Z597,(R u32 (R u30 Z1620 30) 32),(R (R Z2615 u55 55) u59 59),Z3833⟩,⟨Z810,(R u34 Z1916 34),Z2872,(R Z3941 u14 14)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4048,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1072,(R Z2166 u108 108),Z3445⟩,⟨(R u65 Z446 65),Z1355,(R Z2379 u126 126),Z3703⟩,⟨Z650,(R u39 Z1751 39),Z2656,Z3873⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1965 39),Z2922,Z3961⟩⟩,⟨⟨⟨Z288,Z4093,Z288,Z288⟩,Z1156,(R (R Z2222 u111 111) u123 123),Z3505⟩,⟨Z513,Z1394,Z2453,Z3759⟩,⟨(R Z718 u94 94),(R u34 Z1802 34),Z2697,Z3899⟩,⟨Z934,Z2031,Z2968,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4011,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z974 18),Z2088,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z331,Z4135,Z331,Z331⟩,(R Z1229 u96 96),(R Z2297 u61 61),Z3579⟩,⟨Z548,(R u95 Z1487 95),(R Z2539 u97 97),Z3803⟩,⟨(R u32 Z783 32),Z1872,(R u62 Z2761 62),Z3926⟩⟩,⟨⟨⟨Z172,Z4032,Z172,Z172⟩,Z1039,Z2117,Z3324⟩,⟨⟨Z403,Z4154,Z403,Z403⟩,Z1285,(R u62 Z2337 62),Z3654⟩,⟨(R Z614 u108 108),(R u34 (R u1 Z1666 1) 34),Z2623,Z3841⟩,⟨Z818,(R u98 Z1936 98),(R (R Z2883 u55 55) u64 64),(R (R Z3945 u14 14) u29 29)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4056 u29 29),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1115 82),Z2179,Z3463⟩,⟨(R u65 Z452 65),(R (R Z1367 u31 31) u59 59),(R u63 Z2388 63),Z3719⟩,⟨Z654,(R u39 Z1764 39),Z2671,Z3879⟩,⟨(R u82 Z903 82),(R (R u39 Z1983 39) u55 55),(R (R Z2935 u59 59) u61 61),(R Z3965 u29 29)⟩⟩,⟨⟨⟨Z300,Z4116,Z300,Z300⟩,(R Z1178 u119 119),Z2229,Z3536⟩,⟨Z518,Z1403,(R Z2460 u64 64),Z3764⟩,⟨(R Z722 u94 94),(R u34 Z1814 34),Z2710,Z3907⟩,⟨Z938,Z2054,Z2994,(R Z3985 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3997,(R u65 Z24 65),(R u65 Z24 65)⟩,Z953,(R Z2059 u103 103),(R Z3016 u126 126)⟩,⟨⟨(R u39 Z309 39),Z4121,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1192,Z2236,Z3546⟩,⟨Z525,Z1424,(R (R Z2485 u111 111) u128 128),Z3774⟩,⟨Z729,(R u98 Z1829 98),(R (R Z2726 u55 55) u61 61),Z3912⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4018 u29 29),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z998 82),Z2096,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R Z351 u103 103),Z4141,(R Z351 u103 103),(R Z351 u103 103)⟩,Z1251,(R (R Z2323 u111 111) u125 125),Z3618⟩,⟨Z558,(R u127 (R u95 Z1595 95) 127),(R u34 (R u18 Z2561 18) 34),Z3823⟩,⟨(R u32 Z794 32),Z1898,Z2789,Z3933⟩⟩,⟨⟨⟨Z186,Z4041,Z186,Z186⟩,Z1057,(R u34 Z2131 34),Z3335⟩,⟨⟨(R u1 Z420 1),Z4163,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1329 82),Z2359,Z3680⟩,⟨Z631,(R u98 Z1736 98),(R (R Z2645 u119 119) u123 123),Z3858⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1944 98),(R (R Z2907 u119 119) u128 128),(R Z3953 u14 14)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4061 u29 29),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1132,(R Z2196 u59 59),Z3489⟩,⟨Z497,(R u95 Z1373 95),(R u63 Z2398 63),Z3735⟩,⟨Z664,Z1782,Z2681,Z3884⟩,⟨(R u82 Z912 82),(R u39 Z2016 39),Z2958,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4002,(R u65 Z29 65),(R u65 Z29 65)⟩,Z964,Z2067,Z3087⟩,⟨⟨(R u39 Z316 39),Z4126,(R u39 Z316 39),(R u39 Z316 39)⟩,(R Z1205 u22 22),Z2242,Z3560⟩,⟨Z531,Z1440,Z2499,Z3791⟩,⟨(R Z749 u31 31),(R Z1850 u108 108),(R (R Z2747 u119 119) u125 125),Z3916⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4025,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1008 82),Z2106,(R u62 (R u30 Z3197 30) 62)⟩,⟨⟨Z378,Z4145,Z378,Z378⟩,Z1267,(R Z2327 u125 125),Z3633⟩,⟨Z571,(R (R u95 Z1600 95) u96 96),(R u98 (R u82 Z2587 82) 98),Z3830⟩,⟨Z805,Z1905,(R Z2805 u126 126),Z3937⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4045,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1065,(R u98 Z2160 98),Z3359⟩,⟨(R u1 Z426 1),Z1343,Z2370,Z3686⟩,⟨Z645,(R u98 Z1742 98),Z2653,Z3864⟩,⟨(R u82 (R u65 Z859 65) 82),Z1955,Z2912,(R Z3957 u14 14)⟩⟩,⟨⟨⟨Z244,Z4083,Z244,Z244⟩,(R (R Z1153 u31 31) u55 55),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3496⟩,⟨(R Z509 u66 66),Z1381,Z2435,Z3741⟩,⟨Z702,(R (R Z1795 u97 97) u103 103),Z2692,(R Z3896 u14 14)⟩,⟨Z922,(R u39 Z2021 39),(R (R Z2964 u123 123) u125 125),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4007,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z971 18),Z2080,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u39 Z320 39),Z4131,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1218,Z2283,Z3575⟩,⟨Z543,(R Z1445 u96 96),Z2525,Z3799⟩,⟨(R Z772 u111 111),(R u39 Z1866 39),(R (R Z2752 u119 119) u125 125),Z3922⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4029,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1012 82),(R Z2114 u97 97),Z3318⟩,⟨⟨Z400,Z4149,Z400,Z400⟩,Z1277,Z2331,Z3641⟩,⟨Z599,(R u32 Z1623 32),(R (R Z2616 u55 55) u59 59),Z3835⟩,⟨Z812,(R u34 Z1917 34),Z2878,(R Z3942 u14 14)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4051 u29 29),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1103 82),Z2170,Z3449⟩,⟨(R u65 Z447 65),(R (R Z1363 u31 31) u59 59),(R Z2380 u126 126),Z3704⟩,⟨Z651,(R u39 Z1752 39),Z2664,Z3874⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u22 22) u26 26),(R u39 Z1971 39),Z2932,Z3962⟩⟩,⟨⟨⟨Z293,Z4097,Z293,Z293⟩,(R u95 Z1157 95),Z2224,Z3517⟩,⟨Z515,(R u32 Z1399 32),(R Z2456 u64 64),Z3760⟩,⟨Z719,(R u34 Z1810 34),Z2699,Z3900⟩,⟨Z935,Z2051,(R u62 Z2971 62),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4012,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z981 18),Z2089,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z332,Z4136,Z332,Z332⟩,(R Z1230 u96 96),(R Z2299 u61 61),Z3613⟩,⟨Z551,Z1490,Z2541,Z3806⟩,⟨Z784,Z1877,(R u62 Z2767 62),Z3929⟩⟩,⟨⟨⟨Z175,(R Z4034 u29 29),Z175,Z175⟩,(R (R Z1044 u22 22) u29 29),(R u34 Z2119 34),Z3325⟩,⟨⟨Z404,Z4156,Z404,Z404⟩,Z1287,(R u62 Z2341 62),Z3661⟩,⟨(R Z615 u108 108),(R u34 (R u1 Z1668 1) 34),(R (R Z2641 u119 119) u123 123),Z3847⟩,⟨Z821,(R u98 Z1937 98),(R (R Z2884 u55 55) u64 64),(R Z3947 u14 14)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4057 u29 29),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1121 82),Z2185,Z3464⟩,⟨Z455,(R u95 Z1368 95),(R u63 (R u39 Z2390 39) 63),Z3721⟩,⟨Z657,(R u39 Z1765 39),Z2673,Z3880⟩,⟨(R u82 Z906 82),(R (R u39 Z1984 39) u55 55),(R (R Z2938 u59 59) u61 61),Z3967⟩⟩,⟨⟨⟨Z302,Z4117,Z302,Z302⟩,Z1182,Z2230,Z3539⟩,⟨Z519,Z1404,Z2476,Z3765⟩,⟨(R Z723 u94 94),(R u34 Z1815 34),Z2719,Z3908⟩,⟨Z940,Z2055,Z2995,(R Z3986 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3998,(R u65 Z25 65),(R u65 Z25 65)⟩,Z961,(R Z2060 u103 103),(R Z3017 u126 126)⟩,⟨⟨(R u39 Z310 39),Z4122,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u32 Z1199 32),Z2239,Z3547⟩,⟨Z528,Z1429,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3784⟩,⟨Z735,(R u98 Z1837 98),Z2732,Z3913⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4020,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z999 82),Z2097,(R u62 Z3194 62)⟩,⟨⟨Z353,Z4142,Z353,Z353⟩,(R (R Z1256 u26 26) u29 29),(R Z2324 u111 111),Z3619⟩,⟨Z559,(R u127 (R u95 Z1597 95) 127),(R u98 (R u82 Z2577 82) 98),Z3826⟩,⟨(R u32 Z796 32),(R (R Z1899 u97 97) u103 103),Z2795,Z3934⟩⟩,⟨⟨⟨Z187,Z4042,Z187,Z187⟩,Z1058,(R u98 Z2148 98),Z3337⟩,⟨(R u1 Z421 1),(R u82 Z1334 82),Z2362,Z3682⟩,⟨Z633,(R u98 Z1737 98),(R (R Z2646 u119 119) u123 123),Z3860⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1948 98),(R (R Z2909 u119 119) u128 128),(R Z3954 u14 14)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4062 u29 29),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1135,Z2211,Z3491⟩,⟨Z498,Z1375,(R u63 (R u39 Z2399 39) 63),Z3737⟩,⟨Z665,Z1792,Z2682,Z3885⟩,⟨(R u82 Z914 82),(R u39 Z2017 39),(R (R Z2959 u123 123) u125 125),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4003,(R u65 Z31 65),(R u65 Z31 65)⟩,Z965,Z2070,Z3091⟩,⟨⟨Z317,Z4127,Z317,Z317⟩,Z1212,Z2243,Z3561⟩,⟨Z532,(R Z1441 u96 96),Z2511,Z3792⟩,⟨(R Z750 u31 31),Z1852,(R (R Z2748 u119 119) u125 125),(R Z3918 u14 14)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4026,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1009 82),Z2109,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z380,Z4146,Z380,Z380⟩,Z1268,(R (R Z2328 u111 111) u125 125),Z3635⟩,⟨Z593,(R u32 (R u30 Z1617 30) 32),Z2594,Z3831⟩,⟨Z807,(R u34 Z1906 34),Z2859,Z3938⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4046,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1069,(R u98 Z2161 98),Z3392⟩,⟨(R u65 Z441 65),Z1344,(R Z2376 u126 126),Z3688⟩,⟨Z646,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2654,Z3866⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z1959 39),Z2920,(R Z3958 u14 14)⟩⟩,⟨⟨⟨Z275,Z4085,Z275,Z275⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2220 u108 108) u123 123),Z3498⟩,⟨(R Z510 u66 66),(R u95 Z1384 95),Z2446,Z3756⟩,⟨Z712,Z1799,Z2693,Z3897⟩,⟨Z924,Z2025,Z2965,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4009,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z972 18),Z2083,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z328,Z4133,Z328,Z328⟩,Z1224,Z2285,Z3577⟩,⟨Z545,(R u95 Z1484 95),(R Z2537 u97 97),Z3800⟩,⟨Z777,(R u39 Z1867 39),Z2753,Z3923⟩⟩,⟨⟨⟨Z139,Z4030,Z139,Z139⟩,Z1021,(R Z2115 u97 97),Z3321⟩,⟨⟨Z401,Z4150,Z401,Z401⟩,Z1280,(R u62 Z2332 62),Z3644⟩,⟨Z612,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2619 u55 55) u59 59),Z3837⟩,⟨Z814,(R u34 Z1922 34),(R (R Z2880 u55 55) u64 64),(R Z3943 u14 14)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4054 u29 29),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1109 82),Z2172,Z3460⟩,⟨(R u65 Z449 65),(R (R Z1364 u31 31) u59 59),(R Z2381 u126 126),Z3706⟩,⟨Z652,Z1754,Z2665,Z3875⟩,⟨(R u82 Z901 82),(R (R u39 Z1979 39) u55 55),(R (R Z2933 u59 59) u61 61),Z3963⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4114,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u95 Z1160 95),Z2226,Z3524⟩,⟨Z516,(R u32 Z1400 32),(R Z2458 u64 64),Z3762⟩,⟨(R Z720 u94 94),(R u34 Z1811 34),Z2700,Z3901⟩,⟨Z936,Z2052,(R u62 Z2977 62),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4013,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z983 18),Z2091,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z348 u103 103),Z4137,(R Z348 u103 103),(R Z348 u103 103)⟩,(R Z1232 u96 96),(R Z2300 u61 61),Z3614⟩,⟨Z554,(R (R Z1498 u94 94) u125 125),(R u34 (R u18 Z2551 18) 34),Z3808⟩,⟨(R u32 Z785 32),Z1886,(R Z2776 u22 22),Z3930⟩⟩,⟨⟨⟨Z176,Z4036,Z176,Z176⟩,(R (R Z1048 u22 22) u29 29),(R u34 Z2122 34),Z3327⟩,⟨⟨Z405,Z4158,Z405,Z405⟩,(R u82 Z1316 82),(R u62 Z2343 62),Z3663⟩,⟨(R Z616 u108 108),(R u34 (R u1 Z1669 1) 34),(R (R Z2642 u119 119) u123 123),Z3848⟩,⟨(R Z824 u96 96),(R u98 Z1938 98),Z2897,(R Z3950 u14 14)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4058 u29 29),(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1126 u94 94),(R Z2191 u59 59),Z3465⟩,⟨Z486,Z1369,(R u63 Z2392 63),Z3722⟩,⟨Z659,Z1770,Z2678,Z3881⟩,⟨(R u82 Z907 82),Z2011,Z2946,Z3970⟩⟩,⟨⟨⟨Z305,Z4118,Z305,Z305⟩,(R u32 Z1187 32),Z2231,Z3540⟩,⟨Z520,(R u32 Z1411 32),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3769⟩,⟨Z724,Z1824,(R (R Z2721 u55 55) u61 61),Z3909⟩,⟨Z941,Z2056,Z3001,Z3991⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
