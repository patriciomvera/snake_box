import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s1871869 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 106115557105825) (lf 3482023) (lf 9518817198302440800262)) (node (lf 12282175639) (lf 14564368533) (lf 10469769244) (lf 12282175639)) (node (lf 10773348927599370633250) (lf 1117020816129425608) (lf 13087752250) (lf 10773348927599370633250)) (node (lf 133602945163411) (lf 1711436585663037532) (lf 16107044960) (lf 133602945163411))) (node (node (lf 11208351879) (lf 11953940565911115726914) (lf 3383707) (lf 11208351879)) (node (lf 10404224881745549475850) (lf 136354006204616) (lf 1597603) (lf 10404224881745549475850)) (node (lf 96218878664843) (lf 132507057873069) (lf 12885606464) (lf 96218878664843)) (node (lf 101167352037526) (lf 3326223) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 13624500363) (lf 109964519030918) (lf 128652524994576) (lf 13624500363)) (node (lf 1319055) (lf 63229100089443) (lf 11677491246) (lf 1319055)) (node (lf 15906218155) (lf 1666395641519816754) (lf 786499) (lf 15906218155)) (node (lf 103366643826858) (lf 3408207) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 10403111059) (lf 6510207053) (lf 126454038577176) (lf 10403111059)) (node (lf 12953329821) (lf 1612345298024710182) (lf 12214362166) (lf 12953329821)) (node (lf 35737416572945) (lf 139104933028053) (lf 15435874382) (lf 35737416572945)) (node (lf 139101174472877) (lf 3375457) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 1597575) (lf 106115490054304) (lf 3506547) (lf 1597575)) (node (lf 819738705199775878) (lf 1540279456911474758) (lf 133051376877596) (lf 819738705199775878)) (node (lf 1368103) (lf 1630362445917274154) (lf 12483035194) (lf 1368103)) (node (lf 1089973376418857106) (lf 139104597410012) (lf 15436914790) (lf 1089973376418857106))) (node (node (lf 13356032135) (lf 1679561) (lf 95667175669776) (lf 13356032135)) (node (lf 12550627475) (lf 1558296054712582170) (lf 1335392) (lf 12550627475)) (node (lf 102816082649227) (lf 8855504637150434525356) (lf 15369502784) (lf 102816082649227)) (node (lf 106115288719513) (lf 3178789) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 9731956875) (lf 15638143177) (lf 10939990040) (lf 9731956875)) (node (lf 1237135) (lf 8929260084949279064226) (lf 11677679662) (lf 1237135)) (node (lf 15906349229) (lf 134156727894194) (lf 15436636262) (lf 15906349229)) (node (lf 1548349) (lf 3359063) (lf 1548349) (lf 1548349))) (node (node (lf 14161240211) (lf 7584096335) (lf 138548666662936) (lf 14161240211)) (node (lf 106113677893785) (lf 127558852591782) (lf 12214550582) (lf 106113677893785)) (node (lf 106114751783057) (lf 1135043461982748884) (lf 786518) (lf 106114751783057)) (node (lf 1135011022429847708) (lf 3514795) (lf 1135011022429847708) (lf 1135011022429847708)))) (node (node (node (lf 1335443) (lf 581699) (lf 3408249) (lf 1335443)) (node (lf 6789122479188201341064) (lf 1777753) (lf 12214255651) (lf 6789122479188201341064)) (node (lf 127005875298439) (lf 129758144315562) (lf 128655343566906) (lf 127005875298439)) (node (lf 31339772796951) (lf 3162371) (lf 16644874360) (lf 31339772796951))) (node (node (lf 1138699) (lf 1876173) (lf 9664225296) (lf 1138699)) (node (lf 85837127663781805736280084) (lf 68725987057755) (lf 15704809578) (lf 85837127663781805736280084)) (node (lf 6862972516324592599178) (lf 16175169768) (lf 133053792796736) (lf 6862972516324592599178)) (node (lf 136352328261814) (lf 3277107) (lf 136352328261814) (lf 136352328261814))) (node (node (lf 11745222795) (lf 50033081294923) (lf 105563317338136) (lf 11745222795)) (node (lf 53328528777241) (lf 1876195) (lf 126455514972206) (lf 53328528777241)) (node (lf 97318524477583) (lf 2007157) (lf 16107724912) (lf 97318524477583)) (node (lf 68723839311901) (lf 3490135) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 116558702747794) (lf 1728595) (lf 100066027552796) (lf 116558702747794)) (node (lf 319523) (lf 66527500755017) (lf 126456051843126) (lf 319523)) (node (lf 132504104607917) (lf 1693419987324829752) (lf 786522) (lf 132504104607917)) (node (lf 532527) (lf 3408231) (lf 532527) (lf 532527)))) (node (node (node (lf 1543626759) (lf 1630403) (lf 3375485) (lf 1543626759)) (node (lf 7969822190145161576584) (lf 53332287348761) (lf 12885426211) (lf 7969822190145161576584)) (node (lf 7046897705) (lf 68727060930637) (lf 138550948364346) (lf 7046897705)) (node (lf 101717107859607) (lf 3449251) (lf 136355548954736) (lf 101717107859607))) (node (node (lf 10403045515) (lf 47834058006599) (lf 9664413712) (lf 10403045515)) (node (lf 10805797007) (lf 121510263619740) (lf 16912769148) (lf 10805797007)) (node (lf 7315234859) (lf 132506990739632) (lf 1597518) (lf 7315234859)) (node (lf 103916399648939) (lf 3547567) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 1204243) (lf 893005) (lf 10201251864) (lf 1204243)) (node (lf 53330676293657) (lf 1892455) (lf 136351119769646) (lf 53330676293657)) (node (lf 96768768688270) (lf 68727329415221) (lf 704590) (lf 96768768688270)) (node (lf 103916399599773) (lf 3473755) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 47832447000599) (lf 116562394103954) (lf 13087506460) (lf 47832447000599)) (node (lf 1368227) (lf 136905372803303) (lf 136351656640566) (lf 1368227)) (node (lf 1466419) (lf 136905573990584) (lf 16912449626) (lf 1466419)) (node (lf 1581121) (lf 3457387) (lf 1581121) (lf 1581121))))) (node (node (node (node (lf 1138823) (lf 106115288670369) (lf 3359091) (lf 1138823)) (node (lf 100615582834823) (lf 16443482325) (lf 15369207836) (lf 100615582834823)) (node (lf 1417379) (lf 1117024664621449416) (lf 12482887738) (lf 1417379)) (node (lf 133603213598867) (lf 1711436585663037500) (lf 16241279072) (lf 133603213598867))) (node (node (lf 13355835527) (lf 1646787) (lf 83572547584016) (lf 13355835527)) (node (lf 10537361555) (lf 119311240331416) (lf 1335374) (lf 10537361555)) (node (lf 129204361732267) (lf 139104127639725) (lf 12885639232) (lf 129204361732267)) (node (lf 100617260679318) (lf 3244315) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 1171471) (lf 14564270279) (lf 131951059927056) (lf 1171471)) (node (lf 10403111055) (lf 106994141352965631956762658) (lf 13087653934) (lf 10403111055)) (node (lf 12685025453) (lf 1666395641519685682) (lf 1597536) (lf 12685025453)) (node (lf 103366643826842) (lf 3440975) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 12013723795) (lf 7583948877) (lf 128653061865496) (lf 12013723795)) (node (lf 10805780625) (lf 128108608643239) (lf 13087719478) (lf 10805780625)) (node (lf 106114751783085) (lf 1135043461982863588) (lf 16107044942) (lf 106114751783085)) (node (lf 139101174472861) (lf 3408225) (lf 139101174472861) (lf 139101174472861)))) (node (node (node (lf 1204363) (lf 106115489988768) (lf 3539315) (lf 1204363)) (node (lf 1253401) (lf 1540279456911474710) (lf 138548935098396) (lf 1253401)) (node (lf 100617059360903) (lf 1630361895557480490) (lf 12483076154) (lf 100617059360903)) (node (lf 3825639475) (lf 139104597409980) (lf 15705350250) (lf 3825639475))) (node (node (lf 7305658333200028598407) (lf 1745097) (lf 100065222246416) (lf 7305658333200028598407)) (node (lf 12550627467) (lf 1558295504352788506) (lf 1335397) (lf 12550627467)) (node (lf 129205167055019) (lf 9298226494919463764140) (lf 126456722931776) (lf 129205167055019)) (node (lf 136902151184567) (lf 3309861) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 96216999387275) (lf 14564270217) (lf 95667712540696) (lf 96216999387275)) (node (lf 87971266216078) (lf 8929278099347788546210) (lf 11677728814) (lf 87971266216078)) (node (lf 1433647) (lf 134156727763122) (lf 15704342595) (lf 1433647)) (node (lf 35738222026781) (lf 3408215) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 14161436819) (lf 6510206993) (lf 10469269532) (lf 14161436819)) (node (lf 106113677893777) (lf 127008761233574) (lf 12214599734) (lf 106113677893777)) (node (lf 132504104607919) (lf 2039929) (lf 1876054) (lf 132504104607919)) (node (lf 1135012671898615964) (lf 3539297) (lf 1135012671898615964) (lf 1135012671898615964)))) (node (node (node (lf 1597587) (lf 614467) (lf 3424633) (lf 1597587)) (node (lf 7969714099905612644488) (lf 53332287348821) (lf 12215148598) (lf 7969714099905612644488)) (node (lf 1035923583015338118) (lf 129207784521898) (lf 131953878499386) (lf 1035923583015338118)) (node (lf 3691307031) (lf 3227907) (lf 16913309820) (lf 3691307031))) (node (node (lf 2885804043) (lf 1876181) (lf 13087408144) (lf 2885804043)) (node (lf 6936696433977169445004) (lf 53332555816989) (lf 16107462768) (lf 6936696433977169445004)) (node (lf 8633859947400709554314) (lf 132506990739632) (lf 136352327729216) (lf 8633859947400709554314)) (node (lf 136351858475160) (lf 3309875) (lf 136351858475160) (lf 136351858475160))) (node (node (lf 11745222791) (lf 58829979639883) (lf 10201096216) (lf 11745222791)) (node (lf 53328528777233) (lf 1908965) (lf 128654538260526) (lf 53328528777233)) (node (lf 96218744414351) (lf 68727597867123) (lf 16241942642) (lf 96218744414351)) (node (lf 106115557187757) (lf 3359067) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 1237015) (lf 50033618231379) (lf 102265050841116) (lf 1237015)) (node (lf 352291) (lf 66527500754985) (lf 128655075131446) (lf 352291)) (node (lf 132503030833297) (lf 136905641238713) (lf 1876058) (lf 132503030833297)) (node (lf 483383) (lf 3457383) (lf 483383) (lf 483383)))) (node (node (node (lf 9597689991) (lf 1663171) (lf 3391869) (lf 9597689991)) (node (lf 7969822190145161560200) (lf 66526426882073) (lf 12886237248) (lf 7969822190145161560200)) (node (lf 1400875) (lf 68727060930605) (lf 12885450816) (lf 1400875)) (node (lf 100617327796375) (lf 3482023) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 11476787339) (lf 56630687948871) (lf 9664462864) (lf 11476787339)) (node (lf 1319067) (lf 6510321753) (lf 100067235512366) (lf 1319067)) (node (lf 11879686315) (lf 1990771) (lf 704579) (lf 11879686315)) (node (lf 103916399648923) (lf 3178821) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 3422740499) (lf 15906480331) (lf 10201284632) (lf 3422740499)) (node (lf 53330676293649) (lf 1612345848116297798) (lf 138550143057966) (lf 53330676293649)) (node (lf 96768768655502) (lf 68727597867093) (lf 737358) (lf 96768768655502)) (node (lf 139100906021037) (lf 3490139) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 10268893331) (lf 14564368595) (lf 10469621788) (lf 10268893331)) (node (lf 1400995) (lf 132506789404873) (lf 138550679928886) (lf 1400995)) (node (lf 92484965266054652776169490) (lf 1121530463204868280) (lf 1876064) (lf 92484965266054652776169490)) (node (lf 11806208974138999439392) (lf 3506539) (lf 11806208974138999439392) (lf 11806208974138999439392))))) (node (node (node (node (lf 1204359) (lf 869298094524989600) (lf 3391859) (lf 1204359)) (node (lf 12282159251) (lf 14832803989) (lf 126454307012636) (lf 12282159251)) (node (lf 1876141) (lf 1925227) (lf 12482953274) (lf 1876141)) (node (lf 837769598262853778) (lf 1711436585662906428) (lf 16643981408) (lf 837769598262853778))) (node (node (lf 11208417415) (lf 1679555) (lf 85771570872336) (lf 11208417415)) (node (lf 10537361547) (lf 1558296054712647754) (lf 1335382) (lf 10537361547)) (node (lf 102815948431499) (lf 139104396091565) (lf 12885688384) (lf 102815948431499)) (node (lf 1515577) (lf 3326235) (lf 1515577) (lf 1515577))) (node (node (lf 43431850270727) (lf 15638012103) (lf 133050571571216) (lf 43431850270727)) (node (lf 1269911) (lf 133606435250403) (lf 11677581358) (lf 1269911)) (node (lf 15906250925) (lf 1666395090623021106) (lf 1597541) (lf 15906250925)) (node (lf 103366643761306) (lf 3457359) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 14161207443) (lf 6510207049) (lf 131951596797976) (lf 14161207443)) (node (lf 12953329817) (lf 127558852821190) (lf 12214452278) (lf 12953329817)) (node (lf 97318524526737) (lf 1117027414004498644) (lf 16241279054) (lf 97318524526737)) (node (lf 1135012671898730668) (lf 3440993) (lf 1135012671898730668) (lf 1135012671898730668)))) (node (node (node (lf 1335435) (lf 106115221553312) (lf 3252619) (lf 1335435)) (node (lf 48929945346069) (lf 1540279456911376406) (lf 11677319203) (lf 48929945346069)) (node (lf 127005875364007) (lf 129758144512202) (lf 15369453626) (lf 127005875364007)) (node (lf 7852171315) (lf 139104597278908) (lf 16108003440) (lf 7852171315))) (node (node (lf 109960827576454) (lf 1876169) (lf 102264245534736) (lf 109960827576454)) (node (lf 837755303000948874) (lf 1810525) (lf 1876131) (lf 837755303000948874)) (node (lf 129204361715851) (lf 9298240007367613317292) (lf 128655746220096) (lf 129204361715851)) (node (lf 136901614297241) (lf 3162411) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 9731956871) (lf 15638012041) (lf 100065759117336) (lf 9731956871)) (node (lf 1318945) (lf 827491) (lf 11677769774) (lf 1318945)) (node (lf 97318524510375) (lf 1099011914909499570) (lf 15705071722) (lf 97318524510375)) (node (lf 68723839311931) (lf 3424599) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 15944596496403) (lf 7583948817) (lf 10940022812) (lf 15944596496403)) (node (lf 864779649611399312) (lf 1908841) (lf 12214640694) (lf 864779649611399312)) (node (lf 132503030849681) (lf 1693419988130267192) (lf 15704342614) (lf 132503030849681)) (node (lf 532539) (lf 3162467) (lf 532539) (lf 532539)))) (node (node (node (lf 873787397950750854) (lf 680003) (lf 3449251) (lf 873787397950750854)) (node (lf 7969822190145161576596) (lf 53332287348809) (lf 12482723875) (lf 7969822190145161576596)) (node (lf 1035927981061849222) (lf 1941613) (lf 133053390143546) (lf 1035927981061849222)) (node (lf 101717107957927) (lf 3260675) (lf 128658296356966) (lf 101717107957927))) (node (node (lf 2885902347) (lf 1026937276964864194) (lf 9664315408) (lf 2885902347)) (node (lf 8117414157133615939724) (lf 68725718605853) (lf 16241680498) (lf 8117414157133615939724)) (node (lf 8633913990596238000266) (lf 16175169712) (lf 138551351017536) (lf 8633913990596238000266)) (node (lf 136352328261784) (lf 3350935) (lf 136352328261784) (lf 136352328261784))) (node (node (lf 792713258540826760) (lf 50033081278475) (lf 13087473688) (lf 792713258540826760)) (node (lf 53330676293661) (lf 1941733) (lf 131953073193006) (lf 53330676293661)) (node (lf 792729753094504590) (lf 66528306159701) (lf 16644595832) (lf 792729753094504590)) (node (lf 106115557187741) (lf 3391835) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 47830433718291) (lf 63228026216531) (lf 105563585773596) (lf 47830433718291)) (node (lf 417827) (lf 66528037642313) (lf 131953610063926) (lf 417827)) (node (lf 1080961229026328720) (lf 136905574121688) (lf 15435874394) (lf 1080961229026328720)) (node (lf 483375) (lf 3506535) (lf 483375) (lf 483375)))) (node (node (node (lf 11208302727) (lf 1728707) (lf 3416479) (lf 11208302727)) (node (lf 1269787) (lf 66526963769369) (lf 1597475) (lf 1269787)) (node (lf 90067113590792198824411146) (lf 139104396091627) (lf 13087801408) (lf 90067113590792198824411146)) (node (lf 101167352135846) (lf 3547567) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 11476885643) (lf 47834057990151) (lf 15369109520) (lf 11476885643)) (node (lf 10805764239) (lf 1585320401323098144) (lf 102266258800686) (lf 10805764239)) (node (lf 12684992683) (lf 64329148555347) (lf 1597526) (lf 12684992683)) (node (lf 103916399583387) (lf 3293509) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 10134659219) (lf 15906611405) (lf 10201333784) (lf 10134659219)) (node (lf 10805813401) (lf 1612345848116297766) (lf 102266795671606) (lf 10805813401)) (node (lf 96218677297294) (lf 68727597867061) (lf 786510) (lf 96218677297294)) (node (lf 139100906021021) (lf 3539291) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 100615582834835) (lf 16443416787) (lf 10469687324) (lf 100615582834835)) (node (lf 1466531) (lf 136905372803273) (lf 105565599039546) (lf 1466531)) (node (lf 102816619585683) (lf 136904768684216) (lf 15435874400) (lf 102816619585683)) (node (lf 106115557171377) (lf 3539307) (lf 106115557171377) (lf 106115557171377))))) (node (node (node (node (lf 1335431) (lf 106115490054320) (lf 3424627) (lf 1335431)) (node (lf 12282159239) (lf 16443416725) (lf 128653330300956) (lf 12282159239)) (node (lf 15302230178) (lf 1630362445917470794) (lf 12482986042) (lf 15302230178)) (node (lf 1089971177395601554) (lf 1711436585126035516) (lf 16912449632) (lf 1089971177395601554))) (node (node (lf 13355901063) (lf 1745091) (lf 10939924496) (lf 13355901063)) (node (lf 12550643867) (lf 1558296054712647706) (lf 1335386) (lf 12550643867)) (node (lf 129205167038635) (lf 132507057627309) (lf 12885729344) (lf 129205167038635)) (node (lf 66524816023577) (lf 3522845) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 9961448974183116652550) (lf 13490512009) (lf 85772107743256) (lf 9961448974183116652550)) (node (lf 1269903) (lf 8634112179769926238370) (lf 11677646894) (lf 1269903)) (node (lf 12684992653) (lf 134156727894226) (lf 1876163) (lf 12684992653)) (node (lf 102816283967642) (lf 3490127) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 12013756563) (lf 7583948873) (lf 136349643374616) (lf 12013756563)) (node (lf 12953329809) (lf 127558852821158) (lf 12214517814) (lf 12953329809)) (node (lf 132503030849709) (lf 1135041812513980628) (lf 16643981390) (lf 132503030849709)) (node (lf 1135012671898730652) (lf 3490145) (lf 1135012671898730652) (lf 1135012671898730652)))) (node (node (node (lf 1597579) (lf 1597507) (lf 3375481) (lf 1597579)) (node (lf 101715631349897) (lf 1540278906820018198) (lf 11678277678) (lf 101715631349897)) (node (lf 127005338427527) (lf 129758144512170) (lf 126456320278586) (lf 127005338427527)) (node (lf 1499191) (lf 139104060407996) (lf 16242221170) (lf 1499191))) (node (node (lf 109961364447366) (lf 1745101) (lf 105562780467216) (lf 109961364447366)) (node (lf 1286173) (lf 53332555817045) (lf 15436374118) (lf 1286173)) (node (lf 129205167022219) (lf 132507057856689) (lf 131954281152576) (lf 129205167022219)) (node (lf 136902151184537) (lf 3162419) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 11745239183) (lf 1663051) (lf 102264782405656) (lf 11745239183)) (node (lf 35736342732825) (lf 860261) (lf 15369355310) (lf 35736342732825)) (node (lf 97318524510351) (lf 133605831098546) (lf 16107044931) (lf 97318524510351)) (node (lf 68723570860061) (lf 3473751) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 116558434312338) (lf 7584096273) (lf 95667980976156) (lf 116558434312338)) (node (lf 1335331) (lf 66528037642343) (lf 15369420854) (lf 1335331)) (node (lf 106114751766673) (lf 1693419988130136120) (lf 16643981398) (lf 106114751766673)) (node (lf 532535) (lf 3359079) (lf 532535) (lf 532535)))) (node (node (node (lf 1105927) (lf 811075) (lf 3187075) (lf 1105927)) (node (lf 7969822186296669536392) (lf 66526963769431) (lf 12483584058) (lf 7969822186296669536392)) (node (lf 3825541159) (lf 68727060930667) (lf 136351925076026) (lf 3825541159)) (node (lf 101717107957911) (lf 3293443) (lf 133057014022256) (lf 101717107957911))) (node (node (lf 11476770955) (lf 1630279) (lf 9664380944) (lf 11476770955)) (node (lf 10805797015) (lf 68725987057693) (lf 16644333688) (lf 10805797015)) (node (lf 1417261) (lf 16175136944) (lf 639043) (lf 1417261)) (node (lf 1531963) (lf 3522881) (lf 1531963) (lf 1531963))) (node (node (lf 792721505079378060) (lf 112163810721930) (lf 10201186328) (lf 792721505079378060)) (node (lf 53328528744465) (lf 2007269) (lf 133052584837166) (lf 53328528744465)) (node (lf 96768768688294) (lf 68727329415253) (lf 16913031292) (lf 96768768688294)) (node (lf 139101174472891) (lf 3440987) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 47830433718279) (lf 50033618214931) (lf 10469531676) (lf 47830433718279)) (node (lf 811043) (lf 66528037642281) (lf 133053121708086) (lf 811043)) (node (lf 1080969475564863632) (lf 136905574121656) (lf 16107044954) (lf 1080969475564863632)) (node (lf 450607) (lf 3359083) (lf 450607) (lf 450607)))) (node (node (node (lf 10134610055) (lf 1859779) (lf 3441021) (lf 10134610055)) (node (lf 50029725442067) (lf 136903762026649) (lf 1335363) (lf 50029725442067)) (node (lf 102816082665643) (lf 132507057873101) (lf 12885540928) (lf 102816082665643)) (node (lf 101167352135830) (lf 3383707) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 13624369291) (lf 126457260597442) (lf 126453501706256) (lf 13624369291)) (node (lf 1319063) (lf 1859683) (lf 105564793733166) (lf 1319063)) (node (lf 11611234445) (lf 1666395641519816786) (lf 1597530) (lf 11611234445)) (node (lf 102816351084699) (lf 3342661) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 12013707411) (lf 1504245711217672206) (lf 15369175064) (lf 12013707411)) (node (lf 10805813393) (lf 1612345848116068390) (lf 105565330604086) (lf 10805813393)) (node (lf 1450033) (lf 139104933028083) (lf 1876046) (lf 1450033)) (node (lf 106115557073053) (lf 3318163) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 10268893319) (lf 16443449557) (lf 10469720092) (lf 10268893319)) (node (lf 1859747) (lf 1080992019110461640) (lf 12482797626) (lf 1859747)) (node (lf 133603213631667) (lf 2072701) (lf 15704342624) (lf 133603213631667)) (node (lf 106115557171361) (lf 3285391) (lf 106115557171361) (lf 106115557171361))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16142b3c2690acd 0x10841f7459b8b32 0xe761ce83b687df 0x12ea1dbc4150825) (w 0xf922cec1f103de 0x1686209859f882a 0xeaa2d1c3ef081d 0x88408083bd07be)) (q (w 0xe6e1cd83f28757 0x4ac0ae43bd85c2 0x1696137842e87e7 0x13722d3c1f5097d) (w 0x12f22d4c1ed03de 0x522d5c1f103da 0xeba2d6c0fd0306 0x7401743af882e))) (q (q (w 0x4f40a0838a805f 0x16c608682e68b5f 0x12fc26f852b05f2 0xf8a2d9c5330a5e) (w 0x522dac41b083a 0x522dbc53d094a 0x138c24985b980a2 0x16e426d45bb8976)) (q (w 0x10622dcc4b90aae 0xfa41f345bd873e 0xf1620083c48b7f 0xf4a1e3c3e9078d) (w 0x170e1f085c18842 0x129e29f84a70029 0x155e25c85570029 0x126e28e849b0029)))) (q (q (q (w 0x12a625485430029 0x140628084970029 0x824106814303d1 0x12b625680148b8b) (w 0xb5c1c445c7846a 0x10541e645c985aa 0x173621083c88b97 0x124c00a45cf881e)) (q (w 0x172c1e145d189c6 0x175609081588ba7 0x7842ebc1630415 0x176e08681a28bb3) (w 0x13ac273829709f1 0x177e2e683e08bbb 0x41a20dc41d0835 0x50c2f0c4ef0926))) (q (q (w 0x15ac25281068bc7 0x164c25c8106894b 0x17960e981d70973 0x13bc24981d3020d) (w 0x12f22f3c4dd0927 0x137408381f702c6 0x88224bc4970a1a 0x3f40e045e98776)) (q (w 0xb5c1c545eb81f6 0x17ac08385ed85aa 0x5722f7c4b90bd7 0x65400a85f18072) (w 0x47c0e281c100ce 0x81c09d81c08be7 0xb5c08345f583a6 0xd222fbc0f906f2))))) (q (q (q (q (w 0x17ee16885f985ae 0x17f60e1803d0381 0x129a2ffc0510989 0x12fa300c0ab0152) (w 0x7bc272460383ee 0x7bc27546058a3e 0xb1418746078a4a 0xf5620e83d48c13)) (q (w 0x1836153860b8796 0x572307c39b079d 0x72c2454611821a 0x74426d41cb839a) (w 0x87c17541cd88de 0x17c40e246138432 0x130c00a45f18252 0x128c00a448f891e))) (q (q (w 0x3e408944a38a72 0xb4c16b83768227 0x8b411982a08c2b 0x18660be819e8c2f) (w 0xa5c26c461b80fa 0xad42b8461d898e 0xc4230fc4810b0e 0xfda310c13d0292)) (q (w 0x105420343f78842 0x10562108402880f 0xdc2201c5bd0805 0xe6420f45bd881e) (w 0xcaa1ccc413070a 0x106c208432b85aa 0xe4620b83908823 0x1012209c35506dd)))) (q (q (q (w 0x1054207441f883a 0x189618a83308c47 0xb84202841d07e1 0x92c0164405868a) (w 0xd0a125c091012a 0x4ec09a441d86a6 0x18a61a983848c4f 0xb2607f82d10591)) (q (w 0x18ae01e803f0625 0x158a316c26f0869 0xc74187462f84de 0x157431685628c63) (w 0xfe2319c0e70c5b 0x50c0ac46358802 0xa0c1c74637827a 0x18ee1a8836e8c73))) (q (q (w 0x10ba31ec317070d 0xdba31fc52f04da 0x190e1a986418536 0x68a322c12d02b9) (w 0x112400a46478226 0x10641c3444988aa 0xe441dd439f873e 0x8221c8c2210002)) (q (w 0x5fc0d143bb8366 0x192e0bf81c68c93 0xb1a326c1d30389 0x90c12042c785a2) (w 0x19460bf834e8c9f 0x94612882550721 0xe46152839f07a5 0xe7e274827509cd)))))) (q (q (q (q (q (w 0x8221e9c2f9066d 0x10041ec40e981d2 0xfe618582a507f2 0xac4154440184a6) (w 0xa9c2e182bc8ca7 0xcfc1f484088cab 0x9bc214465787b6 0x196e0bf83488cb3)) (q (w 0x12432ec0e30195 0x198613584288cbf 0xf361e6859f0579 0xaf22cfc26909a9) (w 0x39c0654663853a 0x12433046658092 0x136c0ee846e8093 0x3a2333c2b10566))) (q (q (w 0xefc11040e983aa 0xb840c9828c8443 0xfa421083f50792 0xf420c9c3e707c2) (w 0x9a426243bf87d2 0xa2a1e4c4cb09aa 0x9021e8c3e50b96 0xf9e17282e70052)) (q (w 0xf6a210c1cd097d 0x7cc25e43db87d2 0x16ac0bf859c87d3 0x29c0ea81c28cd3) (w 0x19b617c83308cd7 0x19be0cf80250339 0xb22338c1ab06f1 0x17c03842c9843e)))) (q (q (q (w 0xb1e07f82c68ce7 0x9e20c4c0fd0311 0xb5c1b24279843a 0xd9e16b836686cb) (w 0x8fa165c0ff0595 0x864120423f8432 0x61e07e81868483 0x4d2098c0fb0261)) (q (w 0x3ec099413581f6 0x95e10d82568267 0xd8a08ac0f90229 0x3f40c2436385ae) (w 0xda616b8368830b 0xbfa194c2d50651 0xb4c181467585a6 0xcb616a832c8607))) (q (q (w 0x189a180c2d30601 0x864327462781f6 0x3d607a817a8c9f 0xb0a079c0f30239) (w 0x6a42f340f781ee 0x5ee0288644823b 0x125a161c5e50bdd 0x84c12844978352)) (q (w 0x40e08185f284a3 0x21cbc3970001 0xe5400043938726 0x4061d481008003) (w 0xfb21cac3b9074d 0x105c1d643a7882e 0xe4e20683928753 0xe5a000c3ff0001))))) (q (q (q (q (w 0xed41d0439787be 0xe961da83a48743 0x5207cc0f90029 0x3bc00a40ff81fe) (w 0x3ee07d801481df 0x5207ec0fd0029 0x12ac00a43ad893e 0xee62578014876b)) (q (w 0x521efc4b50029 0x11b400a43ed8966 0x103625b801487ff 0x5220bc4b10029) (w 0x1c0834015884e 0x360068106800f 0x41a008c011020d 0x85c07b41078942))) (q (q (w 0x151c25640f7859a 0x109e10f82c6859b 0x3fa165c2d10595 0x127407740ff843e) (w 0xeb610783ac81df 0x41a1dac5450769 0x15241dc41078a8e 0xf7e2a983de8773)) (q (w 0xffa1f6c55107d9 0x155420643ff88f2 0x105e2a68416881b 0x17aa00ac4330029) (w 0x1ac13c443383ae 0x11b61ea83c080d7 0x1276006800701f9 0xbc617882f30755)))) (q (q (q (w 0x71c0e1813d0265 0xbce2e9825e8267 0x9f61a4827d069d 0xcaa24fc60b0555) (w 0x12861988337028a 0x12ae043808501fd 0x340088007091d 0x133c1058171095b)) (q (w 0x12c6138834a895f 0x2b2259c26d0989 0x27415544b5800a 0x604042819e896f) (w 0xa922aac1ab0a8b 0x106c1f8446d88da 0x10241ed82a68ba7 0xc5c12983908bcb))) (q (q (w 0xa941ed83f48bcf 0xb6e129823b05b6 0x123a256c4cf0959 0x3e22f5c087010a) (w 0xe641b745ef8042 0x17ce11c82508733 0xa241838635079d 0x9d4129823b0582)) (q (w 0x19de1a984da8c8b 0xc6618d83190755 0x834104814302e9 0x5c40e9820a8637) (w 0x195e32b82a48757 0xa9233cc1430959 0xbb4312467b849e 0x37407284208c4b))))))) (q (q (q (q (q (q (w 0x6460c880f48843 0xaf233ec0eb0415 0xb9a33fc3850b6a 0xaf2122c2eb048a) (w 0x61c0e343d187a2 0x1a0e11d82888d03 0x712342c04d091d 0x1282343c1d3024e)) (q (w 0x67217dc22905f6 0x174038468982fe 0x12b202ec0990136 0x6ac103409b83b6) (w 0x16d62da83868d17 0x21c08881890345 0x8d617e82348d1b 0x90e172824307cd))) (q (q (w 0xe3a17ec1af0419 0x61a347c32303b6 0x1a460e081c500ce 0x68a349c26504a1) (w 0x5f4247469582fa 0xaf42e182a88d2f 0x1a6e04e80ca8d33 0xfea341c2750d05)) (q (w 0x5fc0e1469d8b7e 0x1a86192838a8d3f 0x1ae1a3806b0691 0xcd2351c1d3040d) (w 0xaf2352c32102e6 0x6ac10445a18b42 0x8a411782a08d4f 0x1aa6070820a8543)))) (q (q (q (w 0x3d2355c081033d 0xefc20443b18762 0x8be11783288d5b 0xa22357c2750515) (w 0x182c14746b184ea 0xa6c26c46b3854a 0x1ade0b884ac8d6b 0xe2a35cc3c707f5)) (q (w 0x16d415e46bb828a 0x9fc1b345b5856e 0x684042818884ff 0xadc33f46bd833a) (w 0xadc069867e8d7f 0xe661a983988cff 0x3e2360c299098d 0xb1a032c02500ca))) (q (q (w 0xb1e095815b021e 0x10aa361c26b09c9 0x4a40e246c584de 0x1b26136842a8d8f) (w 0x10aa365c26909d5 0x139402786cd84d6 0x1b0c21546cf8976 0x1b4609581c68d87)) (q (w 0xbd617a82f70631 0xbde27586c509e9 0x13d218cc12f038d 0x9ac134842b02da) (w 0x342e846c589ca 0x55a369c4ef0022 0xacc32a46d582d6 0x1b6609581c48daf))))) (q (q (q (q (w 0x9e236dc16702b1 0x9d4306427b84f6 0x189c0ae460d8d62 0x17342de462782b6) (w 0xaf42e182a48b7b 0x8ec17986828b87 0x9d424f868285e7 0xaac3058288893f)) (q (w 0x2ac05485d08dbb 0xc3c12d82568dbf 0x60c0e146e18626 0xdc42d182de8307) (w 0x1b8e073820c8b47 0x1b961db863b0691 0x1b9e0e280670381 0xa92374c1430669))) (q (q (w 0x1b2427a46eb8c16 0x1bb60b383348d93 0x1bbe21d826d0ab9 0x71a378c14303d5) (w 0x18c07e46f38336 0x6160c2834e8deb 0x1a0237bc26d0875 0x4340d046f98252)) (q (w 0x3ec07c815c8df7 0x1bfe0b580ec8dfb 0xdd2380c6150b21 0x8c17547038522) (w 0xcd428947058042 0x196632c84ca8e0f 0x1c2604380850b6d 0x6840ce80870de9)))) (q (q (q (w 0x104620883828e17 0x1b604f806d0161 0x96e187825b0625 0x1494386c2690a3d) (w 0x160413584428e1f 0x9bc13484348e23 0x167430184de8e27 0x1c56134852e8c07)) (q (w 0x14ba38bc7130ded 0x9a42af470f8e1e 0x3400383de8e33 0x12dc0e1471b8b1e) (w 0x12de328817f04e2 0x127238ec163000d 0x1c280471f82c6 0x1402390c50d001a))) (q (q (w 0x13a2391c5d103e6 0xfa2392c50703e6 0x7d425d43e983ee 0x4760d483e9023a) (w 0x55a1f4c26d0e0d 0x3400380fb01f2 0x1440ac4707820e 0x6f40ac47278252)) (q (w 0x14c03f820b0196 0xb34383472981ca 0x1632394c7290e4e 0x15ec199855f04d2) (w 0x1ca400882d305aa 0x1cae14b86548e53 0x5640ab80390bdd 0x17be072820a8073)))))) (q (q (q (q (q (w 0x12b2394c72903a6 0x124c0e9872d83ee 0x1ca4072820b0e5f 0x4742f747298352) (w 0x1b3c0ac411d8e52 0x178409e84eb0296 0x6a408e80e50416 0x1cc6135842c8bdf)) (q (w 0xfa421647338a06 0x5641f4c04f0a06 0x394105813d0292 0x1cde00887208e6b) (w 0x17bc0f9850d0e6a 0x12ea08ec729023a 0x7cc0fa85e102c6 0x53c37345ef8352))) (q (q (w 0x1ca603d80a90196 0x1ae16b823300d5 0x12740c3873585a2 0x1ca439cc1070386) (w 0x3ec07e81c08e77 0x9bc2bd473d8156 0x1c7439fc43d0b1a 0x5ac394873b0e7a)) (q (w 0x6a40b1810702d2 0x17bc24b81fd0406 0x12cc26a4729823a 0x12b40b78429095e) (w 0xeac0b782f6895f 0x1ca425781f70bc2 0x80c0fe85ef092e 0x71208ec1a9023a)))) (q (q (q (w 0x48401c42f78156 0x12be3738038892f 0x712259c0110e0d 0x50c08145ef895e) (w 0xe2c14183648207 0x1046208836c8e0f 0x1c394c0110935 0x1cee294811f0252)) (q (w 0x10bc39ec26d0a3d 0x1c00687288e83 0x59c01c47298a52 0xc5c17784108e87) (w 0x14ac208c3350a5e 0x9f41b4474586a6 0x14c24d43698692 0x7d40ab84be8e8f))) (q (q (w 0x1d26040864909fa 0x1d2429883530821 0x4f429981c90a56 0x104639481490286) (w 0x50c29981c90e89 0x14923a2c7290292 0x38c3a4c42f04d6 0xda43a285308e97)) (q (w 0xdfc0d28411032a 0x6c408e8305084e 0x14c31b4411823a 0x1d1408a81568e8b) (w 0x180c394813d0286 0x104608e8411035a 0x5940b3863f0c09 0x180c394873b02ae))))) (q (q (q (q (w 0x18fe26f81f309fa 0x1d16292826b0a3d 0xcd231fc11d0c7d 0x14bc0b381570282) (w 0x1054207836d05de 0x14c41a982c10682 0x14ac0d281790302 0x18fc0d685330e52)) (q (w 0x7d425f81a3023a 0x18fc040869509fa 0x1443a3474d823a 0x1d3e04081a28e8f) (w 0x56c090805301f5 0x56a3a8c16702ae 0x1d4e3a3815d0276 0x38c3a2c745085d))) (q (q (w 0x14923abc0cb0eab 0xdbc3acc521052e 0xb041a08415081e 0x13f4324853106a6) (w 0x2043a984bf03ea 0xd0c15a85e48eb7 0x29c298852308ea 0x14822f2c09d0c92)) (q (w 0x1794298852304ea 0x1796040811d0c92 0x1d343a781790eb5 0x18fc0d687290a66) (w 0x18fe08e852b034a 0xdac1bf819506d1 0x6c408e83530a62 0x18fc1828427023a)))) (q (q (q (w 0x4740d8474d86d6 0x173c341474f86d6 0x147c291836f0a62 0x6943ac83690a42) (w 0xdba2e7c36b023a 0xa5c29045a18b42 0x1d3c0ca85ce8eb7 0x474295837f0e9a)) (q (w 0x173e31f8305084e 0x71401c81650e89 0x7cc00284fd0e76 0x180c26f81150e52) (w 0x18fc2e78533035a 0x104608e851d0822 0x173e05480ab0935 0x13c31fc26b085d))) (q (q (w 0x173c0e286370e9b 0x43c0f984fd0e76 0x6b430184df0e52 0x4f40e1474f823a) (w 0x7d427e875d838e 0x6540868729097e 0xc1a3afc11d0362 0xcc41d3831501ee)) (q (w 0x994130852f0bd2 0xbb41ad835304d2 0x18d41db837106de 0x27432983d907ae) (w 0x1d3c29987590ebe 0x149428f852304a6 0x474293851b034a 0x13f207bc41105b2)))))))) (q (q (q (q (q (q (q (w 0x44425f85cf03ea 0x173c27e43a7821a 0x180c26f810f03e6 0x9ac30243a7874e) (w 0x169e2d384fc8ca7 0xbac0d181810595 0x7d426f84bf0e8e 0x1d523a7c51d03e6)) (q (w 0x9141204755823a 0xb2c17580230483 0x3dc182851d0c92 0x1d223afc11d0822) (w 0x13f43af8603009e 0x24a3b0c11d0a3e 0x1d1c0d1805f0c9e 0x1d3c26f84bf0046))) (q (q (w 0xc143b081f303ea 0x47420880f70eaa 0x91c027802c8127 0x6c0fa874f097e) (w 0x93412382e88c9f 0x1d7c301804f005a 0x24c00d864f09fa 0x3dc2088305023a)) (q (w 0x1ec3a386028037 0x6e08e801b0102 0x5740f9812909f9 0x1ec30184df0936) (w 0x1ca2049c08100fe 0x574123c15b0276 0xd4c29842e9823a 0x14cc0bc817f0bca)))) (q (q (q (w 0x7d40d681a309fa 0x32c17484bf0c06 0x3dc3aa801b0126 0x5e42f2401b823a) (w 0x14c41a987570346 0x12fc0fa84fd0c92 0x47430181ad0a66 0xd6c12c82f08127)) (q (w 0xb741c2838706ba 0xf642e0839b0832 0xc3c12782bf0552 0x1264293851b0c42) (w 0x5240e481370a66 0x148c23a82b50a56 0x70404e83a7014e 0x24c0848195038e))) (q (q (w 0x13f43948127035a 0x14b430184bf03ea 0x71a049c11d0036 0x3de0ca80210b9e) (w 0x148c15a87590731 0x76423a81c9034a 0x192429880c7038a 0x24c07b81ad0a66)) (q (w 0x1ca400d852d024e 0x12fc0fa84fd0c06 0xadc2924093823a 0x4de027874481ef) (w 0x148212cc11d0126 0x13f2174c52b0476 0x7cc0918637038a 0x4740d684df0e52))))) (q (q (q (q (w 0xe6631f851e85e3 0x96608e82590ead 0x574208c1230e51 0x3dc15445e5823a) (w 0x28c1ed84750a46 0xfc16e849b07ea 0xc4417782bf049e 0x59c0a2852f061e)) (q (w 0x6c296810b0e52 0xe9c2958109013a 0x24c0a6811d04b2 0x3de08e85330362) (w 0x147a208c11d0821 0xb84327c5210476 0xad415483d90736 0xafc127852308ea))) (q (q (w 0x13f41878311014e 0x137c39481f3028a 0x42404e80f7035a 0x56412c83a70a56) (w 0x6c29685e50822 0x9640638093023a 0x3de17881b08127 0x1d1c0f984fd0b9e)) (q (w 0x1fc03d860309be 0x6c29680930102 0xe9c07b401b823a 0x474040807f022a) (w 0x47407b40938bca 0xe2c1af818681ef 0x1ca40ed81450382 0x13f407b80a90362)))) (q (q (q (w 0x6c29a84df03e6 0x3de2088159023a 0xd4424d80690695 0x103c3ab836d007e) (w 0xafc16482dd07de 0x14bc187831105de 0x14cc2958167028a 0x42c0ca810d0e52)) (q (w 0x56404980f7035a 0x6942f281090822 0x1bb4297403f823a 0x14d439483230e7a) (w 0xfc027842f0036 0x1c1c347403f823a 0x5fc049c1db0646 0x49c0ed80f78382))) (q (q (w 0x7d40d684fd0e52 0x14d401f84bf0c06 0x12da01fc11d0036 0x94c20784270b82) (w 0x147c291836f074e 0x19240bf87590386 0xe2c1a8828306ca 0xfc29681a5071e)) (q (w 0x76c0d685330102 0x474394801b0a6a 0x14ac11b82ea830f 0x9d432282530dba) (w 0xb2c3ac85210a3e 0x5fc0ca85230a62 0x5040e281c1013a 0x14740ed8187062a)))))) (q (q (q (q (q (w 0xfc296801b0a6a 0x47439481ad0a66 0x9660278740830f 0xbcc29582410e9d) (w 0x1d64290852304a6 0x14740c085310596 0x140d685330a5a 0x2c313851f0086)) (q (w 0xfc04087290ea6 0x61c27e81f5097e 0xa0e04081a3023a 0xf0a178c3b70c75) (w 0xbcc12f85310dca 0xdb61a7853085e7 0x27436e849f04e2 0x94c17980430196))) (q (q (w 0x148428f85230e96 0x14ac21387590c9e 0x12fc1418195021a 0x6940c384fd03ea) (w 0x14cc040803f0a5a 0x1caa01fc11d035a 0xef41ec418784ea 0xbce39d815c8507)) (q (w 0x1ca439d81db0d21 0xef631f8604874f 0xf0e2928603009e 0x180c00d83a70a69) (w 0xfc26f81f309fa 0x1aec0ac43a7823a 0x6c439d81db06be 0x180c1d383c30e52)))) (q (q (q (w 0xfc26f81f309fa 0x6e08e801b0a6a 0x189a01fc63906c9 0x1cc20d8c15d0246) (w 0x142428181b1009e 0x5f428685ab0022 0x68c005801b03da 0x16ac3ae84ac874f)) (q (w 0xe9c0ca801b03e2 0x7ac15c83888787 0xb5c118823305aa 0x47c065801101ba) (w 0xe260e381c302a6 0xc3a208c3250dd9 0x1cc428443238646 0x140c06580e3096f))) (q (q (w 0x14222f2c01b03da 0x13c21681ed04d6 0xf0c1c485030bca 0x7b408e83a7032a) (w 0x9bc28943898036 0x10b40ac850902ce 0xe9e02881210cbe 0x140408580530361)) (q (w 0x7121d3c721074e 0x5721e1c11f0c6e 0x8fa2f2c1c7032a 0xb4411682d305ce) (w 0x1bf408580070056 0xf0c08385e50252 0x12a2015c0cb011e 0x13c251801504d6))))) (q (q (q (q (w 0xac047c05300a2 0xe2400d81ed074e 0x198432f86848057 0x6c0f884c50996) (w 0x131211fc02b0712 0xe9e26583898cc2 0xac11f80cb01c6 0xf0a015c01b03e2)) (q (w 0x16740f885e10d9e 0x6c0f681ef09ba 0x7bc01584eb0056 0xf0c006402b8036) (w 0x13bc2dd85d1047f 0x1fc03d859d09ba 0x7c40f6802b0102 0x1b22015c01b03de))) (q (q (w 0xe42f0874302ca 0x139405484e30b3a 0x7bc01581ed09ba 0x47c2f046398036) (w 0x13742ce86390d0b 0x167600d81ef03da 0x18ba01fc03f06c5 0xacc245436384d6)) (q (w 0x42c0ae448b8562 0x2ac399462f8b3a 0x1a3e05487328c73 0x1a3c00a826b0945) (w 0x2a425446398c72 0x18e4347c5090156 0x7b4317815902ca 0x144a317c02b0036)))) (q (q (q (w 0x31c01544118822 0x9b41f6462f8c5e 0x1aee30e865484db 0xf940bf82f10695) (w 0x187413a82bd09ae 0x13640d28271098e 0x35426482b3035a 0x29c237859d0996)) (q (w 0x6c0f8802b0b56 0x132c15980d50d76 0x1324053846f05e3 0x6c0f8862f0b56) (w 0x16740d6802b013a 0x2a428680108c5f 0xacc06a81868d77 0x120c2bd85730b1e))) (q (q (w 0x42c00386490b22 0x1b960f884ad0102 0x3f4383c0f90345 0x2ac05384a50dca) (w 0x18bc08386bb0e42 0xac04e801b03da 0x18be2ce8081035a 0x3ec39080a70dc9)) (q (w 0x7b408386bb094a 0xbc235dc03d013a 0x29c23784c9013a 0x18bc35d811f03e2) (w 0x6c015859d035a 0x42c029815a85e3 0x1aec09d82f10b56 0x6c015859d035a))))))) (q (q (q (q (q (q (w 0x18ec1a642f18c5e 0x109c1f28515076e 0x35408682bd030e 0x1a3c0d882970566) (w 0x141428b809d034a 0x6b435d85ab0246 0x11cc03480670b3a 0xbc428085070146)) (q (w 0x7b4015862f007a 0x7b42d583e90036 0x6b435d81410276 0x18bc00d802b0b3a) (w 0x2a408f848e830f 0x7c435d82f1030e 0xf42ce81ad0036 0x112a0c3c02b0c5e))) (q (q (w 0x15da178c46f01a2 0x169a1f4c55b04d2 0x7cc26f45778b56 0x1c8a2d3c5a909fa) (w 0x1782317c05300a2 0x11ca31dc72103e6 0x143235dc5090566 0x1b9600885e103e6)) (q (w 0x5640ab80530229 0x1cae0de820a8e47 0x14c02780510029 0x1d0e13484428e7b) (w 0x94c15e869d0615 0x9ac2af469d8566 0x14b40f784f28e97 0x1d1c0f785ba8e9f)))) (q (q (q (w 0x9b23a9c14b00a6 0x9ac303426d82d6 0x1ca40f884ac8eab 0x6ac39685e08eaf) (w 0xce61b983388e5b 0x13aa1b9c46d04bd 0x115a236c4cb03ee 0xadc2bc475f84d2)) (q (w 0x156a23fc48b08fe 0x64c15e448b84d6 0x139c0fb84c68327 0x15e61af838a8ab7) (w 0x13c21e6c3cd0d5d 0x4ec0e247618582 0x1cb424987638416 0x124e0c381b30c06))) (q (q (w 0xf842e086930551 0x1b5c15e827704e6 0x11c406882b30d27 0x27436f80a7002e) (w 0x13a427282990926 0x113424884ed08da 0x12b2249c55b030e 0x180c0fb83c90756)) (q (w 0x1cbc30144938926 0x124e24986030412 0x1cb621481f70855 0x5ac0b1858d000d) (w 0x147c0b6863e8e5f 0x1cbe249872f0a5e 0x8cc30b801d00b9 0x8240de871d02ba))))) (q (q (q (q (w 0x14c03f811d0196 0x1cbc386875f00bb 0x127c1b646178926 0x6c04c825304f6) (w 0x1144290852d0a56 0x6f410585230a3e 0x43c065809d037e 0x4ac163801d004a)) (q (w 0x24002815902b6 0x124c30b81bd80a6 0xb1e30a871c84f7 0xb1c0c3845f000d) (w 0xa7c03842c782c6 0x57400e80990122 0x114403f801b0e76 0x140de827b058e))) (q (q (w 0x1c60f7849300a6 0x47410682c700b9 0x47402e820c837b 0x119c14b845880bb) (w 0x47c003405d80ba 0xb1c17e815908be 0xbca02ec05300ba 0x1fc00d8099003a)) (q (w 0x1c4148805d08a2 0x6e24981ef00a6 0x6c29281bd08b9 0xca200dc1ef0926) (w 0x9ac22b405d84ba 0x252038c42308ba 0x178c106411d8542 0x18dc2f041bd8412)))) (q (q (q (w 0x13aa12ec49300a6 0x12ba13dc4930d8a 0x32c12e827b0d0a 0x14c00d844d00fe) (w 0x13aa00dc0090926 0x6f4027842b0ca6 0xae24986df0056 0x1ec0ac81290ba1)) (q (w 0xac36f84930196 0x1b9c0a186d28057 0x124c0a5814f0b76 0x4a424e81c6837b) (w 0x32c03d83c30ba2 0x1b7c226802b037a 0x6c24984e309de 0xf0c39a849c8057))) (q (q (w 0x2ac09486f9038e 0x41a0dec493001e 0x97610486fd03a6 0x9ee24981bd0936) (w 0xa7e054807b0195 0x1cf213dc59d04f6 0x9b602884a304da 0x124c2ce8753041a)) (q (w 0x71c02f824a8543 0x8343a2424b829e 0xa84054807b0496 0x124c2ce827b009e) (w 0xa860b1801084f7 0x9ec249804f00e1 0x1c600d802b03de 0xb1e05483c30021)))))) (q (q (q (q (q (w 0x7bc13d81bd0891 0xb1c038801b0056 0x7bc13d845f00e2 0x6e249801b0056) (w 0x70c1e180630e71 0x82a015c4930196 0x14c02884490542 0x114405381d50056)) (q (w 0x124c226845f03de 0x7bc36640718036 0x181c13dc605077a 0x1ec125820d0543) (w 0x6c05380710b3a 0x92e249804f00a6 0x1d4c13681d50409 0x6c24980530496))) (q (q (w 0x1472102c0710b3a 0x174437e825d03de 0xa7c06581bd00fe 0x1c42ce8205014e) (w 0x1baa00dc4930036 0x7bc2f0407184ea 0xf0c102c729037b 0x92e05384930ea6)) (q (w 0x53e105814f0389 0x29c12581d50056 0x4ac370402b8926 0x23e04784928497) (w 0x1c742bd874b0879 0x224012815b02d2 0x22c249808f0196 0x7bc278408f8036)))) (q (q (q (w 0xafc1b6426d8a56 0xf4434e827104ea 0x1484291851f0532 0xafc1a784f6853f) (w 0xf4434e8271073e 0x139c27484e50532 0xa7e303829f03de 0xbce23881ef08e9)) (q (w 0x1ca40f784ef000d 0x1d4c06580890786 0x6c0458493011e 0x424170826c8113) (w 0xc4c0ae82bf058a 0x9443a782390256 0xfbc154824f04a6 0x9cc1f084f70b82))) (q (q (w 0x195415e839f04ee 0x181c27282990566 0x137c06784ed0922 0x1b7c27384e9002e) (w 0x23e249809d0036 0xa6415982530d31 0x6c303851f01a2 0x7bc2918521013a)) (q (w 0xacc0c942fd811e 0x181c15f80d10532 0x43c13686e10c9e 0xbf43a7812b07e6) (w 0x7bc29085230936 0x124c3a982f3011e 0x224055802b0036 0x23e1a884b08057))))) (q (q (q (q (w 0x15740c9c6f70b01 0x1564135843684db 0xca6135858085fb 0xd8e1b187430869) (w 0x5ac0b4826d84da 0xe21b6c4930056 0xac044836d0e56 0x12ca1dec4930012)) (q (w 0xb3410583ef83a6 0xac1de836d0156 0xf9a015c4930112 0xb44044c22d05a6) (w 0x4c0028011022a 0x13a40f7852286db 0x34414f82b3077b 0x56a14fc6070e9e))) (q (q (w 0x2a424983c306da 0x1cfc163436d8056 0xac1b6816902d6 0xa7c17942c78926) (w 0x46c039801b058e 0x32c03181c70256 0x6e249802b0152 0xa7e29a81ef09f5)) (q (w 0xb1e21581ef085d 0xf0c00d866b0409 0x2a424980cb00c6 0x1d54163401b8056) (w 0x6c02782a080c7 0x2a40a742a18926 0xdb623f861e829f 0x10ae135855f0021)))) (q (q (q (w 0x10ae215843d0021 0x13c215857b0021 0xa84015814f03a6 0xe3200dc4930036) (w 0xbfa015c38b00ba 0x1761bb83790492 0x53e0c5805b0321 0xaa20c5c2f90665)) (q (w 0xebc080419184a6 0xa860a486e88203 0x1aca154c1ab0339 0x187426542ff84ea) (w 0xebe0c38094871b 0x7cc275829909cd 0x832215c1f3089a 0xa6c206415182a2))) (q (q (w 0x3e438544578892 0x1c74083800d0022 0x1854104820d0286 0xa5c38044718356) (w 0xa6c22e447f8af6 0xa642c24491852e 0x1162233c49108ce 0x119c2b78569053a)) (q (w 0x119e215847108b3 0x114429082990a49 0x119e0f6846708e3 0x1162238c1ed08e1) (w 0x100c1c144938356 0x12be2e982dc893f 0x12c62bf829908c5 0x81a232c26908c9))))))))) (q (q (q (q (q (q (q (q (w 0x81a26fc16303c2 0x6842fb81630c6e 0x124c22c80c1017e 0x11c4233842b0522) (w 0x119e01d81568857 0x10ac22586c10995 0x19e4106442b83ea 0x61c2bb80e50412)) (q (w 0xdf43ac853288e3 0x684085802d049a 0x14ca271c0810522 0x19cc14383790eb6) (w 0x38c06e84e3012e 0x25e040819f0522 0x126c32f8165092d 0x26402f84e30e52))) (q (q (w 0x67c0858097075e 0x147429280810342 0x25e0c382910b4e 0x41c252847f0e3d) (w 0x2041d7819f00be 0x39410681630522 0x8340b185e1030e 0x11c404b818701ca)) (q (w 0x7cc0fa81ed036e 0x119c0ad40978856 0x1abc3568344850f 0x4420b43af84ea) (w 0x10ae2c58007001a 0x1b1a233c0850c31 0x5340e244718156 0x18e2271c207092f)))) (q (q (q (w 0x22425944ed836e 0x12ca2acc1150113 0x8040e9855905a2 0x2a423380cb09c6) (w 0x8041f740138026 0x39c27684e30ab3 0x97400982cd0952 0x80439340138026)) (q (w 0x80605584710196 0x4ac08a82cb0111 0x71408381950b5a 0x7fc05d83c30386) (w 0x22610080130406 0xd3c159860d0aa5 0xffc251823b043a 0xee407c80ff0b6e))) (q (q (w 0x29c30080a90d1e 0x4340ca8493013a 0x61c044801b0196 0x4e0db82010026) (w 0x61c04a8673033d 0x1834148829908aa 0x89c15986510aa6 0xffc251823b043a)) (q (w 0x3e425480ff0b6e 0x2ac30080a90772 0x32c086809d014e 0x119c10240898036) (w 0xf0c009810701f2 0xb8204ac0890176 0x8ec34182c10c1e 0xc3c2c4871b0b16))))) (q (q (q (q (w 0x157c23f810d02fe 0x81416882d50ae6 0x4a40e3849d094a 0xf0c04a800f0016) (w 0x22400981090176 0xb0414182aa8113 0x92c2a6409584a6 0xee413a823b012a)) (q (w 0x1b7c328810d0aa6 0x16dc0f7821d0a72 0x2a42e780f901fe 0x42404e80ab0c02) (w 0xb4c151837483ff 0x80611682d70466 0x6d42f2814d0966 0x2241e18187040a))) (q (q (w 0x1482009c01303fe 0xb2a044c4e703de 0x8740324203843e 0x976008849c80cb) (w 0x1a32141c6e50c75 0x185402e4291800a 0xb2e16782f480bb 0xc34187804104ad)) (q (w 0x976083825c859f 0x1cda17ac00b0df1 0x9d436b43758a1a 0x124e00184b488ff) (w 0x1b2224ec1b3040d 0x1b2a25ac16902d6 0x50414144e383e6 0x138c27a833502b2)))) (q (q (q (w 0x7d425d85a7096a 0x7cc27281f3036e 0x12d436784ea896b 0x12b20f9c1f303ea) (w 0xcd416981490966 0x7d410584b5866e 0x12ec07383a68977 0x9ac23d43a783ea)) (q (w 0x73c2da447b884a 0x138e0a08134839f 0xb4c0ac81410965 0xcdc19a83a70182) (w 0x25c0e743a78976 0x55c14384e2839f 0x138e114832a8977 0x934017c0e3005d))) (q (q (w 0x4d401b805500ae 0x9ac217804f02b2 0x12ec192851f0a4a 0x15dc0f68335066e) (w 0xba273c1b7074e 0xcac02a80570452 0x5640a08135006e 0x147c3a484bb009e)) (q (w 0x139c0db8577066a 0x1ca2017c3a703da 0xe9c01783350642 0x9ac21f402f83da) (w 0x8c416a82ce806f 0xcca09ac2d100ab 0xc02114c2d305aa 0x19fc254430189c6)))))) (q (q (q (q (q (w 0x1cf402980510b72 0x79c2aa83c90c6e 0x7d40db80af03d2 0x72401781f3012e) (w 0xffa0f3c35f06a2 0x7a431b805300a2 0x155410680e10792 0x96431b432b8356)) (q (w 0xcac297857703ca 0x7d40db835f03ce 0x79601781f303da 0x79e0f6802f0e1d) (w 0x68202ec10d00b9 0xf2402e815b017a 0x7940f381ab041a 0x1760f9802f03ea))) (q (q (w 0x42c24d81210e51 0x15143a3815b02b2 0x11d406f85a4817b 0x33418b81ed039e) (w 0x73e0f685350a4a 0x32c0f2c069069d 0x14b4213849b039e 0x14bc0ac81230242)) (q (w 0x42c086835f0e52 0x15dc05e8199032a 0xbc02e868b036e 0x14bc12c81f303da) (w 0x17434581b70aee 0x73e0f681f3005e 0xcae04281810345 0x10fe0ad83a78e8e)))) (q (q (q (w 0x6dc2bb81ed04b1 0x48c213834884b3 0x6540e7825902b2 0xbc29780bd0e52) (w 0x6dc2bb843f021a 0x7b40f9805d0d16 0x2f609e801080bb 0x2f40ac865909a9)) (q (w 0x39c05f819f0312 0xbc0f981f5036e 0xdac380868b00ba 0x79c0f981ab041a) (w 0x79c0d5820d0182 0xf401c405d83e6 0xb9c12283028073 0x62604280fa817b))) (q (q (w 0x6de22183290ac5 0xbc0e7c04f04d9 0x9a42be424582b6 0x16f414642598ac2) (w 0x15a194c23b05de 0x18da1a4c159027e 0xb34259826f0e7a 0xf4065443f87da)) (q (w 0x82c21f805102b2 0x12cc0288636887f 0x10fc105857b0952 0x15c0a3820a887f) (w 0x9ac2218057809e 0x16342b180110b02 0x157411d8568828f 0x10d402b80108887))))) (q (q (q (q (w 0x110c134826f0abe 0x10fc0a382ef0b46 0x6940858109012e 0x91410681990b36) (w 0xbc02e81e703e6 0x15c12c814680af 0xbc1068199087e 0x914086810b03ce)) (q (w 0x39c377405783e6 0x39c389805703ce 0xbc0db805703ce 0x15e02b81e701ce) (w 0x7d402b802f0791 0xc340208130805f 0x7d41e44041861e 0xbc0f684bf0d6e))) (q (q (w 0x42c07c405783ea 0xacc34c405d8e16 0x4c60f6851e812f 0x9a409881690869) (w 0x4c602b802f04de 0x5a429241478dde 0x15c01781ed028e 0x9d436e41318262)) (q (w 0xc3c12d832c828f 0x79e00886fc836f 0x58c083871d001a 0x34008840c83e7) (w 0xbaa0fac591000e 0x94c15542418482 0x966129830a848b 0x147c017816d0e91)))) (q (q (q (w 0x7b4098852f00ae 0xc361a8834c83db 0x5ac2b181690e21 0x4c4017805703da) (w 0x15e1928334805f 0x12d2098c12302ad 0xbc39941ed8296 0xd3614e86be865b)) (q (w 0x1a8221ac17f06d1 0x168221fc325007e 0x67a221c29d056e 0x12bc1c144b58d2e) (w 0x164a1c1c3170582 0x12be2c8858f06a6 0x10342ab83530e35 0x12bc003800d0022))) (q (q (w 0x3400880fe895f 0x3e225dc2d1000e 0x58c35144e38022 0x100e201834289cf) (w 0x13ae27b835309f1 0x972276c16d02b1 0x13e60e381c503b2 0x7022aac16f04b9)) (q (w 0x9c0d0456182fe 0x1a24012819e8ac7 0x9740cf456f82fe 0xe2a012c0250b37) (w 0x49c07b459d807e 0x98c11040f783a6 0x1674117836484c7 0x7c0d0402b8056))))))) (q (q (q (q (q (q (w 0x1ab41a140218042 0xd960bf8366845f 0x18a21b3c143050d 0xbbc1c145a38836) (w 0x5142ce42ef86a6 0x9d416d402b8056 0xc06180833685b7 0xe121c1c10d0339)) (q (w 0xdf2047c2a7011e 0xd0213fc37704fe 0x21c224449f893e 0x4422445a5810a) (w 0x117c003845f001a 0x16ee08f86e68b73 0x16f6008800701f5 0x4400680070945))) (q (q (w 0xcbc1bb45d18abe 0xbc25e432f8716 0xb6e16082da8ba7 0x1402197c32f040d) (w 0x1c07d81c1005e 0x9740838011001a 0x81c0b8832f05ae 0x178e36a84ac865f)) (q (w 0x75c2f2c02f06e9 0xcc2197c32f03c2 0x1372198c2d305aa 0x178a2fbc02f03ee) (w 0x3400380fb01f2 0xb541928011020e 0x18160eb81c08bc7 0xc942f081f70bc5)))) (q (q (q (w 0x17822f1c32f0356 0x185e19781ab03ee 0x12ca30cc1d70715 0x12b430ec16b0452) (w 0xe2a30bc6170c3f 0x7840b8832f0672 0x12a2197c5e30c2e 0xce60068011000e)) (q (w 0x34e06980d10845 0xce200ac00d0029 0x4438d43398af6 0x185e073820a8bc7) (w 0x1582191c1270645 0x5a41054639824e 0x7040ca81568c77 0xbc00d85028c9f))) (q (q (w 0xd2e0bf834a8ca7 0x1966393846700b9 0x82a276c04f09d9 0x20c0d0467982de) (w 0x40407a467f8222 0x40609184ba81eb 0x16d2342c1870d55 0x54c00945b581a2)) (q (w 0x1a3617c83768d17 0x9e2190c3210dd9 0x141213cc34f04fa 0xf54047427d805e) (w 0x18dc0f4408f8836 0xbf617e85688d1f 0xcda33ec1690cf9 0xbb4381424d849a))))) (q (q (q (q (w 0xcdc19382348d2f 0xb041a24235866a 0xf0c0de873a864f 0x7aa0dec603038a) (w 0x6f60de86030786 0xcde1e181070cb1 0x1a6629881f109ad 0x1a7629a81f109b5)) (q (w 0x107234cc6990c52 0x7c4291853104ea 0x1aae15e83e1082a 0x108435581f10a69) (w 0xaf41f1841b0d32 0x7c426c4421819a 0x14ca210c4210a66 0x108414b838d03e2))) (q (q (w 0x7ac24b438d86da 0x5fc1c683c3066e 0x6f40cf81a102f2 0x6f606080bb017e) (w 0x97219bc1d90bc1 0x108627c838d823e 0x1c1a0dec0dd0379 0x41c0088007001a)) (q (w 0x61c0de449784ba 0x71c09e81ea837b 0x5040e241eb8386 0x18a22f0c14909f3) (w 0x100e1a982750806 0x7ac0bc817f0b06 0x2ec1b685710c0e 0x149406e848103a2)))) (q (q (q (w 0x6f60de85870b0a 0x1a660f780e30d85 0x62e0a481430315 0xe24355c3c304b9) (w 0x7ac0f880c101c6 0x1a640d686150176 0xe620d6c1bd01ba 0x9420d6c1ad01c6)) (q (w 0xd4434641bd86ae 0x132c35581ea8713 0x7c406080dd0176 0x6b60d685250af6) (w 0x13d627882f909e9 0x1a36351813b0c99 0x1a662b2826b0889 0x122a0d6c0e50359))) (q (q (w 0x562245c2bd0562 0x1ab608f86a382ca 0x81213dc0df04f5 0x30407686030d5a) (w 0x112a076c27b035a 0x6f213dc45103e2 0x1ac415283430472 0x1d42e685c1082a)) (q (w 0x122c1e683e100ee 0x123426b82b104ea 0x132421484c5099a 0x7c41cc41bd8532) (w 0x6f613d869d037a 0x33405d80df0842 0x804076817f02f2 0xa6413d4399835a)))))) (q (q (q (q (q (w 0xd5c03b85f28843 0xf3435882a506af 0x135c13a806d070a 0x73426284cd091a) (w 0xe5426484bf08de 0xf842e085cd07d6 0xfae15e83e30836 0xd0c152809f06ad)) (q (w 0x9d423f83cd0d62 0x11d428f85230a62 0xfac0f885270932 0xf8420a85c10b9a) (w 0x9ec34e8357857a 0x1aaa210c42107d7 0x2ec1b684210402 0x6b406683990182))) (q (q (w 0xe66076817f02f2 0x6f606680df0379 0x3340de836d07d5 0xc00941bd88b2) (w 0x6d4083805d0342 0x30405d80bf0786 0x5fc0be8399037a 0x3b60d6817901da)) (q (w 0x6f6083800d0b79 0x13e21ccc58f0bc5 0x17b412e43eb83b6 0x4ec1b082348843) (w 0x8d60ed81c50d42 0x1c00680f90339 0x89411a83628917 0x1672112c3610572)))) (q (q (q (w 0x70c12e817f07d6 0xae42e442358bda 0x8d215cc2310466 0x7c4265436183b6) (w 0x8941c544cd8a4a 0xae40ed83eb071e 0x7c424d4225899a 0x8943ab43eb891e)) (q (w 0x135c34184d0844b 0x1d5a27cc4c9098a 0x38c112859d86c2 0x6b430180dd0176) (w 0x71a06ec0e305fa 0x14820d6c25d037a 0x15da112c4c703e2 0xbe41be40dd81ba))) (q (q (w 0x87c10c82e485fb 0xb962f083348433 0x5fc2b780ff04f1 0x244140867286fb) (w 0x9ac21240998132 0x1c00880148503 0x6b60ed81ac802b 0x19bc0d0801d0131)) (q (w 0x974245401d8106 0x2660ed86388107 0x1f60cf807d04f1 0x123a1b2c36506f1) (w 0x186c05380ab003a 0x8402483ea8917 0x186c262848b0196 0x174c0c386030102))))) (q (q (q (q (w 0xe4c1d180a08043 0x35406d84248093 0x36e2f681bc81ab 0x8606e81f10041) (w 0x9e4213811101fd 0x19240e185fd0152 0x8ec17040dd82fe 0x3425d86e08727)) (q (w 0x441ff43a3837a 0xfb2245c00d000e 0x16f600680070022 0x106187813d0081) (w 0x10122b2c2690ac9 0xc3a202c23b0582 0x8426645c98292 0x10bc35283a28043))) (q (q (w 0x14a4134852f04d6 0xcd40b9842e8bc3 0x1c520b9c32504d6 0x42420245e385f2) (w 0x67c0d0827502f2 0x17ce04085210a46 0x1f603e817f0aed 0x17ce28f81870be5)) (q (w 0x17cc298818700f9 0x84296852b0c06 0x1784292407d884e 0x1f6010807d0a3e) (w 0x1ca413481730a5d 0x17860a4833282e7 0xfac2e7865f0c7d 0x61c30d867f0102)))) (q (q (q (w 0x180c292851f0aee 0x6f2010c02100fa 0x78421f407d8276 0x71c0e981bc8be7) (w 0x10fc01545fd8386 0x82c10481af0586 0x9e20d7c1d706fe 0x1282161c25d0022)) (q (w 0xb0a21fc23105a6 0x12ec03542c38976 0x20a035c3ab0586 0x832041c1070022) (w 0xc6a250c1a901ca 0x125a18dc1a901ca 0x1ac1d581af087e 0xb32035c0e50102))) (q (q (w 0x67c0dd85550cca 0xc6c104820d003a 0x3a430d80e50102 0x17dc2e9401d8352) (w 0x6be07280e98036 0x82410681430105 0x61c017850d01ca 0x6ec00e806b0377)) (q (w 0x10200ec021035e 0x1ae1d184bb05aa 0x1520d7c1af0041 0x82202ac3a30976) (w 0x6ee072805503a6 0x834104814300d5 0x6bc00e81a901ca 0x6a400e81bb0042)))))))) (q (q (q (q (q (q (q (w 0x129a00ec021035e 0x86008800d000e 0x15a035c58d0b79 0x3ac33c405782e2) (w 0x862b9802081d7 0x2ec06e802b0415 0x31611a80f7018a 0xcb206ec16f0c2d)) (q (w 0x3740d58057018a 0x1a3439940c583c2 0x37406282090176 0x1812062c02f03c2) (w 0x3de2f6825d037a 0xbc062843306e9 0x5621e8014818b 0x34c22380d70849))) (q (q (w 0x16e4068848a81a7 0x3140b9851e835f 0x8240ef8082818b 0x5ce07081ab0c2a) (w 0x7a20ddc2690ba1 0x7241c383150dd2 0x8d614c846083d3 0x17d413c82d10019)) (q (w 0xc6e2a2817f06fa 0x2fc05d868d0b35 0x8240e9808286fb 0x120a1d1c1ab0c2a) (w 0x6be0d785b901a2 0x1cca212c1d503a6 0x1556104848b81ce 0xb1435e45738356)))) (q (q (q (w 0x924020867505c6 0xc5c33883770a22 0x16d42898351062a 0x15cc0e481e90d7e) (w 0xa6415e83e30836 0x1464227850508e6 0x6ac017814b003a 0xe8a020c17306da)) (q (w 0x7a60d5861506fa 0x113c23980d10081 0x52c00e817303d2 0x122c1064041805e) (w 0x14542a287210286 0x106c2aa81c90c52 0x1464158866307c6 0x52c00e844f0a0e))) (q (q (w 0x5ce020802f0a2e 0xe1c19982cb0a25 0x3740b781c90292 0xd6c1ae82ed065a) (w 0x694320837106ea 0xf9420d83b702e6 0x145c158866307c6 0x125427f85050a0e)) (q (w 0x11640178519089e 0x5260a5801d0082 0x8c416a82cf087d 0x1a340ba825d0976) (w 0x2fc05d80e7033e 0x12ba0b7c209040e 0x12ec15885a1086a 0x69401084b903ea))))) (q (q (q (q (w 0x38405387628043 0x5c405d82e482e7 0x8406e83630756 0x74020845902de) (w 0xe620bac1490296 0x198c18d83e30b46 0x16e40fa802106da 0x7240e981d50972)) (q (w 0x10422c814902ea 0xdd2010c14b003a 0x77c1ba404181d6 0x35c239842d0082) (w 0x171a020c44f01a2 0x8cc21e803b009a 0x974065822d0462 0x19ac0e2819702fa))) (q (q (w 0x41c0d780d7014e 0x34a01dc0cd0b72 0x5bc01d80dd02e6 0x740108041084a) (w 0x15dc010c02f0296 0x1ba01dc14b018a 0x3b405980b5050a 0x7140e1813f02fa)) (q (w 0x14b2020c0a703b2 0x23c0c881c90c72 0x14d40bf81eb013a 0x1361f085c107c6) (w 0x11fc0bc809d03d5 0xaf4026853106ae 0x14d429182b10a3e 0x10423a84510532)))) (q (q (q (w 0x7401d85210e52 0x34406280210296 0x1484394804108ea 0x31401084510076) (w 0x972010c14b003a 0x159c2cc403b8e02 0x41c00384e28083 0x1aec283404d801a)) (q (w 0x2ce137843c80df 0x141205ac4b10ad9 0x11f2062c44f0532 0x82a06bc4470532) (w 0x82075c1710bc2 0x2042d240ed83f2 0x5260ef8172827f 0x110a0b7c32f0be5))) (q (q (w 0xb141a3417181a2 0x5d6043818882e7 0x3720c4c0b300d5 0xad423940dd83a6) (w 0x3e415441af8a0e 0xec003800d0022 0x6ac30a836b020e 0x4407c824083b3)) (q (w 0x7e60838007001a 0x1584105813b01ed 0x5f407e40f783ae 0xa1608680bc8463) (w 0xcd2000c0010761 0x93401642a98602 0x77e0ef85d6805b 0x9361a982c1093d)))))) (q (q (q (q (q (w 0xaa059c0b30671 0xae0eb820b01ee 0x3de0ce814d0381 0xb34171c11f0379) (w 0x5f40ca828702ae 0xc0612e80f685cb 0xc6e27e80d9089d 0xcb629781f109a9)) (q (w 0x32089c1130d29 0xf32197c1c503b6 0x49400643338566 0x5f407d432f865e) (w 0xffa1a9c1c50386 0xd5e05580a9014e 0xdde05580a907d9 0xdf6095817d038d))) (q (q (w 0x14b429182450a3d 0x2a4055840c848b 0xc9e13a83268747 0x71c189821b01f9) (w 0xd4a1d5c37d0256 0xba428f43538d8e 0x19e03381e485d3 0x14b428f82c104b1)) (q (w 0x5720f2c5310a46 0x4a40e343b185c6 0x7cc2ea800c881b 0x10d633b84d6884b) (w 0x90a21fc1d10c79 0xc74167424385f2 0x113c0678472859f 0x110e1348508863b)))) (q (q (q (w 0x56a223c7410a5d 0xe340e1448b82da 0x16b4099449f838a 0x12c622185128267) (w 0x64a271c12901f5 0x18b4073836301ce 0xf42b0419381ce 0x7c0ae403d8d3e)) (q (w 0x7e0be819b01fa 0x71a1b1c3670be1 0x564063865905ca 0x158a172c1570216) (w 0x75c34840298052 0xd9c2f682e286cf 0x15942c142e383ae 0x19b40a283d286cf))) (q (q (w 0xbc00d851487a7 0x158602886da8aab 0xc62165c2cb070d 0x2c01c43198156) (w 0xd409c80f28073 0x14b412281e50c8a 0xf3c31a8275005e 0x14c434183cb07aa)) (q (w 0x5fc010851f0a46 0x77406f81c30036 0x14d423a809d0752 0xac415986dd0bd2) (w 0x146c29382bb055e 0xc1411d802f09fa 0x1494132826104a6 0x5b432c801a806b))))) (q (q (q (q (w 0x114400e818701c6 0xf5c2e582890532 0x9a42978035054a 0xbc27e851d0a4a) (w 0xd63a482530476 0xf0a079c0210a49 0x12fc1be84970e8e 0xfca0b6c5290042)) (q (w 0x8406384bf0216 0xa6434941dd8b9e 0x126429385230a4a 0x79600b809d019a) (w 0x7960f280e308a1 0x67c0be8061038d 0x9d401a424582fa 0x42c0be80f884cb))) (q (q (w 0x14b2157c1a1033e 0x13f413a80350496 0x55201ac51f005e 0x2fc00d41558de2) (w 0xbc27e80850577 0xbc15d84fc8753 0x8411f84be8577 0x173c29480c90a4a)) (q (w 0x126c01784fd010e 0xaee15d83a9010e 0x3d21d4c5df0519 0xbc1a2833f031a) (w 0xecc0a7834281eb 0x9441cb841306aa 0x5b20a7c255005e 0x149401784fd03ba)))) (q (q (q (w 0x77608682ea82db 0x1a6a128c23705d2 0x12fc1288147009e 0x14b4101802104a6) (w 0xaec3ac816d0a4a 0x53a0a3c33b0a46 0x10541db86b10472 0xaf41f083e50b9a)) (q (w 0xacc04f80770b86 0x124423a833308fe 0x38c06f852508a2 0x146c24c8527019a) (w 0x6a04fc52304ea 0xbc27e809f028e 0x14b4009817a813f 0xb2413280350006))) (q (q (w 0xaec01784fd0a56 0x4a0a3c33b0a46 0x27c3a4414f821e 0x84301409f8a3e) (w 0x572010c525097e 0xd20b6c1a3037e 0x14ac164814700a2 0xd628f833b0a46)) (q (w 0xb9a09bc1370041 0x53c1f982030bc6 0x8428f8035026e 0xaec01784fd0a4a) (w 0xd604f85330676 0x192404fc10b0025 0xacc0f2863e826f 0xb0a0a3c0a708ea))))))) (q (q (q (q (q (q (w 0x14a40f2c49f0c6e 0x13f401a85310042 0x148c0a38239805e 0x8415d81370036) (w 0xbc27e80350a62 0xd42e78238806b 0x1d34292802f09fa 0x8628f80210a4a)) (q (w 0x6a01ac0c10035 0x8429041378176 0x51e13a82aa8043 0x36006800703cd) (w 0xf9a0f3c2f90431 0x2ac19742398432 0x99613a828e84a3 0x23a15dc1230379))) (q (q (w 0x48c351408f856a 0xcbe0f9815a85d3 0xc062738301040d 0x17ba199c1d50cf9) (w 0xd0e08f81d302c6 0x1292104c0bb0411 0x74151435583a6 0x5142bc8690872f)) (q (w 0x53c0ae41458276 0xf9e0a7815a8767 0x222209c11f0965 0x127a044c27d06aa) (w 0x15ac00d855b0176 0x1372044c08904fa 0x8821aac02f0036 0x98a110c293052a)))) (q (q (q (w 0x1f4105426384ce 0xa4e16286e084cf 0x1ac0a1813d05c9 0x42c1a942958aa2) (w 0x42c1bb82950aa2 0x55c0a1806a852b 0xb962388129052a 0x1a541f680530761)) (q (w 0xa5617282950b1a 0x1032172c7050c21 0x21404383ed06ee 0x14400f4377852a) (w 0x15441bb819b02ba 0x4a40ba401f852a 0x7e14a8551003e 0x193a038c0710d61))) (q (q (w 0x139c0b1811f03a6 0x1a521bbc015052b 0x4bc17b43ed810a 0x8ac124836488a3) (w 0x8ae0bf827f0cea 0x55c124c16704b9 0xd44117828a84ff 0x12a41bc82750532)) (q (w 0x5e41ef8397094e 0x88c0bf819700e6 0x4fc0be80fd044e 0x1f40ad42278e12) (w 0x89c145c15d045f 0x66c0be82cd0192 0x99611d8264844f 0x89a166c1270621))))) (q (q (q (q (w 0xa8417b4227810e 0x185412e8227024a 0x7c401042a1832e 0x9ec26686c105ef) (w 0x944120822a8623 0xa84001819b032e 0x8ae0bf8203044e 0x8cc16982a306f5)) (q (w 0x65c115822d05ae 0x199c1e6422b8102 0x131c265831101b2 0x114426b84c90896) (w 0xea119c02105ee 0x8ac0bd82330d0e 0x65c039817f06d6 0x89c05580810336))) (q (q (w 0x8ae17884ca844f 0x1a32119c0bb0d19 0x1072104c1d30412 0x15a413a86430c46) (w 0x160c2c3845d0ae2 0x10d42d042518b0a 0x94407682f109b2 0x6ac0a4845906da)) (q (w 0x5fc0bc8209034a 0xaa0a4c295003a 0x5bc04983610176 0x6ac11986a68057) (w 0x5fc0e981490056 0xac0eb84208057 0xac07683388127 0x5613780148293)))) (q (q (q (w 0xc040b480b3003d 0x81c01581490792 0xce407684ac8167 0x81c059816b0293) (w 0xdb420140b38056 0x160c2c385690ae2 0x5e4104c0ed0b0a 0x7540e4809302fe)) (q (w 0x136421a834c8467 0x132c225822b08de 0x5fc00e823309b6 0x8ae0ea81c90126) (w 0x7b6115816b03d9 0x162421583170499 0x12ec01d8285036e 0x5e412e84b90732))) (q (q (w 0xf220dbc17f003e 0x7540f681b70412 0x5e405981c90372 0x2ce049802b02fe) (w 0x162c0dbc12b061d 0x103c20a83410582 0xa742c484ad06de 0xb4c16a82e701da)) (q (w 0xce40fa84af0b72 0x6a412e83990976 0x5e405981a5032a 0x24e049802b02fe) (w 0x24c1b581ab0075 0x17d4041402b8056 0xbbc2c6403b8056 0xdf40a682a90856)))))) (q (q (q (w 0x164c0848061048a 0xb5c168865b0732 0x622030c5890b22 0x71c01c816b02d2) (w 0x72403080f90252 0x151c337819f033a 0xb5c16a86190bea 0xe607684cf0706)) (q (w 0x133c01c80f7040d 0xac01d857b01da 0x5ac114403983d2 0x5c419984828077) (w 0xec2c6826f06ee 0x3b42578593095a 0x15ec22f865b0c32 0xb5c08282d50b22))) (q (q (w 0x6a40d281e905a2 0x7f40e0403b8072 0x18614a84b3037a 0x74c0e080bb04cd) (w 0xec2fe80610292 0x20a015c02b0072 0xd442d0403989be 0xb0a01dc039034a)) (w 0x116401d80cd0bb2 0xab401f80390352 0xe62f6838b071e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,15302230151),(6,1026927379413827726),(8,15302230163),(9,6899870505321450553478),(10,94567664590945),(13,12550848672),(14,1425561),(15,1080966727188471920),(16,1572928),(18,8412544060559849742471),(20,109413756493959),(21,12953542839),(22,1085464276884332678),(23,59),(26,12550848655),(27,1035907085978312783),(28,5132063719317102813127924740202593),(30,1094478076094898315),(32,136355548954721),(36,163425615864559321056148537350),(38,15302230183),(42,1925292),(43,139104395731117),(46,7158165463547801387146),(49,105565331259471),(50,116009685147786),(51,133605830647955),(53,16107536496),(54,703177750965524787600633831443),(55,102265051127866),(56,34760011924706101771714630),(62,15302271147),(65,125356675096748),(68,1491030),(71,1032515441575152628214060523546),(74,2332742054721546701969483549163546),(75,29319808829433623911571482),(76,9335147005211651268781),(77,1139514622124343342),(79,6899906538517656944782),(90,128653061865561),(94,1117024664487215270),(98,837753100084912186),(105,702645114417979425),(106,702640713217089569),(107,702645111263797276),(109,139100838789291),(110,106115422855313),(116,12215238816),(117,1085495066498539680),(118,106115153797167),(119,80273610948643),(121,105565397712943),(122,61479127529774408629065690526653890578),(124,873790146729820294),(125,873792345753075846),(126,873796743799586950),(127,124804368777350),(128,129207851409579),(129,480377259350914093897645138054),(131,1597612),(137,69520134534379144305860742),(138,126456052375686),(142,74960964809927532383223956),(152,1058442681200779430),(153,601709588411321238805166506118),(154,1925349),(155,12550848667),(159,100615448510488),(162,76473745415953549154984109),(163,12765664862997775466522),(167,8523238031402606968974),(168,7121271971001799016591),(170,623979815212830644016174563470),(182,56524034363536096271450254),(183,1139543762806513837),(185,1099011915513651410),(186,873798944500670602),(189,129204361674891),(193,1094478076094660755),(194,8966135548799832473746),(195,1515673),(197,1121528813870096557),(200,12765628834750780792858),(201,16107708577),(214,1139536062735409306),(215,837755300987248698),(216,6862977020473640075402),(219,1062978719843836079),(221,11543650401),(222,15302230187),(229,1134992872366907451),(230,9297942725251046023214),(231,16107561103),(236,136902151168172),(238,1040455772025577647),(239,869290946961080477),(242,8966144543353965068430),(243,136905372786883),(245,9298023807094353002650),(249,1026926829792256142),(250,16644407416),(252,127008895680684),(255,7084391993653261983878),(256,16711983256),(257,16242262243),(258,12886393004),(268,15571148995),(272,123314123386405015691821122),(274,12886327382),(275,1121499123834839191),(279,1026916933784879246),(280,7158178974346951868550),(282,8486186877131357364311),(284,127558852821192),(287,8412557566959477178507),(288,127008760971398),(289,9187564043226314383554),(291,7084337948258643066944),(292,1085492866535792815),(293,1058470169796796554),(299,13691871370),(300,13355924648408021327914),(301,129207784546474),(302,15302287532),(305,15053052125886106165314),(306,103367400792108542871592982),(310,1966224),(316,133605830836370),(317,105564794454040),(318,1523798),(319,8892357562661080481958),(320,702640713217204252),(321,12483739820),(323,96768768655499),(325,125356070977678),(328,1089998115900416135),(329,1094503917570834570),(335,138551351492732),(343,58639802162356030840946826),(348,16980418716),(349,129207918518443),(353,16309321900),(355,105565331259408),(356,16242229475),(357,517249969361711972003271486653584172810274),(358,1062978718233223341),(359,1139543212648317132),(365,284758551638698843234070356047),(369,9335142478522279706799),(370,8523413676186657964167),(372,1058442131310518414),(377,105565331357724),(378,8929066404873044705419),(379,1572911),(381,1135039612953878729),(382,1121528813870317752),(383,34760011924705551143452694),(385,136355549880520),(390,1094498968359288949),(392,105564794454105),(396,129205167079563),(397,7084387477404552478753),(398,6862891440529069260833),(400,132506923163821),(401,1139539913509134509),(403,111829881547431942942285874),(404,299615645461891783585207615510),(405,133602945056915),(406,131954281660528),(407,1026926829657964686),(408,1974501),(411,851283146125320246),(412,1409120),(417,873804443132747949),(420,6494042138999046414478),(421,1099011913835569335),(425,58639839069354977142194310),(426,12215124022),(427,102814740168732),(433,842269349196906635),(435,16241279089),(436,1135043461848514738),(438,16912711773),(441,27808651527896491276943374),(442,12483657786),(446,8670811988390866796691),(449,1040432681274720431),(452,1121528813870055541),(454,1026923531391590571),(456,37782916774058281973399612),(457,13208332681419566997542),(458,3547421),(461,3481959),(462,3547457),(463,100063276326966),(464,3350799),(465,1116995522328051832),(466,3350811),(467,73449327915567977048694848),(468,1589819052812451862),(469,581900129672843494267743715462),(470,80273610948675),(471,34760233285634986286137366),(472,1026923531123081358),(473,8523238031402808295566),(474,80273610948709),(475,3449209),(476,1035908187906162790),(477,9150454358654328242328),(478,12886392922),(479,3514711),(481,842269349196808334),(482,3481935),(483,3514703),(486,284755528881373903497283764246),(488,29319845722928921511723030),(489,136905372786861),(490,3416411),(493,3514715),(495,1089951383434608754),(499,8523238031952899653774),(500,16106922074),(501,864786795765776518),(502,102816619479187),(503,8412584596256037666991),(505,1058448728514674830),(507,3383659),(508,32342381650910976496189482),(511,702641815480746012),(512,32342381650910976496230442),(514,284758551601733291994249576486),(515,3449203),(518,842270998598467723),(520,9334890267046602211386),(521,1026923531190263979),(522,3383667),(523,1053922586415644778),(525,3416445),(527,3416435),(530,1026926829657768075),(531,15705358563),(537,139101174456492),(543,114852565058373786924490781),(545,102262165332026),(547,131954281414720),(548,684627416971264024),(552,129205234262155),(555,74959009283906837427200087),(562,1080947479962837016),(563,102816686727315),(566,12215238752),(573,85771571437596),(575,284755528844466903997535723546),(581,1085463728604979342),(583,783706608773414958),(585,102265051635847),(587,125356607897750),(589,864771402066083904),(590,9150454358654328373400),(591,1026924081684275354),(592,106115154444441),(593,80273610948686),(595,80273610948698),(596,80273610948704),(597,124806851911818),(600,131953878229050),(601,125356138160300),(602,463045192032726535539801505838),(603,102264245706810),(605,1859756),(614,12886327392),(625,7158178969948368552070),(629,9150675031733708955702),(630,132502896590993),(634,9187527987483609186358),(636,103372086837106047573483566),(640,837749804301860922),(674,133603012305043),(682,133053122084978),(683,1134987379708313724),(684,8412584596256037658785),(688,1085463729074946187),(695,1094477526137757831),(699,12886425774),(717,1026921882392559766),(718,76473708540479800312447130),(719,1080959574590742574),(723,12886425782),(724,12483739713),(725,12483674177),(726,8965991420966902775942),(727,139104596893867),(728,1044962122311065775),(729,559606930624056423382736355374),(731,80273610948694),(732,11543969816),(733,846779546028318867),(735,3514721),(736,3383643),(737,29319845736440270149992480),(738,9298028310144627245212),(740,1058470169930997930),(741,3449175),(742,3383639),(744,1409102),(745,12483674158),(748,1139516820342284448),(749,1040432131183337622),(750,136351656386614),(751,2892119),(754,1523884),(755,309519165923766794971811274812),(757,824254399454986286),(759,7158183480145401471146),(764,133606032556210),(765,16309330098),(767,78624410157102),(768,102814740168794),(769,12886393006),(771,12886392928),(772,1094504467595583658),(773,2842967),(774,34760011924706101771681818),(775,2941271),(776,1040432130981970062),(777,15503745190),(778,16711983288),(779,106115489988753),(782,132504104591532),(783,132504104566830),(784,129206173802669),(786,16174129257),(787,8633913992245169733770),(788,14020088512500852293692),(789,129207784136843),(791,837769597994287247),(792,1139543212648317098),(793,131954348662862),(794,3481963),(795,103915594293390),(797,869298093920878737),(800,13872496542762007986201),(801,113643639274792352479641625),(803,8486326530506415587462),(804,1094477526070509718),(805,1094477526070542490),(806,869297544030929050),(808,1094498968359362743),(809,12215124046),(810,29319845736440270149648410),(811,35063091961364546388115530),(814,693638465322098830),(816,783705506509873198),(820,133602676686913),(829,1558357077675171922),(832,8929066404872709161106),(833,103367400792108542938767439),(834,12282380441),(836,1094477526137757862),(837,6899870507521614725254),(839,9298010295745513750670),(842,842273746773524627),(843,136905573081177),(844,133050571571297),(847,1094478076094898330),(852,106115489988765),(858,9150368735829206351897),(860,2974031),(872,1058448728716075162),(876,1058449279075868826),(877,1085463729074946190),(880,129207784259722),(881,106115221553297),(883,103366643761299),(889,6899906535768877908119),(890,873796744135131270),(893,1040432681274695830),(894,7158124910807975280774),(895,72844311567401956903420048),(898,127008760782983),(900,100615448510550),(901,873799495061913738),(907,9664602191),(908,15368855649),(913,1035927981665935530),(914,12483739738),(915,102816149790859),(916,12886310976),(918,100067236249616),(920,837748702038319162),(926,96217066496016),(928,105562780868672),(931,864787345521631296),(936,8892204438074592379026),(939,12886327468),(942,102816283992218),(944,8486321992267675230262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1871869,get4 s1871869 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1871869 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xae425981fd0105 0xe601c81e103c6 0x5ac0b4801500d5 0x5601c82d50966) (w 0x58c0a080c102b1 0x5601c80150bb2 0xe600a83250081 0xe419a80150081)) (q (w 0x540fa403982c6 0xbc28b40158072 0x6a42e240398056 0x1a3c31d403b819a) (w 0x33401d80d3009e 0x3340ef81ba8077 0xec0ef861f00d6 0x179201dc5d3019a))) (q (q (w 0xa5c282403f8056 0x18da020c02b0072 0x58c10682070182 0x48c213836880c3) (w 0xcbc0ac810d032a 0x144a035c163020a 0x82c07581c90596 0xd74176806b0182)) (q (w 0x19041b8851506b6 0x113c03081a50c86 0x106c1db85050942 0x10415e83e307ca) (w 0x146427f84950562 0x58c00a80390076 0xbc01585d3007e 0xe61d482bc802b)))) (q (q (q (w 0x141a01dc1ab00c1 0xbc0a5802b002a 0x142201dc03b002b 0xec01fc02b005e) (w 0x762020c3390077 0x54020403b8076 0x3b401f40158076 0x5600a802b0ba6)) (q (w 0x90400187050361 0x104c0ac402b821a 0xfe0a783f28077 0x194a020c0b9016e) (w 0x7bc010818f0c66 0x128c2dd84b280c3 0x157c01d83ef00a6 0x7bc010816b0e4e))) (q (q (w 0x1314030802f0a06 0x11fc237406183ee 0xbc25e809d014e 0x89c35a83ae80d7) (w 0x3b42ae408382f2 0x18426284e505ee 0x18603084e48127 0x5b204fc09f07e5)) (q (w 0x14e405486fd0216 0x24c030802f0a06 0x2cc1e185d08167 0x2ce01785030126) (w 0x140c0498153038d 0x2a40be81a3005e 0x140c05980530946 0x2ce0308093005e))))) (q (q (q (q (w 0x17fc0098363092d 0x24c0a580b30006 0xbc281855f00c2 0x140c094815c8167) (w 0x21425185ff005e 0x52c03080b3010e 0x2ac09486f30126 0x2cc04380850946)) (q (w 0xbc04980610a06 0x24e11381a080c3 0x4f40de84bb0bf1 0x1942059c17f0c96) (w 0x2de07d80ff043a 0x672059c0b30d3d 0xd7c1a340938126 0x26e04d85d281a7))) (q (q (w 0x182075c1210ac1 0xdcc03040ed84d6 0x3ee002811281ef 0x32082c32900c1) (w 0x50c0a2400d820e 0x25604a8060820f 0x562089c0ab047d 0x79c12141218256)) (q (w 0x44e02881128283 0x1422093c1270dc1 0x1f419a41458636 0x145a03ec25b063e) (w 0xa4a0a4c44f034e 0x1f4167414b8246 0x5360b2826c80fb 0x5b612c86b904bd)))) (q (q (q (w 0x72c23981d10a31 0xd140bc85da82e3 0x62619d82bf0592 0x6a607080e708f5) (w 0x4ac10f821b0625 0x6c614c84368357 0x56422281830e79 0x27408d833d0392)) (q (w 0xc1c1848381070e 0xfdc20d82a50322 0x94c1f083e30b82 0x60c0d882bc8307) (w 0x3942118335062a 0xbc396842d02d6 0x9b421d82b7002a 0x47c36d4183819a))) (q (q (w 0x1a14233825d0e7a 0xaf414c8423030e 0xbc2168437087a 0xd441a584448363) (w 0xa941c2827104ea 0xf841f185c10836 0x3540d8826c8377 0x10a421b81bb015e)) (q (w 0xb1c017842d05ee 0x94c15a842f03a2 0x60c00d40d58876 0xbc2164183802a) (w 0x6c606a81838306 0x45e08c811705b9 0x13ca033c2c500cd 0x16b436841198ec2)))))) (q (q (q (q (q (w 0x16e02d80008377 0x9740d141c1831a 0x1a405941cb85a6 0x1a60bf865104f2) (w 0xf60e4803d02e1 0xffa0e4c10f0179 0x15f20e9c085010e 0x18a426c41d5846a)) (q (w 0x13542e082f90832 0x94c15a85e7054a 0xdfc269846f039a 0x78606081e483b3) (w 0x6c30184ef0176 0x840f785a709ee 0x5241c4851283c7 0x7ec21f8385034a))) (q (q (w 0xff41fb839d0832 0x11cc0d7831d04b2 0x184408d81290a22 0xa1c028803d02be) (w 0xbc043808101fe 0x80c19582bf00c2 0x12c201ec37f021a 0xf432482c30ea2)) (q (w 0x18401782030656 0x434168821f0042 0x55c08184ba807b 0x1c2c1f9812b00a6) (w 0xf4162817b0a2a 0x87c0f1802f021a 0x40e05581ea807b 0x5fc17b86490bd6)))) (q (q (q (w 0x5fc08141498aee 0x123c05481328207 0xb140a481110206 0x87c01e857709ae) (w 0xf60f182f706fe 0xbdc2bb806909ad 0xac0de82e48207 0x16c4169810d0482)) (q (w 0xb94011822e8057 0x7742d882d30482 0xf40818023821a 0x49c0e5403d83c6) (w 0x9040ec8003004e 0x8403082eb05ce 0xbdc26382750aee 0x1352093c03d0046))) (q (q (w 0x7642f3823905f6 0xad4263827509a6 0x4ce1bf81cd08de 0xc6424780a903d5) (w 0x4440ca81330293 0x8c0108577024e 0x18417b837f007a 0x72e2f584b4824f)) (q (w 0x114409785c904b9 0x133c08881cb0632 0xbac014824083b3 0xa40ec81328053) (w 0x15dc0108061024e 0xa617b803d0046 0x102431083db0cf5 0x5e40e5834508a2))))) (q (q (q (q (w 0x6840cf859b0222 0x4440ca8148824f 0x12ea099c57705ee 0xe1c1278315059a) (w 0x10541ed8419054a 0x68c0bc83450812 0xb4415f81270266 0x11bc15a8021039a)) (q (w 0x15dc26382750406 0xbdc1bf833b0052 0x20c18c4127807a 0x1cc04085eb0896) (w 0xbdc2bb84c7024e 0xcec0148203057e 0x4040ab4083807a 0x102c1ce81fb02be))) (q (q (w 0x9f418e82750312 0x61c0d2802f02e2 0xcec101817b0956 0x14c07f410186fe) (w 0x12ac08083f30d2a 0x20c086817b0e16 0x84014821f0406 0xeca014c03d0676)) (q (w 0x20e09580c1017e 0xd601480350b4d 0x22427a85dd00e1 0xb9c11b839f0bce) (w 0xb6401a814f05d6 0x80c17981d1056a 0x13cc129803d0676 0x169c00d86030106)))) (q (q (q (w 0x184014802103de 0x9e0138240806b 0x169c00d80bf0069 0x37c03140298052) (w 0x1842d380358036 0x80c011403d8052 0xfcc02980fc80c7 0x3f6368837d02f6)) (q (w 0x192c2fd811302e9 0x3f4031864902fe 0x3f60868613014e 0x40607f80530c4d) (w 0x114289848b0859 0xe9411e825f04c6 0xf6c0c880a10092 0x9cc13b83fb078e))) (q (q (w 0x184408d840104b2 0xafc080803100a2 0x18c129832b0056 0x125408680610a22) (w 0x9f401784ff0a16 0xae162802a8063 0x12411e8077051d 0xf6c15282a704aa)) (q (w 0x62402c8409077e 0xa4413a84ab01fe 0x113c01585150046 0xc40bd870b030e) (w 0x3f424a84ff04fa 0x184017810d0c26 0x9540244023815e 0x170c32a807500ee))))))) (q (q (q (q (q (q (w 0x40a015c275079a 0x36401584d7058a 0xbc11284cd0622 0x1234260802100c2) (w 0xaf2018c2f70896 0x133418885bf01b2 0x46c15f825907f6 0x18419d864b0206)) (q (w 0x29c00e844b0042 0x11617b84d30aee 0x36426683110b85 0x842638275099a) (w 0x18412982f70896 0xc4269804509ae 0x8c00e80af05ee 0x1334188802a8047))) (q (q (w 0x12342608061005e 0xc617b84c70896 0x8e01e80230051 0xac426680fd0a11) (w 0xbc014803d0046 0x42c029828a8047 0x143405280a30a02 0x42c1454029805e)) (q (w 0x12da01ec50d0a02 0xf404280cb01be 0xf6014802f00c2 0x11621680ed0a11) (w 0x16a4017803d009e 0x37c398403d8042 0x51406280388093 0x12406580730102)))) (q (q (q (w 0x9f411d85090562 0x16a4014803d00a2 0x84030802f0a1e 0x66c00940298046) (w 0x14400181c702ba 0xf605380398252 0x3641ef82990055 0xeb425480690562)) (q (w 0x12ac09f870901de 0x1840178085010e 0x8841d080468057 0x98413580330032) (w 0xbfc07b807107f2 0xed420b82530582 0x9d4030823b075a 0xec410081b4808f))) (q (q (w 0x42c029805d030e 0x71a024c0050012 0x5f434a80598d16 0x12a4158804680ef) (w 0x12403b85b707be 0xac05982c90496 0x8c17b8021007a 0x11e01480a7015e)) (q (w 0xd6014803500c1 0xac02480770771 0xf405380af0042 0xd402380230052) (w 0x45c0b081fa8053 0x101c06a806d01ea 0x13b41ce83950736 0x4e41ee83d907ae))))) (q (q (q (q (w 0xa941c8801f0236 0xad40f785e707f2 0xb0401080cf03a2 0x7fa015c06104a6) (w 0xaa01ac1a30216 0x1a420b83df04ea 0x4fc07783b50496 0x8c1dc84ab0e12)) (q (w 0x552015c087010a 0x2ac1a981c70336 0x21c00780510252 0x3c01581d2801f) (w 0xa92007c02906fe 0x9d4129840907b6 0x16dc1ef8417064e 0xae0bc817d0772))) (q (q (w 0x2cc164824b03d6 0xac01a403d80c2 0x7fc07f86490496 0x8c030803d0152) (w 0xad4007837f0052 0x2ac01c402b8092 0x61c06b8070807b 0x94c157836d0902)) (q (w 0xb24244824b090e 0x8ec23c803d0166 0x184242837f08fa 0xcc1ac805a808f) (w 0x964147833f068a 0x18d42e5840704be 0xaac1ec83d7078a 0x121c13a82530582)))) (q (q (q (w 0x14c324809f0912 0x2741ab80170216 0x11dc23e823b008e 0xf4015848508d6) (w 0x7bc030802f001e 0x3e01480230042 0x78400d402b826e 0x11e01081ef09de)) (q (w 0xb6c1a8869709d5 0x22430386570b86 0x13dc01184f1073e 0x184129802103de) (w 0xb2412584f30232 0x8c015804709ee 0x6c066802103de 0xa400782f3056a))) (q (q (w 0x4a4009815c8057 0x2fc015800300a2 0x32007c00f0036 0xbc286805101d6) (w 0xb7c31283868057 0xf642e0839b0832 0xd3a023c0610476 0x9c413a85150302)) (q (w 0x140413e8047054a 0x143c31381090216 0x109c0308253005e 0x6041864047860a) (w 0x9d420d8515070a 0x97c07b83c104e2 0x14c280827d0476 0x143c01580470086)))))) (q (q (q (q (q (w 0x5c401781af0b52 0x84014837f001e 0xc14213806104a6 0xbc03084b10046) (w 0x110c0304029801e 0x11e17483748057 0x18425b802f009e 0xbc00780290a22)) (q (w 0xa60918374801f 0x172c058808d051d 0xa9c1ee83d7072a 0x7202dc2750c1a) (w 0x1984266406d801e 0x180c05984d680e3 0x1a0a03bc57705ee 0x133418882bd0bbe))) (q (q (w 0x13440308077044a 0x112c06782b50046 0xbdc237802100da 0xfc41c9408d801e) (w 0xafc0478109098e 0x135c08186690c92 0x11bc01184d100c2 0x17ac04e8021039a)) (q (w 0xdfc2bb808d0156 0x23e17b800f0c06 0x131c030823b00b5 0x33c046809d011e) (w 0x73415a806d0896 0x1344010837f08de 0x8e007802305ee 0x16e00782b10999)))) (q (q (q (w 0x16c26680d90061 0x29c00e80770896 0x3c2bb8023015e 0x1cb2007c02105ee) (w 0x3a4073846d04d6 0x3c00a802380c2 0x6dc01486088063 0x5cc1a88381062a)) (q (w 0xf441f182710836 0x34414c8079057a 0x42014c2c5005e 0xb140c2800b0296) (w 0x124c065400b826a 0x32a008c05300fe 0x18ac056405b82a2 0x1092033c2c500ce))) (q (q (w 0x19c02d806500a2 0x39400882410016 0x54017844f030e 0x6a005c135058a) (w 0xa400540118106 0x54017801109ba 0x2bc1588031001e 0xa6403c83d08017)) (q (w 0x3942e2401181a2 0x9d4008844f030e 0xdfc01784dd0a2a 0x2bc158800f002a) (w 0x156402081c48053 0xa400d812b026a 0xc400780150016 0x6c07380368017))))) (q (q (q (q (w 0x184017800b0a1e 0x54044800f002a 0x6a400d400b801e 0x77c1ba4029802a) (w 0x3c0708031005e 0x3c017802908e6 0x4540ad400b8016 0x1400a8169009e)) (q (w 0xbc16c80310e62 0xa6030800b001e 0x18bc07680470859 0x3c00a802f0052) (w 0x7cc09040298062 0x2e410f81ba806f 0x144029824b0592 0xa400d8135006e))) (q (q (w 0x3c00a800b05b2 0x156436c400b8062 0x4d401b81350172 0x2c28480150036) (w 0x2e018800f005e 0xa609e818b0e45 0x185c239826b0361 0x9a428980290d52)) (q (w 0x58c005851100c2 0x3c01880150506 0xaa014c02f0a12 0x1b8c022402b805e) (w 0xc4015851302d6 0x6ca01bc02f001e 0xa40078015030e 0x1c5c0304029806e)))) (q (q (q (w 0x54014801b01ce 0x60c2204037801e 0x6c073800b00c2 0x9ac00780150052) (w 0x39c030828100c2 0x54014801b01c2 0x5ac259400b801e 0x16042a183430af6)) (q (w 0xc401b80290016 0x154c1a9400b801e 0x3c0018048801f 0x3e29881ef09ee) (w 0xc60d3829b0209 0x70c0e3813d0379 0xde01785150b1e 0x106029805107bd))) (q (q (w 0x11e07386990b05 0xec2024c0150aaa 0x2a402083df0216 0x135c27b80370156) (w 0x12429882f703de 0xde01785150b1e 0x135c27b810b04fd 0xf7c29882f703de)) (q (w 0x2ac0548049037e 0x165c01785150b1e 0x562024c03706ce 0x104124800f0372) (w 0x14542c7801502fa 0x165c0248037005e 0x11c298400f86ce 0x3c2aa84f703de)))))))) (q (q (q (q (q (q (q (w 0xbdc00a84f6801f 0x3e00784d703ee 0xde0ad848b0dfd 0x1ca2020c0810df5) (w 0x1d1c308404782ce 0x1262ed8085002a 0x1474024812d02e9 0x111a024c5db002a)) (q (w 0x16e124872902ca 0x5425f80490a52 0x12415d81568093 0x5425f810d0a52) (w 0x12fc08682408093 0x1241018705002a 0x189c001824080cf 0x124101810d00ce))) (q (q (w 0x14a41c68015097e 0x176a033c015097e 0x80c0ee8067004e 0x5425f810d0092) (w 0x55c02380bc804f 0x9c0248203021a 0x1d02023c015097e 0x16cc042849b0096)) (q (w 0xb640c7804706d6 0x1844024820305ca 0x11e00a84bf004e 0x55c023805b0bb5) (w 0x12fc0868529004e 0x541d34027802a 0x5425f810d004e 0x9c1238610804f)))) (q (q (q (w 0x9e00a84bf021a 0x11e234800b08b5 0xd0c2f781d701b5 0x3940d9404983ae) (w 0x87c10e80d3002a 0x75c103820b0092 0x1240b184328093 0x9b2024c01505c6)) (q (w 0x1272025c16f01ba 0x542d7813b06be 0x41c1dd405b83ae 0x19e0eb80150416) (w 0x1932036c0490039 0x1b402d80670176 0x1522025c4330096 0xa428c405b8432))) (q (q (w 0x19e01787250053 0x594006406d802a 0x1fe0b3813080f3 0x3a041c33b0405) (w 0xcec164408d82fe 0x286328800e811f 0x3a051c649001d 0xcec17a40a58a8a)) (q (w 0x2be2b7800e815b 0x13e2058c689001d 0x26400740b98676 0x2de05b800e8133) (w 0x1a02059c0b3001d 0xcec03140c58676 0x1a6034800e80c7 0x55a007c32b001d))))) (q (q (q (q (w 0x43403f8123029a 0xef4005829e80ff 0x3360f780208197 0x346274800b09f5) (w 0x137408f80490409 0x2c2644049805e 0xa428340d389b6 0x12c40304029805e)) (q (w 0x63400040d5805e 0x3403c83488003 0x38c00e804f0c2a 0x8b4169823881af) (w 0x113c13a801081b7 0x11cc284806f09ba 0x224025802f0e4a 0x4607280e1002a))) (q (q (w 0x53c04180370179 0x1b405f80c1007e 0xde00880e501c2 0x8040f9803b00cd) (w 0x3040728015006e 0x7dc06840378022 0x54008803701a6 0x5400d80288023)) (q (w 0x17641ba40378022 0xbc00a801101d2 0x16a008c0370096 0x184201bc2230606) (w 0x6b201dc5db037e 0xf4c232403f8572 0x61c22e85b9036a 0x172025c01100c2)))) (q (q (q (w 0x9ec22681130b76 0x76c22a845f019a 0x16e4008804b008e 0x50402a8082808f) (w 0x9b202dc3d305fa 0x2b202dc05b01ae 0x43c3a840678156 0x160028009000e)) (q (w 0x1d74062805f0121 0xb406380c10192 0x47c0b384ed0db6 0x36c0028241009a) (w 0x1600e80410106 0x74002832100a9 0x43c1f98082800b 0x5da003c0530392))) (q (q (w 0xfcc0ab804f0286 0x472016c01d0256 0x18841e182570182 0x71c02f802d009a) (w 0x3fc054807b0dce 0x7409a812b0496 0x1560e7801c805b 0x1ec02a865d04d9)) (q (w 0x2f401b80f90152 0x14003802d0106 0x19c00882d900b6 0x12c023801d0082) (w 0x1400885a6800b 0x22c025801d0082 0x1e16880da800b 0xf9a00ec0f3004d)))))) (q (q (q (q (q (w 0x169c00d80c1017e 0x21c2558240804f 0x176c03f825c805b 0x18c086817b005a) (w 0x184038802d800e 0x57201bc01105ee 0x30405f814f0092 0x180c2d380cb06aa)) (q (w 0xde00880cd006e 0x1c0088079004d 0x443018037009e 0x1c25d81f8804f) (w 0xb60168026800f 0xbdc03083d30b3d 0x1c008802d099a 0x34c264806b0b3a))) (q (q (w 0x9ec26682f701b2 0xb418882250b56 0x440028027003a 0x105c12984a2800b) (w 0x2740548601028e 0x460178044800f 0xcc42c687190af5 0x92013c25d003b)) (q (w 0x741d84025803a 0xde00e849e805b 0x132006c01d0019 0x7413f4041803a) (w 0x11e00e807c808b 0x187200ec01d0ab1 0x83c0fb84c10686 0x12401784fe8093)))) (q (q (q (w 0x9a42a04049819a 0x126024854f0a6e 0x61c040803d055d 0x13fc107829908a6) (w 0x146c0f884c1005e 0x12e02484e1002a 0x46c095830b0a95 0x153c218863509da)) (q (w 0xa24134826b079e 0x13fc260853b0096 0x844017806103e2 0x146c10a82170426) (w 0x150402484e1002a 0xcb400f85128093 0x3200fc02f002a 0xa402b8011009e))) (q (q (w 0x7405d8036801b 0x8c00a800d0036 0x4606a800d802a 0x5400881930035) (w 0xac208400d801a 0xbc00680210b56 0x46014802f06ea 0x2ac37981250081)) (q (w 0x2bc0cf8383091e 0x1404680b1014a 0x56008800d05ee 0x18c400f82690999) (w 0x9d420284d3025e 0xbdc26884c70992 0x34008808f00c2 0xc00a864702f2))))) (q (q (q (q (w 0xe00682f701a6 0xfd41df83110519 0xc6426982c105c2 0xc03980810336) (w 0x1344263823b0022 0x18400a800d05ee 0xc8c26940038212 0x34c2648275080a)) (q (w 0xfac0cf802502f2 0x18408480030bd6 0xbdc26884c70022 0xe00a808f001a) (w 0x132200dc12f0c61 0x136c00d84d3064e 0x173420f840f0c86 0xa6c00f828d0796))) (q (q (w 0x5e413d8031034e 0x67426c80730102 0xc04981a10e16 0x130c0088021011e) (w 0xbdc26884c70476 0xe0308015001a 0x2bc24780ab00ed 0x6e008800d05ee)) (q (w 0xf3c264863504b1 0xe001801a803b 0x44001808501f5 0x9d429f4003802a) (w 0x5e40468417080a 0x14f42a481ab0212 0xabc0d0819f0012 0x119c00a8061007a)))) (q (q (q (w 0x992004c0110006 0xb0429f82e10c1e 0x17420b80a10476 0x18403287090772) (w 0x424043807308ce 0x4400186d1084e 0x103400a80090336 0x240cd80030022)) (q (w 0x9d404a854c8037 0x17412580a10476 0x12ac03287090772 0x6c04e80ab0c02) (w 0x119c00a80610212 0x2404380110006 0x114018801e8037 0xe8c384813f0772))) (q (q (w 0x5401080ab037e 0x21c039800308ce 0x44049800d0012 0x14fa011c01b033a) (w 0x115c2a682c1075e 0x1bd438483b90756 0x21c039800308ce 0x23c04980090102)) (q (w 0x5e400a80110162 0xe4011801b033a 0xe00180110046 0x1a4132860b000d) (w 0x30c255860107e6 0x18403980870332 0x2600880ab0006 0x6401980750001))))))) (q (q (q (q (q (w 0x9641478327067e 0x18d42e5840704be 0xb041ec83d7078a 0x105c003827504a6) (w 0xbc30080ef0892 0x4405480ab019a 0x124030823b001a 0xcfc01981c08003)) (q (w 0xb0412c832704be 0x34066802f04a6 0x12413a80610476 0xc0c380b4800f) (w 0x18d42038006802b 0x3c41ec83d7078a 0x8ec1298095028e 0x15fa003c27500c2))) (q (q (w 0x121c00a80cf08fe 0x274010800708c6 0x92c0008017014e 0x3405582d9011e) (w 0x1e00181870022 0x94c24382b30afd 0xf2c1ea82ab054e 0x27413a800704ca)) (q (w 0xb64047824b014e 0x1e03080110156 0x9ac1f4848b0871 0x42c029857100c2) (w 0x23c1258001000e 0x440558003030e 0x23401a400185b2 0x4400680090002)))) (q (q (q (w 0x109c04c84ba8003 0xbdc06982d900d2 0x132a003c011001a 0x9ec06782f708fe) (w 0x340108003030e 0xc0c383108013 0x11bc0038009001a 0x27417b80010992)) (q (w 0x60068011014e 0x3417b800509a1 0x25c2be40078002 0x15d42428253019e) (w 0x27c01d859508c2 0x84030808700a6 0x29c04e8003030e 0xee2004c00d0022))) (q (q (w 0x4405480ab000a 0x2401d81d4802b 0x1c00a808700a6 0x400181870022) (w 0xd408884d0800f 0x1a407f84ab0146 0xbdc0008007011a 0x3400880a90156)) (q (w 0x42c01680108003 0x131c2db800780a6 0xbdc05580a90002 0x16da000c00d0022) (w 0xf400980098d2a 0xbdc26380070022 0x138c0e34013801a 0x440098085032e))))) (q (q (q (q (w 0x131c003853d0002 0x4e006800305ee 0x4c02887090011 0x4417b84c7000e) (w 0x40e34009801a 0x14f400980510462 0xbdc26380070022 0x54c0044015801a)) (q (w 0xbdc2638013002a 0x3c05b4009801a 0x3e0088129000e 0x8ec253825302d9) (w 0x18420b83b90582 0x141f6811b0012 0x4ac09480070086 0x44016800f0022))) (q (q (w 0x2e4160801c801f 0x400880610166 0x3417b84d10012 0x7c02384d28013) (w 0xc4404782690012 0x2cc0698005099a 0x3400882f700c2 0x46c0008003030e)) (q (w 0x76c0694005801e 0x4400682f7038a 0x3400287570002 0x155c0ed80268013) (w 0x5f401e84a70016 0x4400281c7038a 0x1600480070002 0x6640ca800700b1)))) (q (q (w 0x40088003000a 0xbdc04d81c2800f 0x6540008011001a 0x34c0038003000a) (w 0x600682f7000e 0x2ec01b8337007d 0xd5400880d10c06 0x680cd0002)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h31 h40 h55 h59 h61 h79 h84 h90 h95 h111 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s1871869 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1646,Z3830,(R (R u1 Z18 1) u2 2)⟩,⟨(R u79 Z544 79),(R u98 Z2158 98),(R Z3952 u112 112),(R u79 Z544 79)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2697 u84 84),Z4052,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1277,(R (R Z3198 u61 61) u64 64),(R Z4137 u112 112),Z1277⟩⟩,⟨⟨(R u65 Z126 65),(R u34 (R Z1729 u2 2) 34),Z3881,(R u65 Z126 65)⟩,⟨(R Z639 u15 15),(R (R Z2270 u107 107) u112 112),Z3992,(R Z639 u15 15)⟩,⟨Z1052,Z2783,(R Z4068 u107 107),Z1052⟩,⟨(R (R Z1392 u95 95) u123 123),Z3390,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1794 u103 103) u107 107),Z3913,(R u65 Z239 65)⟩,⟨(R u111 (R u79 Z759 79) 111),Z2499,Z4020,(R u111 (R u79 Z759 79) 111)⟩,⟨(R u82 Z1109 82),(R (R Z2934 u59 59) u61 61),(R Z4085 u112 112),(R u82 Z1109 82)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3682,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z443 65),(R u40 Z2013 40),Z3934,(R u65 Z443 65)⟩,⟨(R u79 Z806 79),(R (R Z2620 u55 55) u59 59),Z4036,(R u79 Z806 79)⟩,⟨Z1199,Z3003,(R Z4108 u103 103),Z1199⟩,⟨Z1541,Z3758,Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1655 u95 95) u128 128),Z3840,(R u65 Z27 65)⟩,⟨(R Z562 u107 107),(R (R Z2191 u47 47) u59 59),Z3958,(R Z562 u107 107)⟩,⟨Z917,(R (R Z2724 u55 55) u61 61),(R Z4056 u112 112),Z917⟩,⟨(R Z1286 u90 90),(R (R Z3224 u125 125) u128 128),Z4142,(R Z1286 u90 90)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1735 98),Z3900,(R u65 Z130 65)⟩,⟨(R u79 Z656 79),(R (R Z2300 u47 47) u61 61),(R Z4000 u112 112),(R u79 Z656 79)⟩,⟨Z1063,Z2802,Z4072,Z1063⟩,⟨Z1426,Z3488,Z1426,Z1426⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z1839 98),Z3921,(R u79 Z328 79)⟩,⟨(R u111 (R u79 Z768 79) 111),Z2538,(R Z4024 u109 109),(R u111 (R u79 Z768 79) 111)⟩,⟨(R u82 Z1120 82),(R (R Z2960 u123 123) u125 125),Z4092,(R u82 Z1120 82)⟩,⟨Z1500,Z3716,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z450 65),(R u40 Z2019 40),Z3939,(R u65 Z450 65)⟩,⟨Z815,(R (R Z2645 u119 119) u123 123),(R Z4040 u109 109),Z815⟩,⟨Z1216,(R Z3017 u90 90),(R (R Z4115 u107 107) u112 112),Z1216⟩,⟨(R Z1551 u90 90),Z3763,(R Z1551 u90 90),(R Z1551 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u34 (R u1 Z1663 1) 34),Z3859,(R u65 Z31 65)⟩,⟨Z612,Z2223,Z3983,Z612⟩,⟨Z963,(R (R Z2750 u119 119) u125 125),Z4060,Z963⟩,⟨Z1344,Z3317,Z4150,Z1344⟩⟩,⟨⟨Z194,(R u98 Z1740 98),Z3904,Z194⟩,⟨Z694,Z2332,Z4008,Z694⟩,⟨Z1070,(R (R (R Z2906 u104 104) u119 119) u128 128),Z4076,Z1070⟩,⟨(R (R Z1442 u84 84) u90 90),Z3559,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩⟩,⟨⟨(R u79 Z340 79),Z1854,Z3925,(R u79 Z340 79)⟩,⟨Z790,(R u98 (R u82 Z2577 82) 98),Z4028,Z790⟩,⟨Z1161,Z2965,Z4096,Z1161⟩,⟨Z1516,Z3722,Z1516,Z1516⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z2064,Z3944,(R (R Z510 u66 66) u90 90)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2655,Z4044,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1223,(R (R Z3096 u59 59) u64 64),(R (R Z4124 u109 109) u112 112),Z1223⟩,⟨(R u63 (R u31 Z1562 31) 63),Z3786,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 (R u65 Z1689 65) 98),Z3873,(R u1 Z99 1)⟩,⟨Z616,Z2230,Z3987,Z616⟩,⟨(R u18 Z985 18),Z2767,Z4064,(R u18 Z985 18)⟩,⟨Z1375,Z3333,Z4163,Z1375⟩⟩,⟨⟨(R u65 Z231 65),Z1751,(R Z3908 u109 109),(R u65 Z231 65)⟩,⟨(R u79 Z752 79),(R (R Z2377 u109 109) u112 112),Z4016,(R u79 Z752 79)⟩,⟨(R u18 Z1083 18),(R (R Z2911 u104 104) u128 128),(R Z4080 u103 103),(R u18 Z1083 18)⟩,⟨Z1478,Z3620,Z1478,Z1478⟩⟩,⟨⟨Z406,(R u40 (R u34 Z1917 34) 40),(R Z3929 u107 107),Z406⟩,⟨Z796,Z2594,Z4032,Z796⟩,⟨(R (R Z1179 u95 95) u119 119),Z2972,(R (R Z4103 u103 103) u107 107),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1534,Z3738,Z1534,Z1534⟩⟩,⟨⟨Z522,(R (R Z2112 u107 107) u109 109),Z3948,Z522⟩,⟨(R u82 (R u65 Z859 65) 82),Z2678,Z4048,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1235,(R (R Z3120 u123 123) u128 128),(R Z4132 u109 109),Z1235⟩,⟨Z1606,Z3806,Z1606,Z1606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1649,Z3833,(R u65 Z24 65)⟩,⟨Z546,(R u98 Z2160 98),Z3954,Z546⟩,⟨(R u82 Z902 82),(R Z2699 u84 84),(R Z4053 u103 103),(R u82 Z902 82)⟩,⟨Z1280,(R (R Z3199 u61 61) u64 64),(R Z4138 u112 112),Z1280⟩⟩,⟨⟨(R u65 Z127 65),(R u98 Z1730 98),Z3895,(R u65 Z127 65)⟩,⟨(R u79 Z645 79),(R (R Z2271 u107 107) u112 112),(R Z3994 u103 103),(R u79 Z645 79)⟩,⟨Z1053,Z2788,(R Z4069 u109 109),Z1053⟩,⟨(R (R Z1393 u95 95) u123 123),Z3445,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z300,(R u98 Z1827 98),Z3914,Z300⟩,⟨(R u79 Z761 79),Z2512,Z4021,(R u79 Z761 79)⟩,⟨(R u82 Z1113 82),(R (R Z2935 u59 59) u61 61),(R Z4086 u112 112),(R u82 Z1113 82)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3683,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z446 65),(R u40 Z2014 40),Z3935,(R u65 Z446 65)⟩,⟨(R u79 Z808 79),Z2624,Z4037,(R u79 Z808 79)⟩,⟨Z1210,(R Z3013 u90 90),(R Z4110 u103 103),Z1210⟩,⟨Z1542,Z3759,Z1542,Z1542⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1656 u95 95) u128 128),Z3841,(R u65 Z28 65)⟩,⟨Z565,(R (R Z2193 u47 47) u59 59),Z3960,Z565⟩,⟨Z960,(R (R Z2726 u55 55) u61 61),Z4057,Z960⟩,⟨(R u18 Z1290 18),(R (R Z3225 u125 125) u128 128),Z4144,(R u18 Z1290 18)⟩⟩,⟨⟨Z139,(R u98 Z1736 98),Z3901,Z139⟩,⟨(R u79 Z658 79),(R (R Z2302 u47 47) u61 61),Z4003,(R u79 Z658 79)⟩,⟨Z1064,Z2804,Z4073,Z1064⟩,⟨Z1427,Z3495,Z1427,Z1427⟩⟩,⟨⟨Z329,(R u98 Z1840 98),Z3922,Z329⟩,⟨(R (R u79 Z771 79) u95 95),Z2539,(R Z4025 u112 112),(R (R u79 Z771 79) u95 95)⟩,⟨Z1129,(R (R Z2961 u123 123) u125 125),Z4093,Z1129⟩,⟨Z1503,Z3718,Z1503,Z1503⟩⟩,⟨⟨(R u65 Z452 65),(R u40 Z2020 40),Z3941,(R u65 Z452 65)⟩,⟨Z817,(R (R Z2646 u119 119) u123 123),(R Z4041 u112 112),Z817⟩,⟨Z1217,Z3071,(R Z4117 u107 107),Z1217⟩,⟨(R Z1552 u90 90),Z3764,(R Z1552 u90 90),(R Z1552 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u34 (R u1 Z1666 1) 34),Z3860,(R u65 Z32 65)⟩,⟨Z613,Z2224,Z3984,Z613⟩,⟨(R Z966 u84 84),(R (R Z2752 u119 119) u125 125),Z4061,(R Z966 u84 84)⟩,⟨(R u31 Z1358 31),Z3321,Z4152,(R u31 Z1358 31)⟩⟩,⟨⟨(R u1 Z206 1),(R u98 Z1742 98),Z3905,(R u1 Z206 1)⟩,⟨Z718,Z2333,Z4010,Z718⟩,⟨Z1072,(R (R Z2907 u119 119) u128 128),Z4077,Z1072⟩,⟨(R (R Z1444 u84 84) u90 90),Z3560,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩⟩,⟨⟨(R u79 Z343 79),Z1866,Z3926,(R u79 Z343 79)⟩,⟨Z792,(R u98 (R u82 Z2583 82) 98),Z4029,Z792⟩,⟨Z1167,Z2966,Z4098,Z1167⟩,⟨Z1528,Z3733,Z1528,Z1528⟩⟩,⟨⟨Z512,Z2065,Z3945,Z512⟩,⟨(R u18 (R u1 Z836 1) 18),Z2656,Z4045,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1224,Z3112,(R Z4126 u109 109),Z1224⟩,⟨(R u63 (R u31 Z1566 31) 63),Z3789,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 (R u65 Z1692 65) 98),Z3874,(R u65 Z115 65)⟩,⟨Z617,Z2233,Z3988,Z617⟩,⟨Z1023,Z2768,Z4065,Z1023⟩,⟨Z1381,Z3335,Z1381,Z1381⟩⟩,⟨⟨(R u65 Z232 65),Z1763,(R Z3909 u112 112),(R u65 Z232 65)⟩,⟨(R u111 (R u79 Z754 79) 111),(R u40 Z2446 40),Z4017,(R u111 (R u79 Z754 79) 111)⟩,⟨(R u82 Z1103 82),Z2912,(R Z4081 u107 107),(R u82 Z1103 82)⟩,⟨Z1479,Z3632,Z1479,Z1479⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1937 98),(R Z3930 u109 109),(R u1 Z420 1)⟩,⟨Z797,(R (R Z2615 u55 55) u59 59),Z4033,Z797⟩,⟨(R (R Z1180 u95 95) u119 119),Z2977,(R (R Z4104 u103 103) u109 109),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1535,Z3739,Z1535,Z1535⟩⟩,⟨⟨(R u79 Z539 79),(R u98 Z2145 98),(R Z3949 u103 103),(R u79 Z539 79)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2679,Z4049,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1256,(R Z3121 u123 123),(R Z4134 u112 112),Z1256⟩,⟨(R Z1632 u64 64),Z3808,(R Z1632 u64 64),(R Z1632 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1653 u95 95),Z3835,(R u65 Z25 65)⟩,⟨(R u79 Z550 79),(R u98 Z2161 98),Z3955,(R u79 Z550 79)⟩,⟨(R u82 Z912 82),Z2700,(R Z4054 u107 107),(R u82 Z912 82)⟩,⟨(R Z1282 u90 90),(R (R Z3200 u61 61) u64 64),(R Z4139 u112 112),(R Z1282 u90 90)⟩⟩,⟨⟨(R u65 Z128 65),(R u98 Z1731 98),Z3896,(R u65 Z128 65)⟩,⟨(R u79 Z646 79),(R (R Z2297 u47 47) u61 61),(R Z3996 u107 107),(R u79 Z646 79)⟩,⟨Z1057,Z2794,(R Z4070 u112 112),Z1057⟩,⟨Z1394,Z3449,Z1394,Z1394⟩⟩,⟨⟨Z307,(R u98 Z1828 98),Z3915,Z307⟩,⟨(R u111 (R u79 Z763 79) 111),Z2525,(R Z4022 u103 103),(R u111 (R u79 Z763 79) 111)⟩,⟨(R u82 Z1115 82),(R (R Z2938 u59 59) u61 61),Z4089,(R u82 Z1115 82)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3684,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z447 65),(R u40 Z2016 40),Z3936,(R u65 Z447 65)⟩,⟨(R u79 Z809 79),(R (R Z2641 u119 119) u123 123),(R Z4038 u103 103),(R u79 Z809 79)⟩,⟨Z1211,(R Z3015 u90 90),(R Z4111 u103 103),Z1211⟩,⟨(R Z1548 u90 90),Z3760,(R Z1548 u90 90),(R Z1548 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1657 u95 95) u128 128),Z3854,(R u65 Z29 65)⟩,⟨Z569,(R (R Z2195 u47 47) u59 59),Z3981,Z569⟩,⟨Z961,(R (R Z2747 u119 119) u125 125),Z4058,Z961⟩,⟨(R u18 Z1297 18),(R (R Z3226 u125 125) u128 128),Z4146,(R u18 Z1297 18)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u98 Z1737 98),Z3902,(R (R Z190 u66 66) u84 84)⟩,⟨(R Z669 u109 109),Z2329,Z4004,(R Z669 u109 109)⟩,⟨Z1065,Z2805,Z4074,Z1065⟩,⟨Z1430,Z3517,Z1430,Z1430⟩⟩,⟨⟨(R u79 Z331 79),(R u98 Z1841 98),Z3923,(R u79 Z331 79)⟩,⟨Z777,(R u34 (R u18 Z2551 18) 34),Z4026,Z777⟩,⟨Z1156,(R Z2962 u123 123),Z4094,Z1156⟩,⟨Z1504,Z3719,Z1504,Z1504⟩⟩,⟨⟨Z460,(R u40 Z2021 40),Z3942,Z460⟩,⟨(R Z829 u112 112),Z2647,Z4042,(R Z829 u112 112)⟩,⟨Z1218,(R (R Z3093 u59 59) u64 64),(R Z4119 u107 107),Z1218⟩,⟨(R u63 (R u31 Z1557 31) 63),Z3765,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u34 (R u1 Z1668 1) 34),Z3861,(R (R u65 Z34 65) u66 66)⟩,⟨Z614,Z2228,Z3985,Z614⟩,⟨(R Z967 u84 84),Z2753,Z4062,(R Z967 u84 84)⟩,⟨Z1369,Z3323,Z4153,Z1369⟩⟩,⟨⟨(R u1 Z211 1),(R u98 (R Z1745 u66 66) 98),(R Z3906 u103 103),(R u1 Z211 1)⟩,⟨Z721,Z2339,Z4012,Z721⟩,⟨Z1074,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4078,Z1074⟩,⟨(R (R Z1446 u84 84) u90 90),Z3613,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩⟩,⟨⟨(R Z402 u104 104),Z1867,Z3927,(R Z402 u104 104)⟩,⟨Z793,(R u98 (R u82 Z2586 82) 98),Z4030,Z793⟩,⟨(R Z1176 u95 95),Z2968,Z4100,(R Z1176 u95 95)⟩,⟨Z1529,Z3735,Z1529,Z1529⟩⟩,⟨⟨Z516,Z2076,Z3946,Z516⟩,⟨(R u18 (R u1 Z838 1) 18),Z2664,Z4046,(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1231 u84 84),(R (R Z3118 u123 123) u128 128),(R Z4127 u109 109),(R Z1231 u84 84)⟩,⟨(R u63 (R u31 Z1568 31) 63),Z3791,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 (R u65 Z1694 65) 98),Z3875,(R u65 Z117 65)⟩,⟨Z618,Z2242,Z3990,Z618⟩,⟨Z1044,Z2781,Z4066,Z1044⟩,⟨(R (R Z1389 u95 95) u123 123),Z3339,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z237 65),Z1764,Z3911,(R u65 Z237 65)⟩,⟨(R u79 Z755 79),(R (R Z2458 u47 47) u64 64),Z4018,(R u79 Z755 79)⟩,⟨(R u82 Z1107 82),Z2920,(R Z4082 u107 107),(R u82 Z1107 82)⟩,⟨Z1481,Z3639,Z1481,Z1481⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1948 98),(R Z3931 u112 112),(R u65 Z434 65)⟩,⟨(R u79 Z804 79),(R (R Z2616 u55 55) u59 59),Z4034,(R u79 Z804 79)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2978,(R (R Z4105 u103 103) u112 112),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1536,Z3741,Z1536,Z1536⟩⟩,⟨⟨Z541,(R u98 Z2151 98),(R Z3950 u107 107),Z541⟩,⟨(R u82 (R u65 Z864 65) 82),Z2690,Z4050,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1273,(R (R Z3122 u123 123) u128 128),(R Z4135 u112 112),Z1273⟩,⟨Z1643,Z3809,Z1643,Z1643⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1654 u95 95) u128 128),Z3837,(R u65 Z26 65)⟩,⟨(R u79 Z555 79),(R u98 Z2163 98),Z3956,(R u79 Z555 79)⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90),(R (R Z2721 u55 55) u61 61),(R Z4055 u109 109),(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90)⟩,⟨(R Z1285 u90 90),(R (R Z3201 u61 61) u64 64),(R Z4140 u112 112),(R Z1285 u90 90)⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1732 98),Z3899,(R u65 Z129 65)⟩,⟨(R u79 Z647 79),(R (R Z2299 u47 47) u61 61),(R Z3998 u109 109),(R u79 Z647 79)⟩,⟨Z1058,Z2795,Z4071,Z1058⟩,⟨Z1413,Z3458,Z1413,Z1413⟩⟩,⟨⟨(R Z321 u15 15),(R u98 Z1829 98),Z3918,(R Z321 u15 15)⟩,⟨(R u111 (R u79 Z765 79) 111),Z2537,(R Z4023 u107 107),(R u111 (R u79 Z765 79) 111)⟩,⟨(R u82 Z1119 82),(R (R Z2959 u123 123) u125 125),Z4090,(R u82 Z1119 82)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3686,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z449 65),(R u40 Z2017 40),Z3938,(R u65 Z449 65)⟩,⟨(R u79 Z811 79),(R (R Z2642 u119 119) u123 123),(R Z4039 u107 107),(R u79 Z811 79)⟩,⟨Z1212,(R Z3016 u90 90),(R Z4112 u103 103),Z1212⟩,⟨(R Z1549 u90 90),Z3762,(R Z1549 u90 90),(R Z1549 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1659,Z3858,(R u65 Z30 65)⟩,⟨Z608,(R (R Z2196 u47 47) u59 59),Z3982,Z608⟩,⟨Z962,(R (R Z2748 u119 119) u125 125),Z4059,Z962⟩,⟨Z1341,(R (R Z3227 u125 125) u128 128),Z4148,Z1341⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u98 Z1739 98),Z3903,(R (R Z191 u66 66) u84 84)⟩,⟨Z671,Z2330,Z4006,Z671⟩,⟨Z1069,Z2898,Z4075,Z1069⟩,⟨Z1439,Z3553,Z1439,Z1439⟩⟩,⟨⟨(R u79 Z334 79),Z1852,Z3924,(R u79 Z334 79)⟩,⟨Z789,(R u34 (R u18 Z2557 18) 34),Z4027,Z789⟩,⟨Z1158,(R (R Z2964 u123 123) u125 125),Z4095,Z1158⟩,⟨Z1510,Z3721,Z1510,Z1510⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R u40 Z2031 40),Z3943,(R (R Z509 u66 66) u90 90)⟩,⟨Z830,Z2652,Z4043,Z830⟩,⟨Z1222,(R (R Z3094 u59 59) u64 64),(R Z4122 u107 107),Z1222⟩,⟨(R u63 (R u31 Z1560 31) 63),Z3784,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩⟩⟩,⟨⟨⟨Z88,(R u34 (R u1 Z1669 1) 34),Z3866,Z88⟩,⟨Z615,Z2229,Z3986,Z615⟩,⟨(R u18 Z972 18),Z2755,Z4063,(R u18 Z972 18)⟩,⟨Z1370,Z3325,Z4162,Z1370⟩⟩,⟨⟨(R u65 Z226 65),Z1746,(R Z3907 u107 107),(R u65 Z226 65)⟩,⟨(R u79 Z751 79),Z2345,Z4014,(R u79 Z751 79)⟩,⟨Z1076,(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z4079 u103 103),Z1076⟩,⟨Z1447,Z3619,Z1447,Z1447⟩⟩,⟨⟨(R Z403 u104 104),(R (R Z1900 u103 103) u109 109),(R Z3928 u103 103),(R Z403 u104 104)⟩,⟨Z795,(R u98 (R u82 Z2587 82) 98),Z4031,Z795⟩,⟨(R (R Z1177 u95 95) u119 119),Z2971,Z4102,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1530,Z3737,Z1530,Z1530⟩⟩,⟨⟨Z521,Z2077,Z3947,Z521⟩,⟨(R u18 (R u1 Z840 1) 18),Z2665,Z4047,(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1234 u84 84),(R (R Z3119 u123 123) u128 128),(R Z4129 u109 109),(R Z1234 u84 84)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z3801,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 (R u65 Z1695 65) 98),Z3876,(R u65 Z125 65)⟩,⟨Z625,Z2265,Z3991,Z625⟩,⟨Z1051,Z2782,(R Z4067 u103 103),Z1051⟩,⟨(R (R Z1390 u95 95) u123 123),Z3341,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1793 u103 103) u107 107),Z3912,(R u65 Z238 65)⟩,⟨(R u111 (R u79 Z757 79) 111),Z2488,Z4019,(R u111 (R u79 Z757 79) 111)⟩,⟨(R u82 Z1108 82),(R (R Z2933 u59 59) u61 61),(R Z4084 u109 109),(R u82 Z1108 82)⟩,⟨Z1490,Z3641,Z1490,Z1490⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1984 u47 47) u55 55),Z3933,(R u65 Z440 65)⟩,⟨(R u79 Z805 79),(R (R Z2619 u55 55) u59 59),Z4035,(R u79 Z805 79)⟩,⟨Z1182,Z2992,(R Z4107 u103 103),Z1182⟩,⟨Z1540,Z3756,Z1540,Z1540⟩⟩,⟨⟨(R u79 Z543 79),(R u98 Z2157 98),(R Z3951 u109 109),(R u79 Z543 79)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2696 u84 84),Z4051,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1274,Z3177,(R Z4136 u112 112),Z1274⟩,⟨Z1644,Z3823,Z1644,Z1644⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
