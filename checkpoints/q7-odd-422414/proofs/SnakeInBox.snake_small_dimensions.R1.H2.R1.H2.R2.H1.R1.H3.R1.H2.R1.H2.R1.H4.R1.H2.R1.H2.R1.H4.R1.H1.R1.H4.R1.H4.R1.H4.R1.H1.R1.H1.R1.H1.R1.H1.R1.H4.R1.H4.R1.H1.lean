import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (lf 155655) (lf 16308920467) (lf 139103322218653) (lf 3473779)) (node (lf 44533509398541) (lf 11658630518499183001628) (lf 129207784521898) (lf 131951865233436)) (node (lf 14698127515) (lf 7181393995) (lf 1990839) (lf 131953610063926)) (node (lf 15637881001) (lf 16443482325) (lf 3277107) (lf 136355548954736))) (node (node (lf 79187223900077411688054791) (lf 31339772796951) (lf 63229100089443) (lf 3473789)) (node (lf 12013756563) (lf 532527) (lf 9298240007368016167116) (lf 15435874334)) (node (lf 2080563215) (lf 14832771277) (lf 68726792364093) (lf 14631329882)) (node (lf 7315234829) (lf 66526963769417) (lf 3440975) (lf 7315234829))) (node (node (lf 5033385995) (lf 66524279119897) (lf 1612345848116297766) (lf 128652524994576)) (node (lf 47832447000599) (lf 1663171) (lf 132506722107568) (lf 1876131)) (node (lf 1466531) (lf 62128917192777) (lf 3482023) (lf 138552827412566)) (node (lf 96768768688294) (lf 9150562459341049888920) (lf 3408225) (lf 96768768688294))) (node (node (lf 17043571204107) (lf 136902151184553) (lf 132506789404873) (lf 131951596797976)) (node (lf 31337759301641) (lf 6912794631) (lf 68727329415221) (lf 126455514972206)) (node (lf 100616656707719) (lf 120410819158163) (lf 3440927) (lf 138553498501216)) (node (lf 132504104607919) (lf 68725718605853) (lf 3391851) (lf 132504104607919)))) (node (node (node (lf 1335431) (lf 7852236853) (lf 9298154428528259072156) (lf 3408249)) (node (lf 9731956877) (lf 16980123837) (lf 68726792478797) (lf 286750)) (node (lf 1286173) (lf 981896882577490058) (lf 1117025763931635894) (lf 13087801408)) (node (lf 11745468587) (lf 1540279456911376406) (lf 3309885) (lf 138555109113976))) (node (node (lf 10134610055) (lf 101717107957927) (lf 8929260084949279064226) (lf 85771570872336)) (node (lf 15944596496403) (lf 385055) (lf 9298240007367613317292) (lf 16643981342)) (node (lf 15101075613) (lf 5033746447) (lf 1711436585126035516) (lf 15705071722)) (node (lf 15906218155) (lf 123709622509781) (lf 3342675) (lf 15906218155))) (node (node (lf 11476787339) (lf 94298575369917379513745432) (lf 15504007335) (lf 138548129792016)) (node (lf 118207768879251) (lf 1679555) (lf 1666395641519816754) (lf 16241680498)) (node (lf 1417379) (lf 132505178579089) (lf 3457297) (lf 126458467762266)) (node (lf 1450033) (lf 1558296054712582170) (lf 3514795) (lf 1450033))) (node (node (lf 3154255887) (lf 12685041819) (lf 8855486620552901755048) (lf 10469228572)) (node (lf 10330573028832560988180) (lf 4899528713) (lf 139104664576181) (lf 136351119769646)) (node (lf 127005338427527) (lf 8929206032956583854226) (lf 3195173) (lf 16242221170)) (node (lf 106114751733905) (lf 68725718491165) (lf 3539307) (lf 106114751733905)))) (node (node (node (lf 1597579) (lf 16443154611) (lf 193520556802128) (lf 3506553)) (node (lf 1812127763) (lf 16980091053) (lf 139104396091627) (lf 12885426206)) (node (lf 51131384569869) (lf 7315497035) (lf 1693419988130267192) (lf 126456722931776)) (node (lf 15772016811) (lf 972895731106496662) (lf 3178821) (lf 15772016811))) (node (node (lf 1122313) (lf 12282388647) (lf 893029) (lf 100065222246416)) (node (lf 954862087250813074) (lf 12953559225) (lf 1657386792527724592) (lf 12214255651)) (node (lf 105563586494608) (lf 183623408467982) (lf 139104597278908) (lf 16913031292)) (node (lf 8707709976289488486540) (lf 136904298930391) (lf 3473751) (lf 8707709976289488486540))) (node (node (lf 13624500363) (lf 106115288719529) (lf 62129454243913) (lf 100065759117336)) (node (lf 118209782145171) (lf 1876173) (lf 16443662547) (lf 105564793733166)) (node (lf 1482925) (lf 1080978823225868432) (lf 3473689) (lf 136354072559706)) (node (lf 62126769446929) (lf 120960977617098) (lf 3408231) (lf 62126769446929))) (node (node (lf 96216999387275) (lf 12617924778) (lf 1630362445917470794) (lf 105563585773596)) (node (lf 1269787) (lf 14564270279) (lf 9298276040563618513076) (lf 13087719478)) (node (lf 3288670247) (lf 7852499029) (lf 3326245) (lf 131956831289446)) (node (lf 8855301943827363070096) (lf 139103053766869) (lf 3441009) (lf 8855301943827363070096)))) (node (node (node (lf 1105927) (lf 16443154581) (lf 15101305041) (lf 3375485)) (node (lf 12013707411) (lf 106115557073053) (lf 139104396091597) (lf 14630469662)) (node (lf 14832345243) (lf 14027432139) (lf 1121530463204868280) (lf 136352327729216)) (node (lf 1417261) (lf 66526426882073) (lf 3375433) (lf 1417261))) (node (node (lf 900812294115631238) (lf 31339772813337) (lf 2007269) (lf 119856431841296)) (node (lf 17044108140551) (lf 581699) (lf 132506789224625) (lf 14362632278)) (node (lf 417827) (lf 6510223377) (lf 3293443) (lf 128657222615126)) (node (lf 97318524510375) (lf 123709622493337) (lf 3391835) (lf 97318524510375))) (node (node (lf 774704907479523466) (lf 106115288703129) (lf 66528037642313) (lf 123155503644696)) (node (lf 963870386017198214) (lf 5839069255) (lf 1099011914909499570) (lf 119858445107246)) (node (lf 88858040197222780681601030) (lf 63228026216531) (lf 3277083) (lf 128657893703776)) (node (lf 106114751783081) (lf 120410617757850) (lf 3211625) (lf 106114751783081))) (node (node (lf 26939175854093) (lf 1548349) (lf 130307900334251) (lf 123155772080156)) (node (lf 50029725442059) (lf 15638077641) (lf 2040023) (lf 12214640694)) (node (lf 12416524455) (lf 14295916693) (lf 3391789) (lf 131957099724906)) (node (lf 12282405043) (lf 139103053766813) (lf 3539313) (lf 12282405043))))) (node (node (node (node (lf 9518817198302440800262) (lf 8929043885775664726162) (lf 139103053717661) (lf 3539315)) (node (lf 10035389073414974177288) (lf 12953559221) (lf 1941613) (lf 133051376877596)) (node (lf 14698111123) (lf 7181262859) (lf 1892567) (lf 133053121708086)) (node (lf 8560118009301034123400) (lf 1761367) (lf 3211577) (lf 138554572243056))) (node (node (lf 9597689991) (lf 3825655847) (lf 106993846205060452603936802) (lf 3506557)) (node (lf 14161240211) (lf 532511) (lf 9298240007368016167084) (lf 15704342558)) (node (lf 1288046537603203086) (lf 15906513101) (lf 1711436585663037532) (lf 15033983072)) (node (lf 90673421238059478307651596) (lf 53332287234073) (lf 3457359) (lf 90673421238059478307651596))) (node (node (lf 5033517067) (lf 66524816023593) (lf 1612345848116068390) (lf 131951059927056)) (node (lf 47830836371475) (lf 1728707) (lf 1990771) (lf 15436374118)) (node (lf 1859747) (lf 62127843385361) (lf 3547567) (lf 123159932829786)) (node (lf 96768768688270) (lf 9150593986187708924056) (lf 3440993) (lf 96768768688270))) (node (node (lf 1140973579) (lf 9150418326558640242840) (lf 132506789404841) (lf 133051108442136)) (node (lf 48929945346057) (lf 1646665) (lf 68727597867093) (lf 128654538260526)) (node (lf 127005875314855) (lf 133605361377491) (lf 3473695) (lf 15436914790)) (node (lf 132503030849681) (lf 68725987057741) (lf 3441003) (lf 132503030849681)))) (node (node (node (lf 1597575) (lf 12416622771) (lf 1843297) (lf 3424633)) (node (lf 14026940559) (lf 12685058205) (lf 68726792478765) (lf 1335326)) (node (lf 15944730714125) (lf 1053954476615417994) (lf 2039929) (lf 117660629778496)) (node (lf 11611234443) (lf 1540278906820018198) (lf 3350935) (lf 11611234443))) (node (node (lf 11208351879) (lf 12416639155) (lf 8929278099347788546210) (lf 9663922192)) (node (lf 29139004497941) (lf 1581121) (lf 1974385) (lf 16912449566)) (node (lf 12953264273) (lf 183623811153990) (lf 139104664527069) (lf 16107724912)) (node (lf 12685025453) (lf 136903762043093) (lf 3359063) (lf 12685025453))) (node (node (lf 13624270987) (lf 106115288719541) (lf 1044962122311188646) (lf 10200793112)) (node (lf 100615582834823) (lf 1679561) (lf 1666395641519685682) (lf 16644333688)) (node (lf 1417385) (lf 132506252353737) (lf 3490065) (lf 128657491050586)) (node (lf 62125695688721) (lf 1558295504352788506) (lf 3539297) (lf 62125695688721))) (node (node (lf 2080497675) (lf 12684976283) (lf 9150634525732254580904) (lf 10940022812)) (node (lf 10330573028832560988168) (lf 5973352521) (lf 139104933028021) (lf 138550143057966)) (node (lf 8486285992611741450374) (lf 1744981) (lf 3227941) (lf 16644874360)) (node (lf 132504104607913) (lf 123709890978005) (lf 3285391) (lf 132504104607913)))) (node (node (node (lf 1335443) (lf 12685090997) (lf 193520556769360) (lf 3539321)) (node (lf 5570224147) (lf 16980091037) (lf 132507057873101) (lf 548894)) (node (lf 10478164998020038606868) (lf 5167996941) (lf 1693419988130136120) (lf 128655746220096)) (node (lf 129204361715851) (lf 1777753) (lf 3260741) (lf 129204361715851))) (node (node (lf 13745036271623) (lf 12282290327) (lf 1876195) (lf 105562780467216)) (node (lf 1237015) (lf 12953559217) (lf 1657386792259289136) (lf 12215148598)) (node (lf 123155772539024) (lf 1712209) (lf 139104060407996) (lf 123159664394326)) (node (lf 1433647) (lf 136903762043081) (lf 3490135) (lf 1433647))) (node (node (lf 15944059559947) (lf 106115288719513) (lf 62129454243881) (lf 105563317338136)) (node (lf 819738705199775878) (lf 1876181) (lf 16443662515) (lf 11677491246)) (node (lf 1876141) (lf 1728595) (lf 3490073) (lf 138553095848026)) (node (lf 91880723694654925561987088) (lf 120960977617050) (lf 3424615) (lf 91880723694654925561987088))) (node (node (lf 96216999387271) (lf 12617924762) (lf 1630362445917470762) (lf 13087506460)) (node (lf 17044376608779) (lf 15638012103) (lf 9150688575524852891828) (lf 117659958689846)) (node (lf 3825606697) (lf 14564368595) (lf 3211559) (lf 133056342933606)) (node (lf 1466419) (lf 121510733455517) (lf 3457393) (lf 1466419)))) (node (node (node (lf 1543626759) (lf 9002857885867424759956) (lf 15101272273) (lf 3391869)) (node (lf 10403111059) (lf 139101174472877) (lf 139104396091565) (lf 15033171998)) (node (lf 8117414155484147122316) (lf 14832738507) (lf 2072701) (lf 138551351017536)) (node (lf 3288703019) (lf 66526963769429) (lf 3342667) (lf 3288703019))) (node (node (lf 1812045835) (lf 31339772715033) (lf 1892455) (lf 123154966773776)) (node (lf 30238650343447) (lf 614467) (lf 132506990739664) (lf 14630469667)) (node (lf 811043) (lf 7583965201) (lf 3326211) (lf 131955757547606)) (node (lf 97318524510351) (lf 136903762026649) (lf 3440987) (lf 97318524510351))) (node (node (lf 918828891648401546) (lf 136902151184565) (lf 66528037642281) (lf 15369175064)) (node (lf 963870385950048390) (lf 6912811079) (lf 2007157) (lf 123156980039726)) (node (lf 100617059377319) (lf 63227757748243) (lf 3490077) (lf 131956428636256)) (node (lf 97318524493969) (lf 1810525) (lf 3309929) (lf 97318524493969))) (node (node (lf 26939175854089) (lf 68723839311901) (lf 129758144512202) (lf 15369207836)) (node (lf 10404368998033136959498) (lf 15638143177) (lf 2039991) (lf 15369420854)) (node (lf 15637749927) (lf 14832836821) (lf 3522863) (lf 136355146301546)) (node (lf 16308936883) (lf 139103322218709) (lf 3359091) (lf 16308936883))))) (node (node (node (node (lf 1138823) (lf 1482805) (lf 139103053652125) (lf 3252619)) (node (lf 10035389090457605750796) (lf 12953559213) (lf 68727060930667) (lf 136349911810076)) (node (lf 14698111115) (lf 99740291233316286277107722) (lf 1892535) (lf 136351656640566)) (node (lf 1400875) (lf 1540279456911474758) (lf 3244349) (lf 136355683172466))) (node (node (lf 11208302727) (lf 3825655831) (lf 133606435250403) (lf 3539325)) (node (lf 14161436819) (lf 450607) (lf 8855504637150434525356) (lf 16107044894)) (node (lf 12953297049) (lf 15906611405) (lf 1711436585663037500) (lf 1876163)) (node (lf 11879686315) (lf 66526963769369) (lf 3490127) (lf 11879686315))) (node (node (lf 13624254603) (lf 66524816023577) (lf 1612345298024710182) (lf 133050571571216)) (node (lf 47832447049751) (lf 1859779) (lf 64329148555347) (lf 15704809578)) (node (lf 10773348927599370633250) (lf 62128917192721) (lf 3383707) (lf 14630559834)) (node (lf 96768768655502) (lf 1794139) (lf 3473761) (lf 96768768655502))) (node (node (lf 1140973575) (lf 9150449853405299277976) (lf 136905372803241) (lf 136349643374616)) (node (lf 10330428896601853558792) (lf 5973286983) (lf 68727597867061) (lf 131953073193006)) (node (lf 100617059360903) (lf 8043744303020015894674) (lf 3522847) (lf 15705350250)) (node (lf 106114751766673) (lf 68725987057693) (lf 3457387) (lf 106114751766673)))) (node (node (node (lf 1204363) (lf 12685058227) (lf 1585320401323098192) (lf 3449251)) (node (lf 7674638247921714299016) (lf 16980091061) (lf 68727060930637) (lf 11677319198)) (node (lf 51131384569883) (lf 1053962173196812426) (lf 66528306077785) (lf 119859653066816)) (node (lf 15772000427) (lf 14564384979) (lf 3375425) (lf 15772000427))) (node (node (lf 13355835527) (lf 101717107859607) (lf 827491) (lf 10939924496)) (node (lf 46731190542357) (lf 4362543153) (lf 1657386792527921232) (lf 11677319203)) (node (lf 15101075609) (lf 183623811153934) (lf 139104597410012) (lf 16241942642)) (node (lf 15906250925) (lf 119311441764505) (lf 3408215) (lf 15906250925))) (node (node (lf 11476885643) (lf 101717107974297) (lf 1908841) (lf 10939990040)) (node (lf 118207768879239) (lf 1745097) (lf 1666395090623021106) (lf 16912769148)) (node (lf 1482921) (lf 132505178546321) (lf 3522833) (lf 131956025983066)) (node (lf 62125695672337) (lf 121510733439131) (lf 3342691) (lf 62125695672337))) (node (node (lf 2080497671) (lf 12013887643) (lf 9150666052578913616040) (lf 95667980976156)) (node (lf 10330573028832560971784) (lf 7047159881) (lf 139104664330421) (lf 105565330604086)) (node (lf 8486322021408760414342) (lf 5973385299) (lf 3260709) (lf 16913309820)) (node (lf 132504104607889) (lf 123709890977997) (lf 3375473) (lf 132504104607889)))) (node (node (node (lf 1597587) (lf 16443187381) (lf 1585320401323098192) (lf 3187075)) (node (lf 5570453523) (lf 106115557138589) (lf 132507057873069) (lf 1597470)) (node (lf 10478164998020038606860) (lf 6241787981) (lf 1693419987324829752) (lf 131954281152576)) (node (lf 15771984011) (lf 66526963769431) (lf 3293509) (lf 15771984011))) (node (node (lf 22541666230281) (lf 828762948696850582) (lf 1908965) (lf 13087408144)) (node (lf 17044108140563) (lf 12953526449) (lf 132507057856721) (lf 12886237248)) (node (lf 319523) (lf 5436416017) (lf 3162371) (lf 15369683030)) (node (lf 3154468903) (lf 119311441666201) (lf 3539287) (lf 3154468903))) (node (node (lf 24740957921293) (lf 136902151184567) (lf 66527500755017) (lf 13087473688)) (node (lf 963853893275631750) (lf 1026937276964864194) (lf 16309313715) (lf 13087653934)) (node (lf 1026919682631073954) (lf 63227757764691) (lf 3522841) (lf 15369764960)) (node (lf 106114751783085) (lf 120960977551514) (lf 3457383) (lf 106114751783085))) (node (node (lf 79174434898054) (lf 12617859226) (lf 1630362445917274154) (lf 117658213859356)) (node (lf 50029859676187) (lf 13490512009) (lf 2040051) (lf 119858981978166)) (node (lf 7046832169) (lf 14832804051) (lf 3162411) (lf 136354877866086)) (node (lf 63225610002451) (lf 139103053766861) (lf 3482023) (lf 63225610002451)))) (node (node (node (lf 4764852231) (lf 1499191) (lf 123709823844560) (lf 3416479)) (node (lf 12013723795) (lf 9298023808193998979228) (lf 132507057627309) (lf 827422)) (node (lf 2080595991) (lf 15906480331) (lf 68727329366077) (lf 14362894422)) (node (lf 4094042157) (lf 53332287332377) (lf 3359055) (lf 4094042157))) (node (node (lf 1812062219) (lf 66524279136281) (lf 57731273482311) (lf 15369109520)) (node (lf 47830836387863) (lf 680003) (lf 132506990739632) (lf 14631067738)) (node (lf 1368227) (lf 62128917192781) (lf 3350935) (lf 133055269191766)) (node (lf 96218744414351) (lf 136904298930377) (lf 3318163) (lf 96218744414351))) (node (node (lf 918828892453707914) (lf 136901614280857) (lf 108807751456828358694338600) (lf 126454038577176)) (node (lf 1253401) (lf 56630687899719) (lf 68727597867123) (lf 11677769774)) (node (lf 96218610196615) (lf 102158438020455122562727954) (lf 3522845) (lf 133055940280416)) (node (lf 132503030849705) (lf 68725987057755) (lf 3342697) (lf 132503030849705))) (node (node (lf 26939175837705) (lf 68723570810909) (lf 129758144512170) (lf 126454307012636)) (node (lf 10537361555) (lf 1663051) (lf 1990887) (lf 126456051843126)) (node (lf 12416589993) (lf 16443449557) (lf 3211569) (lf 138554169589866)) (node (lf 12282388627) (lf 123709890928797) (lf 3391859) (lf 12282388627))))) (node (node (node (node (lf 1204359) (lf 4094107701) (lf 8265136760400524181660) (lf 3375481)) (node (lf 10035389090457605734408) (lf 12953559197) (lf 62129722712109) (lf 138548935098396)) (node (lf 981870491076804746) (lf 129207314784459) (lf 1761463) (lf 138550679928886)) (node (lf 10994466657705893576714) (lf 1540279456911474710) (lf 3277117) (lf 138554706460786))) (node (node (lf 13355786375) (lf 3691405351) (lf 8634112179769926238370) (lf 3383707)) (node (lf 1220629) (lf 450591) (lf 9298226494919463764140) (lf 16241279006)) (node (lf 12953297041) (lf 8707854109071898132620) (lf 1711436585662906428) (lf 15436636262)) (node (lf 12684992683) (lf 66526426767385) (lf 3539279) (lf 12684992683))) (node (node (lf 10403045515) (lf 66524279021593) (lf 15638257831) (lf 136349106503696)) (node (lf 100615582834835) (lf 11953940565911115726914) (lf 1666395641519816786) (lf 16107462768)) (node (lf 1384611) (lf 132506252353741) (lf 3408135) (lf 15369715802)) (node (lf 96218677297294) (lf 1558296054712647706) (lf 3490145) (lf 96218677297294))) (node (node (lf 2080514063) (lf 12685041835) (lf 132506789159081) (lf 138548666662936)) (node (lf 10330573011789929414664) (lf 7047028807) (lf 139104664576213) (lf 133052584837166)) (node (lf 127005875364007) (lf 8929188018558074372242) (lf 3178789) (lf 16108003440)) (node (lf 132504104607917) (lf 68725718556701) (lf 3506539) (lf 132504104607917)))) (node (node (node (lf 1335435) (lf 12148170901) (lf 193520556802136) (lf 3473785)) (node (lf 1204243) (lf 12684992669) (lf 68727060930605) (lf 12214255646)) (node (lf 51131384569877) (lf 6241755211) (lf 1693419988130267224) (lf 15369502784)) (node (lf 11745452171) (lf 14564384919) (lf 3547567) (lf 11745452171))) (node (node (lf 11208417415) (lf 12416639143) (lf 860261) (lf 95667175669776)) (node (lf 954848893111279762) (lf 1441187618913452080) (lf 1657386792527921200) (lf 11678277678)) (node (lf 15101075601) (lf 183623811121166) (lf 139104597409980) (lf 16644595832)) (node (lf 15906349229) (lf 123709622509769) (lf 3424599) (lf 15906349229))) (node (node (lf 13624369291) (lf 136901614297269) (lf 66528037642343) (lf 95667712540696)) (node (lf 118209782161559) (lf 1745101) (lf 16443662563) (lf 100067235512366)) (node (lf 1876137) (lf 132506252353681) (lf 3375385) (lf 133055537627226)) (node (lf 62125695639569) (lf 121510733373595) (lf 3359079) (lf 62125695639569))) (node (node (lf 3154370575) (lf 103366039781530) (lf 1925227) (lf 100066027552796)) (node (lf 7969822186296669536392) (lf 99135754527527676485877768) (lf 9298276040563618513108) (lf 12214362166)) (node (lf 1384489) (lf 6241853525) (lf 3309861) (lf 128658296356966)) (node (lf 8855234388183685070992) (lf 139103322218715) (lf 3408241) (lf 8855234388183685070992)))) (node (node (node (lf 873787397950750854) (lf 16443220149) (lf 15101305049) (lf 3219847)) (node (lf 10403094675) (lf 139101174472885) (lf 139104127639725) (lf 14362001438)) (node (lf 10478164998020038557708) (lf 5436448781) (lf 16712016057) (lf 133053792796736)) (node (lf 8633859947400709554314) (lf 53332287348761) (lf 3342661) (lf 8633859947400709554314))) (node (node (lf 40133852274697) (lf 1515577) (lf 1941733) (lf 117657408552976)) (node (lf 47830433718291) (lf 106115490054320) (lf 132507057856689) (lf 1597603)) (node (lf 352291) (lf 7584096337) (lf 3260675) (lf 126458199326806)) (node (lf 11142049619144025096206) (lf 136904298930389) (lf 3359067) (lf 11142049619144025096206))) (node (node (lf 42333143965709) (lf 101717107875993) (lf 66527500754985) (lf 117657945423896)) (node (lf 963870386017198226) (lf 1630279) (lf 16309182643) (lf 117659421818926)) (node (lf 1368103) (lf 63227623530515) (lf 3244315) (lf 126458870415456)) (node (lf 132503030849709) (lf 990912328639266970) (lf 3506535) (lf 132503030849709))) (node (node (lf 1187857) (lf 11946770586) (lf 1630361895557480490) (lf 119857237147676)) (node (lf 50029725442067) (lf 14564335817) (lf 2040039) (lf 123157516910646)) (node (lf 7046897705) (lf 16443416787) (lf 3309867) (lf 138553901154406)) (node (lf 11289650596080848748562) (lf 121510733389981) (lf 3506545) (lf 11289650596080848748562)))) (node (node (node (lf 4765048839) (lf 3825655859) (lf 1859683) (lf 3441021)) (node (lf 14161207443) (lf 532535) (lf 139104127393965) (lf 1875998)) (node (lf 2080595983) (lf 13758980237) (lf 68727329235005) (lf 14630469699)) (node (lf 4094009357) (lf 66526426865689) (lf 3408207) (lf 4094009357))) (node (node (lf 5033287691) (lf 66524816023605) (lf 1612345848116297798) (lf 126453501706256)) (node (lf 30238247673863) (lf 811075) (lf 132506990543024) (lf 15033720928)) (node (lf 1400995) (lf 62127843418129) (lf 3449251) (lf 136353804124246)) (node (lf 792729753094504590) (lf 136903761928345) (lf 3375457) (lf 792729753094504590))) (node (node (lf 1171471) (lf 106115288604825) (lf 136905372803303) (lf 128653061865496)) (node (lf 48929945346069) (lf 6912925767) (lf 66528306159669) (lf 15369355310)) (node (lf 127005338443943) (lf 133605361361107) (lf 3359007) (lf 136354475212896)) (node (lf 106114751783057) (lf 53332555816989) (lf 3359083) (lf 106114751783057))) (node (node (lf 44531361882121) (lf 68723570745373) (lf 129758144315562) (lf 128653330300956)) (node (lf 10537361547) (lf 7181279307) (lf 1990871) (lf 128655075131446)) (node (lf 15637815465) (lf 14564368533) (lf 3162419) (lf 133057014022256)) (node (lf 16308953267) (lf 139103322218701) (lf 3424627) (lf 16308953267))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x173a3c5c2f705a9 0x189c2af478d8c4e 0x1d5c227875e8f1f 0x1d6c1d286608f23) (w 0x183430547938f02 0x182c30685f08f2b 0xed61da82d48f2f 0x1e66150829f0d9d)) (q (w 0x182c3cdc60d0b85 0x144c3cfc4130f3b 0x1e8e227850e8f43 0x181a3c7c78f0b7d) (w 0x15042ea47a58c4e 0x1e9e31385ec8bab 0x152a2b2c5430ac9 0x6440e3454b8b92))) (q (q (w 0x1eae1a284128f53 0x1eb637682a70d21 0x173a2bfc6150afd 0x1e5c25745cf8f4e) (w 0x121422787af8a2a 0x70c025847e8f63 0x1ed612c81548f67 0x1ede30d861d0b81)) (q (w 0x1c7638e86b9002d 0x168a3dcc5c90b8d 0x17242d245a38bea 0x48c3c784108b4b) (w 0x16de31385b68f1f 0x1af400b47bb8b7e 0x16dc30c46bd8e42 0x1b3439880168e43)))) (q (q (q (w 0x1c2435a80168e63 0x1afc39180168d6b 0xb1c29e85968d7f 0xfec16a47238ae2) (w 0x97c3da43ff87fe 0xeb61d683b48f6b 0x5a1dac1670381 0xb0c1e846c18d82)) (q (w 0x18342d747bd8582 0x1f061c485610f7f 0x181c3e1c6270b55 0x157e3d3855e8f8b) (w 0x1ace37886b3002d 0x16822a1c5430af5 0xcbc1c4857b8f7e 0x1f261fa82d48f8f))) (q (q (w 0x1bdc37983950e09 0x1f363e185be8f97 0x1ed23e7c61d0c35 0xa14144876d0d9a) (w 0x1bac0ea81548fa3 0x48a3e9c76d0d9a 0x76437547c18f82 0x1ae40aa47d38fa6)) (q (w 0x50413846b98e6a 0x10e42974735827e 0x1cd43da87d5886e 0x1db436681548e6b) (w 0x96412f87350d9b 0x51429e85708e6b 0x15c62d583888a7b 0x9c22d5c29f0d1d))))) (q (q (q (q (w 0x1ed614282b7034a 0x1afa3ebc28904e5 0x7023ecc6db031e 0x64423f47db8322) (w 0x1f7e3df83888fbb 0x11f23f0c1e1056d 0x189c2ce4425884a 0xcbc3f2c5bf0fc7)) (q (w 0x1fa61a583fe8fcf 0x16b42dcc61d0b71 0x1aac3f486a48fd7 0x168c2b147e98d3e) (w 0x1fb630685a08ac7 0x71a3f7c7c70d2d 0xd643a447f182ce 0x9ec37547498ee6))) (q (q (w 0xa84346427b8cda 0xaa436847f38d22 0x110a3f9c7f30546 0x1a843528443889e) (w 0x1fd42e784b28feb 0x173e35086a5089e 0x1abe35786d5002d 0x1a8a3fac7c70e15)) (q (w 0x1aa23fbc6a70842 0x4f40b545cf8b9e 0x12f417c846a82d7 0x7640e247f9897e) (w 0x9c23fec15b0ff7 0x200614187ff83f2 0xbde17b82fb0981 0x10aa2a0c5410be5)))) (q (q (q (w 0x17ce008804f08fe 0x200e36b83950dd1 0x19e43b083e10e85 0x201631385de8cf3) (w 0x201e0a5815104c5 0x202617e835307b1 0x177a405c60d0bfd 0x189c2fd480d8f4e)) (q (w 0x203e40684728bf7 0x1452408c5fb0bd9 0x203423a48138c0e 0x14fc30f48158962) (w 0x129a29fc60b0a4e 0xb2c2534817886e 0x9ca40cc46b0ff2 0x182240dc20b0426))) (q (q (w 0x185429a481d8f9e 0x51400185670a6b 0x20861d28512903f 0x17f2411c4dd0d51) (w 0x17ec30348258c3a 0x1742414c4c9104f 0x1aaa2fec5fd0c3a 0x140439e48239046)) (q (w 0x13fc381482b8de6 0xada415c82b0a0e 0x20b60cb8285034a 0x15162a285df08e5) (w 0x13022efc7cf0bdd 0x8f4410482f83c2 0x50c21984289043 0x20ce1f285229063)))))) (q (q (q (q (q (w 0x20d6026804f0901 0x20de024804b0901 0x105620a879d0a29 0x14b23d3c7a70b39) (w 0x13e437948398922 0x13d4214483b89f6 0x1414214483d89ee 0xfc43e4483f8a02)) (q (w 0x21061be84f28f93 0x1792421c10307a5 0x6ac0e145e58bea 0x18742f04845834e) (w 0x211e1bb83668bc3 0x178a424c251056d 0x14ca2ffc5ff0c1a 0xb0c1ec484b8702))) (q (q (w 0x113c20a484d8582 0x113421f4415868a 0x2146226844a909f 0x14a2429c2890a61) (w 0xd8c1ec4855890a 0x216624284b090af 0x11aa2cec7a50b39 0x1e9625d84bf02fe)) (q (w 0xebe1d483af05a9 0xe4242dc3bd05a9 0xe6428943af875e 0x217e226818290bb) (w 0x5a430c193038d 0x1642326c6550c9a 0x14d616380030a6a 0x2b405480370066)))) (q (q (q (w 0x5a2c8c0e901d6 0xd2c16a4147828e 0x218e14282748cab 0x109a391c7230289) (w 0x17242fb44278866 0x219e1f7853090cb 0xf4a434c5310dd5 0x3aa435c3d90636)) (q (w 0x10a2436c035048e 0xc2a214c4ff0a06 0x21be1e983d1009e 0x12f2253c325094d) (w 0x1214238487183d6 0xe243e6841290e7 0x216e1db885a8f9b 0xf2232ac3470ca9))) (q (q (w 0x9c243ac30101ea 0x145243bc211042e 0x103a3cfc3a50f3e 0x171a43cc3c70f76) (w 0xcdc20845c790ca 0x16bc3cd840e90cb 0x1e6e19b84ac8b5f 0xf7c37582930cd9)) (q (w 0x189c2b8487b87ba 0xf7443d88688ae3 0x165c163462787b6 0x18742e0840e8b2f) (w 0xa9c346461b8c36 0x16ce2e485b290d3 0x140443dc8690d9d 0x21fe09687f290fb))))) (q (q (q (q (w 0x182e305860d0b75 0x1b3a306c3b10839 0x1042440c2a703fe 0xb7c1c247bb8f76) (w 0xc94191841c9107 0x221e14487f2910b 0xe1a444c44f087d 0x148a445c5c30f7e)) (q (w 0xf42446c4ad0bbe 0xb1a447c30707da 0x91432745958b2a 0x224e3ce850e9123) (w 0x1f9619687e50821 0xf623f3c7e70825 0x22043464895820a 0x11ec02883089103))) (q (q (w 0x1fb42e9489788fa 0x1fb614382728ba7 0x1fca44cc2df0655 0x1f141c2489b825e) (w 0x4bc317489d8a2a 0xcbc033862e913f 0x20c2450c333069e 0x50c2134831858a)) (q (w 0x13be21c84ee884f 0x13ca1b2c2c306c9 0x50c21544f38872 0x80e0a082028857) (w 0x65a1b4c2c306d1 0xb041844197827e 0xd9e16183668613 0x13c20b6c13d02d9)))) (q (q (q (w 0x10dc25244f18872 0xc2e160830a894b 0x11a2186c2c10619 0x10d42364469886a) (w 0x12a621b84a888db 0x128a250c4370941 0x10d423544a3886e 0xb0e161884688d7)) (q (w 0x20f2420c4391081 0x50c41f483d8286 0x10a60a18428907f 0x1fca423c2a510d1) (w 0xaec18248698556 0xc16217845c8577 0x56209cc13903ed 0xaf41ae4135826a))) (q (q (w 0x61e09b818682b3 0x1cd20fbc13b0845 0x1a543f442bd8fa2 0x108e09f882c86bb) (w 0xa0a1c1430be5 0x14ec001445d8a72 0xe29b80028a73 0x512010c5470041)) (q (w 0x15a40a245378ace 0x151e2b581448a77 0x5122b3c56d0289 0x15e40d141458ade) (w 0xb1e2c982c68347 0x68a177c59905dd 0x17d42a441a38c3a 0x154e2e485528a93))))))) (q (q (q (q (q (q (w 0x15322adc5c90ab5 0x163c2aa454d8b1e 0x15762c7855c8aab 0x14ea2b4c6150ae9) (w 0x18142a3453b8c2e 0xe2f580028a8f 0xb1a2b3c5eb0acd 0x16f422e42c78bd6)) (q (w 0x15ae2de859488bb 0x5a29cc58b0a71 0x4fc00b413d827a 0x5060a08016827f) (w 0x5a0a4c149002d 0x1b0c00b456d8d16 0x15d636480168adf 0x5a2bcc6c7002d))) (q (q (w 0x1b2c00b458b8cd6 0x164e36280168b1f 0x55200bc62d002d 0x3c0aa40098012) (w 0x4e0098154801f 0x7da0aac6b702a9 0x1b020fbc42d057e 0xb1421345958e4a)) (q (w 0x10ae219842a8b33 0x20fa2dec2c51079 0xb1421445c9858a 0x55639281548853) (w 0x15ba2b6c6950ad9 0x1cb42ba456f8e4e 0x15e639585788aeb 0x163a2c5c6730b15)))) (q (q (q (w 0x1ca42c9458f8e5e 0x5e31a80168b27 0x22620a1c04d0285 0x16e42cf45eb8602) (w 0x52c23584c08be7 0x1e942fac817035a 0x185612a86ce8c0b 0x185e00780090281)) (q (w 0x1c8a30ec3010795 0x115c39142eb85d6 0x1340cb445788aa 0x18d608382728c5b) (w 0x19ae28987c5070d 0x1baa339c28910cd 0x15ec198468b90a6 0x1ade39083c88af7))) (q (q (w 0x1b0622d84590e45 0x21d2361c0670245 0x19c19646c587c2 0x12c42ef85248d8f) (w 0x4c00486ae8d93 0xa2429946cb801e 0x1c9e1a983868e4b 0x1ca6078835307a5)) (q (w 0x149a2efc5df0959 0x202c2d0472b8f9e 0x194170832e8e5b 0x1324396832c80cb) (w 0xf1c30587a285c3 0x1742305c3590732 0x2244288472d8f9e 0x149c30f879510fe))))) (q (q (q (q (w 0x21ea13dc6d104f6 0x182c39ac6d70a0e 0x4b4346864f01ea 0x1bac26e866d04f6) (w 0xff41ed86e5089e 0x21f437383eb0db2 0x1b5436f82d507f6 0x1c841e3427b8dc2)) (q (w 0xf1c3f583868c17 0xd641cc80bd0e43 0x193c07a87350f8b 0x1a323e8c12d0d1a) (w 0x1b5c1ac83c701ea 0x1e621e3c87d0dce 0x1f4436883c70a0e 0x120c29186190b6e))) (q (q (w 0xff433683db0f4a 0x1b9c26e83eb0db2 0xb541fd86eb10fa 0x106413d86d50dbe) (w 0x141443d427b8dd2 0x304335427b84f6 0xff627d887a878f 0xa9c30a427b84f6)) (q (w 0x19ae09487f28c2b 0x14c23ccc0f50f89 0x116c39147d186ee 0x72411b82b68fd3) (w 0x1bac2598515110e 0x1f0c1f085410c0e 0x3d41c387c50b62 0x193c1cc868d017a)))) (q (q (q (w 0xd64335866d10fe 0x1b8436b844f0fe6 0xccc43d85050a0e 0x1b9c374827b083a) (w 0x4f23f5c6e510fa 0x8f41e3482d8056 0x20f628286ce878f 0x3d43e283e10d15)) (q (w 0x14fc289468b8d1a 0x19b434587f28a7f 0xdf436b864f0cd6 0xb543f583a90772) (w 0x1ba413d86d50dbe 0x176a345c87d0dce 0x141437045db8ad6 0x1e623f5c6cf0f8b))) (q (q (w 0x4a4336868d07c2 0x1e6643f864f0fe6 0x17ac3718491112d 0xb7c1c285b10b46) (w 0xccc28285c90dc2 0xe643cc86eb083a 0x1b5443d887f0c9e 0x20fe1ac83c50dbe)) (q (w 0x1cd2448c5030dc1 0x21f4373827b107e 0x11c42f285b08e6b 0xc0416f8421070a) (w 0x1414370883f86b2 0x14b424184910dc6 0x9ec43d87990dd6 0xdf41c9887d0dce)))))) (q (q (q (q (q (w 0xb5439a83a90dae 0x1ba434586d50dbe 0x226c1a8841c8a5b 0x1674195468b84f6) (w 0xbf43e282df0f46 0xcec42386cf07a2 0x1b9437486e709ba 0x167433986ea8b3b)) (q (w 0x21a4368889b0c5e 0xea41b9837d0dae 0xb5443e868b0726 0x1b6413d86d50dbe) (w 0x2f43ef459d8a5a 0xbf4195868d0b42 0x2284346467387a2 0xd4c1c285b10b46))) (q (q (w 0x1b5c1cc82df0ce6 0x21fc199864f0a0e 0x21ec28286e1083a 0xb7c03387c08ce7) (w 0x18bc34680bd0d17 0xf4c32780f11136 0xea41b983b90dae 0x141437086730726)) (q (w 0x1b7c16a859d10f6 0x1b64374827b0daa 0x1234391427b8a5a 0x122c3914373891e) (w 0x9ee1fe827a8753 0x14ca1dcc2df087d 0x202c2dd4217842e 0x14b602f832c891b)))) (q (q (q (w 0xb522cec6df0d95 0x148a201c403080a 0xbe425e45bb890a 0x7b42604673897e) (w 0xc54187832a8d97 0xfc00d85388da3 0x20f200dc32f0656 0x88626583870442)) (q (w 0x24c0ac801b0b51 0xaea00dc3850712 0x24e197832b007e 0x149a0acc53d0bb9) (w 0x13742dd42bb8c36 0x16ee14482748b53 0x9ca2eec88b081d 0x834101461b8202))) (q (q (w 0x9d236fc27704ea 0xd9a39ac19501fe 0x223c3ccc3d50146 0x1f0616783ed060e) (w 0x120423d818d0951 0xa140c682748f8b 0x20f61a5841c8fbf 0xf52423c2fd07a9)) (q (w 0x3405188698616 0xcb243ec86f06ce 0xf9420845638ac6 0xfdc1f982d49117) (w 0xfde2ed830487e7 0x176e19687a70961 0xf42447c7b70a51 0x30c1c5489786a6))))) (q (q (q (q (w 0xeac16a40c386b6 0xeec16a435b8766 0xc843c543ab877e 0x1e641e843b386f6) (w 0x13ac14685308777 0x17602e808c877f 0x9c413a80a10405 0x1b429c859a811b)) (q (w 0x30c197809300d6 0x15a40c3406b85be 0x13e41dd406d8a6e 0xb34167827a8127) (w 0xc6418d860c8187 0xee01d85348ad3 0x104229ac3591105 0xc741e8459b8b8e))) (q (q (w 0xc8416a478b864a 0x220e24d852e8f33 0x15f244cc285056d 0x125c297457d8a76) (w 0x228e1a284109143 0x1044452c5c70961 0x22a626e8526914f 0x143a455c79d081d)) (q (w 0x1e8c3f548ad903a 0x7ac2ce47eb9042 0x1e9418e85f49043 0x22be23188708beb) (w 0x104a458c20104ed 0x104a459c4ad0b8e 0xd0422c88939126 0x22de16784a4916b)))) (q (q (q (w 0xd143d585c70965 0x22ee1ac83869173 0xeea1c2c3590709 0x22f642d83b107da) (w 0x208245fc5a50bcd 0x2941b3482183ce 0x230e0d6852e9183 0x103a462c1c9056d)) (q (w 0x1672463c3e5111e 0x1b9a464c8990506 0x22943d548cb9102 0xf9415d48a5868a) (w 0x1c8e13f87228577 0xcf41a0845b09c6 0x12c425785230a52 0x17142e085410f9e))) (q (q (w 0x16741f28205081e 0x7a409381e50cda 0x1b4c36e88a50c5e 0x1faa19ec1c90d5a) (w 0x18bc32787ab0f3a 0x8821a0c127024a 0xdcc28186d706aa 0x144c13e845b0dc2)) (q (w 0x1e54293850f0f46 0x170c3e185fb0f9e 0xf9420785bf0b82 0x137445a83410cda) (w 0x88635686d30dba 0x13241ab821f0271 0x17342bf81f7098e 0x7de1b9853d0a6e)))))))) (q (q (q (q (q (q (q (w 0x165c14083e30a51 0x159c29e83730b0e 0x116427284e30332 0x1454289859d08b6) (w 0x1f3c3ca824b04a2 0xa9c2e085c30d9e 0x49c317868d0f56 0x1ab436986dd0212)) (q (w 0x11b21a0c2370556 0xdca17dc2fb02fe 0x16a1abc4e509c6 0x11640fb405b863e) (w 0x1e8c13f827d08b6 0x16a429185130a1e 0x16fc2fd84dd0a4e 0x170c3ca85c10f9e))) (q (q (w 0x1374110852283ef 0x116c1238514863f 0x159e28086e68a6f 0x1b3c27d86e9063e) (w 0x17043e7868d054e 0x1bac36d86e5081e 0xdcc13e8526863f 0x12cc258845b0a1a)) (q (w 0x17142e085410f9e 0x19b431783450822 0xe9432781250256 0xff4374839b0742) (w 0x1b4c36e82b70392 0xd5c294439b8d5a 0x5bc2e087cf0a4e 0x18bc1a288c90822)))) (q (q (q (w 0xe841d2864f0256 0x9e415983fd0dd2 0x1b4c36e831f0736 0x1bac36d86e50d5a) (w 0xe94110833c8737 0x220437384fb0dd2 0xa9c08086cf04e6 0xa1c327868d056e)) (q (w 0xf9436c866d024a 0x1bac372839b07ba 0x13d410142218db6 0xe6e129887a867b) (w 0xe8634686150dd1 0xc7c1f2866d0682 0x1bac36d82210dca 0xc7c1d283a0863f))) (q (q (w 0x1b6c110839b0c9e 0xc7e0c782748443 0xcba0dbc157036d 0xc041e443418fc6) (w 0xff61d287048743 0x1bd22bfc3390821 0x3c35945878602 0x21e22e6c6fb0026)) (q (w 0x242e6461587be 0x1fae03981c48b9b 0x1202440c19104e9 0x12e40e248b59062) (w 0x23260eb81c28973 0x14c225cc4470971 0xc0423b48cd841a 0x109c26c8508919f))))) (q (q (q (q (w 0x204e3e1881291a3 0x14d2469c5310e0d 0x9c22bdc2df0af6 0xf8446948d583f6) (w 0xc7418448d387b6 0x6a46bc48108fa 0x6e3e187e30bd6 0x9ca2e6c6fb0b99)) (q (w 0x20ec38245eb8402 0x236e1d2839711b3 0x70246ec17b02d9 0xa0c2e648df82be) (w 0x28413848e1850a 0x1b1c34740a184ea 0x19ba363c7e305fa 0xf741f286f50202))) (q (q (w 0x1b1e36385bf0822 0x1b3c0e1802b0381 0x18c20e5c1c90396 0xe82471c7010676) (w 0xddc27943a18b6e 0x1f241e948e589a2 0x11142fe84c691cf 0x17f624184b0888b)) (q (w 0x23a60a581d70ff1 0x209e3d18827098d 0xdee16a837b07a5 0x23ae0d5820d0539) (w 0xf641ea83750f31 0x23b60e681448f33 0x80a1bdc86b06f5 0x23be13a82770506)))) (q (q (q (w 0xafe15f842d103d 0x1332216c1e71131 0x12a2404c4771012 0xdd41ea48f1835e) (w 0x149244ac89506ce 0x1f44473481d903a 0xfc642682cd07e2 0x1f460298055103d)) (q (w 0x207e07b80a90225 0x239e23e831d0901 0x1be034806f0c55 0x12ca479c2df065d) (w 0xcdc45948f58676 0xaa4152868e9167 0x18ee19d863a854b 0xcb247bc49508f9))) (q (q (w 0x23c413a48f9866e 0xf22478c8e708fa 0x232a3ddc3df0f76 0x11742bb48cb8552) (w 0x14043c34187830e 0x242ba445d8e0e 0x1c922bbc769001e 0x223c3c48307b6)) (q (w 0x185a47dc1d903aa 0x70247ec1d903aa 0x5540078009027e 0x5540078009027a) (w 0xcec25f870091ff 0x17cc19649018666 0x1a7c00749038792 0x241e34f8008920b)))))) (q (q (q (q (q (w 0x241c482859511fd 0x4a2cac5cd054e 0x173415385950d3e 0x21e61ca88788b2b) (w 0xac482c04700e9 0x9d4483c1c30382 0x11c41649098312 0x2422416c1c30382)) (q (w 0x94c2ca82850256 0xe6a12cc25f04b2 0x96612c8253054a 0x1eea12fc3011205) (w 0xa9443d439b8602 0xf8429987068b2b 0xad412c487b87b6 0x240e050882c84b3))) (q (q (w 0x9d247fc01311fd 0x24260c489039206 0x242e34a869f11fe 0x1eb42d5c2a30b55) (w 0xf341ba83688f5b 0x24007856c86d3 0x243634f80130d3e 0x14cc297838109e5)) (q (w 0x24461158270921f 0x69648681a50356 0x1ade18086b710a9 0x694489c22f0381) (w 0x14420d2c90d0312 0x1fdc41188299052 0x1aa40f981ff0d4e 0x245e40e8510922b)))) (q (q (q (w 0x1fca48cc33b0c55 0x1eb412b824d034a 0x4c35a41a584b2 0x6240c780091237) (w 0x95c488891d8e1e 0xa8c3f987ad049a 0x246a488c259034a 0x246e3878009001e)) (q (w 0x9ba48fc1d71059 0x244a114c1c10452 0x247448d89110356 0x93412b81a50546) (w 0x69612c87f30f5a 0x12f42608323102d 0x95e1ee86b6849b 0x96616f83590889))) (q (q (w 0x1f92222c8ab0a25 0x9c23f2c3390602 0x1724115847d035e 0xbf41704911831a) (w 0xb8623e847f083e 0x244e38882df0e15 0x9d2490c4830fb9 0x84c1384845908a)) (q (w 0x5f40bc81c09247 0x249e3c68440924b 0x23243cc35910f1 0xdd41b249298522) (w 0xf64435830a86cb 0x212e42584f290d7 0x15fe31187b90afd 0x2112495c49b11d1))))) (q (q (q (q (w 0x82c49148458312 0x212e42584f09247 0xf7e1ee83df0d0d 0x12ca343c165038d) (w 0x12543fc459b8b36 0x1954260492d82a6 0x1f9e19c87e6925f 0x23b2498c5450b7d)) (q (w 0x116442c88ed8ad6 0xcdc3dd44598a6e 0x20142fd88088a6f 0x11dc2ff84cc8f77) (w 0xf541e982fd06a6 0x1eec2df841107b6 0x22fc19645ff8842 0x96c13080088f77))) (q (q (w 0x19dc1f287529013 0x137432243df87be 0x137422248bf8c92 0x1a43e34933874a) (w 0x15c2034c2df0676 0xb7c3e647c785be 0x16be2d788ba926b 0xbba49bc4210df9)) (q (w 0xdc22a832f0fc6 0x140c37e42ef866a 0x115619284a4866b 0x24e6298852f0322) (w 0x15b249dc2df0fcd 0x173249ec6b3054e 0x235a49fc90d054e 0x64424048d78322)))) (q (q (q (w 0xc0419d88149283 0x10ac2258508902b 0xf7e1ef86788897 0x1a6c33cc2a70ded) (w 0x1c0415386a49287 0xe9441184448e03 0x109a4a2c6a90d4e 0x28426c819109fa)) (q (w 0x109e00a85eb0146 0x1a822f5c9210d45 0x115429849218a06 0x251e10a84558a5e) (w 0x25260e081910499 0x252e25682ff08b1 0x136427f83cd06c9 0xf361d288a486cb))) (q (q (w 0x4fc486815d0fd5 0x1fae34a8189031e 0x70403980710279 0x1fae34a87eb0386) (w 0x15043ca894b0659 0x1864310861f0fc6 0x6fa4a5c33b090a 0x25360ed815d00e6)) (q (w 0x17ae42c85eb0961 0x71223fc47f0d45 0x24324a7c029005e 0x101a4a8c1dd03ae) (w 0x100c19083ff0f92 0x54448543818702 0x6bc0d684038296 0x255634f85c892a7))))))) (q (q (q (q (q (q (w 0x5cc103831505d5 0x149429184ad033a 0xe9c1b94173895e 0x1e82103c2470482) (w 0x12ba175c697072a 0xa2415b4315889e 0x124410b883892af 0xc861908406842f)) (q (w 0xe0629783810a65 0x1fca203c3590d2d 0x126c33981d703ce 0x20e628186968ce7) (w 0x1a5433982910701 0x14ba1c0c49b0d3e 0x1eb2339c4eb051a 0x130427d8517056e))) (q (q (w 0x96c3d64517851a 0xecc28c84fb12b3 0xece34f8695096a 0x4cc1fc883f0d31) (w 0xeac14f86910d96 0x1a844ac85190726 0x13dc34786970d4e 0x1a5427d84f909ea)) (q (w 0xeae20584eb0d3e 0x4c402681e3032d 0x96c12e881b1246 0xffc1de84010a32) (w 0x145c25b83ab0d36 0x120c24886a30766 0x13ac1df8673064a 0x165212ec69f0d2a)))) (q (q (q (w 0x13ec3d643ab92a2 0xffe13089568767 0x243427d83ab0766 0x109c0cb425d84ba) (w 0x9c4139804d020e 0x20bc0cb43ab83f6 0x12441388273009a 0x1f842ca43b38a5e)) (q (w 0x1a62105c1f90416 0xd3423a87c90602 0x4642df8133100a 0xd7434d840d881a) (w 0x9cc1d981850666 0x1a7c34a820b04e2 0x1a5c1cc84ab0a36 0x14c41ed86a90c96))) (q (q (w 0x14bc24886a30906 0x1a9a25bc25d051a 0x1fdc350451789b2 0x201423985050a02) (w 0xf6c1cc840f0b7e 0x20fc35046cb8d46 0x1a641d586a70a0a 0x1b2c34d88670802)) (q (w 0x1eb40fc8271030a 0x120c24886a3096e 0xe6414685310a5e 0x192c12e86a90d2e) (w 0xecc0f18130896f 0xd741fd8401125e 0x12ac28d869f0d2a 0x9cc02681970a62))))) (q (q (q (q (w 0x4c6297849104e2 0x10320cbc5070f59 0xe940cb83b30666 0x9cc0c281310d36) (w 0x1aa434f869504e2 0x14c41ed864b04ba 0x14bc24886a30906 0x16b2098c4b7051a)) (q (w 0x4041e941978f9e 0xece1cc83c684bb 0x12fa1e3c2cb08d9 0x4bc48c43818702) (w 0x165c01b80ec8803 0x73c15b853d046e 0x1004043440d8392 0x100601a81110a9a))) (q (q (w 0x21a25bc177095d 0x3b42a885490676 0xd420085f9096e 0x44408785210d4a) (w 0x152c2fb84b081db 0x165c1a18037010e 0x4b432580ed0a7a 0xf9c088827f04fa)) (q (w 0x1a74349868907d2 0x3b629083930d4a 0x1b5a200c8030db5 0x13ec28386e90732) (w 0x194225bc6cf0c9e 0x11b22a5c7050732 0xe6432c446d85f2 0xe5c3af4551872a)))) (q (q (q (w 0x195a2fbc5510cca 0x23d232cc733074a 0x121436446cb8a82 0xb3416783508d9f) (w 0x21f21a8c41d059b 0x200e20c83bb0632 0x20be2fb86590e7d 0xada396c72d0881)) (q (w 0x166a48cc1d50536 0x7240ef862b068a 0x25663f082b70d4a 0x2432024c0490381) (w 0xccc20e495b82b6 0x257e27d86a892bb 0x141c35483950d2d 0xd14445496189f6))) (q (q (w 0x4ac092862b0cd2 0x33e06786969117 0x7120c9c1930f65 0x79c48640498092) (w 0xd3c03747b383d6 0x98412d890c869f 0x5fc0bd81c492c7 0x2596232824c82ff)) (q (w 0x8a24b3c2a70d45 0x94412588ff0312 0xb7c3a44229856e 0xf4c1ef47498712) (w 0xb641fb496987b6 0x86a15cc42f0572 0xb1421542d989b6 0x10ae21985bc87ef)))))) (q (q (q (q (q (w 0x10a22dec4330b91 0x28c1b444298866 0x116022805a86d3 0x196202dc437094d) (w 0x4c30b44a78aa2 0x17260a9892a8aa3 0xafa0a1c4330285 0x54c488413b8276)) (q (w 0x185e3de886e857f 0x61a32cc84d0f31 0xb4c1f84187826e 0xfc60a5892c85a7) (w 0xae23ccc14b12c9 0x10c41b942b985be 0xd5e218835686e7 0xbba217c42f08ad))) (q (q (w 0x1ef443e42ef85b6 0x115e1db88bc8863 0x3621bdc84d06f5 0xc2206bc0d7000e) (w 0x14623d847d00a2 0x109a06cc1550aa1 0x54c47442018402 0x82e106820a884f)) (q (w 0x1fea106c3a705dd 0x63c06c893d02ba 0x1eb42ca8275108a 0x173410a82b685df) (w 0x238405081890372 0x1354418415f82be 0x201c44c44498892 0x17361ac86148aa3)))) (q (q (q (w 0xf4a30ac4f70df9 0x113c46c47fb87b6 0x77c0f088e2908b 0x21f63dc840e90df) (w 0xada45ec81d0a1d 0x238e47f88d98496 0x23fa474c02900e9 0x205a488c2510496)) (q (w 0xf7443c492b8596 0x259628287f8925b 0x25ae128824b0b39 0x10d621a84370979) (w 0x1d24b6c08b097d 0xed4213496f8116 0x1fe21dac1af034e 0x1d24b8c16702b6))) (q (q (w 0x24ac2354973825e 0x25d63e788549257 0x204c1c449778b82 0x24d2409c2df089e) (w 0x4bc3154979866e 0x25ee19b833b0d36 0x92629d85830491 0x160e3bb844f0f11)) (q (w 0x110a4bec4dd0575 0x23b2221c78d05be 0xd5c25684af067e 0x17b430387a309c6) (w 0x1f44043433f889e 0x4d62b9813486af 0x183a0acc1590609 0x13ec38c45738d96))))) (q (q (q (q (w 0x23b619d86328d97 0xb7c4bfc5050d41 0x260e28386969303 0x12a24c2c4190a61) (w 0x1e12473c47d11ce 0x15ba4c3c773089e 0x75447d800f0026 0x4c2c7498983b2)) (q (w 0x262e3b58009001e 0x5f40ea824b04aa 0x263e24288a4931b 0x1d743a188bb0e65) (w 0x264e2b885ec9323 0x265639e84dd0e81 0x1c2a467c805119d 0xf3c23d49978a0e))) (q (q (w 0x944485447b8922 0x26660f0824b0562 0x56c0e082670469 0x1f8444c828311fe) (w 0x266e0f084351332 0x231a4b9c00712e5 0x192c25f83a50906 0x250c03a812b0116)) (q (w 0x9e44cd800712e6 0x71414386690d56 0x252423286a90092 0xa0c44c88ff12ae) (w 0x26760f084350fc2 0xbfc27184e50751 0xcb4293852905b6 0x17043f187cf065e)))) (q (q (q (w 0xf9419c84110b7e 0x1394395859e85b7 0xf84180853d065a 0xf541b586990b2e) (w 0xd1c20c86550616 0x122424584bf0666 0x1a2434984350906 0x22721b5c6a30d3a)) (q (w 0xd4c34b82df0732 0x208c35384d909fe 0x8341b5891709b6 0x250c096864b047a) (w 0x15b4315800b05b6 0x1aa4350899d0fd6 0x119423186a30b32 0x644133805f089a))) (q (q (w 0x714024894904d6 0x1a7434486930382 0x1aac13c899b0d1e 0x5bc143866912ae) (w 0x1f84141889911fe 0x9da1b5c1e1086a 0x20dc1d4c0470892 0x70c04580750913)) (q (w 0x130412681e10322 0x23fc1b5817b02ba 0x1f8444c89570506 0x15b21b5c1e1086a) (w 0x2840e180470016 0x138e0c882751206 0x3f408183df1289 0x242c10a881b0402))))))))) (q (q (q (q (q (q (q (q (w 0x6244b1824d0302 0x69432582370142 0x240a100c1e109c6 0x8042b68011031e) (w 0xe94222420183c2 0x250c15882008e57 0x62448f82748403 0x1a6244ec00b000e)) (q (w 0xf941ee86690202 0x206c30887b9081e 0x6041d2890b0a2a 0x258c12686a9089a) (w 0x8dc3558201113a 0xac427181a50c96 0x1452100c94303c2 0x14c422683db1156))) (q (q (w 0xe9411b82150262 0x1e82455c1a50c96 0x464199853109b6 0x1fac0c081330982) (w 0x8dc13688ab04c6 0x192c4a186a9074a 0x1f9434c491f834a 0x136c29883db07f2)) (q (w 0x17c26083330f42 0xbbc0c0862b0266 0x206c13982630fd6 0x258c35483a5123e) (w 0x1c005889d1206 0x6943258237086a 0x78415884e30d46 0x712177c2011286)))) (q (q (q (w 0x6040bc84c112de 0x9d440d818f04c6 0x3f409947e5834a 0x13040e2891f0116) (w 0x6940c08179124a 0x242c10588aa923f 0x258c35487e5123e 0x8044a182b103c2)) (q (w 0x126c1c042ef85de 0x8060f0820105de 0x1c1d98897020d 0x140c41180750d2e) (w 0xc2c27e86a70972 0x12fc3fc83470832 0x4bc09481e1086a 0xe3444242ef8d52))) (q (q (w 0xc0434c83d10776 0x1444303880508ea 0x120c35486a71046 0x11ac27e831d059e) (w 0xbbc40b805b0596 0x248c40d8185031e 0x934226818111fe 0x192c11b868f086a)) (q (w 0x100c4b184e30d46 0x266c0d282b10402 0x1422177c36b03c2 0xb5423082f30722) (w 0xeac0838369002a 0x219c0c7841707f6 0x854491881b0a62 0x78421a818111fe))))) (q (q (q (q (w 0x11d2179c1290562 0x614180805f0f76 0x5e44928699038a 0x85447282630c2e) (w 0x1304199835d0a62 0x12ac241849905e6 0x100c4b184e30d46 0x266c0d282b10402)) (q (w 0xbbc28d836b03c2 0x1c941ae84be863b 0x804177851b063a 0x784255899b06d6) (w 0x63c04d810685df 0x60447f89231036 0x12ac1ae83ef0982 0x23a218ec51b086a))) (q (q (w 0x98c0bc81c50092 0x78418e8531042a 0x20f4235431d92c6 0x1fe21aec503071e) (w 0x604281835d00b6 0x10d44b1831d049a 0x4bc0d282ef01ae 0x4a40f082b109c6)) (q (w 0x34a100c9990402 0x62444e82750136 0x69415889990402 0x13fc4a2420185de) (w 0x25cc11e894307ca 0x9343cc817f0d52 0x26c04e82770322 0x24344ab86ab001a)))) (q (q (q (w 0x19a40f088990506 0x1a3c10087e1050e 0x35e17780d70c96 0x12f42088483111d) (w 0x5ec1f2831d8672 0x4b4024862b1286 0x9e4069893d0fd6 0xa0c48689570d56)) (q (w 0x1f8414386691132 0x784177894f0402 0x136c411851686bb 0x1aa42cc83950576) (w 0x1a5c126879908c6 0x4b406481911286 0x27404f80d704ee 0x9e4177835d0136))) (q (q (w 0xa0c48689570d56 0xa1c33481e11132 0xaea06bc2010fc2 0x20bc34d86a71046) (w 0x34406389730a02 0x1244a4856d08ca 0x253c06b87fd02b6 0xa1c355890d0cd2)) (q (w 0x22644ab82790506 0x78417782010fc2 0x18643e1899081af 0x1d4a100c529118e) (w 0x1ddc3a0877d107e 0x20fc33b42ef88ba 0x19f433a86830cfe 0x12fc24182ef0402)))))) (q (q (q (q (q (w 0x20bc4b4808b10d6 0x118c28089730266 0x56c0c889490f32 0xa1c00982770ffa) (w 0x9e414282890506 0xa9c0f084350452 0x344063800d01ae 0x27c04e809b0166)) (q (w 0x23844b9817e81a3 0x9ca100c00d0fc2 0x130410082ef8562 0x80606b82a703c2) (w 0xd7609183010ac5 0x1bd40c880f50dfe 0x1d442180670386 0x18c410083330832))) (q (q (w 0x2cc06b82a7025e 0x26c00681e1129e 0x806068809f013a 0x1bd21b4c0f50735) (w 0x1bfc185836907b2 0xd2404581c30322 0x27c04d800d0266 0xccc15386f70cde)) (q (w 0x224c26d88d08693 0x113423187050f96 0x9dc0c8824d0f32 0x1f8444c895711c2) (w 0xccc1a481a50192 0x27404d801503c2 0x19bc10086f7013e 0xd2606b82a701a2)))) (q (q (q (w 0x1c1c23287cb118d 0x1f844ab827911c2 0x1bdc0f081a50192 0x11941fe88c68193) (w 0x255c13c88e10e0e 0xbbc1b5c1e10fc2 0x12fc24180c90ca2 0x80437b83490982)) (q (w 0x78406b82a70cde 0x1fb4068809d0136 0x70204ec09d0136 0x10d4488822d0312) (w 0x13ec1da40c983c2 0x34606487e103c2 0x3d41f0878f0fb1 0x35435e8333025a))) (q (q (w 0xb24283884d0c0a 0x162c233846508c6 0x9ac0c881470e62 0x17c0e080491292) (w 0xa1c47f87fd02b6 0x1f8406889570506 0x2cc21a81b30192 0x35c04e81e1129e)) (q (w 0x80c42b86f48193 0xf943c7827701ea 0x19c02582830e0e 0x18c437b866f0672) (w 0x70c41687e112ae 0x694095812d024a 0x36c0698011031e 0x253c04e80c90d66))))) (q (q (q (q (w 0x35c15381e10166 0x1240bd831c813b 0x12f403a817e8193 0xf9406485290906) (w 0x255c38381250cde 0x6943f0827911c2 0x4ac318812d0dee 0x15fc0f080d7054e)) (q (w 0x1c1c092866f07ca 0x4b437b81a512ae 0x35c153812b0c62 0xb6c37e40c983c2) (w 0x119423186ff0e0a 0x7144a4819100be 0x5bc064815d0382 0x19bc13c88e10e0e))) (q (q (w 0x22644ab86310dee 0x4ac09681250fc2 0x1ac437781e1034a 0x32606b82a70df2) (w 0x16dc43a83d50de9 0x16c29485f50c32 0x1c1c37f8483096a 0x3d412f405b854e)) (q (w 0xd1c18586590dea 0x10d402d84bf1202 0x17d202dc2a70dfe 0x1bd41ea830b0632) (w 0x118c02d83db07c2 0x1e64337813308ce 0xa1c13581830e0e 0x10d413c82b10512)))) (q (q (q (w 0x7040c8814b0192 0x18c40f081c500be 0x112a02dc0d7054e 0x14c447284e7075e) (w 0xc8c21a892f0832 0x161a068c4bd0982 0x1f8c298852d07f2 0x104c3d085bf09b6)) (q (w 0x34437b8133074a 0x1c1426089490666 0x1f8411b88090302 0x1cc01686ff00b6) (w 0x7040e281910046 0x10d40a6814b02ba 0x324328809d03c2 0x2c00280d7054e))) (q (q (w 0x106408c813280b7 0x13044a485311036 0xce43cf40d1842a 0x219c442881681a7) (w 0x206c28181070ff2 0x10d41c9854b0de6 0x98c10a8007000a 0x1bcc281881881b7)) (q (w 0x1bd42c88867017a 0x10d417f83010606 0x1bfc37c86b10dde 0x14b42418900828f) (w 0x1f8c402814708ea 0x145430986070aaa 0x250c094866f01b6 0x18c4068844d01a6))))))) (q (q (q (q (q (q (w 0x6140c880730dfe 0x8dc32881c1038a 0x202413182150e0a 0x3240f08435113a) (w 0xa9c02d88e10fc2 0xbcc40b40d181ae 0x10d43fc846b0596 0x261412640db83c2)) (q (w 0x1f840f080db0982 0xda43e486f481b7 0x934199834d0a62 0xa9c37f84350982) (w 0x12d4165805c828f 0x19bc099814708d6 0xa9c37b84350ff2 0x104c21e893080bb))) (q (q (w 0x34c1d283390fce 0x174093863100ce 0x64437f80db0dee 0x1fe40e18483030a) (w 0x5a401580250dfa 0x14328809d01a2 0x85438282370016 0x10d444e880904c6)) (q (w 0x23843f080c903c2 0x9606b82a700b6 0x3f43f082610fc9 0x63c49e81e1050e) (w 0x111c0b6405b804a 0x4bc03a81c502fe 0x21d202ec02503c2 0x40c2db86f511a6)))) (q (q (q (w 0xe9428a881b0c0e 0x4c10a825b0e0a 0xa9c11b82b10302 0x25b40bf40d1889a) (w 0x1f841b588e10906 0x17437b813301a2 0x32432881e1086a 0xa9c3378025127a)) (q (w 0xd841eb405d81ae 0x1bd429582d50206 0x4cc1b48147069a 0x5437f84350dee) (w 0xc8c19982a70cde 0x5612684bd0982 0x7140bc815f02d9 0x4bc20c80750a62))) (q (q (w 0x255c144830b002a 0x12f4260824d0646 0x1bfc06481e100ba 0x940c7893d0312) (w 0x1f9200ac0d7054e 0x16c3f0801304b6 0x24f400a828701fa 0x78421a818f0312)) (q (w 0x11c13a4015804a 0xa1c093807500b7 0x3460f081c3004a 0xa14069c17b0499) (w 0x11c02d85bb11c2 0x70c0e080d7054e 0x154202dc1e1002a 0x130402e88dd08be))))) (q (q (q (q (w 0x34402d80750116 0x1bfc00a81c10386 0x32406b82a703c2 0x5ec4704015804a) (w 0x22c49e84c10142 0x9406b82a700e2 0x540c881c30382 0x12240e0405b83c2)) (q (w 0x540c881e10386 0x6440e1805b00ea 0x560f08025002a 0x96142828311fd) (w 0x56c012822f0fc1 0x540f084350382 0x940ad823480b7 0x62448887e104ce))) (q (q (w 0x2740f0843500b6 0xaa42ce4025802a 0x13ec2ca405b8f66 0xaa42b6405d804a) (w 0x200431682728117 0x1aba04ec28302a2 0x3d443c408b8116 0x1b6433686db0dae)) (q (w 0x32615486e70dd2 0x1c04d816b0469 0x1a5c4b0893a81a3 0x1bc350862b0d36) (w 0x35e28385050552 0x1b6c36b80671275 0x100434686e10c5e 0x7b402e887f01ae)))) (q (q (q (w 0x92c2828507056e 0x35e01285950506 0x124406dc3ef0e49 0x150c0db8234828f) (w 0xcb43f785a70166 0xbf4199839905be 0x1a8432586a90d2e 0xaa403783d1083a)) (q (w 0x30c1f5837d02bf 0x5ae2ca84ef0586 0xfac1bf837902bd 0x5ac10d80af0186) (w 0x1740808133028e 0x140415b81ed0392 0x20040c2809d0a0e 0x1414141827301a2))) (q (q (w 0x16540a6824b0416 0x1a5a06bc0d7004a 0x1aa434c869b125a 0x1baa0a3c6a70d56) (w 0x1b6436d86d7125a 0x51c15486e70dd2 0x41c3358119042e 0x3c402680d101ae)) (q (w 0x141c4008273013a 0x92c10585050a02 0x942ca814d0506 0x208415b40d780ba) (w 0xe9426e8445046e 0x1b6436d86eb0c4e 0x13c4373864f0dd2 0xf7411b8444828f)))))) (q (q (q (q (q (w 0x1a6c15b8823074a 0x1aac32586a90d32 0x51c15487b30d4e 0x51e06b805d004a) (w 0x1740a38491121d 0x1244392415f81ae 0x5b60f5884882d7 0xa1c092850102bd)) (q (w 0x16520dbc0250b2a 0x16a0f6c0250a02 0x35c01281e703d6 0x3c009808a80b7) (w 0x140406441e78012 0xaea064c5950a0e 0x1404353882312c2 0x32435586690d36))) (q (q (w 0x192a064c3df0b2a 0xaec1d28395019e 0x19a434d86a71046 0x322067c6ab0d52) (w 0x6dc02d82b704f2 0x51a064c02500ba 0x3240d282b103da 0x12fc27383208193)) (q (w 0x14bc0b581a502be 0x3244ab88870922 0x326012805b036e 0x2842128143020d) (w 0xfc424a87df11ee 0xac412881e7031a 0x9406b805d0b2a 0x324094805b086a)))) (q (q (q (w 0xd1c41880508287 0x14d2028c4bf115e 0xe641f088a9032e 0x19a435386a10c96) (w 0x1a5c35586a90d32 0xd2c13d85070552 0x22b20afc87f0b2a 0xf8441188a90732)) (q (w 0x19a4353864b0d2e 0xaa435586a90d32 0x65e226846704f6 0x65c260850502bd) (w 0x4a402e80510926 0xadc13c895710fe 0x10d40a1889903ce 0x32428380d700b6))) (q (q (w 0x165428080250b2a 0xaa44864051804a 0x942ca896b0193 0xbdc20e414381ae) (w 0x126c24e840904f6 0x4a40618655097e 0x57e15486d502a6 0x1bac30883dd10f9)) (q (w 0x12fc226849b0a2a 0x232c13841978982 0x6a424d86eb09ba 0x1e5428a844d097a) (w 0xccc20987a10b86 0x57c36d83a5032e 0x1b6437482b1046e 0x940d282a90c9e))))) (q (q (q (q (w 0x57e0a1805b00ba 0x65e0a989650b29 0x208c29183a10c31 0x9c407881ff0d4e) (w 0x126c35583e110c6 0x19a40cb84830352 0xac402d85950252 0x14435180250286)) (q (w 0x65e0af869900ba 0x136c4418501028d 0x51e0128595088a 0xf74355849b0a65) (w 0xe9434c814707b6 0x192c02e86a90d36 0xac40a1815f032e 0x16720a3c237034a))) (q (q (w 0x51c44c80c98192 0x51e02d80d7004a 0x149c30c85b70d89 0x19b42b383e109ba) (w 0x1ba437186d90dd6 0xd64263415f8552 0x1a8434b87f7032f 0x18642fd85050a0e)) (q (w 0x140435388230a4e 0x1a64355866907c2 0x255c13c828702be 0x1440a38251056e) (w 0x16c02e80250b2a 0x51e1cc850e80a3 0x1a5c43f844d0c96 0x8d428380cf049a)))) (q (q (q (w 0x17ec3ca84c903e6 0x1aa42ca86190c3e 0x185a0afc6a71046 0x131c1a984bf068e) (w 0x1a5c2268146836f 0x17ec3038507049a 0x1a6c43f864b036e 0x149c24183db07ca)) (q (w 0x208c3fb815f0a4a 0x1aac33486a70d42 0x14402e85950d52 0xa1c13c889912ae) (w 0x51e012805b056e 0x57e25b887f0801 0xf0444283ed036d 0x21fc061827b0bf6))) (q (q (w 0xaec28786db0c0e 0x934226846702be 0x1b8426e84210a0e 0x1b8c375866d0dce) (w 0x8740a382a90dd2 0x255c028805d0b2a 0xadc14382791132 0x1654282802500b6)) (q (w 0x22644ab80d3004a 0x129c15d40d380b6 0x1bc1a7812b0d36 0x1aa419982df065e) (w 0x141c154869700ba 0xaa433482790b2a 0x1b82037c025050e 0x4520a3c6a10552)))))))) (q (q (q (q (q (q (q (w 0xcbc195811f0626 0x1b5c03582df0da2 0x1ab4369866d0dce 0x1f8c3e1806f0d1a) (w 0x149431286190aba 0x11bc1438279078a 0x942ca80510a0e 0xaa4375406b8666)) (q (w 0x21fc32541b78d56 0x143c11a8399019e 0x1e54226817b04ce 0x120c2d0887108fa) (w 0xa1c13c806b00de 0x1a5c35481b7056e 0x208c2ca80d30a0e 0x255c02e82a90d4e))) (q (q (w 0x10ec418805b004a 0x192c43f869a80d7 0x22f2037c399072a 0x130425f844d0906) (w 0x1bc282814700d6 0x1aa435386971046 0xadc13c805d0552 0x141c02d8957036e)) (q (w 0x24ba035c0250b2a 0x1f04061827b08ce 0xaea067c6d5029e 0x137406786db0802) (w 0x1ac374866d0dce 0x1742ca80d30a0e 0xadc143827900a2 0x9402d8957036e)))) (q (q (q (w 0x32401285950a02 0x16c06b80251132 0x18ac093866880d7 0x1e84222833907ca) (w 0xe9411b81b71046 0x1a9c0d2864b0d52 0x165402e806b0a02 0x212c44140c9804a)) (q (w 0x140406480cf8936 0x9440a182b101ae 0x1ac02e80250b2a 0xe7c13e842e8193) (w 0x11c4289852505fe 0x17ec2f286070c32 0x1fdc41184c90c02 0x7cc0ff89150d4e))) (q (q (w 0x66424181a904e2 0x1a8c35486890d26 0x54c11b81b70ff2 0x4a433481a50c96) (w 0x14140a3805d07e2 0x1ac15882510286 0x1a6c012859500b6 0x14ca069c2a90192)) (q (w 0x1a6c069849b07de 0xac402882a90192 0x165403582510286 0x16c4b240c9804a) (w 0x1ac128814302a6 0x16e02e80250b2a 0x34e1d283e50889 0x11c405a8043030d))))) (q (q (q (q (w 0x15942f2812308e6 0x19c26486030c02 0x18bc28281470842 0x6406986db025e) (w 0x232c045866d09ba 0x3c4080810503e6 0x9c405086e3036e 0x6a424a849b10c6)) (q (w 0x1ba4327805b0906 0x664064868d0da6 0x69415882510286 0x174028806b046e) (w 0x1b5a012c0250b2a 0x224436b40518a0e 0x144c2888399089e 0x1fa202dc61f0f2a))) (q (q (w 0x1762898511074e 0x20c04280e30819 0x1ae19d80670246 0x20e2b2854d0aaa) (w 0x434045c05d0c26 0xfa413e810f0222 0x16c291852507ce 0x1b9415f86e3090a)) (q (w 0x1ab434681b7004a 0xa140cc86d30dba 0x4a4336859512d6 0x48a02dc12f0c5e) (w 0x2f42c8806101e6 0x14fc1f485070dae 0x1b4c36e86ad04f2 0x144c30985550aca)))) (q (q (q (w 0x148c087852480c3 0xd5417480ab06e6 0xe241c380eb01d2 0x1b9c02880b5817a) (w 0xadc0f7816f0a02 0x1b4c35686e500c2 0x1f0c30985550c5e 0x144c30487cf0c0e)) (q (w 0xfa413e86c080a3 0x148c29284af07ce 0x326283859480c3 0x1b5c05e886d0169) (w 0x1443da88cb0192 0x18242aa87c30f9e 0x165428986130c0e 0x1ab434680250dca))) (q (q (w 0x19b425b862f0da6 0x8740db8129025e 0x193c02d80dd0b2a 0x157c091405190fe) (w 0x1084396852480b7 0x15c419f40b5890a 0x1b5c1cc80bd05be 0x1b94033820d0a0e)) (q (w 0x1ba436986dd0d5a 0x6dc2ca814702de 0x193c12085050d1a 0x4bc096859d0c5e) (w 0x8dc15b88990506 0x165427d86e900a2 0x1e9c19740c9804a 0x38e282859481af)))))) (q (q (q (q (q (w 0xdca079c5730f45 0x50e25784b30686 0x81c1d387230a49 0x17c43e787950f46) (w 0xf9c1f481430bde 0x81a0a1c241089e 0x1e5429187a3073e 0x23d42f785f10f9e)) (q (w 0x19b432782470286 0x1b743568129025a 0x51c22781c90da6 0x1ba402880c901c6) (w 0x1b942ca81b709f6 0x1b9a028c89f004a 0x13ec28086e909ba 0x1462ca81b700a2))) (q (q (w 0xad415889091221 0x1da426e876c8193 0x13742bb40e38ed6 0x3c009858f0e62) (w 0x8a20a1c0e30012 0x54c483828503aa 0x1440ea812f0312 0x1dac4c68910828f)) (q (w 0x554064414f84aa 0x51c02882510496 0xe6405e88128193 0x8dc3b185070d72) (w 0x53c1258251121a 0x196c0128767028e 0x14140648051034a 0x3260fc80d880a3)))) (q (q (q (w 0x1dfa0a3c1d51131 0x18920a7c78309ba 0x15442a81150aba 0x6e415b415384fe) (w 0x1bfa0bdc2831002 0x204425741b792ce 0x79e210844f0992 0x7b62a385850501)) (q (w 0x17ec30c852500c2 0x18042a084af08b6 0x19a4153866e8403 0xe5c27c8696840f) (w 0x18ac1e688a50d52 0x49c01287010c96 0x1eb40948943024a 0x153403380848417))) (q (q (w 0x18c41a284b10bf2 0x4a44a1820b054e 0x9fc0cf8207024e 0x94380819d091e) (w 0x814101419d8f5a 0x9cc05283630502 0x15ac080825d0b12 0xf741f186f30dea)) (q (w 0xe5c1d1839d07b6 0x1bbc13c87ab0822 0x5620cfc3450df2 0x132c2d482e309c2) (w 0xd4c1ed83f30bfe 0x215c1ec83d50e06 0x216425682fd039e 0x7cc37f848508ea))))) (q (q (q (q (w 0x9cc42681850322 0x1be4358810104ea 0x7b20acc3450df6 0x216429181cf0412) (w 0x17f43ee41ed890a 0x9d449e86c70396 0x1bfc0c887350142 0x1bd41ee81cb83da)) (q (w 0x1ac413c859502b2 0x17ec40283450df2 0x1f3c2e285410b7e 0x494328819f0b82) (w 0x4a44a181270c62 0x94380819d040e 0x1bfa104c7ad0556 0x6140c882fd08ea))) (q (q (w 0x1bd4080827507ae 0x9e41ed83dd0a42 0x2f41c383530396 0x1f3c10486f3072e) (w 0x17043e188050a82 0xd140cf85bf0b8a 0x1ac437c86310ca2 0x1c0415585950d1e)) (q (w 0x49c0ce8279004a 0x81c0948943024a 0xbf41e4419f8f5a 0x3c408085eb0d32) (w 0x64427182750392 0x15043e781ed0d46 0x16fc2e285c10b6e 0x9e415585950822)))) (q (q (q (w 0xd1434e8689033a 0x49c0cf82a70c56 0x1c0410381291286 0xc2a0e5c7ad004a) (w 0x83c04c80b1059e 0xf54022c0450236 0x9cc0c781910312 0xf7434c810104ea)) (q (w 0x67c15381cb07b6 0x49c09281291286 0x9e42ca87ad040e 0x1a6415386f48133) (w 0x18c403586508163 0xa9c37786b10df2 0x9841d986a880d7 0x23f449f8697056e))) (q (q (w 0x1a3c35381fb06c6 0x132c035869f0c96 0x15942a685551016 0x29423a85e90bc6) (w 0x6240f982fd06a6 0x9cc1ea83d3030a 0x94380859504ea 0x1ef43d6812d025e)) (q (w 0x46e226851880d7 0x80425780ed0d52 0x180415b85410392 0x80c26589230422) (w 0x7cc13684d70d4e 0x40c01287010556 0x147c29081b700d6 0xf9c0878111021a))))))) (q (q (q (w 0x67413e83db07d2 0x1a4c1f080b104f2 0x4bc315869d0d12 0x1eb404c83e51286) (w 0x7d409d419f86a6 0x11d4265803f006a 0x17ec042808708e6 0x17e42f6854d100a)) (q (w 0x1c040e4833b0962 0x4b43258019004a 0x1a3c3d6812f0c56 0xe9c2b54035830a) (w 0x1840e7840d028a 0x183c2aa87cf0a82 0x1aa402e86130c12 0x9438082371012))) (q (q (w 0xfa413e819d04f2 0x148428f810f07ce 0x1a7434486930d3e 0x4bc315812d0c96) (w 0x1eb404c83e51286 0xd7c057821a807f 0x23ec01a86a709a2 0x9c40c4803f056e)) (q (w 0x4242ca8353033e 0x40c49e87ad025a 0x250c0db806b020a 0x43428f852107ca) (w 0xfa41f3810f0222 0x9e40ce827d07b6 0x1a7c04c83e10162 0x6b)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(10,132504104648879),(11,657604719695413264),(13,562165413822803146531083397763896355340322),(16,125730867955240634914242567),(18,1974465),(26,70729945793178770050883614),(29,16617053857906804222867419894030376966),(31,458092827006671183371624226846),(34,318540853325677156090060701160772585259146),(36,96768768655499),(40,9298172429181061095470),(45,1661845306674954254),(50,1504258905759424519),(52,34155954829757057471791121),(53,11300131883664417621555343109096066076938615546688305103011852),(54,247603725590029681966163705866),(55,783692861589348382),(65,178135561327621203603574582748703436277783302662132951431445094412),(69,5328781788251331986074548844413286351577563166167080584910471140485505036),(70,1089974476131958954),(73,9187568540778157998282),(76,100063947235356),(78,8633945521841614766254),(80,12617859219),(88,14631223386),(90,2535588437306359771240771785031718),(97,123709353738286),(100,1026921332368310440),(103,76473708765689468830515373),(104,569508035411287266775788642451),(105,37783396497493886268317721),(107,202865264607246),(108,1026919683100868776),(109,1139540463198101697),(113,1135043461781430389),(118,326708461183243142313704913591571707043857),(121,299616552525263442422014541841),(141,1121530462130864233),(152,5132053817309384619113814988881950),(154,14462490573459618586630),(156,1378131176279400466),(158,873790146729820294),(159,873792345753075846),(160,873796743799586950),(161,76171477310752275358351477),(162,14905419600110310195234),(163,106115221545133),(164,873793445264703622),(167,9298249016208954138736),(169,309519165923766769679486631953),(170,107214464712872),(172,19084657644379352453679459430146302069550274391843545050087441),(175,9150548926543679635502),(181,1139543212648267969),(182,1085473625686335657),(185,34714767393885933500583382057903757640672481845282),(189,7121271975400785174695),(191,128104850071694),(195,19948973322278186973741062),(201,1062978716488294539),(203,13651113095330339184727),(206,100063947235373),(209,126034501461787381667807244),(210,1515673),(219,15704965226),(243,2454458798891753094050231674617904),(251,480499473734255572127530993747382554083357),(256,33889963176901161267647096124136417128059249197090),(259,12215091228),(261,819741451092361246),(267,1139543212648267957),(272,9298240000218438680622),(292,2028399433919380983149711151349784),(294,9298244509318241452204),(299,37783101309056312618221594),(300,35063091983885843059892262),(302,120960977617053),(338,1490991),(348,36271648796553706417479720),(349,4612208489316382900253),(350,869296444452053116),(353,1103514963975757970),(355,14794739153262386675778),(358,131955691233424),(361,1139531116543705242),(364,6936804533563976482933),(368,584378729207017315061710864398),(373,64681995983919387016364062),(381,1117024664621359281),(386,13282196222757367775272),(388,119860459298954),(389,128656552321162),(390,128657491845258),(394,13577348635934797389872),(399,103365838323851),(410,118209714634806),(414,1121496374854443154),(416,227054520418318),(424,8855450586257519452304),(427,24846642980786600741089406530492738447876611440646),(429,9187505488733838868674),(430,32342123342417759926665230),(434,73753441132047226266411154),(435,1089988771796639890),(441,2535581007851665260734022372622370),(445,8412701705241055789210),(450,12618090910408166268998),(468,1022410585109815435),(470,8412692696941886718105),(473,4464634531228745654297),(476,1612345848116297815),(477,8929215044004330766538),(479,139104932823221),(483,1117024664621260968),(486,36574175493945280184918033),(495,1135030266030686301),(507,16242262243),(511,1139547607875846313),(512,9150593984535890436142),(515,963833548283469854),(522,299615645461932318731236999185),(529,8633945522390900760714),(531,9150670557827942441133),(532,1859799),(533,2040035),(534,132504104665261),(535,2454431560583041301546289728946210),(536,73148646153823890047664332),(538,16175112368),(545,15237555602568321359910),(546,4464634536726975152184),(548,15235178663),(549,5030636815415349089777162376364198),(554,9335151511563211866284),(555,616567287988934789903635005634),(556,154695908942040670056164735454049429049322831961492369447328096273),(564,1080992019110232232),(566,1117024664621293736),(573,76473450479738995382902939),(575,1062960574143217694),(582,3039579),(592,1135039063399416012),(593,1135039063399415980),(594,1080994218401956012),(596,1135039063399170220),(603,783709904019308590),(625,1058449278337671198),(631,1135043461982863572),(633,1117027414004367540),(667,4169401059854958960666),(668,15089733908562725388294),(669,14499591230488700059682),(670,15089887040847405711394),(671,37783396497491139636985912),(672,3481969),(674,1860046026913366058),(675,14647165183078376472610),(676,3481873),(677,9150404799260976144438),(678,3547409),(680,9150454355355390812312),(681,3514649),(682,3547417),(685,3514653),(686,3547421),(690,3547423),(692,1121520016703463627),(693,14942313105852063088706),(694,80273610948638),(695,1035908187906162790),(698,1089951383434608754),(699,8929034874177625145458),(700,1080944184179867760),(701,34760417753075723381850126),(702,11252964273515818975266),(705,9298276032309361516649),(709,702641815480746012),(711,1116972981198831736),(712,3122240455364105195389349438561857214248787978),(713,1053922586415644778),(714,1491118),(715,15052993570294320398402),(716,15705358563),(717,4169432588352093814832),(718,810743601982406702),(721,3481935),(722,3514703),(724,114852565094406983399596124),(725,1491009),(727,34760196396652087829258262),(729,3514711),(731,3383643),(732,3416411),(733,139101174317210),(734,1859767),(739,3023201),(740,9335169526511208620205),(742,34760196392146838866862106),(743,614090803520588094463159877662),(745,2941263),(746,3481959),(749,4169450593403546238990),(750,3579082729849721864214),(751,1715933587683737680),(752,3416427),(754,3481963),(761,2842959),(763,1117015863091470423),(765,3383667),(773,1715922041670615066),(774,1121520017039089872),(778,136901412306998),(779,1053963273782313164),(781,120409141166237),(782,1558304301049856026),(794,8043627190734315208842),(797,1008885488952279121),(806,684627416971264024),(821,15100919965),(825,139104932954293),(828,123157516910623),(835,824254950485901447),(837,31133086873863885886242833),(858,864771402066083904),(859,37783101309053563839152154),(860,963869287847886934),(862,981864992377716826),(863,1008886590141939808),(865,1288046537603203089),(866,12765709907790410276893),(868,37783212016548399215509552),(869,105565398171712),(870,1135006073687965820),(871,37783212016547849459695664),(879,1089971176791556242),(896,16107618416),(910,963850593868234838),(912,27808651554922487624187926),(914,139104060408001),(915,1540347076943732758),(916,120960976576539),(917,4464634536726974890009),(920,1134987379708313724),(932,846824135369770900105581977622),(963,139101173817437),(965,130306826453197),(966,3383655),(968,9150621011627119288416),(969,9150666047626010296409),(970,3449209),(971,3088753),(973,1657386792527921249),(974,3088737),(976,4464634536726706651192),(977,13872496542763753201752),(978,74962293209726508034818248),(979,3023183),(980,129204361674894),(981,1585329197751664657),(982,1573046),(983,36574175493949131160223792),(984,309521583996834513706558095408),(986,106115221569709),(987,3121505),(988,3514721),(990,14765744323),(991,3449175),(992,8929282601297611768013),(993,3383639),(994,9298240006267967471818),(995,1860043276859138070),(997,9150593984536427307062),(998,3579064714900986707990),(999,3416445),(1000,16616688715103144019930474951534026758),(1001,9298028306845622304814),(1002,16980418748),(1003,139101174382746),(1004,8264911540831501680686),(1005,129204428857510),(1006,129758144315567),(1007,129205569691802),(1009,3383631),(1015,64680778336666088837922830),(1016,1040432130981970062),(1017,1573038),(1018,529896368500471543287483908110),(1019,1089999759597133854),(1020,74962293209726508034556072),(1021,120410617364573),(1022,869295345141883022),(1023,103366375415978),(1024,106115154485418),(1025,599233709476592748007561765058),(1026,3383659),(1027,1116994424628682904),(1028,9187505475537685807239),(1029,3449203),(1030,3023211),(1031,1661887643309064234),(1032,3039601),(1033,36574175471422336863240214),(1034,34156139382768386577874961),(1037,12416622746),(1038,1697925786780926012),(1039,85837127803408787347546131),(1041,1135043453391888414),(1042,3416435),(1043,299616552599090951114170499154),(1044,36574286205938771480215602),(1045,7651115062),(1046,7158129430352400441490),(1047,1117015867252736089),(1048,16242229475),(1049,14020088509751603503133),(1050,129207784136843),(1051,129207784038539),(1052,15502852126),(1053,16710811702),(1055,34760602292582301121052759),(1056,1117027414004408500),(1057,120960977617043),(1058,6715123807319443030070),(1059,120960977158219),(1061,9150688575525389566132),(1063,1612416766616289350),(1064,1040455772025438313),(1065,139104597278913),(1066,14020088508102268911676),(1067,1094495120404332698),(1068,13577366650333239574576),(1069,9187505493132019597506),(1070,13872496542762007986201),(1071,6789194545579405934697),(1072,1058442130840731787),(1074,193521630584924),(1075,1139544861244612796),(1076,8634067138824306376842),(1077,1053962723422060682),(1078,84629271881429188815798289),(1079,7121262964902592127030),(1081,13356005721448725102666),(1082,12765628834750780399645),(1083,16443154602),(1084,36574249231379233229168666),(1085,71333560152741101678542877),(1087,15100919961),(1088,129205234163866),(1090,130307229155533),(1091,16980091054),(1092,13208413754460270772294),(1093,106392593258419289309585438),(1094,37783212016548400826384464),(1097,4464634540575601393744),(1098,73148092724470731120984203),(1100,106115221553325),(1101,15100919953),(1104,1139544861915447469),(1105,1585329197751697425),(1106,4169450602750334599185),(1107,4169450602750603296816),(1108,14020088512500852293692),(1112,133602072543379),(1113,508966138500882520),(1114,1090000317876617386),(1115,1080994218402029740),(1116,4169432588351825117201),(1117,12618090910408166268950),(1119,9298248963432396005392),(1120,1089988771796639923),(1121,1139544858761240749),(1122,106115490054193),(1123,4612172460519363936285),(1124,1085463729074946190),(1126,1139544860908757171),(1127,1860045476553515050),(1130,133603280724138),(1131,1058470171877171338),(1132,869298094457921712),(1133,819708464468508697),(1135,1040428282691272873),(1136,869298644146520118),(1137,564558995521729838427049132200),(1139,9298240006267967209642),(1141,9298023808193931911324),(1142,864770300876300352),(1143,8929093426470473384082),(1144,9298240006267967193242),(1145,1504258906229702670),(1146,1657386792259026961),(1148,1504264404458881038),(1149,8412584591307564245127),(1150,564559297937638673671957897362),(1151,8412526042313250930856),(1153,873801693615481002),(1154,85221816000646),(1157,6936786516416486768670),(1158,98967590600734),(1159,9335169527061367193780),(1161,1035945574924869696),(1163,37783396497499936803749944),(1164,1139516820946280621),(1165,864790096045736000),(1166,7084360468456138932288),(1168,14429241374),(1169,12416622762),(1170,101716571013289),(1171,1860043827621675046),(1172,9335142472474495918250),(1173,623996741945458426917663637672),(1177,37783396492990289057087513),(1178,3800466176732373319702),(1179,8486321992267675230262),(1180,76473561182700541968744619),(1182,100065357152390),(1183,100067639132328),(1184,129207784521903),(1185,15033876576),(1187,76473413581726355199271084),(1189,285109466728304451660281540710234516763271520292315150),(1190,788223404620783751),(1191,96768768532615),(1192,1085466478122491934),(1193,130303873359902),(1194,15235211294),(1195,139101174431920),(1196,477901681466868679923292930078),(1197,6752319075129434103838),(1198,123709823844433),(1199,12281905182),(1200,100611824230430),(1201,1121502422503882782),(1204,9298167934925336166493),(1205,7121276478999942758446),(1208,614091105974070521880817033383),(1210,15385147569556775731260),(1211,13023964328121953124412),(1212,4169428084752198066198),(1213,106110456045598),(1214,37783396492990288788684829),(1215,12281757726),(1216,100611152994334),(1217,12281626654),(1219,9150675058121249792105),(1220,69521647212432485109850214),(1221,1116991675178483832),(1223,37783101309056312416796689),(1225,1661876646850379798),(1226,9298249001915302977622),(1227,105565397893184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72425880ed12b9 0xfc40282b70bda 0x16540c2818908ea 0xf6c13c80250e02) (w 0x250c097862b0a42 0xfe3d6809907ca 0x107402ec3190615 0x240c1ed81c901da)) (q (w 0xd41e882fd007e 0x4bc01285950c56 0x40c49e87bd0f5a 0x250c0db806b020a) (w 0x43428f852107ca 0xfa41f3810f0222 0x9e40ce827d07b6 0xd604c83e10162))) (q (q (w 0x46a01fc7bd1205 0x150438284af08ae 0xd4c26586010402 0x1ac437787bd07a2) (w 0x18638186fb0df2 0x1ac437780830c05 0x112a043c2a70df2 0x13dc016830b078e)) (q (w 0x1bf40b481c70a06 0x18404384c90842 0x23f40fd82110e06 0xfc0e482b503b2) (w 0x6dc155827103e6 0x18c408181050f7a 0x1bec0968651025e 0x20c2f4403f854e)))) (q (q (q (w 0x1ac437782fd08ea 0x86a030c2a70df2 0x13ba041c37906ee 0x2bc10d84d10126) (w 0x23ec03083d10106 0x18c4084851b056a 0x1bec0968651025e 0x1c12030c185054e)) (q (w 0xadc11b88090116 0xfc0c4826d00c2 0x1be431886510df6 0xd415386ef0d62) (w 0x1ac0828103127a 0x9e401287010b2a 0xfa41ed827d033a 0x434088810f07ce))) (q (q (w 0x4b409785210a3e 0x6dc1f080b10f5a 0xd604c83e51286 0x120425484290f81) (w 0xb8201fc1910fba 0x18ac35380618676 0x18c4030870280d7 0x17c030c06b054e)) (q (w 0x12a423e8449038e 0x24fc0fd803f060e 0x20b40f981d503b2 0x64413880a104ea) (w 0x4bc05887bd006a 0xf941f0851f1286 0x1c042ca851b07b6 0x26413c87ad004a))))) (q (q (q (q (w 0x940308700806b 0x1374382403f8f5a 0x208c35340618e06 0x18603082a700d7) (w 0x11240e3805f007e 0x24fc23e81fb0856 0x20b40ea81d90952 0x942ca851b060e)) (q (w 0x7cc16087ad025e 0xe1c26288728107 0x3042f687c3100a 0x107434b84b10726) (w 0xc2c18c85690676 0x146c411848505fa 0x192c315868f0d4e 0x4b409780250e02))) (q (q (w 0x176a043c1b70f5a 0xa9c318833b00ce 0x121417e812f010e 0x1eb40128701036e) (w 0x21bc153897a810f 0x1eb401287010b2a 0x24e2a084b10117 0x72404385230c42)) (q (w 0xd40fd8923056e 0x6dc2428105079e 0x9c405082750106 0x1eb4012870104f2) (w 0xb4447e8902810f 0x41404180870616 0x165413880a104ea 0x20e16087ad04f2)))) (q (q (q (w 0x13fc030c51b00c1 0xadc043c8090782 0xb2c0c4812d11f6 0xc6420e82cf05a2) (w 0x64418583ed0f5a 0xb042ca818f027e 0x1eb4043821a81db 0x18341b3408789b6)) (q (w 0x9b40fd83d300c2 0x4fc05780ed010e 0x4b404c810904f2 0x186429181890582) (w 0x61417e8475100a 0x9438081b7090a 0xb3c16882cb006a 0xfb43d68319083a))) (q (q (w 0x20c0c781910616 0x29413940878b2a 0xfb404381031086 0x6440c782790616) (w 0xada041c5950106 0x1662043c26103b2 0x11a2057c4d909fa 0x25c08340ed85f2)) (q (w 0x9c4139821b031e 0x9d40278106812f 0x644186410d8142 0x1654041810d031e) (w 0x20e04c810904f2 0x1a9c34b80c11175 0x1bca087c64b0d1e 0xa9c31841118a96)))))) (q (q (q (q (q (w 0x94380897b0676 0x2f4091411b8f5a 0x18c432886f300ce 0x1f740db413b854e) (w 0x12020cfc483090a 0x7b60c881cb8856 0xeec0588875021d 0x4b41c98417076e)) (q (w 0x1fdc1dc410f8f5a 0xee20fac6970d42 0x1c0c41d86fd0842 0x146422681f5054e) (w 0x136c27a84f7021e 0x16dc3c687cf0a46 0x12c42f685ef0f86 0xd404c82b70392))) (q (q (w 0x6dc0128701033e 0x165413c808303da 0x43e3d6812f0236 0x62413880a10679) (w 0x21c087825b127e 0x13e43d6859504f2 0x24fc0c4808c821f 0xa9c37e41ed8b2a)) (q (w 0xe6441c42018d42 0x1aa422785130d42 0x140c08842038c96 0x1c1422785130dfa) (w 0xadc11b8203054e 0x15043ca84b10392 0x148c44686210c3e 0x67c096803504f2)))) (q (q (q (w 0x165401287010106 0x1eb4097811b021e 0x3041cc88128407 0x1a3c3548697047a) (w 0x1eb401287010c96 0xb7c4c984ac8413 0x20ac088844f017a 0x82415386510e0a)) (q (w 0x130c27f84fd0402 0x4bc08d820300c2 0x1c04041819f025a 0x43c2ca87ad004a) (w 0x12143ee86fe8107 0x2314258410f8906 0x23e417e810f033f 0x4cc31881a500ce))) (q (q (w 0x26408482790b2a 0x15042df87e3066e 0x1c0401a88650b8a 0x20c4a187ad004a) (w 0x15f40e94203854e 0xcdc3cd84b102ea 0x8360c8890283a7 0x121408786ff0582)) (q (w 0x80c03b81df03a6 0x165415386b10df2 0x67413c82ab054a 0x17142a0809904fa) (w 0x94380803510ca 0x43e04189430f5a 0x77c24284e30d45 0xa942ca862b03a6))))) (q (q (q (q (w 0x9f40ce82790556 0x21942e285410132 0x1eb40128701006a 0x1a7434480831286) (w 0x7ec353419d821e 0x7cc20f88fd0992 0x28423e84e30582 0x1a8c0c887dd04e2)) (q (w 0x165424184850a3a 0x21942df85fb04f2 0x1eb40128701006a 0x43c34f80831286) (w 0x1dc09981a5033e 0x21942e28541033a 0x1eb40128701066e 0xd404c810904f2))) (q (q (w 0x229a01ac0831286 0x5a44184083868a 0x250c29b80b08133 0x22c409780f10206) (w 0x5744188075127a 0x70c0e0819311be 0xa1c159893f040e 0x9438082850506)) (q (w 0xbf40c8847d0f5a 0x182087c5950fba 0x71c02f803f09ee 0x24f40fd883102d2) (w 0x7cc02781df11fa 0x9c405082751206 0x11f41608433021e 0x12140db81910fba)))) (q (q (q (w 0x9438085950906 0x26409e403f8f5a 0x71c47382c1009e 0x72c17e832d00be) (w 0x7ec03085ed0fc6 0x22c49f86c90962 0x146c0e481d503b2 0xd43d680250e02)) (q (w 0x2841388595007e 0xb243e2408b84ea 0x250a04cc2c50582 0x23e4087c11b025e) (w 0x1eb40128701065a 0x1c0419b810e8237 0x1d2087c7ad004a 0x704015812f0752))) (q (q (w 0x240c14288e70386 0x1eb401285950132 0x1edc432402b8a36 0xac4a183e50a52) (w 0x1c044818287040e 0x165404c803f006a 0xae28d87ad004a 0x1eb401582b30115)) (q (w 0x108415387028057 0x2292045c1b70fee 0xa9c318865111b6 0x494094820b1286) (w 0x72401f80250e02 0x4f63d6859503be 0x61a0aec7f70401 0x11d4258801d0336))))))) (q (q (q (q (q (q (w 0x20142a0811b0656 0x188407c80f70fc6 0xf8442a86b70c32 0x1eb40128701054a) (w 0xc04087803f006a 0x2c200ec02b036e 0x250c078810104ae 0x1c04143812904ea)) (q (w 0x6dc01a87ad004a 0x643e840f78056 0x44c49e80a90156 0x9d40788105022a) (w 0x2ac3e840f98142 0x61e08a81130152 0xf601e80410235 0xe07d80030ab1))) (q (q (w 0xc04784f511dd 0x1aa40c380f1007a 0x237c100844f00ca 0x3e41428283127e) (w 0x4bc096862b0c96 0x21940e481751286 0x15043dc84b1095a 0x1884311855d0fc6)) (q (w 0x165442a86250c32 0xd43d680250e02 0x43c01581b7007e 0x74058869d0d12) (w 0xf634980f7040e 0xf4c05284d711dd 0x7405887ad04ee 0x3dc103803d07b6)))) (q (q (q (w 0x183403040658d26 0x250c1ed802b03ea 0x3dc103803d07ca 0x1f3c29285ed0f1a) (w 0x1c0408784ad0bde 0xfc01a87ad004a 0x1a5c16f801a814b 0x17b405284c309fe)) (q (w 0x1eb40128701095a 0x1a2408781b7007e 0x3dc103803d07ce 0x6e015843b0d26) (w 0x12c4054807b01cd 0x18c2aa85410a72 0xe243f785b50b62 0x183434b80c10572))) (q (q (w 0x114422986a90b2e 0x94380801b089e 0x1a74344810f007e 0xf9c1f483db0d1e) (w 0x4b4325812f0c56 0x81c01e83e51286 0x6e3d6869301ee 0x140c01682fb0895)) (q (w 0x5a441681c709ee 0xe4c00d86a109fa 0xac0128595083a 0x1ef43d683e51286) (w 0x24f400c803d07b6 0x2c40328103020a 0x1a4c07b8207003a 0xb4236844a8037))))) (q (q (q (q (w 0x20b40e384f703b2 0x200a016c4fd02d2 0xb4100820909ea 0x1ef4096802b0b2a) (w 0x40c082893d07b6 0xb3400e80b100ca 0xf944a1812f0036 0x1a4c07b8207007a)) (q (w 0x245a00dc7ad004a 0x184354844f047a 0xd43d680250e02 0x804016c68f007e) (w 0x18e27f850309f2 0x250c096864b0036 0x3dc103803d07ca 0x1ca41c5401b8f5a))) (q (q (w 0x16842b287bf0276 0x18c4033832f0b4e 0xa9c32886f3017a 0x2ac2aa80e8807b) (w 0x14944a586250482 0x13dc03087050222 0xf416f86fd09fa 0x9438086f3017a)) (q (w 0xac0db803f006a 0x2c437c86b1021e 0x19c0968651003a 0xf6c3d6812f0c62) (w 0x1bbc07b820707ce 0x177a01ec01b054e 0x1843828525089e 0x140c10084ff09f2)))) (q (q (q (w 0xd40128701007a 0xa9c3d6810f007e 0xb7c422403d8036 0x3e447088df0402) (w 0x12c425681c9039e 0x15743f18541065e 0x215431286190c42 0x18c43288067007a)) (q (w 0x1c042ca812f025a 0xfc01a87ad004a 0x1ac4087802b036e 0x81c00e80b10df2) (w 0x6c15386ef01ee 0x764bb88648037 0x81c00d894307ca 0x1c0401581b701ee))) (q (q (w 0x6e01a87ad004a 0x1eb4012801d0e01 0x6c0c881b7006a 0x211c23a401d8b2a) (w 0x1c9a015c619100a 0xbf437983d7017a 0x17ec2a0847502b2 0x17140e687c3100a)) (q (w 0x236c20988a50b7e 0x18c432883450056 0xa1c09381250202 0xf941ee82070162) (w 0x94380801d07b6 0x6dc0c2803f0f5a 0x1a3c2ca801b0322 0x13942868458803b)))))) (q (q (q (q (q (w 0x72415b88090e0a 0x1ac437784b1095a 0x1c02015c6fb0df2 0x4bc31880250676) (w 0xf63d6801d1286 0xe1c21e86150221 0x48a032c6f30716 0x2c203dc11500f2)) (q (w 0xd4c03d80f507b2 0x1a3c37980bd00ca 0x4bc3188129040e 0x1963d6812d0ca2) (w 0x22c42b83010161 0x6dc03285030402 0x11d425884ad05fa 0x1f0c402854108e6))) (q (q (w 0x186431085650aba 0x9438088550c4a 0x6dc0c2803f006a 0x250c2ca801b0322) (w 0x19601e87ad003a 0xf4c1b184f900c1 0x201401a86190a4a 0xf6c1ea82fd08ea)) (q (w 0x81c03283e10162 0x61400e89430252 0x165400d8191036e 0x1c0a052c7ad007e) (w 0x165c27a853d09c2 0xe2c1c382e50222 0x73405286f3017a 0x18642588525039e)))) (q (q (q (w 0x178c40287bf0bda 0xf4c17e835308ea 0xf841f380b107aa 0x1c0403283db07d2) (w 0x61401f8035004a 0x165400d8191036e 0x1be435886ef0d1e 0x4bc3188129040e)) (q (w 0x744a1812d0ca2 0x2162032c03d0f5a 0x22c0e48473101a 0x13dc4048201056e) (w 0x61401f80250e02 0x16540c881b70312 0x9ac01e87ad0df6 0x48a052c01b00ca))) (q (q (w 0x7240e2856500be 0x149436481690c4a 0x165405280610a12 0xfc01a80250e02) (w 0xe0c03280f1007a 0x250c0968651017a 0x29634787ad003a 0x14941a984db015d)) (q (w 0x17bc3e187cf070e 0x44422784ad0bda 0x13f427a82010e0a 0xd40128701014a) (w 0x9b401e8191007e 0x4b432880bd0706 0x744a1868f0f5a 0x63c0328103127a))))) (q (q (q (q (w 0x12c2052c5950036 0x15942ae854100f6 0x1ee42a86250c42 0x2f405280b110f6) (w 0x6dc01f80350e02 0x16540c881890946 0x81c347851b004a 0x194409786310252)) (q (w 0x1eb400e8943025a 0x19413580f1007a 0xac29240a58036 0x20143ca85ed0c32) (w 0x24f404584730bc6 0xf9c058810309fe 0x9438083e907c2 0x63c0c2803f006a))) (q (q (w 0x4a410381b70312 0x4b4328812f0c62 0x140c100826b007a 0x744a180a50de6) (w 0x6c0c880650f5a 0x73c258402b8b2a 0x2e42ae8541030e 0x215403d86250c42)) (q (w 0xf403280f10056 0x4b410386310ca2 0x744a18129025e 0x1a3c37786b10df2) (w 0xd43d680250e02 0x6c0c881b7007e 0x2fc0c3401d8b2a 0x4a409682070c96)))) (q (q (q (w 0x1a4c3d684111286 0xae153869d0d12 0x1a5c28184ff02b9 0x250c096864b0182) (w 0x6c0c887ad07ca 0xf600e82a70b2a 0x2c4032c10107a9 0x81c094894307ba)) (q (w 0x73c01583db007a 0x11cc23a84b105fa 0x157440285410f72 0x189430c86210c46) (w 0xd43d680250e02 0x6440db8185007e 0xae00e85950036 0x4041ea804504e5))) (q (q (w 0x4a44a183dd0162 0x63c3d68287024a 0x165400d81890322 0x18c34b403d87b6) (w 0x250c096864b0182 0x215401e820707ca 0xd43d680250e02 0x165400d8191036e)) (q (w 0xaa01ec01d054e 0x1c0403b803d12f6 0x7415387ad004a 0x18942ae81128057) (w 0xf94463885501be 0x4ac4a182070c96 0xac315812f024e 0xd43d680250e02)))))))) (q (q (q (q (q (q (q (w 0x6c0c881b7007e 0xae00e82a70b2a 0x45c20883170075 0x1894311855d0f72) (w 0x21541d1839d01be 0x192c1f288c7017e 0x49c0958943040e 0x1eb40128701025e)) (q (w 0x6440db803f006a 0x1a2434985950036 0x24400e82a70d3a 0xc04001403b8056) (w 0x2443448693017e 0x11d4020801d054e 0xec01e8619100a 0x6440db803f030a))) (q (q (w 0xae01585950036 0x1c04096888b1285 0x7415387ad004a 0x114015864a808b) (w 0xec01e86230f72 0x12c2015c01d054e 0x39408b807f00fa 0x11d201dc55b0aa6)) (q (w 0x215430c88050602 0x1eb40128701006a 0x6440db803f030a 0x216201ec5950036) (w 0xc0c381cf021e 0x1a743448693007a 0x215431085410ab6 0x1eb40128701006a)))) (q (q (q (w 0x165400d8191036e 0xe00e82a70c56 0x1e4182843d065d 0xb8c08784b1095a) (w 0xfac1f685d905aa 0x8f411d83d50a76 0x2c07880550472 0x44c08b803b0162)) (q (w 0x23c054881f127a 0x1a2434f818f0006 0x16942ad802b0d3a 0xbf423986210a82) (w 0x215430c880508ea 0x1eb40128701006a 0x6440db803f030a 0xa9c31585950036))) (q (q (w 0x42406e8133003a 0x10402981148007 0x841118590807b 0x12b42b582e705da) (w 0x73c0408079028a 0xcc31085410f9e 0x25ec42c402180ae 0x2b405580210067)) (q (w 0x1a4c08a811302a6 0x154c015869d0d12 0xf400186210a82 0x215430c880508ea) (w 0x6143d680250e02 0x6c0c881b7007e 0x18ac01a855b0b2a 0x3ea010c01d054e))))) (q (q (q (q (w 0x1062a385570602 0x15401d82390476 0x1eb401287010216 0xa9c34e8689036e) (w 0xee000855b007a 0x1c040e781cd0081 0x1a7434487ad004a 0xec08b80ab0066)) (q (w 0xf400180010042 0xac00e82a70c56 0x11d431085410ab6 0xd442a8619100a) (w 0x6143d680250e02 0x6c0c881b7007e 0x21944a140018b2a 0x1eb40128701025e))) (q (q (w 0x4a445189428007 0xc3158001040e 0xa9c3d680250e02 0x258c15b4001803a) (w 0x250c3d583a50d52 0x49c094813d0c56 0x1eb40128701050e 0xa9c2ca801b0312)) (q (w 0x3b428c4003803a 0x72436484db09ee 0x8619982b7010e 0x84135805d07a9) (w 0xd4012870112c6 0x6240c8818f007e 0x7415385950036 0xb2010c7ad083a)))) (q (q (q (w 0x1a5c281820109fe 0xe4c01086a90732 0x182016c01d054e 0x1824350851309fa) (w 0x5140e681a30f62 0x14c05580370ad6 0x21b42c880e901d6 0x94380850b047a)) (q (w 0x61401f80350f5a 0x165400d8191036e 0xa9c34e86890d26 0x67a019c02b003a) (w 0x2014087826b0bda 0xbf41a9847506f6 0xef434b8327070e 0x8420d83b110b6))) (q (q (w 0xb401986a912c6 0x4bc3de862b00b2 0xf841f389430162 0x41ed83e507d2) (w 0xfc38085530b66 0x128c0db818f030a 0x165400d81910312 0x1a7c28d87ad004a)) (q (w 0x81c015801d054e 0x13d422b40018006 0x74153869f0042 0x113c10040218f7a) (w 0x18411e851509fa 0x2c401680210d52 0xf6c1f283e11286 0x11d442a852505fa)))))) (q (q (q (q (q (w 0x430885e70c46 0x943808003040e 0x61401f80350f5a 0x165400d8191036e) (w 0x1aa2000c01d054e 0x2c401680210066 0x4bc103862b07c2 0x155400e82a70252)) (q (w 0x11d418782fd0b96 0xf6c0c285bf100a 0x215401f852506e2 0x6dc00085c10f9e) (w 0xd42ca801b0322 0xe3d680250e02 0xf940588065040d 0xf6c001894307ba))) (q (q (w 0x1f3c23a885505fa 0x42df85c1100a 0xd43d680250e02 0x6440db8185007e) (w 0x25d2000c5950036 0x250c10385c107ca 0x192c0968125008a 0x6dc00e82a70002)) (q (w 0x1c0401a801b0322 0x63d68595004a 0xe28084fb00d5 0x9dc13a828f0191) (w 0xa2c0fc826e8037 0x7140ed80c8803b 0x32c0b28073046a 0x7940f480c88043)))) (q (q (q (w 0xb60ff82708057 0xce14380fd04dd 0x1aa4207879d0f45 0x13ec4b080030d42) (w 0x1a94000851b0a0a 0xd634d87f3004a 0x15b201bc5c710b1 0x255423e403b82ca)) (q (w 0x243201ec19112a6 0x1fca01fc09d0f6a 0x15b2020c02512a2 0xa404d8045808e) (w 0x14c427d84f280a7 0x53425282cf064a 0x22d202ac5010296 0x17c19682fd0a0a))) (q (q (w 0x1f8c02a81910f52 0x72419d84b10bda 0x1a943d6815b0a02 0x15624187f303ba) (w 0x128c0c885bd11cd 0x7743d6814b00aa 0xdb40b940558fe6 0x18642878511098e)) (q (w 0x20143ca880b0bda 0x1fdc22784730bc6 0x121434e86890d26 0x1aa402bc6a70d46) (w 0x16635584fb0006 0x208c22781310d49 0x69411b85130a2a 0x7d202ec2150d52))))) (q (q (q (q (w 0x113428a86070f1a 0xb7416340618d52 0x4e42178581087e 0x131c264809506aa) (w 0x14bc35588230916 0x11dc23984830622 0x181c3c688050bf6 0x854109806100ba)) (q (w 0x1a24349890d040a 0x614348829f0d3a 0x8ac11b86a30312 0x141435087f70d4e) (w 0xe6428087f30322 0x69432584fb0d52 0x1763d685070d2e 0x12f4352844f03e9))) (q (q (w 0x1e3440284730906 0x1a843ed87f70d46 0x141c4c0869680c3 0xccc0e2805f065e) (w 0x11cc2f385a50982 0x113c35284bd0906 0x1fdc03086070a2a 0x5f43f987db0d46)) (q (w 0x8bc11b82510302 0xe6428085050d42 0x69432585070d2e 0x14bc02c40618d52) (w 0x69c0c681a91096 0x9412586a5121a 0x1404350806100ba 0x251a02ec1850a0a)))) (q (q (q (w 0x824100406182a2 0x13cc031c4fd09fe 0x129416783250a62 0x1aac3d68595002a) (w 0x18c42540658002 0x52c1ff80650a5e 0x1aac27180611216 0x400a82b50562)) (q (w 0x18e0d287ad0b2a 0x19612889250fe5 0x194486828504c9 0x8ac02e82711246) (w 0x1760d2806309f6 0x18e32583991305 0x226c33483e50d35 0xe6445d4065824e))) (q (q (w 0x1de148890c80d7 0x115448788b709e5 0xe941a287a080f3 0x181c113892680f7) (w 0x113c3fb85111052 0x1a9c26d87010d1e 0x54144845509d2 0x255c0ec8919127e)) (q (w 0x165402e80010d56 0x1e2c252407d8f5a 0xd6405883ef0e4a 0x140c34b83b306a6) (w 0x1ec4a1807d0d42 0x18ac380868f047a 0x1a9c26d86a903be 0x54144845509d2))))))) (q (q (q (q (q (q (w 0x255c0ec8919127e 0x1eb402e80010d56 0xbaa03fc5950322 0x136c354807d1242) (w 0x64448c828908aa 0x192c0968943068a 0x255c0ef862b00fe 0x1c0402e80010d56)) (q (w 0x1f63d68595002a 0x1f3444982d710a1 0x1aa42818697072a 0x13a41fb84db0372) (w 0x246449f828908aa 0x250c1a2819103b2 0x18ac03f864b025a 0x4355895703be))) (q (q (w 0x165400a870100ba 0x1a3c03e82250f5a 0x12cc40884c88103 0x204100844f0fee) (w 0x250c1a2807d043e 0x1a9c03f864b025a 0x64422a84db09d2 0xa2400a87010d1e)) (q (w 0x76448c893f0392 0x1aac4ab81df0c56 0x16543d6805d0002 0xf3c086407d8d52) (w 0x1c04049860080ff 0x7243d68595002a 0x2c428184068103 0x204266883110ce)))) (q (q (q (w 0x107c0f9852f0906 0x14c408c807f0902 0x5443b845504ea 0xa2413881fb0d4e) (w 0x255c0ec8919127e 0x165402e80010d56 0x14344ac408b8f5a 0x13240458943114a)) (q (w 0x1fc240841f0102 0x120c1ed81190d4e 0x14c422a81f303f6 0x21dc13a82710a5e) (w 0x5438086a900fa 0x246449f81c90512 0x255c0ef862b03b2 0x1eb402e80010d56))) (q (q (w 0x20c4a1407d8b2a 0x120c1ed81910116 0x13ac33983bf08aa 0x76449f862b00fa) (w 0x255c48c81c903be 0x5438086ab0512 0x1743d685950002 0x2c008856c802b)) (q (w 0x1f6034862a8023 0x72040c9510381 0x13ec00a401d81fe 0xf8430588a88107) (w 0x1aac14680768117 0x56c35383590116 0x19a434c85010d2e 0x3f40818507046a))))) (q (q (q (q (w 0x9dc13c80f10136 0x20c354805d0142 0x28203bc01503fa 0x7f4138408f910e) (w 0x22e1ac808a8123 0x1a6428086970d4e 0x9dc07881030a0e 0x23c355809104f2)) (q (w 0x1dc3f980330cd2 0x20c354801503fa 0x3fc01d87f28067 0x239a01dc015050e) (w 0x1fcc01f8025050a 0x4142b6816502c2 0x174355808b0d32 0x3c413c80830d52))) (q (q (w 0x1a5c28086a70b7a 0xec33480150a0e 0x256a01dc03304ee 0xec443828d0522) (w 0xa4482403b802a 0x20b40e3890d03b6 0x44443828d0522 0xa4022403f8066)) (q (w 0x1a8c0da80b4808b 0x1a94473844f00b2 0x1fcc3468025050a 0x1aac0018045038e) (w 0x1a9c01d8235007e 0x14142de85010d42 0x20c354801500ba 0xee13b82790066)))) (q (q (q (w 0x7440df80710c55 0x20dc3d4403f8392 0xb7c19d80d6808b 0x76c227862b11ea) (w 0x1a8434b805f0392 0x141428381c70382 0x3240ad80810d4a 0x20c354869f0522)) (q (w 0x1de01d801503f2 0x1a7c14e88fd0381 0x540fc80330022 0x120c242847e811f) (w 0x1c4315833b0d92 0x1a8a01fc03f0096 0x23c40e8833b0d9e 0x15b44a685bd0c56))) (q (q (w 0x23c1438691007e 0x1aac13482790296 0x7fc35380771046 0x7e404086a50106) (w 0xfe01980150076 0xfc06481ab0381 0xfe00a803b0d3e 0x1a8c047c48503cd)) (q (w 0x6fc3d486a10392 0x204352803f0fe2 0x1aac0fc81f30d52 0x7fc35380771046) (w 0xfe04180150076 0x110422784270d49 0x1fdc26486010baa 0x324350803d035e)))))) (q (q (q (q (q (w 0xfc0ab815b02ce 0x1aa434f80771046 0x7fc35381f30106 0x239a01fc0150076) (w 0x14143f980251062 0x141400a4077802a 0x13243fb86a10103 0x121429286190bf6)) (q (w 0x208c35280770d46 0x221c01282850d56 0x7fc353803f0fe6 0x20c00a803b03e6) (w 0x113c05a403b84f2 0x2544481403f89ba 0x943f9803b0022 0x1ffc00a40778066))) (q (q (w 0x1de03b80918076 0x20c354844f0d4a 0x25601d82708127 0x12142d4836f02e5) (w 0x1e40d6890e814b 0x29435589570153 0x150430386190f46 0x132441486010bf6)) (q (w 0x1a2434986a30fee 0x20c354805d0d3a 0x5401d802d0d4e 0x1a9404a81f30122) (w 0x260a052c09300ee 0x17c43ca87a300de 0x23f44878483095e 0x17434f89570392)))) (q (q (q (w 0xcc00880830d52 0x24400a803b005a 0x24c03b86a5012a 0x6b423e40918d22) (w 0x20c402e82b711ce 0x5401d802d0876 0x24434880a500ee 0x29602e82b68123)) (q (w 0x20b40ed80550c55 0x1a7c01e80c908fa 0x9d40198011002a 0x4d201ec7f30076) (w 0x2224243801f0a76 0x90c2ea81e70882 0x20a430082ad047e 0xf435187f70992))) (q (q (w 0x7cc04882ab0542 0x24c03b86a5012a 0x1a74344843b1062 0x1a9c04186a9043a) (w 0x25fc00a803b005a 0x16f4240401f802a 0x136c298811900fe 0x1a9c00f882304ea)) (q (w 0x20c00a803b005a 0x7e402e89570152 0x1a9c00f882304e2 0x5401d8083005a) (w 0x2a441640558956 0x1fcc0408831007a 0xcc00884ab00aa 0x208c13881f904ea))))) (q (q (q (q (w 0x20c01686a7003e 0x1fca00fc0150076 0x1a940128041105a 0x9c413a81f9003e) (w 0x5401980110076 0x7e3d388588023 0xb617e83d90d31 0x614352807900b1)) (q (w 0x13ec00881910312 0xce00a85050d42 0x1040e280230305 0x324118856d0066) (w 0x17434f81f903fa 0x440c78189002a 0xf602982348077 0x2434020815b038a))) (q (q (w 0x440c4801500ba 0x1740de803c8083 0xb6201ec011002a 0x181c0748513014e) (w 0x9141cc87c70a9e 0x8d405980cb0c96 0x1a4400a805d02ca 0x136c12c40538fe6)) (q (w 0x8d434c809702ae 0x15b404d80fd0206 0x5402e804100a6 0x1fcc1398011031e) (w 0x20940cb86988083 0x11042b685d10206 0x63c00a815702ca 0x1f1c30340558022)))) (q (q (q (w 0x192c12283990a26 0x26c0f8856d0042 0x15411a81c50166 0x113c0a6845509b6) (w 0x104352803300b2 0x1a7c01d8273007a 0x624348818500ba 0x13ec35486a7031e)) (q (w 0x1a843fb85070d2e 0x1fcc0c880150a0a 0x136c02a40218022 0x3f40818235012e) (w 0x2434029856d0136 0x174139803d02fe 0x1fcc0c78189002a 0x113435486a10022))) (q (q (w 0xccc24187a48077 0x16942f0832f08e6 0x7d416f85d70ba2 0xcc0bf846700be) (w 0x113401d81f90192 0x1a8434b87f70042 0x1a7c28284fb0a0e 0x1a8c0c48185002a)) (q (w 0x1a9c00887f30322 0x1f1c2c682ae8043 0x192c12283990077 0x32c35086a90392) (w 0x141427d80b3129e 0x59428382350d2e 0x1fcc348801500ba 0x44010826704f2))))))))) (q (q (q (q (q (q (q (w 0x72413c803a807b 0x1aa41cc8691048a 0x1a6201dc01509f6 0x181c42187c300d6) (w 0xc29f851307b6 0xec32540038d56 0x2cc11980c7038a 0x63c01e856d0042)) (q (w 0xee00a80110fe6 0x25c4020c92b0499 0x243414680590d4a 0x61434f815b0372) (w 0x10ec00881910312 0xa029c01509f6 0x5427d86a90732 0x1ac01684768007))) (q (q (w 0x440c287c3100a 0x1454018885e805b 0xb42a7860701d6 0xe64001828d121a) (w 0xec32581bb048a 0x8d4059809f018e 0x17427d86a900a6 0x1a8c0c48691002a)) (q (w 0x9ac13382790d4e 0x63c01e856d0042 0x443f981910fee 0x54283869712fe) (w 0x52010c0150a02 0x25ec2e7402d8a02 0x141c350869705be 0x17415b81c90a0a)))) (q (q (q (w 0x8401286a5002a 0x181a018c08302ae 0x1a5c03787a30886 0x56c0b186a10a0e) (w 0xa241418823121a 0x20c3548031034e 0x1a94008801502ae 0xb43538021004a)) (q (w 0xb741aa83728063 0x1f3c1c483870a4a 0x90430386090f86 0x192c03180030f46) (w 0x1a24349809f018e 0x2cc01080250d4a 0x1a5c35485050d42 0x13ec41186ab0a0e))) (q (q (w 0xd4c3fd4003802a 0x1ac1c388a90d32 0x181c30487c30f9e 0x32c32580630f46) (w 0x24340b780030ada 0xa2414186ab1046 0x1a94008827904d6 0x2cc01686a7004a)) (q (w 0x1a8401087b5046a 0x1a5c27d86a90a0a 0x5402e80310a0e 0x7a403e868c8007) (w 0x2cc01286a503b2 0x8415b85050d42 0x15b4065864b0732 0x8d400182730136))))) (q (q (q (q (w 0x13ec35485070d2e 0xee00a805d0062 0x7bc44d80650069 0x61435580590322) (w 0x8401286a50022 0xd600a85050d42 0x226c34d897b1269 0x8401286a503de)) (q (w 0x136c30387a2807b 0xf40c884550f8e 0x192c1cc803b006a 0xadc04d856d0196) (w 0x1aa434b800304e6 0x141c05987b50d42 0xc411a850509f6 0x4400a805d005a))) (q (q (w 0xe01080250d4a 0x3240c487df0845 0x9b4010805d0d3e 0xb600a80030022) (w 0x7fc01080250065 0xc008826703f2 0x2940104031802a 0xce008800304ce)) (q (w 0x141435080690d19 0x1aa4283869700de 0x1a7c015862b09f6 0x943528033002a) (w 0xd601880210006 0x145426f80e106ad 0x17c42a687950a1e 0x2dc19d84b30bf2)))) (q (q (q (w 0x21fc334864b006a 0x113c45c869b0cd6 0x1a84354869700de 0x18ac28284fb0a0e) (w 0xc401981c90056 0x15b400c802d02de 0xc0ff81fd0d4e 0x1a7434486930d3e)) (q (w 0x8401286a5002a 0x208c02b897e8007 0xa2435585010d4e 0x1a940c2801504e6) (w 0x6540268021004a 0x6628580110006 0x141403c80590d41 0x8401286a5030a))) (q (q (w 0x7fc001818b032a 0x44133801503f2 0x544af850b0032 0x4614682728007) (w 0x196c00780130c99 0x164a00cc65b0012 0x1d94009800f0012 0xae0c480a08043)) (q (w 0xb60098009027d 0x9c2018c3010e85 0xa2429740338512 0xee24684cc806b) (w 0xf606280bb0cad 0x3c00980090d7d 0x194405e86f280a7 0x1d54029403d807a)))))) (q (q (q (q (q (w 0x4c004856e80a7 0x15da02ac763001e 0xa8c00140578026 0x176154800280b3) (w 0xcb416f83010edd 0x15143034063865e 0x2494491826480cb 0x1ae4a7807480d3)) (q (w 0xd92037c03d0d2d 0x190a03ac4d90146 0x1c1a03bc339066e 0x60008015054e) (w 0x103c1a283950f01 0x30432540158822 0x71203ec383007a 0xb2040c1db02b6))) (q (q (w 0x15a016c155001e 0xcdc2cd40578ed2 0x1e0c1ee874c8107 0x19241ee86388123) (w 0x1400381068127 0x3c0648010812b 0x28e10880d8812f 0x3c00480130b15)) (q (w 0x240098578814b 0xf743a540a7801e 0xa4448d40ab8efa 0x1e40f580d8815b) (w 0x7ba057c2890faa 0x1af205ac14d02a2 0x26009800f0012 0x22007c767014d)))) (q (q (q (w 0xb401940098e8e 0x29e3ea80c90027 0x2de3c483e50d09 0x103c20883370f25) (w 0x7dc3a740b98816 0x19dc3a986bb0e9a 0x149a05dc71f0ea2 0x2fe3a0873f132a)) (q (w 0x97413982d31181 0xf0a060c10107f2 0x7e404e40c5859e 0x50c3d18762813b) (w 0x7e4007898b0192 0x37e461845481af 0x185a070c29b1141 0x14cc279849f06ee))) (q (q (w 0x212c07040e58a62 0x191a070c29b092e 0xf942d440e78256 0x15e42ba858b0b26) (w 0x19ec05240e98e62 0x3ae1ca82ba814b 0x27410b847b020d 0x9cc01680d1009a)) (q (w 0x1f5421680c90066 0xd14340404d8512 0x50c39540d18c52 0x1cc2076c0191316) (w 0x15d4326858f1266 0x3e63a485dc81ef 0x262203ec21d00f9 0x84c03040fb8ec6))))) (q (q (q (q (w 0x3860a880e080c3 0x14207ec4350ff1 0x544067405180ba 0x1b609b806c819f) (w 0x9d2060c2930181 0x1d1405d407f80fe 0x426125817a8177 0x162c2c7897d0e61)) (q (w 0x10dc06c410b8aea 0x436400847d04e2 0x50c05284851065 0x446010800f0d9a) (w 0xd9c1ba82cf10d1 0x6a4016411390d6 0x18e443c8646822b 0x1a0208bc6450c6e))) (q (q (w 0x1dfc3a6873b0b9a 0x4e06c80128237 0x236206cc44f1171 0x15ea05ac297016a) (w 0x131a018c7430062 0x1e541c2850f087a 0x186430f87c30bf6 0x9444ab413186b2)) (q (w 0x9cc08a81a9015e 0xa2448787d50b76 0x21041a884f2815f 0xc5209ac3ef10ce) (w 0xa644c541378a82 0xa0c4c54139852a 0xcec479413b850a 0x1ce41cc865e827b)))) (q (q (q (w 0xc543cb87a2828b 0x1374242815f02a7 0x1b9437486e30dc2 0x7240ec87d30dce) (w 0x3e405f4155829a 0x16fc2e087c30f9e 0xc43ab40b98172 0xc6399875d0eb2)) (q (w 0x27c43589690172 0x2cc02f882f01aa 0x163c1ca810a8173 0x2e406386bf0e3a) (w 0xa1c1358235129e 0x1ff402481c104ce 0xadc13c822102b6 0x87402e850502aa))) (q (q (w 0x20743d140b984a2 0x1b8425b84dd090a 0x1b9437486e30dd6 0x1ac11a40bf8dce) (w 0x1ff402481c104ce 0x4b409780bf02b6 0x55415b82790172 0x94402e821d0a0a)) (q (w 0xe6422780f28093 0x21fc282864f0dc2 0x1ba436b862f09ba 0x7a437386e50442) (w 0x1740e481d90fa6 0x56c3ed406b829a 0xd0205fc2210173 0x181c16f80670676))))))) (q (q (q (q (q (q (w 0x137422783990a1e 0x18bc370864f0d1a 0x1b9437486eb0dae 0x4b409780b90dce) (w 0x1ac024805d017e 0x3b402940498a0a 0xe54098406b846e 0x50c02b80090222)) (q (w 0x260ea80fb0d72 0x15e11a80c70c69 0x3240fc80090ea9 0x63c02b400983aa) (w 0x2600482710372 0x191c00a8345006d 0x1cfc3c487810ef6 0xf7c00480158ebe))) (q (q (w 0xad409981c903be 0x1b0c08b400983be 0x8d4059827301e2 0x35c13880030372) (w 0x172c2e185650f2a 0x1d8a01bc82f081e 0x1db43b48767011e 0x15e0f980c901c6)) (q (w 0x172c047c5650d85 0x9cc07880770826 0x9c40dc82350166 0xdc055809300ae) (w 0xde001882f0392 0x1d5c24284dd02a5 0x1d843ae875b0eb2 0xde0e4882f006e)))) (q (q (q (w 0x1e043bd898f0c8d 0x20bc01b875f0f12 0xad40ef8009024a 0x18a004c1c903aa) (w 0x16fc05d89950fc6 0x103c222811b066e 0x7f413780f10062 0x6c425082c90292)) (q (w 0x17c044807100e6 0xf7c11b81890386 0x2f42d74037905e 0x1cfc35486650ea2) (w 0x1ac01b87850ebe 0x94c41783df0266 0x1ddc26e8772806f 0x111445f814f082a))) (q (q (w 0x3c03d80188113 0x13744c3407b8286 0x1e843ca85150b06 0x2443d583450b86) (w 0x209a044c0890126 0x1d0c26e83590842 0x1d743ad87590eae 0x22604487610e66)) (q (w 0xd6405e83dd0bb9 0x1e2435486650ea2 0x2243c2875f0e7e 0x94c4178037024e) (w 0x2446c82b7046e 0x2602e82210092 0xde06480570ec9 0x724099810104e6))))) (q (q (q (q (w 0x3a202bc1df03aa 0x8d40c781030196 0x35c084880104e6 0x170c3e787950222) (w 0x49415b81d50b82 0x1e0c3d586488113 0x103c20980d107ca 0x49415b81df0112)) (q (w 0xf941a2888c8113 0x19d431b8485089e 0x1d0439d87390e6e 0x77c0448395132a) (w 0x8d2044c125056e 0x42408187d90196 0x14c064827304e2 0xadc0ea80890eaa))) (q (q (w 0x2402480570442 0x15e02e8221056e 0x2dc45281250bed 0x1dec3238015090a) (w 0x1d7c39f87890f02 0xadc0e481df00ae 0xb200ac05d0442 0x9d40c4807b0c7a)) (q (w 0x15e11b81330202 0x70c038807301ed 0x8dc03581890056 0x292035c2530496) (w 0x50c366801901a6 0x1c4039814880f7 0x1ec0c4802b0386 0x8dc03583db0f7a)))) (q (q (q (w 0x15c09382530496 0x15e12982b50496 0x20a40f9818904e1 0x1d5c26e87910842) (w 0x1d843ae875b0eb2 0x92c11b805700a6 0x524039813280af 0x70c13a81050202)) (q (w 0x262c035c1890056 0xad412980570e5e 0x12400480150496 0x26282805d0442) (w 0x75400ac1910219 0x1c64188057856e 0x1ee0c880991205 0x8840248071056a))) (q (q (w 0x26282800900ba 0xadc30781c9026d 0x14424283990f46 0x1b5c370864f09ba) (w 0x1b9437486e30dd6 0x26c11a40718dce 0x9cc0dc818f020e 0xca423a408984e2)) (q (w 0x1f0c40281230712 0xc542fc85ed0aca 0x121434586488123 0x16c25840918122) (w 0x18fc24280670676 0x16e05980910eee 0x1e8c242842100c9 0x26543a0873d0e6e)))))) (q (q (q (q (q (w 0x1a2c321405b80b6 0x2cc02d87710e76 0x1904345876e80b7 0x16e059805b0e72) (w 0x1084242880f0629 0x1974331866700cb 0x1cf403287368123 0x19604883990e82)) (q (w 0x19439d83990cc1 0x3c411a805b028a 0x9c413981850372 0xadc0a381c9006e) (w 0x17403880510006 0x24096812f0092 0x11cc04785e8806f 0x9c4139818501e2))) (q (q (w 0x12143b581470192 0x1cfc3548665017a 0x1dd4323842100a2 0x1e143c487810ef6) (w 0x12402e8071006e 0xde004812f025a 0x1f7c02dc0f10d15 0x1b8432781ef017a)) (q (w 0x193c1cc86d70c5e 0xc15b80570dae 0x75403d405180a2 0x1443744057802a) (w 0x174418803700ae 0x24097812d0092 0x3ac36640098a0a 0x14c05286b90286)))) (q (q (q (w 0x9e41438283050a 0x228c07385f6806f 0x14a431187b9118e 0x1e243af80b70d0a) (w 0x1e043bd84850272 0x9e401b873f0f12 0xa140c888e6806f 0x1414418803700a3)) (q (w 0x24024805d0442 0x1e543d18054806f 0x12141cc85250c3e 0x50c366800f0032) (w 0xa0c14280210d72 0x1672007c13b04f2 0x3c141828500a2 0xdc09685051062))) (q (q (w 0x9402e80490012 0x3e02080fc8013 0xd72004c5010011 0x10c036401981ea) (w 0xf343ab402182e2 0x49c094865d0c7e 0x141c0044037824a 0x11c401084728013)) (q (w 0x181c3c688050882 0x20a428a87af09be 0xcc32781f30732 0x120c08a823704a6) (w 0x10840a581991132 0x1b8c03c890f0152 0x1b7414487d5013a 0x1ba4372844f0dce))))) (q (q (q (q (w 0x10044bc86da8043 0xc32780bd0dae 0x1b6c45c862f0256 0x1b94370844f0dae) (w 0x1c82020c1c90dd2 0x1b641ed835901ea 0x13cc05e81350a62 0x19b4001864f016a)) (q (w 0x4a4096812f0186 0x25ac15b815f0082 0x1b84373802101c2 0xa2410e805d0dae) (w 0x8628085070012 0x92c0b581190099 0x29c0648011013a 0x5b43ea8831019e))) (q (q (w 0x2401085010512 0x1de441f874c8043 0x205432340418e76 0x10e0a9877b0ea2) (w 0x10602180410efd 0x1043ba80370ee1 0x30408c85330906 0x77c0e4882f0266)) (q (w 0xde14480df09b6 0x163c00b839501b1 0x1c743ec85790ade 0x7240d980370196) (w 0x20040c7818503be 0xad408482350136 0x75406480a90022 0xa243ea802103b2)))) (w 0x178012 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2064566),(1,30),(4,138555109679287),(7,623996742093032377854448730280),(8,139100369076378),(9,9335079428127026675880),(10,581900129894226945549851263144),(11,41210976806738425268201799745424253105),(12,32342123342417760127991822),(13,8412539549813128274074),(14,824258249020907659),(15,12359881541468409167920),(16,1117019164378587310),(18,1974465),(21,103365838479507),(22,1026919682631098536),(24,4908922549543589551652459980193806),(25,139101174382762),(26,139104597409985),(29,1562812299193499698),(30,963870386016215063),(31,309521584070648513799190446118),(34,1058470168991416459),(44,65),(45,46849675935710662732464145),(48,1139542662825058485),(49,100953940049925980071526414),(52,9150449853404963750040),(53,554663333446657738200143208600),(55,963870386016665623),(58,9003105606939358675099),(59,131951059804241),(60,626472622208523650349258932396),(62,83568722632727),(63,995407130696958108),(64,824254950418817166),(65,508963939007823920),(67,1121502422705234089),(68,539798683431173763152567722140),(69,309521584070549423609386082330),(70,1089974476131958954),(74,119857237680263),(75,76472970630176207940042891),(80,12617859219),(81,1103507265045233832),(83,76471679380615094527688872),(84,626472622208523650349258932401),(86,9334917296341418049600),(87,626472622208496606211170795674),(88,14631223386),(92,1058446529558601897),(98,9150593986187239162008),(100,1026921332368310440),(109,1139540463198101697),(111,9335151511563211866289),(112,9335169527061300125869),(114,5132063721132004319698892843548845),(132,869295345544585383),(135,1491025),(137,73148646149317537614151818),(138,1067478468093370536),(158,12322934004626560786446),(159,873792345753075846),(160,873796743799586950),(163,106115221545133),(169,36574286196933771584536624),(182,1085473625686335657),(201,1062978716488294539),(210,1515673),(219,15704965226),(246,1089974476131958952),(256,15436529766),(259,12215091228),(262,1058452577677869231),(292,2028399433919380983149711151349784),(350,869296444452053116),(353,1103514963975757970),(388,119860459298954),(399,103365838323851),(410,118209714634806),(429,9187505488733838868674),(470,8412692696941886718105),(479,139104932823221),(536,73148646153823890047664332),(546,4464634536726975152184),(548,15235178663),(554,9335151511563211866284),(582,3039579),(594,1080994218401956012),(676,3481873),(680,9150454355355390812312),(695,1035908187906162790),(700,1080944184179867760),(711,1116972981198831736),(714,1491118),(716,15705358563),(721,3481935),(725,1491009),(731,3383643),(732,3416411),(733,139101174317210),(734,1859767),(740,9335169526511208620205),(745,2941263),(746,3481959),(754,3481963),(761,2842959),(765,3383667),(781,120409141166237),(782,1558304301049856026),(797,1008885488952279121),(828,123157516910623),(835,824254950485901447),(858,864771402066083904),(863,1008886590141939808),(866,12765709907790410276893),(869,105565398171712),(879,1089971176791556242),(896,16107618416),(914,139104060408001),(963,139101173817437),(965,130306826453197),(970,3449209),(976,4464634536726706651192),(980,129204361674894),(982,1573046),(991,3449175),(997,9150593984536427307062),(1002,16980418748),(1003,139101174382746),(1006,129758144315567),(1009,3383631),(1017,1573038),(1018,529896368500471543287483908110),(1027,1116994424628682904),(1033,36574175471422336863240214),(1037,12416622746),(1047,1117015867252736089),(1048,16242229475),(1050,129207784136843),(1056,1117027414004408500),(1063,1612416766616289350),(1065,139104597278913),(1070,13872496542762007986201),(1072,1058442130840731787),(1077,1053962723422060682),(1081,13356005721448725102666),(1082,12765628834750780399645),(1083,16443154602),(1088,129205234163866),(1090,130307229155533),(1092,13208413754460270772294),(1097,4464634540575601393744),(1098,73148092724470731120984203),(1105,1585329197751697425),(1106,4169450602750334599185),(1113,508966138500882520),(1124,1085463729074946190),(1126,1139544860908757171),(1127,1860045476553515050),(1130,133603280724138),(1131,1058470171877171338),(1132,869298094457921712),(1137,564558995521729838427049132200),(1141,9298023808193931911324),(1142,864770300876300352),(1145,1504258906229702670),(1151,8412526042313250930856),(1153,873801693615481002),(1159,9335169527061367193780),(1161,1035945574924869696),(1164,1139516820946280621),(1165,864790096045736000),(1166,7084360468456138932288),(1169,12416622762),(1172,9335142472474495918250),(1179,8486321992267675230262),(1180,76473561182700541968744619),(1183,100067639132328),(1184,129207784521903),(1185,15033876576),(1191,96768768532615),(1195,139101174431920),(1227,105565397893184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872411 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xfbc218878b0a65 0xb0c00b81290112 0x42427682350136 0x2a406f80c90022) (w 0x1f5415a81d503b2 0x5e00480210512 0x163c35f844f1165 0x1d4201bc5790ade)) (q (w 0x1e843f1873f00c6 0x14c420984db0b7e 0x4cc018811900ee 0xdc005807300d6) (w 0x17c0158237105e 0xfbc072400b808e 0x11c0058129020e 0x120c08a802b0386))) (q (q (w 0x94448780a7015e 0x5c4ab88d904a6 0x8400482890faa 0x540ec80b88017) (w 0x2a00ac28901c2 0x8441880150a0e 0x1724471400b8012 0x2a00ac16d03c2)) (q (w 0x1f5401080150a02 0x2628280090512 0x9ba005c1890059 0xa4404b4015851e) (w 0x4448e401784ea 0x62c04b401184ee 0x7f409f4017802e 0x9da010c27504e6)))) (q (q (q (w 0x1c32015c19103fa 0x502018c7130c3a 0x64413b84810582 0xc6c18440378056) (w 0x7740ad81c08083 0x8618f80208087 0x3ba024c2111199 0x2a026c2f105ea)) (q (w 0x2e0e281c702fa 0x2252028c18f04ed 0x1ba006c00d020a 0xa9c382405380fa) (w 0x1f7202bc6a900ab 0x154202ec3250636 0x18e144845501be 0x1a3a032c0290d0d))) (q (q (w 0x194201ec03d00a6 0x23fa029c64b054e 0x232035c26104b6 0x1b64ab828904b6) (w 0x255c14487d500d5 0x22036c06d0312 0x17cc198400989f6 0x1be08e81210062)) (q (w 0x16e4198811f0061 0xe2c2d885ad0b46 0xc04348806f80de 0x1c61e282df08de) (w 0x2f411b88130e29 0x1ee34881a50ca6 0x78c319805b1035 0x93c38c807b038a))))) (q (q (q (q (w 0x2f43f987110f5a 0x2c34881a50ca6 0x2a02dc7f30e1e 0x16c1cc8719049e) (w 0x194c3d687f30e1e 0x1414489400b834a 0x76c476871480b7 0x1c4c0c880b90086)) (q (w 0x1fcc198832f0602 0x11446b407b8f5a 0xe2c08e80310b7a 0x167c2d085b90f7e) (w 0xd641e2869100f6 0x1fcc0ad85010e2e 0xc0403740318f5a 0xc402f87a90e26))) (q (q (w 0xd641e2869100b6 0x56c28087170e16 0x44a018c7ad0fe6 0x1fd2022c1fd04da) (w 0x1c541cc80670676 0x2040ee86530c66 0x1a44014894f0196 0x2cc38587ad0fe6)) (q (w 0x40c04f886a80df 0x1ec03786b480f7 0x11411a84fb0e32 0x56c280818f00b6) (w 0xc438687ad0fe6 0x18cc2e9813c8063 0x10840ed805f1112 0x1c440e081c70e32)))) (q (q (q (w 0x1c5402d850509f6 0x1c5c38980310086 0x1eb43f9815b0a02 0x16f423e40318e16) (w 0x1f8c2f684b10906 0x16c319833b065e 0x17c0e481db0e2a 0x6443d480b90086)) (q (w 0x1eb43f9815b0062 0x2b2018c7ad0a0e 0x5448d4043851a 0x9c200ac01d01fe) (w 0x1414388401d8086 0x414045870c8087 0x9dc38c827901e2 0x13ec338871b04e2))) (q (q (w 0x141c00a801d0e16 0x761ac8996802b 0x74266848d0795 0x120438984210602) (w 0x3c4082804f0e1a 0x7cc28288310e22 0x1fcc0c78717002a 0x1b12022c7ad0062)) (q (w 0x1084348801d0076 0x763d685050e22 0x363d685070019 0x12c43988c90e29) (w 0x18042f2800d05fa 0x64c38984210e36 0x8447580c9035e 0x6c00a80050e12)))))) (q (q (q (q (q (w 0xc43878017031e 0x1eb43f985050e22 0x1374365400d8e2e 0x74386800d0992) (w 0x6bc0c987130842 0x8438d867111d6 0x1c2402280170036 0x7cc2828711000a)) (q (w 0x63c38b80150192 0xc438787ad0fe6 0x1c2002c7ad0a02 0x1c2c389800d86b2) (w 0x56418850711ae 0x1eb43f981670e22 0x5e38b83c5000a 0x1ea4389800d0085))) (q (q (w 0x1c5c3d687f30052 0x3401b87128037 0x26c2de85050e22 0x141c385801b0d6a) (w 0x1fcc2808717002e 0x5a006c0050f5a 0x343d682350a02 0x7fc00a8716801b)) (q (w 0xf142828711001a 0x3600287ad0fe6 0x4f4389801f0e35 0x1c5423e890f0676) (w 0x6ac0eb81ad0c66 0x70402f80730392 0x504385891d038e 0x13ec0fc81fd0192)))) (q (q (q (w 0x1c2438782350a0e 0x20c438880050062 0x563d687f30a0a 0x1c64007803f0e29) (w 0x6240dc82790e26 0x8401584fb0e36 0x7f4081801104ee 0x540ab81650d6a)) (q (w 0x1401887090e2e 0x1414388800d0e1a 0x1eb428087ad0fe6 0x40c015807a801f) (w 0xccc03388f28023 0x120c0f184bb0c66 0x10fc2398715089a 0x168c2ea85e51112))) (q (q (w 0x10841cc83890b62 0x1c444898719030a 0x141427d8065129e 0x32c3d486530e26) (w 0x4435a81650052 0x140428387170e16 0x34386800f0166 0x1eb43f98691000a)) (q (w 0x175442784c0800b 0x1fd438a85b10666 0x108448988130712 0x1fcc0c881bb0e26) (w 0x140438b8711046e 0x1c641cc8691017a 0x17c0d2865309f6 0x1414283870b0016))))) (q (q (q (q (w 0x1a400287ad045e 0x140d287ad09f6 0xf0444240058fe6 0x36491808c8017) (w 0x240a002c0590009 0x3e0c4828503aa 0xd1445187870961 0x1bcc15386968023)) (q (w 0x5e1e78040802b 0x21420985490b89 0x7600480048037 0xca00fc06100f1) (w 0x13542cc803508f2 0xa010c4fd099e 0x18ec3ad402b854e 0x19c318403180ee))) (q (q (w 0x5e440d802c806f 0x12408c807e805b 0xee14480330b76 0x45201fc1511251) (w 0xa4c30d4041886e 0x9601280048087 0x8403a40458e02 0x86144827310a6)) (q (w 0x4a024c10500a1 0x2009c2890faa 0x12e002800910a6 0x13e00280090001) (w 0x1b7a028c8850949 0x1202003c007012a 0x1660c882c50582 0x235202dc9370dfd)))) (q (q (q (w 0x146c02740618506 0x24015870280cb 0xec0464067800a 0xee00481911282) (w 0xa601780290f51 0x19a017c19110ed 0x16fc008406789fe 0xb2c00540118bda)) (q (w 0x217402a400b894a 0x8dc09185610f2a 0x115426d80f100be 0x1ac00a820d004a) (w 0xa2415b87d5001e 0x14c0018009007a 0x115200ac4ff0012 0x1f5c012828909a6))) (q (q (w 0xa24007820d002a 0x4c2748020802b 0x1f54016817904da 0x540e240218512) (w 0xadc00789030042 0x146c00782bd0512 0x1a52007c289056e 0x3c00486f1054e)) (q (w 0x1842748938801f 0x7840ec81d50026 0x2502007c289001e 0xa244408835002e) (w 0x1124430401590a6 0x6441388881008e 0x229431840178512 0xe4c022802b0043))))))) (q (q (q (q (q (w 0x229434d402d8cf2 0xe4c016862b0d4a 0x1c1f7813301de 0xa40b487a90046) (w 0x5441880170282 0x9c4050820f00b2 0x120c44081910232 0x2401a885308aa)) (q (w 0x77c0e4800f0512 0x7840ec8013056a 0x22940d08248800f 0xdc22281770036) (w 0x1ac437c87050c62 0x11401589430106 0x5600482ab0006 0x5400bc02b0f95))) (q (q (w 0x464004813301ba 0x844a1401587b6 0x120c00b80450056 0x2401880150e4a) (w 0x136c10281df0392 0xa24108827309d6 0x764009800703c2 0x2c401b8018802b)) (q (w 0x6dc001810f040e 0x2c01e80db0056 0x2400a8129025a 0x13b401781e103be) (w 0x764009800709d6 0x644012801e800f 0xadc004806d001a 0x1e144800f000e)))) (q (q (q (w 0x3c0038189007d 0x242ca40078012 0xe2003c0070017 0xe44077804d004e) (w 0x4e21c80a2801f 0x20c200ac01d00ad 0x130c42040178986 0x6e26181ec8033)) (q (w 0x32010c4c300f1 0x130c046400d8986 0x9e261803a8047 0x1c1a00fc4c3003d) (w 0x201c00f402980ca 0x77c1448957041a 0x942ca80050266 0xb602784170de2))) (q (q (w 0xc017c8750dfd 0x16541fa805d0dea 0x1bec027802d075a 0x16fc2db866f0de2) (w 0xf6c20b86f7081e 0x174017402d8726 0x1bd41ed85950006 0x1bc437d835b07ea)) (q (w 0x1bdc20785bf0b6e 0xe1c983db082e 0xc00385ab0dd9 0x21c00d40038cde) (w 0x165400dc0050512 0xe0148003077e 0x1e00080070009 0x255c0e481530669))))) (q (q (q (q (w 0x136c00c8483042a 0x114002804b0e4a 0x1c14003802d0002 0x8a000c3930006) (w 0x1c941df80870082 0xb2c06240038512 0x409480048033 0xb600482008047)) (q (w 0x18a017c503000d 0x113c013889309b6 0x114002810f075a 0x5c0038595004a) (w 0xe4c382802f0dfa 0x8c37b86fb0de2 0x1a017c0010526 0x1bc4014802f06b6))) (q (q (w 0x49400c40298df6 0x13c00284050006 0x165401480230002 0x1400480068003) (w 0x6600e80448007 0x3342638353001d 0x40c09f81330bf6 0x12402180110432)) (q (w 0x18c449f87d70066 0x77c0ec84db0026 0x24644ab84550392 0x16c00086f10032) (w 0x941448017004e 0x13c28180090056 0x6a007c40b0016 0x62422a801f042a)))) (q (q (q (w 0xa240128009001a 0x14406d400d809e 0x3448c800f0dee 0x42818017004e) (w 0x24027802b0512 0x17b2000c00b004a 0x21dc2598185119e 0x255c01084550392)) (q (w 0x340db805b028e 0x5c0168027089e 0x640278289004a 0x24058810f0056) (w 0x13e400580150002 0x1a000c0030a06 0x14000800900ce 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h31 h39 h55 h59 h61 h79 h80 h93 h95 h123 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u93 Z1280 93),Z2371,Z3839⟩,⟨Z369,(R Z1521 u29 29),(R (R Z2752 u119 119) u125 125),Z3957⟩,⟨(R u93 Z654 93),(R u39 Z1866 39),(R u127 (R u123 Z3057 123) 127),Z4046⟩,⟨(R u82 Z1011 82),(R u98 Z2160 98),Z3559,Z4163⟩⟩,⟨⟨Z113,Z1344,Z2499,Z3877⟩,⟨(R u65 Z449 65),(R u63 (R u31 Z1562 31) 63),Z2800,(R Z3975 u79 79)⟩,⟨(R u31 Z741 31),(R u98 Z1942 98),Z3197,Z4084⟩,⟨(R u18 Z1095 18),Z2240,Z3683,(R u18 Z1095 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1410,(R (R Z2616 u55 55) u59 59),Z3913⟩,⟨Z522,(R u98 (R u65 Z1692 65) 98),(R (R Z2910 u119 119) u128 128),Z4004⟩,⟨(R u82 (R u65 Z864 65) 82),Z2028,Z3335,Z4123⟩,⟨(R (R Z1177 u95 95) u119 119),Z2273,Z3759,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z302,Z1438,Z2679,Z3936⟩,⟨Z573,(R u39 Z1765 39),Z2972,Z4028⟩,⟨Z951,Z2097,Z3463,Z4140⟩,⟨Z1217,Z2339,Z3803,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1306 18),Z2380,Z3859⟩,⟨(R u80 Z381 80),(R u93 Z1530 93),Z2761,(R Z3961 u79 79)⟩,⟨Z671,(R Z1900 u103 103),(R u123 Z3068 123),Z4066⟩,⟨(R u93 Z1051 93),(R (R Z2195 u47 47) u59 59),Z3603,Z4167⟩⟩,⟨⟨(R u65 Z125 65),Z1369,Z2538,Z3896⟩,⟨Z460,(R u63 (R u31 Z1573 31) 63),Z2805,(R Z3979 u79 79)⟩,⟨(R u80 Z819 80),(R u39 Z1971 39),(R (R Z3201 u61 61) u64 64),Z4094⟩,⟨(R u82 Z1109 82),Z2250,Z3706,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1415,(R u123 Z2635 123),Z3917⟩,⟨Z542,(R u98 Z1731 98),(R (R Z2934 u59 59) u61 61),Z4012⟩,⟨(R u82 Z902 82),Z2053,Z3395,Z4127⟩,⟨Z1182,(R (R Z2300 u47 47) u61 61),Z3763,Z1182⟩⟩,⟨⟨(R u39 Z310 39),(R u93 Z1479 93),Z2696,(R Z3940 u79 79)⟩,⟨(R Z588 u16 16),(R u34 Z1803 34),Z2998,Z4032⟩,⟨Z962,Z2115,Z3489,Z4148⟩,⟨Z1225,Z2349,Z3809,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1323 82),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3863⟩,⟨(R u1 Z417 1),(R u93 Z1535 93),Z2781,(R Z3966 u79 79)⟩,⟨Z691,(R u34 Z1911 34),(R (R Z3093 u59 59) u64 64),Z4073⟩,⟨(R u93 Z1064 93),(R Z2218 u111 111),Z3632,(R u93 Z1064 93)⟩⟩,⟨⟨Z141,(R u123 Z1382 123),(R u34 (R u18 Z2560 18) 34),Z3901⟩,⟨(R Z509 u66 66),(R u80 Z1644 80),(R (R Z2883 u55 55) u64 64),Z3983⟩,⟨(R u80 (R Z824 u79 79) 80),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z3226 u125 125) u128 128),Z4102⟩,⟨Z1126,Z2255,Z3721,Z1126⟩⟩,⟨⟨(R u65 Z239 65),Z1425,Z2653,Z3923⟩,⟨Z554,(R u98 Z1740 98),(R u123 Z2941 123),Z4019⟩,⟨(R u82 Z910 82),(R Z2060 u103 103),Z3436,Z4131⟩,⟨Z1202,(R (R Z2323 u111 111) u125 125),Z3786,Z1202⟩⟩,⟨⟨Z329,(R (R (R u93 Z1495 93) u95 95) u125 125),(R (R Z2721 u55 55) u61 61),Z3946⟩,⟨Z618,(R u98 Z1827 98),Z3013,Z4037⟩,⟨(R u18 Z971 18),(R u34 Z2134 34),Z3496,Z4154⟩,⟨Z1234,Z2361,Z3828,Z1234⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1334 82),(R u80 Z2476 80),Z3873⟩,⟨(R u65 Z440 65),Z1540,Z2793,(R Z3971 u79 79)⟩,⟨(R u80 Z701 80),(R u98 Z1932 98),(R Z3123 u128 128),Z4077⟩,⟨Z1076,Z2233,Z3652,Z1076⟩⟩,⟨⟨(R Z190 u66 66),Z1397,(R u98 (R u82 Z2587 82) 98),Z3908⟩,⟨Z517,(R u34 (R u1 Z1663 1) 34),Z2904,Z3996⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z2020 39),Z3325,Z4119⟩,⟨Z1156,Z2262,Z3735,Z1156⟩⟩,⟨⟨(R Z294 u66 66),Z1432,Z2664,Z3931⟩,⟨(R Z563 u79 79),(R u39 Z1751 39),(R Z2963 u125 125),Z4024⟩,⟨Z938,Z2076,Z3446,Z4136⟩,⟨Z1213,(R (R Z2328 u111 111) u125 125),Z3794,Z1213⟩⟩,⟨⟨Z356,Z1500,Z2733,Z3952⟩,⟨Z627,(R u98 Z1837 98),(R u127 (R u123 Z3050 123) 127),Z4042⟩,⟨(R u82 Z998 82),(R u98 Z2152 98),Z3528,Z4158⟩,⟨(R u93 Z1262 93),Z2365,Z3832,(R u93 Z1262 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1285,Z2374,Z3841⟩,⟨(R Z375 u16 16),(R u93 Z1527 93),Z2753,Z3958⟩,⟨(R u93 Z663 93),(R u39 Z1868 39),(R u127 (R u123 Z3061 123) 127),Z4047⟩,⟨Z1021,Z2170,Z3582,Z4164⟩⟩,⟨⟨(R u65 Z115 65),(R u31 Z1346 31),Z2511,Z3878⟩,⟨(R u65 Z450 65),(R u63 (R u31 Z1563 31) 63),Z2801,(R Z3976 u79 79)⟩,⟨(R (R Z746 u16 16) u47 47),(R u98 Z1943 98),(R (R Z3198 u61 61) u64 64),Z4086⟩,⟨Z1100,Z2241,Z3684,Z1100⟩⟩,⟨⟨(R u1 Z213 1),Z1412,(R (R Z2619 u55 55) u59 59),Z3914⟩,⟨Z525,(R u98 (R u65 Z1694 65) 98),Z2912,Z4006⟩,⟨(R u82 (R u65 Z866 65) 82),Z2030,Z3339,Z4124⟩,⟨(R (R Z1179 u95 95) u119 119),Z2275,Z3760,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u39 Z304 39),Z1444,Z2680,Z3937⟩,⟨Z574,Z1799,Z2977,Z4029⟩,⟨Z952,Z2102,Z3464,Z4142⟩,⟨Z1218,Z2343,Z3805,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1316 82),Z2435,Z3860⟩,⟨(R u80 Z388 80),(R u93 Z1532 93),Z2762,(R Z3962 u79 79)⟩,⟨Z676,(R Z1901 u103 103),Z3071,Z4068⟩,⟨(R u93 Z1057 93),(R (R Z2196 u47 47) u59 59),Z3613,(R u93 Z1057 93)⟩⟩,⟨⟨(R u65 Z126 65),(R u123 Z1371 123),Z2539,(R Z3897 u79 79)⟩,⟨Z471,Z1606,Z2859,(R Z3980 u79 79)⟩,⟨(R u80 Z820 80),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3220,Z4096⟩,⟨(R u82 Z1113 82),Z2252,Z3716,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1421,(R Z2643 u119 119),(R Z3919 u79 79)⟩,⟨Z546,(R u98 Z1735 98),(R (R Z2935 u59 59) u61 61),Z4014⟩,⟨(R u82 Z906 82),Z2054,Z3397,Z4128⟩,⟨Z1192,(R (R Z2302 u47 47) u61 61),Z3764,Z1192⟩⟩,⟨⟨(R u39 Z315 39),(R u93 Z1481 93),Z2697,Z3942⟩,⟨(R Z590 u16 16),(R u34 Z1810 34),Z3004,Z4033⟩,⟨Z966,Z2117,Z3491,Z4150⟩,⟨Z1226,Z2356,Z3823,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1325 82),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3864⟩,⟨(R u1 Z421 1),(R u93 Z1536 93),Z2782,(R Z3967 u79 79)⟩,⟨(R Z694 u16 16),(R u34 Z1912 34),(R (R Z3094 u59 59) u64 64),Z4074⟩,⟨Z1065,Z2223,Z3637,Z1065⟩⟩,⟨⟨Z146,(R u123 Z1387 123),(R u98 (R u82 Z2577 82) 98),Z3903⟩,⟨Z512,(R u80 Z1646 80),(R (R Z2884 u55 55) u64 64),Z3984⟩,⟨(R u80 (R Z825 u79 79) 80),Z2011,(R (R Z3227 u125 125) u128 128),Z4115⟩,⟨Z1129,Z2257,Z3722,Z1129⟩⟩,⟨⟨Z249,Z1426,Z2654,Z3925⟩,⟨(R Z559 u79 79),(R u98 Z1742 98),(R u123 Z2942 123),Z4020⟩,⟨(R u82 Z912 82),Z2064,Z3437,Z4132⟩,⟨Z1203,(R (R Z2325 u111 111) u125 125),Z3787,Z1203⟩⟩,⟨⟨Z332,(R (R (R u93 Z1496 93) u95 95) u125 125),(R (R Z2722 u55 55) u61 61),Z3948⟩,⟨Z620,(R u98 Z1828 98),Z3015,Z4039⟩,⟨(R u18 Z981 18),(R u98 Z2145 98),Z3500,Z4155⟩,⟨Z1235,Z2362,Z3829,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1337,(R u80 Z2479 80),Z3874⟩,⟨(R u65 Z443 65),Z1541,Z2794,(R Z3972 u79 79)⟩,⟨Z722,(R u98 Z1936 98),Z3177,Z4078⟩,⟨(R u18 Z1077 18),Z2235,Z3670,(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z199 1),Z1402,Z2594,Z3909⟩,⟨Z518,(R u34 (R u1 Z1666 1) 34),(R (R Z2906 u119 119) u128 128),Z3997⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z2021 39),Z3327,Z4120⟩,⟨Z1158,Z2265,Z3737,Z1158⟩⟩,⟨⟨(R Z296 u66 66),Z1433,Z2665,Z3933⟩,⟨(R Z564 u79 79),(R u39 Z1752 39),Z2965,Z4025⟩,⟨Z948,Z2080,Z3456,Z4137⟩,⟨Z1214,Z2329,Z3799,Z1214⟩⟩,⟨⟨Z359,Z1516,(R (R Z2747 u119 119) u125 125),Z3954⟩,⟨(R Z644 u29 29),(R u98 Z1839 98),(R u127 (R u123 Z3051 123) 127),Z4043⟩,⟨(R u82 Z1000 82),(R u98 Z2154 98),Z3543,Z4160⟩,⟨(R u93 Z1268 93),Z2367,Z3833,(R u93 Z1268 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1288,Z2375,Z3854⟩,⟨(R Z377 u16 16),(R u93 Z1528 93),Z2755,Z3959⟩,⟨(R u93 Z664 93),Z1877,(R u127 (R u123 Z3062 123) 127),Z4048⟩,⟨Z1023,(R (R Z2191 u47 47) u59 59),Z3601,Z4165⟩⟩,⟨⟨(R u65 Z117 65),(R u31 Z1347 31),Z2525,Z3879⟩,⟨(R u65 Z452 65),(R u63 (R u31 Z1571 31) 63),Z2802,(R Z3977 u79 79)⟩,⟨(R u80 Z815 80),(R u98 Z1948 98),(R (R Z3199 u61 61) u64 64),Z4090⟩,⟨(R u82 Z1103 82),Z2242,Z3686,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1413,(R (R Z2620 u55 55) u59 59),Z3915⟩,⟨Z531,(R u98 (R u65 Z1695 65) 98),Z2920,Z4008⟩,⟨(R u18 (R Z900 u2 2) 18),Z2031,Z3341,Z4125⟩,⟨(R (R Z1180 u95 95) u119 119),Z2276,Z3761,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u39 Z307 39),Z1446,Z2691,Z3938⟩,⟨(R Z586 u16 16),(R u34 Z1801 34),Z2978,Z4030⟩,⟨Z960,Z2112,Z3467,Z4144⟩,⟨Z1222,Z2345,Z3806,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1319 82),(R (R Z2456 u47 47) u64 64),Z3861⟩,⟨Z402,(R u93 Z1533 93),Z2767,(R Z3963 u79 79)⟩,⟨Z681,(R Z1904 u103 103),Z3085,Z4069⟩,⟨(R u93 Z1058 93),(R u123 Z2199 123),Z3614,(R u93 Z1058 93)⟩⟩,⟨⟨(R u65 Z127 65),Z1375,(R u34 (R u18 Z2551 18) 34),Z3899⟩,⟨Z472,(R u31 Z1611 31),(R (R Z2880 u55 55) u64 64),Z3981⟩,⟨(R u80 Z822 80),(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z3224 u125 125) u128 128),Z4098⟩,⟨(R u82 Z1115 82),Z2253,Z3718,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1423,Z2647,Z3921⟩,⟨Z547,(R u98 Z1736 98),(R (R Z2938 u59 59) u61 61),Z4016⟩,⟨(R u82 Z907 82),Z2056,Z3399,Z4129⟩,⟨Z1198,Z2309,Z3774,Z1198⟩⟩,⟨⟨(R u39 Z318 39),(R u93 Z1490 93),Z2699,Z3943⟩,⟨(R Z591 u16 16),(R u34 Z1813 34),Z3010,Z4035⟩,⟨Z967,(R u34 Z2119 34),Z3493,Z4152⟩,⟨Z1228,Z2357,Z3826,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1329 82),(R (R Z2461 u16 16) u64 64),Z3866⟩,⟨(R u1 Z426 1),Z1538,Z2783,(R Z3968 u79 79)⟩,⟨(R Z695 u16 16),(R u34 Z1916 34),(R (R Z3096 u59 59) u64 64),Z4075⟩,⟨(R u93 Z1069 93),Z2229,Z3639,(R u93 Z1069 93)⟩⟩,⟨⟨Z158,(R Z1388 u95 95),(R u98 (R u82 Z2583 82) 98),Z3905⟩,⟨Z513,(R u80 Z1649 80),Z2897,Z3988⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z2018 39),Z3317,Z4117⟩,⟨(R u31 Z1140 31),Z2258,Z3724,(R u31 Z1140 31)⟩⟩,⟨⟨Z261,Z1427,Z2655,Z3927⟩,⟨(R Z560 u79 79),(R u98 (R Z1745 u66 66) 98),(R u123 Z2953 123),Z4021⟩,⟨(R u82 (R Z916 u66 66) 82),Z2067,Z3439,Z4134⟩,⟨Z1210,(R (R Z2326 u111 111) u125 125),Z3789,Z1210⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R (R u93 Z1497 93) u95 95) u125 125),(R (R Z2724 u55 55) u61 61),Z3950⟩,⟨Z622,(R u98 Z1829 98),(R u127 (R u123 Z3045 123) 127),Z4040⟩,⟨(R u18 Z983 18),(R u98 Z2148 98),Z3517,Z4156⟩,⟨Z1251,Z2363,Z3830,Z1251⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1341,(R (R Z2482 u111 111) u128 128),Z3875⟩,⟨(R u65 Z446 65),Z1552,Z2795,(R Z3973 u79 79)⟩,⟨(R u31 Z736 31),(R u98 Z1937 98),Z3195,Z4082⟩,⟨(R u18 Z1087 18),Z2236,Z3680,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1404,Z2597,Z3911⟩,⟨Z519,(R u34 (R u1 Z1668 1) 34),(R (R Z2907 u119 119) u128 128),Z3998⟩,⟨(R u82 (R u65 Z859 65) 82),Z2025,Z3328,Z4121⟩,⟨Z1167,Z2266,Z3756,Z1167⟩⟩,⟨⟨(R Z298 u66 66),Z1436,Z2671,Z3934⟩,⟨Z565,Z1754,Z2966,Z4026⟩,⟨Z949,Z2089,Z3458,Z4138⟩,⟨Z1215,Z2332,Z3800,Z1215⟩⟩,⟨⟨Z365,Z1519,(R (R Z2748 u119 119) u125 125),Z3955⟩,⟨(R u93 Z650 93),Z1852,(R u127 (R u123 Z3055 123) 127),Z4044⟩,⟨(R u82 Z1007 82),(R u98 Z2157 98),Z3546,Z4161⟩,⟨(R u93 Z1273 93),Z2368,Z3835,(R u93 Z1273 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1299 18),Z2377,Z3858⟩,⟨(R Z379 u16 16),(R u93 Z1529 93),Z2757,Z3960⟩,⟨(R Z666 u79 79),Z1886,(R u127 (R u123 Z3063 123) 127),Z4049⟩,⟨(R Z1044 u29 29),(R (R Z2193 u47 47) u59 59),Z3602,Z4166⟩⟩,⟨⟨(R u65 Z118 65),(R u31 Z1352 31),Z2537,Z3881⟩,⟨Z459,(R u63 (R u31 Z1572 31) 63),Z2804,(R Z3978 u79 79)⟩,⟨(R u80 Z817 80),Z1955,(R (R Z3200 u61 61) u64 64),Z4092⟩,⟨(R u82 Z1107 82),Z2243,Z3688,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1414,(R u123 Z2629 123),Z3916⟩,⟨Z541,(R u34 (R Z1729 u2 2) 34),(R (R Z2933 u59 59) u61 61),Z4010⟩,⟨(R u82 Z901 82),Z2051,Z3342,Z4126⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2299 u47 47) u61 61),Z3762,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u39 Z309 39),(R u93 Z1478 93),Z2692,Z3939⟩,⟨(R Z587 u16 16),(R u34 Z1802 34),Z2997,Z4031⟩,⟨Z961,Z2114,Z3488,Z4146⟩,⟨Z1223,Z2348,Z3808,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1322 82),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3862⟩,⟨Z406,(R u93 Z1534 93),Z2768,(R Z3964 u79 79)⟩,⟨Z690,(R u34 Z1910 34),(R (R Z3092 u59 59) u64 64),Z4072⟩,⟨(R u93 Z1063 93),(R u123 Z2206 123),Z3620,(R u93 Z1063 93)⟩⟩,⟨⟨(R u65 Z128 65),(R u123 Z1376 123),(R u34 (R u18 Z2557 18) 34),Z3900⟩,⟨(R Z507 u66 66),(R (R Z1632 u16 16) u64 64),(R (R Z2881 u55 55) u64 64),Z3982⟩,⟨(R u80 Z823 80),(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z3225 u125 125) u128 128),Z4100⟩,⟨(R u82 Z1120 82),Z2254,Z3719,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1424,Z2652,Z3922⟩,⟨Z548,(R u98 Z1739 98),(R u123 Z2940 123),Z4017⟩,⟨(R u82 Z909 82),Z2057,Z3432,Z4130⟩,⟨Z1201,Z2311,Z3784,Z1201⟩⟩,⟨⟨(R u39 Z320 39),(R (R u93 Z1494 93) u95 95),Z2700,Z3944⟩,⟨Z615,Z1824,Z3012,Z4036⟩,⟨Z970,(R u34 Z2128 34),Z3495,Z4153⟩,⟨Z1231,Z2358,Z3827,Z1231⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1332 82),(R u80 Z2474 80),Z3868⟩,⟨(R u65 Z437 65),Z1539,Z2788,(R Z3970 u79 79)⟩,⟨(R Z697 u16 16),(R u34 Z1918 34),(R u123 Z3106 123),Z4076⟩,⟨Z1072,Z2230,Z3641,Z1072⟩⟩,⟨⟨Z159,Z1394,(R u98 (R u82 Z2586 82) 98),Z3907⟩,⟨Z516,(R (R Z1654 u95 95) u128 128),Z2898,Z3992⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z2019 39),Z3323,Z4118⟩,⟨(R Z1152 u55 55),Z2261,Z3733,(R Z1152 u55 55)⟩⟩,⟨⟨Z262,Z1428,Z2656,Z3929⟩,⟨(R Z561 u79 79),Z1746,(R u123 Z2954 123),Z4023⟩,⟨Z917,Z2074,Z3445,Z4135⟩,⟨Z1212,(R Z2327 u125 125),Z3791,Z1212⟩⟩,⟨⟨Z353,(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R Z2726 u55 55) u61 61),Z3951⟩,⟨Z625,(R u98 Z1836 98),(R u127 (R u123 Z3049 123) 127),Z4041⟩,⟨(R u18 Z985 18),(R u98 Z2151 98),Z3524,Z4157⟩,⟨(R Z1256 u29 29),Z2364,Z3831,(R Z1256 u29 29)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u31 Z1342 31),Z2488,Z3876⟩,⟨(R u65 Z447 65),(R u63 (R u31 Z1560 31) 63),Z2799,(R Z3974 u79 79)⟩,⟨(R u31 Z738 31),(R u98 Z1938 98),Z3196,Z4083⟩,⟨(R u18 Z1093 18),Z2239,Z3682,(R u18 Z1093 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1407,(R (R Z2615 u55 55) u59 59),Z3912⟩,⟨Z520,(R u34 (R u1 Z1669 1) 34),(R (R Z2909 u119 119) u128 128),Z4000⟩,⟨(R u82 (R u65 Z862 65) 82),Z2027,Z3333,Z4122⟩,⟨(R Z1176 u95 95),Z2269,Z3758,(R Z1176 u95 95)⟩⟩,⟨⟨Z300,Z1437,Z2678,Z3935⟩,⟨Z569,(R u39 Z1763 39),Z2969,Z4027⟩,⟨Z950,Z2096,Z3460,Z4139⟩,⟨Z1216,Z2333,Z3801,Z1216⟩⟩,⟨⟨Z366,Z1520,(R (R Z2750 u119 119) u125 125),Z3956⟩,⟨(R u93 Z652 93),(R u39 Z1855 39),(R u127 (R u123 Z3056 123) 127),Z4045⟩,⟨(R u82 Z1009 82),(R u98 Z2158 98),Z3553,Z4162⟩,⟨(R u93 Z1274 93),Z2369,Z3837,(R u93 Z1274 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
