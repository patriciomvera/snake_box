import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 138549069316126) (lf 155659) (lf 155659)) (lf 58827831877675) (lf 5436465225) (lf 66527500640313)) (node (node (lf 113810124972175) (lf 15435874371) (lf 113810124972175) (lf 113810124972175)) (lf 133602945163411) (lf 14430126230) (lf 3244331)) (node (lf 118209782145171) (lf 1414162721943142426) (lf 893029) (lf 3440993)) (node (lf 2214846481) (lf 117661570228358) (lf 139104396091597) (lf 9663963152))) (node (node (node (lf 4764917767) (lf 16107044899) (lf 4764917767) (lf 4764917767)) (lf 4094042157) (lf 114912791199888) (lf 208915598770236)) (node (node (lf 7674638256168252850316) (lf 14362124374) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685090997) (lf 1794139) (lf 3506491)) (node (lf 32437673631771) (lf 4094074909) (lf 66528037642343) (lf 3342697)) (node (lf 88521290481808) (lf 99739700883462732043010058) (lf 132507057856689) (lf 86871619387416))) (node (node (node (lf 2885804043) (lf 15704899690) (lf 2885804043) (lf 2885804043)) (lf 11745452175) (lf 133605361361107) (lf 3514795)) (node (node (lf 14161207443) (lf 16241279077) (lf 14161207443) (lf 14161207443)) (lf 12416639127) (lf 138553096569036) (lf 3342661)) (node (lf 120407060603027) (lf 1433759) (lf 1925227) (lf 3391859)) (node (lf 98967590600866) (lf 7315497035) (lf 134706483716307) (lf 86871887822876))) (node (node (node (lf 95118293082253) (lf 138550679928886) (lf 95118293082253) (lf 95118293082253)) (lf 797232803100295312) (lf 1745107) (lf 3359007)) (node (node (lf 47832447000599) (lf 138555109113976) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297257) (lf 193520355442768) (lf 3359063)) (node (lf 10551960966121102983182) (lf 1745101) (lf 68727060930667) (lf 3375485)) (node (lf 3288670247) (lf 43435743043599) (lf 112434676557187076642734132) (lf 138548935098396)))) (node (node (node (node (lf 1204359) (lf 12215148598) (lf 1204359) (lf 1204359)) (lf 129204361732267) (lf 62127843434513) (lf 1693419987324829752)) (node (node (lf 113811198697611) (lf 16643981379) (lf 113811198697611) (lf 113811198697611)) (lf 1482805) (lf 5973401685) (lf 3162419)) (node (lf 7896026205551422750854) (lf 12550824091) (lf 1612345848116297766) (lf 3162467)) (node (lf 2214830105) (lf 7047028807) (lf 1135037413930401964) (lf 102264245534736))) (node (node (node (lf 11208351879) (lf 16643981347) (lf 11208351879) (lf 11208351879)) (lf 11879686315) (lf 63227757764691) (lf 3129438)) (node (node (lf 1543675923) (lf 136353804124246) (lf 1543675923) (lf 1543675923)) (lf 16443154581) (lf 1558297154224209946) (lf 3375425)) (node (lf 32437673615379) (lf 95509714816837451367415836) (lf 66527500754985) (lf 3506539)) (node (lf 811043) (lf 129206509478091) (lf 1085497268139327664) (lf 100065759117336))) (node (node (node (lf 5033517067) (lf 16912859260) (lf 5033517067) (lf 5033517067)) (lf 7583703085) (lf 133605092909203) (lf 3211535)) (node (node (lf 7748434236364146507923) (lf 133056342933606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3825655861) (lf 138552693850268) (lf 3162443)) (node (lf 120409073868947) (lf 4094042145) (lf 1630362445917470762) (lf 3178869)) (node (lf 10846928731713944436742) (lf 1679563) (lf 134156727763122) (lf 100066027552796))) (node (node (node (lf 17043571204107) (lf 119859250413626) (lf 17043571204107) (lf 17043571204107)) (lf 63225878454323) (lf 1761367) (lf 3522847)) (node (lf 30238650327047) (lf 833265998702641304) (lf 193519952724000) (lf 3539287)) (node (lf 10805829775) (lf 56630687899719) (lf 68726792478765) (lf 3473789)) (node (lf 3288670217) (lf 12322848423038629232654) (lf 139104664576213) (lf 100066161770526)))) (node (node (node (node (lf 1335443) (lf 13825761358) (lf 1335443) (lf 1335443)) (lf 129205167022219) (lf 5436416017) (lf 16712106168)) (node (node (lf 6420178585566483398790) (lf 13825253454) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 4094107701) (lf 5973401625) (lf 3359031)) (node (lf 84122774184073) (lf 1548349) (lf 128108608643239) (lf 3408231)) (node (lf 2214797329) (lf 1663051) (lf 62129722695729) (lf 9664503824))) (node (node (node (lf 13356032135) (lf 12215238710) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 63227757748243) (lf 3227907)) (node (node (lf 5570224147) (lf 128657491050586) (lf 5570224147) (lf 5570224147)) (lf 31339772698647) (lf 120410617757850) (lf 3506497)) (node (lf 50031738740763) (lf 139100905971869) (lf 108807751488355205353373736) (lf 3342701)) (node (lf 1859747) (lf 129207314800843) (lf 1990771) (lf 119856968712216))) (node (node (node (lf 13624270987) (lf 117659958689846) (lf 13624270987) (lf 13624270987)) (lf 11216124826914660876304) (lf 1089988771796639890) (lf 3211543)) (node (node (lf 99516339658901) (lf 133056611369066) (lf 99516339658901) (lf 99516339658901)) (lf 8120639543) (lf 778271) (lf 3342667)) (node (lf 33537319477275) (lf 175925618933792) (lf 130307900137643) (lf 3252619)) (node (lf 127004935774343) (lf 14027432077) (lf 66528306159701) (lf 117658213859356))) (node (node (node (lf 43432789794827) (lf 131953878499386) (lf 43432789794827) (lf 43432789794827)) (lf 63225878437907) (lf 47834326425623) (lf 3260709)) (node (lf 84023517546404981246148614) (lf 33539064487979) (lf 106994141352965631956762658) (lf 3391835)) (node (lf 720663361889681550) (lf 56630687883271) (lf 110016382146554406048989228) (lf 3383707)) (node (lf 12416524455) (lf 114363102478534) (lf 139104933028021) (lf 117658348077086)))) (node (node (node (node (lf 1543626759) (lf 15435874339) (lf 1543626759) (lf 1543626759)) (lf 3288703019) (lf 114912858316945) (lf 68727329366077)) (node (node (lf 114909770817679) (lf 133054732320846) (lf 114909770817679) (lf 114909770817679)) (lf 7852236853) (lf 8120901705) (lf 3506487)) (node (lf 828750302635278472) (lf 8389107771) (lf 127558852821158) (lf 3539303)) (node (lf 88521357631633) (lf 58829979639883) (lf 1657386792527921200) (lf 133050571571216))) (node (node (node (lf 92368641532038) (lf 14362722390) (lf 92368641532038) (lf 92368641532038)) (lf 11879702699) (lf 102158438020455122562727954) (lf 3326211)) (node (node (lf 12013707411) (lf 138553095848026) (lf 12013707411) (lf 12013707411)) (lf 1396146124410372118) (lf 14698520733) (lf 3195205)) (node (lf 85232590831888008332066826) (lf 1532079) (lf 136905372803241) (lf 3457393)) (node (lf 1482915) (lf 981897982156300426) (lf 1666395641519816786) (lf 131951596797976))) (node (node (node (lf 7453250302387237781643) (lf 128655075131446) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132503030849705) (lf 7852433491) (lf 3277083)) (node (node (lf 1237015) (lf 136355548954736) (lf 1237015) (lf 1237015)) (lf 8120639529) (lf 6376054863) (lf 3260753)) (node (lf 1302559) (lf 811075) (lf 1062978719843958954) (lf 3449251)) (node (lf 8486285992611741450374) (lf 1695823) (lf 68727597867093) (lf 128653330300956))) (node (node (node (lf 96216999387275) (lf 13825065027) (lf 96216999387275) (lf 96216999387275)) (lf 133602945179827) (lf 12617996332616565440534) (lf 3211559)) (node (lf 118208171548823) (lf 11584825526706189451290) (lf 133056343859362) (lf 3539291)) (node (lf 2214846493) (lf 127008023109831) (lf 132507057873069) (lf 3506559)) (node (lf 12416524425) (lf 113813011087502) (lf 1135043461982617780) (lf 128653464518686))))) (node (node (node (node (node (lf 548875) (lf 1425443) (lf 548875) (lf 548875)) (lf 58827831861259) (lf 62127843434569) (lf 1693419988130267224)) (node (node (lf 113811198713999) (lf 15704342595) (lf 113811198713999) (lf 113811198713999)) (lf 133603213598867) (lf 118211594469526) (lf 3309867)) (node (lf 118208171532423) (lf 12685107379) (lf 958565) (lf 3490145)) (node (lf 2214846481) (lf 126457663250566) (lf 139104396091565) (lf 10939924496))) (node (node (node (lf 4765048839) (lf 16107462768) (lf 4765048839) (lf 4765048839)) (lf 3288702989) (lf 131955422757008) (lf 16980549869)) (node (node (lf 7674638256168252850312) (lf 128657222615126) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12416622741) (lf 50033349713947) (lf 3522875)) (node (lf 50029859676187) (lf 8389107765) (lf 62129454243913) (lf 3359083)) (node (lf 319523) (lf 99740291179273090748661770) (lf 132507057660081) (lf 10200834072))) (node (node (node (lf 5033287691) (lf 16107552880) (lf 5033287691) (lf 5033287691)) (lf 792729753094504590) (lf 133604958691475) (lf 3547567)) (node (node (lf 12013756563) (lf 16643981413) (lf 12013756563) (lf 12013756563)) (lf 12282388631) (lf 119860996178076) (lf 3162439)) (node (lf 120407060603019) (lf 102266796621982) (lf 59930565173323) (lf 3424627)) (node (lf 1368103) (lf 7315529805) (lf 134706483585203) (lf 10469269532))) (node (node (node (lf 112710479126669) (lf 12482797626) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 16443416787) (lf 3408159)) (node (lf 30238650327059) (lf 136901614297241) (lf 193520355442720) (lf 3408215)) (node (lf 10551960966121102950414) (lf 1736908) (lf 62129722712141) (lf 3391869)) (node (lf 3825541159) (lf 12322848423588720623686) (lf 139104933028083) (lf 10603487262)))) (node (node (node (node (lf 1335431) (lf 12482723875) (lf 1335431) (lf 1335431)) (lf 129204227498123) (lf 7583965261) (lf 136905641238713)) (node (node (lf 113810124955783) (lf 16912449603) (lf 113810124955783) (lf 113810124955783)) (lf 3825639475) (lf 66526426882133) (lf 3277107)) (node (lf 1253401) (lf 12550758555) (lf 1612345848116068390) (lf 3309923)) (node (lf 2214830097) (lf 5973352521) (lf 1135039063399170220) (lf 9664225296))) (node (node (node (lf 13355835527) (lf 16644333688) (lf 13355835527) (lf 13355835527)) (lf 12684992683) (lf 63228026200147) (lf 3162371)) (node (node (lf 1812111379) (lf 138552827412566) (lf 1812111379) (lf 1812111379)) (lf 1499191) (lf 12765570287405265141786) (lf 3408193)) (node (lf 50029859659795) (lf 139100906021045) (lf 66528037642281) (lf 3178861)) (node (lf 1368227) (lf 113813212455051) (lf 132506990543024) (lf 102264782405656))) (node (node (node (lf 13624254603) (lf 102266795671606) (lf 13624254603) (lf 13624254603)) (lf 3288670225) (lf 133605361344659) (lf 3244303)) (node (node (lf 15944596496403) (lf 136354877866086) (lf 15944596496403) (lf 15944596496403)) (lf 66524279136309) (lf 778331) (lf 3195211)) (node (lf 120409073868939) (lf 175925887434800) (lf 1630362445917274154) (lf 3277173)) (node (lf 10847144904496058220550) (lf 15906480331) (lf 133605831098546) (lf 102265050841116))) (node (node (node (lf 17043571204103) (lf 12483076154) (lf 17043571204103) (lf 17043571204103)) (lf 32439284424723) (lf 48934106587207) (lf 3178789)) (node (lf 47830836371463) (lf 1116994424628740248) (lf 1859683) (lf 3178841)) (node (lf 10671579287) (lf 56630687948871) (lf 68727060930637) (lf 3506557)) (node (lf 7046832169) (lf 114912858300615) (lf 139104664576181) (lf 102265185058846)))) (node (node (node (node (lf 89070240874630) (lf 14362001443) (lf 89070240874630) (lf 89070240874630)) (lf 6862972516324592599178) (lf 7583965201) (lf 136905574121656)) (node (node (lf 1187857) (lf 126457662455886) (lf 1187857) (lf 1187857)) (lf 3825639445) (lf 66526426882121) (lf 3408183)) (node (lf 6789122479188201341064) (lf 4094124085) (lf 128108608413863) (lf 3424615)) (node (lf 270361) (lf 50033081294923) (lf 62129722499121) (lf 126453501706256))) (node (node (node (lf 84122371432583) (lf 12483674170) (lf 84122371432583) (lf 84122371432583)) (lf 15906349229) (lf 63228026183699) (lf 3260675)) (node (node (lf 3422773267) (lf 131956025983066) (lf 3422773267) (lf 3422773267)) (lf 1396146674501828646) (lf 16980336853) (lf 3522881)) (node (lf 50031738707987) (lf 139100905906333) (lf 136905372803303) (lf 3285391)) (node (lf 10773348927599370633250) (lf 120410416439435) (lf 64329148555347) (lf 10201374744))) (node (node (node (lf 11476885643) (lf 119858981978166) (lf 11476885643) (lf 11476885643)) (lf 97318524526737) (lf 1089990970819895442) (lf 3490073)) (node (node (lf 117108525703317) (lf 136355146301546) (lf 117108525703317) (lf 117108525703317)) (lf 66524279136297) (lf 6376087639) (lf 3359055)) (node (lf 10478020867438799962132) (lf 581699) (lf 129207851638955) (lf 3375481)) (node (lf 127005875364007) (lf 1941709) (lf 66528306159669) (lf 119857237147676))) (node (node (node (lf 43432789794823) (lf 133053390143546) (lf 43432789794823) (lf 43432789794823)) (lf 92484965266054652776169490) (lf 12617996333166656897094) (lf 3309861)) (node (lf 87421443301523) (lf 33539064487963) (lf 106994141370980030466244642) (lf 3440987)) (node (lf 1318945) (lf 98530627489893313900199942) (lf 110016824881924623227781164) (lf 3408255)) (node (lf 15637749927) (lf 936862535504150670) (lf 136905641074869) (lf 119857371365406)))) (node (node (node (node (lf 2617368583) (lf 15436374118) (lf 2617368583) (lf 2617368583)) (lf 4094009387) (lf 132505178595473) (lf 208915598835820)) (node (node (lf 6493974569610265067656) (lf 136353267253326) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12416622771) (lf 5973286937) (lf 3522871)) (node (lf 828750302635262088) (lf 33539064504349) (lf 127558852591782) (lf 3178857)) (node (lf 88521357598865) (lf 50033081278475) (lf 1657386792527724592) (lf 136349106503696))) (node (node (node (lf 1138699) (lf 14631157850) (lf 1138699) (lf 1138699)) (lf 97318524510351) (lf 120410953392339) (lf 3350935)) (node (node (lf 14161191059) (lf 15435874405) (lf 14161191059) (lf 14161191059)) (lf 12416639155) (lf 16980336797) (lf 3227973)) (node (lf 85232590957988797898440714) (lf 1532063) (lf 131957033582760) (lf 3482023)) (node (lf 1417385) (lf 1053962173263995018) (lf 1666395641519816754) (lf 133051108442136))) (node (node (node (lf 9887797121271134789642) (lf 131953610063926) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 132503030849681) (lf 7852466261) (lf 3293467)) (node (node (lf 17044108140563) (lf 138554572243056) (lf 17044108140563) (lf 17044108140563)) (lf 8120639513) (lf 6376054815) (lf 3162451)) (node (lf 18144022454287) (lf 630857) (lf 129758144315562) (lf 3506553)) (node (lf 8486322021408760414342) (lf 44535523139655) (lf 68727597867061) (lf 131951865233436))) (node (node (node (lf 113809185431691) (lf 14362001475) (lf 113809185431691) (lf 113809185431691)) (lf 133603213615283) (lf 118211661586583) (lf 3309863)) (node (lf 118207768879239) (lf 1414163272303001642) (lf 133056612294818) (lf 3318163)) (node (lf 2214846493) (lf 118211393151111) (lf 139104127639757) (lf 3539327)) (node (lf 15637881001) (lf 1712209) (lf 2039929) (lf 131951999451166))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1425571) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10994520700901422022666) (lf 7583965263) (lf 1693419988130267192)) (node (node (lf 96217938911371) (lf 16107044931) (lf 96217938911371) (lf 96217938911371)) (lf 6863008549520194945170) (lf 14430027926) (lf 3326251)) (node (lf 118209782145159) (lf 12685107371) (lf 1892455) (lf 3514795)) (node (lf 270367) (lf 126458200121478) (lf 132507057627309) (lf 11678122000))) (node (node (node (lf 13355786375) (lf 16241279011) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 1728595) (lf 16980549821)) (node (node (lf 7674638256168252833928) (lf 131955757547606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16443187381) (lf 1558297154224275530) (lf 3277117)) (node (lf 50029725442067) (lf 8389107757) (lf 62129454243881) (lf 3391851)) (node (lf 352291) (lf 99740291233316286277107722) (lf 132506990739664) (lf 10939990040))) (node (node (node (lf 2885902347) (lf 16241770610) (lf 2885902347) (lf 2885902347)) (lf 1450033) (lf 133605361377491) (lf 3383707)) (node (node (lf 14161240211) (lf 16912449637) (lf 14161240211) (lf 14161240211)) (lf 828762948696850582) (lf 138553096568988) (lf 3211591)) (node (lf 120407194820755) (lf 4094107697) (lf 59930565173291) (lf 3506547)) (node (lf 56628540153895) (lf 5436448781) (lf 134156727894226) (lf 10940022812))) (node (node (node (lf 918828891648401546) (lf 113262180548666) (lf 918828891648401546) (lf 918828891648401546)) (lf 32439284441139) (lf 2007253) (lf 3440927)) (node (lf 47830836371475) (lf 136901614280857) (lf 193520355377184) (lf 3424599)) (node (lf 10551960965571011592206) (lf 1630279) (lf 62129722712109) (lf 3416479)) (node (lf 7046766631) (lf 12322848423588720623630) (lf 136905641320661) (lf 10940039198)))) (node (node (node (node (lf 1204363) (lf 12483584058) (lf 1204363) (lf 1204363)) (lf 129205167055019) (lf 5436448785) (lf 16712106216)) (node (node (lf 113811198697607) (lf 117661569302606) (lf 113811198697607) (lf 113811198697607)) (lf 4094074931) (lf 5973401673) (lf 3309875)) (node (lf 84628054252200188107210772) (lf 102816351084699) (lf 1612345298024710182) (lf 3342691)) (node (lf 2214830097) (lf 7047094345) (lf 1974385) (lf 113259361976336))) (node (node (node (lf 11208417415) (lf 16912449571) (lf 11208417415) (lf 11208417415)) (lf 15906218155) (lf 63228026216531) (lf 3187075)) (node (node (lf 1812127763) (lf 14630559834) (lf 1812127763) (lf 1812127763)) (lf 31339772796967) (lf 14698569931) (lf 3440961)) (node (lf 32437673615371) (lf 139100906021037) (lf 108807456308923179341512744) (lf 3244397)) (node (lf 1400995) (lf 129207314784459) (lf 132506722107568) (lf 113259898847256))) (node (node (node (lf 10403045515) (lf 12214362166) (lf 10403045515) (lf 10403045515)) (lf 7583703081) (lf 1089990970954121427) (lf 3326223)) (node (node (lf 46731190542357) (lf 138553901154406) (lf 46731190542357) (lf 46731190542357)) (lf 3825655849) (lf 778327) (lf 3244363)) (node (lf 6862900449933387776138) (lf 175925887434784) (lf 1630361895557480490) (lf 3309941)) (node (lf 127005338443943) (lf 1712333) (lf 2007157) (lf 10469531676))) (node (node (node (lf 43431850270727) (lf 126456320278586) (lf 43431850270727) (lf 43431850270727)) (lf 63225878470707) (lf 48934106587159) (lf 3195173)) (node (lf 47832447049751) (lf 1116994424628641944) (lf 63229100089443) (lf 3211609)) (node (lf 10671579279) (lf 47834057990151) (lf 68727060930605) (lf 3539325)) (node (lf 7046897705) (lf 114912858267791) (lf 134706483601589) (lf 10603749406)))) (node (node (node (node (lf 1105927) (lf 14630469667) (lf 1105927) (lf 1105927)) (lf 8633913990596238000266) (lf 101553901283135817486237712) (lf 16712007864)) (node (node (lf 82209907429036952849072140) (lf 128656685744206) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7852204085) (lf 8120901717) (lf 3424567)) (node (lf 720660063086346376) (lf 4094124077) (lf 127008828350631) (lf 3457383)) (node (lf 270353) (lf 58829174317131) (lf 62129454063665) (lf 128652524994576))) (node (node (node (lf 92919001391241) (lf 1425475) (lf 92919001391241) (lf 92919001391241)) (lf 15906218125) (lf 102157552558725185994768402) (lf 3285391)) (node (node (lf 5570256915) (lf 133055537627226) (lf 5570256915) (lf 5570256915)) (lf 1396146674501828630) (lf 14698586269) (lf 3547567)) (node (lf 50031738707979) (lf 851282596235411612) (lf 132506789404841) (lf 3375473)) (node (lf 1384611) (lf 129206509461643) (lf 64329148424243) (lf 126454038577176))) (node (node (node (lf 13624369291) (lf 12214640694) (lf 13624369291) (lf 13624369291)) (lf 132503030849709) (lf 1744981) (lf 3522841)) (node (node (lf 117110136348821) (lf 138554169589866) (lf 117110136348821) (lf 117110136348821)) (lf 66524279136281) (lf 6376087631) (lf 3457359)) (node (lf 10478020867438799962124) (lf 614467) (lf 129758144512202) (lf 3408249)) (node (lf 127005338427527) (lf 1679501) (lf 68727329415253) (lf 10469810204))) (node (node (node (lf 9961593089371192508422) (lf 136351925076026) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 92487031301390908245950482) (lf 12617996333166656897046) (lf 3326245)) (node (lf 118207768879251) (lf 33539064422427) (lf 133606435250403) (lf 3473755)) (node (lf 18144022470681) (lf 98531217785703672605851654) (lf 139104396091627) (lf 3441023)) (node (lf 12416589993) (lf 114363102478478) (lf 1117027414004367540) (lf 10604027934)))) (node (node (node (node (lf 4764852231) (lf 15704342563) (lf 4764852231) (lf 4764852231)) (lf 3020251149) (lf 132505178579089) (lf 1711436585663037500)) (node (node (lf 7674566190327676371080) (lf 138552290541646) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12685058227) (lf 8120901657) (lf 3359035)) (node (lf 1269787) (lf 68723570860085) (lf 127008761233574) (lf 3211625)) (node (lf 88521223381137) (lf 58829174300683) (lf 1657386792259289136) (lf 138548129792016))) (node (node (node (lf 1006739467) (lf 1425509) (lf 1006739467) (lf 1006739467)) (lf 11879702695) (lf 133605092925651) (lf 3449251)) (node (node (lf 10403111059) (lf 15704342629) (lf 10403111059) (lf 10403111059)) (lf 101717107957911) (lf 16980287645) (lf 3260741)) (node (lf 87421711769739) (lf 1499311) (lf 136355080093864) (lf 3506545)) (node (lf 1482921) (lf 1679437) (lf 1666395641519685682) (lf 136349643374616))) (node (node (node (lf 86321394720907) (lf 133053121708086) (lf 86321394720907) (lf 86321394720907)) (lf 132503030833297) (lf 5973385237) (lf 3391773)) (node (node (lf 30238650343447) (lf 136355683172466) (lf 30238650343447) (lf 30238650343447)) (lf 136901614297269) (lf 6375989279) (lf 3277139)) (node (lf 17044242358287) (lf 696393) (lf 129207784521898) (lf 3187075)) (node (lf 8486322024707295297670) (lf 44535523139599) (lf 112434528969722038816768052) (lf 133051376877596))) (node (node (node (lf 96216999387271) (lf 14630469699) (lf 96216999387271) (lf 96216999387271)) (lf 133602810945683) (lf 14430126278) (lf 3326247)) (node (lf 118209782161559) (lf 1414163272303001626) (lf 827491) (lf 3375457)) (node (lf 2214846489) (lf 127007486173319) (lf 139104127639725) (lf 83572547584016)) (node (lf 8560118009301034123400) (lf 5436465229) (lf 66528306077785) (lf 133051511095326))))) (node (node (node (node (node (lf 1138823) (lf 12214255651) (lf 1138823) (lf 1138823)) (lf 10994736873683535806474) (lf 5436465169) (lf 1693419988130136120)) (node (node (lf 113810124955787) (lf 16241279043) (lf 113810124955787) (lf 113810124955787)) (lf 8929061900174174208146) (lf 118211594469526) (lf 3211569)) (node (lf 6715326495144419672198) (lf 12550824107) (lf 1612345848116297798) (lf 3539297)) (node (lf 2214830105) (lf 5973286983) (lf 1080994218401956012) (lf 100065222246416))) (node (node (node (lf 10134610055) (lf 16241680498) (lf 10134610055) (lf 10134610055)) (lf 7315365933) (lf 50033618231379) (lf 139104597409980)) (node (node (lf 1204243) (lf 133055269191766) (lf 1204243) (lf 1204243)) (lf 16443220149) (lf 1558297154224275482) (lf 3350935)) (node (lf 50031738724379) (lf 8389107741) (lf 66527500755017) (lf 3457387)) (node (lf 417827) (lf 120410416455883) (lf 132506990739632) (lf 11678187544))) (node (node (node (lf 5033385995) (lf 16644423800) (lf 5033385995) (lf 5033385995)) (lf 3288702993) (lf 120410953375891) (lf 3178765)) (node (node (lf 14161436819) (lf 131956831289446) (lf 14161436819) (lf 14161436819)) (lf 1515577) (lf 138553096503452) (lf 3342663)) (node (lf 120407194820747) (lf 4094107681) (lf 1630362445917470794) (lf 3539315)) (node (lf 56628540137479) (lf 14027432139) (lf 134156727894194) (lf 11678220316))) (node (node (node (lf 1171471) (lf 117660227125306) (lf 1171471) (lf 1171471)) (lf 63225610018867) (lf 1745045) (lf 3490079)) (node (lf 47832446984211) (lf 136901614182553) (lf 1585318751787155488) (lf 3490135)) (node (lf 88521357615255) (lf 56630151028807) (lf 68726792478797) (lf 3441021)) (node (lf 3825606697) (lf 12322848423588720590862) (lf 136905641320629) (lf 11678236702)))) (node (node (node (node (lf 1335435) (lf 13825064995) (lf 1335435) (lf 1335435)) (lf 129204361715851) (lf 7583965257) (lf 136905574121656)) (node (node (lf 113811198828687) (lf 119860592590926) (lf 113811198828687) (lf 113811198828687)) (lf 7852171315) (lf 8120901719) (lf 3326259)) (node (lf 84628054252200188107210760) (lf 846779546229620890) (lf 128108608643271) (lf 3359079)) (node (lf 270365) (lf 7047159881) (lf 62129722695761) (lf 119856431841296))) (node (node (node (lf 13355901063) (lf 16912769148) (lf 13355901063) (lf 13355901063)) (lf 12685025453) (lf 50033618214931) (lf 3195139)) (node (node (lf 3422740499) (lf 126458467762266) (lf 3422740499) (lf 3422740499)) (lf 31339772796951) (lf 120410684874907) (lf 3473729)) (node (lf 50029859659787) (lf 139100906021021) (lf 108807751456828358694338600) (lf 3309933)) (node (lf 1466531) (lf 129206375243915) (lf 1085497268139327664) (lf 117657945423896))) (node (node (node (lf 11476787339) (lf 113261912113206) (lf 11476787339) (lf 11476787339)) (lf 7583703057) (lf 981902380739747986) (lf 3457297)) (node (node (lf 86321931657363) (lf 131957099724906) (lf 86321931657363) (lf 86321931657363)) (lf 3825655833) (lf 778319) (lf 3293515)) (node (lf 1286173) (lf 175925887369248) (lf 130307900334283) (lf 3342709)) (node (lf 127005875314855) (lf 15906513101) (lf 68727597867123) (lf 113260167282716))) (node (node (node (lf 43432789811215) (lf 128655343566906) (lf 43432789811215) (lf 43432789811215)) (lf 63225610002451) (lf 48934106488855) (lf 3227941)) (node (lf 47832446984199) (lf 1531963) (lf 106993846205060452603936802) (lf 3359067)) (node (lf 10671546511) (lf 56630151012359) (lf 62129722466349) (lf 3359103)) (node (lf 11879653543) (lf 113813078204559) (lf 139104933028053) (lf 113260301500446)))) (node (node (node (node (lf 1006706695) (lf 14631067738) (lf 1006706695) (lf 1006706695)) (lf 1417261) (lf 132505178595533) (lf 2072701)) (node (node (lf 114908697059465) (lf 131955220676686) (lf 114908697059465) (lf 114908697059465)) (lf 4094074901) (lf 5973385241) (lf 3473719)) (node (lf 828750302635278484) (lf 4094124061) (lf 127558852821190) (lf 3506535)) (node (lf 88521357631641) (lf 58829979623499) (lf 1657386792527921232) (lf 131951059927056))) (node (node (node (lf 83572548509830) (lf 13825851470) (lf 83572548509830) (lf 83572548509830)) (lf 8707709976289488486540) (lf 102158438002440724053245970) (lf 3293443)) (node (node (lf 5570453523) (lf 136354072559706) (lf 5570453523) (lf 5570453523)) (lf 1396146674501730326) (lf 16980336845) (lf 3178821)) (node (lf 85231410240267290920763402) (lf 1532087) (lf 136904835915945) (lf 3408241)) (node (lf 1417379) (lf 129207314768011) (lf 63228563054643) (lf 128653061865496))) (node (node (node (lf 13624500363) (lf 126456051843126) (lf 13624500363) (lf 13624500363)) (lf 97318524493969) (lf 5973385299) (lf 3244315)) (node (node (lf 954862087519248530) (lf 133057014022256) (lf 954862087519248530) (lf 954862087519248530)) (lf 8120639541) (lf 6376087583) (lf 3490127)) (node (lf 6936696433977169445004) (lf 680003) (lf 129758144512170) (lf 3424633)) (node (lf 6715398561535624495238) (lf 15906480269) (lf 68727329415221) (lf 126454307012636))) (node (node (node (lf 87420906365067) (lf 138550948364346) (lf 87420906365067) (lf 87420906365067)) (lf 92487031319405306755432466) (lf 12617996333166656798742) (lf 3162407)) (node (lf 87421443301511) (lf 32439015923739) (lf 128658297348258) (lf 3490139)) (node (lf 18144022470673) (lf 98531217821732469624815622) (lf 132507057873101) (lf 3473791)) (node (lf 15637815465) (lf 114363102445710) (lf 1135041812513849524) (lf 126454441230366)))) (node (node (node (node (lf 2617434119) (lf 15704809578) (lf 2617434119) (lf 2617434119)) (lf 7315234859) (lf 131955422773452) (lf 208915598835772)) (node (node (lf 7674638247921714299016) (lf 119861129461846) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16443154611) (lf 103972048106303450790821912) (lf 3391803)) (node (lf 17044376608787) (lf 68723570860061) (lf 1908841) (lf 3309929)) (node (lf 88521290514576) (lf 58829979607051) (lf 132507057856721) (lf 85772107743256))) (node (node (node (lf 1812062219) (lf 15436464230) (lf 1812062219) (lf 1812062219)) (lf 11745452199) (lf 118211795902611) (lf 3482023)) (node (node (lf 12013723795) (lf 16107044965) (lf 12013723795) (lf 12013723795)) (lf 12416639143) (lf 16980222109) (lf 3293509)) (node (lf 120407194837147) (lf 1499295) (lf 136355549880488) (lf 3359091)) (node (lf 1482925) (lf 5436448843) (lf 1666395090623021106) (lf 138548666662936))) (node (node (node (lf 112709673787531) (lf 136351656640566) (lf 112709673787531) (lf 112709673787531)) (lf 132503030800529) (lf 7852433429) (lf 3490077)) (node (node (lf 47830836387863) (lf 138554706460786) (lf 47830836387863) (lf 47830836387863)) (lf 101717107875993) (lf 5973352481) (lf 3342675)) (node (lf 10551960966121102983190) (lf 11953940565911115726914) (lf 1941613) (lf 3219847)) (node (lf 1384489) (lf 44535523106831) (lf 112434676543674628493180980) (lf 136349911810076))) (node (node (node (lf 113809185431687) (lf 827459) (lf 113809185431687) (lf 113809185431687)) (lf 133603213631667) (lf 118211594469526) (lf 3162411)) (node (lf 118208171532435) (lf 1414163272302936090) (lf 860261) (lf 3408225)) (node (lf 2214846489) (lf 127008023044231) (lf 130307900154029) (lf 86871082516496)) (node (lf 1400875) (lf 62127843434573) (lf 66528305946681) (lf 136350046027806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf8a471c44508f9 0x239e20288e5899e 0x23a60d181a90a11 0x1c3a475c36508f9) (w 0x1dc433048ed8ee2 0x1aa2477c6a90cc3 0x4c40af48f18ee2 0x21d4265818511e7)) (q (w 0x24247ac8b70ffe 0x10641fa4091809e 0x1aca47cc08311ef 0x1d643ab46b38c86) (w 0x145a356c6ad11f7 0x1d6438048fd89ea 0x139c480c75711ff 0x241629086029207))) (q (q (w 0x241e457813110d9 0x58c484c6610df9 0x19143b786289217 0x243e3b886fc921b) (w 0x1bf4488c7710edd 0x139c48ac6291227 0x24664768752922f 0x1dfa34ec7710d39)) (q (w 0x19ca48dc7fb0826 0x24760d986bf0df6 0x18fc38a491f86be 0x1d4a491c50d1243) (w 0x249631489119222 0x7cc29f4927920a 0x24ae01383f69253 0xd8a496c7710e69)))) (q (q (q (w 0x190c334492f8832 0x24ce3bc86289263 0x19a431486430ef5 0x24d61b283f88cd3) (w 0x1faa49bc3170fb5 0x58249cc7e7041a 0x24f60c2893b8262 0x24fe26584d10fe5)) (q (w 0x219c43a848f122d 0x139c300859c9283 0x1aa437e873506a2 0x6bc14180128c03) (w 0x1a263ae86889287 0x9d60d982750cd6 0xd2a4a2c2d10565 0x24b438749478632))) (q (q (w 0x105c1b1470f8b2e 0x58a4a4c383125b 0xa124a5c17f01ba 0x8b4313494d8536) (w 0x1a74354494f8456 0xc641a682fb12a3 0x15d42d24953830a 0x255e2ba855492ab)) (q (w 0x25663b187650dfd 0x1c0a4adc6450ec1 0x257e358895d8e0a 0x1cec36a496189ca) (w 0x1b5e38286d692c7 0x139234ac63d0d29 0x1d9435549659212 0x134c3f949678ec6))))) (q (q (q (q (w 0x5040a1801292d3 0x25b63b886ee92d7 0x1904350496f8dfa 0x1a7e3b2869e92e3) (w 0x25c437b49738cc6 0x205e40b801292e3 0x4a4bac82f0025 0xde41f8480d901a)) (q (w 0x25e63ba862892ef 0x1334446808f1071 0x1fbc26d888c92f7 0x137426c87f092fb) (w 0x51c009497d92fa 0x1dc4348497f828a 0x260e35686069303 0xbf24c2c9810d51))) (q (q (w 0x190434c498784c6 0x1b924c4c667056e 0x2636332898b8eb2 0x19924c7c7710dc1) (w 0x202400946658d2a 0x214416888a89013 0x264625b83629153 0x264e428848f10bd)) (q (w 0x1d8a4cac98f0df9 0x190433349978eca 0x190438184e48ccf 0x9dc31a868a8c83) (w 0x1adc1af46358ce2 0x20be41781c09333 0x18ee0d9863b0ce9 0xa4e1af82931239)))) (q (q (q (w 0xfe233ac5e30c21 0x257c1a7491d88f6 0x267626688669337 0x2160438085106d) (w 0x171a106c20d0ab5 0x13d42ab499f8bc6 0x268e26684e49343 0x1bf44d2c7710da5)) (q (w 0x26a63b286f0934f 0x16aa4d5c5e30c19 0xb1c30849ad8b02 0x20dc26e87e6935f) (w 0x25a64b487f09363 0x25a426d84d7113d 0xc6418b87e092d3 0xd3c478876e9367))) (q (q (w 0xc5c43948f18c52 0x148428549b58fba 0x26e64028012936f 0x1fc2408c8110025) (w 0x1fda4ddc4cd09a2 0x13b43fc49bd89a2 0x13444e0c7fd137f 0x271626887e49387)) (q (w 0xea4104857f0ab1 0x271e21f84808aff 0x16b20ecc1ab03b1 0x169a0f7c1ef03e6) (w 0x1c143bc49c98a7a 0x272e33481628ef3 0x211a4e6c63f0e71 0x156a4e7c839091e)))))) (q (q (q (q (q (w 0x162a119c22b0466 0xd8421149d1879e 0x1c8e3b8872293a7 0x6f417549d58ea6) (w 0x1d643a142eb85da 0xfe41e383ba85db 0x1dc439f474387ee 0x27664b3834c93af)) (q (w 0x133c3f7808d0fcd 0x1c8c3b049db89a2 0x275c39a47238a8e 0x277621d836293af) (w 0x277e3a087650d25 0x187c39fc95b0e7d 0x256e136831f0b76 0x1d5c30f863d0ecd))) (q (q (w 0x40c07f80128c7b 0x1d9e1fd83f68eaf 0xd344f0c95105f9 0x27963ae862a93c7) (w 0x279e0d980050cd6 0x1d024f4c5cf0ffd 0x25ec4dd47418eca 0xb44469497b899e)) (q (w 0x27a64f4880093d7 0x18ae316862b0009 0x1cda274c49d09d1 0xe141fc462d932e) (w 0xb3c16887bc8e6f 0x27be168883093db 0x27c601380bd0025 0x1882321c6430d45)))) (q (q (q (w 0xc7c30f49f38abe 0x13e60d884f893eb 0xbf44fbc69d0ec1 0xfe24fdc61f13f3) (w 0x10842d549fd8762 0x13c028855c93ff 0x280e16883509403 0x1aba502c5750aad)) (q (w 0x13443f7463f8c7e 0x24fc1d88a07899e 0x278e18b89e29413 0x278a31fc63f0e71) (w 0x13443d049e384da 0x283626887e89417 0x2642507c26d0b7d 0x27140094a118966))) (q (q (w 0x284e26887e6938b 0x284a23fc0f508fd 0x13443fc4a158112 0x1c9e39d8726942f) (w 0x20ea50cc26d05f9 0x1d943924a1b8996 0x114623184508e4b 0x3ce07b80f30025)) (q (w 0xbea07bc4ed0a99 0x157c2d24a1d8c86 0x288612285ac943f 0x1adc36dc75d0db5) (w 0x1b263ae86c89447 0x26e2512c5cf1139 0x12c2045c08b011e 0x15843104a278762))))) (q (q (q (q (w 0x28ae23083629453 0x11142584a2d8902 0x28c62b0859a945f 0xfe2519c7590e25) (w 0x1341fa4a3586f2 0x28e605e8480946f 0x16942d581f70a79 0x28f61bd84869477)) (q (w 0x183430a82a50bed 0x29061e68a2c947f 0x1832521c3eb08f9 0x147c30a4a458b9a) (w 0xba614d82e8948f 0x183430881fb0a75 0x1c8e39186209493 0x4a525c1451371))) (q (q (w 0x1d8431047a58f4a 0x279435b46458c8a 0x279a35bc35f000a 0x17e24f2c26504d6) (w 0x4a153c625054e 0x136441c41b5836a 0x190c17e4625906e 0x20e4269883a949b)) (q (w 0x20c416787a6949f 0x294e267883694a3 0x131a4cdc99b09c5 0x1cf2262c4c506c2) (w 0x111424044c78e0a 0x295e23285c494ab 0xec41f84a598882 0x18340fd861094b7)))) (q (q (q (w 0x18d631a81b294bb 0x12c2182c3050c4d 0x37c0af4a5f8792 0x145427c4a6189b6) (w 0x29963b2866294c7 0x60417e897302c1 0x24443034a678632 0x29a62e789118c52)) (q (w 0x1dca535c91509c5 0x18a42528a6d9352 0x1ada538c4cb14df 0x1712539c3930736) (w 0x19940b14a7589ea 0xc9c1a64a77856a 0x260e4c1834c94f3 0x1bba53dc3d30b11))) (q (q (w 0x138253ec4a50c8a 0x15842a34a7f934e 0x2a0e29985ac9503 0x2a1623b899509cd) (w 0x23cc532ca650de1 0x1ada543c1310952 0x11cc0728a89884e 0x10bc5444a8b88ee)) (q (w 0x141c29281c89513 0x1ddc3144a8d8a1a 0x1c5638a873b151f 0x2a461cc81230951) (w 0x16b42d2823114f5 0x1bdc38289329527 0x138c1a38606952b 0x2a66090815e952f))))))) (q (q (q (q (q (q (w 0x148424e89030c11 0x2a6e1bc84869207 0x187a02ac055146d 0x28de24785cf152e) (w 0x1bdc2dc87050e89 0xe60fc8038952f 0xe8c31c86a70da1 0x15ec2aa41f9800a)) (q (w 0x1c0a54ec3a90da3 0x9342cc44c7898e 0x1bec33981b30a4a 0xa64192835f0d7e) (w 0x1d8430d862108b6 0x103c2cb4a9f8e6a 0x111441d45238a46 0x2a8e33282b49543))) (q (q (w 0xa6c552c5790381 0x2a9e3088a5d1492 0x23fe37288ff09c5 0x1462554c4050b2d) (w 0x10042734aab8a6a 0x2abe0bf87a6955b 0x1de631487790dcd 0x19a44794ab188ee)) (q (w 0x2ad63b986289567 0x2ade3f38ab31065 0x1dca197c32f0f8d 0x18a43b1c7630eca) (w 0x212455dc61b1573 0xd7a55ec5cd0bd2 0x1a9c1fe86c18d82 0x724539867d07c6)))) (q (q (q (w 0x143421785290a4e 0x1c4c36a84730a0e 0x13ac3ac873b0dca 0x18a42e287750eee) (w 0x20f44018835157a 0x1e9a33ec36b08aa 0x1d8430e4abf822e 0x162c0e88aaa9583)) (q (w 0xb0c2404aab8382 0x5fc55b4ac38b92 0x57a55bc7e709ae 0x1c542834ac58cd2) (w 0x1e9a38ac8430a42 0x11945614ac781fa 0x29745528a489587 0x1842564c27b154b))) (q (q (w 0x2b265648acb929a 0x17942e48481017e 0x141c48c8608959b 0x246641f88430a42) (w 0xad4271890f0d21 0x2b3e06e817f121f 0xd344b3c9670c41 0x243a568c3190326)) (q (w 0x132c41889ef030a 0x20ca487c2630fce 0x15d4424833b15a2 0x3e43d382d51232) (w 0xd94418855f121e 0xb5624080d908fa 0x1bf4487c3fb09c9 0x1a44033877107ea))))) (q (q (q (q (w 0x27bc0c282b514ee 0x1e9c07c87e71062 0x120406c82d5093a 0x98c2e284eb0996) (w 0x2b3442384650b92 0xb5641d8ac3100a 0x141a38ac715107d 0x2466290870f8e1e)) (q (w 0x2924561c59f0c19 0x2b361c283f10bca 0x212427089590c35 0xad2568c5cd0bd2) (w 0x3b4163873b0d2e 0x165c3f381130e72 0x14840408099012e 0xfec41f88430846))) (q (q (w 0x2660c18a6a812f 0xcec089c3191065 0x188404c86978fce 0x138438187050ed6) (w 0x15d420d88490f0a 0x98c1fd855f012e 0x4c0428108812f 0x1e9a39cc805017e)) (q (w 0x250c05c8ab7012e 0x1f9c07688050026 0x1e140c18916956f 0xfec3f38ab700f6) (w 0xdc17581fc956f 0x167c2d180970382 0x108c05c827d0af2 0x2adc04380810026)))) (q (q (q (w 0x201441881dd0e72 0x273c423883907b2 0x1f9c04c8784806f 0xa04009808500f6) (w 0xd8440285c9006e 0xfec4e78ad107b2 0xe141f883f90abe 0x20ec16a8a4f159a)) (q (w 0x141c28f860c806f 0x1dd43ac8713010b 0x2a9c2e440978c52 0x1c3a05cc8050bca) (w 0x1b9a0eec521080a 0x3b455842d58e0a 0x1dbc18c864485d7 0x167e19d86291066))) (q (q (w 0x1b9e17586458fce 0x15d442484d51062 0x157c1b581dd1086 0x3ac039816483bb) (w 0x1f9c098867d0cd2 0x19a6419855f09aa 0x19f631487630c41 0xaac13f833f0cd1)) (q (w 0x17142e484eb03ba 0x19a62af84d5157a 0x19a239cc2111285 0x1d8e4238839139e) (w 0x1dec09883191499 0x293619f86290fce 0xe0c23e80b90ec5 0x20fc41d8037106e)))))) (q (q (q (q (q (w 0x2e61fd83e2806f 0xc043b1c6430ef5 0x27dc3104aa78c52 0x52c419831f05fa) (w 0x47413180c30026 0x1724402896b0f8e 0x12c425984651092 0x4a01bc55f006e)) (q (w 0x12041c180bf076a 0x249c421496b88fa 0x2ade19d87e69563 0xde01b854f14ad) (w 0x1dec34dc6b50d35 0x120255ec629056a 0x20ca566c47d005e 0x98c526c27f149a))) (q (q (w 0x2b3452784650b92 0xfc2568c0371076 0x1382569c3f50056 0x2b5e1fd8ad5922a) (w 0xdac3734ad995a6 0x20c42af8ad9106e 0x2b3441c8a4f15a2 0x2b22373c83f006e)) (q (w 0x1842564c5e5100a 0x1e9c2e48ac905c6 0x244e784910bca 0x1b9c01b8acd1072) (w 0xdec01383f88dcf 0xcdc0894ac9947a 0x2b462ba8a488227 0xd945688919108d)))) (q (q (q (w 0xfec211807f07f2 0x20fc1b0855f15a6 0x211a48cc5751086 0x246441b81dd15a2) (w 0x201455241dd907e 0xfe41b2870e9233 0x2b4c1fd842300fe 0x19a441b470f8a42)) (q (w 0x9e448c88470e1e 0x20e42e4836103ba 0x17a42e284eb159a 0x20fc01b85751086) (w 0x29244e741dd8abe 0x15d42f48acd03ba 0x20ec3738849006e 0x27bc0768abc83bb))) (q (q (w 0xa14418833b0fce 0x293c5268263100a 0x2b3442388491072 0x17b42f285e904c6) (w 0x7742a785c50b96 0x77601b80091076 0x1c184859f0299 0x1334424855f0012)) (q (w 0x119456685c91072 0xdc25884b50966 0x153c52c403783ba 0x138201bc1dd006e) (w 0x295a0eec597098e 0x11f201bc03709ea 0x1f9a2a7cacd0706 0x19a63c2859f8102))))) (q (q (q (q (w 0x1b9e1f88ad30709 0x60c272890902c1 0x1f9c3c281310826 0x19c009808700f6) (w 0x132c40283f515a6 0x1ce4109470f9066 0xf4c1b14919809e 0x25bc2724037806e)) (q (w 0x4c40c284a712df 0xcfc41987e7149b 0x1f9a552c4cb066e 0x60c3f34ad1830a) (w 0x2b6e076815e95b3 0x28aa56ec77908e5 0x141a01bc03707a6 0xaec3084adf8a42))) (q (q (w 0x14640f8861495c3 0xaec2e34ae38a6e 0x14dc0e7851895cb 0x179c13c85c695cf) (w 0x2bae230844e95d3 0x2b5235dc6bb06bd 0x18b430d4ad5880a 0xc41c0462d8b2e)) (q (w 0x2bbe28b8aed8a32 0x1472578c37d0a39 0x1832494c5171252 0xe443734af38a66) (w 0x1bcc27084a507f6 0x1b943b887590dfa 0x4c434b4af58dc2 0x153a57bc2fb0602)))) (q (q (q (w 0x2be601b85550752 0x156c02783cd07e9 0x291430d4afb8752 0x141c28f858f148b) (w 0x13841fd83f106ca 0x1d6437e87610e26 0x18a43b787750ee2 0x2bf62658843107e)) (q (w 0x178c182894f0425 0x201457d8afd1092 0x1f9a182c3a90ab6 0x1e1403380811396) (w 0xfec20984df07ea 0x2abe55787e695f7 0x2014009875701ea 0x2bfe0ca878495fb))) (q (q (w 0x34108870f0832 0x1bf457d84e515fa 0x132c314876f0ee2 0xc1424080d90752) (w 0xdc1d4855b1592 0xc1657c84eb1086 0x153a387c3910ab5 0x1202182c363060a)) (q (w 0x20141fa805513e2 0x297c1d683cd0a9e 0xc161b183051076 0x11e24f8c3650905) (w 0x71c5448a7301ce 0x1bec38584f30a1a 0x12241cd835f0d7e 0x1b5427088e7091a)))))))) (q (q (q (q (q (q (q (w 0x1cec37e86e50e26 0x1dd43bb87710eb2 0x10141b584cd0ede 0x106457f89a28737) (w 0x1bf41d486e707f6 0x1dbc1cd8771106e 0x20f440188350c52 0x210c1b183bd0a82)) (q (w 0x20e42668831107e 0x2be6019809c8737 0x1e9c3f3878512fe 0x5cc0bd818d00ce) (w 0x13844d183e70922 0x1dc439d86fd0daa 0x1334402876f0eee 0x20dc1b584050c52))) (q (q (w 0xf541e687c70dce 0x20ec52f83ad0972 0x210c1b184cd0736 0x1b9a1cdc83f1072) (w 0x1734524497f8752 0xc142d8839a95f7 0x2a3400d850c8737 0x1bec385867b09e6)) (q (w 0x1234244835f0d7e 0x1c4c36a84e107ce 0x1dc43ac873b0dfa 0x20d43b787750eee) (w 0xdac266883d1006 0xfec4d14a8d880a 0x20dc37e83a90dce 0x1dbc54681850ee2)))) (q (q (q (w 0x16c419f86290fce 0x20fc42183bd0a82 0xd8c41c84cd0556 0x12a2182c39b060a) (w 0x3ac5458a73025e 0x11cc23b842f084e 0x1b943b987650de2 0x187a1cdc7750eb2)) (q (w 0x13ac28349a38b9a 0x2a3609884a89517 0x265623b899509c1 0x1d6438988eb0a0d) (w 0x155427586290eea 0x132c01b83630752 0x2c06423852111d7 0x84c2e481bf0bf1))) (q (q (w 0x14c00981490186 0x156c580883b14be 0xdc40283a91592 0xd7a580c61706c6) (w 0x1bec1b38b038d7e 0x6cc27586730a0e 0x17642ed81e70b8a 0x2414304859d0b9a)) (q (w 0x1c143ad87170e7a 0x774270856d0e06 0x153a39ec4050a42 0xc14421883f1602) (w 0x1f9c3ab84808eb7 0x135c3144757900a 0x2c1627585c49603 0x1c4c48285070b9a))))) (q (q (q (q (w 0x1dd43b887590ea6 0x17e2583c5210ede 0x2c262e285cb053e 0x1822583cb070c51) (w 0x2b5c3734925924a 0x273c39e88370752 0xef441e8803106a 0x20e4269883f108e)) (q (w 0x1d6c182884306c6 0x18944e7873c9617 0xeb41e686e7106e 0x20d43ad8b0b1076) (w 0xef441f883d1006 0xc14423884306c6 0x132c583883e8e7b 0x23ac2a7475b9086))) (q (q (w 0x210c18288470a42 0xf3437348eb907e 0xdac3ad4b078752 0x20fc4e78b07106e) (w 0x284441c883b108e 0x284441d88eb1092 0xc141b1873d1092 0x24642f385c8860b)) (q (w 0x16ac29c82290382 0x156c1fa8ad30b4a 0x177239ec3a9082e 0x20cc4a382950e9a) (w 0x1afc19d861f0df6 0xd7c12287e70d2e 0x100421385ab0736 0x20d4270847307f6)))) (q (q (q (w 0x13542fd883d1006 0x1dc43b086fd0d52 0x1dd43ac86e50ede 0x14340f285308737) (w 0x1c7c27986e58a0e 0xd7c35f86fb0e16 0x1c4c1cd848d0912 0xdac31487750eb2)) (q (w 0x200c41a854f1072 0xef42a085b1107a 0x135441f85fb0b1a 0xd8c182873d106e) (w 0x19a21cdc805006e 0x1e9a334c185032a 0x1afe24e848101ea 0xd8c01b84171475))) (q (q (w 0x28ea39ec39b060a 0x1cf42a789cf15ae 0xe6c18280370996 0x169429c81c08737) (w 0xf241e6829d0466 0x1cf62f185c90c4e 0xcfc4f781950699 0x23ae1e68a3a8eb7)) (q (w 0x20141cd88490e7a 0xe6e1828363006e 0x1bc1f289a709c9 0x48c19788328e7b) (w 0x109c539432f8262 0x11cc293801f085e 0x1b84283850d07c6 0x1c143b887170da6)))))) (q (q (q (q (q (w 0x13844ca87030dfa 0x8a42d546d386d6 0xc2c02983cd0426 0xeb42ad880514be) (w 0x1c5e511835e8dc3 0xc141cd86e11075 0x2b2a182c03706c6 0x4c2ad82110586)) (q (w 0x120456680bf12d6 0x1794524439b900a 0xe1401281148dc3 0x1f1c1fb80f301a6) (w 0x64c0c786690f4e 0x20140b981850fce 0xad423684a481e7 0x1aa43b886910dde))) (q (q (w 0xb1c15d883106a2 0xed40798a6b0c22 0x16ac37382450722 0x20e437082630bca) (w 0x3ce01b84a1149e 0x7fc1838af71065 0x26bc1a6469184c6 0x20c24cac6971233)) (q (w 0x184416382bb056a 0xe442528a6b08da 0x1a8437786910ab6 0x1bf438287710d32) (w 0x1e140ca84e50e06 0x179407983fb0836 0x293c41c86e104c6 0x1692079c0370942)))) (q (q (q (w 0x156c28f83910172 0x1c4c36a86910a0e 0x1ad43ac873b0d46 0x18a43bd87750eee) (w 0x1b84079883706d6 0x1284527883f1072 0x1c1437b40f3806e 0xbf44b884a88ddf)) (q (w 0x20cc11981270722 0xc0c52e87c70382 0x189c25e8311053a 0x1bde13185e5100a) (w 0xdc37b80f31091 0xdc1cd84a1149e 0x17942e485c509d6 0x52c25840f3860a))) (q (q (w 0xb044b580131596 0x12045668611017e 0x30c5708aca8737 0x1bde2ad84b1060e) (w 0x25a389cab71065 0xec441b836b0c4a 0x20141cd88390dee 0x1d8c3144097907e)) (q (w 0xc3455388328737 0x156c25881ff023a 0x25c41d430d84c6 0x13ac2e4803701e6) (w 0x25e18285e50b8a 0x20fa079c0ed0569 0x119418246f79562 0x1f9c0978a888eb3))))) (q (q (q (q (w 0xe440408a710952 0x102c37383f70f0a 0x1bc427083fb0826 0x1dcc3b887650dfa) (w 0xd941b483710ede 0x20d442187150c52 0x20e441f883d1006 0x1f9c34b875a86d3)) (q (w 0x1c0c38286b10132 0xfec20d84e10f0a 0x211c01b83691476 0xf8c348870e8133) (w 0x1cec1fd86a30daa 0x1dec3bb8a3b0d6a 0x211c1b586290e2a 0x49c3894369907e))) (q (q (w 0x273c04c46918246 0x25c01b8369106e 0x1d642e284eb0b92 0xe6c17e40999072) (w 0x1f1c419869106d3 0x189c25e83110606 0xc1401b80991092 0x2663ac85c904c6)) (q (w 0x1c544e4841b04c1 0x82c14283f5037a 0x4c2ad8211009e 0x2fc161836512d6) (w 0x120423e8acd0a9e 0x211c01b88050132 0x171427585c9012e 0x29fc1f140998eb2)))) (q (q (q (w 0xe4438a8a3b07f6 0x20fc423836b061a 0xa12181c9cf1072 0x534109833f037e) (w 0x12c418380530186 0xc1e1d884b50ab6 0xc1c41b854f0605 0xdc40280991076)) (q (w 0x13ac2e48097060a 0x189204bc7590b8a 0xc1c50d40998a9e 0x1d642e480970132) (w 0x25e1828037100a 0x155c2aa80570771 0x27bc16d8ac68133 0x200c41a86d28607))) (q (q (w 0x244c2724305907a 0x29b425343079602 0x147c2d3430d8c52 0xdac1f1439b848a) (w 0x1a8e1b588e68c4b 0x295c369c3c906c5 0xdc04b84f50aaa 0x1b561bc847c812f)) (q (w 0x582378c5330b49 0x6c427b470380de 0xa1e0d7828689ef 0x13ea0ebc1ab03ad) (w 0x6b410944fb8362 0x8560d682148427 0xa120edc1ab03b5 0x6bc4a64285835e))))))) (q (q (q (q (q (q (w 0x21e043808a8eb3 0x81a045c465054d 0x13fc2964207834a 0x14b628185de854f) (w 0xe921bbc35306ed 0xd541d143a586aa 0xe861aa83a08747 0x14c2297c4ff0a5d)) (q (w 0x140c2f0453189fe 0x177628185dc8bbf 0x9ca13bc1a704ed 0x68c0e44273834e) (w 0x15ce28085728393 0x10e22b8c5010ae1 0xd5c21a443986ae 0x10de1ab8436886b))) (q (q (w 0x72a102c1a50409 0xd4c1ba41cb8346 0xdce1a9837286eb 0x13ba278c1a909e1) (w 0x6a427944ef8352 0x1786268894a89e7 0x23ca3adc0f5138d 0x132c254476389ae)) (q (w 0x1dc6268893c8edf 0x7e213ac1a704e9 0x133454241f986aa 0x1dd61aa8a728ee7) (w 0x2a223bbc4cb14d5 0x1344183480586ae 0x23ce2688ace860f 0x12489c00b1555)))) (q (q (q (w 0x18e400246378c6e 0x18be31780048c73 0x12318c6310009 0x19ac0d940058c66) (w 0x19ae33681b28c67 0x6ca336c66f0365 0x19cc0d9466f8ce2 0x19c635c835e8367)) (q (w 0x18a21afc6bd06bd 0x1d9432e46298ef6 0x193e39d864e8cbb 0x197a329c7050ca5) (w 0x1ad432a465f8e0a 0x19ce3ae87088cab 0x19da35ac75d0d85 0x1d7433f46778eba))) (q (q (w 0x1ae63af86ca8cff 0x19aa317c75f0c5d 0x1d7c338466b8ebe 0x18c63a886308ce3) (w 0x1aea336c7510cd9 0x1ccc36c46bb8ea2 0x1639980048d7b 0xd7a337c7330cdd)) (q (w 0x1bec32d435f8e66 0x1b0e37d86ce8cb7 0x2c0a31bc6fb0c6d 0x1a9c32646cb8df6) (w 0x1a1635386848c9b 0x18e2347c6a70d1d 0x6ac00946398d4e 0x6e60dc80128357))))) (q (q (q (q (w 0x4a0d8c1b10025 0x6bc00941ad835a 0x6de0db8012835f 0x4a353c7e50025) (w 0x209c00946cf9036 0x1bee41180128db3 0x4a382c7c50025 0x207c00947099056)) (q (w 0x4e3c180128e67 0x702005c00b0381 0x440e0400f801e 0x7061ac84f08023) (w 0x13ca277c35909dd 0x13f40e044f186b2 0x13be27e84ee8383 0x2b6a278c4fd09e1))) (q (q (w 0x135c54344f389b6 0xbae26d82ea8e77 0x15523a8c99d1281 0x13c4dc475d8792) (w 0xd941f8475f87ea 0x11e40ae83e88ecb 0x26a44c589630956 0x1dee55a8979151e)) (q (w 0x18923c1c3c91455 0x14f42d646258732 0x14f62c482310376 0x6ba3e2c2bd0eb1) (w 0xd323f2c00f0016 0x31c2e3481b862e 0xf4c2d5481f889e 0x209e2c08a3a9047)))) (q (q (q (w 0x20ae2938529123d 0x1f9a49ec90d0d51 0xcfc4184941867e 0x1a3631b868c9297) (w 0xc5c4a6c12105f9 0x26761d386e692d7 0x172a4d7c46114ad 0x1f9a4e4c5c708c6)) (q (w 0x8c42c44a2382c2 0x2a3a527c5a50b5a 0x21044218a810e4e 0x3ac072863894af) (w 0xc9431d4a6d82c6 0x29fe2f28af294e7 0x2c12542c43d0da9 0x24f41a84a87884a))) (q (q (w 0x259e4b3834e9513 0x147c1a886ad0c11 0x2aae2d585a5048a 0x26e2558c6390dbd) (w 0x2b1e00780110016 0x19f2565c4250b91 0x2b3e42088430ac2 0x259a56dc5331525)) (q (w 0x16942d6855f048a 0x158442149678a66 0x152402483a095ef 0x2c0e21987749603) (w 0x2c1626a84a70952 0x187a583c36507c5 0x157c30d4b0b9572 0x24f649e834c961b)))))) (q (q (q (q (q (w 0xfda587c96307d1 0x2c460288007070a 0x187a589c6e70776 0x157c3164b158b6a) (w 0x2c660af87e6962f 0x157458dc22d0b15 0xfac27c8555163b 0x2afa58fc47d0daa)) (q (w 0x2afe163830305b6 0x11d2590c0d90909 0x17342dc4b2381c2 0x1c7a593c4eb164b) (w 0x1b2c3974b298d96 0xa9a595c2270ae2 0x26e2596c66b0e3a 0x27545404b2f80a2))) (q (q (w 0x24162e784ed120a 0x247a4eac3171279 0x292a598c56d0ad6 0x15842cb4a4b828e) (w 0x2cd61508ac69667 0x2cde31c86c706e9 0x120259cc53315dd 0x17343084b3b884a)) (q (w 0x18b259fc2c7167b 0x18fc2ce4b418b9a 0x2a5c252463f86a2 0x180c28f85a4952f) (w 0x129437988fb1687 0x210c56a8836968b 0x2d26212847c968f 0x239c5a5c4a506ca)))) (q (q (q (w 0x2d3e4d2896d169b 0x160427083fb0b49 0xa9a5a8c93312ba 0x171438e84f70a0a) (w 0xe341fe84250ce2 0x11542f484e1094a 0x147c0f68b5106c6 0x23ec4d4895d0c06)) (q (w 0x25e455a89331222 0x20d441e88410732 0x1634422883b106e 0xe441e38b44871b) (w 0x28ec1fd8304968b 0x211c27584f5107e 0x2d142aa4305806e 0x10941828099168b))) (q (q (w 0x211c1c68037012e 0x20e4422883b106e 0x151c10f8572871b 0x13ac3968b518a9a) (w 0x10041fe85c50d76 0x12942708425084e 0x24cc4d4872512ba 0x20d441e8399156a)) (q (w 0x2625a9c5cd0b1a 0xdc182875d8eba 0x20e41c68b531082 0x2114424883b106e) (w 0x13ac2f485c4860b 0x157c2c0854706c6 0x138421283fb0b4a 0x2574301851f094a))))) (q (q (q (q (w 0x24cc47d89a90e4a 0xe361cc8979156a 0x1f1c122818f1335 0xf3425f83110b56) (w 0xf8a4cdc5810c4e 0x1bf44d2896d1696 0x8bc5634b4b89c2 0xfec2d285ab0a6a)) (q (w 0x10da5a5c6271696 0x10041fe8b538e2e 0x129425484e1016a 0x151c39486ef12ba) (w 0xe3442247298abe 0x2d1427a88ea871b 0x25c212843d06c6 0x211c1c68841006e))) (q (q (w 0xa745a5438d908a 0x13dc1cc87290c4e 0x17142e4884109d6 0xd8c22a843d012e) (w 0x11a41c685cd1336 0x20d441e8b47060a 0x2114424883b106e 0xe361cc8a6e860b)) (q (w 0x11cc25283db09c1 0x24cc4c589a912ba 0x10b4394c979156a 0x29be41b883911d7) (w 0x239c1bbc01d06ed 0x14625a2c40507ca 0x18244a2851f0386 0x20c44f7883304da)))) (q (q (q (w 0x2d1e3f3833f0676 0xa9a5a5c0730d6d 0xa9e488860303da 0x25e447d84ed0b66) (w 0x1aec38e872d16a2 0xe641c6842b0ce2 0x121238ecab50e4a 0x2d1c304850f0606)) (q (w 0x169451d81850a3e 0xff438e88410aea 0x257427083fb0802 0x24cc535869b11f6) (w 0x20d441e862912f2 0x211c56a88431092 0x20cc13688308607 0xc0c5374b51867e))) (q (q (w 0xc0e41d8305106e 0xfc00e86390d8d 0x239c1f28b450866 0xc1620284a50952) (w 0xd8a537c0f90901 0x1f1c5a2c4bd097e 0x5c25abc17b16ab 0x129c1f3811d00ce)) (q (w 0x29bc242842506ca 0x2d665ab87e701f2 0x12743d3840509ca 0x257436b8ab51352) (w 0x12f43e34b5b9266 0x29bc3f38a9116bb 0xd8c420838d084a 0x189a5afc5810aea))))))))) (q (q (q (q (q (q (q (q (w 0xd441888abf0552 0x97c12e8ac7069e 0x101c2d58785048a 0x2d62154c4e507f6) (w 0x2d7c1548abf89be 0x1e9c41b8b5b1086 0x26a431486b3093a 0x24cc4ae86d7156a)) (q (w 0x12fe25f809896b3 0x20ea5aac12316a9 0x2d6642389cf16b2 0x1394537815b0fcd) (w 0x257421284a907ca 0x24cc1c689a90dae 0x13920adc399156a 0x26a436b895d157e))) (q (q (w 0x129255fcab51266 0x10945adc5550722 0x21225afc09709ea 0x121a181c30316b2) (w 0xcc43134b59884a 0x180c0c785cd0f8e 0x97c12e851f158e 0x101c3c285ab0b4a)) (q (w 0x257447d84e107f6 0x2124499897914d6 0x2d8e5af8a3a96c3 0x1e9a5b2c25d158d) (w 0xff438e4b678326 0xd3238ec4e10802 0x265c30d4b698326 0x21142e78aba96d7)))) (q (q (q (w 0x18125b6c55f006e 0x2dbe295859d03ce 0x16ec302852109dd 0x2dbc0d9828d0522) (w 0x15b42b586cb0e16 0x126424a861b0c3e 0xbb447d8997139a 0x25e455a8a8f15aa)) (q (w 0xad25b7c4050b9e 0x6cc05680b30596 0xdbc0f081c90eea 0x167438a85090ada) (w 0x1c2c29084f10b2e 0x19c4365883f0cf2 0x12541c98b5f094e 0x28cc4d489cd0932))) (q (q (w 0x2a3c56a8a710d36 0x10143148979156a 0x211404b842516da 0x20d4401884316de) (w 0x20c25b8c841107a 0x2dc44234aa5954a 0x2dce2b0861a96e3 0x2ad44cb85cf16de)) (q (w 0x12841ec830296eb 0x20d4401884716ea 0x5cc2724b75907a 0x24cc4ae8b7516ef) (w 0x3042294b75880a 0x1a5a5bcc48508fa 0x2df630f8b7b830a 0x2ad44cb83030b9e))))) (q (q (q (q (w 0x15d41544b7f908e 0x187c11385708553 0x21242e78b818c36 0xff435d872d0552) (w 0x20d441e8b7f09ca 0x18a4359884307b2 0x12644e78ab5132e 0xaa64208847092a)) (q (w 0x2b140b080191609 0x66c3e387e70246 0x13942038785033a 0x66e401883d02e6) (w 0x18e22b8c72d0ae1 0xd9409783e900e6 0x20d4537847d0fce 0xe6425486d71006))) (q (q (w 0x10cc21289330dde 0x56c1fe86c1071a 0x12743d3819b0552 0x20f44e78499092a) (w 0x199c5ba84a1106a 0x211c499895d0dde 0x21242ba8b608337 0x186c28f8a1e8553)) (q (w 0xaa42e7872d8c06 0x2ad44cb897911f6 0x24cc4ae84e107f6 0x7b42b481b28553) (w 0x180c30d861f0522 0x10ac2e78a690d96 0xaa4420838d0e3a 0x66c270840107fa)))) (q (q (q (w 0x2ad44ae88fb132e 0x20d441e893312f2 0x2dd442188471006 0x18141cd83508337) (w 0xc64419833713de 0xe6e07e81d68553 0x2ddc181471d805a 0x12841ec893312ba)) (q (w 0x2dc2181c843080a 0x12743d389cf02b6 0xc0c4218405108e 0x4ac36e84368607) (w 0x29bc254835f0fce 0x56c21289a907fa 0x20f41cc838d156a 0xdc420415b906a))) (q (q (w 0x125424e87a702b6 0x10de4228499091e 0x1b7627283fb16c5 0x10f41b1841d15fd) (w 0x1b74582c09716c6 0x2ad449989a912ba 0x1e9c0ad8841108a 0x12642478495093a)) (q (w 0x66c4e78303086e 0xddc1f1415b908e 0x56c56a430387ca 0x10de01b884486ef) (w 0xd8c30d85811091 0x2d4c2af845508b2 0x138405a840107fa 0x26a44cb895d0952)))))) (q (q (q (q (q (w 0xe641c68ab51266 0x20d441e84371082 0x26a4582443788d2 0x10dc4228ab514d6) (w 0x66c0ad83771086 0x2d4c22c8b428dbb 0x2d41fd840107fa 0x26a44ae84a909c2)) (q (w 0x25e455a893311f6 0x1b744208399071a 0x20d441e8469086e 0x210c0ad819b108e) (w 0x13d4584437786ee 0x11dc00c83e8886f 0x25c42246dd86da 0x702582c729084a))) (q (q (w 0x1141f4854d06d6 0x1c2c36e862b007e 0x10041fe86cb1332 0x1b5c4ae84a909c2) (w 0x24cc4c589a90e4a 0x21041cc8979156a 0x1ca42178427160a 0x20d441e83771072)) (q (w 0x56e0ad819b1006 0x14b20cdc4f50aa9 0x17121bbc609052a 0x180a394c5e9087a) (w 0x6431c437786ee 0x2c161f383e30086 0x11cc23b80b10871 0x10e458286de9687)))) (q (q (q (w 0x2d8623984770162 0xf6c01b85471081 0x1c2c36d81c11686 0x20f420086cb1332) (w 0x2d8e422855f106a 0xa9e4bc88fb054d 0x25a5b8c7171685 0x2dd64228473084a)) (q (w 0x2dfe1b18441012d 0x10d25c1c4250b89 0x2e162dd85b9016e 0x15525c3c445012d) (w 0xe925c4c577075a 0xe961f383e30086 0x2bf408180fb155d 0x2bf622389b8955f))) (q (q (w 0x2c6606c80f91631 0x1f1a5c5c53516c9 0x212425d8b8d831e 0x265c4ae8a37171f) (w 0x2ad44998a6b11f6 0x56c41d884712f2 0x18ec3904a379072 0x66c1d68b7e9723)) (q (w 0xd945ba4b93806e 0x21145c9883a96eb 0xa4431d4b95907e 0x180c0f687210ad2) (w 0x2444153861b0c3e 0x2ad44cb897911f6 0x147c16c8608854f 0x151c2b481b30b4a))))) (q (q (q (q (w 0x1b6c0e08b4307b6 0x2d8c36589990e16 0x210415385db0bb2 0x200c41a883d172a) (w 0x210c41c815b108e 0x23ec4c58a3715aa 0xfec55a872512f2 0x257427083fd0802)) (q (w 0xd1c30f42a79266 0x2d8e55a89971222 0xdac5b185d916e1 0x211c41a883d054e) (w 0x29ac51b883902b6 0xff420089791316 0xa9e499895d09c2 0x25060c2894113dd))) (q (q (w 0x20ec53582a7171d 0x250430342a782b6 0x2a4c287847c9283 0x13da51bc445170e) (w 0x11142e28a37012e 0x2d8c2e685cf108a 0x13841fd8a6b0c2e 0x29ac5c7893312ba)) (q (w 0xa9c4238ad51086 0x138a153c15b1076 0x27ea4acc61f12b2 0x1f1c419831f04da) (w 0x12c408e81430296 0x26e407e83b71062 0x1e9c35f8481159a 0x2e124fdc5cf093a)))) (q (q (q (w 0x1b6c2778b810e7e 0x1b2c4cc870b0e5e 0x1cbc1de83628e5f 0x20f42a089fb0876) (w 0x12542478499106a 0x14142e7858d1076 0x12d408f87c68e5f 0x297c03983630c56)) (q (w 0x1f9c08e83e90076 0x29bc58c83651372 0x1afc240847d159a 0x12743d38803106a) (w 0x1acc2e782a8823f 0x137c4bc88fb0c52 0x1b6c5c285430606 0x159c33889990d8a))) (q (q (w 0x1b5c30d861f0abe 0x2ad449982ed132e 0x1414397884112f2 0x123c24c8835107a) (w 0xaa642285cf092a 0x157c2aa84ad13f5 0x2e12181c5cf0c36 0x210427685670e2e)) (q (w 0xbb44cb861b0606 0x20fc27c8979156a 0x20f442285cf0552 0x123c24c883b106a) (w 0xf7408f42a9892a 0x120406c84e502c6 0x12743d38a6f0fce 0x186c2b38999030a))))))) (q (q (q (q (q (q (w 0x125424c8835107a 0x12743d38a6f0fce 0x2ad44cb86291262 0x47e499895d0dae) (w 0x17fc2e482631579 0x2e1c420811f0b9a 0x120406c80fd1062 0x20ec4e782a9088a)) (q (w 0xa9c24e87a702b6 0x2dc558411f908e 0x71c2dc85bb170a 0x141c286803b0bfa) (w 0x3f41b289b91062 0x1afc240847d159a 0x12542478803106a 0x20ea154c49d0f4e))) (q (q (w 0x21240ad83039422 0x212208fc11f0e2f 0x15045b7872f9422 0x20ec4018835107a) (w 0x47c421884702b6 0x173c5b949fb908a 0x5ec25d87c6946f 0x1c5a5b1c0f90fce)) (q (w 0x21144fd8841146e 0x47c4218ab5132e 0x50c5174717908e 0x5ec1c887c713f7) (w 0x2abc1b287e711ce 0x1114240847d14de 0x1b5c4ae84e50e2e 0x47c42184051266)))) (q (q (q (w 0x1e9c0ad883b139e 0x47e42382a7093a 0x1ada0adc0370335 0xf2404c42a780e2) (w 0x121238bc4f50336 0x25940af4b6f86fe 0x2dce354835096e3 0x2e0607d80f51371)) (q (w 0x251a5c2c0cf0191 0xbea5c7c24d05b2 0xc6447845458a8a 0x2e5e0758774972b) (w 0x187a5ccc36b08e5 0x4ac5cb4b9b8bfe 0x2e5e2538479094a 0xd2a5cec8fd107d))) (q (q (w 0x176459882d9049a 0x2e7e310861f0bb6 0xffc5d0c56b0b2d 0x2e8e06c8b3a87ff) (w 0x1cb64cb88fb0e59 0xbea5d2cba3094d 0x157c136855703fe 0xcfc32288331062)) (q (w 0x1a7c3f386970676 0x12d41b14ba7956a 0x13e45d34ba98972 0x63c5d487c69757) (w 0x15741e98b1a975b 0x17343074b1b8aaa 0xd3430f82c7175f 0x1c1c37f86b3132e))))) (q (q (q (q (w 0x259e4b383fb09ca 0x1a063368681040d 0x259a5d8c10316dd 0x245427249678a66) (w 0x18525dac4051767 0x1b244cc4bb783ea 0xc5c17e4bb9874a 0xcfc419883104da)) (q (w 0x63c2724bbb8676 0x2ca6594852e977b 0x75a5dfc0ff1071 0xcec5a84bc18062) (w 0x14645e0851696a3 0x2f0e1c7891e9783 0xfec2028adb1085 0x18a43598994978b))) (q (q (w 0x265c34b861f0b9a 0x47c5d68bc7956a 0x2b8c5e04bc99092 0x24cc4ae8bbc9797) (w 0x173448c4bbd880a 0x20ec5088bc8979b 0x2bcc2318a3e9793 0xafc5e04bcf8a66)) (q (w 0xafe28c8ae30c2a 0x16940fa8b650841 0x10742d24bd18b4e 0x39423c4bd38aee) (w 0x7641624bd58862 0x114429c829f0012 0x184430a84630bee 0x3b43d3883105c6)))) (q (q (q (w 0x11cc23c849101b2 0x109441f883906d6 0x11462bb855483b3 0x10a420083fd054d) (w 0x2f5423983e307d2 0x84a153c36b0dba 0x11ac2dc46dd80a6 0x2f6624484e097af)) (q (w 0xfa424480711695 0x10041b58bd5054e 0x119451f42a787fa 0x2f6e2998af31697) (w 0xc2c36e4bdd823e 0x15542ae84b10af2 0x20e40ec82a70722 0x21144018835107a))) (q (q (w 0x153a0ecc4f9107e 0x2e241ec81d91456 0x25e44c5811f09f2 0x7665ee8a8f12c6) (w 0x76436ec18509c9 0x187a0ecc93312ba 0x20cc515c319179a 0x257436e4bcd866e)) (q (w 0x210c2028bdd9266 0x20ec5e481d917bf 0x2c9e593860c83b3 0x7625f0c57b06c5) (w 0x11f20ecc83b1422 0xc641a64afd95fa 0x2ca60f58b2897c7 0x2f962cb859b071e)))))) (q (q (q (q (q (w 0x18aa5f3c319069d 0x272c56280b300e2 0x175c13485ba97d3 0x20f4342863b040a) (w 0x175430d46859006 0x86429286850d82 0x148c2a485970b36 0x10142b0839d072a)) (q (w 0x20d441e884314ae 0x24343b0873509da 0x2ad4392897905da 0xa9c1f146859082) (w 0xa9e1b582d50dae 0x183e2f882dd0c1d 0x7c0e486370cf5 0xbac23b839d03ca))) (q (q (w 0xa9c283850d17aa 0x200c41a883d06d6 0x2f720e4c2d509da 0x1b925f5c11f178a) (w 0x123424486cb0e3e 0xdac15381c9072a 0x13b44018835107a 0x121406c8be88393)) (q (w 0x141c4cc836506de 0x175428f83bd0802 0x16fc51f836309ca 0x1094230817b0b72) (w 0x20e45d4854f0f8e 0x1bf451982ed0392 0x243449989790b1a 0x2fac41f84ed0d0a)))) (q (q (q (w 0xf644018835107a 0x2104422811f0bf6 0x20ec0ec8a111092 0xeb436841c99792) (w 0xa9e2c9862083b3 0xe56319867f0409 0x19fe4bc82ed0b71 0x14142778b510b7d)) (q (w 0x1b2c3858bab0a82 0x25e453882ed0726 0x12342168835107a 0x21140e488eb0912) (w 0x4ac3ba46858fce 0x1bbc5cb84a706da 0x24cc538868505aa 0x12342168803107a))) (q (q (w 0x72442488eb0912 0x10945374685908a 0x64c2df87a70dcb 0x2e9c5a88bc709d6) (w 0x1c7e4bc82ed0fce 0x20e4424811f108a 0x2c345e84b978d0a 0x18542e685f306c2)) (q (w 0x21242998af3147e 0x1d845cb83d917be 0x1dd2586c11f121a 0x26e418380150802) (w 0xd8c2ea843f030a 0x157c2bb82110c36 0x4ac2aa855d1066 0x29c425383910262))))) (q (q (q (q (w 0x200c41e854f084a 0x24343b0884907b2 0x21140e489330dde 0x101436e45d589f2) (w 0x1bf458685d51086 0x1a1441c8b97121a 0x1a165d2815e8bab 0xdb42028b0508f1)) (q (w 0x2cc57987751086 0x13bc2dc85bf0b9a 0x1b0421688030a0a 0x20f41c986cb0e16) (w 0xb74308436d906a 0x2c365718ac68dbb 0x2a5c387c2290e1d 0x17c40fa84eb158e))) (q (q (w 0x169c30a82bf0b9a 0x10b42ba853315e6 0x1234244836c952f 0xbb447584a7094a) (w 0x25e436b82d50dde 0x72408f842d1266 0x2f421b6c541108a 0x169430a85f1079a)) (q (w 0xf642ba853315e6 0x2afc3d348eb823e 0x13940b98ad50326 0xdb441c890d0dfa) (w 0x23ac42184050392 0x2edc2d3436d8baa 0x462475c5750a72 0x1d7255fc2e7006a)))) (q (q (q (w 0xb9c5b3475d8aea 0x183430a85f1158e 0x157c2be85970a3e 0x2ef425f87c6972f) (w 0x101437e84e5172e 0x128427c875d1086 0x724486873507b2 0xdb608f85d506da)) (q (w 0x17da25fc4f90aa9 0x1756524853b037a 0x10142b085b30c59 0xe341cc884314ae) (w 0x16ce42088450392 0xd9c02285670d6d 0x141c2a6854706de 0x16cc299883f09da))) (q (q (w 0x1bbc51987250ede 0x25e455a842b0866 0x20d441e838d1266 0xe64422811f1006) (w 0x16ce28f81c91082 0x157c2b08bd11085 0xd842e685f30c36 0x1d8451f860d0c2a)) (q (w 0x210408f83d9121a 0x16ce1b688490b66 0x2b1a316c3fb0c81 0xc12198c3310666) (w 0xe3456a842d070e 0x1414299884311ce 0xe6408f8803106a 0x210449986ef0dae)))))))) (q (q (q (q (q (q (q (w 0xc1642281c906da 0xdac41c8b490719 0x20fc276850706ca 0x21144bc8a33060a) (w 0x147c0e4836d1082 0x19065aa87e6860b 0x2c325a4cb570fcd 0xe245944b0d8b06)) (q (w 0x1014473859b0b2e 0x20f42af8b0d1086 0x2c3628285fb106a 0x169428b83fb160d) (w 0xef45868b4d1086 0x10b4215883906c6 0xe3439a86d70dde 0x13ec422890d1266))) (q (q (w 0x7241b688410732 0xc1430685f10bde 0x4da583c5b3023e 0xc3c32d832f0d22) (w 0xbdc41982050d06 0x18342e685bb04c6 0x4740ff821f008a 0x10cc25485470a9a)) (q (w 0xe3437782ed0e4a 0x13b44998979156a 0x16cc1828b07107e 0x21041cc8845023e) (w 0x2c0a0e4c1c906da 0xfec2d642058856 0x1de42168b98860b 0xcbe1768978861f)))) (q (q (q (w 0x138a1b6c3fb0b55 0x179c36e45b3830a 0x16ac12e87848dbb 0x187a3bcc3fb080e) (w 0x112c2e549d993b2 0xafe27a82be9607 0x2b1a4b3c31912cd 0x157c3134b078b0a)) (q (w 0xcc61988b8c961b 0xd762ee835d0a5d 0x30c15d83090509 0x3740af42bb8536) (w 0x2ca60c984e68613 0x210c2e285611681 0x153c5e285330a1e 0x212442083d90a3e))) (q (q (w 0xf341b14b4188fa 0x2ca25abcadb169b 0x2ca617187a70922 0x287a5c6c4051665) (w 0x1d84270861b07f6 0x17344868a1f8dfa 0x2b54421853315e6 0x157c5af4b99823e)) (q (w 0x10145c685971082 0x24cc42187350dde 0x47c28f8533121a 0xe1c1f14ba58392) (w 0x115c05a8b530802 0xe641c685670ede 0x186c2af8b5f1082 0x1b5c377860d0b9a))))) (q (q (q (q (w 0x20f448689330ec2 0x47c0e485b1106a 0xe325cccba51732 0x2e0e42084f71706) (w 0xaf615e8abd1061 0x2d9e56382e516cd 0x29744248b990a75 0xf342d5453b823e)) (q (w 0xf6c2728b670452 0x15542ad84eb0a0e 0x10f425283630722 0x2e0c04b8037084a) (w 0x7243088a5d0a76 0x243437e8839023e 0x25e451989330dde 0x147c4248b99107e))) (q (q (w 0x10942e08b5a87b7 0x153a5adc0970a77 0x2d6c420838d084a 0xf6c2e6861b0abe) (w 0x1d8441c81c907b2 0x2e6449986ef121a 0x1bbc29d43db9092 0x1584420855f1266)) (q (w 0x24343b085cd0c36 0x158442080970392 0xf6c30685cd0c36 0x24343b0811f0392) (w 0x2d6c0e4453b9092 0x115c1c38b529733 0x2d925d5c4e107c6 0x101c2d7878503ea)))) (q (q (q (w 0x2d45d585af87f6 0xe641c685670ede 0x14ec4218b991082 0x17342f3861b0abe) (w 0x1bbc1ed860d0c2a 0x24cc37e87610dae 0x16c441a883d121a 0xf6e424811f0392)) (q (w 0x123424483930d95 0x1c2c2128473094a 0x16c42a084f10b8a 0x6c35b453b89d6) (w 0x10bc20083fd007e 0x18943b783e9084e 0x1bbc36b8399071a 0x2d6a5b2c36b1266))) (q (q (w 0x14ec2e6861b0abe 0x141c2858b651082 0xb543778a3306d6 0x24cc4bc883f0ec2) (w 0x20f428f8ba5121a 0x14ee0e48803106a 0x2e625adc60d023d 0x2d6c2e6861b0abe)) (q (w 0x1bbc48687610a76 0x11ac05c4b659266 0x186c2af8a1f0b4a 0xe342b088430ec2) (w 0x186c5b288410732 0x1d8436b8b5b0b9a 0xf6c29d890d1266 0x2e1c5a040b99092)))))) (q (q (q (q (q (w 0x2e1c41d43db888a 0x287e0e480b90a77 0x13dc2e582630579 0x21042b0884316ae) (w 0x1794163861b143e 0xf6c30686150b9a 0x47c222848101b2 0x72405c883b1092)) (q (w 0x2e2215ec90d0ec2 0x20fc5bf836b1516 0x20fa1edc51f0a66 0x1b341d2836b1726) (w 0xffc5ec848d0d76 0xf6c421840515aa 0x47c41a883d0a82 0x72405c883b1092))) (q (q (w 0x1b5c48687350dfa 0x20e44bc8a331266 0xd321edc51f057a 0x18ec582832309be) (w 0xb8c41881c501ce 0xef410b86c10f4e 0x2b1c24684890922 0xa6c239847906c6)) (q (w 0x171c16384250882 0x20d441e86110b8a 0x20ec424811f1006 0xffe1b581c90172) (w 0x157c2a1877907c5 0x17342f3861b158e 0xdac283850b07fe 0x14cc29c883f09ee)))) (q (q (q (w 0xf6c4208b8d1086 0x21240e4811f0a3e 0x24343b087350d52 0x28cc49982d50dae) (w 0xf6e15e883912f2 0xffe1b2836b1739 0x173430d856b1771 0x2b545ec848d0c1a)) (q (w 0x47c41a883d080a 0x1d8437e80b91092 0x150449986d7121a 0xaf441c83db07fe) (w 0x1c3c5b340b98392 0xfec0fa84e507c6 0x186c2af85a50b4e 0x210c30686150b9a))) (q (q (w 0x212408f83ff0172 0x24343b086fd0392 0xaf441c89330dae 0x158452240b987b6) (w 0x24343b08849023e 0x2e605c884107b6 0x16bc4248b7b09c9 0x179c30d861f0abe)) (q (w 0x210c30686150b9a 0x1bf43b083db0172 0x212408f81c9121a 0xaf60c28ab68173) (w 0x2c321edc2c70c29 0x1cd427285970662 0x101448683ff8dfa 0x178c306851f14ba))))) (q (q (q (q (w 0x16be08f80b90392 0xcc4387c5830c4d 0x14cc5c14a1f96ce 0x178c30685af1086) (w 0x291608f80b90392 0x15d431387791669 0x2844522883a8ef3 0x287c48a84e50ef2)) (q (w 0x184452e85af1086 0x47c0e480b90bc6 0x47e40f85c48173 0x12940e4c3910ec9) (w 0x16be4c7896d08e6 0xfc4299850f1635 0x288a3b2c3b10dce 0x1094258811d02da))) (q (q (w 0x1bf4498898f08e6 0x5b603384e30e0e 0x7223bcc3790a2d 0x138423984a507f6) (w 0x24cc37e82d50dde 0x72605c8837121a 0x207e03380871445 0xdd2511c42d0391)) (q (w 0x18e40fc86c706b6 0x129c0108047015a 0x25b423a8473094a 0x291627086fd131e) (w 0x1f9c04380ff138d 0xfd403383631276 0x4c42128756938f 0xe441da876f094a)))) (q (q (q (w 0x1bf4498896d138e 0x2e441b84e30e0e 0x271e11682128eaf 0x2cea545c66907e9) (w 0xe441da8a71155e 0x13b42834ab79516 0x25dc586c365107e 0x2c3423e4b3587e2)) (q (w 0x29c4586c4250daa 0x21045a0cb350722 0x1ddc4bc8a33156e 0x2d5e42280b9106e) (w 0x1e9c108875b1371 0x13e41b185e10aba 0xfd4569897700ce 0x71c19289e68423))) (q (q (w 0xadc1a68267038a 0x2e043d38a5111e6 0x1b54240883f01b2 0xe441da84a5084a) (w 0x1a14097812b0422 0xcdc19d88310fce 0x1acc498869b12da 0x1d5c38386fd1066)) (q (w 0x200c41a883d09c6 0x178642280b9106e 0x210a3abc51f16ad 0x15542af8577153e) (w 0x84441f84f9077a 0x200c41a883d12ee 0x29442db8abc8423 0xd9406c8b810a0e))))))) (q (q (q (q (w 0x1b5423e8481107e 0xe441da8a71084a 0x20cc19b88310422 0x1394342838b0262) (w 0x2d044208ab7178e 0x1d5c28f80b9106e 0x1bbc333890d0dfa 0x21144bc8a331266)) (q (w 0x1d5e0f0891e8423 0x1a1a479c5f30c21 0x1212128c2510cd6 0x2122343c37b1256) (w 0x16dc28342118422 0x20c42c78a71157a 0x2adc16083070722 0x15844208ba70aaa))) (q (q (w 0x185416385a51086 0x20dc36a84f9107e 0x36423e83650172 0x28cc51f84630902) (w 0x1d8430d855f12f2 0x18342e68845121a 0x2922108c8490422 0x16de1b183078bde)) (q (w 0x13e42aa857b0aea 0x12f41b1492b92ee 0x12a434887c714a3 0x1a4649583910752) (w 0x2cd41c88b0d0949 0x29ac1108bc29257 0x99c0c2834d06a2 0x2d4416087e71062)))) (q (q (w 0x109421583bd0902 0x16e42dd836303ca 0x2de427683650a1a 0x17342f782c7107e) (w 0x147c30686150ef2 0x1a4442084fb1256 0x20dc4018835107a 0x1aa410884a10172)) (w 0x28cc49986ef121a 0x796422897905da 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(27,133606569500846),(28,101714490368134),(42,114363102093451),(66,13208990287230585815110),(67,113810124980367),(69,16645005501),(72,6420237140058287759494),(75,133606435078318),(76,8707921672962785788108),(92,11677712463),(121,11437373169657520209951),(123,13355960682153647882282),(137,100616991907901),(143,9003105606939157643476),(173,1094503917571096750),(182,4442347883569136461903706632798240),(205,1094504467595583690),(213,91819019944070),(214,94018043199622),(215,98416089710726),(216,124804368777350),(217,14905419600110310195234),(218,92918531571846),(219,95117554827398),(220,99515601338502),(224,194621209362531),(228,6419890326049582145618),(229,1324114368224616454),(235,819750800968704134),(236,1139539913509396685),(237,1035927981128999046),(238,4169450606599028277328),(242,75264561463530622320099419),(247,132505111175335),(252,262466865186225991416331452422),(258,2332724719933924086383570313297926),(259,1342130966025822218),(262,1062978718233223343),(265,837765199746654346),(266,1053944578930204810),(281,129206173802669),(296,277328793864097631546246447120),(313,11289668611578937106450),(314,282280554095039643588122443794),(315,11289920815357093109778),(322,837769598330101906),(323,1089973376486105234),(329,16617053857906804222971012032785301525),(339,14020088508100523819057),(340,503677390357038353105453648501876542095449),(349,12416606363),(350,12550783009),(351,9187573052624995147950),(362,3514711),(372,833265998635532440),(373,396364600662482975),(374,3449203),(385,16979968090),(386,132506721845329),(387,1139547611030405333),(388,86441664338047417159204889),(390,51683154083866),(391,34760417766588171598618703),(407,3039326),(408,1139514621251878945),(430,7545947725658798511526516850327592),(431,14794739153262386675778),(436,423371354281492506),(438,132506990280785),(441,12027664488512367419398),(442,12027736546106405347334),(443,931043344219167655751412547668),(454,481936843282726991),(458,247605539200120032794440384522),(461,64986183027920525952475270),(464,12175256455500821782538),(465,12175328513094859710474),(466,6775141880085588885621298107613254),(493,16712007737),(511,8356979228115261837182263853039696),(538,12470404365078758055954),(539,76171477315286115515269330),(540,12470512453668838203410),(552,1085496717980836042),(575,968389381894381715),(607,1090000867968205002),(610,16913219740),(611,3023201),(628,1585333594656866329),(631,194620672491619),(632,194621209395299),(633,10551929453568162258970),(635,15705358563),(636,16242229475),(637,16242262243),(657,1657386792527913033),(662,13724936101522781667380),(663,13282196222757367775272),(664,13282196226605859799080),(669,1094503916497125466),(670,623996742093045890855978270924),(674,94904698711896048877920306),(679,126458267320526),(696,14610325769466728251436),(697,13429788193594314162220),(703,8670987641972487217325),(719,932340790109265950),(727,1022601344229719502698173882450),(729,193520355442719),(731,1139547611030405324),(746,76171514204273412220436692),(750,13724918087124272185396),(751,13724936103172250435636),(752,329432381613077724039401858954739835404320),(768,124523824041331083014701088),(775,1139547610493149365),(786,826976288808761382545797021775),(788,3539038),(789,14351864145614343323654),(790,235859270680608),(791,14499438098204019736582),(792,14647012050793696149510),(793,14315123789751604543522),(794,2312442300355490579888528234397714),(795,14942159955973048975366),(796,15089733908562725388294),(797,15089887040847405711394),(798,207266331394108),(799,4169432579003828797472),(800,1139506373840298011),(801,3547451),(802,783695061887729694),(806,3350799),(807,3481873),(809,3514649),(810,3547417),(813,3318043),(814,3416349),(815,3514653),(816,3383583),(818,2547999),(819,3514655),(820,113811131588641),(821,14499591230488700059682),(822,14647165183078376472610),(823,14794739135668052885538),(824,14499591248083033849922),(825,3187043),(826,139104933011640),(827,3186983),(830,68726725263420),(831,522480785271013458),(832,262473513392650549699564290058),(834,856740953314108936306192277530),(835,118211460325511),(836,3186995),(838,11326598117525976858630),(839,3350835),(842,3449143),(843,95665900724254),(845,3547447),(846,3383611),(847,3416379),(849,12322934004626561294410),(851,711649014735487006),(854,3088705),(857,3547457),(858,3187015),(859,2028448957264014187361744988487686),(860,3219787),(861,14647165200672710262850),(862,3285329),(863,7933045803284232609881),(864,15052993570294320398402),(865,3318091),(868,3187019),(869,14942313105852063088706),(871,1035908187906162790),(872,1139539913509281994),(873,1736907),(874,127008023134415),(875,3514703),(876,1089951383434608754),(877,3187027),(878,136905506611381),(880,1121529913986040021),(882,118208171548755),(883,1035945575999725770),(887,3514715),(888,1121528814205984976),(891,72544035462844520277459032),(893,1080944184179867760),(897,86441664446133808216096785),(898,702641815480746012),(900,1116972981198831736),(903,1139544862318100653),(905,11677417502),(906,72544035462844519069499462),(907,8966180598543021719758),(910,7932883670400454828183),(911,616565171888905383121242538014),(913,4612172466017593278524),(914,3416427),(915,3481963),(916,1139544311555875029),(918,1042471552487252477534620516440),(919,14698266748),(921,1053922586415644778),(923,8486466158039661658246),(924,8966176068551625236614),(925,3357640720225304567830),(926,28412708595820633774088209),(927,3121523),(928,3416435),(929,8634058125027579117706),(936,9150548933140145455136),(939,16617053857906804222948496783695994914),(940,837771247731761298),(941,118211795427475),(942,9335137998015014060238),(943,62871780481830026556358790),(945,10551947470165694996502),(946,623997044103121842982836895951),(947,113812742193233),(951,190221619118106),(952,1288079525166702606),(953,3247018814125625311254),(954,2028466290842674116885172300431366),(955,6107627552),(956,1044962122311327951),(957,232760233658150531925342208031),(961,1728715),(978,684627416971264024),(994,837771247530205330),(1010,810746350761476242),(1026,2028466291749516060052333485178886),(1028,819735405792378934),(1030,837749804301860922),(1032,927821796849270862),(1035,981864992377716826),(1037,1441184320109936669),(1039,708164270802527116120000036890),(1041,132505111470256),(1043,9335169526511208890573),(1045,20106703344301110340738612848971055138),(1047,1135006073687965820),(1108,1117010367546572857),(1137,133605361377478),(1138,1504246261309063238),(1139,1504264403250921542),(1140,196819561537571),(1141,1139547611097555113),(1142,3383655),(1143,2629919),(1144,51681073430560),(1145,136903493353653),(1146,86447346669393529881427990),(1147,932357836364718222),(1148,932357836364963985),(1149,3449209),(1150,1094503917638443206),(1151,188572553117728),(1152,3088737),(1153,299615645461918801333137440793),(1154,309521584070648513799190675530),(1155,8486484160886587252763),(1156,2892063),(1157,13023824671998182866958),(1158,3383390),(1159,193528073011232),(1160,544999332895195192),(1161,623993417178057513059625566343),(1162,2891870),(1163,51682952740896),(1164,1441288786331271200),(1165,1080950781651853342),(1166,7933050325029493072014),(1167,2028448957264014187371642338213922),(1168,3481959),(1169,1914086473058533414),(1170,544992735825428536),(1171,4464634545523806421080),(1172,1117024664487215302),(1173,487341842902834687700838536808164980670555),(1174,132505379938511),(1175,116562259992721),(1176,3547423),(1177,3506270),(1178,113813010628679),(1179,1080949679992578107),(1180,1058439931279917086),(1181,86441664500191847218667534),(1182,51681073496096),(1183,14631026783),(1184,13872735236292984111137),(1185,1094477525801844870),(1186,1396182408629731366),(1187,1441220604195176496),(1188,8892366588004559020166),(1189,11678244918),(1190,11584825526706189361181),(1191,139104596893867),(1192,2629947),(1193,4611951761595084128287),(1194,1139543212648366288),(1195,1139543212648317130),(1196,4612208487667115458592),(1197,37783212025550099502784541),(1198,3514721),(1199,2892097),(1200,176477925146656),(1201,3481935),(1202,157786227474464),(1203,75264524642054433837375520),(1204,119861130018911),(1205,1414162721943052317),(1206,3383643),(1207,190771576307744),(1208,2842939),(1209,2580767),(1210,1134987379708313724),(1211,1040449725382910154),(1212,3440734),(1213,14362468447),(1214,117661569892447),(1215,8671005660219488985293),(1216,3383607),(1217,4464634531777025081376),(1218,2629943),(1219,1414228693312036890),(1220,1292563883072208918),(1221,3449175),(1222,2810143),(1223,3383639),(1224,16980336852),(1225,1117010367546597430),(1226,96723253146693016312086558),(1227,3416445),(1228,14315123807345938333762),(1229,76473561187213487377203288),(1230,8486488679886492393677),(1231,1139547611231699122),(1232,1094504467595583658),(1233,208923651973180),(1234,3383631),(1235,2892111),(1236,3416411),(1237,139104933011688),(1238,1139543210836205744),(1239,16309305557),(1240,113261375897695),(1241,138548934582331),(1242,1089973374874959933),(1243,13208413754460270542886),(1244,95667310641286),(1245,14362591327),(1246,126454441230431),(1247,8633787858466026315806),(1248,8929278060856559296542),(1249,8929278060856559296607),(1250,711649014735487071),(1251,1067455377946534026),(1252,133605831123122),(1253,423355959239426062),(1254,3481969),(1255,136353804566617),(1256,1135039063399211180),(1257,131955691233424),(1258,423370804324204573),(1259,3039601),(1260,563013729122713632),(1261,86871016267871),(1262,120410953375948),(1263,3039543),(1264,1445688469694595098),(1265,34758794281953104350126106),(1266,16616688732438838669006218255830958086),(1267,2028404384168011861222355525255174),(1268,9298275992726473170974),(1269,1117021357562339383),(1270,136349642858551),(1271,100067236061241),(1272,118211594076231),(1273,208923115102268),(1274,1711436585662636061),(1275,3121467),(1276,1715904447336824858),(1277,8966104026352293486731),(1278,1058466322848465038),(1279,8892393606303452627088),(1280,129207784038539),(1281,1441218404903419936),(1282,1139543212648317098),(1283,13825720415),(1284,129206240657503),(1285,86871619919896),(1286,100066162106422),(1287,13651108582383788974135),(1288,2072795),(1289,11678236767),(1290,932331993881993311),(1291,128653464518751),(1292,11585073225236054728730),(1293,14631157855),(1294,1950091627960090666),(1295,626472924513770006962043682849),(1296,132506722107441),(1297,6419984903291225702487),(1298,9298086821201158496334),(1299,1058466323049865370),(1300,1711436585461702716),(1301,14020966784797604536352),(1302,14430077078),(1303,1094495120404332698),(1304,13577366650333239574576),(1305,3449191),(1306,1040449725315760270),(1307,14020088512500852465771),(1308,118211594117267),(1309,1117025214578606288),(1310,968389382498336903),(1311,1135044011537268948),(1312,14430118038),(1313,968389382633021643),(1314,144296673138196000615835450481984007585826),(1315,16711614569),(1316,136905574187238),(1317,986383986577334406),(1318,3468397758508832350239),(1319,9298244509318241714380),(1320,16980213917),(1321,13825851487),(1322,133605361377430),(1323,72544183036799307769167946),(1324,133605831172309),(1325,1058466322915647686),(1326,16712106153),(1327,120410617782426),(1328,10551929440923711389721),(1329,133056142303399),(1330,2842911),(1331,309513421755047010233657466894),(1332,4612231017210527285304),(1333,6308954144),(1334,67962582286409492337299852447543574538),(1335,118211594150041),(1336,6107578442),(1337,123617277192007761833295906),(1338,1099011915513651410),(1339,232749654376493142173167042574),(1340,1441220603993653277),(1341,138554371817644),(1342,37782916783065481228140604),(1343,1121529914053157077),(1344,13356005721448725102666),(1345,1121528813870252208),(1346,1094501717474189519),(1347,134156726853715),(1348,51680804995104),(1349,936862535503953953),(1350,12765570287404728147999),(1351,3473502),(1352,104576031423285595509874717),(1353,1135039612953886928),(1354,2842718),(1355,42041886283447405597153564729530867799),(1356,86441664356061815668711446),(1357,1040449725517127830),(1358,1139539913509298381),(1360,1094492921112412250),(1361,1292563883072307222),(1362,783676368445112374),(1363,423370803921633306),(1364,1657386792527921231),(1365,72846488431799447536992288),(1366,12986931214640310984736),(1367,968369587530842145),(1368,12507189738243388162054),(1369,3468397745861227175958),(1370,3407966),(1372,3121246),(1373,68727262249054),(1374,423369154989801494),(1375,9187239745015581425809),(1376,1855551773738893372),(1377,1121530463809020113),(1378,423355959239458838),(1379,98967724851368),(1380,968389382498762887),(1381,134156727500883),(1382,14430126215),(1383,8855491093359290466364),(1384,11678236705),(1386,62128715923535),(1387,14026522712),(1388,95668115087377),(1389,9298280541963685781712),(1390,423386749323591750),(1391,13208413754460270772294),(1392,136905573720243),(1393,136904701657257),(1394,1099011914909294775),(1395,1121523315976364201),(1396,1121529913046130869),(1397,119861130453138),(1398,8560329705974331457735),(1399,1044962122311319758),(1400,1040455772629418119),(1401,136905574195431),(1402,849296388080537470112052740178),(1403,1080959576470036587),(1404,62870046267194771252543623),(1405,136905305669749),(1406,8080642287067997487238),(1407,11678122017),(1408,7343049349592778218679346689310795),(1409,1094498968963268755),(1410,67963555842068352477073370509482319890),(1411,8892398109351713554600),(1412,9298276039463033012434),(1413,68727262134332),(1415,15680155844453767626766),(1416,8486466158589753516171),(1417,70730646931632093585334476),(1418,14020088509200169664563),(1419,8744319704671007342672),(1420,708166688654197874973787553818),(1421,1135039063265132746),(1422,76171182140359338062610634),(1423,5111766455643455185869535104852172),(1424,14430027799),(1425,103366625961301253300871193),(1426,1666466560019808338),(1427,13651712138410866925650),(1428,871585050115298285863272374352),(1429,2271899778577775247328590166507581),(1430,2271889873848535090615370251567138),(1431,914326391666892934),(1432,20771479616325677961960456857401491490),(1433,13577366650333239771216),(1434,7261635015195971207121345381752936),(1435,2068998919981883390543564107759622),(1436,9187564043226314358990),(1437,14429634643),(1438,16711614581),(1439,16711065657),(1441,6937420966373282454330931436748870),(1442,2072733),(1443,7626953603621189809933618831360030),(1444,139099899150369),(1445,1135044011738677480),(1446,1736913),(1447,124829523484120598442532938),(1448,95668182868019),(1449,2312442308819152052944432278290450),(1450,1139506369343512603),(1452,118210788769875),(1454,139102516527132),(1455,856727958136946414661168513115),(1456,31243321877580584061201579937868077580969868541986),(1457,76472638732899167748939809),(1459,9187311810307475963937),(1460,175925887434777),(1461,229256563949676),(1462,8744815132516660748382),(1463,127008022642823),(1464,3468348191421851975702),(1465,226503153811488),(1466,846822018605690297845050703959),(1467,193524851785808),(1468,1089990971021230278),(1469,95665900724257),(1470,1711463524301963297),(1471,1094503916765806766),(1472,968369587665166474),(1474,63475173277808086433841299),(1475,1094503916765896878),(1476,1085496717980950733),(1477,72846377854950238275879057),(1478,13577366650333239771215),(1479,11806479223655571611689),(1480,13318999609771288756258),(1482,563001634427633696),(1483,7464553207068070204574869410676769),(1485,14020088512499107201081),(1487,63144820480378256494269469948987801634),(1488,13577366650333038248013),(1489,14429085719),(1492,1794205),(1494,14698266657),(1495,136904768422005),(1496,127008022716551),(1497,6308888608),(1498,62128715849760),(1500,3724368744495445259213762556098501381221564482),(1501,11585338992043653046298),(1503,783713756471517270),(1504,8560329705972183711912),(1509,9187523510829667762350),(1510,114859759901093869917282336),(1511,9298280542513911357651),(1513,1085496718383489169),(1514,103367400751573946060759059),(1515,111829918476946138467065927),(1516,1585318751720087632),(1517,1135044011537342695),(1518,6308888607),(1520,139104127639764),(1521,1441220604195176480),(1522,500915584819737903048603529145222177587266),(1523,1441220604195110944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e041c8807b07f1 0x2de424289d314e2 0x1b541bc8533084a 0x61438f42118942) (w 0x211448686fd09ca 0xb0642481e507f6 0x115435a86eb093d 0xd941c38b7906e6)) (q (w 0x1a4628485070046 0x147c108883f09da 0x12842fd8845106e 0x2df2108c7a708d2) (w 0x2102375c60d0b9a 0x25e451982c10422 0x64c42486eb09c2 0x7941fd86fd09ca))) (q (q (w 0x84605c890d0ec2 0x1b541bc846116f1 0xd8c1f586d08583 0x297450f46d196f2) (w 0x1b442f783070c22 0x1472368c2c109f2 0x1de429b84850e3a 0x11a4348471d86f2)) (q (w 0x6145a887e68d23 0x147c30685cd0b76 0x1c7441f84ed0d22 0x2114368884109f6) (w 0x20dc0c987a70bf6 0xbb427084e50422 0x24344bc86fd1466 0x2e425081e507f6)))) (q (q (q (w 0x1fc03d89b883cb 0x9c04380908423 0x12941c883f90ab2 0x11f42428425087e) (w 0x2441f585548123 0x139437e896d0123 0x1a461fd80b9106e 0x1a4437f855f16d5)) (q (w 0xe8a348c3fb09ca 0x1e12368c9990d92 0x34c0ab819500c2 0x184452e87c716ce) (w 0xd8c2e6831102a2 0x474424861b0c42 0x147c593415182e6 0x1c7e5cb85970aaa))) (q (q (w 0x210c54b8575097d 0xefc27281510e3e 0x150436883bd0782 0x21142168835107a) (w 0x252a0a8c0470722 0x2b43f3862b01de 0xd94033847914da 0x20d41f883f51516)) (q (w 0x12fe05c88371006 0x147c2998b331085 0x18545948bca8e3f 0xdc4283471f8e3e) (w 0x2cc306862b0a3e 0x13b42dc85bf0b9a 0x16fc14785de86e3 0x17bc1b1428f8b72))))) (q (q (q (q (w 0x105c4e9caf31297 0xa3c2a18be51086 0xdc441f871f1092 0xd7c3a584bf07f6) (w 0x13ec1cb89990d82 0x20d441e81511082 0x17ec05c88371006 0x1cd437e8489091a)) (q (w 0xb54333890d0ec2 0x1e9c4bc82ed1466 0x11c1c88a230922 0x24cc37784a5094e) (w 0x1c4a0a8c845085a 0xa3e418826d030a 0x16fc2e686111652 0x15f431343718b72))) (q (q (w 0x20e21cbcb670662 0x13920a8c1e502a2 0x1e143f381831216 0xfec033821102de) (w 0x20dc1d883f107f2 0x2cd20f2c0d90172 0x28cc0c983a7121e 0x1e9c1b1851f0dfa)) (q (w 0x1c743bc890d12f2 0x12140f2884109f6 0x1b541bc84470876 0x2e441b88451072) (w 0x1c4e5a5860c897f 0x1f9a38eca110eca 0x4743e384f31776 0x1d961d884b11752)))) (q (q (q (w 0x268a3e3c4911645 0x1c1c35989950d2e 0x24d2485c6ff132e 0x3b40b1847900ce) (w 0x20c43b284251216 0x2e441b83b1179a 0x1c1c32189310d66 0x1bfc4cb86fd131e)) (q (w 0x211425f8849175a 0x13923b2c1511076 0xfec5088765175a 0x11a405c88370e3a) (w 0x1c760a8883b097e 0x1d9630a82e31795 0x175c485c24d0c75 0x166430d86c10442))) (q (q (w 0x210c56785610816 0x1e9c3b2851f0a66 0x20f424684890922 0x1c7c3b08803106a) (w 0x210448686fd0e6a 0x15841a485988e3f 0x147c2998843159e 0x29ac0c987a70eca)) (q (w 0x210448687350e3e 0x1c7427d8a111092 0x54441d8845097e 0x111c18584b0897f) (w 0xfd402789b90426 0x11941b1430b8d0e 0xf3c4e88ac30e3b 0x8b4185871f9422)))))) (q (q (q (q (q (w 0x1d961d885550aba 0xd8430d8a4f15ed 0x21043068a3f0b9a 0xd9457e490f9092) (w 0x13b459a85070766 0x284448749358d0e 0x211442089350a3e 0xec137863893a3)) (q (w 0x2abc36385bf1062 0x12141b9842501fa 0xd941c3802308fa 0x200c41a85070a12) (w 0x2d8c59d46c79072 0x1bac2e688490b72 0x1e9c363851f0c1a 0x20e427284e10326))) (q (q (w 0x29b65578a6a8dd7 0xbb437583fb13a1 0x25e437e87611466 0x1d9442084ed121a) (w 0x20ec05c88371072 0xec437346eb908a 0x27462328ac28ecb 0x1574116871f0ec9)) (q (w 0x1c7e27c83b10aaa 0xd3c535861917ad 0x157c2d582450cd2 0xfdc1c88a570a8e) (w 0x147c283836507e2 0x2e441b8849121e 0x24343b086a909da 0x1c944bc82ed1466)))) (q (q (q (w 0x18664228841156a 0x164c1888331069d 0x157c35483ff0c4e 0x186650886188663) (w 0x1862198c90d0661 0x13e437584690e3e 0x2e441b883b107e 0x2ca414785ba8c33)) (q (w 0x147c30686150b9a 0x13841b8846b0a0e 0xbb430c83fb09ca 0x24344bc86fd1466) (w 0x11a438f884109da 0x12fc41f84f90dd6 0x2e441b81511076 0x2cbc1fb4151908a))) (q (q (w 0xa3e1bc89770d0e 0xa3a1b8c0470da1 0x1f9a25fc6d5088e 0xec458d461982c6) (w 0xa3c06084848dd7 0x288a147c6d506f2 0xa3c38fc839139e 0x211405c883702a2)) (q (w 0x3640b78618921f 0x10b4522416f80ce 0xfec1608839139e 0x200c41a8505121e) (w 0x15040a880b9106e 0x2f8230cc8451076 0x26e42408849087e 0x2a2c027816f16da))))) (q (q (q (q (w 0x1a1c1fa85550aba 0x29b2487c0b9106e 0x26e421284810d7e 0x243c1c883b5094a) (w 0x199c05c88370d0e 0x1212487c9330dde 0x15541f583b5155e 0xfec27285970abe)) (q (w 0x257405c8837121e 0x1c7c54789cd1266 0x186441f84f90a42 0x21140a888471086) (w 0xb0441b46199076 0x1cb438042c18172 0x13c1fa472d8dfe 0x243e1da855d009f))) (q (q (w 0x120435f8aaf0bc1 0x212448789b9087e 0x28ec2bb857506c6 0x2e441b88470d0e) (w 0x173c34845e189f2 0x21242ba80908d23 0x139437e896d0d22 0x105c3c28363032a)) (q (w 0x13e42f083fb0836 0x2e441b88470582 0x186438f88451076 0x24642281511076) (w 0x12fc27c8b6d0aa9 0xb0605c88370762 0x1b54242844703c9 0x79605c883706f2)))) (q (q (q (w 0x13e42908b170aa9 0xb041fd81e5107e 0xec442388450b9e 0x1cbc42180b9106e) (w 0xd94334816c8583 0x2e441b83f107ea 0x273c56b816d9072 0x12fe05c88370762)) (q (w 0x2440a882c102a2 0xc2e1d8830a8583 0xfec20d8aff09c9 0x186c3b5895d0616) (w 0x15e42ba88490b9e 0x13e42aa855d0abe 0x21140a8884703ca 0x2e441b80910762))) (q (q (w 0x54404884bf0582 0x2e414788368123 0x12145c087a683cb 0xea422842c1893a) (w 0x6545aa86848617 0x180c2e78849168e 0x2e441b87790a3e 0x24c434d896d11f6)) (q (w 0x138438386fd0e02 0xfec41d8845108e 0xde4494841b0f0a 0x24427d81e502a2) (w 0xe6a0f2c0b9106e 0xb0424287a7000e 0x10ec36a439b893a 0xa3c494841706c6))))))) (q (q (q (q (q (q (w 0x14740f9839b03ca 0x54442383790ef2 0x2e441b809109f6 0xe6e511883a83cb) (w 0x5b6422883902da 0x1cba228c66907ed 0x210c4868761146e 0x1a5a25fc39b1082)) (q (w 0x1d544cb861f0b66 0x173c28f872d0c06 0x12fc5088849149e 0x2e441b816d074e) (w 0x5b642288390736 0x5b21cdc5cf0c3d 0x211c0f289cf15ae 0x138a0b6c09102a2))) (q (q (w 0x1b141b941e59202 0x174428486710046 0x1bdc290840f0816 0x20d441e88430e2a) (w 0x25e4519883f0172 0xfd40408afe897f 0x151c0c283910fce 0x12fc2f0ca3b0abe)) (q (w 0x2e441b8a6b09c2 0x1c9448686fd09da 0x11a4423883f156a 0x210c290892a897f) (w 0x24cc37780b9106e 0x211441f89791466 0x2c6424046199076 0x16e42a384250946)))) (q (q (q (w 0x24ac51d85fd0abe 0x12743d386190bc2 0x2e441b883b097e 0x24cc377866709da) (w 0x1c944bc82ed1466 0x2114423883f156a 0x16e42fe89348bc3 0x128425f82a9084a)) (q (w 0x13b405c88370bc2 0x20fc4bc82ed1466 0x2b62154c845108e 0x106c212878514de) (w 0x14842fe88430b72 0x139424e87a70d8e 0x11a415483fb09c2 0x1bf427680b9106e))) (q (q (w 0x25e41768a33121a 0xaa64228847107e 0x15942cc82190a91 0x142436581e30366) (w 0x102c2e885d30c12 0x210c37b8521081e 0x13b44018835107a 0x28cc48687530e6a)) (q (w 0x20fc55a872512f2 0x13841fd8450897f 0xefc02486b68acb 0x16942af85470a92) (w 0x10c400f851f0a4e 0x11cc23b85070852 0x12fc2b283650a1a 0x273c53584e107f6))))) (q (q (q (q (w 0x20d441e82a91072 0x13b405c88371006 0x24cc16a890d0dfa 0x2ad439289791466) (w 0x21144208847107e 0x1260a8809102da 0x1422048c2491215 0x58a0a8c529038a)) (q (w 0xdc5af416d81da 0x12fe1c883f48553 0x112453885658422 0x14ec2e8c097084a) (w 0xfec05c88370092 0x245427084130f0a 0x110c1b1453b9086 0xdf44dc85e1812e))) (q (q (w 0xfdc2f082108c33 0x56c48783a90c32 0xcfc56845e189ea 0x163c1b285068d0b) (w 0x614334864507ee 0x1b2c38584f107f6 0x20d441e81c9084e 0x2e441b85410b62)) (q (w 0x1384207840b09c6 0x2a2a348c9791466 0x20e4348883b0762 0x20fc27188490a76) (w 0x210c20987850bc2 0x12448a84e107f6 0x129229dc0b9106e 0xd722f0ca81150e)))) (q (q (q (w 0x88431d87210e9e 0xa642cb859b03d6 0x1b2c3a685dc86bb 0x84425f85e08d23) (w 0x171422284491076 0x1bbc392861b0b9a 0x24344998ab50ec2 0x2e441b828f09ee)) (q (w 0x1afe42188410ac2 0xd94076859f07ed 0x1a4422c847308ea 0x1d8416a861b0532) (w 0x20c4567890d1266 0x20dc41a883d0d0a 0x210c42085610172 0x103c3c286bf1072))) (q (q (w 0x13841fd84130816 0x212429d891509c6 0x14ee42180490b62 0x138c3088a5d072d) (w 0x19021cbc5e3122a 0x129c1c883f9010e 0xde437e896d094a 0x1b5421284491542)) (q (w 0x106454283628b3f 0x1afe0ca828f0f0a 0x13841fd828f1491 0x178c05c8837122a) (w 0x1b1e02488470a76 0x4c40b2801d06e9 0x24cc33380ed05d6 0x1c7e287860c86eb)))))) (q (q (q (q (q (w 0xdd43f3808107ee 0x109c2e286710d8a 0x20d441e81c9084a 0x103c20583fb0bc6) (w 0x1e1434288310a0a 0x20cc42184e10826 0x138c05c8837057a 0x2b7215ec303122a)) (q (w 0x2e441b83f706ca 0x171c21280c70422 0x1e1415e84f70b8a 0x245427083fb0826) (w 0x178c1cb86c71072 0x2e441b88470a76 0xa3a15ec8430092 0x20dc48a84e107f6))) (q (q (w 0x10940e443758172 0x1f9a1cbc839012e 0xd94040847701d6 0xfc41fa86390103) (w 0x1b042f08391073e 0x102c20785cd0f0a 0x138430d83fb0826 0x1d8416a86ef0e4a)) (q (w 0x2ad4213842f0dfa 0x15840e4890d1266 0x20d441e83971082 0x20dc42488431006) (w 0x56a1cbc8390172 0x2c0452b453b8762 0x266433986c90382 0x186c205840f0bb2)))) (q (q (q (w 0x1bf43b0872509c2 0x21042b0890d156a 0xdd41cb883b0a76 0x20dc41a883d0a0a) (w 0x212442185b10172 0x2b3a1cbc049057a 0x104c3c285d1068e 0x1d4c270860907f6)) (q (w 0x20dc3bb890d0dfa 0x210c41f85210172 0x17142e686f68bc3 0x20ec2228b8709ee) (w 0x12415e88490bc2 0x8842cc45e1872e 0x2cc4363c1b30c42 0x103c28486cb03c6))) (q (q (w 0x138430484eb0816 0x1d4c3b08a330b8a 0x17342ed86fd0e6a 0x24344bc8425084e) (w 0x20d441e81c90dee 0x210c41f85211006 0xfec5ba83f08d93 0x24cc37e82d509c2)) (q (w 0x20dc41d83b1121a 0x18ea396c5b10172 0x1664304822103ce 0x1d4c205840f0d82) (w 0x7742ed85d90e6a 0x158437b890d159e 0x20e4364872d1082 0xe5c41f85210bc2))))) (q (q (q (q (w 0x200c41a883d1092 0x77615e88430092 0xaa637e896d0551 0x186401b83a90aa9) (w 0x13841fd890f08a2 0x20dc27a82a909c6 0x20440242a98172 0xe441cf83f107ea)) (q (w 0x7041bb858f0a8e 0x26641af86730e96 0x104c205840f0f0a 0xb5439284e107f6) (w 0x2ad421386fd0ea6 0x21040e4890d1266 0x200c41a883d0552 0x141430b88430b62))) (q (q (w 0xc0c41c80b9106e 0x1240ee82bd06ea 0x1d4c4f786088103 0x24542718685121a) (w 0x204421883f0a42 0x102c3484081857a 0x70630d835d0532 0xa3c1fd86bf09c9)) (q (w 0xaa62128a7083bb 0x14ec1c8883b012e 0x1d840e0415b82b6 0x1584567890d0e6a) (w 0x20d441e815b1082 0x141442185b11006 0x77441c8489091a 0x2e441b8849122a)))) (q (q (q (w 0x70659d84a682b7 0xaf614c845b0d21 0x26e4181c3b507e9 0x104c34387850422) (w 0x17942e2435d87f6 0x186a1bac43d06bf 0x174215ec621057a 0xd742728aff125e)) (q (w 0x20ec04b8449087a 0x2e441b8839170e 0x20ea1bbc8430092 0xe441d8839794e2) (w 0x141c1b2846b07e2 0x1b2c2c7870b09e2 0x20f41fd840b057a 0x12242468541106a))) (q (q (w 0x25c370844e884f 0x1064373453b8942 0x110c53883630722 0x1e1429d8097084a) (w 0x14ee05c8837032a 0x8441fa841916fd 0x112c04b45d18762 0x1e1429d883b0ba2)) (q (w 0x28cc21384e5032a 0x16c448689790ec2 0x20dc41f88471086 0x24541bb84690172) (w 0x124040884902b6 0x1494110866e884f 0x17742cb859b0e96 0xaf422d82990816)))))))) (q (q (q (q (q (q (q (w 0x1cd43b085230c36 0x21042b0890d159e 0x21240ad883f084e 0x16c44018835107a) (w 0x56e04088430092 0x2e441b859f03b9 0x72a0eec04902b6 0xa3415a82b301de)) (q (w 0x1b2c360863b0cf6 0x137c205824d069a 0x1cd41ff86950b32 0x24344bc83310d52) (w 0xb1c4018835107a 0x1224246860d0a3e 0x2b1c10b82e31062 0x184424887a705ca))) (q (q (w 0x14140ee883914ba 0x56c2f180811086 0x178c52488470092 0x56e024884702b6) (w 0x186c39a85fd0b2d 0x7762b08ab9121a 0xfec07c8bdd0fcd 0x1e9c1bc828f090a)) (q (w 0x20dc2fd89cf093a 0x24541bb43318172 0xdde040815b091e 0x8400e81630d2d) (w 0x1b140f0850b06e6 0x176c36586710366 0x186c26f840b0442 0x199c51985970b32)))) (q (q (q (w 0x25e456787350ec2 0x21042b0890d1266 0x20d441e884906ee 0x125424784991006) (w 0xcc441f85210172 0x860ad88430102 0x129c25283c106e1 0x24cc39a86ef0b2e)) (q (w 0xea447b4371921a 0xffe108836306ef 0x112441d835d06e1 0x150404b8425088a) (w 0x2e441b8835107a 0x29bc5a4435d8a42 0x1424011837286e3 0x109425285430e2a))) (q (q (w 0x158c33886c506e2 0x20d441e84e50b2e 0x1bf4421883f0a42 0x24cc377890d0e6a) (w 0xdc605c89791466 0x142c0b181c700e9 0xd943f388310076 0x29bc06c80fd1702)) (q (w 0x1292213c48108fa 0x109c21284490aca 0x102c3c286c10c9a 0xdc41fd84df0826) (w 0x14842478835107a 0x125441f835d1082 0x1bbc33388430932 0x1e9c4bc8a331266))))) (q (q (q (q (w 0x20dc2fd89cf093a 0x284441d83310172 0x124040815b0042 0x2061e585a48043) (w 0x2bcc36a85c10ef1 0x1a1c3af415b8a66 0xdc1b1855b082e 0xcc604b8449087a)) (q (w 0x1bf44b684a50722 0xffc3c2819509c6 0x20ec212843d0892 0x12021aecb87012e) (w 0x84455783718892 0xdc44dc43ff80f6 0xffc1fa83ab155e 0xdd43c28363084f))) (q (q (w 0x13841fd8687032a 0x13dc535890d0dfa 0x84024815b06ba 0xafa1aec0b9106e) (w 0x19a427142bf8a66 0x16bc1b286fd07ee 0x20ec41c8af508e6 0x25fc04b8b7f084a)) (q (w 0x3b455244df857e 0x1acc4c7899508ea 0x654212883b0bca 0x2dfc1b187070dfa) (w 0x105c2708785012e 0x20dc26f83fb0836 0x2c1a26fc8390172 0x16b452785e703ea)))) (q (q (q (w 0x14cc57986150b4a 0x1a5c4d1811e8a47 0x14ee1b0899d0b66 0x2c441dd84410b89) (w 0x158e1b185e50dce 0x243437e87610a76 0x20dc26f852309ee 0xd7456b88490172)) (q (w 0xcc21aec0210092 0x112434389b9076a 0x25c21e892d012e 0x109422283968663) (w 0x5bc28384810a86 0xe5e1f883f506ca 0x1294053845716a5 0xe9c1d5883b1372))) (q (q (w 0x169428f83970722 0x13941c582bd0abe 0x11a42d88835107a 0x24343b086fd0d0e) (w 0x28cc49986ef0cce 0x21040ad883f12f2 0x2e441b88470662 0x109c3c24397877a)) (q (w 0x20dc3438397032a 0xdd41b143978172 0x13dc424839706eb 0x20dc423815b0662) (w 0x105c1ba43978172 0x56c19884f7072e 0x56e42380b9106e 0x1acc1a88b7b0695)))))) (q (q (q (q (q (w 0x129430886f9058e 0x20ec2f28391048a 0xd8c37384250b56 0x25fc04b803716fe) (w 0xafe05c8837057e 0x20c409781c70c71 0x173430f81130d2e 0x11ac28f850b023e)) (q (w 0x129425485a5085e 0x1b0441d83910796 0xd841de899d0dce 0x12344018835107a) (w 0x158c41f88390912 0x25e43b086ef1466 0x148c27b890d1266 0x211c0ad8849057e))) (q (q (w 0x18aa15fc0b9106e 0xfc03586330166 0x58c191824b056a 0xd4410b80ed09e6) (w 0x20c45638995069a 0xb9435989310d36 0x297438382c705c6 0x6542f284e50c22)) (q (w 0x106c20b878506c6 0x12443d382bf07f6 0x21241ae815b1072 0x1244018835107a) (w 0x8442380b9106e 0xafe230809682b7 0xd8c15f84f7135d 0xafe2f18af3082e)))) (q (q (q (w 0x184452e8a1f14d5 0x8bc313435d8bc6 0x160456383758b56 0x1ca42e383630536) (w 0x2974308833109ee 0xe5e15f85e315e6 0xb94563858306e9 0xe5c41c84910f4e)) (q (w 0x184452e82bf06ba 0x124423815b0bc6 0x56e05c88370042 0xafe4dc80290a39) (w 0xd761b1843d012d 0x24b21bac0ed0ec5 0xa3e36a828f087a 0x38c01d83bd0d6d))) (q (q (w 0xad44dc8363003e 0x98c063843d0566 0x44c2e385c51062 0x186c31085cd0bfe) (w 0x20f451d855f0c8a 0x1a542fd8803106a 0x1a1c55a899712f2 0x139424c849507f6)) (q (w 0x243437e84f709c6 0x2e441b828f0662 0xe5e1e5853c8227 0x106c1ff8a3b07ea) (w 0x17ec08981950f0a 0x2e441b8331051e 0xafc1fb41139092 0x243c1b186190886))))) (q (q (q (q (w 0x28ec04b84f50616 0x20ea15fc037051f 0xafc20b8b7f0392 0x2e441b8097084a) (w 0x25e2fd89cf1072 0x25020e4c29d0509 0x20452742bf8c7a 0xafc2e685c50a1e)) (q (w 0x19a40c283f50d2e 0x28841a540819092 0x61430486970a3e 0x263c359875313de) (w 0x20421284730dd2 0x29ac342845106ca 0x273c41c80b9106e 0x20642480970bf6))) (q (q (w 0x1b9c15fc3971475 0x17ec05c88370102 0x17ec4e78ad7012e 0x25e4e78a6a8103) (w 0x8402481130101 0x190440f408182b6 0x1114224883b010e 0x1c1c498816f090e)) (q (w 0xfc402882c109c6 0x44e05c883707ee 0x160427b872906c5 0xde451d803702df) (w 0x17ec05c88370226 0x1ca436a84f6806f 0x105c1b1835d087a 0xde05c8837006e)))) (q (q (q (w 0x25a089c575051d 0x11fa01bc5fb006e 0x25e1fb82110892 0x25c1bc816f1475) (w 0x2e2a04bc41b0226 0x16942d58a3b0bd6 0x273c20d85811336 0xd8c0c78b5c8227)) (q (w 0x1e9c3c280970226 0x17ec01b8193032a 0x56c04080b9106e 0x293a010c0490042) (w 0xd941d385070a3e 0xfe201bc3f707ea 0x80c2a6404986fa 0x31405e8a9a8103))) (q (q (w 0x2e621286d4812f 0x1852089c2d50e89 0x17220adc53705ce 0x16541a8416f930e) (w 0x23ec35484e70c12 0x24cc4bc890d12ba 0xb06263859c851f 0x26e2198c42d08e9)) (q (w 0x173c4c1435d8766 0xe5e4b882fe86fb 0xffe2d286230c19 0x189a213c5f10c21) (w 0xbfa228c3cd0e3a 0x1764598446b8c86 0x49c253447f8bb6 0x137e27a8928898f))))))) (q (q (q (q (q (q (w 0x148e01680c10355 0xa4a29dc6e5094d 0x79c11183c508ba 0x12c2149c15502a6) (w 0x1176223848707de 0x1ea2243c2db10bd 0x25845f3453d81f2 0x264c24e853c8a87)) (q (w 0x13d42ae453d90be 0xdec25783f88ac7 0xdec24244af947a 0x167e1d888528acb) (w 0x16be094812d0c71 0x16ce16b83230699 0xc8c1a682950c3d 0x4ac09786368b83))) (q (q (w 0x178620e89ac8ba3 0x202230cc3a911f1 0x18f60058011001e 0xfe2320c3411061) (w 0x19043f446458112 0x19a62d88a628c9b 0xdf2342c1cd0a31 0x157c1b6437d8632)) (q (w 0x1a5e04783f686db 0x2c7235fc1f303b5 0x2c0a362c19b09ea 0x171a364c8091286) (w 0x2a02370c27b0bce 0x15440446e5950e 0x135c0b046e7817a 0x28544e246f78246)))) (q (q (q (w 0x1344ed89c48e2b 0x26ec04b837907f2 0x276c1fc404d940e 0x25e50389bb06f6) (w 0x1724310826313f1 0x156c58f855f0e5b 0x70c12282428e5f 0x27342868a311426)) (q (w 0x1d843b489c311da 0x285c27b8a29135e 0x14c3f5831f0e5e 0x27141b283ed0296) (w 0x2b3440087c1137a 0x47402680bd08fa 0x12c42328a111752 0x10ec24087fb07f6))) (q (q (w 0x26ec503893f06c6 0xd8c21d8a071486 0x106420d893f1376 0x20c509404d940e) (w 0x13450383f507db 0xdec03f83f68833 0xb1c3598a7880ff 0xafc01b86110e32)) (q (w 0x11943e08189006f 0x270c3ad8a0b1752 0x13dc1d3836314b2 0x20041bc89bd1412) (w 0x1fc4e283f71422 0x281c20c83b3009a 0x281c1f6893f1376 0x1341f683f68313))))) (q (q (q (q (w 0x11f44dd404d940e 0xfb651c89c4857f 0x1f02397ca11127d 0x270c5d48723064e) (w 0x26f427b836314b2 0xe9c1c889bb06f2 0x20042b08a07127e 0x285c0c487fb0e5e)) (q (w 0x2c220c4c4191412 0x24143fe844514b2 0x106640087ff093a 0x12c2026c1890099) (w 0x24fc4e28481017a 0x26ec50382bf06f6 0x173448c89e88313 0x1c44359899713ea))) (q (q (w 0x1c46400831f0e32 0x25741fd84e91415 0x28343b58a9301fa 0x14844ad89f50ff6) (w 0x147c38987ff13d2 0xd9440087110a0e 0x26ec5d487c1031a 0x1ff4026877f127e)) (q (w 0x28541fa418d9386 0x1c46258893e89d3 0x1fac1b189af0319 0x1540a583cd0902) (w 0x141427b893f0e22 0x6244dd8a07057e 0x1fec52484188313 0x1f044e180370a0a)))) (q (q (q (w 0x20045d489af08ca 0xe4428284f7142e 0x282c0c883ef07d6 0x27141d383630eb6) (w 0xdec49f81890766 0x1dfc50389bb057e 0x9b42dd4037809a 0x6362ea8a3e8313)) (q (w 0x14842dc89d70b2d 0x13a215fc7ff13d2 0x27144a483630756 0x10ec223850506f6) (w 0x281c4dd893f006e 0xecc34389c487d7 0x281c49f89bb07e2 0x111c50383eb125a))) (q (q (w 0x26ec49f80370876 0x111421d818c87d7 0xafc28289bb127e 0x1584026877f0826) (w 0xfac3fd8a171002 0x24fc22287fd1386 0xde01b84251376 0x27141b183cf121d)) (q (w 0x281c2aa89bb06f6 0xf3c1b1404d9412 0x13e42aa804d14b6 0x26ec22384450876) (w 0x136504893f140e 0x13e42af831f0e59 0x52c2ae855b0fd6 0xd8c4e2846500a6)))))) (q (q (q (q (q (w 0x2b2424083cd017a 0x1f0450484b1023a 0x24fc50389bb1752 0xafc02a83ec857f) (w 0x28240268ac90962 0x281c4dd8801006e 0x1c5201bc505127e 0x1b32026c3f9012e)) (q (w 0x284401b40978cda 0x1b543fb4037927e 0xafe4dd8a07006e 0xdc3fb83790099) (w 0x26ec15f8447140e 0xe9c1b14037927e 0xafc21d8037009b 0xde4dd8a07127e))) (q (q (w 0xafe23e85230909 0x108201bc4d1006d 0x2fc0d743eb878e 0x12c42308b4c87db) (w 0x106614f828487df 0x172a274c5cb0b8a 0xa7c2e54523888a 0x172a2eac4450b8a)) (q (w 0x175622285d5050a 0x75a388c341006d 0x145e28b851d03e6 0xd3a38ac1930f61) (w 0x45a0c5c3170316 0x1c4450d4719819e 0x15744e385548e47 0x133c38888368e5b)))) (q (q (q (w 0x21e04380368e5f 0x25ea3aac3790a39 0xdc397808701fe 0x21e043872e8ebf) (w 0x21c0a2845d12f5 0x1d7c01b872f0e46 0x45c21d80d6810f 0xb1c16787a514de)) (q (w 0x35c0c789e281af 0x6c40dc85d50db2 0x35e404880d0e0a 0x1c4406b84af106d) (w 0x47419d833f099e 0x1c8c0b88147027e 0x143206bc037010e 0x35c41c413f86ca))) (q (q (w 0x20e206bc4cd0e22 0xfd219dc4cd0e22 0x2474258445d87de 0x26e41d981470e0b) (w 0x35c19d88370206 0x133c3918711006e 0x2efc0b840d7810e 0xdc04380d7028a)) (q (w 0x21e26687230e22 0xdc3888a4b1435 0x189c1e984c281af 0x1d7e13685bc8e5f) (w 0x59c06b84af0e45 0xfd206bc087006e 0xf3421141679482 0x1c8e3a085bc895f))))) (q (q (q (q (w 0x286c06b83b30e09 0x3fc08189b90e22 0xaca06bc0370e22 0x111c1ae410384da) (w 0x159441d848102ce 0x35e38880d70996 0x294a0b3c3790909 0x147206bc71101ae)) (q (w 0x35a014c0290056 0xcec043803702d2 0x21e1fd84be806f 0xbea06bc5330a31) (w 0x54a0b4c265063a 0x16ea065c1250196 0xcb4313412589da 0x1d6414d87e50afa))) (q (q (w 0x1714063861114ba 0x1572132c5e30b8e 0x8218ec5570796 0x3b423a433b9362) (w 0x1fec09087da86bb 0x15e42ab43cb90e2 0x12fe0768a7688eb 0xce4382c0370041)) (q (w 0x31c30887590e23 0x18a23b4c5c70b8a 0x1b623bcc319143a 0x20323c2c00f0016) (w 0x1e96008800f0016 0x44005800f0d4d 0x16b41e785888f4f 0x79430347b18b4e)))) (q (q (q (w 0x207e27a851c9007 0x17d2419c4f50a31 0x15f42ab45f588ca 0x104c44b483d8412) (w 0x15d42d3483f880e 0xf8e1cc83e29083 0x12941b28b0f0de9 0x211e51288988deb)) (q (w 0xcc2424c5e30c4d 0x13b442b48ed91fe 0x23e64cb89f291ef 0x2b2a2c3c3d30b0d) (w 0x161c31348ff8b9a 0x120456681068b0f 0x241611687a69203 0x11d2485c5790ab5))) (q (q (w 0xd84210490f8412 0x24560fa85a68843 0x1e9a48cc40509c9 0x18ca48ec25d04be) (w 0x14cc2d346b58d6a 0x17c419586269257 0x8841df87568657 0xd3427285090a8e)) (q (w 0x1bf4490872706a2 0x2434547849b0d66 0x1e840c78a6b0c52 0x18444e082c705ca) (w 0x1fd43f687e30dc2 0x147c3fc80370512 0x2bcc3fb84f70c1a 0x53c25084c308aa))))))))) (q (q (q (q (q (q (q (q (w 0x28445a287f30f82 0x15d42af83d30be2 0x17c4306432b8656 0x185431189148eaf) (w 0x16ea311c53914ba 0x188c3d3432f865e 0x2704197432b8656 0x14643f487f704da)) (q (w 0x185427d81f105c2 0x1ff42e6853911d6 0xdc19587eb0bc6 0x12445a942e194ba) (w 0x9b41e280cd0716 0x5540a984e509c6 0x257417e84c70196 0x1ac434e896d0cba))) (q (q (w 0x49c1a686a90d56 0x2d143f987c1062e 0x1fa401b81931422 0xb1c17282dd0f42) (w 0x17c430887f50fda 0xcac3f582e10f4e 0x3361cc84a88197 0xe0a170c2090fcd)) (q (w 0xcae2298b790012 0xcbe27a8ae50ed1 0x734142800d0e59 0x1ce43d381cf839e) (w 0x13d42e285cb0bce 0x197629b85188c47 0x24561d483d30335 0x24d62ae820f0fcd)))) (q (q (q (w 0x1e9c29a81cf0a31 0x1574362822d0e72 0xd8a0e7c4f50336 0x13d448a86c5935e) (w 0x1ce424083808e73 0x245600480c7017e 0x24fe0dd833d0425 0x250639c85510e2d)) (q (w 0x24fc170c2e10f4d 0x11042e285ed050a 0x24544a083ad06c6 0x24e248ac05709ea) (w 0x113a48ac91505de 0x1a9a49cc3810012 0x24e249fc37f0892 0x24fc4a0c363075a))) (q (q (w 0x15c48a85cb1392 0x1a9a48ac73909ea 0x1b124a1c44b076e 0x1b1648a84f5063a) (w 0x1ca42e285ed039d 0x13d41b089c9087a 0x13d43628934839f 0x73c5f08b08922b)) (q (w 0x66c27a837f127e 0x15ec58441cf8d8a 0x24d627a83631272 0x73c49a84f5135d) (w 0x1b140cd8739122a 0x17b42f48912926b 0x244e1b084410b8a 0x1b3424584930d75))))) (q (q (q (q (w 0x26944c783a508e6 0x1dfc20485970e6a 0x2c240fb8425013e 0xf3c2bd87fb0a7e) (w 0xd8c1de8b8907ae 0x147c01480251226 0x1fc44be8aef0702 0xd942a087f50fda)) (q (w 0x157c3ff87390fde 0x1b142ae819b045a 0x9649a84a109ea 0x945178053039d) (w 0x13d4362855d126a 0x66c29b8904804b 0xd8c4a08aef063a 0x179439c84f5127e))) (q (q (w 0x188a014c0250bce 0x1e9c29b85190062 0x9427a819b045a 0x17941b1831d0792) (w 0xa427a80250bce 0x171c13c87688053 0xa120e7c4f5013f 0x17142e380c715c2)) (q (w 0x9fc3b443d789ea 0xa42e381cf07ae 0x2682012c02509ea 0x2b9c3d3857d129e) (w 0x178c13285c704f2 0x17941b1402989ea 0x9648a8024839f 0x14fc13fc57706c5)))) (q (q (q (w 0x171c4e485e707af 0x66c28b87a704f2 0x1c02b820f0416 0x23f427a851d03e6) (w 0x754353420b804a 0x17142e38213018e 0x84a13cc5e70dc2 0x31c13d86a703aa)) (q (w 0xf5a13dc5c50b8e 0x1e9c13c827b0bda 0x13d428e81f3045a 0xf5e105802511fa) (w 0x10260e983370425 0x1bcc47d82d10c09 0x11243f98969094a 0x1f9c0ea86a71286))) (q (q (w 0x2c2421284090fd2 0x1ffc2e685ed0bd6 0x14740df827904f6 0x9447e851f09ea) (w 0xf5c0cd83910416 0x13d428e81f305c2 0x14b20cdc02511fa 0x15d429f420b8e9e)) (q (w 0x23f428e81f30052 0x13d40cd8557004a 0x74c19c82848053 0xd8c4e487e7037e) (w 0x155c012851d0b16 0xa427a819b063a 0xa44d7827e8053 0xa627a819b0aae)))))) (q (q (q (q (q (w 0x9fc3d3827d1391 0x23f428e81f308ea 0x13d40cd8557004a 0x179426f41d38052) (w 0x9406385c506c6 0xa427a819b063a 0x27241b1402583a6 0x13d40cd831d004a)) (q (w 0xa61d883f4804b 0x2a220cdc08307e9 0x2a3a0e9c193059e 0x1ef213cc4ed1246) (w 0xa1a13dc48f0922 0xa1e14f85c3018e 0x1fc2170c0970745 0xb0c20c43d781fa))) (q (q (w 0x10f424085c5017e 0x943fe42c39392 0x106629c87b08813 0x1dfa0bac1750611) (w 0x213a184c185032a 0x46a23ac85b080a 0x20c108448b81a2 0x124e26b8a8c8423)) (q (w 0xd7226fc0110fc9 0x134c198435d89b6 0x134e104890a8663 0x189228cc4d51521) (w 0x1374381452d89aa 0x15ee2668bd88a7f 0x2f522cbc4d71275 0x136c0b645c389b6)))) (q (q (q (w 0x17ae268893282db 0x1a422f6c35716a5 0xd5436846238a06 0xc3e26a830e8c4b) (w 0x2cc220cc1bb0831 0x132c2a146918a02 0x11fe280847e8a87 0x1dea35dc4ff1055)) (q (w 0x13343e344dd89ba 0x1b162678918899b 0xe32366c4cf15a9 0xc5c478438d89aa) (w 0x18c432580748da3 0x27242fc85c68c97 0x1c004814c8dc3 0x23f427a8aec8de7))) (q (q (w 0x1ce627685088e07 0x1afa3bdc3b108b9 0x1e72018c0310a26 0x23823e3c89d080e) (w 0x84a3f2c8cd0a42 0x1f9e2ab855500ae 0x1a9a297cb910a5d 0x162a415c08d0112)) (q (w 0x1472482c557063a 0xe642a643818702 0x7960f286089217 0x16e21ebc3d70f41) (w 0x17d438745b9885a 0x3c00881b08beb 0x440d549138016 0x118e23185f6922b))))) (q (q (q (q (w 0x1a922fbc21b0729 0x11940c646a58cde 0x24662908604831b 0x1712024c08d0091) (w 0x11145664923888a 0x24e64d18610926b 0x184249dc0910d81 0x1cfc1cd493f8bde)) (q (w 0x250655c839a8e7f 0x23fe25388ff0c3d 0x24cc48686ef0ec2 0x25261b587ee9287) (w 0x1fe24a7c36b16c1 0xad2012c7fd004a 0x15c517495b84da 0x2c399496180a6))) (q (q (w 0x6b24bbc011001e 0x20424bdc0110016 0x2046008800f0016 0x16aa4bec5390c29) (w 0x1f4a4bfc58108a2 0x14cc5e049838242 0x260e0988982932b 0x1ebe07680dd0f5d)) (q (w 0xdc3d5849d14d5 0x49c09887c09337 0x1ea406f88509343 0x2c36747af8f5e) (w 0x1e12367c00f0022 0x106c2d647858022 0x26b607682b69347 0x12020bac12102e9)))) (q (q (q (w 0x5f41a649b187da 0xa540d949b9859e 0x6b214ac50303c6 0x1d7a4ddc0f501f6) (w 0x34142475f885a 0x27061688a88937b 0x270e17282e71021 0x2824e2c3970951)) (q (w 0x2f9a11ac2350462 0xb6c5b449c78d66 0x275e1918a72939f 0x2eca4edc40b1741) (w 0xedc2ae42a7854e 0x27be24c8aac93c7 0x72a4f9c1d515e1 0x2bc13b49f5803e))) (q (q (w 0x5a60ff816893f3 0x281e31986770395 0xfd2504c7270a91 0x18aa505c07b0766) (w 0x73432e4a0d825a 0x19b42b8465d89ea 0x19b617286108ae3 0x284e2b08a09151d)) (q (w 0xd8a235c46b0c51 0x61449e499d933a 0xdc3bc4a1589a2 0xc6450a87f08ef3) (w 0x22a64548a14942f 0x156a50dc7f10632 0x2c2a50ec5770752 0x18442e68319006e))))))) (q (q (q (q (q (q (w 0x285e50d8a17058e 0x286e2bb83ad0ab5 0x219a30ac5330c29 0x27242274a17942e) (w 0xd0450b444f8b96 0x265c4d488fe942f 0x287e20984e491ff 0x18aa510c141144d)) (q (w 0x7fc1214a2381d2 0x641c586b6944b 0xf1401e845f0152 0x57c27184e50c3e) (w 0x1d840aa815302c2 0x1a7432f866712ba 0xc7c09082fd0d42 0x4c45b840a989a2))) (q (q (w 0x14d4420415389a2 0x285c5a288aa878b 0x28de205893a88bf 0x2892454c5e31151) (w 0x22a42e44a3980ce 0x25a454a84a7084a 0x22a63f8889f0262 0x22a24b4c5e314b9)) (q (w 0x285c45583171422 0x117e433845f0fa2 0x18ca454c4590bbd 0xb9c4be46778cee) (w 0x9b422f88a692fb 0x117e428886704c6 0x18aa4f0c12113c1 0x58407180e9007a)))) (q (q (q (w 0x88c31981211532 0x1a8432f866702aa 0xd3416682c905fa 0x204c450887b069e) (w 0x1f444f0812110a2 0xf601b87f1168a 0xf418b8b450fa1 0x285c455886708be)) (q (w 0xf61a087f1030a 0x14c20aac4af07e9 0x88e284850d0712 0x18cc1c4c1291419) (w 0x12be0718a2288bf 0x20e2298c49909c1 0x22a42df403d807a 0x1d3c27787d18b76))) (q (q (w 0x19ce319863b0ce6 0x16ea132c4f504c9 0x1c2c0d984ef0ba6 0x204e063828489df) (w 0x1fc2428c5750b55 0x116c10548a98f5e 0x4c447f420b8c76 0x20e419e803c93c3)) (q (w 0x2804029845c941b 0x261c4f04a018aba 0xe6424949e18262 0x19c4376849e942f) (w 0x8a4118855a893f 0x16ac2c283628ddb 0x288e20e83628b0b 0x1840504a3d8b0a))))) (q (q (q (q (w 0xa9415086269483 0x291627685be9487 0x88a1e0c3c10ae5 0x1441dc4a4b8e42) (w 0x1fc41a0883880a3 0x20e616887c88fe3 0x4ea13bc68d04ed 0x216a09dc6310cae)) (q (w 0x11e231ec63d0a72 0x9da346c35306ae 0xd4213bc1a70166 0x294e1668a4f8496) (w 0x295e0768aa309e5 0xa34194c6a50651 0x298e16486328d4b 0x29b603880730275))) (q (q (w 0x20fc3c684050f2d 0x20fe29b851a8f1b 0x106c29c825f0b59 0x27b424387a894e7) (w 0x1ebc07087a0890f 0x3c4bd47a988d2 0x19b62f8866c92f7 0x2b14377846d094d)) (q (w 0x1e1a236ca6b1266 0xc124f6c79b05a2 0xb0436243058a3e 0x18ac39542c1880a) (w 0x21f41c688828e57 0xc8431d4a7986ae 0x11b2542c34d0d82 0x98c1b4446d8262)))) (q (q (q (w 0x223c09387ce950f 0x1fa4168893c9513 0x3b4429493d8ffe 0x199c37b489f913e) (w 0x187c1e18b2a8def 0xb944894a8b8c36 0x290612e8a40951b 0x2ecc4d483bf0951)) (q (w 0xa7c26f4a91956a 0x290620d8a40853f 0x16b254bc1311095 0x19440784a9b8a6a) (w 0x15f4199884881e3 0x2a7e06881168ca3 0xda204ec05d0139 0x195c09b4aa184da))) (q (q (w 0x216a09bc0b50c62 0x100429846318d8a 0x12a410284a68a63 0xb942f38610840b) (w 0xb4424786088953 0x2a8e23381148caf 0x18da552c36b0a19 0x158444b4aad8082)) (q (w 0x20e43ef4aaf912a 0x213c168889a9073 0x2b26069811a956f 0x16fa565c18f0f9d) (w 0x1b42566c26d085a 0x18411b46d1831e 0x8de21486b680c3 0x12aa214c5810de1)))))) (q (q (q (q (q (w 0x25ea567c12f073e 0x1f2a0fbc1f70452 0x113a114c86f0a32 0x21d2568c4df0022) (w 0x2b4e43688711232 0x2002227c4df089d 0x2a6256ac8770b2e 0x23e42d54ad782f6)) (q (w 0x2b660c987b891f3 0x2b760c281930f41 0x113e0088913089d 0x44007800b102d) (w 0x1eb424e889a95c3 0x1e6c24e877c95cb 0x138c2728ae5080e 0x1efc24e88e095cb))) (q (q (w 0x60c0c887a0893b 0x1dfc0bf877c8323 0x2abc31041918322 0xec4396477d913a) (w 0x2abe26f899e8e5b 0x1d8a3f3c5750fcd 0x245a573c331131a 0x2b5445c4aed880a)) (q (w 0x21dc09888b895ab 0x2bc61e684c095df 0x2452494c3791251 0x249248ac00f0016) (w 0x104c5184af58a42 0x2a643b187d29463 0x2bf62b08aba95ef 0x22ca57fc3ad1635)))) (q (q (q (w 0x12444334b019452 0x266c43a44918f56 0x23e047882a9607 0x1ea214ac1a30529) (w 0x13541f147a98556 0x20ae26584c687c7 0x2b3a56bc4d115ad 0x133c4f744d789ae)) (q (w 0x287e2658a1e93df 0x17d2297c4ff0a5d 0x6941ca45f5837e 0x17de0d285f6872b) (w 0x15c225fc4db097d 0x13445b844db8a02 0x2a60bd80a889a3 0x23b22b8c1a713c9))) (q (q (w 0x132c4f048ed8996 0x133e267853093c3 0x28f2066c4d50199 0x132c585453184ba) (w 0x27965c48afe8997 0x253a102c4d50409 0x8b44bd44d589b2 0x25264a487f689b3)) (q (w 0x219a4a7c68d10f5 0x123c4554867891e 0x7960f288749157 0xfd251ec3651641) (w 0x186a11dc55b0476 0xc7c4a6461b8d22 0x236424788a4929b 0x219e4338874959f))))) (q (q (q (q (w 0x2bfe4d089830fe5 0x2412108c21107ed 0x64c3d54b07835a 0x1ee418c89ce9617) (w 0xc0a4e7c8db10e2 0x83c4f1430380f6 0x36456283d693c7 0x2c3621e85c887af)) (q (w 0x1f02587c33d0041 0x1fba588c18f030a 0x6143fb4b17830a 0x2c6e0c286a69633) (w 0x2ab60d980191559 0xb5c16c821902c2 0x1b4450a846b0cce 0x2c7618b8933158a))) (q (q (w 0x103c22b828b1275 0xd345358a9106d2 0x1b440938bb31056 0x1bbc48686a9062e) (w 0xc64153493b9266 0xa9e4868761172a 0x70258fc4bb0fbd 0x2b1406c89330dde)) (q (w 0x69c0d485be8383 0x13e02b804e9643 0x293a522c42d1489 0x209c1b14a4f85b2) (w 0x281411585f4904f 0x281437045f58fce 0x6c40d681b9035e 0x9d610c8274835f)))) (q (q (q (w 0x82370c2d904a1 0x3142e547e78682 0x106c18140c38186 0x2c9e4d784c09647) (w 0x282a11bc431046d 0xc644f04a0b8836 0x17a45864b298d3e 0x2c3621e84808bd3)) (q (w 0xa0614084490b95 0x1472595c43b0a9d 0xb65b7837f005a 0x29223d4c7a91151) (w 0x3fc1b8418d831a 0x6c40db8b0681ff 0x297417485c69153 0x10f42a742e98c22))) (q (q (w 0x2c0658088b0960f 0x1212597c0371279 0x1fe2015c02b004e 0x2cc63f987ef071a) (w 0x2cce01b8131094d 0x28a259ac06f0f39 0x25745724b3b8632 0x2b9601b8be70d62)) (q (w 0xd3412288f90d55 0x2b9618c848715ca 0x2bc25a0c02b0705 0xdc5bb4b478842) (w 0xdc0ca84e49693 0x2d4609881c09697 0xcea5a9c319165d 0xf4c2d58b5584b6)))))))) (q (q (q (q (q (q (w 0x654514879696af 0x6543c747978632 0x2d760ca879496b7 0x1fe25afc1850fe5) (w 0x5f43cf4b61830a 0x2d8e17a8a288f3f 0x1bbc3b0854b019a 0x2a3c499890d0e4e)) (q (w 0x2c022a5c0370ac2 0xdc5354b018632 0x22cc50b87fa96cb 0xdc5438942942f) (w 0x1f9e01b87e69287 0x2d9e01b8b0f156d 0x23fa5b4c3191285 0x179c57948ff930e))) (q (q (w 0x2dae212838c930f 0x1f1e3e38b4b0f39 0x120428780f509d1 0x2a545994b4b88fa) (w 0x153a54ac037084a 0x2d4c5728a951696 0x1f9c1848b4705de 0x1be412289c6952b)) (q (w 0x2cc41e98b330b56 0x153c4d784250982 0x2a4c54a8adb09ee 0x271e5a387e70612) (w 0x223c3c784071765 0xdc3f38309138e 0x271e01b8021067a 0x250a54ac0371729)))) (q (q (q (w 0x2d2e5a98ae58262 0x2d2a5b6c31915b6 0x2db41e684c114fe 0x91454a4b4b8632) (w 0x13041e683d30b56 0x2d2e5a584f7135e 0x2d5a5b6c037161d 0x13dc4d784c1079a)) (q (w 0x1f9c5b68b4a96af 0x28544cb8b9a9697 0x29ae01b8ab514d6 0x29ac45b896716ad) (w 0x1f9c18c8b4b0fe6 0x19f24b3c037138e 0x19f601b85ab0abe 0x151c26785670bd9))) (q (q (w 0x2cc4392895d0266 0x1ffc55a89331286 0x11544d78a7f09d6 0x16c433e83cd0982) (w 0xdc3fc83990fea 0xcec3f3846904b6 0x1f9c4b38b17138e 0x2ba41a1433b8632)) (q (w 0x16ac51d825b123a 0x26bc26083cd07a6 0xbbc0c2833b09ee 0xcee3f38967138e) (w 0x14cc53f85310f61 0x259c19d8b5e8cfb 0xf4c593433b8fce 0x1bfa4b3c71709ea))))) (q (q (q (q (w 0x150c272824511f2 0xc643f7877f080e 0x190c0b74543806e 0x13043b6846108ca) (w 0x5be2af83d30c42 0x1aa4355869d11fd 0x5bc2d5824517ce 0xc645a385430262)) (q (w 0x2c3c5a94543806e 0x170431146ff806e 0x265c22d83fd0802 0x132c3bb8bb30d66) (w 0x23e601b8629156a 0x16ac29c85790f4d 0x17ec47c48ff8b5a 0x16c43f687ef0dfe))) (q (q (w 0x11842a746ff8632 0x16ac1e684c1138f 0x4c40b787e716aa 0x259c3f385430dfe) (w 0x279a0b7c3190676 0x14241b7822503c2 0x17fc27585070696 0xf3427080990bfa)) (q (w 0x18842af8a3b07f6 0x28cc09a81330bb6 0x132c359899712ba 0x2ad449989791286) (w 0x1fd418c87ff0c52 0xdc3fb87e30fda 0x247436e83428267 0x144121436f84b6)))) (q (q (q (w 0xf3410481c30ab6 0x13ac2d587a70a12 0x1da42af82e50a3e 0x1884308860d14ba) (w 0x132c4cb8a330b9a 0x1fdc19e8ab512f2 0x23fa028c03712ce 0x118436e84c1079a)) (q (w 0xdbc028854f0686 0x259c1778add0266 0x2c5c18483190676 0xc6457287e702de) (w 0x101c4b2853e80a3 0xf742494133806e 0x265c163893882df 0xcee01b8ab5142a))) (q (q (w 0x22da1b7c3cd1045 0x2d7c18c8a6b0676 0x1463f380510fe6 0xcee09883971665) (w 0xe5e56d8a7f15e1 0x150e1e683d31475 0x24c44d4816f15a9 0xbbc3148ab51766)) (q (w 0x61401b88011172 0x1443f38801113a 0x5be18c877c80a3 0x1f642a5c3990a95) (w 0x2ae458046dd8fb6 0x2ecc3cb8b5c8dff 0xdc55a89970f1a 0x10945378ad88efb)))))) (q (q (q (q (q (w 0x2e7a3c6c38d0ac2 0x207446788d3099e 0x273a3cbc6210a02 0x10943fd88d914de) (w 0x18843cb838d0ac2 0x4c40b78a790632 0x2da4359899712ba 0xbbc3148ab51266)) (q (w 0xdc02886ff006e 0xc7c09389428dff 0x152e2a58a168f2f 0xdc20281dd0d99) (w 0x12145a0817083bb 0x273c07c81971047 0xb8247fc2ef0ff6 0x133c23f42e1901e))) (q (q (w 0x247249cc819123b 0xb8449c852111d2 0x153c21284a506aa 0x15b42ed8501026a) (w 0x23fc5c780370ad6 0x188430f811d0262 0x26a431486b31286 0x24cc4ae8ab5132e)) (q (w 0xc6401b89791466 0xb8607c8822826b 0x64c08e87ff0f7a 0xa9c4a18b2902e6) (w 0x236401b8319156a 0x1442628967026a 0xada09ac6ff0a82 0xe923dec2d3038a)))) (q (q (q (w 0x6cc45786c306ce 0x157c2b685db0e2e 0x188430f835b0806 0x265c36b8b8f173e) (w 0x18a455a89330d66 0x2054456887d0a82 0x22cc01b8319111e 0x4d402886ff116e)) (q (w 0x233c3c688f8826b 0x2ad44cb86210b62 0x1dc399435b806e 0x1edc07c8b6f02e2) (w 0xd6c2b082a70326 0xc6431080ff0332 0xa9e01b8ab5132e 0x1df4153854b0ff1))) (q (q (w 0x265c0b78a790dba 0x1e5c08e81311352 0x17ec0288b69156a 0x5be4b38037026a) (w 0x4d418c8afb0c3d 0x1440b78ab5132e 0x2fc3e24135806e 0x198c34f89e082df)) (q (w 0x183428785c4854f 0xd9e232847d06b7 0x84362834116bd 0x259c580876b12ba) (w 0x4d402888b3111e 0xdc5d943a5806e 0xe0c0158af88807 0x2d6c38a80f9090a))))) (q (q (q (q (w 0xf54201817316be 0x153c23084c1079a 0x22cc4478405074a 0x124a09ac051026a) (w 0xe9601b818512de 0xcfc1a882cf10c1 0x1e74383824f0d66 0x65c0cc8b490f7e)) (q (w 0xe641d2880102e6 0x22e444e840511aa 0x66601b8b4e832f 0x64c0b880f90f7d) (w 0x1bf43e386c500ee 0x25d409e81970332 0xe9440080ff1762 0x259c20288d50732))) (q (q (w 0x236c45c889d098a 0xb8203bc051026a 0x64c25387bf023a 0x2ad45d989a902e6) (w 0x293440040f9806e 0x153c202842501f2 0x4d446d889d1172 0x14601b807700a2)) (q (w 0x143203bc1790f3d 0x101445940f9855a 0x131c3ec40ff911e 0x2ad44d48037071a) (w 0xb6c4ea4135806e 0xdc44d87cf0f5a 0x120406c8af6827b 0x4d406684250ff2)))) (q (q (w 0x199c55a89a91342 0x70209ac0371266 0xdc4d087ef162e 0x4d6588813482e3) (w 0x2a1c2f4417182e2 0x1e3c5aa85e10986 0x63c18b89830266 0x5c444787d30fe6)) (w 0x4ce3f38051006e 0x1f3c58b893b112d 0xdc4488879101e 0x135826a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(16,1425502),(18,1040418382992457758),(20,1058466322915647630),(21,14429577351),(22,127008761372807),(24,128106460790951),(27,95),(28,101714490368134),(30,117660227911766),(36,1040445326933483655),(38,120410752016587),(39,114363102224523),(40,9298253507720262565947),(42,114363102093451),(48,71333560125763489681875089),(59,85772107784223),(63,968388282986668167),(64,13355924648406880313355),(66,13208990287230585815110),(67,113808983597131),(69,16645005501),(71,932341339932188702),(72,15089945614031377539106),(75,12212194965348715659298),(76,8707921672962785788108),(78,62870046285209169762017416),(79,1121530463943147701),(84,309515235402071392051897032733),(92,127008023109715),(97,133605830647955),(101,9335174030106943537182),(102,1558304301049831450),(107,1121528813870399654),(120,118477903405421912725274630),(121,11437373169657520209951),(123,13355960682153647882282),(124,108202661326179745518772275),(127,1080983771161509969),(129,11437499272096421175334),(137,3039575),(143,9003105606939157643476),(146,13651113095330943262770),(153,601711705507384724434913034299),(154,4868357726709176656493373354106939),(155,1683603422718953213516427619811334),(157,1825580289944514897476308764278790),(158,74961001577310487155531808),(159,1612398074918617126),(168,13208413748962376736809),(169,3357667741823068790806),(170,1080977723579564174),(173,136904701190297),(179,127008023109782),(180,11585325462549315379253),(182,10551929453568162258958),(183,102266997989527),(186,86441664356074460052430873),(196,13651113095330338922551),(197,1441184319573041169),(198,1135044011537334502),(200,86871620321313),(205,936862535503962257),(213,91819019944070),(214,94018043199622),(215,74962367019223544285446278),(216,124804368777350),(217,14905419600110310195234),(218,92918531571846),(219,95117554827398),(220,99515601338502),(228,851282596369686674),(229,1324114368224616454),(231,136905641320652),(233,51680737886233),(235,819750800968704134),(236,1139539913509396685),(237,1035927981128999046),(238,563016481458970703),(242,614074478373506850685553410080),(247,132505111175335),(251,128105185681579),(252,262466865186225991416331452422),(258,7017998479299016757760075512365062),(259,1342130966025822218),(261,2515308503280075520234416035397666),(262,1062978718233223343),(264,936862535235289233),(265,837765199746654346),(266,1053944578930204810),(273,891425031574052344718489354278),(276,856725236208822013031818412063),(281,129206173802669),(282,8744693534779314937998),(283,19109680895795185690677187267669344262),(285,71335294263840300300902575),(296,277328793864097631546246447120),(306,9335174031210683621558),(313,11289668611578937106450),(314,2312442299146564760276648040136722),(315,282270278373146871828672757766),(316,4243233078744483151910),(317,136349643120727),(319,132507057873108),(320,1094498968694874259),(322,837769598330101906),(323,134704335896755),(327,4464621024278556901408),(329,25942769221037435847080815516898551768567796441114),(330,1819518574713471015),(335,134702188298408),(339,86749393237969451354644511),(340,14160715850),(349,12416606363),(350,63140865398124028221031240494364557378),(351,118210788909194),(352,508963937799503904),(353,1094498968695120058),(362,3514711),(372,9187577560622265974936),(373,396364600662482975),(374,3449203),(385,1058460275534078091),(386,132502963167313),(387,1139547611030405333),(388,10604380193),(389,1085496717980852429),(390,51683154083866),(391,4243215057748501389391),(398,129207784546474),(404,2515266397298923014271456770277404),(405,73148498570861901959028942),(407,9187577560622870356153),(408,12618090910408166268950),(413,3357676749573891375135),(429,9187577560622601748679),(430,12617969311018801094687),(431,1121529913046376658),(435,9187573050424830894290),(436,423371354281492506),(438,132502963200081),(439,16174915760),(440,133605092409491),(441,12027664488512367419398),(442,86441553801713007995387935),(443,1058459725644046478),(446,37783396492985339040170016),(448,8523413693231168536710),(452,117570471193471488694116358),(454,58829979664463),(458,30225285546889652440727562),(459,76171514208777561670738138),(461,1711436585998639164),(464,12175256455500821782538),(465,12175328513094859710474),(480,13429788193594314154028),(482,9335137998015349260457),(485,8855274911783164182555),(491,453133812519664054371885465624),(493,16712007737),(497,12322906976431257542726),(501,114912791191696),(502,98416425255046),(503,120410550648986),(511,1139547611097530576),(513,655392),(516,1058472916629209118),(524,9298280541963685331113),(528,117112015798416),(531,139104932528309),(532,9335174030110903369933),(538,12470404365078758055954),(539,76171477315286115515269330),(540,12470512453668838203410),(551,8966099522201434030248),(552,139104060317884),(558,986402131404865678),(559,16616688732437931716369072554770653190),(561,1135041812513841332),(565,423371354281426970),(566,3468397761256201912351),(570,1080977172481056822),(575,2535600817311215543840439949131810),(579,136351656902713),(581,6789217058629136621704),(584,963872585039945786),(585,1558295503815794719),(590,1135043455740772441),(591,2434136767347830231678982132613144),(596,136905506594969),(599,117570471175457090184601610),(607,26296202859679909463449614),(610,16913219740),(611,12765570287405265018909),(613,68727262109756),(614,1540278906819895321),(615,193522167308361),(616,360305564456271894),(617,1085496716369977517),(618,3813882065134531181969828853543102339344777250),(619,12765628834200420605963),(620,130304208887976),(621,277331515939561726010775109666),(622,27506272499040244306853919),(623,98968060395688),(628,8966135548799832473746),(631,549957784193497929607120731413282958934050),(632,194621209395299),(633,10551929453568162258970),(635,15705358563),(636,16242229475),(637,16242262243),(651,8523413684433464967302),(652,12765628834200219279389),(657,1094498968963571890),(662,100949254004974105169363023),(663,297137347494716228791800496162),(664,132505379643537),(669,104580016212773578419691546),(670,9150404803113427607606),(671,10551893412126692425745),(673,136355616964813),(674,94904698711896048877920306),(679,126458267320526),(689,1094503917571096746),(690,118211392749703),(696,2028404386284037923462673126735878),(697,13429788193594314162220),(701,193519885656144),(703,8670987641972487217325),(706,1085484072388919469),(707,9335151511563211866284),(715,10551947470165694996494),(719,8670902071378999722038),(727,123615100291544634567647238),(729,1441220608355901472),(731,1139547611030405324),(732,13651113095330339184727),(736,1711543788650274848),(737,12618090908207934595091),(744,122407096840658888262115334),(746,73450582456316567458594962),(750,13724918087124272185396),(751,13724936103172250435636),(757,3506207),(758,282280555275775397087943393298),(762,626472622208528154501192302766),(763,30225396254380090508771338),(768,124523824041331083014701088),(775,1139547610493149365),(778,136905372786872),(780,1058459725644292241),(781,63140865388220204789723465664258441250),(785,297140974714950986839901093940),(786,262473514573395310948597170186),(788,3539038),(789,14351864145614343323654),(790,235859270680608),(791,14499438098204019736582),(792,12987588791862953426976),(793,14315123789751604543522),(794,2312442300355490579888528234397714),(795,14942159955973048975366),(796,15089733908562725388294),(797,15089887040847405711394),(798,75264229273503114548084790),(799,4169432579003828797472),(800,12215115830),(801,3547451),(802,932356186829086859),(805,193138594659002634868287946758),(806,12214255646),(807,3481873),(808,9335174031210683146397),(809,3514649),(810,3547417),(811,1693419987324821559),(813,3318043),(814,9187573052624927580329),(815,3514653),(816,3383583),(818,2547999),(819,3514655),(820,124807925784691),(821,14499591230488700059682),(822,139104932503705),(823,14794739135668052885538),(824,14499591248083033849922),(825,4125806661722910743014263376384913609589063714),(826,139104933011640),(827,10884029392041627942946),(830,623997044398305785206686482577),(831,522480785271013458),(832,262473513392650549699564290058),(834,1044962122311000233),(835,118211460325511),(836,3186995),(838,1540282755446235158),(839,3350835),(840,2535581007851665260734022372622370),(842,3449143),(843,936862535235526815),(845,3547447),(846,3383611),(847,3416379),(849,12322934004626561294410),(850,2515266397298923009767857142906908),(851,711649014735487006),(854,3088705),(857,3547457),(858,12064621012759039246370),(859,2028448957264014187361744988487686),(860,3219787),(861,2454431560583041301546289728946210),(862,3285329),(863,1049465169229701254),(864,15052993570294320398402),(866,193521630437408),(867,549959450738272593770551726788949766897698),(868,601707171482019217629267410998),(869,14942313105852063088706),(870,7584022607),(871,1035926881885814886),(872,51681006321693),(873,1736907),(874,127008023134415),(875,3514703),(876,1089951383434608754),(877,3187027),(880,2454448890835900699883448677187600),(882,896342341883292443312474710090),(883,62871780391747587306209334),(885,9298240006267967594703),(886,129206173704365),(887,3514715),(888,1121528814205984976),(889,837756402579759239),(890,60147527923586310206996494),(891,15827716260403152658446),(893,1080944184179867760),(897,8966176093294126874830),(898,174),(900,1116972981198831736),(903,1139544862318100653),(904,187),(905,138555177189608),(907,8966180598543021719758),(908,6789122481387425939603),(910,2007244),(911,1121530463137849543),(913,1878064824006098994),(914,3416427),(915,3481963),(916,1139544311555875029),(917,13466420430076284846086),(918,71032730817082911062605962),(919,9335151499467107565724),(921,1053922586415644778),(923,8486466158039661658246),(924,13208386729564038815782),(925,3357640720225304567830),(926,28412708595820633774088209),(927,1670904189352304700),(928,3416435),(929,8634058125027579117706),(936,9150548933140145455136),(938,1040455773166624934),(939,139104932921525),(940,837771247731761298),(941,118211795427475),(942,9335137998015014060238),(943,111829918476942290041921591),(945,10551947470165694996502),(946,8671005662968670716111),(947,113812742193233),(948,1121530463943147702),(951,190221619118106),(952,1288079525166702606),(953,3247018814125625311254),(954,2028466290842674116885172300431366),(955,6107627552),(956,68723436568618),(957,1058466322848104590),(961,1728715),(962,1089970077414260850),(978,837768498281513018),(979,810742502202261534),(980,7896026205551489114135),(983,963870386016215063),(984,9298244509318241452204),(990,11437526317883373985814),(1000,921139219441970303187357696050),(1010,9298276032309361516649),(1011,159),(1016,14362001438),(1025,4464634535077439012896),(1026,2028466291749516060052333485178886),(1028,819735405792378934),(1030,837749804301860922),(1032,927840490828922958),(1033,950361788171845811),(1035,981864992377716826),(1037,1441184320109936669),(1039,1094503917571063974),(1043,9335169526511208923344),(1045,1558295504352665629),(1047,1135006073687965820),(1049,1094503917638443174),(1052,1116992773615460380),(1054,1139539913509036205),(1055,1121523314097201318),(1056,1139543212648366256),(1059,9298248997517256466510),(1060,1139547611231781052),(1064,1139543212648169648),(1075,1117010367815032890),(1103,8043744286519219970071),(1108,9298240006262598221958),(1109,1135024762164027481),(1137,133605361377478),(1138,1504246261309063238),(1139,1504264403250921542),(1141,1139547611097555113),(1142,4243161012903637942294),(1143,2629919),(1144,51681073430560),(1145,136903493353653),(1146,86447346669393529881427990),(1147,8486321992267675230262),(1149,3449209),(1150,1094503917638443206),(1152,7933045807683017572498),(1153,299615645461918801333137440793),(1154,9298240006267967209642),(1155,8486484160886587252763),(1156,2892063),(1157,13355924648408021327914),(1158,3383390),(1159,1085496717980590253),(1160,544999332895195192),(1161,124806650757288),(1162,98967590600871),(1163,51682952740896),(1164,13872496542763753201720),(1165,1080950781651853342),(1167,2028448957264014187371642338213922),(1168,3481959),(1169,1099011914909573335),(1170,544992735825428536),(1171,4464634545523806421080),(1172,9150666051479267893455),(1173,1121528814205984944),(1174,132505379938511),(1175,116562259992721),(1176,3547423),(1177,3506270),(1178,133605361377415),(1179,1080949679992578107),(1181,2292159901633610199596233245589533),(1182,74960116142570261306408990),(1183,139104932765880),(1184,563016481593081916),(1186,1396182408629731366),(1187,1441220604195176496),(1188,8486430102296889712670),(1189,139104933028044),(1190,11585118260681968443421),(1191,1540348726613663766),(1192,2629947),(1193,4611951761595084128287),(1194,1139543212648366288),(1195,1139543212648317130),(1196,4612208487667115458592),(1197,11437499272096421175318),(1198,3514721),(1199,2892097),(1200,1094495120404078731),(1201,3481935),(1203,9298253517067185242318),(1204,139104933011625),(1205,1414162721943052317),(1206,3383643),(1208,2842939),(1209,2580767),(1210,1134987379708313724),(1211,1053941280395296874),(1212,3440734),(1213,98967590625448),(1214,136905372278937),(1215,1139543210634739888),(1216,3383607),(1217,981870484633411611),(1218,2629943),(1219,1121529914053157045),(1220,1292563883072208918),(1221,3449175),(1222,2810143),(1223,3383639),(1224,16980336852),(1225,1117010367546597430),(1226,75264524642109965081100456),(1227,3416445),(1228,14315123807345938333762),(1229,837753101695270944),(1230,8486488679886760837327),(1231,1139547611231699122),(1232,711654509138894875),(1233,1085495067438088337),(1234,3383631),(1235,2892111),(1236,3416411),(1237,139104933011688),(1238,11437373169657520111647),(1239,16309305557),(1240,968389380619190406),(1241,138548934582331),(1242,1089973374874959933),(1243,13208413754460270542886),(1244,1441184869798633497),(1245,968367938397724810),(1246,837769598330101899),(1247,8633787858466026315806),(1248,544987235649716256),(1249,9187406391946964574286),(1250,28413114401664562478006298),(1251,126458267345102),(1252,133605831123122),(1253,423355959239426062),(1254,3481969),(1256,1121528814272946385),(1257,1139547611097522380),(1259,15089999657227509891106),(1260,563013729122713632),(1261,1657393389933232205),(1262,120410953375948),(1263,3039543),(1265,1058470171944280203),(1266,1135036313882026189),(1267,2028404384168011861222355525255174),(1268,9298275992726473170974),(1269,1117021357562339383),(1270,1116992772810154000),(1271,1585333594590093344),(1272,118211594076231),(1273,1040455772629491847),(1274,1324114368224616471),(1275,3121467),(1276,11289920815357093109783),(1277,8966104026352293486731),(1278,1058466322848465038),(1279,8892393606303452627088),(1280,8670987648569691422859),(1281,1441218404903419936),(1282,1139543212648317098),(1283,252569993078367505851036745734),(1284,1914089222441812010),(1285,1085487920612253835),(1286,14362820694),(1287,13651108582383788974135),(1288,2072795),(1289,4612194984015730294826),(1290,4026990623),(1292,11585073225236054728730),(1293,1085496717511073962),(1294,1085496716705767594),(1295,1585329197348552721),(1296,8670956118424497135763),(1297,132505379938449),(1298,792729752825872427),(1299,1058466323049865370),(1300,1711436585461702716),(1301,14020966784797604536352),(1302,14430077078),(1303,1094495120404332698),(1304,13577366650333239312401),(1305,3449191),(1306,1040449725315760270),(1307,2292159898610926742703633380810786),(1308,792729752825061391),(1309,1117025214578606288),(1310,14428987415),(1311,1135044011537268948),(1312,72845418363038630533013646),(1313,139104060121269),(1314,111829881547431942942285874),(1315,16711614569),(1316,136905574187238),(1317,1010267275345448851108805279782),(1319,1441218403963764753),(1320,16980213917),(1321,1441182120080048145),(1322,133605361377430),(1323,26296202859679909463449626),(1324,133605831172309),(1325,1058466322915647686),(1327,120410617782426),(1328,10551929440923711389721),(1329,117269494108169190139822114),(1330,2842911),(1331,309513421755047010233657466894),(1332,4612231017210527285304),(1333,563016477901586463),(1334,14955417426364607916704153666395979791),(1335,118211594150041),(1336,6107578442),(1337,1121528812259319953),(1338,1099011915513651410),(1339,232749654376493142173167042574),(1341,138554371817644),(1342,37782916783065481228140604),(1344,13356005721448725102666),(1345,1121528813870252208),(1346,3568255358670103675185909465260822270727946269),(1348,8043708243427744768027),(1349,63140865388219903370051411937302478914),(1350,9187500967539139477657),(1351,3473502),(1352,423388397919535130),(1353,1135039612953886928),(1354,68723436552224),(1355,6863008500583537827867),(1356,86441664356061815668711446),(1357,1085494517749383337),(1358,1139539913509298381),(1359,6789217058629136621718),(1360,4243174508307478405146),(1361,959354691829022856),(1362,13208332681419566997542),(1363,423370803921633306),(1364,1657386792527921231),(1365,72846488431799447536992288),(1366,16616688715104353277841031299877453839),(1367,76473745663672969002844328),(1368,12507189738243388162054),(1369,3468397745861227175958),(1370,3407966),(1371,1117005969499996217),(1373,68727262249054),(1374,423369154989801494),(1375,9187239745015581425809),(1376,1855551773738893372),(1377,1121530463809020113),(1378,423355959239458838),(1379,98967724851368),(1380,7859141725703172726920),(1381,113260167282721),(1382,111829881506892948957519927),(1383,1117024663345430617),(1384,73450582451812417672675496),(1385,931005871798895159290219675704),(1386,708177872841491411418101317646),(1387,1288061931101593622),(1390,10604445729),(1391,13208413754460270772294),(1392,981883686357368922),(1393,136904701657257),(1395,284753715345052498618726211606),(1397,119861130453138),(1398,508958440845598752),(1399,9298140900131283918875),(1401,136905574195431),(1402,4464621029226762141752),(1405,136905305669749),(1406,563013732679901278),(1407,981871590654828571),(1409,1116994972370288672),(1410,67963555842068352477073370509482319890),(1411,1094501167718375630),(1412,9298276039463033012434),(1413,102264782405665),(1414,133605092925590),(1416,10604478497),(1417,70730646931632093585334476),(1418,14020088509200169664563),(1419,113260301500449),(1420,126454441230369),(1421,711649014735487009),(1422,164713282846391456426037659677582652817426),(1423,1139547059864403996),(1424,203417369329699),(1425,1085496716705276043),(1426,1666466560019808338),(1429,1035948325248606414),(1430,2271889873848535090615370251567138),(1431,9150404802557564420126),(1433,1558295504352665631),(1434,9297807599670978142223),(1435,2068998919981883390543564107759622),(1436,9187564043226314358990),(1437,1711436585461702715),(1438,16711614581),(1439,16711065657),(1441,6937420966373282454330931436748870),(1442,2072733),(1446,1736913),(1448,7932523340091818770463),(1449,74960116142587303669530654),(1452,118210788769875),(1455,119857371365409),(1456,128653464518689),(1457,114852565058373784709718043),(1458,720928),(1459,136353266909241),(1461,116005658124367),(1462,183),(1463,127008022642823),(1465,226503153811488),(1468,1089990971021230278),(1474,63475173277808086433841299),(1476,1085496717980950733),(1478,13577366650333239771215),(1487,63144820480378256494269469948987801634),(1489,14429085719),(1492,1794205),(1495,136904768422005),(1497,6308888608),(1498,62128715849760),(1500,3724368744495445259213762556098501381221564482),(1511,9298280542513911357651),(1513,1085496718383489169),(1517,1135044011537342695),(1521,1441220604195176480),(1523,1441220604195110944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4d44478bb51165 0xdc3f381331622 0x13a405f85ca8267 0x2d1409941358902) (w 0x2d14028413380a2 0xdc4c4815e82e3 0x33c07a81148327 0x2b140578368832f)) (q (w 0x66601b8317163a 0xdc544853b0279 0xd3416d83d6827b 0x1f043ff8317127a) (w 0x109424080d91566 0x18a44d486b3094e 0xdc4d08469156a 0xf4c39484c28383))) (q (q (w 0x214a16dc71709ea 0x209c3ed42e196da 0x257409e84c70d8a 0xf3455a89331352) (w 0x153c21284610986 0x1b14459413d806e 0xd34358895d104e 0x1f4c429831705a2)) (q (w 0xcfc09e888f116e 0x153c23084c3079a 0x4f6028813305b6 0x1f4c3f989830331) (w 0x21f44568815116e 0x2d4209ec13d0382 0x10143fd4199806e 0xb5c31941c18fde)))) (q (q (q (w 0x4f60b8813c867f 0x4f40b8c7e71621 0xe9603c8b1a827b 0x4f60288b450279) (w 0xcd2197c5e3065d 0x1cbc3c182a10466 0x118433a85e305de 0x4cc197854f168a)) (q (w 0x146028813d0cea 0x4ce14287590915 0x1f0209ec2db0a85 0x1de03b87a1030e) (w 0xe3439285cd0dc9 0xdc1cc8ab515fa 0x8ce203873c830f 0x4da177c33910d1))) (q (q (w 0x1294066803f00da 0x1bf44d2896d07ca 0xdc1cc840709ca 0x4de01b823280db) (w 0xff42f6812b0199 0xe3424a84990dde 0xdc3bb85eb1766 0x8cc1cb88748467)) (q (w 0x16c423483410fd6 0x1faa119c86f10d6 0x219411981850682 0x144177833900a2) (w 0x10944f842338e0a 0xe5e24a85ec865f 0x120424284250de9 0x4dc03643d5806e))))) (q (q (q (q (w 0xdbc12d8789032a 0x21bc43183990982 0x53c028880b10ca 0x8cc27b89af098a) (w 0x1b601b80210672 0x1b443483391075 0xce4010406d80a2 0x8ce0e6883e826f)) (q (w 0x7561bf81d50a39 0x21c4432818710dd 0x1b4028813710ee 0x144177806d806e) (w 0x266a036c06d1076 0xf2410641379616 0x1b14438418787a6 0x8e40c2836f041b))) (q (q (w 0xf4c1a0855b0fd6 0xdc43280210792 0x1304028890d0dfa 0xdc0368967138e) (w 0xbbc0c3802085df 0x1b44b389c70982 0xff41cb406d806e 0x1fac0c284e509c6)) (q (w 0x133c06680b514de 0x4dc21286fd0dde 0x21d41c6890d1266 0x2194437886b08d2) (w 0x2bcc43840cd806e 0x14644b686fd0d8a 0x171209bc3410fd6 0x61e43784f716d6)))) (q (q (q (w 0x1f2c0c781370041 0x2d1401b85e310d2 0x16c406685e3030e 0x21bc432886900da) (w 0x1acc542402180a2 0x92412684950932 0x1b1416081e50e0e 0xef409e88710a42)) (q (w 0x218c43588651016 0x21b43e5818f10ea 0xdc028806d05b6 0x3344e384c2819b) (w 0xb44010806d05b6 0x33602888751096 0x3360668b4500d9 0x8bc358862d10a1))) (q (q (w 0x290c1888335069a 0x292416385751092 0x178c3e5818f0cea 0x3341328b45006e) (w 0x1c4403680510042 0x14619c88368043 0x1ffa036c3391061 0x6143f440cd830a)) (q (w 0x4f601b830c826f 0x820c3c913155d 0x271c195402196da 0x226a0f2c0210a9e) (w 0x27dc1cd422f908e 0x70c12142c185fa 0x58c15b824500ce 0x1acc498869b06a2)))))) (q (q (q (q (q (w 0xdc40142db806e 0x57e01b815e85df 0x11ca0b1c03702c5 0xdc273430d806e) (w 0xe5e01b84e2866b 0x5920b0c03702c1 0xdc2534165806e 0x11ce01b84a487af)) (q (w 0x1382245c03709c9 0xdc23b44a5806e 0x11e601b847888ef 0x1802253c0370955) (w 0xdc1f244ab806e 0xf9e01b83e687cb 0x272a1f4c03707d1 0xdc53b44c1806e))) (q (q (w 0x131601b8a7c8987 0x29a2263c03714cd 0xdc54c44cf806e 0x138e01b890289c3) (w 0x2432272c0371579 0xdc48844e7806e 0x146601b86288a1b 0x2ad229dc03712f1)) (q (w 0xdc4994543806e 0x15b601b8a8e8a97 0x2a9a2f0c0371609 0xdc5a145e9806e) (w 0x18a601b8ac48c03 0x245a316c0371771 0xdc13c46c3806e 0x19fe01b867e84f3)))) (q (q (q (w 0x249a0e9c03703a5 0xdc55d46dd806e 0x1bd601b89408dcb 0x27121b4c03706d1) (w 0xdc0ba46ff806e 0x1c5601b89c082eb 0x23c238bc0371425 0xdc236472f806e)) (q (w 0x1cf601b8a9088db 0x1a32235c03708d5 0xdc368468d806e 0x1d6601b8aa08da3) (w 0x2bf23bec03715e9 0xdc4924783806e 0x1e3e01b894e8f1b 0x2bb23cbc03712b1))) (q (q (w 0xdc147479f806e 0x1eb601b8ab2851f 0x152a01bc0371275 0xb5423b46f78dee) (w 0x1ebc3d487e88f6f 0x47c2f38ad08f53 0x1ebe12a8704823f 0x1f162bc86ed0b55)) (q (w 0x1bfa3e3c2390e09 0x263423c4127824e 0x200e12187048dff 0xf5a411c00d1201) (w 0xeea418c6631352 0xfdc1fa83851046 0xeee1c88472870b 0x14ba411c06f02c5))))) (q (q (q (q (w 0x89e2ce859b044e 0xec427d82bf0ea9 0xf9a15fc3b306f2 0x24242454755947a) (w 0x20fe5d184a69077 0x211e3fe83411089 0x23a624b849b0d81 0x4840c588ef02c1)) (q (w 0x217419e884491e3 0x23fe1d986d891f3 0x18441628337050d 0xb161fe848a850f) (w 0x58219bc3c7083d 0x36c31c49018242 0x24262f78af29207 0x2a0a486c9a70915))) (q (q (w 0x24aa118c6f10462 0x7b429749118af2 0x434055815e8a5f 0x61442340ab81b6) (w 0x152c4ae84a481b7 0x24c428c44a5891e 0x22d248bc165108f 0x1d845cf491d8262)) (q (w 0xc6428c84e70d66 0x27603d809c924b 0x129a493c9970a85 0x44c23c4933885a) (w 0x24e606587fe8227 0x15ca49dca65094d 0x16c438945738e56 0x1cae1e483b88e27)))) (q (q (q (w 0x24f617382e512f5 0x16ac54185811625 0x182c313494190a2 0x21c2305c9410b42) (w 0x4c452b494384da 0x224382494f84da 0x259612d870492b3 0x15ce10182010ae5)) (q (w 0x11324b3caf30a9d 0x17bc561432b8656 0x2b8c47584fa889b 0x20da475c5391356) (w 0x20442c1892b04aa 0x204657985f111d6 0x24b4378858106c5 0x2dca378c9091022))) (q (q (w 0xbd42a4481189ce 0x24c4392834d02c2 0x1e9400981810d52 0x23c27385190a86) (w 0x90c19c80670106 0x2b1c005800f0022 0x1e1430884ed058e 0xd8c0d5899f0bde)) (q (w 0x2c26f89770d9e 0x13644898011001e 0x160c2c085750b42 0x6ae1ff85390abe) (w 0xd4434b81810195 0x141c2dd82ad06ca 0x1aa451982ed0a12 0xcf431e84e70a76))))))) (q (q (q (q (q (q (w 0x13b428f86110b9a 0x2b1c26f899f0f0a 0x244c502800b0e66 0x14e4007801112f6) (w 0x65440842f58b1a 0x96c00982f5058e 0x3c00586cf158e 0x9141ff85390022)) (q (w 0x16ac3d781ab0b56 0x1ebc2d541ab8356 0xf5e21683d685eb 0x1dc1c280670981) (w 0x120406c87e70196 0x28445a284611282 0x17c430882dd037e 0x15d42c083630b42))) (q (q (w 0x290c1ff81ab0cda 0xa84508860b0d0e 0xffc0d585f10c22 0x6ae216847880ef) (w 0x1aa203bc6f100ed 0xe161a682dd89ce 0x1dc20d83110612 0xb1c49f892c87ff)) (q (w 0x24b21ffc07707fe 0x1dc1ff8451089a 0xffe2ba845080ef 0x262226c7e700ed) (w 0x21921e3c555078e 0xcf441b405180a2 0x120c4464451889a 0x13941b280d908e2)))) (q (q (q (w 0x184428f82c70a0e 0x109429d8a330c1a 0x9b42dd85bf0b9a 0x213c29d82ed1126) (w 0x14422686f108a2 0x100a028c44d1132 0xcb4142447187f6 0x19b44e180c70e1e)) (q (w 0x178c17485c50b8e 0xba622684510cea 0xba444c84ed00a1 0x1134449854109ee) (w 0x284439540518de2 0x28142ba855500ae 0x1134028889505d3 0xd345a28aca865b))) (q (q (w 0x19d442482c70622 0x22542ba832d09f2 0x113427386a900a2 0x27342b640518de2) (w 0x113616a8478865b 0x1532228c7230a85 0x11e2241c1a50352 0x596253816507c2)) (q (w 0x28a1f0c41b0b55 0x1fc223cc07d0066 0x107405244df830a 0x1c4401e40a580c6) (w 0x1686393856c807b 0x15842e3c4e71581 0x24bc02683f48c17 0x1b3e209848a8d2f))))) (q (q (q (q (w 0xadc14680af0c69 0x1acc34d834d0566 0x204428c824d0492 0x1c3e14686348de3) (w 0x161a391c4050669 0x28c2395c1bf0be2 0x7ac5964733849e 0x1fc615682228f0b)) (q (w 0x129a41bc6d70a95 0x213c42c842d0732 0x249c310488d90a6 0x115c02186b691d7) (w 0x1cf441584930162 0x199c0b080190dde 0xe2c09086290a96 0x279a35bc40316ca))) (q (q (w 0xbfc02080190402 0x152c333862902c2 0x1b02415c5430d3e 0x14b249fc489091a) (w 0x1edc2a5452d906e 0x279a4a0c36b0f6f 0x7a400b8221052e 0x43c1a880ab021a)) (q (w 0xc64475401782c6 0x4362e786e48157 0xd34123824b067d 0x2014186410f869e) (w 0xa5e0bc881a83d3 0x1bea00bc0170699 0x1532080c101020a 0xb4443a41058b42)))) (q (q (q (w 0x22cc0988870867f 0x182e18c860a8b43 0x2532372c26d0bd1 0x26145f1480592e6) (w 0x151c44148eb92b6 0x23e24a6c35506b2 0x24247cc8c9038e 0x1c5450a80918626)) (q (w 0x1ff419c887305a2 0x221c20586c10682 0x217406d88251182 0x25be46e84950932) (w 0x13c36c875b0da5 0x24742f446d387ea 0x15c029857108ba 0x24bc3ad86d90076))) (q (q (w 0x1eec12181ff0da6 0x18fc27182450492 0x20c06d88c1110e 0xd043fe833910e6) (w 0x70c46e852105a2 0x21740e2850511f2 0x25bc1474057867a 0x217446e82d101b6)) (q (w 0x1eea02bc33d00ae 0x15941fd80fb09c6 0x1172369c0db00fe 0x64c45a811d0766) (w 0xc4c50a41938f5a 0xec0c984af0c66 0x221c497875b0db2 0x20c06d88251182)))))) (q (q (q (q (q (w 0xce4439833d10ba 0x15b20c9c3410ffa 0xd944db86d99242 0x1eec0c988f987ee) (w 0x924041805709c6 0x2174168863f049a 0x237429080db067a 0x64c1fd88f88327)) (q (w 0x1b4c46e808300ae 0xcf442e88dd05a2 0x4c405c84a680af 0xec416d88b50df2) (w 0x13ec1c8855301b2 0x23244948a3502ce 0x36c46e82d100ae 0x21cc19e885d0106))) (q (q (w 0x16341a087fd0672 0x26a421284a680af 0x1d8c09886630daa 0xe4415f80d9116a) (w 0x20c06d8a3502ce 0xd043fe833910e6 0x24bc183818c8173 0x1d8c098883e8327)) (q (w 0xc1c30588de857f 0xa41d388d106c6 0x29242e682bf116a 0xfd41c8858d01b6) (w 0x150c28c89a91262 0x163402b80b90326 0x1ff419c88730106 0x154410a40578682)))) (q (q (q (w 0x2e6121804f045a 0x16b42d583790d7e 0x96c03f83f507ee 0xce402b88d70836) (w 0x237a02bc083067a 0xa446884bb1676 0xdd409088b50fba 0xd0442e87fd09e6)) (q (w 0x229a014c0db067a 0x1ff406d819908da 0x237c25d88b50fce 0x1cbc43989b50632) (w 0x12d43ee407f81b6 0x24bc45a84e10327 0x229c014837501da 0x1ff406d80570106))) (q (q (w 0xa619e885d0fce 0x226202bc3130365 0x1d8449880290d8a 0x36c27385190dfa) (w 0x1fc12788450f32 0xc405c402990e6 0x268c1f083f507ee 0x106c19e825b0106)) (q (w 0xa446b870500ff 0x85622f81608173 0x3a416482cd062a 0x1304408872f1262) (w 0x111c47f422d8a32 0x474240856508ba 0x165c0b088a7116a 0x130449880d901da))))) (q (q (q (q (w 0x1f9c3fe80db0a32 0xbf41898632857f 0x298a1d3c15d095e 0xe9c31484e50712) (w 0xe9e28c86430ae2 0xe9c12383150e5d 0x1ac27386a914a6 0x230444382bf00d2)) (q (w 0x1f9c3fe80db104a 0x3a41c48160857f 0x18cc28c84c11262 0xd441a682470626) (w 0x1ff441288c1110e 0xf8606d8a530fce 0x24c407482470429 0xb2428c84c1045a))) (q (q (w 0x36c41288c1110e 0x294c1f087e70ffa 0xb7419e885d01b6 0xcf442e82bf00ce) (w 0x2e43cc88730e0a 0xed4107855c8173 0xafe16e8be2842b 0xb762408a1b13b9)) (q (w 0xb340388073074d 0xd3c1a8822d062a 0x22d2116c4e70d52 0x64e09881210326) (w 0x13cc06c8481114d 0x24c4230819302be 0x1f9c3fe885d0a32 0x9141b7419381b6)))) (q (q (q (w 0x36c3f387fd045a 0x36e44388c1104a 0x79c15982f10699 0x64c1b1436f83c2) (w 0x211419e885d01b6 0xa446b80b91132 0xec4500402990e6 0x36e34182068173)) (q (w 0x64e07686ff02d9 0x1fbc3fd8b8d1001 0xdac0d542078ff2 0xf8619e88428357) (w 0x165a092c1251161 0x824382445f908e 0x138e5b6884a8413 0x2cca2a8c80509c1))) (q (q (w 0x26a44cb82fd162a 0x165c09886630d3e 0x182e04183f68ae3 0x16b231fc48f072d) (w 0x12ec58845398a72 0x17162f185c48d07 0x1a020ecc1d913c9 0x31c2404681834a)) (q (w 0x1b4e0bc88f08d7f 0x8da37cc4ff0f09 0x6942b9423786ae 0xde0c780368ae7) (w 0x58c33086a9069d 0x1afe05f86be831f 0x2122177c48f05dd 0xb443f446ff87a6)))))))) (q (q (q (q (q (q (q (w 0x1e664af863e8f0b 0x2cd440047bb869a 0x5be0b785c88fbb 0x1dc21adc5e506b5) (w 0x1692153c319054e 0x15dc1e385ab03ee 0x4c443241f7863a 0x84a1e3c7ef111e)) (q (w 0xa0c2e547fd937a 0x101c20142838892 0x1e143ff48058306 0xcfe19f884a904b) (w 0x20fe42d82d111b1 0x22dc421c2d117c5 0x21ce127872e90bb 0x21da443c0f50191))) (q (q (w 0x22664d987cb064e 0x1572312c3bf0c49 0x237a26cc55509b2 0xbfc180831904da) (w 0x73412c81fc914f 0x215c07687f6916b 0x20f641e87049193 0x27ea468c7e715b9)) (q (w 0x101443843b7876e 0x14e612c853891af 0x18ca04fc5e7013d 0x79c31085c1044a) (w 0x1a022f3c34f069a 0xbec02288dd8432 0xe2c14948df85fa 0x123c49a8a0c8527)))) (q (q (q (w 0x94c12b87a691e3 0x1204289828684af 0x3f607e82e3090a 0x234a143c3410ff5) (w 0x452171c8591406 0x1f2a151c1190546 0x260c43481231342 0x20c6418815e8a27)) (q (w 0x214a47cc3170f9d 0x25a40c348ff952e 0x247612c83c4830f 0x5e63fd81790fb5) (w 0x24a61df83c30a8d 0x7b60f681e30a11 0x142649583cf1505 0x11042e482bb0c21))) (q (q (w 0xec449683ef0bca 0x30e27a80c28577 0xfbe21e89b11391 0x21b20fbcb8903ed) (w 0x21624b4c86f09da 0x123c36148f791ee 0x906120870492df 0x1c121f4c6d707d1)) (q (w 0xed432249778106 0x260e1ff895492f3 0x1bce3bd8ba90de5 0x22824c4c131094d) (w 0x13f445688c10b72 0x29143fc45b98a06 0x1c12450c7f70fe6 0x85438248c18c8a))))) (q (q (q (q (w 0xed4027855a842b 0x30405e8a269337 0x17c0278058817b 0x16603d80550756) (w 0x2a5420185930155 0x2d942ff84ca80bf 0x19c0c949a1870a 0xb6430d49a586ca)) (q (w 0x213441542d785ae 0x2bc157861b90aa 0x18a4125828b034a 0x2a541c2846b06d2) (w 0x22c2e4428b8632 0x73c4b3408b8392 0x111452a816b14be 0x245448980d682d7))) (q (q (w 0x12040b786108393 0x73e1b1843d0bca 0x1f142d5823b0425 0x105c50e83a90aee) (w 0x1f1629c87048427 0x11f22c2c7af0b09 0x5bc309471f8e3e 0xd9e1b3836282df)) (q (w 0x20ae23e850f0269 0x11f4415850f0505 0x24562b080aa9057 0x58c0af806b0711) (w 0x6940d48548934f 0xa619c8028935f 0x129a396c0b90e59 0x1bbc09586290162)))) (q (q (q (w 0x24341f244a78a96 0x5821f2c4b10722 0xf961f2811d1076 0x37431482f30569) (w 0x2112486c5190d36 0x101420140298052 0x10bc0728164908b 0x10be48188e882cb)) (q (w 0x23a64eb82d10709 0xe2c24a8299123d 0xd343c686050442 0x139c354853b11f6) (w 0x1b2c24a8b649207 0x91c208840d0366 0x139c35485b3149e 0xffe1ff88508823))) (q (q (w 0xec41bd808d07f1 0xdee18883fe811b 0x18a41c282f309c9 0x119423085c887ff) (w 0xf8e41b83e2923f 0x20de12781811529 0x208a4d8c68105fd 0x268a3aac06f0eaa)) (q (w 0x207c014482384b6 0x1bfe37f8028903f 0xa24d1c55f0155 0x1bc42745238a46) (w 0x1bc44d49b38f0e 0x1c6c11149b58f36 0x172e2e58028937b 0xc6e18d826905f9)))))) (q (q (q (q (q (w 0x1cba1b8c3710051 0x2706438893702f2 0xda409e87611629 0x261c0e449c389ce) (w 0x61412b49878462 0x23ce17288f284af 0x271640089470fd5 0x136a196c32d0b39)) (q (w 0x4ac0b249cb844a 0x21c456f886c82cb 0x9b416488de939b 0x13d404f49cf83ce) (w 0x1116222802893ab 0xa213ec27d0051 0x13d401445c98b92 0x13ee2d884fa89eb))) (q (q (w 0xa2229c5b108a5 0x10f401445e38bc6 0x11062208028887b 0xa2221c4430051) (w 0x1124014444b8896 0x17962f280288893 0x13e24eeca2f0051 0x16c451f44f98b62)) (q (w 0x279652c802893c3 0xa24f3cb090051 0x16c45bc4437886e 0x1ca6394802893e3) (w 0xa247ec8fd0051 0x16c45ed49c99392 0x238e471802893ef 0xa22eac5d50051)))) (q (q (q (w 0x1b2401447698ed2 0x267e4cf80288d93 0xa2381c7030051 0x248c0144935926a) (w 0x212642480289247 0xa2161c2c30051 0x258401444e989d2 0x27ee52a802892c3)) (q (w 0xa233ac6750051 0x158c014426584ca 0x197632e80288ac7 0xa2500ca750051) (w 0x16c42fa42818502 0x6be0d780288beb 0xa2010c0210051 0x19440144135826a))) (q (q (w 0x6362d8818c8ca3 0x2f3a117c5b1045d 0x113c0144a038b62 0xcae2d8832a889f) (w 0xa208fc11f0051 0x26ac01445c58b8a 0x118e2d884629357 0xa2419c8330051)) (q (w 0xd6c014467d8cfa 0xd7e1af802886b7 0xa20c3c1870051 0x16c4453409f813e) (w 0x23c64788028914f 0xa21dbc3b70051 0xa0c01442bb8576 0xa9e15380288507))))) (q (q (q (q (w 0xa2061c0c30051 0x22c014416b82d6 0xd9e1b380288117 0xa22d8c5b10b71) (w 0xfbc014416f82de 0x16e6586802887df 0xa2509cb070051 0x247c014482b9056)) (q (w 0x73e0e78028923f 0xa24c3c9870051 0x275401444a98952 0xbe410c834e8053) (w 0xb241578633062a 0xbe632186b3059a 0x242a4eac93710e1 0xb3c1c2490b89da))) (q (q (w 0x1aa44c0895a942f 0x15b42768a08943b 0x28be24788b69413 0x21b2518c3190c39) (w 0x1ce251ec86f04f2 0x19c3b34a3f8a42 0x28de2078a368ecf 0x290e438879f10c9)) (q (w 0x146a526c26d09c9 0x216a0e8c37f03a2 0x262c29d437f8f3e 0x10c499451b8662) (w 0x4de32081369317 0x4dc3f487a90f59 0x4dc15f88608c83 0x265c30e42bf9096)))) (q (q (q (w 0xf640284a558d56 0x5c65a2817094b3 0x1faa52ec7e70611 0xe12531c9ad0206) (w 0x29963e78865062e 0x1d2c39087f10fa1 0xb24166866f0c76 0x1ac44ae848a8cdf)) (q (w 0x1814356834c8e97 0x5c420146ad85a2 0x1ebc2c185ab07f6 0x1fc616386748b07) (w 0x119c08b80391545 0xad44fa82b28073 0x214c22f87e893eb 0x60c0094a679096))) (q (q (w 0x60e5a28b108027 0x27ea534c48f0ef9 0x148e2ea8523017e 0x11144f28a5f06c5) (w 0x52c49a86c88bab 0x1fa22eac5d50a46 0x1b9c0a383fb09a2 0x289c05e811d1012)) (q (w 0x111409b86d509ee 0x27ec06c89350baa 0x175427a854e8d93 0x187a373c4450d92) (w 0x14f2537c663132e 0x1b143f4885b02d6 0x1dac498895d09c2 0x4dc30f87970eda))))))) (q (q (q (q (q (q (w 0x1b2442789fb01b2 0x21845d487c9063e 0x14f45b2416b9422 0x5bc13180a90fd2) (w 0x212c0b585cd0b92 0x4dc426880710aa 0x1f2428789fb088a 0x13dc50888611752)) (q (w 0x1b437388e30baa 0x101409b840280db 0x18044c681608153 0x16bc31c86db00e2) (w 0x39407586c11332 0xf409b863e82d7 0x12cc1b1431f80da 0x1c0a259c4f51712))) (q (q (w 0x28042e686030a3e 0x263c47d830d084a 0x264c18f86fd0e02 0xf427a8b3910be) (w 0x5aa186c3d900da 0x264c4b789ef07fa 0x2134403885510be 0x1b401e84a1026e)) (q (w 0x2120b5c54b12ba 0x5ac1af85e509d6 0x14ec51984550882 0x10744d983e6810b) (w 0x147c2d283d907f6 0x2e242bb84eb0a0e 0x1b5c519808506c6 0xc3442b854b0a76)))) (q (q (q (w 0x21642580a910b6 0x11bc42d81370f3d 0x2a6042806d007a 0xa7c004890f0a2d) (w 0x11044e48a0109d2 0x7cc0548b8906c6 0x215c27a881f11fa 0xf4042836506d6)) (q (w 0xdfc427408580da 0xb943d240a9826e 0x40c4ef8acc82d7 0xa7e246877483e7) (w 0x150a186c2ed0a75 0xa940e4431f9352 0x96412a861515e6 0xdfe168834c84ab))) (q (q (w 0xd2e28c86b30695 0xdfa1f3c9271451 0x1584504441d8f32 0x14a629486048a2f) (w 0xa3a29ec95f06a1 0x100a2d2c2d1091e 0x93c2cd45d5946e 0x24bc1f9459b8826)) (q (w 0x4c449d43f380f6 0x11342a546018ec6 0x18061c88600889b 0xfe2364c8ab11c1) (w 0x424013802f095a 0x3045758b6d0182 0x3044978210805f 0x846017843d08f6))))) (q (q (q (q (w 0x4c19c87ad1019 0x3640478089102e 0x3ec10887050182 0x1c44406408f805e) (w 0x1a9c40b80130f5a 0x3ec04783f9076a 0xbc23d80c101b2 0x644201408f8422)) (q (w 0xbc34383fb0422 0x3045b6808f020e 0x41e4bc8704811f 0x23c108c46113e1) (w 0x1572047c02f08f6 0x9c08381ad0362 0x30404789fd0762 0x58a047c02f08f6))) (q (q (w 0x19c01386a71636 0x199c1fc80c101b2 0x2304017847b0a96 0x218a083c02f08f6) (w 0x12b408343b58672 0x1a9c0138742820f 0xbc083847b0182 0xe441fc4027811e)) (q (w 0x1fcc23d842508e6 0xbc083854b0dde 0x842013c02712b2 0x846083802f08f6) (w 0x19c1fb83fb0915 0x36427384c10dfa 0x122e017847b004e 0xc241f983ab06c5)))) (q (q (q (w 0xbc23d8211087a 0x3ec0c842118916 0x19c3a140138026 0x30406c80130982) (w 0x9c047810708f6 0x1d0a009c02f0422 0x84400987050106 0xbc23d808f020e)) (q (w 0x4cc2e440138fce 0x119c08880d10bf2 0x114c010402782ae 0x18242e786c8805f) (w 0xc2c0fb408f8c0a 0x41e1e68a9281a3 0x115c05a8ab10871 0x1cc1b58941089a))) (q (q (w 0x2d62608629007e 0x44643d80ed0f1d 0x4ce36a801302cd 0x1c94472836d1299) (w 0xd4c2a585430dae 0xfa20b3c54106aa 0xd043f6854b00de 0x96c3c5835506a6)) (q (w 0x59e43c870502ce 0xd320c8c3410fd9 0x3cc0c284f305e6 0xb4430a888883ef) (w 0x24c434d81f7058e 0x3b434686e90d66 0x218c3f387ed03ef 0x4cc43d42118e22)))))) (q (q (q (q (q (w 0xed20b3c1670422 0x1a34374893109c2 0xb244d8421181da 0x294c14b8317048e) (w 0x198434f86a90316 0x218c09089010cc6 0x21fc03781770672 0x173c50040038006)) (q (w 0x222c356843b0b9a 0x2144444851f04fe 0x220c54185ad0b56 0x364268417782ce) (w 0xfec511843b0902 0x96c0bd831702ee 0x1f3419c88630242 0x5dc09e887c82ef))) (q (q (w 0xd5c19c88630242 0x59c3e680030f16 0x1f340bd821110f6 0xc740ff833a8007) (w 0x148c1b1887d0632 0x218c1ab84f50586 0x273c5f341778672 0x190c0c5c31917c6)) (q (w 0x9b42df87470d66 0xd5c43f835902ee 0x220c19c88630556 0x9141bd417782ce) (w 0x846168835106fe 0xc0bb8b451115 0xd5c1ac8a0e8007 0x222213fc86302ef)))) (q (q (q (w 0x222c51188431506 0x9fc27a84b313ca 0xce4431837510fa 0x24c43a0878b04b6) (w 0x1ba4371806f0d66 0x21ec076868d0326 0xd5c1a981850006 0x21ea001c1671106)) (q (w 0xc43c813303ee 0xd544c44003876a 0x1c74491406f86ae 0x20d20b3c4f51712) (w 0xd0441a40038006 0xe00187ed0327 0x7de1d886f30e6d 0xa5c43e8ba90f99))) (q (q (w 0x146437786b300de 0x218c1a087ed0a96 0x1bc0c8427f8672 0x5de18681768677) (w 0x9fc41a436d90c6 0xdee2f2861084ff 0x141a1d5c3391069 0x222429d8a33148e)) (q (w 0x22041ac835305a2 0xe13f82c70006 0x11c213fc1850fd9 0x5343e6805502f6) (w 0x27ec51380bd1752 0x1ba02ac159088a 0x1540a6c87d063e 0x15641a833910c6))))) (q (q (q (q (w 0x532037c6ef00dd 0x13dc1d588630a46 0x20d40c882ab00aa 0x1fb4076844c80ab) (w 0xd4c02a887b0326 0xeac1b6405586ae 0x64202ac055029b 0x2ac44541118222)) (q (w 0x222428f858f1356 0x258c56f850711ca 0xd4c29d856d1466 0x15443c835906aa) (w 0xc442888102ee 0x15641a833910c6 0x30e061844b144d 0x1fb414b84bb0f99))) (q (q (w 0x5de41a82d10682 0x9fc39785930805 0x222442483410622 0x1c9c4a6855f02ee) (w 0x218c28c856d0d66 0xc44288350756 0x218c03787ec82ef 0x1be19c83410a96)) (q (w 0xcec43e85230221 0x13d42a586ef05aa 0x1540a6833910c6 0x21f202ac2ab106a) (w 0x2a04445817700de 0x154441856d0e4e 0x22141ac8355029a 0x148a001c8350006)))) (q (q (q (w 0x213202ac4f50672 0xe41a8003067a 0xd7a037c44106bd 0x4bc0b041118886) (w 0x2cfc272414d80e2 0x288c2d5417788a2 0x57c477834c8323 0x93c0c088108327)) (q (w 0x141c19785be8303 0xc7e394836284ff 0x1b3a197c3b113b9 0x175219dc1950a7a) (w 0xf21a4c0030692 0xd4e1b2837905d6 0x10da1aac4f50059 0x13d4006844907de))) (q (q (w 0xd662dc836286af 0xd6418e820f0e09 0x6ec3fe435f89ea 0x20cc13e823f03ae) (w 0xa0c140882b0b96 0xd541af81ad0892 0x6ee27a8359063a 0xfc095801d166d)) (q (w 0x1304314844d091a 0x75e001842d0a36 0x149c28383870c05 0x186199806084fb) (w 0x68c0d48aa51031 0xa0e24783348503 0x57a18ec42113c1 0x11ca199c2b50cca))))))))) (q (q (q (q (q (q (q (q (w 0x2db442d433588ae 0xd7e4ea838486ab 0x8640f38aad1201 0xd7c4e0866704d2) (w 0x152c314836908d6 0x21c43fd88bf1042 0xc0bc89d50fb6 0xde6076862886db)) (q (w 0x18a41af82af06d1 0xcf442d89d510e2 0x1fec0a4811d0e0a 0x5160a2814102f2) (w 0x1fea0a4c7e70ff5 0x1c742e4435f82fe 0x51452f89fb017e 0x2ea41e540bf8896))) (q (q (w 0x1fec07687fb0c52 0x216c05f88a50fce 0xe1e0c287fa817f 0x2db405f83ab8fce) (w 0xf7c36140bf8e22 0x5e42a843b58f6e 0x1fec1318ba90fb6 0x5e450888da82f3)) (q (w 0x21c41a087fb01da 0x22945b6870510b6 0x2400683ed0902 0x71c31b4009818e) (w 0x3b407982b9052a 0xf2c1b640c78006 0xb1c08b87b882f3 0x1304272817306be)))) (q (q (q (w 0x12b422e42638ff6 0x98a1afc14500ce 0x2ec05f887104da 0xcf442d80ed06be) (w 0x229406083410ff6 0x2ee3828339088e 0x3063bd89a514b5 0x1302131c69f0a85)) (q (w 0x1a5415c801b030a 0xb2431983890a76 0x1fec45f8821059a 0x9b4526800310e2) (w 0x21c451388cf0402 0x36413182fd05f6 0xc643f380bf04da 0x51405d84bb11b6))) (q (q (w 0x5f4475426390e2 0x33c3dc82cf01ba 0x21c405f82630192 0x236c00487e70ff6) (w 0x5e40a280bb0976 0xd5405f80a70fce 0x32607a84808177 0x2ee38283390175)) (q (w 0x100a004c7110011 0xed431c893f07fa 0x18a4260812d00e6 0x29c0c2817d8006) (w 0x2ec44b88bf1042 0x2294076871110e2 0x25cc4b542638ff6 0x98c1aa434195ae))))) (q (q (q (q (w 0x34080848084c7 0x1f6a080c263088e 0x1ee40ba83559752 0x216c2a586670ff6) (w 0x221c067817882eb 0x514053810102ea 0x2405f871110e2 0x263f38263088e)) (q (w 0x2f8a05fca1d1035 0x3d41b841018e96 0x16841368332828b 0x3b40c9417590e2) (w 0x22920bcc85b107e 0xf8442d818506f2 0xe5a131c7e70ff6 0x13cc1afc6610dfa))) (q (q (w 0xd7e1af815e86db 0x1dba1b8c0c90f71 0x198c2f689a9077e 0x126c0af883109a2) (w 0x3d43dc817f092e 0x22fc053848101b2 0x11a43f387fb1166 0x57e00482630892)) (q (w 0xdc40bf80dd06bd 0x216c131844902be 0x57e3f387fb07c2 0x18da002c0030009) (w 0xc31c417f8006 0xd7e00186ca84c7 0x1b021b8c0031331 0xc33843bf8006)))) (q (q (q (w 0xf86001862a87bf 0x17821f7c0030c5d 0xc15e43f38006 0x10860018622857b) (w 0x1a4221bc0030c59 0xc2e844398006 0x110e001847e887b 0x1aea225c0030b5d)) (q (w 0xc26a44538006 0x119e00184ae88af 0x4ea1c4c0030711 0xc545413b8006) (w 0x9de001827688e7 0xda23fc00314d9 0xc49240378006 0x125e00185728917))) (q (q (w 0x5a1d3c003074d 0xc11640178006 0x126e001849e845b 0x1ada24fc003127d) (w 0xc32544ad8006 0x13560018a36895f 0xb5a149c0030525 0xc4d342d78006)) (q (w 0x146e001890289c3 0x10ba208c0030821 0xc05a442f8006 0x2d64fc82b68007) (w 0x144a03fc33900fd 0xbc575451382b2 0x5ee0bd84ac805f 0x186a256c12108d5)))))) (q (q (q (q (q (w 0x9c43f48859026e 0xda43ac81a704d2 0x70c0ed8a3d03be 0x1cba138c365000e) (w 0x9c4293c243048a 0x47432284f90172 0x2c4419c8a111132 0xecc51a8b6d00a6)) (q (w 0x9c60a181470112 0x76c2c585a30485 0x247c14281bd037e 0xf3427b84c90ab6) (w 0x50c50882710a46 0xfd4006800700a6 0x2241d98a350672 0x2241d9845d16da))) (q (q (w 0x1c4c0188526837b 0x52c0a1889900a6 0xc4220835a8063 0x2db41fa8645169a) (w 0x1c04481bd0e6e 0x50c0a38b110766 0x1de1ec80768063 0x1dca018ca110061)) (q (w 0x67c01c87a904f6 0x19141b28a0b125a 0xecc04483f507f6 0x2c44003800d0212) (w 0x6f401e8031028e 0x1fe2006c14316da 0x1b241f389eb0326 0xf43b98993159e)))) (q (q (q (w 0x20943dd87fe8073 0x21641f388608213 0xe4084817901da 0x284444c800d007a) (w 0xfec32283650062 0x6f41d9808907ea 0x2c440a5811d16da 0x162a006c143028e)) (q (w 0x90c2d186ed1422 0x156c2b18669079e 0xfd4322800d0172 0x14c1d980890e6e) (w 0x22422e81bd000e 0x210c46940078766 0x3646a885910de 0x3040b683fb1075))) (q (q (w 0x1e00387048063 0x100414c82210df1 0x14343c68a151022 0xdc201cc18512de) (w 0x1b6439c405387c2 0x15dc4cd82128113 0xed426040b9882e 0xc9416c86328183)) (q (w 0x1aa42d9872f1022 0xe74040410989ce 0x18cc23382868103 0x208445f88710626) (w 0xbec02282fc8287 0xda41578628828f 0x2484176866e8297 0x14ec40884ed062a))))) (q (q (q (q (w 0x1c5454a872f0ada 0x5e641088bf119e 0x117c18a80410d01 0xb3413683690dca) (w 0xdbc1d341938592 0x117c354869b0406 0x67e27385190dca 0x208445f88c702f2)) (q (w 0x67c11641bd919e 0x22fc0de8133112e 0xe120cfc8cf1042 0x3a4459819f062a) (w 0x168452b8a0d02ea 0x18ca0cfc87104da 0x10b408941bd87c2 0x44e27584f5159a))) (q (q (w 0xe920dfc4f509d1 0x6143f5407d80fa 0x84e0c2880083b7 0x4da08dc2e70235) (w 0x17458d427196da 0x25f42f981c880bb 0x244c26c427b95e6 0x6b40868356850b)) (q (w 0x754109855f041e 0x3344ab85550aba 0x7562698add04f6 0x83c121851508f9) (w 0x118424080fb0372 0xa140ea875b00fa 0xc2456e84d304b6 0x6d410782428373)))) (q (q (q (w 0x14d40cb81d100fa 0x5cc0dc8035039a 0xc2412d8b1115ba 0x123c16384ce836b) (w 0x137c1098833116a 0x6d40e683c50a6a 0xd4069811b019a 0x2b7418482591622)) (q (w 0x1f8c4e541b582e6 0xd2c05583fd0bb6 0x129428682eb0632 0xb7c09b833903b6) (w 0x21040fe8213058e 0x123c0ef85410b1a 0xd4069811b019a 0x5cc56e82591622))) (q (q (w 0xc240418b1706d6 0x7ec0da8b1909be 0x2b7401a8ac903e2 0x6d60b983091622) (w 0x28c0dcc3fb0949 0x2c44069811b019a 0x5cc56e8309006a 0xee40da411b84b2)) (q (w 0x29404180791752 0xc2412c8b11006a 0x137c08d817315ba 0x3ec02e809a80f3) (w 0x1e40cb811500fa 0x2c4456e803501a6 0xd8c0b9830904b2 0x2b745888035014a))))))) (q (q (q (q (q (q (w 0x1760b982590612 0x1e617f897107ad 0x1dd203ec40507c9 0x59426e848d0912) (w 0x199c1b5830f085a 0x2962a586ef05aa 0x46e1b583e90a95 0x14ba0dac94310b5)) (q (w 0x1c8c14881cd871e 0x1aa437e834f06a2 0x18541528af283a3 0x7c602084ae83ab) (w 0x7ee50c895106fd 0xa4a0fec6f90c09 0x100c50a872f0cbe 0x98a107c5eb16ca))) (q (q (w 0x6421983bf073e 0x18a409e873d0ede 0x152c37781230dee 0x10c21981f88247) (w 0x1bbc407876f027a 0x97c54d41f98a96 0x584039820484b3 0x97e12a8704840b)) (q (w 0x1d8c03983ef01e1 0xdc2078c14d0b2e 0x5342338b65092a 0x812143c54b0cce) (w 0x152c37786670802 0xc540f082508523 0xdfc38a89450626 0x94e12983088527)))) (q (q (q (w 0xa8e07d80330545 0x1c12152c4471441 0xf4404d425384a6 0xcc56e409b8146) (w 0x2a019c7e714ba 0xa8c08c81f504a6 0x34c01583630136 0x2b7401980fb022a)) (q (w 0x1f9c0b983091622 0xae5d48b108017 0xce58884bb0425 0xfd2015c7e70055) (w 0xc6437a409b925e 0x1d641a38a4c8147 0x173c39f85bc81a7 0x12040dd842504da))) (q (q (w 0x28c0df41158632 0x2b7408a80f508f6 0x1f9c109813703b6 0x4561e6841e8147) (w 0x3d423d81bf13ee 0xe0c5b680a3019a 0x4663f38add0016 0x12040dd8a030229)) (q (w 0xe0c05180cd0232 0x28e3f38b6d0016 0xfec05183e316c1 0x1f9c58b802b16be) (w 0x11f2051c17106ca 0x364526411588c2 0x28c017847c8233 0xbe05181150056))))) (q (q (q (q (w 0x28c01780f50909 0x84a017c7e715ba 0x1e3424c848b168a 0x3345b688250a42) (w 0x6143f187f51622 0x132a051cb19070e 0x84c08ac31915f6 0x4cc5af80a3060e)) (q (w 0xc240ed841b125e 0xbe01787e70056 0xd8a051c07f0e09 0x2843ad81bf80c6) (w 0x5cc02782391636 0xc240418b110016 0x112402c8b1a809f 0x13b4161813506c6))) (q (q (w 0x16642af855716c2 0xcf40278243048a 0x26dc56f81c309d6 0xd9403f83870a42) (w 0x1cd4005808307ee 0xc2429d8a3309ce 0x1f9c58c80cd005e 0x13e3f38add0e0a)) (q (w 0xebc58d89bb0e31 0x157c2aa80990aae 0x5cc48c82c7021a 0x2c4427c88d10016) (w 0x2c6401584e70ea6 0x1f9c06685cf009e 0x1fc51d838680ff 0x84c086855f005e)))) (q (q (q (w 0x9c203fc7e7019a 0x13b42dd809984da 0x173c2a1874116c2 0x2c64109807f019a) (w 0x1f9c0c187e703b6 0x13e015804f0042 0x29241c385cd0f05 0x3c5a28a410426)) (q (w 0xc0c04e8b61006a 0x2c4456e817300f6 0x51458d400f8612 0x2c01084a9001e) (w 0xb94008407b95ba 0x33c3ad81170a62 0x23cc1b1407f81ea 0x1fc58d800f00b2))) (q (q (w 0x2c5a2818d14e6 0x5cc56e83091622 0xbc01581e500f6 0x2d82007c04f0fce) (w 0x44115838d0ab6 0x109406281570542 0x65c2408117006a 0x2d7c06780f502e6)) (q (w 0x4cc3f38b170056 0xd8c03183d30792 0x1f9c184800f0eb6 0x4da008c7e71622) (w 0xbe38980fd0eb2 0xbc06680990581 0x76c18c8b5f0262 0x4cc0108b450426)))))) (q (q (q (q (q (w 0x1f9c588800f0056 0x175c1268680805f 0xf9c1968779043e 0x4dc13680ab0996) (w 0xc64389851f01fa 0x27dc1c381c10fea 0xc6401786f5019a 0x2c6c01d8b5f03b6)) (q (w 0x2d14109800b0022 0x3c01581330042 0x1c12005c7e71622 0x2c56e400f84ae) (w 0x1082005c7110fce 0x26842e0840108b6 0x100c3bb861f1386 0x150c4cb873d0632))) (q (q (w 0x1b1a008c4e70d52 0x17644ed844306be 0xbc20784a4805f 0x1d4c16982cb0c06) (w 0x139c3c689970e6a 0x2d82017c48f0a86 0x2e8c09e40358fce 0x5fc06d404f8c52)) (q (w 0x1eb4162828680b3 0x127a03dc4e70dfa 0x1cc225407f84c6 0x27606c89fa8133) (w 0x31636183050f19 0x147c2ca85ad119d 0x33e1fd82450c0a 0x36431385811459)))) (q (q (q (w 0x228c28c869b056e 0x173c46a85cd091e 0x146c206825081b7 0xd2446780db03c2) (w 0x100c06785fd0ba6 0xb8c1c283110442 0xaac45e881d092a 0x17ec27387530d52)) (q (w 0x6c00e8278819f 0x114023810481b7 0x3f613682b8808b 0x45e072846f07e5) (w 0x22ba09ac2330e09 0x285a09ec8150006 0xfec55541978632 0x7d618a834e83cb))) (q (q (w 0x21a2022c04502c1 0x4bc00b421f91da 0x24c432a82cf14c2 0x212c405886b0d66) (w 0x37c1988ae70dd2 0x199c35480168457 0x1a644c0812d0ca6 0xb3c136895b0666)) (q (w 0x2054456885310d2 0x19ea00bc0df0456 0x21a206fc1cb02fe 0x273a115c26d085a) (w 0x8e64ad8233868a 0x101c541825b0efd 0x90e3f783fb0382 0x208a12bc2e5153d))))) (q (q (q (q (w 0x3b407e42a38a66 0x3b411c822c81fb 0x209414787fa8583 0x1b3c25742c38ffe) (w 0x39407582628597 0x2d940eb873d093e 0x28bc23687fe85a7 0xb7e506848f10ce)) (q (w 0x62a171c3e10e35 0x150c34f84e70d52 0x21841ba88768317 0xbae19c82e59172) (w 0x23fc169898b08bd 0x2c842a586ef1096 0xb4e21685430e82 0x2c8416980ed03ad))) (q (q (w 0x10b42a187410b62 0x13cc44642d3807a 0x212c0bd87c885ff 0x3b444f8855100e) (w 0xc0e2898a0d0c52 0x1072182c48f16c9 0x1484017430f8632 0xcb648a8212805f)) (q (w 0x100a198c05f1001 0x96c0c843399236 0x1ffc263879a86af 0x245442d435b90ea) (w 0x213a1b8c84b10b2 0x27d2042c0ed010a 0x45c24f43758cee 0xe365a98800822f)))) (q (q (q (w 0xe9627882630e19 0x212c3e4817b10a5 0x1dba0bdc855100e 0x199c0b0840307ba) (w 0x150c2a589a9075f 0x144c0ac8b110767 0x1acc18b837e876b 0x146443488b70fa6)) (q (w 0x564588817b076a 0x1cc02943b596da 0xa1c06284c1092a 0x21d440889ef048a) (w 0xb14435880b067e 0x2574098812b11fe 0x14e2a58667029a 0x21d442589ef050d))) (q (q (w 0x152c4ae82c510d6 0xebe1d7854a850f 0x7f21dcc26d0525 0x14c1d741fd864a) (w 0x1c142a189a9067a 0x1dbc1ee84a480a7 0x4c409b80ed122e 0x56406685431352)) (q (w 0x1c1419e800b09be 0x14e0ac805303b6 0xb8209bcb450769 0x146418c86b306fe) (w 0x21a445b81371172 0x14e0ac805316be 0x217c47083191431 0xb8642a88dc826f)))))))) (q (q (q (q (q (q (q (w 0x28321dac31903f5 0xf1606c80ed0376 0xf3e44d8211109d 0xf3c1e8c13305a5) (w 0x146435980530a0a 0x80c1d343cf96da 0x40c074831503c2 0x117c0fd87150dca)) (q (w 0x22544278ab70f5a 0x203c43283c71136 0x146434d81591122 0xf8e28283d087af) (w 0x14c5b683cf07ae 0xf960998a0c879f 0x226c42788431139 0x133c43b43e990ca))) (q (q (w 0xfa21f9c875067e 0x2db428c86b307a2 0xf3e0298505079e 0x43c527831500ad) (w 0x299202bc3e102fe 0x14c5b68ab7168a 0x1ac1468276821f 0x130431484e500d2)) (q (w 0x2d1418143d1870a 0x43e0878b6d0266 0xc645b68ab70709 0x43c0298865113a) (w 0xfde43383968607 0x18d2181c1330605 0xd44079865703d6 0x1acc34d88fb064a)))) (q (q (q (w 0x1c0420e812b0bb6 0xfdc1b682ef0e0e 0x202c4358a0d10ce 0x21dc425833f10ea) (w 0xbbe5b6810f079e 0xbbc1b6c46d1419 0x4cc44f42ef8606 0x4cc1878a0c8607)) (q (w 0x2db4429810f1172 0xbbc4478869116e 0x56458b410f80a6 0x66e1c8819a85df) (w 0xc2402980a305dd 0xd22029c10f02b2 0xa1c1c284e504ce 0xcfc43884950e2a))) (q (q (w 0x290c43288751096 0x18ca087c86b1016 0x10412682ef88ce 0x117c3d683150626) (w 0x9b41b485e9045a 0x230c414885f11b2 0x12645b2430f8262 0x4c41d9407b80f6)) (q (w 0x23e45a2889c8767 0x226c42781fb076a 0x2db408781310766 0x2114459410f80a6) (w 0x14c08783cf911e 0xfde37a8860821f 0xff612784130955 0xa3a20dc13310cd))))) (q (q (q (q (w 0xf8a20ec875067e 0xf8e5b6810f07b2 0xf9220dc41b0839 0x22dc45988530b4a) (w 0x2db4087805307c6 0x3b41f2410f830a 0xf9603d885a87c7 0x2084438889716da)) (q (w 0x14c46c88b3117e 0x10140e8859c883f 0x24604883be83a3 0x12ba219c845083d) (w 0x17b4377889509ae 0x60400c83c501c6 0x117c3d6873d0a96 0x1254432880f1122))) (q (q (w 0x2adc2d2828f0932 0x10cc1e3889b109e 0x43c20f8b6d02b2 0x21c2087c053079e) (w 0x2db408780530836 0x43c099836c80a7 0x1694506405380a6 0xb4418183fe878b)) (q (w 0x14c43488b710a6 0x14e0c2810f16da 0x43e43b88990de9 0xc0e3c4880510c9) (w 0x204455b880513d9 0x15d44ff824516da 0x16a20dc053096e 0x2541628647043a)))) (q (q (q (w 0x193c4ae846705f6 0x1abc358812d0d3a 0x2f9c1ad818f0d52 0x9b420386d30632) (w 0x217c3cd89b511c2 0x218202dc1591052 0x16c04aca950e2a 0x16c04a889a80b7)) (q (w 0x63e23384e080b7 0xb2435086330cce 0x87612582470466 0x23ac4a980e900b1) (w 0xd6c0968129043a 0x26d4470826d048e 0x230c414885f0f36 0x1b5c3aa421d82b2))) (q (q (w 0xd6e28c854b1262 0x19ec27789df13e9 0x12042238974883f 0x107c0bf803b16de) (w 0x283406c80e301d2 0x91c12584bf0986 0x23143ce826d05a2 0x92e2828861105a)) (q (w 0x29bc4808ba90f91 0xc0c18c8b6d00a6 0xb444ec44338b9e 0x92c18c85cf0866) (w 0x106c02d821d00a6 0x92e2a08b6d0606 0xb441da815d11d5 0x56412589b30fba)))))) (q (q (q (q (q (w 0xc0c20d805b043a 0x227202dc54116da 0x2244427821d8316 0xc0c5b6854100b6) (w 0x173c4ec405b8836 0x1c5443a424b8632 0x126419181fc8607 0x139c1f983850ea6)) (q (w 0x21dc2e7833f1016 0x212c508830310ea 0x2db42c680530a0a 0x230c2a0818a83fb) (w 0xe6a181c85f11c2 0x171a1cdc6ab132e 0x2f8c0f38251044a 0x173c1cd85b317ce))) (q (q (w 0x215440388610632 0x25ac5d487e08737 0x9b41a886a90d3a 0x1a6c28c43b585a2) (w 0xc4c12881e10206 0xb44049858d062a 0x107a20dc8c5105a 0x7c0f0821902fe)) (q (w 0x1a744a2895b05f6 0x106c1bf86a91302 0x1504282812d0252 0x231441682d104da) (w 0x229c03880588837 0x1a4c333869f02c2 0x9440f081030d32 0xc5418980e301d2)))) (q (q (q (w 0xed420d81fb0666 0x16342a0882d118a 0x92c168826d0126 0x2844181839b05a2) (w 0x2db402d809303fa 0x276202dc0530b1a 0x8bc44e83038632 0x7f4508805b156e)) (q (w 0x219202dc05316da 0x16c0fec871108a 0x74639a81d0845f 0x8cc33983130709) (w 0x92412686430e82 0x9b411685190a86 0x230c414885f11b2 0x56425d83ca8667))) (q (q (w 0x7ec25d89368737 0xccc029885b0736 0x211428285410c2e 0xcce117805b16da) (w 0x1a744b584bb0f9d 0x12ec47c439b84da 0x213c1cd86a906fe 0xccc44d8705067a)) (q (w 0x2382199c22f00a6 0xe6e461885f0316 0xe6c41f824b11b5 0xb5c430424b8a82) (w 0xed616885ff100e 0x20b4462831306e9 0xafc5f1838504da 0x1a6c124824d076a))))) (q (q (q (q (w 0x126424a86a90ec2 0x1e7c2738519012a 0x14145b6839b0496 0xccc117805b0a82) (w 0xcf40c5884e80b7 0x16c448889d0e0a 0x16e11785410666 0xc54189824d06e9)) (q (w 0x2db419f8038845f 0x16340b38a0d10ce 0x202c02d80530a0a 0x1543a8424b90ea) (w 0x21c42028705067a 0x15602d80530496 0x1bf422582c5093d 0x304273862900e6))) (q (q (w 0x230c414824b8982 0x30624780c08667 0x28345b680850666 0x15402d805302ce) (w 0x1c403983a68667 0x8b42608249049a 0x1aa40fa81d0876b 0x217c1da88d883a3)) (q (w 0x21406088c31052 0xccc5b68523141a 0x15402d84f500a6 0x2d9c3cc8be280ab) (w 0x12cc0b3889d141a 0x30644d886500a6 0x2db442785230789 0x15444d80c1112e)))) (q (q (q (w 0x156029805b09ea 0xc603384250061 0xd0402dcba90fbd 0x9b40998a0d01da) (w 0x2832060c87510be 0x7d60998167860a 0x302024c0490e09 0x14c02a8b6d03ea)) (q (w 0x27cc06181ac8183 0x30427a85630e5a 0x14c02a83b1000e 0x28440874055830a) (w 0xfdc09b40c190ea 0x190c41c81211432 0x284444c8519070a 0x3065b680530182))) (q (q (w 0x217c061c0ed0495 0xfa431f88c31052 0x43e27386a90dfa 0x6140298ba90181) (w 0xc1624f83968183 0x217c3ef826d12d5 0x101c1ad433390ea 0x20b446283b886b7)) (q (w 0x140455443b990c2 0x8bc1bf43c589fe 0xefc24a8396845f 0xbea1cbc2c513de) (w 0x1de441643bf8402 0x52c14b43cb834e 0x139c3548121062e 0x334029805b07ef))))))) (q (q (q (q (q (w 0x2db442f887502b2 0x3b44fd8a0c80b7 0x187c1e18420880f 0x1d8418c84030156) (w 0x2d94246848909ce 0xf0e07683ff0592 0x78434780b51289 0x257434a8251072e)) (q (w 0x14ec1ad83230442 0x21dc38a8a150bd6 0x202c435858d1422 0xe205ac84b10ca) (w 0xcfc05a8a0d10ce 0x16c282880b10ca 0x1634060805316da 0xb4404e83fe8073))) (q (q (w 0x3a40b140b580da 0xe405a81668837 0x14c060805b16da 0x28345b6810e8073) (w 0x107e5088052821f 0x21bc43b81dd10e1 0x2d408741dd90ca 0x304029841f03ba)) (q (w 0x15401c8b6d00b6 0x7d402d4039830a 0x18a201cc1850072 0x1a5a029c4c10132) (w 0x2cc257405b8106 0x8a44324083807e 0x23fc1d7409990d2 0x1bbc5b68853109e)))) (q (q (q (w 0xcf42fa40b58a96 0xc5c25640c189f2 0x86429f86e0821f 0x48414b831b021e) (w 0x139c35487c90da2 0x1464321854b0cce 0x201c42f8855109e 0x2d42718b6d0976)) (q (w 0x13e417440b58b1a 0x1f5403d410f8072 0xfdc47c81a50fa6 0x2641998a190dca) (w 0x152c37782ab0a26 0x1a9203dc5190c86 0x242c0a884e50432 0x25a4143871506fe))) (q (q (w 0x21d4437833f10da 0x21a4435880b10ca 0x28cc27386a90556 0xe42a187250a76) (w 0xa4a03dc07b029e 0x205445688b7100a 0x1a5427386a90766 0x223a04cc26d0a76)) (q (w 0x1ec04c81dd87ae 0xb141af407b8556 0x16ea04cc3210366 0x7d619485d3051a) (w 0x54411084950132 0x1c541bf89ef16ca 0x219443a886d12d2 0x1aa430b886b1016))))) (q (q (w 0xbb451984e70dfa 0x38c0de40998a76 0xc540e281c70102 0x251427683ff0626) (w 0x1f0c3ea883906fe 0xaac19987d70fb2 0x14ec34a84e70d52 0xfdc13685190c86)) (w 0x2641fb84bb0f9e 0x43c2a1872500f6 0x163430b8039016a 0x133))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2312449737668424247267662166745110),(2,1805962143481282566),(3,14698537099),(4,131956093378672),(5,1761313),(6,792357796619918102712984354848),(7,810745250310135841),(8,4612095889428147601434),(9,14161666199),(11,4422025862301046253849942012715033),(16,119861197521010),(18,1040418382992457758),(19,188591442872195216207427061292494920106301537737867378),(20,1121525515335147634),(21,1794081),(22,127008761372807),(23,309521583996816497658714054690),(24,39050514746358367654208947192691163167),(25,120407127457825),(26,15704342561),(27,4169414570652834480157),(28,136354945515551),(30,14362787926),(34,86442144147048117584379915),(36,127007486197895),(38,120410752016587),(39,968323949811458074),(40,139104932995150),(41,123615579906890551083130902),(42,1117021915707818015),(43,53171574250564517535711672885842100230),(44,32038157726939636452900870),(45,986404880519651473),(46,8892389085659046068257),(47,68727060520992),(48,76473265746556739791331473),(54,986406528108871734),(55,1121520566727778418),(59,1139547611097325726),(60,34759975013188160801030170),(61,337598992326523045656825698608656568025119),(62,66196436765362096076742670),(63,247614909666638241569009909766),(64,13355924648407215857675),(65,23575935203518019092471814),(66,4766908536861892264854642502131735),(67,113808983597131),(68,517972787999858726),(69,74961149299900563212877938),(70,8670956121173276352647),(71,931007081019790585770514645048),(72,2292159898610742275260147975987234),(74,9297978734806208741408),(75,12212194965348715659298),(76,626472622171477013421330006047),(77,954876934013198478),(78,120410952581143),(79,136904365744242),(81,16174932113),(82,2332732150294538076734308196016134),(84,1080977172481114166),(85,8389492795),(92,1085496716705767610),(93,1080984320984899696),(94,1058466322848080019),(95,34758794281953104350126102),(96,626472622171607642004545527923),(97,247614304908503979427350446111),(98,8892123343588780605472),(99,421969577030705656456758333513648002187274),(100,118211594100883),(101,9335174030106943537182),(102,136350046027809),(103,579392512634829878631049125920),(104,1085496717980836020),(105,4243016879569996300310),(107,1121528813870399654),(109,517972787932028935),(111,30829084315358019092299782),(120,389298149470488493894053819065873750753298),(121,11437373169657520209951),(123,13355960682153647882282),(124,108202661326179745518772275),(126,93695994163116321102151711),(127,1080983771161509969),(128,562993937846304800),(129,11437499272096421175334),(130,58830449360938),(131,1135039612953886925),(132,117270416733627991049125920),(134,68727597850732),(136,1121520566324584562),(137,4766938253766190357717882698653718),(138,9187559539070152171579),(139,55497297285360226941985524556241297431),(140,680106769611423799),(141,463918595677175822),(143,616562451916671906465533198450),(145,19109822904851270420577158891187724317),(146,916146359274931756155043266610),(147,3357640720776872411165),(153,15503909071),(154,136904701427881),(155,777502516148259315945191202842),(157,222846737750257574251306500102),(158,4665493985154719288114523450630166),(159,1612398074918617126),(161,39880612835046621321395870992745816074),(162,118207768846450),(163,1414163272303001611),(164,16107044894),(165,18136064266755552825303066),(166,10551947481160811274251),(168,13208413748962376736809),(169,3357667741823068790806),(170,1080977723579564174),(173,136904701190297),(175,1080944732324888602),(176,1288047087694594062),(177,1288047087694561294),(178,856757880895007686586643243027),(179,117660227412000),(180,11585325462549315379253),(181,75262495293066586417733690),(182,10551929453568162258958),(183,75264635327069211141005426),(184,2072609),(186,39881261899389527615064919489227513878),(187,9186996507748172447766),(188,4868357695575536308212293714706464),(189,8043618185734082969631),(190,2028456385810464504892163100950546),(191,1823976541990764550),(192,62126165319697),(193,16979836961),(195,1139547607003398258),(196,13651113095330338922551),(197,37783175091530654948974624),(198,1135044011403034739),(199,7890565455356656166736593024065546),(200,1085497266796888209),(201,19109802622441665846501988808920391706),(203,562982392705581081),(204,968323951623405599),(205,936862533691777099),(207,39881586497192807100286866479332458527),(213,103367400792108542871592982),(214,94018043199622),(215,74962293205176722878677106),(216,124804368777350),(217,14905419600110310195234),(218,8855274924974552252467),(219,95117554827398),(220,14026743895),(221,1058472920454709362),(222,247603725516224686323537100806),(223,116558769823885),(224,1080977170870444062),(228,9187564043223227007144),(229,1324114368224616454),(230,297137347494792792734781767714),(231,1121514518406971506),(232,8356649896469834601653363630424096),(233,3691380761),(234,136905372786869),(235,2332729671694228797331117286088726),(236,129207784661197),(237,102265185058849),(238,41210814492983770222041689563295121439),(242,72846488039968137544138784),(244,465522895143708307142464802077541291606022),(246,1612345298024603689),(247,132505111175335),(248,23575640055607891937320966),(249,284755831075917288663650066470),(250,4125806661889064227630887024434692113775738908),(251,581901339779394358797111902350),(252,4178461136601171623328002953306118),(253,36574249064727902658232346),(254,1080977172749303840),(258,470998318052152864109543248671212799516698),(259,911200040096166714917453103134),(260,15772000427),(261,2515308503280075520234416035397666),(262,12987588794061976715296),(263,30225359252794556111101978),(264,96723400707168341942788128),(265,138549069316129),(266,129207784562827),(270,5111677286176934997575028611407904),(271,539798076422185381665695858710),(273,891425031574052344718489354278),(275,500915584819723041118006952914951292125218),(277,65893319875754501448589363),(278,247611886318976968973818789919),(279,29233489526839273614888698357685578835960189435936),(280,1121528813870252205),(281,777461105199692869254003482673),(282,8744693534779314937998),(283,2332724718724998253256490438705158),(284,6369444173131509922946491580030998),(285,71335294263840300300902575),(288,1400975),(289,75264155594610461047922718),(293,247614304908503967882344128534),(296,277328793864097631546246447120),(297,97318390186017),(298,1121528813869998255),(299,9187293788211378331798),(300,1085494517749325969),(303,136905372786865),(305,1841990940500246534),(306,9335174026812368273522),(312,442401),(313,11289668611578937106450),(314,2312442299146564760276648040136722),(315,34456525915544701768908806),(316,517972787932479526),(317,9187564043225441599641),(318,113652235457531251960594505),(319,7505377983404543734616880419979314),(320,1612415116274950179),(321,1585333595127021600),(322,1058456975187476648),(323,41209840848156351547838317052777717783),(325,450647957179610338971116322833),(327,544997683224838176),(328,2332724719933850299384732802342938),(330,1819518574713471015),(331,1441184320109928477),(335,16617195866965004942089304557700136966),(337,9187564043225038971025),(338,8670956121173276205203),(339,4612199478816646881294),(340,14160715850),(349,75264524660120517112094834),(350,7707625170669437038700102599409736),(351,1135009372893020214),(352,3501638965414092419356260011880152476537847839),(353,74962256073004388922425374),(354,193519348719648),(357,7139687978509574490378925498253318),(361,36225803781362843976263949142540419103),(362,3514711),(363,7707625170971742303089255634116642),(365,1072108970797892674968132771862),(366,8892389109851388985494),(367,74961444560395731638886432),(368,450642212826580781818586660874),(369,1625818158386462726),(370,5801393134317497750423480742182943),(373,5801393134317350144945693674176543),(374,3449203),(375,2028377149487147582856308617043978),(378,132506990543021),(380,71952335094390630085134960507564015639),(383,470998320466051795553780915749505871372314),(385,563013729055604768),(386,15054128486197249015840),(387,1139547611030405333),(388,10604380193),(389,1085496717980852429),(390,371),(391,41210936098283714778547633101478297631),(398,76171514159220371703857267),(399,1139534964968751218),(405,8486484175187554713715),(406,9297870644020326653985),(407,8670956121173276180594),(408,9297870644017105207326),(409,777501304935043455967577399327),(410,1558295504822640714),(411,131955422773451),(412,1080950781651451934),(413,62126165458961),(415,1116994974383554617),(416,265739867886166038),(420,34155844131263923389603874),(421,4026990640),(425,69823103931107737904537631),(426,131956093091868),(427,1085497266796880017),(428,118211191423090),(429,968317352741691409),(430,12617969311018801094687),(431,1824012830304206920),(435,9187518998432873807986),(436,32989308665882),(438,7896044183110117752863),(439,792375319070627035314632597536),(440,8855491099960185692214),(441,12027664488512367419398),(442,51509653890049997393332488773183012898),(443,1058459725644046478),(444,391843406298734618),(445,136903493353586),(446,37783396492985339040170016),(447,1441218405239021600),(448,8523413693231168536710),(450,4026990624),(451,131951999451169),(452,14351832620417824284678),(454,76171477040524195503800350),(458,30225285546889652440727562),(459,15054128497742993547296),(461,623996739915803103572584259616),(464,12175256455500821782538),(465,12175328513094859710474),(466,34458297014635613919461382),(467,136122750940485778154724214206602305159174),(469,16107044897),(474,2292159897098957734867316498489366),(475,8670956121169920614514),(476,435612942355255766498880383385895665139728),(477,190229135450194),(479,11585037196439035723821),(480,13429788193594314154028),(481,309521281802183002012665511967),(482,202317723639887),(483,8043708259925788049435),(485,138542424866851),(487,1080983771161509920),(488,282267860447734166629275320337),(490,7932775541672294039566),(493,16712007737),(495,1769969634775760968),(496,1751918947952836614),(497,8523328109434951163927),(498,326701314635453922598103384828266613571615),(499,68727060914236),(500,792357796619792001923417751584),(501,114912791191696),(502,98416425255046),(503,1769933346462318598),(505,76171477058551791911370810),(507,265742616732360733),(510,1855549574513688593),(511,2176968032515577339926),(513,655392),(515,66195551488298987227963415),(516,1058472916629209118),(520,309521583517102044509360095249),(524,9298280541963685331113),(525,10551785325735635435527),(526,74960263824619689279438880),(528,36272091640008665385730100),(531,139104932528309),(532,9335174030110903369933),(535,2028461336663004930983957629059078),(538,12470404365078758055954),(539,55497419007053436558229603100800909382),(540,309519165997517732022256468002),(542,14942272545964605792262),(546,120410953375858),(548,118211661160562),(549,15089702383366206349318),(550,47834259308566),(551,8043744285425212391538),(552,63779392602162),(553,299613227610234533879222730786),(555,465561775529117575924051373723523234783266),(558,986402131404865678),(559,409860003831472142),(561,1135041810433212531),(563,14351814606019314769930),(565,32989308600346),(566,409875398806208543),(568,1712160),(569,7707625169460437423101978996252744),(570,1080977172481056822),(571,1540279456911376406),(572,62870636662092568835793031),(575,1825612476385536330874805383479311),(577,199018785882147),(579,136351656902713),(584,963872585039945786),(585,1558295503815794719),(587,2515296122368783587787465577086982),(589,297135835857889432578000748568),(590,1135043455740772441),(591,1837523629521952844),(594,8120885328),(595,409868250168680467),(596,136901345615986),(599,23575307942155871548686342),(608,17594266599438),(610,4612172457220426514492),(613,68727262109756),(614,1540278906819895321),(615,563016481593032760),(616,360305564456271894),(618,34155844131274918505881634),(619,12765628834200420605963),(621,277331515939561726010775109666),(623,14362001441),(626,30790016974870),(627,413),(632,194621209395299),(633,10551929453568162258970),(634,129208120270962),(635,15705358563),(636,15436898419),(637,15705333875),(644,1121528813870227632),(646,66528238829624),(649,981886983817388059),(651,4612203994514123972650),(652,432),(657,8338914727845095194738),(660,13872496542763081728041),(662,3948067152569081397327),(664,132505379643537),(668,1121528812326477993),(669,420),(671,10551893412126692425745),(673,416),(674,94904698711896048877920306),(677,428),(679,126458267320526),(690,118211392749703),(696,309519769796236659144075239438),(701,193519885656144),(703,8670987641972487217325),(705,16980517037),(706,132505379930285),(707,9335151511563211866284),(717,202317723697169),(719,8670902071378999722038),(720,8855419042361449373723),(722,544997683157721120),(728,1666451723256750181),(729,1441220608355901472),(731,1139547611030405324),(732,118211795402866),(736,1711543788650274848),(737,12618090908207934595091),(738,1139547610090717298),(741,124258908258418),(750,13724918087124272185396),(751,13724936103172250435636),(753,139104933027954),(754,136905641074802),(755,960756330244797695200460029984),(757,3506207),(763,30225396254380090508771338),(768,61356343022191452939870230),(773,936862535235526801),(775,1139547610493149365),(778,136905372786872),(780,1058459725644292241),(786,262473514573408822846990909450),(788,17594266632214),(792,12987588791862953426976),(793,14315123789751604543522),(794,2312442300355490579888528234397714),(797,15089887040847405711394),(798,75264229273503114548084790),(799,193522167373856),(800,64684246675877801239207990),(801,3547451),(806,12214255646),(808,9335174026808475754610),(811,1693419987324821559),(813,3318043),(814,9187537021625127215218),(819,3514655),(821,14499591230488700059682),(822,139104932503705),(823,33801217365467661710479232388333880489371964375074),(825,4125806661722910743014263376384913609589063714),(826,139104932528242),(830,623997044324487282061497999474),(831,63779392733266),(833,139102919049249),(834,1044962122311000233),(835,118211460325511),(836,3186995),(839,3350835),(842,3449143),(845,3547447),(846,3383611),(847,3416379),(849,12322934004626561294410),(857,3547457),(858,12064621012759039246370),(860,3219787),(862,3285329),(863,14429872275),(865,5906235424),(866,193521630437408),(868,1135043459901522009),(870,7584022607),(875,3514703),(878,544999334170386520),(882,517946396431958042),(885,9298240006267967594703),(886,129206173704365),(887,3514715),(888,2312474499490454489182211777249312),(893,1080944184179867760),(895,1139547608681250930),(897,8671014676764995207282),(898,174),(900,1116972981198831736),(903,2312442301262406305528384630046738),(904,187),(906,66524144861216),(907,563012083009732650),(911,9187577554025263587538),(913,1585329197147611168),(914,3416427),(916,1139534964968824946),(917,9335174029561348718773),(918,8670987648569691291822),(919,4026925088),(921,1657393389933256721),(923,8486466158039661658246),(925,3357640720225304567830),(926,50032946708506),(928,3416435),(929,8634058125027579117706),(939,139104932921525),(940,517946946456313882),(941,118211795427475),(942,9335137998015014060238),(943,111829918476942290041921591),(945,10551947470165694996502),(946,8671005662968670716111),(947,113812741693455),(948,1121530462801936498),(951,190221619118106),(952,1288079525166702606),(954,2028466290842674116885172300431366),(955,6107627552),(956,68723436568618),(957,1058466322848104590),(958,544997684231733304),(961,68727262290027),(962,819742001720664094),(966,66527433523256),(978,837768498281513018),(979,810742502202261534),(980,963870386419859479),(982,409860003831472150),(983,16174686381),(984,9298244509318241452204),(990,11437526317883373985814),(994,136905372598441),(995,1450155),(1000,921139219441970303187357696050),(1010,9298276032309361516649),(1011,159),(1016,139104931954745),(1025,96768433111182),(1028,819735405792378934),(1030,837749804301860922),(1032,3758489632),(1033,950361788171845811),(1035,981864992377716826),(1037,1441184320109936669),(1042,1116992773749678110),(1043,9335169526511208923344),(1047,1135006073687965820),(1051,563012079787958289),(1052,1116992773615460380),(1054,139103993348269),(1055,1117024661197946937),(1056,1139543212648366256),(1057,11806479223651947700256),(1058,7583948832),(1059,287),(1060,1139547610761625714),(1070,792356586586802898517040226336),(1081,62126433763345),(1100,138550948626493),(1103,8043744286519219970071),(1104,7505070978810781734718419558088734),(1107,94909974516707936260407322),(1108,9298240006262598221958),(1124,8486322015906839584791),(1131,1080966170586767418),(1135,6368939089060312379133258705018920),(1137,120410953269362),(1139,1504264403250921542),(1140,1012672735531866478068896120864),(1144,8080511648040630501465),(1146,86447346669393529881427990),(1147,8634112154473641828406),(1151,8043618185727237677083),(1154,9298240006267967209642),(1155,8486484160886587252763),(1156,1139547611097522389),(1158,18438295717155610491609113),(1159,1085496717980590253),(1160,9187564045425672847533),(1161,124806650757288),(1162,68727060914235),(1166,9335137998015349252265),(1172,1630361895557537869),(1173,1121528814205984944),(1174,132505379938511),(1175,116562259992721),(1176,3547423),(1177,12765664862997775466522),(1178,120410952753266),(1180,9335137963375833579550),(1182,1121498023584948377),(1186,1396182408629731366),(1187,1441220604195176496),(1188,8486430102296889712670),(1189,139104933028044),(1191,284753715308032908034016804895),(1194,1139543212648366288),(1195,1139543212648317130),(1197,11437499272096421175318),(1198,3514721),(1199,2892097),(1200,986406527370879090),(1202,16174686353),(1203,9187577559522016379086),(1204,8634112156672665083962),(1206,3383643),(1210,1134987379708313724),(1211,13892722831),(1213,98967590625448),(1215,1139543210634739888),(1216,3383607),(1217,1139543212648366268),(1218,2629943),(1219,9187564043225106022514),(1224,16980336852),(1225,1117010367546597430),(1226,75264524642109965081100456),(1230,8486488679886760837327),(1231,1139547610090455154),(1233,15905824827),(1237,139104932921458),(1238,11437373169657520111647),(1239,199018853261347),(1244,1441184869798633497),(1246,960749673774033640112840310822),(1247,8633787858466026315806),(1249,4612203982416341590042),(1250,96723363565939879458504734),(1251,126458267345102),(1253,277331515939561726011110653986),(1254,886437612163849164542370693178),(1256,1121528814272946385),(1257,1139547611097522380),(1259,15089999657227509891106),(1262,986406529451376754),(1264,1135044010866016371),(1265,1058470171944280203),(1266,124259512524914),(1267,9298276030116244635762),(1268,9298275992726473170974),(1271,1585333594590093344),(1272,981902930495455347),(1273,1040455772629491847),(1275,1135044011470151795),(1277,120410952876146),(1282,1139543212648317098),(1283,252569993078367505851036745734),(1284,517973337956999210),(1286,14362820694),(1288,2072795),(1289,1035946126091075698),(1290,4026990623),(1293,1085496717511073962),(1295,1585329197348552721),(1297,132505379938449),(1298,792729752825872427),(1299,1058466323049865370),(1300,1711436585461702716),(1301,14020966784797604536352),(1304,1711436585663037499),(1305,3449191),(1308,792729752825061391),(1311,108203325485551235583762470),(1314,111829881547431942942285874),(1316,136905574187238),(1317,1010267275345448851108805279782),(1319,1441218403963764753),(1320,16980213917),(1321,1441182120080048145),(1322,1445724207648178236),(1323,26296202859679909463449626),(1324,139104932995279),(1325,1058466322915647686),(1326,1179681),(1327,120410617782426),(1329,767579045237236939775961128998),(1330,7600896313666168094752),(1331,65893320177534707198853134),(1332,544997684231725112),(1333,563016477901586463),(1336,6107578442),(1341,138554371817644),(1344,13356005721448725102666),(1345,1121528813870252208),(1350,9187500967539139477657),(1354,68723436552224),(1358,1139539913509298381),(1364,1657386792527921231),(1371,1117005969499996217),(1375,9187239745015581425809),(1382,111829881506892948957519927),(1385,931005871798895159290219675704),(1386,708177872841491411418101317646),(1390,10604445729),(1391,13208413754460270772294),(1392,981883686357368922),(1393,136904701657257),(1399,9298140900131283918875),(1401,136905574195431),(1405,136905305669749),(1407,981871590654828571),(1409,1116994972370288672),(1416,10604478497),(1419,113260301500449),(1420,126454441230369),(1423,1139547059864403996),(1424,203417369329699),(1425,1085496716705276043),(1426,1666466560019808338),(1429,1035948325248606414),(1431,9150404802557564420126),(1436,9187564043226314358990),(1438,16711614581),(1439,16711065657),(1442,2072733),(1452,118210788769875),(1455,119857371365409),(1456,128653464518689),(1457,114852565058373784709718043),(1458,720928),(1462,183),(1474,63475173277808086433841299),(1476,1085496717980950733),(1492,1794205),(1495,136904768422005),(1513,1085496718383489169),(1521,1441220604195176480),(1523,1441220604195110944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d1443485130edd 0x212c10886a912da 0xec41c888750182 0x26401c84f912ae) (w 0x43e18b8126816b 0x214c0878b450f91 0xec41c88a0503fe 0x30606084f912ae)) (q (w 0x84445b810f0fbd 0x144c180869d0d52 0x2d4060826d168a 0x255c0ff83910762) (w 0x26401c84f9140a 0x21ac09187ca816b 0x7d2060c8691016 0x125424c80c1029e))) (q (q (w 0xdfc1228221018a 0x212c19f871502a2 0x202c435861716da 0x1acc4b4886d10de) (w 0xbb451988750a32 0x284401c80b50a76 0x151c25384968183 0x1eb422f8019020a)) (q (w 0xe3c234849a821f 0x115428382df085e 0xfec49683650d86 0xe441cf83f507f2) (w 0x645198725021e 0x14ec2a1873d00ce 0x4c422f87ad09da 0x20a445b88cb11a6)))) (q (q (q (w 0x163401c81591186 0x49e23883f48247 0x1cf4392810f0722 0x23dc53380670a86) (w 0x2db442988ff10b2 0x163430b803902b2 0x43e06080b50132 0x19c0faca250e09)) (q (w 0x4c422f82298dca 0x13b42fe827e8527 0x33c14988af024a 0x25140628a0d0386) (w 0xbb412280d901da 0x1c541ff86951466 0x48c168826d0a76 0x2d404c86170072))) (q (q (w 0x2c7a04cc0c1021e 0x12ec19940b58242 0x31631f8a0c8183 0xd2204cca110131) (w 0xdfc56984950ba6 0x212c19f841d0e2a 0x1aa43a98b6d021f 0x202c43a887109ce)) (q (w 0x48e04c803910d6 0x213a16fcb6d10bd 0x1bf404c8b6d0c62 0xc3c44d42e989ce) (w 0xf143194301916e 0x5641e385a10712 0x58451c86e4861f 0x68c00f81e1061e))))) (q (q (q (q (w 0xffc18983150386 0xb441bf8945048a 0x9b438283010e2a 0x1aa404c82e90556) (w 0x152c33384e70e6a 0x162174c53b0d2a 0x1d640718041062a 0x645b6885f0dca)) (q (w 0x22dc47a813108be 0x152c33381591052 0x1bbc02184928603 0x1ae41d140438a96) (w 0x12bc03a84a70c92 0xff400c8043061f 0x216c22f87ad0e7a 0x139c403885311fe))) (q (q (w 0xe2445686328087 0x8a40b0431b8262 0x68c00f81e10636 0xffc18983150386) (w 0xb441bf8945048a 0x2db4021826d0e2a 0x199c27386a90602 0xf6429d86950a96)) (q (w 0x48c2a0809905d2 0x10e0388160803f 0x281a091c24f0675 0x92412680e90626) (w 0x1c541da837f128a 0x22ec40c885704da 0x1a5427386a91126 0x284400f42298a76)))) (q (q (q (w 0x185c03d885a803f 0x774362801f0132 0x7c27386fd16da 0x21d4087887080f7) (w 0x1d4c354886b1016 0x294c1d3410f89ce 0x1b941008203095e 0x4c422f80e901c6)) (q (w 0x22dc46988f510be 0x1aa40ac88c31052 0x7762a5866709ce 0x67e41f819f10b5) (w 0xec1c884a7095d 0x19c1ec874307f2 0x299c56f80db06ca 0x215c403885311ee))) (q (q (w 0x14ec519815910b2 0x43c0ee819f07fa 0x139c03d83d916da 0xba604c8039003e) (w 0x1b940b08203095d 0x3a407180cf0636 0x93414783130346 0xdfc4a282b50492)) (q (w 0xba4136871505a2 0x43c0ee819f07fa 0x1aa403d83d916da 0x1a542a5866709ce) (w 0xe404c801f0a76 0x2364362889a80f7 0x50a087c4e70dfa 0xe140a88081062a)))))) (q (q (q (q (q (w 0x20fc42d84ed07fe 0x28cc44b88c7119e 0x1c142a187250a76 0x1b1442741438072) (w 0x9fa0cfc4e70dfa 0x283406c80cf09da 0x169415a80cf851e 0x14840cf826d05a2)) (q (w 0x7f408781430452 0xbb4519869516da 0xe404c801f0a76 0xa6435a8372821f) (w 0x2b4c24c80230492 0x54438a837f0b4a 0xcfc20e89cd147e 0x21c443689691096))) (q (q (w 0x21ac405887510de 0x28cc27387530d52 0x190c06040238a76 0xb4411740c18a32) (w 0x206442b826d0e2a 0x139c35488c71176 0x28320a1c53b0d2a 0xffc07980d90aca)) (q (w 0x20fc0da885b0df6 0x1c29d86950176 0x11c430587048177 0x1e1c47b8adf06ca) (w 0x28cc0a184e707fa 0xffa0cfc0390a76 0x9b416885a5019e 0x50c05d8521033e)))) (q (q (q (w 0xf645b680230182 0x14ec1768a33021e 0x1ec01c8099003e 0xcfc29488e8803f) (w 0x173c1cb8b6d1096 0x21d443b886d10ca 0x1d4c37e886b1016 0x8e01c801f09ce)) (q (w 0x94431983890a7d 0xc4c18a81c703c2 0x20b4136837f128a 0x1ee4668861118a) (w 0x187440382d91395 0xb1418c8be30b66 0x25403d85cf1086 0x8c5b683e90736))) (q (q (w 0x1d8437e86a90b1a 0x1a542a5866709ce 0xe42a0801f0a76 0x22dc09889c28047) (w 0xcf442f407b91c2 0xc6403d872d0316 0x1504461887511c2 0x125424c847280f7)) (q (w 0x139c3b084030eee 0x15542af810c8133 0x173c04c88690762 0x150427c886b10ee) (w 0x1041b782ee8133 0xdfc4538313062a 0x1eb45b6809510c2 0x2bbc462882d15aa))))) (q (q (q (q (w 0x139c35481591172 0x14ec34a854b0cce 0x29aa05dc5190c86 0x33e05d80c18632) (w 0x3a4087c3890c65 0x229c52782470626 0x21841dc837f0472 0x28c20a1c8c5105a)) (q (w 0x157c0ff81430b9e 0x2db42aa855d012a 0x1ec04c80cf0762 0x1d84354854109f2) (w 0x190c29d869509ce 0x163400f80390a32 0x23440640238046 0x181203dc007054a))) (q (q (w 0x1d8424a849905ae 0x173c27386dd0ea6 0x21c443b886d0a42 0x2ea04cc80b10ea) (w 0x1bf4362889d0dd6 0x13e447088db09ce 0x62c16f40bb8132 0x26405d80c11186)) (q (w 0x8c2a0801f0072 0x159c20884148047 0xe5c084810d0806 0x1a2c34786890d7a) (w 0x114c49484028177 0xfcc3028325092a 0x9cc15582d106fe 0x9f42dd80b70176)))) (q (q (q (w 0x28cc17687250b66 0x1634359895d0ea6 0x19fc273853b0a86 0x26428c85cf0a96) (w 0x21bc43b886d12d2 0x266435880b10ea 0x18ec14986df0869 0xc540e180e308b2)) (q (w 0x3cc2df85bb0626 0x40c0a8824509ca 0x25413682d106fe 0x28cc1768b6d10c2) (w 0x13b429d86b30d36 0x231441688d50a32 0x8c04c88cd11c2 0x152205bc039003e))) (q (q (w 0x94205dc2010ad2 0xb240968633031e 0x1c1419e885f026e 0x190c39281e70176) (w 0x150c54a83850cce 0x234c2a584ed0a32 0x163446188291196 0x8c04c80b70632)) (q (w 0x2dc0608039003e 0xe400f80230132 0x23c06c8b58816f 0x9b416884e50b7e) (w 0x2b7c1b28b6d10c2 0x235446d84ed0fca 0x139c3a988cd11c2 0x23e29d82ed1466))))))) (q (q (q (q (q (q (w 0x1d844698a2911b1 0x23c18c8a6b09ce 0x7c01c8099016e 0xf04082401f8046) (w 0x1d3c3e882f10a92 0xc4c18a863b0e62 0x1522011c53b05da 0x222047c201044a)) (q (w 0x204401181eb03c2 0xd3204cc4ed070a 0x7d205bc55f14aa 0x25fc52840c1848a) (w 0x1c541bf82450622 0x21d42898b6d1096 0xd22067c4e70d52 0x1c541bf8ad30532))) (q (q (w 0x12545b6884b067e 0x2bbc06785a116ca 0x1aa443a880b10d6 0x33e01c84e70ea6) (w 0x2512082cb6d11fd 0x3a418d8109838a 0xffc110831305e6 0x205438a82d106fe)) (q (w 0x1a5427386a90262 0x22dc45781050a76 0x33e01c80cf0262 0x2382082ca1110ed) (w 0x84427b40b5816a 0x2db4062806d0a46 0x43627386fd0d52 0x43209bc0ed07fd)))) (q (q (q (w 0x6ba086c01f0072 0x23c427b80c9076e 0x12d45b289e7093a 0x1b245b240c9888a) (w 0x48408687e10192 0x7c0678105016a 0x284406740c98072 0x22c0258026821b)) (q (w 0x3d45b68975033a 0x1e7422289fb13ba 0xff4364849d11e2 0xa013c8db16ca) (w 0x1f82025c11b02ba 0x139c064810d004e 0x33c0828121016a 0xd8a013c11d003e))) (q (q (w 0xc442dc808b92fe 0x13cc1bf8245141a 0x1c1419e884b0e2a 0x199c27386a910ee) (w 0x2d631480d90a96 0x93412482990415 0x1c541c2877d15a6 0x21c45b6884b067e)) (q (w 0x7c2738753016a 0x21d4405886b004e 0x209a05ac03910da 0x32627b8729125a) (w 0x1c41268249074d 0x119c17c40cf845a 0x18a428c818100d2 0xfdc5a287de820b))))) (q (q (q (q (w 0x2d44708b6d10be 0x914188808a821b 0x139c354871506fe 0x1cf44f781e88117) (w 0x213c1b580711326 0x13cc4648855100e 0x5640108a0d113e 0x6416a84e70dfa)) (q (w 0x18a42a5866702c2 0x48601c801f16da 0x32606480b906b1 0x31202bc06900ad) (w 0x1bf406c81210192 0x7c01c84e70c52 0x22fc1f288b2818b 0x139c37e86c51042))) (q (q (w 0x125424c80908193 0x2d9439e83851022 0x223c55b8891101e 0x3145b680c9112e) (w 0x24601380b5021a 0x38c01d8057095d 0x22fc42d815f0df6 0x32600c83d91042)) (q (w 0x1e4c090c37706b1 0x2a7418f414381b2 0xff40a18adf09d6 0x12142b283650192) (w 0x14ec51984e70d52 0x152c333816100ce 0x3220a1c62901b2 0x26a064c0d90aca)))) (q (q (q (w 0x205a04dc7930792 0x13c403a803b09ae 0x1094224870b0c92 0x1264240835f07be) (w 0x2b7c27e8b65092a 0xd8c1b283bd0136 0x1bbc1ec8565090a 0x19c29d8a330a96)) (q (w 0x139c1fe80d90032 0x50c27b87290192 0x2d408680c5003e 0x139c35486290122) (w 0x2db42a5866702c2 0x4340b380270072 0x24bc0df80a08077 0x1e742dc819d0042))) (q (q (w 0x28343f080570f7e 0xfdc07180dd048a 0x2db4430809505ca 0x64354866701b2) (w 0x139c2a5862900ce 0x231441688b908be 0x9c00f810d0076 0x101c42f403b816a)) (q (w 0x27ec0b3405781b2 0x36400f803b00ae 0x9e0138b6d0c52 0xe1201dc3570e09) (w 0x4c45b6885f0296 0x9c43a8319116e 0x1d61ec802080af 0x112407a86bf1709)))))) (q (q (q (q (q (w 0x1e244388b23035e 0xfec208868709aa 0x1ddc2018b03092a 0x47427386a90b66) (w 0x21a4405886b0a26 0x1c544218075078e 0x139c354815911fe 0x202c143886880eb)) (q (w 0x11ac16c82e08123 0xc6404a8be31086 0x16cc2a080710122 0x58431484e70d52) (w 0x199c00f805700ea 0x9c30b8b6d0a96 0xd8c1d481268123 0x2441f480d90b72))) (q (q (w 0x1d4314816100ce 0x139c2a586a90cce 0x7c013861716da 0x71c13b407580ae) (w 0x13cc4d680f3025e 0x21b4434884b067e 0x9d2048c01f0072 0x18a41b4846b01ca)) (q (w 0x210c16c88ff10aa 0x24418c809517c6 0x199c34a85b316da 0x139c2a5853b0d52) (w 0x7c02b8075141a 0xad202bc0270c2e 0x18ca03ac7bd0e1e 0x3a423382770212)))) (q (q (q (w 0x13c097812b00ea 0xcfc2d9837f064a 0x21d443688691096 0x14ec34a886b1016) (w 0x9c01c84e70d52 0x217203ac01f16da 0x214a04ac8ff0262 0x10400c84af01e2)) (q (w 0x5840a581a7015e 0xa2c314836908d6 0x2f8c243810b012a 0x199c23480750632) (w 0x139c354800d0a96 0x2db402b80270c2e 0x21d42d98090801b 0x1d6236885280af))) (q (q (w 0x283402b809509e6 0x1aa43338695001a 0x2db4273854b0a76 0xc9c2f3400d804e) (w 0x2b407583e10276 0x12840258003008e 0x11e27387610d52 0x12e28185010c39)) (q (w 0x139426080b308fd 0x202c30b84c9029e 0x271c43280d91096 0x27ec52f84f7065e) (w 0x9c01c84450a46 0xcfc00f800d0942 0x1c3a02bc11d16da 0x1a5419280b30f7a))))) (q (q (q (q (w 0x3b429d838509ca 0x7c0138057141a 0x21b443a880b10d6 0x2db419f884b0072) (w 0x7c04e862900af 0xde45064091801a 0x212c02b8091012b 0x3d4384405796da)) (q (w 0x20e41db89fb01f6 0x148c1fb884309ee 0x1aa418c838500da 0xf0c42f409189ce) (w 0xe142438091141a 0x9c5b680570632 0x18fc00f800d0072 0x24450684e70dfa))) (q (q (w 0x15c18c8385090e 0x7c013800d16da 0x3641ac400d8072 0x286c4e384c8803f) (w 0x1dea013c961076e 0x5b402bc11d00ce 0x21c39d409189e6 0x13c506408782a6)) (q (w 0xc5b680848137 0x61400640858942 0x1cbc1888982801b 0xc7204ec841048a) (w 0xf6c40840ad8a66 0x2740568a83048a 0x288a057c00d0a66 0x2ce4aa860d0bde)))) (q (q (q (w 0x2cc05ac9f70019 0x2be0068533015e 0x344e983cd0851 0x7bc11e82608167) (w 0x2cc05682311506 0x3405784fb01ae 0x96c3078994815b 0x8c454182590392)) (q (w 0x242451140b38a66 0x13ec05680b50166 0x261a056c00d015e 0x2b4238800d0f8a) (w 0x208445f8290815b 0x2be07f85a1112e 0x2bc20283c7009d 0x2ce05680ff02b2))) (q (q (w 0xcf41698405015d 0x2cc28280ff0e0a 0xd42057c403015a 0xc643ac40b3849a) (w 0x168446d887110b6 0x31646b8864816b 0x31409880210129 0xdb204ac47501fe)) (q (w 0x25420140c98042 0x227206ecb6d012b 0x2ca078c89700be 0x1cc20d40b3859a) (w 0x2b405780dc81eb 0xf74154854e81bb 0x100c0d584c1141a 0x1dd207dc54b05aa)))))))) (q (q (q (q (q (q (q (w 0xcac1c18455002a 0x3fe2a7848507aa 0x3fc50680eb0149 0x4ac07d80d902ba) (w 0x199c3778401040a 0x21b4432854b0806 0x73a052c86b1016 0x3ee51185ab0aee)) (q (w 0x22e2052c0a510d1 0x3fe45688530316 0x4417281991419 0x4c400c873d03f2) (w 0x29407f87ad08be 0x199c27c85410eba 0xa7c42740118a96 0x2d9424480e51642))) (q (q (w 0x16c421680ed1266 0x4c40cc8019141a 0x7f41e787ad08be 0x14ec37782ed0022) (w 0x465b680dd0a96 0xd6c3c4825b01f5 0x2d92072c8651426 0x394506816500fe)) (q (w 0x1bbc162814d01ea 0x152c37e866705aa 0x21a4432884b09ce 0x4f203fc86b1016) (w 0x283423680fb913e 0x3b404d40ff8042 0x223c1e3884f0f5a 0x5641a1807f01fe)))) (q (q (q (w 0x440068b6d01ba 0x465b68011012a 0x199c09882ff0135 0x29403fc54b0dde) (w 0x26e2128966812b 0x26c5068431018d 0x23c09285bf0b9a 0x8b413684ed0102)) (q (w 0x22b444788531162 0x29404a88af102a 0x1c9429d82ed0d2a 0xf3a047c00d0a86) (w 0x37404781fd00fe 0x11da03fc01116da 0x28341b580ed093e 0x53407a82630042))) (q (q (w 0x199c16a84a7058a 0x139c2a583990dfa 0x21b4432884b10de 0x324047c86b1016) (w 0x8407d8a0c812b 0x1fc010c095111e 0x465b680dd0022 0x1fe57984630901)) (q (w 0x14cc04e84fb1671 0x2f8c1638614812b 0x3ac22583048137 0x208445f824b058a) (w 0x25942388a82814b 0x326432835b0f12 0x34064809513ed 0x8f428489d28193))))) (q (q (q (q (w 0xd0c04e84fb01ae 0x2dc495409d8a66 0x95418c82c70b9a 0x2de430861515e6) (w 0x75403f82c70231 0x2741a180b70c2a 0x1fe064800d02b2 0x20b444e85410581)) (q (w 0x26c27d8861118a 0x1aa434a86431672 0x139c29d8519012a 0x34064807f141a) (w 0x1c4162823680ff 0x5b407a848d089a 0x212c5b2836b01da 0x21ac405886d10ca))) (q (q (w 0x152c33384e70dfa 0x5f427e87d080e3 0x14c09482c90e9e 0x9b407684f301e6) (w 0xbb434a854b0cce 0x284400840958a76 0xe5410c872e8137 0x2241ce81c50bee)) (q (w 0x147c1448a090a8e 0x14c42d687a50abe 0x21ac12d85390322 0x21bc4b487051446) (w 0xd8c1ad8b890f12 0x13e443688651096 0xa2412840899656 0x2ec0f685310c7a)))) (q (q (q (w 0x1e1c47b89e1152a 0x201c4308859057e 0x28cc2c6885710aa 0xb24128409d8a76) (w 0x13b405d81e70193 0x1e043ca8a9517c6 0x1aa43ce87930f22 0x62c46a40d789ce)) (q (w 0x80433740fb917a 0x231450484ed0132 0x14ec1768a33119a 0x86406440ff935e) (w 0x2f8c3bc804b03ce 0x26bc07f8319152a 0x96c0c8855f01f6 0x2e2404e826d01ae))) (q (q (w 0x1aa42c685fb06c6 0x1c1427c84e70ec2 0x276595808906b6 0x9b45f18b3f0b75) (w 0x224c427889d09da 0xd8c5c4809d112a 0x139c3548b2b0112 0x22627c853b05da)) (q (w 0x25418c804b0495 0x256273876101da 0x3ac225804304c5 0xb14125849f0b86) (w 0x215c42a8b6506d6 0x139c37e8281012a 0x28cc2a582d50cce 0x70c06040438a76)))))) (q (q (q (q (q (w 0x3f454a877900ce 0x213c44e826d02da 0x22450680710086 0x199c34a87250136) (w 0x1fc2a5853b0a86 0x2db4008800d0bf6 0x29242128b248087 0x10ec232871e80e3)) (q (w 0x1bf4106407f86c6 0x1c5c416408989ce 0x2760d281a9103a 0x45a060c0f110c9) (w 0x2a423a824b058a 0x213c42a884b100e 0x152c36b84e70dfa 0x3f40d180948153))) (q (q (w 0x32629d86950112 0x212c430805f10b5 0xb2410c810e81af 0x2f8c3bc8759059a) (w 0x22fc46d822d0632 0x3d427386a91042 0x2114136854b0cce 0x26c06080d70112)) (q (w 0xd9a075cb6d0086 0x28442228533020e 0x1342078c52309ea 0x17941b18a5f023a) (w 0x238c06c850f02de 0x314291844513f6 0x3fe49a81b0818b 0x1f404e83c5019d)))) (q (q (q (w 0x1cd433380f506aa 0x1114273854b07ee 0x225203ec4f51422 0x1f444e8897122a) (w 0x284427a80f1018a 0x2db4008806d0a46 0x19f203ec00d01d6 0x316299825b0e06)) (q (w 0x19d43e482c7052d 0x2a450640f18976 0x33c0d283ca8153 0x1cc04480a5078a) (w 0x1bf407686290982 0x284406084e70e6a 0x1f450680ad0152 0x212a039cb6d0022))) (q (q (w 0x28ac430407d81e2 0x1d84354884b00fa 0x68c06f407d89ce 0x256c09482b903c6) (w 0xfc00d808984da 0x13043b386c2814b 0xfb42e540a986a6 0xb1c07940138026)) (q (w 0x3065b18516815b 0x2c414c85250379 0xbf42df85bb04fe 0x190c29d82ed1466) (w 0x302058c0d90a32 0x2c2060c4e70ec2 0x86c10185bb0a06 0x1d6413686e509da))))) (q (q (q (q (w 0x18a4074853b05da 0x33e20584028163 0x694020821b00b1 0x643ac86e501c6) (w 0x10602788ae8033 0x137a02cc1a90749 0x21a2017c00b005e 0x3b45068523011e)) (q (w 0x296a047c4f71096 0x10b453840df88e2 0x1e2450f887081e3 0x704201410790d2) (w 0x1fbc36287fa8213 0x1c141fd819a8217 0x17344df85ba821b 0xbb40998a490fee))) (q (q (w 0x204c2e2410f8a76 0x148c5064117933e 0x256c06c827e8233 0x146434d89bf04da) (w 0x49629d82ed1466 0x1fdc4df89e90311 0x8fc38241278fd6 0x4f62bf87048277)) (q (w 0x1c120a1c6190e09 0x1974382414d921e 0x54e11d870482a3 0x1c120aec9e30e09) (w 0x11e4382415f85b6 0x59e342870482cb 0x1c12046c08d0e09 0xa8c382416f93e6)))) (q (q (q (w 0x626121870482fb 0x1c120c7c2eb0e09 0x2474382405d80ba 0x31606287048323) (w 0x1c12072c0e50e09 0x16c38240b7816e 0x1ee03d870480b7 0x20020ccc00b09bd)) (q (w 0xbe3fa87e3005e 0x18420bbc42d02ed 0x2b3427a419b9296 0xa640d9419d89d6) (w 0xdfc067835f0492 0x12641a880b30c0a 0x1aa43a98199092a 0x1f8c2738a690efa))) (q (q (w 0x20943fd85210fea 0x343ff87f70556 0x1aa40c18210819f 0x343ff80cf09ce) (w 0xc640178384819f 0x16a2017c7eb1002 0x147c25283fb1346 0x1d4c0cc82450cae)) (q (w 0x1fec27383850696 0x33c4008319005e 0x1fac3ff87f7104a 0xbe3f3800d0556) (w 0x33e24781e50505 0x1e3428f81b912a9 0x640b0419f891e 0x1944254818682c3))))))) (q (q (q (q (q (q (w 0x13e454e85b6830f 0x3cc0e380828353 0x21c40c084f302da 0x1a6c49887eb10da) (w 0xb2a041c1a30a32 0x4ac216844d003a 0xfc033877b10d2 0x13cc0b680ed023a)) (q (w 0x1bf440587eb10e2 0xf6428c893109ce 0x166a095c2ab007a 0xc6c2d0849f0ade) (w 0x112c25785b116ca 0x19c0d1801b0ef6 0x3f408e803f0252 0xf41ec84f302da))) (q (q (w 0x6a401741ab8556 0x6c637f81ce835f 0xc440dac7f10709 0x20c37841b18362) (w 0x20e405886b10e2 0x1fec5b284890691 0xc4c09b87e30fea 0x1fc41c288110106)) (q (w 0xf640d781b1007a 0x42a041c02f0556 0x20c27386fd0136 0x95c55f87a68107) (w 0x1a0c0bb8b5e8217 0x6640b9810b01b2 0x13e40c2883d04da 0x2c440ed8add0612)))) (q (q (q (w 0x2c440c3802f0106 0x1f9c017808315ba 0x140c27e85ba8107 0x5de3f387ea8217) (w 0x100c1b1845509a9 0x60419187890286 0x21ac4058a151022 0x102c187418190ee)) (q (w 0x1dec20188690826 0x18a4033811d007e 0x150415881c70982 0x6be1ec886d1016) (w 0x142c228851f175d 0x12142408365084a 0x146434d82b901b2 0x126a0dcc53b1466))) (q (q (w 0x50c1b1877708aa 0x41c434840f0816 0x19c08e877b0806 0x6e415784c10c52) (w 0x60416382cf035e 0x1fac075812b08d2 0x152c4ae886b0bf6 0x21c4436802f0106)) (q (w 0xe240b0412b8fce 0x88418980e90c66 0x24c450a881107fe 0x14ec176810b0a32) (w 0xe24314416184da 0x6e431982b1038e 0x8cc0d5872f062a 0x2cc0b082c70592))))) (q (q (q (q (w 0x20b446688db01d6 0xbb4085818b1002 0x1cd4498869b0c86 0x139c28c853b0d52) (w 0x9b4041802f0a82 0x1562095c7e70256 0x2ac0ff83910abe 0x2d7c216877914e2)) (q (w 0x60613682130332 0x1de40ff89a30aad 0x76c13681af8426 0x1f9c09584f90106) (w 0x2bbc00c86288257 0x42c0c5880115aa 0x146429d893105da 0x474107401984da))) (q (q (w 0x1ec19788990f96 0xf20dcc86b1016 0x6e60dc81bd8122 0x152c333812b0556) (w 0xe4419a41bf8106 0x17041fa82bd0872 0x1ddc1fd840f0816 0x41c43489770806)) (q (w 0x202c09585fb037e 0x152c4ae86ef10d6 0x2cc3b0808310ee 0x21c401784e70d52) (w 0x25d20dfc7eb03fa 0x6f400382a5011a 0xaac40083f70fc2 0x13020dec5191262)))) (q (q (q (w 0x37a02bc14b00ae 0xabc02b87f7027e 0x79c16488df055a 0xc6454a8be30096) (w 0x150437584eb037a 0x190c27387610d52 0x15e29d8a330a32 0xf406c81210f39)) (q (w 0xb940338629020a 0x231446d8ad515de 0xaac0418801105a 0x37e28c89310256) (w 0x1644090c01d0a15 0x241c43980ab095e 0x13040a5803f0b42 0xc6454a853b1466))) (q (q (w 0x4fe27386a917c6 0x4fc0eac05f0ff5 0x69c15682af04d6 0x12c0f382c911be) (w 0x37c18c8a9517c6 0x20c2a083d900ae 0x139c3b086a9037e 0x227202bc5190c86)) (q (w 0x139c37e88db0d8a 0x1644090889281bf 0x20dc05583b5095e 0x12c54a853b1466) (w 0x52c09684c10ec2 0xc6427386a917c6 0x14c02c8a4a8243 0x484463889701ea)))))) (q (q (q (q (q (w 0x28cc498814b025a 0xabc15681a70a76 0x190c16488df04d6 0x2f8c54a81e70a32) (w 0x139c3b0804b0d52 0x150406f81d50632 0x37e008810880a7 0x20c2fd805700a5)) (q (w 0x14e0df812b005e 0xc63bd8031144d 0x7da029c7e700a5 0x1f9c005830912ee) (w 0x84c08a8b5e80af 0x15c017808303b6 0x10da02bc7e700a6 0x115c24680ab0ad6))) (q (q (w 0x6141c381c10af6 0xc64025819906d6 0x1d8437e85410942 0x152c16a86d709ce) (w 0x2c5c1408b190426 0x4560cc853b1466 0x12342ad81690841 0x15ec1c883930abe)) (q (w 0x132c35180ab0d9a 0x6640c283870382 0x146432184e70dfa 0x2d7c18c854b0dae) (w 0x76c1098b17022a 0x4ac04185fb1632 0x1f9c02b802f00a6 0x1ec44c862080a7)))) (q (q (q (w 0x15542af8091007a 0xaac50883b110ee 0x146449884e70ec2 0x1844150815680af) (w 0x3543ad81a100ca 0x1e9440680a30be6 0xc2c0a6821506c6 0x13c08e85130d0e)) (q (w 0x100c1fd87c510d2 0xbc27c87eb00ae 0x4bc312406580a6 0x10b4279848914e2) (w 0x1ddc1c58065007a 0x1fac02b88690806 0xf642a082ab10d6 0x15e27c85191262))) (q (q (w 0x62c1ec80510379 0x14c52c85410032 0x14ec176826d0216 0x15e3f38057005e) (w 0x139c3b086a91455 0x146449881b880cb 0xbc02983d900a2 0x1cba03dc7eb0556)) (q (w 0xaf426d8325044a 0x1ddc2e0838b081a 0x294c03d88690806 0x17ec2a080a30f12) (w 0x139c3b086a90b1a 0x14443b886b1016 0x1f9c1ec8053005e 0x7c01e407b80ae))))) (q (q (q (q (w 0x6f4577818f0c52 0x14428c89311002 0xbc02983d90172 0xdec1b1401f8556) (w 0x7c5f182c70107 0x14c05c84e70d52 0x1f9c03d8057005e 0xea40a985aa803f)) (q (w 0x1d9202bc577082e 0xec42aa836313a2 0x15e417a407b89f2 0x6b405e84808173) (w 0xec4046843b0aba 0x157c262408d800e 0x2f62ae85570722 0x38410f40d583fe))) (q (q (w 0xaac01e87ab0922 0x45615d876481c3 0x40422783fb0171 0x12a404182c705ce) (w 0xa9c03380868173 0x7c0518a5c8203 0x10c3f5401f80a6 0x48659583628087)) (q (w 0x2274400882d0129 0x2844090803d0316 0xaac29d82ed0216 0x13e45c485fb0a82) (w 0x7c017804304da 0x28440d7409580a6 0x13e404a81db04da 0x150400c8042812b)))) (q (q (q (w 0x14c27c80950eba 0x6040ed4121803e 0x14c04a875d0242 0x87204ac4f9003e) (w 0x9b429d82ed0216 0x2563f380948243 0x1fac07280850079 0x1f9c405886d10ca)) (q (w 0xfdc5d487ce810b 0x3fa072c01f0fde 0x28442918027028a 0xb9c5f1882e804f) (w 0x5345c48083058e 0xa07fca11013e 0xa0440088cd01da 0x3e2001c53b1466))) (q (q (w 0x30c46f87f71292 0x2f8c02582cd0592 0x13ac0018319152a 0x9c01e828101fe) (w 0x139c3b086a90a82 0x14ec51985190c86 0x7c04280e50942 0x14c3f382ab1422)) (q (w 0x1efa013c095005e 0x26e2025ca9503a6 0x20043df82cf121a 0x26f2061c4e70d52) (w 0x4a41c48059055a 0x52c07a88df025a 0x1ecc3d082cd0592 0xc645f187b50f46))))))))) (q (q (q (q (q (q (q (q (w 0x9c02580c3032e 0x1aa42c685fb0a82 0x1464321893109ce 0x214072853b1466) (w 0x1f9c1558a11003e 0x9e04a802f00a6 0x12e2c180110195 0x1fac02cc0651001)) (q (w 0x7c013804b0022 0x9e01780530fce 0x12e1a6898501e5 0x3bc09c80050cb1) (w 0x13941b4814701ce 0x1e9a002c5190c86 0x2163f3809f029a 0x169c04185791519))) (q (q (w 0x13ac283851f17a6 0x1f9c0c2805d010a 0xdac29d8a3312ca 0x2c641848add162e) (w 0x2543f380270332 0x7e00f802f00a6 0x9e3ff848f0585 0x7c02a803d0fce)) (q (w 0xbe00f81330556 0x1f9c00f80550211 0x68c1ba402f805e 0x40c18a831303c2) (w 0x146434d83851022 0x9b429d82ed0216 0x19ac18a814680a7 0x298c0e5867907de)))) (q (q (q (w 0x3bc073852b0ba6 0x1e34286869f0d36 0x9b42a1851909ca 0xbc0cc8505091e) (w 0x1fec15587ff0f0a 0x1543fa87e30fd6 0x33a017c7e7003e 0x27a4181405d92be)) (q (w 0x1ffc3c28b451002 0x17410840858556 0x123c1be88010aea 0xbec0ff82dc80bb) (w 0x1aa406c8aff0d3a 0xc5c40d80bf03f6 0x17401e80850f82 0x9b415587ff0f0a))) (q (q (w 0x67c267880080bb 0x1e1402e8199091e 0x1543f582ab0ffe 0xbe3f3802f003e) (w 0x7c02a87e70811 0x2cf42dd402f805e 0x26a02ec30d00ab 0x2b82042c01f0266)) (q (w 0xba04ac7a5129e 0x5c3d5409f8cda 0x19ca00bc03d0922 0x1aa445688150166) (w 0x260418a81310e82 0x256c0258a570d26 0xa2404f801704da 0xf40768175012a))))) (q (q (q (q (w 0x14142a082ab010a 0xbc57186170bf6 0x1faa04ac83d003e 0x1414508809500a6) (w 0x6ac4344095803e 0x1cd434d82ed05a6 0x146429d866707b2 0xaac2f580af09ce)) (q (w 0x180204fc01f0a0a 0x1e945708285085a 0x21401e80ed084e 0x7c0178ae30556) (w 0x1e9a042c2c7107a 0xb1c5088085084e 0x7c571883d012a 0x4cc0574085805e))) (q (q (w 0x118438f4095803e 0x168205fc3630bde 0x27c31486a90166 0xaac01e80ed09ce) (w 0x284404a8289013f 0x27c164815e819f 0xaac01e80ed0a32 0x27e50880950412)) (q (w 0x7c017815b002d 0x1d0433940178556 0x22b440a83150626 0x256c089804b0d26) (w 0x14142a0801704da 0xf407686170bf6 0xd940ef82ab012a 0xf6c00f802f026a)))) (q (q (q (w 0x33c04f89130a6e 0x2844042802f003e 0x1e841678052802f 0x14a025c5050cda) (w 0x256282853707b6 0x82405f83c90ab5 0x12c04a89130afa 0x8241dd855a8097)) (q (w 0x19b40ad89130afa 0xb5437784cd0f42 0xf40ce842d0e8a 0x5c3f587f30096) (w 0xbc00f80851422 0x1d5c0e440178556 0x5c29985830322 0x5e3f3801f005e))) (q (q (w 0x2b7433681850f4d 0xbc3f38ae3107a 0x182025c017003e 0x56c489857d0412) (w 0x2b74588866d001e 0x7c01787e70612 0x8ac33f400f802e 0x5e29d82ed0b76)) (q (w 0x2192007c00f0095 0xbc2fd87eb0192 0x20b416686728097 0xbec0c5831500a6) (w 0x1504025826d0216 0x3c2fd801f0a0a 0x14ec17685190c86 0x239c5324061805e)))))) (q (q (q (q (q (w 0x22a416380091752 0x18401e802d0c22 0x57400786eb0556 0x152c36b801f06ca) (w 0x5941c04009805e 0x5cc005830915ba 0xcdc1b185f30012 0xe444bd851d0512)) (q (w 0x1f9c571813b0f8e 0x24142c581ff0aaa 0x7c007802f0dd6 0x7c007802f13ee) (w 0x1094258400983b2 0x9b437285bf023a 0x1faa016c53b05da 0x76c048406181d6))) (q (q (w 0xb43f380858fd6 0x24c41d8855b03fe 0x76c02540918a32 0x62c06488008097) (w 0x3c2fd85410242 0xbb4025826d0216 0xb204ac02f0a76 0xb627581ff0aa6)) (q (w 0x17340ad8a8d0c21 0x2541368add0b76 0x13ac04887e70096 0x2403f803d0b16) (w 0xbb4155801f001e 0x182025c02f0a76 0x27dc025407f83b6 0x12e00f800f005e)))) (q (q (q (w 0x156c0a1824102a9 0x7f2048c04b075a 0x252016c00b005a 0xf425c87e71622) (w 0xaac2ad8091005a 0x2602583ad0012 0x22016c7e700c1 0x1422004c04b07a6)) (q (w 0x12c0048a1b0f8e 0x21a2004c01f005e 0x150400c404b81e2 0x1f9c048c00f0033) (w 0x27e3f38180812b 0x27c0ce87e716bd 0xbb4007801f012a 0x25dc21140958a76))) (q (q (w 0x184c28783f107f2 0x13ac49e80170b9a 0x13342aa855b0f56 0x21a4025842d0722) (w 0x242a582d5012a 0x4cc01e800f0b16 0x12e155802f003e 0x7f204ac7e703b5)) (q (w 0x663f3800f0032 0x1fa04fc04b0012 0x6745af40bf8fce 0x1f9c064c1990302) (w 0x2400f853b05da 0x12c04f80bf001e 0x58c035843c8097 0x6cc3f583e309a2))))) (q (q (q (q (w 0x24c41a783250fce 0x1c1c16482cd0d66 0x41c2098123049e 0x21c443b88690f12) (w 0x24400f880b10d6 0x3c004804b0286 0x12c0a18a5d0fce 0x20b40e888da8097)) (q (w 0xbb4085818b0466 0x14ec09080530c86 0x1ae13684e70a32 0x7c29d82ed0191) (w 0x6405f87e7001e 0x12e004804b0033 0x38430a815b02d5 0xbc02581330012))) (q (q (w 0x24048409f803e 0x29743f3809f0013 0xbc025801f02fa 0x97c541409f80fe) (w 0x27a05fc40307f6 0x2782004c0090fce 0x2204fc53304f6 0x27c56e40098fce)) (q (w 0x12c00780090fce 0x212004c02f003e 0xd043f0404b908e 0x200401880ed0282) (w 0xf4025826d0156 0x157c09987e7036e 0x1c1d8855b0092 0x824007801f0556)))) (q (q (q (w 0xb4c3f540318012 0xaac43487e70266 0xc41ec801f0a0a 0x12401880908093) (w 0x150403540318fce 0xc428285fb005a 0xb600f802f001e 0xbc01687af1221)) (q (w 0xac016c009003e 0x9741f586ec8057 0x7ca018c2311222 0x2f4275851107b6) (w 0x25dc18c88030386 0xc241098253085a 0x1f9c104819916be 0x3c017801f012a))) (q (q (w 0x3e015802d0012 0xc4007802b0031 0x7c0178009001e 0x47c09e83628013) (w 0x22a400981bb0222 0x1bac0a8816f042a 0xbc007c26509ea 0x1cc00f80090556)) (q (w 0x7c0048541004a 0x61401240138fce 0x4c00f80090a82 0x17941b140138fce) (w 0x4c014876901a2 0x7c017800909ea 0x148409240098556 0x209401387fb007a))))))) (q (q (q (q (q (q (w 0x343ff87f70fd6 0x632009c0090556 0x3da00cc0131422 0xe9c04483910402) (w 0x19c096801b0e6e 0x3b40b684f301fa 0x1c9428c869b1262 0x42c155803d0a86)) (q (w 0x7e29d82ed04da 0xe9c27680bb0fa1 0x4b404482c90e92 0x5b427980f30712) (w 0x146434d893101da 0x9b408585430e4a 0x2cc198853b05da 0x3ec27386a9013a))) (q (q (w 0x9e19887fa804b 0xe14014c3491021 0x19fc15682670856 0xd942e682790b76) (w 0x16dc1b089f11492 0x21ac405853b05da 0x24437896910da 0x177a015c86910e2)) (q (w 0x116c06d843d0e9a 0x5b4279826706ba 0xf4522842d002e 0x24c415586170056) (w 0xbb42a582d50a32 0x21b440585fb0a76 0x21a4004886f12d2 0x100c0868a80802f)))) (q (q (q (w 0x1fac00b8877020e 0x1bf44b4886f10e2 0x242a1872509ce 0x64a00bc0190026) (w 0x20740b088b10262 0x14ec176826d0216 0x13b457d85ba8057 0xb629d82ed04da)) (q (w 0x41407180e903e1 0x241c3b187710dca 0x1464498802d115e 0x14ec176826d0216) (w 0x139c35480b30056 0x128c372402d8012 0x6945908483102a 0x1aa4059802b005a))) (q (q (w 0x1c9429d82ed09ce 0x1d62015c0090a86 0x5e42d08099068a 0x1c9441088c7119e) (w 0xbb4136810b0a86 0xaa016c0090a76 0x17ec30b802d07b2 0x2284087803c8057)) (q (w 0x6400982ab0056 0x14ec176801704da 0x304577402b8012 0xb6004809d0162) (w 0xb601689070081 0xf400f80150049 0x2d404e80b3005a 0x139c35482ab01f6))))) (q (q (q (q (w 0x6400985fb0012 0xac013802b002e 0x4e00c80df002e 0x68c063812d01a5) (w 0x146434d80ed01fa 0x1fea00ac26d0332 0x1c9405d8015122a 0x16fc21885bb0a86)) (q (w 0x9b429d82ed09da 0x2b345af80330332 0x2d8458c809509da 0x14ec17680130332) (w 0x9240e640138012 0x4e3f38012802f 0x6600687e7024d 0x3b40b680a509e5))) (q (q (w 0x4cc030401f81fa 0x9e3f380258026 0xf640eb8a1110d1 0x14143f5806101da) (w 0xaac01e880b0026 0x2092013c0270fce 0x14c15580390fce 0x2844057402b8a0a)) (q (w 0x7441a28544805b 0x16ec3fd87351552 0x1fbc3fc86110b9a 0xf6c28f802d0fc6) (w 0x146432184e70266 0xb1c136853b05da 0x24282805305a2 0xb600980270056)))) (q (q (q (w 0x12dc3f98b3d0ebd 0xaac01e853b05da 0xb401e801f0336 0x146434d89310556) (w 0xac2828053058e 0x60c3f38013004e 0x16d43c140278fce 0x6c00e82b9089a)) (q (w 0x1c40680a7095e 0x13cc0eb803f10d2 0x9401e80ed02da 0x1fc39983d902de) (w 0x1cd428284fb0556 0x202c28c869b1262 0x21c4013887710de 0x4c3f5800909ce))) (q (q (w 0x6e0398012800f 0x2a5410380170e45 0x20043f187fb0fde 0x1bf400985050036) (w 0xb4400484e70e6a 0x2cf430e40178592 0x20043fd83190ac2 0x5c099803d003e)) (q (w 0x24c427387610556 0x2407d85190d36 0x141402982c7004e 0x1f9c00980070056) (w 0xd41968386800f 0x1c04a80270012 0x340bb40078fce 0x45c14e872a8027)))))) (q (q (q (q (q (w 0x1c00482ab133e 0x19d4056803c802f 0xe5200dc2ab0266 0xa3438785490002) (w 0x161c00d855f042e 0x1cc0da83111092 0x1a6c437886b1016 0x2cc2a187250a32)) (q (w 0x13ac2f184e70d52 0x21c4009801709ee 0x60bb80070012 0x1e0c5b2845b0bb9) (w 0xf9c19189d70e9e 0x21ac40580130bf6 0x1c27386a90166 0x21bc438800110ee))) (q (q (w 0x522000c0950012 0xc4c0144013801a 0x1ffc3f187f5092a 0x41618b2f104a) (w 0x4c3f382ab001a 0xffa00dc1710027 0x5c27b800107c6 0x7600387f10012)) (q (w 0x6a00fc7f10245 0x284406e4025803a 0x2400b84f7004a 0xdec02d40258036) (w 0xdc40d87f3058e 0x1fd43f18b450f82 0x9e3f384e70d52 0xce401381890805)))) (q (q (q (w 0x13dc00080250fce 0x6c0038009002e 0x1cc00e87fa804b 0x13dc01287e70ff6) (w 0x60c00d8009002e 0x1f9c40040178fce 0xd43f3832c8037 0x2400080170026)) (q (w 0x16a009c0130756 0x13c45c401d896a 0x1c155852315de 0x96004801709ee) (w 0x4744f2804d08b9 0x5b427982e500ce 0x1c1558025007a 0x5c28c893109ee))) (q (q (w 0xc01e40258012 0xe44e84a10a46 0x1c15580250022 0x56400484f7002e) (w 0x16841e18118804b 0xc645f1814b00be 0x400382ab004a 0x1aa427b80130bf6)) (q (w 0x6a012c00909ce 0x522013c025002e 0x94000802700be 0x104c113872e804b) (w 0x74246879d049e 0x4dc17280a90592 0x4cc3f0803d01da 0x4155807307ee))))) (q (q (q (q (w 0x9428280130bf6 0x14644988735105a 0x236c27386a90166 0x6e00b801b002e) (w 0x4c2fd80070785 0x4cc01e81490002 0x6c012805f0556 0x1cc0a440078002)) (q (w 0x6c012805f000e 0x1f9c10940078002 0x4c48a83aa8027 0x2400b8007006a) (w 0x12f404540018002 0xaac59783170f82 0x400687eb0ffe 0x19d2003c1710fce))) (q (q (w 0x4e4cf81170536 0x58200bc7e70195 0x14c0d181c50132 0x1c9428c869b0206) (w 0xbb4136810b0a86 0xefc337401b8a76 0x24e403b809a803b 0x400385fb0b06)) (q (w 0x13b4011801c804b 0x1c9451985190c86 0xbb4136810b0a86 0x9200ec2cd0a76) (w 0x17c457940238fce 0x2427d81670392 0x400385330b06 0x8a012c5331356)))) (q (q (q (w 0x3cc00b4027812a 0x146434d802704da 0x1c2c180230332 0x7458c40178002) (w 0xd1c17d87e7034a 0x190c013826d002e 0x185c000858d0a32 0x2401a80070bf6)) (q (w 0xaac27b80130046 0x1c01280070012 0xbb400c40078002 0x5e00480070a76) (w 0x146449880690089 0x119c13784e48033 0x1c8411181c702fe 0xc944eb81b30c66))) (q (q (w 0x139c354834d0646 0xb8a011c53b1466 0xab40b1822301b6 0xb1c02e826f055e) (w 0x1e2452980190046 0x16343f580430146 0x146449884e70d52 0x5c2fd853b1466)) (q (w 0x21bc435880b0002 0x21dc436800912d2 0x2002011c7e7000e 0x139c3548be30036) (w 0x20b400e88cc8037 0x163407d801b00ca 0x401187e70bf6 0x5e00b8009000e)))))))) (q (q (q (w 0x196c09c401b812a 0x1413c8759052a 0x2041b58319002a 0x16fc58b84310502) (w 0x53c05180bb0b76 0x2c4418484ed148a 0x43f382131632 0x28cc00b80350332)) (q (w 0x150c392853b05da 0x6c1368009000e 0x21a421e804e800b 0xf40f085230366) (w 0x139407982b301d2 0x146434d84f70556 0x2044002886b1016 0x1aa41a683250646))) (q (q (w 0x1c43b800909ce 0xf440718634802b 0x5e27386a914a6 0x28c0e2808f056d) (w 0x5400b878904a2 0xd344088323064a 0x1aa4002858d0556 0x2428c869b09ce)) (w 0x21dc436886b1016 0xac001000e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16107651127),(1,2810206992347559017934477883863157941295570976),(2,126456320385079),(3,16980066359),(4,15772106807),(5,1761313),(6,16644522015),(7,75264487766638966628335730),(8,981897980946939935),(9,9335174021861546049650),(10,69520097077876165903122463),(12,3948044602131592912907),(15,1139547602573729809),(16,4746653365566620219455362654535711),(26,15704342561),(29,132506990575761),(30,14362787926),(35,2442101759366151978968425057591092927604711451),(40,139104932995150),(42,13651712112015071526962),(43,132506923425997),(44,9298280496322207547422),(47,68727060520992),(50,136897586749472),(54,986406528108871734),(55,1121520566727778418),(56,111834825873892274584051810),(58,65893172175685727096668191),(60,34759975013188160801030170),(61,5050916749441079879894717387341939),(62,616560335115751791075000582175),(65,136902889373810),(67,62567150450233997135175702),(70,8670987648570228383951),(71,38884584341005147117950902971840847895),(74,12482723873),(75,12212194965348715659298),(81,16174932113),(85,8389492795),(91,623997044324473744316728524832),(92,338961285213533793600521621701396613521440),(93,13356005718149585920045),(95,136905372786720),(97,76168156491464247265910816),(98,623997044324473761918780317810),(102,136350046027809),(106,71032730393680767435112491),(107,9298239979326978572320),(117,927843785537486879),(128,512544959402277899779556237334),(138,616566986015756821276210618482),(141,463918595677175822),(153,15503909071),(155,3209999211993493667871),(187,12482723870),(189,8043618185734082969631),(190,1121528813870243985),(195,9335174026807401980018),(204,704545),(212,76473745650167121278787699),(216,9335174015814231539744),(231,1121514518406971506),(251,581901339779394358797111902350),(265,138549069316129),(266,129207784562827),(282,8744693534779314937998),(288,1400975),(296,277328793864097631546246447120),(312,442401),(325,450647957179610338971116322833),(351,1135009372893020214),(361,36225803781362843976263949142540419103),(374,3449203),(387,1139547611030405333),(388,10604380193),(440,8855491099960185692214),(445,136903493353586),(454,76171477040524195503800350),(464,12175256455500821782538),(511,2176968032515577339926),(524,9298280541963685331113),(566,409875398806208543),(596,136901345615986),(627,413),(635,15705358563),(636,15436898419),(637,15705333875),(646,66528238829624),(652,432),(657,8338914727845095194738),(662,3948067152569081397327),(664,132505379643537),(669,420),(673,416),(690,118211392749703),(696,309519769796236659144075239438),(706,132505379930285),(719,8670902071378999722038),(732,118211795402866),(788,17594266632214),(800,64684246675877801239207990),(801,3547451),(806,12214255646),(811,1693419987324821559),(904,187),(914,3416427),(978,837768498281513018),(980,963870386419859479),(982,409860003831472150),(984,9298244509318241452204),(994,136905372598441),(1011,159),(1028,819735405792378934),(1032,3758489632),(1042,1116992773749678110),(1047,1135006073687965820),(1147,8634112154473641828406),(1151,8043618185727237677083),(1174,132505379938511),(1187,1441220604195176496),(1202,16174686353),(1211,13892722831),(1224,16980336852),(1230,8486488679886760837327),(1250,96723363565939879458504734),(1266,124259512524914),(1284,517973337956999210),(1286,14362820694),(1288,2072795),(1326,1179681),(1341,138554371817644),(1416,10604478497),(1419,113260301500449),(1420,126454441230369),(1436,9187564043226314358990),(1455,119857371365409),(1462,183),(1523,1441220604195110944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1f142c284a90f49 0xb3c3d5837b125a 0x40028015058e 0x11c01e4015801a) (w 0x8443286290a46 0x13dc1558015011e 0x21ac40580050012 0x5dc003887710da)) (q (w 0xaac006838c802b 0x16144174017800e 0x84496801b8952 0x36420c85230b72) (w 0x4dc1ff8245007a 0x2427b82ab1022 0x1c0008015000a 0x105c3e2801a803b))) (q (q (w 0x41bd80070106 0xc010401b800a 0x30c00e82c70036 0x2427b80070556) (w 0xe00a8017000a 0x5c00180650029 0x1c00b8059002a 0x2672001c7e7002a)) (q (w 0x2540014015925a 0x9442b480aa8037 0x251c0f5850d0bb6 0x1fd40498657091e) (w 0x84c06688250fc6 0x1aa42c682ab0612 0xd40cc84e70ea6 0x2400380010fce)))) (q (q (q (w 0x6e00d800d0006 0x1bc01d853114f5 0x18c2c4401d8612 0x16ac03382350142) (w 0x14b41cc83fb0236 0x259458b801d16be 0x2c441848b190146 0xd40cc817309ee)) (q (w 0x1c00280010fce 0xe00d80030012 0x1f9c00680170fd5 0x94410b87b0800b) (w 0x147c0f586070bb6 0x16340ca8657091e 0x9140cc84e70ea6 0x1f8c3fa8801138a))) (q (q (w 0x3415588250ffe 0x1c00084e70d52 0x163f380050012 0x5e52e817d0189) (w 0xc00280bf0001 0x2ce40be83088037 0x13ec00d800b0fce 0x400280030012)) (q (w 0x6c00580168013 0x400180070012 0x2db43f44001800a 0x1600680038002) (w 0x17c43040078fce 0x2e00080d68013 0x5e5b680070352 0x6e00383071321))))) (q (q (q (q (w 0x11b401e80710901 0x6c42987ad01b2 0x14ec17688f71096 0x43f48017000e) (w 0x5e5b687e70016 0x214c0bd81870c81 0x1fa442581b103ee 0x400b801309ee)) (q (w 0x7c3c3401b800e 0x1c00b801b12ee 0x2db4005800110b6 0x2844004400b8fce) (w 0xb4c429400990b6 0x212c3f481330012 0x2c28283d90002 0x1d2004c7e716da))) (q (q (w 0x212c0998a0d1422 0x218200bc00b0002 0x24007801706e2 0x193400080070016) (w 0x9c2003cb6d0002 0x9c400340098002 0x15c03d40078002 0x120421f88088017)) (q (w 0x214c04380d90aca 0x35403c400f811a 0x2c42988ff085a 0x218418c800f141a) (w 0xd8c27c82151096 0x15c00083d900a2 0x1572005c007001a 0x19c12085710b3e)))) (q (q (q (w 0x218418c84f90016 0x1fa400683d900a2 0x2e000884b000e 0x214c05c87a90201) (w 0x212c00581cf022a 0xf6402b805110c2 0x400387e9001a 0x14405b400b8fce)) (q (w 0x212c00383d9001f 0x1932005c00b0002 0x40058017801a 0xe8413480968017) (w 0x28242a682fb0ace 0xbdc02a401b8176 0xb1c0f381310036 0x1c945f383190516))) (q (q (w 0x218415f864305da 0x14ec2a180190d52 0x23dc27380510a32 0x216442a88071096) (w 0x66006800110ae 0x23fc4f2806d0029 0x6400988610516 0xf6400680a30f0e)) (q (w 0x13dc42c884b000e 0x4326800b0002 0xf6400780168017 0x2c000884b000e) (w 0x1e000827116da 0x2db400880eb00f9 0xc00280070002 0x38887e70012)))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h32 h48 h55 h59 h61 h95 h97 h100 h108 h110 h112 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3980,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1032,(R u48 Z2016 48),Z3091⟩,⟨⟨Z335,Z4091,Z335,Z335⟩,Z1277,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3521⟩,⟨Z554,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3760⟩,⟨(R u32 Z785 32),(R (R Z1794 u97 97) u100 100),Z2793,Z3898⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4009,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1087 18),(R (R Z2059 u100 100) u112 112),(R (R (R Z3201 u46 46) u61 61) u64 64)⟩,⟨⟨Z403,Z4116,Z403,Z403⟩,(R u82 Z1325 82),Z2276,Z3595⟩,⟨Z621,(R u32 Z1512 32),Z2652,Z3800⟩,⟨(R (R Z828 u96 96) u112 112),Z1874,Z2898,Z3919⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4029 u23 23),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u95 Z1169 95),Z2096,Z3337⟩,⟨⟨(R u65 Z447 65),Z4147,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u95 Z1373 95),(R (R u110 Z2376 110) u112 112),Z3641⟩,⟨Z651,(R u127 (R u95 Z1599 95) 127),Z2700,Z3835⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1911 34),Z2946,Z3940⟩⟩,⟨⟨⟨Z287,Z4049,Z287,Z287⟩,(R Z1229 u96 96),(R u110 (R u98 Z2148 98) 110),Z3460⟩,⟨⟨Z522,Z4167,Z522,Z522⟩,Z1429,(R (R u48 (R Z2456 u46 46) 48) u64 64),Z3716⟩,⟨(R Z748 u31 31),(R u98 Z1739 98),Z2755,Z3873⟩,⟨(R u18 Z971 18),Z1971,Z2991,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3984,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1053,Z2021,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z342,Z4099,Z342,Z342⟩,Z1288,(R u48 Z2224 48),Z3553⟩,⟨Z564,(R u95 Z1485 95),(R (R Z2616 u55 55) u59 59),Z3765⟩,⟨(R u48 Z790 48),(R u34 Z1802 34),(R Z2804 u114 114),Z3902⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4013,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1103 82),Z2067,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4122,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1334 82),(R (R Z2300 u46 46) u61 61),Z3614⟩,⟨Z630,Z1525,Z2656,Z3808⟩,⟨(R u18 (R u1 Z840 1) 18),Z1881,(R Z2908 u119 119),Z3923⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4033 u23 23),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u32 Z1197 32),Z2106,Z3384⟩,⟨⟨Z455,Z4155,Z455,Z455⟩,(R u32 Z1395 32),(R (R u110 Z2381 110) u112 112),Z3661⟩,⟨Z663,(R u32 Z1620 32),(R (R Z2722 u55 55) u61 61),Z3842⟩,⟨(R Z938 u23 23),(R u110 (R u98 Z1936 98) 110),(R (R Z2961 u123 123) u125 125),Z3944⟩⟩,⟨⟨⟨Z302,Z4055,Z302,Z302⟩,Z1242,Z2170,Z3467⟩,⟨Z529,(R Z1441 u96 96),(R (R u48 (R Z2461 u46 46) 48) u64 64),Z3724⟩,⟨(R u95 Z758 95),Z1754,Z2762,Z3877⟩,⟨(R u18 Z982 18),(R Z1984 u55 55),Z2997,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3994,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1069,(R u48 Z2029 48),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z347,Z4106,Z347,Z347⟩,(R u18 Z1299 18),(R u48 Z2230 48),Z3572⟩,⟨Z593,Z1500,Z2624,Z3786⟩,⟨(R u48 Z795 48),Z1852,Z2872,Z3910⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4017 u23 23),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1115 82),Z2080,Z3321⟩,⟨⟨(R u1 Z421 1),Z4128,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1349,(R (R Z2328 u111 111) u125 125),Z3618⟩,⟨Z634,Z1545,Z2673,Z3817⟩,⟨(R u82 (R u65 Z866 65) 82),Z1892,Z2912,Z3930⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4039,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1205 u23 23),(R Z2114 u97 97),Z3424⟩,⟨⟨Z497,Z4159,Z497,Z497⟩,(R u32 Z1401 32),(R u63 (R u48 Z2392 48) 63),Z3670⟩,⟨Z674,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2736,Z3854⟩,⟨Z953,(R u98 Z1944 98),Z2968,Z3950⟩⟩,⟨⟨⟨Z315,Z4061,Z315,Z315⟩,Z1254,Z2185,Z3493⟩,⟨Z536,Z1452,Z2512,Z3735⟩,⟨(R Z772 u111 111),Z1766,Z2776,Z3881⟩,⟨(R u82 Z998 82),(R (R Z2005 u111 111) u119 119),Z3004,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4005,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1077 18),Z2041,Z3195⟩,⟨⟨Z388,Z4111,Z388,Z388⟩,(R u18 Z1306 18),(R u48 Z2240 48),Z3578⟩,⟨(R Z616 u108 108),(R u32 Z1504 32),(R (R Z2642 u119 119) u123 123),Z3792⟩,⟨Z805,Z1866,(R (R Z2881 u55 55) u64 64),Z3915⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z4023 u23 23),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,(R u95 Z1157 95),Z2089,Z3327⟩,⟨⟨(R u65 Z440 65),Z4132,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1367 u31 31) u59 59),(R u110 Z2364 110),Z3633⟩,⟨Z640,(R u127 (R u95 Z1594 95) 127),Z2691,Z3829⟩,⟨(R u82 Z903 82),(R Z1900 u97 97),(R (R Z2933 u59 59) u61 61),Z3936⟩⟩,⟨⟨⟨Z244,Z4045,Z244,Z244⟩,Z1215,(R u34 Z2125 34),Z3446⟩,⟨⟨Z512,Z4163,Z512,Z512⟩,(R u32 Z1412 32),(R u63 Z2399 63),Z3692⟩,⟨Z724,(R u34 (R u1 Z1669 1) 34),(R Z2749 u119 119),Z3861⟩,⟨Z966,Z1958,Z2977,Z3956⟩⟩,⟨⟨⟨Z329,Z4079,Z329,Z329⟩,Z1265,(R Z2196 u59 59),Z3500⟩,⟨Z545,(R Z1468 u31 31),(R (R Z2538 u97 97) u114 114),Z3741⟩,⟨(R u32 Z780 32),Z1789,Z2783,Z3885⟩,⟨(R u82 Z1010 82),(R (R Z2010 u111 111) u119 119),(R Z3017 u114 114),Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z3981 u23 23),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1043,Z2017,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z336,Z4093,Z336,Z336⟩,Z1280,(R (R Z2220 u108 108) u123 123),Z3524⟩,⟨Z556,(R u95 Z1474 95),(R u34 (R u18 Z2561 18) 34),Z3762⟩,⟨(R u48 Z786 48),(R (R Z1795 u97 97) u100 100),Z2794,Z3899⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4010,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1088 18),(R (R Z2063 u100 100) u112 112),(R u110 Z3220 110)⟩,⟨⟨Z404,Z4119,Z404,Z404⟩,(R u82 Z1328 82),Z2294,Z3596⟩,⟨Z622,(R u32 Z1513 32),Z2653,Z3801⟩,⟨(R u18 (R u1 Z833 1) 18),Z1875,Z2901,Z3920⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4030 u23 23),(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1178 u119 119),Z2100,Z3339⟩,⟨⟨(R u65 Z449 65),Z4149,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u95 Z1379 95),(R (R u110 Z2377 110) u112 112),Z3642⟩,⟨Z653,(R (R u95 Z1600 95) u96 96),Z2706,Z3837⟩,⟨Z917,(R u34 Z1917 34),Z2948,Z3941⟩⟩,⟨⟨⟨Z288,Z4051,Z288,Z288⟩,Z1235,(R u98 Z2151 98),Z3462⟩,⟨Z524,Z1430,(R (R u48 (R Z2458 u46 46) 48) u64 64),Z3718⟩,⟨(R Z749 u31 31),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u114 114),Z2756,Z3874⟩,⟨(R u18 Z972 18),(R Z1979 u55 55),Z2992,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3985,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1059,(R u48 Z2025 48),Z3112⟩,⟨⟨Z344,Z4101,Z344,Z344⟩,(R u18 Z1290 18),Z2226,Z3559⟩,⟨Z565,(R u95 Z1487 95),(R (R Z2619 u55 55) u59 59),Z3773⟩,⟨(R u32 Z791 32),(R u34 Z1810 34),(R Z2805 u114 114),Z3904⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4014,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1107 82),Z2070,Z3317⟩,⟨⟨(R u1 Z411 1),Z4123,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1341,(R Z2302 u61 61),Z3615⟩,⟨Z631,Z1533,Z2665,Z3810⟩,⟨(R u82 (R u65 Z859 65) 82),Z1882,(R (R Z2909 u119 119) u128 128),Z3924⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4034,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1199 32),Z2109,Z3385⟩,⟨⟨Z460,Z4156,Z460,Z460⟩,Z1398,(R u63 (R u48 Z2385 48) 63),Z3663⟩,⟨Z664,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2724 u55 55) u61 61),Z3847⟩,⟨(R Z940 u23 23),(R u98 Z1937 98),(R (R Z2964 u123 123) u125 125),Z3945⟩⟩,⟨⟨⟨Z305,Z4057,Z305,Z305⟩,Z1247,Z2172,Z3488⟩,⟨Z530,(R Z1443 u96 96),Z2488,Z3725⟩,⟨(R u95 Z762 95),Z1763,Z2767,Z3878⟩,⟨(R u18 Z983 18),Z1985,Z2998,Z3965⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3995,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1070,(R u48 Z2031 48),(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z353,Z4108,Z353,Z353⟩,(R u18 Z1302 18),Z2231,Z3574⟩,⟨Z612,(R u32 Z1501 32),Z2630,Z3787⟩,⟨(R u48 (R u32 Z796 32) 48),Z1854,Z2875,Z3912⟩⟩,⟨⟨⟨Z172,(R Z4018 u23 23),Z172,Z172⟩,(R u82 Z1120 82),Z2083,Z3323⟩,⟨⟨(R u1 Z423 1),Z4129,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1363 u31 31) u59 59),(R u110 Z2361 110),Z3619⟩,⟨Z637,Z1546,Z2678,Z3823⟩,⟨(R u18 (R Z900 u2 2) 18),Z1893,Z2920,Z3932⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4040,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1211,(R Z2115 u97 97),Z3437⟩,⟨⟨Z498,Z4160,Z498,Z498⟩,Z1403,(R u63 Z2394 63),Z3680⟩,⟨(R Z694 u46 46),(R u34 (R u1 Z1663 1) 34),Z2745,Z3858⟩,⟨Z961,(R u110 (R u98 Z1948 98) 110),Z2969,Z3951⟩⟩,⟨⟨⟨Z318,Z4062,Z318,Z318⟩,Z1256,(R Z2191 u59 59),Z3495⟩,⟨Z539,Z1453,Z2513,Z3737⟩,⟨Z777,Z1768,Z2779,Z3882⟩,⟨(R u82 Z1000 82),(R Z2006 u111 111),Z3007,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4006,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1081 18),Z2047,(R (R (R Z3198 u46 46) u61 61) u64 64)⟩,⟨⟨Z400,Z4112,Z400,Z400⟩,(R u82 Z1316 82),(R u48 Z2241 48),Z3579⟩,⟨(R Z617 u108 108),Z1506,(R (R Z2645 u119 119) u123 123),Z3793⟩,⟨Z808,Z1867,(R (R Z2883 u55 55) u64 64),Z3916⟩⟩,⟨⟨⟨Z194,(R Z4024 u23 23),Z194,Z194⟩,Z1158,Z2091,Z3328⟩,⟨⟨(R u65 Z441 65),Z4141,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u95 Z1368 95),(R u110 Z2365 110),Z3635⟩,⟨Z643,(R u127 (R u95 Z1595 95) 127),(R (R Z2696 u100 100) u114 114),Z3830⟩,⟨(R u82 Z906 82),(R Z1903 u97 97),(R (R Z2934 u59 59) u61 61),Z3937⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4046,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1218,(R u34 Z2131 34),Z3447⟩,⟨⟨Z513,Z4164,Z513,Z513⟩,(R u32 Z1413 32),(R u63 Z2401 63),Z3697⟩,⟨Z726,(R u34 Z1719 34),(R (R Z2750 u119 119) u125 125),Z3863⟩,⟨Z967,Z1959,Z2978,Z3957⟩⟩,⟨⟨⟨Z330,Z4081,Z330,Z330⟩,Z1268,Z2211,Z3505⟩,⟨Z547,(R (R Z1469 u31 31) u61 61),(R (R Z2539 u97 97) u114 114),Z3756⟩,⟨(R u48 Z781 48),Z1790,Z2787,Z3886⟩,⟨(R u82 Z1011 82),Z2011,Z3071,Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3982 u23 23),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1044 u23 23),(R u48 Z2019 48),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z340,Z4095,Z340,Z340⟩,Z1282,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3525⟩,⟨Z558,(R u95 Z1475 95),Z2594,Z3763⟩,⟨(R u48 (R u32 Z787 32) 48),(R (R Z1796 u97 97) u100 100),Z2795,(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4011,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1089 18),Z2064,(R u110 Z3222 110)⟩,⟨⟨Z405,Z4120,Z405,Z405⟩,(R u82 Z1329 82),(R (R Z2297 u46 46) u61 61),Z3602⟩,⟨Z625,(R u32 Z1515 32),Z2654,Z3803⟩,⟨(R u18 (R u1 Z836 1) 18),Z1877,(R (R Z2906 u119 119) u128 128),Z3921⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4031 u23 23),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1182,Z2102,Z3341⟩,⟨⟨(R u65 Z450 65),Z4151,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1391 u123 123),(R (R u110 Z2378 110) u112 112),Z3644⟩,⟨Z657,(R u32 Z1617 32),Z2707,Z3840⟩,⟨Z926,(R u34 Z1918 34),(R (R Z2959 u123 123) u125 125),Z3942⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4053,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1236,(R u110 (R u98 Z2160 98) 110),Z3463⟩,⟨Z525,Z1436,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3719⟩,⟨(R Z750 u31 31),Z1746,Z2757,Z3875⟩,⟨(R u18 Z974 18),(R Z1982 u55 55),Z2994,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3986,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1064,(R u48 Z2026 48),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z345,Z4103,Z345,Z345⟩,(R u18 Z1293 18),(R u48 Z2228 48),Z3560⟩,⟨Z588,Z1490,(R (R Z2620 u55 55) u59 59),Z3774⟩,⟨(R u48 Z792 48),(R u34 Z1811 34),Z2859,Z3906⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4015,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1109 82),Z2076,Z3318⟩,⟨⟨(R u1 Z417 1),Z4125,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1343,(R u110 Z2307 110),Z3616⟩,⟨Z632,Z1535,Z2670,Z3813⟩,⟨(R u82 (R u65 Z862 65) 82),Z1886,(R (R Z2910 u119 119) u128 128),Z3928⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4036,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1200 32),(R Z2111 u97 97),Z3390⟩,⟨⟨Z472,Z4157,Z472,Z472⟩,(R u32 Z1399 32),(R u63 (R u48 Z2388 48) 63),Z3665⟩,⟨Z665,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2726 u55 55) u61 61),Z3848⟩,⟨Z950,(R u110 (R u98 Z1942 98) 110),Z2965,Z3947⟩⟩,⟨⟨⟨Z307,Z4059,Z307,Z307⟩,Z1248,Z2174,Z3489⟩,⟨Z531,(R Z1445 u96 96),Z2499,Z3726⟩,⟨(R u95 Z764 95),Z1764,Z2768,Z3879⟩,⟨(R u18 Z985 18),Z1991,Z3001,Z3967⟩⟩⟩,⟨⟨⟨⟨Z88,Z3997,Z88,Z88⟩,Z1074,Z2034,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z377,Z4109,Z377,Z377⟩,(R u18 Z1303 18),(R u48 Z2235 48),Z3575⟩,⟨(R Z613 u108 108),(R u32 Z1502 32),Z2636,Z3789⟩,⟨(R u48 (R u32 Z797 32) 48),Z1855,Z2878,Z3913⟩⟩,⟨⟨⟨Z184,(R Z4020 u23 23),Z184,Z184⟩,(R u82 Z1121 82),Z2086,Z3324⟩,⟨⟨(R u1 Z424 1),Z4130,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1364 u31 31) u59 59),(R u110 Z2362 110),Z3620⟩,⟨Z638,(R Z1547 u96 96),Z2680,Z3826⟩,⟨(R u82 Z901 82),Z1894,Z2922,Z3934⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4042,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1212,Z2117,Z3439⟩,⟨⟨Z504,Z4161,Z504,Z504⟩,Z1404,(R u63 Z2396 63),Z3684⟩,⟨(R Z695 u46 46),(R u34 (R u1 Z1666 1) 34),(R (R Z2747 u119 119) u125 125),Z3859⟩,⟨Z962,(R u110 (R u98 Z1949 98) 110),Z2971,Z3953⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4063,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1259,(R Z2193 u59 59),Z3496⟩,⟨Z542,Z1455,Z2525,Z3738⟩,⟨Z778,Z1769,Z2781,Z3883⟩,⟨(R u82 Z1007 82),(R (R Z2008 u111 111) u119 119),(R Z3015 u114 114),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4007,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1082 18),Z2053,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z401,Z4113,Z401,Z401⟩,(R u82 Z1319 82),(R u48 Z2242 48),Z3589⟩,⟨Z618,Z1507,(R (R Z2646 u119 119) u123 123),Z3794⟩,⟨Z814,Z1868,(R (R Z2884 u55 55) u64 64),Z3917⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4026 u23 23),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u95 Z1160 95),Z2093,Z3333⟩,⟨⟨(R u65 Z443 65),Z4143,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1370,(R u110 Z2374 110),Z3637⟩,⟨Z646,(R u127 (R u95 Z1597 95) 127),(R (R Z2697 u100 100) u114 114),Z3831⟩,⟨(R u82 Z907 82),Z1905,(R (R Z2935 u59 59) u61 61),Z3938⟩⟩,⟨⟨⟨Z275,Z4047,Z275,Z275⟩,Z1224,(R u34 Z2132 34),Z3452⟩,⟨⟨Z518,Z4165,Z518,Z518⟩,Z1424,(R u63 Z2402 63),Z3703⟩,⟨Z735,(R u34 Z1720 34),(R (R Z2752 u119 119) u125 125),Z3866⟩,⟨Z969,Z1962,Z2989,Z3958⟩⟩,⟨⟨⟨Z332,Z4083,Z332,Z332⟩,Z1271,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3506⟩,⟨Z548,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3758⟩,⟨(R u32 Z783 32),Z1791,Z2788,Z3895⟩,⟨Z1021,(R u48 Z2013 48),Z3085,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3983,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1046 u23 23),(R u48 Z2020 48),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z341,Z4097,Z341,Z341⟩,Z1286,(R (R Z2222 u111 111) u123 123),Z3546⟩,⟨Z559,(R u95 Z1484 95),(R (R Z2615 u55 55) u59 59),Z3764⟩,⟨(R u32 Z789 32),(R u34 Z1801 34),(R Z2802 u114 114),Z3901⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4012,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1094 18),Z2065,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z406,Z4121,Z406,Z406⟩,(R u82 Z1332 82),(R (R Z2299 u46 46) u61 61),Z3613⟩,⟨Z628,(R u32 Z1516 32),Z2655,Z3806⟩,⟨(R u18 (R u1 Z838 1) 18),Z1880,(R (R Z2907 u119 119) u128 128),(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4032 u23 23),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1196 32),Z2103,Z3372⟩,⟨⟨(R u65 Z452 65),Z4154,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1394,(R (R u110 Z2379 110) u112 112),Z3651⟩,⟨Z659,(R u32 Z1618 32),(R (R Z2721 u55 55) u61 61),Z3841⟩,⟨Z937,(R u98 Z1932 98),(R (R Z2960 u123 123) u125 125),(R Z3943 u23 23)⟩⟩,⟨⟨⟨Z300,Z4054,Z300,Z300⟩,Z1239,(R u110 (R u98 Z2161 98) 110),Z3465⟩,⟨Z528,Z1440,(R (R u48 Z2460 48) u64 64),Z3722⟩,⟨Z751,Z1752,Z2761,Z3876⟩,⟨(R u18 Z981 18),(R Z1983 u55 55),Z2995,(R Z3963 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3993,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1065,(R u48 Z2028 48),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z346,Z4104,Z346,Z346⟩,(R u18 Z1297 18),(R u48 Z2229 48),Z3561⟩,⟨Z590,(R Z1498 u125 125),Z2623,Z3784⟩,⟨(R u48 (R u32 Z793 32) 48),(R u34 Z1813 34),Z2871,Z3908⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4016,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1113 82),Z2077,Z3319⟩,⟨⟨(R u1 Z420 1),Z4127,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1344,Z2320,Z3617⟩,⟨Z633,Z1536,Z2671,Z3816⟩,⟨(R u82 (R u65 Z864 65) 82),Z1888,(R Z2911 u128 128),Z3929⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4038,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u32 Z1202 32),(R Z2112 u97 97),Z3395⟩,⟨⟨Z486,Z4158,Z486,Z486⟩,(R u32 Z1400 32),(R u63 (R u48 Z2390 48) 63),Z3668⟩,⟨Z671,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2732,Z3849⟩,⟨Z952,(R u98 Z1943 98),Z2966,Z3949⟩⟩,⟨⟨⟨Z309,Z4060,Z309,Z309⟩,Z1251,Z2179,Z3491⟩,⟨Z532,Z1447,Z2511,Z3733⟩,⟨(R u95 Z767 95),Z1765,Z2769,Z3880⟩,⟨(R u82 Z997 82),Z1997,Z3003,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3998,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1076,Z2040,Z3177⟩,⟨⟨Z386,Z4110,Z386,Z386⟩,(R u18 Z1305 18),(R u48 Z2236 48),Z3577⟩,⟨(R Z614 u108 108),(R u32 Z1503 32),(R (R Z2641 u119 119) u123 123),Z3791⟩,⟨Z804,Z1860,(R (R Z2880 u55 55) u64 64),Z3914⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z4022 u23 23),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,Z1126,Z2088,Z3325⟩,⟨⟨(R u1 Z426 1),Z4131,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1366 u31 31) u59 59),(R u110 Z2363 110),Z3632⟩,⟨Z639,(R u127 (R u95 Z1592 95) 127),Z2682,Z3827⟩,⟨(R u82 Z902 82),Z1898,Z2932,Z3935⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4044,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1214,(R u34 Z2119 34),Z3445⟩,⟨⟨(R Z510 u66 66),Z4162,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u32 Z1407 32),(R u63 Z2398 63),Z3686⟩,⟨Z718,(R u34 (R u1 Z1668 1) 34),(R (R Z2748 u119 119) u125 125),Z3860⟩,⟨Z964,(R u98 Z1950 98),Z2972,Z3955⟩⟩,⟨⟨⟨Z328,Z4064,Z328,Z328⟩,Z1260,(R Z2195 u59 59),Z3498⟩,⟨Z543,Z1464,(R (R Z2537 u97 97) u114 114),Z3739⟩,⟨Z779,Z1770,Z2782,Z3884⟩,⟨(R u82 Z1009 82),(R (R Z2009 u111 111) u119 119),(R Z3016 u114 114),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4008,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1083 18),(R (R Z2058 u100 100) u112 112),(R (R (R Z3200 u46 46) u61 61) u64 64)⟩,⟨⟨Z402,Z4114,Z402,Z402⟩,(R u82 Z1323 82),Z2247,Z3591⟩,⟨Z619,Z1510,Z2647,Z3799⟩,⟨(R (R Z827 u96 96) u112 112),Z1872,Z2897,Z3918⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4028 u23 23),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u95 Z1166 95),Z2094,Z3335⟩,⟨⟨(R u65 Z446 65),Z4145,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u95 Z1372 95),(R u110 Z2375 110),Z3639⟩,⟨Z648,(R u127 (R u95 Z1598 95) 127),(R (R Z2699 u100 100) u114 114),Z3833⟩,⟨(R u82 Z910 82),(R u34 Z1906 34),(R (R Z2938 u59 59) u61 61),Z3939⟩⟩,⟨⟨⟨Z277,Z4048,Z277,Z277⟩,Z1227,(R u34 Z2137 34),Z3456⟩,⟨⟨Z519,Z4166,Z519,Z519⟩,Z1428,(R u48 Z2453 48),Z3706⟩,⟨(R Z747 u31 31),(R u34 (R Z1729 u2 2) 34),Z2753,Z3868⟩,⟨Z970,Z1965,Z2990,Z3959⟩⟩,⟨⟨⟨Z333,Z4087,Z333,Z333⟩,Z1274,(R (R Z2218 u108 108) u111 111),Z3517⟩,⟨Z551,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3759⟩,⟨(R u48 Z784 48),Z1792,Z2789,Z3897⟩,⟨Z1023,Z2014,Z3087,Z3979⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
