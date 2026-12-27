import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2387277 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1482805) (lf 136903762043093) (lf 3482023)) (node (lf 7674638256168252850312) (lf 1548349) (lf 1612345848116297798) (lf 126456051843126)) (node (lf 221203) (lf 15638143177) (lf 203416228479026) (lf 221203)) (node (lf 7046897705) (lf 132505178546321) (lf 3211559) (lf 7046897705))) (node (node (lf 13356032135) (lf 31339772796967) (lf 6241804363) (lf 3416479)) (node (lf 86321931657363) (lf 11806492703664571351088) (lf 66528037642313) (lf 126458870415456)) (node (lf 8117414157133615890572) (lf 7315529805) (lf 136905641238745) (lf 8117414157133615890572)) (node (lf 11544125578) (lf 14363025554) (lf 3522881) (lf 11544125578))) (node (node (lf 11476787339) (lf 66524279136281) (lf 123709890863261) (lf 131951059927056)) (node (lf 100615582834823) (lf 1745101) (lf 199018853187658) (lf 100615582834823)) (node (lf 123705863938193) (lf 114912858267791) (lf 16443613373) (lf 123705863938193)) (node (lf 96768433111182) (lf 14832803989) (lf 3473751) (lf 96768433111182))) (node (node (lf 113809185431691) (lf 106115288703129) (lf 106389051217826615441096736) (lf 123155772080156)) (node (lf 119307817394327) (lf 118211393151111) (lf 13577380161132188991568) (lf 119307817394327)) (node (lf 1368103) (lf 62127843385361) (lf 3449251) (lf 1368103)) (node (lf 12953460881) (lf 972895731106496662) (lf 3424615) (lf 12953460881)))) (node (node (node (lf 9799024774) (lf 3825639445) (lf 123709622509721) (lf 3539315)) (node (lf 5570224147) (lf 4094074909) (lf 128108608413863) (lf 117660629778496)) (node (lf 10403070090) (lf 1663051) (lf 1675405039931916340) (lf 10403070090)) (node (lf 15637749927) (lf 8855378520966094717072) (lf 3473719) (lf 15637749927))) (node (node (lf 92919001391241) (lf 1396146124410372118) (lf 1558297154291318810) (lf 3441023)) (node (lf 117110136348821) (lf 106115557171377) (lf 136905372803303) (lf 136354877866086)) (node (lf 53328528777241) (lf 15906480331) (lf 136905574121688) (lf 53328528777241)) (node (lf 11879686315) (lf 7852433491) (lf 3227973) (lf 11879686315))) (node (node (lf 13624500363) (lf 66524816023593) (lf 1008927826794610844) (lf 100065759117336)) (node (lf 118209782145159) (lf 56630151028807) (lf 1941613) (lf 118209782145159)) (node (lf 123708011454617) (lf 114363102445710) (lf 25636634718) (lf 123708011454617)) (node (lf 1450033) (lf 48934106587159) (lf 3359067) (lf 1450033))) (node (node (lf 13892706439) (lf 136902151184553) (lf 123709890961617) (lf 1490998)) (node (lf 119307280490633) (lf 1035945575462789254) (lf 132507057856721) (lf 119307280490633)) (node (lf 1324114368224616454) (lf 114912858316945) (lf 3383707) (lf 1324114368224616454)) (node (lf 132504104607917) (lf 53332287348821) (lf 3359083) (lf 132504104607917)))) (node (node (node (lf 4764917767) (lf 12148170901) (lf 136904298930389) (lf 3252619)) (node (lf 10403111059) (lf 12953559213) (lf 127558852591782) (lf 136352327729216)) (node (lf 103914386186389) (lf 113813212455051) (lf 136355885252788) (lf 103914386186389)) (node (lf 12416524425) (lf 696403) (lf 3391803) (lf 12416524425))) (node (node (lf 900812294115631238) (lf 101167352037526) (lf 6510321741) (lf 83572547584016)) (node (lf 1237015) (lf 869298094524989600) (lf 136904835915945) (lf 1237015)) (node (lf 35736342700049) (lf 14027432077) (lf 136904768684216) (lf 35736342700049)) (node (lf 15906250925) (lf 14564368595) (lf 3211591) (lf 15906250925))) (node (node (lf 95118293049483) (lf 101717107974297) (lf 778327) (lf 123155503644696)) (node (lf 48932092846101) (lf 12027664488512367419398) (lf 16175177933) (lf 48932092846101)) (node (lf 1008911880453062800) (lf 53331750412361) (lf 8657969249) (lf 1008911880453062800)) (node (lf 62126769446953) (lf 12617996333166656798742) (lf 3490139) (lf 62126769446953))) (node (node (lf 114909770817679) (lf 9150418326558640242840) (lf 123709823844560) (lf 1835104)) (node (lf 6789122479188201341064) (lf 7047028807) (lf 132506990739664) (lf 6789122479188201341064)) (node (lf 12282290311) (lf 132506252353743) (lf 3490073) (lf 12282290311)) (node (lf 132503030800529) (lf 48934106505241) (lf 3506539) (lf 132503030800529)))) (node (node (node (lf 11208351879) (lf 16443187381) (lf 123709622395033) (lf 3473785)) (node (lf 14161240211) (lf 1581121) (lf 62129454243913) (lf 123159664394326)) (node (lf 8117288054694580748428) (lf 5436448843) (lf 13872528070710125199448) (lf 8117288054694580748428)) (node (lf 1400875) (lf 118211795902611) (lf 3375425) (lf 1400875))) (node (node (lf 10403029131) (lf 35737953558569) (lf 53332555702301) (lf 105562780467216)) (node (lf 10256632912558071889926) (lf 106115221553312) (lf 1117020816129196200) (lf 10256632912558071889926)) (node (lf 88521223381137) (lf 1695823) (lf 2007229) (lf 88521223381137)) (node (lf 11879637135) (lf 14832836821) (lf 3490127) (lf 11879637135))) (node (node (lf 918820095555379338) (lf 136902151184567) (lf 53332555800657) (lf 1277980)) (node (lf 84122774184073) (lf 127007486189767) (lf 131957301805228) (lf 84122774184073)) (node (lf 1417385) (lf 62127843434513) (lf 3187075) (lf 1417385)) (node (lf 16174686381) (lf 118211661586583) (lf 3514795) (lf 16174686381))) (node (node (lf 6493974569610265067656) (lf 172627352502314) (lf 1013430876934635680) (lf 105565330604086)) (node (lf 7969822190145161576584) (lf 15638012103) (lf 1085497268139327664) (lf 7969822190145161576584)) (node (lf 3288670247) (lf 123709085556881) (lf 3260709) (lf 3288670247)) (node (lf 450611) (lf 53332287234073) (lf 3342701) (lf 450611))))) (node (node (node (node (lf 1138823) (lf 3825639475) (lf 119311441764505) (lf 3391859)) (node (lf 7674638256168252833928) (lf 4362575925) (lf 1612345848116297766) (lf 131953610063926)) (node (lf 221195) (lf 14564270217) (lf 2007157) (lf 221195)) (node (lf 11879653543) (lf 132506252353681) (lf 3359031) (lf 11879653543))) (node (node (lf 22541666230281) (lf 1396146674501828646) (lf 6241804315) (lf 3359103)) (node (lf 99516339658901) (lf 11806492703664571351072) (lf 66528037642281) (lf 131956428636256)) (node (lf 1318945) (lf 7315628109) (lf 136905641238713) (lf 1318945)) (node (lf 1417261) (lf 1744981) (lf 3547567) (lf 1417261))) (node (node (lf 13624270987) (lf 35737953542169) (lf 15101304989) (lf 136349106503696)) (node (lf 118207768879239) (lf 14228750536) (lf 199018853187626) (lf 118207768879239)) (node (lf 123708011454621) (lf 113813078204559) (lf 15906611389) (lf 123708011454621)) (node (lf 11812552846) (lf 16443416725) (lf 3490135) (lf 11812552846))) (node (node (lf 9731956871) (lf 136902151184565) (lf 106390194929471084095537184) (lf 126454307012636)) (node (lf 101715094462601) (lf 127008023044231) (lf 13577380161132188991536) (lf 101715094462601)) (node (lf 56628540153895) (lf 62128917192721) (lf 3482023) (lf 56628540153895)) (node (lf 16174817457) (lf 118761685827734) (lf 3457383) (lf 16174817457)))) (node (node (node (lf 2617368583) (lf 7852204085) (lf 136903762043081) (lf 3228021)) (node (lf 10134659219) (lf 106115557138589) (lf 15571148998) (lf 123158187999296)) (node (lf 51131384569877) (lf 630859) (lf 16712114389) (lf 51131384569877)) (node (lf 12416589993) (lf 8855446076609772716176) (lf 3506487) (lf 12416589993))) (node (node (lf 110511187435657) (lf 101717107859607) (lf 1558297153620230170) (lf 3473791)) (node (lf 954848893111279762) (lf 106115557171361) (lf 132506789404873) (lf 136355548954736)) (node (lf 35736342732817) (lf 13758980237) (lf 136905574121656) (lf 35736342732817)) (node (lf 12684992683) (lf 6241853525) (lf 3293509) (lf 12684992683))) (node (node (lf 7453250302387237781643) (lf 66524816023577) (lf 794719) (lf 105563317338136)) (node (lf 819738705199775878) (lf 56630687948871) (lf 7584194637) (lf 819738705199775878)) (node (lf 123708011454609) (lf 113813011087502) (lf 8658034801) (lf 123708011454609)) (node (lf 35737416605713) (lf 47834326425623) (lf 3391835) (lf 35737416605713))) (node (node (lf 927820697673220230) (lf 136902151184537) (lf 123709890961569) (lf 1572928)) (node (lf 101715631349897) (lf 1646665) (lf 132507057856689) (lf 101715631349897)) (node (lf 12282306727) (lf 123709085573321) (lf 3277077) (lf 12282306727)) (node (lf 132503030833297) (lf 53332287348809) (lf 3391851) (lf 132503030833297)))) (node (node (node (lf 4765048839) (lf 16443154611) (lf 123709622493337) (lf 3375481)) (node (lf 12013723795) (lf 12953559197) (lf 15503769766) (lf 123159127523406)) (node (lf 121506572181645) (lf 13691871370) (lf 2039929) (lf 121506572181645)) (node (lf 15637881001) (lf 712787) (lf 3440955) (lf 15637881001))) (node (node (lf 900812294652502150) (lf 100617260679318) (lf 6510321693) (lf 85771570872336)) (node (lf 47832447000599) (lf 106115490054320) (lf 136905372803273) (lf 47832447000599)) (node (lf 53328528744465) (lf 15906611405) (lf 1121530463204868280) (lf 53328528744465)) (node (lf 15906349229) (lf 14832804051) (lf 3408207) (lf 15906349229))) (node (node (lf 95118293082253) (lf 136901614297269) (lf 778319) (lf 126454038577176)) (node (lf 48932092911641) (lf 12027736546106405347334) (lf 16175177901) (lf 48932092911641)) (node (lf 1008911880453030032) (lf 44535523123217) (lf 8657969217) (lf 1008911880453030032)) (node (lf 62126769446929) (lf 12617996332616565440534) (lf 3318163) (lf 62126769446929))) (node (node (lf 114909770817673) (lf 9150449853405299277976) (lf 123709823844512) (lf 1884262)) (node (lf 7969714099905612644488) (lf 7047159881) (lf 132506990739632) (lf 7969714099905612644488)) (node (lf 15503646887) (lf 123709085573265) (lf 3522845) (lf 15503646887)) (node (lf 132504104607889) (lf 66526426882073) (lf 3539307) (lf 132504104607889)))) (node (node (node (lf 13355835527) (lf 12685058197) (lf 136904298930329) (lf 3539321)) (node (lf 14161436819) (lf 35738222010417) (lf 62129454243881) (lf 126458199326806)) (node (lf 8117414157133615939732) (lf 6241755211) (lf 13872528070710125199416) (lf 8117414157133615939732)) (node (lf 368683) (lf 14363033811) (lf 3440961) (lf 368683))) (node (node (lf 11476770955) (lf 35737953558553) (lf 15101305045) (lf 117657408552976)) (node (lf 10256777027746147745798) (lf 178126521466952) (lf 1117024664621220008) (lf 10256777027746147745798)) (node (lf 106113677893785) (lf 12322848423588720623686) (lf 1941725) (lf 106113677893785)) (node (lf 11476983951) (lf 16443449557) (lf 3359063) (lf 11476983951))) (node (node (lf 918828891648401546) (lf 101717107875993) (lf 53332555800609) (lf 100066027552796)) (node (lf 101715094462613) (lf 127008023060679) (lf 1974385) (lf 101715094462613)) (node (lf 1482921) (lf 62128917192781) (lf 3195139) (lf 1482921)) (node (lf 12953460905) (lf 118761685926086) (lf 3539297) (lf 12953460905))) (node (node (lf 7674566190327676371080) (lf 172627352502298) (lf 843875) (lf 113261912113206)) (node (lf 7969822190145161560200) (lf 14564335817) (lf 203417436569682) (lf 7969822190145161560200)) (node (lf 3825541159) (lf 132505178579089) (lf 3309861) (lf 3825541159)) (node (lf 417811) (lf 66526963769369) (lf 3285391) (lf 417811))))) (node (node (node (node (lf 1204359) (lf 7852171315) (lf 123709622509769) (lf 3424627)) (node (lf 1204243) (lf 4362575917) (lf 1612345848116068390) (lf 136351656640566)) (node (lf 10470252690) (lf 15638012041) (lf 8121131093) (lf 10470252690)) (node (lf 12416524455) (lf 8855446076609906966728) (lf 3408183) (lf 12416524455))) (node (node (lf 84122371432583) (lf 1396146674501828630) (lf 1558297154291384394) (lf 3383707)) (node (lf 117108525703317) (lf 11806492703664571285536) (lf 13282196222757367775272) (lf 136354475212896)) (node (lf 18143888220177) (lf 14027432139) (lf 136905641107641) (lf 18143888220177)) (node (lf 3288702989) (lf 5973385299) (lf 3178821) (lf 3288702989))) (node (node (lf 11476885643) (lf 66524816023605) (lf 14832803997) (lf 85772107743256)) (node (lf 118209782161559) (lf 1630279) (lf 199018852991018) (lf 118209782161559)) (node (lf 106113677861009) (lf 114363102478534) (lf 134156258083004) (lf 106113677861009)) (node (lf 11812520078) (lf 9003002018649834406036) (lf 3539287) (lf 11812520078))) (node (node (lf 13892722831) (lf 136901614280857) (lf 106390194929471084095471648) (lf 131951865233436)) (node (lf 119307280507017) (lf 963883583378350214) (lf 13577380161132188794928) (lf 119307280507017)) (node (lf 56628540137479) (lf 123709085573325) (lf 3514795) (lf 56628540137479)) (node (lf 16174686353) (lf 118211594469526) (lf 3506535) (lf 16174686353)))) (node (node (node (lf 4764852231) (lf 12416622771) (lf 119311441666201) (lf 3277173)) (node (lf 10403094675) (lf 12953559221) (lf 15571148966) (lf 126456722931776)) (node (lf 85837127663781805736280084) (lf 647243) (lf 16712114357) (lf 85837127663781805736280084)) (node (lf 11879653513) (lf 1728595) (lf 3522871) (lf 11879653513))) (node (node (lf 110512261243017) (lf 101167352135846) (lf 1810525) (lf 3506559)) (node (lf 954862087250813074) (lf 106115557105825) (lf 132506789404841) (lf 954862087250813074)) (node (lf 53328528777233) (lf 14832771277) (lf 136905573990584) (lf 53328528777233)) (node (lf 15906218155) (lf 5973385237) (lf 3342661) (lf 15906218155))) (node (node (lf 86321394720907) (lf 66524279021593) (lf 6510338135) (lf 113259898847256)) (node (lf 963853893275631750) (lf 47834057990151) (lf 7584194605) (lf 963853893275631750)) (node (lf 864779649611399312) (lf 1712209) (lf 8658034785) (lf 864779649611399312)) (node (lf 62126769446957) (lf 12617996333166656897094) (lf 3440987) (lf 62126769446957))) (node (node (lf 1187857) (lf 7084382990303170461848) (lf 123709890896033) (lf 1687630)) (node (lf 119309428072601) (lf 5436416071) (lf 132507057660081) (lf 119309428072601)) (node (lf 15503532199) (lf 132505178595529) (lf 3162391) (lf 15503532199)) (node (lf 106114751733905) (lf 66526963769431) (lf 3441003) (lf 106114751733905)))) (node (node (node (lf 9597689991) (lf 12685090997) (lf 136903762026649) (lf 3424633)) (node (lf 14161207443) (lf 12685058205) (lf 1908841) (lf 126457662455886)) (node (lf 121508719730837) (lf 13826089098) (lf 66528306077753) (lf 121508719730837)) (node (lf 15637749897) (lf 5839151123) (lf 3522875) (lf 15637749897))) (node (node (lf 2885902347) (lf 1515577) (lf 6241820701) (lf 1179664)) (node (lf 47832446984211) (lf 106115490054304) (lf 136905372803241) (lf 47832446984211)) (node (lf 53330676293657) (lf 15906480269) (lf 2007277) (lf 53330676293657)) (node (lf 8707709976289488486540) (lf 16443416787) (lf 3440975) (lf 8707709976289488486540))) (node (node (lf 112710479126669) (lf 106115288719529) (lf 6376054863) (lf 131951596797976)) (node (lf 84626873552489231146975240) (lf 12027736550504451858438) (lf 132507057627309) (lf 84626873552489231146975240)) (node (lf 8265006124671490523280) (lf 62128917192783) (lf 8657838145) (lf 8265006124671490523280)) (node (lf 12953460909) (lf 119311441748119) (lf 3375457) (lf 12953460909))) (node (node (lf 114910844559497) (lf 4094058539) (lf 123709823778976) (lf 1966192)) (node (lf 7969822190145161576596) (lf 14027399367) (lf 132506990543024) (lf 7969822190145161576596)) (node (lf 15503515783) (lf 132505178595473) (lf 3178789) (lf 15503515783)) (node (lf 8855301943827363070096) (lf 53332287332377) (lf 3178861) (lf 8855301943827363070096)))) (node (node (node (lf 11208417415) (lf 9002857885867424759956) (lf 136903761928345) (lf 3187075)) (node (lf 1220629) (lf 35738222010401) (lf 66527500755017) (lf 131955757547606)) (node (lf 8117414157133615939724) (lf 7315497035) (lf 13872528070710125068344) (lf 8117414157133615939724)) (node (lf 352267) (lf 117661972979858) (lf 3473729) (lf 352267))) (node (node (lf 13624254603) (lf 66524816023607) (lf 123709890928797) (lf 123154966773776)) (node (lf 100615582834835) (lf 1679561) (lf 7315677227) (lf 100615582834835)) (node (lf 123705863938201) (lf 12322848423588720623630) (lf 1941693) (lf 123705863938201)) (node (lf 96768433111182) (lf 14564368533) (lf 3408215) (lf 96768433111182))) (node (node (lf 1171471) (lf 136901614297257) (lf 70925010313297) (lf 105563585773596)) (node (lf 119307280507029) (lf 118210990497927) (lf 62129722695761) (lf 119307280507029)) (node (lf 1482925) (lf 62127843418129) (lf 3326211) (lf 1482925)) (node (lf 11879653521) (lf 972895731106496662) (lf 3359079) (lf 11879653521))) (node (node (lf 7674638247921714299016) (lf 172627352436762) (lf 1892455) (lf 117659958689846)) (node (lf 1269787) (lf 15638077641) (lf 203417436569650) (lf 1269787)) (node (lf 3825606697) (lf 132506252353737) (lf 3326245) (lf 3825606697)) (node (lf 100617462112403) (lf 103972048106303450790821912) (lf 3375473) (lf 100617462112403))))) (node (node (node (node (lf 1204363) (lf 4094107701) (lf 136904298930391) (lf 3506547)) (node (lf 5570207763) (lf 4362575901) (lf 1612345298024710182) (lf 113262583201856)) (node (lf 10470252682) (lf 8560262142083443769480) (lf 8121131061) (lf 10470252682)) (node (lf 11342766217) (lf 8265082710607389065360) (lf 3424567) (lf 11342766217))) (node (node (lf 110511187370119) (lf 1396146674501730326) (lf 1558297154291384346) (lf 3408255)) (node (lf 117110136316053) (lf 11806492703664302850080) (lf 13282196226605859799080) (lf 131956831289446)) (node (lf 35736342732825) (lf 14832738507) (lf 136904835801273) (lf 35736342732825)) (node (lf 7315365933) (lf 6241820755) (lf 3195205) (lf 7315365933))) (node (node (lf 13624369291) (lf 66524279119897) (lf 14832738461) (lf 1245208)) (node (lf 118209782145171) (lf 47834058006599) (lf 199018181902378) (lf 118209782145171)) (node (lf 123705863905425) (lf 114363102478478) (lf 1056863) (lf 123705863905425)) (node (lf 11409866894) (lf 1761367) (lf 3211609) (lf 11409866894))) (node (node (lf 13892706443) (lf 106115288604825) (lf 106390194929471083827036192) (lf 136349911810076)) (node (lf 119309428007063) (lf 1035941177416278150) (lf 13577380161131920359472) (lf 119309428007063)) (node (lf 1324087979945549830) (lf 132505178595533) (lf 3547567) (lf 1324087979945549830)) (node (lf 106114751766673) (lf 1777753) (lf 3342697) (lf 106114751766673)))) (node (node (node (lf 2617434119) (lf 12685058227) (lf 136903762043033) (lf 3342709)) (node (lf 12013707411) (lf 106115557073053) (lf 127558852591782) (lf 131954281152576)) (node (lf 85837127663781805736280076) (lf 5302214667) (lf 16443416757) (lf 85837127663781805736280076)) (node (lf 15637815465) (lf 5839167571) (lf 3359035) (lf 15637815465))) (node (node (lf 756688309946753158) (lf 101167352135830) (lf 6510321749) (lf 3539327)) (node (lf 954862087519248530) (lf 106115288670369) (lf 136904835915977) (lf 954862087519248530)) (node (lf 53330676293661) (lf 15906513101) (lf 1121530463204868280) (lf 53330676293661)) (node (lf 12685025453) (lf 7852499029) (lf 3162439) (lf 12685025453))) (node (node (lf 112709673787531) (lf 106115288719541) (lf 6510338127) (lf 117657945423896)) (node (lf 963870385950048390) (lf 56630151012359) (lf 1639371844329504812) (lf 963870385950048390)) (node (lf 1008894837687255184) (lf 53331750412365) (lf 8658034753) (lf 1008894837687255184)) (node (lf 35737416572945) (lf 12617996333166656897046) (lf 3473755) (lf 35737416572945))) (node (node (lf 88520417992841) (lf 9150449853405433594024) (lf 123709622460577) (lf 1753174)) (node (lf 119309428007049) (lf 5973286983) (lf 132506789224625) (lf 119309428007049)) (node (lf 127005875314855) (lf 114912858284177) (lf 3375385) (lf 127005875314855)) (node (lf 132504104607913) (lf 53332287348761) (lf 3457387) (lf 132504104607913)))) (node (node (node (lf 10134610055) (lf 12416622741) (lf 136904298930377) (lf 3449251)) (node (lf 12013756563) (lf 12684992669) (lf 66528037642343) (lf 136353267253326)) (node (lf 6936696433977169445004) (lf 1679437) (lf 66527500640313) (lf 6936696433977169445004)) (node (lf 8560118009301034123400) (lf 679955) (lf 3350935) (lf 8560118009301034123400))) (node (node (lf 9597722763) (lf 35737953558581) (lf 6241755165) (lf 100065222246416)) (node (lf 47832446984199) (lf 106115489988768) (lf 1080992019110232232) (lf 47832446984199)) (node (lf 53330676293649) (lf 8707854109071898132620) (lf 2007261) (lf 53330676293649)) (node (lf 11879669903) (lf 14295916693) (lf 3457359) (lf 11879669903))) (node (node (lf 112711552966797) (lf 106115288719513) (lf 1843297) (lf 136349643374616)) (node (lf 84628054252200188107210772) (lf 118211393167559) (lf 15906480301) (lf 84628054252200188107210772)) (node (lf 160532187676712) (lf 53331750412305) (lf 3162371) (lf 160532187676712)) (node (lf 11879686289) (lf 119311441649815) (lf 3490145) (lf 11879686289))) (node (node (lf 114910844690577) (lf 3422904347) (lf 123709555343520) (lf 2031736)) (node (lf 7969822186296669536392) (lf 14564270279) (lf 132506722107568) (lf 7969822186296669536392)) (node (lf 1035927981128999046) (lf 132506252353741) (lf 3195173) (lf 1035927981128999046)) (node (lf 1466419) (lf 66526963769417) (lf 3244397) (lf 1466419)))) (node (node (node (lf 13355901063) (lf 1499191) (lf 9150593986187843240136) (lf 3219847)) (node (lf 10182981059645284720658) (lf 35737953509409) (lf 66527500754985) (lf 136353804124246)) (node (lf 8117414155484147122316) (lf 6241787981) (lf 13872528070709319761976) (lf 8117414155484147122316)) (node (lf 11611234443) (lf 14228807826) (lf 3506497) (lf 11611234443))) (node (node (lf 10403045515) (lf 31339772715033) (lf 15101305037) (lf 126453501706256)) (node (lf 118207768879251) (lf 1745097) (lf 6644391979) (lf 118207768879251)) (node (lf 106113677893777) (lf 12322848423588720590862) (lf 16443613405) (lf 106113677893777)) (node (lf 11812552870) (lf 16443482325) (lf 3424599) (lf 11812552870))) (node (node (lf 9731956875) (lf 136901614297241) (lf 53332287299617) (lf 113260167282716)) (node (lf 101715631349911) (lf 127008023109831) (lf 62129454063665) (lf 101715631349911)) (node (lf 12081004712) (lf 62128917192777) (lf 3350935) (lf 12081004712)) (node (lf 16174686377) (lf 118761685926038) (lf 3408231) (lf 16174686377))) (node (node (lf 7674638256168252850316) (lf 172626681348122) (lf 57731273252903) (lf 123157516910646)) (node (lf 237595) (lf 14027399305) (lf 203417436438578) (lf 237595)) (node (lf 7046832169) (lf 123709085524113) (lf 3162407) (lf 7046832169)) (node (lf 12081062034) (lf 123709622509781) (lf 3457393) (lf 12081062034))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ab61aa844f0675 0xd1a357c2fb0585 0x1772358c34b05ea 0x125c35246b38c4a) (w 0xfec32946b58d42 0x1ae631285988d6f 0x1aac35183fb0ca9 0x16862b385a08d77)) (q (w 0x1ade35486b70d41 0x166c30ac6170c29 0x1af620682c28b37 0x152235fc4970a31) (w 0x184a2b4c5690c46 0x189431146c18c4a 0x1b162a485d50d87 0x1acc30946c788ce))) (q (q (w 0x125c35f84810d93 0x163e312858e8d97 0x18fe35383630c7d 0x1b3633a83630c69) (w 0x55c2d585d30af5 0x158c2f146cf8576 0x184a369c4870da3 0x1b562a486c38d86)) (q (w 0x1b042c146d78d7e 0x1b6611a822e8d83 0xd2236dc1890975 0xc9435746dd802e) (w 0x18942fe46df8692 0xda41b782c28dc3 0x1b9631685488dc7 0x1b9e2a485670c5d)))) (q (q (q (w 0xf8a374c0b1045d 0x1b7c1a546eb8186 0x1bb622586708dbf 0xa9c233851709cd) (w 0x1bbe2cc85d50bfa 0x12e2378c23d0445 0xd12379c2f90912 0xcbc27946f58622)) (q (w 0xbec1f146f789ee 0x1b842ee46f985ea 0xd9c16145dd89c2 0x13ca37dc2f505ce) (w 0x5cc24646fd8952 0x1a34380c4a90dff 0x1c0e348868f0cf2 0x11da382c40f0a61))) (q (q (w 0xa4c335470786e2 0x175e2ec85d68e13 0x18042db459f8b3e 0x1c2e0f782b88b6f) (w 0x19aa386c37d08ed 0x16e2387c6710aaa 0x15842c345b98bb2 0x161e31285c88ac3)) (q (w 0x18842c845c98baa 0x15ac2fd85788b23 0xb0a04fc09f02ae 0x11dc21f843b06d6) (w 0xb7c1a2456b88e6 0x18a631485488e23 0xb0c21f836508e9 0x1c4e2b584190826))))) (q (q (q (q (w 0xb0a373c6e70b19 0x1af238ac43f0876 0x1c08246bd8806 0x89c33c4105820e) (w 0x1c5e1b282c2820f 0x162a2c1c6250b05 0x185c2df45658aca 0x16ee31285ba8b7f)) (q (w 0x70a2dfc5bf0b69 0x75415b4719833e 0x8ca38ec2910e37 0x16ec2ea471f82e6) (w 0x1c86207852c8b77 0x19fc345823d0d49 0x1c960ea815e8e47 0xada393c5a50575))) (q (q (w 0x157c2be47298522 0x76c392455f82ae 0x167e2cf82a48afb 0x1612392c1e30565) (w 0xdf438a472b8b22 0x1cbe31085ca8e5b 0x153c33b47318b7a 0xddc23847338cd6)) (q (w 0x142c25987150586 0x1a7a39ac52d0a62 0x154c34847378a9e 0x153433b47398a96) (w 0x1544352473b8ce2 0x1534348473d8a96 0x153c352473f8d16 0x1ca239fc73f0aaa)))) (q (q (q (w 0x1702394c15f0afa 0x19c1a447418da2 0xa440f482b68e87 0xf0408a80ae8e8b) (w 0x16d208ac08b0436 0x1144337421b8c2e 0x1d260b981c68e8f 0xd241a382e90092)) (q (w 0x1ae4311474b80ce 0x1212311c549054a 0x1bec27b46b9892e 0x100c1cc83de8e9b) (w 0x13cc17e84b88e9f 0x84c0ff475189ea 0x5ac0ed81c48ea7 0x18b62ec862c8eab))) (q (q (w 0x1cf4351854d0d55 0xbec18084f68e7b 0xbec192838a8eaf 0x17fa3acc3490696) (w 0xb041c5475b8ac6 0x18942f4438b857e 0x1d7630b86048c4b 0xd241a583250625)) (q (w 0x17a637085e88ebf 0x1612304c5670c11 0x64c18345858c42 0x1d8630e85568dc3) (w 0x13d2301c6210c05 0x155c00047638392 0xbd417445578ab2 0x6822acc34b068e)))))) (q (q (q (q (q (w 0x1d960e381c50352 0x1d9e11d823d0cad 0x16523b4c36d0585 0x158c2c445678ace) (w 0x1dae24b851e8b2b 0x158e2ff85630b39 0x167624b836309cd 0x19aa2ffc72b0445)) (q (w 0xeec288472b847a 0x1dbe30085ee8edb 0x1dc60d581af0385 0x178a0c1c1830385) (w 0x165624382230b2a 0x17aa2f1c1f904f5 0xdd40aa45eb8c42 0x188612a82b282ab))) (q (q (w 0x17b23b9c4ed09b1 0x13ec26086050c2e 0x1dd625584f08c0b 0x12023bbc1c909ed) (w 0xdc42384779892a 0x1df60e481c48ef7 0x1a423b5c5470ed5 0xbdc173477f8482)) (q (w 0xf8a3c0c3e507be 0x15123c1c40505ae 0x185c2f047858432 0x1e1e16f834a8c2f) (w 0x14023c4c3b90585 0x7d2304c58d0c12 0x63c25c478b82ba 0xb0a3c6c4f109ea)))) (q (q (q (w 0xf923c7c3ff080a 0x105c161479185c2 0x16162c285ca8f27 0x9ca2e5c1f70465) (w 0x1b24241427382b2 0xecc16146c98ed6 0x1df63be84e68f2b 0x12da3cbc47b0d19)) (q (w 0x1e66294852d0326 0x1c5a3cdc76f0989 0x85415b479d86d6 0x1d842d2479f8572) (w 0x45a2d2c2bb0002 0x11ca028c051051e 0xb0a3b0c3df0766 0xcb423947a186fa))) (q (q (w 0xbdc17247a388ee 0x167e2cf84628f4b 0x1baa3d3c36308cd 0x64c29646eb8d7a) (w 0x7f411747a98a52 0x52c1bc84748f57 0x1524361851c8f5b 0x1b0e36284628a3b)) (q (w 0x10943d7c72f0c4d 0x161411247b18a92 0x16161c981f9084e 0xe223d9c40707bd) (w 0xafc23884730282 0x9dc28047b58582 0x7bc27947b7898e 0x1eee25484f68f73))))) (q (q (q (q (w 0xb0a3dec13b0569 0x13da3dfc4190826 0x147c0e487c1892a 0x1e4a3e1c24b054e) (w 0xddc3d047938822 0x17bc30085ce8f43 0x17be18684c7084a 0x5b4004819f02bd)) (q (w 0x1354161460182ea 0x71a3e2c75709e6 0xfc1a341838306 0x172423147c7808e) (w 0x1b9c11247c9884e 0x15962b285c28f97 0x18ac2a447cd844a 0x1f3e1aa84e08c57))) (q (q (w 0x170a3e8c35108cd 0x1522316c5490c5a 0x16b415d46278c4e 0x1f4e0a487128b5b) (w 0x14a22eec5dd0901 0x17642e147d589d2 0x1f5e0a384768b87 0x16323ecc5670c5d)) (q (w 0x9043e5458d8b46 0x7c1ef47db8166 0x4d436147dd87b6 0xd1c00d83448fbf) (w 0x1f8e0a482b48fc3 0x1f963ee82e707b5 0x1f861a287e105d1 0x1e623f3c25d0a61)))) (q (q (q (w 0x101c23847e9880e 0x1fb63ea84708fd7 0x8ba3f7c4970901 0x61429847f1812a) (w 0x12323f9c4b1091a 0x16a415d47f582de 0x123401082e48b53 0x1b6c24947f78916)) (q (w 0x12a429446db8916 0x1fee09184768ff3 0xaea3fec189096d 0x17642e845ab8b56) (w 0x1f663ec85488ba3 0x9ea3ffc0a50789 0x86c2f047d98fb2 0x178636284648437))) (q (q (w 0x1b162a487af084d 0xf6a3d7c2cb0675 0x12a4278480185be 0x1afe2a586be9007) (w 0x1b2a3a7c0bf0e9d 0x15443d346cb8a96 0x1ed621e87b48f4f 0x1f222cfc5550b3d)) (q (w 0x153c37747c98896 0x15762ae80008ddf 0x55a000c55b0001 0x15dc0ab455b8aea) (w 0x15de2bc81568aeb 0xaea0abc57b02ad 0x18bc2a442bb8b4e 0x15c62ec85708a93))))))) (q (q (q (q (q (q (w 0x16ba2b9c5a30ae5 0x18742b645798c3a 0x15ee30e857e8adb 0x15d2000c61f0001) (w 0x187c15d45758c3e 0x15fe308860a8577 0x15da2d1c6110b51 0x174c2d545778bf6)) (q (w 0x15762cb855c8b4f 0x1dca2cbc1890de5 0xc3a545a9865e 0x161622885848b57) (w 0xa8a2d7c30d0f5d 0xc343d845d3850e 0x17ee19984f48bb3 0x1b3a305c4d10f19))) (q (q (w 0x166224ec49d093e 0x1cc421546118ad2 0x187e02183128c3b 0x1692317c349068a) (w 0xada163c2cd058e 0x2541ce42cd851e 0xde40a084748de7 0x1844153474b8882)) (q (w 0x1ebe2cc82a48ee7 0x1254153859b0a3d 0x166e27a84f10392 0x120421285d10bc9) (w 0xd223d8c30d0596 0x2016021800305d2 0x20263f088078626 0x22405c0b3079d)))) (q (q (q (w 0x140c27d480d8032 0x13043b785c0901f 0xc34165847b079a 0x13242a248118726) (w 0xae40e484e69027 0x184c28f82350a2a 0x205630985190bfa 0x158e153856309cd)) (q (w 0x2b22e6c75d0b99 0x2b6090811d011a 0x167a40bc49509e1 0x3416a459f825e) (w 0x111422382c285ab 0x206609a82a2888f 0x206e162838d07b5 0xf8c1ed8095073d))) (q (q (w 0x12ae255848a903b 0x13c240fc2db0915 0x13ca410c2f905ea 0xcea411c4f505fa) (w 0xb0a16ac33d05aa 0x3141f1482589a2 0xc7c18d833a904f 0x20ae145815e9053)) (q (w 0x1302416c2c507c5 0x179a18dc3230636 0xa40cb482f8abe 0x124c17c848c832f) (w 0x205e40b84809063 0xf8a2cfc2870b3d 0x1664153483385c6 0x20de3d08474906b))))) (q (q (q (q (w 0x3ea41cc2cb0799 0x45615a80f9022a 0x20ee41b83ff08e5 0x20f615f82f51039) (w 0xb6e15f82db1039 0x3e407d808b015d 0x8c410681fe907f 0xf9c29648418466)) (q (w 0xb0a422c2351087 0x100416148478966 0x12bc24548498816 0x207e257881e9097) (w 0x213624582f70fed 0x107620e84150585 0x1abe1dc832d0d5d 0x213e28682530a55))) (q (q (w 0x2146314875d09f5 0x1faa429c4950915 0x20e242ac325064e 0x18b631688398726) (w 0x1e227cc1eb09f1 0x63c25b485780a6 0x216e16f848a90b3 0x21761a282f70fc1)) (q (w 0x1b7617086dd07c5 0x217e15f850b0f31 0x13ec28082050a11 0x218628582c2840b) (w 0x202a431c1eb09e9 0x44169480b87de 0x2072169c3cf079a 0xd1a432c2bf05ae)))) (q (q (q (w 0xaec2d848678082 0x7340e8855e90d3 0x127c0b18482839b 0x21ae09f82b4893f) (w 0x1e22436c2590569 0xbe41a24789864e 0x1da61b3876890df 0xd22438c18b09ed)) (q (w 0x187e16f87110c3e 0x107e15e82c1083d 0x1e52439c2d70c5d 0x1b5428f4795864e) (w 0x21d60ce84c68dab 0x200243bc3b1073d 0x21e616f83e3012a 0x21ee24583010db5))) (q (q (w 0x212a303c5c30c0d 0xcbc161484b85b2 0x147c26f82a690fb 0x175c30a859908ce) (w 0x137e37286290ad2 0xf3243fc393079d 0x125c27348818726 0xaf417b862e9107)) (q (w 0x221e29d84f0910b 0x1182444c50d0a59 0x105c38a44618b92 0x9f2445c47708ea) (w 0x2cc2c2488d8ace 0x2246254848a911f 0x13c2449c3650f25 0xcac02d48958a42)))))) (q (q (q (q (q (w 0x225e07f84268657 0x226600e80950011 0x27a44dc2e107c5 0x3441d68209010e) (w 0x434213817d034a 0x161c15182a5021e 0x176c2ea85a10ae6 0x10241f14087850e)) (q (w 0x3461258684813f 0x436220843d0585 0x10cc2cf410f88e2 0xa0c12182a282fb) (w 0x15a414387ae834b 0x90e21987c88413 0x70a1d6c0630389 0x7640e1457383ca))) (q (q (w 0x176e033834a8b0f 0x1ebe0c18177038d 0x71244ec1a1037d 0xec4379489f83ca) (w 0xe4c30e88388de7 0x10ac39883cc8c3b 0x228e1b984749143 0xa2c452c2610569)) (q (w 0xb360f382cc8517 0x23608e808d0241 0x13d2453c18902ed 0x99c0af48a9835e) (w 0x103c32848ab84c2 0x71a456c23b0e46 0x4b432c48af82c2 0x205e36888169163)))) (q (q (q (w 0x22ce2f686170905 0x22661ed889907c5 0x22d60ac81d90ea1 0x22ca45bc4ef0385) (w 0x24c00448b382c2 0x22ee02481c69173 0x1eba45ec1730461 0xd241a382df0092)) (q (w 0x22b6456867e8f5f 0xb843c883b107c5 0x17fe2ff827a85c3 0x140245fc2df0925) (w 0x7e427f48c1871a 0x21a643482d09187 0x88a27fc60309fd 0xbe41f148c583f2))) (q (q (w 0xaac13648c78602 0x232629687a9042a 0x124a416c3e71059 0x21ca465c0190036) (w 0x123237cc2bd0df2 0xd343e048738952 0x11dc21e879c8f83 0x233e449888a919b)) (q (w 0x172a468c2d90e29 0xc9c18945cb82c2 0x1de63bc852891a7 0xba246ac2f905d1) (w 0x12cc27848d785ee 0x236e1ac84e691b3 0x1f3a46ec7cd1015 0xfc40647cf8aa2))))) (q (q (q (q (w 0xe7a406c1c3037e 0x20c417248df8766 0x62c0c281be85cb 0x9e01380f291c3) (w 0x71a471c4d31169 0x231c25c48e582e2 0x239e3d084f6918f 0x482474c30d0675)) (q (w 0x23ae22084750662 0x1a02476c1710465 0x9a415c48ef88f6 0xf7c3ee80ca91e3) (w 0x232c0ba81c491e7 0x23de02f800891eb 0xdfc16148f980c6 0x740e248fb86f2))) (q (q (w 0x57a45cc8b9002e 0x23fe0ef88fd83b2 0x14ac29683010ff9 0x240616083868ffb) (w 0x682481c35508c9 0x56447081c50082 0x138a470c18b030a 0xac0794905892e)) (q (w 0xf342df833a920f 0x1b942dc833c879b 0x14022dfc453061a 0x24262aa86290eba) (w 0x11c2438c4b510e1 0x2436285890b8f42 0x243e25a88e10a61 0x1512488c50d0a51)))) (q (q (q (w 0xf123f6c7150fda 0xb0c3ae81f91182 0x1514268862908f6 0x16642c785e29183) (w 0x196414380ff0546 0x155409a88c1088e 0x19a43f686ed0ce2 0x994129866b0c8e)) (q (w 0x8d410a821704c6 0x12cc28687f90ce6 0x57c28689110a5a 0x7940a648c1921e) (w 0xa54146883709ea 0x1c541bb84d10a8a 0x243e3c9841b0822 0x10cc2aa812f0d85))) (q (q (w 0xa5414686590cd6 0xe4c48449118a8a 0xacc10e866b03ee 0x19bc1de853d08f6) (w 0x134427588490586 0x1bb429383e71222 0x1484259890f0ce2 0x19b2484c4a90ce6)) (q (w 0x19bc42e83930f62 0x7cc15a814f081e 0x11ec0e4859f0cd6 0x1bb433983e709ea) (w 0x5f22cfc6590ce2 0x167c146866b0ec6 0x196416184d1064e 0x10b422386af0772)))))))) (q (q (q (q (q (q (q (w 0x243c37686711212 0x12a4290852702be 0xf9c24a84b50966 0x1abc443417d9182) (w 0x13da2cfc17d1182 0x2384295476391fe 0x13cc26882c30a16 0x57c3b182fb11fe)) (q (w 0x14aa3b1c17d1182 0x1ec62868545042a 0xe4c05981f911b9 0x213c2958669046a) (w 0x191c33886ed0a1a 0x212420e87930cde 0x167c3b187b109a2 0x10a20bec8c102fa))) (q (q (w 0xe04161459f861a 0x207400282e68ec7 0xc0425d48c1873e 0x123246ec5270326) (w 0x12bc16149098962 0x24460238108921f 0x19da489c065068d 0xc9c31749158a62)) (q (w 0x1512193c7e105d2 0x8b248bc447052e 0x8ec3b9491984b2 0x18aa48dc1350aaa) (w 0x225a369c47b0da6 0x8444c491d8726 0xbf425d40218006 0x93c14682b4923f)))) (q (q (q (w 0xfb41f986509243 0x195c1f786a49247 0xfec32749259246 0xfec32349278d32) (w 0x24ae12a82b89253 0x26c0ff492d83b6 0x22dc25b492f8426 0xb041c448b785fa)) (q (w 0x249c34f4931857e 0x84c116469f924a 0x24ce0638008924b 0x24d61ed82f90fc9) (w 0x24de0ea82910565 0x7fa49cc041037d 0x24ee118822d0126 0xb0421d84d90a89))) (q (q (w 0x206e40d842a927b 0x20aa49fc0c50cdd 0x19c3d7482b851e 0x24e649c81c48f5f) (w 0x250615e87bf0e19 0x250e134826302bd 0xe4c43f86070a01 0x235445b83488c0f)) (q (w 0xaf418986b0916f 0x1f8e13587e291ab 0x251631a81370ce1 0x251e23a83ff0f39) (w 0x1d1a4a4c78f08ed 0x6c42d4494b878e 0x1bce1ea86f28b53 0xcaa46fc09911bd))))) (q (q (q (q (w 0x2514335432b807a 0xa2e09d828a929b 0x2362491c923124d 0x114443f48d986da) (w 0x23b606488ec924f 0x20f22d7c4530b5d 0x114c41c483d85f6 0x221617d88849073)) (q (w 0x240a456c2991159 0x155440c49038aa2 0x18b6229862c9033 0x1b5a3d7c0030f5d) (w 0x114c2f746d78a96 0x1876229861c8bdf 0xf32450c4511141 0x15543ef43cd88aa))) (q (q (w 0x20562a588148fbf 0x1f0a2cdc54f0b35 0x113440547c38a9e 0x202e2288880889b) (w 0x240a440c40b10c9 0x114c2ec4903889e 0x204622a88108bb3 0x21a0c1c183116d)) (q (w 0x6b426c408781fe 0x22de0b8884089b3 0x1b3a4a7c47b0905 0xa3415949518996) (w 0x25560af8953849e 0x1244abc1ad0341 0x6fc49c895692b3 0x954127815e92af)))) (q (q (q (w 0x1740b081c492b7 0x257e1a0849292bb 0x1d424b0c2e707c5 0x8c24b1c17302d6) (w 0x5cc3fe4965802e 0x235646a82e88ffb 0x8c24b3c0490ab1 0x4a432e49698ffa)) (q (w 0x25b6022880c92d7 0x12ee24688310975 0x25be338814b0c69 0x11c24b8c35506b2) (w 0xafc16083b30712 0x129641784a492e7 0x20be03480670011 0xad24bac1fd0459))) (q (q (w 0x5cc25d49779056 0x25e60ed815e8977 0x10aa172c2e50925 0xc34263497b861a) (w 0x25fe1a0806a92fb 0x1aa4c0c3b507bd 0x260e0e28939002e 0x1f24c2c95709e9)) (q (w 0x7bc310407d80ca 0x1886062822e83df 0x33249fc93f0c8d 0x76c1594987803e) (w 0xbf4437498984d2 0x125c28d486f896e 0x262e0e685ac8a37 0x19c24c6c3d70199)))))) (q (q (q (q (q (w 0x644b2498f88e2 0xbf417d853092cb 0x264e06286469323 0x120a4cac0c7045d) (w 0x13da4cbc47b092e 0xb2c336499986e2 0x26760fc82249337 0x57a4cfc07100d5)) (q (w 0x1c944d0c28d0522 0x15062a087b89347 0x1c923dcc30d0d25 0x14ac4d184b50a82) (w 0x57a2a0c9a3096a 0x9a4131872589a6 0x1c5423949a38a82 0x13cc2598527134b))) (q (q (w 0x269e2a082a90556 0x148c25985270fd9 0x151423484f09353 0xabc23949ab8a52) (w 0x26ac292853709e6 0x269e2a089a71352 0x1e8447382af08f1 0x1e4c294850b0a7e)) (q (w 0x14fe2a089a709a2 0x1fb438a82ab08f1 0x14fc29184b309d2 0x15044d384d10f26) (w 0x14fe4a185408557 0x245c0e28071029d 0x24e23f6c00502ee 0x1a6a473c00902ee)))) (q (q (q (w 0xecc47387dd111e 0x10b4331844901fe 0x112632989170d02 0x3fc2e1844d0cc1) (w 0xe4c4ce85850b16 0x109a226c66f0166 0xe4c07f83ef08c2 0x113432d867d0cfe)) (q (w 0x1734280444d8dda 0x7e423d80ff084e 0x1924322864f0726 0xecc3ee86ed089a) (w 0x112447389170586 0xcb4216834d1046 0xadc09187ed09ea 0x148c25485270a8a))) (q (q (w 0x8d4279882309ea 0x1504134826b04b2 0x14fc14881e90556 0x78c279426b9346) (w 0x46c01c805a8557 0x1534363405b8242 0x1bb409186c68893 0x2312226c6770a9a)) (q (w 0x15341fd86490dce 0xb14474869688c3 0x5da29fc48b10b6 0x16242db853f0042) (w 0x1a7c2308685118a 0x1bb411a844d07ce 0x1ee419d444d82c2 0x122c42d82c50d26))))) (q (q (q (q (w 0x1a7c010817708c3 0x1182010c6ed07ce 0x6840e144618dda 0x1a6229fc0030032) (w 0x122c23082c51016 0x170c010853f02ee 0x23142c4858b0b6e 0x584130844d0cfe)) (q (w 0x256c470895702be 0x3fc32c4021846a 0x1186229866c889b 0x150623088e90cd9) (w 0x10ac2c4c30d0cd9 0x16cc397844d08c2 0x85c1e2838d0a82 0x61416282710586))) (q (q (w 0x5da1e2c48d0916 0xf144ab81850a7e 0x256c1be8371069a 0x840a4814308de) (w 0x78c27b82b7069a 0xaac26984d10a6a 0x14f4279402184d6 0x16d2154c2a9078b)) (q (w 0x14ec15545418ac2 0xaca010c2a90042 0x860f18021078a 0x230a154c50d0e7d) (w 0x140c42142ab8726 0x154c2a786aa8b67 0x19f611e87728b6b 0xada373c1e1056d)))) (q (q (q (w 0xb2c19f477383ce 0x9ce0ae8272867f 0x57a3dcc24b1031 0x1f760eb81dd83ba) (w 0x16b23e8c3f70fa1 0x3c0b444a18942 0x206602681168fdb 0x70a421c76f0985)) (q (w 0x232c17248c380ce 0x1a6034876491cf 0x14b24adc4a90a55 0x5b448449a38836) (w 0x269e1c184f49213 0x2312446c88d0a91 0x10f447d49a98b1a 0x1d2c3df847708e6))) (q (q (w 0x26b60e988da9357 0x6fa2cec59d0c75 0x5840de49af82c2 0x26c6131852c837b) (w 0x1efa4d9c8fb08ed 0xa5c0af49b586ca 0x262a4dcc295136f 0x11b427a49bb86b6)) (q (w 0x229e00c88a6937b 0x225a4dfc79d08e1 0xea428449c18866 0x270e2bd855a8a13) (w 0x271641b841108e5 0x11cc23a841311f5 0x11d42d48544938f 0x272e2a5851a9393))))))) (q (q (q (q (q (q (w 0x26c24e6c4330bc1 0xbc425349b18a1a 0xb0a178c483090e 0xcce27a87570666) (w 0x11043ce879308ed 0x11043c9443d887a 0x1da2253c47508ee 0x142428049cf8a16)) (q (w 0xee4199450989fa 0xaec2e383fc8667 0x13dc26a88468577 0xdec3b143fd89ea) (w 0x22e22e3c3fd09ab 0x5cc45e822d1272 0x211e23d85008ec7 0x5ac44ec9391139))) (q (q (w 0x10b414085449173 0x12dc180852c93a3 0x1fd24e9c84f0a1a 0xc7426741938326) (w 0x1fd63078508863b 0x275610782150459 0x11ca4ebc16b1275 0xdfc38a49d98f26)) (q (w 0x271e0a389c693b7 0x1dca4eec0530241 0x26824efc15f1342 0x278615a82b903da) (w 0x25724f1c23d0cb5 0x6bc37e49e58392 0xc1401841b38366 0x1d9c0688648860b)))) (q (q (q (w 0x1d9c3bf864a81a3 0x1d9e05986468c93 0x99628682650a59 0x1dfe34385af0d19) (w 0x1a222fac5570be9 0x24ea34cc6990aaa 0xc6421449e782de 0x10c431385e10e5e)) (q (w 0x27ae029811c93d3 0x14b24f6c0550231 0xa5c4f549ef8a16 0xcdc046891093d7) (w 0x27ce05180f093e3 0x3d40788303088d 0x27d6026807a8607 0x1f624f8c9f10239))) (q (q (w 0x4dc31949f783f2 0x278c3334137825e 0x7e41c9850093c7 0x1554097820893f3) (w 0xb1442987ce93f7 0xe3e1c785a490a7 0x200a2d2c4330cb9 0x6a40af49fd89a2)) (q (w 0x229614688a493ff 0xaca458c8b10c69 0x4d43234a0183d2 0x281614a815e9407) (w 0x4a632381290cb1 0x23c2503c2531111 0x191a478c1ed027e 0x1c2a099c6350266))))) (q (q (q (q (w 0x275449d470b84aa 0x21ae149886a9413 0x124a505c3550d8d 0xb32506c22b07b2) (w 0x122427b42cd827e 0x21ec16d86da8913 0x56c4f346db85be 0x2072507c25513cf)) (q (w 0x284616f8801076a 0x2802509c2df07c5 0x125c36a4a018522 0x1b7e16f86de942b) (w 0x26063b689810a21 0x1e9600f83d70f49 0x1eaa50bc5c3124d 0xedc07b47ab817a))) (q (q (w 0x18cc1b1866481ef 0xcfe22a833e8c67 0x26b222ac45311d1 0x112c4e048e98aa6) (w 0x113e22787d08897 0x25ca3e8c54b1209 0x4e44d549058762 0x113e2a6844e92e7)) (q (w 0x181a229c4530b3d 0x153c33e445188a2 0x171e0f585c68b3f 0x57a303c2bf1201) (w 0x10cc319467d835a 0x90a319c6c30d8e 0x134c27a424381fe 0x24ae0f6892a9203)))) (q (q (q (w 0x14142d384cd02ad 0xd741b08247049a 0x138c27386d50a32 0x18ac3ad86290c2a) (w 0x138e4cd8672848f 0x11da28cca170dc9 0x104c41b499b8f7e 0x272241bc4730827)) (q (w 0x1b524d5c4730eda 0x191a491c9230d6a 0x22c433849ad87e6 0x27061b085a69163) (w 0x227238dc28f0e35 0x4c43449c98312 0x265c33948698906 0x26bc2414a198cea))) (q (q (w 0x55c1ae89c0935f 0x27060ad89d686bb 0xde447d878f0ec1 0x275e12a89c08ec3) (w 0x253a50dc8cb00d5 0x287635186a10d6a 0x191c32c81250c69 0x287e0ed88b8824b)) (q (w 0x1b942eb87a70c69 0xd76266835c9443 0x1f4412684e70a0a 0x248c31e86b50dae) (w 0x288435086a50ca2 0x19d434f862b0eb6 0x53c14982b30392 0x24dc50f815f0402)))))) (q (q (q (q (q (w 0x784159414f8246 0x287c0af814f051a 0xd84367414f926e 0x14140bd835c86c3) (w 0x1b5c50a87d109ce 0x1a84315875b0d6a 0x287431e86a30d4a 0xa3415981c90c66)) (q (w 0x18a430b815f0402 0x1a6a1aec937143e 0xfb434e83ed0b3a 0xacc0e486710cee) (w 0x4ec1ae815f051a 0x1d6c091814f028a 0x53e49b8a1f0c56 0x28621aec5c310fd))) (q (q (w 0xd74058823102c2 0x1414266836086bb 0x19d4126835d0c76 0x1912105c3210416) (w 0x10b4105864f123a 0x1f4427384c90a8a 0x52c2e881c9055a 0x50c33a8673092e)) (q (w 0x1afc50a85030292 0xacc31486170c2a 0x19d449b8a1f1342 0x1b94339862b0eb6) (w 0x9364d6866e8417 0x53c0a486770416 0x19dc50a8672829f 0x95c33b824d0cea)))) (q (q (q (w 0x57a0a7c14f046a 0x1c74490820b943e 0xae20a7c14f049b 0x8d449b435d83b6) (w 0xd86350815f142a 0x128c28385050d9d 0x24dc11a86d50a3a 0xc7c1af815f0346)) (q (w 0xd861b086c30d8e 0x190c09f84330ccd 0x48c35286c30f4e 0x28722cec6e50bae) (w 0x1ad4123463382c2 0x72451086510c7a 0x16741b0895303c2 0x18ca123c12313ae))) (q (q (w 0x91c06282311442 0xd84127895303c2 0x1674314861713ae 0x93433a814f0246) (w 0xb140b086b8848f 0x95c1f1823106c3 0xfec1f38647018a 0x198a2cec6290c2e)) (q (w 0x51409d863f139a 0x48c123859d0d6e 0x121a2cec671029e 0xe3416285010b96) (w 0x19da243c3df07c6 0x24dc0af459d8b3a 0x240c2e484528b97 0x1b4a319c0ff0866))))) (q (q (q (q (w 0xf8c11882c502c2 0x1a9c35d80c504ae 0x1674126425787ce 0x91e0a7824704ae) (w 0x253a12bc4d70a89 0x12022cec93b02c2 0x207231dc49708f6 0x18ec2a282c508d6)) (q (w 0x24f40e487d10992 0x24dc2ce828d12a6 0x185c3ad82350a06 0x18a43158a150dae) (w 0x53c1238673092e 0x18ee0b087648b3b 0xd2a2cec59d0ced 0xb14004882f1176))) (q (q (w 0x5843f780c9018e 0x180c50c847b090e 0x121e31486170c4e 0x1134186881b0fdd) (w 0x185c243847b0cda 0x50c37286290ba2 0x53c2ce83e7048e 0x19d412686730cee)) (q (w 0x238c4a9820a829f 0xada0a7c14f03c6 0x82e22182931356 0x12ea123c2910ee5) (w 0x25fa126c14f13ae 0x1d14480801b00e2 0x57c2498939038a 0x283c0f1817312a6)))) (q (q (q (w 0xcfa038c14f049a 0x280c335414f86aa 0x19446a8348849b 0x8cc04d8840867f) (w 0x146628c866e890f 0x46a2cec44713d5 0xac22389eb140a 0x4e4078463f8052)) (q (w 0xf7c337464f8142 0x1f4234dc3e707da 0x7342af8623034e 0x92412283af0b5a) (w 0x15a42fe8a150dae 0xd6c1af8673034f 0x210234ec4490d86 0xb1433986b902c2))) (q (q (w 0xfec337899307c6 0x1c34e83e707da 0x1c433586290c2e 0xd6c1af81a68d3b) (w 0x1ae20d3c4490d86 0x1941a482c50c76 0x1e9c1a686870c72 0x15a42ea84491416)) (q (w 0x121a1adc6290c2e 0x31c34d83e306c2 0xf9c1f6866f06c3 0x18a430b800906b6) (w 0x19bc1b0800886b7 0xd6c0d383e707da 0x1c433986290c2e 0x4bc32c41a78d3a))))))))) (q (q (q (q (q (q (q (q (w 0x48c40c835b8cd6 0xd860ff820f0422 0x1ba428cc3ed0a31 0xfb450a823506c2) (w 0x18ee22b894d0cde 0x8d4242882d1429 0xd84420822f02c2 0xd863148617092e)) (q (w 0x1676206859d02bd 0x5ac24282c507c6 0x115c4a6812302c2 0x1a7612680c506b6) (w 0x93431d80c506c1 0x243398457129a 0x8d431f864e86c3 0x28433783ed142a))) (q (q (w 0x1eac34e82308c77 0x1a6a35ac24d017a 0x94450a869d090e 0x185c31d86b5046a) (w 0x115c4a684970c52 0x48c12680bd06b6 0x1c41b0867300e2 0x2c428c40bd834e)) (q (w 0xc0c09043618cde 0x8bc0ff820f0422 0xd6c12680070246 0xfb450a823506c2) (w 0x25ec34343038cde 0xd8414e87d886c3 0xb141f2834b071a 0x8c40fb8161090a)))) (q (q (q (w 0x93406282350c42 0x7240de848486c3 0x117c1f184e7058a 0x3141b08a1507ce) (w 0x17f42e886170606 0x125c2b486e50c52 0xfc0228673049a 0x6f607e80470072)) (q (w 0x1a6c33986d91429 0x2404b80910132 0x69c03880bd037a 0x1b54142849c817b) (w 0x166412587b9034a 0x2f433a41a78ad2 0xe94101898a817b 0x1b0c4f487d906be))) (q (q (w 0x3fc4e6844b0546 0x1664143843313f6 0x6f637285d10ad2 0x258205ec0bd0ced) (w 0x80e1cf82bf0762 0x15ca181c04910cd 0xe4c423436180be 0xec6369868c874b)) (q (w 0x184415381c90e99 0x20e4336445f8762 0x80e1018780890b 0x1b4c24282c50e85) (w 0x19c18181c6893b 0x170c24e848502c2 0x1124339834d0dca 0x191a24ec66f07da))))) (q (q (q (q (w 0x314339866b034e 0x69e3618431085e 0x84408f86d30cc5 0xa0411a822f03fe) (w 0x7241d88623054e 0xd240e1803d058a 0x19c1818161068e 0xd340d382031082)) (q (w 0x1b0c224842d0866 0x15a42cc849d000e 0x58436986728423 0x264c1f18841058a) (w 0x1c10883e707f6 0xb0a108c071093a 0xb14405449d8c16 0x1d3c24e45198c5e))) (q (q (w 0xca43c6460b8c8e 0x18463178345057a 0x121434687c30171 0xbb4393856d0c22) (w 0x249c40582c50022 0x24042834d043e 0x184c2e1842f0862 0x1b9436186c70b32)) (q (w 0x19bc1f680bd0ad2 0x19aa008c0710422 0x1be4305408580e2 0x1ddc15340b9818e) (w 0x5ac11a88c70c17 0x1e0404d8487132a 0x21406387c30172 0x1b1c2cc8613069a)))) (q (q (q (w 0x4405e80090ad2 0xd9c24e40858422 0x8d422f40b98582 0xb144ca81610b2e) (w 0xf8c1cc809b090e 0x31c04283e70d36 0x84403880110012 0x83c2a24011817a)) (q (w 0x6fa042c1ff0426 0x1fc20ffc1df02d6 0xc3434a42118136 0x117e1c984850856) (w 0x244407e866f0ab2 0x170c0088109007e 0x80a242c6e50ba2 0xfc4888347034e))) (q (q (w 0x1b1c1a680110212 0x15120d3c48500e2 0x57c2d48485852a 0x21040b588e3101a) (w 0xe7c3e383b5008a 0x24fc34d820311be 0x4141f6866f07f6 0x2f400881a70212)) (q (w 0xba415e8518834f 0x17442e1845f0c22 0x3f4363834d0dca 0x69c04880990d36) (w 0x117e33780bd0022 0x5842cb860b0761 0xb144ca8233046a 0x15a43638599069a)))))) (q (q (q (q (q (w 0x1c434d8097017a 0x26422f809107ca 0x19b2008c011034e 0xfb433741a788a6) (w 0x19cc316866c88bf 0x94412d859c8a33 0x31431f864f01e6 0x11ec4be45978142)) (q (w 0x11ec4be866c8b3b 0x1fc1ba86270bd6 0xd84026805f0332 0x794339835b0246) (w 0xd8622b8071129a 0x117c28c8375067d 0x253409185970cde 0xd6c126800908ae))) (q (q (w 0x1c405e801106c2 0x19740968638867f 0x25b4004412d826e 0x3bc0328080826f) (w 0xf7c3c0874f0df6 0x3be0f2899507ca 0xd24040802b05d1 0x19bc28c806506ea)) (q (w 0x25340f2824d0246 0x26434d80ef08ae 0x79409b80970122 0x1c419f824d129a) (w 0x2f4008812308ae 0x2461ca838e8023 0x1e42034c17100d1 0x11841708005073e)))) (q (q (q (w 0x57a077c7470192 0x11c209bc57d0e32 0xcfe37682e18e2a 0xcfa1b0c40510c9) (w 0xe3e376885f0f3a 0x8bc0b082350d91 0x1bcc1cf809b090e 0x1bb41ff83e7092e)) (q (w 0x1bd449983e48137 0xe56230874701de 0x664156c2ad0385 0xca41a184c70a8a) (w 0x172a1a1c4610612 0x8bc00481fd1382 0x19ac1a1834700ce 0x184c3b582350496))) (q (q (w 0x140c2ef86b30bd6 0xb141eb86cb0fde 0x1e3c3ce8475072a 0xffc1f3846101de) (w 0x26c37684090c8e 0x26e3a3867308f6 0x151c26085e909c1 0x158c0e481c28687)) (q (w 0x1514156866b0496 0x10c02483430992 0xd3424b85470612 0x19cc23d84730246) (w 0x11c43ce83db076a 0x31c00486ed08c2 0xf8c062864701de 0x176c3a386750136))))) (q (q (q (q (w 0x1d1c1f180c70012 0x19d404d80ef08c2 0xd0e10a815e855b 0x15140b58771045e) (w 0xf641da8487010a 0x532042c7470732 0x57c4a9850f090a 0x24e40e1816b033e)) (q (w 0xf7c06380c50012 0x17f427381c9010a 0x1fbc2ee86b30992 0x11ec15682c50682) (w 0x19cc24b87470a8e 0x11c43ce8373069a 0x26c23980ef08c2 0xd8438a86ed0cea))) (q (q (w 0x216376874708c2 0x21433b8407071d 0x1bb43a3846106c2 0xffc202849c810b) (w 0xcfa04dc371080e 0x1bb41b8809b10ca 0x2162308747010a 0x22fa077c2f905cd)) (q (w 0x22fa156c2df1132 0x11843a3808502e6 0x1b6c506852c810b 0x64c4f342e79002) (w 0xcfe0a4866a8327 0x187c19481b909e9 0xca638888bf0dbe 0x191a1cac0850cd1)))) (q (q (q (w 0x1bb4120823d067e 0x37c065433f872a 0x22fc1f1852d003a 0x21416f8a1110f2) (w 0x1d1c376840708c2 0xca619486da810b 0x15d204dc09b0dd9 0x76c2d8815f0402)) (q (w 0xbb433582d103aa 0x6fc0e484e7054e 0x130426384cd0332 0x59416283450612) (w 0x120c3f7849f02c2 0x168435986250eb6 0x125c30d86130c32 0x11ec04d86750ed6))) (q (q (w 0x48c19f83290ce6 0x11c423a83e707fe 0xce43a3894b0a8e 0x19dc376839508c2) (w 0x26e3a386ed0fd6 0x1acc0b085fd0ef9 0xb141a087ef0b2a 0x125c1a683950a8e)) (q (w 0x118437683710cea 0xe34304822482cb 0x5941f183db0162 0x15ac19f839503f2) (w 0x1bb43a383650f1e 0x1b6c339847b08c2 0x26c1b886770e8e 0xe3a0b2c4610dda))))))) (q (q (q (q (q (q (w 0x1e3c2b58165010a 0x26c1b8836b06ca 0x21637684610e8e 0x1c5204dc7670cdd) (w 0x214376816586c2 0x1c52042c4610e8e 0xc18942d185ae 0xcfe16e83dc8653)) (q (w 0xf6a1b0c4a91099 0x192433c436585ea 0x6c00b83e2871f 0x4ce0998670872b) (w 0x1f9a1ccc32d0bf5 0xdfc23b43d7896a 0x117e12f862087bb 0x1782230c0850ad1))) (q (q (w 0x99c1ae4485810a 0x14661bf87d686bb 0x151e343854f0d2d 0x158e39c85b50d1d) (w 0x19c22b4c2dd0dd5 0x2fc079435b86b6 0xd5433a45958142 0x9142ad45978cda)) (q (w 0x15442aa868e848b 0x1a4c2a686968b63 0x19dc2a586748b6b 0xf760a583dc8bbb) (w 0x178609186e70265 0x1c522f4c44d04f5 0x34415345fb880a 0x191c09386588c13)))) (q (q (q (w 0x5d41d6460b8cd6 0x18662048476875b 0x5d617181750925 0x1f92171c13b04e1) (w 0x18d230dc3b30772 0x1b1230fc6590256 0x186c4604621810a 0x23b449946258fca)) (q (w 0x21423346398466 0x118e042846288cf 0x109a214c0850851 0x2142124427810a) (w 0x11960428464884b 0xf4a1e8c08507a1 0x2141e743d3810a 0x10ae042842a879f))) (q (q (w 0xcf231dc0850ddd 0x21419d433d810a 0x18fe04286c28677 0x1f2a324c0850f4d) (w 0x2143ed464f810a 0x1476042851c8d2b 0x18a22a4c0850a91 0x2143134629810a)) (q (w 0x1a5e04286e48c4f 0xb52315c0850c55 0x21441442d5810a 0x21e04280868d37) (w 0x1b1a169c08505a5 0x21444b469d810a 0x1ad604286d28d67 0x1f7a35dc08510a1))))) (q (q (q (q (w 0x21448d46bf810a 0x82604282088d87 0x11222cfc0850b3d 0x2143114449810a) (w 0x1b1604289cc8c47 0x27da363c0851119 0x21450a46c9810a 0x1b4e04286d48d97)) (q (w 0x42038c08500e1 0x2141d84011810a 0x2f604280bc8763 0x137a36ac0851415) (w 0x2140de44df810a 0x6f600b88e4810b 0x19a236bc5c307a1 0x1f341e7409b8136))) (q (q (w 0x1f8400188d28db3 0x78c27a4327864e 0x1ba605986d88dcb 0x1bae0e1801902ed) (w 0x5dc49c806b0389 0x6fc45381c28ddb 0x8fc01180d48ddf 0x35602681188047)) (q (w 0x8fe1fa83f90b59 0x27f21fac21904d9 0x7243b146f386ee 0x249429646f5846a) (w 0xeb417246f984a6 0x1841a443ad83ae 0x1c6619984768df7 0x226a0fec1fd1329)))) (q (q (q (w 0x10c423247398192 0x62c4e0434f869e 0xc00380cc8e87 0x1d3626988a88e8f) (w 0x5bc256825b032d 0x65e28587f882df 0x96e40181b10f75 0x27d2252c1810949)) (q (w 0x16842a4476b80c2 0xb0c1dd852a8ee7 0x12c4246884b030a 0x6f60de80cc8eef) (w 0x1df628085cd0855 0x124a0ddc1bb0ebd 0xe4c310479182e6 0x1ee61c9842a8f4f))) (q (q (w 0x133a3e1c17d0ced 0x5943bd45f58bea 0x57a3e5c73f02cb 0xaa626985290552) (w 0x1f360ec817d0f95 0x13dc27a84b31049 0x1f2e3e587690f9a 0xd241a280430011)) (q (w 0xf6c1f180950dba 0x1a8c2a9868a868b 0x1e741a245b18b62 0x1e7423882d10b62) (w 0x24f2168c7cb0b62 0xb9c13688c902ba 0x142c29680df0f52 0x217c50985b10ad6)))))) (q (q (q (q (q (w 0x155433842e78ac6 0xb9c0b2870e868b 0x101c1a2416585a2 0x124a168c1650cd6) (w 0x1b7c26884f50372 0x101424e82c305be 0x1cfc2b1837107fe 0x18420b2c16505a2)) (q (w 0xdc438a88210eea 0x14ec39f85630ef6 0xb462b1873f0ef6 0x682173c50b0a51) (w 0x6a60d486dd8606 0x684001806712cd 0x1a842aa868c8dbf 0x134c0d585448eeb))) (q (q (w 0x1f36468862e8f97 0x112c2e786d1135d 0x1a2c32e839308f6 0x173e1b8870e8897) (w 0x2022375c6eb037d 0x1eec27b84d10966 0x1d341a147d189ea 0x148c19385448687)) (q (w 0x1f4425984a909d6 0xc9c15484f0864f 0x173c43881650686 0x14ec46c42a985a2) (w 0xb44154877b0e2a 0x14340ef815e8553 0xc9e26984eb0a66 0x12d4296850d11f9)))) (q (q (q (w 0x1f44154832709e2 0xaa616881650b9e 0x19ac15485530ce9 0x1cfc43883428553) (w 0xc9e44282a885a3 0x10443f086f30585 0x6e4246434386e2 0x1f841a387d10952)) (q (w 0x14ce0b283270e66 0x231433f85550e05 0x11f428984db04a6 0x6cc2a245cf846a) (w 0x16342e7815f09a6 0x123440581610b8a 0x256c44882c50eee 0x59434c83e70952))) (q (q (w 0x1da41dd83670d5e 0xd1422545cf8552 0x6bc2798495068b 0x134c3e58545122e) (w 0xeec0b28699064e 0xd12225c7750552 0x57c2a282950dbe 0x125425a84e909de)) (q (w 0xd163ba86990a56 0x8540af818b0789 0x641298176878b 0x23844ab81c302be) (w 0xf142a284ed0dbe 0x1abc22583450a4e 0x14cc2e787690776 0x59415483270686))))) (q (q (q (q (w 0x154c33540198e66 0x6600c83438cea 0x158c05c8371100d 0x6419381650e7e) (w 0x1f440ec817c8173 0x154c33a81650172 0xaa420887170cd6 0x2e638780b9064e)) (q (w 0x47c1c9844d1141 0xef4162895b05a2 0xb0c31780470776 0x1e24268832b0626) (w 0x1a642e7880304b6 0xf9c0b2873f0b62 0x6418483270552 0x3fc45040198172))) (q (q (w 0x1bcc1a141658726 0x2e4154825b8f26 0x11c200cc0190e66 0xdcc2d8425b84b6) (w 0xcca168c01906ea 0x1cdc344432783ca 0xcce0f284f48657 0x134442481e50fa1)) (q (w 0x6439f82a905a2 0xca442e43458686 0xca6317884911ae 0xb4400c83450665) (w 0x96c39943338686 0xc9c16883330172 0x6416883430552 0x1a1c2aa86928033)))) (q (q (q (w 0x205c2e040b98032 0xb2c40888390992 0xd4c31e425b88f6 0x10ac1d3845d0b46) (w 0x804284827708a6 0x7940ec857f02be 0x25f40cd84cf0bee 0x17442f5860308aa)) (q (w 0x12042f285df0b72 0x16c426d873f0a26 0x80623d80b9061a 0x7ee1cb81fb0ef9) (w 0x66e0ce819b0be9 0x9de13e89d108a5 0x17cc2f885670ba2 0xc340fd819b12fa))) (q (q (w 0x1d741d784fa84fb 0x25f41c885ed0bde 0x4042ab819b0e4e 0xb24167827d0206) (w 0x2e42d884db0402 0xebc302419b88f6 0x17b43ae8423040a 0x67413b42018982)) (q (w 0x4040fd419d8206 0x10ac10084248203 0x157430785ad0722 0x4c164819d0202) (w 0x185c2e884830902 0x17cc2f685f10ace 0x148425a819b0982 0x134427a84f1092a)))))))) (q (q (q (q (q (q (q (w 0x96c34c8849062e 0x144c2d883e708f6 0x1dd405c830d0e7e 0x1344424884c8027) (w 0x6400984a91006 0x1bda009c5b10e7e 0x1dd2080c5450a42 0xf3416282cb1122)) (q (w 0x1a641a683e70726 0x1354186873f0802 0x66e05c85b10026 0x1bf448487b111f9) (w 0x6762d8873f0952 0x77c0fdc7b102bd 0x16c439f84ef03b2 0xcf410d84828403))) (q (q (w 0x1760df805d02c2 0x70a102c7cb0ee2 0x22cc49c405d80ba 0x1740cc81a112fa) (w 0x148423d830d040a 0x80408084f3092a 0xe1c197819d0eea 0xd3435782fb0336)) (q (w 0x1cfc2d880b90026 0x257419e40138032 0x17c430b85b90906 0xc3423d897d0bda) (w 0x643c985468173 0x66402e41018026 0x176186847b0172 0x1a342a787930d51)))) (q (q (q (w 0xd3402e40b98026 0x17600983770202 0x195c0cdc1f90dd1 0x6762a780d10d0a) (w 0x19e4325838f0335 0xb142498963033a 0x1efc3378393079a 0x2e4254830d0f1e)) (q (w 0x13cc24a810100ba 0x4c1bb834d07ce 0xf3416580b880bb 0x19bc1c9830d109a) (w 0xf9c00c85470f1e 0x7ec0098377069a 0x17427781d903be 0x1e4a02ec01308d2))) (q (q (w 0x21320cdc01306ee 0x1743c784e90032 0xcaa0cec01306ee 0x1e3c0ce80b91022) (w 0x17426481010336 0x176009837707ce 0x2e632580b30cf1 0xe3a080c2c50f21)) (q (w 0x1e4c39940d181a2 0x1d04493419b8026 0x8bc0b080b10906 0x1b620cec20f13aa) (w 0x2cc11d81fb83f2 0xe4c23d819d0cf6 0x6412d86870c9a 0x15143a6867302be))))) (q (q (q (q (w 0x12540c785210a4e 0x10fc26884f509e2 0x106c337819b06c2 0xf9c00c8733080e) (w 0x4e1a1805d0026 0x11ca00cc1f90bfd 0x14a202ec4430282 0x148c49d419b8a6e)) (q (w 0x80649a8528833b 0xe6a102c70d1349 0x14ec27a421b9182 0x245c28585c684b7) (w 0x76427b427789a6 0x1c3c259837d04fb 0x1bba154c3430e66 0x14a4296814d04be))) (q (q (w 0xa5c0d981af0356 0xe0c23987330a72 0x4c38784710686 0xb3c4868544859f) (w 0x134c38787330026 0x1c3c15487150686 0x4e1a1873302fa 0x1bf2154c7d50a89)) (q (w 0x57c26982cf83b2 0xb463fc850d0fe6 0x14a2193c4611069 0x1c92195c4f10a6a) (w 0x57a199c32b096a 0x13d40ec832b096a 0x76427a432b8666 0xcf60ae817c8667)))) (q (q (q (w 0xe4c1e9432b8656 0x1974362868a8687 0xd3400987730546 0xcac1ba8371129a) (w 0x1da21a2c9b70502 0xcac1a2823513de 0x1a2c2e98660868b 0x8d424283538026)) (q (w 0x1da4285852d0ee6 0xdc44a6834d0026 0x142c154436186ea 0xd841b68769088e) (w 0x1ea21a2c32b068a 0xcac1a287690a16 0x1bbc294433d867a 0xd160af81ab035e))) (q (q (w 0xd121b0c7730545 0xaa429682150f52 0x16921a2c42d139e 0x1dcc00983530546) (w 0xd141eb815f052e 0xdd41b8894d0026 0x14b410a82350502 0xcf421689cf0552)) (q (w 0x18a2154c32b05a2 0x19b2168c4fd0eba 0xbd4245432b8552 0x11842fe433d8fee) (w 0x50c15b434589ce 0xdde27f862686db 0x1d540b5893900d5 0xe1e1ba84f486fb)))))) (q (q (q (q (q (w 0x20da1c7c79b0c55 0x4621c8c941021a 0xf0405743978142 0x19c43198674815f) (w 0x14c21cdc6590cda 0x18aa1d3c52907ea 0xd8c23243bb8ede 0x1c5420c85188783)) (q (w 0x119a1e6c9c7078b 0x125447443d386aa 0xfd6219842887af 0x71427b8341091d) (w 0xe4609e83908847 0x1a5a110c22105e1 0x6e41a442f18b72 0xe3e186838e8853))) (q (q (w 0x19b41c9830d0855 0xfa41f585ac8897 0x114e17885ae87d3 0x249a22ec18b13fd) (w 0x123e1f784670b76 0x188a1fac0ff07e9 0xa6409582870026 0xb2c36b8696896b)) (q (w 0x72c0e78244899f 0x1e220e5c2a50546 0x73e1a3834905ee 0x1bc00a80eb005d) (w 0xc1c2488349030a 0x12bc16c84770a62 0x4c3134015882e 0x1be1dd84c6805f)))) (q (q (q (w 0x3ae00983270cd5 0x61627e8603005d 0x9160ac84d30ea1 0xb6611a82b30e45) (w 0xe1217bc139120d 0x268c06643078f6a 0x11ec16840cd880e 0x19d42a8867085a3)) (q (w 0x19d446d8634870b 0x93612686708777 0x276220bc47b0d41 0x131e086874b0282) (w 0x217a276c8cf0ad5 0xc4a27fc79d1126 0x11bc3ac4519887e 0xed41cf45338692))) (q (q (w 0x153e43b852d0a8f 0x14b22a9c41113dd 0x1e44a640cd819a 0x11ec0c245578246) (w 0x185431441858ce6 0x15fe13585b48ac7 0xb9400188cb0ec9 0x52c4f045a382e6)) (q (w 0xf4605983d08b5f 0x14ca2d8c7930a61 0x172a2dac0e1131a 0x8bc4b4816b0426) (w 0x170603882590462 0x171e0388259126d 0x5ac3fe850d02bd 0x171e2e3807104b2))))) (q (q (q (q (w 0xc042e5c493096d 0x1be410987a50a56 0x246412c81db0afa 0x2824159421380e2) (w 0x1c412c85c70426 0x22e40af42138b82 0x282429c87fc8b8f 0x173e03882590566)) (q (w 0x14ce299801f0b69 0x12dc24988bf130d 0x1be442780e10602 0x282449d809310da) (w 0x24e03882591232 0x24c3fe850d0af9 0x173c0ed807104b2 0xd22049c5c10426))) (q (q (w 0x57a109c34b064a 0x24ac15c8325835e 0x24ac10783248b6b 0x83e12c886d0572) (w 0x21b2192c0fd0231 0x16d612c89210b6a 0x8741de808b0155 0x22e286828d1112)) (q (w 0x2ae0f681e702bd 0xacc148816b02bd 0x16d40a2808b0156 0x96448c822f10d6) (w 0x24ac49089de8117 0x25ba055c73d0296 0x22c10786750aa2 0x1b6049806d0156)))) (q (q (q (w 0x6f2045c5dd0125 0x12dc29988bf036e 0x1ff418080e112ea 0x213c4a9888912d2) (w 0x24e12c89210a1a 0x1ff418087a50b95 0x1434427888912d2 0x2ae12c893702be)) (q (w 0x9640b980931275 0x24c4e9815e8127 0x275c03689370156 0x57a036c08b04b2) (w 0x24e38587451242 0x15ac23a88850e29 0x9ac03840ab86e2 0xdf2070c06d0afe))) (q (q (w 0x254c0af875512ca 0x1b40f185af126e 0x24e450d416b81c2 0x258c0a581b7838a) (w 0x57c2698745048a 0x5ac127825904aa 0x38603681e301c2 0x24040b9895f0389)) (q (w 0x96412a815f048a 0x25520b5c1e3049e 0x5ae0f1816b126e 0x5ac0ad81590b8d) (w 0x38603680e103c6 0x5ae34683a50d11 0x6f600982d10d19 0x79e16187571215))))))) (q (q (q (q (q (q (w 0xaa20f6c3ed08c5 0x187c335420f9092 0x8be135832a843b 0x1eaa00ac36b0029) (w 0x7c40b7424f84a2 0x7c62a883c082df 0xf4a049c0930025 0x153400842558aa2)) (q (w 0x96615e85688023 0x1c4a168c41105cd 0x20143f042e7828e 0xdf615f861a8657) (w 0x137a183c2bf060d 0x50c10543c18aaa 0x21609780848417 0xa9614c80130549))) (q (q (w 0x1b2a008c5130021 0x4c1d843d38a96 0x104612989d28763 0xc1a231c5510da9) (w 0x155404243078582 0x986130815e810b 0xd1a26fc72b0cd1 0x11ca299c6b110fa)) (q (w 0x5d44cf454b8286 0x5cc2d181c51272 0x254c2e3890111c6 0x1c439e809303c6) (w 0x1b92038c0e10672 0xc0423782c309a2 0x19ca049c0710042 0x19bc30e81650202)))) (q (q (q (w 0xc341f3809307fe 0x50c32c80ff01c2 0x6dc3a8409380e2 0x13a427789d712c6) (w 0xce4010809308e2 0x24e038814b01c2 0x1c404981e31379 0x134c0f7815e80e3)) (q (w 0x78c4a980710a86 0x169a038c08b0126 0xada045c437086a 0x24b2049c1d50ee2) (w 0x1c4490872900e2 0x1c4135806c80e3 0x1c61c9837680db 0x42408280390241))) (q (q (w 0x38609d871a8073 0xc52080c03f0211 0x1c03541058086 0x4741ad4165800a) (w 0x137c33b41758246 0x19cc28d8676836f 0x7be33a81b70ac6 0x74e33a81d30c69)) (q (w 0x1af42ca43158cd6 0xdc080811e886b 0xe601c811a886f 0x46e099828b1161) (w 0x20fa237c3710605 0x4ac31e402d805a 0x4b609686610d16 0x150e323824b0ced))))) (q (q (q (q (w 0x154632c82870bd1 0x131e253837f098d 0x1556031802510ad 0xdcc47d8383060d) (w 0xc1e3a589490f1e 0x188a2b1c8950a89 0x97c4d1456983a6 0x1efc01687148aff)) (q (w 0x10ec221815b04ce 0x13bc25b402d887e 0x82432c45a385fa 0x724104c0130cd6) (w 0x8d407545a78246 0x16be0e485a30a62 0x16bc0b9819d0dfd 0x574160851102b2))) (q (q (w 0x1d6c2738674833b 0x6741d384950c56 0x5640e485a7027a 0xb042888123069a) (w 0x1dfa0cec01302ba 0x19bc31583270b6e 0x15140ce8472874f 0x7540d781b108e2)) (q (w 0xbf4430891e833b 0x26c08342fd82b2 0x41e00980d10c12 0x41c104c13d0411) (w 0x15242d0858d0246 0x20040b081d50026 0xb441da81c9091a 0x24c42a2819d05fa)))) (q (q (q (w 0x6c4238847300ee 0x4c0f74107835e 0xbf4168850303aa 0x6c42388545033a) (w 0x9b2083c107035e 0x14442d882af0412 0x5640ae81c9020e 0x67417e84730246)) (q (w 0x6bc0d8854508e2 0x20f411a83a6820f 0x1444161879d0b62 0x7be009834d02ba) (w 0x1a3c346851b0d21 0x4c2308613064e 0x1a3444186908413 0x2542136c0130d1e))) (q (q (w 0x139c272849b0932 0x199409e8654855f 0x190435584b50496 0x157c26584a0874f) (w 0x139415781810d52 0x188c10383a709ce 0x18ac3ad820904da 0x1bfc0f783a305a2)) (q (w 0xbf4083806d0026 0x140c0d181c9033a 0x1dc091834d0a8a 0x6bc0d8847108e6) (w 0x10ec487410783b2 0x19b20cec107087e 0x75400941ef8c5e 0x41c21f81ee8413)))))) (q (q (q (q (q (w 0x1cbc104862683df 0x168c0f7830d084a 0x10b40ce871505f2 0x6761c9810702b2) (w 0xbe40ce881d0cdd 0x66c083843b0e2a 0x110c2d3419b820e 0x75438a883d08ee)) (q (w 0x85c0794107820e 0x17341d2419d81f2 0x138c1a141ef8896 0x4c2b4866a8413) (w 0x18ac3b784c084db 0x19da157c013061a 0x10c15642d1935a 0x1202021c7110692))) (q (q (w 0x1cc435942fd90d2 0x1a921a1c393124e 0x4bc32b8643079a 0x1b1a095c1270256) (w 0x13021d1c0ff050e 0x120a18cc3190642 0x25aa0bdc18102f6 0x4bc32541818d7e)) (q (w 0x1692190c6450ca2 0x19820c0c181026a 0xc840c0868b024e 0xc861f6869c8303) (w 0xd2a0cac1950609 0xe9433943058626 0x1a60018068874f 0x27ca21dc005116d)))) (q (q (q (w 0x1da4308448384a2 0x48c3b084768933 0xd6c3058409043a 0x13c181804a8937) (w 0x12e03087c70622 0x87430582e706b5 0x1860ad878a809f 0x11ca173c0c10875)) (q (w 0x7ea250c475136a 0x13bc21441fb8726 0x10a616f885b117e 0x11da109c2130585) (w 0xd943f244b5880e 0x84e16f821286cb 0x1bba28dc5c90849 0x6ea0d9c1ab0366))) (q (q (w 0xc1a0ddc8bf05be 0xa4c1b642df8282 0x11cc3d68792860f 0x10bc1a885ac86db) (w 0xd3c11f863f0d3a 0x11d211fc6970bae 0xfec1e0434f8e32 0x5b40ef842286a3)) (q (w 0x904113416d895a 0xf461f983d083bf 0x11da1f9c1490941 0x5644e44423839e) (w 0x836106871e895b 0x1d7a097c12f0d89 0xd722b4c34b0092 0x5cc00845a38276))))) (q (q (q (q (w 0xd0424545a582e2 0x16be0a4899a8b4f 0x11522d8c06d0cd5 0x110c23942f185e2) (w 0x16de1cf88f28b6b 0x109a1eec3dd0e29 0x1c9a1e4c45b0792 0x1942213c42f0862)) (q (w 0x112433844319406 0x153423344498cee 0x8142fd883a88cf 0x81438a84128a9b) (w 0x160c2b744139282 0x10fc26885448adf 0x170649783de8b07 0x1d122e4c371068d))) (q (q (w 0x5740ac8a0105c6 0x1262171c26b00da 0xbe625c82bf05f2 0xadc159814904e1) (w 0x19a224cc01300da 0x1b4337809b03f6 0x11340d345cb8026 0x222c4ed836c834f)) (q (w 0x14e4295436d8296 0xacc47084988a73 0x285a24cc73b0026 0x1e3c2c5866f0136) (w 0x11c41f38669118a 0x17742c1802109d2 0x8642a2895702c2 0xacc11a806d0932)))) (q (q (q (w 0x1cec00982b70292 0xadc236825a8567 0x177439d82b30026 0x96c0f185dc84b7) (w 0x142c4df425b8026 0x21bc29442b38a6e 0x11ac23687cd0a32 0x67c33e8545087e)) (q (w 0x4c12d826b1312 0x96c135838488db 0x16dc33743858026 0x19cc37681ef000a) (w 0x11520f7c01300da 0x58416288c50a82 0xd340f7848d0916 0x14dc15984710cda))) (q (q (w 0x1f8c4c4850b0a46 0x8d40a581d504b6 0x1134036866903f2 0x4c38e8143126e) (w 0x8c0ab42b3870a 0xfc42b8808b0216 0x172c2c582890b0a 0x23142ff866f0136)) (q (w 0xe240b088c3055a 0x11c426b81ad12ae 0x9ac25787150a8a 0x52c09181d50346) (w 0x191c22b896f046a 0x19a40fc86590fc6 0x50c49b844d00da 0x14a41c280130e3a)))))))))) (q (q (q (q (q (w 0x7ba011c25b0566 0x8c375885f08da 0x1f8c13589890566 0x52c0ea815d04b6) (w 0x1134036866903f2 0xe14009871d0286 0x149423582568047 0x1c7449b80230f26)) (q (w 0x8e1c2825b0026 0x1cbc13f84bf0f71 0x11442e285bd0ace 0x19bc04d81f9124e) (w 0x50c1f38407089a 0x19a40af82b51362 0x1f8c4c4806d1286 0x8c009825b070a))) (q (q (w 0xa3414889788047 0x8a045c0130046 0x14e2085c0131342 0x42c1348023095a) (w 0x82011c0130116 0x4c045810b095a 0x3aa009c0230bba 0x6dc011c66b03a6)) (q (w 0x42e21f87cc8117 0x52e4a08715138d 0x2e605984310171 0xd120abc0130d2d) (w 0x4c432341d38026 0x24a433b41318c6a 0x95e00982a683df 0x147a12dc0130541)))) (q (q (q (w 0x4c272427f8026 0xa8600984e08513 0xa8a153c01308c9 0x4c27342a38026) (w 0xace009863e855b 0x1a521a2c0130c9d 0x4c3e443858026 0xfc600984608713)) (q (w 0x1522218c0130a39 0x4c31444518026 0x1196009862688c3 0x1762235c0130c55) (w 0x4c316446d8026 0x21e00980868933 0x1a720d2c0130349 0x4c2df44bf8026))) (q (q (w 0x139600986b489c3 0x1212273c0130d75 0x4c31144858026 0x147600986c48a33) (w 0x90a28fc0130d91 0x4c36942438026 0x2f600980bc8a47 0x1e9a294c0130c41)) (q (w 0x4c19345378026 0x150600985d2864f 0x72a247c013091d 0x4c26741cb8026) (w 0x1be009806e899f 0x114a1c7c013071d 0x4c0f644538026 0xeee00983ba83db))))) (q (q (w 0xe8a1bbc01306ed 0x4c1b043a38026 0x1c6009807086c3 0x4ba11fc013047d) (w 0x4c190412f8026 0x4e00982f08643 0x196433880850ce9 0x103c2e042f18cd6)) (w 0x97c390845f018a 0x8bf 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242899462),(8,1035928528602734689),(9,5369356358),(10,1121523315909451977),(12,270246767659106330),(16,16175136961),(17,1080969473349320736),(19,65289410570967669760229511),(22,8302030234801161896089),(23,3408064),(28,8117414157133615890578),(33,8523368657784785199302),(37,936862535705043083),(39,113812339654689),(40,58337054090517623562469515),(45,544755279439118145865691332752),(46,123709554925713),(48,1080969475833340048),(52,13893034119),(54,1581239),(55,6577274922),(56,7785340978),(62,7674777876552794341512),(66,62128917061661),(67,13023815696137291300893),(69,9150666030035837780000),(70,8117414157133615882380),(72,3210107309380807507974),(73,106114483224718),(77,117659959230487),(79,1013428126947156118),(85,132506252337312),(86,544757697290793403921059741836),(87,995394484165582994),(92,554655172754491303161277718551),(94,9150666050926625734753),(102,75264635295529717749399686),(104,1116998272919207993),(106,66496823744058005491163275),(112,106114483200153),(117,105556874756128),(119,1049465170840576134),(123,65289853522526062416937096),(128,10403070095),(130,13826089103),(131,1013428677844017325),(133,1040455223813472463),(134,123709890822301),(135,1013428677374443677),(138,66801121396443998319747208),(141,1008912431550955553),(146,85772108693537),(148,85772108308513),(149,1116958682647896093),(150,1008911880117420065),(151,53331683188765),(152,83572547919905),(153,123155504037921),(155,869293695404458123),(165,1085491215993086097),(167,100949475365906288218857486),(170,596754806493123085232541761688),(171,428),(178,113259563843727),(181,13651626560119993008178),(182,132506654990505),(183,8892371075658583056529),(186,67707963330606158870315041),(189,1612345298024603689),(190,16712081580),(192,8265006121922442493985),(193,70428415458710186940809350),(194,126456723046450),(201,15503646889),(202,128102769434758),(203,1121528813870317781),(205,1121520016770343085),(206,7969808679346279465096),(210,1441187618443493401),(211,190229337309276),(212,114363102273707),(217,75264524651096823370743981),(219,136352328237113),(221,1040449725315506314),(222,1035933475196633138),(229,117277610963797497126060049),(230,1842034374364004401),(231,995414828620832910),(233,62129386946608),(238,98967926177937),(239,11437526291493953937430),(243,8892344074404670046384),(246,12987052816778924843040),(247,136349643186265),(248,12987016787981905428497),(253,396364599722958870),(254,968375087236817043),(255,132503433461929),(256,75264635318065312367788238),(257,8486470661086043586694),(258,132506252411040),(260,1540357530223042582),(261,1117016415599493277),(262,1040433231030558870),(263,9187564034428946186432),(264,116010826260627),(265,8523364152535823220878),(269,8486475167988299972808),(270,105563586428961),(272,59822521210098784730594229708680224808),(279,136905372663886),(287,1837521979582971929),(289,436897547869749277),(290,1117025214175510701),(291,106114483224721),(294,123158188458017),(295,100617461899411),(298,12987016787981637378080),(299,1441187618644951072),(300,118210990121095),(301,1441187618913452080),(304,869296444452176025),(306,136903694655641),(309,16712081601),(310,1080969473349353504),(313,1116998273120706712),(315,9187564026180326891665),(318,132506722107565),(319,1693419987324829752),(324,1657386792527724592),(325,106115020071065),(336,1657386792527921232),(337,1441187618913452064),(338,1441187618913386528),(339,1585320401323032608),(340,1121528812863611072),(341,203417436479543),(342,1657386792259289136),(343,105560364826703),(345,53332488683552),(349,36271058496239748084465688),(355,26297235985448724523532298),(358,106114483200145),(359,1121528814205984941),(360,136349643120727),(361,846849518089030855946956030024),(362,827042477460455760500823244872),(364,74961665804228828026634297),(365,127008090284233),(367,123709487816849),(368,123709555343560),(369,132504104575133),(370,1040449175492542598),(371,12282175623),(376,131956429291676),(379,65289410557456870878118033),(380,9150670556178675261608),(382,7261360160768925175141195976376392),(385,114363102224523),(386,932357286340444298),(387,123708011577501),(394,131954281414705),(396,199018181959757),(397,199018182058061),(398,1639371844329496620),(400,544988887064903712),(402,8117288054694178029595),(403,35737886392352),(404,9187514495932623872204),(405,8486466158589753491595),(409,132506990543021),(413,1504246261309063238),(414,1044962121505972430),(415,7969961829224621981831),(417,414379550068416534),(418,30790016974870),(423,1085491219214500000),(424,36574175444388092634726425),(425,96722330575292252660629536),(429,123158188490785),(430,106114214789273),(432,35738154893344),(434,8486475169637500330190),(438,136904298733713),(443,7785300018),(446,1035949424760234190),(450,544983387359035417),(451,1085497266461343889),(452,3579082729849385910298),(453,1080987070167130256),(455,7248404522),(456,132506251927705),(458,118761685377159),(459,66496823744058005826723980),(460,132505983885488),(461,1080987069696933920),(465,4362420253),(466,203416564064306),(467,203425086890034),(470,8523359645635378987153),(472,1035933472109625382),(477,13577884581332616077360),(480,36574175444400737622622240),(482,123709890437265),(484,104575662465883921071685655),(486,15100747921),(487,1540279456911474710),(488,12618117929805699014681),(489,544997684231733304),(491,13577853039091116417041),(494,1013431426690326673),(500,1837521980254511180),(504,413),(505,1013430876330533017),(506,190222021771293),(510,9187564032779745624237),(520,9187559539074045223080),(521,132506251952281),(523,126458870390880),(526,136903761952921),(527,1117015867454570701),(529,8302030243050049241230),(530,190221686292554),(531,213311766110280),(532,1085494518219399345),(533,190221015138330),(536,66528238829624),(538,64987289796530653948436616),(539,66497856761722834556936331),(541,12282151047),(542,9187491980133442781341),(547,14832697501),(548,1117015858796429344),(549,190229336743962),(550,1277979),(551,12987052816778052313120),(552,432),(553,56630687957071),(554,183623811194950),(558,101716906614955),(559,136903627563161),(560,420),(561,508960090113040416),(562,416),(563,12987052816778656350240),(565,424),(566,6174687311),(567,1085491219147350155),(577,55315034689386229911437448),(578,53332488618016),(579,116010759012502),(580,8892371089404491858087),(583,3579060207449847046166),(588,56630755123279),(589,968379483471134753),(590,9150670554528199868616),(591,13208413748962376736809),(592,1013430876330262681),(594,36271648864101102483046444),(595,1121520016233332893),(597,132506654941382),(598,15637807273),(602,1121520016703488160),(605,1117024664486863016),(607,53332220182560),(611,1121520013012082833),(615,463919145969901590),(618,132505379938449),(620,131957301805227),(623,105565331071033),(624,5369356302),(625,126457662332999),(626,6912786470),(627,7785431122),(630,136904298848416),(636,8892393620597372199057),(639,9187559539076864024783),(644,13726043988679308247090),(652,35738154827808),(653,194069976989770),(654,53331682918429),(655,4026982426),(657,66527433523256),(660,6174687258),(665,1067469673812541582),(667,6174728218),(668,136904768463032),(671,96768567337095),(672,1441187618644819997),(673,136349642924089),(675,16443400338),(677,1013430876934512797),(678,132506252402848),(679,136903359135890),(680,172633795076146),(681,136904298897592),(682,53199119357155449502834823),(683,67706930240855147390500897),(684,8486466158039661658246),(685,213308745809960),(686,224851335921670),(687,224853617901608),(688,3449143),(689,75264524664624667032158396),(690,2810167),(691,3547451),(692,113812742430862),(693,123709555335328),(694,3186967),(695,2547993),(697,132502560841870),(698,216057524879400),(699,220455571390504),(700,3187015),(701,3186983),(702,12953485489),(703,1121530462734835865),(707,132502762373262),(708,1687627),(710,3547447),(711,3383611),(712,3416379),(714,65289927079803932852248712),(715,131955220553809),(717,596758433233301074223644999712),(718,199018517487658),(719,544971292731113504),(720,3547457),(721,106114214764697),(722,100616522113121),(723,1044962121170411663),(724,15906513073),(725,7896143326083057901707),(726,224306009833544),(727,1013424279059439769),(728,1499200),(729,136901546647641),(730,123709554950301),(732,3514703),(733,2892119),(737,3514711),(739,100617394978988),(740,1085491219147604110),(744,3514715),(747,3514721),(749,113813011087499),(752,1008912432020783137),(753,172627352543258),(757,3416427),(767,2213861520664204460058),(768,1040430481446068370),(769,3416435),(771,1008923428546789520),(773,105563586494497),(776,9150670554527931424966),(779,3449191),(780,1013428127618302105),(786,8486497688185728516296),(791,114363102494918),(796,968374537145335946),(797,1020099166546597742856454406176),(804,12987016787981636993041),(845,1504253408134668358),(847,1117015867252736089),(854,12322934001327489499206),(855,14832836817),(859,9150621011629736509529),(860,13208413754460270542886),(862,119311441690777),(863,436899747295928345),(864,3088695),(865,436884901674221593),(870,131951059804241),(871,3099395317540793450536),(872,3481959),(877,1117024664487125199),(878,114363102232747),(880,65289669010057027776749704),(881,116562259992721),(883,106115489857681),(885,1035927981665894568),(888,11437526296992653131814),(890,127005874397233),(892,1121515066753458342),(893,936862535235281035),(895,15571148983),(896,136905372786871),(898,1121523864993988761),(899,1085491219751624864),(900,12684861504),(906,15101305032),(909,106114483224733),(910,12953428128),(911,127005875388566),(912,1121530462063755417),(918,132506252452049),(922,1121528813467664568),(924,972895730905047175),(929,12282372265),(930,132504104575136),(931,117657945956491),(932,127005875323022),(933,123708816728209),(935,118211795427475),(937,16443138194),(942,3449203),(943,113812742193290),(945,127005942538416),(946,11141234826),(947,83568722632727),(948,132505379938511),(949,62871780292669494613074056),(950,136355885293748),(951,3481963),(956,108208048433055081740124230),(957,1085491220020134095),(960,8486470663288824971398),(961,1013428127551529110),(962,1062970470956474549),(963,1040449725315760270),(966,9150670557827942711496),(967,123709622509772),(968,15503769783),(969,136904298930380),(970,121510196502728),(971,126456722907200),(972,9187577558973267247304),(974,123709286916303),(975,106115020226720),(976,132506252378321),(977,123709555318944),(982,1013430876196315281),(983,968388282986971275),(984,1121526065158389941),(985,1121520016703504534),(987,13652220971491749609499),(988,190221350682650),(989,1121528813870252208),(990,869298094524833945),(992,132502963167313),(993,16174645368),(994,8892375597952793968813),(999,13577312604388730871887),(1000,9187564033879257505968),(1001,123708951240857),(1006,12081045649),(1010,8486475169637500305608),(1012,75264635363109005894017224),(1013,1121520017039089872),(1014,1324114368224616471),(1015,13208413754460270772294),(1018,15054209561986395963442),(1021,123709555343393),(1022,9187577558970179969191),(1023,73752592536779443454320793),(1024,1040450275608510671),(1029,188022394642502),(1031,203426093613138),(1033,134155184078957),(1034,1020120928945452853645913292880),(1038,118761685942470),(1039,136904701567177),(1040,132506990485703),(1041,132506990485680),(1043,972895730301067417),(1045,106115557032093),(1046,118207567044679),(1047,13892731023),(1048,15503794342),(1049,1040450275608019079),(1054,14430118089),(1056,100616455241874),(1057,233653469462570),(1058,136905572950073),(1060,136903762043084),(1061,136904701501641),(1063,136904768413877),(1065,111229698309274075916787783),(1066,1121520016703463627),(1068,1080992019110232241),(1069,127558852731087),(1071,1121528264047395029),(1072,136905641001160),(1073,1085497266528428177),(1077,106115221397649),(1079,8855486620551492485288),(1081,136905372786854),(1082,199018181902347),(1083,14564352146),(1085,1117024664487141574),(1088,136903627759817),(1090,14564319433),(1091,132506722214096),(1093,136904298856608),(1095,3394592753520155508761),(1100,972895730300936330),(1102,11812569254),(1103,132502292406414),(1105,1013430876330262673),(1106,106115020095641),(1109,106115288629401),(1110,67707852753721205614714937),(1111,11409670183),(1112,123155772473377),(1114,1117025214578606253),(1118,127005942538390),(1119,127008023109798),(1121,113811266027659),(1122,170428060852262),(1126,8302030247448095752349),(1130,69521130766659259036942470),(1134,131957033476281),(1136,1515689),(1137,136355616964781),(1139,1040449175492542607),(1140,13577312602188029632529),(1141,8301958174457740894356),(1143,126456051818550),(1144,1121502421430018193),(1146,15503589511),(1147,80274080784518),(1148,9799082127),(1151,16174710961),(1152,132505111232685),(1153,12987016787981905813536),(1154,8855450582408893153424),(1157,1085491220020134100),(1161,114363102478481),(1162,127557845844088),(1163,1099008064873668765),(1171,188022394642454),(1176,1080981022584717456),(1177,968374535333167238),(1178,8597218685024632193230),(1180,11812520075),(1181,101167352152230),(1185,136902151184556),(1186,123154966519841),(1187,8302025744398761451680),(1188,1013428127618662560),(1190,123158188392481),(1191,196819561537574),(1195,15906242726),(1196,15906463915),(1197,1121530463808970936),(1201,9150670557824788332711),(1208,869283246352506959),(1209,123705595469969),(1210,828762948898177171),(1211,869295894427861149),(1212,106114953126060),(1216,1117027412192166038),(1217,927838291402875024),(1218,132505111232678),(1223,120960776274016),(1224,136903225057464),(1225,118209782145048),(1227,1612355194636263462),(1228,1085495068646301872),(1230,170428060852246),(1232,12953559208),(1234,123709555277984),(1235,1085497267669303441),(1236,238048025960486),(1241,1013428677642551441),(1244,12684951709),(1245,279803768429039432424491483185),(1247,1013430876934668495),(1248,12349530281),(1249,162181455118376),(1250,1121528813467697312),(1251,123709823328401),(1253,13872496542763753201720),(1258,103916131229862),(1262,66497856833787026402869393),(1263,869293695404605585),(1264,106115221422225),(1265,9150404801458388541468),(1266,3288653839),(1270,66498483964537087903039633),(1272,584374197137547170308611612812),(1276,203416228519991),(1279,98967926169768),(1280,132504104665261),(1282,103915392925853),(1283,136903694672053),(1288,1103508916796055759),(1289,1040450275608486038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387277,get4 s2387277 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387277 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe7a2a4c28706c1 0xf9c2974571920a 0x23142c684508a5f 0x1e1c1c7867a8b07) (w 0x19ec2d487ae8b0b 0x16140bb838f038a 0x5de00184c902b6 0x14dc2e484330cfd)) (q (w 0x5dc337838f0cf6 0x5de264865b01fe 0xe3e235847b1085 0x123229bc21b0fc9) (w 0x47a275c95709d6 0x162426245858152 0x664264846b0ede 0x162625f8670898b))) (q (q (w 0xa9a2c5c3f10b31 0x199c2198243010e 0x202a043c6a50d22 0x10cc1f681ed0b76) (w 0x3fc14380188487 0x90c16c868b0cfe 0x1bc42b2880a8033 0x198432e81f907da)) (q (w 0xe4c04380190cb6 0x5dc4d485c48033 0x256c1f382351016 0x16140968019045e) (w 0x1e1c0b986010cde 0x14ec29e83390332 0xec02280070a6a 0xdd41a6853308de)))) (q (q (q (w 0x2564020834b058a 0x24e40b084e90042 0x68426283030b52 0xe8c3304019835a) (w 0x4bc2728662810f 0x35a043c3b1010e 0x194c35b82270ade 0x34405884e50d02)) (q (w 0xedc052812307be 0x4742e3809d077a 0x83c0438585023e 0x24e40b080190ab2) (w 0x13a42d482c50042 0x11bc1a58533069a 0x11401d80410606 0x13440d089590006))) (q (q (w 0x6b40cc853d0a76 0xcbc36e4019898a 0x6b4262801909b2 0x19c436682888033) (w 0x42408e403b8cea 0x63c2564041811a 0x19ba043c301096e 0xe3416283cb07ca)) (q (w 0x7343fa408d8162 0x104204ec257034a 0x1abc2a240d782b6 0x4762e181568213) (w 0xf9c24982c51016 0x7e4477411f8cde 0x143449d84e700e2 0x14aa0bbc3930a06))))) (q (q (q (q (w 0x47c0bb8087810e 0x7e41d3411f8cde 0x19bc230875d02ef 0xe9a0d6c669031f) (w 0xf3c058823303ee 0x170c3ae81ad0726 0x19bc1f3815708c2 0x47e08f88dd091a)) (q (w 0x6b6217835f1375 0x1afc36184bf034a 0x7de22885a1026a 0x11442d0818106a5) (w 0x89e26b89168303 0x7e409081230139 0x85c3d8867f066a 0x23840af8411042a))) (q (q (w 0xb0c0c08447044e 0x144c35184170ca2 0x1684230875d046a 0x151204ec29908a2) (w 0x724140842d12ae 0x27419383610566 0x8d4200840b07ce 0xa64126852511ba)) (q (w 0x27608f840f080e 0x12fc15982830359 0x19620c0c32706c2 0x10cc0af86cd059a) (w 0x98c33884bf0566 0x2741f3866b04d2 0x250a04ec11f080e 0x48c1268133048e)))) (q (q (q (w 0x47c203840f013a 0xae442c8538813b 0x7e40de4133856a 0x4cc12641ad8cf2) (w 0x101c207840b0246 0x108415986708267 0x1a020dec50309ce 0x7de32986a703ee)) (q (w 0x612113c0d71275 0x137417e423383f2 0x6f4260846306be 0x7dc11988ef0d06) (w 0xacc18f842f035a 0xf9c2818671097e 0x4cc203840f078e 0x1dbc2308617023e))) (q (q (w 0x21c04e822708d6 0x21ac32d41bd813a 0xacc1b184330c6e 0x7de341867f097e) (w 0x10cc32c886b0d99 0x21a119c4bf0566 0x8cc20b84fd0a06 0x1d741f381f703f2)) (q (w 0x4cc11381bd08c2 0x21e08f8407013a 0xad204ec2330ce1 0x27604e81231342) (w 0x9343388597097d 0x22fc25888dd013a 0x103c2038087091a 0xd12043c3e7023e)))))) (q (q (q (q (q (w 0x10fc20f409d83f2 0x4ce0d281cc823f 0x1ea08ec11d124d 0x162c12d40e981d2) (w 0x7de10a826e837b 0x89e0a189470a95 0x434220836b1291 0x11ca113c143044e)) (q (w 0x12cc13e4233919a 0x91e1c084f88487 0x27212dc1d91045 0x9bc07a82638162) (w 0x9a60ac821f02ba 0x9a434f80b903f5 0x2e610f866f0246 0x2e20fdc4d304b5))) (q (q (w 0x2e609182050e8a 0x245c096837b10c5 0x134c0ae85110586 0x199a096c1230e8a) (w 0xd6a095c6910256 0x7ec09683c3122e 0x8143a284d30172 0x221c2a240b98246)) (q (w 0x245c14b830105f6 0x7ee0ae876d09a6 0x47c1618301110d 0x148a08fc6af0772) (w 0x15140d784f3092a 0x1db40fd812b023e 0x134c0ae80b907ce 0xd6a05cc1230e8a)))) (q (q (q (w 0x48c2a68291052e 0x2e4091854c823f 0x816410881c8257 0xd6a12dc1eb1299) (w 0xf0c508860713ba 0x48c0ae85450eda 0x9a4222835a84d3 0x24044118245025a)) (q (w 0x4ac3a284d304b6 0x6dc09180b9023e 0x2e610f81230e8a 0x48c4e2872d1115) (w 0x2e4135835a823f 0x9dc25982468257 0x9ac095894d09a6 0x2e605c811f0172))) (q (q (w 0x142c3d085631215 0xa5c26984430a8a 0x14840ec87c4823f 0x4ae26985450a16) (w 0x1c2096c83d0a6d 0x4b4337807183f2 0x8bc16783330672 0x1514281850b0256)) (q (w 0x111a095c29709a6 0x19c2096c12b0486 0x4b41a6842d090a 0x47e095811f0172) (w 0x2084255412b83f6 0xd12096c4d3088e 0x2c40fc821f09be 0x140c03841fb87be))))) (q (q (q (q (w 0x134c14b812d0a8a 0x1c40fd866e80e3 0x14441da812b05c6 0x4b42a2811f02ba) (w 0x47c33b84d3052e 0x1512038c11f11c6 0x57428882c30732 0xe2208fc4d31046)) (q (w 0x113433883ed0726 0x19c421986588257 0x4ae33786770256 0xf7c2a283b3023d) (w 0x3b406f812b1302 0x1d1450082710292 0x87c135829103d2 0x2e4269815902ba))) (q (q (w 0x3dc1ef40ed80e2 0x2c426a86bd01ef 0x13d4039837b013a 0x1c4269815103d6) (w 0x65407b407381da 0x13cc3d082631066 0x41c4d3824509ea 0x9bc26980730812)) (q (w 0x3b40ac821f02ba 0xb940b0858280e7 0x23d427a812b06e2 0x2e426981d9116a) (w 0x3b40db807300e2 0x152432f4073843e 0xb1400940f78d0e 0x23140b08493020f)))) (q (q (q (w 0x11442c6821f01a2 0xdc40aa411f869a 0x91427a811f01ee 0x1c405c84d303b2) (w 0x3b410f807301a2 0x47e22685e280e7 0x1c408f82870cb1 0x16642a08658823f)) (q (w 0x87c068811f0b1e 0x19ac05c807101da 0x279427040d181da 0xc9c07b858d118a) (w 0x147434540f788a2 0x1a9208fc65d0826 0x8f44f18413025e 0x2e410f811f01ee))) (q (q (w 0x34403980ed00e2 0x6d40dd812a80e7 0x67c461405980b2 0x15840db88c481a3) (w 0x178c0df859302c2 0x34402c82810356 0xe1c1b88367089a 0x91427a834d00e6)) (q (w 0x2e4269821f03b2 0x19ca02cc0ed00e2 0x1c6235876f0b3a 0x1c411785210211) (w 0x56437581b30332 0x13d410f8059059e 0x1660ec84d309e6 0x18342f382210a11))))))) (q (q (q (q (q (q (w 0x8dc11c85770abe 0x8943f6822280e3 0x13441b384f480e7 0x25d44ea87848173) (w 0x13ac1a084f511fe 0x3b641781730f22 0x166c1f383ed131d 0x123433584df09de)) (q (w 0x10a40dc81e30cde 0x113426f85fe81ef 0x15141408295051a 0x22743b481610a1e) (w 0x57c0fc80f709ea 0x19a402c87c302da 0x42627485a681ef 0x6e408484890c5d))) (q (q (w 0x2532084c4d109d6 0x48c055811b8236 0x1640af810901ee 0x5b403280ed0cd2) (w 0x3de1ae815e81db 0x46c091871b0bc2 0x110c14981230dce 0x182c084c443049a)) (q (w 0x223c0698342823f 0x252433780ff0166 0x191c092865906fe 0x10b4091843f0e2a) (w 0x47c03686690212 0x34c094867081a7 0x48c38e40d38212 0x98408a40ff843a)))) (q (q (q (w 0x34c091802d05fe 0x22c423480ff043a 0x10fc10e87150b5e 0x34a016c0d31162) (w 0xb4a016c02d078a 0x8640af40ff8726 0x45611e82a28213 0x10ea08fc2351275)) (q (w 0x25441740c98192 0x4b604a83a08257 0x10b429484430899 0xf543ce838d08e2) (w 0x3342a1412f825a 0x1b407540cd846a 0xdcc0988315019a 0xed41d9877b08e2))) (q (q (w 0x314036866b025e 0x25409683d50e72 0x14b411588be819b 0x150c1a840eb8f32) (w 0x19ac33a80eb0cee 0x1b412686711326 0x33415f83b5018a 0xa9a075c12d07aa)) (q (w 0x46432c84330a36 0xc2401e8047069a 0x4ac0a9834b0692 0x1ce400483d9071a) (w 0x934338809507aa 0xedc062806d019a 0x1bea066c12d0766 0x241ec80cd06ea))))) (q (q (q (q (w 0x25409683d50e72 0x33604a839f01d6 0x3ae09181190439 0x3aa096c4770499) (w 0x46201bc03f006e 0xf609e803d008e 0x352075c1930975 0xc18240d58272)) (q (w 0x3340678017003e 0x5e04a839d0582 0x140200fc569038d 0x1d741c6847b03f2) (w 0x334334867308c2 0x35409b82f0819f 0x4be36d838b04ca 0x11c09784291185))) (q (q (w 0x32c41785db0ad2 0x122c44c801d0312 0x20741db83b3117e 0x33404a80cf0086) (w 0x7600b83d907aa 0x5c1ec812b0ebd 0x87401e834a8087 0x1c840454037806e)) (q (w 0xfcc01b847301be 0xdc43ca83b7076a 0xd241b583730f3a 0xc06580670bb6) (w 0xf541ec801d0086 0x5e04a80cd002e 0x4ec15c828b0af9 0x1b400180cb01ce)))) (q (q (q (w 0x4ec0c682b8803b 0x1b400180cb01c6 0xdc41587bc806f 0x1b400180cb01c6) (w 0x3ec02888aa806f 0xc065813b006e 0xac201bc01d00da 0xac44bc813b03aa)) (q (w 0xdc05180db0276 0xde03680030196 0x1b400185a30195 0x70201bc0371056) (w 0x22ac07d8187031a 0x4ec147882b0222 0x1ef201ec045007e 0xf40e181d51156))) (q (q (w 0x7401b803f008a 0x7603680030196 0x45a01bc0e102bd 0x2cc0ef403d8146) (w 0xae4470815e807f 0x24c0d040438f3e 0x124433940518386 0x584162847f092a)) (q (w 0x90401f83d10a46 0x170c228858d0c8e 0x26c247403f82ae 0xfa049c6470cde) (w 0xfe289866f05a2 0x4ec070828b01ed 0x200400b8a128167 0x336410878c8197)))))) (q (q (q (q (q (w 0x11c2067c4070195 0x140c42240db8216 0x37e1bb8345023a 0xf82070c25102bd) (w 0x120428082c5071a 0x7bc06982b281c7 0x4c433540d3885a 0x3de18a83ba81cf)) (q (w 0x119a085c1270a81 0xc8433b411187da 0x109c1778012823b 0x25d449d412788b2) (w 0x32c20786da8257 0x16540c880f4825f 0x5460508409027a 0x8cc25084190219))) (q (q (w 0xbfc4a4413d827a 0x16540a88031057a 0x252421f84748063 0x76003801c82a3) (w 0x22720aac26b041d 0xdc427f41598a7e 0x1e003843682bb 0x5b6036874303e9)) (q (w 0x61e1e9882d0d71 0x6264a786d108d5 0x19ba0c6c42308e9 0x18c44f41918412) (w 0x65618788748327 0xd613c803504f5 0x4220d9c1230f3d 0x125448a41098316)))) (q (q (q (w 0x74c31d823507ce 0x6d61f8832708c6 0x95410382f30949 0x16642ea82a504ae) (w 0x74e10688bc8377 0x77e0eb81d51299 0x7a606180250339 0x4a414984570bc1)) (q (w 0x250c47889768253 0x1e3c4d241eb859a 0x48c0a8837906fe 0x23ac221805a83eb) (w 0xad40ed815f042e 0x494384871b056e 0x19c414c812303ea 0x1c543d6405b8252))) (q (q (w 0x11ca092c4050f1e 0x22092c12507ba 0x15c41f080c3003a 0x43417a82ff0b2a) (w 0x11cc23b82270722 0xb4239401d8812 0x74094c409005b 0x16a00ec12300b6)) (q (w 0x744b981230252 0x99c4ef401d80b6 0x2782094c05b0246 0x7840d981290246) (w 0x22c4145805a8253 0x9a0d9c01d0252 0x57a013c40d0186 0x77c15841fb83be))))) (q (q (q (q (w 0x6cc091815f051e 0x81e00e81291162 0x81c02d812306b9 0x81c1338036840f) (w 0x4a40d988b100b6 0xcc403c401d803a 0x18c03d40378102 0xb74370405b80aa)) (q (w 0x15402982c302be 0x941ca807a80c7 0x11dc4a640798246 0x4b400e812300f2) (w 0x4b203cc01d0246 0x9a040c01d0246 0x9e23c810d0226 0x3e407980a500c5))) (q (q (w 0x9c4a6802503d2 0x48c03c80810186 0x11dc1ad4027803a 0x9e00e8123004e) (w 0xd6c4a6802500b5 0x7409184090d7a 0xb7c0734027804e 0x18e126805b8c16)) (q (w 0x11ca013c01d004e 0x253410e8409021a 0xbfc00e812301ce 0xb7c3054079804e) (w 0x1e40128081849a 0x7402d4079803a 0x71422e81c680b7 0x4341cf833e8227)))) (q (q (q (w 0x3cc00280a508e6 0x48c02d84090186 0x2bc239410d80f2 0x10240ce80f3021a) (w 0x14091805b0186 0x62c0fd405b80f2 0xb0c01b81e901f2 0x3cc052839504b2)) (q (w 0xd6c12680790186 0x16c091801d129a 0x3c405181dc815f 0x25341ad824d0246) (w 0x8540c5815e81e3 0x6c01b81af01e2 0x1af406180790246 0x16c4a6824d015e))) (q (q (w 0x30c1f2401b803a 0x21dc00e805b049a 0x10405780050036 0x2bc35786bd0662) (w 0x9c02d824d06b6 0x6e00e81230006 0x7da013c3e70195 0xde07a80f30052)) (q (w 0x16e28f829d0139 0x87420481230b69 0x1e600e81f501ce 0xcb41988397073d) (w 0x29406a40af8582 0x2bc04c839e8187 0x19b41a68106815f 0x48c05783e481ab)))))))) (q (q (q (q (q (q (q (w 0x93435e840306b6 0x7242ab40af803a 0x8f41408101037a 0x37433480390232) (w 0x2bc07280c5017e 0x19dc06a835b0246 0x1af419886af081e 0x2be00e8079049a)) (q (w 0x2c41d9832500b5 0x29409183e307b6 0x2bc1cf83da80b7 0x24026805b01aa) (w 0x19a44a6835b0036 0x93406a80af104e 0xf8a02dc01d00f2 0x354057805b017e))) (q (q (w 0x19ac00e8079049a 0x5c01b405b803a 0x140c22385450ffe 0x184c15089cb0992) (w 0x6dc24b83f10bfa 0x25340918677017a 0x19d41ad824d014a 0x32c00d885f0ce6)) (q (w 0x1b8c35e8671003a 0x25341b4837506de 0x16c1a6801d049a 0x39c09e821c806f) (w 0x7402d803706e6 0xb5c00b83da806f 0x18644a640178f06 0x16e00e812301ce)))) (q (q (q (w 0x15ca057c0370ff5 0x356032878d12b2 0x1940e281a9038d 0x1ae40b0803700b6) (w 0xd2416280d50cea 0x118430b8065068e 0x19cc33b803700b6 0x1dac21a800881ab)) (q (w 0xd6c06a82bd0056 0x6c00e8123015e 0x10206ac03700b6 0x73c01481df140a) (w 0x12c032807b00fe 0x100c16180550246 0xd6c01b805b081a 0x20400e80d50812))) (q (q (w 0x10601b801d00b6 0x812025c01d00c5 0x22ba02dc78d057e 0x19d419b8997020a) (w 0x1af424e844700aa 0x22040c403081a 0x71c1f1805f017e 0x265c3f78161058a)) (q (w 0x1324040805b0cea 0xc342ce84c10332 0x25341ad801b08f6 0x185c01785eb0cee) (w 0x74336867308c2 0x12c020803700f2 0x3643ee80828083 0x1ec01489b88097))))) (q (q (q (q (w 0x464090810100b7 0xd6c440844680f3 0x20600e8123096a 0x31411a809d0cd1) (w 0x3bc10185310162 0xaf4015881d086a 0x6c040862506fa 0x934207894d06b6)) (q (w 0x20600e8123096a 0x8d42a789350e09 0x2c40628669013a 0x276207801b0406) (w 0x1d3c3c082f70435 0x6c04e80bf0142 0x934207894d06b6 0x2644f6409d803a))) (q (q (w 0x2843a783df0586 0xb143bc4099817e 0x3561ef83e30a8e 0x35406c89b90071) (w 0xa423d84610c2e 0x220404c80090ed6 0x25341ad801b013a 0x204126840f0ce6)) (q (w 0x10400e8123096a 0x103417b4039806e 0x1c7c28f86688083 0x48407e80970502) (w 0xb0c22380550232 0x1d3c05f81230082 0xc2020c0a10072 0x48c020894d0812)))) (q (q (q (w 0x126c05f801b003a 0x111a018c01d017e 0x74057835b05b6 0x48c03c40398072) (w 0xc4004804d006e 0x2bc4a6835b0036 0x12a020c039003a 0x2402680370246)) (q (w 0x28c4a6801b0062 0x74057835b0082 0x20c0c580f88097 0x48c02589b90052) (w 0xc4004804d006e 0x2bc1ad894d0036 0x6c44f8404b803a 0xa4015815f0586))) (q (q (w 0x5d4080807b00fe 0x10405180a50096 0x2534004804d0072 0x7409180af06b6) (w 0xa601880370036 0x5d4090810101d1 0xae4a6835b0246 0x10241ad840d088d)) (q (w 0x13401b802b003a 0xd6c00d80310012 0x740148409129a 0x6c01888f68057) (w 0x740148409129a 0x24026802b00b6 0xa4204835b129a 0x6c00e81230062)))))) (q (q (q (q (q (w 0x6e00e8063006e 0x22b432684630ca9 0x6c298870507ce 0x1f04291401d846a) (w 0xae1208029897e 0x2e005800d09c9 0xa92006c1d907f9 0x15e42134031850a)) (q (w 0x170c40582ed01fe 0xde0ab82b3097e 0x19bc33984990cd9 0xfa418584248073) (w 0x1b04462404188b6 0xa2025c49504fe 0xf0433a40558392 0x16e3358677036e))) (q (q (w 0x22f2031c35f097d 0x270c03940798226 0x5cc0e9807880e7 0x1ee125810a80f3) (w 0x1fe03c81651081 0x5bc3b183ad01c1 0x19ba040c1e502e6 0x5840254027804e)) (q (w 0x32c45f885b07ce 0x20e18489128097 0x2661aa81bb0559 0x1343a389d50079) (w 0x1d2403c87dd008a 0x1940b981c50eca 0xf600d8123129a 0x1fa022c4431145)))) (q (q (q (w 0x17f404c404d82e6 0xa0c0e8807280ff 0xc403f4099850a 0x1bd41b040318b32) (w 0xf64243407f8a32 0xc8c429869a813b 0x26604c81148143 0x5cc051c12b0011)) (q (w 0xf601e835a814b 0x48c09e88a301cd 0x2fe0648010815f 0x61a06ac0690021) (w 0x121c1088161046a 0x36606487810406 0x7e42cf823d0131 0xfc42cc86a70d02))) (q (q (w 0x1ba04cc4610ac2 0x142413a84c3063a 0xa142af85f90c1e 0x1be230875d0506) (w 0x1bc0bf81790311 0x1be23d8361064e 0x59c28b800f099d 0x11ec16584e50902)) (q (w 0xe0c003806a81bb 0x6427b89990386 0x79c15f80a90972 0x1e268815b0886) (w 0x6618c84cb0541 0xd341e9829f0559 0x110c2da847507ce 0x1eea035c4970246))))) (q (q (q (q (w 0x10040cb40a983ca 0x12a405484d5067a 0x281c0b981128153 0x239c089893a81c3) (w 0x7f2072ca0702e6 0x27424940e984a6 0x3be12e89c0813b 0x1f943cc838d101d)) (q (w 0x32c200821281e3 0x75408d815e81e7 0x48c15c81db03c2 0x18e1fb806281eb) (w 0x14603281e100a1 0x1b9c4708215026d 0x1464f0806500a2 0x175c15981ed004d))) (q (q (w 0x22940f7402782ae 0x1b344a1815f097e 0xad40f181d503b6 0x3e628f8281056e) (w 0x42401d80d31025 0xad40e481e31286 0x2cc3388293056e 0x3e4226803b8e36)) (q (w 0x14433883f10bfa 0x472028c06d0cd2 0x34e33780b38b2e 0x16b428384cd0abd) (w 0xc6c27e83ab0f9e 0x240c24b8063093e 0x19dc0fc847b08c6 0x175c33686730cea)))) (q (q (q (w 0x185c1f885fd02ae 0x11942f584610eba 0x24207ec05101f3 0x19bc0a783eb0016) (w 0x1404281838d0402 0xf9c0ca831b09fa 0x7e4231890308f6 0x16e433686730cea)) (q (w 0x11843ae81570bae 0x3f4005c4650bd6 0x2c07c409180a2 0x246048867081f3) (w 0xc34093857905a9 0x18c07ec1570b72 0x165c33b84631206 0x55c2eb866d0cea))) (q (q (w 0x14404883c708fa 0xea048c05101a6 0x17f4048839b03d6 0xee338805107e2) (w 0x10e02c81e30085 0x22940af403b8076 0x1b401d866880a3 0x11ec24b82fc8077)) (q (w 0xf9c33780cb0ce6 0x192408883ab0872 0x18d4366865903e2 0x175c19c81450276) (w 0x18c230861702ae 0x1b6c33940638cea 0x9041c283d30cde 0x19dc031864703de))))))) (q (q (q (q (q (q (w 0x20a031c1f90cea 0x196428e83f5069a 0x20e0ab85d1027e 0x19cc281847b09f9) (w 0x1d7444080cb0f32 0x4ec049809188c2 0x192428e83e70cb2 0x1b404186350d9a)) (q (w 0x55c2eb81f90cea 0x18e01d867100c6 0x18c01d813b0735 0xfbc1fc80fc8107) (w 0x3e423e80830c8e 0x1214336867508c6 0x18e03186710b2e 0x5844a785151189))) (q (q (w 0x7e427e81e3113a 0x11442c6867308f6 0x1f0c230875d0c2e 0x24e031808380b2) (w 0x7bc29184950041 0x4ec323824104d6 0x18c01d80590f86 0x1f0c21980268043)) (q (w 0x47407e82a6804f 0x11f431a83570892 0x34e33681570bae 0x51432381ef0055) (w 0x19b422780d303e6 0xec0ab85d7004e 0x1643e1826b0126 0x19c4010865900c6)))) (q (q (q (w 0x133417786ce8043 0x5441a682a1102a 0xe9c28285070cde 0x58c3f7801909fa) (w 0x125c4cb847b03f2 0x1d7430b83f10bfa 0x19cc23285eb08c2 0x267405880e28033)) (q (w 0x11442c6847b03f2 0x9e230875d0c2e 0xf4c1f382d10cde 0x640a486470482) (w 0x19d43398677092e 0x26fa015c0210033 0x101c00b885f0e2a 0x19bc23d89f8802f))) (q (q (w 0x11843ae8673002e 0xf6c04a8570802f 0x19bc162840707c6 0x19b41ac845308aa) (w 0x19cc1b68635002e 0x5e0ab85b90cea 0xae04180210056 0xfc1ff879d02a1)) (q (w 0x207201dc7d30ad6 0x24c400982c510f6 0x19b40a88125069a 0x191c145820a80c7) (w 0x7e42258385089a 0x19bc0ab85d10cee 0xee33b803b00c6 0x18e33b86db007d))))) (q (q (q (q (w 0xb141c6887b07b5 0x25c419d842b007e 0x1134031866d061a 0x174401d81490286) (w 0x19d433b81570b72 0x20e00d866e80c7 0x142049c39301bd 0xd143b3871d06ba)) (q (w 0x8d4041812303f2 0x14b2010c02101ea 0x19a2028c4af10c2 0x24a010c06d0042) (w 0x256067866f0136 0x19dc120804b007d 0x1f4c32381f9012a 0x12e010802b00da))) (q (q (w 0x13b4055803b0031 0xee02581230042 0x48c02180190041 0x18c01040198056) (w 0xae02180198032 0x23140b081e31139 0xac0a486470482 0x84228858d0cee)) (q (w 0x10aa00cc01900b2 0x7240468307089a 0x12540b083bb0452 0x1634162848b0926) (w 0x11442fe80130ba2 0xfc40fc830d02ae 0x19b433a863506b2 0xdb400b80210076)))) (q (q (q (w 0x6413580190042 0x1962009c06d0cd2 0x8c14383e700ba 0x19ac33a836107a6) (w 0x48c2da802c802f 0x8626480cc8033 0x2204424885f0585 0x39c3a5860a8057)) (q (w 0xb600c841b0f26 0x2ba01dc141098d 0x16a021c123087a 0x12e33b867107da) (w 0x1ca02dc05b0ce1 0x2314142828302f2 0x11442c68361064e 0xa1401a405d83f2))) (q (q (w 0x5a42c080010aea 0x2d42518507118a 0x10c42c8858d016e 0xbc22883450a46) (w 0xfb4000c1f90026 0x41f38018806b 0x19ac10f84df0106 0x14429840018026)) (q (w 0x7341f44019883a 0x10e021804e80a3 0x19bc1f38497004d 0x6dc025805b0cea) (w 0x87c00986770ce6 0x12e009866a804f 0x2e013800b0ce1 0x103c0c0823b0c8d)))))) (q (q (q (q (q (w 0xe9c337809107ce 0x4c338866b0cea 0x11843ae81f9004e 0x5dc041400b8016) (w 0x11843ae800b004f 0x13e04c86a88017 0x1fa202dc47b0ce5 0xe94281866f1102)) (q (w 0x504022406389fa 0x87c009808b0aa2 0x12c339847b00c6 0x11843ae84510ace) (w 0x802022c1f90016 0xb243674063880e 0x1a443f7849f0a0e 0x132c1c683a900c6))) (q (q (w 0x5ac2808503099a 0x1a1c3cb81ad055e 0x185c10f868d0d1e 0x1b6230875d03f2) (w 0x4c33b81b7002d 0x5e10f804f043e 0x140c00b8063031d 0x16c28084fd071a)) (q (w 0x1b4230875d03f2 0x2e009800b008a 0xfc42cc81150ced 0x11843ae8026802f) (w 0x1161d38082804f 0x6da005c0270015 0x11f402e821f0026 0x1943248630804f)))) (q (q (q (w 0x3cc1f388ad0caa 0x13e40f80cb025e 0xc414d84bd04f1 0x13f433a85fd0f9e) (w 0x19c432387210a06 0x13c00e84950cda 0x159c1f885d5043e 0x7e4230875d08a2)) (q (w 0x17411d823d046a 0x2c025802708fa 0xaac2d98036803b 0x19bc230875d0672) (w 0x9540288030806f 0x6418b80370cda 0x19bc33886750c8e 0x8d41f885d5003a))) (q (q (w 0x17411d8237047a 0x2c025802708fa 0x36c20d86468033 0xf5c31a401d8f3a) (w 0x19b420d83cd0a62 0x17f400e86750c8e 0x642a9823b07e2 0x12c02e8235004e)) (q (w 0x19d200cc00b08fa 0x19dc0db8671006a 0x2c23e821f0026 0x7600c80830096) (w 0x1041e481030ab9 0x30c37140318106 0xd2c1a4875f008e 0x19c4018880b058a))))) (q (q (q (q (w 0xe4c04980b7016a 0x19400e884b088e 0x4c4a2835b049a 0x170c041804b0016) (w 0x640fc81570ba2 0x19d400086768063 0x4c01880430003 0xc600c800b08fa)) (q (w 0x40c35680a1058d 0x2d43dc83af0ce2 0xaac049830d08da 0x7433686750726) (w 0xfc42fe80830016 0x7e40ab85d10b72 0xc4230875d0032 0x740168000803b))) (q (q (w 0x64005847d0026 0x15b41f680ba8003 0xa140e4855b0052 0x1bc400780170b3e) (w 0x7e41a284510b1a 0x140404480450002 0x19cc283847b02c6 0x6dc1a28671030a)) (q (w 0x1bc4230875d043e 0x4c33b84510b1a 0x2272005c1f90096 0x584013894d03ca) (w 0x4228858d0de2 0x3e0fc80130cee 0x4d436183fb00a9 0x12c02c800f0016)))) (q (q (q (w 0x87c0db86710002 0x2272005c0130cee 0x1bc42cf81610392 0x11ec038806e801f) (w 0x5c142800f0d52 0x1634025805909b6 0x11942f5861708a2 0x40fc84610eba)) (q (w 0x1542007c04b004e 0x114401f85670722 0x12c33b800f0036 0x2e00581f90002) (w 0x4005805902f9 0x2e20387348003 0x3e1c181e5069d 0x19c200bc3910439))) (q (q (w 0x4334867701aa 0x407586688033 0x19a2013c019003b 0x75c03e40298002) (w 0x15c05681530dc6 0x117c01982c1088e 0x1a400988810056 0xae14b80d701de)) (q (w 0x55c2e887b70f71 0x11942f584610eba 0x8d401140318726 0x156443780650a56) (w 0x13ec28180310612 0x1964015866f0726 0x19c40af847b010a 0x1d7402586750ce6))))))))) (q (q (q (q (q (q (q (w 0x3bc034801308c2 0xae014802701ae 0x8a019c0d10b8d 0x24ec11a80e100ca) (w 0x9c0098087140e 0x9e015802902e6 0x1d403b841501f5 0x5b4371825f014e)) (q (w 0x67c181874713fe 0x1e43a48765038a 0xae0b988bf01de 0x11ec2ac83090061) (w 0x6c4a6867300ca 0x4c01ac08300d2 0xde00080270cd2 0x4c000803d0cd1))) (q (q (w 0x9e0138037007b 0xa1c2a1813d0cb1 0x7c032826d0046 0x253c2408161058a) (w 0x118424b847b0c2e 0x19dc33586730cea 0xca00fc0270026 0xce3c983130336)) (q (w 0xcc15e885505d1 0x5740af8349068e 0x3bc034802701ae 0x22040ae82e08067) (w 0x140c3fe4037880e 0x11ec11a84fb0256 0x1d743398023105e 0xdc337839308c2)))) (q (q (q (w 0xcc03280270026 0x1d7a00fc029003e 0x1ac10e403391aa 0x63201fc6750cd6) (w 0x17f401f837300ca 0x10c33b867307e2 0x9c009801f0246 0x11da01fc01d003f)) (q (w 0x97c293810f029a 0x1940338341014a 0x4c01587910dfe 0xfc00a802900d2) (w 0x130200ac01f004e 0x17241a483090042 0x14540c2401f86e2 0xa9412b838f04ea))) (q (q (w 0x13c424081c90992 0x184417c82c51332 0x19dc47181a103fe 0xfc42cc83710cd6) (w 0x7c03384610c2e 0x19cc23d84650bd6 0x4c00a80290032 0x60c427815e803f)) (q (w 0x156401980490b0e 0x22010c01500d2 0xd1c0af831101d2 0x5542008367001a) (w 0x3603480150042 0xf9c194834d0b11 0x7c00a80130552 0x6e429380a28043))))) (q (q (q (q (w 0x2e41b3802789e2 0x34033802109a2 0xaa401480ef00d2 0x8600f80150026) (w 0x1f4419584d1004d 0xdc401b8329001a 0x4c15488850042 0x7c077801500d2)) (q (w 0x93c34f400d8052 0x3b447f859b0e2a 0x16c400a898509d6 0x19dc0b98831117e) (w 0x3401487910682 0x1d940528009046a 0x34014817300d2 0x24e427785aa8013))) (q (q (w 0x22fc4188009003f 0x340b980150dfe 0x5cc00a88730052 0x1c52004c029001a) (w 0x1c1c23a81310832 0x643358371001e 0x4c0048123002a 0xf438a8474801b)) (q (w 0x20c400f87650682 0x340b987910dfe 0x19a400d8123002a 0xd2006c0010012) (w 0x19a400680130086 0x3438080010012 0x260008669002a 0x2cc07580bf0cdd)))) (q (q (q (w 0x16b2006c0090cee 0x3c417582bb0266 0x19d4339847b0636 0xfc42cc83c70a26) (w 0xf7a00ac3ab07ce 0x27449c80199266 0xf9c0e4801502e6 0x12140da85eb0c06)) (q (w 0xd54009802f08c6 0x3433a80090cda 0xa402586710192 0x7e0b0893a802b) (w 0x19cc271825f09ca 0xfbc50380e50c8e 0x54337846307ce 0x19c400686750cda))) (q (q (w 0x62006c0290012 0x560b980c9013a 0x19bc01c83cd05a1 0x11ac368800d01b2) (w 0x125c47486350052 0xfc42fe866d0cee 0x19ac33a80090ce6 0xb7c32c40198026)) (q (w 0x2c40c8899300f6 0x170c47486350032 0x55c24b85990bfa 0x19ac336867507e2) (w 0x2400686730cee 0x139200cc0290026 0xf8c24382c502c2 0x6401484070f66)))))) (q (q (q (q (q (w 0x110c0d34021801a 0xe7c1b287eb085a 0x174401080c710be 0x101c004802902ae) (w 0x86339800d0032 0x139406b8235003d 0x24009802309c6 0xec226844a803f)) (q (w 0x55c2e8866f001a 0x7c00c80090042 0x64010866f0052 0xb441e9400d8ce6) (w 0x661e686770a86 0x44a00fc01d0019 0x39449d801500be 0x5cc00480870df2))) (q (q (w 0x47c1934015801a 0x1344c181c900c2 0x16c40b980090026 0xa400a800d0052) (w 0x6840e0400d803e 0x23e43ee85a50aaa 0x9424180050006 0x48c00086690182)) (q (w 0x9341ad894d017a 0x3400086690ce2 0x20a001c0130cee 0x4c339866b0032) (w 0x3da001c003001a 0x19b41f880030bfa 0x19dc33984970012 0xe33a801d0026)))) (q (q (q (w 0x2c43a9852f099d 0x8c4116812b092a 0x139423d81610902 0x19b4165824d04be) (w 0x4c339846b0da2 0x19a400180090106 0x8c2002c001001a 0x26ca00ac0c102e2)) (q (w 0x106c2bf89c7077e 0x1400cc4c70c16 0x19a400181230026 0xb0a002c001001a) (w 0x97c49889910f46 0x87407384a70836 0x48c0048013129a 0x400686690006))) (q (q (w 0x5cc00a82e4803b 0x74002801b0012 0x19a4009824d04be 0x640018001001a) (w 0xc0918013003a 0xe000800d0cd2 0x1600885a50325 0x19c400086690cee)) (q (w 0x45a006c0030722 0x23e40298097011e 0x9440af81ab0c72 0x6fc04081c51272) (w 0x242d281e50ec6 0x4334816f0cee 0x341c886710006 0x3c001400d8006))))) (q (q (q (q (w 0x540028670802b 0x433486770006 0x5cc139889c802b 0x4c33481e50ec6) (w 0x5400cc0030002 0x14001400d801a 0x19c400086690cee 0x4e400c800d0282)) (q (w 0xb9c008400d801a 0x19dc00086690ce2 0x660018391002b 0x444b180070ce1) (w 0x9140ac889d0b8e 0xc9c1b081c90502 0x19dc00180190a86 0x4c33580010cd2))) (q (q (w 0x24062804c800f 0x19ba008c0010cd2 0x19c41ab80110642 0x2433686770722) (w 0x1c001800d0c6a 0x7244c1804c8023 0x4c335800904ae 0x162c000866902e6)) (q (w 0x3433580110a86 0x52a003c013000e 0x160028671028e 0x139406282c5013d) (w 0x227406e81610cde 0x1b44339866d11c6 0x14640e4824908d6 0x1431a81cb0af6)))) (q (q (q (w 0x19dc00180010cd2 0x150c00a83f10b32 0x4c335800906c2 0x36009866b050e) (w 0x34335828700fd 0x4c33480070cb2 0x5c4a640078002 0x19dc0018005001b)) (q (w 0x1c00080130cd2 0x93400780e6800b 0x3e09180030026 0x3400180090101) (w 0x19a4001800f000a 0x1c00d80010026 0x1bc0bd855e800b 0x8fc0be847b0346))) (q (q (w 0x11ac368851309b6 0x17ac1f88599034a 0x19b4009866b005e 0x117c32386730012) (w 0x1400086690006 0x2c11a806e800f 0x19ac001851309b6 0x17ac00386710ce6)) (q (w 0x1e0028013005e 0x19b423d830d0061 0x19bc33980090017 0x2c3394007800e) (w 0x437f86688017 0x1c00280030952 0x400580828003 0x2405440078012))))))) (w 0xe0018007000a 0xc009802d1299 0x50002 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h23 h31 h55 h59 h61 h79 h95 h97 h119 h125 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u87 := (R (R (R Z3963 u15 15) u23 23) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have u29 := (R (R (R Z3965 u15 15) u79 79) u93 93)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u53 := (R (R (R Z3976 u15 15) u79 79) u117 117)
  have u57 := (R (R (R Z3978 u15 15) u79 79) u121 121)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2387277 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1288,Z2252,Z3830⟩,⟨Z404,Z1500,(R (R Z2615 u55 55) u59 59),Z4044⟩,⟨(R u45 (R u29 Z637 29) 45),(R u98 Z1839 98),(R (R (R u57 Z2938 57) u59 59) u61 61),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u18 Z985 18),Z2056,Z3500,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1343,(R u45 Z2281 45),Z3875⟩,⟨Z486,(R Z1628 u31 31),Z2664,Z4135⟩,⟨Z723,(R u34 Z1917 34),Z3111,Z723⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3619,(R (R (R Z1074 u81 81) u93 93) u117 117)⟩⟩,⟨⟨(R u65 Z232 65),Z1404,Z2370,Z3914⟩,⟨Z546,(R u98 Z1739 98),(R (R (R u53 Z2721 53) u55 55) u61 61),Z546⟩,⟨Z818,Z1991,(R u126 Z3221 126),Z818⟩,⟨(R (R u87 Z1178 87) u119 119),(R u98 Z2161 98),Z3721,(R (R u87 Z1178 87) u119 119)⟩⟩,⟨⟨Z330,Z1432,Z2457,Z3952⟩,⟨Z598,Z1790,(R Z2880 u55 55),Z598⟩,⟨Z917,Z2030,Z3333,Z917⟩,⟨(R u87 Z1216 87),(R Z2220 u123 123),Z3787,(R u87 Z1216 87)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1302 18),Z2256,Z3841⟩,⟨(R u1 Z421 1),(R u29 Z1506 29),Z2630,Z4068⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),Z1852,(R (R Z2991 u50 50) u62 62),(R (R (R Z670 u79 79) u93 93) u109 109)⟩,⟨(R u82 Z1000 82),Z2060,Z3577,(R u82 Z1000 82)⟩⟩,⟨⟨Z184,(R (R Z1367 u31 31) u59 59),(R (R u45 Z2300 45) u61 61),Z3883⟩,⟨Z504,Z1643,Z2678,Z4156⟩,⟨Z790,(R u98 Z1937 98),(R (R Z3118 u123 123) u128 128),Z790⟩,⟨(R u82 Z1103 82),(R u34 Z2125 34),Z3635,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1412,(R Z2377 u109 109),Z3923⟩,⟨Z558,Z1752,Z2753,Z558⟩,⟨Z822,(R (R Z2009 u111 111) u119 119),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z822⟩,⟨Z1182,Z2174,Z3733,Z1182⟩⟩,⟨⟨(R u87 Z345 87),Z1438,Z2472,(R (R Z3964 u15 15) u79 79)⟩,⟨Z606,(R Z1796 u97 97),Z2897,Z606⟩,⟨(R (R Z940 u17 17) u23 23),Z2041,Z3341,(R (R Z940 u17 17) u23 23)⟩,⟨Z1223,Z2224,Z3801,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1322 82),Z2261,Z3854⟩,⟨(R u65 Z443 65),(R u126 Z1541 126),(R (R Z2645 u119 119) u123 123),Z4077⟩,⟨Z703,Z1882,(R (R Z3015 u114 114) u121 121),Z703⟩,⟨(R u82 Z1010 82),(R u57 (R u45 Z2070 45) 57),Z3591,(R u82 Z1010 82)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1392 u95 95) u123 123),(R u45 Z2331 45),Z3895⟩,⟨Z512,(R Z1653 u95 95),Z2682,Z512⟩,⟨Z794,(R u98 Z1944 98),(R (R Z3122 u123 123) u128 128),Z794⟩,⟨(R u82 Z1115 82),(R u98 Z2145 98),Z3644,(R u82 Z1115 82)⟩⟩,⟨⟨Z281,Z1423,(R u63 (R u45 Z2394 45) 63),Z3931⟩,⟨Z581,(R Z1768 u33 33),(R u126 Z2793 126),Z581⟩,⟨(R Z827 u79 79),Z2016,(R u63 Z3272 63),(R Z827 u79 79)⟩,⟨Z1200,(R Z2195 u59 59),Z3739,Z1200⟩⟩,⟨⟨Z388,Z1444,(R (R Z2482 u111 111) u128 128),(R (R Z3972 u15 15) u79 79)⟩,⟨Z612,(R u34 Z1802 34),(R (R Z2906 u119 119) u128 128),Z612⟩,⟨(R u87 Z960 87),Z2045,Z3437,(R u87 Z960 87)⟩,⟨Z1227,Z2232,Z3808,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1329 82),Z2267,Z3862⟩,⟨(R u65 Z450 65),Z1606,Z2653,Z4115⟩,⟨Z719,(R u34 Z1906 34),(R Z3092 u59 59),Z719⟩,⟨Z1023,Z2094,Z3614,Z1023⟩⟩,⟨⟨(R u65 Z225 65),Z1399,Z2344,Z3903⟩,⟨(R Z533 u15 15),(R (R Z1657 u95 95) u128 128),(R Z2697 u114 114),(R Z533 u15 15)⟩,⟨Z814,Z1958,(R u126 (R u125 Z3210 125) 126),Z814⟩,⟨(R u87 Z1161 87),(R u98 Z2154 98),Z3686,(R u87 Z1161 87)⟩⟩,⟨⟨(R Z295 u66 66),Z1427,Z2446,(R (R Z3940 u15 15) u79 79)⟩,⟨Z593,Z1778,(R (R Z2802 u114 114) u117 117),Z593⟩,⟨(R u82 Z906 82),Z2021,Z3318,(R u82 Z906 82)⟩,⟨(R u87 Z1212 87),Z2211,Z3763,(R u87 Z1212 87)⟩⟩,⟨⟨Z400,(R (R (R u29 Z1469 29) u31 31) u61 61),(R Z2487 u128 128),Z4035⟩,⟨Z616,(R u98 Z1828 98),(R Z2911 u128 128),Z616⟩,⟨(R u18 Z971 18),Z2052,Z3493,(R u18 Z971 18)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z2241,Z3817,(R u57 (R u29 Z1248 29) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1290 18),Z2253,Z3835⟩,⟨Z405,(R u29 Z1501 29),(R (R Z2616 u55 55) u59 59),Z4046⟩,⟨(R u45 (R u29 Z638 29) 45),(R u98 Z1840 98),Z2965,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u82 Z997 82),Z2057,Z3572,(R u82 Z997 82)⟩⟩,⟨⟨Z158,(R (R Z1363 u31 31) u59 59),(R u45 Z2283 45),Z3880⟩,⟨Z497,(R Z1629 u31 31),Z2665,Z4137⟩,⟨Z777,(R u34 Z1922 34),Z3112,Z777⟩,⟨Z1076,Z2117,Z3620,Z1076⟩⟩,⟨⟨(R u65 Z233 65),Z1406,(R u126 Z2371 126),Z3916⟩,⟨Z547,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R u53 Z2722 53) u55 55) u61 61),Z547⟩,⟨Z819,Z1997,(R u126 Z3223 126),Z819⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),(R u98 Z2163 98),Z3722,(R (R (R u87 Z1179 87) u95 95) u119 119)⟩⟩,⟨⟨(R u87 Z332 87),Z1433,Z2458,Z3955⟩,⟨Z599,Z1792,(R Z2881 u55 55),Z599⟩,⟨Z926,Z2031,Z3335,Z926⟩,⟨(R u87 Z1217 87),(R (R Z2221 u111 111) u123 123),Z3789,(R u87 Z1217 87)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1303 18),Z2257,Z3845⟩,⟨(R u65 Z434 65),Z1538,(R (R (R Z2641 u113 113) u119 119) u123 123),Z4070⟩,⟨Z690,(R u53 (R u45 Z1860 45) 53),(R u126 Z3003 126),Z690⟩,⟨(R u82 Z1007 82),Z2063,Z3578,(R u82 Z1007 82)⟩⟩,⟨⟨Z185,Z1375,(R (R u45 Z2302 45) u61 61),Z3884⟩,⟨(R Z507 u66 66),Z1644,Z2679,Z4163⟩,⟨Z791,(R u98 Z1938 98),(R (R Z3119 u123 123) u128 128),Z791⟩,⟨(R u82 Z1107 82),(R u34 Z2128 34),Z3639,(R u82 Z1107 82)⟩⟩,⟨⟨Z244,Z1413,(R u63 (R u45 Z2385 45) 63),Z3925⟩,⟨(R Z559 u79 79),Z1763,(R u53 Z2756 53),(R Z559 u79 79)⟩,⟨Z823,(R (R Z2010 u111 111) u119 119),(R u63 Z3269 63),Z823⟩,⟨Z1196,Z2185,Z3735,Z1196⟩⟩,⟨⟨(R Z348 u79 79),Z1439,Z2474,(R (R Z3966 u15 15) u79 79)⟩,⟨Z608,Z1799,Z2898,Z608⟩,⟨(R u87 Z948 87),Z2042,Z3417,(R u87 Z948 87)⟩,⟨Z1224,Z2228,Z3803,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1323 82),Z2262,Z3858⟩,⟨(R u65 Z446 65),(R u126 Z1542 126),(R (R (R Z2646 u113 113) u119 119) u123 123),Z4105⟩,⟨Z715,(R (R (R Z1903 u97 97) u109 109) u117 117),Z3071,Z715⟩,⟨(R u82 Z1011 82),(R u57 (R u45 Z2076 45) 57),Z3593,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1393 u95 95) u123 123),(R u45 Z2333 45),Z3896⟩,⟨Z522,(R (R Z1654 u95 95) u128 128),Z2690,Z522⟩,⟨Z795,(R u98 Z1948 98),(R Z3123 u128 128),Z795⟩,⟨(R u82 Z1120 82),(R u98 Z2148 98),Z3682,(R u82 Z1120 82)⟩⟩,⟨⟨Z287,Z1424,(R u63 (R u45 Z2396 45) 63),Z3934⟩,⟨Z584,(R Z1769 u33 33),(R u126 Z2794 126),Z584⟩,⟨(R Z828 u79 79),Z2018,(R u63 Z3273 63),(R Z828 u79 79)⟩,⟨Z1202,(R Z2196 u59 59),Z3756,Z1202⟩⟩,⟨⟨Z397,Z1446,(R (R Z2484 u111 111) u128 128),(R (R Z3975 u15 15) u79 79)⟩,⟨Z613,(R u34 Z1813 34),(R (R Z2907 u119 119) u128 128),Z613⟩,⟨(R u87 Z961 87),Z2046,Z3458,(R u87 Z961 87)⟩,⟨Z1228,Z2233,Z3809,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1331 82),Z2268,Z3864⟩,⟨(R u65 Z452 65),Z1617,Z2654,Z4118⟩,⟨Z720,(R u34 Z1910 34),(R Z3093 u59 59),Z720⟩,⟨(R u53 (R u29 Z1032 29) 53),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3616,(R u53 (R u29 Z1032 29) 53)⟩⟩,⟨⟨(R u65 Z226 65),Z1400,(R u126 Z2367 126),Z3907⟩,⟨(R Z534 u15 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2699 u114 114),(R Z534 u15 15)⟩,⟨Z815,(R Z1979 u55 55),(R u126 (R u125 Z3211 125) 126),Z815⟩,⟨(R u87 Z1167 87),(R u98 Z2157 98),Z3716,(R u87 Z1167 87)⟩⟩,⟨⟨(R Z296 u66 66),Z1428,Z2448,Z3944⟩,⟨Z594,Z1780,Z2859,Z594⟩,⟨(R u82 Z907 82),Z2025,Z3319,(R u82 Z907 82)⟩,⟨(R u87 Z1213 87),(R (R Z2217 u111 111) u123 123),Z3764,(R u87 Z1213 87)⟩⟩,⟨⟨Z401,(R (R (R u29 Z1470 29) u31 31) u61 61),(R u57 (R u53 Z2499 53) 57),Z4038⟩,⟨Z617,(R u98 Z1836 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z617⟩,⟨(R u18 Z972 18),Z2053,Z3495,(R u18 Z972 18)⟩,⟨(R u57 (R u29 Z1254 29) 57),Z2242,Z3823,(R u57 (R u29 Z1254 29) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1297 18),Z2254,Z3837⟩,⟨Z406,(R u29 Z1502 29),(R (R Z2619 u55 55) u59 59),Z4048⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R u98 Z1841 98),(R u57 Z2968 57),(R (R (R Z667 u79 79) u93 93) u109 109)⟩,⟨(R u82 Z998 82),Z2058,Z3574,(R u82 Z998 82)⟩⟩,⟨⟨Z172,(R (R Z1364 u31 31) u59 59),(R (R u45 Z2297 45) u61 61),Z3881⟩,⟨Z498,(R Z1630 u31 31),(R Z2671 u50 50),Z4139⟩,⟨Z788,(R u98 Z1932 98),Z3113,Z788⟩,⟨(R u18 Z1088 18),(R u34 Z2119 34),Z3632,(R u18 Z1088 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1407,(R u126 Z2374 126),Z3918⟩,⟨Z548,Z1746,(R (R (R u53 Z2724 53) u55 55) u61 61),Z548⟩,⟨Z820,(R (R Z2005 u111 111) u119 119),(R (R u126 Z3229 126) u128 128),Z820⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),Z2166,Z3724,(R (R (R u87 Z1180 87) u95 95) u119 119)⟩⟩,⟨⟨(R u87 Z336 87),Z1436,Z2459,Z3957⟩,⟨Z600,(R Z1794 u97 97),(R Z2883 u55 55),Z600⟩,⟨Z937,Z2039,Z3337,Z937⟩,⟨(R u87 Z1218 87),(R (R Z2222 u111 111) u123 123),Z3791,(R u87 Z1218 87)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1316 82),Z2258,Z3847⟩,⟨(R u65 Z437 65),(R u126 Z1539 126),(R (R (R Z2642 u113 113) u119 119) u123 123),Z4073⟩,⟨Z694,(R u53 (R u45 Z1866 45) 53),(R u126 Z3004 126),Z694⟩,⟨(R u82 Z1008 82),Z2064,Z3579,(R u82 Z1008 82)⟩⟩,⟨⟨Z187,(R (R Z1389 u95 95) u123 123),Z2329,Z3885⟩,⟨(R Z509 u66 66),Z1646,Z2680,(R Z509 u66 66)⟩,⟨Z792,(R u98 Z1942 98),(R (R Z3120 u123 123) u128 128),Z792⟩,⟨(R u82 Z1109 82),(R u34 Z2132 34),Z3641,(R u82 Z1109 82)⟩⟩,⟨⟨Z275,Z1414,(R u63 Z2388 63),Z3928⟩,⟨(R Z560 u79 79),Z1764,(R u53 Z2757 53),(R Z560 u79 79)⟩,⟨(R Z824 u79 79),Z2011,(R u63 Z3270 63),(R Z824 u79 79)⟩,⟨Z1197,(R Z2191 u59 59),Z3737,Z1197⟩⟩,⟨⟨Z353,Z1441,Z2476,(R (R Z3969 u15 15) u79 79)⟩,⟨Z610,(R u34 Z1800 34),Z2901,Z610⟩,⟨(R u87 Z950 87),Z2043,Z3422,(R u87 Z950 87)⟩,⟨Z1225,Z2229,Z3805,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1325 82),Z2265,Z3860⟩,⟨(R u65 Z447 65),(R u126 Z1545 126),Z2647,Z4108⟩,⟨Z716,(R (R (R Z1904 u97 97) u109 109) u117 117),Z3086,Z716⟩,⟨(R u82 Z1012 82),(R u57 Z2080 57),Z3596,(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1394,(R u45 Z2336 45),(R (R Z3897 u15 15) u79 79)⟩,⟨Z528,(R (R Z1655 u95 95) u128 128),Z2691,Z528⟩,⟨Z796,(R u98 Z1950 98),(R u126 (R u125 Z3208 125) 126),Z796⟩,⟨Z1126,(R u98 Z2151 98),Z3683,Z1126⟩⟩,⟨⟨Z288,Z1425,(R u63 Z2399 63),Z3936⟩,⟨Z586,(R Z1770 u33 33),Z2795,Z586⟩,⟨Z829,Z2019,(R u63 Z3274 63),Z829⟩,⟨(R u87 Z1210 87),Z2200,Z3758,(R u87 Z1210 87)⟩⟩,⟨⟨Z398,(R u29 Z1452 29),(R (R Z2485 u111 111) u128 128),(R (R Z3977 u15 15) u79 79)⟩,⟨Z614,(R u98 Z1826 98),(R (R Z2909 u119 119) u128 128),Z614⟩,⟨(R u87 Z962 87),Z2047,Z3488,(R u87 Z962 87)⟩,⟨Z1234,Z2236,Z3810,Z1234⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1337,Z2269,Z3866⟩,⟨Z459,Z1618,Z2655,Z4120⟩,⟨Z721,(R u34 Z1911 34),(R Z3094 u59 59),Z721⟩,⟨(R u53 (R u29 Z1043 29) 53),(R (R Z2112 u97 97) u109 109),Z3617,(R u53 (R u29 Z1043 29) 53)⟩⟩,⟨⟨(R u65 Z227 65),Z1401,Z2368,Z3909⟩,⟨Z541,(R u98 Z1735 98),(R u53 Z2707 53),Z541⟩,⟨Z816,(R Z1982 u55 55),(R u126 (R u125 Z3212 125) 126),Z816⟩,⟨(R (R u87 Z1176 87) u95 95),(R u98 Z2158 98),Z3718,(R (R u87 Z1176 87) u95 95)⟩⟩,⟨⟨Z300,Z1429,Z2449,Z3946⟩,⟨Z595,Z1781,Z2871,Z595⟩,⟨(R u82 Z910 82),Z2027,Z3327,(R u82 Z910 82)⟩,⟨(R u87 Z1214 87),(R Z2218 u111 111),Z3784,(R u87 Z1214 87)⟩⟩,⟨⟨Z402,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2594,Z4039⟩,⟨Z618,(R u98 Z1837 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z618⟩,⟨(R u18 Z981 18),Z2054,Z3496,(R u18 Z981 18)⟩,⟨Z1264,Z2247,Z3826,Z1264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1299 18),Z2255,Z3840⟩,⟨(R u1 Z415 1),(R u29 Z1503 29),(R (R Z2620 u55 55) u59 59),Z4067⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),Z1850,(R u57 Z2969 57),(R (R (R Z668 u79 79) u93 93) u109 109)⟩,⟨(R u82 Z999 82),Z2059,Z3575,(R u82 Z999 82)⟩⟩,⟨⟨Z176,(R (R Z1366 u31 31) u59 59),(R (R u45 Z2299 45) u61 61),Z3882⟩,⟨Z501,(R Z1631 u31 31),(R Z2673 u50 50),Z4154⟩,⟨Z789,(R u98 Z1936 98),Z3117,Z789⟩,⟨(R u18 Z1094 18),(R u34 Z2122 34),Z3633,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1410,(R u126 Z2375 126),(R (R Z3919 u15 15) u79 79)⟩,⟨Z554,Z1751,(R (R (R u53 Z2726 53) u55 55) u61 61),Z554⟩,⟨Z821,(R (R Z2008 u111 111) u119 119),(R u63 Z3235 63),Z821⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z2170,Z3726,(R (R (R u87 Z1181 87) u95 95) u119 119)⟩⟩,⟨⟨(R u87 Z342 87),Z1437,Z2460,Z3959⟩,⟨Z601,(R Z1795 u97 97),(R Z2884 u55 55),Z601⟩,⟨(R (R Z938 u17 17) u23 23),Z2040,Z3339,(R (R Z938 u17 17) u23 23)⟩,⟨Z1222,Z2223,Z3800,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1319 82),Z2259,Z3849⟩,⟨(R u65 Z440 65),Z1540,(R (R Z2643 u113 113) u119 119),Z4075⟩,⟨Z695,(R u53 Z1868 53),(R u126 Z3010 126),Z695⟩,⟨(R u82 Z1009 82),(R u57 Z2067 57),Z3589,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z188 u66 66),(R (R Z1390 u95 95) u123 123),(R u45 Z2330 45),Z3886⟩,⟨(R Z510 u66 66),Z1649,Z2681,(R Z510 u66 66)⟩,⟨Z793,(R u98 Z1943 98),(R Z3121 u123 123),Z793⟩,⟨(R u82 Z1113 82),(R u34 Z2134 34),Z3642,(R u82 Z1113 82)⟩⟩,⟨⟨Z277,Z1421,(R u63 Z2390 63),Z3929⟩,⟨(R Z564 u79 79),Z1765,(R (R Z2779 u50 50) u62 62),(R Z564 u79 79)⟩,⟨(R Z825 u79 79),Z2013,(R u63 Z3271 63),(R Z825 u79 79)⟩,⟨Z1199,(R Z2193 u59 59),Z3738,Z1199⟩⟩,⟨⟨Z384,Z1442,Z2479,(R (R Z3970 u15 15) u79 79)⟩,⟨Z611,(R u34 Z1801 34),Z2904,Z611⟩,⟨Z952,Z2044,Z3432,Z952⟩,⟨Z1226,Z2230,Z3806,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1328 82),Z2266,Z3861⟩,⟨(R u65 Z449 65),(R u126 Z1546 126),Z2652,Z4112⟩,⟨Z718,Z1905,Z3091,Z718⟩,⟨Z1021,(R u57 (R u45 Z2083 45) 57),Z3613,Z1021⟩⟩,⟨⟨(R u65 Z221 65),Z1395,(R u45 Z2338 45),Z3901⟩,⟨Z532,(R (R Z1656 u95 95) u128 128),(R Z2696 u114 114),Z532⟩,⟨Z797,Z1955,(R u126 (R u125 Z3209 125) 126),Z797⟩,⟨(R u87 Z1158 87),(R u98 Z2152 98),Z3684,(R u87 Z1158 87)⟩⟩,⟨⟨Z293,Z1426,Z2435,Z3938⟩,⟨Z588,Z1777,(R u126 Z2799 126),Z588⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2020,Z3317,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u87 Z1211 87),Z2205,Z3762,(R u87 Z1211 87)⟩⟩,⟨⟨Z399,(R u29 Z1464 29),(R (R Z2486 u111 111) u128 128),(R (R Z3979 u15 15) u79 79)⟩,⟨Z615,(R u98 Z1827 98),(R (R Z2910 u119 119) u128 128),Z615⟩,⟨(R Z967 u81 81),Z2051,Z3489,(R Z967 u81 81)⟩,⟨Z1235,Z2240,Z3813,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1341,Z2270,Z3868⟩,⟨(R Z483 u2 2),Z1623,Z2656,Z4122⟩,⟨Z722,(R u34 Z1916 34),(R Z3096 u59 59),Z722⟩,⟨(R u87 Z1052 87),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3618,(R u87 Z1052 87)⟩⟩,⟨⟨(R u65 Z231 65),Z1402,(R u126 Z2369 126),Z3912⟩,⟨Z542,(R u98 Z1736 98),(R u53 Z2719 53),Z542⟩,⟨Z817,(R Z1983 u55 55),(R u126 Z3220 126),Z817⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R u98 Z2160 98),Z3719,(R (R (R u87 Z1177 87) u95 95) u119 119)⟩⟩,⟨⟨(R u87 Z329 87),Z1430,Z2453,Z3949⟩,⟨Z597,Z1789,Z2878,Z597⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2028,Z3328,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u87 Z1215 87),(R (R Z2219 u111 111) u123 123),Z3786,(R u87 Z1215 87)⟩⟩,⟨⟨Z403,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2604,Z4041⟩,⟨(R u45 (R u29 Z628 29) 45),(R u98 Z1838 98),(R (R (R u57 Z2935 57) u59 59) u61 61),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u18 Z983 18),Z2055,Z3498,(R u18 Z983 18)⟩,⟨(R (R (R Z1286 u81 81) u93 93) u121 121),Z2250,Z3829,(R (R (R Z1286 u81 81) u93 93) u121 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
