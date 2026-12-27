import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2568399 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3211609) (lf 141838208024582) (lf 141838208024582)) (lf 86441664369572064459407374) (lf 35738221912093) (lf 6376054815)) (node (node (lf 1171471) (lf 3473791) (lf 1171471) (lf 1171471)) (lf 7046832169) (lf 13490512009) (lf 1941613)) (node (node (lf 3422740499) (lf 136351925076026) (lf 3422740499) (lf 3422740499)) (lf 96768768688294) (lf 114363102445710) (lf 1990871)) (node (lf 7969822190145161576584) (lf 7852204085) (lf 52232775720983) (lf 3260709))) (node (node (node (lf 10134610055) (lf 3424615) (lf 10134610055) (lf 10134610055)) (lf 35736342749209) (lf 96718788228421268288241696) (lf 1612345848116297766)) (node (node (lf 43433863667727) (lf 85772107743256) (lf 43433863667727) (lf 43433863667727)) (lf 58827026571307) (lf 12175256455500821782538) (lf 13577380161132188991568)) (node (node (lf 1220629) (lf 133054732320846) (lf 1220629) (lf 1220629)) (lf 35737416572945) (lf 1080978823360118984) (lf 1121530463204868280)) (node (lf 50031738707979) (lf 1396149972701069334) (lf 14430134423) (lf 3211569))) (node (node (node (lf 900812294115631238) (lf 3244397) (lf 900812294115631238) (lf 900812294115631238)) (lf 725166411895472272) (lf 47834058006599) (lf 66527500755017)) (node (node (lf 113810124955783) (lf 119857237147676) (lf 113810124955783) (lf 113810124955783)) (lf 129205167022219) (lf 5436448843) (lf 64329148555315)) (node (node (lf 5838675991) (lf 1966192) (lf 5838675991) (lf 5838675991)) (lf 132503030833297) (lf 133605361361107) (lf 3187075)) (node (lf 120409073868939) (lf 136901614280857) (lf 1117012018962530504) (lf 3350935))) (node (node (node (lf 11476885643) (lf 3195253) (lf 11476885643) (lf 11476885643)) (lf 56628003266567) (lf 127007486173319) (lf 1925227)) (node (node (lf 97317584773263) (lf 131951999451166) (lf 97317584773263) (lf 97317584773263)) (lf 15906218125) (lf 1695823) (lf 2007157)) (node (lf 963853893275631750) (lf 7717937171) (lf 7852499029) (lf 3211535)) (node (lf 720662262378037388) (lf 11584834534455804051482) (lf 120410617757850) (lf 3359055)))) (node (node (node (node (lf 9799024774) (lf 3490139) (lf 9799024774) (lf 9799024774)) (lf 87421577519247) (lf 4362592287) (lf 194620672491619)) (node (node (lf 17043571204103) (lf 85771570872336) (lf 17043571204103) (lf 17043571204103)) (lf 12416524455) (lf 15638143177) (lf 1639371844329504812)) (node (node (lf 5570453523) (lf 1572928) (lf 5570453523) (lf 5570453523)) (lf 1450033) (lf 62127843434569) (lf 66528305946681)) (node (lf 17044376608779) (lf 16443154611) (lf 47834326425623) (lf 3211559))) (node (node (node (lf 13355901063) (lf 3178857) (lf 13355901063) (lf 13355901063)) (lf 35736342732817) (lf 106115221553312) (lf 15638257863)) (node (node (lf 96216999387275) (lf 113259898847256) (lf 96216999387275) (lf 96216999387275)) (lf 58827026554891) (lf 113813212455051) (lf 13577380161131920359472)) (node (node (lf 117108257235091) (lf 126458199326806) (lf 117108257235091) (lf 117108257235091)) (lf 91882494649641645356941328) (lf 1728595) (lf 1999068)) (node (lf 120407194837147) (lf 8120639541) (lf 66526426882133) (lf 3359031))) (node (node (node (lf 1812062219) (lf 3441009) (lf 1812062219) (lf 1812062219)) (lf 368681) (lf 47834057990151) (lf 13282196222757367775272)) (node (node (lf 7600842263877932630150) (lf 131951865233436) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1053944578930204810) (lf 7315628109) (lf 1666395641519816754)) (node (node (lf 2080563207) (lf 131956831289446) (lf 2080563207) (lf 2080563207)) (lf 132504104607889) (lf 133605092909203) (lf 3260675)) (node (lf 8043618171440365453450) (lf 136901614182553) (lf 12765570287955625001034) (lf 3547567))) (node (node (node (lf 15944059559947) (lf 3342709) (lf 15944059559947) (lf 15944059559947)) (lf 127005338443943) (lf 1035945575462789254) (lf 1630362445917470762)) (node (node (lf 97317584773257) (lf 105564793733166) (lf 97317584773257) (lf 97317584773257)) (lf 26941189349391) (lf 12322848423588720623686) (lf 1675405039931916340)) (node (lf 48929945346057) (lf 133603213615283) (lf 16443416787) (lf 3277077)) (node (lf 990878240020267148) (lf 102816283967642) (lf 1567303803253391388) (lf 3490127)))) (node (node (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (lf 87971601793166) (lf 516127) (lf 15705358563)) (node (node (lf 43432789811215) (lf 105562780467216) (lf 43432789811215) (lf 43432789811215)) (lf 11879653513) (lf 1663051) (lf 15906726093)) (node (node (lf 14161191059) (lf 133053792796736) (lf 14161191059) (lf 14161191059)) (lf 35737416622121) (lf 62127843385361) (lf 13872528070710125068344)) (node (lf 32437539397643) (lf 1098979476296319124) (lf 12617969311018801217558) (lf 3244331))) (node (node (node (lf 22541666230281) (lf 3342697) (lf 22541666230281) (lf 22541666230281)) (lf 106113677910173) (lf 106115221553312) (lf 15504007335)) (node (node (lf 113809185431687) (lf 126454038577176) (lf 113809185431687) (lf 113809185431687)) (lf 10994736881380184383498) (lf 129207314800843) (lf 132506789224625)) (node (node (lf 954862087250813074) (lf 136353804124246) (lf 954862087250813074) (lf 954862087250813074)) (lf 106114751783081) (lf 63227623530515) (lf 1056863)) (node (lf 120407060603019) (lf 3825541145) (lf 12691900403601361141784) (lf 3506487))) (node (node (node (lf 5033385995) (lf 3539313) (lf 5033385995) (lf 5033385995)) (lf 1482925) (lf 12027736546106405347334) (lf 132506789404841)) (node (node (lf 44533509398543) (lf 102265185058846) (lf 44533509398543) (lf 44533509398543)) (lf 4094009387) (lf 15906480331) (lf 16443662547)) (node (node (lf 87421443301523) (lf 136355548954736) (lf 87421443301523) (lf 87421443301523)) (lf 8855301943827363070096) (lf 1089990970819895442) (lf 3350935)) (node (lf 51131384602653) (lf 1116994424494424216) (lf 121510733439179) (lf 3260741))) (node (node (node (lf 95117487743115) (lf 3449251) (lf 95117487743115) (lf 95117487743115)) (lf 126455515512999) (lf 7047028807) (lf 130307900334283)) (node (node (lf 7674638247921714299016) (lf 113262180548666) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11142112670088899674126) (lf 12322848423038629232654) (lf 16712114389)) (node (lf 84628054252200188107210760) (lf 133053390684339) (lf 14564368533) (lf 3408159)) (node (lf 18144022454287) (lf 102816283967642) (lf 14832853149) (lf 3342675)))) (node (node (node (node (lf 4765048839) (lf 3309923) (lf 4765048839) (lf 4765048839)) (lf 18144022470681) (lf 35738222010401) (lf 57731273482279)) (node (node (lf 43433863536651) (lf 126453501706256) (lf 43433863536651) (lf 43433863536651)) (lf 15637749897) (lf 58829979639883) (lf 132507057627309)) (node (node (lf 12013756563) (lf 1687630) (lf 12013756563) (lf 12013756563)) (lf 62126769446959) (lf 114912858284177) (lf 16712114361)) (node (lf 32437673615371) (lf 3422871575) (lf 14564384967) (lf 3440943))) (node (node (node (lf 110511187370119) (lf 3457387) (lf 110511187370119) (lf 110511187370119)) (lf 88521223381137) (lf 1745097) (lf 1908841)) (node (node (lf 96217938911371) (lf 86871887822876) (lf 96217938911371) (lf 96217938911371)) (lf 129205167038635) (lf 981897982156300426) (lf 132506722107568)) (node (node (lf 47830433718291) (lf 131956025983066) (lf 47830433718291) (lf 47830433718291)) (lf 132504104607919) (lf 63228026183699) (lf 8658034801)) (node (lf 102815008776331) (lf 66524816023577) (lf 119311441666201) (lf 3473723))) (node (node (node (lf 13624254603) (lf 3473779) (lf 13624254603) (lf 13624254603)) (lf 56628003282983) (lf 118210990497927) (lf 1117024664621465768)) (node (node (lf 82209907429036952849072136) (lf 119857371365406) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7315365933) (lf 14027432077) (lf 16309313747)) (node (lf 118207768879239) (lf 63225878454323) (lf 6241820755) (lf 3514795)) (node (lf 121506572230805) (lf 33539064487963) (lf 120960977617098) (lf 3293511))) (node (node (node (lf 918820095555379338) (lf 3359103) (lf 918820095555379338) (lf 918820095555379338)) (lf 3825541159) (lf 7047028745) (lf 129758144512202)) (node (node (lf 1204243) (lf 126456320278586) (lf 1204243) (lf 1204243)) (lf 97318524510351) (lf 113813078204559) (lf 2040051)) (node (lf 6789122479188201341064) (lf 3825639475) (lf 1761367) (lf 3522847)) (node (lf 86440483642843358226989070) (lf 35738222026781) (lf 6376087639) (lf 3473751))))) (node (node (node (node (node (lf 1138823) (lf 3391835) (lf 1138823) (lf 1138823)) (lf 88521357615255) (lf 11658617006051033448476) (lf 6375989279)) (node (node (lf 17043571204107) (lf 3506559) (lf 17043571204107) (lf 17043571204107)) (lf 7046897705) (lf 14564335817) (lf 62129722712141)) (node (node (lf 5570224147) (lf 113262583201856) (lf 5570224147) (lf 5570224147)) (lf 96768768688270) (lf 113813011087502) (lf 1892567)) (node (lf 7969822190145161560200) (lf 7852236853) (lf 48934106488855) (lf 3309861))) (node (node (node (lf 11208351879) (lf 3457383) (lf 11208351879) (lf 11208351879)) (lf 35736342749201) (lf 96718788228421268288176160) (lf 1612345848116068390)) (node (node (lf 81605370651179753903570950) (lf 86871619387416) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 58827831877675) (lf 12175328519691929477130) (lf 13577380161132188991536)) (node (node (lf 29139004497941) (lf 136353267253326) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446953) (lf 941365585509941392) (lf 16443613405)) (node (lf 87421711769747) (lf 1515577) (lf 14430036119) (lf 3244337))) (node (node (node (lf 900812294652502150) (lf 3342701) (lf 900812294652502150) (lf 900812294652502150)) (lf 864779649745649808) (lf 56630151028807) (lf 66527500754985)) (node (node (lf 113811198697607) (lf 1277980) (lf 113811198697607) (lf 113811198697607)) (lf 837765199746654346) (lf 6241755211) (lf 64329148424243)) (node (node (lf 2080563219) (lf 1982578) (lf 2080563219) (lf 2080563219)) (lf 106114751733905) (lf 120410819158163) (lf 3195139)) (node (lf 8043492070650799079562) (lf 106115288604825) (lf 1794139) (lf 3375425))) (node (node (node (lf 13624369291) (lf 3228021) (lf 13624369291) (lf 13624369291)) (lf 6912532487) (lf 1035945575865450695) (lf 59930565173323)) (node (node (lf 114909770817679) (lf 133051511095326) (lf 114909770817679) (lf 114909770817679)) (lf 1062946280693907596) (lf 44535523106831) (lf 66528306159701)) (node (lf 963857191877664902) (lf 63225878437907) (lf 7852433429) (lf 3244303)) (node (lf 8117288054694580748428) (lf 11584834534455803985946) (lf 1810525) (lf 3408207)))) (node (node (node (node (lf 1105927) (lf 3539291) (lf 1105927) (lf 1105927)) (lf 720663361889681550) (lf 516155) (lf 194621209362531)) (node (node (lf 25839664226311) (lf 86871082516496) (lf 25839664226311) (lf 25839664226311)) (lf 11342766217) (lf 14564270217) (lf 16175177963)) (node (node (lf 10134659219) (lf 126456722931776) (lf 10134659219) (lf 10134659219)) (lf 35737416622125) (lf 44535523123217) (lf 66527500640313)) (node (lf 32437673631771) (lf 12416622741) (lf 52232641372183) (lf 3309863))) (node (node (node (lf 13356032135) (lf 3211625) (lf 13356032135) (lf 13356032135)) (lf 35736342700049) (lf 12953518256) (lf 15638257831)) (node (node (lf 113809185431691) (lf 117657945423896) (lf 113809185431691) (lf 113809185431691)) (lf 58827831861259) (lf 129207314784459) (lf 132507057856721)) (node (node (lf 99516339658901) (lf 128657222615126) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783085) (lf 50033618231379) (lf 1933532)) (node (lf 102814874558611) (lf 4362543145) (lf 66526426882121) (lf 3408183))) (node (node (node (lf 2885804043) (lf 3457393) (lf 2885804043) (lf 2885804043)) (lf 160532187676712) (lf 56630151012359) (lf 13282196226605859799080)) (node (node (lf 1187857) (lf 133051376877596) (lf 1187857) (lf 1187857)) (lf 1053944579064422538) (lf 100344827939109294114947084) (lf 1666395641519685682)) (node (node (lf 47830836371463) (lf 136354877866086) (lf 47830836371463) (lf 47830836371463)) (lf 7084346957107568115856) (lf 133605361344659) (lf 3285391)) (node (lf 8043618172539877081226) (lf 864792845361676440) (lf 12765570287955625000986) (lf 3178821))) (node (node (node (lf 24740957921293) (lf 3252619) (lf 24740957921293) (lf 24740957921293)) (lf 127004935774343) (lf 1035945575865442438) (lf 13355929156955920744490)) (node (node (lf 114910844690577) (lf 1425454) (lf 114910844690577) (lf 114910844690577)) (lf 26941189316623) (lf 12322785372643846045710) (lf 16712114419)) (node (lf 48932092911641) (lf 133602810945683) (lf 14295916693) (lf 3490073)) (node (lf 990879889489035404) (lf 12550815914) (lf 14832853205) (lf 3539279)))) (node (node (node (node (lf 4764852231) (lf 3514795) (lf 4764852231) (lf 4764852231)) (lf 87971601760398) (lf 4228243487) (lf 16242229475)) (node (node (lf 43433863553039) (lf 113259361976336) (lf 43433863553039) (lf 43433863553039)) (lf 15637815465) (lf 50033081294923) (lf 15906726061)) (node (node (lf 10403111059) (lf 136352327729216) (lf 10403111059) (lf 10403111059)) (lf 26941189333009) (lf 132505178595533) (lf 13872528070709319761976)) (node (lf 50031738724379) (lf 3825623079) (lf 12617996333166656798742) (lf 3309867))) (node (node (node (lf 9740205152083120300038) (lf 3359083) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 88521357598865) (lf 630857) (lf 127008828350631)) (node (node (lf 96217938927759) (lf 128653061865496) (lf 96217938927759) (lf 96217938927759)) (lf 102816082665643) (lf 120410416439435) (lf 132506990739664)) (node (node (lf 954862087519248530) (lf 1785946) (lf 954862087519248530) (lf 954862087519248530)) (lf 97318524493969) (lf 63228026216531) (lf 1056831)) (node (lf 120409073885339) (lf 8120639529) (lf 136903762043093) (lf 3522871))) (node (node (node (lf 9597722763) (lf 3359091) (lf 9597722763) (lf 9597722763)) (lf 12081004712) (lf 118211393167559) (lf 136905372803273)) (node (node (lf 44533509398537) (lf 105563719991326) (lf 44533509398537) (lf 44533509398537)) (lf 7315234859) (lf 13758980237) (lf 16443662515)) (node (node (lf 118207768879251) (lf 136355683172466) (lf 118207768879251) (lf 118207768879251)) (lf 1466419) (lf 1089990970954113170) (lf 3416479)) (node (lf 51131384569877) (lf 1116998273120665752) (lf 121510733439131) (lf 3293509))) (node (node (node (lf 112709673787531) (lf 3187075) (lf 112709673787531) (lf 112709673787531)) (lf 126455112851590) (lf 4899528713) (lf 130307900334251)) (node (node (lf 7674638256168252850316) (lf 117660227125306) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11142112670088899641358) (lf 114912858300615) (lf 16712114357)) (node (lf 101715094462613) (lf 133052988022930) (lf 16443482325) (lf 3440927)) (node (lf 18144022421519) (lf 102816283967642) (lf 14832803997) (lf 3359063)))) (node (node (node (node (lf 9597689991) (lf 3342691) (lf 9597689991) (lf 9597689991)) (lf 18144022470673) (lf 35738221944865) (lf 57731273252903)) (node (node (lf 25840603750407) (lf 128652524994576) (lf 25840603750407) (lf 25840603750407)) (lf 8560118009301034123400) (lf 50033081278475) (lf 1080994218401956012)) (node (node (lf 14161240211) (lf 126457662455886) (lf 14161240211) (lf 14161240211)) (lf 62125695688721) (lf 132505178595473) (lf 16712016089)) (node (lf 50029859659787) (lf 1396149973103820838) (lf 14564384919) (lf 3457327))) (node (node (node (lf 92919001391241) (lf 3506539) (lf 92919001391241) (lf 92919001391241)) (lf 106113677893785) (lf 1745101) (lf 66528037642343)) (node (node (lf 113810124955787) (lf 105563585773596) (lf 113810124955787) (lf 113810124955787)) (lf 102816082649227) (lf 1053955576194228362) (lf 1085497268139327664)) (node (node (lf 2080579607) (lf 136354072559706) (lf 2080579607) (lf 2080579607)) (lf 132503030849681) (lf 12470512453668838203410) (lf 8658034753)) (node (lf 120407194820747) (lf 66524279021593) (lf 136903762043033) (lf 3506491))) (node (node (node (lf 10403045515) (lf 3506547) (lf 10403045515) (lf 10403045515)) (lf 6912548903) (lf 127007083520135) (lf 1080992019110232232)) (node (node (lf 82209907429036952849055752) (lf 1294366) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879686315) (lf 15906611405) (lf 16309313715)) (node (lf 118208171532435) (lf 63225475784723) (lf 7852433491) (lf 3547567)) (node (lf 121506572230797) (lf 33539064422427) (lf 120960977617050) (lf 3342663))) (node (node (node (lf 918828891648401546) (lf 3383707) (lf 918828891648401546) (lf 918828891648401546)) (lf 7046766631) (lf 14027399367) (lf 129758144512170)) (node (node (lf 3422724115) (lf 128655343566906) (lf 3422724115) (lf 3422724115)) (lf 97318524477583) (lf 114363102478534) (lf 2040039)) (node (lf 7969714099905612644488) (lf 4094074931) (lf 52232775721043) (lf 3178789)) (node (lf 86441664369572614550798358) (lf 33539064504349) (lf 6376087631) (lf 3490135))))) (node (node (node (node (node (lf 1204359) (lf 3440987) (lf 1204359) (lf 1204359)) (lf 88521357615247) (lf 532543) (lf 1859683)) (node (node (lf 25839664226315) (lf 3539327) (lf 25839664226315) (lf 25839664226315)) (lf 89464347826477860678582280) (lf 15638077641) (lf 62129722712109)) (node (node (lf 3422773267) (lf 117660629778496) (lf 3422773267) (lf 3422773267)) (lf 96768768655502) (lf 1712209) (lf 136355684073686)) (node (lf 1269787) (lf 12416622771) (lf 52232641470535) (lf 3326245))) (node (node (node (lf 13355835527) (lf 3506535) (lf 13355835527) (lf 13355835527)) (lf 18143888220177) (lf 96718788228421268019740704) (lf 1612345298024710182)) (node (node (lf 81605370723237347941498886) (lf 102264782405656) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 32438747488267) (lf 120410416455883) (lf 13577312604388730732592)) (node (node (lf 10182981059645553156114) (lf 119861129461846) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 62126769446929) (lf 1080978823360118928) (lf 16376496348)) (node (lf 87421711769739) (lf 4362543157) (lf 972895731106496662) (lf 3277107))) (node (node (node (lf 900812294652559497) (lf 3285391) (lf 900812294652559497) (lf 900812294652559497)) (lf 864779649745617040) (lf 56630687899719) (lf 66528037642313)) (node (node (lf 113811198828687) (lf 126454307012636) (lf 113811198828687) (lf 113811198828687)) (lf 1053944579064430763) (lf 7315497035) (lf 63228563054643)) (node (node (lf 47830836371475) (lf 2031736) (lf 47830836371475) (lf 47830836371475)) (lf 132504104607913) (lf 133605361377491) (lf 3219847)) (node (lf 8043618172539944263826) (lf 136902151184553) (lf 51133398278219) (lf 3473729))) (node (node (node (lf 13624500363) (lf 3277173) (lf 13624500363) (lf 13624500363)) (lf 10847144907794660253702) (lf 963883583378350214) (lf 59930565173291)) (node (node (lf 97316510998665) (lf 136350046027806) (lf 97316510998665) (lf 97316510998665)) (lf 1433647) (lf 52232104534087) (lf 66528306159669)) (node (lf 963857191810515078) (lf 11289920815357093109778) (lf 14564368595) (lf 3490065)) (node (lf 990879889489084564) (lf 11584834533905444192282) (lf 51133398294557) (lf 3440975)))) (node (node (node (node (lf 4764803079) (lf 3244381) (lf 4764803079) (lf 4764803079)) (lf 720663361889681550) (lf 4228341791) (lf 194621209395299)) (node (node (lf 43431850270727) (lf 95667175669776) (lf 43431850270727) (lf 43431850270727)) (lf 15637749927) (lf 15638012041) (lf 132507057873101)) (node (node (lf 10403094675) (lf 128655746220096) (lf 10403094675) (lf 10403094675)) (lf 26941189365777) (lf 62127843434513) (lf 13872528070710125199448)) (node (lf 50029859676187) (lf 16443187381) (lf 12617996333166656897094) (lf 3375401))) (node (node (node (lf 7305658333200028598407) (lf 3260777) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 88521357631641) (lf 12953518240) (lf 128108608413863)) (node (node (lf 87420906365063) (lf 119856968712216) (lf 87420906365063) (lf 87420906365063)) (lf 10994520702001000833034) (lf 120410282221707) (lf 132507057856689)) (node (node (lf 117108525703317) (lf 131955757547606) (lf 117108525703317) (lf 117108525703317)) (lf 97318524526737) (lf 63227757764691) (lf 16376496348)) (node (lf 120407060603027) (lf 4362543129) (lf 66526426882073) (lf 3424567))) (node (node (node (lf 5033287691) (lf 3482023) (lf 5033287691) (lf 5033287691)) (lf 1417385) (lf 56630687883271) (lf 136905372803303)) (node (node (lf 26939175854089) (lf 136349911810076) (lf 26939175854089) (lf 26939175854089)) (lf 1417261) (lf 14027432139) (lf 1666395090623021106)) (node (node (lf 5838725143) (lf 131957099724906) (lf 5838725143) (lf 5838725143)) (lf 8855301943827497320616) (lf 981902380739747986) (lf 3293443)) (node (lf 1286173) (lf 1116998273120764072) (lf 12765570287955624935450) (lf 3195205))) (node (node (node (lf 42333143965709) (lf 3375481) (lf 42333143965709) (lf 42333143965709)) (lf 127005338427527) (lf 1646665) (lf 1630362445917274154)) (node (node (lf 6493974569610265067656) (lf 131953073193006) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 25841409253391) (lf 12322848423588720623630) (lf 16443662549)) (node (lf 48932092846089) (lf 133603213598867) (lf 14832836821) (lf 3522841)) (node (lf 1302559) (lf 12550815898) (lf 121510733455517) (lf 3162451)))) (node (node (node (node (lf 2617434119) (lf 3162467) (lf 2617434119) (lf 2617434119)) (lf 87421510402190) (lf 1581121) (lf 16242262243)) (node (node (lf 25840603750411) (lf 119856431841296) (lf 25840603750411) (lf 25840603750411)) (lf 12416524425) (lf 58829174317131) (lf 16175177933)) (node (node (lf 12013723795) (lf 117661569302606) (lf 12013723795) (lf 12013723795)) (lf 62125695688745) (lf 114912858316945) (lf 16712114409)) (node (lf 32437673615379) (lf 3825623063) (lf 12617996332616565440534) (lf 3359023))) (node (node (node (lf 84122371432583) (lf 3391851) (lf 84122371432583) (lf 84122371432583)) (lf 106113677910169) (lf 178126521466952) (lf 15503777959)) (node (node (lf 113810124972175) (lf 131951596797976) (lf 113810124972175) (lf 113810124972175)) (lf 129204361732267) (lf 129206509461643) (lf 132506990739632)) (node (node (lf 1237015) (lf 126458467762266) (lf 1237015) (lf 1237015)) (lf 132503030849705) (lf 50033618214931) (lf 778303)) (node (lf 102815008776339) (lf 8120639513) (lf 119311441764505) (lf 3359035))) (node (node (node (lf 10403029131) (lf 3391859) (lf 10403029131) (lf 10403029131)) (lf 1368103) (lf 127007486189767) (lf 136905372803241)) (node (node (lf 82209907356971112272592904) (lf 113260301500446) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 4094042157) (lf 14832771277) (lf 134706483716275)) (node (lf 87421443301511) (lf 3959857203) (lf 1744981) (lf 3449251)) (node (lf 88521223397517) (lf 1531963) (lf 121510733373595) (lf 3342661))) (node (node (node (lf 95118293082253) (lf 3219847) (lf 95118293082253) (lf 95118293082253)) (lf 1384489) (lf 5973352521) (lf 130307900137643)) (node (node (lf 7674638256168252850312) (lf 119859250413626) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11142112669538808283150) (lf 114912858300559) (lf 16443416757)) (node (lf 101715631349911) (lf 133053390676114) (lf 14832803989) (lf 3473695)) (node (lf 17044242358287) (lf 35738222026805) (lf 14832738461) (lf 3408215)))) (node (node (node (node (lf 11208302727) (lf 3359079) (lf 11208302727) (lf 11208302727)) (lf 35736342749213) (lf 35737953509409) (lf 56631493189671)) (node (node (lf 43432789794823) (lf 131951059927056) (lf 43432789794823) (lf 43432789794823)) (lf 1400875) (lf 58829174300683) (lf 1974385)) (node (node (lf 14161436819) (lf 128656685744206) (lf 14161436819) (lf 14161436819)) (lf 35737416605713) (lf 132505178579089) (lf 136905641238745)) (node (lf 50031738740763) (lf 1396149973103820822) (lf 14430134471) (lf 3506479))) (node (node (node (lf 110511187435657) (lf 3539307) (lf 110511187435657) (lf 110511187435657)) (lf 106113677893777) (lf 14228750536) (lf 62129454243913)) (node (node (lf 113811198697611) (lf 113260167282716) (lf 113811198697611) (lf 113811198697611)) (lf 129205167055019) (lf 1053962173263995018) (lf 1990771)) (node (node (lf 47830836387863) (lf 1884262) (lf 47830836387863) (lf 47830836387863)) (lf 106114751766673) (lf 120410953392339) (lf 8657969217)) (node (lf 120409073901723) (lf 106115288703129) (lf 136903762026649) (lf 3522875))) (node (node (node (lf 11476787339) (lf 3539315) (lf 11476787339) (lf 11476787339)) (lf 3154436103) (lf 127008023109831) (lf 1117020816129196200)) (node (node (lf 88520417992845) (lf 126454441230366) (lf 88520417992845) (lf 88520417992845)) (lf 15906218155) (lf 15906480269) (lf 16309182643)) (node (lf 118208171532423) (lf 3959840787) (lf 6241853525) (lf 3383707)) (node (lf 121506840682637) (lf 32439015923739) (lf 120960977551514) (lf 3244363))) (node (node (node (lf 918828892453707914) (lf 3408255) (lf 918828892453707914) (lf 918828892453707914)) (lf 3825606697) (lf 14564270279) (lf 129758144315562)) (node (node (lf 5570207763) (lf 131953878499386) (lf 5570207763) (lf 5570207763)) (lf 96218744414351) (lf 936862535504150670) (lf 2040023)) (node (lf 7969822190145161576596) (lf 7852171315) (lf 48934106587207) (lf 3195173)) (node (lf 86441664369572614550798350) (lf 33539064438813) (lf 6376087583) (lf 3539287))))) (node (node (node (node (node (lf 1204363) (lf 3473755) (lf 1204363) (lf 1204363)) (lf 88521357582479) (lf 4362592303) (lf 63229100089443)) (node (node (lf 43431850270731) (lf 83572547584016) (lf 43431850270731) (lf 43431850270731)) (lf 11879653543) (lf 14027399305) (lf 1639370194860736556)) (node (node (lf 5570256915) (lf 119859653066816) (lf 5570256915) (lf 5570256915)) (lf 96218677297294) (lf 62127843434573) (lf 2039929)) (node (lf 17044376608787) (lf 12148170901) (lf 52232641470487) (lf 3162407))) (node (node (node (lf 11208417415) (lf 3539303) (lf 11208417415) (lf 11208417415)) (lf 35736342732825) (lf 106115288670369) (lf 15638257891)) (node (node (lf 87420906365067) (lf 105563317338136) (lf 87420906365067) (lf 87420906365067)) (lf 58827831894059) (lf 129206509478091) (lf 13577380161132188794928)) (node (node (lf 86321931657363) (lf 1753174) (lf 86321931657363) (lf 86321931657363)) (lf 91882494582086001678942224) (lf 1080978823225868432) (lf 1999084)) (node (lf 102815008792731) (lf 3825639449) (lf 1777753) (lf 3309875))) (node (node (node (lf 1138699) (lf 3375473) (lf 1138699) (lf 1138699)) (lf 864779649611399312) (lf 56630687948871) (lf 13282160193960348811304)) (node (node (lf 6420178585566483398790) (lf 128653330300956) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1053937981860438154) (lf 6241787981) (lf 1666395641519816786)) (node (node (lf 5838659603) (lf 128658296356966) (lf 5838659603) (lf 5838659603)) (lf 132503030800529) (lf 120410953375891) (lf 3227907)) (node (lf 8043618172539944263818) (lf 136902151184537) (lf 51133398278171) (lf 3522881))) (node (node (node (lf 7453250302387237781643) (lf 3309941) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 96218610196615) (lf 1035941177416278150) (lf 1630362445917470794)) (node (node (lf 114908697043081) (lf 102266258800686) (lf 114908697043081) (lf 114908697043081)) (lf 26941189349415) (lf 43435743043599) (lf 1675403390463148084)) (node (lf 1253401) (lf 102816485367955) (lf 14832804051) (lf 3522833)) (node (lf 990879889489084556) (lf 102816351084699) (lf 51133398229021) (lf 3457359)))) (node (node (node (node (lf 1543626759) (lf 3277149) (lf 1543626759) (lf 1543626759)) (lf 87971601793174) (lf 516143) (lf 133606435250403)) (node (node (lf 25840603766799) (lf 102264245534736) (lf 25840603766799) (lf 25840603766799)) (lf 12416589993) (lf 8560262142083443769480) (lf 132507057873069)) (node (node (lf 12013707411) (lf 131954281152576) (lf 12013707411) (lf 12013707411)) (lf 62125695688749) (lf 62127843418129) (lf 13872528070710125199416)) (node (lf 32437539397651) (lf 16443154581) (lf 12617996333166656897046) (lf 3162411))) (node (node (node (lf 13745036271623) (lf 3309929) (lf 13745036271623) (lf 13745036271623)) (lf 88521357631633) (lf 12953452704) (lf 15504007367)) (node (node (lf 96216999387271) (lf 1245208) (lf 96216999387271) (lf 96216999387271)) (lf 10994736874783114616842) (lf 129206375243915) (lf 132507057660081)) (node (node (lf 954848893111279762) (lf 133055269191766) (lf 954848893111279762) (lf 954848893111279762)) (lf 132503030849709) (lf 63228026200147) (lf 16376496348)) (node (lf 102814874558603) (lf 8120705081) (lf 12691760790363645214744) (lf 3473719))) (node (node (node (lf 2885902347) (lf 3506545) (lf 2885902347) (lf 2885902347)) (lf 1482921) (lf 12027664488512367419398) (lf 132506789404873)) (node (node (lf 44532435656719) (lf 95668115193886) (lf 44532435656719) (lf 44532435656719)) (lf 3288703019) (lf 14832738507) (lf 16443662563)) (node (node (lf 5838659591) (lf 136355146301546) (lf 5838659591) (lf 5838659591)) (lf 8855234388183685070992) (lf 1089988771796639890) (lf 3326211)) (node (lf 33537051025429) (lf 1116998273120764056) (lf 12765570287405265141786) (lf 3227973))) (node (node (node (lf 86321394720907) (lf 3424633) (lf 86321394720907) (lf 86321394720907)) (lf 95668787273862) (lf 5973286983) (lf 1630361895557480490)) (node (node (lf 7674566190327676371080) (lf 105565599039546) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11142112670088899674150) (lf 12322848423588720590862) (lf 16443662517)) (node (lf 84628054252200188107210772) (lf 102266662445202) (lf 16443449557) (lf 3359007)) (node (lf 18144022454295) (lf 12550750362) (lf 14832853197) (lf 3277139)))) (node (node (node (node (lf 4764917767) (lf 3260771) (lf 4764917767) (lf 4764917767)) (lf 1318945) (lf 35738222010417) (lf 1892455)) (node (node (lf 43432789794827) (lf 1179664) (lf 43432789794827) (lf 43432789794827)) (lf 15637881001) (lf 58829979623499) (lf 16175177901)) (node (node (lf 14161207443) (lf 119860592590926) (lf 14161207443) (lf 14161207443)) (lf 35737416622097) (lf 132505178595529) (lf 16712114393)) (node (lf 50029859659795) (lf 3825524759) (lf 14564384979) (lf 3408175))) (node (node (node (lf 92919001325703) (lf 3441003) (lf 92919001325703) (lf 92919001325703)) (lf 106113677910161) (lf 1679561) (lf 1044962122311188646)) (node (node (lf 113811198713999) (lf 136349643374616) (lf 113811198713999) (lf 113811198713999)) (lf 102815948431499) (lf 129207314768011) (lf 132506990543024)) (node (node (lf 1677910035) (lf 128657491050586) (lf 1677910035) (lf 1677910035)) (lf 106114751783057) (lf 63227757748243) (lf 210015311609918)) (node (lf 120407194820755) (lf 66524816023593) (lf 136903762043081) (lf 3391803))) (node (node (node (lf 11476770955) (lf 3424627) (lf 11476770955) (lf 11476770955)) (lf 3154452519) (lf 113812943986823) (lf 132506789159081)) (node (node (lf 82209907429036952849072140) (lf 117658348077086) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7315267629) (lf 15906513101) (lf 134706483585203)) (node (lf 118208171548823) (lf 7717953587) (lf 5973385299) (lf 3482023)) (node (lf 121506840682651) (lf 33539064487979) (lf 120410684874907) (lf 3211591))) (node (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (lf 3288670247) (lf 7047094345) (lf 129207851638955)) (node (node (lf 7674638256168252833928) (lf 1523770) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524510375) (lf 114912858267791) (lf 1117027414004367540)) (node (lf 119307817394327) (lf 1482805) (lf 9003002018649834406036) (lf 3490079)) (node (lf 52228882915351) (lf 35738222026797) (lf 995415378645057692) (lf 3424599)))) (node (node (node (node (lf 13355786375) (lf 3408231) (lf 13355786375) (lf 13355786375)) (lf 18144022437905) (lf 96718788228421268288241712) (lf 1612345848116297798)) (node (node (lf 43433863536647) (lf 136349106503696) (lf 43433863536647) (lf 43433863536647)) (lf 32438747504683) (lf 58829979607051) (lf 62129722695729)) (node (node (lf 7748434236364146507923) (lf 131955220676686) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446957) (lf 132505178546321) (lf 136905641238713)) (node (lf 50031738707987) (lf 1396149973103722518) (lf 118211661586583) (lf 3522863))) (node (node (node (lf 756688309946753158) (lf 3178861) (lf 756688309946753158) (lf 756688309946753158)) (lf 106113677861009) (lf 1630279) (lf 62129454243881)) (node (node (lf 96217938911367) (lf 117658213859356) (lf 96217938911367) (lf 96217938911367)) (lf 129204361715851) (lf 1679437) (lf 64329148555347)) (node (node (lf 1677910023) (lf 1917034) (lf 1677910023) (lf 1677910023)) (lf 132504104607917) (lf 118211795902611) (lf 3162371)) (node (lf 120409073868947) (lf 136902151184565) (lf 136903761928345) (lf 3277117))) (node (node (node (lf 13624270987) (lf 3178869) (lf 13624270987) (lf 13624270987)) (lf 6912598055) (lf 118211393151111) (lf 1117024664621220008)) (node (node (lf 97316511015053) (lf 128653464518686) (lf 97316511015053) (lf 97316511015053)) (lf 15906250925) (lf 8707854109071898132620) (lf 1099011914909499570)) (node (lf 963857191877664914) (lf 7718002739) (lf 7852466261) (lf 3211529)) (node (lf 121506572181645) (lf 11584834534455804051498) (lf 990912328639266970) (lf 3375437))) (node (node (node (lf 918828892453732493) (lf 3441023) (lf 918828892453732493) (lf 918828892453732493)) (lf 3288670217) (lf 15638012103) (lf 129207784521898)) (node (node (lf 1812127763) (lf 133053390143546) (lf 1812127763) (lf 1812127763)) (lf 792729753094504590) (lf 114363102478478) (lf 1990887)) (node (lf 7969822186296669536392) (lf 4094107701) (lf 48934106587159) (lf 3227941)) (node (lf 86441664369572614550765582) (lf 35738221977629) (lf 6376054863) (lf 3178841))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x255644b831b11d5 0x255e18d832511d1 0x255c44683191121 0x2246241843c911b) (w 0x13fa4abc50509fd 0xbc24acc50308f6 0x21ec3b7495b811e 0x257643887988edf)) (q (w 0x257e49e863b1289 0x31a4b0c87b0f85 0x44c1f6496380ba 0x259e28a84fe92cb) (w 0x1d6c3e34969816e 0x25ae438886e8f8f 0x10f24b6c19d11ed 0x21ec3ca496f8b72))) (q (q (w 0x25ce31d870c92e3 0x25d649a819d11f1 0x25de3ae88790e6d 0x21e24bcc87b10d9) (w 0x21ec3da497b90f6 0x1f4c408878292fb 0x208a4bfc4350496 0x260e31289818eae)) (q (w 0x1cdc4bdc97b10d9 0x1c3a4c3c973130b 0x25843ca498990da 0x262e18c82f5084a) (w 0x17624bcc9790f51 0x15142ec498d8962 0x26462668890931f 0x21ec42349938a02)))) (q (q (q (w 0x145428c843c932b 0x13d4243802c932f 0x266e3ad87789333 0x1a1c3e7886b1081) (w 0x204c3b24687886a 0x267e15e8306933b 0x211a4d0c25f05dd 0xc64212497192e2)) (q (w 0x1cda4d2c8eb1347 0x1d6c44249a79106 0x1de63bc89a98e6e 0x26ae3cd884d0ee9) (w 0x23224d6c43f0a05 0xaf446849af87f2 0x55410949b1919e 0x26d620888d29367))) (q (q (w 0x26de49385f91265 0x140a4dcc19d03f9 0x17f446d49939326 0xa9c17849bb9266) (w 0x26fe1118896937b 0x22385c70b0d51 0xebc1cd49c186da 0x119c289843c9387)) (q (w 0x17c33e49c588f6 0x26ac0fe49c78606 0x272e1c2836e9393 0x1f0a4e6c2dd0e4d) (w 0x8ec48449cf92fa 0x274e34586b293a3 0x230445e84b1118d 0x275e345867893ab))))) (q (q (q (q (w 0x84a4ecc3bd04a5 0x31410849db82ae 0x1f9e42687e693bb 0x1fa24efc3450861) (w 0x27863ce87e99026 0x23424f1c7550f59 0x6c400449e58816 0x1d643dd49e7835a)) (q (w 0x27ae43b87b693d3 0x224f4c9e91011 0x21fc39b49ed8a8e 0x26a64d487b290ff) (w 0x27be39582df085d 0x17724f8c3c313b1 0x25ba4f9c5ef094a 0x1d5c3cd496f8b6a))) (q (q (w 0x1f163e282f313eb 0x27de00480bb1231 0x27dc4fcc5ff124d 0x83c0a8815713f7) (w 0x23aa4fec2350422 0x280648c89ff818a 0x7124f6c9ed0bc1 0x220e2c1c7000e)) (q (w 0x280e0db81c78376 0xe7a502c87b0f51 0x281e4a2871112f2 0x28261cf8a050f85) (w 0xe7c505c7590f61 0x21c43fb4a0d8eee 0x164c507c7730fef 0x1fce43d87f29423)))) (q (q (q (w 0x278c3b94a1390da 0x285e0898164942b 0x1cdc3cd884d1101 0x1e7a50cc2f30f37) (w 0x1fdc3f2479f8eb6 0x2876195842e9437 0x1dda50fc5ef0879 0xebc4a247778eb2)) (q (w 0x2ec1084a219212 0x94a512c1b91447 0x3141814a278656 0x103c19588e69453) (w 0x1d2c3d248e793e2 0x10d23a5c78106ca 0x239c2174a2b8f96 0x92c3a88784945b))) (q (q (w 0x1e1608b85da8ea3 0x83a517c0b90421 0x28ce0da8a3182a2 0x289a51ac60111b5) (w 0xb6c1f54a378662 0x6f410a4a398856 0x28f60da80089477 0x2e410a4a3f8372)) (q (w 0x23a2521c1b91483 0x240c06288e9881e 0xaf433e4a45880a 0x29262028908948f) (w 0x10aa525c0c50429 0x6dc1074a4d8672 0x294643b8802949f 0x29562e58a538fea)))))) (q (q (q (q (q (w 0x14020fcca1503f1 0x20843114a5788a6 0x296e3f3877494b3 0x251252cc75514b1) (w 0x1cec4a24a5d8e72 0x28dc2174a5f9212 0x1eb2531c8eb14c3 0x2996179895d92ba)) (q (w 0x1f92533c33f085d 0x12cc2ec4a6990e2 0x29b6299893494d7 0x1cdc211896110f1) (w 0x23e41fc88c490f3 0x232c1fc88fe92c3 0x241c299891094df 0x29ce31d862294e3))) (q (q (w 0x4342ba81d90265 0x29d651a892683b3 0x24fa53bc60711bd 0x29ee4a18a798c0e) (w 0x29f6461818d1265 0x29fe05e82bb0605 0x104c17989ab03fd 0x27164e286b89503)) (q (w 0x1adc35a84850cb9 0x23740c588c49507 0x204c4414a8591f2 0x2a1e3bc81fe9107) (w 0x1ae252eca5d1281 0x212a544c4830912 0x193c247484b8eae 0x10ec2934a8b8a2e)))) (q (q (q (w 0xa3c2174a8d8872 0xe3438c83cf07a2 0x2a464af86a0951f 0x71a549c87b1065) (w 0x84c108815502a2 0x2a5e2308500952b 0xf3e1e9824f079d 0xf4e126825107a1)) (q (w 0x97c36f86e1140d 0x1cc437f893d0c22 0xfb447b4a998e6a 0x109254dc35306be) (w 0x1f142124a9d862e 0x1f1639a8731062e 0x2a7e24885290bc1 0xfac1f7811906e5))) (q (q (w 0x2a8e4b886a29543 0x3b2552c87110ad 0x20ca02bc05700ba 0x21ec4294833932a) (w 0x2a9e34086b490f7 0x2aa60ab822d041d 0x176c2f084cf0975 0xd2a556c0c51557)) (q (w 0xa241384aaf851e 0x2ace22f802c9563 0x1f1255ac25f1269 0x21ec42347c584be) (w 0x215443b87aa956f 0x2aee22f85029573 0x19b255ec297091d 0x22419c6a71066))))) (q (q (q (q (w 0x12cc55fc15d02b6 0x1402560c5e1042a 0x5740e34ac38a0a 0x71e10982110226) (w 0x276a562c38507d9 0x16845604ac7846a 0x273c1f04ac1842a 0xa3c1294ac98842)) (q (w 0x2b364ae839a9597 0x257417a4acf85ea 0xd7c1538ace95a3 0x16143124ad38e6a) (w 0x1d5c42a88230d9a 0x16163d587af0ea6 0x26dc56ac1bd07d9 0xfb251ac579146a))) (q (q (w 0x24ca56bc0c1147e 0x6f456cc9190bf6 0x1cfa56bc3ed15ae 0x43bd8adb90e6) (w 0xa841548add8496 0x2b8606089f695bf 0x27e448c8ad706da 0x21dc42a4ad78e02)) (q (w 0x6dc2a38aaa95c7 0x2e405f89330012 0x23ac27085fb13f2 0x2ae41ce4ae59402) (w 0xe72573c7350d92 0x21b43d587110b02 0x214c42a875d0ea6 0x1c42574c7350e62)))) (q (q (q (w 0x161c2bd839d12f2 0x1cd43988ae90d96 0xd7c51a88f68af7 0xbd2575c35315d3) (w 0xed44574aed854e 0x2ae41d04aef93fa 0x249a55cc7350d92 0x2bae37c894315d6)) (q (w 0x189442a8877103d 0x161e2c3858b0d9a 0x161c2c2c5850741 0x25145778a208b0f) (w 0x2bc63cb82f495df 0x1022b8c5710265 0x1c0c4984af38916 0x1bf44944af59296))) (q (q (w 0x2432494caf50df6 0x24ba57ac94f075e 0x24c2497c6f90dfa 0x24be49789530e02) (w 0x24c63a0873f0001 0x5824a9c47b08d1 0x84257bc003000e 0x85257cc1a90462)) (q (w 0xa42804afb95ee 0x6dc3c2821495fb 0x2bfe0dd8afa8f0b 0x25e61cf89790e25) (w 0x254e281895309fd 0x5440aa80090966 0x2c0e16d82c89603 0xa12582c8770f2d))))))) (q (q (q (q (q (q (w 0xc12142c6430062 0x22da583c3071606 0x112584c3ad075e 0x2c2e1388ab3090e) (w 0x6cc4f380c30585 0x145c21e4b0d80ba 0x1cd41af83e4961f 0x2c4e12f82f49623)) (q (w 0x248a3adc75b0f79 0x27b23dec9150dfa 0x8524f6c4b10182 0x97c3124b15826a) (w 0x2c660608212962f 0x23da58dc7570f5d 0x2c761a9835f07e6 0x2afc4fb84b50a05))) (q (q (w 0x13842d1815d02b6 0x184031867e963f 0xed411a88ae9643 0x140a591c9451442) (w 0x2c744a14b258962 0xbe435a4b278e02 0x18e44af88eb1282 0x21b43cc870f05ea)) (q (w 0x1ea43d6875d0eaa 0x251404087350e62 0x12142914b29853a 0x19fa595c6b50d6e) (w 0x2462596c05d00be 0x2cbe4fc89b70962 0x19ea598c3af0849 0xa744a08b338d16)))) (q (q (q (w 0x1e6417982f512aa 0x97c1cd87ad0eaa 0x2a4259ac73511d6 0x1a0434589410a1a) (w 0x1b843934a918e62 0x2a4433d8b29166f 0xe6c3d4875d108e 0x1c0430986fd0e6a)) (q (w 0x1c3a594cb2f0e06 0x1b843644b39966e 0x13ac30e87271677 0x21b43ae87e110a6) (w 0x2504286895f1672 0x1cc433a82f91656 0x250c37e89450922 0x24f40408b351652))) (q (q (w 0x225c38187010c26 0x36230ecb2f1232 0x1d941ce871302d2 0x1d543ac87a910de) (w 0x213c286895f0eba 0xc244a088471092 0x19ec180868b1522 0x2cd459482550c3a)) (q (w 0x1cc411a88af1536 0x251425586130e6a 0x24f448c87011286 0x85c10a80810e06) (w 0x12dc55f820f1646 0x225c59784b10dfa 0x1d743f084ea8c3b 0x2a444a088470a1a))))) (q (q (q (q (w 0x26543f047658d16 0x257c19284eb0d52 0x1d9435989410a1a 0x169421f847f08f6) (w 0x17c421e82470b72 0x242a385db0bd6 0x24243e288eb017e 0x124439888970c3a)) (q (w 0x1c0c49e89190956 0x2c8c10b82150102 0x1bf425b8abf041e 0x2502275cb2f0962) (w 0x19ec35b829d1316 0x299230ec7350e62 0x2c9c4a0839b0632 0x97c30e86750d16))) (q (q (w 0x384071890911d6 0x2c8c27582370166 0x8541078081042e 0x1cd425b893d157e) (w 0x1c0c38086130dfa 0x2a6c59a44eb965e 0x31405a8b230c3b 0x2c7c10a820f0102)) (q (w 0x184c37e893d1286 0x2b6459787030e02 0x180c46d44eb89d6 0x26ec25887659232) (w 0xed44b788ae8fc3 0x2fc0128b350b4a 0x25143098081015a 0x2afc381893d0dfa)))) (q (q (q (w 0x6dc00485d70956 0x6f447b835f00c6 0x1c044a187e109d6 0x1b843924849965e) (w 0x95414e830690a7 0x1ea43da839b07ca 0xac182486f8e6a 0x211c548872a9317)) (q (w 0x2cd4532c86f0eba 0x24f40c28613112e 0x12c448c85d50e06 0x13ac0de88f706be) (w 0x71c59187011286 0x1f8459786fd1092 0x1cc41fc8ac89653 0x29944754ac98e6a))) (q (q (w 0x8dc59488970126 0x85c5918ac91212 0x230c1af8849038e 0x6f40d4891911ee) (w 0x1c0c37e84b10baa 0x13ac3808943030a 0x17da424c7e1165e 0xe44532c72b0ae6)) (q (w 0xc1c2138a370cea 0x1edc5884b29860a 0x1eac1818753053a 0x954139839b0662) (w 0x61438187351652 0x129c59787011286 0x464002820515b2 0x18c11881c9021a)))))) (q (q (q (q (q (w 0x1f8427583d51092 0xba4142824a9653 0x439f87410ef6 0xfec59a80850116) (w 0x1edc1f283e105a2 0x97c1cd87ab0ea6 0x225c07c8b2911d6 0x8dc46181c9115e)) (q (w 0x184c39a8231046a 0x13ac03181850e02 0x24f437e89450fc2 0xf544248b2f0e06) (w 0x1a2c1928940810b 0x75c117872b112e 0x242456484251186 0x61439a8731010a))) (q (q (w 0x1e3410b87e109d6 0xaf418140858f86 0xc5c142c8eb0117 0x1cd439884250612) (w 0x2ac414a8ab28e7f 0x1c0c215808b1616 0x2aca14ac45f0a02 0x1a8a3a0c2870522)) (q (w 0x19ec4a0868112be 0x1d0458582bd0672 0x184c37e87310612 0x18c55f87030e02) (w 0x13ac51f845f0a02 0x212456c8b2f0fc2 0x1cfc4848235052a 0x2cbc0318abf112e)))) (q (q (q (w 0x81410b884915b2 0x13ac51f88470f86 0x22c4d242958fc2 0x146c07589091282) (w 0x117c2808295046e 0x2cbc39a8731147e 0x81410b884915b2 0xa563e187e109d6)) (q (w 0xa5447b835f0109 0x21659787011286 0xe6c14ac25f11d5 0x1ea439a835f10de) (w 0x97c4cf88ea8e7f 0x2994393474184aa 0xe6c1a983eb0cea 0x1cfc47b81a70e82))) (q (q (w 0x814042875d0f52 0x1c0c49e81850e6a 0x2cbc27587011286 0x212456c84a70fc2) (w 0x1d061af88f6810b 0x2d40608b35147e 0x2141098081018a 0x250c381893d0c26)) (q (w 0x13ac0318abf0e02 0x212456c87e1165e 0x13ae591842c810b 0x1bf404283a31442) (w 0x1ca2042c7e1165e 0xa44022478d8dc2 0x16662cc802d0916 0x2b223f0c68b0e49))))) (q (q (q (q (w 0x2ec4f6484986be 0x1bf4591486f9582 0x135c3458526934b 0x140c27f867908ae) (w 0x1bec48c80090c26 0x6ec0db82050df2 0xb0a4f6c9f9010a 0x8541f6842b05f2)) (q (w 0x1c08b811d0d26 0x184c2a7867f0cf2 0x27b42f085dd0bd6 0x8dc04286fb0df2) (w 0x26961d189a51646 0xaf4475895512b5 0x1e543da8b1111ee 0x1ed614e88970e6a))) (q (q (w 0x1cc435183090855 0xaf414a4a658d02 0x62c54d88f70742 0x1ea43da818503ee) (w 0x257c53288470eba 0x19fc33c868b1282 0x250c46d88c30c26 0x1c0437e80850e6a)) (q (w 0x8fc53a8703127a 0xe8c1da88af0476 0x29d437e8945134a 0xebc46941f7934a) (w 0x29d437e8a20852b 0x1ed43838b228f6b 0x123439049a583ee 0x45c08885bf02fe)))) (q (q (q (w 0x17ac391854f087a 0x24642f085dd13e6 0x184c4fc89ed0cf2 0x1bec37c86fd0466) (w 0x24241d68945115e 0x2140fb87b5134a 0x2fc00441f78746 0x6f40db82c3134b)) (q (w 0x71c02e8abf041e 0x184c33f86790d26 0xb0a4f6c7010e06 0x1741084a659466) (w 0x29944fb4ab180c2 0x2a5405d80c1018a 0x19e434983ad115e 0x29d40fb80850cfe))) (q (q (w 0x184a4fbc9f91232 0x2884532c6fb0df2 0xe8c216890913ee 0x10b451049f783ee) (w 0xe8c0fb89f70dfa 0x1bf41d184ea83ef 0x28840fb89b71376 0x7de0fb89b70dfa)) (q (w 0x68c47b88491185 0x140c22f8009147e 0x7dc0c2820500c2 0x184c33f8ad91376) (w 0x1c044a180850e06 0x13ae10b8909136e 0x280405a87c5112d 0x85c27582150102)))))))) (q (q (q (q (q (q (q (w 0x26ec58f84e103ee 0x26dc381893d15b2 0x28fc16144eb9212 0x84c03080c1018a) (w 0x2c7c27587c5841e 0x1a4c33f8ad91376 0x1c0c38086130cf2 0x149a275c085136e)) (q (w 0x27de28184ff08a6 0x20410280c50c39 0x250c3e2823713ee 0x26ec0fb8b1f127a) (w 0x1a2c349867f15b2 0x1c0430986790d22 0x13ac04289b70e06 0x1a9c55b86cc89d7))) (q (q (w 0x250c4a0895506be 0x23dc31784fb0a0a 0x181430986810d16 0x1cc433f867d07e6) (w 0x13ac04285e10a52 0x215454d86cc8c3b 0x255417887970ea6 0x145c39a89431282)) (q (w 0x184c21e862f09f6 0x178429489f30c0a 0x13ac04285dd0bd6 0x1a4c1f682c28f8b) (w 0x187414e87c50cf2 0x28044fd854b023a 0x31405a85e110de 0x20410280bb0182)))) (q (q (q (w 0x187627084eb010a 0x6f4004898b0585 0x3ac2ee878515fe 0x10f429385eb0466) (w 0x19e4349868b0d22 0x140c27f847b0cfe 0x21be2f58a1e8f8b 0x1c1436c8a1f8bb2)) (q (w 0x11ec3e28a650c5e 0x287a3e2c50309fe 0x13fc23d87c50b3a 0x13ac042861d0a06) (w 0x116450185e08c3b 0x265439f47c58b3a 0x24f444b88f71522 0xb417b80f11232))) (q (q (w 0x242d284830916 0x6dc101807d0586 0x17840c281bb037a 0x18744a186fd03ee) (w 0x10f43e286930be2 0x19fc2f785eb0cf2 0x13ac38087030c26 0x168410a4995810a)) (q (w 0x265627589950ba6 0x8dc4238a91112d 0x212439f89090eba 0x7dc49e88c311ee) (w 0x19e44a186fd042e 0x61438087030c26 0x26542ee81a9037a 0x187448c84eb010a))))) (q (q (q (q (w 0x26564fc89189093 0xfb432c824f06e5 0x6c29282c3091e 0x2421e80ad017e) (w 0x16742cb85470a7a 0x174349868b0d22 0x81433f86790bc2 0x1c0c38088490c26)) (q (w 0x21430e89950dfa 0x2a8c178452589d6 0x1cd439888eb12aa 0x19664f8842a8c3b) (w 0x178458682410486 0x30c17c80090a8e 0x1a0414e84eb0c3a 0x17404087650d26))) (q (q (w 0x1a2c4a0895f0cfe 0x21438086130cf2 0x149453a87030dfa 0x6fc2a385e09093) (w 0x2dc05882c30012 0x1a4c275884913f3 0x19fc02e87650cf2 0x29d438187010c26)) (q (w 0x27e2424c0850a4a 0x1cd458949f980ba 0x17642f5843c9523 0x140c2ce8453152b) (w 0x19e434887651092 0x29d438187010c26 0x149627580850a4a 0x167422986911529)))) (q (q (q (w 0x1c0430985030cf2 0x21453a87650e06 0xa4004484989d6 0x2a8e4f68994952b) (w 0x6ec0db8a950a06 0x21442482110426 0x2a8a424c52509d6 0x2a8e29284eb010a)) (q (w 0x1784559c117041d 0x3044f689fb036e 0x149427580851546 0xd4c59a45259092) (w 0x2406182c307da 0x7dc2f0854713f2 0x24f43b2808109d6 0x1a4c424867f00ba))) (q (q (w 0x1c0c38086130cf2 0x7de042852514ea 0x30c4a0895f0c39 0x1bf43b280810162) (w 0x1a04424867f053a 0x1c0430986790d16 0x2142928a750e06 0x13ec24185a48c3b)) (q (w 0x17ac4f6c43d08a6 0x242a381130bb2 0x17434881f70c3a 0x1c04309867f0cf2) (w 0x149453a87650e06 0x21604284eb1092 0x7de12886f71399 0x17640df85eb0592)))))) (q (q (q (q (q (w 0x15bc37b44eb8bc2 0xb242d28251139a 0x1c0437e81bf0226 0x1a6c39345258a8e) (w 0x1bdc2d28a890c3b 0xbe41f6811506ce 0x10f40fb82c9058e 0x13e429285db0bd6)) (q (w 0x1d9404284eb094a 0x26ec2a387010dfa 0x6fc1f744eb94ea 0x13ae4dd800909d6) (w 0x21262f889e70bb5 0xed409d81f90739 0x25bc0a985a483f3 0xd7c0c581f893cf))) (q (q (w 0x236c47b88c30432 0x2b4a4fcc9451286 0x27e445749fb84be 0x129427c84eb13ce) (w 0x1c0437e87650e6a 0x29d42a388490102 0x27b2275c9bb0012 0x176408985eb0bde)) (q (w 0x242a384eb0bc2 0x13ae3b289bb14ea 0x13ec2f585ef1121 0x1cd44fc48498bb2) (w 0x94416383ee93db 0x17c44f683ed06e6 0x1bf44dd80850baa 0x1ca24f6ca750e02)))) (q (q (q (w 0xfac55089f98712 0x2a8c16e82c69547 0x1c040428ab78e56 0x12944b788af13da) (w 0x1d94061845f1092 0x165c04084eb000a 0x7e2560c9bb14ea 0x25144a188f706be)) (q (w 0x87c44b41f98e6a 0x2b0446d81f91593 0x22bc4f685db030a 0x165c42484a512de) (w 0x20438086fd1376 0x2c453a845f000a 0x7e63b284eb0186 0x2a442cbcb0510a9))) (q (q (w 0x23ac1af82a70d9a 0x29ec49f894311ee 0x50c1d48ade9093 0xbcc1d0839b0626) (w 0x1d4c3cb87ab1522 0x97c39a86cd10aa 0x27b614e83ea8627 0x214e363868110a5)) (q (w 0x1d4c41a88550cd2 0x174c4f68a910f2e 0x225c189835307da 0x24fc4a2894311d6) (w 0x2c53d86fd1376 0x169429488490162 0x30c010845f03f2 0x24f4040876509d6))))) (q (q (q (q (w 0x21453a87010e06 0xc4e0fb82c683f3 0x21220fcc1f911b5 0x17c2f0852907de) (w 0x7e402d805d017a 0x1d944dd80850102 0x29d4381893d0e02 0x17441898aa283f3)) (q (w 0x167429e85030966 0x1a6a275c7010dfa 0x1bdc21e87250a2e 0x236c04788969093) (w 0x2a8e0df85da93db 0x117c21e80090bd6 0x13fc28084a508a6 0x7e43b289bb14ea))) (q (q (w 0x2c360ac80089583 0x13cc4b789e70b4a 0x1d944dd8a75094a 0x6fc22f800893cf) (w 0x26ec53a85e10a06 0xc4a589c1f90eca 0xc4e2ed83ef0bd6 0x2c4c18985d5156d)) (q (w 0x7e427587010dfa 0x21453a89bb0eca 0x2c4e25985e0956f 0x2142758ab70382) (w 0x7e43b289bb14ea 0x114c4378a6a89d7 0x2ade25985030b3a 0x140c2ec845310dd)))) (q (q (q (w 0x253c31d894c963f 0x20d441186670c42 0x1eac3d787530eae 0x1c9c3da8681073e) (w 0x9441e986f7085a 0x24f453d86fd0e6a 0x29d438080850e06 0x19bc15388f69653)) (q (w 0xe7c3d58753106a 0x1c9c547842d0f6a 0x29ec39a8b290d36 0x97c042893f0e02) (w 0x13ac381893d11d6 0x114c28085170922 0x129421e81f914ea 0x90409a87651376))) (q (q (w 0x279c4c885190b4a 0x17c421e84530a02 0x2c7c2528ab70bd6 0x1d944dd8a7503f2) (w 0x279e42688388f6b 0xa9c588866f0f72 0x614594c94311ee 0x2c7c24887b50bb6)) (q (w 0x24f453d87651376 0x29d40fc87010e06 0x13ac4758085127e 0x934127884889d7) (w 0x174421e899904e2 0x140c2808009094a 0x16842ce85470a7a 0x1c0c37e808509d6))))))) (q (q (q (q (q (q (w 0x1d940fc8ab70e02 0x1caa275ca751376 0x1ed621e85170d36 0x1bdc18182df0e49) (w 0x14043da825103ee 0x167429e85d10f6b 0x212625287010dfa 0x1bf421e84530f69)) (q (w 0xb7c18147b58e02 0x2cbe3958a7b85ba 0x9c394856f0b49 0xc0c18285250012) (w 0x13cc395869b0d5e 0x1ed442485db156e 0x29d43b289bb094a 0x7e42758b2f010a))) (q (q (w 0x1496143830289e7 0x117c58382c904e6 0x2cbc27985011582 0x13ac4248ab70e06) (w 0x29d44dd876503f2 0x9c13944f3810a 0x1ed61818307050e 0x1c9c560c3890ded)) (q (w 0x7dc34d82c907da 0x264428b85a50f6a 0x175421e84530a02 0x129442484f30bd6) (w 0x1c0438186fd010a 0x26ec3b281f9156e 0x2c7a275c4eb14ea 0x13ac279c5030b3a)))) (q (q (q (w 0x29d44dd876503f2 0x13ae030830683f3 0x2c6c4114765960e 0x208e39a86250736) (w 0x97c424c76511d5 0xd7c41189bb84aa 0x250c47b86071646 0x117c51f893f127a)) (q (w 0x1c0438186fd010a 0x168c1098215087e 0x1f1421e4a7583f2 0x2b642ec85eb0bde) (w 0x16762ce81f914ea 0x133c3e2c4d10e55 0x2c6e0428a75897a 0x181c0158b291091))) (q (q (w 0x24fc49e89430012 0x18c58d81b7037a 0x8540c2859d0922 0x1c0c0fc80850b46) (w 0x1e34388459d8e02 0x1cfc2d3875d10da 0x71c55f8b230b4a 0x251449e894311ee)) (q (w 0x1c0438186fd0e62 0x7e40de81850b3a 0x2c7e1af83e08e7f 0x2c6c2ea85d70e7d) (w 0x1a04393473f80c6 0x1d4c41a86671637 0xe7457387ab0dc2 0x250c5938aef0c0e))))) (q (q (q (q (w 0x24032893f127a 0x1c0c37e80850e6a 0x56c09a84910e02 0x1cfc0fc821502ba) (w 0x2b9e43b88348e7f 0x16842f04b278f56 0x1a0459b4b35842a 0x215433386c9166f)) (q (w 0x1eac2728753106a 0xd7c4dd839b1046 0x2c8c48c88f70c0e 0x6f40e3893f127a) (w 0x140c56c8943166a 0x7e404287350e7e 0x167438087030dfa 0x17ac2a085d8838f))) (q (q (w 0x1764368872489cb 0x139421e85ef09ae 0x16762b4872889cb 0x17643c2873f8a9e) (w 0x13fc23d84e510de 0x26544db81f90a06 0x181c59444e5838e 0x24f427284910d7a)) (q (w 0x24fc3b288eb030a 0x7e410a81bd010a 0x1ca2411c1c7136e 0x208c4a189bb8dda) (w 0xac2308457087a 0x1e1400484a5152a 0x26dc4ca84b303f2 0x10f2411c4e5038e)))) (q (q (q (w 0x2425289991376 0x266628084b30f0a 0x1d4c34088350cd9 0xe7c37087ab0e4a) (w 0x22bc2d683b5140e 0x97c4cc81351602 0x1cc458388eb054e 0x12cc24881f90e6a)) (q (w 0x208c49f89b7132a 0x139404286f9128a 0x71c47b86ff127a 0xe7c2c586229333) (w 0x21b43ae87a9103a 0x145c4a0895f0e1e 0x1ca437086ed087a 0x95401382131646))) (q (q (w 0x129439a87311332 0x12cc0fc87850012 0x26544118501136e 0x139437c8945038e) (w 0xfb22c5c6ff127a 0x6f440ec5db0dba 0x71c4db81f90b16 0x6f439f85da8b17)) (q (w 0x15a42a749998f0a 0x1d5c3dc8b109653 0x23ac153866d1072 0x1abc16483030eaf) (w 0x12cc24886810d2e 0x24fc4db899509ca 0x1ee60e388f7010a 0x1caa59ac35f0af5)))))) (q (q (q (q (q (w 0x2ca42ed81850f72 0x208c28089990e52 0x71c4db89950f0a 0x1ee62c5894303f2) (w 0x1a0434d8a7b0ead 0x24fc24887b90e56 0x2ca42ed818511ee 0x265425289990e52)) (q (w 0x1e142c58943010a 0x7e40e389b709ca 0x1d5e58388ea8b17 0x16b45038a9904aa) (w 0x1c1458086d3115e 0x12cc04287350e62 0x251437081350ba2 0x8444ca82151646))) (q (q (w 0x26dc272858b0baa 0x250a3dcc1f9038e 0x2c8c3dc86ff166a 0x162c2ea8211128a) (w 0x23dc4db81f909ca 0x1d5a3dcc6e1038e 0x2ae4411c25504be 0x24f44a1835f0c0e)) (q (w 0x1b843dc86fb0df2 0x4d4042893f0966 0x13942c585d5042a 0x23dc4ca89b703f2) (w 0x208c2c247b9838e 0x24f44a1835f0c0e 0x12cc39a86fb0df2 0x85409a8085127e)))) (q (q (q (w 0x7e4272858b0baa 0x71c47b8995136e 0x94428b861c8b0b 0x45454a836f0a02) (w 0x21bc25984a5010a 0x13942c585d5042a 0x71c4ca89b703f2 0x184436f436f8f72)) (q (w 0x29ec4aa461d8dfe 0x1c9c340869b0d4e 0x14643ae8941108e 0x14043d485050a2e) (w 0x1c141af8455073a 0x2c8c1b7861d1286 0x1cc447b87b90b0a 0x174425280850e6a))) (q (q (w 0x85409a821110de 0x7e4272858b0baa 0xdbe0e38995136e 0x1a6c2c2c5170a01) (w 0xfbc08a82dd152a 0x12cc252808507da 0x175410a886f132a 0x71c4db84e50b16)) (q (w 0x1ee6393836f03f2 0x454411c38906e5 0xdbc3dc83ed0da6 0x7e42c585d5042a) (w 0xdbe27281c7136e 0x24ba272c6af0d35 0x249a2c5c9290c0e 0x20da0e3c1c706de))))) (q (q (q (q (w 0x199c1b7c85710e2 0x1d6c1ef47b98d8e 0x24be32786b290af 0x20d24b8c97105e1) (w 0x1c0c49e4999960a 0x23dc51f83ee940f 0x2b8254ac1f9000a 0x2ae656c8a9989c2)) (q (w 0x23dc56cc1bd07dd 0x2b860e381f91572 0xa741538a95952a 0x27ea580c085127e) (w 0x2040fc894315de 0x24fc38086fd038e 0x143818085127a 0x2c444a14b05924e))) (q (q (w 0x2a443cb87530f6e 0x2c140c287b7927a 0x1c0438181c70102 0x2a5654a8b01124e) (w 0x7dc582c5730e55 0x2a5416389cd05ba 0x1c0437e8085000e 0xdca0fbc2e5124e)) (q (w 0xb1c0de83ed04a2 0x2a56380805d0596 0x83c59189fb1279 0x5744a187b7030a) (w 0x1bf4040893f0012 0x2a5457087010e06 0x2140fc81c71572 0x97c56647b785ca)))) (q (q (q (w 0x83c591893d1522 0x250c2f0835f0b42 0x7e439a805b00be 0x1c0c37e81c70102) (w 0x2a5457087b70e02 0xb9458081f71572 0x249c0e381f9010a 0x1ede43987ec83ef)) (q (w 0x7e404281f715c9 0x1b8438841f7838e 0xe7c1a985810c3a 0x1d5443687ad0736) (w 0x2a443ca87990eba 0x2b5c2a588f7054e 0x1cc4382894515de 0x21449f80810e6a))) (q (q (w 0x2ec0608009036e 0x97c30b89b7132a 0x17fc0e385791402 0x161a30ec1f903ee) (w 0x1be457589430c0e 0x280439a825f0c3a 0x7e42ff81c70af2 0x161e04281f7127e)) (q (w 0x1b3230ec6390c3d 0x1784294811d15d2 0x21449f866f0922 0x2ec0608009036e) (w 0x15e44db81c7132a 0x24f437f894303f2 0x215441a81f70b0e 0x28d408e83128fdb))))))))) (q (q (q (q (q (q (q (q (w 0x17fc50082e5010a 0x240db86fb0dfe 0x71c4ca80bb0182 0x161c49e8579136e) (w 0x18da189c1f703f2 0x1c4c437863908aa 0x95437085810e52 0xd7c569857b073a)) (q (w 0x21b43d6831311ee 0x1e543cc875d0eaa 0x280404087350e62 0x18544a1893f0bfe) (w 0x2bbc4a280850dfe 0x30400481b70df6 0x26dc0e389950176 0x7e42c3893d0af2))) (q (q (w 0x11c4323408583ee 0x21b43fd87130b22 0x1d143ae87591056 0xe743be87a90f62) (w 0x1afc2d681410496 0x27f42bd88af0dca 0xc6c18b89091536 0xbd41788257061a)) (q (w 0x1cd439887ed010a 0x225c2ff8a010102 0x251437f8943016a 0x240db86fb15de) (w 0x71c4ca80bb0182 0x161c49e8579136e 0x2802042c1f703f2 0x7e40e385ff1602)))) (q (q (q (w 0x504457430d83ee 0xd7c4fe839d0af7 0xc4c18b88f71212 0x1d4c3cb87ab05e2) (w 0x250c577830d010a 0x161c49e86ff0df6 0x2d40048897036e 0x28044ca80bb0182)) (q (w 0x7dc2bc85ff136e 0x1cd40fc81c70102 0x71e1848304810b 0x26ca0fbc4b10bc1) (w 0x1bc439441f98182 0x23b418b889c861b 0x160617283190627 0xe7a189c88d0625))) (q (q (w 0xed4489458784aa 0x30401382148b23 0x15162a285e08c8f 0x140a398c8711041) (w 0x184108445d88ba 0x1d4e2b6843c8e8b 0x13ea3aac0c509fd 0x6dc10a475988a6)) (q (w 0x1e5612883508ebb 0x1acc35b82930cb9 0x1eb64ae82ee8f53 0x244a3f6c47d0879) (w 0x181c48648358df6 0x214c33348559216 0x21c615f830690a7 0x1a9a476c9e70cd9))))) (q (q (q (q (w 0x314281497192e2 0x456d87ca932b 0x272c21647cb886a 0xd541ae8adc9367) (w 0x10b414783d0936f 0x29c10849fb885e 0x28d62b7872493fb 0x22c23d6c7ad0741)) (q (w 0x12ac2ee4a9184be 0x12c427d4a958bde 0x1d2e3a5824a9573 0x1c4243bc8770ee1) (w 0x21f24bdc73712f6 0x1cdc2e48acd94a2 0xc41dd817095a7 0x1c0438186128063))) (q (q (w 0x124c24d87ca8777 0x176403184ba8937 0x28540ff4ad78bb6 0x1b5c37b4adb873a) (w 0xf7436646d78712 0xd1435a4ae18cde 0x2ba632686b895cb 0x2bae0ce840d03f5)) (q (w 0x200a577c23b0859 0x6742e68aeb10ee 0x14d429587ca9007 0x2c0631c86b890ef) (w 0xee421287130612 0x20e442688068773 0x20e624c866f0b92 0x7ea426c38907d5)))) (q (q (q (w 0x2282588c40d0316 0xc1a443c8870436 0x16c27f45258a4a 0x1a4433c4b3580c6) (w 0x8cc1094b3d894e 0x2d060d48210967f 0x1fea4d4c9a90739 0x2d0e1ce8a0b9416)) (q (w 0xe725a2c77903f5 0x283c0ff4b47942a 0x28440fd4b498b1e 0x10c2508c411029a) (w 0x220c3fd4b4b8686 0x1de457548838e6e 0x21f643e87368ef3 0x83a3eac7d50869))) (q (q (w 0x204c3fd4b4d842e 0x2d3e3ad88848ff7 0x1eca5a8c73707ca 0xed44d447b38f92) (w 0x9427d4b538282 0xa42814b5589fe 0x6c0bd4b57842a 0x10aa5acc1550426)) (q (w 0x1ecc1d04b5b868a 0x13ec5aa846896bb 0x2d86348843c96bf 0x187a5b1c14d03f5) (w 0x1f3c21a4b658c76 0x2d9e37587248f9f 0x2da614e84910cf9 0x17325b5c19d07c9)))))) (q (q (q (q (q (w 0x1f4c21a4b6d833a 0x1a1e16b86868fa7 0x187c312827b0c95 0x2026409880896df) (w 0x1cda5b8c1c10bc1 0x5341ce4b4f969e 0x15de096857696e7 0x19ec33c80650971)) (q (w 0x2d3e5a783e096eb 0x2082467c411119d 0x2b342e5482194d2 0x111c2744a698e6e) (w 0x2dde32686b2959b 0x2de6107805b0425 0x10925bdc09103f9 0x10541894b7d875a))) (q (q (w 0x25ce39c89728627 0x2baa545c4551515 0x2e44384aeb8bfa 0x270e20289c296ff) (w 0x2d8a57fc0bb15fd 0x166c2cc4b638822 0x166e2088ada8b33 0x23a6c74d0001)) (q (w 0x1d0c000474f8e9e 0x1d1e3a380008e87 0x92a000c7490001 0x1df412547498ef6) (w 0x1df63bf824a8ef7 0x92a3bfc7810495 0x1f3421a424b8f06 0x10d63e884348f03)))) (q (q (q (w 0x1cda265c7df0995 0x220439b4783910a 0x1dae409876a8e6f 0x1db23b3c7c90ecd) (w 0x21cc40a476d8f92 0x1e1e43987868f93 0x21823c7c8730f1d 0x21d43a147cd90ea)) (q (w 0x1dee43a877a8e87 0x218a3c0c8750f01 0x21ac3a347d190d6 0x1df6435877c8e8f) (w 0x205a3e7c86b0f9d 0x211441647df908a 0x642280009027 0x10d23bfc8450efd))) (q (q (w 0x20443ec4435908a 0x1d36408874c8fb3 0x1d3a3e9c8110fa5 0x15a436b474f8f82) (w 0x139626b84e48daf 0x200a3e0c60116c5 0x16a43e948038bfa 0x10fc27d48118b56)) (q (w 0x16540fa84f0902b 0x29443fb87e70b9e 0x205e43e887f0e6e 0x2b32416c02b0011) (w 0x29443f148458932 0x218e1fc842090c3 0x25fa435c4db0d6d 0xb1a320c6410c86))))) (q (q (q (q (w 0x46c1f6487380c2 0x22064bb87c290eb 0x163a3d3c74d0f4d 0x2d7a442c7111426) (w 0x1a543d44acd894a 0x13ec02f84bc95b7 0x69c1f64b638a02 0x2e0e01482129703)) (q (w 0x2e1622484410f95 0xb1a5c3c84b0d4d 0x22042124b8980ba 0x2e363a787f09717) (w 0x10aa5c7c0050391 0x2a943f24b918746 0x172c529858e9727 0x2e5629985ad027a))) (q (q (w 0x10b2442c1411109 0x20244124b978746 0x1264223861f0b92 0xefc1e282529733) (w 0xc23485009737 0x2e7e25e8b9d80be 0x1a0433c4ba196be 0x2e961848b909747)) (q (w 0x22125d3c0230011 0x110424d4885876a 0x20ba5d4c4490883 0x87c5a44bab8fa6) (w 0x20c25d6c5ad027a 0x1a2c5ba4baf8e9e 0x199c4f387f89763 0x126422386070b1a)))) (q (q (q (w 0x2b41094bb38a66 0x2ede09a8212976b 0x17625dcc6f10e49 0x20125ddc5290922) (w 0x18e43594bbd954a 0x2f062678678977f 0x10f2569c49915a5 0x1cac5e1c5f30bea)) (q (w 0x2f1e3a88842978b 0x10ba51ac56d1469 0x18243644bc98692 0x11fc23d86b29797) (w 0x1adc24286b4979b 0x2f461a486b8979f 0x1c3438983810dcd 0x1a2c34a8ad68e1b))) (q (q (w 0x131c26184e897a7 0x2f5e26884ba97ab 0x2f6634684ab0cf1 0x1a1a5edc4d301dd) (w 0x18ec35086a90992 0x132426186668d0f 0x2f763a888308993 0xfb2577c9f115dd)) (q (w 0x1a043924bdf8baa 0x2efe5df861e97c3 0x274a5f1c1b307d9 0xfba5f2c4830912) (w 0x46c2a74be7835e 0x111c2c64be98bba 0x21d608e887497d7 0xb6c4394bed8a9e))))))) (q (q (q (q (q (q (w 0x12ec2ee4bef87da 0x153c003811b17e3 0x42c0994bf395ae 0x25ea5fac1810306) (w 0x1d444344bf78f1a 0x2a9e1848aa697f3 0xaba5fdc3490861 0x8423c8c77d0f22)) (q (w 0x1a543924bfd8102 0x14a4248885297ff 0x1652429c5db0bba 0x19e2600c537028a) (w 0x194c21e4c038d1a 0x16dc2d9843c980b 0x16fc2de843c980f 0x15b426a88909813))) (q (q (w 0x2fa65f485d89123 0x1ca2605c1ad0bb5 0x2a943634c0d8de6 0xfdc3a44c0f90fe) (w 0x2fae2998bea9823 0x2faa609c185041d 0xd0435d48839106 0x305e26a843c982b)) (q (w 0x1c9a60cc07501d9 0x1a545b34c1b8d2e 0x30762a0886f087a 0x205260fc7c90e91) (w 0x2d410848158922 0x308e2528be89843 0x1142612c4a70879 0xb741614c278866)))) (q (q (q (w 0xc9c3bd87a09853 0x1b341be86e8864f 0x1a4c39347a18d8e 0x15cc2b4898c9857) (w 0x26b604089ac931b 0x308a616c30d0879 0x2ee421e4c238876 0x7c0bf4bb990de)) (q (w 0x13fa617c4690052 0x28d42e04c3180ba 0x1f82619c68b17ca 0x1cb24c6c98d10de) (w 0x129c6014c358dae 0x30de094811e9807 0x17da61cc7810fad 0xc8c3a84c3b8872))) (q (q (w 0x96c3104c3d863e 0x5340ff46438c86 0x310624884fe987f 0x1d4a621c23d0859) (w 0xcf44f84c45899e 0x13fa623c42d085e 0x6fc2f04c49896a 0x129c4b34c4b8a96)) (q (w 0x313625384fa92cf 0x1d62587c513161d 0x129c5af47598a2e 0x28d421e4c4f886e) (w 0x842628c68b17ca 0x2baa629c50300c6 0x8c42174aeb829a 0x2b963288ae498ab))))) (q (q (q (q (w 0x2b0a4c2c9850e25 0x11842814ac3887e 0x31662a185da98af 0x302a62dc2ab0cdd) (w 0x1a543954c0b8a96 0x317e143826e98bb 0x1a6a630c4d70879 0x14cc2c74c638876)) (q (w 0x319e299858c98cb 0x2d22634c9c107d9 0x16525a4c13d0a66 0xf8a635c5c914a6) (w 0x2f945b149e993d2 0x166a636c43708fa 0x1bbc3944c6f8276 0x31ce377872698e3))) (q (q (w 0xf8a63ac7e91075 0x136c3594c778eb6 0x159456b4c79887a 0x4742a74c7b887a) (w 0x31fe3a6886698fb 0x1a54392871d0d65 0x320e1c6842c9903 0x84a642c2df0e4d)) (q (w 0xa743344c87816a 0x322e0c985ca9913 0x1c3a646c235119d 0x1e3c1584c8f9442) (w 0xaf41f94c918e92 0x325603080089927 0x1d3a64bc2c107e5 0x1d2264cc1950332)))) (q (q (q (w 0x1d3264dc30b0622 0x92a64ec1970336 0x25a264fc30b0622 0x6f42f04969894e) (w 0x328e0d983ee9943 0x317e01182fb18bd 0xfba652c0af0609 0x1ac41824ca7857a)) (q (w 0x2f4281462b8c56 0x32ae2b2854c9953 0x32b62928273060d 0x2956633853314a9) (w 0x1762657c02b060d 0xc02658c5dd0236 0xcec1824cb38592 0x15b42b285da996b))) (q (q (w 0x32e60628500996f 0x32ee30886df0e09 0x140c65ec4cd0979 0xda41f54cbf9972) (w 0x330e2f187289983 0x19fc33d84d10971 0x17c40d9881c998b 0x331e19d8a88903b)) (q (w 0xd0c664c3c30861 0x33361de842c9997 0xfb2667c33d085d 0x133c3f6436d86da) (w 0x7923f6c4ff0a02 0x2dc1824cd18356 0x335631a827299a7 0x335e0f3810d03d5)))))) (q (q (q (q (q (w 0x336601485a302c1 0x10c266dc28d04e5 0x4641f54cdd846e 0x115421e4cdf87de) (w 0x1bda671c9f319c3 0x2efa368c6d10ad2 0x2c42804bbf9302 0x21bc2ed4ce588be)) (q (w 0x33a61af86c899cf 0x1f72675c51709f5 0x1a0451a4ced8efa 0x840044cef8cce) (w 0x2a0a679c11519e3 0xbc267ac24d065e 0x56c3ae4cf78f3e 0x282650484248ebb))) (q (q (w 0x2267cc15d0011 0x159c60b4cfb822a 0x33f623d85e10bba 0x293a65eccbd0a01) (w 0xb4456e4a4f82b6 0x340615d83ee99ff 0x2822681c339048d 0x2ec6294a09875a)) (q (w 0x341635c894098a7 0x225a683c2a7127d 0xc6418b89410a36 0x342e68388f69a13) (w 0x19e2686c5f11185 0x19b2614c67f1852 0x56c1074d0f9332 0x344e21f86249a23)))) (q (q (q (w 0x33f62818cfd09fd 0x19fa68ac1bb0421 0x14a43664d178962 0x98412c8adc9a33) (w 0x1c9c26d85f684c3 0xc6c4474d1b8e52 0x347e1af86ca9a3b 0x113a3c7c78f0e91)) (q (w 0x13542934c399872 0x348e57186ca9a43 0xe6a692c79f05dd 0xc645be4d2786be) (w 0x34a619f842a96fb 0x1b32695cae7103d 0x2b9c571866f153e 0x34b6148817e953f))) (q (q (w 0x1782697c71d0e49 0x45c10a4d318a9e 0x17c42ee4d33836e 0x177269bc1a91a6b) (w 0x2dc65b8854f0ace 0x24f269cc5670a9d 0x5540044d3b84be 0x161622b85849a7b)) (q (w 0x34fe21e854119cd 0x10e42f5859d19cd 0x350604082148b3b 0x2c026a1c51708d1) (w 0x30454b4b018a0a 0x351e30386689a8b 0x11a26a4c607126d 0x11f42344d4b88fe))))) (q (q (q (q (w 0x1a40358adc9a9b 0x1ae30386c880d3 0x19fa6a7c6530d65 0x222a6a8c67b09a2) (w 0x224a6a9c0930142 0x354e6a988d5011e 0x23a26aac44709dd 0x28454348e9880a)) (q (w 0x35660a6858e9aaf 0x23c446a818b1179 0x23840c588c89ab7 0x1a3c33d48c991fa) (w 0x3dc4df89088d1f 0x5342cd4d5d842e 0x215e42b87828b37 0x357e48180a111a5))) (q (q (w 0xab46b0c74d0f25 0x358e05f8212855b 0x6dc5184d6582aa 0xc0402d8ba69acf) (w 0x337c1598ba78606 0x35a615983ef0566 0x35ae1e183bd04a6 0x35ac217840f1919)) (q (w 0x8d42058a2c991b 0x2796646841113ca 0x1c9a467c40f119d 0x337c1f583730da6) (w 0x239c12982db05be 0xf0c1de89e50816 0xfbc66f8ba691cf 0x26d620289b493cb)))) (q (q (q (w 0x28b62e985670aa1 0x1cac39385730ded 0x35ae1598252991b 0x8526b6c8e71369) (w 0x26926b7c151036a 0x6e40044d718172 0x35d608e85e09ae7 0xc026bbc40b11dd)) (q (w 0x2ed26bcc28f0512 0xa3c6b54d7b8466 0x24226bec307060a 0x159c2a648e791ce) (w 0x2c1658286f69aff 0x19ea6c0c9cd05ba 0x361615a8d838d26 0xfba6c3c0bf0429))) (q (q (w 0x10144734d898566 0x362e1c283ea91cf 0x3636147828905fd 0x35da6c7ca3f11ed) (w 0x1a2c35a4d77880a 0x364e40d860a9b23 0x34426cac49909d1 0x102c47b4d978346)) (q (w 0x366e03082c89b33 0x8440ad815d1ae5 0x34426b9cd990426 0x35c46b94d11836a) (w 0xf3a6b9cd991a22 0x367e4738d9d8dfa 0x35cc6cf8237112d 0x36860ae8d869b3f)))))))) (q (q (q (q (q (q (q (w 0x242a38aad0eb9 0xaf415d81bd1b42 0x14142868d048ebb 0x19bc41d87e909da) (w 0x181c48c89330932 0x24f404089430e6a 0xf4414b893f0e06 0xa746cf88e70dfa)) (q (w 0x3146cc875d057a 0x2b141f689c105f2 0x3684004815b042a 0x91a556cd990576) (w 0x34166cf80cb11ce 0x1cd44048cc30b99 0x367e30389429987 0x330c41d866f127a))) (q (q (w 0x24cc38187010932 0x32fc1c6893f1232 0xc14144802b07a2 0xaec14e88e70dfa) (w 0x246cc875d057a 0x8140da8d05084e 0x366415d8aad030a 0x2ab41188d9c955b)) (q (w 0x34444d24aad91ce 0x33e410949a58576 0xaec5568d11134a 0x362c1e549a59b32) (w 0x36644d28d711b1a 0x8141f743cb91ce 0x35cc1e584270606 0x337a1e5cd99134a)))) (q (q (q (w 0xf2e1e58d99134a 0x852473c37307d9 0xfba4d2ccfb0192 0x2b1447342b7856e) (w 0x2ab620788ea91cf 0x1741f743cb8796 0xfca661c1b90422 0x33cc1f64cf986e6)) (q (w 0xb6c1294cf38422 0x1c9a6b9c28f1a0b 0x1c644e64d8d8dd6 0x33ce6618cf29b3b) (w 0xdc0c0857102f1 0x136c34d403782aa 0x1ca439382bd0ae3 0x36961c68d8b1b47))) (q (q (w 0x10b419c832b146e 0x3594453842f1b4f 0x10b26d4caad080a 0x26d420888a31ada) (w 0x5e26d4cda91adb 0x6e41084dab8522 0xd9c1f44dad8012 0x36be0da83ec87d3)) (q (w 0x6d46d78cfb041d 0x35b455680b90012 0x4541f64daf9b52 0x35b2105c1b50416) (w 0x82c6d78da91b5a 0x8426b6cd6d1b5e 0x69c6d4caad1ae2 0x10bc17c83ee9b5b))))) (q (q (q (q (w 0x36c615e8cc49b5f 0x267c6d9c0270425 0x36de6c5842c9b6b 0x28da6dcc2bd0cfd) (w 0x2fc6da4db79b6e 0x36dc17f4db58012 0x1bfc65d4db7817e 0x2ab46da893e9b77)) (q (w 0x35a6dacda90372 0x19b407e806909ce 0x5bc01885930b1e 0x1d9c3b687f31526) (w 0x2c6c3538851108e 0x245c112850d0b5a 0x225449c893b124a 0x143441948c19182))) (q (q (w 0x1a04419c7330932 0xc244a089190e4e 0x230444b8aad0672 0x9c65f8db7053a) (w 0x1ccc10981350052 0x6e46d68d6d0e6a 0x36d43308da9037a 0xcdc18480bf0016)) (q (w 0xf2c1d183770672 0x10b41c6832b1736 0x10bc5568a49146e 0x36a40dc80091492) (w 0x2aaa105c20b0e6b 0x2ab2460c0071566 0x82c39a81b51b5e 0x104446d420b9492)))) (q (q (q (w 0x82c21789b48e6b 0x2ace1e284309527 0x15c639385710e51 0x36942164b1b871a) (w 0x1c042e98d7e9adb 0x369c55645d38dbe 0x3292105c20b136a 0x241298da584ce)) (q (w 0x226d3c2b30576 0x369c18180af0152 0x82e1058a929b4f 0x2a4e01080270609) (w 0x36a619a832f04a5 0x1a3a60bc573182d 0x6c42ee4dad856a 0x10ec2914daf896e))) (q (q (w 0xc1402e82c89b6b 0xa3c144824d1af2 0x36f631d86a29b6f 0xf40bd4dbf8632) (w 0x370e345872a9b83 0x305e3938c170e55 0x1c9a326c64d0d69 0xf142154dc58de6)) (q (w 0x372604288809b8f 0x1c926e5c68b0e4d 0x146c1204dcd8de6 0x374624c85cc9b9f) (w 0x176a6e9c51f0879 0xa9c3344dd58366 0x37664f082f29baf 0x72a442c5ad1109)))))) (q (q (q (q (q (w 0x12c427f4ddb80c6 0x181c4c187369bbb 0x377e2998c6a9307 0x378648085ad1149) (w 0x22ba6f1c4850cbd 0x249c6f2c9450b5a 0x37a6195842a9bcf 0x271a6f5c05d0601)) (q (w 0x37ac18249c7857e 0x15426e807a9bd7 0x37b60f281eb0e56 0x37be1a2833f04a5) (w 0xa36149828d0609 0x37c621b84bd12b1 0x37ce21b85f116c5 0x33ea6fac36707d9))) (q (q (w 0x37de1f683ef0576 0x6024dfc9bf11b5 0x4ac0c14df9826a 0x37f637a843c9bf7) (w 0x37fe60483c11bf5 0x1974244848d0305 0x139616f84e49c03 0x26d2516c11b1459)) (q (w 0x26fc4844a45948a 0x380e11d8ccc937f 0x3352665c23f1995 0x17f45b64cd58056) (w 0x381628b8d4e96db 0x31926acc6011ab1 0x5546bd4c658bf2 0x21162fd88449af7)))) (q (q (q (w 0x26e25bdc60316f5 0x17ec5f549b98bfa 0x30063008c0097d7 0x30fa636c48318d9) (w 0x1ce46df4c3f8c02 0x2e562fc8b949b7f 0x1fb2441c5fb1105 0x10145be47ed8ada)) (q (w 0x35b61288d6c96fb 0x230201bc24f006d 0x1ce44c348c1836e 0x20e62fd8838930f) (w 0x2eb2566c4371599 0x17e46354bad8c02 0x381e2f589ba98d7 0x28222fec5fd1691))) (q (q (w 0x17fc5cc4a09880a 0x205e30188169693 0x58a1dcc73b0771 0x26e20afc15f000a) (w 0x17e46334163881a 0x26e62088c3e881b 0x2df25ccc8910fd9 0x1401b4b7d8e7a)) (q (w 0x2b4e2fd8ad2806f 0x32fa52ac5f914a9 0x17e46ef4c3f818a 0x2ece2ff8bb298cf) (w 0x57a343c7390d0d 0x29265fc237047e 0x184a052c7470ec6 0x10aa318c6310db6))))) (q (q (q (q (w 0x1b4c560476387a6 0x18c2ea84bc9583 0x382630386209bbf 0x33f25c7c003171d) (w 0x2adc57f4e0b8962 0xac3168cda95ff 0x383616e82c88c5b 0x3832707c67500ca)) (q (w 0x188a706c3011bd6 0x9541824e11888e 0x1a2c35b4e138102 0x1d546a189949c2b) (w 0x385e6f884689a87 0x2e9a70cc06512a5 0x6941084e1b80c2 0x36e03480da9c3b))) (q (q (w 0x19ec33c80650585 0x23604680d89c3f 0x192206cc2310859 0x3042c24e2197ba) (w 0x225c28689189c47 0x389e05e80089c4b 0x30c57e4e298186 0x38b610b842c9c57)) (q (w 0x149c717c4b112b1 0x38ce4608d709c63 0x38d600184b512a5 0x249a71bc4b319f9) (w 0x38e64a1893318ca 0x19ba71dc4990b9d 0xaf44f24e3d8932 0x137626e807c9c7f)))) (q (q (q (w 0x2e564a28b951265 0x1caa720c87307d9 0x2c1460d4e438d2e 0x1e41714e458d2e) (w 0x1efe3bf87be9c8f 0x39262b585690721 0x262e061898b0a05 0xf14725c3310855)) (q (w 0xfbc03181c29c9b 0x18ec3874e4f99be 0x6fc6ba83ec9ca3 0x315e0618c569aeb) (w 0x94a729c1b30bb9 0xcec1814e558686 0x396605783069caf 0x1ca272dc2511635))) (q (q (w 0x319272ec6d7145a 0x318c37b4e5f8b5a 0x393a631c571191a 0xb7c6464e618baa) (w 0x399618d888a9cc7 0x17825a4c5331691 0x6fc5d34e678922 0x39ae22388d49cd3)) (q (w 0xed42d6814112f1 0x39b61af839c92f3 0x39be4d387e909e1 0x246a738c2b319bd) (w 0x156c61c4e7384be 0x39d660b86b69873 0x94a5a4c6071691 0x39de1ba812f0722))))))) (q (q (q (q (q (q (w 0x343e1538d0f1379 0x97c333899905e5 0x23fc47c86071cf3 0x24fc24880811a1e) (w 0x44408585e1042a 0x42e0db840f0722 0x23e4303840f1cf1 0x102c6874e7991fe)) (q (w 0x124473cce791a1f 0x8542f0893f0102 0x6dc0858115023a 0x15b44758e7704a6) (w 0x1c0328d308217 0x42c56c81bd058e 0x42e2b685f70482 0x7fc334814d0b15))) (q (q (w 0x1e5c3ce8ae70eee 0x2292698c08505e2 0x23fc47a88f30bfa 0x34c414e82a707de) (w 0x236c4758d53127e 0x17c40eb8df30e6a 0x10f423e810b01b2 0x169c60487290ada)) (q (w 0x1c8437d86f90dfa 0x1a2c34a84e50d5a 0x10b410b87270d02 0xc245ad8a4d0e0e) (w 0x42e215833f0692 0x181c6eb836f0d91 0x165c177436f86be 0x1bcc12945978d92)))) (q (q (q (w 0x10ac19f8b5b0216 0xe842c486cc8217 0x30243904b5b8c4a 0x37ce66c85029a63) (w 0x39de48c84991265 0x94a73dc51d0879 0x42c1e283bf0d2e 0x42e08587190e4e)) (q (w 0x97c6eb8b270735 0x2c9e1af840f0c0e 0x192c262855b1755 0x1b3436484710502) (w 0xbbc31086250cde 0x27d430382a7164e 0x2b8c3d789e71302 0x97c1af839b0f56))) (q (q (w 0x2142cd4bab881e 0x391e1658e468b37 0x22ae0a6813b1155 0xc0a693c40b1a4d) (w 0x39f600180230592 0x4f44794e7f84e6 0x349a740c8a511a2 0xa9c12f82ef12ba)) (q (w 0x250c47b893f127a 0x97c540495d881e 0x23e4468813b011e 0x13b2741c8a5111e) (w 0x19b2742c2f113c2 0x1e0a743c6810922 0x97c4a54d259a4a 0x3a2e28d86b89d13))))) (q (q (q (q (w 0x33fa746c14d073d 0x3a3e17982ef0096 0x10ba748c3a30851 0x102c5a74e93846e) (w 0x360e15c8d82969f 0xe8274ac3190845 0x13c1574e9786ba 0x3a6620583df07c2)) (q (w 0x3a6e13c83810495 0x297a74ec1531619 0x2144d34e9f8de6 0x3a860508918934f) (w 0x347a751c7fb1c71 0x2c3c4e94d1f8a66 0x3a9e2f887289d4b 0x13b42238499128d))) (q (q (w 0x22344874ea989de 0x97c4a345818b02 0xd32446c2f3137a 0xd3607980ef0522) (w 0x10ba5c5c3af1715 0xf241294eab866e 0x2cc72b4ead8782 0x27a64f485cc9d5f)) (q (w 0x328a758c2670609 0x2144bb4eb3857a 0x33ce679820e92ef 0x12c1584eb5834e) (w 0x3ae625b867e9d6f 0x3ade1778eb705e5 0x9926fac1ab1be9 0xea43a84ebb802a)))) (q (q (q (w 0x6ac0044ebd8766 0x28c60d18a309d7f 0x842620c0811881 0x9b40044ec18166) (w 0x3b164f386689d87 0x1f52763c4b11961 0x30c5834ec99d7a 0x3b360d289fc9d97)) (q (w 0x13fa767c4b116a9 0x6644984ed18966 0x31de63b87829da7 0x10ba76ac4a70cf9) (w 0xf0c1294ed78672 0x3b6e11d842e9db3 0x3b6e76d8e03146d 0x1ae276ec25505fd))) (q (q (w 0x9544e14edf88f6 0x3b8e0a489309dc3 0x3642772c3851499 0x2f3c5e14ee78ca2) (w 0x592774c6970e56 0x2c3c35c4eeb824e 0x156e2ad86e89ddb 0x21f2777c7870e91)) (q (w 0x102c4bb4ef1810a 0x1e0e04287829de7 0x2277acdc90841 0x37242124ef78346) (w 0x21e277cc3091b93 0x2c7a77dc3f90816 0x2145a74b1f8816 0x2d3e1af8b4e9dfb)))))) (q (q (q (q (q (w 0x13fa77fc3fd0e91 0x1ca2690c9591a42 0x36446db4f01871a 0x3c042154f03852e) (w 0x332611a8cc89e0b 0x39d2728c7391ca1 0x11c43254f07979e 0x10f2784c6210c4a)) (q (w 0x3c2e35b8a8909b6 0x3a2a674c6e119d1 0x1b845e54f0d8692 0xecc12b839a9797) (w 0xbd40fa83a09e1f 0x3b4e0ca8ed29e23 0x50c7714f138e92 0x97412b89b69dc7))) (q (q (w 0x10b278ac29f054a 0xa9c42b4f17877e 0x1bc458748578816 0x1b242ad86cc9e33) (w 0x1f2443486090ab7 0x36278dc7490ea2 0x21bc3944f1d8746 0x26c04a874c9e3f)) (q (w 0x3c8e14f82ee9e43 0x1a9c35184770c91 0x235a324c2d505b2 0x15b47854f259156) (w 0x1b7c08d85d29e17 0x3c9e77187488ba7 0x33f2794c9ab05e1 0x3cae33f8b2d00c2)))) (q (q (q (w 0x3cb616d82df0cf9 0x1adc35c86991809 0x301628e8dd28d33 0xa9c1ef46998d32) (w 0x3cbe1a082529ba7 0x1c9a781c3351e05 0x181c3664f31871a 0x32ce6f58cb29e67)) (q (w 0x24ba79ac5e30e5d 0x157c3734f378a3e 0x1a22373c70f0e26 0x13143444bc7978e) (w 0x193c28f86b89e73 0x3cf65e1830c9e77 0x15c279fc8690ab5 0x3cdc5e24f418de6))) (q (q (w 0x21f4573866e978b 0x20c4784487d8c0e 0x3d1605081629e87 0xd92620cc410cd9) (w 0x14cc36547a78f4e 0x2f9e15d8be69e8f 0xbd27a4c6511d15 0xfba4d5c1ff1356)) (q (w 0x30c1824f4b85ba 0x3d3e18288ea9e9b 0xc24040825505d6 0x1e9e08287a69ea3) (w 0x1f027a9c3210849 0x100a5a3c14d168e 0x111c58b44038f7e 0x3d561d287488f7f))))) (q (q (q (q (w 0xc1a72cc2bd1cb1 0x26c64e4f578186 0x19541a386b89eb3 0xcb41814f5b8a36) (w 0x229a7afc2b31ebb 0x228a2c8cb090b22 0x229e2bc88ab0282 0x21e2347c2b90d1d)) (q (w 0x2b8c7a348ab8632 0x3b563488ed49e8f 0x2d865b08c250cf1 0x30965e18c5d0879) (w 0x114250cc25f1431 0xb1c66f4f618fae 0x260a7b1c373000e 0xfaa7b2c25f088e))) (q (q (w 0xebc44f4e419c82 0x19433a82c69ecf 0x1cac36b8f4b0bbe 0x17c40d9872907da) (w 0x2e1c3ba46d79946 0x3d2e32b86b8970f 0x2f5e032867517ad 0x20fa7b4c3191abd)) (q (w 0x37646aa4f6b9262 0x1a546974dd984be 0x3db60a689249a5f 0x3afa228c46f08a1) (w 0x1d40f34f6f835e 0xc00281c29ee3 0x3dce1c482528387 0x137e26f8cd71bb5)))) (q (q (q (w 0x376e2f6812d03c5 0xbd27bac12b03c9 0x4ac0be479b8f36 0x1cec18c8b8a9eef) (w 0x3d261a38f489ef3 0x195e1a386571d15 0xe827bdc6811919 0x1bc0774ad195a2)) (q (w 0x22ae39e88aa9efb 0x384226fc4df03cd 0xda41f64e1184be 0x1a2c2428c169eff) (w 0x23327c0cd911c2a 0xebc4914f83875e 0x3e1e2f8872a9f0b 0x3e261af85330d99))) (q (q (w 0x3e2e184808101e5 0x3e360cf81a10e99 0x3e3e1f583530741 0x2daa7c8c52d0f95) (w 0x7bc2e54b6b854e 0x10b27c9c53318ca 0xa4c6824f95846a 0x3e6612f8e089f2f)) (q (w 0x38427cdc2551a4d 0x9442b84f9d8c76 0x399673288e09f3f 0x3e8647e82a71299) (w 0x3e8e1278251069d 0x23425fdc23f17f5 0x23f27d2c8f10142 0x33a43934d1d9a3a)))))))))) (q (q (q (w 0xa74340897099d3 0x86e10d88c292e3 0x375a7d3c4b70011 0x1bbc2b84fa98c0e) (w 0x1a2c5724fab84a2 0x24ec0ce890095cb 0x3ebe19e8e929f5b 0x3ec648b80931129)) (q (w 0x7840f385750261 0x3ece2588c288263 0x39122fec08f0bf9 0x1a2c70f4e4584a2) (w 0x3ede5968e349f6b 0x37541f6859d18f9 0x223a63ec1b30be2 0x7ec0478895033a))) (q (q (w 0x67448b4dd583fe 0x7fc0fd80a11f4a 0x32142b84fa5881e 0x3ee631d8984990b) (w 0x3eee3498b051855 0xd3a7dec30f0495 0x181c4294fbf85be 0x2a140c588cb118e)) (w 0x853830a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(24,693282995252667918627511648273),(27,55616823422433217888854151),(43,6494024117452704669832),(52,15717511525130361974661126),(53,13651113095330943262770),(66,95),(69,1058448728581857422),(70,673463562802440916150167601159),(82,23575750664013640577925126),(108,106115221414045),(109,370240508544743051130977787889309097984006),(133,16712081601),(152,54407565547911714012545164),(175,117658348617879),(177,10551947470165694996494),(225,981871590655615111),(226,981886983952629915),(227,96218408665137),(236,121508115734677),(251,1058466323049865370),(252,932333094467477639),(261,12550668351),(269,85764121813009),(293,222104838832168),(304,31131758528153741401669642),(322,1058448728581586990),(326,128104850071694),(330,864777997994369054),(342,17531121683048928624328710),(347,102815948292235),(390,16711909589),(393,1080959577744744497),(403,33851841631294956146851856),(422,4868293345967603203088656224075916),(438,133603213394067),(439,35063092006408789804146735),(476,62480206769714182103696266515259326489),(477,1859799),(485,118209916428351),(487,136352328261784),(489,136351858401432),(500,842272647530365075),(513,2250764014361208225820),(518,12618090910408166268998),(538,220457719136328),(544,225331384385924658206408327174),(552,12027736552154121953286),(558,1040449725315760270),(589,27506161805062804009533446),(612,1630361895557636173),(613,124523344331401877609070604),(622,1067447680156934282),(623,39216688545572550453204164969797755020),(626,130307833077937),(629,788221204657979531),(633,986406529787314318),(658,96218677321870),(674,1094495120404332698),(685,112443752355270242096021554),(696,134156526633132),(699,73752592536779443454320793),(701,10201260055),(704,8855301942176215605295),(706,1085481323139809415),(707,1396207697866981398),(709,65977879126102),(712,136352327991353),(715,2353044269853599608671035514503206),(716,537330963343554408828233695367),(717,3209985697894533160974),(718,14698586266),(745,9003105606939358675099),(766,19109498356585841313412304174930141201),(782,1612416766616289350),(789,8892380109248801398926),(790,15637995687),(792,15235178663),(800,36573880323514957748928556),(801,1612355193965133865),(803,932336942758183047),(804,7464818089662154145019176805572648),(806,1121528814205984944),(811,1085481323140030609),(812,106114684649625),(835,7464226349789387355817909219360840),(839,1085496717980688557),(844,9187564032777598115985),(872,136355885244596),(875,1117013116661907613),(883,931043344366741608341088698420),(901,911162559004888571988586995760),(902,931043344366741608341088960596),(920,3449191),(922,1294399),(923,233105055793214),(927,1089992070465740946),(928,12483190835),(929,216055242899462),(930,770203507882049675),(931,218254266155014),(932,213308745809960),(933,34456525915544702910005266),(934,222652312666118),(935,224851335921670),(936,224853617901608),(937,121510599164104),(938,936862535503962271),(939,8633913987295756763182),(940,1085485721589465289),(941,3547451),(942,8080642281020750913695),(945,1116998822272540824),(946,8633913992245169840270),(947,3547409),(949,3514649),(950,3547417),(951,3383583),(955,3514655),(956,316941063171404971189557518358),(957,216057524879400),(958,218256548134952),(959,220455571390504),(960,216059672625224),(961,28992077886),(962,990912325216264334),(963,3186983),(966,1802357),(967,164380478373928),(968,32038452888361113923944458),(970,8855301946026721869968),(973,38689094494803009225408526),(975,3547439),(976,112443752355270242096283730),(979,34456525915544701768908806),(980,9150670557827942711496),(982,18740195094632746619027478),(985,3547447),(986,1035924132972388494),(987,3187027),(988,35063092006408789468790858),(990,113257751429198),(991,13208332681419566997551),(992,1288077324331507738),(994,14765629643),(995,3547457),(996,3187043),(997,3099395317538511470598),(998,3219829),(999,218258695880776),(1000,3252597),(1001,222656742391880),(1002,224306009833544),(1004,3318087),(1007,3285347),(1008,134156593750236),(1011,3481935),(1012,3514703),(1014,995414828620832910),(1017,3383639),(1019,3449175),(1021,3514711),(1025,27808651491856696322809878),(1028,3514715),(1032,1824024375511933004),(1033,3285353),(1034,114363101438023),(1035,2596373760651725951946609912168479),(1038,133605361148061),(1040,2941263),(1041,134706416214162),(1046,109412615340170),(1049,2292179712603247737977171568050193),(1050,127006478893120),(1052,32342381650910976496230442),(1058,100949254004974105169363023),(1060,8633913987296629211182),(1061,3481969),(1062,134702725243050),(1065,33801262127590279790092939796121739713138521268251),(1066,8634112159971199967296),(1067,38689574254271261716135983),(1072,2842959),(1073,792320313167227029267520159773),(1077,1085489020191482032),(1079,14832853192),(1080,1058442130840731787),(1081,1053937981860438171),(1082,14161502355),(1083,27506272503542194532073478),(1084,38689094508322055652769824),(1085,3383667),(1086,316947410622438425180424880170),(1087,230906032537662),(1088,176480206962750),(1089,316947410474810426097557692478),(1090,38690090862203210962714649),(1091,5756068777307792465944),(1094,747786514374598671367896686606),(1096,14832836817),(1107,86871619854359),(1109,34155622684767196247613472),(1120,8634062628074900676755),(1124,8855274911783164182555),(1127,11678236735),(1139,1089973926577258642),(1140,12886327359),(1142,1914089222441615402),(1172,8053899350),(1175,1085497268072218825),(1176,213856219643910),(1193,8486466158039661658246),(1194,95667176218673),(1195,113813010628689),(1196,113813011112078),(1197,91276186993368266130579473),(1198,73148646198841733774966831),(1199,136354877808745),(1200,8486340029205837258813),(1201,6420237140058287759494),(1202,102816283811987),(1203,1058459725644046478),(1204,1058459725644292241),(1205,3449209),(1206,102260688543771),(1207,119311441690777),(1208,4807354490248677042680364276244494),(1209,13872496542763753201752),(1210,8486484160886587252763),(1211,27717009470),(1212,38690090808156165465489433),(1213,38690090862203211029659704),(1214,3383611),(1215,3099395317540793450536),(1216,3481959),(1217,316947410622438425180156444710),(1218,38690090808160015501213752),(1219,36574286196931022201487422),(1220,15200693644017212915768),(1221,932356185352691847),(1222,8892389109851255070920),(1223,1094495670428688586),(1224,119311240405195),(1225,977397681265098894),(1226,932356186829086879),(1227,116562259992721),(1228,2973999),(1229,3547423),(1230,3514641),(1231,1058448728514674830),(1232,11142297325370270408746),(1233,792320314938127972791786790944),(1234,510085402036187522577743298694),(1235,28723642430),(1236,4722789855323237007382),(1237,1906700021514556485133593624100878),(1238,113813010046991),(1239,8855139778499468304443),(1240,8670739917045080899614),(1241,869296994677686418),(1242,12886196287),(1243,2176945508470663233542),(1244,1288077324331507726),(1245,16309256405),(1246,91277847263391892245962766),(1247,105563720646689),(1248,1094477525801844870),(1249,1396182409300820006),(1250,72846340956976084891861126),(1251,1062978716488294539),(1252,91579599102934788543299598),(1253,102266997989522),(1254,16375980203),(1255,2629947),(1256,88521223381056),(1257,132506923630800),(1258,7490080713748104462364),(1259,132506923581642),(1260,869296444452176025),(1261,968361891486441614),(1262,932341340871843994),(1263,1085473625417785504),(1264,2744623),(1265,3449143),(1266,102816149790890),(1267,3481963),(1268,1906774311216278323433512003518490),(1269,3416379),(1270,86871082655759),(1271,120959232483488),(1272,106115288629401),(1273,120410416455834),(1274,3481903),(1275,72543482209186732198461582),(1276,14765433011),(1277,1116998822540869784),(1278,720663361889640587),(1279,113810124955694),(1280,87420771614766),(1281,120407194820742),(1282,3383607),(1283,1761382),(1284,38688024520591390814707734),(1285,2810167),(1286,1292567181674201110),(1287,2810143),(1288,28413003779752411122622490),(1289,3088727),(1290,2547999),(1291,963857192078991494),(1292,38689426680319770813128718),(1293,2810191),(1294,106114617548960),(1295,120410617757896),(1296,16644571193),(1297,932333094467485835),(1298,932347937941610635),(1299,869293696008708264),(1300,932341891634380959),(1301,213310893555784),(1302,133055739748507),(1303,788217906391629963),(1304,720663362091032723),(1305,842261101920067731),(1306,15839469781),(1307,106114953126063),(1308,869297544769192109),(1309,986391133402873998),(1310,842260551895695494),(1311,102815008776326),(1312,788217356300238987),(1313,842269348257251467),(1314,105562713473087),(1315,1062978718233223343),(1316,1572927),(1317,932341340804694166),(1318,132504104665263),(1319,986406526632845459),(1320,3416411),(1321,2842967),(1322,34760011924706101771681818),(1323,968388282987126926),(1324,1896072624640409638),(1325,2744607),(1326,16644964481),(1327,16644571265),(1328,106114953109664),(1329,106114952986670),(1330,2040035),(1331,132504104575136),(1332,38689094629935189986885658),(1333,990912328639307915),(1334,8486484121853924925523),(1335,8929061886975671803965),(1336,8929206021953145167936),(1337,13208413754460270542886),(1338,128657491845258),(1339,8633787858466026315806),(1340,128650578813027),(1341,130303873360014),(1342,119857236664347),(1343,932347939015483531),(1344,232747236229651964539936358414),(1345,9150670557827942449320),(1346,8486340030308973068315),(1347,38689094494794762149871630),(1348,132505715417264),(1349,8892371093803075444872),(1350,131955691233424),(1351,134702590853272),(1352,1035911480333361176),(1353,96768768532615),(1354,129207314784410),(1355,1040445877024571527),(1356,113810124980367),(1357,10335707187),(1358,792320313167227027617648738321),(1359,1032508187134746197703323435050),(1360,133053457793194),(1361,990912328639144083),(1362,3449203),(1363,132506721296433),(1364,968361341596418201),(1365,8634062630277010899082),(1366,1425471),(1367,7084382987553988771984),(1368,94018982895755),(1369,1121502421899878560),(1370,1035947767102824487),(1371,986406529786822795),(1372,1058466322915647686),(1373,968387732895285383),(1374,65289669010057027776749704),(1375,118208171532426),(1376,136355885252787),(1377,113808983597127),(1378,102816753819802),(1379,968380033428299918),(1380,79167052046361),(1381,101716906614956),(1382,8486488679886492393677),(1383,18740416464568830388387854),(1384,18740195090126397944021006),(1385,38689574245281106435366974),(1386,120409074057375),(1387,8634067138824709456076),(1388,120409073991839),(1389,9150670554527931408584),(1390,1918659564040838266886),(1391,32340684347767820887670790),(1392,7505387856700126030729720984199195),(1393,3416435),(1394,1085496718316282025),(1395,3416427),(1396,1121528813870252208),(1397,10551947485560669732895),(1398,91277847263391892178780174),(1399,106114416091289),(1400,15347970318344586051598),(1401,977373487780929670),(1402,1117021363334103097),(1403,117657945956491),(1404,986394431937814670),(1405,7895922620561037049995),(1406,936862532081139847),(1407,8080606236829025419403),(1408,132502963167313),(1409,1053944579265749130),(1410,1117027414004564148),(1411,8633913992245169733770),(1412,136349642924089),(1413,313095504809186272934324138565507451306119),(1414,968358042658816138),(1415,132505379938511),(1416,86441664356061815668711446),(1417,986403781007851659),(1418,87421510336535),(1419,1612345298024710191),(1420,932333094467453063),(1421,1080992565845991596),(1422,93468824068147),(1423,1414193508939948058),(1424,129207784136843),(1425,136350247673913),(1426,1058466322848465038),(1427,34760602292582298973306927),(1428,1103514963975757970),(1429,8892393606303452627088),(1430,129207784038539),(1431,120958024523918),(1432,96718788480624496822583328),(1433,132506923581610),(1434,114363102093451),(1435,958573),(1436,13873014463318507454520),(1437,1666466560019808306),(1438,129207784562893),(1439,716156463458951310),(1440,986376289995956366),(1441,1544768760807047190),(1442,38689094494794762149904406),(1443,26296424225112393605439514),(1444,284758551638698843234070356047),(1445,869295894494970001),(1446,87421510402081),(1447,4722884448507866341402),(1448,38689094494809606832078874),(1449,38690090763120169191882777),(1450,114363102478471),(1451,7637861861061993545863),(1452,7969714103204348854407),(1453,61484056675248051194533220460723060774),(1454,1950092726867640342),(1455,8486466158589753508040),(1456,1058470171474780360),(1457,8634058125577939419334),(1458,13208413754460270772294),(1459,136905507045596),(1460,129758143275051),(1461,777458686794480180998057615391),(1462,12765561280205473407007),(1463,891425031574052344718489616454),(1464,599229175598864247485581377675),(1465,11437373172956122202143),(1466,8707921672962785788108),(1467,1121528814205984976),(1468,87971601760395),(1469,86441110967250403264249873),(1470,11806425149669288181785),(1471,1058442130840871051),(1472,102816283877533),(1473,896304297448423559),(1474,26297235985448724523532298),(1475,10589007621191241433136),(1476,1053937981860438159),(1477,38690090763108074563960864),(1478,186368428949510),(1479,981886983818403975),(1480,12953452601),(1481,3039567),(1482,614084150185883129589738455065),(1483,12953321529),(1484,121510599188622),(1485,136902151184556),(1486,69521130771167260804972683),(1487,4746653365566915466453483746058440),(1488,579425459663930110651060027592),(1489,129207784521837),(1490,12952477745),(1491,792729753094414482),(1492,27506272508047443628711954),(1493,297140370178357800864439533615),(1494,299607786669183913019509448718),(1495,198463056855046),(1496,8892389113699881304268),(1497,284758853980834210783664201807),(1498,720663361621205127),(1499,87971601694743),(1500,1121526064285843656),(1501,120960976576587),(1502,3039579),(1503,128457260727661745998151750),(1504,1062978719844114637),(1505,14832697501),(1506,1085497268071800977),(1507,4132561606655254822952),(1508,132504104468625),(1509,111838699712602522761609266),(1510,132506990485703),(1511,132506990485680),(1512,1085495067505336465),(1513,8892398117600668303566),(1514,12322848430735546228806),(1515,130305953980587),(1516,1085496717980950733),(1517,62871706699349633019265160),(1518,198465338834984),(1519,995415927796752562),(1520,16376365165),(1521,120409074057373),(1522,132506923507913),(1523,102816082534539),(1524,8929215044004330766538),(1525,103367400792108542938767439),(1526,1089988771796639931),(1527,8633918497494803005611),(1528,70730278001249820706291850),(1529,599233709292125307270466224332),(1530,534854176828936409132123234440),(1531,66495642990274712118476856),(1532,205062408601640),(1533,1085473625417654417),(1534,87971601793039),(1535,134156593627341),(1536,12618090908207934595091),(1537,1085496717980852429),(1538,132505379938449),(1539,136903762043084),(1540,136903761952921),(1541,1094495670428213395),(1542,16711909557),(1543,38689906390261073732845630),(1544,14314966168713455632424),(1545,87971601760283),(1546,8892393620597372199057),(1547,15839404232),(1548,53199119357155448965939336),(1549,16376537261),(1550,9187573055922657452232),(1551,195166803951656),(1552,932333094467485841),(1553,8929215044004330725581),(1554,132505379864733),(1555,12027736546106740891654),(1556,8670987639222433071242),(1557,16376488109),(1558,136903963279560),(1559,569517707961641409315949715604),(1560,936862535503929483),(1561,1117025214511390934),(1562,1117022464725639347),(1563,64383048328715367900954771),(1564,289703964160411537646645993478),(1565,995415378108162204),(1566,1842034374364004401),(1567,70730204160225930347012234),(1568,109415461452963107158966287),(1569,106115221397649),(1570,121510599155912),(1571,106113610752145),(1572,1058460275534053515),(1573,1094495119531794579),(1574,1058460275534569670),(1575,8671005660219488985293),(1576,132506923507916),(1577,932353985255563403),(1578,106114684543133),(1579,1040445326933483655),(1580,990912328840200339),(1581,13355924648406880313355),(1582,16175038669),(1583,11879637135),(1584,130306356682952),(1585,9150675063626861543596),(1586,12618090910408166268950),(1587,34760011924705551143452694),(1588,1094477524124123270),(1589,27808651550416138681237526),(1590,1085487371528036553),(1591,28411823021477616710524942),(1592,16309256373),(1593,16309387445),(1594,2974031),(1595,38689094494810157191872538),(1596,8892375600151817486536),(1597,70730278001255868154872008),(1598,1089991520709730461),(1599,205060126621702),(1600,9187564037178396377293),(1601,134703127896224),(1602,134156526633137),(1603,932333094467453073),(1604,1630397080600928354),(1605,104575551798932480008347677),(1606,136355684122804),(1607,113648177493597207680417896),(1608,32038674276311596202786826),(1609,1058448728716075162),(1610,94018647244934),(1611,1058448728715903115),(1612,1842004685268148230),(1613,1747432393037717551),(1614,1824007878944710662),(1615,1819489987075645487),(1616,986403780672577695),(1617,120409073991837),(1618,792729752825897095),(1619,129205167055002),(1620,932356186829086859),(1621,981904030141407378),(1622,1035924132972314758),(1623,896312544523829383),(1624,120960977551507),(1625,8633913992795529773222),(1626,1085463728604979342),(1627,120411087610010),(1628,936862535235526815),(1629,74962403881183750097879218),(1630,70730204160228680669446282),(1631,963876433935130769),(1632,133603213615274),(1633,102815075917963),(1634,8670987648019868237962),(1635,1085486820698218641),(1636,869291496448450713),(1637,106114214731921),(1638,106115020095641),(1639,106114483224721),(1640,8117409653533988520083),(1641,932341891634348177),(1642,13356040359),(1643,990879889489027212),(1644,109411608748178),(1645,128108541042822),(1646,869295894964723857),(1647,12550750355),(1648,1040448076048335047),(1649,8523382166934332694682),(1650,968388282986668167),(1651,120410617741466),(1652,1666461612217483323),(1653,1085481323207401670),(1654,181972664418344),(1655,13356420107590024577098),(1656,83022926962826),(1657,102815075917978),(1658,9150670557827942441133),(1659,15975159617400802197518),(1660,8929066403773197533330),(1661,98416425255046),(1662,986402131404865678),(1663,18438037404183536125165574),(1664,102816082509963),(1665,72844311567401956903420048),(1666,98967926169768),(1667,128646820257835),(1668,941366125936386095),(1669,128655343083563),(1670,14832853020),(1671,32644945066125572801159182),(1672,968376734960574611),(1673,1612398074918617126),(1674,986376289995833483),(1675,1058470171944542378),(1676,1666447868322136114),(1677,134155050057884),(1678,8855274904080005603375),(1679,13651113095329869389883),(1680,8855432564711244300430),(1681,1878064824006098994),(1682,38689094494803559316799526),(1683,1396179110363332646),(1684,132504104665261),(1685,2974055),(1686,65288783458239153595138196),(1687,9187564044325423358157),(1688,9187577554573475643545),(1689,986404327542382734),(1690,120410080518298),(1691,120410080534685),(1692,1089992620221554834),(1693,15435423783),(1694,716156463526068362),(1695,1094495119666118810),(1696,87421510402063),(1697,596756620066319953411897024646),(1698,1040445877024710791),(1699,13355960682703672369194),(1700,8634058074443668545626),(1701,1049465171377447046),(1702,1035947225669755014),(1703,1121528814205796553),(1704,129207784546474),(1705,927828394320977935),(1706,100949106390486919353589774),(1707,316941062728683106823458512918),(1708,1540279456911474719),(1709,7600896314770914394139),(1710,62871226962395530910769183),(1711,7600923336362504347663),(1712,164378196393990),(1713,788217906391597191),(1714,788217906391621767),(1715,986376289995923603),(1716,102816149790893),(1717,842272098110234792),(1718,8855306452925152616608),(1719,842260551761551502),(1720,96217938935951),(1721,101716906614955),(1722,120410080764051),(1723,12886425663),(1724,101716571013289),(1725,87421443252359),(1726,6899915548466227757198),(1727,995415378779332754),(1728,1117025760575856811),(1729,129207784399021),(1730,129207784300717),(1731,788217356300238983),(1732,102816082665626),(1733,102816753819818),(1734,16712098028),(1735,87421577379898),(1736,132506923630768),(1737,224308023312483),(1738,100949253964441708053258310),(1739,968361891486474387),(1740,1523775),(1741,1053944578930204827),(1742,136901614215339),(1743,133048088453219),(1744,968370137823658119),(1745,9003092074696912765099),(1746,792729753027223687),(1747,6899893028269067485329),(1748,132503232192687),(1749,55617118610871343442477204),(1750,1085496717980590253),(1751,1058466873409249419),(1752,71032730812578761746538634),(1753,752189109372567687),(1754,959381633421082768),(1755,1053944579802652841),(1756,1058470170803527855),(1757,74962403921718345767469234),(1758,111225898316026438285582384),(1759,111225640025577860217970735),(1760,65289410570967669760229521),(1761,16175161564),(1762,16712040629),(1763,136902151110825),(1764,4722659250934043246624),(1765,16376537323),(1766,136905037152437),(1767,72845492303137862524829848),(1768,104576031423286146071388186),(1769,94904624722236330264117295),(1770,47524322875161557932398246693529968662),(1771,13355929156955920621615),(1772,2089320948200596116646684640272398),(1773,66196547657538609962229900),(1774,1058466322915647630),(1775,1053963822531436699),(1776,9150422813659485626426),(1777,1117024664621293736),(1778,136349643120727),(1779,136353804386393),(1780,106115221545133),(1781,96768768655499),(1782,8117342099539577962640),(1783,132504104632497),(1784,8634058125027780444298),(1785,7637861857213501554830),(1786,102816485187731),(1787,842269347921715334),(1788,7969822190145161461783),(1789,65288783476248604570755208),(1790,134703866249397),(1791,75263159357832243644145800),(1792,614088687900872197106937569428),(1793,106115020071065),(1794,1121528814205788361),(1795,16309248213),(1796,13208386729564038815782),(1797,1058466322848104590),(1798,8744810635517526139046),(1799,130305752514731),(1800,13208337187767973437487),(1801,96768767614991),(1802,132506923434160),(1803,4746653365566915461945481910894726),(1804,69521130766643865874161798),(1805,792729752087707787),(1806,720663362090942603),(1807,8707921672960638042284),(1808,36271648864101102147436584),(1809,1085481323139948679),(1810,113259362263121),(1811,932341339932188806),(1812,113811198722191),(1813,936862533691826311),(1814,12953518113),(1815,1058466322848489614),(1816,594282251329500161835642519694),(1817,70730241049197832748392591),(1818,8671005660219421343883),(1819,986402128183541899),(1820,12618662937388286410774),(1821,104576031423285595711594522),(1822,13355924648408021327914),(1823,129205167063215),(1824,1053945129088696492),(1825,16175038637),(1826,136355684163757),(1827,39216972464638030314626379749688213642),(1828,959382731456159922),(1829,106115221545129),(1830,136902151102633),(1831,8043694749677467713692),(1832,13872496542763753201720),(1833,990912328102273181),(1834,869293696008683665),(1835,1085463728873414798),(1836,8670811983992216232071),(1837,131957100322997),(1838,1117025762656280731),(1839,103367622207080622914215958),(1840,66800641754068787391594651),(1841,1117025760575889581),(1842,8855148803289835233310),(1843,120410617364555),(1844,8080516174183870578843),(1845,7600770183740147687454),(1846,11437499273745889951766),(1847,38689094571379048176926734),(1848,102816082665619),(1849,1035941169227751463),(1850,132506990477488),(1851,119860592730187),(1852,4908912632720811108247711575826446),(1853,1085484072456224913),(1854,70729023428980979902242951),(1855,579425458483167335003517681831),(1856,7896044219949998620695),(1857,38219077798237607465094493430943703072),(1858,1906744597028558015456429025345550),(1859,1630433370859986986),(1860,1117019159478525991),(1861,1085495067438088337),(1862,11437373172956122103839),(1863,50179614501320403205255507223513284614),(1864,106114684551225),(1865,106114684543121),(1866,792320314938127972792055226400),(1867,11437260581314962309139),(1868,777516413555760094553181634604),(1869,1819518574713471015),(1870,118207768879242),(1871,134703060787329),(1872,113252852031503),(1873,15828396406213748391958),(1874,1085496718383546575),(1875,16376357021),(1876,6774904233074746505169469876854798),(1877,106114617442449),(1878,136901614207129),(1879,1085463728873529489),(1880,792729753027199111),(1881,1058466321506099357),(1882,102815075917981),(1883,6126025544605040431963892701560870),(1884,1058470171944239243),(1885,10847144907794660253719),(1886,224858248519724),(1887,842259452384067718),(1888,788217906391629969),(1889,1040427732398391434),(1890,1914089222441812010),(1891,1058466873409659027),(1892,4464490409992684773420),(1893,70729798237268071574225031),(1894,720663362090967179),(1895,1058466322915647623),(1896,986402681496125579),(1897,1751932692720738310),(1898,129206509478058),(1899,132504104591520),(1900,869296444989079705),(1901,106114617417881),(1902,792729753094307879),(1903,1085495067035623600),(1904,1396207701826478130),(1905,213857092165642),(1906,1085473625216540847),(1907,1085496718316142761),(1908,132502963724445),(1909,64683361227659217336443014),(1910,1085495067773886640),(1911,162181455118376),(1912,27918336062),(1913,27717009467),(1914,4722659250934311747616),(1915,716158662817693830),(1916,6530723898583773806624),(1917,38689094508320405579890717),(1918,576493741612089370),(1919,14314948153214964662301),(1920,14765465781),(1921,1085469777194246313),(1922,120959232549040),(1923,16175169712),(1924,891425031574052344718489354278),(1925,1085489020795486384),(1926,1085495067438227601),(1927,11437526295343050121257),(1928,6288294711655941291236084913791003),(1929,17833574498879822037737478),(1930,265740418715836455),(1931,136902151151776),(1932,1121531013564604623),(1933,7504788693721075031186426613301288),(1934,106113543675961),(1935,16376357064),(1936,1823983689688825871),(1937,91276187042908412123127846),(1938,963857191877132311),(1939,1918659564041710788618),(1940,10588710347877613125646),(1941,8670987648569691422859),(1942,129206173704365),(1943,1085466478122434705),(1944,15839207605),(1945,13651108587333000773682),(1946,16376496221),(1947,1085497268072161425),(1948,1639371844329496620),(1949,1085494517279621265),(1950,136903493484701),(1951,123324084731801904668377138),(1952,1121528264315543724),(1953,1010267275345448851108805279782),(1954,86441553765684210439553055),(1955,15385107038258567241778),(1956,1085494517682217105),(1957,1085481872895901865),(1958,932341891634348167),(1959,96768164479022),(1960,3288653839),(1961,792320313167227027617246085137),(1962,1747432393373220904),(1963,932341341542989959),(1964,14942272553111431372815),(1965,1121528812259319953),(1966,788225053955334286),(1967,842269349196734606),(1968,14462706763836066160646),(1969,73148646005183659518574764),(1970,2596433187819015579085188584947759),(1971,1116971876787626000),(1972,62266763971508573785415695),(1973,200662080110598),(1974,981902372550991895),(1975,102814874558598),(1976,8117346603139205382289),(1977,134702188298408),(1978,8117382631936224346265),(1979,65288783476248604570755222),(1980,36574175430877294155391008),(1981,136355683663981),(1982,62870046285209169762017416),(1983,133603213615258),(1984,16175161520),(1985,1116978473857392668),(1986,1117005962520567865),(1987,15839486109),(1988,13651108582384393183291),(1989,7674566190327541407759),(1990,1824007880823758854),(1991,11437823592292889706518),(1992,284752506234715910802440798214),(1993,57496047686536682561383837842467463199),(1994,106115221414041),(1995,128105185681579),(1996,13208386729564038815791),(1997,1396207701423775800),(1998,108203325476538537428508719),(1999,134156526633141),(2000,8855491099955487432747),(2001,1080963428250927248),(2002,47524322924691855586246767918727815190),(2003,1058466322579603590),(2004,109412029912708484048576559),(2005,133606770819253),(2006,9150566947541339070491),(2007,106114483216529),(2008,8043708236831480209423),(2009,71032730817082911062605962),(2010,8892389113697733558444),(2011,8671005666816961405067),(2012,316949224232528776009641082936),(2013,1117025764266901677),(2014,14905478146905801613352),(2015,8855504605810728960144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568399,get4 s2568399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d2a465c23f0859 0x27241784b4b847e 0x288e0d28a229393 0x3452161cab10585) (w 0x121c0214ab1814e 0x852021c0ed01e6 0x133c6ef4fc18176 0xb8617084dc9bbf)) (q (w 0xada26ec2e50b01 0x102c1f042b7835e 0xf8e20583e287c3 0xf7a1f2c40b07c9) (w 0x102c4de43df8816 0x26f62ff8d548b03 0x39126aac5fb1b29 0x9447dd4d958216))) (q (q (w 0x3b361178ecc9f77 0x268a4b2c11512c9 0x1ce46de49a38e7a 0x2a762038a9c9b7b) (w 0x27a257fc0bb15fd 0x10445a349e98816 0x18063008a10968f 0x3de2508c40f1431)) (q (w 0x102c5a84a19881e 0x2236205888c96a3 0x2e2a754c5f91d51 0x9243244b8b880a) (w 0x180e3018d568c93 0x3d9263bc40b18ed 0x103c56845ff8bfe 0x355e73083ee95a3)))) (q (q (q (w 0x3e4a730c5fb1cdd 0x104c78845f98bf2 0x3a362088e8c9cdf 0x268a736c40b1cd9) (w 0x103c78749a3880e 0x2dce2088b729e1f 0x374a2fdc5fb1ba1 0x102c5b54dd18816)) (q (w 0x2e2e39d8b8a96d7 0x180a34cc3410d31 0x103c2ff46038826 0x374e2078dd88bff) (w 0x2fc26dac4391b69 0x2aac2a785670876 0x37666de893897e3 0x37f2788c2dd04a5))) (q (q (w 0x21bc6fec72918ba 0x3de637085709ecb 0x2ff60c28bfd0b01 0x23727c9c2db058d) (w 0xc6c44d4e6b9cd6 0x227e1c2a71f42 0x37844794ecd9d9a 0x87e10f888891e7)) (q (w 0x87a443c8871145 0x24d210fc8870432 0x14344de4de1888e 0x23140c989349f8b) (w 0x225c10d88da9f8f 0x144628887d28437 0x230a7e4c9551281 0x1f6c22742198432))))) (q (q (q (q (w 0x143e28785108fb7 0xf82288c2f909fd 0x1e7c2c04fcb8316 0x24d46ec893a9f9b) (w 0x22e4112888a9bb3 0x10c210fc21f110e 0x95458348878662 0xbbc7b482f49117)) (q (w 0x3f3e1198a329ed3 0x38d259fc0b3167d 0x2cc1234fd18156 0x114c4f9843c9fa7) (w 0x31260558c489fab 0x3f5e093823902f1 0x49c01e8bc303c9 0x3ae615f8eb89fb3))) (q (q (w 0x240a7edc5f10bb5 0x38ee48689071c76 0x2bce0be8af302f1 0x23327eec03d01dd) (w 0xb045994fdf8be2 0x101c4408a9c9fc3 0x2a760328c309103 0x3cca618c0a91cad)) (q (w 0xedc7a94f338a66 0x3d4e7228fb4876f 0x13ec21b84d10f51 0x12040bf4fe396c6) (w 0x2c3c27d4fe588fa 0x18c02d89529fcf 0x23bc7d489109fd3 0x12e27d4c90d1216)))) (q (q (q (w 0x181c71e44f589ea 0x39ea7f6c9031fd7 0x15c6ed80f3007a 0xcec618806f0152) (w 0x376e29b8f909863 0x140407784811739 0x39ee28d80ab12a6 0x2dc600381c116e1)) (q (w 0x31627c8c03f091d 0x13445f44c59836e 0x11fc23344d18876 0x12cc59a85dc9fdf) (w 0x2b5c25b85d89fe3 0x4d41d18e6c9fe7 0x3fde2598b709feb 0x3c9232dc65b0e41))) (q (q (w 0x393c33f48a7914e 0x2ed60ae8bb49e4b 0x22a27fcc3571385 0x2cd457d4ffb8b5a) (w 0x3ff65b184bd09f2 0xfa7ffc6430495 0xfe35c848f0522 0x32b2800c2890861)) (q (w 0x1be455050038576 0x401e0138636a00b 0x842804c3a30e41 0x30410a4b2d965a) (w 0x4ca806c15d2017 0x4ce0bd81810716 0x236446a8ad311bd 0x2140ce85caa01f)))))) (q (q (q (q (q (w 0x22bc56488daa023 0x242411088aea027 0x40561df80d88443 0x8ae457822b112d) (w 0x1e6a80bc3451565 0x21aa3cdc08504be 0x133c796886b89aa 0x299c78b8252a033)) (q (w 0x96c1cf5017a02e 0x4544e5501b8766 0x407e1988ab2a03b 0x236a443c3c3110d) (w 0x27a27a2c9331e8a 0x39dc153819307f2 0x27a6042893f1186 0x2424461821d11b5))) (q (q (w 0x21450681faa043 0x408e19d8f3a941b 0x4096093815302f5 0x30ea813c68b179d) (w 0xc6420f4c3b886e 0x40ae1158908a053 0x40b6472873911c1 0x1aea683cd0711d5)) (q (w 0x332c129502f867e 0x40ce6668a1d2063 0x40d610b8eab2025 0x243a4f4c9e91211) (w 0x2c2421249af935e 0x40be34b902ea06f 0x3a5281ccbc92025 0x97c44c4e95880e)))) (q (q (q (w 0x357c3cd890aa077 0xda46b5503d881e 0x41065f38c68a07f 0x40fe1f7903f07d9) (w 0x2aa2652c26d1949 0x8c475a4aa9834e 0x2f9c75f9040a087 0x410611d83d09d7f)) (q (w 0x22822c1a71b41 0x181461450478576 0x412e18489e4a093 0x21fa826c25f1291) (w 0x412c212487f810a 0x15c46428762a097 0x29a60428a68a09f 0x41463458c170f51))) (q (q (w 0x3f4e1078fd30429 0x7ea829c6550d65 0x2140ff41fb810a 0x1636042858c83ff) (w 0x8020fec08503f9 0x2142e64201810a 0x172e04285ca8b9b 0x164a2e4c0850b91)) (q (w 0x2142ca4593810a 0x163e042858e8b2b 0x13b22e7c0850b9d 0x21427744ed810a) (w 0x13a604284e889df 0x2a1a278c08509e1 0x2145404a87810a 0x2c460428b109503))))) (q (q (q (q (w 0x2d4a4d4c0851351 0x2144bd4b53810a 0x1cde042873692f7 0x2d42442c0851109) (w 0x2145a24b51810a 0x2f560428bd4968b 0x260a645c0851915 0x2146074983810a)) (q (w 0x3bee0428efa981f 0x3a124c3c085130d 0x2147414e85810a 0x2e2e0428b8a9d07) (w 0x21e242bc08510ad 0x21443e4879810a 0x34960428d2490fb 0x374a508c0851421))) (q (q (w 0x21463b4dd3810a 0x28660428a1898ef 0x22aa637c08518dd 0x2145a748ab810a) (w 0x272604289c8969f 0x26aa7dcc0851f71 0x2146ea49ab810a 0x261604289849bab)) (q (w 0x22027d2c0851f49 0x21471d4881810a 0x1de604287789c77 0x269a042c08517ed) (w 0x2ddc5af4bf79012 0x415e3fd8592a0ab 0x2d0e3998b430b1d 0x165282cc25f15a1)))) (q (q (q (w 0x11ac7c8505b941e 0x9400d848e88d7 0x3e462cd88a28037 0x8e181802304e5) (w 0x41763b88a510b95 0x24ae24c8ea91255 0x3aa621583bf1541 0x371c75483bf1ad5)) (q (w 0x2440ff4d6b8856 0x417e03781e29d53 0x7aa830c0ab0a01 0x296c27750639786) (w 0x419608881e894b7 0x7fa833c18b03f9 0x33fa794c08f1e52 0x3fc027801504f2))) (q (q (w 0x7fc0fe82f305e2 0x33fe1bf899b0f3e 0x108a710c2831c41 0x33fe3e3842519fe) (w 0x92c1d283f5083d 0x97414f82a50e9a 0x1e7c17982f104ae 0x5ea834c4050f8e)) (q (w 0x30147ee506b9512 0x3da7eec5f31786 0x3ba836c17b1122 0x61410041db83b6) (w 0x41c64cd8782a0df 0x6e464b50738402 0x3df60558f7c992f 0x22aa70dc0071c35))))))) (q (q (q (q (q (q (w 0xa9c5a848ab880e 0x41de3818466a0eb 0x13d283cc235041d 0xc6c4ad44f5899a) (w 0x3194483495b881e 0x389e7ab8e26a0f7 0x173a65eccbd0a05 0x32b25dec6cd177a)) (q (w 0x286c5f5507d857a 0x20846aa4a1b937a 0x29a2286c50d16ca 0x14745dc48218a66) (w 0x62c5a3507f8a3e 0x2d1a841c35f2103 0x14cc2e7508586be 0x4226303894ea10f))) (q (q (w 0x1a22845c33511d5 0x34cc2a74f6b9ed6 0x12e626784b89a67 0x9cc00e8cd5091d) (w 0x1fac4cd81fc803b 0x13a45dd8594a11b 0x1ebc3d887e70ff6 0x24452d8ea8a11f)) (q (w 0x1641704a5b8e66 0x230a078c4ff01e2 0x1cf4484509187f2 0x2eac4a150939282) (w 0x23ac84ac93d127e 0x426637e8a5ea12f 0x2a7425e8511058d 0x3cc4129451185b6)))) (q (q (q (w 0x1bc4390828f2137 0xb6c35886af161e 0x1a542679054a13b 0x424c84e8511086e) (w 0x2ffe38a8bfea0ab 0x144484986950d66 0x427c84e9092a13f 0x427e52f909920aa)) (q (w 0x3862850c6f11399 0xb141648003017a 0x29440c285caa147 0x7fc1a9877107da) (w 0x26fc46d88a70b36 0x1ccc1828081018a 0x426449389330a66 0x2e240018e18a14b))) (q (q (w 0x3ab48524e19858e 0x12f44c5895305fa 0x1c841d18e1914fe 0x1c9c35586f91286) (w 0x144c2f190a12146 0x2c3c37d86f12132 0x3ab652f9093213e 0x24fa397c6970e5d)) (q (w 0x1be44a14d479a8e 0x1dc45738d472143 0x236c453808103fe 0x350c1e48953137e) (w 0x1aac25e87211316 0x1c9c53f82530d02 0x1cbc8518e19181a 0x1bc437d8ead127a))))) (q (q (q (q (w 0x1ccc8498513161e 0x427c14e8a5f2132 0x194c25e8b5e8e5f 0x1adc35c8a9d0d2a) (w 0x427c397909315d2 0x313a397ca5f2132 0x3814587843d16ee 0x262c37887269317)) (q (w 0x424c345909914be 0x139460b472f8e5e 0x29fe84289429317 0x23dc627cd8b1541) (w 0xe8c38386f9212a 0x1c843558c169a87 0x8e01183009a8f 0x1a746a188eb1af2))) (q (q (w 0x1cbc4c58d471d5b 0x144c21e86fb0de2 0x2cca842ca5f0a2e 0x1cbc52f908514ca) (w 0x195414786b8a10b 0x1a543298ba0a13f 0x385435b8ae90d72 0x1ab438f8726a14b)) (q (w 0x67453f471fa14a 0x23dc06289bf11b6 0xe1466a83eb060e 0x1a541a5825316c6) (w 0x274c35986f90d2e 0x1cbc49389330e3e 0x427c1d19099214a 0x19a238fca5f210a)))) (q (q (q (w 0x42a649e90a79b3e 0x42ae47b893f054e 0x42b641e879f1341 0xcd447582a72156) (w 0x23dc129893f127a 0x1c8437d86f31542 0x1a0434b868b0d5a 0x42be37c83090e66)) (q (w 0x12f4858c4cf0e55 0x2d7c3098b9d1666 0x1be48578e0516ee 0x426484290a50e3e) (w 0x23f238fc72f14be 0x1244843472f86be 0x1c7e38f909296ef 0xe8c47b8db7212d))) (q (q (w 0x195484f8720a10b 0x10fc4538594a12f 0x7fa859c5010422 0x42d64df88db114e) (w 0x1c8285bc30d14bd 0x34b285cce9f0782 0x1ae485c8253213e 0x279c6cf86669a5b)) (q (w 0x34cc12290b30ff2 0x45c696803f09f2 0x14a42a78111000a 0x1bec49e89270bb6) (w 0x12c449f8491161e 0x381434b86810ca6 0x1be45f484a5087a 0x297c38f90b72132)))))) (q (q (q (q (q (w 0xe8c53f4245a126 0x2c0c4df88db215e 0x61455181b711ee 0x2a8e00d858494ff) (w 0x9142eb8a7f0012 0x10f470286530d72 0x2c3c25284b30962 0x297c37c90b717d2)) (q (w 0x426438f9093124e 0x2a7405e8066848b 0x39b253fc4b3166a 0x23dc0ff877313c6) (w 0x26fc46d88a70102 0x1ccc3aa89591aea 0xf041d186f91286 0xd2c53f80090e42))) (q (q (w 0x17c42f7807f0d72 0x1c8c84b82532132 0x194c5518e050d2e 0x914437851714be) (w 0x2c1a696d0930e3e 0x34b42ea84f9158a 0xd2c1e0803f14fe 0x425c3908253003a)) (q (w 0x1a2c35c8aa300fe 0x145c32986970e46 0x21bc2f785f11c0a 0x1c7c37d9093048a) (w 0x41942ed403f94be 0x1c5c394407f835a 0x176e52f85f1048b 0x91601f824514bd)))) (q (q (q (w 0x23aa38fc7332169 0x1c7c0628cf31cf2 0x181c333883d1336 0xc244a186fb127a) (w 0x91c24880810d02 0x264c55c893f0bb6 0x16fc84c847d0872 0x1acc52f82450baa)) (q (w 0x12248498a890906 0x31b452f86f9007e 0x10e423e90931fce 0x2e9c4754245807e) (w 0x176e0fe88da8913 0x1ca253fc30711d5 0xfc437843d0ade 0x153a5d3c4a5048a))) (q (q (w 0x287c6588565183a 0x91401f909910de 0x2e9e52f9093174e 0x91452f86fb16bd) (w 0x5c63f4c1da132 0x283e507858e9a5b 0x2c3c2b788910e51 0x22ba2b7c03f183a)) (q (w 0x15bc84945fd8bfa 0x129c62890928adf 0x12f260ec56f007e 0x34b25cecb9d1902) (w 0x319420687a10272 0x4e629987f7154a 0x181c09c883719dd 0x22bc02386f91286))))) (q (q (q (q (w 0x144c2aa85bd097a 0x1cec24885a71322 0x4264493909314be 0x15bc49e8ba71266) (w 0x242460e893f007e 0x424c6228c1d173a 0x91401f909914be 0x297a01fc56f174e)) (q (w 0xfe01f81398df6 0x9161298e9f0e51 0x3d6c2b7c72b0d2e 0x16f601f8a5f2126) (w 0x264601f851b2125 0x1c844758e191a85 0x1ae44e987230676 0x194c70286990df6))) (q (q (w 0x264401f886f0bd6 0x2e76849869d14be 0x1ab482a8d430e41 0xcec475869d0d16) (w 0xd041298e9f0df6 0x3d6c4c88b9d214a 0x371452f9093007e 0x2e74852834104a6)) (q (w 0x424c7ad89910b7a 0x297c37e8a5f007e 0x343c1f488f6973b 0x2040588b890012) (w 0x264c83084910baa 0x24fc23e8c6d1fce 0x1a0434a868b087a 0x15b434c82530612)))) (q (q (q (w 0xcec4758a5f1eb6 0x26442de8b9d1e16 0x1aca01fd093007e 0x2e7401f83e98e36) (w 0xfe4c88a5f2126 0x2efc3fc447d9232 0x111c5d98beb0d02 0x142c44b45bd8c0e)) (q (w 0x17ec2e785590f9e 0x94c1bb855b07ba 0x210419d832f0fa2 0xa8c153868911d6) (w 0x2b9c5718d551c7a 0x209440f87e91012 0x1a7452f87070c3e 0x181c23e84992126))) (q (q (w 0x14e41b18bbc8a17 0xaac1518f6a8a73 0x264679a85fa903f 0x207c71e883b1012) (w 0x1b1a4c9c4990a72 0x20dc41c8aa50ac2 0x207c5158e3d0a5e 0x264c0d0819f1262)) (q (w 0x1a7428584430896 0x112e303847d2126 0x171c3d085610f71 0x142e3338837154a) (w 0x14e22e3c1a11321 0x142c2e4419f833e 0x21a43ea852f0b9e 0x110c2e3819f0e9e)))))))) (q (q (q (q (q (q (q (w 0x2024310861f0032 0x199c41b883b0e62 0x18e438e86550896 0x12fc34a86b70d66) (w 0x181c2de8927180e 0x297c38390930b4e 0x24cc850847d0932 0x320463d419f94be)) (q (w 0x1cc43df444b90de 0xcd447590ab106e 0x181c1ea847d2126 0x12fe49f893d1286) (w 0x2640088537175d 0x1604177858d16de 0x20dc3cf87f70e62 0x1ccc15390ab107a))) (q (q (w 0x424c34e8a5f0e0e 0x24fc4a1860707aa 0x14e623e893d088e 0x4d44538e330425) (w 0x20ac151877a8b7b 0x18945b7866904f6 0x1fe44c089e70c3e 0x331c12385bd0b26)) (q (w 0x1c1c25f825306ee 0x250c30390930d3a 0x24f422385bf127e 0xfc5f985f108fa) (w 0x14e44758439086e 0xc2452f85b7124e 0x1a0434b85a708da 0x1be42258a891a9e)))) (q (q (q (w 0x297c01f893f033e 0x274a0cfc93d2126 0x297c0cf84bf8e36 0x12fc52f419fa126) (w 0xfa452f44bfa126 0x2ecc85043e9a126 0x11f452f85a71266 0xa843bd4539924e)) (q (w 0x2dbc334827b1056 0x26044f3861f0c4a 0x2b645c48a3a8b6f 0x1fe42c98135114e) (w 0x156a2dbc8eb0b6e 0xa743e683eb06a6 0x2b8c5b786691056 0x1fe43fa898113ce))) (q (q (w 0x331c12385bd0b26 0x169c01f83770b6e 0x111c849869d0e0e 0x31f4236847d124e) (w 0x297c37c89430c0e 0x1945b8446d927e 0x2a8419a85b7858e 0x1a0437c846d04a6)) (q (w 0x1a546038c090d2e 0x2fca236ca5f2126 0x2a222dec6eb0e46 0x301c29c844b08da) (w 0x24fc1f486810d2a 0x24f40cf88f7097e 0x1bec8498a5f007e 0xd7c2cb419f94be))))) (q (q (q (q (w 0x225a1f4c73304be 0x11b623e844b8126 0x224435787170e49 0x12fe0cf8a5f2126) (w 0x24f44a18a1b1265 0x297c3268b6720fe 0x165e282847d2126 0x14e42e3c6fb1279)) (q (w 0x1a0428e8c51127e 0x30142d989270b2e 0x169c44884bf14be 0x314456b819f2126) (w 0xfc602851d0aca 0x12fe0cf88912126 0x148c29cc4d70e55 0x120c448803f097e))) (q (q (w 0x2ecc2e344bf833e 0x249c23e85a70d02 0x2b5c499893f0b66 0xfc448851d18a2) (w 0x30142b286f91286 0x28d452f9093033e 0x165e849819f180a 0x94a25fc4bf08da)) (q (w 0x297c19783351b9a 0x34bc35a45b3a126 0x165c29184d70b66 0x224424184bf11d6) (w 0xfc52f9093033e 0x120e4f082f4833f 0xf8e16c82d307c5 0xe8225fc35f1685)))) (q (q (q (w 0x21842e444d786be 0x165e223853309d2 0x249a30fc14d14b5 0x1b1e52f864d8dfa) (w 0x428452f47a18a66 0x2f4c39547a18f42 0x11b46e947b9807e 0x3a7c79887208f9b)) (q (w 0x1f3449e481f833e 0x23ac37e86fb124e 0xc2484983350f9b 0x24f430383e89057) (w 0x250c49f86fb054e 0x2e4c276483991d6 0x181424888618d92 0x1b8441c8b330cfa))) (q (q (w 0xb6c475872708da 0xd7c4158253065e 0x2f3c282851f0612 0x1be44a188f71a9e) (w 0x1ee44378653103e 0x14a43d08a5f1266 0xae45554991a126 0x6f42f08ad900ca)) (q (w 0x1c0328cf89327 0x141428f882a93c3 0x278455589d3204e 0x6f42f0899304a6) (w 0x1be401f881f1322 0x24cc3dc886f0ca6 0x424c29487a114be 0x286e3da88ea9323)))))) (q (q (q (q (q (w 0x19402f8d43042a 0x17bc01f85d50976 0x1abc00e8306946b 0x425475688eb1ae2) (w 0x6ec47b90850592 0x28d42f081b7037a 0x1c8c37d87210746 0x1be44c886970d16)) (q (w 0x24cc3dc886f0ca6 0x14a43d08a5f0e0e 0x1e86849869d033e 0x1abc00e8d71160d) (w 0x350c756908511d6 0x1c8c16486fb0e42 0x1be4383869d0d2e 0x264652f819f0ca6))) (q (q (w 0xcbc39386e11071 0x147c184882b04a6 0x207c6a78bcf0a0a 0x21bc32986f91322) (w 0x6dc52f90930f72 0x26460de88f70376 0x1a2c51dca650cf1 0x297c84985e11322)) (q (w 0x11b430288609323 0x23ac59986e106be 0xcbc16d872711ee 0x147c41582531326) (w 0x274c813881f0a0a 0x1be44a1803f0d16 0x424c3dc886f0ca6 0x20ae4c8849114be)))) (q (q (q (w 0x147c184846d1d09 0xa9c6a78bcf0a0a 0x1ee4437873311ee 0x2644248909314be) (w 0x2782236c82b127e 0x297c3dc85d50df2 0x2f3c6d488ea90c3 0x194c40f886108da)) (q (w 0x17bc41584bb10de 0xfc8498a5f0f72 0x28d4390446d9322 0x20ac23687230df6) (w 0x1ee443786531322 0x297c849869d033e 0x10e437e854e88db 0x12ec0038a5f0df2))) (q (q (w 0x1ee601f868b0d2a 0x175c3dc859d0879 0x21bc18647b98d2a 0x297c415c43d061b) (w 0x23ac85c8fd290c3 0xb248428d4304a6 0x28b400381171aea 0x1c8437e8bf30a9e)) (q (w 0x1c1c34e803f0df6 0x297c0cf86f90d16 0x1a5443084391a6e 0x1bf42de49918d2e) (w 0x1ee443084391322 0x1a2c34a8a5f007e 0x218660682528f73 0x1ee4329865510de))))) (q (q (q (q (w 0x11b452f90930d2e 0x2ee44378bfe8f73 0x1caa4c8ca5f0ca6 0x3cb441c49938bde) (w 0x1b845e78309065e 0x2ee439585d10e4e 0x23dc52f86f91326 0xcd451d88389327)) (q (w 0x1c9c5e786e10612 0x94c47b886f0ba2 0x297c40f86f91326 0x11b43dc89910e56) (w 0x16cc3e6481fa126 0x1ad42828c050612 0x1c9437890930d66 0x1ee4849899114be))) (q (q (w 0x17ac37e8bec8b67 0x11b437c881f0b66 0x11d45b7446d94be 0x2ecc22388451026) (w 0x1bf4285892710ca 0x1fa440485cf0b92 0x199c41b883b0e62 0x1c1c849869d0c0e)) (q (w 0x297c37c89430932 0x19e48588bb08a17 0xe6436645b3807e 0x31ac4c08aa50c4a) (w 0x249c4038805088e 0x1cac2f186fd0b92 0x16cc49f84990c0e 0x184c49e89330f42)))) (q (q (q (w 0x297c85086bd0272 0x24fa2d9d09308da 0x16cc340868b0a16 0x11b44998139127a) (w 0x24c209cc7a12126 0x634466446d8092 0x16ce84684ec8a17 0x1fdc2e781f50b29)) (q (w 0x21143f187e514a2 0x2ec2392c499088e 0x165c4a147a194ca 0x1e8449f84990df2) (w 0x141426a86fb127a 0x424c4998a5f007e 0x2d244a145978bc6 0x24f431c893f0df2))) (q (q (w 0x165c57486b91c2a 0xcec4998a5f0bc6 0x1a5c4304597a126 0x424c35c86b70caa) (w 0x14cc85047a194be 0x24f449f87250f73 0x301437886fb0fc2 0xcec2cb87a10a0a)) (q (w 0x28404888eb112e 0x4e484988db1266 0x3a322cbc6c714be 0x423c35586f12012) (w 0x534282907f180a 0x1ae432a88608d57 0x249c12a84470d56 0x1bf45978305127a))))))) (q (q (q (q (q (q (w 0x225c19d80810df6 0x236c05088eb0122 0x4e40cf8a5f0b2e 0x194c35c46aba126) (w 0x17ac4378c050d8f 0x23ac44b833b0d56 0x165c46d80a10122 0x165e52f81392126)) (q (w 0x350c162c5b70589 0x94c74f87210dfa 0xd041a388eb0df6 0x1be44e9869d0676) (w 0x17ac21e86530d72 0x67c8498a5f0bde 0x1bf42de8bcc8b6f 0x2abc1488721091e))) (q (q (w 0x1ae44e9803f0696 0x17bc2f5843d0ca6 0x16dc0cf909314be 0x1aae34b8d4e8b7b) (w 0x17bc2f5843d0b7a 0x32222ded09314be 0x6c3b8830715ce 0x1bf4303846b0e3e)) (q (w 0x42e437d801d127a 0xcbc6a782530d02 0x1ae42db85bd066a 0x4e401f89d3127e) (w 0x194c37c89430b2e 0x424c2f785eb087a 0x187a00dca5f033e 0x1bf449e8927088e)))) (q (q (q (w 0x4e446d8a5f0df6 0x6c282851f112e 0x17c42f59021087a 0x6e09c90930bde) (w 0x1f9c2ca8bbb09e1 0x5343b987750fee 0x1bec49e84471372 0x236c00d859714be)) (q (w 0x7652f864d0272 0x3baa01fc22111b5 0xa6c0c18181004e 0xd1c1e4803b0dfa) (w 0xfc122829b8caa 0x85c4df90211c86 0x4e4849819f003a 0x26e200dc01b14be))) (q (q (w 0x7609c88db0b2e 0x274c4998499127d 0x1f9c4de84f10a0a 0x165c223801d0eea) (w 0x297c84986550036 0x297c37d8927127a 0xfa00eca5f0dfa 0x67c4df90210536)) (q (w 0x85c52f81392126 0x3cbc35c401d803a 0x2f0c329851f2172 0x7452f9093033e) (w 0x4e401f9021137e 0x7600e90930ade 0x534299844720b5 0x250c37e89271372))))) (q (q (q (q (w 0x236c00e85970df2 0x24f400d89330272 0x6e23e8a5f0df6 0x23e200ec08f03f9) (w 0x172a09cc88d1422 0x204543419f8a66 0x23fc63388f4848b 0x1c5435687268537)) (q (w 0x241a235c6fd214a 0x39ec10b8dc90ef2 0xc02c83070696 0xc2400d84bd09f2) (w 0x15be00d8a8688fb 0x13fc248847d0535 0x229c110856f0102 0x10fc34b86f911b6))) (q (q (w 0xe8c5b1824f19aa 0x362c4938d770782 0x274c35986950a22 0x1ca42f186fd214a) (w 0xa6e379846b0e42 0x13fc6ef8afb0979 0x31405a834a88fb 0xf04394829b08fa)) (q (w 0x429412786f30e42 0x1a5434b89d30dfa 0x4e214dc46b0d66 0x2439b8cdf13ea) (w 0x31405d80c111d6 0xc2400d8081148a 0x11f47fe84fe88fb 0x41c46ea45978a22)))) (q (q (q (w 0xdcc7ad83f311d6 0x1c1298b35195a 0x1be427f84bd0006 0x16f629985948b6f) (w 0x229c11082450b6d 0x6c2cb89b511b6 0x1bf485285110d2e 0x11ac4e986b30d2a)) (q (w 0x4e22cbc6fb0536 0x94c19a88eb1542 0xc24040873713ea 0x429428886970df2) (w 0x16da38ac6950dfa 0x6044938217029a 0x94c0b2909f0522 0x13fc25e8003000e))) (q (q (w 0x6c4da88db0e2a 0x429434a85110d2e 0x14cc49945b78dfa 0x16547d4887914de) (w 0x21fc77887f715ce 0x249c09a8217045a 0x85410888e911d6 0x2cd4656837307e6)) (q (w 0x13fc25e8003000e 0xa6c2cb85b708fa 0x1a542888b63087e 0x11ac4e986b30d02) (w 0x1be400d90a50612 0x425a14dc6fb0dfa 0xfce12987850e46 0x94c21e86f1212d)))))) (q (q (q (q (q (w 0x12cc1f980090b0a 0xfce37e8acd09fe 0x94c32a847d0d71 0x1bf41f980c51c32) (w 0xfce345829b0df6 0x11ae21e886f18b1 0x11f4656895d11d5 0xc241d18ac50592)) (q (w 0x11ac32986b90e42 0x2b3437c8009036e 0x1a2c37d86fd0536 0x3b4223ec3f30de6) (w 0x388c78f45118176 0x14441f986f308fa 0x38145dc43f38536 0x144604089b888fb))) (q (q (w 0x165e37e8acd1055 0x2d122dbd09704a5 0x214c5a24715830a 0x229c7418aa515ce) (w 0x90c5fa887f1de2 0x3864475807f1542 0xcd4148807b137e 0x1c6400482531eb6)) (q (w 0x1be400d8ff10e52 0x26d434586fd159a 0x1ae4184869711b6 0x1fc39185b680ff) (w 0x377c08f407f8d2e 0x2042b745b78ba2 0x2c4a2b7c5b709fe 0x15bc004854f166a)))) (q (q (q (w 0x1ca4453815f0442 0x1c841c2838b0782 0x194c551807f0de6 0x26d446d85970872) (w 0x11f434b868b07e6 0x1be437e829b159a 0x3bcc47b407f8df6 0x218c46142218f86)) (q (w 0xa6e00d890911ee 0x94c28b8697182d 0x145c79e8b0e87e7 0xfce1f9807e88fb) (w 0xe8c00d82210535 0x386412283048443 0x6c23e82211542 0x236c4da851b137e))) (q (q (w 0x364414486f9049a 0x1c841e488a7051e 0x2c3c37886fd0caa 0x88637d807f07e6) (w 0x2d12122c6fd114d 0xf0412283c994fa 0x236c23e8f1f1a8e 0x145c00d82210de6)) (q (w 0x1fc4da851b137e 0x91678c87288443 0x337c7d48d090271 0x20405d80c10012) (w 0x3bc457387830f3e 0x7245ab43f38036 0x2bda23ec4bd0012 0x3fa47e0821102ea))))) (q (q (q (q (w 0x144a941758006 0x313c0ba84bd08fa 0x351c34086fd07e6 0x3c644378bc3182e) (w 0x144c28b88e911d6 0xfce37c86131666 0x145c51486af182d 0x1a2c60b43f387e6)) (q (w 0xa2466a8cbc88fb 0x42746a3830502ea 0x31437e8f1910de 0x38620bac51708fa) (w 0x5d478c8c1b0dfa 0x91428b83f308fa 0x1fe37d807f0442 0x5d633c84cd16e9))) (q (q (w 0x1caa122c32f1ad1 0x24621f9c6972032 0x212c39b407f80fe 0x165e7c289028adf) (w 0x1cdc6e4884b0e15 0x195609583908b6f 0x1652385c2b51eb9 0x5345a2471f8ff6)) (q (w 0x1dd62f185ca8e4b 0x13b23c2c3191b91 0x348c77847a19256 0x1f8e05082008f9b) (w 0x173c10084e70b29 0x204e28d86b6900f 0x207e15e833913c9 0x20e6057803501e9)))) (q (q (q (w 0x1ae2429c8ed0e6d 0x147407b48618ca2 0x49c0f1451d80ee 0x23a6014848e911b) (w 0x23b6159832b13c9 0x1cda012c02508c9 0xb6c3b148ff93ce 0x3382495c3eb1c82)) (q (w 0x265c27f8501094a 0x264e08e83729323 0x313a3c2c73d0f09 0x4043a549e19b02) (w 0x10841cd839f06f6 0xc8c18f87c70f66 0x1d2a51acdc90f06 0xaf4825474b86f6))) (q (q (w 0x29161368f569477 0x318c52dce4d04a5 0x297e15985710712 0x3d02537c6070ab5) (w 0x13dc31b4aa384a2 0x1c9a557c3050d72 0x3cc46464ae9909a 0x18dc23d80249627)) (q (w 0x19441348861060a 0x2cbe3408f06804b 0x3c224c4c9771311 0x1fa44d34b498726) (w 0x2d8e37d8c8c96af 0x2d9e31b8c5f0a01 0x14025b8c6f50e4d 0x1a2c4394b93816a))))))))) (q (q (q (q (q (q (q (q (w 0x21ce7988d8b158a 0x2932429c49910a5 0x29c471d4b9d877a 0x2e9e24c85ce94e3) (w 0x237c4718baf8a66 0x347a5d9c8d511b2 0x5346ac8e6d0e12 0x2a943fb880b0f66)) (q (w 0x2e7a384c533100a 0x3472402cb5f099e 0x202e17982f51f86 0x18443d4867116bd) (w 0x21125afc3bb14ca 0x21b41dc4b9f96ae 0x141c3ea43b98f86 0x9c67d4bbb8a12))) (q (q (w 0x10b25dec99f1926 0x18da5dfc42f1ae6 0x269a5e9c6ff0c2a 0x2fb62238beba0ae) (w 0x39601e80e520c5 0x2832523c68b148d 0x8744314bf584be 0x16b44bd4bff880a)) (q (w 0x307672d8c629837 0x26d600d89b51de1 0x236247fc8ff0cdd 0x103620685931eda) (w 0x311648083af11dd 0x316649c819d11f9 0xfba633ca210739 0x207463e4c6b8582)))) (q (q (q (w 0x31ee03283ee903b 0x377c3e2c7c50979 0x29d2644c0631903 0x19aa53acc8918f6) (w 0xa7439586190d02 0x23ac370904b0e1e 0x2b9c4b587c31976 0x1dcc3b7835304be)) (q (w 0x7ec5a38a0d0ee2 0x6cc46d9021029a 0x6142ea85d7037a 0x1c0449389450922) (w 0x29d449f86ff127a 0x288452489090036 0x1b4c1f6466b8df2 0x2d765ae878298f7))) (q (q (w 0x27341f785d50e51 0x2fd2644ca750da6 0x23ac0a683a3042e 0x236c39a8a39177e) (w 0x6140de866b0566 0x29d464483ed07d6 0x249c37f893d04a2 0x16ac764466b8e02)) (q (w 0x1b844c3870f0b52 0x279c33686830e4e 0x257c4bb873710da 0xb74541894114ba) (w 0xb34126829d05b6 0x1c0449386f9128a 0x24fc20586ff127a 0x29740c58724930f))))) (q (q (q (q (w 0x8d419f88c311b6 0x22bc21582170476 0xe8c1da8a21085a 0x2ce251cc40b128a) (w 0x1be44a2894112be 0x97c6924a758dfe 0x29d467a88eb054e 0x249c51c830905be)) (q (w 0x25dc43686f90e02 0x102c49f86ff127a 0x7541198e4694eb 0x854457805509a6) (w 0x4d40a082e30426 0xe7c040868111b6 0x97c3cd866d1d1a 0x29d401188eb054e))) (q (q (w 0x1e0c39b87b313ce 0x12444c3840b049a 0x1bfc49e88f71472 0x1be43808927127e) (w 0x1a5c19f8a8283ab 0x1be4126801b14ba 0x19ac0ea84d38dfe 0x53483c88da83ab)) (q (w 0x270c1d08909026a 0x23ac457830104aa 0x215c5a987b3030a 0xd7c2058783169e) (w 0x6c6ca8a5c8cd7 0xa9c7bd866c930f 0x349c12a830111d6 0x1e0c39b87b313ce)))) (q (q (q (w 0x2a8447b840b1472 0x24fc4a1849104a2 0x1bec4c38703124e 0x94437d8d8103aa) (w 0x2a6c3644b3983aa 0x273439586e11bbe 0xb743378837154a 0x24f43038491053a)) (q (w 0x24fc0ea89431672 0x1ecc1d18d269537 0x19bc00d883d0856 0x23dc153825f11fe) (w 0x8c80288eb155a 0x24f4303824d04a2 0x2b9c7bd866697eb 0x181c128840b1de2))) (q (q (w 0x2a6c5fa8987127a 0x24fc24889431672 0x2a8447b4b3983aa 0x7541288a9b1672) (w 0x9440ea8e631537 0x32145718b3a9673 0xcbc195801b1de2 0x24fc37d893d0c0e)) (q (w 0x401447b835f0816 0x2a6c59c82db04a2 0x19ba59dc1d51286 0x2cec47582a7215a) (w 0x24f447b86070816 0xb6c59c86fb200a 0x7544a18a9b0612 0x75649f82510922)))))) (q (q (q (q (q (w 0x1af454dc2511541 0xb7c1288c8c9673 0x1cc45ad4b3b8d7a 0x1e5c3cc8ae313c6) (w 0x249c1af89a104be 0x2cec37d86fd127a 0x24fc59c88f7054e 0x246259dc2db0612)) (q (w 0x18943df843f0a06 0x284412f89810102 0x134c49e89270e6e 0x2cec4a186ff0e02) (w 0x24f259dc30903aa 0x94435e860716c6 0x250419f8a2096b7 0x19941a98dbd0736))) (q (q (w 0x23dc12f89a107d6 0x1bfc53a8945127a 0x1ecc5ad89430df2 0x1cdc3c1884b13ea) (w 0x2cec16d82df0612 0x2d8e49f88eb155a 0x250c37d86071279 0x2cec5b184d3130e)) (q (w 0x2cee55688eb127e 0x8a44df8eb51185 0x251447b8b8b042e 0x6c18486f914ea) (w 0xcb444b832b1212 0xb6c54d4a759676 0x2b8c6744b6394ea 0x23dc2058ef116b6)))) (q (q (q (w 0x6c53a894316c6 0x24fc16f8b3b0656 0x2cee00d8ef094eb 0x1c64364842b15c6) (w 0x10ac59d47198dc2 0x2c9c6eb83a315ce 0x1a0416e802311d6 0xd7c30387190e4e)) (q (w 0x102c12686fb127a 0x1a046eb88ea8e33 0x1b844e687270602 0x2cee5718ae70d92) (w 0x2b74336805116a1 0x23ac1fa82a71e1e 0x1a0416e8e0d0cd6 0x2b9c1ea8a75059a))) (q (q (w 0xd7c4e182551de2 0x261c3c187b3128a 0x1c0c493840b0d7a 0x323449f8607127a) (w 0x24f43818927028e 0x95400a8b3b0c0e 0x9441af89c318ce 0x1e0c3d98ef1128a)) (q (w 0x24fc53a8719130e 0x19ae484840b0d7a 0x281a5adc6bd1c89 0x53459d89270c0e) (w 0x39b446d835f04aa 0xe8c1e882351a4e 0x1ecc335842b085e 0x9341288ef10f06))))) (q (q (q (q (w 0x29d438c89870816 0x4012335c6bd127e 0x94400d842b1b3a 0x260c4d689188e33) (w 0x2ab412f85ff0f36 0x2a8414e82b311d6 0x1bf449e89270e32 0x1c6635e82510df6)) (q (w 0x36043358b3911ed 0x1af433588f70e32 0x29d40ea893f04a2 0x1a8433282f48cd7) (w 0x13ec28185050102 0x18845398919087e 0x212c4fa89811c22 0x23ac556825f0e6e))) (q (q (w 0x102c51c89888ccb 0x273415986e111ee 0x9344af86650046 0x25142698a7503aa) (w 0x24f438089270df2 0x24fc33589430dfe 0x199634b8a8283ab 0x1be437f81d51282)) (q (w 0x29d4126866b1286 0x1996126866483ab 0x19ae1d1842b1441 0xbba38cc35f16a1) (w 0x116c31b484b8632 0x9fe13f803288b7 0x261e2c98a0b1cd9 0x1844393867307d5)))) (q (q (q (w 0x1b6e37f86cf0db6 0x14ea4c4cc5100fd 0x26b62c985950aae 0xeac1fb8f1303f9) (w 0x21e44cd8149074a 0x6c3c18a871b92 0xfd43a44a0b882a 0x28e60fa8ee307c2)) (q (w 0x2d144d48ed31ea9 0x1e0c3ad89b71472 0x27451cc4150036 0x282c1fb83ab012e) (w 0x25dc3e18423084a 0x2c3a505c4150036 0x3caa4c6c517131a 0x13345ed4a758962))) (q (q (w 0x6fc43a8aaa9677 0x17c47294b63800e 0x2fd611c8dc097b7 0x314670a829313a5) (w 0x267a633c29d1d09 0x322615e8303050e 0x346a649c1a707dd 0x122c3a94cc78ada)) (q (w 0x13d2245c17902fa 0x6ac0f044f580be 0x76e0eb81da8ea7 0x34c266ac08f1501) (w 0xf046e286f30d22 0x33a611f80f699c3 0x2452677c8911e15 0x248448e891b1e66))))))) (q (q (q (q (q (q (w 0x29e449e4915922e 0x16f622385bc9243 0x234a53cd07b1209 0x1ac4634cf58632) (w 0x33e6203890880d7 0x417a687c01b134e 0x85c81089bf035e 0x348e71289409a3b)) (q (w 0x7fa696c2bd0cf5 0x41c40b1413d827a 0x24fc24c85b282c7 0x1de620587788b67) (w 0x225c4aa901319a9 0x341c47b4cd583da 0x11de23b8e209a0f 0x34be1448ac504a5))) (q (q (w 0x34c60f6873520e5 0x1caa699c1410b25 0x267c19c84e51a42 0x102c6c7802b060a) (w 0x8dc3aa8995018a 0x292c0148df69a87 0x26546cc820b1a86 0x350e39a84051212)) (q (w 0xcc41f6903f14bd 0x2a4c5de83070672 0x3146fb80030c8e 0x1014484820b0406) (w 0xac4cf8c808c8f 0xfac4fc8a36977b 0xce42938c3b057a 0x32f426682bd1452)))) (q (q (q (w 0x6d40048bbd1972 0x191c10a8a43037a 0x242410582370462 0x84a202c0c5080a) (w 0x191e06289dd0226 0x1cd46a184051b31 0x18bc5af44059232 0x300c25385131fce)) (q (w 0x23aa253c4370876 0x32f2202c40f080a 0xc7f4462f8056 0x1abe35783509487) (w 0xfbc4fc81d71aad 0x262c27f4b5f87d6 0x13342804bbd92b2 0x33744aa44cd8a06))) (q (q (w 0x255454088da9903 0x1bac64249559282 0x22fc047813c9503 0x4f645c88891142) (w 0x4f2444c237190d 0x4f60ff8e8120ce 0x24144888f33120d 0x308a45cc90d1216)) (q (w 0x115465c48bf8bde 0x17bc62e49118a2e 0xc3621c830c9847 0x3e82643c9650429) (w 0x3f6c8104cdd8632 0x1fe085807e9a87 0x268239ec73d1d29 0x102c83349a1881e))))) (q (q (q (q (w 0x134626d84d09a8f 0x218a26dca6b1fe5 0x101c42548638816 0xede39d83b69097) (w 0x2722419c8330809 0x104c4d549c98826 0x29ae0f68fa49357 0x3ca2506c4111419)) (q (w 0x94443944138826 0x2626085898890e7 0x403a6a7ccf91ed1 0x15e42064d698e6a) (w 0x9619a8024881b 0x3202290c4390a41 0x8e46184c818612 0x27a64f489329863))) (q (q (w 0x33fa6b9c2391fb9 0xaf452f44098812 0x21639d808494bf 0x108e20a801b0845) (w 0x1e6a39dc7391f71 0x10ec290479b881e 0x30c60d88c308a43 0x278267fc01b2079)) (q (w 0x31ec36f49e184a2 0x35de0618eb098f7 0x8326c0c1551b0d 0x174a6c3cd3700be) (w 0x367e1f687290db6 0xffc02480110f4d 0x26e43e08e8d16e6 0x1f1c4cd87b30842)))) (q (q (q (w 0x1cac34b8e409b53 0x256463084fe9b83 0x19b44cc82f498c3 0x37560c988c29b9b) (w 0xca63be87a30651 0x1b162e786c51c79 0x1e842778de11249 0x4c602981308efb)) (q (w 0x22ba3d0cb571f89 0x27e412942198432 0x1adc7cb86b28f47 0x5d66a8868d02ea) (w 0x25141da813b1351 0x7aa346c8db115e 0x7160e581c500aa 0x5fc0be823f0081))) (q (q (w 0x378611d81e4924b 0x23c270cc3b512f5 0x235646a8917033a 0x8a5d3c19d174d) (w 0x16c0e54e21856a 0x22bc09d8b449c67 0x1e9e1bc87a69c77 0x323a2dbc3250b6d)) (q (w 0x29744a0894512be 0x394e14a88e4991f 0x398e48783af12a1 0x236c49985b31231) (w 0x301423d85228b67 0x39e635a86b90d2a 0x392a73dd07103f9 0x13b2725c24d13e2)))))) (q (q (q (q (q (w 0x31d42764e819c4a 0x3a0e0a98fd698eb 0x236a74ac96f2049 0x28448f4e9f9d42) (w 0x3aa444b4ea191c2 0x54c08f4ac99592 0x7160e281e49d53 0xc1a756c4470b19)) (q (w 0x117c65e4e279c4e 0x177469c85e09d63 0x404c701821a9a73 0x3b467ed82469d93) (w 0x6d44164eeb81d6 0x379c2c7482d933e 0x3c4e0a688dc9e17 0x3c6612a825f14fd))) (q (q (w 0x31e62b6889118f1 0x230c4848229112d 0x3c7e18988788453 0xf7c02782cf0f21) (w 0xccc1294f2987c2 0x3aac01f4f2b865a 0x2dc6b44f2f842e 0x236407a88d70a66)) (q (w 0x17c42fa889112de 0x33440bd88e30bc6 0x1409389651d7e 0x40846d388e39c7e) (w 0x3cbc01d8f2b0036 0x3cac7978659042e 0x408232cc24f049a 0x1d4a6b4c2171d56)))) (q (q (q (w 0x394c4bd4753824e 0xe440c186e10b4e 0x369e472801b0e6a 0x2c6e55182511636) (w 0x5e479ac1351351 0x2c6c1a983851ca6 0x2a8c095801b0e6a 0x5e40138e589637)) (q (w 0x26c466f8d8b0012 0x39458d83d505ca 0x4ac5f38eab0676 0x3dbc01a8da681cb) (w 0x4ac1c4838d07da 0x15c47558e3f1546 0x5924d8ce3f04a2 0x2fd441c88e31d3a))) (q (q (w 0x2f0c6778c05007a 0x4ac755801b0be6 0x24602883891c7 0x238c3948cd10dea) (w 0x2f9c09580e51362 0x2bc01a8c1881cb 0x3cac1298e710012 0x19646b48be701ca)) (q (w 0xdd2072c2171e5e 0xc6c6e94115822a 0xc65e43758126 0x2434598894e8cb3) (w 0x1c0437b872691c7 0x2c6e5fb85fa9363 0x2cc60c0838b02f5 0x24ba5f3d05d03f5))))) (q (q (q (q (w 0x2fdc5384c198d2e 0x16b41dc4a718036 0x2fde1538c768773 0x39b2668c34510c1) (w 0x35a63b989e31722 0x369e04b809d10ed 0x374e571878d1a3d 0x3cae45683ad120d)) (q (w 0x1a9a797ca150401 0x16b44514f3d8632 0x294c6454f4191ca 0x2efa529c53318ca) (w 0x3d561f683ef06d2 0xeac64d8f230e91 0x2643cd4f23874a 0x51c74b4f57854a))) (q (q (w 0xa0c13c86209d2f 0x10f458786c69ebb 0x3da62f989ba8d8f 0x230a0bacbd902e9) (w 0x89e4578909044e 0x3dae47d860711f1 0x19627bdcb4711b5 0x3141838cad0056)) (q (w 0x3e1615389a08cb3 0x32527cbc3bb0cfd 0x3b047578d6502a2 0x1fa42784c95967e) (w 0x3854628834a9d5f 0x3ea63c982b09f4b 0x3ee63458bc11761 0x3af44c28583073d)))) (q (q (q (w 0x2604310860d1036 0x160e3c187b30e6e 0x85c1148b41137d 0x3f0e77b820e9d7b) (w 0x19fa7e9c63b1f31 0x40424b8c67912e2 0x274a384c5330e12 0x15bc3544fdd88fa)) (q (w 0xb6467684a08adf 0x23c2044ced898a 0x15940bd4fe9862e 0x236479988de9fe3) (w 0x23c4704ff391ba 0x3a8c4d34ffd913a 0x249c2fe88da9d47 0x17f644b89331286))) (q (q (w 0x15ba189c3131b91 0x250400d831912be 0x403e7f48782a013 0x2bf280cc7fb0b1d) (w 0x220444b4afd8042 0x3f8e5878fe2a07b 0x123a7f8c56b1fe1 0x7da22bc4570072)) (q (w 0x400a247c1170226 0x19a801c003017a 0x2cd42548073153a 0x93c3ca40678156) (w 0x123414c865e80e7 0x12a628d8afc891b 0x83225fc533097d 0x3bda3cac1a5014e)))))))) (q (q (q (q (q (q (q (w 0x55c83c4b35834a 0x226c192890ca0ab 0x416e1178794a0af 0x84c10a8231171d) (w 0x8c46cb505d82ba 0xc148008272a0bf 0x1419b80b3046e 0xbe017808ca003)) (q (w 0x23645789791289 0x25e649f8b1b1231 0x7fc0fd80891da5 0x211c3434b1b8816) (w 0x418e7d1842aa0c3 0x782832cf17177d 0x2e5c4d450678716 0x1e7c17882f31e2a))) (q (q (w 0xc242174f158f06 0x3eca78acf1520e7 0x279c6204fb394ea 0x173a620c737150e) (w 0x20240cb8b450206 0x39147d2507b934e 0x2a845af8d6c9c8b 0x1caa7d2c2bd1b72)) (q (w 0x694517508597ae 0xc1465a8d02a11b 0x9a419a8aae9a07 0x844cf4aaf8ca2) (w 0xed41cf508f804e 0x34ce2d68d32a127 0x11f284ac2bd1099 0x1bd43945097a04e)))) (q (q (q (w 0x14d40a28806a133 0x201e2f18f008a6b 0x427628180651979 0x11a44a980651be1) (w 0xbfe14e82fea13f 0x1ae4182862d0a01 0x33ae22a8cea8c5b 0x26a272cc26d1cb1)) (q (w 0x6c5a28ef507b2 0x1fc44d643d9882a 0x2b6e21b8adaa14b 0x2b82098c1310421) (w 0x17c429485dd0922 0x14c43664ae19fb6 0x210449887cf06b6 0x1a7c3448bc7107e))) (q (q (w 0x13400982d70502 0x382417a8d2508e2 0x1cdc4c087830f3e 0x23fc2628ef115c6) (w 0xa8c33442d78c0e 0x12447cb435b8d0a 0x1a265ab8d548a63 0x20fe387841d0d51)) (q (w 0x79a420c6ff1285 0x1c044a14b578be2 0x3e5e1bf87489aab 0x318c55787030049) (w 0x42ae30a89e107a2 0x31a610280bf18d1 0x2c3c12081b30b65 0xa5c35c850501c6))))) (q (q (q (q (w 0x367c1c686ed07a2 0x2e6c21782170e6a 0x614040842b11da 0x16ce71f89e507ce) (w 0x6140408a5d1a61 0x10ac4768b9b0b66 0x1cd460d50ad914e 0x249c85688e5205a)) (q (w 0x1b842158b9b0746 0x23b471f85b30ae2 0x228c39c8d309837 0x16cc60d88b5116e) (w 0x10ac4768b9b030a 0x16ce0408701114e 0x249c1a98c6f1f21 0xe8c21782170e02))) (q (q (w 0x1bfc73547398856 0xe743d887fb0b26 0x1ce447287350b5a 0xd4c4e08f4d1f22) (w 0x20417e85b307da 0xaec21782170746 0x23b45cd892713ca 0x16ce38088a70856)) (q (w 0xf9c12986ef1b3d 0x16ca39ccd2f0512 0xaec39c830518d2 0x10bc21588ed13ca) (w 0x227c04889228b67 0x23b44f885b28e73 0x1bbc6d148b78856 0xcc419582531982)))) (q (q (q (w 0x140245bc8b70672 0x81468d8a8d105a 0x36e47d285d50972 0x1ca465381d71642) (w 0x13f461d85269837 0x2417d86331fee 0x184c15e8a451c4e 0x16c318887085f7)) (q (w 0x13f615e83eb194e 0x236c4a08b870f81 0x81469186fb14ba 0x13f4004826d133e) (w 0x306c309867105f6 0xaf40c281d719be 0x15c43408691194e 0x22dc49387270e52))) (q (q (w 0x35b410b83370612 0xbee19c833104a6 0x13f646d87350e49 0x24ca318c217124e) (w 0x24016843f14aa 0x6d46f38c3b008a 0x18c411a81bd0406 0x22dc4a185e303ae)) (q (w 0x2502318c185124e 0x24fc44b89331066 0x22bc6f381411d46 0x249c45b8235037a) (w 0x1cac34084fd14ba 0xc244938a5d0c62 0x1bcc6b68217066e 0xbdc17c82bb053a)))))) (q (q (q (q (q (w 0xe241f68185109a 0x94c17d90950672 0x2e5446d42fb8662 0x249c1208f3b1eca) (w 0x3b0c18244fd9286 0x75c27e8205036a 0xe340c287290bc6 0xaec21790ab158a)) (q (w 0xaf460e89f1115e 0xbec2158d6b189e 0xbec6b58705116e 0xacc54d42fb916e) (w 0x236a17dc8b705f6 0x13f64758d3b19aa 0x13f47fe904d15a1 0x367464644fd91d6))) (q (q (w 0xb6c215825105ba 0x1bac3b146319536 0x2702319c9cd05b6 0x30ec37685c116b2) (w 0x7640de83eb0e4e 0x3d545df83c705be 0x27bc216842f1986 0x18c412882352086)) (q (w 0x5340478f2e83b3 0xd4c46d889716e6 0x2efc1d1818507d6 0x249c2168f55199e) (w 0x2ab4475863104a2 0x7522e0c1d905f6 0x3dec1a983eb0572 0x170410b81d9124e)))) (q (q (q (w 0x23c2cd47638746 0xfb41a9889711b6 0x23ac4938763030a 0x8fc10b81d905f6) (w 0x41c23b1c3a30b82 0x61446d87c114ba 0xb6c16f83ef1b1a 0x85c3b1842b1a52)) (q (w 0x249c55681d90b82 0x22ba0ecc63105f6 0x1706556894516a6 0x34a416f8d8d14ba) (w 0xd4c17d89270856 0x18c40ec863307d6 0xb7c37c83d085bf 0x944126863103b2))) (q (q (w 0xfb41a984fc83b3 0x42c37d824103ae 0xd0c14e82fb114e 0x2efc0ec82531b8e) (w 0xb7e37986f91542 0xa741a186fb09f9 0x1be41298aa11b8e 0x42c0ec88a705f6)) (q (w 0xb400444fd86a6 0x13fc61d846388c6 0x19d416083e71a72 0x2d7c33f463182be) (w 0x3a437d82710c62 0x3efc11e80eb01c2 0xe141b3842b085a 0x299437c84fd049e))))) (q (q (q (q (w 0xb7c2b8872705f6 0x4ba074c10b03b2 0xe42097c575021a 0xd0c1204271877e) (w 0x4bc13882531b8e 0xfb41f5906503ae 0x3a60ec82df01d2 0xa3c149856d0e41)) (q (w 0x9c41298d1b1b8e 0x410c1f68ad5025e 0x1c846508cc6825f 0x371c14782930cea) (w 0x410c1298aa11326 0x9c608585710e4e 0x10ac21682371f7d 0x4bc138824f070a))) (q (q (w 0x2692097c10b0e4e 0x2f042fb427183ee 0x1400382c704e2 0x15cc411899307ce) (w 0x1bec5b0846284e3 0x6d410282031876 0xfb47208ad5192e 0xa1c148823704e2)) (q (w 0x94c5508bbf1b8e 0x4bc37987230ae6 0xbec53280e92086 0xdd2074c6f903b2) (w 0x24f463089191a46 0x1bec47588971282 0x1bc40858927040a 0x371c1a18bbf0e52)))) (q (q (q (w 0x390433a83ed04a6 0x2a8439582fb03b2 0x4be37c80e9181a 0x9c644b841311b5) (w 0x2a845df8217053a 0x4bc45388eb181a 0xd0c18486f905f6 0x3a460682531b8e)) (q (w 0xdd448c412f83b2 0x23ac49e88971282 0x3d1c3cb42df9a46 0x101447582f11266) (w 0x8544d2808109c2 0x249c4a1824106a6 0x1a442ef807b03d2 0x259408782c70cea))) (q (q (w 0x264c1f38005000e 0xc241a1812f1046 0x2a845df8dc7053a 0x1cac60686e104a6) (w 0xbec37c80e90e52 0x313c83140e983b2 0x3e8c4fd412f9542 0x278c7c741e9885e)) (q (w 0x7fc4d58773053a 0x367c382437584be 0x10b44fd838d070a 0xda46cf446381d2) (w 0x18ec04644fd8dde 0x251469d893d1282 0x1b4c382408d94ba 0x18c60a088b48aeb))))))) (q (q (q (q (w 0x3a4493808d11d5 0x18ce17d8aad05f6 0x41623b1c57b124d 0xd4c56f89a1019a) (w 0xd147c08e41127e 0xc438284fd04a6 0x8dc46188970246 0x24f40ec82fb2086)) (q (w 0x25141da817102de 0x9fc4d04031842e 0xfbc3a1829d0ebe 0xdd40c28049011e) (w 0x3401888db141a 0x164c2c780fd08e6 0x1dac3fd816f02e2 0xe7c3d787b113ea))) (q (q (w 0x34ec49e88af076a 0x2ab44758217128a 0x3a46f384630c66 0x363b182fb124e) (w 0x390463183890ae1 0x6f46ba8d388063 0x164c21f8bd2819b 0xd4c1ce87b10ff6)) (q (w 0x307207ecee71c82 0x48e72085710da6 0x19cc31b843f17d5 0x48c37f8c4f1626) (w 0xa2414b80fd14ba 0x233c1a1842b0746 0x9fe33a8b5e8247 0x13f41f683671a71)))) (w 0xf2438a81d904a6 0x1e4c0e914ba 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(6,1035945574992928920),(13,1572993),(14,86440483710397902728937489),(17,1035924683063902376),(18,72846304045474638944657577),(23,673463562802440916150704545799),(24,74962330121231250234917036),(27,55616823422433217888854151),(31,105563720712225),(33,435805674616520401644369838214),(43,6494024117452704669832),(51,936862535705043083),(52,15717511525130361974661126),(53,916146356987535491015058538524),(57,1080969475833340048),(63,136905372663886),(66,8117112376369988747320),(69,1058448728581857422),(70,74962256289173872434462767),(82,23575750664013640577925126),(102,8929210537655118815391),(108,106115221414045),(109,370240508544743051130977787889309097984006),(114,6899870500373311791134),(116,1121513967912968344),(120,586846450401634976841080094856),(126,180358804383266701862592339568289394464866423445848086),(133,16712081601),(138,133053390676119),(145,2765606857596250856452771237386197340682641430),(151,73148867393137989752537232),(152,445706777042293249384404631691),(153,534854175943384603354314457224),(156,747786514375157155654841786382),(158,3189297876003719341564240121718719029249826830),(175,117658348617879),(177,38688983814345163366719502),(186,8892389113699075989684),(207,12765664863547799822362),(225,981871590655615111),(226,544759510605645776477924524178),(227,96218408665137),(234,1917101),(236,117660697714861),(237,66800826086393288456257672),(244,74962256122552785749344400),(251,1058466323049865370),(252,932333094467477639),(253,10551816850933027127318),(254,10551816850933027127310),(255,10551816850933027094542),(256,10551816850382935736334),(261,12550668351),(268,85772107784223),(269,86871888756769),(271,711654513233231905),(272,75264524574545525981036622),(275,105563586494497),(276,105563586428961),(277,83572547919905),(290,132503701938349),(293,222104838832168),(304,31131758528153741401669642),(312,47757882753269704207630358),(319,71637525696214962932031646),(322,1058448728581586990),(326,128104850071694),(330,864777997994369054),(333,96721149956649935203401760),(342,17531121683048928624328710),(347,102815948316811),(353,6862972516324592582815),(354,73148646149317538956542123),(363,21269980679566345038796327002541735974),(367,8855473096556255772759),(368,130302598029450),(381,117660697714863),(383,792729752825872427),(390,16711901397),(393,594263812443374558039622746144),(403,33851841631294956146851856),(404,33852284366665173325643792),(422,4868293345967603203088656224075916),(429,13355951674954057474093),(438,133603213394067),(439,35063092006408789804146735),(442,463020706820195251430258556942),(475,96718529974004235079254033),(476,8356949506672030891834229574074393),(477,1859799),(484,2676380739096680961971996737819484531242295318),(485,118209916428351),(487,136352328261784),(489,136351858401432),(492,19647332230746030561550358),(495,1414163272303001642),(496,1414163272303001626),(497,1414190210337841178),(498,1414162721943142426),(500,2616718075720597477497947250090026),(505,132506923409581),(513,2250764014361208225820),(514,639039),(516,1072094762045659914401258659854),(518,103371201069098900751310918),(521,14508844018487257410486289),(529,11806208975238779502624),(538,220457719136328),(544,225331384385924658206408327174),(549,79170139185167),(552,12027736552154121953286),(555,70125667467950870095929479),(557,8560329705973458714759),(558,1040449725315760270),(565,986400482003247251),(566,1751915099662180358),(571,36271648864106050285371436),(574,132506923442376),(577,12359597778403638689806),(580,792727003308638254),(581,66800678634040638034854036),(582,136355549880457),(583,1058466322848080019),(589,27506161805062804009533446),(595,132506923425997),(596,1085481319784390791),(604,995415378242396298),(607,319423290110645817527809540118),(612,1630361895557636173),(613,124523344331401877609070604),(614,113813212414094),(616,1090001416650145997),(617,16308871297),(619,11437499273745889804310),(621,990912328639283339),(622,1080969473349263407),(623,39216688545572550453204164969797755020),(626,130307833077937),(628,1504246261309063238),(629,788221204657979531),(630,1504246261309063182),(631,1504246261309030414),(632,1504245711217672206),(633,986406529787314318),(634,119860794843279),(638,16308986037),(645,9150287688078612226075),(646,2454451368833296762613055762251793),(647,1824019977129828369),(648,1288108114348081183),(654,72845344589573134576918664),(656,131955691233486),(658,96218677321870),(664,129207046062155),(666,57496048109911269118097682656053641235),(668,14765662413),(674,1094495120404332698),(685,112443752355270242096021554),(695,4722875446807511941168),(696,134156526633132),(698,1117027413199077555),(699,73752592536779443454320793),(701,10201260055),(704,11142315338119512449038),(705,174244678749413909686316129146864440541222),(706,1085481323139809415),(707,1396207697866981398),(709,65977879126102),(710,1540279456911474758),(711,1540279456911474710),(712,136352327991353),(713,1540279456911376406),(714,1540278906820018198),(715,1117005970171084857),(716,537330963343554408828233695367),(717,3209985697894533160974),(718,14698586266),(729,8965986917367074381976),(731,2596448044912359161173876716863505),(734,103367400792108542871592982),(736,9150368770466574426162),(739,2039910),(740,1558296054712647754),(741,1558296054712647706),(742,1558296054712582170),(743,1558295504352788506),(745,9003105606939358675099),(749,10552249212989996220430),(764,7018560508610361091499881717309471),(765,12765628834750780792858),(766,40213568967673396211968884720204636192),(767,38689869460746877604061231),(768,3247018808625517027354),(769,4722722293080878473238),(782,1612416766616289350),(783,319414827224039603757669146641),(789,8892380109248801398926),(790,8892267506061763010702),(791,70730204160208885702017159),(792,1080947480969535511),(800,36573880323514957748928556),(801,1612355193965133865),(803,932341340871843987),(804,911232676960712175905661231149),(806,2039894),(810,9002839869819446337689),(811,1085481323140030609),(812,70730646931628243079741599),(813,616567892894588971334980010152),(818,1117025214175510701),(821,16644440121),(835,7464226349789387355817909219360840),(836,38689574240771459292643390),(838,9150296712872536293426),(839,1085496717980688557),(844,1121528812594897041),(853,1121528812326690989),(855,71636566415978035972210832),(866,60154584807748857885839356254906302490),(867,9187564032779678744752),(872,136355885244596),(875,1117013116661907613),(877,16309313723),(883,931043344366741608341088698420),(900,36574249208860685067837471),(901,1058442131310518414),(902,931043344366741608341088960596),(908,576523978181787674),(911,1932092074401251350),(914,4722758330124234645530),(919,1080966172868739123),(920,3449191),(922,1294399),(923,28455206974),(924,9150512881256066441231),(925,4464621029226359275576),(926,11806425149670160719904),(927,1089992070465740946),(928,12483190835),(929,216055242899462),(930,770203507882049675),(931,218254266155014),(932,213308745809960),(933,34456636623030742931537938),(934,222652312666118),(935,224851335921670),(936,224853617901608),(937,6899802945829683224716),(938,936862535503962271),(939,8633913987295756763182),(940,1085485721589465289),(941,3547451),(942,8080642281020750913695),(946,8633913992245169840270),(947,3547409),(949,3514649),(950,3547417),(951,3383583),(954,1558366973212639258),(955,3514655),(956,4722776342873476685846),(957,216057524879400),(958,827014676889565655717609332750),(959,220455571390504),(960,216059672625224),(961,28992077886),(962,4169256928722756689952),(963,3186983),(966,1802357),(967,164380478373928),(968,32038452888361113923944458),(970,5903674262249538723979),(973,576517380306714638),(975,3547439),(976,316946806011882599434980302862),(977,120958292951208),(979,34456525938062699905761286),(980,9150670557827942711496),(982,18740195094632746619027478),(985,3547447),(986,1035924132972388494),(987,3187027),(988,136895305277523),(990,113257751429198),(991,13208332681419566997551),(992,1288077324331507738),(994,1053963273715146890),(995,3547457),(996,3187043),(997,3099395317538511470598),(998,4722888963653842223154),(999,218258695880776),(1000,3252597),(1001,222656742391880),(1002,224306009833544),(1004,3318087),(1005,15052930516600733884422),(1007,3285347),(1008,134156593750236),(1009,86441110967258649601458198),(1011,3481935),(1012,3514703),(1014,995414828620832910),(1017,3383639),(1019,3449175),(1021,3514711),(1025,27808651491856696322809878),(1026,579425459774628592790428836040),(1027,12416622685),(1028,3514715),(1029,6125881982250684735367682497757198),(1032,1824024375511933004),(1033,1085497266461343889),(1034,114363101438023),(1035,2596373760651725951946609912168479),(1038,120410886070429),(1039,1085496715766096047),(1040,38689869393186286123597850),(1041,134706416214162),(1045,136903896170696),(1046,581891969423525057927769604234),(1050,127006478893120),(1052,62870636662092568835793031),(1055,62481180045574414184449226366842839073),(1056,1892466),(1058,100949254004974105169363023),(1060,8633913987296629211182),(1061,11142342363015744405542),(1062,134702725243050),(1065,38689611206323248063561770),(1066,8634112159971199967296),(1067,4722848401019082522671),(1072,1085494517749383337),(1073,96718788228419618752167965),(1077,132505983885488),(1079,14832853192),(1081,1085470326950109358),(1082,14161502355),(1083,27506272503542194532073478),(1084,4722659250934311682080),(1085,3383667),(1086,38689869460746876731506730),(1087,28186771518),(1088,4722659247634904252433),(1089,316947410474810426097557692478),(1090,4722911482202070597657),(1091,869290946692645017),(1092,932351236409311377),(1093,8633913992243559088167),(1094,66496823744058005826723980),(1096,14832836817),(1107,117658348617751),(1109,508942496047685664),(1116,7505090787060779112545626662371378),(1119,1089991520709894349),(1120,8634062628074900676755),(1124,8855274911783164182555),(1125,106115221364881),(1127,11678236735),(1130,8043708259925788049435),(1137,6490985162157264657978612146110496),(1139,1089973926577258642),(1140,70125667467947568205463687),(1142,106115422871725),(1145,9150548933144977547322),(1151,4722848421910810181674),(1160,8892371088854870253727),(1162,7505090787060779112545627602010162),(1168,128658296430691),(1170,4381495708741934918596408827347078),(1172,8053899350),(1173,74962034761631049268445336),(1175,1085497268072218825),(1176,213856219643910),(1193,8486466158039661658246),(1194,4868209155767954962844161310638094),(1195,113813010628689),(1196,113813011112078),(1197,11142342353119804121105),(1198,73148646198841733774966831),(1199,136354877808745),(1200,8486340029205837258813),(1201,6420237140058287759494),(1202,12550594707),(1203,1058459725644046478),(1204,1058459725644292241),(1205,3449209),(1206,102260688543771),(1207,119311441690777),(1208,39050656700918794710910926383992922126),(1209,13872496542763753201752),(1210,8486484160886587252763),(1211,27717009470),(1212,70729761082525511001292826),(1213,4722911482202137542712),(1214,3383611),(1215,3099395317540793450536),(1216,3481959),(1217,38689869460746876463071270),(1218,4722911475605067776056),(1219,34759864332729216101974038),(1220,1121528814138654798),(1221,128656887840945),(1222,1085496717511106767),(1223,1094495670428688586),(1224,8523382166934332252302),(1225,133055068405939),(1226,932356186829086879),(1227,116562259992721),(1228,2973999),(1229,3547423),(1230,3514641),(1231,1058448728514674830),(1232,1360143715536330794),(1233,11806425149669892284448),(1235,28723642430),(1236,576494840922390550),(1237,14206428078128464511811598),(1238,846853145309220564801958363154),(1239,8855301932278463569979),(1240,1117022464390103220),(1241,869296994677686418),(1242,27918860446),(1243,2176945508470663233542),(1244,1288077324331507726),(1245,16309256405),(1246,12322888959833724805134),(1247,105563720646689),(1248,1094477525801844870),(1249,1396182409300820006),(1250,72846340956976084891861126),(1251,1062978716488294539),(1252,14508844018487257410519054),(1253,102266997989522),(1255,2629947),(1256,88521223381056),(1257,132506923630800),(1258,7490080713748104462364),(1259,132506923581642),(1260,869296444452176025),(1261,968361891486441614),(1262,932341340871843994),(1263,1085473625417785504),(1264,1117025761045717165),(1265,3449143),(1266,102816149790890),(1267,3481963),(1268,579421832443650301207683489839),(1269,3416379),(1270,86871082655759),(1271,120959232483488),(1272,106115288629401),(1273,120410416455834),(1274,3481903),(1275,72543482209186732198461582),(1276,14765433011),(1277,1116998822540869784),(1278,720663361889640587),(1279,113810124955694),(1280,87420771614766),(1281,120407194820742),(1282,3383607),(1283,1761382),(1284,38688024520591390814707734),(1285,23878683293374124153634847),(1286,2066206490635576492054),(1287,1292581477406097430),(1288,576517380373864462),(1289,3088727),(1290,2547999),(1291,963857192078991494),(1292,544997681681260576),(1293,1035921382918176814),(1294,106114617548960),(1295,120410617757896),(1296,16644571193),(1297,932333094467510411),(1298,932347937941610635),(1299,869293696008708264),(1300,932341891634380959),(1301,213310893555784),(1302,133055739748507),(1303,788217906391629963),(1304,720663362091032723),(1305,842261101920067731),(1306,2596430713750923641065848084676640),(1307,106114953126063),(1308,10801235121238092166484008581652889606),(1309,6490952961510737668298525853024288),(1310,842260551895695494),(1311,102815008776326),(1312,788217356300238987),(1313,1035945575932190859),(1314,1040445325121503367),(1315,1085496716370075823),(1316,1572927),(1317,932341340804694166),(1318,132504104665263),(1319,986406526632845459),(1320,3416411),(1321,284754017687192385712879280150),(1323,968388282987126926),(1324,1896072624640409638),(1325,1121502422168363180),(1326,16644964481),(1327,73148867393137990088122539),(1328,106114953109664),(1329,106114952986670),(1330,2040035),(1331,132504104575136),(1332,4722780864068645797914),(1333,708167596529302768272017711126),(1334,8486484121853924925523),(1335,921139219294373828201833463858),(1336,4908922545916147892858507464523802),(1337,13208413754460270542886),(1338,1058470171944542347),(1339,8633787858466026315806),(1340,846816881224440323224990384150),(1341,130303873360014),(1342,119857236664347),(1343,93469629595694),(1344,1121529913986072753),(1345,9150670557827942449320),(1346,8486340030308973068315),(1347,4722645723640808783886),(1348,132505715417264),(1349,8892371093803075444872),(1350,131955691233424),(1351,134702590853272),(1352,1035911480333361176),(1353,96768768532615),(1354,129207314784410),(1355,1040445877024571527),(1356,113810124980367),(1358,114363102224523),(1359,1032508187134746197703323435050),(1360,133053457793194),(1361,136905305702581),(1362,3449203),(1363,132506721296433),(1364,968376734893449369),(1365,8634062630277010899082),(1366,1425471),(1367,8892371099300633370793),(1368,986376289995858059),(1369,1121502421899878560),(1370,1035947767102824487),(1371,986406529786822795),(1372,1058466322915647686),(1373,968387732895285383),(1374,65289669010057027776749704),(1375,118208171532426),(1376,136355885252787),(1377,113808983597127),(1378,102816753819802),(1379,968380033428299918),(1380,86443509120557671845666838),(1381,101716906614956),(1382,8486488679886492393677),(1383,18740416464568830388387854),(1385,38689574245281106435366974),(1386,120409074057375),(1387,8634067138824709456076),(1388,120409073991839),(1389,1117025214175772877),(1390,1918659564040838266886),(1391,32340684347767820887670790),(1392,61484137579594074254026127533993844763),(1393,3416435),(1394,1085496718316282025),(1395,3416427),(1396,129754922918058),(1397,10551947485560669732895),(1398,91277847263391892178780174),(1399,106114416091289),(1400,15347970318344586051598),(1401,455612715245090992391564951686),(1402,1117021363334103097),(1403,117657945956491),(1404,986394431937814670),(1405,7895922620561037049995),(1406,114363102060679),(1407,986402128519168139),(1408,132502963167313),(1409,1053944579265749130),(1410,1117027414004564148),(1411,8633913992245169733770),(1412,136349642924089),(1413,313095504809186272934324138565507451306119),(1414,968358042658816138),(1415,132505379938511),(1416,10551803340134145040406),(1418,87421510336535),(1419,1612345298024710191),(1420,932333094467453063),(1421,117578587760862821385158673),(1422,93468824068147),(1423,1414193508939948058),(1424,129207784136843),(1425,136350247673913),(1426,1058466322848465038),(1427,34760602292582298973306927),(1428,1103514963975757970),(1429,8892393606303452627088),(1430,8670987616130876784779),(1431,16174678125),(1432,7969808679346279465096),(1433,132506923581610),(1434,87421711769734),(1435,958573),(1436,102815948423283),(1437,7564079388915934544008),(1438,129207784562893),(1439,788217356233130129),(1440,986376289995956366),(1441,38991104701387015081836566),(1442,4722645723640808816662),(1443,3209985697894533160986),(1444,7302553858654636807933865931202600),(1445,869295894494912657),(1446,87421510402081),(1447,576523978249035802),(1448,576493191252230170),(1449,4722911466257474011161),(1450,114363102478471),(1451,986376289861714060),(1453,136355616497779),(1454,576494840519639062),(1457,1053962723153895571),(1458,13208413754460270772294),(1459,70126220951338424833982641),(1460,129758143275051),(1461,94904624852840169098043423),(1462,12765561280205473407007),(1463,891425031574052344718489616454),(1464,15839436981),(1465,1396163716999168031),(1466,8707921672962785788108),(1467,12766061192959392145434),(1468,87971601760395),(1469,86441110967250403264249873),(1470,11806425149669288181785),(1471,1058442130840871051),(1472,102816283877533),(1473,896304297448423559),(1474,26297235985448724523532298),(1476,1053937981860438159),(1477,66524815949856),(1478,186368428949510),(1479,981886983818403975),(1480,12953452601),(1481,936862535235395729),(1483,12953321529),(1484,121510599188622),(1485,136902151184556),(1486,1085473625216508057),(1487,316944992623171196288982704190),(1488,579425459663930110651060027592),(1489,129207784521837),(1490,12952477745),(1491,104576031409769848825667615),(1492,27506272508047443628711954),(1493,297140370178357800864439533615),(1494,299607786669183913019509448718),(1495,104576326629737570555781146),(1496,8892389113699881304268),(1497,7018312956572696246439134701535258),(1498,968361891486376071),(1499,87971601694743),(1500,1121526064285843656),(1501,1837530776011939919),(1502,1053956125815611534),(1503,106114953076896),(1505,14832697501),(1506,1085497268071800977),(1507,4132561606655254822952),(1508,132504104468625),(1509,111838699712602522761609266),(1510,132506990485703),(1511,132506990485680),(1512,1085495067505336465),(1513,1053969871657287846),(1514,1504253408134668358),(1515,130305953980587),(1516,1085496717980950733),(1517,120410080764061),(1518,198465338834984),(1519,995415927796752562),(1520,16376365165),(1521,120409074057373),(1522,132506923507913),(1523,227808473316451472254693490710),(1524,8929215044004330766538),(1526,38689426653311919024750614),(1527,8633918497494803005611),(1528,599233709255209296722970951818),(1529,599233709292125307270466224332),(1530,65289410557456870878118033),(1531,4722848401019082498074),(1532,205062408601640),(1533,1085473625417654417),(1534,747764146627700804244639965211),(1535,96718788228419618752159773),(1536,12618090908207934595091),(1537,1085496717980852429),(1538,132505379938449),(1539,136903762043084),(1540,136903761952921),(1541,1094495670428213395),(1542,16711909557),(1543,4722888963654916128830),(1544,14314966168713455632424),(1545,87971601760283),(1546,8892393620597372199057),(1547,15839404232),(1548,1085494517749588141),(1549,40546362808846269415491220849837744272),(1550,9150675063626861584556),(1551,195166803951656),(1552,932333094467485841),(1553,16175030477),(1554,132505379864733),(1555,12027736546106740891654),(1556,8670987639222433071242),(1557,16376488109),(1558,136903963279560),(1559,569517707961641409315949715604),(1560,72845861093901949281116299),(1561,1117025214511390934),(1562,1117022464725639347),(1563,64383048328715367900954771),(1564,289703964160411537646645993478),(1565,121510666248348),(1566,1842034374364004401),(1567,70730204160225930347012234),(1568,34564126666141063593346164052830969878),(1569,106115221397649),(1570,1116998273186873401),(1571,106113610752145),(1572,1058460275534078091),(1573,1094495119531794579),(1574,1058460275534569670),(1575,133053457834154),(1576,132506923434153),(1577,932353985255563403),(1578,106114684543133),(1579,1040445326933483655),(1580,8855419042361449373723),(1581,13355924648406880313355),(1582,16175038669),(1583,11879637135),(1584,1067469673812541582),(1585,9150675063626861543596),(1586,12618090910408166268950),(1587,423399674866911210705611251726),(1589,129205166882955),(1590,1085487371528036553),(1592,16309256373),(1593,16309387445),(1594,1634850650502807566),(1595,576493741612023834),(1596,1085495068377948360),(1597,8966135548799899549850),(1598,1089991520709730461),(1599,205060126621702),(1600,7121271970451505946673),(1601,134703127896224),(1602,134156526633137),(1603,842260551828660366),(1604,1058448728514699406),(1605,12765561280206010277917),(1606,136355684122804),(1607,13873068568094002643060),(1608,32038674276311596202786826),(1609,102815747006621),(1610,8892118861434395500689),(1612,1842004685268148230),(1613,1747432393037717551),(1614,1824007878944710662),(1615,1819489987075645487),(1616,986403780672577695),(1617,120409073991837),(1618,1040428282691068039),(1619,129205167055002),(1620,932356186829086859),(1621,981904030141407378),(1622,1035924132972314758),(1623,896312544523829383),(1624,120960977551507),(1625,8633913992795529773222),(1626,1085463728604979342),(1627,120411087610010),(1628,936862535235526815),(1629,74962403881183750097879218),(1630,8634058125027579117706),(1631,963876433935130769),(1634,8670987648019868237962),(1636,869291496448450713),(1637,106114214731921),(1638,106115020095641),(1639,106114483224721),(1640,1085494517749522601),(1641,932341891634348177),(1643,990879889489027212),(1644,109411608748178),(1645,128108541042822),(1646,72544183090809514660061227),(1647,12550750355),(1648,1121525515402256537),(1649,8523382166934332694682),(1650,968388282986668167),(1651,120410617741466),(1652,62871263855890825760309384),(1653,1085494517682487497),(1654,269898132273184108093777444874),(1655,132505983983792),(1656,83022926962826),(1657,102815075917978),(1658,7084261355171288047646),(1659,15975159617400802197518),(1660,12885418031),(1661,98416425255046),(1662,986402131404865678),(1663,69520835551177540049952810),(1664,102816082509963),(1665,72844237739893265418879118),(1666,98967926169768),(1667,128655344123947),(1668,941366125936386095),(1669,128655343083563),(1670,14832853020),(1671,28724166703),(1672,968376734960574611),(1673,1612398074918617126),(1674,986376289995833483),(1675,1058470171944542378),(1676,1666447868322136114),(1677,134155050057884),(1678,66498004470788910746787873),(1679,13651113095329869389883),(1680,8855432564711244300430),(1681,131955220938833),(1682,4722645732437975711782),(1683,1396179110363332646),(1684,132504104665261),(1685,2974055),(1686,1062978719843836079),(1688,576477796478664718),(1689,1540297598853234713),(1690,120410080518298),(1691,120410080534685),(1692,8929210537655118545042),(1693,15435423783),(1694,716156463526068362),(1695,1094495119666118810),(1696,87421510402063),(1697,8080619765770252140577),(1698,1040445877024710791),(1699,10551803340134145040398),(1700,8634058074443668545626),(1701,1049465171377447046),(1702,1035947225669755014),(1703,747778050492341194612722188326),(1704,129207784546474),(1705,927828394320977935),(1706,1761394),(1707,8154375214119725023388),(1708,1540279456911474719),(1709,7600896314770914394139),(1710,62871226962395530910769183),(1711,7600923336362504347663),(1712,164378196393990),(1713,788217906391597191),(1714,788217906391621767),(1715,986376289995923603),(1716,10589300389802106380310),(1718,8855306452925152616608),(1719,842260551761551502),(1720,96217938935951),(1721,72845934799811251266502796),(1722,120410080764051),(1723,932341891634372743),(1724,101716571013289),(1725,87421443252359),(1726,6899915548466227757198),(1727,995415378779332754),(1728,788217356300263559),(1729,129207784399021),(1730,129207784300717),(1731,66194592298163197122363531),(1732,102816082665626),(1733,102816753819818),(1734,16712098028),(1735,87421577379898),(1736,132506923630768),(1737,224308023312483),(1738,133057081778349),(1739,968361891486474387),(1740,1523775),(1741,1053944578930204827),(1743,134156727574706),(1744,968370137823658119),(1746,792729753027223687),(1747,225331384349031170608812253199),(1748,589390329467408093402989591725037056155677),(1749,55617118610871343442477204),(1750,1085496717980590253),(1751,1058466873409249419),(1752,71032730812578761746538634),(1753,752189109372567687),(1754,117112015798416),(1755,1053944579802652841),(1756,1058470170803527855),(1757,74962403921718345767469234),(1758,13577348635934797389872),(1759,111225640025577860217970735),(1760,8892384606799638446254),(1761,16175161564),(1762,16712040629),(1764,4722659250934043246624),(1765,16376537323),(1766,267427389981714202635886968846),(1767,72845492303137862524829848),(1768,11585037196439035723823),(1769,15385575412619813773371),(1770,85768014356507),(1771,13355929156955920621615),(1772,911198831170329092483483123760),(1773,34759827421229969580310534),(1774,1058466322915647630),(1775,128657693171867),(1776,8117436673482284015764),(1777,1117024664621293736),(1778,136349643120727),(1779,136353804386393),(1780,106115221545133),(1781,96768768655499),(1782,8117342099539577962640),(1783,132504104632497),(1784,8634058125027780444298),(1785,7637861857213501554830),(1786,102816485187731),(1787,842269347921715334),(1788,7969822190145161461783),(1789,65288783476248604570755208),(1790,132505916735669),(1791,75263159357832243644145800),(1792,614088687900872197106937569428),(1793,106115020071065),(1794,1121528814205788361),(1795,16309248213),(1796,13208386729564038815782),(1797,1058466322848104590),(1798,8744810635517526139046),(1799,130305752514731),(1800,13208337187767973437487),(1801,96768767614991),(1802,132506923434160),(1803,4746653365566915461945481910894726),(1804,4722911482202137542681),(1805,96768768565387),(1806,720663362090942603),(1807,8707921672960638042284),(1808,8671005639326553186472),(1809,1085481323139948679),(1810,113259362263121),(1811,932341341542989970),(1812,113811198722191),(1813,936862533691826311),(1814,12953518113),(1815,1058466322848489614),(1816,594282251329500161835642519694),(1817,8043618172539877081231),(1818,8671005660219421343883),(1819,986402128183541899),(1820,12618662937388286410774),(1821,5608386693247015313434),(1822,13355924648408021327914),(1823,129205167063215),(1824,1053945129088696492),(1825,16175038637),(1826,614091408390024405217566900368),(1827,39216972464638030314626379749688213642),(1828,959382731456159922),(1829,106114617516185),(1830,136902151102633),(1831,8043694749677467713692),(1832,13872496542763753201720),(1833,1116998271307816990),(1834,869293696008683665),(1835,1085463728873414798),(1836,8671010148973494280327),(1837,131957100322997),(1838,1117025762656280731),(1839,103367622207080622914215958),(1840,38688983890914605919617038),(1841,1117024661869035577),(1842,8855148803289835233310),(1843,120410617364555),(1844,8080516174183870578843),(1846,1396179110363332630),(1847,767614100101202774585883484187),(1848,102816082665619),(1849,1035941169227751463),(1850,132506990477488),(1851,119860592730187),(1852,8892375595203612434608),(1853,4722645723640808816654),(1854,70729023428980979902242951),(1855,579425458483167335003517681831),(1856,100952906644960378473758734),(1857,64986551913254707258335368),(1858,198094285300995605387404460046),(1859,1630433370859986986),(1860,1117019159478525991),(1861,1085495067438088337),(1862,1396163716999069727),(1863,50179614501320403205255507223513284614),(1864,106114684551225),(1865,106114684543121),(1866,64987289796530653948436616),(1867,11437373172956323430419),(1868,777516413555760094553181634604),(1869,1819518574713471015),(1870,118207768879242),(1871,113260301246479),(1872,8855364983772758269967),(1873,73148055830941897341779990),(1874,1085496718383546575),(1875,16376357021),(1876,64987511238522682488291475),(1877,106114617442449),(1878,12618036865563303231567),(1879,1932087675817869326),(1880,70730204196259672953536647),(1881,1058466321506099357),(1882,102815075917981),(1883,6126025544605040431963892701560870),(1884,1058470171944280203),(1885,10847144907794660253719),(1886,986393881175244833),(1887,1094477525533565062),(1888,788217906391629969),(1890,1914089222441812010),(1891,1058466873409659027),(1892,869294244489199649),(1893,70729798237268071574225031),(1894,716158662213771398),(1895,1058466322915647623),(1896,66196437121191554804023440),(1897,1751932692720738310),(1898,129206509478058),(1899,132504104591520),(1900,869296444989079705),(1901,106114617417881),(1902,792729753094307879),(1903,1085495067035623600),(1904,1396207701826478130),(1905,213857092165642),(1906,1085473625216540847),(1908,132502963724445),(1909,542281213524130139694121042072),(1910,1085495067773886640),(1911,162181455118376),(1912,27918336062),(1913,27717009467),(1914,4722659250934311747616),(1915,716158662817693830),(1916,6530723898583773806624),(1917,4722659249284238802973),(1918,576493741612089370),(1919,14314948153214964662301),(1920,14765465781),(1921,1085469777194246313),(1922,120959232549040),(1923,16175169712),(1924,891425031574052344718489354278),(1925,103372308125965243355119638),(1926,1085495067438227601),(1927,1396182408294162473),(1928,130304208887976),(1929,1035914782559625239),(1930,477893216919587109763339698190),(1931,136902151151776),(1932,93468018663463),(1933,7504788693721075031186426613301288),(1934,106113543675961),(1935,594263812443374558039622778912),(1936,1823983689688825871),(1937,960732746783191983022968004646),(1938,71032730812568315245084828),(1939,1918659564041710788618),(1940,6368939076971017257972522568499240),(1941,981890282084319289),(1942,129206173704365),(1944,15839207605),(1945,111829881547431942942285874),(1946,680113916638330930),(1947,1085497268072161425),(1948,1639371844329496620),(1950,111225898279994890608189487),(1951,123324084731801904668377138),(1952,9150296712869919252510),(1953,1010267275345448851108805279782),(1954,86446239594474299149639712),(1956,1085494517682217105),(1957,1085481872895901865),(1958,932341891634348167),(1959,96768164479022),(1960,3288653839),(1961,74962330125735402235445422),(1963,4722830397065933479947),(1964,14942272553111431372815),(1965,1121528812259319953),(1966,1612345298024603689),(1967,842269349196734606),(1968,14462706763836066160646),(1969,73148646005183659518574764),(1970,132505849626805),(1971,1116971876787626000),(1972,16309199005),(1973,8634112156672665083962),(1974,981902372550991895),(1975,102814874558598),(1976,8117346603139205382289),(1977,134702188298408),(1978,8117382631936224346265),(1979,65288783476248604570755222),(1980,131957100216437),(1982,62871780292669494613074056),(1983,133603213615258),(1984,16175161520),(1985,1116978473857392668),(1986,11142315362309506465839),(1987,15839486109),(1988,13651108582384393183291),(1989,7674566190327541407759),(1990,1824007880823758854),(1993,1053939631262097546),(1994,106115221414041),(1995,1747430194349965352),(1996,13208386729564038815791),(1997,1396207701423775800),(1998,108203325476538537428508719),(1999,134156526633141),(2000,8855491099955487432747),(2001,1080963428250927248),(2003,1058466322579603590),(2004,14905446625006609326090),(2005,133606770819253),(2006,9150566947541339070491),(2007,106114483216529),(2008,8043708236831480209423),(2009,8670987648569691291822),(2010,8892389113697733558444),(2011,8671005666816961405067),(2012,8892389113700082729166),(2013,136355684114605),(2014,14905478146905801613352),(2015,8855504605810728960144),(2016,932332544376094859),(2017,5903674262249538666630),(2018,100949475365900790123339790),(2019,8486484144393913065499),(2020,131953073455153),(2021,11584825526706189361181),(2022,15975362285431414972430),(2023,842260551761551505),(2024,8671005660219421368459),(2025,108203325485551235583762479),(2026,8080642294766793973914),(2027,55616380669045303061651592),(2028,48362825755862776908226697),(2029,120410617389210),(2030,132506923630792),(2031,1117014218320576540),(2032,1085496717980688523),(2033,614091105900292572029103235270),(2034,7416487435122425118868),(2035,1085484072322023622),(2036,130870942632526294257229841),(2037,109412029908202684592807978),(2038,7342742365850772844723108072390698),(2039,1049465170840576134),(2040,7859263322892843270280),(2041,7505070978810781734718419558088734),(2042,1396217599444803643),(2044,11437526324481114939430),(2045,7600743172038122463310),(2047,122114716194826509022036012),(2048,8486371564852415193233),(2049,1035941726299480203),(2050,136901748490410),(2051,8560329705973257265287),(2052,614090803521092503120124559407),(2053,932332544376094855),(2054,968387730009702535),(2055,38688024583646733400268817),(2056,12765561280206010277919),(2057,86871620321313),(2058,1121502422235340957),(2059,136905372475552),(2060,1932092624492707862),(2061,11437526317883843747862),(2062,102266997989527),(2063,1121502421832769696),(2064,105563720744993),(2065,1085494517279613073),(2066,65289927079803932852248712),(2067,132506923376816),(2068,792320314938127972792055300143),(2069,105563317993505),(2071,1085495067505336493),(2072,869293695672983697),(2073,869290946088607889),(2074,869290945954381857),(2075,792356584151846177842567446560),(2076,8892199926227621052449),(2077,1035907082286850064),(2078,5313238789718540673056),(2079,1094477525533655194),(2080,74960522092584359104356509),(2081,106115422740637),(2082,7932942221043364503687),(2083,842269349062525062),(2084,8670879544034477555811),(2085,6490834115640004345507510917464096),(2086,1080990361922691111),(2087,9150684070826116391064),(2088,1117025214511497416),(2089,1121528814205796521),(2090,968380033428308121),(2091,8633940996796946661425),(2092,3800254485006878162958),(2093,716158662482206859),(2094,65894390138245978464043143),(2095,968380033428332691),(2096,8356652372350060854471588275945544),(2099,6826110546776555733132),(2100,1072094762045709454547922075662),(2101,596747853951963501626255376520),(2102,4482848325663525781442146834940040),(2103,10552235702191046967310),(2105,12953321521),(2106,4722848400468722704410),(2107,968387183005720710),(2108,869282149592932502),(2109,38688983868390008162607123),(2110,8671005645373866885254),(2111,9187564045974623625361),(2112,26296313544647951348129821),(2113,34759827313132580722958365),(2114,120960105144491),(2115,12765664862997775466522),(2116,9150638968851158327395),(2117,132503030800430),(2118,788217906391654539),(2119,1058448728514551943),(2120,85766269542459),(2121,11437526295342244634646),(2123,132506923442352),(2124,14765695157),(2125,129754788626600),(2126,8634058125027579355278),(2127,4746653365566915461945483857084550),(2128,2039922),(2129,70730646913613845308473515),(2130,1010262439420710375717817466898),(2131,13356532639856348422186),(2132,13356532706926624858154),(2133,5030636815415312074684677253095576)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568399 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133c1c48bdf0bed 0x9fc395872716e2 0x9fc46783c884ff 0x48c12984fd0062) (w 0x3410b8de7114e 0x76449382fb01d2 0x8dc46d823d046e 0xd24439842a8793)) (q (w 0x229c09182530792 0xbec49382371bce 0x48e00680e903b2 0x90447586d70bf9) (w 0x48c10b82fb119e 0x370a1e4c0e91bce 0xfb472081850eea 0x1ecc528839d06a6))) (q (q (w 0x24cc3fe87f50a66 0x249c5568b231c72 0x3a46f381d905f6 0x118e27e83c91286) (w 0xe2416286750e4d 0x118c56a8ad9019a 0x76417d84fd0792 0xa2455680fc858b)) (q (w 0xd14328842b0746 0xbec49382c504a6 0x3a46f3800d03b2 0x2f9a07ec9270af6) (w 0x50471c42c58bc6 0x118e3fd83c9915e 0x118c475840f134d 0x29746f382fb124e)))) (q (q (q (w 0x1c9a231c0fd01d2 0x3342ce86751582 0x1b5c12081bd15aa 0xbec018812f08c6) (w 0x3f409180e903b2 0x2512066c00d0dfe 0x18dc4b586390e26 0x283421f877304aa)) (q (w 0x3f610c86010f82 0x1b5c56a88a711b6 0xe141d1800d124e 0x10bc7c98673030a) (w 0x3cc46c58ac500c2 0x27ec4398a5d1bce 0xbec066842d01d2 0x118e41088d88247))) (q (q (w 0x2b41098cd9200d 0x6d461d865f0012 0x21cc0f4828f2086 0x10bc7c986730e52) (w 0x362c1c68ac500c2 0x11ce21689fb1e62 0x378c0ed80811a61 0x76e0c28637091a)) (q (w 0x10bc1848d2511d5 0x2422d8bc2891b 0x123412a81db0c52 0x229c23180fd0356) (w 0x379c52e812308e6 0xe8c105800d124e 0x13f44a1829d051e 0x19cc0c2887303d2))))) (q (q (q (q (w 0x18421782fb1f26 0x178c7988d8b158a 0x3a44fd838d0e52 0x176a006c0cd085a) (w 0x336179879d0eee 0x3a6345827f0cf1 0x3d942c28d530199 0x94c1a7826f0386)) (q (w 0x2bbc12a8c5f050e 0x10ac1848aad11d6 0x10b411a823f042e 0x3417d81d913e2) (w 0x116c7b240cd830a 0x31e449240fd8386 0x18dc07e8a171fca 0x27e41c38ae90d5a))) (q (q (w 0x1c140748e4107ce 0x42c1a2825309fa 0x33411a842b15de 0xbec0ec89f1085a) (w 0x149c27f40e9801a 0x1a4433a896308ca 0x1c140188aa10c6e 0x27244b888e081fb)) (q (w 0x3c92091c29d0cea 0x48c66f867f1f4e 0x149c2808d231aa6 0x23ac5908691018e) (w 0x15d42b841db830a 0x1bfc23481db1c82 0x48a07eca5d01fa 0x3f942818d231aa6)))) (q (q (q (w 0x2466f810d0cea 0x10dc34d8b21018e 0x2ab44758a5d01fa 0xb7a063ca17030a) (w 0x258c7c9867512a6 0x31c37d900500c2 0xa4c7d18309124e 0x1c8c39040c7869e)) (q (w 0x153c60486750bb2 0x401418684d11f26 0xd3c1498fa30df2 0x10ac17d842d047e) (w 0x3f60ec800d13e2 0x116c437873f143d 0x1762091c0050e0a 0x48c6cf86d10e46))) (q (q (w 0xa4c7d183e70cea 0x140e180fd069e 0x8d406680c70006 0x2bbc2158217047e) (w 0x7644f8842d01d2 0x1ca2091c00d05f6 0x2a8433f86d31aae 0x8d4577812307d6)) (q (w 0x10ac17d80e91f46 0x7644f8842d047e 0x1b4c0184123801a 0x3f40918e410ae2) (w 0x31c00180050386 0x8fc10b842b15de 0x27c421680cd046a 0x3a400682fb03b2)))))) (q (q (q (q (q (w 0x46436988228063 0x133c61d843c818f 0x31c72086790baa 0xc439587270ae6) (w 0x3417d81d915de 0x5fc09a82708063 0x30cc7ee89d3090e 0x21341c78fa3053a)) (q (w 0xc244758727191a 0x8d411f82170856 0xbec0ec89f1085a 0x19cc09740cd801a) (w 0x184c31380cd0d16 0xc436d861514ca 0x7644f8842d047e 0x2552018c00d05f6))) (q (q (w 0x34ec44b814d011e 0x225c0a68412819b 0xa7418488eb11b6 0x8fc11a803107de) (w 0x27c4215842d042e 0x249c17d81d9001a 0x341c2098896801b 0xc240a6803191d6)) (q (w 0x3f60a084be81d3 0x2b2a091c10b0035 0x299c216842f1b16 0x2a04550412f8036) (w 0x4bc52e8aa3085e 0x4be14e801b1a16 0x3455187011541 0x342c14e801b14ba)))) (q (q (q (w 0x341ba8a068387 0x4bc10b8733011e 0x225a0ecc01b1a16 0xe8c21581db8692) (w 0x7ec3b989e3073a 0xfac1f78353030a 0x76410b801b0e66 0x70c097829d1a16)) (q (w 0x3f9400f804083b3 0x9044b785a502fe 0x2ba41c381d70d2a 0x1c0412987a31cba) (w 0x34a421583450692 0x6c08583ef07d6 0x5fe3808c4e8083 0x249c09a81ed0082))) (q (q (w 0x4bc0e181d9029a 0x3ec2020cd0b053a 0x1e7c40482f30bf6 0x10fc3128827104a) (w 0x246412f86070b4a 0x346c5de893d0ada 0x377c4a18e5d0e06 0x1e8c38083890bc6)) (q (w 0xc241a2833f04a6 0x324c49f81c30e66 0x3456c83eb046e 0xfbc1018205030a) (w 0x4bc00d8d0b053a 0x10aa020c04111b6 0xa74006804102fe 0x140a020c01b1a16))))) (q (q (q (q (w 0x42c020412f8922 0x249a020c01b0386 0x1b3431286fd0b12 0x1cc43cb8ae30c0e) (w 0x26843cc89e30742 0x22ba0bfc25f0e66 0x1c0c85441c39f2a 0x2b9c39386810e02)) (q (w 0xc2439982ef0f2e 0x80e12f8a0683b3 0xe24020893f03b2 0x5040e188da8417) (w 0x249c0e1c01b029a 0xcfc12983850416 0x1eb2105c01b068a 0x73c1f242718e66))) (q (q (w 0x1dac4f5816f1ba2 0x379c1ce87b10f56 0x8d459188c3115e 0x85c01888db01b2) (w 0x1ccc00688f7085a 0xd24184835305ca 0x24fc0858253070a 0x6c1a2833f0082)) (q (w 0x97c49e87030416 0xd4c020820b04e2 0x1c7c940318612 0x32145518aa11046) (w 0x2a8c1b841cf9502 0xb9452e8a81039e 0x1a5473a40318062 0x27847b141cf886e)))) (q (q (q (w 0x4162105c38506e2 0x10fc31b893d1a82 0x1fec33485930c0a 0x1ebc3d8868113ce) (w 0xa5c144839d0d6a 0x22bc1e88de70282 0x249c1d18733046a 0x3da458742718036)) (q (w 0xa5c1e186b91b9e 0x8fc723427f8036 0x94c1e886971dd2 0x166c050891904fe) (w 0x4640e7827111b6 0x3480e89cb000e 0x42c1058701124e 0x85c1a9804105ca))) (q (q (w 0x10ac1c283a3085e 0x73e49f80310036 0x32105c6f914b9 0x82c1b882718dfa) (w 0x10ac1c281cf14ba 0x2b3a018c0310036 0x34ac33641cf8e66 0x87c09e420b8c46)) (q (w 0x1d6c73783e4827b 0x10f210fc79f0f66 0x1a5c34a82532132 0x1ae430a8b6684ff) (w 0x94c327845518e2 0x3344395869704fe 0x31c485342878036 0xcfc39582530d02))))))) (q (q (q (q (q (q (w 0x37321b8c01b068a 0x18e43408623102a 0x1cc41b886b90d6e 0xbd43cb879915ce) (w 0x1ccc143893d04be 0xdc648c893f0082 0x19a41bac6810e55 0x2b9c4dd89430c0e)) (q (w 0x24f412f82f50f2e 0x23c49f80410e66 0x37b21e8c8db112e 0x85c10d9013025a) (w 0x104c5c8859a8827 0x249c00688f706be 0x365439584e50e06 0xdc458783d11286))) (q (q (w 0x6c46d8897011e 0x2c3c1e886ff1232 0x236c44b808f06e2 0x410453343d19232) (w 0x42c128824d1a52 0x118e13f872a8827 0x119600d83491e09 0xf42239cd6903f5)) (q (w 0x204078446588ca 0x22bc10b813b1356 0x6c5a584311886 0xa5c14c893d04be) (w 0x1a5c23282531e92 0xd2478688130a36 0x6c02088db07a2 0x10fc10540f19232)))) (q (q (q (w 0x20427f85010922 0x1a0449e825f06e2 0x1ae435b8cd10c72 0xd1448c893f0082) (w 0xa5c215420b8036 0x250a14cc01b068a 0x1ca447b86ed164e 0xc4172893d1c82)) (q (w 0x332445783b5049a 0x10f414c86b50d02 0x3c410585170a26 0x6c1a28919127e) (w 0x2f4c135800886e3 0x24cc21f846b15fe 0x50447b84bf130e 0x250c493800d1bce))) (q (q (w 0xa641b886ff0e06 0x3c466488af076a 0x144c00d810b068a 0x3c648c820b0a2e) (w 0x3c400d810b1289 0x82e377894281e3 0x1a0434b836f04a6 0x24f4394872b0dc2)) (q (w 0x3c46e088f7127e 0x9fa14cc2e50062 0xa64143872b0a2e 0x3f8a078c0f11232) (w 0xa1e32e843908fe 0x8d42168a6713b1 0xed425f42998036 0x249c4578de70282))))) (q (q (q (q (w 0x2c9c1438aa686df 0x246449f83b512ba 0x1af41ea8299115e 0xdc600d810b127a) (w 0xc241f486e103b1 0xdc45d583a30856 0x1c0c49e825f0c0e 0x6c49f869d0082)) (q (w 0x2a7c0408af083b3 0x97c3038ddf0a02 0x10f449e875908a6 0x17ac6118703161e) (w 0x24fc020873303b2 0x7661af891901e2 0x7641b8c6bd0e09 0x23321e8c01b0216))) (q (q (w 0xdbc52984bf1e3a 0x22bc49381411bce 0x9bc31b436f8036 0x10f46a2864f08aa) (w 0x24cc2f588bf161e 0x18540ec83d106de 0x178c48c82e50d7a 0xa6400d810b01e2)) (q (w 0x26845d2839e83b3 0x163c3fe879f0f66 0x94c3778cbb0a52 0x379c269825f0282) (w 0x1bfc380893d124e 0x42c01880410e66 0x9be14c88af0036 0x250c0ec892b11ed)))) (q (q (q (w 0xc4172829904de 0x3c320ecc01b0216 0x209c44b8f990c72 0x97c82c821f011e) (w 0x4042137c01b06be 0x2dac3dd85331012 0xdbe5b386b88533 0x21bc587864f08aa)) (q (w 0x1c0c49343d18bd6 0xf44499829908a7 0x30e214cc35f0bc6 0x1b243668471098a) (w 0x3e6431286690cde 0x524413883d10ba 0x181c137821f029a 0xd7c14c893d04be))) (q (q (w 0x3654720421f9232 0x185410f88f704df 0xc402082e50d7a 0x76446d80f1127e) (w 0x1c04006421f8036 0x85c07442998036 0xef4215842d17f6 0x1c04269892704a6)) (q (w 0x3a32074c2990036 0x1e7c3d989a1174a 0x32ec294858f0ffa 0x229c6f386ef04be) (w 0x3a4129893d124e 0xb9426986ff0e02 0x76446d80310082 0x87c4a1801b0216)))))) (q (q (q (q (q (w 0xa5c2b38eec81d3 0x42c391842b1976 0x32ea0ecc01b068a 0x1adc58785730ace) (w 0x42c38086ff03b2 0x3c1a0ecc01b068a 0x24ca10fc01b068a 0xf444938de701fa)) (q (w 0x2c9c457893d0e06 0x39041d183c311ee 0x24fc10f86810856 0x6c1a2824d0216) (w 0x3a40ec86151286 0xb94018891901e2 0x3c6144842a81d3 0x225a07ec6bd1919))) (q (q (w 0x28404988db1d26 0x2c044de41d98036 0x1fa438089271c22 0xbd43cc879d0e62) (w 0x3a4020873303b2 0xf4600d825f068a 0xf461e886ff1279 0x2f4a22acc750cd9)) (q (w 0x177a078c01b01e2 0x236c2b4813b20de 0x3a4c394899b115e 0x36d42f587eb1996) (w 0x1ccc21f8e7909de 0x119600d834509c2 0x181c17a89990cd1 0x24ca235c73304be)))) (q (q (q (w 0x1154248849908ca 0x194443080f10a0a 0x250c0ec846b127a 0xd1410f868107a2) (w 0x6c49f80e90082 0x305c437827e81e3 0xe8c1af81ce843f 0x954006842b11ee)) (q (w 0x11ac49e8bd30e06 0x1264499821f08f6 0x3a4020850508aa 0x73e078801b127e) (w 0x24f412f84831379 0x250c38089270dfe 0x141439984e5039e 0x23da0e7c0e90082))) (q (q (w 0x3412a81c309ae 0x24f43818637124e 0x278c4a1861508d6 0x94c3cc8f310dde) (w 0x3c1c184833f05e2 0x11ec39981cf0e4e 0x115424c8933043e 0x24fc07480410a0a)) (q (w 0x87c24280f10036 0x141422a84991266 0x3c449f80e90082 0x379c1de81c2839f) (w 0x1b7c2948ead0b2a 0x18e481782530dde 0x1c0449384471c22 0x250c3cc87f70e62))))) (q (q (q (q (w 0x24f412f846b05ea 0xc402087330c22 0x42c078893f01d2 0x236a0e1c1cf0036) (w 0xe4410a83bd027a 0x1c08881170192 0x6142f08d39000a 0xd7c39185f107ca)) (q (w 0x1bfc47b8bf31286 0x12643818933001a 0x2b9c3bb866d0922 0xbc43cb879d13d6) (w 0x1ae45e882530612 0x10e460c892f0c9e 0x1041728733086e 0x24fc07484e10062))) (q (q (w 0x70c0e7801b01e2 0x178c29985c88223 0x1adc381827f124e 0x1e7c40482f10612) (w 0x1264336883d1076 0x21bc231413d8e66 0x3a4020813d1266 0x70c08880f1127e)) (q (w 0x4460e18841039e 0x6c04981db03b1 0x70e2998452827b 0x250c39585e30b92) (w 0x31cc7b289330932 0xcfc129893f125e 0xfa447b41cf8036 0x181c39386e11c82)))) (q (q (q (w 0xc417281cf127a 0xbc43cb8a51127e 0x250c02087330612 0x1a0419f825318e6) (w 0x3c4074813d0222 0x390447b41cf8036 0x1c9c37086c906be 0x73c2828e850cc6)) (q (w 0x1e5c5718c731286 0xc2419f82f104a6 0xc402082e50e66 0x4f40888681127e) (w 0x3c1c00d80e901e2 0x3a409e81110d02 0x3c65f783ea81d3 0x4132088c9b707bd))) (q (q (w 0x39520e7d03b0636 0x94a0ecc01b067a 0x8dc7d781d91566 0xd7c0bf41d98036) (w 0xc2402088f70b8e 0x3c40748a811286 0x94a018c2e50062 0x10ac1e283bf03aa)) (q (w 0x297449f801b0062 0x2a9478d403181d2 0xfec1ac83e08083 0x19ec2488c6681d3) (w 0x1c0c00640f18cf2 0x374a0edc01b02ff 0x2e6c00d421f8bc6 0xb9419e82de84ff)))))))) (q (q (q (q (q (q (q (w 0x6c37e89270246 0x236c0ec82de86b3 0x10bc1d182172106 0x184c7d983590856) (w 0x3447b892705ca 0x1bac4a182510dfa 0x1cac2f888c31856 0x48c00d80310d26)) (q (w 0xb6c33e41d98df6 0x236c461849118aa 0x20248088c8b0b92 0x24cc2998d1f10b6) (w 0x1cac4a185e303b2 0x30ac34986e10dd6 0x3447b89270062 0x387a0ecc01b0dfa))) (q (q (w 0x169c3908a650e46 0x1be44a185e314a6 0xe8437d8d3a86b3 0xd7c1ac8dd30f56) (w 0xa4c0a086f91286 0x8d4461834f115e 0xb9439980d9046e 0x3447b89270062)) (q (w 0x76413f801b0dfa 0xb146e943598246 0x6740a687330a66 0x38b4162caeb0ee2) (w 0xd6421643bf8036 0x250c49383bf11b6 0x23dc0ec827f0df2 0x10ac00d86fd001a)))) (q (q (q (w 0x24cc00d81d904fe 0x27b462188c286b3 0x3447b89b91622 0x236c0a681d904fe) (w 0x38b400d86fd124e 0x5341d087b10eee 0x9fc493873311b6 0x1be44a1835f03b2)) (q (w 0x6c37e800d11ee 0xf167d982de877f 0x76413f842d0035 0x76411b83c483b3) (w 0x24f4309825f077e 0x34493803105ca 0xd6400d81230dfa 0x275a091c6fb0df2))) (q (q (w 0x3f7421e84cf0c4e 0x1a2c3958dcb0ae6 0x766091803114ba 0x1f9c1788b6909d9) (w 0x1ccc42e88590f3e 0x4f449785050612 0x7643278ea51232 0x1a2c7c0872b0ae6)) (q (w 0x48c52e80311b96 0xd7c0ed88f686b3 0x250c6e586e10d92 0x3e0419f825318e6) (w 0xc4345801b15ca 0x76e1ac812314ba 0x4f40ed860501e1 0x24bc75285051232))))) (q (q (q (q (w 0xc242b981d90c9e 0x1ccc3958f811b96 0x48c52e80310d16 0x17542e6893281e3) (w 0x1e5c1f68a51030a 0xd144d08f731c3e 0x372c2f18309067e 0x6c172872b1f02)) (q (w 0xa74078893d0d16 0x29744eb84911666 0x37ba09ec0310246 0x4f43098f8118e6) (w 0x48c52e868b01e2 0x3c1a018c01b0062 0xc44758a5d0672 0x12fc4a140f18036))) (q (q (w 0x379c6dd814111ee 0x22bc00d8927001a 0x21bc2b389330e06 0xce41d18f81087a) (w 0x29341c68ee50d2a 0x6c34b8253173a 0x3c452e803111d6 0x4ec40188f68247)) (q (w 0x31540eb88db07da 0x85c4998c3b0932 0xce47c0893f085e 0x6c5ce88af1dca) (w 0x178c52e803111d6 0x2aac57b8a40827b 0x39f45018b430a52 0x23dc706814106be)))) (q (q (q (w 0x2b544938de71286 0x17c412087030dfe 0x1ae428b8919027a 0x10bc09190230c9e) (w 0x29341d183391f02 0x94c5ce88af1dca 0x23ac00d80f10d2e 0xe343948a5d0062)) (q (w 0x3c434b8253149a 0x297401888eb0036 0x23ac73f8e0c8247 0xac2d2413d8062) (w 0x6c19c82731526 0x176a0ecc03111d6 0x7646818081040a 0x181c334883d1336))) (q (q (w 0x61451681d719de 0xa641f687291286 0x8c14e813d05f6 0x2e741c68123127a) (w 0x85c52682531dca 0xce47c0893f085e 0x1ccc01888eb0036 0x297407886970d02)) (q (w 0x75c10282408247 0x271427b8db4827b 0x144b289930b4a 0x33bc09e88e707da) (w 0x38c14c82fb149a 0x23ac19c842f0d72 0x90209ec01b0062 0x3147a683ed1ede)))))) (q (q (q (q (q (w 0x1bdc3648db506a6 0x2a9409e87290dc2 0x24f43038669106e 0x35f44a190ab01c6) (w 0xa2414c86b9053a 0x3c0c72582971af2 0x3c43408123049e 0x29342178f81127e)) (q (w 0xc44758a5d0672 0x2a8c12940f18036 0x40545138c548247 0x6c01888eb1c9a) (w 0x39340ea8122827b 0x3c4085803111d6 0x9fc07841d78036 0xc452d88ea83b3))) (q (q (w 0x196a0edc01b01e2 0x17dc61d856d0df6 0x249c16288db027a 0x250c21682171c9a) (w 0x1ca401888eb0df2 0x24cc0eb87270d22 0x23dc00d80f10216 0x76c37986fd001a)) (q (w 0x4f60ec801b01e2 0xec429b816d01b5 0xbc73685950b26 0x211c3b387b30fe6) (w 0x250444b86a510a2 0x36e49388af0282 0x389468b82f91bb9 0xbe44ac416d8a0a)))) (q (q (q (w 0x31fa0edcd170962 0x134366855b0a6e 0xe847e284e90c32 0x1ecc3f38ae3005e) (w 0x1ff43fc87f50ece 0x18e439085a70b26 0x8d445780db0282 0x2464223861f11b6)) (q (w 0x225c4a0816d03b6 0xd7c37d8a65127a 0x230c493800d11ee 0x1a042f8886f0dfa) (w 0xddc37987270e52 0x85c19b83090e0e 0x10ac37c8943085a 0x764399803111d6))) (q (q (w 0x6c0eb80f10216 0x3c47268253027a 0x36e01888eb0036 0x77406e84cf00f1) (w 0xb8c4e3867d0e56 0xcac15a86930606 0x23ac0eb80db143a 0x250a00dc01b0062)) (q (w 0x2447e240318d9e 0x36e3e0864c80f3 0x1e0a06ec1bb145d 0x4f63d980f18036) (w 0xcdc44f416d8742 0x1aa420e898483af 0x25dc42386450a12 0x28473d41d98036))))) (q (q (q (q (w 0x6c81441db8036 0x90600d856e83bb 0x13b213fc1970a69 0xe9479442899752) (w 0x3cd214cc27d06be 0xbb45ae42b58036 0x6c207871906be 0x40ec0498e72858b)) (q (w 0xefe0a6864c86b3 0x3a7a1e2c44b1231 0x250a1e2c3c5046e 0xdac4a1436986d2) (w 0xf4636f894286d7 0x1bda1f4c60f1285 0x27044a1440f8d7a 0x115635e86148897))) (q (q (w 0x250a231c6d51285 0x6c21244658db2 0x107e00d841e884b 0x15421b9c6bd06e5) (w 0x1bb44a1446b8d7a 0x121e00d87108907 0x1c3a246c01b0e25 0x15044a144bf8036)) (q (w 0x134e35e854e89a3 0x250a26bc6bd0aa5 0x15244a144ed8a96 0x13f636e894289ef) (w 0x1a8229ac01b0d4d 0x6c35145418036 0x108600d84208a93 0x2a1a2a5c01b0d51)))) (q (q (q (w 0x15144a1454f8036 0x154635e8b288a8b 0x26a22a9c6bd0c25 0x6c5a9456d8036) (w 0x15d600d88168adf 0x25ea2c9c01b12ed 0x6c43f459b8036 0x177e00d8ef08bb7)) (q (w 0x1cda2fec01b134d 0x6c56946018036 0x184e00d870c8c1f 0x2d4230ac01b1109) (w 0x6c5a246198036 0x189e35e8be88c3f 0x220a314cc4b1285 0x6c77946338036))) (q (q (w 0x194670389428c8b 0x282232dcc0b1285 0x34fc4a1465d8036 0x19ce35e8b048cc7) (w 0x250a34dc6bd1459 0x6c4c145d38ba6 0xdb61b689428d43 0x303a351c6bd11cd)) (q (w 0x6c77d46a58036 0x1aa66c689428d4f 0x3bf235bc6bd18c5 0x6c73046cf8036) (w 0x1b4e00d88568da3 0x1b9a36ac01b10f1 0x6c32446d78036 0x1b6600d887c8c93))))))) (q (q (q (q (q (q (w 0x284236dc01b1a49 0x6c30146dd8036 0x1b7e00d8c768c07 0x2a822ffc01b0bfd) (w 0x6c5a746e78d7a 0x1bb635e8fba8dd7 0x2612377c6bd1b29 0x1af463e46f38036)) (q (w 0x1be600d88808def 0x1de237fc6bd1ea5 0x6c3cd47018036 0x1c3600d90368e0b) (w 0x412a387c98f1285 0x40fc4a147118036 0x1c5600d8a688e27 0x2082204c01b0811))) (q (q (w 0x1af45f847338036 0x1cfe35e8c4e8e6f 0x41a23b1c01b1b91 0x6c09c47678036) (w 0x1dae6dd89428273 0x2ffa3bac6bd1045 0x6c38c47798036 0x1e0e00d8a348e33)) (q (w 0x27823cbc01b10c5 0x6c5f647998d7a 0x1e7600d88fe8f37 0x28ea3d1c01b10a5) (w 0x1af45d947ab8036 0x1ebe35e8a5e8f5b 0x34c23f5c01b173d 0x1af445c47f58036)))) (q (q (q (w 0x200e00d8da88ff3 0x22fa40ac6bd1229 0x6c3e648178d7a 0x208663d89428f9b) (w 0x34e23d0c01b0f41 0x6c39248238d7a 0x209635e8a708e4b 0x452413cebf1285)) (q (w 0x31c44a141158d7a 0x20de00d8f1e9067 0x16da41dc01b1de9 0x6c83a45b78036) (w 0x213600d8e18907b 0x58a346c01b0d19 0x6c71d41638036 0x214e00d88e290a3))) (q (q (w 0x3be242bc01b1ead 0x3da44a148598036 0x217600d900e90b7 0x2fda430cf7f1285) (w 0x6c81e48638036 0x21ce00d897890e3 0x3912189c01b0625 0x6c7f448798d7a)) (q (w 0x21fe00d8f3c90fb 0x3a8a440c01b1e29 0x3102441c01b0d7a 0x6c83d48858036) (w 0x160e00d8582916f 0x1a2216bc01b05ad 0x6c41f46898036 0x22e635e8c1c907f))))) (q (q (q (q (w 0x306a2d9c5b31285 0x1af41e448bf8d7a 0x6e00d85c08793 0x9ba2e0cc731285) (w 0x3eac4a1426f8d7a 0x233e4d788fc8d7b 0x2d40d1c1a30451 0x238e10b8213041e)) (q (w 0x177c1e5842b1491 0x24fc73b85cf14a2 0xf2e0de81851266 0x239e001845f187d) (w 0x23fe4858fed120d 0x214c47f8b8b1289 0x164c30087c313ce 0x267c14e830911ce))) (q (q (w 0x84c10b8307060a 0x1c0c37e80bf02ba 0x36840de8d551492 0x1ef42c58e3c922b) (w 0x1264362458b9276 0x179c2f286408d8b 0x1b1448d88bd1c12 0x13245e386688bcb)) (q (w 0x225430383250642 0x179616a85e5126a 0x19bc3348495178d 0x225430383250642) (w 0x125616a8935122e 0x246c24b8641097d 0x1b142e6852f0d86 0x162c2f284950e2a)))) (q (q (q (w 0x17f4404859310da 0xb5430089e71302 0x17963888908892b 0x179e2358e4904a5) (w 0x169c24386c30795 0x2cfc1e785e70b4a 0x162c3b1883b092a 0xa7415982f711fe)) (q (w 0x1c0c0c285790bca 0x164c43687c304ce 0xd5c1a9860113ce 0xac4738a210736) (w 0x2fc10982170dfa 0x278c002815d208a 0x29246d081bd0bb6 0x24fc6aa891504aa))) (q (q (w 0x29ec07586ae8797 0x22c6d88d2d1972 0x245401582670796 0x36840de80030776) (w 0xf2e05f815d0426 0x1ca434d8cef0b49 0x16cc129842b071a 0x2fc5638da10672)) (q (w 0x57401588ed04ce 0x22e421542678796 0x23b437e8ac70b66 0x125605f83cb04ce) (w 0xbdc1f580c7209d 0x368437e8267092a 0x99e05f83cb158e 0x1694022843908d5)))))) (q (q (q (q (q (w 0x1432016c005005a 0x246444b89451242 0x24cc49e8941127e 0x35542cc802d087e) (w 0x340c19887030dfa 0x41144738267060a 0x8dc5638da1037a 0x2fc0ae82130796)) (q (w 0xeec06388be805b 0x22c19c83eb1aaa 0xf2c11b802d057a 0x368405f815d0426) (w 0x36d42078d1a805b 0x56c14b8a4b0d72 0x1a8c800875d04a6 0xfbc2158665158a))) (q (q (w 0x355438190430216 0x1ebc22540458672 0xb41f783ed0576 0x411c1f74045808a) (w 0x3b5c6b6408b86da 0xb451f8044818f 0x99e0168a3e808b 0x251217bc02d0011)) (q (w 0x292441d83af0dfa 0x337c17b436d808a 0x169c67780848797 0x119c7f78ede810b) (w 0x415c4a680850b4a 0x1c0c4a28853075e 0xb42c987c30dfa 0x344410b8a4b1492)))) (q (q (q (w 0x56c10a82f90166 0xbdc022890d04ce 0xfb2042c3cb057a 0xbdc04283cb823a) (w 0x2cdc334408584ce 0x1d243c382650c0e 0x18044f3859b0dca 0x1ada207c27705aa)) (q (w 0x16942338439138a 0x270c00a840f0b4e 0xa741a98367073a 0x1c4418483ed1ce2) (w 0x24241b683af1716 0xb4688821705ca 0x1f0c37e89451aaa 0x1c0c2ed89e30b26))) (q (q (w 0x99c17b815b1496 0x11452480850cc2 0x5613382f70796 0x1bca042c2670795) (w 0x25142d283af0b4e 0x242438186fd1fde 0x292c0228a49005a 0x54042863904ce)) (q (w 0x99c68082f702b6 0x2e415f8cac802b 0x694520402d8006 0x1f0c5028e6c810b) (w 0xafe584876284cf 0xbde30086071d89 0xdb647d86a111f1 0x72e66b81cb03cd))))) (q (q (q (q (w 0x15220f3c63b1c11 0x3cfa1e5c53508ee 0x3e6447c440f987a 0x2ed4004447791f6) (w 0x14365da8ecc892b 0x24322c5c8650ab5 0x15b22ccc90b1f32 0xd7c41e459b86be)) (q (w 0x169434d8d548bcb 0x190604e82008bcf 0x189a34dc1930e65 0x1abe21d84ab0bde) (w 0x3194362c7f70bb5 0xccc05983048ebb 0x2e2c484426984d2 0x2b6442e88e48f0f))) (q (q (w 0x227c48986a71202 0x8a44758787119a 0xcfc1978d051492 0x93412883090682) (w 0x260430047af8be2 0x1a5c3d78bce8f7b 0x210433247af90de 0x1a5c3d7872a912b)) (q (w 0x24c36e47afa142 0x22fe184832f11d6 0x1aac60288971e0e 0x21bc2f5807f127a) (w 0xeb442c48e78d2e 0x302435d88af1212 0x194c2f788e71122 0x1bbc524869710de)))) (q (q (q (w 0x147c60a46bb8f5e 0x147c11486ba8a3f 0x17c434b886f0ca6 0x1aee37d87af0dde) (w 0x1caa473c3930d91 0x1ebc5ad86970d76 0x22fc420893c8d77 0x20436e47af912e)) (q (w 0x2f34280893d11db 0x246421e8b0f125e 0x1a5c39384830f5e 0xcbc475830916b6) (w 0x225434b872b0bea 0x85c533822916b6 0x1ebc1a088948f5f 0x69410747af96b6))) (q (q (w 0x1c43a282e2912b 0x1c634b8341014e 0x28cc171cd7b0011 0x1cac2f189e88e8b) (w 0x1c4475874511ee 0x89c8108217192a 0x8a41a08f811026 0x1a5c35d87af0216)) (q (w 0x147e329851e80e3 0x1a5c28f8bc31c85 0x194e7028b2a8a3f 0x22fc49e81c30f99) (w 0x1fc39386e10ca6 0x390c2fa8bc31812 0x24cc47b822b06be 0x26fc75a88971212))))))))) (q (q (q (q (q (q (q (q (w 0x292410b80710a3e 0x1ebc34b86a90216 0x3e1449e40718d76 0x390c3558bc28387) (w 0x24f4422864c8a3f 0x18043f38933127e 0x1a5c35485531f72 0x141437d807f09c2)) (q (w 0x42c52486bb0a3e 0x1fdc1e4451f9c86 0x301c60489270bb6 0x390c2fa851f0b4e) (w 0x1a5c08586a91492 0x194e5ad851f8d76 0x249a355c08f0db9 0xc243c347459aaa))) (q (q (w 0x25146128bcf0f0f 0x194c42d851f00e2 0x1ef4310451f8d2e 0x104e209851e8ca7) (w 0x1a5c3958c3b1ce9 0xcfe20986bb067e 0x147e7468d2711a1 0x21944188b490ab5)) (q (w 0xe941d5877f0ea2 0x1ef442c8f068f7b 0x1c434b82cd0d3a 0x29242ed8aa50e62) (w 0xacc0114831867e 0x13844c44023849a 0x31e21f9c3f31762 0x247438ec71d1c0a)))) (q (q (q (w 0x226a422c69700fe 0x1a5c7838699117e 0x1cac39386f1108a 0x1c1c34b88310c0e) (w 0x1a6635d855307e6 0x243471e829d0dcd 0x1fc44886b29063 0x23ac2cc86391062)) (q (w 0x24343958607048a 0xfcc34c890711de 0x1cc42a9869704a2 0x292430089e70bb6) (w 0x24a2122c6bb067e 0x24d4383860f14da 0x1fc38e891a8d33 0x1cac39385e30d32))) (q (q (w 0x2d6c1f98245128e 0x1aec19f8a490d2e 0xfe437542458aa6 0x1a667e388c51216) (w 0xa745998d490f79 0x2c7c1ef83af0326 0xb3434e83f90f2e 0x1f1c1af855300e2)) (q (w 0x2a9439880f10eb6 0x91434c8a490bb6 0x242435d8413067e 0xfcc035471d867e) (w 0x1a5c3938b5b0dc2 0x176c55286990e3a 0x104c2a9824506be 0x1ae35d833f1492))))) (q (q (q (q (w 0xa6a122c6fb16b5 0x3c43e383f39442 0x91403546999492 0x9166ea893280d7) (w 0x1c7646681931275 0x1aa426a88410f51 0x15cc2fb806b1876 0x1a5c39586bb0e4e)) (q (w 0xce47c0406b8826 0x116022800c8827 0x17de1ce8ebb0735 0x1d72354cec9137d) (w 0x3f5c49385a7026a 0x3cc42e08e831bf6 0x24fa35dc03d042e 0x1daa418c9190c1e))) (q (q (w 0x20c4294853306d6 0x178c35d868b0e46 0x249c2f889330e6a 0x2f0c01e8dff1d2a) (w 0x17d401f8217137e 0xa1c06f86b886d7 0x2a2c08981e112a6 0x94c6ff8c6d1662)) (q (w 0x143458697097a 0x17cc60285f1000e 0x17d401e8e95024e 0x380206fcbc30cae) (w 0x1acc70283412136 0x195c06f8f371026 0x26fc6028bc3042e 0xdac01f81270be6)))) (q (q (q (w 0xd0403a80f681bf 0x94c1a38f4a850f 0x301401e80df050e 0x85c4df803f1786) (w 0x27c424540df8be6 0x49c0f081130683 0x1ebc5e4901300f6 0x85c2fa80df0216)) (q (w 0xf467440df800e 0xdae1a48c05087a 0x332c420868b1505 0x21aa245c7090ed6) (w 0x122c47b46978692 0x33ec0a98927001a 0x17ac49989450682 0xdac09485670ae6))) (q (q (w 0xd2400285e30432 0x85c10d869700fa 0x408408587af000e 0x60a03ec8db01be) (w 0x10c206fc9f1006a 0x1ebc46d821913e2 0x408410d810b0692 0x27c42164129842e)) (q (w 0x42c3d782170683 0xdac10b903886d7 0x1bc586817a86d7 0x3dbc719448b83be) (w 0x4ac59881e102b2 0x35746b9834704a6 0xf414385f10916 0x26fc6028217007e)))))) (q (q (q (q (q (w 0x17cc2fa807d087a 0x23a2245c36b0252 0x37ec79881650d5a 0x1f41a382531662) (w 0x85c094803d050e 0x1bc678817a8d2f 0x1a5c6ae80f503be 0xfc01e82170916)) (q (w 0x1f421e89bf180a 0xdac09485f30bea 0x23dc1b4876a83bf 0x21cc2fc819d0416) (w 0x343c63687fb1012 0xcec1a388eb04a6 0x16e465589271512 0x77c2d38be50b7e))) (q (q (w 0x10f4602803d050e 0xdac4df803f1266 0x1f439a85e3042e 0x4a42fa85f10be6) (w 0xb143fa407d91b6 0x67481a88eb0253 0x17c401f893311ee 0x80c1cf41df83da)) (q (w 0x10b407883a30f66 0x104481a88eb0276 0x22bc10b81ed007e 0x3445381de850f) (w 0x7b410c803f050e 0x3643ae88d883bf 0x8660a083a302d6 0x1ecc10c8e6d11ed)))) (q (q (q (w 0x340a08d9901e2 0x77c2f88927115e 0x3cac0b5875c8433 0x15ec09e840b1cda) (w 0x22bc47b840b124e 0x3ad20b5c2190be2 0x5ac10c803f042e 0x86682f850c82d7)) (q (w 0x179436e86ff128d 0x396a0f4c8eb03d2 0xce471482f9198a 0x27ec184808103d2) (w 0xa1e82e800883d3 0xe2c03d818503c1 0x1c0c4fd83d303d2 0x23dc14383bb0dfa))) (q (q (w 0x417c62a85f52086 0x5ac10c80d90be2 0x419c09841e9842e 0x7a40d28e1d00a6) (w 0x5ac10b905f01b2 0x1e520f4c1df11b6 0x365c24a4219856a 0x85c1d6835f0432)) (q (w 0x8ac75a88f70816 0x7a401f88af1212 0x89c0b5c21702d6 0x10b41d1856c83d3) (w 0x23dc10cc40b06be 0x249c0068141056b 0x221ddc1e9042e 0xf4e5da8ab1149e))))) (q (q (q (q (w 0x21cc38185531989 0x363c059840b0586 0x83c1098d11030a 0x3ebc55f80091112) (w 0x10461e98933176a 0x85c47582c51101 0xcdc18142c58816 0x1846c78135058a)) (q (w 0x29c1088213030a 0x85c1dd8bb50822 0x7a40ef88db0bc6 0x89446141df915e) (w 0x5ac0ef8897115e 0x84402f8d3c82d7 0x77e6b3882320f2 0x3447b8185048a))) (q (q (w 0x24fc376834083d3 0x23ac09985e51812 0x280c6b281550072 0x21bc2f78d6703be) (w 0x7a400688f70bd6 0xe434d89328073 0x249c00688f70816 0x230c0b585e3042e)) (q (w 0x1bf43cc89f08073 0x24fa0efc8f7085a 0x94c53186ed0bca 0x10b41e183c7077a) (w 0x55c83c818503be 0x86c0b582170072 0xc5417940398452 0x7cc771874904ae)))) (q (q (q (w 0x182474d86c883bf 0x40841de88ca83d3 0x94a1a0c16b0072 0x332c1a083bb999e) (w 0xe40b582172042 0xd0650781fe82d7 0xf1e29685610d49 0xdca208c29d05ed)) (q (w 0xfb40f28387021e 0x122e0a08e6c821f 0x6e4680449591ee 0x2fc13683068a5b) (w 0x17e672c80088bdf 0x321a34bc3ad1211 0x240da8cdf05fa 0x337a17ec26d0a5a))) (q (q (w 0xaf42f78009057a 0x28f41f645ef8a5a 0x1a6e2b886b70712 0x1ab61f683670011) (w 0x14b412980250d35 0x1ab406280bf08aa 0x1a6e29680bf147e 0xc12210c3af0841)) (q (w 0x17bc34d82fd0f0e 0x89a356c00d0df6 0x84c0d38a3f02aa 0x24ea359c2170422) (w 0x36040c281bd175e 0xafc5288d6f0012 0x248c489894f0bbe 0x292429686b30d5a))))))) (q (q (q (q (q (q (w 0x17bc34d83050612 0x3449382fd0df6 0x28fc2308c3e8d5b 0xa4c6f146b3837a) (w 0x351423086370d62 0x1acc6fb82148527 0xc1435682930a5a 0xbf42f784550d36)) (q (w 0x1f32149c8eb0df6 0x1f1c20f42fd8a66 0xc6c355441f81e2 0x1a6e04087048bdf) (w 0x22355c1171531 0x163a356c9bf0156 0x284c24646b38d8a 0x14d2362c58f0d77))) (q (q (w 0x1e1447747098a0a 0x1fdc785472391fa 0x1dae27084050bb6 0x16602c806303c5) (w 0x17f23c3c1b11a69 0x9441b9471f8e3e 0x1e561f783ed058e 0x174426984391859)) (q (w 0xa401084cd0a06 0x1e66850811702ca 0x24244a285b7112d 0x17f43fd858f1282) (w 0x134458789bf124e 0x14a409a84e1080a 0x45c0b28afd0a0a 0x167426945b78f32)))) (q (q (q (w 0xa428185d70b6e 0x16de08b81650042 0x153c0478ecb11d5 0x101446d8897001a) (w 0x9c001813509c2 0x5940108029164a 0x10b23ccc5b7022e 0x85c10d81e502e6)) (q (w 0x175c0af85b70f32 0x8401485030ba2 0x1b320b9c11702ca 0x1b64303829d163a) (w 0x176c552893f127a 0x10140b9899709a2 0x2bf4592852909c2 0xa428185d70922))) (q (q (w 0x5ce08b81650042 0x5cc42085510e51 0x8401485030ba2 0x2bf20b9c11702ca) (w 0x10ec21c81650a4e 0x149e08b81730a9a 0xc2dbc4bd0a05 0x149c3f080210052)) (q (w 0x15a421d8d7f02ca 0x149e08b81730a9a 0x37e65f8c2b01bd 0x1e664278be10a81) (w 0x20242c990610b91 0x257c36285ab0f32 0x28844a2893d1282 0x4d485080df1266))))) (q (q (q (q (w 0x19842b4856b0aaa 0x153421d84bd1082 0xa428184910006 0x12a457e85050042) (w 0x35fc26b815f0a4e 0x59449381731956 0x13842028529022e 0x427418340df8b42)) (q (w 0x85c02c902082bf 0x234c729878480b3 0x1a0407e417391c2 0x34c26583650953) (w 0xcc03683f903a6 0x1e943af87d5024a 0x1dec3a883910ed2 0x158c1a980fb0efe))) (q (q (w 0xb541c184790242 0x5c40b7839d0502 0x1db43d9870d0842 0x1ff43f986e10f8e) (w 0x25142c786150d8a 0x14a409a8de5079e 0x2c4578909075a 0x2e08b857902c2)) (q (w 0xce26b85d10e51 0xca036c5d11afd 0x2c08b90a10aa2 0x124427084050af2) (w 0x2c2d089268017 0x10ec252854c8017 0x257c1da86c48067 0x379c4578941128a)))) (q (q (q (w 0x249c29481352142 0x153442085690fc2 0x45c03684b109ae 0x249c58e801a80db) (w 0x2bdc08b87950596 0x9c2708d0300fe 0x45c0b080c10422 0x2a3428040d381be)) (q (w 0x3042b284d101a6 0x45c0b0802901be 0x14a409a876a81a7 0x34c26990a1124e) (w 0x175c57c8211046e 0xcc060806d097a 0x2c08b816115ee 0x22005c5a101be))) (q (q (w 0x2c0aa8117096a 0x2884438406d81be 0x1ed447580d39212 0x2ec26b88412142) (w 0x55c01984bd00ca 0x8cc11a806d022e 0x2ec10880df0016 0x55c01984bd00c6)) (q (w 0x1b408b80df0016 0xcc25980088067 0x37c08b800b02aa 0x250418d8f848017) (w 0x24fc44b893d11ee 0x33f2019c0f10f3e 0x18e06f86ab0016 0x37c104800b0a05)))))) (q (q (q (q (q (w 0x1c7c493406380c6 0x1014031843f0b3e 0x18e294813509c2 0x2102036c22d2119) (w 0x153421c846909ae 0xa42cf811700c6 0x3ee08b800880c7 0x2c03180bb0a05)) (q (w 0x304281412181be 0x2c06f812101f6 0x42846f3400b80c6 0x1acc06f815502ba) (w 0x14a409a84e1080a 0x37c0ae84d7124e 0x175c1084063822e 0x304014850300c6))) (q (q (w 0x2c10b80df01f6 0x2bdc2cf8c5280c7 0x37c031800b042e 0x48610b8c5281f7) (w 0x10e4090884108d1 0xc08b84d70a9a 0x37c07d815700c6 0x85c68a40fb8016)) (q (w 0x3ec06f80bb0016 0x27c44ef400b80c6 0xb9c4ad406384a6 0x300c0ba40dfa09a) (w 0x3c41ac8cf681f7 0x8d400d41178db6 0x1c0c0c289270422 0x42c42085e506be)))) (q (q (q (w 0x1e7c69d82f10102 0x23ac15380f10db6 0x102c49f83090672 0xfec77f401b91ee) (w 0x6440c786d31262 0x95c12e85e506be 0x23ac69d88410243 0xe7c11a857a824b)) (q (w 0x3554335842f124e 0x424a0b0c40b0216 0x2e44693416f8282 0x278c49f812502c2) (w 0x230a092c40b0bb6 0x161a092c12518aa 0x386c6f5805d162a 0x13dc49341618592))) (q (q (w 0x814693816f023e 0xc0c12a8d71040e 0x176c4f181610602 0x2e6c772838b128a) (w 0x8d4457833f04a6 0x102c1d18db7085e 0x10ac00d88f7024a 0x1514493401b8036)) (q (w 0x3a040a084911cee 0x204102839f1a4e 0x28a418182551232 0x278c0ea81610602) (w 0x22bc2fe85db0fd2 0x23dc2058235046e 0x47e49f801b1282 0x3a0400488c11ced))))) (q (q (q (q (w 0x20405c80bf0166 0x102c49f85fd0fd2 0xb2205cc91911ee 0x49670d8303143a) (w 0x1d9412a8d270d79 0xcc419589e304a6 0x6c20581250bb6 0x31405c412591ee)) (q (w 0x11400d81251282 0x6c05c8940824b 0x844022812513ba 0x166c35e40b9824a) (w 0x23dc00d811f146e 0x22bc493800d0282 0x138420280b9046a 0x278c7cd8764824b))) (q (q (w 0xd7c2b685db162a 0x4946aa801511ee 0x4962708405018a 0x1a43a6808701ad) (w 0x4dc342827b0496 0xbc73685351a4e 0x278c42383770d7a 0x164c1208253133a)) (q (w 0xcc419585fd0bb6 0x102c4a08d230612 0x11447b801b023e 0x22bc44b81251232) (w 0x8c411a82371186 0xbe49f80b9042e 0x10b45918e4d0245 0xe8c0228de90036)))) (q (q (q (w 0x28745cd402f805e 0x31c3a04087885a 0x1cd41de868d0d7a 0x10b45308087005e) (w 0x3a9c49940879dae 0x28340c5819d1186 0x22bc09d8cb304aa 0x36dc1298b9d071a)) (q (w 0x85c01788db11ee 0x21c52683a30672 0x1c0c17d40b980d6 0x104206bc0b9018f) (w 0x16cc78389e50d02 0x24f405c802313e2 0x24fc19c8a4d01ae 0x16ca05cc02f0e6a))) (q (q (w 0x2e45cd89f11172 0x109c0118087084e 0x47e21580d7810e 0x24840f388e71ca1) (w 0x15c435e89450dc2 0x25ac3988aa504e2 0x47c19882530bb6 0xbc39a80d71bd2)) (q (w 0x24f449f80b91282 0x185c85140c7818e 0x9541328de9060e 0x39b41d083a30762) (w 0x176c4f182e506be 0x22bc56489190102 0x1e242fe87770476 0x8f444b80890e86)))))))) (q (q (q (q (q (w 0x6542a7818b1186 0x249c0a6861f0332 0x23dc39a8087042e 0x35e01788db018e) (w 0x9540b790a11289 0x35c67e84b3160e 0x8f44578ac91232 0x24cc04088c30476)) (q (w 0x1ddc4f181850316 0x176c30f87010a9e 0x1cd4493814d0bfa 0x31c47b821711b6) (w 0xd6a06bc02f010e 0xe9c13287490c0e 0xd7c73683a10762 0x2243a187891aaa))) (q (q (w 0x8f445788971636 0x6640ca88c30476 0x85c30f854f1622 0x278c2fe877711ee) (w 0x25042ef8ae70bb6 0x3ffc2ad4089927e 0x3a4375892107fa 0x355449e88f706be)) (q (w 0x1c0c771874d10be 0x225c0c58d470106 0x22bc4e8823f1186 0x2240a481430276) (w 0x1ddc3988aa50eb6 0x10542fe85db01e2 0x1cd417288f7042e 0x21c05c80c711b6)))) (q (q (q (w 0x2142017c0d7005e 0x8f411f88c30316 0x2e3429d4087842e 0x1e6c38f8557020e) (w 0x187c024809d088e 0x28845b940898a9e 0x31e14484ee8173 0x1bcc30d884111b9)) (q (w 0xed40b78d331cbe 0x3c43d988a3114e 0x3d0439a85fd0ff6 0x1d8a06bc70711ae) (w 0xc247c0411f872e 0x3242091c3af084a 0x38bc50f412585a2 0x5c61fc8fca82c3))) (q (q (w 0x7f20bac00d1211 0x187a0c8c0970336 0x74e45788db0276 0x1d8a102c8251209) (w 0x852103c3250446 0x8f60ae8209815a 0x287a13dc4b109e5 0xb2e21e82898a7a)) (q (w 0x30da17dc9f906e5 0x14c42e643038a7e 0x21cc38c8809053a 0x355412289330bfa) (w 0xcfe20584728637 0x1e9a1acc24d1c41 0x26e41d08e8d0092 0xd6e4cd87b30f82))))) (q (q (q (q (w 0x1f0c39e8e631075 0x1e121b2ccf90b26 0xbca1c6c91f0b2e 0x27d430180a1023e) (w 0x28843c2411f8c02 0x2644984391882a 0xfac47e4099813e 0x26417a829d07ae)) (q (w 0xd4c080837b1936 0x398c1cf839b1716 0xe341c8904d12a2 0x18044fa85db13c6) (w 0xd6a04fc41506ca 0x3c43b1809b05d6 0xd6e0a684070a9e 0xe360ff8f5903f5))) (q (q (w 0x2ab439a80451b31 0xe9e6aa800c8723 0x12321d8cfb91b85 0xe4452443cf8c76) (w 0x33c06884248723 0x1f9c24c868909e2 0xe4407887c70c02 0x1245ea87ca81a3)) (q (w 0x126c36885c90b9e 0xe4429985ab0b52 0x173c23687fe87f7 0xff624d85b109e2) (w 0x194a09ec3910279 0xe442fe44058722 0x3c2205c777080f 0xe442c940f18722)))) (q (w 0x1f040c28ca68823 0xe7450a81fa884f 0x233c41d44398722 0x15b2234c391121e) (w 0xe642ca446d8722 0x25321ccc3910d42 0x99c3cb44738c0e 0x11e61c8873284cf))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(5,14161666199),(6,14362878139),(10,118210050777247),(13,1085496166010273951),(14,86440483710397902728937489),(17,1035930730445004973),(18,72846304045474638944657577),(22,1058472368014614667),(23,15705055407),(24,16443531378),(25,72544183289034425093308463),(27,55616823422433217888854151),(28,995381289220464673),(31,105563720712225),(32,8539191583507310222807736428888104),(33,435805674616520401644369838214),(34,106115422871711),(43,6494024117452704669832),(44,66498410321676530493775905),(49,8892199937223676919961),(51,936862535705043083),(52,15717511525130361974661126),(53,1974445),(54,788217356501590155),(56,16174653473),(57,1080969475833340048),(60,100949475365900790123454481),(62,132505983500321),(63,136905372663886),(66,788217356501565579),(67,7121168371710647820319),(68,2312449737668424247283055329533974),(69,842269347921576050),(70,74962256289173872434462767),(76,1751943688910684175),(79,614090803521155545268369088544),(82,23575750664013640577925126),(92,11438098323966465032223),(99,826971452515142071626267508750),(102,4868347809888575149603633475354655),(104,32342123337935603393560593),(105,1116998270368210976),(107,7895918115859817259038),(108,106115221414045),(109,1288166384773357594),(110,986384536400289931),(111,747788327763269539918829051921),(114,6899870500373311791134),(116,11585073224685896048666),(120,432),(125,1085496717980836020),(126,136355281010803),(133,16712081601),(135,8117409653533988569203),(136,777444480735427014248030617606),(138,102266595106931),(139,69520835334951980304293930),(143,23878683293368076772573215),(144,4243233054552072970269),(145,96722957958226299228504096),(146,32038784983802034270830602),(148,4243016875171815571478),(151,113812742193227),(152,445706777042293249384404631691),(153,534854175943384603354314457224),(156,91282533493061170858680334),(158,311),(175,70730204160225930347069582),(176,8670956118424497504398),(177,3357586677029776121870),(181,995382389537398817),(182,34088216215574),(183,11437526309087750701081),(184,11584848044704326213661),(185,614090802118986821234055184414),(186,14362828864),(191,15503728827),(200,86441553765685858700353547),(207,12765664863547799822362),(209,7084265881867237064737),(225,11142869307262696292399),(226,544759510605645776477924524178),(227,96218408665137),(229,544759510605645776477924458634),(231,8855473062463005909031),(233,711652308169261082),(234,1917101),(235,9150454352606544199696),(236,299615644908448921279753863201),(237,2914864812663677116442),(238,96718234826099057001693231),(239,50180648906686069482110886288065486858),(243,108203325485551235583762470),(244,67133519155187911042231414372339908647),(251,1058466323049865370),(252,932333094467477639),(253,10551816850933027127318),(254,10551816850933027127310),(255,10551816850933027094542),(256,10551816850382935736334),(257,14428790823),(258,4746623653796751577698896670343194),(259,4169256928722756558865),(260,716157013214765191),(261,16443154546),(268,869282696730730518),(269,86871888756769),(271,15385102522564311965755),(272,75264524574545525981036622),(275,105563586494497),(276,105563586428961),(277,83572547919905),(286,968361341395017863),(288,508963937866727472),(290,119857236893723),(293,222104838832168),(304,31131758528153741401669642),(307,34759015656393337502670870),(308,1040427732532715665),(311,72846414577305448212709491),(312,16711688379),(317,1058466323385409678),(319,7018560560291902968517783527350291),(322,1058448728581586990),(323,539806844012511055577709920394),(324,986406530189967560),(326,128104850071694),(329,69823362131476081516896302),(330,864777997994369054),(332,6368961373794592717348336134660142),(333,96721149956649935203401760),(342,17531121683048928624328710),(346,869296993402249238),(347,102815948316811),(351,9150269643441586962464),(353,6862972516324592582815),(354,58337090781289903558967318),(357,986406529585987784),(363,2332747007691072335414038056222758),(367,8855473096556255772759),(368,130302598029450),(369,716156463190515850),(379,4243237584543737692202),(381,120958292738163),(382,4280162589091381624882),(383,792729752825872427),(385,64987621918987124745617555),(390,16711901397),(393,72541969292369486036795424),(397,65894390196776276448493627),(403,33851841631294956146851856),(404,33852284366665173325643792),(415,477898052143236696720227385366),(416,217903744076348815426325757966),(422,4868293345967603203088656224075916),(428,1058472368081854637),(429,282276625491981290011659337759),(434,74962256117989256026513440),(436,102816485367922),(437,132504104452129),(438,579425458482892557694504747046),(439,72846340961487381704859846),(440,136354878636147),(441,98968060182643),(442,1802349),(454,1002817873374847139086988468246),(456,63),(460,846785747436581178989496287283),(467,12953542770),(472,1085496717980942542),(475,96718529974004235079254033),(476,8356949506672030891834229574074393),(477,869293695404605585),(479,16710361111),(482,927847636915314703),(483,4243192540849809039422),(484,103371201321320822661120087),(485,7464223873909382567510261274902572),(487,13872496541113814548536),(488,1099002567986659442),(489,986406526632845457),(492,19647332230746030561550358),(495,1414163272303001642),(496,1414163272303001626),(497,1414190210337841178),(498,1414162721943142426),(500,129208120270962),(505,96723216019024287420104736),(509,471006293541859169428238257925715126272006),(510,31608697295079588116064290290408068527680766754822),(513,2250764014361208225820),(514,57181517660198),(515,428),(516,130868618266211813188427790),(517,287),(518,103371201069098900751310918),(519,7504788693721333267596206997389361),(520,413),(521,132506923311279),(527,292768064666533936),(528,11806461178467314008096),(529,11806208975238779502624),(530,11806208975238511067168),(531,86446866914429972905197599),(538,220457719136328),(540,2066260533831104938006),(544,225331384385924658206408327174),(549,842271545871089778),(552,12027736552154121953286),(553,1892438),(554,15705333875),(555,70125667467950870095929479),(557,8560329705973458714759),(558,1040449725315760270),(561,134705409581170),(562,15235440754),(564,72542633564357355064721440),(565,981901281160478835),(566,3758506006),(569,8855491060922825105507),(571,886435798775119739300476305455),(572,517964540790104090),(574,132506923442376),(577,16443416690),(579,1693419988130136120),(580,792727003308638254),(581,11437499287489785298969),(583,1058466322848080019),(586,11437819058458370441241),(595,132506923425997),(596,136351522381933),(604,995415378242396298),(607,1693419988130267192),(612,1630361895557636173),(614,113813212414094),(617,963886882650996851),(621,990912328639283339),(622,1080969473349263407),(623,39216688545572550453204164969797755020),(626,130307833077937),(628,1504246261309063238),(629,788221204657979531),(630,120410684416114),(632,1504245711217672206),(634,119860794843279),(638,14161436786),(645,9150287688078612226075),(646,7932820615057198170257),(647,1824019977129828369),(648,1288108114348081183),(654,72845344589573134576918664),(655,93698613920561149874995238),(656,131955691233486),(658,96218677321870),(662,102816082550923),(666,1657386792527724592),(668,14765662413),(672,1657386792527921232),(674,986406529451376754),(676,1657386792527921200),(677,1657386792259289136),(679,279240771163570190),(681,15436898419),(685,112443752355270242096021554),(695,544983387828797465),(696,134156526633132),(698,225331384312137681361747558431),(699,73752592536779443454320793),(701,10201260055),(704,11142315338119512449038),(705,20106885893416393068330141799116275750),(706,1085481323139809415),(709,120906233092572646318964786),(710,1540279456911474758),(711,1540279456911474710),(712,136352327991353),(714,1540278906820018198),(715,1117005970171084857),(716,886435798775146760898240577583),(717,517948045967949846),(718,14698586266),(731,70730204160229230425260170),(734,103367400792108542871592982),(736,15839174770),(739,2039910),(740,1558296054712647754),(741,1558296054712647706),(742,1558296054712582170),(743,1558295504352788506),(745,9003029042994028437618),(749,3440702),(751,3407934),(754,517972784979501082),(755,8154433776309922652310),(759,508963385896067089),(763,767611684168092490685124821032),(764,71032915140390865211629706),(765,12765628834750780792858),(767,4243233078744013463599),(768,3473470),(769,355810211233259542),(775,3948017612972844769342),(777,113652751966364216383438932),(780,32438948806682),(782,1612416766616289350),(783,279240771163602966),(787,8117553798412569755763),(788,986399381619105906),(789,8892380109248801398926),(790,8892267506061763010702),(791,70730204160208885702017159),(792,1080947480969535511),(793,34760417753075723381891134),(800,86441110967249853172858887),(801,1612355193965133865),(802,3383355),(803,932341340871843987),(804,111234457600773039487164461),(806,2039894),(808,14698586226),(810,9002839869819446337689),(811,1085481323140030609),(812,70730646931628243079741599),(813,990912325082046578),(814,2398292923257224110102),(817,986400482003206258),(818,1117025214175510701),(825,1117027413601452147),(835,7464226349789387355817909219360840),(836,3948013103325702045758),(838,1116979579207532594),(839,1085496717980688557),(843,12885368857),(844,1116998273187676192),(845,78621993984042),(848,4243233078742872473638),(849,842274845479813235),(850,522480785270915134),(851,292766414593589277),(852,99516406693921),(854,62568995426430379329896481),(855,1058466323318284403),(859,9150666053125447975027),(861,1544801199621603384),(867,9187564032779678744752),(871,32989308665882),(873,481918149437308975),(874,292768064666468384),(875,113652751966364216383176756),(876,4243233078743140909098),(877,279249568330498086),(878,56628070440974),(879,32989308600346),(883,102816418185331),(885,63225945612314),(886,136355213844595),(887,132504104575091),(891,986405978688954483),(892,292764765259038737),(895,74962293205220706565341299),(896,409860003831472150),(898,56628003291150),(900,1657439569421631536),(901,1058442131310518414),(902,96723215838813775563456544),(903,990912328974811250),(904,792338148881836433322642178080),(905,842269348861263986),(906,414381199000584218),(908,63225878364186),(910,9150566931048664883227),(911,391858252256100374),(913,594269254158792084638411382816),(914,391847254589431834),(919,1080966172868739123),(920,3449191),(923,579422134970316159343226077299),(924,9150512881256066441231),(925,4464621029226359275576),(926,11806425149670160719904),(927,102816753729651),(929,216055242899462),(930,933974),(931,218254266155014),(932,213308745809960),(933,34456636623030742931537938),(934,222652312666118),(935,224851335921670),(936,224853617901608),(937,6899802945829683224716),(938,936862535503962271),(939,8633913987295756763182),(940,1085485721589465289),(941,3547451),(942,4243161012903638188054),(945,292768064398032928),(946,8633913992245169840270),(947,130868618315751959851843598),(951,3383583),(954,134702188085363),(955,3514655),(956,11806208973589243486237),(958,827014676889565655717609332750),(959,220455571390504),(960,216059672625224),(961,282284483509826800599920066592),(962,4169256928722756689952),(963,120410080518283),(966,1802357),(967,164380478373928),(968,32038452888361113923944458),(971,11806208973589243494429),(973,3800425643785434152982),(974,481939041164967978),(975,3547439),(976,34155954825249060804501518),(977,3984978655114472964138),(979,34456525938062699905761286),(980,9150670557827942711496),(981,792352656434416184639904743456),(982,7018293144695921463842028973703194),(985,3547447),(987,3187027),(988,136895305277523),(990,61484056204830836598152633371479973932),(991,13208332681419566997551),(992,1288077324331507738),(994,1053963273715146890),(995,3547457),(996,3187043),(998,522480784197009458),(999,218258695880776),(1000,3252597),(1001,222656742391880),(1004,3318087),(1005,15052930516600733884422),(1007,3285347),(1008,134156593750236),(1009,86441110967258649601458198),(1012,3514703),(1013,32342566113845914806902846),(1014,995414828620832910),(1018,17044175241230),(1019,3449175),(1020,7505070978810781986962331767668786),(1021,3514711),(1025,71946777681974602079229297387702050845),(1026,579425459774628592790428836040),(1027,12416622685),(1028,3514715),(1029,6125881982250684735367682497757198),(1032,1824024375511933004),(1033,1085497266461343889),(1034,7505070978810781986970028349177906),(1035,986405980031524979),(1038,120410886070429),(1039,1085496715766096047),(1040,8338874180054748971122),(1041,8080637785666051260531),(1043,842269348122902642),(1045,136903896170696),(1046,581891969423525057927769604234),(1049,14765432946),(1050,127006478893120),(1051,72541969292369486036828192),(1052,62870636662092568835793031),(1053,292768064666533920),(1054,481917599077490714),(1055,7627097171416228316218063256559649),(1056,1892466),(1060,8633913987296629211182),(1061,11142342363015744405542),(1062,544999332492328985),(1065,792356587177400458847073992736),(1066,8634112159971199967296),(1067,463914196288266251),(1069,14295474290),(1070,2398355978599809671185),(1072,102816485163122),(1073,481918149437284378),(1079,14832853192),(1081,8634004018602950770714),(1082,14161502355),(1083,27506272503542194532073478),(1084,614091105937086966688518373491),(1085,3383667),(1086,15975173127648921772049),(1087,13577312604387119996975),(1089,8043744249685446475798),(1090,4219253737380756607687866854924310),(1091,869290946692645017),(1092,932351236409311377),(1093,8633913992243559088167),(1094,66496823744058005826723980),(1096,14832836817),(1098,720663362091008139),(1107,117658348617751),(1109,508942496047685664),(1115,3357640721874572009491),(1120,8634062628074900676755),(1124,8855274911783164182555),(1127,8855301948774091194429),(1130,8043708259925788049435),(1137,7637816825065451446305),(1142,78621993992239),(1145,9150548933144977547322),(1160,8892371088854870253727),(1168,128658296430691),(1172,8053899350),(1176,213856219643910),(1193,8486466158039661658246),(1195,113813010628689),(1196,113813011112078),(1197,11142342353119804121105),(1199,136354877808745),(1200,8486340029205837258813),(1201,6420237140058287759494),(1202,12550594707),(1203,1058459725644046478),(1204,1058459725644292241),(1205,3449209),(1206,102260688543771),(1207,119311441690777),(1209,13872496542763753201752),(1210,8486484160886587252763),(1214,3383611),(1215,3099395317540793450536),(1216,3481959),(1220,1121528814138654798),(1221,128656887840945),(1222,1085496717511106767),(1224,8523382166934332252302),(1226,932356186829086879),(1227,116562259992721),(1229,3547423),(1230,3514641),(1232,1360143715536330794),(1233,11806425149669892284448),(1238,846853145309220564801958363154),(1240,1117022464390103220),(1241,869296994677686418),(1242,27918860446),(1243,2176945508470663233542),(1244,1288077324331507726),(1246,12322888959833724805134),(1247,105563720646689),(1249,1396182409300820006),(1255,2629947),(1257,132506923630800),(1258,7490080713748104462364),(1259,132506923581642),(1261,968361891486441614),(1262,932341340871843994),(1265,3449143),(1267,3481963),(1269,3416379),(1271,120959232483488),(1272,106115288629401),(1273,120410416455834),(1274,3481903),(1275,72543482209186732198461582),(1276,14765433011),(1277,1116998822540869784),(1278,720663361889640587),(1279,113810124955694),(1280,87420771614766),(1281,120407194820742),(1282,3383607),(1283,1761382),(1285,23878683293374124153634847),(1291,963857192078991494),(1292,544997681681260576),(1293,1035921382918176814),(1294,106114617548960),(1295,120410617757896),(1296,16644571193),(1297,932333094467510411),(1298,932347937941610635),(1301,213310893555784),(1304,720663362091032723),(1307,106114953126063),(1308,10801235121238092166484008581652889606),(1311,102815008776326),(1313,1035945575932190859),(1314,1040445325121503367),(1315,1085496716370075823),(1317,932341340804694166),(1319,986406526632845459),(1320,3416411),(1323,968388282987126926),(1324,1896072624640409638),(1329,106114952986670),(1330,2040035),(1331,132504104575136),(1333,708167596529302768272017711126),(1335,921139219294373828201833463858),(1337,13208413754460270542886),(1338,1058470171944542347),(1339,8633787858466026315806),(1340,846816881224440323224990384150),(1342,119857236664347),(1343,93469629595694),(1346,8486340030308973068315),(1351,134702590853272),(1352,1035911480333361176),(1353,96768768532615),(1354,129207314784410),(1355,1040445877024571527),(1358,114363102224523),(1361,136905305702581),(1362,3449203),(1364,968376734893449369),(1365,8634062630277010899082),(1367,8892371099300633370793),(1368,986376289995858059),(1370,1035947767102824487),(1371,986406529786822795),(1372,1058466322915647686),(1373,968387732895285383),(1374,65289669010057027776749704),(1375,118208171532426),(1377,113808983597127),(1378,102816753819802),(1379,968380033428299918),(1381,101716906614956),(1382,8486488679886492393677),(1387,8634067138824709456076),(1389,1117025214175772877),(1390,1918659564040838266886),(1391,32340684347767820887670790),(1392,61484137579594074254026127533993844763),(1393,3416435),(1394,1085496718316282025),(1395,3416427),(1396,129754922918058),(1397,10551947485560669732895),(1398,91277847263391892178780174),(1401,455612715245090992391564951686),(1402,1117021363334103097),(1403,117657945956491),(1405,7895922620561037049995),(1406,114363102060679),(1409,1053944579265749130),(1412,136349642924089),(1413,313095504809186272934324138565507451306119),(1415,132505379938511),(1416,10551803340134145040406),(1419,1612345298024710191),(1420,932333094467453063),(1423,1414193508939948058),(1424,129207784136843),(1425,136350247673913),(1426,1058466322848465038),(1429,8892393606303452627088),(1430,8670987616130876784779),(1431,16174678125),(1432,7969808679346279465096),(1433,132506923581610),(1434,87421711769734),(1436,102815948423283),(1437,7564079388915934544008),(1438,129207784562893),(1439,788217356233130129),(1440,986376289995956366),(1443,3209985697894533160986),(1446,87421510402081),(1450,114363102478471),(1451,986376289861714060),(1453,136355616497779),(1457,1053962723153895571),(1458,13208413754460270772294),(1461,94904624852840169098043423),(1462,12765561280205473407007),(1463,891425031574052344718489616454),(1465,1396163716999168031),(1466,8707921672962785788108),(1467,12766061192959392145434),(1468,87971601760395),(1469,86441110967250403264249873),(1470,11806425149669288181785),(1471,1058442130840871051),(1472,102816283877533),(1473,896304297448423559),(1474,26297235985448724523532298),(1476,1053937981860438159),(1477,66524815949856),(1479,981886983818403975),(1481,936862535235395729),(1483,12953321529),(1484,121510599188622),(1488,579425459663930110651060027592),(1489,129207784521837),(1491,104576031409769848825667615),(1494,299607786669183913019509448718),(1496,8892389113699881304268),(1498,968361891486376071),(1499,87971601694743),(1500,1121526064285843656),(1501,1837530776011939919),(1503,106114953076896),(1505,14832697501),(1506,1085497268071800977),(1507,4132561606655254822952),(1509,111838699712602522761609266),(1510,132506990485703),(1514,1504253408134668358),(1515,130305953980587),(1516,1085496717980950733),(1517,120410080764061),(1518,198465338834984),(1521,120409074057373),(1530,65289410557456870878118033),(1532,205062408601640),(1534,747764146627700804244639965211),(1536,12618090908207934595091),(1537,1085496717980852429),(1538,132505379938449),(1540,136903761952921),(1542,16711909557),(1544,14314966168713455632424),(1545,87971601760283),(1547,15839404232),(1551,195166803951656),(1552,932333094467485841),(1553,16175030477),(1554,132505379864733),(1555,12027736546106740891654),(1556,8670987639222433071242),(1559,569517707961641409315949715604),(1560,72845861093901949281116299),(1561,1117025214511390934),(1562,1117022464725639347),(1566,1842034374364004401),(1567,70730204160225930347012234),(1569,106115221397649),(1570,1116998273186873401),(1571,106113610752145),(1572,1058460275534078091),(1574,1058460275534569670),(1576,132506923434153),(1578,106114684543133),(1579,1040445326933483655),(1580,8855419042361449373723),(1581,13355924648406880313355),(1582,16175038669),(1584,1067469673812541582),(1586,12618090910408166268950),(1589,129205166882955),(1590,1085487371528036553),(1596,1085495068377948360),(1600,7121271970451505946673),(1601,134703127896224),(1603,842260551828660366),(1604,1058448728514699406),(1607,13873068568094002643060),(1610,8892118861434395500689),(1612,1842004685268148230),(1613,1747432393037717551),(1614,1824007878944710662),(1615,1819489987075645487),(1616,986403780672577695),(1617,120409073991837),(1618,1040428282691068039),(1619,129205167055002),(1620,932356186829086859),(1622,1035924132972314758),(1623,896312544523829383),(1624,120960977551507),(1625,8633913992795529773222),(1626,1085463728604979342),(1627,120411087610010),(1628,936862535235526815),(1630,8634058125027579117706),(1634,8670987648019868237962),(1636,869291496448450713),(1637,106114214731921),(1638,106115020095641),(1641,932341891634348177),(1644,109411608748178),(1645,128108541042822),(1646,72544183090809514660061227),(1647,12550750355),(1648,1121525515402256537),(1649,8523382166934332694682),(1650,968388282986668167),(1651,120410617741466),(1653,1085494517682487497),(1654,269898132273184108093777444874),(1655,132505983983792),(1657,102815075917978),(1658,7084261355171288047646),(1661,98416425255046),(1662,986402131404865678),(1663,69520835551177540049952810),(1664,102816082509963),(1666,98967926169768),(1668,941366125936386095),(1670,14832853020),(1671,28724166703),(1672,968376734960574611),(1673,1612398074918617126),(1676,1666447868322136114),(1678,66498004470788910746787873),(1679,13651113095329869389883),(1680,8855432564711244300430),(1681,131955220938833),(1683,1396179110363332646),(1684,132504104665261),(1689,1540297598853234713),(1691,120410080534685),(1693,15435423783),(1697,8080619765770252140577),(1701,1049465171377447046),(1702,1035947225669755014),(1703,747778050492341194612722188326),(1704,129207784546474),(1705,927828394320977935),(1706,1761394),(1708,1540279456911474719),(1709,7600896314770914394139),(1711,7600923336362504347663),(1712,164378196393990),(1713,788217906391597191),(1714,788217906391621767),(1715,986376289995923603),(1719,842260551761551502),(1720,96217938935951),(1722,120410080764051),(1723,932341891634372743),(1725,87421443252359),(1728,788217356300263559),(1729,129207784399021),(1730,129207784300717),(1731,66194592298163197122363531),(1732,102816082665626),(1733,102816753819818),(1735,87421577379898),(1736,132506923630768),(1737,224308023312483),(1739,968361891486474387),(1741,1053944578930204827),(1746,792729753027223687),(1747,225331384349031170608812253199),(1749,55617118610871343442477204),(1750,1085496717980590253),(1751,1058466873409249419),(1752,71032730812578761746538634),(1753,752189109372567687),(1756,1058470170803527855),(1758,13577348635934797389872),(1759,111225640025577860217970735),(1761,16175161564),(1762,16712040629),(1765,16376537323),(1768,11585037196439035723823),(1771,13355929156955920621615),(1772,911198831170329092483483123760),(1773,34759827421229969580310534),(1774,1058466322915647630),(1775,128657693171867),(1776,8117436673482284015764),(1778,136349643120727),(1779,136353804386393),(1783,132504104632497),(1784,8634058125027780444298),(1785,7637861857213501554830),(1786,102816485187731),(1787,842269347921715334),(1788,7969822190145161461783),(1790,132505916735669),(1791,75263159357832243644145800),(1793,106115020071065),(1796,13208386729564038815782),(1797,1058466322848104590),(1799,130305752514731),(1800,13208337187767973437487),(1801,96768767614991),(1802,132506923434160),(1803,4746653365566915461945481910894726),(1809,1085481323139948679),(1811,932341341542989970),(1813,936862533691826311),(1814,12953518113),(1816,594282251329500161835642519694),(1818,8671005660219421343883),(1819,986402128183541899),(1823,129205167063215),(1824,1053945129088696492),(1825,16175038637),(1831,8043694749677467713692),(1832,13872496542763753201720),(1833,1116998271307816990),(1835,1085463728873414798),(1841,1117024661869035577),(1842,8855148803289835233310),(1843,120410617364555),(1844,8080516174183870578843),(1846,1396179110363332630),(1847,767614100101202774585883484187),(1849,1035941169227751463),(1851,119860592730187),(1854,70729023428980979902242951),(1857,64986551913254707258335368),(1858,198094285300995605387404460046),(1859,1630433370859986986),(1860,1117019159478525991),(1861,1085495067438088337),(1862,1396163716999069727),(1863,50179614501320403205255507223513284614),(1864,106114684551225),(1865,106114684543121),(1866,64987289796530653948436616),(1867,11437373172956323430419),(1868,777516413555760094553181634604),(1869,1819518574713471015),(1870,118207768879242),(1871,113260301246479),(1872,8855364983772758269967),(1876,64987511238522682488291475),(1877,106114617442449),(1878,12618036865563303231567),(1879,1932087675817869326),(1880,70730204196259672953536647),(1881,1058466321506099357),(1882,102815075917981),(1883,6126025544605040431963892701560870),(1884,1058470171944280203),(1886,986393881175244833),(1888,788217906391629969),(1891,1058466873409659027),(1895,1058466322915647623),(1896,66196437121191554804023440),(1897,1751932692720738310),(1898,129206509478058),(1899,132504104591520),(1900,869296444989079705),(1901,106114617417881),(1902,792729753094307879),(1904,1396207701826478130),(1905,213857092165642),(1909,542281213524130139694121042072),(1911,162181455118376),(1915,716158662817693830),(1920,14765465781),(1923,16175169712),(1924,891425031574052344718489354278),(1927,1396182408294162473),(1928,130304208887976),(1929,1035914782559625239),(1931,136902151151776),(1932,93468018663463),(1933,7504788693721075031186426613301288),(1936,1823983689688825871),(1937,960732746783191983022968004646),(1939,1918659564041710788618),(1941,981890282084319289),(1942,129206173704365),(1945,111829881547431942942285874),(1947,1085497268072161425),(1948,1639371844329496620),(1953,1010267275345448851108805279782),(1954,86446239594474299149639712),(1958,932341891634348167),(1959,96768164479022),(1960,3288653839),(1965,1121528812259319953),(1966,1612345298024603689),(1967,842269349196734606),(1968,14462706763836066160646),(1970,132505849626805),(1971,1116971876787626000),(1973,8634112156672665083962),(1974,981902372550991895),(1975,102814874558598),(1976,8117346603139205382289),(1978,8117382631936224346265),(1979,65288783476248604570755222),(1980,131957100216437),(1982,62871780292669494613074056),(1984,16175161520),(1985,1116978473857392668),(1986,11142315362309506465839),(1987,15839486109),(1988,13651108582384393183291),(1989,7674566190327541407759),(1990,1824007880823758854),(1995,1747430194349965352),(1996,13208386729564038815791),(1998,108203325476538537428508719),(1999,134156526633141),(2000,8855491099955487432747),(2001,1080963428250927248),(2003,1058466322579603590),(2004,14905446625006609326090),(2006,9150566947541339070491),(2007,106114483216529),(2009,8670987648569691291822),(2010,8892389113697733558444),(2011,8671005666816961405067),(2014,14905478146905801613352),(2015,8855504605810728960144),(2016,932332544376094859),(2017,5903674262249538666630),(2020,131953073455153),(2022,15975362285431414972430),(2023,842260551761551505),(2024,8671005660219421368459),(2025,108203325485551235583762479),(2026,8080642294766793973914),(2028,48362825755862776908226697),(2029,120410617389210),(2031,1117014218320576540),(2032,1085496717980688523),(2035,1085484072322023622),(2037,109412029908202684592807978),(2040,7859263322892843270280),(2041,7505070978810781734718419558088734),(2042,1396217599444803643),(2044,11437526324481114939430),(2045,7600743172038122463310),(2049,1035941726299480203),(2052,614090803521092503120124559407),(2053,932332544376094855),(2054,968387730009702535),(2057,86871620321313),(2058,1121502422235340957),(2059,136905372475552),(2060,1932092624492707862),(2061,11437526317883843747862),(2063,1121502421832769696),(2064,105563720744993),(2066,65289927079803932852248712),(2067,132506923376816),(2069,105563317993505),(2072,869293695672983697),(2073,869290946088607889),(2077,1035907082286850064),(2083,842269349062525062),(2084,8670879544034477555811),(2086,1080990361922691111),(2088,1117025214511497416),(2089,1121528814205796521),(2090,968380033428308121),(2093,716158662482206859),(2099,6826110546776555733132),(2101,596747853951963501626255376520),(2102,4482848325663525781442146834940040),(2105,12953321521),(2107,968387183005720710),(2110,8671005645373866885254),(2111,9187564045974623625361),(2112,26296313544647951348129821),(2114,120960105144491),(2115,12765664862997775466522),(2116,9150638968851158327395),(2117,132503030800430),(2118,788217906391654539),(2119,1058448728514551943),(2120,85766269542459),(2123,132506923442352),(2126,8634058125027579355278),(2127,4746653365566915461945483857084550),(2128,2039922),(2130,1010262439420710375717817466898)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568399 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c62246c22f1d81 0x85c6cb449b853a 0xe4412f816e896b 0xf4654783d08997) (w 0x23f462c835f0871 0xbce1c882f28873 0xbba178c39105e1 0xe4417a42ef8722)) (q (w 0x10961c8842485eb 0x7ea211c3910845 0xe440ff41fb8722 0x7f61c881fc83ff) (w 0xe72100c3910401 0xe441cf439d8722 0xe6e1c8839a873f 0x153a1d0c3910741))) (q (q (w 0xe442b744d18722 0x13be1c8857489af 0x177a279c3910bb5 0xe4430044f78722) (w 0x14c61c8860e8a4f 0x2dea29dc3910c3d 0xe445d6454d8722 0x15461c886328a9f)) (q (w 0x1a922abc3910d41 0xe4475b45638722 0x15a61c88e848acb 0x1b522b6c3911d1d) (w 0xe4436c456f8722 0x161e1c886da8aeb 0x1c322c9c3910e75 0xe44388459f8722)))) (q (q (q (w 0x16ce1c887148b63 0x1d8a2e8c3912035 0xe4414d45d78722 0x176e1c8880a8537) (w 0x28e22efc3910f05 0xe441db45fd8722 0x18061c8879a876f 0x1e72307c3911415)) (q (w 0xe443d146158722 0x187e1c887aa8c37 0x200a319c3910fd5 0xe443e646538722) (w 0x1a861c887a08cd7 0x20da352c3910e49 0xe4441d46ab8722 0x1af61c8884c8d67))) (q (q (w 0x3a5a346c3910d19 0xe440b146c58722 0x1b461c8885282c7 0x217236ac3911e45) (w 0xe4480446d98722 0x1bce1c888728db7 0xc4a386c3910f09 0xe4400e43138722)) (q (w 0x9061c88240803b 0x2212388c3911105 0xe4445b47158722 0x160e1c885828e4b) (w 0x76a16bc39105ad 0xe4404641db8722 0xf661c883d8811b 0x9fa344c3910d11))))) (q (q (q (q (w 0xe440ee427f8722 0xee61c883b883bb 0x5ca0ecc39103b1 0xe4415f41738722) (w 0x45e1c88116857f 0x1c7a210c3910841 0xe442cd471f8722 0x1cce1c8875c8b37)) (q (w 0x1f8a019c3910065 0xe4432047358722 0xbde1c882f68c83 0xdb239dc39115d9) (w 0xe440b6436d8722 0x77e1c881de82db 0x17da20fc391083d 0xe441a045f78722))) (q (q (w 0xf1e1c883c68683 0x5ba391c3910e45 0xe44043416f8722 0x2261c88088810f) (w 0x642091c3910245 0xe440e941918722 0x8161c8820483a7 0xfca103c391040d)) (q (w 0xe4418d43f38722 0x47e1c8811e8637 0xbf204fc391013d 0xe441c642fd8722) (w 0x3c43d9839e871b 0x39f46594391a09a 0x1d7637e89b08e83 0x249a3afc82d194d)))) (q (q (q (w 0x5414943c98792 0x4c600381308ec7 0x108c1edc3db05e1 0x1da60c586de8847) (w 0x176e04080ab0bb5 0x12cc22e80611959 0x12cc67e80bd0006 0x13ac67e476b817a)) (q (w 0x1dac4a98ca90c6a 0x2f62598003017a 0x33647580cd11b5 0x14c0558b570435) (w 0x13ae10b8e370176 0x2ac7f383ef0065 0x154c53a853d00ba 0x38dc25985450e06))) (q (q (w 0x14f47ea80bd11d6 0x399406f903a8067 0x17605d80ab0bb6 0xce25980330bc1) (w 0x2c3c7f38d4b0d71 0x1e7c09c830900ba 0x2f4475800301e2 0x159c0198e370102)) (q (w 0x210425985e10bba 0x12cc01980071046 0x37941a088da80bb 0x12048508133114e) (w 0x13ac0408ce31a9a 0x2ec0018165124e 0xcc00388231c6e 0x21bc2f085670a52)))))) (q (q (q (q (q (w 0x37e25985dd0be2 0x332099c14d09a1 0x90c06f8fe71082 0x2ac05e85f1001a) (w 0x249c2758e370176 0x159c01980071046 0x17425985e10bba 0x1742328a7480bb)) (q (w 0xcc00388230bc2 0x17ac38740338966 0x19f471a855318c2 0x16c03084b314ea) (w 0xa24587405d8066 0xc4ac84ff12a6 0x2ae019805b0966 0xcc066cd551485))) (q (q (w 0xcc02d8ab681bf 0x18f43ed855682cb 0x23e423b825f0e9e 0x249a144c5e511fa) (w 0x61429d814d02ca 0x3c4d641658066 0x1d244db87b7089a 0xb543fd8315124e)) (q (w 0x161c6aa837b06ba 0x186443184070e0a 0x2384153825f0bca 0x170c46f88dd11a2) (w 0xdee09488f68683 0x6141a08927029a 0x6ec02380bd11d6 0x70402e80df0156)))) (q (q (q (w 0xd841d044658066 0x26c12f82890903 0x4a43fa88f911f6 0x13cc39880f10f66) (w 0xc3c07481de89d7 0xa2409c88fb118e 0x13ac0a1814903e6 0x1d6c39884650af2)) (q (w 0x37c07884f30f3e 0x2ac1a081651282 0x23ac02384e100ba 0x7040d88185017a) (w 0xdea02ec0330376 0x2f447581c1030a 0x17422e8927029a 0x2ae019805b0966))) (q (q (w 0x287a02ec84100b9 0x2a9453a86051a32 0x17941af84f311be 0x23ac02e80ab11a2) (w 0x6ec0e08185017a 0xcc02d84b312b2 0xcc76380088067 0xc5c04982f080bb)) (q (w 0x38244c085268157 0x101c3619018817b 0xed40a086bd08da 0x121c361839c81bf) (w 0x127462d40e9875e 0xf7c02783e08273 0x49c01a800882cb 0x77e11c817d0302))))) (q (q (q (q (w 0xa2636783950a75 0xd061d6813b0871 0x23f21bdc04b0f21 0x22721cacc590dd6) (w 0x16ec023808303be 0x7ec49381351dc6 0x1d2420581fd0f82 0x31641d183ab1cc6)) (q (w 0xfdc1fa8341116a 0x23f41ca8415119e 0x2fc3388d208107 0x1ec0f085d30012) (w 0xed4454407b9446 0x3b3c02e41df9246 0xe566d980088683 0x7e4004815111c5))) (q (q (w 0x8a44df82171446 0x10e66b28fc28817 0x544093906b0879 0x39b420c83de88bb) (w 0x13cc07889e30eb6 0xb5c17b446586be 0x111c7578406890f 0x2c7c4e78420893b)) (q (w 0xe8c12a839a8967 0xf9414e842b0602 0xc061af87b10f76 0x23aa275cbc31bf9) (w 0x674477453d8e16 0x9dc1934545920e 0x2e2c4e183f507ee 0x102407843278842)))) (q (q (q (w 0x56401a8b308acf 0x36478089fa8ba7 0x14366cb850c8bb7 0x2afc02990670261) (w 0x14e06c820f0422 0xc24098c6dd140d 0x2fc4758081085e 0x6a40d28009050e)) (q (w 0x14c10b8d97034e 0x27f40044053842e 0xf546888d8f034b 0xb146aa4287976a) (w 0x10c19b88f7048a 0x89444b8217049e 0x10b2021c8af1186 0x10c7d78e931596))) (q (q (w 0x15414383d3176a 0x29c10981350422 0x230c1128897042e 0xc6a021c8af00a6) (w 0x22246aa86eb03a2 0x23dc1228043157e 0x89444b83d3050e 0x22bc10b80531186)) (q (w 0xa7c15289b68087 0x3c43ad83e10dbe 0x23dc10c8d5480a7 0xbc19b813b1c7e) (w 0x22bc10b901311b6 0x85c21740558086 0x5b669d816c83a3 0x3c43d98203073d))))))) (q (q (q (q (q (q (w 0x25141da88db0276 0x23ac1298f17115e 0x85c0e8833d0686 0x1f5a02ac0550086) (w 0x15480941d18e86 0x332c1dd40438086 0x38b202ac043042e 0x1560218055077a)) (q (w 0x10a112cd3b0b0d 0x86e02a821b1c06 0x85c0388ed90851 0x1c6021821b1bde) (w 0x24fc47b8fcd01e1 0x24f42f78896858b 0x250402a88db0e06 0x86c10b8a6300e2))) (q (q (w 0x10bc7df875c80ab 0x33241e18daa80e3 0x2210dc10d04a6 0x41544ed805b03f2) (w 0x94c06c80368637 0x86c18d80c913e2 0x41544ed805b02ae 0x1c219ec9ef0637)) (q (w 0xe41268a670be6 0x154666833d0636 0x1c66aa82170086 0x93650e888704a5) (w 0x359410dc21b0011 0x16c0ab8071143a 0x154666905513b6 0x86a038c2170086)))) (q (q (q (w 0x33340388bb51f5e 0x85c4ed805b02ae 0x10e021805520aa 0x225c48483170261) (w 0x359402188eb0102 0x85c1098217015a 0x2ed4815405582ba 0x15602a8043042e)) (q (w 0x10f412984591579 0xf3202dc07700ea 0x60407b86fd051e 0x10c10b80350ba6) (w 0x15402189bf02b2 0x1c602a8043007e 0x15410dc043007d 0x5ec096805a8637))) (q (q (w 0x26fc01a85d30302 0x85c038831b02b2 0x10c81080550086 0x4c4475405b80aa) (w 0x3dc04080af0612 0x26fc01a807701de 0x10c10b896f2042 0x10c01f805b00aa)) (q (w 0x10c4df405b80aa 0xfa077c05500e3 0x15402180ef006a 0x23ac36d890881df) (w 0x1bf41e6828f1b4a 0x1c0c0c085d30a0a 0x5640bd812d180a 0x408401f80ef042e))))) (q (q (q (q (w 0x16c0218055137e 0x25bc448853881df 0xfc077805b01ef 0x350a02ac04300aa) (w 0x10c8108547035a 0x16c3c3800880b7 0x3be021902100aa 0x3b414785a10301)) (q (w 0x25bc21e8253007a 0x136c095812d1ee2 0x1640d8805f095a 0x16c00485f100de) (w 0x408401f8055042e 0x1660778043137e 0x85c52780550011 0x55c6c3405b80b2))) (q (q (w 0x2ac4815405f842e 0x10c02d805f042e 0x29c004405b80b2 0x89c1148157041a) (w 0x293c02a804300b6 0x1645018059042e 0x1bac6aa405980aa 0x61448488c307f2)) (q (w 0x85c107804311ee 0x16e021822702ae 0x17e02d82170a19 0x225402a84b50011) (w 0x10c8158157042e 0x166a02dc05b00be 0x11aa02fc6eb0832 0x10ec26a84d9111a)))) (q (q (q (w 0x409408d8fd881db 0x3b408d846a81df 0x11ec02a907681db 0x10c07b803e8237) (w 0x2a465a40f780b6 0x270c12a825f11d6 0x1c0c37e893d128a 0x35541af80f10f66)) (q (w 0x166a054c043137e 0x11ac1d785a5026a 0x355437e8521128a 0x15400480a900b2) (w 0x16c47b811b01ee 0x14fc076843c8153 0x40942d2803d1aaa 0x46c07b80a902a6))) (q (q (w 0x408401f8059042e 0x2424021805b137e 0x39c74a40a98086 0x85c5e181c503d6) (w 0x265c096851900b2 0xfc4df85152042 0x2a6021805b0152 0x395a073c0b711d5)) (q (w 0x3b605b87a91c1e 0x3aa407bc1850e31 0x35540be853f070a 0x244b4812b087a) (w 0x2a7474e8b031a0a 0xc141838333053a 0x23dc8108055042e 0x16c03880b70086)))))) (q (q (q (q (q (w 0x250453982550152 0x13fc280843f01da 0x1c42798731016e 0x16c49e89450152) (w 0x97c6938d5481db 0x54c093817d0746 0x15410b86ad0237 0x24f407887b32042)) (q (w 0x46a098c8eb0086 0x3e1208dc8eb042e 0x3124079893f0612 0x4c408d800900de) (w 0x1e7c3d980ed11d6 0x1c402a821701e2 0x24f447b90210152 0x22076c04300b6))) (q (q (w 0x10dc01e8f7d1d2a 0x10c10b902101da 0x16c054807100aa 0xa743028d5081db) (w 0x20421f87050c4a 0x13cc3988967189a 0x3e2c39d40f384be 0x97c079893f1f0a)) (q (w 0x85c47580f10f3e 0x10f403b893d11ee 0x2a403885b90b6a 0x16c07680432042) (w 0x2dc3f681ca81e7 0x16410b806701e6 0x16e42da843d00ee 0x3b481080a900e2)))) (q (q (q (w 0x10c01f805b0086 0x16c10d406780b6 0x1b94371897e80e3 0x110c1af86430d92) (w 0x181c341868516ca 0x1692076c4f30e62 0x2474e846701de 0x19e45ba84af086e)) (q (w 0x26fc8108055042e 0x3b433340ef8086 0x2002076c6070932 0x12fc2af85af0f02) (w 0x107428385090b26 0x1a046de85411212 0x18ec076893f01de 0x24cc2a981670af2))) (q (q (w 0x10444368847128a 0x24f44da8ae315ce 0x1c402188f71232 0x250402c805b00ce) (w 0x12641ba866681db 0x31745d8893f0c0e 0x2b9c499855300fa 0x3be48c893d136a)) (q (w 0x1264333868109bd 0x24cc10b893f0c0e 0x40844df80771232 0x3cc348872a81e7) (w 0x3b42dc896f1786 0x24f44da8ae701de 0x16c02c80432042 0x355403880670152))))) (q (q (q (q (w 0x23aa02cc7030dfa 0x4ac0f0405b8676 0x1d4c15b800880cf 0x16402a821700ea) (w 0x10c4df9021007e 0x6bc1f7805880e3 0x1d602c80432042 0x23ac18482030b0d)) (q (w 0x1d414e82bb00ae 0x6bc03382530076 0x408401f8059042e 0x15e0388043137e) (w 0xec741828f20d9 0x49c03381e304a6 0x15c00481ab02a6 0xfc02c8055042e))) (q (q (w 0x1c402189bf2042 0x94c1b3830280af 0x49c5fa803b087a 0x25bc74a81ab02a6) (w 0x15c03780770012 0xfc81089bf00e2 0x16402a8043042e 0x85c143822880ab)) (q (w 0x15e02c80550086 0x15c554850d2055 0x85c021805900aa 0x156117850c8087) (w 0x13ca02bc3190acd 0xf7a02cc58314b2 0x1d2436a829f0726 0xe9420c87670132)))) (q (q (q (w 0x19e3cf841d0756 0x84a037c64711d5 0x128a038c0c50016 0xe8203ac7470fba) (w 0x13443d980811116 0x65c29d407781e2 0x4400985568153 0x3be21984a081db)) (q (w 0x23aa079c35f0741 0x3624475411b8566 0x54e302861c8263 0x24ea0accc8911d5) (w 0x109c475416798ca 0x7162d888ea82fb 0x163a0e5cca711d5 0x25ac4f187f701d2))) (q (q (w 0x78630f88ea81d3 0xd620f1cc031311 0x36e447541eb8656 0x9943a6878a8407) (w 0xd7c29988f48437 0xace4b68932850f 0x39b414cc4170531 0x25c0cc87f4856f)) (q (w 0xecc13287890e86 0x1ecc1af8e6d0742 0xf047bb430381e2 0x1fdc0748166860f) (w 0x3ca074c7f714f2 0xadc30740f3829a 0x242448c88f7029a 0x3c43d984f713d6)))))))) (q (q (q (q (q (q (q (w 0x8e197802282cf 0x3d8215bc7d31d35 0xcb41ac431b8e86 0xcbe20887c2865b) (w 0x2bca105c20b1b95 0x3bbc2fb42438486 0x18343a7881a867b 0xbd466e82f28687)) (q (w 0x20465a873886b3 0x19cc127834a86eb 0x2d6c7c08dcb178a 0x1f0422943938d16) (w 0xeee20387770566 0x17f21dec14d0e89 0x5241fb82770556 0x12cc5c587191a4e))) (q (q (w 0x24742cb870102c6 0x240c47888d51246 0xf0607887b303da 0x53447b82b300bd) (w 0x24241dd8043124e 0x53422943cd9082 0xf864378dc287a7 0x109e1848a210bad)) (q (w 0xf34611868b1656 0xabe6b082ae885f 0x1a2c1f0cf3707c1 0xcf2217c42f079a) (w 0x10ee1fb83f50646 0xd7c50c84210c1e 0x3c43e187b31442 0x25044a289190c8a)))) (q (q (q (w 0x210430b842f11ee 0x25c04e85fc885f 0x183c268831f0646 0x119e040895688b3) (w 0x11ae4c6886f0681 0x10bc1e684b119d6 0x249c8408d0c88f7 0x23ac62b805d0e06)) (q (w 0x2504510835f1432 0x12c423d894511ee 0x242442083cd085e 0x28840a6859a80bb) (w 0x10c47b83cd924e 0x3fc202ec05d085f 0x174420447b806a 0x23341af817080bb))) (q (q (w 0x3a7c02b41719202 0x10ee21d84208947 0xf32256c2a307bd 0xdba1e6c8f70e06) (w 0x10f4671836f8c9e 0x6b47ed8543161e 0xf3442041ad9846 0xfe41448778879b)) (q (w 0xa2620887c30316 0x7fa251c1ed0945 0xf741d044af8292 0x254405080568967) (w 0x3b4c64d40579246 0x24ca211c1fd0846 0x39dc84344b58de6 0x1da225fc93f1266))))) (q (q (q (q (w 0xcbc09144d587f2 0x3e0226cc901065f 0xf0448b4427884e 0x3d142a683268783) (w 0xd7c1e082b3128a 0x1ddc20887c311ee 0x7b427989e3080e 0x4e40a18adc864f)) (q (w 0xfd41fb825b04c6 0x10844e1860707b2 0x5c446288c71f06 0x13cc4f184110f86) (w 0xa241af80f10eb6 0x14a43c686ca8783 0x136e2798aa515ae 0x136c2f883c11179))) (q (q (w 0x308c47b835f0512 0x109c4da8ae7064e 0xa2634e83cd03da 0x20245b685e31b85) (w 0xa740ce83e50f76 0x154c4eb84911666 0x3b4c608432786be 0xf7c1bb825b04c6)) (q (w 0x25f412989c307ca 0x3e043e18335140a 0xc9c49d89350246 0xa7425888f706be) (w 0x1bfc5998dad13ae 0xc9e14483cd0aa6 0x292165c7590595 0xaac3e185fd076e)))) (q (q (q (w 0x191407681430546 0x58c38087190bca 0xacc49f8945127a 0xa2427083cd1266) (w 0x1772151c8f7064e 0xaae0c2818b1fbe 0x1f7421f80ef16dd 0x24c43a385031052)) (q (w 0x52c0a28081009a 0x249c155853b03fa 0x138434e84910596 0x1cc420387770b86) (w 0x3e1c0b840ef89e6 0x2b9c07786670d02 0x181c07889b50eb6 0xf340f6894b129e))) (q (q (w 0x2b8446140ef9846 0x23aa0a2c1850316 0x349c16483091dba 0x28840358b8b0bca) (w 0x2b9c0a281fd0102 0x26d43bb89e3154a 0x248449f840709e6 0x23dc151803301de)) (q (w 0xf340f68289064e 0xc7c191837a81df 0x2e2c38c8a190dca 0x25144a08163191e) (w 0x104443689330566 0x23dc33080ef079a 0x3b4c04b81fc82e3 0x1acc1fa87491dc6)))))) (q (q (q (q (q (w 0xa6418f83230292 0x248c02b860f08b2 0x101c3bb89511202 0x126a02bc0f10eb6) (w 0x15c258867f0556 0x15e33085531202 0x124438f81f50939 0x17c47ed85dd0a52)) (q (w 0x111c0c2818b1186 0x1a045dd85408513 0x1b94371872d187a 0x323c5c585f10dc2) (w 0x24f431d891907e6 0x3bc4a0817100ae 0x191443688470f86 0xd02151c3cd11ee))) (q (q (w 0x135428288c30be2 0x19fc340829d0a82 0x211c15184b10cf2 0x24f44a086450c76) (w 0xf342a9805711ee 0x28aa02bc17101de 0x132439289310a5e 0x39dc09c8ba70886)) (q (w 0x101c4048919096a 0x9820b8c93f1266 0x25434283f506c6 0x9866df88ab16d6) (w 0x5c4130815f11d5 0x10fc00c808104aa 0x25045b2816303ce 0x24fc47b8945127a)))) (q (q (q (w 0x211c49089330566 0x1d6c27987310822 0x7b44da8ae701e2 0x661e680ef00ae) (w 0x2e2c1d78a190875 0x10443e1894906be 0x33b20afc4f313c6 0x96430a83f5012a)) (q (w 0x19bc18482fe82c7 0x138c27388eb0a96 0x104442389190946 0x58c45541718102) (w 0x10444238dbf054e 0x5c427080330eae 0x257c0fe82550102 0x25040a28b6503ce))) (q (q (w 0x24fc47b8945127a 0x2b9c00c85c31242 0x26d43bb8731154a 0x3bc02b840709e6) (w 0x185200cc3cd03da 0x156c1eb86691e72 0xfdc3a8884310d2 0x15e2798aa507ea)) (q (w 0x15c14082770179 0x3be30386b30bae 0x230a00cc0191211 0x5341ec41459fb6) (w 0x198a0b1c9271442 0x10f20b8ca95204e 0x1b5a12cc99714ae 0x1ea2130c75110d2))))) (q (q (q (q (w 0xa8e34589d308fe 0x23dc00c8d5502c5 0xec40a989d28033 0x58e2d3859282a7) (w 0xaae6aa87c1124d 0x23aa165c4070eee 0x14403a40af815e 0x1464de84f10982)) (q (w 0x382a03ac33b1025 0x6448442ff8102 0x16f40a583fa8033 0x1ddc2a8844704fe) (w 0x101c40487fb0fd2 0x9fe21780188297 0x24fc04084990939 0x13cc398815301ea))) (q (q (w 0x24fa193c919088e 0x301431984830fc2 0xd1c01d83270a0a 0x1f4721883304a6) (w 0x24cc0218927042e 0xc9e48c89bf007e 0x25c30085ab10ed 0x173c24e81f3013a)) (q (w 0xc9a19ac043124e 0x2044309432783da 0x16cc2e6852b0926 0x101c404841110da) (w 0xcee3ef88651032 0xcd440885c51d59 0x1fa440c833b17aa 0x111c20388090ff6)))) (q (q (q (w 0xcd219dc043124e 0x111c2fd849917aa 0x183219ac043124e 0x18ec5b283350676) (w 0x246422383271282 0x1fa44998043124e 0x13cc39884071012 0x195c6288ba0864f)) (q (w 0x390c56d883304a6 0xcd628d804300fa 0x162428080810401 0xcd44df433b887e) (w 0x7b449e8945064e 0x10cc2638686866b 0x1f3c2d5861286c7 0xdee2f4880d0fa2))) (q (q (w 0x173c2e6855906c6 0x2dc82443638c76 0xcec27f83b796ca 0x10740b185768677) (w 0x265c2a58bc30906 0x14a419d85050a32 0x58e31d8043124e 0x13ec27f843f076d)) (q (w 0x1a1c2d585928677 0x265c2a58555083a 0x58c2d9833b0a0a 0x19847e883630922) (w 0x211c10e8043124e 0x20243bb841110da 0x18ec2798731080e 0x17a421a880e82c7))))))) (q (q (q (q (q (q (w 0x1a0c26385408677 0x173c2e6855906f6 0x2024208886d108e 0x445394363880e) (w 0x16ac2be820110ee 0x28842c9437b8afe 0x16a419d437b86f6 0x111419d43b78b56)) (q (w 0xedc4b9858d0ac2 0x125c24f837b0b66 0x249c0b1893f06c6 0x26fc01f9021043a) (w 0x1fec3bb841110da 0x10c2798731080e 0xf3449e89450c76 0xcd44a081ed0032))) (q (q (w 0x24f4499827f064e 0x641598945079a 0x249c2d581d882c7 0x115c00441d98086) (w 0x49c14b8997087a 0x169c0bd81811fe2 0x163c01d80330016 0x14a41298919094a)) (q (w 0x3dd47b882890bba 0x249c10b8d0d1a86 0xfc20387fb0086 0x6140f689bf2042) (w 0x24f410e817b83de 0x3d484b8ad68303 0x8042ca80810a52 0x1fec3bb8043124e)))) (q (q (q (w 0xd1c0a682170a3a 0x9fc41982530076 0x408401f84071c86 0x343447b8181137e) (w 0x24642238163043a 0x249c0f683cd127a 0x20fa01dc0190086 0x25c6ed86bf0a0e)) (q (w 0x249c10086410b2a 0x104443688470086 0x76420387fb0eee 0x176423d800883b3) (w 0x127424886271962 0x36bc0ec813503e6 0x408401f82171242 0x18ec10e8d0d137e))) (q (q (w 0x111c279873116ca 0x10c49381ed127a 0x2064330860c83b3 0x141c59d881115ae) (w 0x124400484e9006a 0x14a46a185d90362 0x80430085950102 0x1fec3f48777042e)) (q (w 0x2d944df803f080e 0x249c22384f30e62 0x7b4810865b0086 0xec4a081d9029a) (w 0x24f402189271232 0xf3447b8181128a 0x58c00c821d1a1a 0xd041648f188077))))) (q (q (q (q (w 0x2c449e851b1c86 0xcc810865b0012 0xfdc5fc40b1937e 0x12c31d86df0dae) (w 0xd7405880a51282 0x80469d826306aa 0x5342e88e8d073a 0xec270842f1442)) (q (w 0x87411189271a1a 0x101c3bb841110da 0x24f402184f313c6 0x23dc0c081ed128a) (w 0x661e6801902c6 0x25c084874f2149 0x1ddc10086410b2a 0x1fdc4d6403b8ff6))) (q (q (w 0x326402887f10fca 0x111c0f781f1032a 0x2422028c043124e 0x29941d840198032) (w 0x2960a68710812f 0x2c61d583230849 0x3db2084c09d095d 0xb6c7c041639aaa)) (q (w 0x30920c0cb331f6a 0x38520d8c961061a 0x1b220ecc68b20fe 0x7ce30381ef8f1a) (w 0x23aa100c2790435 0x44181421b805e 0xe847d688d5032a 0x7b4268853b14d6)))) (q (q (q (w 0x13cc4f184070eee 0x8fc819422386be 0x185c1e9822284f3 0x88e47b86fb1082) (w 0x954182830303ad 0x2740ca88eb0742 0x180c4f180810122 0xd7c27984d10a76)) (q (w 0x9e4452409d8c2e 0xc1412a839f076a 0x244475888f066e 0x134430189e30102) (w 0xf4c04e890109e6 0x332c7ba82528123 0xb341328d530be2 0x1d0c11d87490f12))) (q (q (w 0xea40ef80111262 0x6140ca8d5b0766 0x14ec23683a10092 0x13cc4f183d309a2) (w 0x24449188f106be 0x2104111861703da 0x65410083a08123 0x24204ec35f1cda)) (q (w 0x382c01740918df6 0x134429d8081030a 0x75e1e983bb0122 0x230c2f6812d1bc1) (w 0xd7c0c589910d1a 0x6140f688f7112e 0x134429d8081011e 0x23ac1e983bb0122)))))) (q (q (q (q (q (w 0x24642086fb03ae 0xa9c30a874f1b25 0x75e7fd8922825b 0xcdc19586a904a5) (w 0x80610b84310662 0x10a20b5c5f102d5 0x1b8433542238612 0x99606f88a48477)) (q (w 0xa7c3a6881b03d1 0x5941ef81951932 0x2a941af86eb1ba2 0x974078875b09e6) (w 0x9e60f883da83d3 0x23ac11181e90252 0x1e7c1d180f30402 0x13cc078846d13c6))) (q (q (w 0x249c0a6821703da 0x185c048835f0086 0x3e5c5b9409191ee 0x9744db81111da6) (w 0xbc439d8277061e 0x13cc4f181f10332 0x249c078875b0f3e 0x305a088c2a70086)) (q (w 0x24442041298d02 0x44608889408123 0x39ba0f4ce9108d9 0xa9c1af85e51a76) (w 0x3c43cf84f313c6 0x1772100c091127e 0x9fe2f88f871d0e 0xa2618a830f136d)))) (q (q (q (w 0x3e1412f83a11192 0x66404d827f118a 0x1f044dc8b11030a 0x24fc15381ed029a) (w 0x23ac1008d55124e 0x13cc4f184070eee 0x13dc57380f10f3e 0x3a441cf42978122)) (q (w 0x3e1412f83090593 0x26b461384a0859b 0x1fbc3ee87d7025a 0x43a38743059a) (w 0x20f404d809506ba 0x53408887350fea 0x278c3cf8297042e 0x13cc07887770ff6))) (q (q (w 0x170c6aa8927080e 0x64758201127e 0x1c14737809b0511 0x66462c8f8504be) (w 0x13cc4f182a712ea 0x1ddc15580f10f3e 0x80449f8091080e 0x24f2000c00111d6)) (q (w 0x3c44f1879f059a 0x10c493814d09e6 0x2444758001042e 0x32bc6564001927e) (w 0xbc00041118a06 0x1ca4294823a8003 0x806048893c825b 0x98c268801314e5))))) (q (q (q (q (w 0x4e27987310292 0xd7c686812d0289 0x2462096c18b030a 0x2240a2c0811c16) (w 0x3554493814d1372 0xacc2038777025a 0x8040ce81850002 0x12c16882ae8113)) (q (w 0x3c37587190286 0x249c0fe8d55025b 0x101c29d814d0eee 0x22400082e50cc2) (w 0x1ddc09681fc8113 0x180c73983a0825b 0x88e11186dc8403 0x8ee1ee82891341))) (q (q (w 0x382c100891b123e 0x134430180810136 0x278c0c28199077a 0x806078879f09e6) (w 0x8ea0b1c19d02c5 0x58c26883a10136 0x6644ba8c59156a 0x1e7c27989e3033a)) (q (w 0x88a0b1c09101e2 0x17bc44b808703ea 0x349c1d1893d1282 0x23ac69d835f02da) (w 0x21e04884f313c6 0x1bf43a48f0f1289 0x2541bf829f1dc6 0x21c0fe86eb0e32)))) (q (q (q (w 0x3cc693816d124e 0x278c203877706be 0x2244758d3b09e6 0x8040b140878122) (w 0x1ddc04382ab0122 0x2244758001080e 0x30c2768008810f 0x2260198e0b03ee)) (q (w 0x58e12f84b30e09 0x53410b8b971cd9 0x10c27989e3124e 0x111c1318a728403) (w 0x146021892700a2 0x61402880891231 0x7a2028c5c30cc2 0x1e401d8897066e))) (q (q (w 0x101c3f4814d088e 0xac0e3854a8077 0x377459289530a0a 0x20401d89190962) (w 0x25144af80510fea 0x249c0a682172142 0x1044423893d0b86 0xee02184f30e62)) (q (w 0x249c0a681f102c5 0x344c59240518086 0x26c04a8e9f0686 0xd7402887f50102) (w 0xec475816d1a76 0x13cc4f187310402 0x19840f6893d1282 0x249c0a680910002))))))))) (q (q (q (q (q (q (q (q (w 0x21a01dc0870086 0x95416440798402 0x22627989e3060a 0x152a0b1c2d50ad9) (w 0xcdc4af8897019e 0x85c04490a10612 0x2260408411108e 0xd0c14f8f5d136d)) (q (w 0xa241ae839f0b0e 0x5b469d809b012a 0x278c398808911d6 0xacc27980790fea) (w 0x198401d893d1282 0x249c0a680910002 0x18b2000c0870086 0x2a1201dc51b016e))) (q (q (w 0x39bc55a825f04fe 0x17941af8185033a 0x13cc4f182a703da 0x13dc57380f10f3e) (w 0x384c1d040798122 0x21e27989e309a2 0x23aa044c5530301 0x1e649f802f00f2)) (q (w 0x3b6c457813b010d 0x62c46181810672 0x1e41af80910aa6 0x4b419f40878002) (w 0x198417283390602 0x604043800100f2 0x244000855300f2 0x2b9c153827e80f3)))) (q (q (q (w 0x24fc01784f711d6 0x614159818b1186 0x204294854e810f 0xec70581f7112e) (w 0x379c49386011232 0x42846aa88af128a 0x24449e83391db6 0x51426840b7877a)) (q (w 0x21c05b88eb0c06 0x62c15988c3077a 0x21e03c8001030a 0x1e604380790595) (w 0x14a043c2171dad 0x3d74790824b02c6 0xe841cf834306aa 0x25449e825f0d8a))) (q (q (w 0x278c398879f0136 0x53427980f10fea 0xb32067c043124e 0x3c447589e30f3e) (w 0x85c49f802f09e6 0x24f40218927029a 0x2dc80b8370825b 0x4f402840b78122)) (q (w 0xacc46180b711d6 0x85c00081850316 0x1e4096893d0086 0xd7c06740518122) (w 0x14404388eb02da 0x249c0a6812d0cc2 0x404880790086 0x50c0e8844e8003))))) (q (q (q (q (w 0x2b7a028c14d0292 0xe8404d836106ae 0x1e627989e309a2 0xd5c243844d15bd) (w 0xdb4043c63f06c2 0x23e412f84770742 0x13cc39889e311f6 0xe843d3839e8123)) (q (w 0x2de024825f0136 0x13c167874d1f51 0x5240fa87050dba 0x447b404f8286) (w 0x7ec05b81fe8003 0x34ca05bc99b0f66 0x75c1e740cf8d76 0x247c48d892303be))) (q (q (w 0x28c3a18760825b 0x61461088da8147 0x446d413d8002 0x2d40058160828b) (w 0x58625881451112 0x23e412f8b97073d 0x3aac4758889026a 0x265c57e800882c7)) (q (w 0x3f440c5c1c910b6 0x23dc10c88411aaa 0x2224089813502c2 0x23aa0b0c1451842) (w 0xf8c60f419d9d56 0x13430a866d0c16 0x161c00880a304ae 0x3a4c16683090b02)))) (q (q (q (w 0xa9c41e835506ba 0x222409a88f70bca 0x1384000819d028a 0x3c43ad87b30f3e) (w 0x4f406584f715ce 0x83a026c161127e 0x2c92051c1b7091e 0x7e458c80c119b2)) (q (w 0x28e01980a30012 0x31432383950ec9 0x2ff42f2413d93ba 0x1e7c47b801b1f92) (w 0x23ac49f804d01e2 0xcc0a280a3027a 0x6c7e481c282c3 0x58442081c391ee))) (q (q (w 0x24fc02680f10f3e 0x514051813d11d6 0x3fd421641618066 0x71e2f28185041e) (w 0xad20e8c2d7162d 0x75e0628213026a 0x4d47e488ed0425 0x154c49e816d0302)) (q (w 0x77e47b835f11d6 0x25047e4850f0a69 0x19ec0c088190d02 0xb0c37186050c12) (w 0x1bb44a28f891a3e 0x185c38186fb124e 0x23dc499889703be 0x13cc5528411108e)))))) (q (q (q (q (q (w 0x349a0f4c66103ae 0x1340f441ed972e 0x23da0f4c161028a 0x23ac49f81f7838e) (w 0x7a407887b303ae 0x133403d41d7828a 0x2a3c2ed85c10716 0x28dc01480d90826)) (q (w 0x240e48d651526 0x7ac01682131366 0x21044ee80c50c8e 0xb4c02c407ba142) (w 0x3f244af8dbd1342 0x211c078879f1282 0x251449e88eb0822 0x72403580628393))) (q (q (w 0x251426588af199a 0x1ec475893d1a76 0x58402680f10f66 0x249c85088410cc2) (w 0x18e0eb81451aaa 0x1ee4ee80cd0279 0x210403d81c311d5 0x51402680f10f3e)) (q (w 0x136031893f03ae 0x277432c80610279 0xa9c839858680c3 0x191c016800880c7) (w 0x1a2c5e68ab880f7 0x280a066c98d08d6 0x11b409a820f1ac6 0x34ec475842d0746)))) (q (q (q (w 0xd7c07887b303da 0xb0a0b0c14511ee 0x2cb20e1cbbf04a2 0x2ad40f641d79642) (w 0x7a607887b311ea 0x3da0fdc1c31989 0x2afc662820f053a 0x7b469d88eb005a)) (q (w 0x3de07887b30aa6 0x2041fe84751379 0x5040a3821307f6 0x15442af8135029e) (w 0x14cc68f85bd088e 0x24f448c80f7124e 0x2a940a288f71266 0x13cc3f487fb1012))) (q (q (w 0x3de0b0804d080e 0x1d3439488191795 0x86438c8147054a 0x5861af84f3154a) (w 0xdc3408fa70cf9 0x320469180d90a6a 0x221c66583c30386 0x22bc6b38ccd04a6)) (q (w 0x1c0c376892709ae 0x25144a0800111b6 0x1914423835f0df6 0x3dc026803791ee) (w 0x94c6418dca8387 0x208a0ffc06b15ca 0x6ee00381bb096e 0x70e07b81ff0385))))) (q (q (q (q (w 0x181444381d703f5 0x2a946668f8904a6 0x251426b84f3115e 0x23dc1af88db1266) (w 0x1c0c37d86ed124e 0x70c07b804d0002 0x70e0e88dd681ef 0x23dc01781c711d5)) (q (w 0x407887b311b6 0x372a07bc0f7127e 0x359c00440318062 0x22bc6668a62838f) (w 0x111c7088d3303a3 0x246449e8d55124e 0x1cc44a0894512be 0x13420384f30ff6))) (q (q (w 0x3ebc818404d81ee 0x75e666824d05be 0x210407b90a10099 0xc40c0404d81ee) (w 0xc41d841fb8826 0x3dc0fd804c8403 0x866184811681ef 0x3f2444b80930589)) (q (w 0x3334129422391d6 0x400d88da8477 0x13607b804d0037 0xdc47d980c504f5) (w 0x38c43aa40f78aa6 0x29943578fb3018a 0x122a062c4b10dfa 0x93649d88ad076a)))) (q (q (q (w 0x251438184d7124d 0xd7c06280f704ff 0x8d4457823711ee 0x34ec5008f18818b) (w 0x349c4938703127a 0xd7c4a28b2309ae 0xa2607887b311ee 0x29944938b770cfd)) (q (w 0x202414e82890dfa 0x22bc47b84070e32 0x91449984e1046a 0x51447b8231018a) (w 0x1d5447540c5809a 0xa9c09085868513 0x230c01788eb1f92 0x51411b823111ee))) (q (q (w 0x31602680c5127e 0x1b940348f5101a9 0x394412d824102d2 0x1c0c49e895f0b26) (w 0x349c4938137027e 0x251459184d708da 0x101c4ce88f706be 0x104443680f10f66)) (q (w 0x12445d1853480d3 0x111c1d084e91ea2 0x1bf449386a10282 0x1a437d8553127a) (w 0x8dc44b8235115e 0xd7c02682311186 0x1ecc20387e911ee 0x2464208884701e2))))))) (q (q (q (q (q (q (w 0x51411b8d231282 0x2462034c0c5009a 0x8dc034802f0446 0xbe02680c5028a) (w 0x8d46aa8de70b25 0x446d8b23128a 0x42844208941127a 0x602017c02f009a)) (q (w 0x399c30a40698826 0x13cc55286cd0a52 0x3565038de6818b 0x6c03485530061) (w 0xd7c085827e8037 0x22bc00d88f71082 0x13401788db046a 0x16b406f40018002))) (q (q (w 0x1ec5c789dc8037 0xc610f8478805f 0x23c2026c35f03dd 0x23f447c89011f3a) (w 0x18040a7834280d3 0x240206fc8570f7e 0x48649388f304ca 0x1c740c984d71141)) (q (w 0x4841af824d0062 0x249c07884f70f66 0x4de15e88ea8243 0x23aa061c0c311d5) (w 0x2fc475413f84da 0x32617280c8817f 0x23aa0b4c2e512c5 0xb9416341938672)))) (q (q (q (w 0x88e172834a843f 0x23aa118c2bb11d5 0x2cc47542358662 0x90617c88ea8167) (w 0xd3a126c33311d5 0xb94585425b85ca 0x9b64ca88ea84cb 0x23aa13fcb7f11d5)) (q (w 0x25a447542978a4a 0xaae31588ea854b 0x23aa157c2e51851 0x340447542b5987e) (w 0xaf66b288ea8577 0x23aa161cdb111d5 0x37dc47542c79ae2 0xb2e52588ea8593))) (q (q (w 0x23aa166ca9311d5 0x38ac47542d39972 0xa3614688ea85af 0x23aa16dc74111d5) (w 0xb941a642f99d66 0xc0e73488ea8603 0x3e8a182cf5f11d5 0xb945c4432785ca)) (q (w 0xcc617286fe8657 0x602199c2e51f65 0x3ae4475418185ca 0xcde61888ea866b) (w 0x23aa19cc71311d5 0x3b04475433f994a 0xd0e6c288ea8683 0x23aa1a3c83911d5))))) (q (q (q (q (w 0x2774475434b903e 0xd3e1728e40869b 0x23aa012c02511d5 0x291c475435599a6) (w 0xdb652288ea86bb 0x23aa1bdcb3f11d5 0x2444475438b9b02 0xe766bb88ea872b)) (q (w 0x23aa072c0e511d5 0xb9435543b39c4e 0xede6d288ea876b 0x23aa1ddc75f11d5) (w 0xb9418943bd955e 0xf0617288788627 0x23aa1e1c65911d5 0x400c47543cf992a))) (q (q (w 0xf6e84688ea87b3 0x23aa1f1cf4d11d5 0xb9413743e5a11e 0xb7e17282de84df) (w 0x23aa1fdc82711d5 0x1b44754413a08e 0x9a613488ea80db 0x23aa011c02311d5)) (q (w 0x22c47544278bf2 0xb601688ea8117 0x23aa00ac01511d5 0x14b447544298ec6) (w 0x21604288ea885f 0x23aa022c04511d5 0x32cc47544339dae 0x10ee83e88ea886b)))) (q (q (q (w 0x23aa221c48d11d5 0x1dc47544398872 0x11166b188ea80ef 0x23aa0f5c1eb11d5) (w 0xb940ef407180e2 0xe4e172839283bf 0x722044c2e50111 0xec47541c985ca)) (q (w 0xb961ba88ea8077 0x23aa09ec13d11d5 0x444475407b80f6 0xcb619688ea8223) (w 0x23aa030c06111d5 0x1d447540dd81ba 0xbe01788ea80eb 0x249a1bad01f11d5))) (q (q (w 0x10c1b8444f8086 0x3d400f8d4a88b3 0x3641b883d0803f 0x19dc02182171366) (w 0x29fc5928503005e 0x84c0fc80270052 0x27fc037807100f6 0x9e0a28001042e)) (q (w 0x22247e881130315 0x10c0e480a31842 0x23dc12f81ed0cc2 0x113c01380f10f66) (w 0x9e0008217028a 0x24f2037c0bb1c69 0x5546f24027804e 0x4d408980090c02)))))) (q (q (q (q (q (w 0x26f404082110426 0x24f4038c44f042e 0x101c3f4819d1a46 0x24640a28001042e) (w 0x3d60138145005a 0x44e7d78ccd2061 0x44c6f380df0259 0x1cc403481ed0d8a)) (q (w 0x3c4279886d0f66 0x113c02182170822 0xb7c12f81450002 0x9c3308001089e) (w 0x7ea013c93d01ea 0x9c000804306e2 0x61401881e8804f 0x13dc610819d02c6))) (q (q (w 0x28c85080f10f66 0x113c0138217028a 0x405412940698002 0x28c0f58375005e) (w 0x85c850806903be 0xbe01381450002 0x75c45783a30929 0x42842278217085a)) (q (w 0x3c43d981450216 0x9e0138001005e 0x85c5bc823b15ed 0xcc09e402f8086) (w 0x9c10d406180c2 0x24fc69d806280d3 0x4013821700d2 0x135c0e8402791ee)))) (q (q (q (w 0x23dc1af844f128a 0x9c4208001042e 0xda031c0270df6 0x210410b80a303fe) (w 0xde0008145004e 0x84c10780ad1ded 0xa3c09a802f04b6 0x3641d18c551cda)) (q (w 0x9140b0402f842e 0x33341298ccb0072 0x7b412e802f0242 0x185c37681ff11ee) (w 0x1ecc330821700c6 0x9c420804301e2 0x42278037028a 0x7da017c0270df6))) (q (q (w 0x51410b80f10f66 0x4031802f127e 0xfa2000c0271082 0x101a013c6051f12) (w 0x6446d402f9012 0x448440378002 0x97c4ff8f4e8073 0x1ecc18489c304aa)) (q (w 0xd7c0788b8b02be 0x3762031c03711ee 0x19fc3408491210e 0x2c7c14e841b0cf6) (w 0x4d45a681850e32 0x11b442388090eb6 0x154c322840701e2 0x1a61af844f075e))))) (q (q (q (q (w 0x3dc01c806311ee 0xc247a74063806e 0x1ecc69385d704aa 0x18c4a240a381e2) (w 0x2504192889680c7 0x27c5c580a30166 0x11140e340ad875e 0x6ec69d80d9842e)) (q (w 0x2b4021844f0af6 0x270c1d7846d026a 0x37e1af80f10f66 0x23dc06f80690159) (w 0x251403180370072 0x3e04120821480c7 0x1a655f8719030a 0xa74016800111de))) (q (q (w 0x154c19883711666 0xdc402184d8815b 0x1a401b8063015a 0x2ccc016829d06e2) (w 0xdc2a980630662 0xa7c18782ee80c7 0x18ec07880590f3e 0xfd4130405984be)) (q (w 0x1acc4368323063e 0x257c1d784111716 0x23dc031894100d3 0x164c4a040ad8072) (w 0x1ec15e8de7127a 0xdc05682170086 0x2eda06fc039075e 0x11a41c880b5045e)))) (q (q (q (w 0xebc0008a190626 0x3d606f8039006e 0x16649e80591281 0x198406f80f5089e) (w 0x37e4a288f700c6 0x249c4578de7019d 0x101c3f48070819f 0x83c1bd81a280e3)) (q (w 0x3d615e800902a2 0x24644af8447019e 0xe41d7893d1282 0x2b410b8043089e) (w 0xdc01680df0002 0x27c01c40ad928a 0x23da067c0ad01be 0x1984067844f00b2))) (q (q (w 0x1664a280ad00c6 0x2b602c832f0071 0x242403d81f90455 0x54a03ac21700ea) (w 0x4d42bd850501b2 0x13cc30080710e62 0x54c15e81c6819f 0x33c39885051bca)) (q (w 0x111c10b84f300e2 0x2b403a893d1232 0x249c016868b0002 0x18c01b80591aaa) (w 0x1efc48c4071928a 0x145c8284075927a 0x1cc4310863913a6 0x1d12067c94b09e6)))))))) (q (q (q (q (q (q (w 0x248c27987310f7e 0x2b44a58e89019e 0x1c40c0860500c6 0xa8c28040ad80b2) (w 0xe7a067c51b016a 0x364414782911bf2 0x101407886390f66 0x8ac12f820b04a6)) (q (w 0x18c01b80cf127a 0x1c40c0860500d6 0x2b40218c33042e 0x1d2031c03900b2) (w 0xebc03184f30e62 0x16403881810c0a 0x251401c80ad089e 0x18e362806680b3))) (q (q (w 0x6141ee869b0419 0xe7c09a814f00a6 0x3c43d9825f1386 0x14e1d7841f0622) (w 0x24033ca310451 0x1c610b82bd079e 0xaf421c81510011 0x61417f854480eb)) (q (w 0x2b600087c11372 0x6140408e0b0565 0x236c49387c11372 0x164078899b0dfa) (w 0x37e37e805881b3 0x249c46d800102cd 0x428406c866101be 0x5ec15940d980b2)))) (q (q (q (w 0x113c000814d00be 0x73447b803911b6 0x406c893d2042 0x229206cc0592142) (w 0xe7c09a814106f6 0xc947a7888f04aa 0x3c43d985d70612 0x1d6116807481bf)) (q (w 0x424a829b115e 0x1d484840f7805a 0xeb414c88af0ade 0x1d6c01c88f701ee) (w 0x104407887c30f66 0x249c850802d0cc2 0x3de02c80d90dfa 0x39b207ac21701e9))) (q (q (w 0x22bc2bd88f70d2e 0x407887b301ea 0x1bf449390a1005a 0x36607b805901b2) (w 0x2b600080ad11a5 0x1c9412f809b0ad9 0x234447c88f51372 0x3d6078899b0f3e)) (q (w 0xe84362814f0ad9 0x44e1eb80f784be 0xc64455884b01ea 0x97c07887b30f3e) (w 0x3d404188e081eb 0x97c28f83ab074a 0xabc24880ad127a 0x1bf419989271f6e))))) (q (q (q (q (w 0x1ecc4cd8a652142 0x20e02c80d901e2 0x53c498885f0dd1 0x6842e485610702) (w 0x347c1cd83a10d8a 0xd7c12f80310a66 0x4477890b120e 0x202407887b309ee)) (q (w 0xc62798aa5080e 0x1b744d0804b0249 0x3dc78d40ad91f2 0xdfc056835f07ee) (w 0xc6445580b10e1a 0x1ecc3cf84110f86 0x2b62798aa501e2 0xabc24880311282))) (q (q (w 0xccc37e892700de 0x16438386610aa6 0x16406c80832142 0x1bf4056892680df) (w 0x2b601c87070107 0x1b1407ac14f1261 0x1b5442b86fd124e 0x247c3978d270742)) (q (w 0x2b44a488fd209a 0x3c43d9879f0072 0x364330806f2142 0x4046b0406f80b2) (w 0x12c00782d10562 0x2684693839b073e 0x3c6a056c25f0dba 0xfdc69383f504ae)))) (q (q (q (w 0x77405688f906be 0x49c00440f78632 0xf422b82e10306 0x1bc4205843d0602) (w 0x152428286390e42 0x19ec340869310fe 0x1b744d08081053a 0x2cf46048319042e)) (q (w 0xf7c14f8f1a807b 0xf447c835f0203 0x10641d583a5115e 0x407b83a3075a) (w 0x104442387c30cc2 0x3c43ad87b30f3e 0x124401884f3154a 0x113c0218fb7055e))) (q (q (w 0x3642a9833300de 0x42844a080590e0e 0x2b40ee403180b2 0x3d43a440ad8632) (w 0xd7c362829f0742 0x2b41d583a511ee 0x97c36e89a10096 0x402025c3190cc2)) (q (w 0x3dc20c83ab074a 0x198402588f906be 0x12e22780590e0e 0x413448f80631a4d) (w 0x1f0c01c804b11fa 0x1d6c3d9879f0822 0x3642798aa501e2 0xc6018806f089e)))))) (q (q (q (q (w 0x4282025d0a100b1 0x223a018c0590062 0x175c06f83250166 0xe84007893080b3) (w 0x1d2412f86dd0d8a 0x5941ef829f1e36 0x3dc20c83ab074a 0x18e1af844f0632)) (q (w 0x78a037c1351699 0xeac08940df89c2 0x15bc2eb89a106fe 0x3d607887b30f3e) (w 0x37fa01dc05b0075 0x8cc1e740f7806a 0x36404480308203 0x97c1d040318096))) (q (q (w 0x1b603680748097 0x250444b83250bad 0x1c0c01840759442 0x403a89088113) (w 0x236c0d4844300eb 0x366000803100ba 0x364089c0010d31 0x2c2408a865481b3)) (q (w 0x28c10982530746 0x2cc11786e10a7a 0xd7c03a82fd04d2 0x242406c893311b6) (w 0x402e88f7124e 0x1d604481130062 0xfdc1fa82770679 0x1ecc35985d71a4e)))) (q (q (q (w 0x236a044c35f01e2 0x28e000803100ba 0x9fc1bd81a30011 0x95409a806f057a) (w 0x135c4e1846d115e 0x1ecc2278217075e 0x24244a2835f01e2 0x1d4051800111ee)) (q (w 0x17dc1248e9880eb 0x3663a6878b0f26 0x24cc1ca80271761 0x17c45e185f510f6) (w 0x1c0c6e187c3124e 0x51c06c40278246 0xfe41338165029e 0x249c4618a0512fa))) (w 0x198409187030f86 0x9c1d7835f0c2e 0x28c47b80750062 0x13c9450072))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581242),(5,14161666199),(6,14362878139),(9,4464621029222600925191),(10,118210050646062),(12,136352328269855),(13,66528171712537),(14,10551749296938616569873),(15,4726370954754116574936580775616654),(17,1085493966584258606),(18,72846304045474638944608302),(19,9150643508734668947488),(22,1058472366940708910),(23,347),(24,15772467386),(25,14698537099),(27,16644522142),(28,1523776),(29,132505043869742),(30,18481638949937600047720786209570411416521460939786894591778849),(31,105563720712225),(32,8539191583507310222807736428888104),(33,1761313),(34,106115422740526),(37,1396172512689512470),(38,1666452816124461115),(39,32040334510301476288684055),(40,2878016373706604077066),(41,3245579238090566483229600565911599),(42,118208171581585),(43,60150000983179944355979436267078639656),(44,3772921885367067880129571682893856),(45,132503030603822),(46,9150643533478849101855),(47,4243043903366783778838),(48,70730646882077101299851310),(49,2268332881595202464728532426437509550483444934869984337953),(51,58034343015762250700029985),(52,614087777184801995849512476704),(53,1974445),(54,87421711753262),(55,87421509443607),(56,72844864897662174896701473),(57,1080969475833340048),(58,9150666053675605975086),(59,579412158527696618525533921302),(60,2332742037794814150759872098197526),(61,71032878336966464875053102),(62,132505983500321),(63,136905372663886),(65,41376886783564313060338505746305376288),(66,716158662482157614),(67,19109944616644284822007526763008483366),(68,34760380742478040651907104),(69,842257801707143214),(70,9150666050924544974895),(72,4746653355891856026301910760153110),(75,1121528814138769614),(76,1751943688910684175),(78,51509917566327511384418250594120187910),(79,74962256289203557771894816),(81,136355213951134),(82,8043744249685446680607),(84,409845160357314579),(85,11142189240628413808657),(86,53175408126124311449108911535027585071),(87,79724190687278),(88,1441214007527940128),(89,87420906364974),(91,1072090532207288848797346816022),(92,11438098323966465032223),(94,517972787999858726),(95,87420772081710),(97,113809051148334),(98,66194370739048437453832234),(99,826971452515142071626267508750),(100,7600707155339020124207),(102,132506923524303),(103,74962293205222906997760145),(104,32342123337935603393560593),(105,1116998270368210976),(106,136349643227225),(107,7895918115859817259038),(109,1288166384773357594),(110,986376289995808814),(111,1121528814138835151),(114,6899793932026177134622),(115,113809185431598),(116,8539508527291192037313336746631190),(118,517972787932028935),(119,60150000983179944356001954265081249824),(120,432),(121,11437499287489785151519),(122,31133049881311941304377376),(123,616555801459361739932842467463),(125,1085496717980836020),(126,136355281010803),(128,1085454931639541806),(132,1288072926284996615),(133,16712081601),(135,8117409653533988569203),(136,8486434630091343511598),(137,136351925370912),(139,8486430094597690875946),(141,102815948431406),(143,2914878324013321682975),(145,11807001703885046292512),(148,14027391085),(151,113812742193227),(152,102815948292142),(153,47830903545870),(155,129205167022126),(156,13355924648407215857675),(159,127004801294382),(165,36574249258400280969076767),(172,1058448728111824942),(175,594280736556240409003439906848),(178,1414163272303001611),(180,6309498121124226056239),(181,995415924776263713),(182,126447193022486),(183,1396182410777116697),(184,8892389109848771608690),(185,74962256118040382444666910),(186,14362828864),(190,86446866914381591642112031),(191,15503728827),(192,1085496717980680239),(200,10551947481160811274251),(201,132504104607790),(207,12765664863547799822362),(210,5903674260600002846854),(214,72846304045477387790688403),(216,5050916747929516691423016178425917),(225,60154828196664102148691861537265369126),(226,96720965417101575888158752),(229,129205166882862),(231,8855473062463005909031),(233,86871619403802),(234,1917101),(236,9187564045424867541137),(237,355810211233259546),(238,11806425149670160793647),(240,96722736381093845670412320),(243,108203325485551235583762470),(247,1666452816124461106),(249,13651581469692189794354),(254,1288047087694594062),(256,1085496717443973234),(257,1058470170803527726),(258,579421832738861276574572347418),(259,508942495779119121),(260,716157013214765191),(268,8486430112746075185194),(269,15705055278),(271,1053936882281431087),(272,75264524574545525981036622),(273,7084346956007787855919),(274,126447058804778),(275,105563586494497),(276,105563586428961),(280,102815813951534),(282,106114751733806),(286,968361341395017863),(288,97318255845422),(289,31905204278200664382885210173144694918),(293,222104838832168),(294,97318121644078),(300,7933054828629254611086),(306,313095504809186271120345104322707059695663),(310,932356186828955694),(311,72846414577305448212226095),(312,16711688379),(316,747734222024050808454564274203),(317,1058466323385409678),(322,1058448728581586990),(323,8043618148895813165107),(324,936862535503831086),(326,128104447197230),(329,69823362131476081516896302),(330,864777997994369054),(331,93469830922286),(333,11806781000567618994208),(338,1058459725644046382),(341,8892380109248801128494),(342,17531121683048928624328710),(346,70730204160225929273098286),(347,35364179619045444489150503),(349,102814673100846),(350,720663361822449710),(351,1116976274834063392),(353,71032730812578761746235438),(354,1053944570607689742),(355,87420973473838),(356,842257802848157742),(357,932332544376094766),(358,96767157788718),(361,936862535235395630),(363,936862532081082414),(365,8633913992795328143406),(367,8855473096554242039855),(369,716156463190515850),(370,614091104866986619638005358607),(375,1360113478899417126),(376,1360113478899417102),(377,1360113478899384334),(378,1360112928808026126),(379,517973337956999210),(380,1058466321505951790),(381,120958292738163),(383,1058466322848104463),(385,8080516174183534911534),(386,842268247806033966),(387,75263602079690012673384598),(390,16711901397),(393,8855085709464812511264),(397,30830486416546749686562822),(403,1080963428250681391),(404,33852284366665173325643792),(405,1053936882281472047),(406,1058472367880282158),(410,1058470171943985198),(411,72845861012834956428271662),(412,842265499630714926),(413,418880949934686236),(415,1040428280677720110),(416,720663361889640494),(417,129207784284206),(419,62870636594534725597585454),(421,1085496715766095918),(422,932333094467485742),(423,1053945129088679983),(426,932341891030196270),(428,747788327911460495553596801038),(429,282276625491981290011659337759),(430,1085496716370075694),(433,20106885910748460349601687962411827226),(434,74962256117989256026513440),(436,102816485367922),(437,132504104452129),(438,1040445324785672238),(439,72846304045471340477096134),(440,136354878636147),(441,98968060182643),(453,716157013416009774),(454,122414291183444772564230166),(456,8855473044871289626646),(457,614091105937190549478806806575),(460,846785747436581178989496287283),(461,170428060811302),(462,932341891231440942),(463,170428060712982),(464,170427658059798),(467,12953542770),(472,1085496717980942542),(473,932338592495321134),(474,8855085709465080946720),(475,792726452881645614),(476,1020135437826175645975857856537),(477,71031734548761351438811182),(478,8892371099300633321518),(479,16710361111),(480,614091105937086966686504869935),(481,70730646931628242744107054),(482,927847636915314703),(483,517967839459205205),(484,12618554848794045735000),(485,7464223873909382567510261274902572),(486,1117019714067316767),(489,15502401559),(492,1035941726299185198),(493,720663362090917934),(495,1414163272303001642),(496,8892393622248183521425),(497,932341891030114350),(498,1058448726903808046),(505,11807033205447300710432),(509,842259450974584878),(510,31608697295079588116064290290408068527680766754822),(513,2250764014361208225820),(514,57181517660198),(515,428),(516,130868618266211813188427790),(518,103371201069098900751310918),(519,7504788693721333267596206997389361),(520,413),(521,842267148361449518),(527,35738154893360),(528,1441218405574606880),(529,435611613816572210490380969300062520852486),(530,1441187618644951072),(531,71032915140374922225860654),(532,8523238029752802369582),(535,102815008645166),(537,132504104468526),(538,8633913992795328397358),(541,8671005645371652227118),(544,225331384385924658206408327174),(549,842271545871089778),(551,704545),(552,12027736552154121953286),(553,1892438),(554,15705333875),(556,136354877825057),(557,8560329705973458714759),(558,40047293748989299493529522600487837832),(561,134705409581170),(562,4243043903367387815958),(563,113813010128911),(566,3758506006),(569,8855491060922825105507),(571,886435798775119739300476305455),(574,132506923442376),(576,1396179108953767955),(579,34760565381062160053256230),(580,792727003308638254),(590,463918595677175822),(595,132506923425997),(596,136351522381933),(598,11585037196439035723821),(602,1053962173397303322),(604,995415378242396298),(607,104580717454789895864901658),(613,11437526317885521518617),(614,113813212414094),(616,17594266599438),(617,963886882650996851),(622,1080969473349263407),(626,130307833077937),(629,132504574402717),(630,120410684416114),(631,27506272499040244306853919),(633,420),(634,119860794843279),(635,416),(638,14161436786),(645,9150287688078612226075),(648,1288108114348081183),(659,424),(664,481935743771099215),(669,17594266632214),(672,1657386792527921232),(676,1657386792527921200),(680,4243215057748501389391),(681,15436898419),(683,517972787932479526),(689,63779392733266),(690,747805852612901954708832616486),(692,24181431311148993462222862),(694,6125438744705404038538038238920710),(695,35738154827808),(696,134156526633132),(698,517972787932512298),(704,11142315338119512449038),(706,1085481323139809415),(707,26391433527334),(709,120906233092572646318964786),(711,1540279456911474710),(712,136352327991353),(713,544997684231733304),(714,1540278906820018198),(715,1117005970171084857),(716,886435798775146760898240577583),(718,14698586266),(719,11807033183448947097632),(731,70730204160229230425260170),(734,103367400792108542871592982),(739,2039910),(740,1558296054712647754),(741,1558296054712647706),(743,1558295504352788506),(747,35737886392352),(751,34458555115943455212486688),(754,517972784979501082),(755,8154433776309922652310),(767,4243233078744013463599),(768,463919145969901590),(769,355810211233259542),(778,58830449360938),(781,486447589735653418),(788,986399381619105906),(791,70730204160208885702017159),(792,1080947480969535511),(793,3948067152569081397327),(801,1612355193965133865),(804,111234457600773039487164461),(806,2039894),(808,14698586226),(809,8782565635006665274859170459541533),(814,2398292923257224110102),(818,1117025214175510701),(821,63779392602162),(836,481935193277063238),(838,136350046289970),(839,1085496717980688557),(849,842274845479813235),(850,47830903545882),(851,292766414593589277),(857,35738154893344),(859,9150666053125447975027),(866,1396163717200396307),(867,9187564032779678744752),(871,32989308665882),(872,96723216208178766948991008),(873,481918149437308975),(874,117276946628805965713367078),(876,292759816450072593),(878,56628070440974),(883,102816418185331),(885,63225945612314),(887,132504104575091),(891,986405978688954483),(892,292764765259038737),(898,56628003291150),(900,1657439569421631536),(902,508942495779250208),(906,515045622238861879591110434838),(908,63225878364186),(911,47834259308566),(913,72542633564303475236790304),(914,409868250168680467),(920,3449191),(921,517963990832963606),(923,579422134970316159343226077299),(924,9150512881256066441231),(925,11142315338119445266446),(926,11806425149670160719904),(927,102816753729651),(930,933974),(932,213308745809960),(933,34456636623030742931537938),(934,222652312666118),(935,224851335921670),(939,8633913987295756763182),(941,3547451),(947,130868618315751959851843598),(951,3383583),(954,134702188085363),(955,3514655),(958,827014676889565655717609332750),(959,220455571390504),(967,164380478373928),(971,11806208973589243494429),(975,3547439),(982,7018293144695921463842028973703194),(985,3547447),(988,136895305277523),(990,61484056204830836598152633371479973932),(992,1288077324331507738),(994,1053963273715146890),(995,3547457),(996,3187043),(1004,3318087),(1012,3514703),(1014,995414828620832910),(1018,17044175241230),(1019,3449175),(1020,7505070978810781986962331767668786),(1021,3514711),(1026,579425459774628592790428836040),(1027,12416622685),(1028,3514715),(1034,7505070978810781986970028349177906),(1035,986405980031524979),(1038,120410886070429),(1040,8338874180054748971122),(1041,8080637785666051260531),(1045,136903896170696),(1050,127006478893120),(1054,481917599077490714),(1056,1892466),(1060,8633913987296629211182),(1061,11142342363015744405542),(1066,8634112159971199967296),(1069,14295474290),(1072,102816485163122),(1082,14161502355),(1086,15975173127648921772049),(1087,13577312604387119996975),(1107,117658348617751),(1109,508942496047685664),(1120,8634062628074900676755),(1168,128658296430691),(1172,8053899350),(1176,213856219643910),(1196,113813011112078),(1197,11142342353119804121105),(1199,136354877808745),(1200,8486340029205837258813),(1202,12550594707),(1207,119311441690777),(1216,3481959),(1220,1121528814138654798),(1221,128656887840945),(1229,3547423),(1232,1360143715536330794),(1233,11806425149669892284448),(1242,27918860446),(1244,1288077324331507726),(1247,105563720646689),(1249,1396182409300820006),(1258,7490080713748104462364),(1259,132506923581642),(1265,3449143),(1267,3481963),(1272,106115288629401),(1273,120410416455834),(1274,3481903),(1275,72543482209186732198461582),(1276,14765433011),(1279,113810124955694),(1282,3383607),(1291,963857192078991494),(1292,544997681681260576),(1293,1035921382918176814),(1296,16644571193),(1298,932347937941610635),(1311,102815008776326),(1320,3416411),(1330,2040035),(1335,921139219294373828201833463858),(1337,13208413754460270542886),(1339,8633787858466026315806),(1342,119857236664347),(1343,93469629595694),(1352,1035911480333361176),(1355,1040445877024571527),(1358,114363102224523),(1361,136905305702581),(1362,3449203),(1365,8634062630277010899082),(1370,1035947767102824487),(1373,968387732895285383),(1377,113808983597127),(1378,102816753819802),(1379,968380033428299918),(1382,8486488679886492393677),(1390,1918659564040838266886),(1391,32340684347767820887670790),(1393,3416435),(1395,3416427),(1396,129754922918058),(1397,10551947485560669732895),(1402,1117021363334103097),(1403,117657945956491),(1405,7895922620561037049995),(1406,114363102060679),(1412,136349642924089),(1415,132505379938511),(1419,1612345298024710191),(1423,1414193508939948058),(1424,129207784136843),(1429,8892393606303452627088),(1431,16174678125),(1432,7969808679346279465096),(1433,132506923581610),(1434,87421711769734),(1436,102815948423283),(1438,129207784562893),(1440,986376289995956366),(1443,3209985697894533160986),(1446,87421510402081),(1450,114363102478471),(1453,136355616497779),(1457,1053962723153895571),(1465,1396163716999168031),(1470,11806425149669288181785),(1472,102816283877533),(1473,896304297448423559),(1474,26297235985448724523532298),(1477,66524815949856),(1481,936862535235395729),(1484,121510599188622),(1498,968361891486376071),(1500,1121526064285843656),(1505,14832697501),(1507,4132561606655254822952),(1510,132506990485703),(1515,130305953980587),(1516,1085496717980950733),(1517,120410080764061),(1518,198465338834984),(1521,120409074057373),(1536,12618090908207934595091),(1542,16711909557),(1545,87971601760283),(1547,15839404232),(1553,16175030477),(1559,569517707961641409315949715604),(1562,1117022464725639347),(1569,106115221397649),(1570,1116998273186873401),(1571,106113610752145),(1576,132506923434153),(1589,129205166882955),(1590,1085487371528036553),(1596,1085495068377948360),(1603,842260551828660366),(1607,13873068568094002643060),(1613,1747432393037717551),(1614,1824007878944710662),(1615,1819489987075645487),(1616,986403780672577695),(1617,120409073991837),(1627,120411087610010),(1630,8634058125027579117706),(1634,8670987648019868237962),(1637,106114214731921),(1645,128108541042822),(1647,12550750355),(1648,1121525515402256537),(1650,968388282986668167),(1651,120410617741466),(1655,132505983983792),(1657,102815075917978),(1658,7084261355171288047646),(1661,98416425255046),(1663,69520835551177540049952810),(1666,98967926169768),(1668,941366125936386095),(1670,14832853020),(1671,28724166703),(1672,968376734960574611),(1678,66498004470788910746787873),(1681,131955220938833),(1683,1396179110363332646),(1684,132504104665261),(1689,1540297598853234713),(1691,120410080534685),(1693,15435423783),(1702,1035947225669755014),(1703,747778050492341194612722188326),(1705,927828394320977935),(1706,1761394),(1708,1540279456911474719),(1711,7600923336362504347663),(1719,842260551761551502),(1722,120410080764051),(1725,87421443252359),(1729,129207784399021),(1733,102816753819818),(1741,1053944578930204827),(1747,225331384349031170608812253199),(1761,16175161564),(1762,16712040629),(1765,16376537323),(1771,13355929156955920621615),(1775,128657693171867),(1779,136353804386393),(1783,132504104632497),(1784,8634058125027780444298),(1785,7637861857213501554830),(1786,102816485187731),(1797,1058466322848104590),(1802,132506923434160),(1803,4746653365566915461945481910894726),(1809,1085481323139948679),(1831,8043694749677467713692),(1833,1116998271307816990),(1841,1117024661869035577),(1842,8855148803289835233310),(1846,1396179110363332630),(1847,767614100101202774585883484187),(1849,1035941169227751463),(1851,119860592730187),(1860,1117019159478525991),(1861,1085495067438088337),(1862,1396163716999069727),(1871,113260301246479),(1872,8855364983772758269967),(1880,70730204196259672953536647),(1882,102815075917981),(1886,986393881175244833),(1896,66196437121191554804023440),(1897,1751932692720738310),(1898,129206509478058),(1904,1396207701826478130),(1905,213857092165642),(1909,542281213524130139694121042072),(1923,16175169712),(1924,891425031574052344718489354278),(1927,1396182408294162473),(1928,130304208887976),(1929,1035914782559625239),(1936,1823983689688825871),(1939,1918659564041710788618),(1941,981890282084319289),(1942,129206173704365),(1945,111829881547431942942285874),(1953,1010267275345448851108805279782),(1960,3288653839),(1965,1121528812259319953),(1966,1612345298024603689),(1970,132505849626805),(1971,1116971876787626000),(1973,8634112156672665083962),(1975,102814874558598),(1980,131957100216437),(1984,16175161520),(1985,1116978473857392668),(1986,11142315362309506465839),(1987,15839486109),(1988,13651108582384393183291),(1990,1824007880823758854),(1996,13208386729564038815791),(1999,134156526633141),(2000,8855491099955487432747),(2011,8671005666816961405067),(2014,14905478146905801613352),(2016,932332544376094859),(2023,842260551761551505),(2025,108203325485551235583762479),(2029,120410617389210),(2032,1085496717980688523),(2037,109412029908202684592807978),(2041,7505070978810781734718419558088734),(2044,11437526324481114939430),(2053,932332544376094855),(2054,968387730009702535),(2064,105563720744993),(2067,132506923376816),(2069,105563317993505),(2077,1035907082286850064),(2086,1080990361922691111),(2089,1121528814205796521),(2090,968380033428308121),(2093,716158662482206859),(2111,9187564045974623625361),(2114,120960105144491),(2115,12765664862997775466522),(2116,9150638968851158327395),(2117,132503030800430),(2126,8634058125027579355278),(2127,4746653365566915461945483857084550),(2128,2039922)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568399 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16c1a0833f1669 0x85c1ed80712056 0x8a4080822680e3 0xc4000802700e2) (w 0x1c62013c0a300ea 0x92c176874d0092 0xfd46938f0f0ece 0x1ecc0a7814707ee)) (q (w 0x3c4236844f083e 0x234c386831906be 0x239414a88e111a2 0x286447e40718002) (w 0x4013890111de 0x28e50c894080eb 0x10206cc0270072 0x13cc1d583a507ee))) (q (q (w 0x3644a8870d1156 0xc430b86610072 0x10603a835f004e 0x1c6420d82ed0ecd) (w 0x349c5a681850d9e 0x11b43d98135028e 0x1d61af844f01e2 0x9c03880d991ee)) (q (w 0x104000803100ba 0x1b3208ac039075e 0x974304874d0a6e 0x92c3a483a10f92) (w 0x5940c2829f00de 0x1d6c55286cf07be 0x10641d583a50f66 0xd7c03a80f109e6)))) (q (q (q (w 0x113c01c81151202 0x185c33080710082 0x9c000803100ba 0x53c12e83a08083) (w 0x1b243708dca80bb 0x18141af84f3154a 0x10447b80270302 0x1061198af6804f)) (q (w 0x9e01388410061 0x158a038c3190a91 0x13cc55286c9050e 0xc437d8026822b) (w 0xc60db82ca804f 0x1de013814d00ed 0x1c411806514fd 0x1dc040818504aa))) (q (q (w 0x53426887c101e6 0x249c47b835f11b6 0x3c43d9899b0dfa 0x217c5374077806e) (w 0x3b4c0cc809d074a 0x266c0a687c116e6 0x2a941af80f10f66 0x219c374409d89e6)) (q (w 0x35642af80ed193a 0x4544dc87c106ae 0x1bf44938f330a66 0x101c3fd80f11336) (w 0x23e438384f3154a 0x23d401388fb1ed6 0x45603b803711a2 0x2bac008809d126d))))) (q (q (q (q (w 0x1bf449389b901e6 0x3c43d9899b0072 0x193204ec707004e 0x1dc01b809d1fe6) (w 0x13cc552811506be 0x5ac0f74077804e 0x181c1af8f891266 0x113c49f893d11ee)) (q (w 0x9c2798aa500ee 0x17540f989d4813b 0x1bac136896107f2 0x240c281a90056) (w 0xe8409a80310596 0x2424019875704aa 0x3c43d980010b86 0xd7c01384f3154a))) (q (q (w 0x427a015c9ff09c2 0x61416580290b46 0xf0c14e909d0e32 0xae01389ff0056) (w 0xc62798aa50099 0xfca026c15f1295 0x13430380310be2 0x242420887c3127e)) (q (w 0x456000802711ee 0xa6c35383a5081d 0x248401885f11a1a 0x242408a87071282) (w 0xd7c20887c30002 0x23dc01384f3154a 0xc7c1fa8adc8063 0x175c35982630206)))) (q (q (q (w 0x3c43d98d271cda 0x4e420887c30162 0x1b3451089411232 0x2a9449f804d0c0e) (w 0xd7c27b8ae709e6 0x24cc799864c809b 0x2424026893f127a 0x2a94000802b0062)) (q (w 0xd7c04e802709e6 0xb8c113402b91ee 0x23041638ebd1682 0x17a018c21701ba) (w 0x84c1088135030a 0x348c3be404d842e 0x205402680810166 0x2a9420387e90ff2))) (q (q (w 0xc41af804309e6 0xac10b88f700c2 0xae0138001013a 0x2512018c4731291) (w 0x17e20887c30842 0x2b7c3bf83610b15 0x212c16880ed00c3 0x18fc39e83a506b2)) (q (w 0x23f4391825f0c76 0x3dac23b88fb11de 0x10443e1800111f2 0x2a9439880f10f3e) (w 0x276015802709e6 0x16647c2869f1bad 0x242c487890d10aa 0x374041894c81bb)))))) (q (q (q (q (q (w 0x13dc573802b013a 0x3c43cf84f30e62 0x253c3838001004e 0x27406e894d1432) (w 0x1cc427b8ae70056 0x9c078879f09e6 0x105c69340838002 0xd7c369825f1f0a)) (q (w 0x3e347c38ab48207 0xf2c125825d0d02 0xc6438680b11096 0x40c4a4815f12c2) (w 0x179436983f507ee 0xd7c06e8083054e 0x211c3e18001013a 0x3c43d9879f0822))) (q (q (w 0x13dc57384f30e62 0x23ba041c02b004e 0x3c43cf800101ba 0x13dc57384f30e62) (w 0x158a04ec02b004e 0x162456f86cd06fa 0x18fc0a781471096 0x23f4048825f162e)) (q (w 0x23e47b5847711f6 0x2a9439880f10f3e 0x274015802709e6 0x18c1d780ac8123) (w 0x10443e1894d128e 0x3c43ad87b30f3e 0xac01384f3154a 0x20c2278091013a)))) (q (q (q (w 0x6140378f1280c7 0xa9c2f2810308ca 0x20c227809100c6 0xac07887b30f3e) (w 0x164229402b813a 0x41e68c4511a2 0x16647e80390056 0x20aa031c6fb0055)) (q (w 0x18c02c4083902e 0xfe403688cc80b3 0xf3402f8b091ca6 0x185c04483af0002) (w 0xe402c86fb00c7 0xf3446d40598056 0xac37d802b0002 0xb1c033902a8113))) (q (q (w 0x134033c0b3042e 0x447b8089009b 0x5ca02cc0590072 0xac37d8001079a) (w 0x1bec622408980b2 0x10443e188fd1346 0x164015800111de 0x253418c86d08123)) (q (w 0x2041168210813b 0x268c2c0859f1f06 0x1e7c20887c30632 0x2ce1b283f901e2) (w 0x61405980a312a1 0x10443e1809d0bca 0x2ce2698fda8147 0x1bec05140dd861a))))) (q (q (q (q (w 0x16401580010072 0xae0488089004e 0x7942b5812709a5 0x2b72044c5f11fb6) (w 0xfd41fb814704ae 0x1b4c02484651096 0x24fc16282a70bca 0x1ecc1af805d0f3e)) (q (w 0xc64227802701e2 0x9e403788e08093 0x1b4c23281850836 0x1244a68fa10bca) (w 0x1e7c01c88f706be 0xac013805901e2 0x2512024d0a10057 0xac47b803900d2))) (q (q (w 0x95442440599282 0x3c43d983af073e 0x84c09a80270072 0x236c10b80670422) (w 0x1644a280010032 0x1a618c822480bb 0x17415380011212 0x1be013893f11ee)) (q (w 0x2544029841b1f09 0x236c0378949121e 0x85c227893f00ba 0x23dc078879f00b2) (w 0x210401380010032 0x2e4a015c0490056 0x7e745851b003e 0x12612a83090869)))) (q (q (q (w 0x16601389c31716 0x252c30387bd01dd 0x17c1fb8059129e 0x1ecc01c806b0d3a) (w 0x13dc573873101e2 0x23dc1af84f3154a 0x134031802b004e 0xdc47b80390002)) (q (w 0x22bc116845c80b3 0x4d434a80850012 0x5bc1cf828b0d6a 0xb6c12a827319b6) (w 0x1ecc184885b086a 0x1ac01380f11716 0xdc6aa89271082 0xe41d7802b00b2))) (q (q (w 0x286a02ec113128a 0x19c10982111b36 0x17410b88db1082 0x400c806b004e) (w 0x3fe200cc0590056 0x16647c840304be 0x40ec38c822f1825 0x39b4693813505ce)) (q (w 0x1acc37c803700b2 0xc2c07887b3075e 0xe400c8b8b0622 0x16740594059839a) (w 0x1763818933035a 0x24cc61184bb1a6d 0x3e34498804700ba 0x92c38c818501fe))))))) (q (q (q (q (q (q (w 0x349c12e82e71936 0x16447b83f51cda 0xc2c07887b3006e 0x1acc00c8b8b0622) (w 0x115401c83af0056 0x41d7829b004e 0x11e01c84110f86 0x8bc00fc0b5003d)) (q (w 0x1be401b889700aa 0xc240158019075e 0x26202cc0391716 0x246464d873b0d8a) (w 0x3554493893f1a76 0x1e7c5c5802700b2 0x23dc1fa80f10f66 0xebc3598019008e))) (q (q (w 0xa6c02388410072 0xebc20887c30002 0x24f2023c9450072 0x14e227821700a6) (w 0xa9c029841b0449 0x24fc01c803711ee 0x14e00c8027008e 0x14c47b80751081)) (q (w 0x11c01b8039075e 0x100a00cc9450032 0x2f74325403786ae 0xb541888036808f) (w 0x1ecc35985d70736 0xc2c4d0403781e2 0x9c49f40538542 0x17625687bc80b3)))) (q (q (q (w 0x9c69380490bad 0xac07887b300d6 0x181c02b805c8093 0x2b9c39880f10eb6) (w 0x13cc552835f09ee 0x53c1d040578756 0x1d2412a89311252 0xc2418e818f086a)) (q (w 0x25843538b1f02ca 0x40444c806d118a 0x1a7401380571162 0x1d6c3d9870700d6) (w 0xac00c835f01e2 0x1241d583ad074a 0x23dc01c807700b2 0x6437d80192142))) (q (q (w 0xa9c12f81c28093 0x1cc4486890b10aa 0x16627984f715ce 0x34dc00f84370975) (w 0x154117905b0362 0x108c7c688db126a 0xb9c1758c9f0e32 0x226446283f50612)) (q (w 0x175c12f825d026a 0x39b437c87970d66 0x1e7c20887c31a4e 0x16407887b31336) (w 0x6447b802b0092 0x193200fc001004e 0x3c43d9825f01e6 0xfdc12e8adc80ab))))) (q (q (q (q (w 0x1b4c0ca81991cde 0x1544a382a7107a 0xd7c07887b30f3e 0x24c420b816480ab) (w 0x249c0a786c501ea 0x97c1d086d50dfa 0x3c43ad87b30f3e 0x37449a405d86be)) (q (w 0x8347c6815702a2 0x161c11680810022 0x105c4b0824b0b02 0x20f4369818507ee) (w 0x1744a388b1054e 0xeb41d5805511b6 0xd7c02c801f074a 0x3c43cf80270002))) (q (q (w 0x4284024801911ee 0x4600c86fb0032 0x1ef200fc6fb0031 0x364026404980a6) (w 0x45b988db0072 0x4422780f10f66 0x24f2008c8f706be 0x23dc008890900ae)) (q (w 0x1c1c015869d0002 0x4284013893f0032 0x32f2000c01f0032 0xf5400040119c2e) (w 0xcd466f80088033 0x7e00081370aa6 0xfbc2ea82fb07d5 0x4dc33f801f000a)))) (q (q (q (w 0x200fc0010aa6 0x7c4848027874e 0x1f0c51081e08057 0x408400084150822) (w 0xac20a81371946 0x30c004402b8002 0xf6425881110c52 0x80c2a98001026e)) (q (w 0xaa01cc0010962 0x15c200fc01f2142 0xffc5e3402b8eea 0x1362008615098a) (w 0x10444368f79191d 0x3f6c5eb8c3480ab 0x6cc5ed8be30be2 0x86c02a40578002))) (q (q (w 0x166000811b003e 0x1640008b3900a9 0x202ac01f0436 0x17e02a805d84e2) (w 0x2562031c3ef0001 0x24fc2ba84910a22 0x20c81088db127a 0x266c37e8927103a)) (q (w 0x17c02a801f01e2 0x2036c001053a 0xda4000406f86ce 0x1de15c800080eb) (w 0x2041c2c10001 0x112c0004085826e 0x2660e080008123 0x2051c1bf0001)))))) (q (q (q (q (q (w 0x6f400040b38366 0x3760dc800081b3 0x2077c3e70001 0x69c00040f3835e) (w 0x3fe0da800081eb 0x2080c1ab0001 0xfc4000410387d6 0x44e1f680008223)) (q (w 0x208ac0190561 0x8c4000411b8236 0x49651f80008243 0x2093c8750001) (w 0xaec000412d99be 0x4e600c82ac826f 0x209eccf30001 0x1a8c00041459ade))) (q (q (w 0x54e161800082a3 0x2098c1310001 0x344400041579946 0x586562800082bf) (w 0x20b1cd8b0001 0x259400041658592 0x5ae727800082cf 0x15920bdcd750001)) (q (w 0xbe400041818032 0x62e18180008307 0x20c7c0190805 0x3dbc0004195860a) (w 0x67637b80008333 0x20d0cfcf0001 0xce400041a3838a 0x6a639f8000834f)))) (q (q (q (w 0x20d5c6e70001 0x2ba400041ad8396 0x6c61a58000835f 0x177a0d9c34f0001) (w 0xd7400041b58032 0x5660ac8000836f 0x20dccb630001 0x31ac00041bb83c2)) (q (w 0x6fe6508000837b 0x20e0cd1d0001 0xa1400041c39b06 0x71e00c8652838b) (w 0x20e4cc870001 0x1a3c00041cb9702 0x75e410800083a3 0x20efcb390001))) (q (q (w 0xeec00040e581ca 0x78e430800083c3 0x20f2c3d90001 0x3400041e987ca) (w 0x7ae1378000801b 0x20f6ceb50001 0x104c00041ef87f6 0x43e087800083e7)) (q (w 0x2011c0230001 0x22c00041f7884e 0x5600a80008117 0x20fcc4290001) (w 0x289400041fb885e 0x80e149800083ff 0x2022c0450001 0x5d4000417f82fe))))) (q (q (q (q (w 0x82e6fa800082eb 0x2106c43b0001 0x641ad422597b6 0x8b67f080008457) (w 0x13a000c17d0001 0x643a5404f8032 0x2de00c80b682fb 0x421200cc019006d)) (q (w 0x2aaa01bc2250be2 0x111c0c285950a52 0x1bf449387c1029a 0x266c46d893d1232) (w 0x7c20387fb01e2 0x1b6036812100aa 0x24f42ba84910449 0xa74036893f2042))) (q (q (w 0x94a036c05f003e 0x266c06d4225852e 0x4084031818501e2 0x17c03688db02ae) (w 0x71c3a2405580aa 0x17e4848a211186 0x7cc04884ed03ad 0x78c1298235073a)) (q (w 0x236a036c1210236 0xeda02fc0f100be 0x428402c40db849a 0x428402f41c780aa) (w 0x71c02a8157004e 0x71e021800c80bf 0x1640e381572041 0x15602a90a100be)))) (q (q (q (w 0x242202cd08b0739 0x17e10d8a210d66 0x16140f1cf6504a5 0x15401180c300b2) (w 0x394c39c81fc845f 0xc2402d84251716 0xbdc321804c8463 0x2424490805f1186)) (q (w 0x86c4a2893d127e 0x44c05985271302 0x21414e80550d3a 0x1614566843c809b) (w 0x236a11ac0c3161e 0x614078899b0f82 0x355449381130477 0x2484062404d809a))) (q (q (w 0x42244a54245927e 0x21414e82448493 0x91602680ef06a6 0x69c02c84fd1555) (w 0x13407782450122 0x13602a80850242 0x1ddc0c982311211 0x8bc20884070f86)) (q (w 0x264051818b0012 0x13402a8063030a 0x6c40c19020809b 0x14a438f405980aa) (w 0xec48c8aab088e 0x2cc19b80e5029a 0xfc81089bf127a 0x85c22780590866)))))))) (q (q (q (q (q (q (q (w 0x1402026c055009a 0x8d458782411a9a 0x27cc1108cb70d8e 0x18c27086fd0216) (w 0x249c11d8055009a 0x26fa02cc04d0dfa 0x15401d80590436 0x4740894055803e)) (q (w 0x1bf409b87371556 0x1540268059a142 0x1bf4493823b003e 0x2cc02c4099809a) (w 0x15404c821b2042 0x1cda00fc04d003e 0x308c09084bb02f6 0x15603786b6809b))) (q (q (w 0x7cc0d6811b0226 0x30c31783e280b3 0x6b409b80590133 0x1540f94059803e) (w 0x169c617410b8236 0xdcc4938387081a 0x44c085800508be 0x242415f84250746)) (q (w 0x86c20387fb0f8e 0x10fc6f8830901e2 0x6b402c8241197a 0x43a085c137003e) (w 0x42c10b90211786 0x4dc02c82411be2 0x18c00f81ad0436 0x24f47f5893280b3)))) (q (q (q (w 0x279c14e893f1232 0x154c02c81530a4e 0x166031801f026e 0x26fc0f780db034d) (w 0xd52085c0272042 0x175c44b82550612 0x28844848207036a 0x42c013894111b6)) (q (w 0xe0c56e410f80b2 0x4c0c887250162 0x242449e894500be 0x3c44cd87c70436) (w 0x21b4647810b0027 0x39dc30d84110d0a 0x236c48c893f1266 0xa74042821b1282))) (q (q (w 0x18c0878059003e 0x42e590815280b3 0x43e096802b0205 0x40a08ec0010e89) (w 0x117c2f38d5505f6 0x3b54106896f000a 0x3d445394121810a 0x2884484843f0bae)) (q (w 0x204090821b197a 0x4d40a681fd124e 0x74c29d899b1302 0x61400f80f10a4e) (w 0x79449e894511b6 0x5e2090c94100b2 0x58e04281e902c6 0x164c01485a71661))))) (q (q (q (q (w 0x94c0958163197a 0x39c0ca803501b6 0x40844df8a210332 0x85c4a2800d007e) (w 0x1640f281210086 0xd600f893d1282 0x24243b787c30375 0x154c013811d1442)) (q (w 0xc7c00940db8216 0x1f1c4368425191e 0x3c42088a211212 0x250449f821b1cee) (w 0x4e06d89191266 0x40c2a9807504a5 0x214085832d02b2 0x39dc0a5836281b7))) (q (q (w 0x66405780db127e 0x5d481089bf043a 0x24f446d8185001a 0x113c02189191266) (w 0x25144af80350026 0x7c02c894111b6 0x42c09b81528027 0x89202cca65006b)) (q (w 0x39c152820d01ee 0x2057c32d010a 0x1bf449380f11336 0x44a000c8db0026) (w 0x3ccc0c280db86a6 0x428437e89270f82 0x236c00980f79266 0x2a944cd893f127a)))) (q (q (q (w 0x7c00080f109e6 0x408405789be8003 0x410b8013007e 0x7c009805d00b2) (w 0x10fc3dc871e80b3 0x113c0f280e7197a 0x11d42838da680bb 0x18cc300849d09de)) (q (w 0x17448c8e77088e 0x16449f821b137e 0x24cc000844f029a 0x4c4a088db127a) (w 0x13d46284001803e 0x6dc0d78253044a 0x401180850d16 0x154c01a4013803e))) (q (q (w 0xd6009821a8047 0x1bf42d380a5124d 0x138446d807f2142 0x35545b9892680b3) (w 0x1a0407c82f702fa 0x264783829d0012 0x1ecc18483210346 0x3c45c582d50f8e)) (q (w 0x288449f889700be 0x236c49e8909128a 0x79400f803500b2 0xd600080130076) (w 0xd4c1d98a051dc1 0x68c081812d0f86 0x10cc4df4059875e 0x401d8035042e)))))) (q (q (q (q (q (w 0x4e4597861a806b 0x4240c8830905aa 0x2424392899b1716 0x251402f8e7701e2) (w 0x24cc48c893f0436 0xd4000801f11b6 0x3dc49f405d8026 0x3c44cd88db127a)) (q (w 0x7c02e84f3154a 0x16f40f7405d8026 0x14140a687fb068e 0x18cc02d80e5080e) (w 0xfc81089bf1232 0x24fc219893d1266 0xd402e8217089e 0x600f80010026))) (q (q (w 0x79415a8b830021 0xdc2009c01513fe 0x3b4200fc001002a 0x94c166838b049a) (w 0x2c0eb80750122 0xd34165813100da 0x6b4308803300c6 0xce000801f01b2)) (q (w 0x34cc045838b115d 0x5449384f30fee 0xd64a28001003e 0xcc49e8919088e) (w 0x406c8015124e 0x251402c81748067 0x1660428001002a 0x1a4c79684b90e59)))) (q (q (q (w 0x40c03a846304a6 0x42c00480bf02b2 0x6b407f848900b2 0x7c0008085005a) (w 0x20143e2401f8066 0x27fc6f880150512 0x4404c8df11316 0x794016c01513fe)) (q (w 0x1660008033003e 0x225c6998d7b115d 0xd406887fb024a 0x24245108447080e) (w 0x24cc4a2893f1232 0x544938045127a 0x7c02c80330002 0x84415e8124803f))) (q (q (w 0x1140f68067044e 0x7a403d4033842e 0x4e4ff82130026 0x7e0008033003d) (w 0xce00080d90359 0xb5a01ac03702ad 0x5941c582cd1dd6 0xd34165821b0016)) (q (w 0x2e00080d90072 0x31455585290731 0x18c49081fb053a 0x2464223893f01b2) (w 0x101c3fd893d124e 0xcc00f90a1002a 0x42005c0010016 0xb2c0d682b50052))))) (q (q (q (q (w 0x4600a89ff03ca 0xa600080dd0059 0xd0c16980eb06a1 0x7840ac81c501be) (w 0x7c014804513fe 0x4008801303ca 0x7c850800b0aa6 0x11d41e383fc8023)) (q (w 0x20240a78141028e 0x1c7c34485310fd2 0x154449f84071242 0x111c49980230a66) (w 0x44850893d1232 0x400a89270016 0x10aa000c01f0e0e 0x18a005c373070a))) (q (q (w 0x3c29d4011853a 0x3e203877703fa 0x24cc299814d0e3d 0xa3432f4013924e) (w 0x30c2808637090a 0x200fc13f08c2 0x46c015402382fe 0x21408d8055010a)) (q (w 0x18c00088410226 0x18dc15585008053 0xae09f84610186 0xac0f9806f0225) (w 0xa400083bd04a6 0xb604284550236 0x812019c64f08b5 0xe645d8907031a)))) (q (q (q (w 0xe41d78a7d168d 0xb94099403991b6 0xcc275803911ca 0x94c03781f3027e) (w 0x1c0c4938025009a 0x115408d80290002 0xd4c0168023010a 0x82c129402d8226)) (q (w 0xec19f802503e6 0x10cc81089bf00b6 0x115401682170086 0xa400080850236) (w 0xa6000884100c6 0x1c0c016c6a5124d 0xa40c288db0073 0x5fc81040458002))) (q (q (w 0x7cc080804d8002 0x21422a8001003e 0x1560599020803f 0x113c0c2817f097e) (w 0x7c02cc4071012 0x2140148001008a 0xcc01281e2803f 0x7cc09f87030056)) (q (w 0xa408d80010146 0x9600f808508aa 0x90c29988070b95 0x3a452880d51266) (w 0x1f040a687710ee6 0x5fc46d89270c2e 0xef4129803b030a 0x943818a170236))))))) (q (q (q (q (q (q (w 0xac0f9810d0202 0x400f808508aa 0x614016402b8052 0xb601480010e06) (w 0x249c016802f0f59 0xa40c280010e06 0x960158025010a 0x40402d833f03e5)) (q (w 0x85c2199021137e 0xa4000801f004a 0x13200fc0011082 0x7c000836d0332) (w 0x6aa012c029008a 0x3cc24481f700e6 0x408401180010202 0x11400f80290046))) (q (q (w 0x11401280588047 0x8e00080290046 0x408402d81010911 0x85c0118433137e) (w 0x210400f8029008a 0x7e00086fb0002 0x408d81f91081 0x77c1014023803e)) (q (w 0x7c0008023002a 0x1a32000c0011082 0x5a44fb40159996 0x140068001002a) (w 0x41344ad903a803f 0x354c08b82f51cca 0x7c00a852713ea 0xb7410f86750d22)))) (q (q (q (w 0xa7400080fd1e22 0xd4c1b986fd000e 0x560318113001a 0x242c67f82ff0e09) (w 0x119c204401f8002 0x242418c809f10fe 0x3c407e86810cea 0x40b98411108e)) (q (w 0xebc7444023802a 0x149c4fa884b0e1a 0x8e0118940804b 0x24f41a9814d0095) (w 0x13cc4f1811311b6 0x8e011844f0002 0x23848268e631d19 0x3f416e86b68053))) (q (q (w 0x27c67f40238046 0xb602781fc8057 0x2043118ac30a81 0x244c382863b04be) (w 0x104442380251216 0x1a044a085271302 0xb601684d0804b 0x2432011c02300c5)) (q (w 0xbe48589131fa6 0xe8420286c1191d 0x244c0a6825f0c76 0x104443688d31216) (w 0xce00084f313c6 0x449e8a210159 0x1f0c4fa89e30066 0x113c208852709e6))))) (q (q (q (q (w 0x1161a981108077 0x24f2025c0151211 0x4026c3191342 0x12c29389f50022) (w 0xb443c781808097 0x327c2b6856e809f 0x3a341c680a9074a 0x94c4938275029a)) (q (w 0x382c0e189390dfa 0xb40408ea10136 0x13cc3bb89f513c6 0x8c2a98d0f0a4e) (w 0x4826894911c2 0x198400a804b121e 0x5241ff8ade80b3 0xe4435983110286))) (q (q (w 0x14c3de80190bae 0x2b8c4fa8981090e 0x25344da85270aae 0x413448780590062) (w 0x402588e11292 0x660118707002a 0x12e1ab83a50735 0x24647db803d1211)) (q (w 0x53474685bd0746 0x1fec4a0844f0aa6 0x27d420888471a1e 0x97c27989e30a4e) (w 0x40840448933127a 0xf610b803f0086 0xf446980111095 0x97c29389f51282)))) (q (q (q (w 0x21c7994059927a 0x16449f8557017a 0x24f4044825f1266 0x10c10b9021007e) (w 0x26d45718941089e 0x8c00a80190002 0x4084044803e802b 0x87a00cc043042e)) (q (w 0x37bc1b98f81000e 0x8e03181130dde 0x5402cc68b01f9 0x17669d800080b7) (w 0x327c4e183611e41 0x121c2ab405f929e 0x1c144d0805f00cf 0x278c025852713ea))) (q (q (w 0xc4456f405f89e6 0x1b7401681430292 0x12c203877709a2 0x1ef2036c4f313c6) (w 0x15bc5c582d10492 0x17c03682e90bae 0x2a9429389810d3a 0x3c8417a405f89e6)) (q (w 0xd8464f814915be 0x270c5c58275073e 0x252c4a38253075e 0x1ac02e804b00be) (w 0x13cc4f1852713ea 0x12a417b405d8002 0x11614e804480e7 0xa5412f80730736)))))) (q (q (q (q (q (w 0x17446e88e511be 0x16c27989e31212 0x16e00080150046 0x7c08f8309204d) (w 0x236c14e89891772 0x2ccc07d868b0762 0x20a200fc00101be 0x1e41548f091dc6)) (q (w 0x2c5c129848704ea 0x243442a825f00d6 0x260434e88d31216 0x3d6c48e405d8a4e) (w 0x19c039c89b04a6 0x97c38280a1011e 0x175c303804880eb 0x28404782e900e6))) (q (q (w 0x1a7412f807500da 0x149c4c089f50e0e 0x180a024c4f3154a 0x22647ad891b077e) (w 0x1ac024825310fa 0x17446d804981e2 0x8c02d8707003e 0x7e00a85530002)) (q (w 0xb620387770059 0x2e2c64d8ee3073d 0x278c6af85970096 0x16e04a80a109e6) (w 0xa04154874f1e85 0x1b7438281430292 0x260412f862109a2 0xebc484405d8a4e)))) (q (q (q (w 0x97c1df83a080db 0x1ce00084f313c6 0x176016860700b9 0x1c1414082a1008d) (w 0xb3c19440478dba 0x1b74382841d04fa 0x1c1414e811080eb 0x1e4050898880f3)) (q (w 0xe841a9845901f6 0x412f84f313c6 0x154c00f844f029a 0x1d203cc93d002a) (w 0xc2421889bf0196 0xe8c10b869d0dba 0x1b47ae8f0880eb 0x1b634e8af50c0e))) (q (q (w 0x34a4218834504a5 0x3d6c035825280f7 0x1ec4df891900da 0x1d40508f21105e) (w 0xe841d1836106ae 0x53410b825f073e 0x278c2938981089e 0x1e449e800109e6)) (q (w 0x5646d801f002a 0x409c28283090ad1 0xa7412990530922 0x1a2c4c489d71772) (w 0x7e0e880011666 0xbc40758ce50789 0x10ac1848327085a 0x1bc004829d001a))))) (q (q (q (q (w 0x18c0b081130106 0x429389f5002a 0x1bd4012872680db 0xba40158b3d04b2) (w 0x96040800109ba 0x154c01280110b0d 0xb412f801500da 0x15b2012c0010cc2)) (q (w 0xe8408283650632 0x5343e080330162 0x26c01289270052 0x541bb802d04be) (w 0x10443e184070eee 0x13cc4f1852713ea 0x9603686610002 0x25244858a191295))) (q (q (w 0x960368001004a 0x3382015c0db00e5 0x2df403888b10c72 0x1a0401589491216) (w 0x1f0c00a80251b8a 0x1b40008411108e 0xc54188890e804b 0x212a015c2570b0e)) (q (w 0x22ac4d183ab009e 0x234c12f802d8632 0x1b401288dd11c2 0x10443e1801506ee) (w 0x1984000852713ea 0x6cc1c48f9e804b 0x11c4028403384a2 0x40128032809f)))) (q (q (q (w 0x97c2c34025802a 0x149c4fa82f080db 0x44c1c48dca80e3 0x1202039c025002a) (w 0x58421540758286 0xaa412b8f2680f3 0x1c417984d10542 0xc1a03dc52713ea)) (q (w 0x6242dd88c50472 0x4ec77189271162 0x13444dc81fd026a 0x3c82041c4070eee) (w 0x1fa042c2eb00ea 0x1e2043cc0d0fda 0x252c5c5890b0692 0x246c44c851b010e))) (q (q (w 0x1ec04080a1011e 0x63c210407b86ee 0x20c771894b0312 0x226404284d103fa) (w 0x327c64d83110616 0xc2403c890b0db2 0xddc46e894700f6 0x101c3bb8025002a)) (q (w 0x13cc4f184110f86 0x1b203dc00100e6 0x33bc03f40838022 0x236c606805d0142) (w 0xc2434e80010e0e 0x242402f88da80bb 0x20c184807900ba 0x9400a807b04be))))))))) (q (q (q (q (q (q (q (w 0x87a012c00100e6 0x1ca4088838f0382 0x3403e8dc313f2 0x10c00a82510002) (w 0xec014405d804a 0x10c0068661089e 0x17427989e3004a 0xf467a40738002)) (q (w 0xa7403680731282 0x3402e800100c6 0xf6012893d0086 0x113447280750e99) (w 0xaa40f3863f0496 0x212c7cc80530aae 0x97c014803b005e 0x278c006893d1546))) (q (q (w 0x149c27989f51302 0x10c227805d007a 0x400a8377004a 0x960408070802b) (w 0x10f45878bcd0a02 0x133c25c85730612 0x1cac3938f810baa 0x1a2c11689d7053a)) (q (w 0xa62a980011666 0x6a433f8c4302d5 0x10ac4f888ae805f 0xbc14e806d0612) (w 0x249c13d893d112e 0x154c0e181fd0102 0x4ec2038777003a 0x540c2853b029a)))) (q (q (q (w 0xe5c2b6402f8002 0x1cf418c80b1074a 0xee4a4890b1346 0x12c18c80b10ad9) (w 0x1bf4484894106ca 0x3c017803b04be 0x149c4fa84110f86 0x249c0a184f313c6)) (q (w 0x4014853b029a 0x311a007c015030a 0xb4408a402f847e 0xbc6af8d4f0e7a) (w 0x224c4548f210f26 0x2540078e731d42 0x4ec0a1801d03fa 0x14ec3bb87c313ea))) (q (q (w 0xa420384110a4e 0x540c2800103b6 0x2c081400f8cc2 0xbcc17a8309053a) (w 0xec14e812c8077 0x236a01ec25f0e0a 0x18f4028400f801e 0x226c028cf990aae)) (q (w 0x13c310405384be 0x149c4c08031162e 0x13c2ab403184be 0x1b648e804f9f32) (w 0x377c27284ff0789 0xbec00581af085a 0x4640778373070a 0x22ca039c08103d6))))) (q (q (q (q (w 0x6ac017829d00ce 0x1cc018803300a6 0x25409d85271302 0x21c024402f84be) (w 0x226c486851b00be 0x149c4c0804f04be 0x97c036404984be 0x14612f8050809f)) (q (w 0x144486804b0059 0xbc02780490062 0x20404a893d04be 0x14ec00e81db03fa) (w 0x1e7c20887c3030a 0x1cc407887b31336 0x18200ec00109e6 0xba45c585d70506))) (q (q (w 0x1cc47cc8aa501da 0x12c03382a109e6 0xbe07887b304be 0xe7c1b080170e99) (w 0x327c02383af1386 0x12c01782f30632 0xaa407887b30f3e 0x1cc47cc847100ce)) (q (w 0x5e12f855709e6 0xf403981df021d 0x19c14e801711a6 0x237446f8a7704be) (w 0x3c43cf8015003a 0xe82007c00f0002 0x7607887b3008a 0x740158fbd05dd)))) (q (q (q (w 0xe841cf8f2106f2 0x3c43cf87b300ea 0x211c3848714803b 0xe9441a402b8822) (w 0x2b741ab846d0752 0x95c0fa809b012a 0x11bc15b402f8002 0x11b42c7866b0abe)) (q (w 0xbc08281071802 0xbb401586850d06 0x101c3fd801d05d6 0x25040fa81850002) (w 0x3c01c8703124e 0x20bc324824a803b 0x18c01b88bc8057 0x3c841c68187122e))) (q (q (w 0x22ac05883a50056 0x240c48f89a31432 0x104442387c30142 0x7d40c280f11336) (w 0x243437d809c8063 0x185c01c8031003a 0x10443e18001001e 0x2b7c64f82ee803b)) (q (w 0xc61cf804b0756 0xbc28d82d90e29 0xbb45c5856f113e 0x26c790803105d6) (w 0x3c43d9879f011e 0x24240fa80010df6 0x1c0c044893a805f 0xebc5848f670472)))))) (q (q (q (q (q (w 0x65c0c3846d1f06 0x7d4484802f020a 0x437d808f030a 0xbac5c5402f8072) (w 0x284481892300b6 0x2bd4175839e8063 0xe401781f50da2 0x1ecc00e86fb0062)) (q (w 0x420880f10f86 0x76007817f001e 0x74017c3d309a1 0x3a00ec8db001e) (w 0x3a017c8db005e 0xc401740378e06 0x446d800f02fe 0xe637d800e8063))) (q (q (w 0x11446ac40318062 0x1f6479085371802 0xe943fd88470056 0x22ac20384110756) (w 0x2422015c09b0e1a 0xaa01ec00f02fe 0x401789411432 0x138446d800f0c2e)) (q (w 0xf401b89270062 0x24ec1c9850a8057 0x3c429d87c70246 0xf401580cd02fe) (w 0xe401b8927029a 0x7400088db0062 0x15c0ab400f801e 0x3c02a8018803b)))) (q (q (q (w 0x3c02181748033 0xbe20a80188057 0x95c03882d1031d 0xc640ee803186ae) (w 0x250474f80b91d1a 0x1f1c10e84151442 0xac22780f10f66 0xae000800f0df6)) (q (w 0x3c021800d0031 0x3c1b58908806f 0x1722015c02f0056 0x2e1422080c7098e) (w 0x16a44a2402f8892 0x66c38f86fb005e 0x1ccc3f48809032e 0x24cc20387f50a66))) (q (q (w 0x448c80a10056 0xae007844f029a 0x113c0a68e9f0fe9 0x540c28001001e) (w 0x204097402b8056 0x101c40487f50b9e 0x7740f88030805f 0xebc01780b91d1a)) (q (w 0x242421f89410632 0x3c400987c70f66 0x14cc81081cd0086 0x113c0a689451266) (w 0xdc00780010df6 0x3c021800d0056 0x1c7c21f802e8063 0x1574261833a8073))))) (q (q (q (q (w 0x1c7c0cf908708de 0x540a68d59030a 0xc420388090ff6 0x24cc007844f0a66) (w 0x3c81081cd006e 0xc6a00ac00f038e 0x3a340cd819704ba 0x10fc23783af005e)) (q (w 0x4c39987b31212 0x2514270804301e2 0x4227814d0a66 0x24cc01586fb0c2e) (w 0xe2009c00f0032 0x61405989330a66 0xac227805d029a 0x5400780132042))) (q (q (w 0x236c007801506d6 0x83c01080c8801f 0x2df448440138422 0x5607887c7115e) (w 0x1400cc3730225 0x8cc0538afa8057 0x6aa017c1a50012 0x242418c8071053a)) (q (w 0x44c67d82150102 0x401780071282 0x2502015c02b001e 0xac0928d7b002a) (w 0x562bc800f0002 0x40648cfb0429 0x250402689088057 0x1e7c0008063053a)))) (q (q (q (w 0xa74012403181e2 0xc2012c0630392 0x2a8c00a40318df6 0xa7466240158c9a) (w 0x3644a0890900d2 0x400a803101ba 0x5637d8553001e 0x240e58145048d)) (q (w 0x3c009802b0192 0x5416f402b8002 0x5637d864d0002 0x29c10a80410421) (w 0xdcc128821e806f 0x85201cc11300c6 0x4064800902b6 0x21fa01ec00f037a))) (q (q (w 0x428285190252 0x12448438f2a8083 0x2504386804116aa 0x202400780011af6) (w 0x24242088847080e 0x34ec0164041924e 0xb6078879f0f8e 0x2a8c1b981d50365)) (q (w 0xed41bf802d0cc2 0x5402086fb0626 0x24244a0812501fe 0x61400780d90dfa) (w 0x2200ac0010062 0x8a411380370342 0x844010804303da 0x860078217041e))))))) (q (q (q (q (q (q (w 0x35ec092402d802a 0xc607a8229044e 0x5600a800f005a 0x25044a28a191211) (w 0x51200ac0150002 0xb600381a10192 0x54010c0310041 0x17fc44d4015801e)) (q (w 0x45c18b88931132 0xdc37d89090022 0x1bf44938009037a 0x44a008c00f0002) (w 0x106003803199f6 0x85410780e103b1 0xac00781b90082 0x3412015c015000e))) (q (q (w 0x2ccc83f8dc518a2 0x42020c1d90d16 0x17fc459402b8056 0x5040b640459162) (w 0x13cc5528815008a 0x25c37d80db124e 0x4401686fd0056 0x4600a800f0002)) (q (w 0x24fa015c1bd0011 0x242449e8921002e 0x5e01580010e06 0x246448480ab112d) (w 0x18c004829d006e 0x3c43cf800f0002 0x87c0964017802e 0x3843818e150cca)))) (q (q (q (w 0x1c064815f01c6 0x22ba022c15b042a 0x11449389450036 0x40088017005a) (w 0x4a008c015001e 0x401a8041048e 0x4400a800314ca 0x93c00f4013801e)) (q (w 0x2cac10a82230102 0x19d40098d7b02aa 0x1dc000882317b2 0x1bf4008800500c6) (w 0xec4007801514ca 0x88a009c01514ca 0x47c08059049e 0x3c0318077047a))) (q (q (w 0x148c135845a802f 0xf841e082230d62 0x540008f8106e2 0x19d433b84ab00ee) (w 0x5c00280631046 0x4e00980150022 0x1c417a83172075 0x85404087031212)) (q (w 0x18c14e815d047a 0x379a00bc0f10f3e 0x4d41e485bd0b8e 0x2ac44b82091af6) (w 0x3c449387fb0f3e 0x4c4998017080e 0x3c0008063053a 0xe448489190022))))) (q (q (q (q (w 0x40088003000a 0xf0428b847c8023 0x26240b38215016a 0xac2708001094e) (w 0x4e00780150022 0x388c805847d15f9 0x54008800f0026 0x1942d185028027)) (q (w 0x18c10f832b1f82 0x3c00086fd16b6 0x5e00980150022 0x2d401b80310429) (w 0x25146848b8a8037 0x5dc54e807f1212 0xc40ff8af700c6 0x44270800f0002))) (q (q (w 0x1fa00fc017002a 0xdbc1b8402d8b7e 0x91c28b84f9005a 0x13840ce8ce7037e) (w 0x1ca2016c00f002a 0x1c6c38b8c6d18f2 0x18a018c4e100fe 0xb40188b5b043e)) (q (w 0x8541078009024e 0x400d801f1f82 0x115400a8011001e 0xe2008c013002e) (w 0x4c0088003000a 0x48c4a240118002 0x1bec07887c71212 0x4400a8029002a)))) (q (q (q (w 0xbec2f184b48027 0x614000806b0366 0x5400880d901fe 0x42009c013001e) (w 0x12f200bc00f024a 0x117c26685030052 0x37400b80c10e06 0x4c007801101b2)) (q (w 0x305c54b4017802a 0x30471180290d16 0x144c2db401b801e 0x1ca200fca9708c2) (w 0xdc403f87171732 0x138406e801b003e 0x49400780c101b2 0x4c0078011002a))) (q (q (w 0x840074011802e 0x8dc0af40118022 0x34015800f007a 0xcc00c40138022) (w 0x4200ac0130002 0x8dc10c401782fe 0x18c09e800b053a 0x54007800103d6)) (q (w 0x2e0088013002e 0x57c10a82370191 0x4005800702b6 0x440068011001e) (w 0x10ac1938372800f 0x1411e811302a2 0x4400780070002 0x44c3ba87268017)))))) (q (q (q (q (q (w 0x401c800b0d16 0x3400380050006 0x3c09280038022 0x1e11b8bb4800b) (w 0x225c69d80930075 0x3c43cf80ff1232 0x1c00187030002 0x340078011000a)) (q (w 0x1946f940038022 0x18c0048fc10176 0x8c0e782f4800b 0x724012806f0102) (w 0x4f414e8237000a 0xc00780630226 0x4400080f10f3e 0x3c82a900d0e06))) (q (q (w 0x3a002c0030022 0x19d407e4009824a 0x99412783730206 0x1c5638abb0a02) (w 0x304381815d08be 0x4400086fd0012 0x3c00280ff0006 0x4940608eb0800f)) (q (w 0x1406e80d9000e 0x440068003001e 0x2002cd550007 0xc42040078c06) (w 0x2e05b80f08013 0x1448c88a7000d 0xc8504007807e 0x1e00388da801b)))) (q (q (q (w 0x27a007c1ed044d 0x242400080430012 0x240464011801a 0x44493800d0002) (w 0x4e69d816e8023 0x1f0c50288af128a 0x5c411383090b3e 0x24240018001003a)) (q (w 0x340028009124e 0x1e00380d90022 0x1c00880030401 0xd4c69d839a800f) (w 0x1ac07887b30366 0x1c00080031082 0x1e008800d0b22 0x4638686310721))) (q (q (w 0x11b41cd81411521 0x403581b306a6 0x249a00ac0f10f66 0x242400685910022) (w 0x5e00280090002 0x6646c80d711c9 0x6e001822b0001 0x23941dc8a050995)) (q (w 0x242400d88a311ba 0x5c4938651161e 0x1c2c880090002 0x7600680050006) (w 0x74484801b0031 0x342c88005124e 0xc5c32e4019807e 0x4a00dce89113e))))) (q (q (q (w 0x6c09187c3140a 0x33c45789270282 0x3400c80011aaa 0x1c48480030012) (w 0x446aa892c800f 0x164400080070e1a 0x24240018009001a 0x355400a8926800f)) (q (w 0xc0068591002e 0x62003c009000e 0x1e0038217001e 0x1c007c003004d) (w 0xc0058000800f 0x242c0028927029a 0xebc4a5400b8012 0x249c0a6822b016e))) (q (q (w 0xc00580f1000a 0x236c00680090002 0x3a344208d3a8013 0x25140018909075e) (w 0x427989e3001a 0xe46d8009089e 0x6840028125005d 0x1600180071af6)) (q (w 0x6006800101a6 0x4114821703d9 0x78003000a 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h48 h55 h59 h61 h91 h94 h95 h97 h112 h123 h125 h126 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u27 := (R (R (R Z4041 u48 48) u91 91) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2568399 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3726,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z750,Z1514,(R u63 Z2401 63)⟩,⟨⟨Z300,Z3884,Z300,Z300⟩,(R u18 Z983 18),(R u98 Z1829 98),Z2753⟩,⟨⟨(R u1 Z420 1),Z4063,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2009 u111 111) u119 119),(R u127 (R u123 Z3056 123) 127)⟩,⟨Z616,(R u18 Z1303 18),Z2177,Z3493⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3787,(R u65 Z125 65),(R u65 Z125 65)⟩,Z783,Z1629,(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z320,Z3918,Z320,Z320⟩,Z1027,(R Z1874 u33 33),(R Z2880 u55 55)⟩,⟨⟨Z459,Z4111,Z459,Z459⟩,Z1199,(R Z2058 u112 112),(R Z3123 u128 128)⟩,⟨Z638,(R (R u27 Z1367 27) u59 59),(R u123 Z2212 123),Z3546⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3813,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z825 u112 112),Z1751,Z2655⟩,⟨⟨Z344,Z3951,Z344,Z344⟩,Z1069,(R u34 Z1906 34),Z2921⟩,⟨⟨(R u27 Z522 27),(R (R Z4137 u48 48) u112 112),(R u27 Z522 27),(R u27 Z522 27)⟩,Z1224,Z2096,Z3318⟩,⟨Z664,Z1436,(R Z2270 u112 112),Z3613⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3843,(R u65 Z237 65),(R u65 Z237 65)⟩,Z936,Z1791,Z2700⟩,⟨⟨Z387,Z3977,Z387,Z387⟩,(R u82 Z1121 82),Z1958,Z2965⟩,⟨(R Z562 u91 91),(R u27 Z1251 27),(R u34 Z2134 34),Z3384⟩,⟨(R Z718 u94 94),(R Z1470 u61 61),(R (R Z2328 u111 111) u125 125),Z3680⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3739,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z761,(R u63 Z1563 63),(R (R (R Z2511 u17 17) u33 33) u50 50)⟩,⟨⟨Z305,Z3896,Z305,Z305⟩,(R u82 Z998 82),(R u98 Z1839 98),(R (R Z2779 u50 50) u62 62)⟩,⟨⟨(R u1 Z426 1),(R (R Z4070 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1182,Z2017,Z3087⟩,⟨Z620,(R u82 Z1323 82),Z2185,Z3500⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3793,(R u65 Z129 65),(R u65 Z129 65)⟩,Z791,(R (R Z1653 u94 94) u95 95),(R u123 Z2628 123)⟩,⟨⟨Z329,Z3928,Z329,Z329⟩,Z1039,Z1882,(R Z2884 u55 55)⟩,⟨⟨Z489,Z4118,Z489,Z489⟩,Z1208,Z2064,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨Z648,(R u27 Z1398 27),Z2226,Z3572⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3828,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z890 18),Z1764,(R Z2671 u50 50)⟩,⟨⟨Z349,Z3957,Z349,Z349⟩,(R Z1074 u81 81),(R u34 Z1922 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u27 Z529 27),Z4154,(R u27 Z529 27),(R u27 Z529 27)⟩,Z1228,Z2106,Z3323⟩,⟨Z669,Z1440,(R Z2297 u61 61),Z3620⟩⟩,⟨⟨⟨Z249,Z3849,Z249,Z249⟩,Z950,(R Z1796 u97 97),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z396,Z4019,Z396,Z396⟩,Z1132,(R Z1979 u55 55),(R (R Z2991 u50 50) u62 62)⟩,⟨Z574,Z1268,(R u98 Z2151 98),Z3417⟩,⟨(R Z722 u94 94),(R (R Z1494 u94 94) u95 95),(R (R Z2355 u48 48) u62 62),Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3756,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z774 u95 95) u111 111),(R u63 (R u27 Z1572 27) 63),(R (R (R Z2537 u81 81) u97 97) u114 114)⟩,⟨⟨Z309,Z3903,Z309,Z309⟩,(R u82 Z1008 82),Z1852,(R u126 Z2787 126)⟩,⟨⟨(R u65 Z441 65),Z4076,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1187,Z2030,(R Z3094 u59 59)⟩,⟨Z626,(R Z1337 u94 94),(R Z2194 u59 59),Z3521⟩⟩,⟨⟨⟨Z158,Z3800,Z158,Z158⟩,Z806,(R (R Z1657 u95 95) u128 128),(R u123 Z2635 123)⟩,⟨⟨Z333,Z3934,Z333,Z333⟩,(R Z1048 u17 17),Z1892,Z2904⟩,⟨⟨(R Z509 u66 66),Z4122,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1213,Z2074,(R u63 Z3235 63)⟩,⟨Z653,(R u27 Z1402 27),(R Z2249 u48 48),Z3578⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3832,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z910 82),(R Z1769 u33 33),Z2680⟩,⟨⟨Z363,Z3965,Z363,Z363⟩,(R u18 Z1081 18),(R u98 Z1937 98),(R u123 Z2941 123)⟩,⟨⟨Z539,Z4163,Z539,Z539⟩,Z1234,(R Z2115 u97 97),Z3328⟩,⟨Z687,(R Z1444 u91 91),Z2307,Z3637⟩⟩,⟨⟨⟨Z276,Z3861,Z276,Z276⟩,(R (R Z965 u81 81) u91 91),(R u34 Z1802 34),Z2732⟩,⟨⟨Z402,Z4053,Z402,Z402⟩,(R Z1153 u55 55),(R Z1984 u55 55),(R u126 Z3003 126)⟩,⟨Z590,(R (R Z1283 u81 81) u91 91),(R u98 Z2158 98),Z3462⟩,⟨Z726,(R (R Z1498 u94 94) u125 125),(R u126 Z2365 126),Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3773,(R u1 Z104 1),(R u1 Z104 1)⟩,Z778,Z1618,Z2598⟩,⟨⟨Z316,Z3912,Z316,Z316⟩,(R u82 Z1012 82),Z1866,Z2795⟩,⟨⟨(R u65 Z449 65),(R (R Z4105 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1191,Z2044,(R u123 Z3101 123)⟩,⟨Z632,(R u27 Z1355 27),(R u123 Z2204 123),Z3539⟩⟩,⟨⟨⟨Z176,Z3806,Z176,Z176⟩,Z814,(R u98 Z1736 98),Z2647⟩,⟨⟨Z340,Z3940,Z340,Z340⟩,Z1058,(R Z1900 u97 97),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z516,Z4129,Z516,Z516⟩,Z1217,Z2083,(R u63 Z3269 63)⟩,⟨Z658,Z1413,Z2258,Z3594⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3839,(R u65 Z227 65),(R u65 Z227 65)⟩,Z924,Z1781,(R Z2695 u114 114)⟩,⟨⟨Z378,Z3971,Z378,Z378⟩,(R u18 Z1094 18),(R u98 Z1944 98),(R u123 Z2952 123)⟩,⟨Z547,Z1242,(R u34 Z2122 34),Z3337⟩,⟨Z704,Z1453,(R (R Z2323 u111 111) u125 125),Z3649⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3880,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u18 Z972 18),(R u34 Z1815 34),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z406,Z4059,Z406,Z406⟩,Z1158,Z1997,(R u127 (R u123 Z3045 123) 127)⟩,⟨Z612,(R u18 Z1290 18),Z2170,Z3467⟩,⟨Z745,Z1503,(R u63 Z2394 63),Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R u65 Z24 65),(R u65 Z24 65)⟩,Z751,(R Z1525 u62 62),(R u63 Z2402 63)⟩,⟨⟨Z302,Z3885,Z302,Z302⟩,(R u18 Z985 18),(R u98 Z1836 98),Z2756⟩,⟨⟨(R u1 Z421 1),Z4067,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2010 u111 111) u119 119),(R u127 (R u123 Z3061 123) 127)⟩,⟨Z617,(R u18 Z1306 18),Z2179,Z3495⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3789,(R u65 Z126 65),(R u65 Z126 65)⟩,Z785,Z1630,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z322,Z3919,Z322,Z322⟩,Z1032,(R Z1877 u33 33),(R Z2881 u55 55)⟩,⟨⟨Z471,Z4112,Z471,Z471⟩,Z1200,(R Z2059 u112 112),(R u126 Z3220 126)⟩,⟨Z645,Z1394,(R u123 Z2216 123),Z3547⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3817,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z827 u112 112),Z1752,Z2656⟩,⟨⟨Z345,(R (R Z3952 u48 48) u112 112),Z345,Z345⟩,(R Z1070 u81 81),(R u34 Z1910 34),Z2922⟩,⟨⟨(R u27 Z524 27),(R (R Z4138 u48 48) u112 112),(R u27 Z524 27),(R u27 Z524 27)⟩,Z1225,Z2097,Z3319⟩,⟨Z666,Z1437,Z2276,Z3614⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3845,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u27 Z937 27),(R Z1793 u97 97),Z2706⟩,⟨⟨Z388,Z3978,Z388,Z388⟩,(R Z1126 u94 94),Z1965,Z2968⟩,⟨(R Z563 u91 91),Z1254,(R u34 Z2137 34),Z3385⟩,⟨Z719,(R Z1471 u61 61),Z2329,Z3682⟩⟩⟩,⟨⟨⟨⟨Z88,Z3741,Z88,Z88⟩,(R Z771 u95 95),(R u63 (R u27 Z1566 27) 63),(R (R (R Z2512 u17 17) u33 33) u50 50)⟩,⟨⟨Z306,Z3897,Z306,Z306⟩,(R u82 Z999 82),(R u98 Z1840 98),(R u126 Z2781 126)⟩,⟨⟨(R u65 Z434 65),Z4073,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1184,Z2018,Z3091⟩,⟨Z621,(R u82 Z1328 82),Z2188,Z3505⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,(R u65 Z130 65),(R u65 Z130 65)⟩,Z794,(R (R (R Z1654 u94 94) u95 95) u128 128),(R u123 Z2629 123)⟩,⟨⟨Z330,Z3929,Z330,Z330⟩,Z1043,Z1886,Z2897⟩,⟨⟨Z497,Z4119,Z497,Z497⟩,Z1210,Z2065,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨Z650,(R u27 Z1399 27),Z2231,Z3574⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3829,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1765,(R Z2673 u50 50)⟩,⟨⟨Z353,Z3958,Z353,Z353⟩,(R Z1075 u81 81),Z1929,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z530,Z4156,Z530,Z530⟩,Z1229,Z2109,Z3324⟩,⟨Z670,(R Z1441 u91 91),(R Z2299 u61 61),Z3632⟩⟩,⟨⟨⟨Z261,Z3854,Z261,Z261⟩,Z953,(R Z1798 u97 97),(R Z2723 u55 55)⟩,⟨⟨Z399,(R (R Z4025 u48 48) u112 112),Z399,Z399⟩,Z1135,(R Z1981 u55 55),(R u126 Z2992 126)⟩,⟨Z584,Z1271,(R u98 Z2152 98),Z3437⟩,⟨(R Z723 u94 94),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u126 Z2361 126),Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3763,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z775 u95 95) u111 111),(R u63 Z1573 63),(R (R (R Z2538 u81 81) u97 97) u114 114)⟩,⟨⟨Z310,Z3906,Z310,Z310⟩,(R u82 Z1009 82),Z1854,(R u126 Z2788 126)⟩,⟨⟨(R u65 Z443 65),Z4077,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1188,Z2040,(R Z3096 u59 59)⟩,⟨Z628,(R u27 Z1343 27),(R Z2195 u59 59),Z3524⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3801,(R Z164 u2 2),(R Z164 u2 2)⟩,Z808,(R u34 Z1719 34),Z2636⟩,⟨⟨Z334,Z3935,Z334,Z334⟩,Z1051,Z1893,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R Z510 u66 66),(R (R Z4124 u48 48) u112 112),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1214,Z2076,(R u63 Z3236 63)⟩,⟨Z654,(R u27 Z1403 27),Z2252,Z3579⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3833,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1777,Z2690⟩,⟨⟨Z372,Z3966,Z372,Z372⟩,(R u18 Z1083 18),(R u98 Z1938 98),(R u123 Z2942 123)⟩,⟨⟨Z542,Z4165,Z542,Z542⟩,Z1235,(R Z2116 u97 97),Z3331⟩,⟨Z690,(R Z1445 u91 91),Z2309,Z3639⟩⟩,⟨⟨⟨Z277,Z3866,Z277,Z277⟩,(R (R Z967 u81 81) u91 91),(R u34 Z1803 34),Z2733⟩,⟨⟨Z403,Z4054,Z403,Z403⟩,(R Z1154 u55 55),Z1985,(R u126 Z3004 126)⟩,⟨Z594,(R (R Z1285 u81 81) u91 91),(R u98 Z2160 98),Z3463⟩,⟨Z729,(R (R Z1499 u95 95) u125 125),(R u126 Z2374 126),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3774,(R u65 Z115 65),(R u65 Z115 65)⟩,Z779,Z1620,Z2604⟩,⟨⟨Z317,Z3913,Z317,Z317⟩,Z1021,Z1867,(R Z2802 u114 114)⟩,⟨⟨(R u65 Z450 65),Z4108,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1192,Z2047,(R u123 Z3105 123)⟩,⟨Z633,(R (R u27 Z1363 27) u59 59),(R u123 Z2206 123),Z3540⟩⟩,⟨⟨⟨Z184,Z3808,Z184,Z184⟩,Z815,(R u98 Z1739 98),Z2652⟩,⟨⟨Z341,Z3946,Z341,Z341⟩,Z1063,(R Z1901 u97 97),(R Z2911 u128 128)⟩,⟨⟨(R u27 Z518 27),Z4131,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1218,(R Z2089 u33 33),(R u63 Z3271 63)⟩,⟨Z659,Z1414,Z2259,Z3595⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3840,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u27 Z926 27),Z1782,(R Z2696 u114 114)⟩,⟨⟨Z379,(R (R Z3972 u48 48) u112 112),Z379,Z379⟩,(R u82 Z1103 82),(R u98 Z1948 98),(R u123 Z2953 123)⟩,⟨Z551,Z1245,(R u34 Z2125 34),Z3339⟩,⟨Z706,Z1455,(R (R Z2325 u111 111) u125 125),Z3651⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3881,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z974 18),(R u98 Z1826 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u1 Z414 1),Z4060,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1161,(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3049 123) 127)⟩,⟨Z613,(R u18 Z1293 18),Z2171,Z3488⟩,⟨Z747,Z1506,(R u63 Z2396 63),Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3737,(R u65 Z25 65),(R u65 Z25 65)⟩,Z752,(R u63 (R u27 Z1560 27) 63),Z2488⟩,⟨⟨Z303,Z3886,Z303,Z303⟩,Z995,(R u98 Z1837 98),Z2757⟩,⟨⟨(R u1 Z423 1),Z4068,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1180 u95 95) u119 119),Z2011,(R u123 (R Z3068 u91 91) 123)⟩,⟨Z618,(R u82 Z1316 82),Z2181,Z3496⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3791,(R u65 Z127 65),(R u65 Z127 65)⟩,Z788,Z1631,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z323,Z3924,Z323,Z323⟩,Z1037,Z1880,(R Z2882 u55 55)⟩,⟨⟨(R Z484 u2 2),Z4114,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1202,(R Z2061 u112 112),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z646,(R u27 Z1395 27),(R Z2218 u111 111),Z3559⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3823,(R Z193 u66 66),(R Z193 u66 66)⟩,(R Z828 u112 112),Z1754,Z2664⟩,⟨⟨Z346,Z3955,Z346,Z346⟩,(R Z1071 u81 81),(R u34 Z1911 34),Z2932⟩,⟨⟨Z525,(R (R Z4139 u48 48) u112 112),Z525,Z525⟩,Z1226,Z2102,Z3320⟩,⟨Z667,Z1438,Z2281,Z3617⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3847,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z940 u17 17),(R Z1794 u97 97),Z2707⟩,⟨⟨Z391,Z3979,Z391,Z391⟩,Z1129,Z1969,Z2969⟩,⟨(R Z564 u91 91),(R Z1260 u17 17),(R u98 Z2145 98),Z3397⟩,⟨(R Z720 u94 94),(R Z1473 u61 61),Z2336,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3745,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z772 u111 111),(R u63 Z1569 63),(R (R (R Z2513 u17 17) u33 33) u50 50)⟩,⟨⟨Z307,Z3900,Z307,Z307⟩,(R u82 Z1000 82),(R u98 Z1841 98),Z2782⟩,⟨⟨(R u65 Z437 65),Z4074,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1185,Z2021,(R Z3092 u59 59)⟩,⟨Z622,(R u82 Z1329 82),(R Z2191 u59 59),Z3508⟩⟩,⟨⟨⟨Z139,Z3797,Z139,Z139⟩,Z804,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2630⟩,⟨⟨Z331,Z3930,Z331,Z331⟩,(R Z1044 u17 17),Z1887,Z2898⟩,⟨⟨Z498,Z4120,Z498,Z498⟩,Z1211,Z2067,(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨Z651,(R u27 Z1400 27),Z2233,Z3575⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3830,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z906 82),Z1766,Z2678⟩,⟨⟨Z359,Z3959,Z359,Z359⟩,Z1076,(R u98 Z1932 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u27 Z531 27),Z4158,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1230,(R Z2112 u97 97),Z3325⟩,⟨Z671,(R Z1442 u91 91),(R Z2300 u61 61),Z3633⟩⟩,⟨⟨⟨Z262,Z3858,Z262,Z262⟩,Z962,Z1799,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z400,Z4030,Z400,Z400⟩,Z1141,(R Z1982 u55 55),(R u126 Z2997 126)⟩,⟨Z585,Z1280,(R u98 Z2154 98),Z3439⟩,⟨Z724,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2362,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3765,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z776 u95 95) u111 111),Z1606,(R (R (R Z2539 u81 81) u97 97) u114 114)⟩,⟨⟨Z314,Z3908,Z314,Z314⟩,(R u82 Z1010 82),Z1855,(R u126 Z2793 126)⟩,⟨⟨(R u65 Z446 65),Z4103,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1189,Z2041,(R u123 Z3099 123)⟩,⟨Z630,(R u27 Z1344 27),(R Z2196 u59 59),Z3536⟩⟩,⟨⟨⟨Z172,Z3803,Z172,Z172⟩,Z809,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u123 Z2640 123)⟩,⟨⟨Z335,Z3936,Z335,Z335⟩,Z1053,Z1894,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z512,Z4127,Z512,Z512⟩,Z1215,Z2077,(R u63 Z3246 63)⟩,⟨Z656,(R u27 Z1404 27),Z2253,Z3589⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3835,(R u65 Z225 65),(R u65 Z225 65)⟩,Z917,Z1778,Z2691⟩,⟨⟨Z375,Z3969,Z375,Z375⟩,(R u18 Z1087 18),(R u98 Z1942 98),Z2947⟩,⟨Z543,(R u27 Z1236 27),Z2117,Z3333⟩,⟨Z699,Z1447,Z2311,Z3641⟩⟩,⟨⟨⟨Z287,Z3868,Z287,Z287⟩,Z970,(R u34 Z1810 34),Z2736⟩,⟨⟨Z404,Z4055,Z404,Z404⟩,(R Z1155 u55 55),Z1988,(R u126 Z3010 126)⟩,⟨Z597,(R (R Z1287 u81 81) u91 91),(R u98 Z2161 98),Z3464⟩,⟨Z735,Z1501,(R u126 Z2375 126),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3784,(R u65 Z117 65),(R u65 Z117 65)⟩,Z780,Z1623,Z2610⟩,⟨⟨Z318,Z3914,Z318,Z318⟩,Z1023,Z1868,Z2859⟩,⟨⟨(R u65 Z452 65),Z4109,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1196,Z2053,Z3111⟩,⟨Z634,(R (R u27 Z1364 27) u59 59),(R u123 Z2210 123),Z3542⟩⟩,⟨⟨⟨Z185,Z3809,Z185,Z185⟩,Z817,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2653⟩,⟨⟨Z342,Z3949,Z342,Z342⟩,Z1064,(R Z1903 u97 97),Z2912⟩,⟨⟨Z519,(R (R Z4135 u48 48) u112 112),Z519,Z519⟩,Z1222,Z2091,(R u63 Z3273 63)⟩,⟨Z660,Z1432,Z2265,Z3596⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3841,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u27 Z934 27),Z1789,(R Z2697 u114 114)⟩,⟨⟨Z381,Z3975,Z381,Z381⟩,(R u82 Z1109 82),(R u98 Z1950 98),(R u123 Z2954 123)⟩,⟨Z556,(R u27 Z1247 27),(R u34 Z2128 34),Z3341⟩,⟨Z712,Z1464,(R (R Z2326 u111 111) u125 125),Z3665⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3882,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z981 18),(R u98 Z1827 98),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u1 Z415 1),Z4061,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1167,(R Z2006 u111 111),(R u127 (R u123 Z3050 123) 127)⟩,⟨Z614,(R u18 Z1297 18),Z2172,Z3489⟩,⟨Z748,Z1508,(R u63 Z2398 63),Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3738,(R u65 Z28 65),(R u65 Z28 65)⟩,Z755,(R u63 Z1562 63),Z2499⟩,⟨⟨Z304,Z3895,Z304,Z304⟩,(R u82 Z997 82),(R u98 Z1838 98),(R (R Z2778 u50 50) u62 62)⟩,⟨⟨(R u1 Z424 1),Z4069,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1181 u95 95) u119 119),Z2014,Z3071⟩,⟨Z619,(R u82 Z1322 82),Z2183,Z3498⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3792,(R u65 Z128 65),(R u65 Z128 65)⟩,Z789,Z1649,(R u123 Z2622 123)⟩,⟨⟨Z328,Z3925,Z328,Z328⟩,Z1038,Z1881,(R Z2883 u55 55)⟩,⟨⟨Z486,(R (R Z4115 u48 48) u112 112),Z486,Z486⟩,Z1205,(R Z2063 u112 112),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨Z647,(R u27 Z1397 27),Z2223,Z3560⟩⟩,⟨⟨⟨Z194,Z3826,Z194,Z194⟩,(R Z829 u112 112),Z1763,(R Z2670 u50 50)⟩,⟨⟨Z347,Z3956,Z347,Z347⟩,(R Z1072 u81 81),(R u34 Z1916 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u27 Z528 27),Z4153,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1227,Z2103,Z3321⟩,⟨Z668,Z1439,Z2283,Z3619⟩⟩,⟨⟨⟨Z244,Z3848,Z244,Z244⟩,Z949,(R Z1795 u97 97),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z392,Z4018,Z392,Z392⟩,Z1130,Z1971,(R (R Z2990 u50 50) u62 62)⟩,⟨Z565,Z1267,(R u98 Z2148 98),Z3399⟩,⟨(R Z721 u94 94),Z1490,Z2338,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3746,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z773 u95 95) u111 111),(R u63 (R u27 Z1571 27) 63),Z2525⟩,⟨⟨Z308,Z3902,Z308,Z308⟩,(R u82 Z1007 82),Z1850,Z2783⟩,⟨⟨(R u65 Z440 65),Z4075,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1186,Z2027,(R Z3093 u59 59)⟩,⟨Z624,(R u82 Z1334 82),(R Z2193 u59 59),Z3517⟩⟩,⟨⟨⟨Z146,Z3799,Z146,Z146⟩,Z805,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u123 Z2634 123)⟩,⟨⟨Z332,(R (R Z3931 u48 48) u112 112),Z332,Z332⟩,(R Z1046 u17 17),Z1888,Z2901⟩,⟨⟨(R Z507 u66 66),Z4121,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1212,Z2070,(R (R u126 (R Z3229 u94 94) 126) u128 128)⟩,⟨Z652,(R u27 Z1401 27),(R Z2245 u48 48),Z3577⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3831,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z907 82),(R Z1768 u33 33),Z2679⟩,⟨⟨Z362,Z3963,Z362,Z362⟩,(R u18 Z1077 18),(R u98 Z1936 98),(R u123 Z2940 123)⟩,⟨⟨(R u27 Z532 27),Z4160,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1231,(R Z2114 u97 97),Z3327⟩,⟨Z677,(R Z1443 u91 91),(R Z2302 u61 61),Z3635⟩⟩,⟨⟨⟨Z275,Z3860,Z275,Z275⟩,(R (R Z964 u81 81) u91 91),(R u34 Z1801 34),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z401,Z4050,Z401,Z401⟩,(R Z1151 u55 55),(R Z1983 u55 55),(R u126 Z2998 126)⟩,⟨Z588,(R (R Z1282 u81 81) u91 91),(R u98 Z2157 98),Z3460⟩,⟨Z725,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u126 Z2363 126),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3771,(R u1 Z103 1),(R u1 Z103 1)⟩,Z777,Z1617,Z2594⟩,⟨⟨Z315,(R (R Z3909 u48 48) u112 112),Z315,Z315⟩,(R u82 Z1011 82),Z1860,(R u126 Z2794 126)⟩,⟨⟨(R u65 Z447 65),Z4104,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1190,Z2043,(R u123 Z3100 123)⟩,⟨Z631,(R u27 Z1349 27),(R u123 Z2199 123),Z3538⟩⟩,⟨⟨⟨Z175,Z3805,Z175,Z175⟩,Z811,(R u98 Z1735 98),(R Z2643 u119 119)⟩,⟨⟨Z336,Z3938,Z336,Z336⟩,Z1057,Z1898,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u27 Z515 27),Z4128,(R u27 Z515 27),(R u27 Z515 27)⟩,Z1216,Z2080,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z657,Z1412,Z2257,Z3591⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3837,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u27 Z922 27),Z1779,Z2692⟩,⟨⟨Z377,Z3970,Z377,Z377⟩,(R u18 Z1089 18),(R u98 Z1943 98),Z2948⟩,⟨Z545,(R u27 Z1239 27),(R u34 Z2119 34),Z3335⟩,⟨Z701,Z1452,Z2320,Z3644⟩⟩,⟨⟨⟨Z288,Z3875,Z288,Z288⟩,(R u18 Z971 18),(R u34 Z1811 34),Z2745⟩,⟨⟨Z405,(R (R Z4056 u48 48) u112 112),Z405,Z405⟩,Z1156,Z1991,(R Z3015 u114 114)⟩,⟨Z598,Z1288,Z2166,Z3465⟩,⟨Z737,Z1502,(R Z2377 u112 112),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3786,(R u65 Z118 65),(R u65 Z118 65)⟩,Z782,Z1628,(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z319,Z3916,Z319,Z319⟩,Z1025,Z1872,Z2872⟩,⟨⟨Z455,Z4110,Z455,Z455⟩,Z1197,Z2056,Z3112⟩,⟨Z637,(R (R u27 Z1366 27) u59 59),Z2211,Z3543⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3810,(R Z188 u66 66),(R Z188 u66 66)⟩,Z820,Z1746,Z2654⟩,⟨⟨Z343,Z3950,Z343,Z343⟩,Z1065,Z1905,Z2920⟩,⟨⟨(R u27 Z520 27),(R (R Z4136 u48 48) u112 112),(R u27 Z520 27),(R u27 Z520 27)⟩,Z1223,Z2094,Z3317⟩,⟨Z663,Z1433,Z2269,Z3602⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3842,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u27 Z935 27),Z1790,(R Z2699 u114 114)⟩,⟨⟨Z382,Z3976,Z382,Z382⟩,(R u82 Z1115 82),Z1955,(R Z2963 u125 125)⟩,⟨(R Z561 u91 91),(R u27 Z1248 27),(R u34 Z2131 34),Z3352⟩,⟨Z715,(R Z1469 u61 61),(R Z2327 u125 125),Z3671⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3883,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u18 Z982 18),(R u98 Z1828 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u1 Z417 1),Z4062,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1176 u95 95),(R (R Z2008 u111 111) u119 119),(R u127 (R u123 Z3055 123) 127)⟩,⟨Z615,(R u18 Z1299 18),Z2174,Z3491⟩,⟨Z749,Z1512,(R u63 Z2399 63),Z3725⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
