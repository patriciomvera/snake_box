import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2076580 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 126455514972206) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637815465) (lf 14027432139) (lf 3285391)) (node (node (lf 3154370577) (lf 16643981379) (lf 3154370577) (lf 3154370577)) (lf 106114751783085) (lf 66526426882133) (lf 3227973)) (node (lf 84628054252200188107210772) (lf 101717107875993) (lf 7047274567) (lf 3391869)) (node (lf 53328528793617) (lf 869298094524989600) (lf 7583965233) (lf 128653330300956))) (node (node (node (lf 319495) (lf 128655075131446) (lf 319495) (lf 319495)) (lf 6862972516324592599178) (lf 62128917192777) (lf 3375385)) (node (node (lf 7674638256168252833928) (lf 1876058) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 133603213631667) (lf 119311240331416) (lf 3408215)) (node (lf 7969822186296669536392) (lf 1414162721943142426) (lf 66527500754985) (lf 13087408144)) (node (lf 105563922038928) (lf 1646787) (lf 133605831098546) (lf 827422))) (node (node (node (lf 92919001391241) (lf 133053390143546) (lf 92919001391241) (lf 92919001391241)) (lf 12685025453) (lf 133604958691475) (lf 3260709)) (node (node (lf 14161207443) (lf 15436914790) (lf 14161207443) (lf 14161207443)) (lf 1499191) (lf 68725987057693) (lf 3440993)) (node (lf 85232590957988797898440714) (lf 68723570860061) (lf 130307900334283) (lf 95667712540696)) (node (lf 1876137) (lf 1646665) (lf 2039929) (lf 1597475))) (node (node (node (lf 11476770955) (lf 704579) (lf 11476770955) (lf 11476770955)) (lf 96768768688294) (lf 14832804051) (lf 3522871)) (node (node (lf 47830836387863) (lf 15704391786) (lf 47830836387863) (lf 47830836387863)) (lf 35737953558581) (lf 63229100089443) (lf 3424627)) (node (lf 6936696433977169445004) (lf 139101174472877) (lf 130307900154029) (lf 138548666662936)) (node (lf 8486285992611741450374) (lf 1663051) (lf 68727329235005) (lf 16241279011)))) (node (node (node (node (lf 1597575) (lf 136351119769646) (lf 1597575) (lf 1597575)) (lf 1400875) (lf 14832771277) (lf 3449251)) (node (node (lf 1187857) (lf 737366) (lf 1187857) (lf 1187857)) (lf 106114751783057) (lf 53332287348761) (lf 3162439)) (node (lf 119307280507029) (lf 136902151184553) (lf 6912794663) (lf 3539325)) (node (lf 53328528777233) (lf 106115221553312) (lf 64329148424243) (lf 138548935098396))) (node (node (node (lf 4765048839) (lf 138550679928886) (lf 4765048839) (lf 4765048839)) (lf 3288703019) (lf 14027432081) (lf 3244315)) (node (node (lf 3422724115) (lf 16241279066) (lf 3422724115) (lf 3422724115)) (lf 1089973376620322978) (lf 1558296054712647706) (lf 3293529)) (node (lf 17044376608787) (lf 102816351084699) (lf 136904835915977) (lf 9664503824)) (node (lf 417827) (lf 1745097) (lf 68727597867093) (lf 917534))) (node (node (node (lf 900812294652502150) (lf 13087801408) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906349229) (lf 1744981) (lf 3309863)) (node (node (lf 7748434236364146507923) (lf 1876080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396146674501730326) (lf 139103053717661) (lf 3162467)) (node (lf 102265051635858) (lf 68723839311917) (lf 129758144512202) (lf 10201096216)) (node (lf 56628540203047) (lf 7047094345) (lf 1693419988130136120) (lf 1335382))) (node (node (node (lf 13624500363) (lf 786499) (lf 13624500363) (lf 13624500363)) (lf 11745444006) (lf 16443449557) (lf 3506491)) (node (node (lf 47832446984211) (lf 16241279088) (lf 47832446984211) (lf 47832446984211)) (lf 66524816023607) (lf 8929260084949279064226) (lf 3309941)) (node (lf 8117414155484147122316) (lf 1135012671898730668) (lf 925803) (lf 95667980976156)) (node (lf 3825541159) (lf 1053954476615417994) (lf 1711436585126035516) (lf 16912449571)))) (node (node (node (node (lf 1335443) (lf 12214362166) (lf 1335443) (lf 1335443)) (lf 129204361732267) (lf 15906480269) (lf 3260681)) (node (node (lf 114910844559501) (lf 15435874390) (lf 114910844559501) (lf 114910844559501)) (lf 797232803100295312) (lf 66526963769429) (lf 3162443)) (node (lf 119307817394325) (lf 1116998273120780456) (lf 127558852821190) (lf 9663922192)) (node (lf 53330676293649) (lf 680003) (lf 1666395090623021106) (lf 12214255646))) (node (node (node (lf 13355901063) (lf 12482953274) (lf 13355901063) (lf 13355901063)) (lf 3288702989) (lf 50033618231379) (lf 3522845)) (node (node (lf 3422773267) (lf 1876064) (lf 3422773267) (lf 3422773267)) (lf 4094074931) (lf 53332555817045) (lf 3490139)) (node (lf 50029725442067) (lf 102816283967642) (lf 1117020815994978472) (lf 9664593936)) (node (lf 1466531) (lf 1876181) (lf 112434676557187076642734132) (lf 11677319203))) (node (node (node (lf 5033271307) (lf 12885729344) (lf 5033271307) (lf 5033271307)) (lf 3288719399) (lf 5704933397) (lf 3162419)) (node (node (lf 86321931657363) (lf 16644874360) (lf 86321931657363) (lf 86321931657363)) (lf 101717107859607) (lf 138553297830044) (lf 3309929)) (node (lf 51131384569883) (lf 95509714816837451367415836) (lf 129207784521898) (lf 10201333784)) (node (lf 127005338443943) (lf 14564270279) (lf 136905641238713) (lf 1335392))) (node (node (node (lf 95117487743115) (lf 15435874371) (lf 95117487743115) (lf 95117487743115)) (lf 35737416622097) (lf 16443416725) (lf 3375425)) (node (node (lf 47832446984199) (lf 138554706460786) (lf 47832446984199) (lf 47832446984199)) (lf 66524816023605) (lf 893029) (lf 3408249)) (node (lf 18144022470681) (lf 35738222010417) (lf 876591) (lf 10469531676)) (node (lf 7046897705) (lf 7315497035) (lf 139104597278908) (lf 105564793733166)))) (node (node (node (node (lf 73735) (lf 12214599734) (lf 73735) (lf 73735)) (lf 102816082649227) (lf 13960298694) (lf 3244303)) (node (node (lf 936836693155217544) (lf 16643981398) (lf 936836693155217544) (lf 936836693155217544)) (lf 63225610002451) (lf 103972048106303450790821912) (lf 3293521)) (node (lf 119309428007049) (lf 1531963) (lf 127558852591782) (lf 100065222246416)) (node (lf 106113677861009) (lf 1728707) (lf 133605898215603) (lf 1597470))) (node (node (node (lf 9740205152083120300038) (lf 15369453626) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11879686315) (lf 50033618214931) (lf 3490079)) (node (node (lf 12013707411) (lf 16241279072) (lf 12013707411) (lf 12013707411)) (lf 7852204085) (lf 68725718605901) (lf 3342685)) (node (lf 50029859659795) (lf 35738222026781) (lf 59930565173323) (lf 85772107743256)) (node (lf 10773348927599370633250) (lf 15503794375) (lf 139104933028053) (lf 12482723875))) (node (node (node (lf 2885902347) (lf 12885819456) (lf 2885902347) (lf 2885902347)) (lf 385067) (lf 7852499029) (lf 3359031)) (node (node (lf 1237015) (lf 15435956326) (lf 1237015) (lf 1237015)) (lf 828762948696850582) (lf 1585320401323098144) (lf 3285391)) (node (lf 103914654638235) (lf 103916399599773) (lf 68727060930605) (lf 128653061865496)) (node (lf 127005875364007) (lf 14027399305) (lf 136905573990584) (lf 15704342563))) (node (node (node (lf 918828891648401546) (lf 917571) (lf 918828891648401546) (lf 918828891648401546)) (lf 62126769446957) (lf 1540279456911376406) (lf 3522881)) (node (lf 100065759912082) (lf 66524279021593) (lf 1941733) (lf 3539321)) (node (lf 18144022437905) (lf 1441187618644951072) (lf 7584194641) (lf 10469769244)) (node (lf 11342766217) (lf 5436448781) (lf 3187075) (lf 11677679662))))) (node (node (node (node (node (lf 1138823) (lf 128654538260526) (lf 1138823) (lf 1138823)) (lf 12416524425) (lf 14832738507) (lf 3293443)) (node (node (lf 3154370571) (lf 16644595832) (lf 3154370571) (lf 3154370571)) (lf 97318524526737) (lf 48934106603545) (lf 3260741)) (node (lf 84628054252200188107210760) (lf 136901614297257) (lf 7047274535) (lf 3416479)) (node (lf 53330676293663) (lf 106115490054320) (lf 62129722695729) (lf 10469900316))) (node (node (node (lf 581639) (lf 12214730806) (lf 581639) (lf 581639)) (lf 8633859947400709554314) (lf 53331750363153) (lf 3424537)) (node (node (lf 1204243) (lf 15435874394) (lf 1204243) (lf 1204243)) (lf 133602945163411) (lf 51133398278171) (lf 3424599)) (node (lf 7969822190145161576584) (lf 103916399648939) (lf 66528037642313) (lf 9664380944)) (node (lf 1335331) (lf 1679555) (lf 2007157) (lf 1875998))) (node (node (node (lf 110511187435657) (lf 136351925076026) (lf 110511187435657) (lf 110511187435657)) (lf 11879686285) (lf 133055135768770) (lf 3309861)) (node (node (lf 12013756563) (lf 15704342629) (lf 12013756563) (lf 12013756563)) (lf 11437233557518980268054) (lf 68725718556701) (lf 3490145)) (node (lf 102814874558611) (lf 35738221977629) (lf 130307900334251) (lf 100065759117336)) (node (lf 1876141) (lf 5436416071) (lf 66528305946681) (lf 1335363))) (node (node (node (lf 13624254603) (lf 1597526) (lf 13624254603) (lf 13624254603)) (lf 96768768688294) (lf 16443416787) (lf 3359035)) (node (node (lf 47832447000599) (lf 133056611369066) (lf 47832447000599) (lf 47832447000599)) (lf 66524279136309) (lf 106993846205060452603936802) (lf 3506547)) (node (lf 8117288054694580748428) (lf 139101174472861) (lf 139104127393965) (lf 10469228572)) (node (lf 8486322021408760414342) (lf 12175328511995280900106) (lf 1711436585663037532) (lf 16241680498)))) (node (node (node (node (lf 1204363) (lf 138550143057966) (lf 1204363) (lf 1204363)) (lf 90068884478223274941366282) (lf 15906513101) (lf 3514795)) (node (node (lf 5435957261) (lf 786518) (lf 5435957261) (lf 5435957261)) (lf 106114751766673) (lf 66526426882121) (lf 3211591)) (node (lf 101715631349911) (lf 136902151184537) (lf 128108608643271) (lf 3383707)) (node (lf 53330676293661) (lf 1597507) (lf 1666395641519816786) (lf 286750))) (node (node (node (lf 10134560903) (lf 105565599039546) (lf 10134560903) (lf 10134560903)) (lf 4094009387) (lf 14027399313) (lf 3326235)) (node (node (lf 5570207763) (lf 16643981402) (lf 5570207763) (lf 5570207763)) (lf 1089971177395601554) (lf 1558296054712582170) (lf 3359067)) (node (lf 17044376608779) (lf 103366643826858) (lf 136904835915945) (lf 15369109520)) (node (lf 811043) (lf 1876169) (lf 68727597867061) (lf 16241279006))) (node (node (node (lf 1138699) (lf 12885606464) (lf 1138699) (lf 1138699)) (lf 15906218125) (lf 5973385299) (lf 3244331)) (node (node (lf 15944596496403) (lf 16241279077) (lf 15944596496403) (lf 15944596496403)) (lf 1396146124410372118) (lf 139103053652125) (lf 3309923)) (node (lf 102265051635850) (lf 68723839311901) (lf 129758144512170) (lf 13087473688)) (node (lf 88859811084653856798556166) (lf 5436416009) (lf 1693419987324829752) (lf 737315))) (node (node (node (lf 909820593553113227) (lf 1597536) (lf 909820593553113227) (lf 909820593553113227)) (lf 1450033) (lf 14564368533) (lf 3522875)) (node (node (lf 30238650327047) (lf 16643981424) (lf 30238650327047) (lf 30238650327047)) (lf 66524279136297) (lf 8929278099347788546210) (lf 3342709)) (node (lf 8117414157133615890572) (lf 1135011022429847708) (lf 925799) (lf 100066027552796)) (node (lf 3825606697) (lf 1679437) (lf 139104664527037) (lf 16912769148)))) (node (node (node (node (lf 1597587) (lf 13087719478) (lf 1597587) (lf 1597587)) (lf 102815948431499) (lf 1712331) (lf 3293449)) (node (node (lf 97317584773257) (lf 15704342614) (lf 97317584773257) (lf 97317584773257)) (lf 864788446778294416) (lf 53332287332377) (lf 3260747)) (node (lf 101715094446217) (lf 1116998273120780440) (lf 127558852821158) (lf 9663963152)) (node (lf 88521223381137) (lf 811075) (lf 134706483716307) (lf 12482723870))) (node (node (node (lf 13356032135) (lf 12482986042) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 63227757764691) (lf 3359007)) (node (node (lf 5570256915) (lf 15435874400) (lf 5570256915) (lf 5570256915)) (lf 7852171315) (lf 53332555817037) (lf 3539291)) (node (lf 50029725442059) (lf 1548349) (lf 1925227) (lf 133050571571216)) (node (lf 1859747) (lf 1026937276964864194) (lf 139104933028083) (lf 11678277678))) (node (node (node (lf 221195) (lf 15369502784) (lf 221195) (lf 221195)) (lf 3288719399) (lf 6241853525) (lf 3277107)) (node (node (lf 117108525703317) (lf 16912449637) (lf 117108525703317) (lf 117108525703317)) (lf 100617327796375) (lf 53332555800657) (lf 3359083)) (node (lf 85837127663781805736280084) (lf 106115557187757) (lf 1941613) (lf 10201374744)) (node (lf 100616656707719) (lf 15638012103) (lf 136905641107641) (lf 1335397))) (node (node (node (lf 112710479093899) (lf 15436636262) (lf 112710479093899) (lf 112710479093899)) (lf 62126769446959) (lf 48934106587159) (lf 3408193)) (node (node (lf 100615582834835) (lf 138555109113976) (lf 100615582834835) (lf 100615582834835)) (lf 35737953443865) (lf 958565) (lf 3424633)) (node (lf 18144022470673) (lf 1441187618913452080) (lf 843823) (lf 13087506460)) (node (lf 7046766601) (lf 5167996941) (lf 139104060407996) (lf 11677491246)))) (node (node (node (node (lf 2617319431) (lf 12214640694) (lf 2617319431) (lf 2617319431)) (lf 129205167055019) (lf 1712209) (lf 3375377)) (node (node (lf 936845489248239752) (lf 16912449622) (lf 936845489248239752) (lf 936845489248239752)) (lf 92487031301390908245950482) (lf 136903762026649) (lf 3162451)) (node (lf 6789122479188201341064) (lf 1414163272303001642) (lf 127008761233574) (lf 102264245534736)) (node (lf 88521156264080) (lf 1859779) (lf 134156727894226) (lf 704542))) (node (node (node (lf 9740205152083657170950) (lf 126456320278586) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12684992683) (lf 63227757748243) (lf 3522847)) (node (node (lf 14161191059) (lf 16643981408) (lf 14161191059) (lf 14161191059)) (lf 4094074901) (lf 68725718605853) (lf 3318163)) (node (lf 32437673615371) (lf 68723839311931) (lf 7181459531) (lf 10200793112)) (node (lf 1384611) (lf 13490512007) (lf 1117027414004498644) (lf 12483584058))) (node (node (node (lf 5033385995) (lf 133053792796736) (lf 5033385995) (lf 5033385995)) (lf 385063) (lf 6241820693) (lf 3408183)) (node (node (lf 17044108140563) (lf 133056342933606) (lf 17044108140563) (lf 17044108140563)) (lf 101167352037526) (lf 1585320401323032608) (lf 3309935)) (node (lf 121506840682651) (lf 139100906021037) (lf 110016382146554406048989228) (lf 10201464856)) (node (lf 127005338427527) (lf 15638143177) (lf 136904768684216) (lf 15704809578))) (node (node (node (lf 918828892453707914) (lf 1597552) (lf 918828892453707914) (lf 918828892453707914)) (lf 35737416572945) (lf 1540278906820018198) (lf 3547567)) (node (lf 100065759912070) (lf 106115288719529) (lf 2007269) (lf 3187075)) (node (lf 35736342749209) (lf 106115557171377) (lf 7584194609) (lf 10469810204)) (node (lf 15637749927) (lf 7315628109) (lf 3195139) (lf 11677728814))))) (node (node (node (node (node (lf 1204359) (lf 11677859886) (lf 1204359) (lf 1204359)) (lf 15637881001) (lf 15906480331) (lf 3326211)) (node (node (lf 3154370567) (lf 16912449603) (lf 3154370567) (lf 3154370567)) (lf 106114751783081) (lf 53332287348809) (lf 3293509)) (node (lf 84628054252200188107194376) (lf 136901614297241) (lf 6913024071) (lf 3441021)) (node (lf 35736342732825) (lf 106115490054304) (lf 62129454063665) (lf 133051376877596))) (node (node (node (lf 2617434119) (lf 133053121708086) (lf 2617434119) (lf 2617434119)) (lf 8633913990596238000266) (lf 62128917192721) (lf 3490073)) (node (node (lf 1543675923) (lf 15704342618) (lf 1543675923) (lf 1543675923)) (lf 133603213598867) (lf 51133398212635) (lf 3490135)) (node (lf 7969822190145161560200) (lf 103916399648923) (lf 66528037642281) (lf 9664413712)) (node (lf 319523) (lf 1745091) (lf 68727597867123) (lf 15435874334))) (node (node (node (lf 110512261177481) (lf 138550948364346) (lf 110512261177481) (lf 110512261177481)) (lf 15906250925) (lf 116562394103954) (lf 3326245)) (node (node (lf 14161240211) (lf 15705350250) (lf 14161240211) (lf 14161240211)) (lf 1396146674501828646) (lf 105181121517887267174711324) (lf 3514795)) (node (lf 102814874558603) (lf 68723839311925) (lf 130307900137643) (lf 102264782405656)) (node (lf 125355869667490) (lf 7047028807) (lf 1693419988130267224) (lf 1597603))) (node (node (node (lf 11476885643) (lf 737347) (lf 11476885643) (lf 11476885643)) (lf 11812593834) (lf 14295916693) (lf 3391803)) (node (node (lf 30238650327059) (lf 136355146301546) (lf 30238650327059) (lf 30238650327059)) (lf 35737953558569) (lf 133606435250403) (lf 3539315)) (node (lf 8117414157133615939732) (lf 139100905906333) (lf 1067481769849749676) (lf 10469269532)) (node (lf 1384489) (lf 15772262603) (lf 1711436585663037500) (lf 16643981347)))) (node (node (node (node (lf 1335435) (lf 102266795671606) (lf 1335435) (lf 1335435)) (lf 102816082665643) (lf 14027432077) (lf 3547567)) (node (node (lf 5436219409) (lf 827478) (lf 5436219409) (lf 5436219409)) (lf 106114751733905) (lf 48934106505241) (lf 3293511)) (node (lf 119307817394327) (lf 136901614182553) (lf 128108608643239) (lf 83572547584016)) (node (lf 53328528744465) (lf 581699) (lf 1666395641519816754) (lf 1335326))) (node (node (node (lf 11208302727) (lf 12482797626) (lf 11208302727) (lf 11208302727)) (lf 7315234859) (lf 114912656949392) (lf 3391773)) (node (node (lf 1812127763) (lf 16912449626) (lf 1812127763) (lf 1812127763)) (lf 1089973376418857106) (lf 1558295504352788506) (lf 3391835)) (node (lf 32437673631771) (lf 103366643826842) (lf 136904835670185) (lf 126453501706256)) (node (lf 1368227) (lf 1745101) (lf 112434528969722038816768052) (lf 16643981342))) (node (node (node (lf 106507) (lf 12885639232) (lf 106507) (lf 106507)) (lf 1433647) (lf 6241820755) (lf 3309867)) (node (node (lf 10182981059645284720658) (lf 16242221170) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 101717107957927) (lf 121510263619740) (lf 3342691)) (node (lf 102264984453258) (lf 68723570810909) (lf 1062978719843958954) (lf 10201251864)) (node (lf 100617059377319) (lf 7047159881) (lf 13872496542763149099064) (lf 1335386))) (node (node (node (lf 9887797121270329483274) (lf 1597541) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 35737416622125) (lf 16443482325) (lf 3277117)) (node (node (lf 47830836371463) (lf 16912449648) (lf 47830836371463) (lf 47830836371463)) (lf 66524279136281) (lf 827491) (lf 3252619)) (node (lf 1288047087694594070) (lf 1135012671898615964) (lf 925743) (lf 102265050841116)) (node (lf 3288670217) (lf 5436448843) (lf 139104597410012) (lf 100067235512366)))) (node (node (node (node (lf 873787397950750854) (lf 12214517814) (lf 873787397950750854) (lf 873787397950750854)) (lf 129205167038635) (lf 1712327) (lf 3244301)) (node (node (lf 114910844690577) (lf 917590) (lf 114910844690577) (lf 114910844690577)) (lf 1466419) (lf 66526963769417) (lf 3342667)) (node (lf 101715631349897) (lf 1116994424628641944) (lf 1044962122311188646) (lf 10939924496)) (node (lf 106113677893785) (lf 1630403) (lf 134706483716275) (lf 12885426206))) (node (node (node (lf 891803995751907463) (lf 12483035194) (lf 891803995751907463) (lf 891803995751907463)) (lf 7315365933) (lf 63228026200147) (lf 3408159)) (node (node (lf 5570453523) (lf 15704342624) (lf 5570453523) (lf 5570453523)) (lf 4094107701) (lf 68725987057755) (lf 3244381)) (node (lf 50031738724379) (lf 35738222026805) (lf 7315742819) (lf 136349106503696)) (node (lf 368681) (lf 1630279) (lf 136905641320661) (lf 12214255651))) (node (node (node (lf 352267) (lf 126456722931776) (lf 352267) (lf 352267)) (lf 401455) (lf 7852466261) (lf 3309875)) (node (node (lf 116558434312338) (lf 16913309820) (lf 116558434312338) (lf 116558434312338)) (lf 101167352135846) (lf 53332555800609) (lf 3244397)) (node (lf 85837127663781805736280076) (lf 106115557187741) (lf 68727060930667) (lf 15369175064)) (node (lf 127005875314855) (lf 14564335817) (lf 136905574121688) (lf 15435874339))) (node (node (node (lf 95118293082253) (lf 15704342595) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688721) (lf 1540279456911474758) (lf 3440961)) (node (lf 100615582834823) (lf 66524816023593) (lf 1876195) (lf 3449251)) (node (lf 35736342749213) (lf 1441187618913452064) (lf 1648379043383132206) (lf 10469687324)) (node (lf 11879653543) (lf 6241787981) (lf 1139544861982818492) (lf 13087653934)))) (node (node (node (node (lf 4764803079) (lf 15369420854) (lf 4764803079) (lf 4764803079)) (lf 129204361715851) (lf 62128917192781) (lf 3178773)) (node (node (lf 936845490254913676) (lf 786522) (lf 936845490254913676) (lf 936845490254913676)) (lf 92487031319405306755432466) (lf 136903761928345) (lf 3342675)) (node (lf 7969714099905612644488) (lf 1414163272303001626) (lf 1908841) (lf 105562780467216)) (node (lf 105563922071704) (lf 630857) (lf 134156727894194) (lf 737310))) (node (node (node (lf 84122371432583) (lf 128655343566906) (lf 84122371432583) (lf 84122371432583)) (lf 11611234445) (lf 102157552558725185994768402) (lf 3178789)) (node (node (lf 10403111059) (lf 16912449632) (lf 10403111059) (lf 10403111059)) (lf 7852236853) (lf 68725987057749) (lf 3375457)) (node (lf 50029859659787) (lf 68723570860085) (lf 7181262891) (lf 10200834072)) (node (lf 1417379) (lf 15503777927) (lf 1135041812513980628) (lf 12885426211))) (node (node (node (lf 5033517067) (lf 136352327729216) (lf 5033517067) (lf 5033517067)) (lf 97318524510375) (lf 7852433429) (lf 3424567)) (node (node (lf 17044108140551) (lf 136354877866086) (lf 17044108140551) (lf 17044108140551)) (lf 100617260679318) (lf 1585320401054597152) (lf 3359091)) (node (lf 121508719763613) (lf 139100906021021) (lf 139104127639757) (lf 133051108442136)) (node (lf 127005875298439) (lf 14564270217) (lf 2072701) (lf 917539))) (node (node (node (lf 2080514059) (lf 16241279043) (lf 2080514059) (lf 2080514059)) (lf 62126769446953) (lf 1777753) (lf 3178821)) (node (lf 100065692762246) (lf 106115288719513) (lf 1892455) (lf 3219847)) (node (lf 53328528793625) (lf 106115557171361) (lf 7584161873) (lf 15369207836)) (node (lf 12416589993) (lf 6241755149) (lf 3227907) (lf 11677769774))))) (node (node (node (node (node (lf 1335431) (lf 133052584837166) (lf 1335431) (lf 1335431)) (lf 15637749897) (lf 13758980237) (lf 3350935)) (node (node (lf 1215997189231296518) (lf 16913031292) (lf 1215997189231296518) (lf 1215997189231296518)) (lf 97318524493969) (lf 66526963769431) (lf 3342661)) (node (lf 88520954929301) (lf 106115288604825) (lf 6913024039) (lf 3506557)) (node (lf 53328528777241) (lf 106115489988768) (lf 1990771) (lf 136349911810076))) (node (node (node (lf 4764917767) (lf 136351656640566) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 12396716465226405969936) (lf 3522841)) (node (node (lf 1812111379) (lf 917594) (lf 1812111379) (lf 1812111379)) (lf 837769598262853778) (lf 1558296054712647754) (lf 3539287)) (node (lf 1269787) (lf 103916399583387) (lf 108807456308923179341512744) (lf 9664462864)) (node (lf 352291) (lf 1679561) (lf 66528306159701) (lf 15704342558))) (node (node (node (lf 900812294115631238) (lf 12885450816) (lf 900812294115631238) (lf 900812294115631238)) (lf 12684992653) (lf 133055068520594) (lf 3162407)) (node (node (lf 14161436819) (lf 917605) (lf 14161436819) (lf 14161436819)) (lf 1396146674501828630) (lf 105181121531399715324264476) (lf 3539297)) (node (lf 85772310036618) (lf 35738221912093) (lf 129207851638955) (lf 105563317338136)) (node (lf 1368103) (lf 5973352521) (lf 1693419988130267192) (lf 704547))) (node (node (node (lf 13624369291) (lf 1597530) (lf 13624369291) (lf 13624369291)) (lf 11812593830) (lf 14832836821) (lf 3440955)) (node (node (lf 47830836371475) (lf 138554169589866) (lf 47830836371475) (lf 47830836371475)) (lf 35737953558553) (lf 8634112179769926238370) (lf 3277173)) (node (lf 8117414157133615939724) (lf 864795044787617948) (lf 1135037413527748780) (lf 10940022812)) (node (lf 3288670247) (lf 15772246155) (lf 1711436585662906428) (lf 16644333688)))) (node (node (node (node (lf 1597579) (lf 105565330604086) (lf 1597579) (lf 1597579)) (lf 96218878664843) (lf 15906611405) (lf 3383707)) (node (node (lf 82209907429036952849055752) (lf 1876054) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 864788446912544936) (lf 66526426882073) (lf 3342663)) (node (lf 101715631349909) (lf 864792845495894168) (lf 127008828350631) (lf 85771570872336)) (node (lf 53330676293657) (lf 614467) (lf 1666395641519685682) (lf 11677319198))) (node (node (node (lf 11208417415) (lf 13087752250) (lf 11208417415) (lf 11208417415)) (lf 4094042157) (lf 1728595) (lf 3490077)) (node (node (lf 5570224147) (lf 827488) (lf 5570224147) (lf 5570224147)) (lf 3825639475) (lf 1810525) (lf 3440987)) (node (lf 50029859676187) (lf 103366643761306) (lf 1049465172316979368) (lf 128652524994576)) (node (lf 1400995) (lf 1876173) (lf 112434676543674628493180980) (lf 16912449566))) (node (node (node (lf 2885787659) (lf 12885688384) (lf 2885787659) (lf 2885787659)) (lf 3288719403) (lf 7852433491) (lf 3326251)) (node (node (lf 10182981059645553156114) (lf 16643981413) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 101717107957911) (lf 138553297895580) (lf 3211625)) (node (lf 1286173) (lf 68723570745373) (lf 129758144315562) (lf 10201284632)) (node (lf 96218610196615) (lf 7047028745) (lf 136905641238745) (lf 786467))) (node (node (node (lf 86321394720907) (lf 1876163) (lf 86321394720907) (lf 86321394720907)) (lf 35737416622121) (lf 14832803989) (lf 3350935)) (node (node (lf 47832447049751) (lf 136355683172466) (lf 47832447049751) (lf 47832447049751)) (lf 35737953542169) (lf 860261) (lf 3375481)) (node (lf 1318945) (lf 1581121) (lf 876647) (lf 105563585773596)) (node (lf 7046832169) (lf 6241755211) (lf 139104597409980) (lf 102266258800686)))) (node (node (node (node (lf 1105927) (lf 12214550582) (lf 1105927) (lf 1105927)) (lf 129204227498123) (lf 1663175) (lf 3211535)) (node (node (lf 792721505079361672) (lf 16241279062) (lf 792721505079361672) (lf 792721505079361672)) (lf 63225878470707) (lf 66526963769369) (lf 3211601)) (node (lf 119309428072601) (lf 1116998273120665752) (lf 1044962122311188646) (lf 95667175669776)) (node (lf 106113677893777) (lf 1663171) (lf 134706483585203) (lf 548894))) (node (node (node (lf 22541666230281) (lf 12483076154) (lf 22541666230281) (lf 22541666230281)) (lf 7315234829) (lf 63228026216531) (lf 3440927)) (node (node (lf 10403094675) (lf 917600) (lf 10403094675) (lf 10403094675)) (lf 3825639445) (lf 53332555816989) (lf 3277149)) (node (lf 32437673615379) (lf 35738222026797) (lf 7315742795) (lf 138548129792016)) (node (lf 434221) (lf 12027736542807803314182) (lf 139104664576213) (lf 12215148598))) (node (node (node (lf 614411) (lf 128655746220096) (lf 614411) (lf 614411)) (lf 3154468903) (lf 5973385237) (lf 3326259)) (node (node (lf 116558702747794) (lf 128658296356966) (lf 116558702747794) (lf 116558702747794)) (lf 101167352135830) (lf 1585320401323098192) (lf 3309933)) (node (lf 88521223397525) (lf 139101174472891) (lf 68727060930637) (lf 126454038577176)) (node (lf 100617059360903) (lf 15638077641) (lf 136905574121656) (lf 15436374118))) (node (node (node (lf 112710479126669) (lf 15705071722) (lf 112710479126669) (lf 112710479126669)) (lf 35737416605713) (lf 1540279456911474710) (lf 3506497)) (node (lf 83573018345606) (lf 66524816023577) (lf 1908965) (lf 3506553)) (node (lf 53328528793629) (lf 1441187618913386528) (lf 7584194665) (lf 10469720092)) (node (lf 12416524455) (lf 7315529805) (lf 3162371) (lf 11677646894)))) (node (node (node (node (lf 188423) (lf 126456051843126) (lf 188423) (lf 188423)) (lf 129205167022219) (lf 53331750395921) (lf 3277077)) (node (node (lf 936845490254913672) (lf 827482) (lf 936845490254913672) (lf 936845490254913672)) (lf 102816619585683) (lf 136354006204616) (lf 3359063)) (node (lf 7969822190145161576596) (lf 1414163272302936090) (lf 66527500755017) (lf 9664225296)) (node (lf 105563922071696) (lf 11953940565911115726914) (lf 134156727763122) (lf 786462))) (node (node (node (lf 92919001325703) (lf 12483166266) (lf 92919001325703) (lf 92919001325703)) (lf 15906218155) (lf 102158438020455122562727954) (lf 3227941)) (node (node (lf 12013723795) (lf 15435874405) (lf 12013723795) (lf 12013723795)) (lf 7852171285) (lf 68725987057741) (lf 3408225)) (node (lf 50031738740763) (lf 68723570860077) (lf 13355929156955920744490) (lf 10939990040)) (node (lf 1417385) (lf 1035937878814244998) (lf 1135043461982748884) (lf 12886237248))) (node (node (node (lf 10403029131) (lf 138551351017536) (lf 10403029131) (lf 10403029131)) (lf 96768768688294) (lf 14564368595) (lf 3506487)) (node (node (lf 30238650343447) (lf 138553901154406) (lf 30238650343447) (lf 30238650343447)) (lf 1515577) (lf 1859683) (lf 3391859)) (node (lf 121508719730829) (lf 106115557073053) (lf 139104127639725) (lf 136349643374616)) (node (lf 6715398561535624495238) (lf 15638012041) (lf 68727329366077) (lf 1335408))) (node (node (node (lf 2080514055) (lf 16241942642) (lf 2080514055) (lf 2080514055)) (lf 62126769446929) (lf 53332287348821) (lf 3195205)) (node (lf 1253401) (lf 136902151184567) (lf 7047274595) (lf 3375485)) (node (lf 35736342749201) (lf 106115557105825) (lf 7584161841) (lf 126454307012636)) (node (lf 11879653513) (lf 7315496973) (lf 3260675) (lf 15369355310))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9d613a827f0fe1 0x9d438b82730e39 0x23d61ea83b284eb 0x23de46c856d1001) (w 0x23e62b585731009 0x1c2c31948f791ee 0x5b447dc6710c67 0x23fe385867091fb)) (q (w 0x23ac45b84970eb5 0x240e09f816c9203 0x22ac3d688430306 0x19e63068678920b) (w 0x1bca483c1270659 0x242e33a89098dea 0x18ec2e4860d0df1 0x243e2728510921b))) (q (q (w 0x1bcc488c6f50d81 0x24562e484dd1227 0x1af248bc18309b9 0x1c2c37749198c66) (w 0x247638586bc9237 0x1af4331c70b0cc5 0x2364212872c923f 0x1ea421287109243)) (q (w 0x1a1435d86429247 0x249e1cf89258372 0x152248dc91b0cb1 0xb5a494c3970736) (w 0x7ec298492b85be 0x100620088f4925b 0x10ae214842b0765 0x18ea497c9130b91)))) (q (q (q (w 0x86c134463b8c1a 0x3d40eb82da9263 0x24d613983789267 0x24de45384b70f05) (w 0x1e0a49cc0ef1205 0x86c3c9493b8672 0x3cc16b493d8f1e 0x250606c82d6927f)) (q (w 0x250e212818d09b9 0x25162b4856f11b1 0x251e0c1817f0e4d 0x25260d882a50029) (w 0x18f4328c6fb0ca1 0xb124a5c1b90536 0xcec1b9494d85d2 0x241e199890686e7))) (q (q (w 0x253e11d823f0bdd 0xc6c4a8c6630ce1 0x254e0c1833b06ea 0x167a4aac1d90a25) (w 0x1c0c35f49578b66 0xd7419649598e02 0x218c3e4801492b7 0x257e30786fe92bb)) (q (w 0x1b0a4b0c3010235 0x259633b89638d8a 0x182432e496789b6 0x25a648c84da8cbb) (w 0x25ae38087030ce5 0x1af44b6c70b0d55 0x25c6305866892df 0x18d4332c7030cc9))))) (q (q (q (q (w 0x25c64b886b092e7 0x1f3643387cd0029 0x219e4198143028a 0xdda4bac96d0dfd) (w 0x221c00a497792ce 0x1efc00a49798fd6 0x21ac00a47bf9092 0x1eec00a47d18fa2)) (q (w 0x9041b547bb905e 0xe1a417c3850712 0x21261b085f3048a 0x9824bdc3070389) (w 0x25941bb497d83b2 0x52c005814892ff 0x52e38586588293 0xdda4c0c90b0b91))) (q (q (w 0x52c33849838cf2 0x261e14a831c930b 0xb244c4c60b0cbd 0x13ec2f6498b8c72) (w 0x1bd4351498d89f2 0x11e44c8c637131f 0x2656385869e9327 0x197431b49978dde)) (q (w 0x18e44c482ca9333 0x267605e80fc9337 0x1ede40987b70029 0xe1a4cfc20f04c9) (w 0x268e1b089a18502 0x212c40a82e91131 0x269e0ec82dc934b 0x206440a8487104d)))) (q (q (q (w 0x26ae4ca86bc9353 0x18e24d6c7030e01 0x7ec0e2460b8c16 0x213c17488ba8c73) (w 0xa040e249af9032 0x26c646a87eb1016 0x190414e86010ca5 0x26c4142880a8c03)) (q (w 0x223c3e481c49363 0x26ce33e839e8f93 0x26d60d781b10655 0x26de27c84fb0bdd) (w 0x7124bdc9b512f6 0x23b23f5c8d50fd6 0x26c64d889b58ada 0x26e62b685730a4d))) (q (q (w 0x181e0dc86070c89 0xade1cf82b71249 0x9a2322c21904d1 0x2496106832b059a) (w 0xcaa4ddc5b30bb1 0x26f61a983830472 0x17642ed84fb0c71 0x13ec2ce4639835a)) (q (w 0xcaa4e0c4f5137f 0x271619689c380ca 0x271e3fd82190fa1 0x153a4e4c21b04c1) (w 0x199432d49cb8436 0x273e2d9859c939b 0x99a4e8c4e50a95 0x1c0c35649d383b2)))))) (q (q (q (q (q (w 0x12a44ebc6a113ab 0x276e27285a093b3 0x17524eec4370951 0xe541df49df8b66) (w 0x21cc2b5887a93c3 0x1ea42b487a693c7 0x279e0ec826893cb 0x27a619d83390f11)) (q (w 0x27ae41d83390efd 0x27b63c283391081 0x27be3b4834b1015 0x27c61ca839b0a35) (w 0x27ce3d987f50029 0x27d63bc812f1139 0x27de27a84fb0b35 0x15324fcc21904c9))) (q (q (w 0x15361f282110ac2 0x23820f0c1ad03c1 0x99a4fdc56f0ad6 0x175a4fec1cd050a) (w 0xb5a4ffc4f709f6 0x2012500c0f3053e 0x200a501c8e10ae2 0x200e501856d0ad2)) (q (w 0x280e3fb84871011 0x28163fd85711169 0x1de445e84bb1139 0x8ec124854e940f) (w 0xea41d6842c9413 0x1b4e38586d29417 0xde2506c1bf0629 0x9ac1334a0f84e2)))) (q (q (q (w 0x284e04087fa9423 0x1b72370c6f50dc1 0x25ac1ba4a158e16 0x1c0c32d4a178bce) (w 0xcaa50dc6df1433 0x257c36e4a1d852a 0x179c30487048dbb 0x26b437846098de6)) (q (w 0x1c1610682648de7 0xdd44afc9510639 0x288637d85f6943f 0x288e0dc80010c7a) (w 0x17222d3c5a70b91 0x16943d64a25892e 0x28a6199832c944f 0x35a36fc7030dbd))) (q (q (w 0xf740234a2b88d6 0x289e51387ae945b 0x17de2fc85f70001 0x17e63078659058d) (w 0x183e164891b0b95 0x9a413382390449 0x6b40d78268844b 0xba43af4225844a)) (q (w 0x254418f4a2f85ce 0x28c61b5838292a3 0xc82519c2e71019 0x18343354a35852e) (w 0x19ae2d285e68c1b 0x13a2512c2ed1449 0x1bfa274c1b309ea 0x13042f14a378cc6))))) (q (q (q (q (w 0x19403385509473 0x28f617483789477 0x28fe0e3820904d1 0x992520c46d0999) (w 0xccc2f84a438436 0x27341624a458b46 0x291e1748794939b 0x1e7c524c0810e4d)) (q (w 0x12bc2d185f09497 0x293e1228264949b 0x8ec528c24104c9 0x29560fa826494a7) (w 0x1a6a52bc2970639 0x172234dc67d0df6 0x1bec3484a598b46 0x296e28e85ca8d23))) (q (q (w 0x1cc252ec3570be1 0x9cc52fc80504e2 0x9d452f4a61849a 0x298e0e382c894bf) (w 0x2172532c5550bd1 0x119c1d94a6785da 0x29ae032826494d3 0x1ab2536c24106cd)) (q (w 0x6fc18b4a199432 0x29c62de85d494df 0x14ba539c48f0b91 0x29d62ea85d9040a) (w 0x9a253bc2010bb5 0x77c2894a79843a 0xb5c0fb81e094f7 0x1cfc00a4a7d85ba)))) (q (q (q (w 0x288433e473f8e96 0x5233ec39f0002 0x7f418a41bb8376 0xb72510c387070a) (w 0xa841984a7f8542 0x2a0e1a9832e9503 0x2a161c482410709 0x139a543c4690bd9)) (q (w 0x1141d944e789ea 0x25fc26c40458382 0x133c1d684d092ff 0x134621284dc899f) (w 0x1362544c46d0b35 0x8142ec4a8b8912 0x20438c4a8d8baa 0x18040dc4a8f8fda))) (q (q (w 0x2a464c884768c03 0x5b4549c91909b1 0x2a5e070816c952b 0x168254cc341063d) (w 0x1c0c31a4a9b8542 0xdc17c8102953b 0x12a450c82c6806f 0xc7a50cc437052e)) (q (w 0x4b454b8a9f92e6 0x2a8e12485ec9543 0x2a342f682490389 0x2a9e1a58374954b) (w 0x13724c0c98106e9 0xe12554c4791356 0x2a743564aab832a 0x4fc25589030d5b))))))) (q (q (q (q (q (q (w 0x10e4218867c953b 0x5410781c4955b 0x1372557c1db03a2 0x4b40b64ab19232) (w 0x38424489929567 0x12d42554ab5952e 0x295652a8268956f 0x2ae6254896f09b1)) (q (w 0x1ac42c586c50dc5 0x181433786949577 0x167255ec00107c6 0x16d42984abf8542) (w 0x2b0e1f385509583 0x26243524ac589ca 0xb1a563c2c71313 0x26641634ac9852a))) (q (q (w 0x1362566c16d1597 0xb2a351c6a31222 0x2ac40b649118a12 0x264e4c9816c9563) (w 0x87c5404acf81de 0x85c2db856695a3 0x1ffc2728ac50b36 0x1da2562c8f7075a)) (q (w 0x179425d833302d2 0x8fc1104ad38bc6 0x2b562d085511292 0x2b1456a84e511ed) (w 0x2ada56ac7b30fea 0x12d409f85e312ea 0x1fbc3fc878f0ff6 0x168c2db89491016)))) (q (q (q (w 0xf842a0859b0b42 0x154c3fa8ac515aa 0x2b561ae8768958b 0x74c56bc30105b5) (w 0x2b6e1aa8aaa95b3 0x2aaa343c687073d 0xcc2894add86c6 0x159c0df8ac10a22)) (q (w 0xeb4272859b0b6e 0x2b063ff8ac511ee 0xb1c26c891d0cb1 0x24764ac85e28cb3) (w 0x2522562c6c50d49 0x2c1104adf843e 0x19e45534ae1854e 0x19ec3304ae38d8e))) (q (q (w 0x2b9618285d88cc3 0x1e3a573c3410639 0x1c042f44ae981de 0x1c1c2f44aeb8e06) (w 0xb2a361c6c30d8a 0xc416d4aed8cc2 0xc0c2ed4aef8066 0xefe1df841895e3)) (q (w 0xb5416b802f03c1 0x75456f8ae095e7 0x14ac28885130066 0x16842a881c50b7e) (w 0x158447b84e50b36 0x2b041d984050aba 0x2b063fa87ff0f66 0x1fc2570c0ef02d9))))) (q (q (q (q (w 0x2bd60b78183070e 0x16bc34286bb0dd1 0x263c23b4af7873e 0x144c0fb85da95f3) (w 0x15840e24afb8a56 0x176457ec4630766 0x144a57fc4e515f6 0x2a942f84b0183aa)) (q (w 0x16cc1d9845f08c2 0x28438b4aa58aba 0x135c26c842502de 0x178c38087030d7e) (w 0x1a041cf4701896a 0x139457d8afc8d03 0x1fd4560847d11ee 0x1c02581c7b30ffe))) (q (q (w 0x104428981f903ea 0x2bf41d9852b0816 0x13942a985a308c6 0x2b04552880b11ee) (w 0x1c063d987ff0fea 0x1af426c8af50f1d 0xf8425386ab0e16 0x91411f82490aa2)) (q (w 0x31c22283ad0ace 0x139421787010b3a 0x202c25a880511ee 0x1ffc3fa8ac1154a) (w 0x2ba416347018f66 0x1d0432f83050fda 0x1fdc35884890d8a 0x8fc2a883e1094e)))) (q (q (q (w 0x167416f8295038a 0x11f45818afb15fe 0x139421784b50e02 0x2b04552880b11ee) (w 0x1fec3d987ff0fea 0xf9c00a47018ff2 0x154428885130066 0x2a960df823f0a62)) (q (w 0x146a574c3bd0a35 0x2b4a496c511125a 0x2ec405859d0b46 0x103c20880c5018e) (w 0x1ffc1d984450aba 0x139456085530fea 0x4fc18f40bb91ee 0x154456f82090fde))) (q (q (w 0x1fd420b83bd0f1e 0x159c2f8833309ca 0x118c2308aa50b3a 0x19a405d83ad0882) (w 0x1a9438586c50dfe 0x1fdc50184750d3e 0x2b0421787f50f66 0x1394380892d076a)) (q (w 0x1fec3fc87ff11ee 0x1a7e2d985ec8177 0x176c352c1fb0a5d 0x1c2e2d185e68e03) (w 0x12aa552c3b50831 0x1a141cf4ac1827e 0x2b4e2df859a8d0b 0x1fba57ec9130b89)))))) (q (q (q (q (q (w 0x2b5609f812f15aa 0x1fc234dc69b073d 0x1b143584aff86ee 0x1aae47f86aa8d63) (w 0xc7247fc0ef058d 0x2b8c26c491f923e 0x2c0e199838295c7 0xa8c0df853114f5)) (q (w 0xef44a480150442 0x16842cd85b5125a 0x1fd43ff87b300d2 0x29ee1f283b28f67) (w 0x15243fa87ff0f66 0x2ec47b89d109ca 0xb5c01782d48f67 0x2c1e17f85d8960b))) (q (q (w 0x35a274c39b09d1 0x6cc2734b098172 0xab60d882ac89cf 0x11120efc1ad03bd) (w 0x13ec2dd44458732 0x16f627d85bc8b77 0xaaa275c1b309d5 0x6bc11042ab8362)) (q (w 0x88e0d782228443 0x111a221c3990885 0x6b40f144478732 0xaa60d882a883c7) (w 0x16fa153c1b1054d 0xe5c1f445bf89f6 0x159627c856487d3 0x14ba200c3970801)))) (q (q (q (w 0x13dc298452f89ee 0x159e27c85668a63 0x82a52fc36f14bd 0x13bc293420b834e) (w 0x16be27985ae8a4f 0x16c21f1c38f07c5 0x13cc2d645b189e6 0xa760d4829c8b5b)) (q (w 0x156a14dc1a90535 0xe4421f455b89e2 0x10f61c8843c887f 0xeda0e5c1a50395) (w 0x6ac27143b7871a 0x26e627789b889c7 0x252a56cc0f515b1 0x6bc557494b8352))) (q (q (w 0x2af61c78abc955f 0x240a556c3911559 0x180c0004b0b82f2 0x181630280008c07) (w 0x22fdc5fb0001 0x17fc00045fd8bfa 0x17fe31e81b88003 0x6e231ec63f0371)) (q (w 0x190c0dc463f8c82 0x190633f839e8373 0x15d21cfc683073d 0x1c0c31645758db6) (w 0x188e37a86228c5b 0x18ba312c6c50c49 0x19ec313462f8d8a 0x18c633d86308c4f))))) (q (q (q (q (w 0x1a22321c6fb0d91 0x1bec323467b8df6 0x17ee37e85fa8c8f 0x17f2320c6fd0c81) (w 0x1bb431e45fd8dda 0x19fe37686808c7b 0x1a4a308c6d90c21 0x1b6400046818db2)) (q (w 0x18fe36c863e8003 0x184a1cfc6d9073d 0x1aec34646138d76 0x1a2635d86988d07) (w 0x180a346c6bb0d51 0x1aec34246038d76 0x18ae337862a8d0b 0x195a327c66f0c9d))) (q (q (w 0x19bc30246578cde 0x6b60d680148c0b 0x520d9c1b30029 0x6bc00a41a38346) (w 0x6c60d88014835f 0x520dec1bd0029 0x1f4c00a466f8f86 0x1a663c680148d27)) (q (w 0x52354c7d70029 0x1f7c00a46bb8fc6 0x1b263b380148d8b 0x5236cc7e70029) (w 0x1c5400a46db8fb6 0x1e00381c4802b 0x712006c00d0389 0x1f140e240118022)))) (q (q (q (w 0x13b41c984e2838b 0x1bb61cd84e689c7 0x6ca275c4f509d5 0x1f040d141b38736) (w 0xe2e1c5866e8347 0x712337c86d0d25 0x1e6434c41c590de 0x1a6643986a88d27)) (q (w 0x1b12354c87f0d75 0x1dcc36446bb90f6 0x1b2644186d88d8b 0x5236cc8770db5) (w 0xd5c4bd40158e42 0x1bd60b88aa08db7 0x1a1237dc17d1569 0xc72240c48b0902))) (q (q (w 0x4d457346fd8cca 0x3400381b08e07 0x1c8609f8a968e2b 0x249a3b3c33906e9) (w 0x88a28fc51f0a42 0xdac1c2452180ca 0x1e3630186548ee7 0x1f062e4899708ed)) (q (w 0x18d23e1c4810371 0x24242e546fd8dfa 0x1f4e0978ae08f8b 0x16823ebc4611511) (w 0x15923edc59d08c6 0x18123efc5f10492 0xd2430347e381ce 0x17a44ba84aa8fcf)))))))) (q (q (q (q (q (q (q (w 0x21b61a084bb026a 0x111243bc35f070d 0x77416d487f818e 0x2a26135837692f7) (w 0x242e1bc890b0b95 0x34008800713e5 0x2ad6217859e9543 0x24aa573c12f152d)) (q (w 0x123c57c492b852a 0xd5c2f94af98c6e 0x2c0e16f8b02961b 0x2c3e2d183331301) (w 0x1f02588c9750951 0x1ab425447c181c6 0x2c4658885e69627 0x129c2c585390bc5))) (q (q (w 0x16242544539935a 0x2c5e2f38703162b 0x2b3258cc8fb06e9 0xd742f84b1b852e) (w 0x154411f8566963b 0x2be60708af8963f 0x2502590c0e308ed 0xbb43e04b23852a)) (q (w 0x182630485c88f83 0x1722592c0e108ed 0x19e43778375148a 0x1b5a593c6a7132a) (w 0x8d4594c55b0d0a 0x2cb6282858a9657 0x2cbe16385890b91 0x249a598c3f11579)))) (q (q (q (w 0xa422abc5590aae 0x15661c483850482 0x2a342f6855f1541 0x5b2599c7ff0b72) (w 0x1f7c2f64b35824e 0x49c57047df8b72 0x2ce62d185d8966f 0x2c5a59dc5e705be)) (q (w 0x12a258bc4bb026a 0xcb259ec12f0976 0x129a59fc127052a 0x16ec2f64abb9576) (w 0x2a863ff8aa09683 0x149a5a1c18b12fd 0x132c1d94b4583e2 0x10bc2534b478992))) (q (q (w 0x2d2e1f084a69693 0x1ecc272842f0a92 0x2b5e0ea8ad6969b 0xdd2543c467150d) (w 0x26b42f14b4f831e 0x1b5636a855a96a3 0x2d4e093842f0951 0x1fc25aac3630fe1)) (q (w 0x13945694b5786f2 0x2d6e272854896b3 0x17142e582b90b5d 0x2d760ea82da8b5f) (w 0x2aac3a080e10f1d 0x2d8617a81b896bf 0x2d162e28b450b91 0x2a825b1c197070d))))) (q (q (q (q (w 0x1ad42624b65851a 0x2d421e4b678cfe 0xdda21ec58d0b16 0x2da61a485e50466) (w 0x179c5b5c95909b1 0x2dbe4b284d896db 0xea43d94b7186ea 0x10f25acc7ff16b2)) (q (w 0xc0416b443d8d36 0x8fc1d385668d37 0x13945ad85510176 0x146c1e9851296e7) (w 0xcc41ad822287a7 0x2d0e19c8b4296eb 0xcba4b4c96902d9 0x2de610f8b77828a))) (q (q (w 0x2dcc5ac83e11691 0x152410a85669693 0x8541974b7b8aa2 0xb525bfc35316fb) (w 0x192c1054b818542 0xbfc1c1464b8c7a 0x1b0e36184da9707 0x144c288803303bd)) (q (w 0x2e1615682dc8067 0x14425c3c47d0bb1 0x126c1d94b898a52 0xd7c5b24b8b893a) (w 0x2d961858aab0712 0x23d25c6c30b0711 0x1762204c4670812 0x28242f948f58b7a)))) (q (q (q (w 0xc2c2ed4b8f8abe 0x2e4e19d83749723 0x17ca5cac33b06ed 0xaaa5cbc55f06b6) (w 0xcac5ccc32f0186 0x5f40708aa89737 0xea41eb8a70973b 0x2e7e14f82dc94e3)) (q (w 0x2e862af83650be5 0x162c55084df15f5 0x14ac5784ba38b46 0x2e9e0208122974b) (w 0x25fa5d4c3651541 0x2e843b44bab8676 0xca5d6c4af096e 0x2ea43b44baf95f6))) (q (q (w 0x2ec625784b70be2 0x25ea5d9c0df02d9 0xa84196497b81ea 0x2ede03a8096976b) (w 0x16725dcc2410655 0xe0a43fc59b10fe 0xa845794bbb86a6 0x2c5e1a08b16977b)) (q (w 0xeda5dfc2010a5d 0x181455e868f073a 0x9c02d80ad815a 0x11dc23a84a70952) (w 0x2f0611f8220873b 0x29d25e1c1e7124d 0x13245994bc58b72 0x2f161d48bc49667)))))) (q (q (q (q (q (w 0x1a464d9869107c5 0x16c25e3c4e90a91 0x2f262c585910566 0x2d5a5e5c5b90765) (w 0x168c2ec82df0616 0x2d5e2bc85810bc6 0x2f225e6c55f0bdd 0x1b9c3658bc989c6)) (q (w 0x2b25e7c39f0d0a 0x16c23a8477004e 0x64c03a8160815b 0x2a843f889ef01a6) (w 0xccc2ec8a8d0616 0x10b42f185e90b46 0x1d041f583f10766 0x121423f84890d22))) (q (q (w 0x12a4093805b015a 0x26544b689ad094e 0x1ffc3fa86bd0d7e 0x1fec3d887f30ffa) (w 0x16e40584fd086e 0x2eba4f7c4891641 0xeca590c5db060a 0x9c1db47df8fbe)) (q (w 0x178a013c47708ea 0x15de2d285c50aee 0x2f1a1cec4370739 0x15da5d7c3e109fa) (w 0x1afc36089ad1212 0x15fc1bc457789ae 0x244c26c457f8b96 0x1a2e320868a9227)))) (q (q (q (w 0x181a5e3c3a90999 0x171213cc27904fa 0x15e42be85e30de6 0xb1a2bbc5a50aee) (w 0x2ebc25346f38b12 0x26542998437073a 0x2d543b44baf92da 0x2d3605d8b4c97a3)) (q (w 0xeca4a5c2af1295 0x65c1c24bd38882 0x2f5e17f838497ab 0x2f6634286e90b59) (w 0x2d325edc40314d1 0x2d3628e890f0772 0x1eca5eec51d0a31 0x129c487842f0a52))) (q (q (w 0x2f8631d890297bf 0xaf615e845517b1 0x178a22ac5b50b35 0x127a15ec5e9057a) (w 0xcc25f1c3a7075a 0xed423c4be5854a 0x26544b6839c97cf 0x136a1cec4d90d7a)) (q (w 0x1afc37f8b5796ae 0x1acc4ea896d0cf2 0x8fc5504be9894e 0x106428585510a92) (w 0xf845d283050bb6 0x280c244874117d2 0x14cc27e839d08fa 0x1fdc21b87f30f62))))) (q (q (q (q (w 0x1b045ab4beb8ff2 0x1a844c78679135a 0x2a9423d4b578d4e 0x2fac3f680ef16ae) (w 0x12243a08be907c2 0x13f41ce847d1406 0x10dc3c787b10fe6 0x2a9629987f70ff2)) (q (w 0x16a5abc13d0d21 0x11f450184db14e2 0x15ac552839d0836 0x1ec43f987ff11ee) (w 0x201c40587f90ff6 0x16e29988050fee 0x29c64048a030aed 0x1da202dc05b1005))) (q (q (w 0x1d0438b87f116ca 0x5f40c0818302ee 0x2014538805b02de 0x201c405878f0ff6) (w 0xf8420b8bde80b7 0x1af44b688f716e6 0x1eca538c7f909b2 0xf842948be9085e)) (q (w 0x202c2728b731642 0x12243a088f7100a 0x1fe43fb8a7108fa 0x25b45a44a719006) (w 0x1af44018aa591ee 0x1fe45388a0309b2 0x12a41f68b5694e3 0x29c43fd4b21894e)))) (q (q (q (w 0x2d2447b4a7180b6 0x10bc5ac88f69693 0x1a844ea8b4896af 0xccc2bc85e89693) (w 0x3bc3f682fd16be 0x135c5ab8b4908ee 0x202c55286bd0dfe 0x60c3f8817d0e82)) (q (w 0x2a9640281770ed2 0x2bd4146828b1541 0x60c3f881810e2e 0x280c552880295eb) (w 0x1c5c3f8876916ca 0x6040c181770e82 0x16c538816f02fa 0x1fe43c787f70ff6))) (q (q (w 0x29c62b5839c80b7 0xecc5d185290ba9 0xfac1978b33042a 0x4bc5e787ef0ed2) (w 0x15ac0938ad5027e 0x25b450a84a911ee 0x1fcc3fe87ff0fea 0x14cc2e088050bba)) (q (w 0x1b842b58bce8fdf 0x136c20e8b210d5e 0x121423f87ef0d7a 0x1ff42998a7108fa) (w 0x10dc2ee87b10fe6 0x29c23f7c5c1100a 0x200c29987ef1406 0x1fdc3d887f3100a))))))) (q (q (q (q (q (q (w 0x13645d786bc8fdf 0x2b5634286e8954b 0x1fe43c787ef100d 0x2ae405684a68fdf) (w 0x15ac272859b085e 0x25b44ca853311ee 0x16cc056c4d90d7a 0x2c8640287b10fe6)) (q (w 0x23dc2d18b4d0b89 0x20143d887f3015a 0x1b0448486bd12da 0x1fdc590880909b2) (w 0x1332056c7ef0ff2 0x27445d483e5178a 0x253c2f7869f0a9e 0x16cc5468aa10abe))) (q (q (w 0x1ffc056847d1406 0x200c3fd805b0fde 0x5dc5e88af4815b 0x1e3c02d80ad0306) (w 0x121c26e405b8ff6 0x1ec60ee8ae8815b 0x1fbe0ee83bd0a31 0x1fec40584b50ff1)) (q (w 0x7d428c4b2180b6 0x152c1f382209667 0x2bf426e4b498a92 0x9a57ec4210a46) (w 0x2bfa5a6c9b30cf6 0x168c2f8833306c6 0x2d5e56286e295ff 0x163a5accbcf169a)))) (q (q (q (w 0xa545d88b5f8b46 0xc1416d82d703aa 0x38407787410fda 0x265450a847701b2) (w 0x2d6421084dd0d7a 0x17743f987fd0b82 0x14cc21b84b10966 0x2d745d84b6589fa)) (q (w 0x1fb42e585a305be 0x36407783c515fa 0x242423b8475169a 0x1ff435e86c1132a) (w 0x13f425884b30fe6 0x162c2c08afe95fb 0x1a8427186790dbe 0x26cc5a686430d4e))) (q (q (w 0x202457e84dd0842 0x1ff4402878f16ca 0x12c425984af0fe6 0x1fec02d84b70ed2) (w 0x1fe440387f7086e 0x23dc27e8b210a66 0xc342ed4aff9006 0x2a825b2c52b16bb)) (q (w 0x16c5b28803175a 0x12243a088f70ff6 0x1fdc57f847d1406 0x1d0659087fb0ff2) (w 0x2a8257fc3b91711 0xee41e9851103f6 0x2ea3d9c4e50f66 0x2dce272869f15fe))))) (q (q (q (q (w 0x1bbc2d7857d09b9 0x263c4ca86e90d82 0x13742108b4d0d0a 0x2dcc217880915fa) (w 0x1fcc3fe84fd0f66 0x12cc2c385dd095e 0x1d044028bad0962 0x23dc3fd805b1642)) (q (w 0x1ece3fc87f70f1e 0x200a3fec07d0bed 0x2a345d847b38f66 0x1fe423e8a030b66) (w 0x1ecc02d8b210e82 0xeb42b247418ff6 0x202620d8ab08f67 0x2bd257ec43708ed))) (q (q (w 0x1da43c7818316aa 0x2c8402d87f9096e 0x11d202dc7fb0e82 0x16944c04741886e) (w 0x2c864a4832c95eb 0x2d3625389d708f5 0x176a5aac971063d 0x9142f74b738612)) (q (w 0x2e8e5898ae09713 0x175c5d4c4690b79 0x13040c48b6c975b 0x2ec6272859c975f) (w 0x12a25e2c40700f1 0x13944964bcf826a 0xbc06081ac925b 0x99c0ed84e697a3)))) (q (q (q (w 0xd743b544e78436 0x2f7e25a84b71052 0x153a5d5c4b51755 0x8641974be9843a) (w 0xfe422b82b697d7 0x5540a981eb0462 0x115e2608ae2856f 0x25fa571c59f1049)) (q (w 0x209a5f6c34b0982 0x86c1984bef85ee 0x2fce13f882297e3 0x2e525fac065035d) (w 0x15425fbc4b512ce 0xa241334bf989ca 0xc7c104826497f7 0x17dc30e80cc97fb))) (q (q (w 0x2ffe4b184d0819b 0x149629185250aad 0x2b8e2d185a515c5 0x300624b82f716e1) (w 0x300e09b813b0c09 0x3016178834506e9 0xd141ba82b90bcd 0x9b413785fe8573)) (q (w 0xcec4a88b94980f 0x4e409e860292a3 0x203c1b1876a9813 0x2d0a605c18302ee) (w 0xbbc1ba4b43896e 0x9bc0dc42ef866a 0x15ac411426f84da 0x1eda607c81f181b)))))) (q (q (q (q (q (w 0x304640e8011001a 0x2d62609c4b5102d 0x10dc25884b30b82 0x150440a88171682) (w 0x12bc40d88110832 0x20a42b488210ad6 0x20844878511104a 0x208c2b58569103e)) (q (w 0xf041d4847d1826 0x2d061ea83d107b6 0x203c3f68289013d 0x6040c1856d0e32) (w 0x205c552882302de 0x10642a08791102a 0x1ed4408890f104a 0x2d041ee83d508fa))) (q (q (w 0x207c1e883db0a22 0x20842b48822954b 0x20646068aa51683 0x2d6625b8ab8954b) (w 0x166a609c0071821 0x21fa60ac46908be 0x13944968c150b9e 0xf9420c4c17921e)) (q (w 0x151452a8c129833 0x20a43b58a871742 0x119c40e84b5096e 0x4641c44c1b902e) (w 0x1c643a18289013e 0x60c0c0817d101e 0x106460d8a7102de 0x20443c88819102a)))) (q (q (q (w 0x15b43f685330f6a 0x209460c83b3102e 0x11f42b5881f182e 0x2d04409881d154a) (w 0x86c19741199046 0x305e2b6882294e3 0x13a42a84c198fda 0x30762728c149837)) (q (w 0x7ec0ed823f1821 0x144428d85490aa2 0x1b1c4c1880e9823 0x99426e826b0512) (w 0x17c42a183331816 0x102420d847d150e 0x260e2348813103a 0x302e26b896f0951))) (q (q (w 0x12d441489830859 0x2a9409f8c111816 0x209421b83ad0836 0x104c606881f183a) (w 0x11f408c87911032 0x260c2b34c0b902a 0x9942a8842d0506 0x302c406821b1396)) (q (w 0xeb440c8791154a 0x260e60c81190826 0x39c21b8abd0959 0x1fc5ad8815104a) (w 0x2034481813f00fa 0x1af44e5863b12da 0x134440f87ed0d8e 0x1c642b5856d0302))))) (q (q (q (q (w 0xfac20584291046 0x207440983b30802 0x464552847d0f6a 0x20644c187910a66) (w 0x111208ccb41102e 0x143c134440188be 0x8742a881190a1f 0x15ac2b4881f1042)) (q (w 0x78c13449839046 0x105c4c14c0b94aa 0x135a4c1cc190232 0x17d441444d7896a) (w 0xccc25784b50b46 0x1b7c18f84a90b16 0x1a9c350860d13aa 0x206409f8741086e))) (q (q (w 0x2094104880d102e 0x2d6c2a789cb09be 0x1e4440a83b50a92 0x143e2a1850e9823) (w 0x27663a0843713b1 0x173c28981d10021 0x12d44ec882510fe 0x205c40c8be3027e)) (q (w 0xeb41da847d103a 0x4641de87b7102a 0x154410d880d1306 0x15842ae88290a1e) (w 0x1fb41f287911822 0x11f460788230ada 0x26ac48b450f8232 0x129c1f08c1097c7)))) (q (q (q (w 0x275421b8819096a 0x11f440b87410d42 0x2a1c4148119076a 0x2074552850f0766) (w 0x20946078c191026 0x3b402b8abc9823 0x12b40b680a30972 0x49c0b787b713b2)) (q (w 0x207c0b4816b077a 0x159c2b5824b0492 0x177459e876b1046 0x119c29989830f6a) (w 0x1a9c31d843708d6 0x205c3a086a113aa 0x2074552850f0766 0xed4412847d1026))) (q (q (w 0x12e640a8c110232 0x1adc4818183098d 0xf8c55e868101da 0x12b418f83ef00ba) (w 0x2034407813f13b2 0x1ed40a7835d06c6 0x1a9c306863b086e 0x20a43a086a113aa)) (q (w 0x12dc40c46818666 0x1a043b5812f13b2 0x207c1de87b70146 0x20a42f888230ad6) (w 0xed423e88150972 0x112429989830232 0xecc40b846908ce 0x204c40e8aa50a1e))))))))) (q (q (q (q (q (q (q (q (w 0x303a08cc791104a 0x2a941d98119183a 0x2d042878813103a 0x13644b784a68233) (w 0x12b44eb84748893 0x143e56a85ae8973 0xe222d7c81d1825 0x25be1468681860e)) (q (w 0xcb243bc28b10ed 0x139458f4983854a 0x7441304aa596b6 0x2c7e1a985ae95ab) (w 0x304619780c30655 0x1d8a609c3070b5d 0xa5c2c64c1f8312 0x162c50d82c89843))) (q (q (w 0x17542ed85a305be 0x14740e3860e9847 0x992612c5110a36 0x9041b64c27847e) (w 0x30ae05f81b09853 0x892616c2a70b41 0x76416d4c2f83ae 0x6bc0d682689863)) (q (w 0x146c0fd81de9867 0x273418e4c358a22 0x15445e08548939b 0x30de1ed85189783) (w 0x17bc61cc40f0999 0x16741928c3b8be2 0x30fe14b858e987b 0xb12620c9ff11a1)))) (q (q (q (w 0x13b45114c43852e 0x18540364c458726 0x92c0354c478bfa 0x9242b34c49847e) (w 0x2dd65ba832c9897 0x18262d284970c11 0x17ca61bc3b9186d 0x32c0a94c4d8ac6)) (q (w 0x16cc43f40cb8262 0x17ba627cc150263 0x13dc38a855f06b6 0x313c54685d5054e) (w 0x16742cd8399018e 0x10142a84c4f8b66 0x305443f44058a96 0x314e077847698a3))) (q (q (w 0x213c3ca81810e39 0x315e2b588c098ab 0x130426c4c599192 0x225457087a898b7) (w 0x15b442c4c5d9046 0x31744cc82c498bf 0x5ac0b7856d1046 0x146c0a380bb038e)) (q (w 0x19c0d883bd04ca 0xb7c14a832f024e 0x91412582490aa2 0x11943eb8a750a96) (w 0x1c5410a84050766 0x31c2ec82a7151a 0x175427b83990b3a 0x21fa05dc59b18a2))))) (q (q (q (q (w 0xcba05dc0bb0752 0x2666202854b1896 0x29d6399828910b5 0x233400680070d51) (w 0xa1414080069897 0xa14140871498bb 0x3400387ba98c3 0x6b413047bb9072)) (q (w 0x7140068007035e 0x319621b8ab898c7 0x6ba3ddc0110f75 0x446314c67838a) (w 0x31a63d1870518c7 0x1a4a635c1d704d1 0x443d18007001a 0x11b42dd4c6d8f46))) (q (q (w 0x31c62f98c6f8bde 0x1c639c0110f7d 0x31d6429820d0432 0x214c003800d18e5) (w 0x16743ed85be98e7 0x244e48985c898ef 0xcb263cca53065d 0xc4263dc3310476)) (q (w 0xd263ec1f7059a 0x139428d4c7f877a 0x320e27285129903 0x32160fe81f704c1) (w 0xd6c2af8c6f172d 0x321e1da851a98df 0x1112644c35b1735 0x8441124c8b88c2)))) (q (q (q (w 0x157c2a54c8d84d2 0x31e2648c211191f 0x7dc1334c79841a 0x1e2264ac1fd1927) (w 0x1db264bc4b5096e 0x22b264cc835096e 0x326e64b87770982 0x327639b85a50e65)) (q (w 0x2bf264fc5b30bdd 0x28ac08d46a38d46 0x103c2b24a2b8246 0x328e0e782669943) (w 0x31b2652c1db04d1 0xbc4984ca79946 0x2ad62d18ab49953 0x3212503cc9b140d))) (q (q (w 0xc241c44cab8436 0x144a48c76995b 0x17c2657c00b0026 0x99a650c5ef1942) (w 0x329c0d74cb183b6 0x9943cc820d0432 0x32ce0178266994f 0x1e3a528ca510655)) (q (w 0x7740eb87a50ae6 0x17641ed86a4996b 0xea43804cb78bae 0x1c0665b85bd08d2) (w 0x32e611f824504c1 0x98a65dc3570705 0x15bc3d342638a1a 0x32fe1848cba997b)))))) (q (q (q (q (q (w 0x1e72660c5710f4d 0xf444874cc3896a 0x7446364cc587b6 0x1ea42b6878f0a9a) (w 0x1e643d18c1d0766 0x2c5e0454d89ca 0x31b40ea81d1054e 0x13943cc85a115be)) (q (w 0x173c2a6851295bf 0x15361dc84e518a2 0x15342728afb18d9 0x1a4c1f28bd28a9b) (w 0x153411f821716b6 0xee41de87a30f32 0xecc2208692842f 0x85c2a8840507ce))) (q (q (w 0xef427287a30f32 0x14ac28942178772 0x158456f8c6d0a9b 0xecc20283e516b6) (w 0x1e6410b859b0b6a 0xee41de84e50f46 0x15742df887e842f 0x13941d683e516b6)) (q (w 0x2b7e2b687a88b9f 0x154410e8bd38f1e 0x1394220869307ce 0x9240b487628883) (w 0x154c2b3886d0496 0x14c4019486d8f5e 0x99a019c1bf0422 0x31460e885130402)))) (q (q (q (w 0x27440198c6d0442 0xa8c061879310da 0xf841f386931292 0x11c42db879d154a) (w 0x1f5c3ed84410b36 0xee410b85cf0766 0x13943d18799077a 0x85e24787c08067)) (q (w 0x7ec636821117a5 0xcc48784e50a36 0x110625785f28443 0x1e3c0ed83e70d25) (w 0xcc28d87a90ada 0x16de27282210aa2 0x173e1d485b51259 0x173c56985290765))) (q (q (w 0x31c2cd8c6d0abe 0x146c0fd87a30f32 0x10142a58033121e 0x16de2db84e50442) (w 0x14a4636855f0b7d 0x16dc2ce87db0766 0x7ec110854b080a 0x1394019890f0a36)) (q (w 0x532019c7a30f32 0x176c3d6422180ce 0x17d22dbc47d090e 0xb522e7cb4706ca) (w 0x10dc5a645f585fe 0x21b614082648f83 0x176a496ca030ff5 0x121c6204a0385fe))))) (q (q (q (q (w 0x123c3a84aa59162 0x122445d4cc7890e 0x1d32664ccc70ebe 0xe22665c88b092e) (w 0xab2666c28505f6 0x2262667c597018e 0x1792668ccc91996 0x12243ac46dd8dba)) (q (w 0x122445c4cd3916a 0xd841c14cd58eba 0xa046364cd78502 0xb5405f82ac99b3) (w 0x8441324cdb85b6 0x337e1af8c6c99bb 0x17c208c41100f1 0x33860b2816b0be6))) (q (q (w 0x1eaa671c30918d9 0x339e3d28ce58066 0x10dc57e8b570b21 0x8040fd826696af) (w 0x33ae0b88bb299d3 0x33b623e85db19a1 0x13d437681d118c5 0x13dc25085d499df)) (q (w 0xeae1d584fb0762 0xcb419782191855 0x193e327869499e3 0x1a5618583550709) (w 0x251c38881910f3d 0xbae17585ca8323 0x251e145828d0b5d 0x25de19c818b12ed)))) (q (q (q (w 0x33ce1d383ad0941 0x2f42275c39b09d5 0x18c5e24bd18732 0x1a9627b86a4978b) (w 0x3152609c2fd1825 0x6644b74c558322 0x331e6638cca99eb 0x1a525edc39717b5)) (q (w 0x4438a4695832a 0x2b9e0b88ae68e2b 0x2b4a0d5c1ab1889 0x13cc5ec4ad393ee) (w 0x2e762448b9c97b3 0x32da348c38f0d21 0x62c5f64c4593fe 0x173e0e185ce97db))) (q (q (w 0x14922abc4f10aad 0x13bc28f452589de 0x3e400280fa8a3f 0x3ee0e2871481f3) (w 0x139a38ac18f1801 0x8fc2b244e78012 0x17f430c80868acb 0x32de03383e89803)) (q (w 0x2e123ddc8390f75 0xd2c50b4ccb83ae 0x33e66748c6299ef 0x136267dca0d0705) (w 0x71c1334cfd92c6 0x2a8617d8aa099ff 0x786156800503c1 0xf4e28983d30a61))))))) (q (q (q (q (q (q (w 0x21fa680ca53070d 0x337c1c24d038fae 0x152c20285669a0b 0x340088c329a0f) (w 0xa140e28c5d1a13 0x443644c5d8502 0x2344685c007001a 0x227457e888a9a1b)) (q (w 0x226a688c8b91a1f 0x51a689c8970b4a 0x25d42f34d15817a 0xf7c0244975967a) (w 0x34661a98c629a2f 0xcb268dc0bd0659 0xa8463b45218a42 0x31dc0ea86ec9a3b))) (q (q (w 0x162a68fc2a11702 0x8fc1954d21886e 0x349601880f69a47 0x2352693cc5d070d) (w 0x34a646888cd0b4a 0x1b244bc85a51895 0x34a4003800d0022 0x3400881b29a57)) (q (w 0xf4a696c4f5000e 0x440d64d2f83b2 0x34ce1408bba9a63 0x209a336c63f0cd9) (w 0xe0a69ac8250b4a 0x34e61848d37850a 0x30441978067028d 0x34f60708afc9a77)))) (q (q (q (w 0x2dea69fc37f04c9 0xe8e1cd83970746 0x350609581290c09 0x1a4a6a1c42509b5) (w 0x17626a2ca011266 0x351e4d6870b8e16 0x3ea6a4c9e709d1 0x352e198832f06b2)) (q (w 0x3536145828d01f5 0xb5a6a7c2a10655 0x35461508b81005e 0xbc0e980fb05ad) (w 0x355613c86869aa7 0x31ba6abc1d704cd 0x35661a982151a9e 0x2bf26adc3330655))) (q (q (w 0x8644f34d5d891e 0x31c43d985ba9abf 0x3d409047b39942 0xf5c1ea85da9ac3) (w 0x35961dd84189ac7 0x16f212fc20104bd 0xa7c1954d678542 0x341c122854a9ad3)) (q (w 0x35b60e682669ad7 0x3ea6b7c1d905a9 0x35c616b82db03aa 0x3da6b9c3230705) (w 0x7d450182db021a 0x2e0c1c280fb0402 0x13043cf4d75865a 0x12a455a85e69aef))))) (q (q (q (q (w 0x13644ac866a956b 0x2eb65d68a029af3 0x1e3c6bdc28515a9 0x1ea44f2856d127a) (w 0x35f62b587a48f1f 0x31b418c87a90f1e 0xcc3d3478f86a6 0x2ea42ed4d7f8f56)) (q (w 0xc242958d818bae 0x35ee10d8d7a9b07 0x155c292848b0b89 0x123c071860e8a4b) (w 0xa5c163460f85da 0x1b7636e858c9b0b 0x34b26c3cc851a59 0x25ac3354d898606))) (q (q (w 0x4439f4d8b86ee 0x1d540038755001a 0x2a8e55185f09b1b 0x4400680070db1) (w 0x73416d4d8f918a 0x8346084d918602 0x4400381ae9b27 0xb5c0fb81c51b2b)) (q (w 0x15c446b4d9785ba 0x366e02d8d998ae6 0x363a6cec12d0eed 0x16cc2eb4d9f8ae2) (w 0x367609f8d9c9b43 0xcaa6d1c56f1075 0xd5c2f74da586ae 0x3bc06f874c9b4f)))) (q (q (q (w 0x36ae2b987569b53 0x1f326d6c57311b9 0x36be36287d1096e 0x3400880070fa1) (w 0x2ece09f8bb29b63 0x36ce09a813f0ec5 0x20526dac12f0ed9 0x36a66d4874301c2)) (q (w 0x5e60bc817d0e4d 0x36c26dbc00d0029 0x1c34c4db19162 0x36e6460800d0022) (w 0x1eb26ddc0111895 0x24346754dbd8102 0x36fe07782c8921b 0x9a26e0c12d19d5))) (q (q (w 0x86c52a4dc383ea 0x371e0eb89309b8b 0x353a647c215191d 0x9cc1bb4dc9842a) (w 0x18cc45b86711b97 0xb9c0bd83749b9b 0x37466a982da9b9f 0x82a6b5cd6b04c9)) (q (w 0x374e18d831d00b2 0x22da5b9c52b16e5 0x22da6eac8b50ad2 0x37663fd8dd78ada) (w 0x27d40b686ad1679 0xe14555816f0ef2 0x95c1644ddb913a 0x18dc332865d063e)))))) (q (q (q (q (q (w 0x15cc4594ddd8c6a 0x37860c98a489bbf 0x22da61fc437187d 0x195c3754de38ad6) (w 0x195e159829b0b5a 0x13645c3c5a3170d 0x13dc2ea4de58bce 0x9d442c4de789f6)) (q (w 0x7fc147427594c2 0xe1a147c09d0132 0xb341304a618512 0xe945694de98656) (w 0x25d2569c39b0732 0x167a4bac34b0976 0xa2c1c34deb8542 0x2d565aa84aa9bdb))) (q (q (w 0x172c0f7801d1445 0x24241bc810308f2 0x1b0433c8627132a 0x136419b86c70d7a) (w 0x188c3604def8e2a 0x33c1fa810109ba 0x17dc35c861d098a 0x4ec09b813f1806)) (q (w 0x11e42268023025a 0x12bc4568b2708ee 0x21943e580e11bde 0x4dc09d813f113e) (w 0x300c34e46b982f6 0x11dc23c8023087e 0x2bd41ba8671132a 0x37bc35c84bd0676)))) (q (q (q (w 0x227c09d813702f6 0x38409f87cb10ca 0xafc31181008d73 0xcd417789810cea) (w 0x222444e80e10d72 0x3fc663817b027e 0x3644c382dc8d73 0x7dc319866302da)) (q (w 0xcd417783170ce2 0xdbc07f831302f6 0xf2c06781048627 0x18142fb86870c3a) (w 0x258c18f84dd00aa 0x12cc25886630c46 0x19c433a8677096e 0x36c0bd83750e2a))) (q (q (w 0x794493410581ba 0x168c2e683170792 0x12bc25984b10be2 0x24244b184d909ba) (w 0x170416f86750cee 0x29642f845cd86de 0x21a52cc2df095e 0x17fc603861704f6)) (q (w 0x37402b85f70bf6 0x25b40b68ac101b6 0x136436386bd0c76 0x20c3fb4def82f6) (w 0x3742ff82670bee 0x5b40f281f701b6 0x296437c863b062e 0x17341bc826b1bde))))) (q (q (q (q (w 0xccc19d83371136 0x3fc1b785c105be 0x1f1c446886102f6 0x2966319816c8b9b) (w 0x17341ba810511f9 0x22343e3888b1112 0x3fc663817b10c2 0x170416f86b90626)) (q (w 0x1f3c20f8ab0820b 0x184431f839f0072 0xce419b80cf0c3e 0xf3c00e80ab0722) (w 0xde427781ef08ba 0x40423b847906ea 0x19c42e585c90206 0x18cc4848623131e))) (q (q (w 0x4140708a970c6e 0xb7c66386b90626 0x760bd80ff0b82 0xe640a8da91635) (w 0x224c055c5691129 0x16a189cba1020b 0x2043cd45cd84ca 0x18fe3fb86118e46)) (q (w 0x1a1235cc6d70ab5 0xd143f34b1b897a 0x12fc25e86868fcf 0x37c610e8c2a9bdf) (w 0xb6a58dc4bf1635 0x161c66d4df381ea 0x2ba60ed8ae89beb 0x946e981b50395)))) (q (q (q (w 0x52c6c282971886 0x33a41e941b58cc6 0x1f226fbc5131ba7 0x50c4ae4df98422) (w 0x37f60ec89309bf7 0x308644b8d131841 0x72a6ffc4e51121 0x8444e846478c8e)) (q (w 0x380e25a84da9c03 0x10f2702c27b084d 0x125425a84bf142a 0x2bd450b86710922) (w 0x8cc594443d86ea 0x17a422583ed078e 0x1bfc25484db09b2 0x19a433186b112c6))) (q (q (w 0x4fc4a8831f16aa 0x2d560c1833b096a 0x22344308e079112 0x2242704c84b0412) (w 0x38362728e0b8ad6 0x38264498e090b3a 0x2252707c13f1111 0x384623e89170b02)) (q (w 0x254c1bb89a50bb2 0x19c433489630306 0x212c19d831b0cc6 0x38562b588949c27) (w 0x300c07580210591 0x37bc0a58663063e 0xdd450b84950ce2 0x218444c89a51302)))))))) (q (q (q (q (q (q (q (w 0xcec40a87c7111a 0x153270bc84b0306 0x3866272854d83a2 0x2184444856b16a9) (w 0x38644488209111a 0x38242d18e170f92 0x224c10882091096 0x18f631e86d49c13)) (q (w 0x179c119857b097e 0x384c1bb85a30bca 0xb9417086710dfe 0xc6c4a9866305be) (w 0x60c7048897052e 0xcec40a87c7111a 0x224236ac2091096 0x1b544454e099c2a))) (q (q (w 0x1b5641880ab0f36 0x31da709c56f1121 0x38362ee88951c1a 0xeca70ac3e50a9d) (w 0x139420287db15fe 0x218c4478e0d1c12 0x9ac13244059126 0x138c60186cc9c1b)) (q (w 0x361418e8c21004a 0x52c3318a15129a 0xcec2ee87c710c2 0x2ca2366c897052e) (w 0x114c1e683fb0af6 0x171c33585e50466 0x1bbc37f83730b92 0x269468986cd0ce2)))) (q (q (q (w 0x177444688611132 0x205444b884b0676 0x192432681b486e7 0x9407280590c06) (w 0x198c1628d85063a 0x254c1ba86710296 0x222c14b833b0306 0x13f444b87c710c2)) (q (w 0x383c18e40259c12 0x17921e6c663036b 0x16042bd8917170e 0x19c435e86ff06ee) (w 0xcec0c18895079a 0xdcc01282df1116 0xa5c4258e0909fa 0x10143cd8815112e))) (q (q (w 0x2222012c0ab049a 0x1b5401240ab896a 0x1f6c22240259062 0x71c16543738b42) (w 0x114e7098892880b 0x167421785a31621 0x1394082464d8b42 0x4fc25a864d020b)) (q (w 0x1e6c4448e091116 0x1b5610e85508d9b 0x2c2a366c6cd1061 0x31da4a9c4b51526) (w 0x240c6d48aab0616 0x10bc25486b30c76 0x41409f85dd0b42 0x2224704888b096a))))) (q (q (q (q (w 0xccc1a087750f36 0x41601288310d9a 0x1b366d481951a4d 0x2ad64d689d51569) (w 0x240a585c35f0f91 0x1f22366c88f0d9a 0xe1c1c4835f060e 0x7441334b11832a)) (q (w 0x30863068bfc9807 0x15c1f685371579 0x136c2f480e501d6 0x258c37f8903156e) (w 0x19a4331860b0d62 0x349e25a813f063a 0xfb421a83c70d21 0x136426d805d0a7a))) (q (q (w 0x1af41908ab70952 0x18d4319866513aa 0xccc1a087750d9a 0x1f1c44684b51a4e) (w 0x222c09f8815052e 0x384e44b88891062 0x385e14282810f91 0x384c3cd4b119622)) (q (w 0x41601281051c27 0x5f43ba8b110e99 0x1e6c4458e1b82ee 0x380a012c025020a) (w 0x60c4454105884a 0x349e69388889c07 0x9414a88150f8e 0x222c418884b0676)))) (q (q (q (w 0x3874701884a9c3b 0xf1c33e4e1d8f36 0x13422e80a5003e 0x136426d85e707f2) (w 0x1bfc0aa815302da 0x198c317860b12c6 0x4b4260831d0cd2 0x349c40a4e1f8682)) (q (w 0x15d2693c7c71c36 0x109415e86850a6e 0x124c66384fd135a 0x18d44b483ed078e) (w 0x12d454e89531c12 0x2184444813f0d9a 0x1d3470d824d111a 0x124e3cd8b111b52))) (q (q (w 0x1c8c2bac28916c5 0x1dd469383330926 0x22343e38e1b1c3e 0x124e2c3879b10c2) (w 0x1b3609f84b512d1 0x20c401282950925 0x387470d8e131c3a 0x2242012c88b0f36)) (q (w 0x15a42b588931906 0x124e10081f5112a 0x350a4a9c3650f91 0x9142f98895095e) (w 0x258c24989530f92 0x1c8c13583770cee 0x2ff25b1c88b0326 0x9fc44a4bfd8cc6)))))) (q (q (q (q (q (w 0x2ff2693c84b06ee 0x349c3388e0f9c1e 0x212c5b181930e46 0x10944b3837896c7) (w 0x17cc44a89a5095e 0x124c3e48245193e 0x222c0c9872304d6 0x157c70049679096)) (q (w 0x15a42b588931122 0x300c4484d27912a 0x38063e488950ad6 0xccc4b38d279a4e) (w 0x9444d883116c6 0x90c0b049678f36 0x3143e480d116c7 0x224427285a106e6))) (q (q (w 0x22542b4856b1126 0x226c693849312a6 0x21a4b3c967004a 0x25da709c24d0112) (w 0x19cc31681550116 0x22224bbc33906ee 0x1c8c4458977096e 0x1542fd86171c26)) (q (w 0x2acc18f80e501d6 0xddc33886330cc6 0x4b419c87c710c2 0x1dd4425881504d6) (w 0x17ee418879b12ce 0x269230bcc210d8d 0x22441ba84e5139e 0x15a42b586711126)))) (q (q (q (w 0x226c44a884b17fa 0x4b44258339004a 0x259c2fd88310eea 0x124c4a945fb8f36) (w 0x259e481888892a7 0xb9c1bc86710c66 0x124c3e4497784d6 0x124e4a985f3048a)) (q (w 0x254e3cd89771029 0x944bbcd271135 0x349e677826697fb 0x1e6c6d4895317f9) (w 0x20c442585fb0e9a 0x2ff60e88e088bf7 0x224a704c4b7179d 0x37fe2b4856b1bfe))) (q (q (w 0x212c1bb83cd0ce1 0x9ac40a8897052e 0x113c2d843cd8f36 0xccc2f8889a8b63) (w 0x15a45d088929c27 0x144c10088950f92 0x137c0e385071122 0x4ec02a83208a0f)) (q (w 0x6ae07280eb0356 0x141c62182cb05ca 0x285470985a30b1a 0x226c338814b0cc6) (w 0xcdc40a8897052e 0xb2a709c84b066a 0x28542c685070356 0x225c14b814b0cc6))))) (q (q (q (q (w 0x1c8c23e84d08357 0x80414388950bb6 0x1af418987c91116 0xb942f885a30356) (w 0x384c1bc82df134a 0xccc135889b102a 0x1e6c4258335066e 0x2d943e441ab879a)) (q (w 0x224448b8ba108fa 0x15a42b585811126 0xdd41bb89a5112a 0x20c470786710d7a) (w 0x222c42580251136 0x226c1898e00879b 0x9441881ab004a 0x2a2442543138bf6))) (q (q (w 0x1764708888a8a0f 0x8ec11f85f2922f 0x99c5fe82650f92 0x19c428380251136) (w 0x225c14b831d0cc6 0x1dd419c812d102a 0xc4c283c8311096 0x6aa189c5fb0f36)) (q (w 0xc7409687750926 0x9ac1bb86710cc6 0x6ae3cd884b1136 0xb7c4d285b3122d) (w 0x258c338837506ee 0x4b418e86690cc6 0x6ac1e687750a0e 0x212c012889b1062)))) (q (q (q (w 0x6ae18982950f36 0x5a40c9824b0821 0x2c06180b902ca 0x17cc2ca8ccf185a) (w 0xce43ba82a90be2 0x20c418981ab0666 0x2e642580251136 0xa5414b85fb112d)) (q (w 0x254a0b2c8151062 0x212c3a6879b1b52 0x20c401280b912ee 0x197c30589668357) (w 0xaa640a8da91b0a 0xb9c0d588971062 0x212c40a80b90e9a 0xfb433e40b98f36))) (q (q (w 0x3ac02b81ab8896 0x12a426c84db01ca 0x1ac44b189031582 0x4fc18e86690c16) (w 0x2d1c44483c11116 0x1f1c447888d10c2 0xc4e257879b10c6 0x17da1e6c12d12bd)) (q (w 0x2acc07280eb009a 0x182c0aa82310bfe 0xb8418e86690c5e 0x21841bb837505ca) (w 0x212c40a87c7111a 0x1dd41e6812d095e 0x8c63cd88150626 0x39407580550355))))))) (q (q (q (q (q (q (w 0x2b0425484d909b6 0x25b44b1816d0642 0x19c433b86330cc6 0x25c456041ab827e) (w 0x17dc02a80570642 0x4fc0b680e501d6 0x136421a849880ab 0x18cc4ea86bd0952)) (q (w 0x26ec44b80550c6a 0x12742ff81b90d1a 0xb7c4d282e905ca 0x20543e3888d10c2) (w 0x212c09f83c101fe 0x17fc13e88948627 0x1f1c446886100aa 0x9e434b8e0480ab))) (q (q (w 0x1a1434386410372 0x136426d844b07da 0x275435e8ac10952 0xde402a86350c66) (w 0x222c09f81ab0626 0x1dd45a388890782 0x8c419b8339066a 0x1f1c447888d10c2)) (q (w 0x1e6c425881510c6 0x112c5e14055895e 0x12a416184d9066e 0x373c177837907da) (w 0x25a44ea865d0d7a 0x18d431b86330356 0x222c09f8903153a 0x21845a388890782)))) (q (q (q (w 0x218c3e3888f111a 0x37020d5c2e7095e 0x1dd419c812d0dfa 0x1543a68da90356) (w 0x205441881650172 0x1e6c42580251136 0x156425879b1c06 0x224a05cc5b30be1)) (q (w 0x324c3e441658ad2 0xd8c5888383141a 0x6ae02a80251136 0x592118c3611c01) (w 0x243213cc7c90abe 0x9e4183874d19a2 0x17c42f985a3112a 0x1dd40968899102a))) (q (q (w 0x20c4012889b0356 0x9f602a838305be 0x18dc32e8cff0591 0x259a161c12d19d6) (w 0x334426c86c70c76 0xc4e44584af1b52 0x308444a86c71a85 0x2224418812d096e)) (q (w 0xc1c1c481990e46 0xd843e483331c36 0xb0a1e6c89b0783 0xf343a68da905da) (w 0x20540d5827d0eea 0x20c401280551c2e 0x6ae3cd88991116 0x9f658883c10ee9))))) (q (q (q (q (w 0x17dc26683eb1365 0x245424a849100fa 0x168c23680e501d6 0x9e421285ef12d2) (w 0xb7c1838723112a 0x9f41c383830332 0xc4c5888775025a 0x1f1c44688611c36)) (q (w 0x6ac70b84af102a 0x20c4012889b00aa 0x3963cd88991116 0x9444d8e170461) (w 0xaa444b40eb80aa 0xe0c05c82df0616 0x385c3cd8e1b01d6 0x226c072888b1062))) (q (q (w 0x25a20d5c055004a 0x2224391813f084a 0x8c63cd84af032e 0x225c2d9894f04c9) (w 0x8c43ba812d0072 0xb7c18587c91b52 0x3ac1c383831a72 0x20c44458e1b1c2e)) (q (w 0x1e6c02a80e5112a 0x96012889b0356 0x1fdc01cc56d1129 0x1c8a012c02500ab) (w 0x190c27140e58102 0x16c42c840eb8bfe 0x190c37584e30b1a 0xb840d5c5ff0c0e)))) (q (q (q (w 0x1394627423185ca 0x9f62b687f684f3 0xaa604280830c05 0x1e6a063c0c7054d) (w 0xaa40dc42a79b52 0x12d409f8ab48587 0xf0641888890627 0x19cc1e082950369)) (q (w 0x60c1ba86710cc6 0x6d6418888b0676 0x25421e0c20913cd 0x1e6a1e6c26b0412) (w 0x138a0dac89b036a 0x171c365853509fe 0x26b44848b1b0bca 0x10f43398675092a))) (q (q (w 0x60c1ba8a1715ea 0x222c19d88970f36 0x344c430888d1062 0x6d644c889b036a) (w 0x7644f383cd04cd 0x279c07a8df0879b 0x15ac32688911862 0xcec43188951bfe)) (q (w 0x222c09f84b5004a 0xf3444844119062 0x4fc20888930ade 0x1e6c0c188311112) (w 0x1d3416f80251116 0x381a1e6c89905ee 0x21842b6857104b2 0xf343fb8831111a)))))) (q (q (q (q (q (w 0x6d444d888b0f36 0x1c241358c20836b 0x12d409f866b1b16 0x222c44481830676) (w 0xf3644c88971062 0x12d45aa824f1b15 0x15c42b681830676 0x21841e687f71112)) (q (w 0x2264418888b111a 0x226c0da879b112e 0x4fc4c38312836b 0xf3618187c88627) (w 0x104611c82450a9d 0xc7c18d80b11295 0x1c8c0828888886b 0x382a21ec88b0506))) (q (q (w 0x258c21e826103b2 0xf341ba82110cee 0x20c444d833b05be 0x225401287f7036a) (w 0x222406c8902836b 0x20c42b588911862 0x112e319843d804a 0x226c19d83770ce2)) (q (w 0x2ac2f444919062 0x124422586ff0af6 0x226c19d888b036a 0x1e6c44a87f71062) (w 0x212c01c889502ca 0x6d60c1879a8157 0x2ae445884b0156 0x198c4818b230639)))) (q (q (q (w 0x4fc1bb86710c66 0x7646fc82688897 0x940fe856b1122 0x84418087c88923) (w 0x76400e82610e9a 0x94418856b1122 0x763cd88990922 0x592248c0f312b9)) (q (w 0x1fdc44a884b003a 0x19941e08320803b 0xa5421e813f0c6a 0x22446b7879b1112) (w 0xf0601288310ad6 0x7644a801d0fee 0x35242af8a53193d 0xf342af82110a96))) (q (q (w 0xf6c5df43cd804a 0x2d1a21ec9bb1b42 0x26ec6d080b907b6 0x5941e683c08927) (w 0x2ac3fb8895003a 0x2ae1028b00803b 0x176a00ec0390039 0xf061828529093a)) (q (w 0x212c44581b50039 0xf3610889e6803b 0x5aa24ac1cd19b5 0x8dc623449980ea) (w 0x36c06e83ff009e 0x2acc0aa831f0bd2 0x18ec318860d135a 0x4b41a086c70d7e))))) (q (q (q (w 0x2c2c6f687c8809f 0x376012801d05f6 0xe141c4828d1615 0x1e2206ec01d01ba) (w 0x235a283c7850b4a 0x208a2d8c94513f6 0x25fc1ba827f05d2 0x171e26c86c70cf2)) (q (w 0x171a2fdc2e90ed5 0x7442d745c78666 0x2534410856f103e 0x71c2e3832d052a) (w 0x994106821b04ce 0x171e26c86c70cc2 0x1fc326c78d0539 0xb2c57e80530272))) (q (q (w 0x3bc57082e30d1b 0x1e54426880f1b7e 0x198431d87bd108e 0xb8e35e89950d8e) (w 0x99c0e383190b8e 0xae434645c789b2 0x209c3d680ef15c2 0x1f9442e88f31156)) (w 0x26544d685c71102 0x1afc33c863b0cc2 0xc6426c86c70d7a 0x2e3c267038e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,125355869667463),(6,125355869667467),(8,125355869667475),(10,657604719695413264),(14,12886425686),(18,12483739734),(19,103375185313602399407587400),(25,133606435250206),(27,693282995252667918627511648273),(28,704559),(34,7822338328240803946633),(39,480499473145944359174848778923432426545168),(42,1425494),(45,1425454),(85,1040455771153162409),(86,12987052816778589241376),(92,1139547611231649980),(93,9187577560622870315190),(99,116010960470195),(101,703177750965524787600633831443),(102,1703885830509216127492984450138118),(110,837757502158413910),(114,79170608947231),(117,262474119626695491017844785186),(124,12215058583),(125,125356339462312),(130,106390084321065885076029457),(140,14564114486),(152,1139547611231699156),(164,12483526811),(165,3383607),(178,15704399958),(188,79167052046361),(200,9664208929),(209,80273610948643),(213,4125806661722910743014263376384913609589063714),(214,873790146729820294),(215,873792345753075846),(216,873796743799586950),(217,124804368777350),(218,53332085841953),(220,14905419600110310195234),(221,873791246241448070),(222,873793445264703622),(226,13087637672),(229,10847144907794660253702),(239,819750800968704134),(240,73148498426726920123383975),(241,1035927981128999046),(261,10994736874783114616842),(267,4464634531228745654297),(272,111612913737874),(273,1053937981860438154),(274,1053944579131490442),(280,33798608172834084806772845579824859166915435003938),(303,1049434931854647462),(305,8597223194668955984042),(311,122105197422654854925770786),(314,864786795630829615),(316,9335174031210683621558),(318,11677868118),(327,62871226953405925453602956),(333,11289920813158069854226),(334,11289920815357093109778),(339,100065759379479),(340,14942159963120948469778),(341,133053122240658),(342,133053390676114),(347,212523165492200682788326650029407069528578917757329434),(348,114859759342597481028821024),(350,517249969341432039186687935647780430217282),(353,2028404384168122559704495900844050),(369,480510607255962104344923769500960609796113),(373,13872496536165005320233),(375,11806208973589042167833),(393,8458542304514273450104985848602655),(441,133605830836370),(453,80273610948675),(462,156547503123621811077211596800598703620128),(463,14794739153262386675778),(465,138554237280443),(469,16711983256),(475,1468229558448218118),(479,8486439133692984574086),(480,1121523314298642585),(486,1058472918307430573),(489,1117019716348870822),(497,1486246156249423882),(500,128656552321162),(512,14564352146),(514,1396207697397170198),(516,1026942225639678146),(520,129206173704365),(533,1026937277300359313),(538,52174511276858908223245567086349860904),(542,9335174031210347692209),(543,12470512453668838203410),(544,139104060145757),(545,16242082003),(546,14228807826),(547,16242073746),(548,29319845736440270149992480),(549,3732416480631746550397719739105311),(553,15705358422),(554,1121529913046376658),(555,37782510927659966457446429),(576,122408203798455938494070850),(584,6752197464743073595478),(585,626472924476817976968210743453),(586,8929061902373466005673),(588,66497856833787026402869393),(604,27506309415048039130251290),(615,16913244316),(616,12987016787981636993041),(619,12987070831177367224400),(625,194620672491619),(627,8375664079363223412871),(628,16242229475),(629,16242262243),(643,9298248970029465772060),(647,511805285337479959051515661745160391819330),(655,2454431560583041301546289728946210),(656,70729097265498520043225259),(658,4192710258614144095408718211193115768867061794),(659,13282160193960348811304),(663,128108541313192),(664,136355079848104),(668,69293514628534381390676508779802746962),(678,1121523315976298665),(683,2535581007851665260734022372622370),(684,7121271970452110311568),(685,13429734148749316948012),(690,130307833036971),(691,138554371571884),(698,869298093920854161),(699,37783396492999085485949016),(703,931027628072796158036596424736),(723,13872496542212319518776),(726,13724918087124272185396),(727,100067102228534),(728,1917158),(731,8560117965864955469854),(733,136355885498580),(734,138554908754132),(735,138555110105300),(739,188591442671487147626448114052032136672707999820939281),(742,11812552750),(743,76473561164692741804105885),(762,1121502422369714342),(763,14351864145614343323654),(764,1860017436120989718),(765,6715317470896962609180),(766,14647012050793696149510),(767,14315123789751604543522),(768,2312442300355490579888528234397714),(769,14942159955973048975366),(770,15089733908562725388294),(771,15089887040847405711394),(772,309521584070576447955929595929),(773,3514655),(774,3547451),(775,4464580488031405129753),(776,9664380975),(777,3318025),(779,13024194045784655093786),(785,3449113),(786,3514649),(787,3547417),(789,3350811),(790,3416349),(791,3514653),(792,3547421),(793,3383583),(796,1121515066820493479),(797,3547423),(798,2271899778577775211286597128749090),(799,11678122070),(800,14499591248083033849922),(801,3187043),(802,102816082608267),(803,14352026281799475060742),(805,2150183021712667094620374800023562),(806,2312358120432819174024336059219974),(807,2711851),(808,3186995),(811,36272091640008663909163026),(812,240188176162094098593387642902),(814,3449143),(816,3547447),(817,3383611),(818,3416379),(821,14020088512500852293692),(822,11695686131284848214050),(823,80273610948709),(828,3547457),(829,3187015),(830,2028448957264014187361744988487686),(831,14647165200672710262850),(832,869291496448458905),(833,3318087),(834,14942313105852063088706),(835,15052993570294320398402),(836,3318097),(837,12064621030353373036610),(840,32040223946946570214768650),(841,80273610948638),(842,1121502422637977753),(844,1035908187906162790),(845,824256599686324374),(847,1139547611231781084),(849,284755528881373903497283764246),(850,128108541313191),(852,1089951383434608754),(853,2842945),(854,2842911),(856,3514715),(860,14905473674646081077292),(861,80273610948720),(865,37782916796576829731733536),(866,702641815480746012),(868,1116972981198831736),(870,309514329630138465305336471574),(873,3383659),(874,1058470170803429515),(876,1053922586415644778),(877,9334921798841869369497),(878,37783212025555599678210098),(879,3416435),(880,3449203),(886,15705358563),(889,93696068076206599713513494),(890,26296350451642499535708185),(893,3579060201952221806617),(896,76171514204267914326376615),(897,11585118278274758623261),(898,102816149790893),(901,114857140314817161924935740),(906,4464548965583463874585),(912,86441553801713006451875865),(927,684627416971264024),(928,12618090910408166268998),(947,11806208973589243494429),(953,76169447916704787198115996),(967,106115557187614),(984,127008761110663),(985,9335169527061232976044),(987,819735405792378934),(989,102266125484090),(991,864771402066083904),(992,34760011924705551143452694),(993,20106601897586841678289148997976522786),(994,1896081970556502072),(996,11544100950),(998,80273610948698),(1000,80273610948704),(1001,86441553801710807428620317),(1003,133605831188693),(1005,133605831123122),(1007,626472924144776597936163848386),(1009,1012661248707141040212998701062),(1011,123617277192009961460531234),(1013,138550009200764),(1015,127558852468871),(1022,117570471080879847869915142),(1025,1917102),(1028,63169953139549035506647062),(1047,9298028310144627245212),(1060,1139531664957218976),(1075,707150362641645626),(1078,106114617548970),(1083,869289846577012881),(1087,134156727894228),(1146,9298280542512233480376),(1147,1884334),(1148,1425511),(1149,2629919),(1150,1445673074652561430),(1151,11437373169657520209951),(1152,136349643309145),(1153,10551947470165694996502),(1154,86447346525242053827764246),(1155,102816283074587),(1156,3449209),(1157,36573843362462369216593952),(1159,1094503917638443206),(1160,11437445235497895346198),(1161,36574286124867380446691360),(1164,2892063),(1165,3088695),(1166,1589839395724034140),(1167,1589803657770450970),(1168,1035907085978312785),(1169,79171347423262),(1170,6936818046562217615533),(1171,2028448957264014187371642338213922),(1172,15839617219),(1173,100615380738099),(1174,136351119515694),(1175,1589837196700614712),(1176,129205167055014),(1177,828762948495417479),(1178,11806425149669892284448),(1179,85769423954013),(1180,86441553801713007995387935),(1181,702623118883528763),(1182,1058439924568932382),(1183,828762948696744083),(1184,101167352135703),(1185,12987016787981636935697),(1186,1884267),(1187,869294795520090166),(1188,8965991420966902775942),(1190,11437526296992653131814),(1191,139104596893867),(1192,37781330205425513064038426),(1194,1044962122311065775),(1195,1139547611231568050),(1196,3121505),(1197,1139513522008596634),(1198,80273610948694),(1200,55314591967526261657600136),(1201,3514721),(1202,2892097),(1204,29319845686869884500394006),(1205,3121473),(1206,3383643),(1207,869287647553724561),(1209,2580767),(1210,37783211917454912755327005),(1212,1134987379708313724),(1213,1040432681274515591),(1214,1040432131049119914),(1215,29319845722916825407553568),(1216,36574286084320138514333728),(1217,1094478076094660755),(1218,2629943),(1220,2810167),(1221,1292563883072208918),(1222,16980418780),(1223,3449175),(1224,2810143),(1225,26599578080260235488083990),(1226,3383639),(1227,3088727),(1228,9298217483319410770074),(1229,1292563332980850710),(1230,100065961238662),(1231,96768768712843),(1232,869298093920985248),(1233,1139516820342284448),(1234,1116998272918667321),(1235,1040432131183337622),(1236,136351656386614),(1237,2892119),(1238,3416445),(1239,1116998272918749241),(1240,138551418560636),(1241,14315123807345938333762),(1242,16912449583),(1243,16980418748),(1244,1621353595046060072),(1245,1139547611231617208),(1246,869297544769192109),(1247,133606032556210),(1248,16309330098),(1249,846779546229497995),(1250,103366643826827),(1251,6899852479376994861102),(1252,1058448728581857446),(1253,1062978718233223343),(1254,18136064262251954405949466),(1255,1139547611231699122),(1256,1094504467595583658),(1257,127005875372207),(1258,3416411),(1259,2842967),(1260,34760011924706101771681818),(1261,1094503917571162290),(1262,12765664863547799822362),(1263,1139547611231748312),(1264,126457260597382),(1265,1884355),(1266,1916958),(1267,127005875364010),(1268,1134992872366907451),(1269,8486340029205837258813),(1270,8929061886975671803965),(1271,12618009843415447429145),(1272,15503745190),(1273,783706608773414958),(1274,85768349671451),(1275,16309330130),(1276,102816149790859),(1278,106115154436265),(1279,16711983288),(1280,842274297670213779),(1281,1121523865061171383),(1282,15704899680),(1283,16912711773),(1284,129206173802669),(1285,14295900304),(1287,11806208971939372072977),(1288,11745411121),(1289,95663954321425),(1290,3383667),(1291,37783211921949166198521888),(1292,2332704912893443004169322554933270),(1293,3039543),(1294,103366643761203),(1295,19647258443769736931311642),(1296,9150454358654328242328),(1297,2028404384168011861222355525255174),(1298,13872496542762679066649),(1299,1135043453391888414),(1300,102816283836477),(1301,55616491363022193669849224),(1302,977373487780929670),(1303,1116976274834137143),(1304,76169447916704787466649756),(1305,6863008486290155315225),(1306,11585073224686030372890),(1307,3121467),(1308,14020088509751603503133),(1309,129207784136843),(1310,11806461178466844147744),(1311,11744403495),(1312,134705007132828),(1313,129205167063215),(1314,139102985822269),(1315,864757652734271518),(1316,79171280035871),(1317,9664462895),(1318,139100838338653),(1319,130303873360042),(1320,842270998598623402),(1321,12685009069),(1322,11745444009),(1323,11585073225236054728730),(1324,1860004240370647062),(1325,1693481561116835896),(1326,1139544860908855483),(1327,95667175825457),(1328,869298093920878737),(1329,1396207697464320022),(1330,14020088508102268911676),(1331,9150449786876590481433),(1332,8412710712439907877058),(1333,96768768565387),(1334,864795044787658908),(1335,1116998273120706712),(1336,1058449279075868826),(1337,13872496542762007986201),(1338,8929021365024385925136),(1339,1121515066820534441),(1340,129204361674891),(1341,8670996651920387014850),(1342,8486326530506415587462),(1343,1094477526070509718),(1344,1094477526070542490),(1345,869297544030929050),(1346,106115221528736),(1347,139104060383445),(1349,12986944727638752886809),(1350,136905573990569),(1351,819750799357165599),(1352,1292581477406097430),(1353,1292586425544015904),(1354,29319845722898681519357974),(1355,10551929440923711389721),(1356,11585118260681431556122),(1357,1094498968359362743),(1358,27808651491856696322809878),(1359,1292566082363932698),(1360,7121276478999942758446),(1361,139104597278893),(1362,125906430140503),(1363,11806479192865420607517),(1364,29319698144468883111936022),(1365,869298094524833945),(1366,2028466291749516060052333485178886),(1367,69823878671836992849109138),(1368,29319698112917294823981078),(1369,10551803340134145040406),(1370,1032515441575152628765896966170),(1371,12765709902292852490266),(1372,29319845736440270149648410),(1373,35063091961364546388115530),(1374,32039338462675541940060166),(1375,1099011914909311159),(1376,12765561280205473407007),(1377,129207784259723),(1378,3514711),(1379,1544765462205054998),(1380,1396214294534086678),(1381,1292563883072307222),(1382,16926990841650492131721238),(1383,26599578080272879938953242),(1384,8966176068551893532811),(1385,138555110088899),(1386,1040428282691272873),(1387,1040432130579177622),(1388,100616656593031),(1389,869297544769020057),(1390,1139516820946133145),(1391,385054),(1392,10551929453568162258970),(1393,63475320946320323218677814),(1394,1121530462130856089),(1395,10551947485558790660121),(1396,127008761045127),(1397,1878069771338743868),(1398,1950088878576943126),(1399,109413756493959),(1400,1121523865061089449),(1401,8486331036855090659496),(1402,309521584070535900715876286496),(1403,2515308503280075497729613917339700),(1404,10588976081698453446681),(1405,1121523315976634537),(1406,12618090910408166268950),(1407,136904701657289),(1409,106114683740217),(1410,101167352135815),(1411,1121530462130938039),(1412,116560246309013),(1413,869298643206905942),(1414,1139540462862344379),(1415,74053679865639836947251232),(1417,1292583676697788442),(1418,104576400452743212436971546),(1419,940939013525403965817992208413),(1420,1292568831210225696),(1421,122408351372412926619615298),(1422,1139544860908806301),(1423,7121294495598012334134),(1424,73449401725068866288173190),(1426,12617969311018800898073),(1427,849303339624973870246088081440),(1428,2271899778577775247328590166507564),(1429,2271899778577775247328590166507581),(1430,13651113095330674655303),(1431,7626953570371634206016490371997718),(1432,32947139632030936394186758),(1433,1044962120431968425),(1434,1288114707726852118),(1435,10552235715936553009183),(1436,136903694680181),(1437,114857140314784724117061689),(1438,12765709898993713274909),(1439,103366642786331),(1440,15704965174),(1441,29319808829428677921341469),(1442,931039717331005828323848421448),(1443,9335079443521531822237),(1444,8707921672960638042284),(1445,1558357077675171922),(1446,27808651550416138681237526),(1447,11806353092076122865689),(1448,1878069771875745884),(1449,1558361479949549659),(1450,170159794802593255868650828357602610855967),(1451,34760233285634986286137366),(1452,29319808829438021958082586),(1453,1094504467595583690),(1454,1121523865060974745),(1455,1666466560019677234),(1456,1000292125438272184708288053282),(1457,56826044448500371395133588),(1458,1121523315305160857),(1459,2515266406971510306941989988876316),(1460,114859759342610675168288800),(1461,1715924790516842528),(1462,37783211944482009621430304),(1463,1445708812874612768),(1464,29319845722916825407619104),(1465,1121523315305357481),(1466,76473192009122789901680778),(1467,846779545692643467),(1468,1058449279075721355),(1469,9298217483320551882939),(1470,1058449279075852442),(1471,1058452027854921882),(1472,1094477526137757862),(1473,1121502422705299632),(1474,8929061901822569136274),(1475,136901546647641),(1476,1139544858761240749),(1477,9187505488733100589209),(1478,1121502421899804825),(1479,1139539913106604205),(1480,1121523865061171353),(1481,11806479192865622130720),(1482,11806479192865622065184),(1483,1139539913106481325),(1484,8929070911221921112234),(1485,1089974476467519658),(1486,3579060207452397232153),(1487,842273746773524627),(1488,1139539913106366621),(1489,227808473501008997628787286042),(1490,1121523315305275561),(1491,65288783422205408773849233),(1492,138554908754137),(1493,309514329630174497402702397472),(1494,76171514204269011489194167),(1495,37783211944479808718872593),(1496,1099011915513651378),(1497,86441553675610017862246425),(1498,1094478076094898330),(1499,6494033124652764766344),(1500,842270998732841130),(1501,869297544769175725),(1502,73450729886136926427529384),(1504,8670987639222433071242),(1506,111611974123661),(1507,121509726724252),(1508,61816607172050968150277726847409750098),(1509,76473745672681269380055234),(1510,1139544861915447469),(1511,12765561280206010277917),(1512,116009685147786),(1513,1425438),(1514,869298094524833937),(1515,1121502422705299616),(1516,297140974714950986839901093940),(1517,1026942225639629000),(1518,127006881923177),(1519,57128644878783260614418486),(1520,15975290227836303171606),(1521,12654903332112488210463),(1522,1094477525197996179),(1523,1540340479873966102),(1524,1062978718233125003),(1525,846779546028163211),(1526,4612122915974116933661),(1527,9150404751430072582169),(1528,1058448728716075162),(1529,819690869933613073),(1530,873792346357121158),(1531,309514329630138468605683433504),(1532,1094503917571096746),(1533,106114617491601),(1535,15827815375332907941905),(1536,19948973277228446670471174),(1537,127005405601961),(1538,11806479223652350337056),(1539,117269494144196338226946082),(1540,122407096840658888262115334),(1541,1035927981598785670),(1542,12214657078),(1543,15436529718),(1544,103366643761299),(1545,869296444452053046),(1546,133605831155925),(1547,12214255663),(1548,12215238710),(1549,1090000317876617386),(1550,1094503917571219669),(1551,702614870398582801),(1553,5050894460773731803735194545209366),(1554,571996609764109550677930729494),(1555,130303940485293),(1556,1135012671898656924),(1557,873796744135131270),(1558,8966135548799832473746),(1559,8633913996643820191879),(1560,1040432681274695830),(1561,873794544776331398),(1562,8523413684433464967302),(1563,127008157278374),(1564,130306960687260),(1565,1139544860371943580),(1566,626471413319534461378024931483),(1567,111829918476942290041921591),(1568,15369437304),(1569,11437499272096421175334),(1570,1121530463070388391),(1572,1067464173972308107),(1573,1089965679099134066),(1574,1139531665762648237),(1575,9335174031210683580598),(1576,127008761045161),(1577,12617969311018801094687),(1578,12886081569),(1579,15436914801),(1580,1884389),(1581,12987070831177165439005),(1582,125357279027375),(1583,12885426223),(1584,68915929924027608517173394),(1585,1026917483809177768),(1586,284755528881373903497283764250),(1587,6346450169261141868678),(1588,842269899086954526),(1589,100617059385479),(1590,11544100894),(1591,9335169527061300076717),(1592,1139547061408858300),(1593,105564660367424),(1594,7084391993653530525760),(1595,1135043461848514738),(1596,102816082665626),(1597,102816283992218),(1598,1116998273120755879),(1599,1040422783455133831),(1600,1094503917571063974),(1601,1094503917638443174),(1602,101716571013289),(1603,127008760971335),(1604,9335142475223409205418),(1605,14832787602),(1606,837765749569536138),(1607,1139539913509134509),(1608,1139539913509036205),(1610,12416573609),(1611,1134992874514653275),(1612,837755298839748666),(1613,138548934877277),(1614,9298248963432396005392),(1615,1139547611231781052),(1616,1139544861848338604),(1617,96768768680071),(1618,127005338452103),(1619,842269899086774302),(1620,1058448728514551943),(1621,1058448729185837225),(1622,1121502421899878560),(1623,9298276039463032807571),(1624,127005405601927),(1625,96768768532615),(1626,100616522227742),(1627,128656552321179),(1628,130303873360038),(1629,1139516821147680944),(1630,15704317982),(1631,9335174003719671251113),(1632,15703859230),(1633,68725987057694),(1634,1094503917571219657),(1635,10201538649),(1636,136349643120727),(1637,73146875099735434166681735),(1638,869295345141883040),(1640,16644243545),(1641,1053925882802675799),(1642,1089954680358510679),(1643,1139516820946280621),(1644,869292046606991390),(1645,1089973376754573478),(1646,129204428857517),(1647,869298643206905886),(1648,626464157735231702525732356240),(1649,1121502422503882782),(1650,129208119345182),(1651,129200267509790),(1652,15637799081),(1654,127555698098265),(1655,8634098640380251963559),(1656,58639839069350577686372486),(1657,14564303000),(1658,106114214731921),(1659,37783211921949165929889821),(1660,1049464069315485868),(1661,74960522106096258035064984),(1662,1932097572630626336),(1663,11812593703),(1664,869291496851218592),(1665,134156727894237),(1666,7121271967153038532638),(1667,1135036313881641130),(1668,8412589092158076944518),(1669,1117018063457550456),(1670,136350985945208),(1671,1540294300922478614),(1672,1540364119910842390),(1673,1135040155125456982),(1674,85772310077578),(1675,1049431082355728518),(1676,68915893012529460567990440),(1677,846779546229465235),(1678,9298276039463032807607),(1679,623996742166819330510323900585),(1680,13651113095330339184727),(1681,1067456478330634413),(1682,109411608748178),(1683,1053967119187042476),(1684,1135043461781430389),(1685,9298276038909652959349),(1686,15235121320),(1687,9150625516330956480680),(1688,68915929829445968357048454),(1689,869297544769167533),(1690,9150675031733708955702),(1691,869298094524981417),(1692,1121502422705234089),(1693,914334090999971996),(1694,103367400738063698075312153),(1695,869298643676774561),(1696,123615100178952994481725446),(1697,12987016787981905428497),(1698,56524071293057988377526302),(1699,126039704146252481790967868),(1701,8412557564211637756058),(1702,1026926829926490257),(1703,1094478076094898346),(1704,1094477526137757831),(1705,8412544060559849742471),(1706,18777373889419200718953653516160606242),(1707,100617126535303),(1708,76473708734137883092770989),(1709,102816283967549),(1710,103367622207080622914215958),(1711,1040434330542137483),(1712,65288783485251954930679943),(1713,136903225057464),(1714,114362766925959),(1715,9298262511619103187123),(1716,846779546565165203),(1717,1135036313881665706),(1718,100617126535337),(1719,1040432681274720431),(1720,8523422683936205406358),(1721,7121285486749288890539),(1722,338959124366105155195513855364779874599046),(1723,68725718106141),(1724,309521584070576447957808676896),(1725,8671010152272834715817),(1726,15435964446),(1727,127001244287006),(1728,1135044011537268920),(1729,9298280542513239957673),(1730,11437499272096421175318),(1731,1022418831984132266),(1732,1121521114201645228),(1734,94569275523096),(1735,128654404550762),(1736,824254950418882710),(1737,846779546028318867),(1738,8412589090508742393994),(1739,68915524028100143802925194),(1740,15705358383),(1741,15705358510),(1742,85765866643483),(1743,128654404550703),(1744,1139547611231748280),(1745,126456320319546),(1746,1139516821147631786),(1747,1139544861982597307),(1748,100065758928919),(1749,126454038126616),(1750,136354877866031),(1751,702641815480746077),(1752,11544100960),(1753,85768014356507),(1754,6862891406993494630427),(1755,68915118154680230455853072),(1756,126455381295206),(1757,1089996465693327474),(1758,136347495292945),(1759,11437373169657520111647),(1761,97318524502185),(1762,129205167055017),(1763,1058448729051619463),(1764,8966176069101918019757),(1765,11806425149670160719904),(1766,10588863479611665014816),(1767,11806208974138932191257),(1768,8412544060559849603207),(1769,9150634526281875972262),(1770,1917024),(1771,786479),(1772,1425504),(1773,3914970574575776663767414210813974),(1774,710595718614070529746301829142),(1775,15435825199),(1776,5940558740995055149087),(1777,843872),(1778,7708187234437712904646561622360096),(1779,16711983320),(1780,56826413437437686773571754),(1781,1099011913835569335),(1782,869298093786661009),(1783,123315045737123898500644930),(1785,828762947891437703),(1786,837770698042949747),(1787,1117019716348928166),(1789,6899789433930282745942),(1790,1058472918575931567),(1796,12765583798204147130397),(1797,15435964502),(1798,11745443889),(1802,129758144340138),(1804,9187573052624927580329),(1807,20771215915279992755492794126762762269)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076580,get4 s2076580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c426e808d06f1 0x36fc32f814b12c6 0x213440b879d05d2 0x2b842518c528d1b) (w 0x36fc32f860b158a 0x217c41487af05d2 0x22aa37ec68d096a 0x1bf43c6c8f3096a)) (q (w 0x171e13381c70b8e 0x1bbc1ba85e10b91 0x2436016812091af 0x24563db81191966) (w 0x1a4c3d584e70b41 0x10bc21b891515c2 0x1b1c31d82191572 0x71c34686fd09b2))) (q (q (w 0x15bc0ed88dc89cf 0x55c27388e50d92 0x171c09383290286 0x86410d826702de) (w 0x15bc46e44e784ca 0x8341338d0b03a2 0x171e132821b11ca 0x67c2738487154a)) (q (w 0x1bf613f87a88d1b 0x6e248ac2e906f2 0xddc17082e504ee 0x9c451e491786ea) (w 0x254e04087909297 0x1e5425a8b6f1295 0x254c4afc0810f3a 0x259e04087ae92a7)))) (q (q (q (w 0x36f24b8cdbd12a6 0x1a3402d8971090e 0x10dc2c7497782de 0x27ee10d8b40930f) (w 0x12d44bf8333065e 0x288a506c81704d6 0x19e41bc82f500fa 0x1b1c1a483450872)) (q (w 0x12d426c897f1572 0x50c3db8817002e 0x1e445068127028a 0x206c3da8811101e) (w 0x2cc0a04a0d84d6 0x1f45708c530c56 0x108c432879d0d0e 0x13bc22c84bf096a))) (q (q (w 0x172c2e484d909ba 0x18cc4ca890912c6 0xde433886750cee 0x1474175445985d2) (w 0x215432485190396 0x4e41da85090c06 0x2b8423c807d00fe 0x18ec4ca8909038e)) (q (w 0x1b1c35e86c105c6 0x213407784b509b2 0x11643de88470f2a 0x53c18c8a0d0397) (w 0x22b2175c24d04d6 0x2b8462984d90946 0x19dc319899512c6 0x1ebc17483790ce2))))) (q (q (q (q (w 0x16a22cc85f1052 0x9ac22c82eb12a6 0x116660481b885d7 0xde4324cae105ca) (w 0xd241a286790c76 0x12d426c897f0d8e 0x209c3d6807f1156 0x233c3f2885d11e6)) (q (w 0xbae13582eb1102 0xae4172834908b1 0x26b41bc837715c2 0x1b1c35f86790c76) (w 0x181409c8ba292a7 0x136c20f8687155a 0x1fc45584b512a6 0x217447987ad00fa))) (q (q (w 0x26a444088cf0fca 0xbac243848508fe 0x67c0b7897704d6 0x28364fc8d4492ef) (w 0x15cc3d3839d19cd 0x283402d8a3d8ae2 0x1e2c3cb879d096a 0x1a642b786d89513)) (q (w 0x75c0ec821b1603 0x16c4fc826704ca 0x2a265008a890102 0x51413381cd1a95) (w 0x355c4bc8b118432 0x20402d4b2391aa 0x2a243d78b2316df 0x12d44534a899402)))) (q (q (q (w 0x2e8e26c84d11647 0x1aa25bbc21916ed 0xb6c06c80f515fa 0xcb419782a104ba) (w 0x75c3544bbf9402 0x10dc16b82db0542 0x49c0b684a901b2 0x1f3450084b5177e)) (q (w 0x24cc5008b771a8a 0x1efc0fa8644977f 0xccc120837718e6 0x18ec4ca896d177e) (w 0x2e8c36386bd0cf2 0x2efe499826b1402 0x8640a28dc31a95 0x2efc4bc88d51787))) (q (q (w 0x28f25dfca011266 0x1e5c3c5879d096a 0x2efc02d8b6f147b 0x2efc02d89671512) (w 0x5146a549679512 0x99c36481cd0432 0x1eb45528b6f1aae 0x2f0c3644a89890e)) (q (w 0x2a245b78a011266 0x259c2438aa50f5a 0x5bc0cf89771402 0xdd42f084d892ef) (w 0x19c435e8a898b92 0x2efe31b86331212 0x258c33886ef1511 0x36fa544c65f0296)))))) (q (q (q (q (q (w 0x16ac14e4bfd99fe 0xccc3298af51302 0xa54058832d0002 0xb1c09380530042) (w 0x1c440778ae11b7e 0x1c641748bbf1512 0x1c4c38f816f0632 0x6243871d0e6e)) (q (w 0x1cac6ab8b110029 0xa8427283728ca7 0x1cbc396839d0e66 0x1c9425a85710ae6) (w 0x1c5c588c7130e3e 0x52329c6531843 0x280439589331786 0x5bc0cf86531842))) (q (q (w 0x121c0008bc39402 0x25de4bb87370e6a 0x16c13381f70621 0x171a610c2eb12e2) (w 0x7f418845c791a2 0x2042e3892c988f 0x308424387ad188e 0x171e4bb816f033e)) (q (w 0x171c000c0010e69 0x30cc65788cc8b8f 0x365c57a81c51a5a 0xcb4198833306b2) (w 0x27e413382cd03ae 0x7146194c2185be 0x99c13281d7041a 0x308661081450286)))) (q (q (q (w 0xcc2619ca7f11d1 0xb340eb825d10ce 0x13442d284b51866 0x24244b185c909b2) (w 0x9ac1bc86750cee 0x5bc61082df0632 0x19dc4b18ba29843 0x308402d827106f2)) (q (w 0x2e8e0cf82df02de 0x318c10683591bd1 0x340d682dc9843 0x3ec0e28011000e) (w 0x23b45ff86769867 0xb7c610826b06f2 0x2e8c3d78b6f11aa 0x2e8e0cf816f090e))) (q (q (w 0x5a25ffc3591249 0x324e6a58c21847a 0x3434657cbff16dd 0x67c5d187ad199f) (w 0x324e1ac8c9299cf 0x339c3ca8caf18e5 0x171c180810b033e 0x2ffc38b4caf92ee)) (q (w 0x67c64981431622 0x1cdc39a8c33090e 0x171c1808caf0e56 0x5bc4bb810b021e) (w 0xd2c57a87aa8b8f 0x2ff465387631306 0x86c5a082e91512 0x1c5e1438487065e))))) (q (q (q (q (w 0x25de1438a431681 0x2efc57084570ec5 0x1c5c093897705d2 0x5441ba4717890e) (w 0x258c3388ae109b2 0x54632f814b0c16 0x1e243d782e917fa 0xa1c1b687171052)) (q (w 0xb1a38bc487037e 0x2efc5448ae1167e 0x31b42d780ef05d2 0x1c124bbc48706da) (w 0x15a43c14b3f8506 0x2cfc4bb4ca78f02 0xcc411d836c92ef 0x16144764caf865a))) (q (q (w 0x242433885cb06f2 0x5b455886370c66 0x161409788ac8b0b 0x1e243d782e901de) (w 0x1c5c4bb8ce79052 0x1f4c4554717890e 0x1364363863b12ef 0x33ae47984c1104e)) (q (w 0x86c4728a6511d5 0x25dc31a89ad04ca 0x1e1c26087ad02de 0x2baa532c8f30326) (w 0xddc47586730aae 0x155e3f2888104d6 0x209c479834b14c9 0x171c0c987170f0e)))) (q (q (q (w 0xb94170855702de 0x23cc1a584c1104e 0x1eb4675847f090a 0x171c0c987170f0e) (w 0x18cc4bb455782de 0x1eb42ab8aa70ce2 0x1c5c4798787104e 0x155e2e3819302de)) (q (w 0x1b1c31d87d31099 0x203c24384c109b2 0x1e5442f885d0ede 0x299613988228e2f) (w 0x2bae243876b17da 0x33ae2fe86290281 0xba4544825b1b7d 0x115a575c48715d6))) (q (q (w 0x2bac3c8876305d2 0x121c6738aeb890e 0x2b8409482a899cf 0xb84363826f0c76) (w 0x13045f6845709b2 0x1a141fb85e89a8b 0x136c55382e104de 0x26b433886bd06ee)) (q (w 0x11fc4bb86350c66 0x13041a58d45090a 0x23cc3c388270f5a 0x339c44088cf0fca) (w 0x5bc38b855700b6 0x1e0a2abc5c70326 0x279c4bbc77f0ad6 0x312a673c6c50432))))))) (q (q (q (q (q (q (w 0x352665782a118f2 0x36416b832904c9 0x3524506812702da 0x26b43358267039a) (w 0x9ac36386bf0c76 0x13041a58bed09b2 0x28364998a0119ce 0xcac1998a0712fd)) (q (w 0x734135828301f6 0x25e410c826904ca 0x28042438a0d11aa 0x36459a4a0d9266) (w 0xb5c198863319cf 0xa0c1bb80fb0ce2 0x9a413281cd04d6 0x1eb4364834b0432))) (q (q (w 0x283446888f30f0e 0x1e02506ca011266 0x1b14197821f0ae2 0x35260df8ad906da) (w 0x16c4bf82730f05 0x178c29a87809b17 0x1e1428382150b1a 0xcb414a82a101f6)) (q (w 0x26b46c58333065e 0x136435e86bf142a 0x28046a48a070efa 0x31943c24d4980b6) (w 0x36416b82a10eee 0x1364363863b02da 0x35242438127140e 0x35262438a0d0ec6)))) (q (q (q (w 0x362e65782a111d1 0x232c43e860304dd 0x39c16b82a10fc2 0x5b4041808501b2) (w 0x19ac6c58127147a 0x1b1c35f863b135a 0x115c26c827305e2 0x3524260834b17da)) (q (w 0x1f862438a0d00b6 0x32ba43ec42f1bd5 0x8fc1974d498542 0x28226dec2491b17) (w 0x87c197836d07ce 0x85427489989b83 0x2b6416d80fb03ba 0x239c6e0897901ea))) (q (q (w 0x28046a48caf0ae2 0x1f8450688d500b6 0x22b463288f09b87 0x5b406c82d70542) (w 0x281c26c86c70c76 0x1f843d78dc3024e 0x15c447247e1890e 0x35440d68ad11b87)) (q (w 0x37c6441805b1702 0x3d416d81dd1b59 0x1b246e08dc29b5b 0x283402d8a011b5a) (w 0x36b60b781930fc2 0x5b44558ab50c69 0x49c15082d701b2 0x19e412a83769b87))))) (q (q (q (q (w 0x10dc59e86b31bf3 0x36b46e188ef1156 0x1e1c3d684c10696 0x283402d87e111e6) (w 0x3aa506c19302de 0xd3429a81f109fe 0x17242c685c5069e 0x216c2d2866b1472)) (q (w 0x1ef442882950542 0x1afc4d686bd142a 0x130426c86c11212 0xb5c6738cae81d7) (w 0x1364363863b01d6 0x217c3b784c1090e 0x28343ca80eb90ba 0x171c0c9816f0aae))) (q (q (w 0x1da46238bfc89ff 0x1d8c5448aeb0ed6 0x155e16f848708ae 0x8343b4c2151005) (w 0xccc544c32f1473 0x32bc150878515ea 0x15c29f4aeb88ae 0x1e0430184df0412)) (q (w 0x6e41508c771a9e 0x177c0f785071b92 0x30142e585c90666 0x1b4c484837506f2) (w 0x1b1c35e86c10cf2 0x1d943bd877105be 0x281c26c4507844e 0x3b407385070a7f)))) (q (q (q (w 0x30cc575812702da 0x1df43b185570602 0x121c16f8457177e 0x10bc59e884c8a0f) (w 0x168c2d2885b1bd6 0x1b044b689090b92 0x1c5c26084d90d7a 0xb7c28387950ede)) (q (w 0xa546574507890e 0x177e16381270aaf 0xb7c07781510b0a 0x1b4e3c4885f090e) (w 0x16c38bc57111cd 0x2efe106821515d7 0x19e41ba8333065e 0x2ff642f853f0d8e))) (q (q (w 0x6e415487051015 0x172c1a1826b03de 0x19e4484837506f2 0x234c44286c70d82) (w 0x39c29f82270fd2 0x30cc5fe81270b0a 0x1ebc36988290602 0x141c42f88d50f12)) (q (w 0x23aa0f7c2df090e 0x258c26d85e90af2 0xd0e3398677135a 0x1e1c55384c10696) (w 0x42c0f7885d11e6 0x171c0c984ff05be 0x10bc62944ff82de 0x19c42d189950b3e)))))) (q (q (q (q (q (w 0x2bd41ba89811172 0x141e3cf832d0666 0x2cc1a4827b1445 0x314c1ba8379180a) (w 0x182c562867115c2 0x197c0a5807d00fe 0x22bc2838295058e 0x1e7c07788690f9e)) (q (w 0x16164988dd48a0f 0x36fc04081c7125a 0xccc1ba86710296 0x116444e45c7865a) (w 0xde4602834904f6 0x182c3388ae106ea 0xb1c32f814b00fe 0x3bc43487cf115e))) (q (q (w 0x171c28344598f3e 0x22f422c82950f3e 0x284402d44599176 0x36fc4a58379038e) (w 0x18dc319865d0ce2 0x26bc22c812715c2 0x213c3cf88bb1032 0x280404089c688b3)) (q (w 0xd646d8830115b2 0x2272283c331065a 0x171e50a858f086e 0x16c369c933138d) (w 0x2606199832f0102 0xa542e386ff0cd6 0xa8445c85a5053e 0x171c3774bfd8a0e)))) (q (q (q (w 0xddc2c188b6988f 0x1bfc338884f0bca 0xa7c14a85c71302 0x141c15088b90b4a) (w 0x171445d87270f3e 0x22e42d28295188e 0x1c9c3cf85070542 0x324c6d845839176)) (q (w 0x2606458810f0602 0xddc1fd82330f85 0x19c460286ff0bca 0x1fc01d808e87f7) (w 0x184c24083f507fa 0xfec1a483710372 0x22bc07f82f517fa 0x186c24588690f9e))) (q (q (w 0x16942e38671180a 0x141c14a82a11172 0x16c369832e8077 0xec1ba8a0f0666) (w 0xa7c14a85c70ce2 0x141c15088b90b4a 0x5bc4c0803b8b06 0x213c3cf87271176)) (q (w 0xfee4998a12811f 0xfec6d88bff1425 0x5140a187d115b2 0x5bc3cf8459011e) (w 0x67c27f8727117a 0x52c2ef8ae0811f 0x3bc55386710c66 0x1de43cf8819135e))))) (q (q (q (q (w 0x22da1fdc8bd109e 0x179417a84c30a4a 0x1bfc5538c050bce 0x16942e386710dde) (w 0xff614a82a11172 0xd2c43487cf195e 0x120645e884f0ef2 0x22743358ab51171)) (q (w 0x5b431a89ad140e 0x49c45e82d701b2 0xd2c43487cf07fa 0x3321fec8bd0ef2) (w 0x54c2d585a9009a 0x18b41a58a1702aa 0x3fc5038aa70ce6 0x22f409388690f9e))) (q (q (w 0x5b407680e70ef2 0xb7c55386710c66 0xfec240812707fa 0x23c0c987790f3e) (w 0x13fc42788bb117a 0x33e402d408f82de 0xff613580cd84aa 0x17642eb847d12fe)) (q (w 0x3342ed448193fe 0x1364066c26b08fa 0x1c1c33c896306ee 0x12042d185e70e12) (w 0x18ac34e448193fe 0x122e059843f0282 0x5041db80b11221 0x1a1c4d9862b0cf6)))) (q (q (q (w 0x19cc4d685e509e2 0x176c5ec83fd06ee 0x11f4242838d0046 0x14c2458c5308f6) (w 0x205c07782e115c2 0x120425f84bd096a 0x27fc2e0814b132a 0x137404687248987)) (q (w 0x120425a80cd09ff 0x130c33886bd06ee 0x26b46f240cd93fe 0x130e31986bd0c6a) (w 0x160e58d87dd0371 0x16ae2f284f10466 0x16041c883c317b2 0x12fc26e8c5308f2))) (q (q (w 0x11ea2e3c0ef097a 0x160c2efc38d0722 0x179427882330af6 0x11f424285d90b46) (w 0x205c07782e10b8e 0xddc0f584c3096a 0x26b44c786710d7a 0x33431a86370c66)) (q (w 0x69416540cd8b82 0x50431485fd0352 0x11e402980230876 0x3bc5708c530bbe) (w 0x160e0a58995102e 0x19c435e84ff06ed 0x2c42c744ff8b06 0x19fc31481410876)))))))) (q (q (q (q (q (q (q (w 0x19cc4d685e509e2 0x177c02983fd06ee 0x285440b80ef15c2 0xdda0a0c9ff132a) (w 0x168c0a0867107fa 0x11f424285d90bb6 0x12fc25e84b509fe 0x50606689ff0902)) (q (w 0x19ec0148509076d 0x13cc2c489b30596 0x11e42c083c30b56 0x12f425f84dd18a6) (w 0x163221dc0ef0bbe 0x2ca430385350352 0x13c4119857b1bde 0x12142ec85a30bca))) (q (q (w 0xb842ef843b08fa 0xddc40b81eb01de 0x1af425f84bd096a 0x26b432e898f0ce2) (w 0x18dc31984c30dbe 0x33606681410c6a 0x69401080b119d5 0x36fc16385df00a6)) (q (w 0x12d440b80ef15c2 0x18cc0a589950902 0x33606683750ce2 0x71c128826700b5) (w 0x2c4326414184d6 0x20439242518352 0x13fe138805a8877 0xcb419983590199)))) (q (q (q (w 0x16a2c1c14f0632 0x86c45245ab8876 0x2a222e3c43b00b6 0x53c18c80cd06b2) (w 0x10622f2c16f0326 0x1794047461397ce 0x128c25e848a8bcb 0x14c23b84d90b0e)) (q (w 0x176c570847d1752 0x182c56289630bae 0xdc4163865f07fa 0x23da1fec0ef13fe) (w 0x122e5b285b10436 0x171c25ec569114d 0x186e19781930b8f 0x1e44ca840d0c25))) (q (q (w 0x5a435e8bc500c2 0x122c23e811109b2 0x5bc07d861b096a 0xcbc04789ff0326) (w 0x160c51c833301de 0xcbc0b7808f0326 0x122a309c5e50666 0x834547461b8232)) (q (w 0x184c30d80fb0c53 0x160c2f28333065e 0x23c4ff819302de 0x9ac13885cc8b07) (w 0x83427f872484e3 0x130c1bb80cd096a 0x33631986710632 0x136426e84231bdd))))) (q (q (q (q (w 0x122c303847d09ff 0x227c3e5800703ca 0x27fc18c88670e4a 0x312c69683728b9b) (w 0x12a423e84370916 0x49c2e684b509b2 0xd241a28a390286 0x27540a7832b019a)) (q (w 0x177c31986bd0c6a 0x49c5708637131e 0x98402d40cd81de 0x17360e3826b04a6) (w 0x8046598d071005 0x17642ed81210b2a 0xfdc2f145e5807e 0x11fc6f7868709b6))) (q (q (w 0x11fc2d68613890a 0x227c30386eb09fe 0x13c4493462b8e4a 0x121423f8bd90bc6) (w 0x2adc26c84db07da 0xddc1a4862b096a 0x6940f482e10b9a 0xaac16582c70b0e)) (q (w 0x170406682950652 0x18d44d689d50286 0x18cc35e86710cba 0x2b8431b898f0bbe) (w 0xde2066c0ef024e 0x13fa13dc2e504f6 0x1f2c13d86070c26 0x2ca2315c725113e)))) (q (q (q (w 0x13c4326c5370af2 0x178c1f6848508fe 0x12d455b84d909b6 0x332315cb690c56) (w 0x3360ac819302de 0x10c433dc5371651 0x26b455b84a90bc6 0x107c211842513aa)) (q (w 0x12d40b689690c6a 0xb41348a8e8da7 0x1b4c1a484c2805b 0xb2369c4b502da) (w 0x18a4195402d8652 0x48401f85af005a 0x17642d186d301b2 0x1c643db88170232))) (q (q (w 0x564066881b1022 0x49c0a2814302ae 0x23c0c9816f0b06 0x1ea40198d7c805b) (w 0x330402d403393ca 0x2792066c20d042a 0x11f451e8583927a 0x33463687c38916)) (q (w 0xaaa4c0c3191223 0x26041958a898066 0x26060b7814302b2 0xcba58dc57100b5) (w 0x4825b4c3191222 0x2f9e23e85b7040e 0x31b45f386fd12fd 0x2fc5b4833306b2)))))) (q (q (q (q (q (w 0x1e7425a8a8901a2 0x244419846fd8e22 0x5bc4c083190dfa 0xb60168193011e) (w 0x1bf60778acb15c1 0x2446254847309b1 0x18cc4b6896302da 0x9c41bc86710cee)) (q (w 0x1bf438c8817096a 0x260609382950652 0x85402d85711041 0x318a544c5af041a) (w 0x168c10685d509ee 0x9ac129862b00b6 0x177c1ba8379068a 0x263c33886bd1b7e))) (q (q (w 0x18cc4ea89ad0cba 0x3bc57086350c6e 0x2604195862b9512 0x26060b78159024e) (w 0x16bc33880ef0bf1 0x17e6199835906ea 0x18407d83af00f1 0x17e41978169047a)) (q (w 0x13cc3434acb852a 0x285c242847f083e 0x12d404384d909b6 0x18142fe8ceb0c32) (w 0x18ac058805304b6 0x19dc4b181a90632 0x36fc2ef802106ea 0x19c4077814b132a)))) (q (q (q (w 0xd642fc83750b5e 0x2b2c198832d0666 0x21e0a7816f1302 0x25b44b18911058d) (w 0xde433886770296 0x3341958271052a 0xd64093879d096a 0x2c4610832e8163)) (q (w 0x1c443c88c6d06b2 0xc3408b810f010e 0x23c0b7802d05be 0x19b41a8402d8326) (w 0x142434583b6810f 0x11e41f584230962 0x11f45c58ab109b2 0xaac2f280fa8163))) (q (q (w 0x43e00b80090162 0xd462ec85951a0d 0xddc0438227021d 0x1bf4165827105c2) (w 0x221418c82950652 0x3bc3f488d511a6 0x1af431b898f0cba 0x2b84319867104f6)) (q (w 0xa72087c829024e 0x10e417086850caa 0x36fc16584230962 0x2ac426c8c5307d6) (w 0x11f45c580b115fa 0xc645df80070916 0x3bc46a88d3110a 0x263c32e80170012))))) (q (q (q (q (w 0x2b8431986bd0c6e 0x20a4093810f0656 0x9dc15880868163 0xb7c37e837906ea) (w 0x18cc338827b0162 0x5645708979115a 0x49c0a2814302ae 0x234c0a7816f0632)) (q (w 0x1ebc0c987370fd2 0xd442d840b19052 0x17341bb410f96ca 0x18cc32e86710596) (w 0x295440542718c6e 0xcbc1ac80fb0102 0x1094476427791aa 0x10641da8aa906a3))) (q (q (w 0x1845e28079081a 0x122c23e811102d2 0x23540b78bbf01f6 0x1ebc07781930e6e) (w 0x64c39b82770646 0x107c34242778f5e 0x245c26e84310786 0x19c435e8c5308f2)) (q (w 0x3bc31b8633131e 0x314c25184d88b9b 0x19c433b899512c6 0x2b8403f8c09122e) (w 0x11f424545cd8b9a 0xd643f585cd0bcb 0x9dc198832d0666 0x234c442816f115a)))) (q (q (q (w 0x1ebc0c987370fd2 0x23c01680b11052 0x1f3449985aa805b 0x2f6436940b19402) (w 0x11cc242841f1196 0x136c1c78431086e 0xd1455b84a909b2 0x18cc26189d50d7a)) (q (w 0x9de25a85c10c6a 0x16c16d8c310e01 0x27fc0b6808101b2 0x2c22d5c2a1024e) (w 0xa84093830504ee 0xb6a058c3050b56 0x2f0c07a847d121a 0x28040b780b1002a))) (q (q (w 0x168c36940b1860a 0x54433838b0cde 0x36408680f50bb2 0x5140ab80b105ae) (w 0x64c0b78319024e 0x3662058c3051402 0x352c02d821503ba 0x2b64499800705b6)) (q (w 0x324c07d427781ea 0x43408882db03f6 0xc144ff85d90bae 0x2b6464980068223) (w 0xcbc03081688b9b 0x17e625a85e680c3 0xddc339843b135a 0x804130805b14be))))))) (q (q (q (q (q (q (w 0xd6419180fb03f6 0x17340d880610666 0x2ea41d280d30bb6 0xa8408885a31ace) (w 0x28044ff819302de 0x3463345fd860a 0x43407a85db03f6 0xcb416b82d506b2)) (q (w 0x27fc05885fd0662 0xb404783051402 0x3d465a82da8163 0x17f650081450d26) (w 0x14ac100826111ed 0xd641918c6d03f6 0x176c2e6869300c2 0x4446b38ba901a6))) (q (q (w 0xc1450089ff0542 0x18ae0fd85da8c33 0xb541ac810d18da 0x17f430c832d05ae) (w 0x23c01683050162 0x17f62b988de8163 0x24cc16d805b03ba 0x28040a2897901ea)) (q (w 0x9845b74619860a 0xc8c07d81fb0402 0x17344bc806106b2 0x359c5d480d30bb6) (w 0x28044ff82a10222 0x1ebc0c98737060a 0x43431587ea8cab 0xcb416b82d506b2)))) (q (q (q (w 0xc1405886190caa 0x2c22016c08f005a 0x2c62ec81210b6a 0x9922b0c5610a9d) (w 0x30c0a346198506 0x15444fc88028c57 0x176405885950126 0x46431d8ae08127)) (q (w 0x2c623e84d90d8e 0x281c155816f0126 0x18ac001806701fa 0x67c09383290186) (w 0x136a049c08f005a 0x208c1bb862b8b02 0x1c1c570867912c6 0x168c2f384c30e12))) (q (q (w 0x2e1c55c46558b3e 0x209440b843712ea 0x19b62618ae10ed6 0x195420085930bb1) (w 0x164e093866d06e6 0x19b42c980c50ca9 0xcac1998127140e 0x10405881208b27)) (q (w 0x2dc4ff8a390022 0x49c5038147017a 0x5bc049859300ca 0x24e016819f011e) (w 0x239c46f821b17f1 0x15b42b4856b1016 0xfb43208697084e 0x234c44284ab07c2))))) (q (q (q (q (w 0x22b404481270163 0x164c4ee88f08b27 0x25a426c848508fe 0x27540778a07115a) (w 0x2b8431986bd0c6a 0x23b22c9c1271052 0x99432ac05b04e6 0xccc1b683770482)) (q (w 0x24c2c9466d8656 0x24e016819f02de 0x25b40b684731679 0x115c55386710c66) (w 0x18f22c9c76b102e 0xaf40f385810a6e 0xfb46df85df0eca 0xd241a28485156e))) (q (q (w 0xdd426c877b0eee 0x19c435e8aa706f2 0x27544d6865d131e 0x25a431a86370c66) (w 0x281c2c980ef15c2 0x2a9c4ee87768cdf 0x18d431989d50ce2 0x281c2c9866f15c2)) (q (w 0x19be09385c10b27 0xccc195820d0ca9 0xa54338837906ea 0x1fac57086fd0c66) (w 0xb7c186866f1052 0x49c047816f0126 0x1bfc3854093805a 0x12a455c896d08fa)))) (q (q (q (w 0x1e7401987ab086e 0xdb232ac34b1aee 0x19be195854f0492 0x19563b181270ca9) (w 0x134036468b8f5e 0x136c1fc867f0c2a 0x89c316896302aa 0x121423f86730cee)) (q (w 0xc3422b8aa718da 0x35dc1a5868b05be 0x1e5c3d087af0ec6 0x49c0cf80890126) (w 0x136016808f02de 0xd2427886070c25 0x18d44d684c30bc6 0x136423e85d90b46))) (q (q (w 0x694036c6330d7a 0x177c65782950596 0xb94170865d131e 0x170457085930c6e) (w 0x1e02049ca0701de 0x15cc2b8877f13a2 0xdb41248a5300b6 0x8643624593865e)) (q (w 0xaa400b805b0c2b 0x1dc42ff81b90bee 0x1e0234bc7650ef6 0x1b4e10a820d1636) (w 0x7941a483450d2d 0x1b4c4ff80fb0902 0x4f409c82a50b26 0x17fa2c9ccaf0eee)))))) (q (q (q (q (q (w 0x168c50b82e505c2 0x21423e85f70bb2 0x89c63c805b1a8a 0x120444f87cb10ca) (w 0xd2c0958129025e 0x24c50385930257 0x1a5e2b687828b27 0x179c30982e50fcd)) (q (w 0x19844b186ff058e 0x163c37286e3142a 0x17642d185570c27 0x1ddc21b86a308fa) (w 0x1dc43bd87650f0a 0x24c2c980ef0256 0xa1c6514093940e 0x155e63c805a8257))) (q (q (w 0xb4026816f0125 0x11cc67e4093811e 0x168c2f389750e0e 0x4bc0b681190bb2) (w 0x13041a584c3102e 0x23c0b780930ed6 0x1b4c1974093805a 0xdd43be833301f6)) (q (w 0xb1c0a58671154e 0x208a2c9c29501de 0x258c26d85e90af2 0x2a9c3398677135a) (w 0x164c3b584c10696 0x24c16f830d195e 0x134016808f02de 0x168c23e8bae8127)))) (q (q (q (w 0x29522c9c5d70bb6 0xc6463c8c6d0f86 0x1c2e0b78adf00b6 0x24e049804d011e) (w 0x13623bdc4c10ec5 0x2efc35e87eb0bca 0xcbc45687d30c66 0x2c447847c38666)) (q (w 0x13642288437090a 0x275435e81530952 0x25a431a86330c5a 0x3bc456812f0fa6) (w 0x5bc0cf80890f86 0x20a450387af0f12 0xb4047804d0126 0x17643708b5e809b))) (q (q (w 0x2ae4254847d0d5e 0xa543c28093886e 0xd2c1958d4f0eee 0x1a5c60040b18666) (w 0x1c02228c7710eca 0x19ca3e1c9ff03b2 0x2fb41bb847d1a8e 0x16c228c45104aa)) (q (w 0xb5c16d82a10f86 0x5b406c80ed01ce 0x12c03280b10986 0x2240938a07028e) (w 0x67c32a83051402 0x1852058c30502de 0xe7230aca011266 0x15cc2b880fb0bca))))) (q (q (q (q (w 0x1d943b889ff0da6 0x185402d82a10f0a 0xcbc1968777060a 0x122a2f2c3330696) (w 0x3ec6c88a55021a 0xc144ff805b18f2 0x6c401e8d608c2b 0x17646b383a508e2)) (q (w 0x25fa32ac3051402 0x5bc32a847d04aa 0x19546e088e08cab 0x67c30a85710ada) (w 0x281c2f28caf140e 0x9a2058c0b102de 0x16a2f2c2190f86 0xa840a385e5136a))) (q (q (w 0x25e230ac3051402 0xb5c19580f500ca 0x19c433646559402 0x364193816d0c66) (w 0xc140b782d70caa 0x185405887af024e 0x4bc04943278162 0x18563c488ad0127)) (q (w 0x1ebc5038655852a 0x23c4657830502de 0x13405883271a92 0x2162016c08f005a) (w 0x213431986bd020a 0x2162026c12702da 0x86c193c8570ad2 0x215a336c71d16de)))) (q (q (q (w 0x19b419747659636 0x203c077871d009a 0x20452a87f08cdb 0x19b41ac832318e6) (w 0x19b63ca885f0e3a 0x13fa3e1c4b51099 0x168c23e85e712b2 0x4e42eb85db0c0a)) (q (w 0x1fc3f8884d19d2 0x130c570808100fa 0x203c42387bd10a2 0xd6463987c3061a) (w 0x134336832d0666 0x1e5438e880f01de 0x1360b7819310be 0x121449344ff833e))) (q (q (w 0xd3421883ed03d2 0x12ac16584d9069e 0x197435e84c3167a 0x18dc31982df13aa) (w 0x1f4c4b486fd0c6a 0x213407784c1025e 0x1ef4428816f052a 0x7a642f876f108e)) (q (w 0xaf455a82350c99 0x10dc1f6848510b6 0x2cf425584d90862 0x18cc4ea89ad0d7a) (w 0x4bc3e989690c6a 0x3bc260884710a2 0x17040b781e9109a 0x1343ca885f0ede))))))))) (q (q (q (q (q (q (q (q (w 0x136016808f101e 0x7a60938b130b55 0x1efc2f3833300c1 0x34c50a85cd0dfe) (w 0x4442d18d670b1e 0xa8442d843703d2 0x217c429816f052a 0x31ca030c3051402)) (q (w 0x1efc0fd81451926 0x43408380f50bb6 0x280442982d705aa 0x12d40304107860a) (w 0x1e54426810710be 0x1c74026808f033e 0x24c4264061805a 0x5bc14a82a110b6))) (q (q (w 0x1dbc2608795060a 0x130a083c85f0326 0x1efc0b680651ab6 0x32bc06c80f5024e) (w 0x28040b7810705ae 0x1dbc2608795060a 0x184083c85f0326 0xb6047802d009a)) (q (w 0x17fc25484390ff9 0x22cc1de8c80809b 0x1863fd8a050ae6 0x9a403089871171) (w 0xb2c0e3804d0bc2 0x275436f865d0692 0xb941708271002e 0x1f4444e86350c6e)))) (q (q (q (w 0x50c194816d0dfa 0x1f3c4578127028a 0xa543cf80ef10d2 0x18632e8404809b) (w 0x7a61ac8a551b61 0xd365098b770432 0x16121a7c5691169 0x284c63c8db1039e)) (q (w 0xd36152834d0fa2 0x37520f4c1e91821 0xaac0f484058436 0x1c9c1a6808100b6) (w 0x1c9c0b7804d0f3e 0x101402d404d9032 0x56419581e98102 0x5640f4833082b3))) (q (q (w 0x213c0cf804d0f3e 0x1360168727117a 0x2ad459e84371171 0x22d20acc63513aa) (w 0x86c25585e90a6e 0x18d413889d5135a 0x281c44e89f50fa6 0x3bc45e87790696)) (q (w 0x9c60b78dd700b6 0x22744fa81590fa5 0x5663bc88bd140e 0xd2c0b78271052a) (w 0x1e7c138c8bd0ef2 0x213c40c804d0326 0x3d43e8404d805a 0x141c16b8145069b))))) (q (q (q (q (w 0x29dc13344059402 0x352c08881cd1752 0x24cc3e889c7028a 0x1014150808100b6) (w 0x280401688b10f3e 0x67c026808f060a 0x1f42088c02d0e4e 0x375c02d89330bca)) (q (w 0x10161828a010542 0x168c4d68a070bcd 0x49c0b685d90c6a 0xb5c65780d9021a) (w 0x1e7c182816f080a 0x213c0c987790696 0xb40888405917a 0x1cc2016c04d011e))) (q (q (w 0x23e2b6804d8102 0x18431b411180b6 0x30c0a3816d0c8a 0xcba283c295024e) (w 0x163e2e385859a7e 0xc8c2e3cc5d0705 0x3bc28385858b0a 0x43a2e6c9ff02de)) (q (w 0x24c41280fb0c36 0x17343b58119102e 0x27fc14a819502de 0x444503830b1a66) (w 0x982087c1950332 0x153c4f245cd8646 0x31b411c82451a76 0x17861c185b70402)))) (q (q (q (w 0x15a42b5839d0f55 0x1e742f087a90066 0x1dec3cb878b0f1e 0x5bc185810f0f5e) (w 0x2a4c3e9410f832a 0x23ac3c185e1890e 0x121c5528d0a8bcb 0x186e31986bd09b2)) (q (w 0x19363e980810e1d 0x281c21d856d0bc9 0x1732336c05b151e 0xa141658383038e) (w 0xa5431b861b0cba 0x16122e6cd3301de 0x16160b787d30efa 0x161230dc48709b1))) (q (q (w 0x141c503858f0b9a 0x34322c2c16f01de 0x197c10689630c36 0xc1c1be82c7065e) (w 0x3bc283858505be 0x281c14a819902de 0x73c5444507832a 0x27e413382650f6e)) (q (w 0x10dc41282a518ba 0x1dac40b812f1572 0x19b4283881d1352 0x6640ca816f140e) (w 0x121c39a4507821e 0xcc2bb87aa8b0b 0x1eb43bd84870f52 0x43c28385778f5e)))))) (q (q (q (q (q (w 0x122c148410f832a 0x130c199832b0706 0x136423e830b137a 0x15b447686330d7a) (w 0x2a3c02d843b0c9a 0xccc2e34507940e 0xc2c2e08c410986 0x99c0e885b08b1f)) (q (w 0x86c1bf8d190b8f 0x2b840938331065a 0x1704620816f0b1e 0xd444b4458f8616) (w 0x1e2439b88ad025e 0x6540b780ef0b1e 0x27ec19543518332 0x4645c88ce9163e))) (q (q (w 0x43c2838a0706a2 0xd460b781950332 0x80409083df008d 0x16dc00280bd016e) (w 0x160c51e814708fa 0xcb4195838300ca 0xc2c1a887af0f1e 0x6640ca816f0632)) (q (w 0x276c4774351821e 0x1e1c59e842f086e 0x121c47288dd11e6 0x1af426c85710ae6) (w 0x193431a863313aa 0x16c5038a8f0876 0x179c2d4843e8a0f 0xcb434e83330cd6)))) (q (q (q (w 0x1fc09381291a82 0x26544d68ae108ee 0x1b1c35e86bf0c76 0x1f2c432848709b2) (w 0x3bc45587770e4a 0x2ad411a867a8253 0x2adc21b88ef057a 0x4bc59e8105083e)) (q (w 0x11fc46787870e6a 0x136c26c8487090a 0x26b44c786bd0bbe 0x18d431b863313aa) (w 0x31dc3698cee887f 0x86c1bf878504ce 0x121c198832d0d46 0x1f4c5708787024e))) (q (q (w 0x5bc0778129087e 0x14dc1f8863c8253 0xad40f88525046a 0x17242e285e30bce) (w 0x10bc2188ab715c6 0x2ae44b689ad1212 0x4bc35e86bf0d82 0x1dac413881709b2)) (q (w 0x206c3da88111352 0x4a6503816f0252 0x1e2441485e11159 0x5bc503812911e6) (w 0xd442bb816f0a0e 0x43e0cc8195021e 0x4a626d8425114d 0x1f3427483231585))))) (q (q (q (q (w 0x3ec56c8d831aea 0xbf44ff8a0116fe 0x12f445241f18542 0x18ec2d581f106a3) (w 0xbf439281290d8e 0x1e0c04988e88253 0x1c3c049873283e3 0xbf408281f08127)) (q (w 0x16a1bfc2a1052a 0x2e0c63084bd8ada 0x7c42f383a50666 0x280458385a31ace) (w 0xa8414a82fd13fe 0x141e1bf86bf135a 0x14965dd82391505 0xb6c2eb81fb01f6))) (q (q (w 0x16ac283810d1752 0x24c1bf86c70c76 0x5bc14a82a10252 0xbf44ff8199032a) (w 0x340e281ac8127 0x43407a8b9103f6 0x280416b82d5137a 0x23c2094c2fd13fe)) (q (w 0xa5415080930c2a 0x6540b78a070252 0x24e016810f05fa 0x5b400f807d0fc5) (w 0x10dc59e86b30c76 0x23bc4558687025e 0x220446787e50f0e 0x107c211848708fe)))) (q (q (q (w 0x318a094c4db09b2 0x16c69989fd18ba 0x4bc632437f8102 0x1c3c3928733090e) (w 0x10dc59e45078e6a 0x22843be88cd12da 0x141c094837f0d7a 0x1cda094c2a1140e)) (q (w 0x4a609488d506fe 0x22ac097843f02d9 0x34b221fc4870f0e 0xdcc0d68ad11a3e) (w 0x141a2bbc2d515a6 0x179c2bb8d2906fe 0x5b4093832d0666 0x1b1c35f863b135a))) (q (q (w 0x3644de843f09b2 0x10fe0948a0705ae 0x121c2c7c12f1529 0x10fc3c488f3115a) (w 0xb5c06c80f5140e 0x6540b780930252 0x43c17e8a010332 0x31845e94093805a)) (q (w 0x2fd221fc7a30f32 0xb5c196832b01ea 0x1e3c3cc8383087e 0x43c17e8a010126) (w 0x121c4754093805a 0x16a626d84d9084a 0xa142d5cd7304c1 0x2eec2088a048b6f))))))) (q (q (q (q (q (q (w 0x16dc50945cd9a66 0xf840e385cd1b62 0x275432e84ab0596 0x27d43e986350c6e) (w 0x3bc3bc8a07113a 0x1c9c14a879f1032 0x4bc21d85568b6f 0xc1c37e8db1024e)) (q (w 0x1de414a85b705be 0x36c22abc8190f3e 0x276c45945b78a56 0x37546ed8de3085e) (w 0x3bc45e81590666 0x10dc1998dda8b9b 0x22f4077889d02b2 0x1e7c40c85cd1172))) (q (q (w 0x6540cc80930aae 0x28120acc16f005a 0x178610685cd842a 0xc1c1be832b1b62) (w 0x6540b7855702b2 0x56601680930332 0x56417e88b106fd 0x66404987270f3e)) (q (w 0x8345b7402d805a 0x6944a98cea8127 0xff416585df0166 0x4640778ae118a6) (w 0x265436386610c76 0x56623e84d90d7a 0x26b42f385e309e2 0x11f42d184d90d7e)))) (q (q (q (w 0x1f467485db0bae 0x14ac28c407d80fe 0x20403e805a834b 0x27fc14a831901f6) (w 0x11b42de407d8126 0x12bc03e437d8bb2 0x5c0ac407d829e 0x86467480150bb6)) (q (w 0x56624087290632 0x10ec1bfc0851811 0x2b84029815900b6 0xd241a281b900da) (w 0xa9407d848103ca 0x1c4c38f89ff052a 0x1b638c8a390e52 0x10dc23e8b390c25))) (q (q (w 0x1b439987250d46 0x1c4c38f814f052a 0x12bc38c80ef0e52 0x144c2d8406d80fa) (w 0x25e42eb81cf0b2a 0x16c10c821b19d2 0x27fc15280fb0102 0x11f41be407d8126)) (q (w 0x1f425788f10d46 0x20a439b80ef115a 0xcbc0b784ff00da 0xb40cf815d02b6) (w 0x16a44a988aa80db 0x121c44088cf0fca 0x1f6346826b05d6 0x16c10c8949002e))))) (q (q (q (q (w 0x5740ad832f095e 0x2b4c0b7819f005a 0xb8a00bc08100da 0x13644af81cb0282) (w 0xc6400b885d090e 0x53c01684af02de 0x16a00bc06d033e 0x26a4175897109ce)) (q (w 0x1b40cf816f002e 0x67c03f807c802f 0x1f60b7802d095e 0x216c24386a31099) (w 0x1f45b7407f90ba 0x12bc0b780ef00fe 0x14d4410407d805a 0x26b410d858d0bc6))) (q (q (w 0x1af435f805b142a 0x26a469a84d912e2 0x5bc00b807d104a 0x56c1978295095e) (w 0x1b4016819f02ba 0x121c1748658802f 0x217c41488f301de 0x12bc14a806d002e)) (q (w 0x1b4000816f005a 0x5e0c984ce8003 0x160a000c02d0002 0x56c197831915be) (w 0x1f60cf806d82ba 0x1f40c9868b0e15 0x1e543d7802d02de 0x2454388407d8002)))) (q (q (q (w 0x1b1c3b186790326 0x121c17484d908ae 0x1e543c8807d0f5a 0x12bc0b780010f5e) (w 0x56c1964001805a 0x1fe267807d82ba 0x297a000c02d0002 0x23439580fb041a)) (q (w 0x258c33884db06f2 0x3bc163865f0296 0x18a42d74093852a 0x5740ad832f0126) (w 0x12bc0b7819f09fe 0x418682df005a 0xb403f802d002e 0x24e0408584802f))) (q (q (w 0x99c4b1805b09b2 0x50607782c70cbe 0x1b1c33c8bf306f1 0x203c38c89a909b2) (w 0x12bc0b781930282 0x31f414a82df005a 0x400b831103fa 0x245200bc02d099e)) (q (w 0x121c26c86c70cf2 0x334636830d0f5a 0x64c0ad832f0e22 0x1e54257816f02ba) (w 0x1fc00b8791099e 0x359a000c02d0002 0x204329401788da 0x83410a805b0e2e)))))) (q (q (q (q (q (w 0xb6c0fd80fb0472 0x17642eb847d021a 0x5bc2e083051882 0x64c0008017053e) (w 0xb40ad815d065e 0x5062438966819b 0x24cc5bb80150d92 0x5bc4b38bc282b3)) (q (w 0x24c0e5c1930002 0x5740c9815900b6 0x24e0b7802d0002 0x24c39b814111e5) (w 0x24e0c9800102de 0x24ba0a0cccf0e69 0x121c5d184d9193a 0x64c257816f0282))) (q (q (w 0xc0408582df005a 0xa7c06682a10126 0x15c442b41418002 0x31d410a876482b3) (w 0x574197814118e6 0x24c180802d02b6 0x24e000829f019a 0x67c00080b1020d)) (q (w 0x33432a88f0819b 0xc1415084af02de 0x33601680930002 0x40b78a0d01d5) (w 0x3ae0668093033e 0x1e1c1a58343154d 0x42c0f7885d11e6 0x12bc0b780eb05be)))) (q (q (q (w 0x1fc066802d0126 0x1b40584093805a 0xb400087950f5e 0x72c3b1406d8126) (w 0x19ac2e4834b05be 0x1afc36089ad1212 0x1eb4513848709b2 0x5bc15087ab00da)) (q (w 0x1e543d78001095e 0xb403f802d0126 0x1b60ca84ce8003 0x1c9a000c02d0002) (w 0x64c0ad832f03d2 0xb4000879f02ba 0x1e7c138884e8127 0x271a049c0930002))) (q (q (w 0xb6c197805b03ae 0x4340ae815b0102 0x10142ec819f0e4e 0x206414f8017060a) (w 0xb4000879f0126 0x11640c98726802f 0x24e000816f07f6 0x22ec427803b0f3d)) (q (w 0x2ffc2e6403b8e4e 0xcbc01d83011b62 0x5bc0ae819302b6 0x22f400b8093099e) (w 0xb403f802d0002 0x23da000c02d00da 0xf6c25040178a56 0xb62ec85d708ce))))) (q (q (q (q (w 0x229a01dc4b50d45 0x1fe02d806d8ada 0x1d0a049c56d0eb5 0x1d1a058ca2f17de) (w 0x1cea066ca2f14ce 0x16a075cda901c6 0xa1c6b641078126 0x7140068d948217)) (q (w 0x56c05c82aa8283 0x3ea0e5c35d0286 0x1ea20f4c7690916 0x19e449a88230dfa) (w 0x26c20d84db0d8e 0xb7c08a80fb048a 0x327c02f8a8d095e 0x51c2d980b91376))) (q (q (w 0x72c4db82ab033e 0x5bc09383250186 0x1e208ac001052a 0x34411181690aba) (w 0x17cc155823f0016 0x7a419742718172 0x11f40f4c35d136e 0x2c2405f8120854b)) (q (w 0x2a344dd85b90556 0x3ea171c041061a 0xd0e19782eb8ed2 0x20438e437d936e) (w 0xa960e582a487f7 0x203c4dd82df0df9 0x30c08a82ab0f2a 0x3ec1ad837d024e)))) (q (q (q (w 0x5bc152819f05c6 0x379c000829500b6 0x142c61e42a588fa 0x27643d585b31b42) (w 0x2b3c3b1879d096e 0xefc20c83b50232 0xc0078b8b0852 0x34ec24e849b022e)) (q (w 0x4540a389b7033e 0xca419280c30396 0x456000816f024e 0xe6c00981310555) (w 0x127424d8271168e 0x26dc19781e90397 0x3ea0f4c35d0326 0x30e464f42e385c6))) (q (q (w 0x1da417143298172 0x15b40f8437d936e 0x15742f984af03e3 0x4c0058b8b0446) (w 0x1da414a805b0556 0xdf424d81170652 0x40b789b7065e 0xb8e6f382e287fb)) (q (w 0x2e2c202c55d1c29 0x21fc295839b0dda 0x27fc24d85b31b42 0x120613988e888b3) (w 0x11640f884b70d2d 0xb8c08b89ff01f6 0x1fc1fe835b0646 0x40b781e9033e)))))))) (q (q (w 0x16c1528115052a 0x176c29682ea83d3 0x1b1c33c8a0f05be 0x9c42578b4709b2) (w 0x72c1ae832f00b6 0xd740c9832f0e22 0x72e3cc87a302de 0x3a407881331579)) (q (w 0x1a8c2b88ab9094e 0xca41f587ab086e 0xcbc1be849b1716 0x1e8c3c5879100b6) (w 0x136435e896d0f32 0x3a63ce8763096e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1135009921240342615),(3,125355869667463),(6,125355869667467),(8,125355869667475),(10,657604719695413264),(11,136904835449001),(14,12886425686),(18,12483739734),(19,103375185313602399407587400),(22,1121530462466408600),(25,1990686),(27,693282995252667918627511648273),(28,704559),(29,309519770017737215563647942678),(34,7822338328240803946633),(38,79172353777695),(39,480499473145944359174848778923432426545168),(42,1425494),(45,1425454),(48,1896107256035295254),(54,737327),(62,995398333932773533),(63,1425498),(67,2515266397298923014271456770277404),(71,9664061471),(73,10200932376),(85,1040455771153162409),(86,12987052816778589241376),(88,1116992773347090489),(92,1139547611231649980),(93,9187577560622870315190),(99,116010960470195),(101,703177750965524787600633831443),(102,1116998270905163831),(110,837757502158413910),(114,79170608947231),(116,12706380418676729224227743083557194730017859345479106509930526),(117,819738700904062999),(124,12215058583),(125,125356339462312),(130,106390084321065885076029457),(131,11678187544),(133,100617059377297),(135,623980117370530091627346403415),(136,11678122015),(138,22746760357062689629082492742633645691743370747951),(140,14564114486),(148,23021416343095400458760059978073857048005549752351),(149,96218610016391),(152,1139547611231699156),(160,125355869692072),(164,12483526811),(165,3383607),(168,51675705947773902220299130318660821021),(172,128655745876015),(178,15704399958),(188,79167052046361),(200,9664208929),(209,80273610948643),(210,1121523314097201318),(213,4125806661722910743014263376384913609589063714),(214,873790146729820294),(215,873792345753075846),(216,873796743799586950),(217,124804368777350),(218,53332085841953),(220,14905419600110310195234),(221,873791246241448070),(222,873793445264703622),(226,13087637672),(229,189339822797894233959834713893613297070527687275585566),(239,819750800968704134),(240,73148498426726920123383975),(241,1035927981128999046),(244,2776704145149254105116538207646947631870517279),(247,2810231487028109254308088269959878723219677216),(248,2776772201123650248693240481852584991884836895),(261,10994736874783114616842),(267,4464634531228745654297),(272,111612913737874),(273,1053937981860438154),(274,1053944579131490442),(280,33798608172834084806772845579824859166915435003938),(296,282270278373146871828672757766),(303,1049434931854647462),(305,8597223194668955984042),(311,122105197422654854925770786),(314,864786795630829615),(315,564557181985426453446840754311),(316,9335174031210683621558),(317,11806208971389213605905),(318,11677868118),(327,62871226953405925453602956),(333,11289920813158069854226),(334,11289920815357093109778),(338,338953142718414807753483667925652787109975),(339,100065759379479),(340,14942159963120948469778),(341,133053122240658),(342,133053390676114),(347,212523165492200682788326650029407069528578917757329434),(348,114859759342597481028821024),(350,517249969341432039186687935647780430217282),(353,2028404384168122559704495900844050),(369,5132066189152146416907261819691153),(375,11806208973589042167833),(393,8458542304514273450104985848602655),(403,15705047104),(404,9335174031209139765404),(417,68915708536077126036947098),(422,6752197464743610499168),(423,15704399968),(424,1917018),(441,133605830836370),(447,122407096840666035289055259),(453,80273610948675),(462,156547503123621811077211596800598703620128),(463,14794739153262386675778),(465,138554237280443),(469,16711983256),(475,1468229558448218118),(479,8486439133692984574086),(480,1121523314298642585),(486,1058472918307430573),(489,1117019716348870822),(497,1486246156249423882),(500,128656552321162),(509,864770297587687455),(512,14564352146),(514,139103993176234),(516,1026942225639678146),(520,129206173704365),(533,1026937277300359313),(538,52174511276858908223245567086349860904),(541,79170877382687),(542,9335174031210347692209),(543,869293146252656670),(544,139104060145757),(545,16242082003),(546,14228807826),(547,16242073746),(548,29319845736440270149992480),(549,3732416480631746550397719739105311),(552,186340729748499739407115380126409080604296593811783686),(553,15705358422),(554,1121529913046376658),(555,37782510927659966457446429),(556,626472924476768431873543446681),(576,1089933786348920879),(581,9187451429042682929305),(584,6752197464743073595478),(585,626472924476817976968210743453),(586,8929061902373466005673),(588,66497856833787026402869393),(604,27506309415048039130251290),(606,1425521),(609,710652844971044110869247524896),(616,12987016787981636993041),(619,12987070831177367224400),(625,194620672491619),(628,16242229475),(629,16242262243),(643,41210976598737292929888115818592722960),(647,511805285337479959051515661745160391819330),(655,2454431560583041301546289728946210),(656,70729097265498520043225259),(658,869297544769151130),(659,13282160193960348811304),(663,128108541313192),(664,136355079848104),(668,69293514628534381390676508779802746962),(671,12987642820766038949920),(678,1121523315976298665),(684,7121271970452110311568),(685,13429734148749316948012),(688,1058458625931321514),(690,130307833036971),(691,138554371571884),(698,869298093920854161),(699,343045836853263882442530279891307123064966),(703,931027628072796158036596424736),(711,240188176272918665578061996054),(713,616564264050621847800773845009),(723,13872496542212319518776),(725,58337570707450174591328422),(726,13724918087124272185396),(727,100067102228534),(728,1917158),(731,1121524415823446112),(733,136355885498580),(734,138554908754132),(735,138555110105300),(739,128654673043625),(743,76473561164692741804105885),(751,188022327369750),(752,102815948431456),(754,41209232202558450366265775935877021727),(762,1121502422369714342),(763,14351864145614343323654),(764,14020088509750865256508),(765,6715317470896962609180),(766,138553901154351),(767,14315123789751604543522),(768,2312442300355490579888528234397714),(769,14942159955973048975366),(770,15089733908562725388294),(771,15089887040847405711394),(772,309521584070576447955929595929),(773,3514655),(774,3547451),(775,4464580488031405129753),(776,9664380975),(779,13024194045784655093786),(780,96218878656657),(781,12987052816778924843040),(785,3449113),(786,3514649),(787,3547417),(789,12987016787981905567776),(790,3416349),(791,3514653),(792,3547421),(793,3383583),(796,1121515066820493479),(797,3547423),(798,2271899778577775211286597128749090),(799,11678122070),(800,14499591248083033849922),(801,3187043),(802,102816082608267),(803,14352026281799475060742),(804,214019743157674430025922052971258104918595119113035782),(805,2150183021712667094620374800023562),(807,2711851),(808,3186995),(811,36272091640008663909163026),(814,3449143),(816,3547447),(817,3383611),(818,3416379),(821,14020088512500852293692),(823,623992811645083417736570552476),(828,3547457),(830,2028448957264014187361744988487686),(831,14647165200672710262850),(832,869291496448458905),(833,3318087),(834,14942313105852063088706),(835,15052993570294320398402),(836,3318097),(840,32040223946946570214768650),(841,80273610948638),(842,1121502422637977753),(843,10469367836),(844,1035908187906162790),(845,824256599686324374),(847,1139547611231781084),(849,284755528881373903497283764246),(850,128108541313191),(852,1089951383434608754),(853,2842945),(854,2842911),(856,3514715),(860,14905473674646081077292),(861,80273610948720),(865,37782916796576829731733536),(866,702641815480746012),(868,1116972981198831736),(870,309514329630138465305336471574),(874,1058470170803429515),(876,1053922586415644778),(877,9334921798841869369497),(878,37783212025555599678210098),(879,3416435),(880,3449203),(886,15705358563),(889,93696068076206599713513494),(890,26296350451642499535708185),(893,3579060201952221806617),(894,26296202859679909463449626),(896,76171514204267914326376615),(897,11585118278274758623261),(898,102816149790893),(906,4464548965583463874585),(912,86441553801713006451875865),(927,684627416971264024),(928,12618090910408166268998),(946,128655746777152),(947,11806208973589243494429),(948,102816015556779),(953,76169447916704787198115996),(966,1135043453593067613),(967,106115557187614),(984,127008761110663),(985,9335169527061232976044),(989,102266125484090),(991,864771402066083904),(992,34760011924705551143452694),(994,1896081970556502072),(996,11544100950),(998,80273610948698),(1000,80273610948704),(1001,86441553801710807428620317),(1003,133605831188693),(1005,133605831123122),(1007,626472924144776597936163848386),(1008,188591442671487147958897042823464713310313705302925344),(1011,123617277192009961460531234),(1013,138550009200764),(1015,127558852468871),(1025,1917102),(1028,63169953139549035506647062),(1047,9298028310144627245212),(1060,1139531664957218976),(1078,106114617548970),(1083,869289846577012881),(1086,1099011912292032595),(1087,134156727894228),(1131,8357145076113027251948350610014240),(1146,9298280542512233480376),(1147,1884334),(1148,1425511),(1149,2629919),(1150,1445673074652561430),(1151,11437373169657520209951),(1152,136349643309145),(1153,10551947470165694996502),(1154,86447346525242053827764246),(1155,102816283074587),(1156,3449209),(1157,36573843362462369216593952),(1159,1094503917638443206),(1161,36574286124867380446691360),(1164,2892063),(1165,3088695),(1166,1589839395724034140),(1167,1589803657770450970),(1168,1035907085978312785),(1169,79171347423262),(1170,6936818046562217615533),(1171,2028448957264014187371642338213922),(1172,15839617219),(1173,100615380738099),(1174,136351119515694),(1176,129205167055014),(1178,11806425149669892284448),(1179,85769423954013),(1180,86441553801713007995387935),(1181,702623118883528763),(1182,1058439924568932382),(1183,828762948696744083),(1184,101167352135703),(1185,12987016787981636935697),(1186,1884267),(1187,869294795520090166),(1188,8965991420966902775942),(1189,96718529974000387191210001),(1190,11437526296992653131814),(1191,139104596893867),(1192,37781330205425513064038426),(1194,1044962122311065775),(1195,1139547611231568050),(1197,1139513522008596634),(1198,80273610948694),(1200,55314591967526261657600136),(1201,3514721),(1202,2892097),(1204,29319845686869884500394006),(1205,3121473),(1206,3383643),(1207,869287647553724561),(1209,2580767),(1210,37783211917454912755327005),(1211,15436316700),(1212,1134987379708313724),(1213,1040432681274515591),(1214,1040432131049119914),(1215,29319845722916825407553568),(1217,1094478076094660755),(1218,2629943),(1219,13651113095329869389874),(1220,2810167),(1221,1292563883072208918),(1222,16980418780),(1223,3449175),(1224,2810143),(1225,26599578080260235488083990),(1226,3383639),(1227,3088727),(1228,9298217483319410770074),(1229,1292563332980850710),(1230,100065961238662),(1231,96768768712843),(1232,869298093920985248),(1233,1139516820342284448),(1234,1116998272918667321),(1235,1040432131183337622),(1236,136351656386614),(1237,2892119),(1238,3416445),(1239,1116998272918749241),(1240,138551418560636),(1241,14315123807345938333762),(1243,16980418748),(1244,1621353595046060072),(1245,1139547611231617208),(1246,869297544769192109),(1247,133606032556210),(1248,16309330098),(1249,846779546229497995),(1250,103366643826827),(1252,1058448728581857446),(1253,1062978718233223343),(1254,18136064262251954405949466),(1255,1139547611231699122),(1256,1094504467595583658),(1257,127005875372207),(1258,3416411),(1259,2842967),(1263,1139547611231748312),(1264,126457260597382),(1265,1884355),(1266,1916958),(1267,127005875364010),(1268,1134992872366907451),(1269,8486340029205837258813),(1270,8929061886975671803965),(1271,12618009843415447429145),(1272,15503745190),(1273,783706608773414958),(1274,85768349671451),(1275,16309330130),(1278,106115154436265),(1279,16711983288),(1280,842274297670213779),(1281,1121523865061171383),(1282,15704899680),(1283,16912711773),(1284,129206173802669),(1285,14295900304),(1288,11745411121),(1290,3383667),(1292,2332704912893443004169322554933270),(1293,3039543),(1294,103366643761203),(1295,19647258443769736931311642),(1296,9150454358654328242328),(1297,2028404384168011861222355525255174),(1298,13872496542762679066649),(1299,1135043453391888414),(1300,102816283836477),(1301,55616491363022193669849224),(1302,977373487780929670),(1304,76169447916704787466649756),(1305,6863008486290155315225),(1306,11585073224686030372890),(1307,3121467),(1309,129207784136843),(1310,37782510927672060481372190),(1311,11744403495),(1312,134705007132828),(1313,129205167063215),(1314,139102985822269),(1315,864757652734271518),(1316,79171280035871),(1317,9664462895),(1318,139100838338653),(1319,130303873360042),(1320,842270998598623402),(1321,12685009069),(1322,11745444009),(1323,11585073225236054728730),(1324,1860004240370647062),(1325,1693481561116835896),(1326,1139544860908855483),(1327,95667175825457),(1328,869298093920878737),(1329,1396207697464320022),(1330,819690869933613103),(1332,8412710712439907877058),(1333,96768768565387),(1334,864795044787658908),(1335,1116998273120706712),(1336,1058449279075868826),(1337,13872496542762007986201),(1338,8929021365024385925136),(1339,1121515066820534441),(1340,129204361674891),(1341,8670996651920387014850),(1342,8486326530506415587462),(1343,1094477526070509718),(1344,1094477526070542490),(1345,869297544030929050),(1346,106115221528736),(1347,139104060383445),(1349,12986944727638752886809),(1350,136905573990569),(1351,819750799357165599),(1352,1292581477406097430),(1353,1292586425544015904),(1355,10551929440923711389721),(1356,11585118260681431556122),(1357,1094498968359362743),(1358,27808651491856696322809878),(1359,1292566082363932698),(1360,7121276478999942758446),(1361,139104597278893),(1362,125906430140503),(1363,11806479192865420607517),(1364,29319698144468883111936022),(1365,869298094524833945),(1366,2028466291749516060052333485178886),(1367,69823878671836992849109138),(1368,29319698112917294823981078),(1369,10551803340134145040406),(1371,12765709902292852490266),(1372,29319845736440270149648410),(1373,35063091961364546388115530),(1374,32039338462675541940060166),(1375,1099011914909311159),(1376,12765561280205473407007),(1377,129207784259723),(1378,3514711),(1379,1544765462205054998),(1380,1396214294534086678),(1382,16926990841650492131721238),(1383,26599578080272879938953242),(1384,8966176068551893532811),(1385,138555110088899),(1386,1040428282691272873),(1387,1040432130579177622),(1388,100616656593031),(1389,869297544769020057),(1390,1139516820946133145),(1391,385054),(1392,10551929453568162258970),(1394,1121530462130856089),(1395,10551947485558790660121),(1396,127008761045127),(1397,138554169999484),(1398,1950088878576943126),(1399,109413756493959),(1400,1121523865061089449),(1401,8486331036855090659496),(1402,309521584070535900715876286496),(1403,2515308503280075497729613917339700),(1404,10588976081698453446681),(1405,1121523315976634537),(1406,12618090910408166268950),(1407,136904701657289),(1408,1053968766440915078),(1409,106114683740217),(1410,101167352135815),(1411,1121530462130938039),(1412,116560246309013),(1413,869298643206905942),(1414,1139540462862344379),(1415,74053679865639836947251232),(1416,254561619508853917268165880032996651958288),(1417,1292583676697788442),(1418,104576400452743212436971546),(1419,940939013525403965817992208413),(1420,1292568831210225696),(1421,1425515),(1422,1139544860908806301),(1424,73449401725068866288173190),(1425,68726993723485),(1426,12617969311018800898073),(1427,849303339624973870246088081440),(1428,2271899778577775247328590166507564),(1429,2271899778577775247328590166507581),(1430,13651113095330674655303),(1431,7626953570371634206016490371997718),(1432,32947139632030936394186758),(1433,1044962120431968425),(1434,1288114707726852118),(1435,10552235715936553009183),(1436,136903694680181),(1437,114857140314784724117061689),(1438,12765709898993713274909),(1439,102816082665617),(1440,15704965174),(1441,29319808829428677921341469),(1442,931039717331005828323848421448),(1443,9335079443521531822237),(1444,8707921672960638042284),(1445,1558357077675171922),(1446,27808651550416138681237526),(1447,11806353092076122865689),(1448,1878069771875745884),(1449,1558361479949549659),(1450,170159794802593255868650828357602610855967),(1451,34760233285634986286137366),(1452,29319808829438021958082586),(1453,1094504467595583690),(1454,1121523865060974745),(1456,1000292125438272184708288053282),(1457,56826044448500371395133588),(1458,1121523315305160857),(1459,2515266406971510306941989988876316),(1461,1715924790516842528),(1462,37783211944482009621430304),(1464,29319845722916825407619104),(1465,1121523315305357481),(1466,76473192009122789901680778),(1467,846779546028187787),(1468,1058449279075721355),(1469,9298217483320551882939),(1470,1058449279075852442),(1471,1058452027854921882),(1472,1094477526137757862),(1473,1121502422705299632),(1474,8929061901822569136274),(1476,1139544858761240749),(1477,9187505488733100589209),(1478,1121502421899804825),(1479,1139539913106604205),(1481,11806479192865622130720),(1482,11806479192865622065184),(1483,1139539913106481325),(1484,8929070911221921112234),(1485,1089974476467519658),(1486,3579060207452397232153),(1487,842273746773524627),(1488,1139539913106366621),(1490,1121523315305275561),(1491,65288783422205408773849233),(1492,138554908754137),(1493,309514329630174497402702397472),(1494,76171514204269011489194167),(1496,1099011915513651378),(1497,86441553675610017862246425),(1498,1094478076094898330),(1499,6494033124652764766344),(1500,842270998732841130),(1501,869297544769175725),(1502,73450729886136926427529384),(1503,1135009922045796476),(1504,8670987639222433071242),(1506,111611974123661),(1507,121509726724252),(1508,61816607172050968150277726847409750098),(1509,76473745672681269380055234),(1510,1139544861915447469),(1511,12765561280206010277917),(1512,116009685147786),(1513,1425438),(1514,869298094524833937),(1515,1121502422705299616),(1516,297140974714950986839901093940),(1517,1026942225639629000),(1518,127006881923177),(1519,57128644878783260614418486),(1520,15975290227836303171606),(1521,12654903332112488210463),(1522,1094477525197996179),(1524,1062978718233125003),(1525,846779546028163211),(1528,1058448728716075162),(1531,309514329630138468605683433504),(1532,1094503917571096746),(1533,106114617491601),(1536,19948973277228446670471174),(1537,127005405601961),(1538,11806479223652350337056),(1539,117269494144196338226946082),(1540,122407096840658888262115334),(1541,1035927981598785670),(1542,12214657078),(1543,15436529718),(1544,103366643761299),(1545,869296444452053046),(1546,133605831155925),(1547,12214255663),(1548,12215238710),(1549,1090000317876617386),(1550,1094503917571219669),(1551,702614870398582801),(1553,5050894460773731803735194545209366),(1554,571996609764109550677930729494),(1555,130303940485293),(1556,1135012671898656924),(1557,873796744135131270),(1558,8966135548799832473746),(1559,8633913996643820191879),(1560,1040432681274695830),(1561,1026921331898515606),(1562,8523413684433464967302),(1563,127008157278374),(1565,1139544860371943580),(1567,111829918476942290041921591),(1568,15369437304),(1569,11437499272096421175334),(1570,1121530463070388391),(1572,1067464173972308107),(1574,1139531665762648237),(1575,9335174031210683580598),(1576,127008761045161),(1577,12617969311018801094687),(1578,12886081569),(1579,15436914801),(1580,1884389),(1581,12987070831177165439005),(1582,125357279027375),(1583,12885426223),(1584,68915929924027608517173394),(1585,1026917483809177768),(1588,842269899086954526),(1589,100617059385479),(1590,11544100894),(1591,9335169527061300076717),(1592,1139547061408858300),(1593,105564660367424),(1595,1135043461848514738),(1596,102816082665626),(1597,102816283992218),(1599,1040422783455133831),(1600,1094503917571063974),(1601,1094503917638443174),(1602,101716571013289),(1603,127008760971335),(1604,9335142475223409205418),(1605,14832787602),(1606,837765749569536138),(1607,1139539913509134509),(1608,1139539913509036205),(1610,12416573609),(1611,1134992874514653275),(1612,837755298839748666),(1613,138548934877277),(1614,9298248963432396005392),(1615,1139547611231781052),(1616,1139544861848338604),(1617,96768768680071),(1618,127005338452103),(1619,15704752156),(1620,1058448728514551943),(1621,1058448729185837225),(1622,1121502421899878560),(1623,9298023807094353002650),(1624,127005405601927),(1625,96768768532615),(1627,128656552321179),(1628,130303873360038),(1629,1139516821147680944),(1630,15704317982),(1631,9335174003719671251113),(1633,68725987057694),(1634,1094503917571219657),(1635,10201538649),(1636,136349643120727),(1637,73146875099735434166681735),(1638,869295345141883040),(1640,16644243545),(1641,1053925882802675799),(1642,1089954680358510679),(1643,1139516820946280621),(1644,869292046606991390),(1645,1089973376754573478),(1646,129204428857517),(1647,869298643206905886),(1648,626464157735231702525732356240),(1649,1121502422503882782),(1650,129208119345182),(1652,15637799081),(1653,1825580289944514897476308764278790),(1654,127555698098265),(1656,58639839069350577686372486),(1657,14564303000),(1658,106114214731921),(1659,37783211921949165929889821),(1661,74960522106096258035064984),(1663,11812593703),(1664,869291496851218592),(1665,134156727894237),(1666,7121271967153038532638),(1667,1135036313881641130),(1668,8412589092158076944518),(1670,136350985945208),(1671,1540294300922478614),(1672,1540364119910842390),(1673,1135040155125456982),(1674,85772310077578),(1675,1049431082355728518),(1676,68915893012529460567990440),(1677,846779546229465235),(1678,9298276039463032807607),(1680,13651113095330339184727),(1681,1067456478330634413),(1682,109411608748178),(1683,1053967119187042476),(1685,9298276038909652959349),(1686,15235121320),(1687,9150625516330956480680),(1688,68915929829445968357048454),(1689,869297544769167533),(1691,869298094524981417),(1692,1121502422705234089),(1693,914334090999971996),(1694,103367400738063698075312153),(1697,12987016787981905428497),(1701,8412557564211637756058),(1702,1026926829926490257),(1703,1094478076094898346),(1704,1094477526137757831),(1705,8412544060559849742471),(1706,18777373889419200718953653516160606242),(1707,100617126535303),(1708,76473708734137883092770989),(1710,103367622207080622914215958),(1711,1040434330542137483),(1713,136903225057464),(1714,114362766925959),(1715,9298262511619103187123),(1716,846779546565165203),(1717,1135036313881665706),(1718,100617126535337),(1719,1040432681274720431),(1720,8523422683936205406358),(1724,309521584070576447957808676896),(1725,8671010152272834715817),(1726,15435964446),(1727,127001244287006),(1728,1135044011537268920),(1729,9298280542513239957673),(1730,11437499272096421175318),(1731,1022418831984132266),(1732,1121521114201645228),(1733,1067456478330593434),(1734,94569275523096),(1735,128654404550762),(1736,824254950418882710),(1737,846779546028318867),(1739,68915524028100143802925194),(1740,15705358383),(1741,15705358510),(1742,85765866643483),(1743,128654404550703),(1744,1139547611231748280),(1745,126456320319546),(1746,1139516821147631786),(1747,1139544861982597307),(1748,100065758928919),(1749,126454038126616),(1751,702641815480746077),(1752,11544100960),(1753,85768014356507),(1754,6862891406993494630427),(1755,68915118154680230455853072),(1756,126455381295206),(1757,1089996465693327474),(1758,130304678666394),(1759,11437373169657520111647),(1760,76170997470230224758325387),(1762,129205167055017),(1763,1058448729051619463),(1764,8966176069101918019757),(1765,11806425149670160719904),(1766,10588863479611665014816),(1767,11806208974138932191257),(1768,8412544060559849603207),(1769,9150634526281875972262),(1770,1917024),(1771,786479),(1772,1425504),(1774,710595718614070529746301829142),(1775,15435825199),(1776,5940558740995055149087),(1777,843872),(1779,16711983320),(1780,56826413437437686773571754),(1781,1099011913835569335),(1782,869298093786661009),(1784,5030639277088778253009957982191736),(1785,828762947891437703),(1786,837770698042949747),(1787,1117019716348928166),(1788,1950094376806244384),(1789,6899789433930282745942),(1790,1058472918575931567),(1796,12765583798204147130397),(1797,15435964502),(1798,11745443889),(1804,9187573052624927580329),(1807,20771215915279992755492794126762762269)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c64bf82730f51 0x1d8c25b80e90666 0x7a43ce81cb033e 0x402d816f022a) (w 0x64c1fd40e9854a 0x1f4c25b8a92822b 0x213408a876f0267 0x4560b78795101e)) (q (w 0x3a602d82a501d2 0xaac11380a30585 0x1f3c45782e31376 0xd6c2db41cb90d2) (w 0x126c68883291b42 0x72445981cb08fa 0xb9432e898f0596 0x1bf431b82df05c2))) (q (q (w 0x67c3bc89f50fa6 0x227440c80ef1bc2 0xa54074879f109e 0x3a6000805b02de) (w 0xecc09080091339 0xc342ed852d040e 0x10b41ca84188393 0x15140e4849d1716)) (q (w 0x16e411181410aba 0x17cc2f88157047e 0xcb419589c5136e 0x55e1ae819300fa) (w 0x726020830d0241 0x2dc0e487690281 0xcac4e28147017a 0x11f40e5cde7065a)))) (q (q (q (w 0x273c5468d2c83d3 0x340a342718b66 0x2d9447b42a58022 0xd6c6f382a50587) (w 0x15241cb8a7a85c7 0x3f406b812085d7 0xbac11180030016 0x16e42f584e90a5a)) (q (w 0xc345468b650bb6 0xb8c19881410082 0x379c0f4835b04e2 0xe7441241e988fa) (w 0x2b843da8811102e 0x136427e86c70c76 0x17cc17584af09d2 0x1da411185330aba))) (q (q (w 0x264457e4271936e 0x206445c80ef15c2 0x2e2c1948271113a 0xcac0e5849d0936) (w 0x51c0098127136e 0x16c56f832d138a 0xcc424581408397 0x9c61ad8de705c6)) (q (w 0x3c2139c27312fd 0x3c63ce8763096e 0x67c0f482710395 0x40b780e902ae) (w 0x2bf4240837684e3 0x18dc319898f0ce2 0x9ca171c0ef15c2 0x1164171882317be))))) (q (q (q (q (w 0xccc1988127054a 0xefa139c9ff06b6 0x1bb4002842907ca 0xe6c29584011716) (w 0x16cc4e78da10b3e 0x2992194c9ff093a 0x12dc097897f05c6 0x9cc0a083290d2e)) (q (w 0xd6c199805b00fe 0x5bc08a80f113fe 0x3c608b833300b6 0x20643bc8dcd0fa5) (w 0x3c43cf884f113a 0x16c0e5833304e2 0x3a40ab819f03d2 0x3ea074c16f0002))) (q (q (w 0x64c08840f1802e 0x200c2578ba0822b 0x2b7a08bc6c709b2 0x153a08ac05b022a) (w 0x55e10a855f1a76 0x27fc07881cb9006 0x7a6182847d0bb6 0x27fc0f4835b01e1)) (q (w 0x3c6182847d0bb6 0x3c3548daf0d45 0x364175855d0766 0x724296880309d2) (w 0x28044ff8ad9174a 0x16e458485db0542 0x72a0e4c3050bb2 0x72407d81cb86b6)))) (q (q (q (w 0x7c20e4c30513fe 0x15745c5800f1b5e 0x354c274880305d6 0x28044ff805b1ae2) (w 0x126c24e82a1052a 0x72c18282db0392 0x40b781c9021a 0x16c078807f1bae)) (q (w 0x3a408a819f0002 0x320e4c05b15be 0x7120f4c9c506b6 0x6b41988b75042a) (w 0x176c0fd81e9028e 0xb5c16a8b05021a 0x27fc50081150392 0x3a600080e9060a))) (q (q (w 0x1520e4c35b1b61 0x64c3bb40e981d2 0x3bc163843b02a2 0x205c426848705d2) (w 0x5460b7879d1156 0x258c2e48a4d09b1 0x7a633a86771212 0x1c4424382e91296)) (q (w 0x4443ca87910f5a 0x40b7819306ba 0x1e1a0f8c05b01d2 0x19c43e9837905d2) (w 0xb2c32f814b0c16 0xa54077825504b6 0x121c0994271982e 0x9c442e876f101e)))))) (q (q (q (q (q (w 0x19e449a87a884e3 0xba425b84d90d8e 0x1e443d68763090e 0x5440f882710f2a) (w 0xa54074805b02de 0x7c62b688ea82a3 0xe72138c3e70a9d 0x23a43ee8879096e)) (q (w 0x9ce47584870f06 0xa842b685730ae2 0x45402d816f00fe 0x30920a8c0e902a2) (w 0x3bc24382e9077a 0x23dc41188eb0d76 0x150c2b68c5f15be 0x27140a1823f0446))) (q (q (w 0xd742f9832d0656 0x179203ec05b00fa 0xb8e3c18823096e 0x1ea2194c0051869) (w 0x16c2b6837d85c6 0x2f721f5c05b00da 0x1f41f543fb876a 0x54400080e902de)) (q (w 0xff61808c3280fb 0x9c2216c35b1a45 0xd6c0ab4271843e 0x122e0478ade8903) (w 0x51c06285430b41 0x133e196832b138a 0x1a6a0f8c1f100b5 0x16840b68d2d01b2)))) (q (q (q (w 0x2ae4363842f0c76 0x1e0425b812f09b2 0x23dc2f58bb089cf 0x2b7c13984e7099e) (w 0x16c2b685730ae2 0xff416b44cf885a 0x139e25b858e87fb 0x1b12267c487099d)) (q (w 0x1df41fe80f501e6 0x142e4fb88cc89ff 0x364217843707fa 0x12dc09784e71572) (w 0x200c138848109fe 0x168c257891289ff 0x13fa29ac5ef0be6 0x7c42678adf090e))) (q (q (w 0x1fc08a805b02de 0x4074815100fa 0x2afa03ec05b1bae 0x3a62d18d1309ca) (w 0x3a42f38df90e11 0x16c03e803881d3 0x45611f8b9880fb 0x36ea0a8c5210655)) (q (w 0xd6c5be44cf919a 0x14861ad8d8a89ff 0xc961928b050d75 0x342a2c1ad05a9) (w 0x3d46e84557800e 0x31c22c1c30513fe 0xcb407d82a10a42 0x13344c64521936e))))) (q (q (q (q (w 0x14821d7c3af0762 0x23b2266c1bf06b6 0x12d439245859646 0x11c4584458f8e6e) (w 0x16a666187ae88e3 0x16de3c1834b11d9 0x17363c1812f114d 0xcc22f2c2150281)) (q (w 0xff22f5c141054a 0x2d5439b461381f6 0x96438f87290e36 0x15c42b680810876) (w 0x18a616f85da8c2b 0x8c636f83370461 0x163a30ac61500b5 0x1854524464d8102))) (q (q (w 0x28d230ac07d00b6 0x9e431a87330cca 0x1cb43978903027e 0x20412c80ef0e36) (w 0x194e2b88573151e 0x195647b82791005 0xa5c16582570641 0x194c21d425781de)) (q (w 0x18540b7801d00b6 0x185602d8adf00fa 0x19c418f824f06ed 0x194e31a86330cca) (w 0x2044414825916a9 0x4fc3298ae11036 0x15c403f883f13d2 0x16c6eb805b0ada)))) (q (q (q (w 0x9e44f64659803a 0xce44f582570f02 0x18dc32986650cba 0x15c42b989390c6a) (w 0x20fc0368823027e 0x7432c805b0ada 0x5bc30a819315be 0x28f212bc07d00b6)) (q (w 0x18563d687af090e 0x16a32cc0810e35 0xce46ee448b8916 0x1de444e89f51272) (w 0x3bc1f589af106a 0x9545a143eb80b6 0x20344d4876b102e 0x7402d83eb1032))) (q (q (w 0x121c1748b7087d7 0x1e7419c84b70cdb 0x1eb43cf87910f26 0x64c00e83eb0ec6) (w 0x1f40b782570916 0x20fa12bc05b18be 0x1f402d83eb8ada 0x126c1cd887e8cf7)) (q (w 0x27fc4dd85b30926 0x24ec12a844a8d17 0x1a3602d856d00da 0x130c14a89411565) (w 0x4440c9868c8d37 0x19ec12b830502de 0x1a766bf87a484af 0x95e02d825715bd))))))) (q (q (q (q (q (q (w 0x2d0a362c1d519b5 0x1b4e4758783090e 0xc7a385c4af0739 0xddc338866304b2) (w 0x15b4369806c8e2f 0x4440c9825500b6 0x16c00e82570cf6 0xaa45b0407d80fa)) (q (w 0x95412c895084af 0x1f46ec42a9827e 0x13cc27785c480fb 0x1f603e8bd28b8b) (w 0x1f433dcc5f00b5 0xddc14a8a2880fb 0x18cc32e86710596 0x25ec35d46d38c6e))) (q (q (w 0x280447b880316f2 0x222407788168ef7 0x109c34486d68f6f 0xd242f183f70ab6) (w 0x109e31a84c3135a 0x178c2f383f71655 0x1f041a2825087ef 0xedc1f683770596)) (q (w 0x1a3c34386790cc2 0xede1fb86050e12 0xe341c783911699 0x1c240d48aec8c0b) (w 0x231c30283f7076e 0x208c0778ae10272 0x176447685a3084e 0x11fc242847d09b6)))) (q (q (q (w 0x208a1dbc18309b2 0xde4338814b1b7e 0x60c1db842785be 0x15c42b9856d0112) (w 0x96c12a8083010a 0x13c432443b780b6 0xb2c2f186050352 0x208c2d1834901de)) (q (w 0xb7c0c185d911da 0x10dc1284605856a 0x3bc57082cb0722 0x192623e811918a6) (w 0xddc1bc82b50c0a 0x18ec3308995135a 0x1b1c35e86bf0cf2 0x2142b68183076e))) (q (q (w 0x16c12d82550106 0x6a41f68aac876f 0x49c16584a90956 0x18dc36989d50cba) (w 0xd0c19646058c6a 0xcac2f288c28687 0x50c57082ab0c0a 0x208c0778343024e)) (q (w 0x15c42b681831376 0x96c12a8083010a 0x109c1ae89b700b6 0x136c23e84850586) (w 0x9542b6818309b2 0x208a213c05b04b6 0x15b41618343166e 0xde415a8649136e))))) (q (q (q (q (w 0x18ec330899506ee 0x109c36386bd0cf2 0xc640c183b706ba 0x96c12a8083010a) (w 0x10b40a042b580b6 0x45407d43438656 0x144208ac9b70686 0xecc1cac39b072a)) (q (w 0x23dc401849d0aba 0x16e408a80170586 0x26dc05c85f30be2 0x12bc25a88ed06ba) (w 0x16c2b6806d056a 0xede4c28dbe856b 0x181202ac2b500a9 0x1f4c0998969090a))) (q (q (w 0x1e0c2e688c7096e 0x96c03f80ef0306 0x20c042856d04aa 0x44402a8c1900b6) (w 0xde202ac05b0072 0x23aa15ac183076e 0x96c15a83b785d2 0x306402d856d04aa)) (q (w 0x15602d803900aa 0x51450083250ef5 0x1aa192c305056b 0x1ae037821f07ce) (w 0x9dc213c8030d76 0xc144ff8a01064a 0xdca13bc05b0ada 0xc961508d510366)))) (q (q (q (w 0x130c22880e702d9 0x60c2e685b711da 0x20c0428c9b0ada 0x25a2044c3050112) (w 0xa3c6b8841b01b2 0xa3e47b88030902 0x27fc03e814700be 0xcc2216c3051402)) (q (w 0x36410f84e701e2 0x12042c18d710d76 0x27fc50088f71006 0x16c2b68783060a) (w 0x1e0c09784b7085a 0x15b401c807f0112 0x15413b818300b6 0x84c197407f8222))) (q (q (w 0x3662078c35b0113 0xb741ac81dd1b92 0x6cc18080f5000e 0x50c1b9832509ea) (w 0x15da109c2a1028a 0x34b41808ad91402 0x84c196835918ee 0x121c1ce42778542)) (q (w 0x236c3ea8871085b 0x68c216445191ba 0x68e36486a90716 0x25e21c5c45112f6) (w 0xe2c25a88df12f6 0x3d40ee8c7e885b 0x11440d18577807a 0x237c2bb89788347)))))) (q (q (q (q (q (w 0x1b40d1c1a3096a 0x15c42b981450286 0x25ec03587cc88a3 0x1ae50088a51146) (w 0x23042c1c0fb15e5 0x109e00184268c0b 0x1ae500806b085a 0x228445285e51a95)) (q (w 0x10b421381a2885b 0x365a035c06b0602 0xcc422183590762 0x34407980c9065a) (w 0x1144035800b053e 0x9dc2b885730ada 0x3260a28dfa80d7 0x1ae2b6806b1129))) (q (q (w 0x3ec0d1cc6f1005 0xb7c18085350686 0x26dc2b68213056a 0x1dea109c48706ba) (w 0x23ac10985210602 0x15b4035835d0072 0x23aa035c18300b6 0x19bc40142138fc2)) (q (w 0x23aa13bc06500ce 0x9dc16782b583de 0x60c02d856d0426 0x51c07982b484ef) (w 0x15b40c1821304ee 0xd2c074421380b6 0x1dd444d88911126 0x60c64d82131132)))) (q (q (q (w 0x44402a807f00d6 0x3a602d85710ae6 0x49c0c18937051d 0x51c02f805b0ada) (w 0xc040e582a480bf 0x72c1fe405f80be 0xebc02f829f01e6 0x15403f806b01d2)) (q (w 0x224a02fc07d0222 0x37c419287e115a2 0x44403f806b0306 0x280402d857100be) (w 0x15dc36c40e980aa 0x6ca0e5c5711b32 0x152a109c4e90aee 0x257213bcdbd042a))) (q (q (w 0xa3e50086c90fc2 0xa3c56c85770c09 0x60c0e5821304ee 0x17c088807f00d6) (w 0x154500805b0ae6 0x370440140e981d2 0x224c3f088e4851f 0x1ac0c180e91b82)) (q (w 0x17c088805500fe 0x3432074c05b0ae2 0x9da0f7c7c903de 0x7bc14781cb0426) (w 0x32bc150829f059e 0x60c02d80e90602 0x44402a807f00d6 0x11ac58440e980be))))) (q (q (q (q (w 0x3d458281230236 0xe2c3e641ef807a 0x84e50083251b5e 0xcc437681d50281) (w 0xa845c0837315a2 0x9cc03640f181e2 0x15c401c821301e2 0x28041d7856d0ae6)) (q (w 0x1ac0c1805b03de 0x7be07d85ea81e3 0xebc0788301099a 0x1fc035805f01d2) (w 0x15602a811100fa 0xd64197823d02c1 0x1ae1ac808880bf 0x1fe00380111b6d))) (q (q (w 0x22600180050299 0x3a647b84e51005 0x23b2078c00d0299 0xaa44764213896a) (w 0x440784273907e 0x60c139806c81e3 0x154139c05b0ada 0xa3e09f880c84ef)) (q (w 0x18d432982310df9 0x1f744748939052e 0x60c32a8823118e 0x15cc2b685dd0b82) (w 0x20fc036813f0ae2 0x15402d856d003a 0x2e2c092423184ee 0x440b1804100ee)))) (q (q (q (w 0x30c49f42a581a2 0xf0429685828553 0x48a15ac30513fe 0xf041ef8af305a6) (w 0x176c2ec85b90766 0xc9618289ff1716 0xd0e1b284cb1899 0x3c00980810029)) (q (w 0xc9466d438b8012 0x6fc1b283430d16 0xad45e54325860a 0x27fc5c585db0bb2) (w 0x7ec66d42b5860a 0x20221d8c5db1376 0x75416b83bf01b2 0x11f422c8cdb055a))) (q (q (w 0x49c4ff80f10762 0x53403282210112 0x6b2078c3050552 0xec466d800d000e) (w 0x155a0a6c9ff1376 0x7ec6d0422181f6 0x42416b82db055a 0x2b640dd807302c6)) (q (w 0xc144ff814d0442 0x7e408d40738996 0x344079801105b6 0xad41d380f100e6) (w 0x27fc0c1838b064a 0x2f040e54109860a 0xe6c0078013072e 0x72e02d8325029b)))))))) (q (q (q (q (q (q (q (w 0x132c07882a500e5 0xc144ff82b5074e 0x16c08481cb029a 0x15403e82770306) (w 0x6c42a240738462 0x16c34683ea80fb 0x1cc11883050306 0x12cc493407380aa)) (q (w 0x136422683c305ea 0xcd423b847906f2 0x263c33886bd066e 0x2ac431b86330ca6) (w 0x4fc24381831206 0x15b443c87dd118e 0x95c0f4837881e3 0x60c1998337066a))) (q (q (w 0x5360c187168213 0x21e407880e70211 0x121c2b688c70fba 0x16c036813f029a) (w 0x15b4139883f03e2 0x15400e807300b6 0x372202ac05b04aa 0xc045d3407386b6)) (q (w 0x157c1b28c9e81e3 0x15602a8dd88213 0x5360a281430fa1 0x72e16b80f306e5) (w 0x2f4a0f4cd670bb1 0x150c681405580aa 0x1a4a0f8c5ef0be2 0x7740d9423181e6)))) (q (q (q (w 0x121c2e542578dda 0x17ec3c3427385d2 0xa9629585d684ef 0x3400380110d75) (w 0xa5c21b85908553 0x1f2c4328926856b 0x21e44934325913e 0x22921c5c7dd118e)) (q (w 0x2d221e0c8e7096a 0x16721efc54b0476 0x17ba1f5c59b018e 0x152a1fec32b0b2a) (w 0x14b41d944278492 0x151c2a083fc885b 0x110e0e38c8687fb 0x1dba02ac0550cf5))) (q (q (w 0x5143df445182ee 0x11ae11c814088b3 0x31c2265c1770ed9 0x50208ac357022a) (w 0x1336196833106a6 0x77a290c3611a59 0x144a0efc3d3000e 0xc1c1c4820103ea)) (q (w 0x5dc0c0870e8a6b 0x15161b08d0c8a83 0xdca2abc199070d 0x44110458381f6) (w 0x307c3884221838a 0x13e40a045418a82 0x179669683df1a0e 0x1aea2f5c1771565))))) (q (q (q (q (w 0xe1a2fdc6990ad6 0x1de2302c355032a 0x3cc0d6417382e6 0x192616b82d5160a) (w 0x1aea099c1770265 0x3400380110ada 0x16c1b08363075e 0x34b40ef465380aa)) (q (w 0x9144e88c7083bf 0x23dc46481df0472 0x2b741c3830b0ada 0x200c02a805b032a) (w 0xf9452046558ca6 0x91420885f30bde 0xe141c181990522 0xdf60bb837c8cdf))) (q (q (w 0x375c03687830f52 0x1954337830b0ada 0x9402a805b0ca6 0xd7c2f246539006) (w 0x28644e888e88bcb 0x4fc0778239048a 0x208c3d481df096a 0x1b445b883f1192)) (q (w 0xc2c2b688f71362 0x1794555838705be 0x9402a805b032a 0x130a2f2c6531006) (w 0xd042f582e30616 0x1ea447680ef02ee 0x22dc41f88230f06 0x1794503856d00da)))) (q (q (q (w 0x15402d80250ca6 0x10441fe8c8e85c7 0x2b6c30281150db6 0x19ba08ac3570d2a) (w 0xd5c08a81570db6 0x45617180551006 0x55e0cc80010c21 0x2e341c2824103dd)) (q (w 0x37b21fec30b13fe 0x27445cd45e586a6 0x18140ef8245042a 0xdf20efc3550d2a) (w 0x43c0ef878307fa 0x1b446487a9112a 0x16c401856d11ee 0x375c08a82e300aa))) (q (q (w 0x13456f410f80b6 0x16c2b68cf5009b 0xdaa087c055021e 0xe241c181950002) (w 0x4561b082208003 0xebc08a866f1005 0x15408782fd15ba 0x121c16188ea822b)) (q (w 0x2b5c06c84e708fa 0x23dc03687a90f06 0x45467a85410ada 0x15408782fd15ba) (w 0x45467a863f00b6 0x33d452441df80aa 0x1fec02a879f022a 0x18543cd411583be)))))) (q (q (q (q (q (w 0x13e41ef8d9e83bf 0x2aac1af82211a5a 0x72a161c2fd15b6 0x1cbc70f84e5052a) (w 0x1c4c283871b0e5a 0x1c3c39b871f0e52 0x72e2b885730102 0x1a5a171c54101ca)) (q (w 0xb0c56f837d82ee 0x1a6a1efc055021e 0x20fc283ce1f0682 0x1f7446388790f06) (w 0x2194283460591da 0x1ddc456889f0f96 0x15b430245079066 0x281c56f82fd07be))) (q (q (w 0x45402a810f0586 0xf7c0ab83fc87bf 0x15408781150586 0x2324145822087bf) (w 0x72c0cc856d0712 0xdf401c82c305fa 0x43c1618a0715be 0x72e1ef811500aa)) (q (w 0x884161c56d1191 0x55c1c485590516 0x15408782fd0396 0x23c01941cb822a) (w 0x2b6c1c481f519b6 0xdf667a82fd032a 0xb6c199810d0709 0x8040fa85931406)))) (q (q (q (w 0x1c440ef87630002 0x6fc17e879b0f5e 0x1dca1efccf50a82 0xb6c5d4810d1702) (w 0x8040fa8a030bae 0xdaa086c1bf05fa 0x4345c1838902ae 0xb8a086c1bf05fa)) (q (w 0x40fa82d50252 0x150450381bf05fa 0x39408683df19ea 0x72c67a837d07be) (w 0x375c08a8055021e 0xb42f8400180b6 0x60c0be874680ab 0x60c0c7873a821b))) (q (q (w 0x16cc01680b8821f 0x4a618182a4822b 0x55e0088d2d0b05 0x4400680070f99) (w 0x1c341458d8c8397 0x336a152c18102fa 0xb8e0ea852b1b42 0xcb44e28d1505ad)) (q (w 0xe0c1c2819b1a9a 0x5f40bb873886fb 0x1cec0c3876287bf 0x38427343df87be) (w 0x1b43ad88950f06 0xff62b6824d0002 0x12241fe458399a2 0x456f80390eb6))))) (q (q (q (q (w 0x41ef856d049a 0x2fc6924593849a 0x23dc16d82d50a32 0x88230ac1f50402) (w 0x65c047463f936e 0xaa2047c363070a 0x2f8441f42a99192 0x3841548d59022e)) (q (w 0x4401806d0eb6 0xbec44a856d049a 0x9340008cd1011e 0x2e82047c5930ada) (w 0x185431f88e90e16 0x1b43ee88790912 0x1d6c5c188e1022a 0x15cc12682ff0072))) (q (q (w 0x4561b1856d0ae2 0x408a808f15bd 0x1ea2047c593049a 0xe141c382fb054a) (w 0x164c1b1808f02de 0x9340008c5f0ada 0x4560cb8dec811f 0x369208bc8a10395)) (q (w 0x1cac03f41cb8282 0x164e2d1898680ff 0x18fe5fc823f16b5 0x194e63681150e21) (w 0x454072c0e503bd 0x45438646558f92 0x4fc0408a971b1a 0x13642b682128cdf)))) (q (q (q (w 0x1962109c6330d7a 0x84c33787bb022a 0x934000865503be 0xbfc126800119a2) (w 0x1dd4040804e8cab 0x1d3444d87c710c2 0x93400081df1062 0x13e50384d9140e)) (q (w 0x19be126800119a1 0x96439c8a990ec1 0x1db212ccdb3152e 0x77c12c874515ce) (w 0x13c363863b0c1a 0x1954503866f09b2 0x13e17f824d0002 0x20408b81150e49))) (q (q (w 0x13c17f81df04b3 0x1ddc07085ea8cab 0x18ec3ce874f1066 0x93400088890d8e) (w 0x195429fc53f0cdf 0x934000804f19a2 0x194c3b1404f85fe 0xa9439d8187031a)) (q (w 0x4027816f070e 0x2a5c386404f849a 0x196409f86538102 0xdc36789b88cab) (w 0x3843208d5d0a1e 0x221446988f30846 0x12c425a858f0ec2 0x1af426e84d907ea))))))) (q (q (q (q (q (q (w 0x18cc4848623131e 0x3940ef86550c6e 0x39201bc24d0002 0x93400080371992) (w 0x1cec2448a3c806f 0x39630886550f5e 0x93400086c70c76 0x136432685a88847)) (q (w 0x1d84082870c8c83 0x184432084890eb6 0x108e12680010846 0x108c320c43b0f39) (w 0x13c1c2816f032e 0x281c54588888847 0x193612680010e9e 0x1932283ca070a0d))) (q (q (w 0x1814480464d8cde 0x934000856d07fa 0x19346368c970c0b 0x5bc211819b0516) (w 0x402783850706 0x13442c2404f849a 0x3592211c4d90b1e 0x18541c1458587d2)) (q (w 0x4027858f85f6 0x65c211404f849a 0x1d3c444837d0912 0x226a30ac3851142) (w 0x2b7a326c7610912 0x2adc359863b02da 0x106406c83e10c9a 0x6c40ee83bd05b6)))) (q (q (q (w 0xea41d28a0b0a5e 0x49c0a28b070b7a 0x33b4668829f0542 0x108c4de852508fa) (w 0xe0c1c2819b0522 0x934000804f0c2a 0x1364552888e8cab 0x19540cb8c9706fa)) (q (w 0x93400083850c2a 0xa2c1544615809e 0x136412c8a068cab 0x966126800119a2) (w 0x2efc19782131669 0x1d8444d87eb01c2 0x334426c8259096a 0x430a82ff03be))) (q (q (w 0x10ea12cc04f049a 0x1e74450837d032e 0x18561c2824d0002 0x49c3088653087d) (w 0xa444de8525053e 0x223a21fc24d0002 0x1e8c3aa877d15ce 0x185421f819706fa)) (q (w 0x93400083850706 0x34ac539437d8c76 0x34b468687c91a3a 0x327221fc2df1b1a) (w 0x29cc58881271306 0x1c343918735152e 0xff2308ccd10e6e 0x10fc0408611022a))))) (q (q (q (q (w 0xb7c17f81df19a2 0x1b0431d890906fa 0x93400082590d8e 0x934000858f009e) (w 0x6341458710809f 0xbec152873b18da 0x13c0b78385070e 0x1e72027c24d0002)) (q (w 0x12243cd41158a0e 0x426c86050e76 0x113c32b4259849a 0x2c5c5e787030196) (w 0x1cec3c987630bce 0x25b44d686050f5e 0x1af435f86310c1a 0x281c08a82590d8e))) (q (q (w 0x17044ff822106be 0xccc12680010582 0xd7c29f40cb809e 0x84c4814115822e) (w 0x2c2c6c687bb01c2 0x4541fe8cd106be 0x32c08ac1df19a2 0x32e027824d0002)) (q (w 0x130424b8d791199 0x13ec3be8c41157e 0x8843f58d8d1a5a 0x4065835506a6) (w 0x32e0278333049a 0x45612680010229 0x34742678a070c11 0x1fac6c68d2d1a1a)))) (q (q (q (w 0xbfc08a835506a6 0x93400080cb05be 0x3632065c04f0666 0xf7c66f835f02fa) (w 0x13c12680010196 0xa340cb8cac8197 0xa340cb8388822b 0x193425a84c28427)) (q (w 0x39431986bd0846 0x39612680010c82 0x3940ef80370875 0x13c19983550426) (w 0x2eb201bc0cb05f6 0xbec0fa82011702 0xbec00b8cec81cb 0x1e3c126800107fa))) (q (q (w 0x32c0df803706d6 0xdac3c78583009e 0x13c1268001006e 0x1cea01bc0cb037e) (w 0x1c32027c181031a 0x13e027871102fa 0xbec01b83df0426 0xde12680010196)) (q (w 0x352065c4890ead 0x59e0b0816708de 0xde047803718bd 0x2a12047cc4101f5) (w 0xd7c08b41df832e 0xdae1b18bd484b3 0x12821bec0fb139d 0x36844dd8c150a5a)))))) (q (q (q (q (q (w 0x2bf44c8890287fb 0x10ee1b780368847 0x2a7206ec19701b9 0x65c43b443f87c2) (w 0x141e2b488e4832f 0x233c4798e1f0f0d 0x14fe42188810fca 0x14bc1d483db11e9)) (q (w 0x15422c1c2ff175a 0x1c698458f843e 0x3282302c00d038a 0xd845e646099712) (w 0x18562d98c448c23 0xb5457981f50705 0xb6c0fa80fa8c83 0xd5c4db8cbb05ae))) (q (q (w 0x19660c0807e8ca7 0x336a148c2450521 0x14fa337c9ff0e02 0x336a33dc78702ee) (w 0x1dda0f0caf303c2 0x1cfa344cab31206 0x804289468b8286 0x1f2347c1d50d1b)) (q (w 0x225203ec39707ce 0x224a34bc75b0912 0x1224418469b99a6 0x12243ba46a98e8a) (w 0xf6402446c98e72 0x32da1ecc097013a 0x81c68b44038806 0x9d61268274840f)))) (q (q (q (w 0x1aa075c2c101d5 0xa3432a406b828a 0x37606e801c8cab 0x432367c0bf1a35) (w 0x13c459442a5854a 0x18f6278863c8da7 0xb8a1d8c3030761 0xbfc5d642e38606)) (q (w 0x1c064ff87008e07 0x166a287c5c50a1d 0x5dc273470b89ca 0x115e0c5845689cf) (w 0x72a11fc23f0281 0x4d45ac41cb81f6 0x1c6c0c687448e1f 0x275436f85388e27))) (q (q (w 0x1c5e0708ab28a73 0x375a38fc3990b35 0x15b447447298876 0x1d561a98d0c8e57) (w 0x17d23b9c43b1495 0x1c0068011035a 0x170407281c5011e 0x39612082ff13fe)) (q (w 0x6c22efc5df10c1 0x141c475477b853e 0x1f0e2b588b28f83 0x121c41a47c7916e) (w 0x15ac46e47cd9062 0x16a3f0c8eb0fa7 0x15bc46f47e393a6 0x5cc3cf47fd91ce))))) (q (q (q (q (w 0x226a0b9c5410e4e 0x2682393c8bd090e 0x368c41e480986be 0x1dfc2b787809017) (w 0x228c2b788a49063 0x21de0b8877890cf 0x1b762d284e10db9 0x20ea29fc53f1175)) (q (w 0x237a478c83f0ad6 0x240647688f58ad6 0xe0a486c28119b9 0x15ac6dc49118502) (w 0x245e096831c922b 0x34b427c80fb0b39 0xaa22cec6110bde 0x121c45b4611922a))) (q (q (w 0x210a493c8eb112a 0xa141c4492f8f9a 0x36cc6ce879c9267 0x25060c084d0927f) (w 0x3dc00980bd19e1 0xb5412e832a9297 0x254e106814084bb 0x1f124acc0fb04b9)) (q (w 0x257631b87c58a02 0x257e132823d07b1 0x259e086810f0f29 0x25c642a856b10b1) (w 0x16c44bcc21b1ad5 0x26162b587569303 0x266238ac4b50e29 0x2dac2fc49879476)))) (q (q (q (w 0x12dc35149a1896a 0x1dbc0a184589363 0x6ba22cc79502ee 0x26d6197832d053e) (w 0x16c2228c4510f29 0xa7c19849b99586 0x24242bf49c78436 0x15fe36386c10cf2)) (q (w 0x13742c0857d1215 0x242e16f857f8afe 0x11440c581830ec5 0x21540c187a48317) (w 0x27661ae89b488a3 0x276e08f8a2d0235 0x50c4eec1830d25 0x1efa22cc18b08b2))) (q (q (w 0x9ac30b49dd93ba 0x271e4e385b08c2f 0x215a4f5c19d07b1 0x26824f6c8550ade) (w 0x73413049f78676 0x27ee5f589b493f3 0x1682500ccbd0f49 0x31ca2d0c0c3018a)) (q (w 0x51422c4a038306 0x60c42944598316 0x24ac18e4a0d8f46 0x24ae33b866906ea) (w 0x99c13481fd12a5 0x283e1358cfe92a7 0xa9a362c0ab0d89 0x86460540eb81d6))))))))) (q (q (q (q (q (q (q (q (w 0xe640098c2c854f 0x35c08e4a138736 0x336066880e81af 0x1ab450bc13f0951) (w 0x15a44624a199206 0x1d440bc879e9453 0x60c42b404f809e 0x60c4264179916a)) (q (w 0x5e43d34a2d8f3a 0x28d633c8b94945f 0x23f66e780df11f9 0x1cb2516ca2d1139) (w 0x1994189472d84fe 0xc2453b8cac8627 0x28ee1428cac9473 0x34b4499c3071265))) (q (q (w 0x1e7a51ec1951012 0x62c427877902ea 0x262e4c5816c8317 0x2aca520c3a7178d) (w 0x13a524c3391632 0xc72526c16f14c2 0x24ec42c4a659b66 0x299e05883789277)) (q (w 0x20fa53bc28d1959 0x3ea53dc83d0ad2 0x2ddc5904a85841a 0xcbc542832c9513) (w 0x1940a181ae950b 0x3422545cd4f176a 0x50c0d94a8f800e 0x116622c814c9527)))) (q (q (q (w 0xcaa0d2c1d10349 0x2a244a48143035e 0x5145494a8996ee 0x1ae035800c9527) (w 0x37aa54ac219035d 0xde254cc46108da 0x60c3d64aa59c1a 0x60c3c84aab9176)) (q (w 0x7f421e4aad9032 0xdf6696837c887b 0x353a559c2650001 0x19aa55acbb500ca) (w 0x1eb251bc31d146e 0xa5450f453f8a7e 0x76461882dd05be 0x1c7e1cd871e943f))) (q (q (w 0x1e42561cac508f1 0x11ea075cda901d6 0x1bd43bf4acb9322 0x1bd63ab883b0f4a) (w 0x36d23bfc30918c5 0x58a568c16d1206 0x9ac3f1406f80de 0x181a3f1c3771b96)) (q (w 0x1d40ce4ae385e6 0x7f424a4aed8136 0xc00580f695e7 0x1134059867c960f) (w 0x116c053867c8167 0x19f6576809e88b7 0x36c08080a702d9 0x36e3958806814f))))) (q (q (q (q (w 0x2bb61c48307099d 0x16a048c09102d5 0x12d42534b099b8a 0x2c4657e884c9617) (w 0x2c5e14f80bd0661 0xb5c0eb829f0359 0x265c5394b1f85b6 0x21f2590cd5d0b4a)) (q (w 0xc0c16b487d8b46 0x2ca601b884e9647 0x11ea595c5a514e5 0x19744c782cb0886) (w 0x2cd621b84ac8887 0xc7a356c6ad0959 0x332116c235045a 0xa5c4e640cd8162))) (q (q (w 0x273614b82ca863f 0x2cde459856f1169 0x1a263448ad11065 0x20643a889f511f9) (w 0x5ec47e49f5909e 0x2b4610d8aa491fb 0x1bf2592c48f1649 0x193c1054b43852a)) (q (w 0x8ac02e83ef07c6 0xc8418e8a17095a 0x1b94371860d0d62 0x9a2105c13f0b22) (w 0x84430c422b8422 0x186662e826687c7 0x241c327c17b152d 0x5ec33c863b06ea)))) (q (q (q (w 0x109e1088426920f 0xe0a5a4c2fb1a6d 0x25666998b4912b2 0x34625aac3550ae9) (w 0x5dc44546818d02 0x37606e879b0eea 0x1dd43a681871115 0xe1c1c48355060e)) (q (w 0x3742f287c9051a 0x6d444540dd82de 0x1e6a06ec0dd1096 0x374391888b0302) (w 0xfc07a896081bb 0x6d625a84d8807f 0x6d22f2c30715b5 0x834436472392c6))) (q (q (w 0x247648e81b490db 0x12824b0c3530f91 0x3142224adb8002 0x2d6e1228a4296b3) (w 0x1a360e8868d15a9 0x86c4e88b5b0f92 0x940b284e504fa 0x7d44984b5f9c16)) (q (w 0x2da65c589ba96c3 0x2e6a5b5c5871835 0x2dbe11c8245193e 0x1f225b8cb5f112d) (w 0x176c2dc8c89085a 0x218c10d84050bb2 0x942c3827d111e 0x223c43184051716)))))) (q (q (q (q (q (w 0xb9c3a689a505be 0x59410d884b102a 0x2e6a216c27d004a 0x26b42a985e90666) (w 0x6d41f286bf1396 0x374431847d1716 0xb9c3a689a5111e 0x9410d884b102a)) (q (w 0x98a447c4b504fa 0x2e6c3e484270482 0x222c4478b650bb6 0x226c2b588911112) (w 0x9f40b2821b085a 0x269416f8587004a 0x212c40a82e70e9a 0x86c50e426396e2))) (q (q (w 0x109e0a58165058a 0x3743388ad102c9 0x9413e884b04c6 0x1f245b08264885b) (w 0x594213821b06b6 0x9413e8815085a 0x2c5467b442784c6 0x329406487750976)) (q (w 0x22445f881271112 0x25b4162856b052a 0x86c56886710296 0x109c44d816501ba) (w 0x20544258b7104c6 0x13a2131c02504fa 0xd5c4b08d071af6 0x1062213c86d0436)))) (q (q (q (w 0x109c5cd442d9416 0x98c0b2821b16be 0x9f2131c02504fa 0x98c0e380251262) (w 0x2d62012c89502ca 0x170c61f416588c2 0x19840778c531b0a 0x1abc370898f0d66)) (q (w 0x7f42354263886e 0x208213ec387070a 0x26ac57e44278ade 0x288a230c48909ba) (w 0x7b400c822f0576 0x40c1bc80a70202 0x21645aa80008b87 0x60c39887830eb6))) (q (q (w 0x22dc0c0817702fa 0x223e10d85b0902b 0xaa24b0c35b0551 0x27ea4d2ca53039a) (w 0x26ae4d281d710f6 0x26ac06189b90d75 0x353c0ec84e903ae 0x51435d40c3934a)) (q (w 0x83406141458286 0x30e4d2820d0656 0x270c35d888f1ad1 0x76446480c301f6) (w 0x75c4d589a5039a 0x16c2447c2690187 0x26960618c311262 0x23244d280c312a5))))) (q (q (q (q (w 0x269618082a88187 0x254a2e1c5c306e9 0x26ae06182d11192 0x2a6a4dcc1d90b61) (w 0x2e040ec8bd10dda 0x16c24e1c2190436 0xb5407d89cb8d1e 0x13ac10688c904ce)) (q (w 0x86c06189ab1386 0x223c10d89b9111e 0x223e21b8af88187 0x1d0423c87b70f39) (w 0x210c174882a9357 0x27ee09787809373 0x2876453813f107d 0xe22086c10d109d))) (q (q (w 0x39617f8bd701ca 0xa0410683531bd1 0x26246c24a239a66 0x26a58ac47915f3) (w 0x1161d9804507aa 0x23a236ac3e70da9 0x124246dc8db0ad6 0xf74534449181ea)) (q (w 0x27ba08dc11b023e 0x254048411f932a 0x2560cc80a08123 0x14bc1d483db03d1) (w 0x1fd20f4c2a11b02 0x1a6458085731262 0xa7c0d882d313e2 0x13ac4e5846a8363)))) (q (q (q (w 0xa844988d5718d6 0xb3c4ff81b105a6 0x2640ad819c8a5f 0x914121832f0be6) (w 0x90e1ad867d08d6 0x90e1218d4d1975 0xa440cd815b0be5 0xd6c2928cbb0ab2)) (q (w 0x100e2018d648a4b 0x17e201805f1481 0xb4c1ed851911ed 0x100e0d8852f0062) (w 0x92c6de816b028d 0x14940d0805f0be6 0x13a4647835b0486 0x359c2968529000e))) (q (q (w 0xa8420185d90bb6 0x358c29789ff0056 0x3d41d480d5059e 0x1d5a02fc29f0362) (w 0x3563d288b302fa 0x432121cd4d0711 0x259c3a8879f02f6 0x5bc0278243021b)) (q (w 0x92e29788f68487 0x2e5c27f8b47028d 0x222c5ab889c8807 0x24640da452d9172) (w 0x15663cd889b02da 0x15662ac8b570e55 0x91c4bf809714bd 0x326c614819d0666))))))) (q (q (q (q (q (q (w 0x15640938d4b065e 0xa54296843b006e 0x25ac2fc40378542 0x15b434b452d86ee) (w 0x1b401b85599bae 0x27fc121802b01b2 0x100c16780f500b6 0x137c2758d2d042a)) (q (w 0x92c28d85190a56 0xa844ff852f00be 0x2416982cf053e 0x16aa015c1b10062) (w 0x2c44425403798c2 0x6c65c580f680bf 0xdda125c697116d 0x1e7a201c8590b6e))) (q (q (w 0x2834458452f8b52 0x17e600080f68b57 0x3c4ff80370006 0xa7c16782d30056) (w 0xc32285f8806f 0xae14f82d30056 0x200a167c40d0831 0x26404b84130822)) (q (w 0x3ec0358071033a 0xc00082070a56 0x104e10f8986812f 0x16a04bc09711ed) (w 0xeac04b85f98e52 0x7ec03540978002 0xbfc07282db0336 0x143420988028d33)))) (q (q (q (w 0x2252209c2db0e02 0x1ea43c1875b15ce 0x19c4319856d00da 0x8141bc806b0e53) (w 0x2ca413a841305be 0xeac027869900b6 0xac15080970002 0x9141388802812f)) (q (w 0x1c603883d884e3 0x62c13a872906f1 0x674594827100e2 0xc0c07d806b00b6) (w 0x25c6c0870305be 0xc15080010756 0x9a416681e880e3 0x1c410c8a5513ce))) (q (q (w 0xb6c6b8870080e3 0xac15080fb0606 0x27fc18283aa812f 0x77421d87d0833b) (w 0x160c03882db00b6 0xa7c15082ff0056 0x1dca0f4ca23037e 0x70c5dd805b1a9a)) (q (w 0x2c8444e42719446 0x22f43a8888b01c2 0x10ec45d879f1172 0x9c416f805b0002) (w 0x7a651182a103d2 0xa8451182ff0345 0x2eec6a685248347 0x40e181bf0346))))) (q (q (q (q (w 0x20020d1c1e91446 0x14643b988050ad6 0x16ec1d28c2b0062 0x1fdc49686a283d3) (w 0x1dcc3fd88070ff2 0x2de40f48a5d095e 0x36401b819b0f66 0x194c0fa82011a9a)) (q (w 0x412183850706 0x26dc07d8b4905f6 0xde0d182a106ae 0x10ec4588d4d1495) (w 0x34bc62b41e98706 0x256414280c309ea 0x7a61c181e900b6 0x23046c785550db9))) (q (q (w 0x34b40478d2f1a0e 0xa5407d87eb099e 0x23c14289f8811f 0xc8c2fc82a10186) (w 0xdc0d181e90666 0x7a610d854a811f 0x28542c684e1118a 0x230455085c90dde)) (q (w 0x13e4289843b092e 0x34346958d8d09ee 0x3ec2678d2d1b62 0xb7c16682fd05f6) (w 0x68c1508295011e 0x310404b408f806e 0xdc04785c105fe 0x73411040378346)))) (q (q (q (w 0x17046208220811f 0x1ec022409785fe 0x2c1c0cd83a1074e 0x19042da83550942) (w 0x7d46c08af10bae 0x39404b81fb03aa 0x26f4047800105ae 0xdc2fa85c11882)) (q (w 0x10ec4f9404585fe 0xd5c4e286cf0fa2 0xb5c582808f008a 0xbfc2fa8c41137a) (w 0x377a022c0370b82 0x8840ea805b0876 0xdc16a89bd011e 0x23e05e89c680f7))) (q (q (w 0x5dc464810500fd 0x29ac3d182891142 0x23c0d682190662 0x1304335870712c6) (w 0xb5419983550efa 0x133c4378b0505ae 0x7044de84f5157e 0x13ec27c8da711aa)) (q (w 0x234421d87ff1ade 0x23c12e8382811f 0x1ec458843b0ffe 0x3162022c045006e) (w 0x22c421d8aa112aa 0x11427a81c309ee 0x5041bd832a80f7 0x23e17d8a2318c6)))))) (q (q (q (q (q (w 0xbec6d8843b1541 0x85421d8a0481cb 0x23c07283530656 0x16c022803700f6) (w 0xdc022807b011e 0x11666b8220806f 0x11416f85a31225 0x11417e8cd1149a)) (q (w 0x2d242f785f3095e 0xdec1104045936e 0x27f41d7807b98c6 0x116022836106c6) (w 0x13e41b089fd00f5 0x6b41e985fa80f7 0x4400681c51a5a 0x1ec27c8b49000e))) (q (q (w 0xa04613407b808a 0x116022807b011f 0x18ec3d687211155 0x210c03dc4d90d8e) (w 0x1d7c4d1816f006e 0x33440228899095e 0xbf41b0808f0be6 0x5b43d6408f99ae)) (q (w 0x4164fe854481cb 0x23c0828b491a19 0x20246864045808a 0x334403d408f999a) (w 0x5bc0ca875f1132 0x210c45584b5011e 0x1ee02288f3006e 0xf1c20f84310d21)))) (q (q (q (w 0x2a7450c84e70ade 0x226406c88dd12d2 0x192416b8d6f0096 0x19ec0cd829505fa) (w 0x4d425a8883119e 0x23cc455807b0f0e 0x5bc01b8843008a 0x195a047c7ad0e6a)) (q (w 0x2db405a844f0b12 0x2d61a084b50e1e 0x23c0cc853f19a2 0x1ec3c382c102de) (w 0x210c02288f31156 0xbf4417408f806e 0x247a082c03719a2 0xb040828c5b016a))) (q (q (w 0x1e1c09a88f30682 0x1eb205ac0371086 0x1e1c04780b502ee 0x1ee02288ab00f6) (w 0xbf41c482890a81 0x2452047c3df02de 0x202469682a91a5e 0x16c0b78ccd011e)) (q (w 0x4fc54b87c8811f 0x1364363863b18da 0x245205acd8d092e 0x88427b88c912aa) (w 0x34b425a80b505fa 0x23c4fe87bb0fd6 0xdc02d804500f6 0x76410885b0806f))))) (q (q (q (q (w 0xa040e1861904ca 0xde02d8037008b 0x1ee02289fd1b61 0x23e451856b114d) (w 0x2d621b84b51431 0x25a082c48718b5 0x27f408b4097808a 0x1ec022824d006e)) (q (w 0xdc4fe8096806f 0x1c5c4b98a64806f 0x222c3bc879f113a 0x17e2022c8350ea2) (w 0x7dc0a04037806e 0x25e2ca82dc80f7 0x12240d1c0e308f1 0x90e2d986088433))) (q (q (w 0x1b3a015c02b05b5 0x26fa12ecb170476 0x2a0411d807b1a5a 0x2a6a138c1f70542) (w 0x1b3c0d781b30732 0x9c45da42759a9e 0x9c615082d705ba 0xc0c015c02b05a9)) (q (w 0x13e411f42fb83a6 0xbf649a805a847f 0xe0217fc20f04d1 0x8c2191c28d060e) (w 0x16cc2cd423181ea 0xc8e0cc83228683 0x9d20b8c1710e2d 0x2d6c0f44275956a)))) (q (q (q (w 0x7160e28a8e86f7 0x2dba0d3c1a70c95 0xe4405943ab8482 0xa0c0df895e8167) (w 0xf6629586ec875f 0x167a209cb2708ed 0xd5c1968a5d02ca 0x10ee2438912883f)) (q (w 0x1e42227c35b1a59 0x113c2f844e1948e 0x8bc0f3808689f7 0x35f43d440878562) (w 0x14fe1408d008a4b 0x72e1ab89b70395 0x122432684b50e9d 0x25a2a2c4dd09b6))) (q (q (w 0x1d4204bc0ab03ee 0x2022055c3df10ee 0xd745444555832a 0x1ebc5fb87948adf) (w 0xc5a2c1c79d0f26 0xdc4d382d70002 0x166e13380008b1b 0x942112c2ff0449)) (q (w 0x20543d442af855e 0x16ee000804e85ff 0x17d601b83170441 0x1eb22fccaab10b9) (w 0x26e4406461989c2 0x208c1db88588c83 0x192e1068a50876f 0x16ea234c4690b7d)))))))) (q (q (q (q (q (q (q (w 0x16ee0b781971012 0x16fe05c82490d3d 0x1c42329c2e91725 0x160c3ca87a904fe) (w 0x160e0cf8a2a84ff 0x195e14281bf1a4d 0x27a43b6834b1089 0x76453c8c2a8697)) (q (w 0x1542335cc311ade 0x2b0a33dc549047e 0x183a34cc65f076a 0x11ea307c5010a12) (w 0x1e9234fc2cb1312 0x92367c81f01de 0x315200ec01d006e 0x1a2236ec16f1266))) (q (q (w 0x17fa380c4771322 0x7ac2f482b90466 0x69a381c37706ea 0xc7418d80590452) (w 0x1cec17b87ac80b3 0xade1e382b6834f 0x31b236ec6dd009d 0x1ea2383c283050e)) (q (w 0x1c1c52147118ad6 0xf45db471793ca 0x1ca621b82168e43 0x1db2395c56b0e59) (w 0x3674419812f1b66 0x1dce589816c8e5b 0x295a3bec5b31519 0x18d43328d851606)))) (q (q (q (w 0x30fa3fac6370cba 0x1b7c3328a57148a 0x75404b82da8fef 0x1fe61028518812f) (w 0xaa147c28f102d 0x1fe45c047fb83aa 0x123c39d47f983aa 0xc144bd47ff8f5a)) (q (w 0x91c11e8d4e9003 0x136c15b84d8847b 0x19c435e837706ea 0xce431a86330c5a) (w 0x2bc00f8c00848f 0x2b0426d80510116 0x1ac44b181550952 0x1a2406c892b0c5e))) (q (q (w 0x12dc19c8135048e 0x1f9444088ab1176 0xdc42e824d119e 0x72028c7871086) (w 0x4b4028882715c2 0x1d7a028c7871086 0x14444c800102e2 0x184a028c7871086)) (q (w 0x9f4197408b9b22 0x52c3798476825b 0x379c1be4135932a 0x1bf43cf41718efa) (w 0xf2c22d42479032 0x5c62df817084fb 0x107c07d843d197d 0x2da4016437d8b66))))) (q (q (q (q (w 0xc146f9441f8b66 0x10dc1318a168c27 0x307466283b28c5f 0x99c085846a8de7) (w 0x2ca402d81d704d2 0xdc3df803710a6 0x201e01b810c900b 0x2ca2256c13f0959)) (q (w 0xdc0ac4815806e 0x564617805a82b3 0x21620acc0370f7e 0x320c4b8482f89a2) (w 0x99c1498201055a 0x1efc0eb82690422 0xdc14942ad806e 0x7f46b7897090df))) (q (q (w 0x84413382ad10de 0xdc3df81d704d2 0x205402d415982b2 0xab20acc159055b) (w 0x20140ac87bf1b8e 0xdc3b282ad806e 0x13ac3d889ec8ecb 0x254c6a8486f806e)) (q (w 0x214c437887783ae 0x5641568765006e 0x56601b87bf100a 0xc5a156c7b10b61) (w 0xd416d803d0406 0x117c08e4203806e 0x1e9c3278758862f 0x263407d445f9126)))) (q (q (q (w 0xe9c1eb85848ecb 0x348444643a78006 0x13cc276889f1196 0x13b6243847487af) (w 0x22ca279c03718a9 0x2b644888dd015a 0x9a4133820d0525 0x5aa2c2c03703ae)) (q (w 0x5942328d1506b2 0x8f453f8c7b088a 0x13ac6c48deb0542 0x1fbc3d8802b0ba2) (w 0x40d08d9b03ba 0x1401b82fb0b0a 0x29bc2fa42fb8006 0x13dc2758d510ff2))) (q (q (w 0xdc1de87ef0f62 0x16c6cc85858002 0x21dc27542fb85f6 0x16c43f787b109ee) (w 0x2ac445c42fb85f6 0x371c24545d18f56 0x34f43d642fb85f6 0x226447788ab0ebe)) (q (w 0xa5448386a68beb 0x1ea45ab82f71aba 0x23ac3ad8895114e 0x3344640856d11d2) (w 0x80c26f80d90b0a 0x7741de85770f62 0x140ac805b11ee 0x14c2101c2fb0006)))))) (q (q (q (q (q (w 0x1fbc2d843a7874e 0x75c498810b074e 0x1762101c2fb0406 0x48c090819308e2) (w 0x127424d8ada8247 0x2c7c17d803d0246 0x3d416b80090006 0xcaa091c203060a)) (q (w 0x31ec68a83590ed2 0x2d5a16ec00305ba 0x22543d4824b01c2 0x15b4453875b11d2) (w 0x362416e82950542 0x7743d8802b09be 0x16c091820311ee 0xac6c482ac8247))) (q (q (w 0x48c0eb8931167e 0x1a091c2fb0406 0xc0918c8d033a 0x25fc022419d83ae) (w 0x92a022ca070696 0xd2c02286f50ad6 0xb3c03c4045803a 0x2240228167178a)) (q (w 0x36840d0829506d2 0x42c3f782d515de 0x67410081fd15e6 0x32340028159006e) (w 0x9a410480030246 0x201c0eb826704d6 0x4022c1d70c26 0x2874327875a82cf)))) (q (q (q (w 0x114074419d8f52 0x11425e42038f62 0x10dc0708a90855b 0x229c3d4875b033a) (w 0x59c156824b11d2 0x80c001800502b2 0x332a0b3c123003a 0x11447b4203800a)) (q (w 0x119c048404582ce 0x26421580d3023a 0x2465db80750482 0xd406983bb093d) (w 0x1c0e9803f01e2 0xf40c585ab0122 0xdc004816f09e6 0x1c7201ac0f5008a))) (q (q (w 0xc5a01ec84f105e 0xc617403f88ca 0xd601a88068123 0xdcc06280c104e1) (w 0x2fa2069c2a11536 0xc15340f187ce 0x59e2b48780823b 0x10ea0e9c21b1949)) (q (w 0x19e446b42a78b46 0x80a156c6a7132a 0x13946b5420381ea 0x15ec2c086c2859f) (w 0xbee4b28b9285bb 0x22ca18bc35f0021 0x122422440cb8196 0xeee62e8a42874f))))) (q (q (q (q (w 0x23a2238c681070d 0x125c2bf449f8ad2 0x127e24f88e289e7 0x68a2bbc2ed0591) (w 0x121c44b41a3891e 0x161618282d6891f 0x29d43c2855515d9 0x5dc0c0875d10b6)) (q (w 0x36c0b7817d0306 0x184e18084ce8b57 0xcbc420813f1151 0x1a0609382390482) (w 0x22a409f87051081 0x30c2340c0db0d02 0x3bc3ae88250c26 0x184e06d80d901c2))) (q (q (w 0x4fc4208dc5099d 0x23a42b488e31152 0x133a340c68101b6 0x36c46d821103a2) (w 0x36c13280db04ce 0xa1c267449f893e 0x2092361c0db0506 0x17440778613079a)) (q (w 0x18a44c543cd81b6 0x20940e3850d01de 0x9142a589e704d2 0x23bc5b284cf08d6) (w 0xf3423e848f19aa 0x16ac3618733084a 0x15a447188b9112e 0x1a0446d849f11d2)))) (q (q (q (w 0x36e3d580db119a 0xf365ca86ab156d 0x279a247c2011665 0x37f4579885308d6) (w 0x1fc44e980370fe2 0x9144e8449f806e 0x274c100846b18e6 0x76401b88531906)) (q (w 0xc9c01b87f1093e 0x15b44b8849f806e 0xcec59d8b92899f 0x16ae0ec802a8a97) (w 0x36a2e8c9850eb5 0x12cc4d946139902 0x43c3a846298962 0x1aae53081068d03))) (q (q (w 0x1b0e08a81971b19 0x1ea189c31301b5 0x9941338357136e 0x1bd61ab838310da) (w 0x5960b2859714b9 0x1bd414282810395 0x322410a88030b2f 0x16cc67d46f5806e)) (q (w 0xd5c01b894f0472 0xe1c1d58a208e3b 0x33ea1d5c357006e 0xdc58680b90522) (w 0x2148c1bf06ae 0x56c0cd47338b2e 0x165c65d828b0522 0x1ccc38e8a830756))))))) (q (q (q (q (w 0x165c074415b8dea 0x6fc18a81650682 0x1c74195815b1506 0xdc1ab86f50e66) (w 0x328413c837c82b7 0xd5c4db80370b66 0x123c47b416582b6 0x165c2ed84a107a2)) (q (w 0x32fc10081fd08da 0x175a148c15b0396 0x72c65f81fd0402 0x23da148c15b0522) (w 0x54418ac5430a26 0xdc5cd8b0d0b2e 0x7d4100835702ca 0x56c14881cb197e))) (q (q (w 0x2c18a82228683 0x8040fa83410556 0x2c340e58b9b197e 0xd5c01b81650522) (w 0x23da111c15b0b2e 0x36ac02d42918b2e 0xdc2cb8c188557 0xb1c34c8516862b)) (q (w 0x32843d982950b2a 0x2b7a0a8c2df02a2 0xa54196812715c2 0x1a9c31d8661058e) (w 0x150c28a83b508f2 0x5446418b9b18e2 0xe0c16f81f7040a 0xdc02d8357051a)))) (w 0x5bc66880eb0396 0x165c1118291062a 0x5460ad8037004a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425561),(3,125355869667463),(6,125355869667467),(8,125355869667475),(10,657604719695413264),(11,136904835449001),(14,1523798),(18,1491030),(19,103375185313602399407587400),(21,1121499123901980838),(22,1121530462466408600),(25,1990686),(26,12282028065),(27,1581239),(28,704559),(29,309519770017737215563647942678),(30,12987372598190722777120),(31,7859263322892843270280),(34,16711606407),(38,9664593967),(39,10201727009),(40,86447346525261846580297759),(42,9335174031757284933784),(44,52174349017582079009859655311515041832),(45,1425454),(47,12618437700773613142038),(48,1896107256035295254),(53,1026923530653245579),(54,737327),(55,66496823744058005491163275),(56,9298280512273448853643),(57,9335147005211651268781),(61,1026922431410167975),(62,8670884046535197343878),(63,94569275457552),(67,2515266397298923009770605854867484),(68,12483518599),(69,8412539552562175746198),(71,1884250),(72,1053944579668435079),(73,10200932376),(74,62871263855890825760309384),(75,9039999097833006637206),(83,708186330525489717430808944659),(85,85772107784223),(86,12987624847049795174432),(88,1116992773347090489),(89,2028471242300489109506482273075206),(90,2535585955985303265378411156332566),(92,1139547611231649980),(93,9187577560622870315190),(97,102816619552880),(99,116010960470195),(100,842259452384034902),(101,1035911484024758359),(102,1116998272919207993),(105,133605830910135),(106,126454038577185),(107,534854175943384603354314457224),(109,1982578),(110,704545),(114,10552654568842296770582),(116,16309313710),(117,12215058455),(120,129758144094347),(124,12215058583),(125,125356339462312),(130,106390084357094681826557981),(131,11678187544),(132,9335174031210683146397),(133,100617059377297),(134,12886147105),(135,83569393803297),(136,11678122015),(138,1121502421430018193),(139,11544100954),(140,14564114486),(141,4624936620792319960538468557439124),(142,1035930730847658123),(143,15237447501882203758617),(145,12550856839),(148,1121530463137489065),(149,96218610016391),(150,8412584595706281722010),(152,1139547611231699156),(153,29319808829440772280672285),(154,1022573837773095336522956595222),(160,125355869692072),(162,842259452384034928),(164,12483526811),(165,3383607),(166,842259452384034912),(168,9334921798840258592913),(171,133605965004968),(172,100615112966208),(173,139101174456493),(178,1139547611231428795),(179,128653330358300),(184,1139547611231650008),(185,10470162465),(188,1053947873034772511),(197,12886179873),(200,9664208929),(203,106114483200145),(206,10552375363262955053121),(209,12618117929805699014681),(210,1121523314097250473),(211,1116976274834137118),(213,4125806661722910743014263376384913609589063714),(214,873790146729820294),(215,873792345753075846),(216,616563056342643179739413627014),(217,124804368777350),(218,12987070831177367224352),(220,14905419600110310195234),(221,873791246241448070),(222,873793445264703622),(226,125356071026856),(228,1139514622124294240),(233,1058472918575865991),(239,869295894763380881),(240,73148498426729669506482344),(241,1035927981128999046),(244,1062978719843836079),(247,1026923530921771164),(248,9335151513212546416811),(257,8929061901823173140615),(259,128103306305670),(261,2332739577330310856679650824142879),(265,869295894494945425),(267,4464634531228745654297),(268,12618009843414642122777),(272,1026921882392559784),(273,1139547607875936408),(274,1053944579131547814),(277,129204361732262),(278,1414190210337841178),(280,824242854582894622),(286,1094477526070567053),(287,15906201768),(289,9335174031210616160433),(291,55009666959171736945557530),(293,10201464921),(296,282270278373146871828672757766),(299,8634098644228005576842),(300,869298643206905946),(302,842273747243294867),(303,1049434931854647462),(305,859166961513258265664530341919),(311,122105197422654854925770786),(312,1094477526070411414),(313,113643491624268673533354039),(314,8965964399369407094918),(315,9150404801458388541468),(316,9335174031210683621558),(317,11806208971389213605905),(318,136128400686889749762659555718424179056646),(319,623979815102010527847521976350),(327,837769589873172507),(333,11289920813158069854226),(334,11289920815357093109778),(338,6530904090399973056543),(339,74051171000361621890990112),(340,11544100976),(341,126455515381784),(342,849264650346164774728439889952),(343,282270278373169389826809610246),(346,111829881506892948957519927),(347,25942769225122153660669548427196984680334556897306),(348,114859759342597481028821024),(350,517249969341432039186687935647780430217282),(353,1876015),(359,9298253517067184890026),(366,37783101264017565484982304),(369,9335174024610325127337),(373,8707921674062834335944),(375,11806208973589042167833),(381,13023964301730452537376),(382,11806699895636045004832),(383,12550275105),(393,1032479775902164654429017956383),(395,8412584596254762442899),(399,34758831188952601950732314),(401,869298093518168209),(402,27203930336646697224339496),(403,15705047104),(404,8523413684433464967315),(417,139101979648157),(421,1135009371148263485),(422,6752197464743610499168),(423,15704399968),(424,1917018),(437,1139516820946133137),(441,133605830836370),(445,1058470169796796589),(447,122407096840666035289055259),(453,33853022344527157685223464),(458,15571148995),(462,156547503123621811077211596800598703620128),(463,14794739153262386675778),(465,138554237280443),(467,240188176272914189469111025689),(471,6457139636505010118790),(472,9335174016363987919017),(475,1116998272918880313),(477,1058471269711175855),(479,8486439133692984574086),(480,1135035756072149085),(486,2535541388329872973888874172645402),(489,1117019716348870822),(491,24832262245),(492,1121524965713928361),(495,85772108308513),(497,129204361732241),(500,128656552321162),(501,1099011914909302966),(507,517249969260297448407461202620828797698114),(509,127004733939783),(510,76473745663672969271255192),(512,14564352146),(513,96723363592960381469196320),(514,139103993176234),(516,1026942225639678146),(520,129206173704365),(521,42041297796418856933272514776873041942),(527,626472924476817991812691542200),(529,284753715345052498618726211606),(531,128655075106870),(533,1026937277300359313),(534,117111545970832),(538,52174511276858908223245567086349860904),(541,36574286124867380379582496),(542,9335174031210347634857),(543,61356379956211997005307926),(544,139104060145757),(545,1042415336882693115867868577814),(546,14228807826),(547,16242073746),(548,29319845736440270149992480),(549,3732416480631746550397719739105311),(551,1139535512979595432),(552,1035933474257379361),(553,15705358422),(554,1121529913046376658),(555,4612122915974116999197),(556,7084391983756851855393),(557,16617236399593237087901235419493253126),(559,10552591536044666003482),(560,284755528844462396549617623062),(564,138555110105305),(565,125356205236392),(568,68915893003516213932064921),(576,1139539910891774108),(581,1425552),(583,127006882013353),(584,824242854582894678),(585,626472924476817976968210743453),(586,8929061902373466005673),(588,66497856833787026402869393),(591,127005874454574),(598,12765556771658043711519),(604,27506309415048039130251290),(606,1425521),(609,710652844971044110869247524896),(613,6862891410292029530143),(614,8412584595155921993882),(615,105565398114368),(616,12987016787981636993041),(619,12987070831177367224400),(624,864791192133902366),(625,194620672491619),(627,3579078226246335963158),(628,16242229475),(629,16242262243),(630,12618117935304398225478),(633,36574175444388092634726425),(637,9335151504415446753448),(639,1139539910891774106),(643,136355146301553),(645,15369650290),(647,62476231120297846563851675032787419202),(655,2454431560583041301546289728946210),(656,1139535513248047272),(658,1884190),(659,13282160193960348811304),(662,309520072249192106574746091552),(663,16912195614),(664,136355079848104),(666,8523413681683813367961),(668,1032479775976032704315389599826),(671,106114617548960),(672,85771571437601),(674,106394769969700992501547040),(677,7708108006276379231926934898696224),(678,1121523315976298665),(682,869290946961055897),(683,869298093987930257),(684,10201276463),(685,13429734148749316948012),(688,1058458625931321514),(690,130307833036971),(691,138554371571884),(695,76473524082046261934661766),(698,869298093920854161),(699,11437526291493953937430),(703,36574175444400737622622240),(705,475424591429361582716839133320),(706,1121496924475826326),(710,9150625492691120881814),(711,1058470170803527819),(713,13651694059681800183858),(715,139101174456495),(717,11812520089),(718,76473561196237180582199464),(720,133605830647955),(723,13872496542212319518776),(724,138544975421470),(725,9187518983037966016687),(726,13724918087124272185396),(727,100067102228534),(728,1917158),(731,1134992875521056829),(733,106114483200033),(734,138554908754132),(735,1139547611231649965),(737,239478555724302879372056982676053456799775627191435274),(738,206716307021912),(739,128654673043625),(742,85769423413275),(743,76473561164692741804105885),(744,15436283928),(751,22951780374),(752,102815948431456),(754,869297543762387097),(757,10551974491763392094230),(762,12618689972176029679704),(763,14351864145614343323654),(764,136352327729185),(765,126453636219014),(766,138553901154351),(767,14315123789751604543522),(768,2312442300355490579888528234397714),(769,14942159955973048975366),(770,125355869667495),(771,15089887040847405711394),(772,1139544861848338609),(773,3514655),(774,3547451),(775,4464575984432851640345),(776,15436447912),(777,1058472919313989746),(778,9335174031210347692199),(779,13024189478963041935386),(780,1116998272918429726),(781,12987052816778924843040),(785,3449113),(786,3514649),(787,3547417),(788,117269494288334069109948482),(789,12987016787981905567776),(790,3416349),(791,299616249518986732075724759071),(792,3547421),(793,3383583),(796,1121515066820493479),(797,3547423),(798,277331515939561726010775109666),(799,1094503917571096749),(800,9150449853955188408377),(801,3187043),(802,102816082608267),(803,14352026281799475060742),(804,7158165463548002771082),(805,102816284008621),(806,1134990677303369817),(807,10551929459065653248025),(808,3186995),(809,96718677800160054364004384),(810,106114751537264),(811,1053967120327893161),(812,6346436645264831029279),(814,3449143),(816,3547447),(817,3383611),(818,3416379),(821,71032915171921012888821894),(822,299610809352780439751368302624),(823,76171514204267911507804343),(828,3547457),(829,129207784521896),(830,62871226962413673927286920),(831,14647165200672710262850),(832,83567246057496),(833,3318087),(834,14942313105852063088706),(835,15052993570294320398402),(836,10552375365456609140758),(837,56523075042764573104979992),(838,1040455770481967273),(839,1040455771018895529),(840,32040223946946570214768650),(841,80273610948638),(842,1121502422637977753),(843,83570400698457),(845,128653061865561),(846,62679277158430),(847,26297162157928486757777430),(849,284755528881373903497283764246),(850,128108541313191),(852,837753100084912186),(853,7121289977152964534296),(854,1292583126337929242),(856,3514715),(860,14905473674646081077292),(861,80273610948720),(865,9187347829757303726104),(866,8929264587446643253417),(868,702645111263797276),(870,309514329630138465305336471574),(871,1035927976699158551),(873,277331515939597768003812868140),(874,129207784300683),(876,1053922586415644778),(877,9334921798841869369497),(878,96218610008097),(879,3416435),(880,3449203),(886,15705358563),(889,73450914551760238665105602),(893,3579060201952221806617),(894,26296202859679909463449626),(896,460560845968145248022874546198),(897,64475265903537215234865257122017591328),(898,102816149790893),(899,97318524297246),(901,1099011915513651410),(903,29319808829438023770046493),(904,843806),(905,6862873421734660751393),(906,37783396411922195417628697),(907,102816082436126),(911,16376553667),(912,53199119357155449502834823),(913,15827869418528638173216),(915,138546787590233),(916,36574286205931623916429337),(917,1035907086716248113),(918,102265050619931),(927,684627416971264024),(928,12618090910408166268998),(938,9150454359204419666040),(946,1139531664017686696),(947,11806208973589243494429),(953,27808651527870649867649046),(957,7158178974346951868550),(958,1139547611231617193),(959,75264044855604722401665196),(966,1135043453593067613),(967,106115557187614),(987,100061598179351),(989,102266125484090),(992,16644915320),(993,15435964512),(994,15532703502249109282872),(995,1884256),(996,11544100950),(998,102262702284858),(1000,80273610948704),(1001,136354877866097),(1003,133605831188693),(1005,133605831123122),(1007,626472924144776597936163848386),(1008,16644882552),(1009,96722588789153246367678496),(1011,123617277192009961460531234),(1013,138550009200764),(1015,127558852468871),(1018,710635919714376543991970873366),(1019,8458391268877788209022059355234330),(1021,9187518983037966016681),(1022,138554170458236),(1023,1116976276444995614),(1024,1121523313090437255),(1025,1917102),(1027,12282167329),(1028,869290946961080477),(1029,128658297012282),(1034,12281446447),(1048,128658296766492),(1060,1139531664957218976),(1075,15705358426),(1078,106115422871725),(1086,1094477526070108243),(1087,134156727894228),(1095,86744892187379471762055193),(1144,15436562490),(1146,138553901154417),(1147,1884334),(1148,1425511),(1149,2629919),(1150,2398346975798534291481),(1151,11437373169657520209951),(1152,16913318012),(1153,10551947470165694996502),(1154,86447346525242053827764246),(1155,1072112597870639041122626953241),(1156,3449209),(1157,55917283778202527154577440),(1158,129205569708205),(1159,1094503917638443206),(1160,869298094524981421),(1161,36574286124867380446691360),(1163,11584825526706189361181),(1164,2892063),(1165,3088695),(1166,309520072655047512639608127520),(1168,1035907085978312785),(1169,79171347423262),(1170,6936818046562217615533),(1171,16643915865),(1172,15839617219),(1173,1059731987518848873676346228762),(1175,136351924822074),(1177,869290946692645017),(1179,85769423954013),(1180,86441553801713007995387935),(1181,864776897878794299),(1182,1058439924568932382),(1183,10469466139),(1184,12987016787981636984849),(1185,12987016787981636935697),(1186,1884267),(1187,869294795520090166),(1188,8965991420966902775942),(1189,6936818041062578905222),(1190,11437526296992653131814),(1191,139104596893867),(1192,37781330205425513064038426),(1194,1044962122311065775),(1195,1139547611231568050),(1197,1139513522008596634),(1198,10588976090494949449784),(1200,1139514622124294256),(1201,3514721),(1204,29319845686869884500394006),(1206,3383643),(1207,869287647553724561),(1208,15436611648),(1209,2580767),(1210,37783211917454912755327005),(1211,15436316700),(1212,1135036313881764015),(1213,1040432681274515591),(1214,1040432131049119914),(1215,29319845722916825407553568),(1216,1135033565102694575),(1217,1094478076094660755),(1221,16926990787607296603275286),(1223,3449175),(1225,26599578080260235488083990),(1226,3383639),(1227,3088727),(1228,9298217483319410770074),(1229,1292563332980850710),(1230,100065961238662),(1231,96768768712843),(1232,37783211944481459865616416),(1234,833266547921461360),(1235,1040432131183337622),(1236,136351656386614),(1237,12618392664777339625542),(1238,3416445),(1239,1116998272918749241),(1240,284755528844466903997535723542),(1241,14315123807345938333762),(1242,58639839069354975732777094),(1245,1139547611231617208),(1248,16309330098),(1249,73449143452635238231269527),(1252,1058448728581857446),(1254,11437499272096353927190),(1255,1139547611231699122),(1256,1094504467595583658),(1257,127005875372207),(1258,3416411),(1259,2842967),(1260,626456299680560257235109888134),(1261,455612715245090992391564951686),(1262,7084207325725359611937),(1263,1139547611231748312),(1264,126457260597382),(1265,1884355),(1266,1916958),(1267,127005875364010),(1269,475422174020457723125845557382),(1270,128658297061440),(1271,12618009843415447429145),(1272,15503745190),(1274,475423986966447242110038179871),(1275,309520072249192119219465445408),(1277,8633778846318163386395),(1280,15705358366),(1281,7084324435805862109215),(1282,15704899680),(1283,16912711773),(1284,129206173802669),(1285,14295900304),(1287,11744452647),(1288,11745411121),(1289,133603750527158),(1290,3383667),(1291,12765561280206010277919),(1292,27808651527885493341773846),(1293,3039543),(1294,102262097829915),(1295,4685689757393953241241532473016346),(1296,9150454358654328242328),(1298,13872496542762679066649),(1299,1135043453391888414),(1300,15705350257),(1302,12885639201),(1303,128655746220065),(1304,76169447916704787466649756),(1305,6863008486290155315225),(1306,15975443353523980730400),(1307,309521584070553912365539541018),(1308,1121515067424448672),(1309,1121502421832769696),(1310,1022423230030520473),(1311,11744403495),(1313,129205167063215),(1316,19647221536757595215470614),(1318,869298093920813089),(1319,130303873360042),(1320,842270998598623402),(1321,12685009069),(1322,11745444009),(1323,11585073225236054728730),(1324,1860004240370647062),(1325,1693481561116835896),(1328,869298093920878737),(1329,1396207697464320022),(1331,96723215973969593341706272),(1334,864795044787658908),(1336,1058449279075868826),(1337,13872496542762007986201),(1339,1121502421430042769),(1341,15704997946),(1342,8486326530506415587462),(1343,1094477526070509718),(1344,1094477526070542490),(1346,8412562077157583814810),(1347,139104060383445),(1348,73449401725068867697614982),(1349,73449401725068868234485894),(1350,136905573990569),(1353,1022419930287661190),(1354,7158178969948368552070),(1355,10551929440923711389721),(1356,1094496219781619895),(1358,27808651491856696322809878),(1359,1292566082363932698),(1361,139104597278893),(1362,11806704430571753766944),(1363,11806479192865420607517),(1364,29319698144468883111936022),(1366,100059920646177),(1367,69823878671836992849109138),(1368,29319698112917294823981078),(1369,11812552857),(1370,1094478076094898315),(1371,12765709902292852490266),(1372,29319845736440270149648410),(1373,35063091961364546388115530),(1374,32039338462675541940060166),(1378,3514711),(1379,1544765462205054998),(1380,1396214294534086678),(1381,1292580927314640918),(1382,16926990841650492131721238),(1383,26599578080272879938953242),(1384,96722736381154319414001696),(1385,138555110088899),(1386,1040428282691272873),(1387,1040432130579177622),(1388,100616656593031),(1390,1139516820946133145),(1392,10551929453568162258970),(1393,1012665177679264893948108488729),(1394,1121530462130856089),(1395,10551947485558790660121),(1396,127008761045127),(1397,138554169999484),(1400,1121523865061089449),(1402,309521584070535900715876286496),(1403,2515308503280075497729613917339700),(1404,12654984380961251581974),(1405,1121523315976634537),(1406,12618090910408166268950),(1407,136904701657289),(1411,10201784459),(1412,129205167005742),(1413,12765709902292852555850),(1415,74053679865639836947251232),(1418,284752808613717738307371589654),(1419,842273747041968275),(1420,1292568831210225696),(1421,1425515),(1422,1139544860908806301),(1424,309521584070549423609117614102),(1425,1121496924475957398),(1426,12618117929806504124441),(1428,105565397712943),(1429,113643639274792352479641625),(1430,13651113095330674655303),(1431,7626953570371634206016490371997718),(1432,32947139632030936394186758),(1434,12765664862997775466522),(1435,15705358432),(1436,136903694680181),(1438,12765709898993713274909),(1439,102816082665617),(1440,15704965174),(1441,54102640413455298880331802),(1442,931039717331005828323848421448),(1443,9335079443521531822237),(1445,1558357077675171922),(1446,27808651550416138681237526),(1447,11806353092076122865689),(1448,1878069771875745884),(1449,1558361479949549659),(1454,1121523865060974745),(1457,56826044448500371395133588),(1458,1121523315305160857),(1459,2515266406971510306941989988876316),(1461,1058472369826644083),(1462,37783211944482009621430304),(1465,1121523315305357481),(1467,846779546028187787),(1468,1058449279075721355),(1469,9298217483320551882939),(1471,1058452027854921882),(1472,1094477526137757862),(1474,8929061901822569136274),(1477,9187505488733100589209),(1478,1121502421899804825),(1479,1139539913106604205),(1481,11806479192865622130720),(1482,11806479192865622065184),(1485,1089974476467519658),(1486,3579060207452397232153),(1487,842273746773524627),(1488,1139539913106366621),(1493,309514329630174497402702397472),(1497,86441553675610017862246425),(1498,1094478076094898330),(1499,6494033124652764766344),(1500,842270998732841130),(1502,73450729886136926427529384),(1508,61816607172050968150277726847409750098),(1512,116009685147786),(1513,1425438),(1516,297140974714950986839901093940),(1517,1026942225639629000),(1519,57128644878783260614418486),(1521,12654903332112488210463),(1522,1094477525197996179),(1528,1058448728716075162),(1532,1094503917571096746),(1533,106114617491601),(1536,19948973277228446670471174),(1537,127005405601961),(1538,11806479223652350337056),(1539,117269494144196338226946082),(1540,122407096840658888262115334),(1542,12214657078),(1543,15436529718),(1544,103366643761299),(1545,869296444452053046),(1546,133605831155925),(1548,12215238710),(1553,5050894460773731803735194545209366),(1554,571996609764109550677930729494),(1557,873796744135131270),(1558,8966135548799832473746),(1560,1040432681274695830),(1561,1026921331898515606),(1563,127008157278374),(1565,1139544860371943580),(1567,111829918476942290041921591),(1569,11437499272096421175334),(1570,1121530463070388391),(1572,1067464173972308107),(1575,9335174031210683580598),(1576,127008761045161),(1577,12617969311018801094687),(1578,12886081569),(1580,1884389),(1585,1026917483809177768),(1588,842269899086954526),(1589,100617059385479),(1590,11544100894),(1591,9335169527061300076717),(1593,105564660367424),(1595,1135043461848514738),(1596,102816082665626),(1597,102816283992218),(1602,101716571013289),(1603,127008760971335),(1604,9335142475223409205418),(1605,14832787602),(1606,837765749569536138),(1607,1139539913509134509),(1608,1139539913509036205),(1610,12416573609),(1612,837755298839748666),(1615,1139547611231781052),(1617,96768768680071),(1618,127005338452103),(1619,15704752156),(1620,1058448728514551943),(1621,1058448729185837225),(1623,9298023807094353002650),(1624,127005405601927),(1625,96768768532615),(1628,130303873360038),(1635,10201538649),(1640,16644243545),(1641,1053925882802675799),(1643,1139516820946280621),(1644,869292046606991390),(1646,129204428857517),(1648,626464157735231702525732356240),(1649,1121502422503882782),(1650,129208119345182),(1652,15637799081),(1653,1825580289944514897476308764278790),(1657,14564303000),(1658,106114214731921),(1665,134156727894237),(1666,7121271967153038532638),(1670,136350985945208),(1671,1540294300922478614),(1672,1540364119910842390),(1674,85772310077578),(1678,9298276039463032807607),(1686,15235121320),(1687,9150625516330956480680),(1689,869297544769167533),(1692,1121502422705234089),(1697,12987016787981905428497),(1703,1094478076094898346),(1704,1094477526137757831),(1705,8412544060559849742471),(1706,18777373889419200718953653516160606242),(1711,1040434330542137483),(1717,1135036313881665706),(1718,100617126535337),(1719,1040432681274720431),(1720,8523422683936205406358),(1725,8671010152272834715817),(1726,15435964446),(1727,127001244287006),(1728,1135044011537268920),(1729,9298280542513239957673),(1730,11437499272096421175318),(1731,1022418831984132266),(1732,1121521114201645228),(1734,94569275523096),(1735,128654404550762),(1736,824254950418882710),(1737,846779546028318867),(1744,1139547611231748280),(1748,100065758928919),(1752,11544100960),(1759,11437373169657520111647),(1762,129205167055017),(1764,8966176069101918019757),(1769,9150634526281875972262),(1770,1917024),(1771,786479),(1777,843872),(1781,1099011913835569335),(1786,837770698042949747),(1787,1117019716348928166),(1790,1058472918575931567),(1796,12765583798204147130397),(1804,9187573052624927580329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72e3a880e31a21 0x442148c59717a5 0x4460a882910b2e 0x44411180371441) (w 0x664245411186ae 0x56c08886db070a 0x5b2088c3570b2e 0x90c06d41518fea)) (q (w 0x88e1ca887282b7 0x90e3fb84af1431 0x36a148c4af0fed 0xddc42e431592ae) (w 0xa5419583330eaa 0x18cc32e86710596 0x294c686432d8c6e 0xd5e4f387e08683))) (q (q (w 0x3921a0c341065d 0xd5c41381c7065a 0xd04132826b024e 0x3bc44c40e584d2) (w 0x3432072ca5501ca 0xd5c413432d94aa 0x217439a817f01ca 0x994196886d0506)) (q (w 0x2f9406d40e58f5a 0x31cc10882ce82ff 0x21743a38b65189e 0x139442584870912) (w 0x1dbc099884c859f 0x11f41678970865b 0xcb424487470002 0xb3e427884b101e)))) (q (q (q (w 0xb3c196c4cf10b1 0x35aa167c795064e 0x418743278422 0x9142b18705083e) (w 0x34b422784fb0bde 0x5960b284f50736 0x34121a0c6810e8d 0x454361817d19c6)) (q (w 0x5bc1ef804f0b76 0xdf61448b8c86af 0xa0c1438a030e0d 0xa1c14181c48757) (w 0x122e2b486d888db 0x1be4592887d14e5 0x36c15089070d4e 0xa5c1708058899f))) (q (q (w 0x274406d405983d6 0x145e2cf80da8a2b 0x16f2272c4e501b5 0x252406d45638b0e) (w 0x13ae2c384ea8b2f 0x36a2cac59501b5 0x16cc06d45998b32 0x111e2c384468b3f)) (q (w 0x36a150c2a101b5 0xa8c06d45b38b6a 0x13a62c384e88547 0x36a2daca7f01b5) (w 0x1f5c06d45bd921e 0x1b0e3ed80da8d33 0x36a36cc87f01b5 0x305406d46db977a))))) (q (q (q (q (w 0x1c162c38b848deb 0x36a05dc0bb01b5 0x161c63747079306 0x1cce4e780da8e3b) (w 0x36a3aacd1d01b5 0x354406d475d98ee 0x1dbe6a780da8ed3 0x36a3c2cb8101b5)) (q (w 0x2b4c06d47ab993e 0x1ece2c38d828f63 0x36a3dfcdeb01b5 0x30b406d47d79b42) (w 0x1f866e480da8fb7 0x36a05cc0b901b5 0x124c06d47f19376 0xdce1b980da8927))) (q (q (w 0x36a13cc27901b5 0x386406d47f597f2 0xce01980da8fef 0x2e6a074c0e901b5) (w 0xfac06d47f98b0e 0x7c60f880da87d7 0x19ba31fc63f01b5 0x161c0f0466f8b0e)) (q (w 0x1c2e38580da83c3 0x36a1fec3fd01b5 0x161c24a46158c2a 0x16762ce80da892b) (w 0x36a362c5870d89 0x2a2406d45a18b42 0x209655a80da900b 0x36a417ca8b01b5)))) (q (q (q (w 0x1cc06d41098212 0x210650980da80e7 0x36a429ca9901b5 0x2a0406d443d887a) (w 0x55e0ab80da90b7 0x36a098c13101b5 0x277c06d471f8e3e 0x21ce4e180da90df)) (q (w 0x36a43bcbb501b5 0x161c6c0487d9a06 0x9c613880da90ff 0x36a13ac27501b5) (w 0x161c644488d9382 0x115622a80da912f 0x36a2dfc5bf01b5 0x25c06d456f8ade))) (q (q (w 0x1df63be80da812f 0x36a11ec23d01b5 0x1bcc06d441f883e 0xf5e2c383d68de7) (w 0x80a2fac5870be9 0x5c406d42038b0e 0x34e06980da82e3 0x36a0e5c5870395)) (q (w 0x59406d42cf859e 0x596114837681b7 0x3ec69684f70a25 0x8a649d883e81f7) (w 0x161e3838a95065d 0x1c1e14382830019 0x185e4bf861709b1 0x22a644e84871155)))))) (q (q (q (q (q (w 0x12661b184991825 0x20a2447c88f152d 0x10404a48b18222 0xd8c2ba8c18812b) (w 0x61c40787190ed6 0x1d0c40c818f031a 0x1e440bb8818831b 0x20640c08790831f)) (q (w 0x304c4a38bb69173 0x2ab44078363070a 0x2d1c45c87190086 0x20740c6818f0ed6) (w 0x2eda021c16f1026 0x126460989470226 0x2ab44078363070a 0x1daa021c04302de))) (q (q (w 0x10e0218113831e 0x1d0c3c8817d1031 0x1c62021c043031b 0x712021c0431172) (w 0x63e0008cf50a7e 0x46e1d6846f0235 0x16ba145c28b0aad 0x203c237c8091266)) (q (w 0x44c0b78001155a 0x44c0b7846e8933 0x63624c818c8227 0x207a237c33306ed) (w 0x15ac3f6897909ca 0x14fe411856d1682 0x4b22abc4e512f1 0x4cc3c9412d86aa)))) (q (q (q (w 0x1db441988350f9a 0x21aa3e6c2c1004a 0x26004800f13ba 0x3e3e881810029) (w 0x31b200ac52910dd 0x293425e47ed9266 0x5f408688b706c6 0x293402d80930156)) (q (w 0x24e055810d06c6 0x343c57e89430e49 0x20d2409cac512c6 0x12246d847138e26) (w 0x1c4c6c2865f1026 0xe1c1c281fd05be 0x15b402d880914c2 0x4441b1816f0f52))) (q (q (w 0x37401b804301c6 0x10e08680930e76 0x10c1efc3df0f3d 0x33a40e240438126) (w 0x85e2d282168127 0x206441a80e31b09 0x310c50d82b48e27 0xe8429882229027)) (q (w 0x14c610d84ea8447 0x121c0d5c3370355 0x137413d8377172a 0x52c4b186df0ce2) (w 0x9ee14b865f0cb6 0x127a32dcb39187d 0x12bc209449f9652 0x1984389486f8d46))))) (q (q (q (q (w 0x258c26c81ca8e27 0x1e3445d48b9958a 0x1a6c2b4824a9183 0x32942988ae8918b) (w 0x19e437f854a8a63 0xb0e161805a8a97 0x13dc27a8c5912aa 0x2234063850a9197)) (q (w 0x121c2bf40c79196 0x3bc3d1450b85d2 0x22843e484370d3e 0xb0c4aa881d052e) (w 0x144c28881c7076a 0x70441c84f709ea 0x31e0638c590386 0x13e427a81e91451))) (q (q (w 0x232425e80c71192 0x7064ee87d0818f 0x1a4c11880450ffd 0x11dc4cb85ca8387) (w 0x1eb40d3851d03d3 0x3dc0e180450fde 0x30421780d9160e 0x14943cd80370f2a)) (q (w 0x279c10e89e48387 0x70c118852517a6 0x1eb40d384f28387 0x240c09f86ac8463) (w 0x33440b187008587 0x1e603c801d0342 0x323403c810b000d 0x114091808911ee)))) (q (q (q (w 0xdc21780d901ee 0xeb46458bd10386 0x31c060844508ca 0x6cc615837280f3) (w 0xe64223807901ea 0x4fc55840798182 0x281466888a5107a 0xfa420c841b1636)) (q (w 0x111c1d686130122 0x6cc0918045088a 0x146c0d980f50a36 0x70c06080d900f2) (w 0xd34086407997a2 0x3040ac80790306 0x58a03cc1c3006e 0x1c1a031c06300ce))) (q (q (w 0x267c0a04067818e 0x4085806704ca 0x111450580c7160e 0xdca033c0790182) (w 0x1062044c2d30dda 0x224134406780ce 0x19c1f3806913ce 0x111c03c8b070002)) (q (w 0x64c03740678182 0x216c54a800080d3 0x5b409380690d12 0x746af800080df) (w 0x279c58d817880f3 0x18c03480650fea 0x18ec037816f0316 0x119401b847b0d4e))))))) (q (q (q (q (q (q (w 0x278403c842f076a 0x322c22384450752 0x60c42c40638732 0x166464a8d6e80cb) (w 0x99c1078df70526 0xdc00089e703b2 0x136026805a80d3 0x27840318ae500d1)) (q (w 0x111422383a908c6 0x3dc0e180d90802 0x18e03380c10062 0x6f40dd844702ad) (w 0x19c018839900c6 0x23ca031c0c70182 0x31c09640678e4e 0x1be2b588a280d3))) (q (q (w 0x9a4654854707d5 0x3e421683e90002 0x3f4018802f0006 0x118c1d6844700c6) (w 0x2172001c0c1088a 0x2f8c23b402f920a 0x42368cb28063 0x30407e80f90006)) (q (w 0x1a4a001c0c700c6 0xb0c406400f801e 0x11bc01e4063902e 0x22606383b280f3) (w 0x42048c0c7155d 0x31c0064011818e 0x1e0638006801b 0x102207cc0c70fbd)))) (q (q (q (w 0x31c5c5412d818e 0x58e0638b4682b3 0x318a0d0c0c717b5 0x31c6a941bd818e) (w 0x83e0638d708387 0x30ca149c0c70925 0x31c17542d3818e 0x7be06381ee85d7)) (q (w 0x8820a0c0c70281 0x31c2664221818e 0xe660638a84869b 0x712035c0c700d5) (w 0x31c0ab41c5818e 0xece063877e82af 0x10aa1f4c0c708d5 0x31c3024401818e))) (q (q (w 0x1ee063807a8813 0x22a0d8c0c70361 0x31c20f408b818e 0x107e06386f28833) (w 0xc5a215c0c708e1 0x31c1dd4317818e 0x10b6063846c8777 0x46a0c7c0c7031d)) (q (w 0x31c049411b818e 0x31e07185768127 0x5d60ba80ef1491 0xfd4080827d0205) (w 0x2c6c2b9869c84fb 0x80c335444580b6 0x1e643ca84e1034e 0x11820d3c2df0b82))))) (q (q (q (q (w 0x111e39d879b01d6 0x118e0ca85550fd9 0x21b43c78ce30709 0x34e4636419b8336) (w 0x1e4c1858d330f1e 0x34e41448c68870b 0x14c454944658f1e 0x1e9c6bf897914e2)) (q (w 0x4443d48d7d0ad2 0xe14232878f0336 0x1c5c0c8419b8f26 0x218407785de8323) (w 0xe441c784ac870b 0xe441c78b0a88cb 0x1196232879688d7 0x13b2236c5b30111))) (q (q (w 0x1fca237c391071a 0x21c2238c8790ada 0xf4a249c8790ad6 0x9e4647868d0812) (w 0xf4e27285570436 0x1192256c3850f2d 0xe1443286a113aa 0x275c59a44658f2e)) (q (w 0x1e5c4328861070a 0xa545f88127071e 0xb0424983d30b22 0x21d41c883930dc6) (w 0x119441688790ad2 0x2b14256438588e2 0x3642c24385870a 0x11ac4eb846e88cb)))) (q (q (q (w 0x361c3aa446b90d2 0x12245728748895b 0x13361c2881108fa 0x13ea276c6f50db1) (w 0xc2248b23095e 0xe3c2cf8315099a 0x218415088650722 0x211c3cb818301a6)) (q (w 0x21a41c28811006e 0x2d3423287488893 0x112444284b5074e 0x218443487970306) (w 0x211c1c8838f071a 0x20441508865006e 0x11ac44043a7870a 0x22144308865074e))) (q (q (w 0x139c1ae87708893 0x2184091848704ea 0xe1440888690f2e 0x11241d3888110ca) (w 0x121c25c444981b2 0x9c4093886910c2 0xe341d388810892 0xe144088391071e)) (q (w 0x4fc3cb43a790ca 0xe3c1c684870972 0x21941d3882d0722 0x32340ab438f90d2) (w 0x13943fb81d90daa 0x21c43f988750893 0x20442b5856d0ad2 0x22041d38879070a)))))) (q (q (q (q (q (w 0x21e21c7c861071e 0x30c423843a78ada 0x12244408749060a 0x177c23a846f01b2) (w 0x20441c8838d10c2 0xce448b438d870a 0x11ae5bc89b488cb 0x16443718ac50719)) (q (w 0xe3c1c88393052a 0xde21c7c49310d2 0xe321c8c6791422 0x35bc16f83910d4e) (w 0x211c3cb8183071e 0x20440ec8869006e 0x124c1d387f3070a 0x22f4088884e870b))) (q (q (w 0x1b0c15181ac871b 0xc0c43f438f874a 0x2c640b643938a56 0x50c5498372874b) (w 0x20fa1b9c1230542 0x70c0d743a78186 0x7120d7c21f042a 0x11be6e281c398f2)) (q (w 0xe0c12c83630f65 0x15ac4518cdd0766 0x54450e813f127e 0x8440de42598632) (w 0x1a221d9c7f704ca 0x11c618c893f153e 0x16a23aca9f02d9 0x1b41a888a30fee)))) (q (q (q (w 0xaba249c8a70ad6 0x2b841658dbf00a6 0xabe1c2863b0cc2 0xc241c4828d009d) (w 0x166a25cc10d02de 0x6fc31c85db0402 0x22266c4b9061a 0x27c20080098026)) (q (w 0x5bc36e82870082 0x126c0008a3b0002 0x27e0b784b9099a 0x19e435e80790b0d) (w 0x4fc353899514f6 0x3bc5678479024e 0x9423e80330232 0x16541da83bd1ade))) (q (q (w 0x16c42a681a513e2 0xa1c10085db0bae 0x124c13581f5050a 0x101c04d4079813e) (w 0x126c20083bf02b2 0x1e42e3409b893a 0x28c203cc001061a 0x23b20fac1bf147a)) (q (w 0x1f1c4bf8b6d0e56 0xa1e1678a070696 0x9fc08c80ef1561 0x3440b481270f8e) (w 0x15240fa8369050e 0x106c206812d0816 0x56404d83e5077e 0x11f424e85a3035a))))) (q (q (q (q (w 0x7340e7801d1082 0x176c2eb87d703f2 0x33a41338dc5043a 0xc3404f81bf14aa) (w 0x26e00080790fee 0x2402096c92304fd 0x1f1c4b888f11756 0x176c23e8dc502d3)) (q (w 0x9ac1428201087a 0x403c87f70136 0x1e6186809f0926 0x26e06c82db01d5) (w 0x159c494841f11ed 0x1e41268cf3037e 0x6b45b988f6835b 0x3a41fe41ad849a))) (q (q (w 0x1e4184824d035a 0x73e09f8474835b 0x23c40e7820914a9 0x27c249852501d6) (w 0x16c3fb8d390666 0x371401b81ad00f2 0x16c20d6c1ad00b6 0x6b440186570a9a)) (q (w 0xff41ec87d6835b 0x128423380f883eb 0x1c7c3be8cf3186e 0x1e40fa81f70b3e) (w 0x7d637a813081f3 0x1df40fa80f90dd9 0x150c64280e881f3 0x1df40fa80f9150e)))) (q (q (q (w 0x185413080e884ff 0x7d4543854304fe 0x33cc07c841f087a 0x1df42cf871f00f2) (w 0xa1e12680e884ff 0x19c435e83750079 0x3ac4818032807b 0x28401e863311e2)) (q (w 0xccc1b3815f02ba 0x32ac2a185ef0bda 0xc0c143805b190a 0xf6c1ee87d705be) (w 0x10f413f84a107aa 0x1c7c0fa80f9083e 0x1df42cf847d19e6 0x1e404f8493037e))) (q (q (w 0x24e4019403d835a 0x18cc01288f10232 0x28465580e88143 0x107c05d809f0926) (w 0x1e467985d30e3e 0x94075847881f3 0x1bb428c83b5132a 0x81423e807901f2)) (q (w 0x3e62e984ed03ee 0xf040aec56911d9 0x1af46ea84d9036a 0x27c01e847d01f2) (w 0x3554476415f8926 0x40c08083cb0576 0x2d3c1bc84b30962 0x217c26c84dd01c6)))))))) (q (q (q (q (q (q (q (w 0x1fa446988bd0ec2 0x32ac47c41f7870a 0x213c4598b93106a 0x27c24981f7036a) (w 0x6b401e802500f2 0x6d441441f785be 0x57c20f81f71032 0x3e433886210d7a)) (q (w 0x27c24985d30e3e 0x1e4679847d007a 0x16c40d2880281f3 0x2846e288f682bf) (w 0xe841e8815f083e 0x7de67985b30942 0x5c37689c90141 0x175c295820103f6))) (q (q (w 0x6d435e81f709da 0x27c03c80f908fa 0x69425e40a18926 0x12841e888b703ef) (w 0x1f1c29585d70b66 0x28603c80f90142 0x12841e881f711d9 0x28429585d70b66)) (q (w 0x240403c803d01f2 0x6c2050c03d0142 0x25c02282d5017e 0x14ac1ca812903aa) (w 0x73447b40978606 0xa8c07b82db01f3 0x1e467980970606 0xb52094c0a1008a)))) (q (q (q (w 0x25c181812901f2 0x25e03c8cf30142 0x176c1008d6d002d 0x239a00bc0970606) (w 0x15ac2b488df0fee 0x286476856d00b6 0x2eac1bc8a330e89 0x3e60da86c70cf2)) (q (w 0x3e442a87f710ad 0x26b402d85e30af6 0x15a435f856b0ada 0x22ca094c4b5036a) (w 0x15a42b588b50fee 0x4a40d8cdd700b6 0xb7429641298142 0x1aa424487470676))) (q (q (w 0x4a40d88025096a 0x27dc41f41298142 0x4a412588b710b2 0x12d448e40a18142) (w 0x2a342d180a08253 0x237c2ab88e68143 0x15b402d856b0ad2 0x139457d41b191da)) (q (w 0x5c0d880a083ef 0x1e40d6803d012e 0x1802100c493013e 0x27bc16384390352) (w 0x8161a280e305ce 0x57c10281f712e1 0x265429f8219076a 0x8d436386bd0cc2))))) (q (q (q (q (w 0x4a40da89a109e2 0x2a342d181e50912 0x16a094c319004a 0x15ac2b687570aae) (w 0x15a43ac81e58eb6 0x5c05081290eb6 0x1e40d6803d012e 0x4a62498201013e)) (q (w 0x86c31c825f0bb5 0x16c1a781bf1956 0x28409488b70ada 0x6b401e8097002e) (w 0x5e249809f00f2 0x22f4033857f10bd 0x1e628587c280cf 0x23b445b89270e45))) (q (q (w 0xba456880790cee 0x23b203cc02512e2 0x1462033c2e900ce 0x265423c83b519d2) (w 0x25e07781d10d7a 0x25c0da806710bd 0x942438b410066 0x12c457b4067802e)) (q (w 0x1d7204bc3850966 0x37140ab409f89ca 0x6143b340a186f6 0x52c6df80248253) (w 0x96c12a83790ce2 0xdbc1db8823030b 0x50c2728256835b 0x209443b80d30b6a)))) (q (q (q (w 0x22da0fbc82f01ea 0xfda100c7a90306 0x6d41e3847f0b5a 0x18cc4d686bd09b6) (w 0x8161c284b50c6a 0x8d61c2837f02d9 0x1bac11a85710409 0xd241a287e70372)) (q (w 0x23b20dcc7dd118e 0xb7c17281b90526 0x21ec0d685c1030a 0x22dc41180ef0666) (w 0x1ea444a81f70402 0x6b643d8333107e 0x1d6c0dcc2e70309 0x14620d6c2c1035a))) (q (q (w 0x32940ed82390126 0x16c4028cb1077a 0xccc18c887b035a 0x208c091882e835b) (w 0x6b6199887b035a 0x48c0a2846b1005 0xccc43d88230186 0x17bc1b282a883ef)) (q (w 0xf6c0d085608403 0x1fc44a784190dda 0x167c2df887d0fae 0x12bc0b883c08343) (w 0x8441228514846b 0x24c5ae42578766 0x20bc1ac81568127 0x2adc29b845e84bf)))))) (q (q (q (q (q (w 0x25b4363863b024e 0x2d4c3df427f8d7a 0xcec2d18a7b10ee 0x25b42f485e30666) (w 0xa1e35f89ad0d7a 0xb562d180030f7d 0x21dc13883330bce 0xa1c35f89ad04fe)) (q (w 0x9fe25a8037093e 0x274c21a824f00b5 0x2e5413581eb0466 0x9fc53d833b1726) (w 0x12d4160828709e2 0x19e401b849f021e 0x1362119c6c70c1a 0x127c0878233118a))) (q (q (w 0x1a5a087c4b5006e 0x32c44842338ad6 0x35aa119c2330197 0x122426e424f9922) (w 0x6660cc837c84ff 0xc0c57881fb0055 0x2b84093846e83f7 0x2b44137805a850f)) (q (w 0x8543fc426f86f2 0xffc31e421586b2 0xc360aa82b905b7 0x15c11b86030d71) (w 0x17a4057801f07e2 0x5b459e84ab02aa 0x18cc4b6862d135a 0xe1425d86710ce6)))) (q (q (q (w 0x12ac0578b30803f 0xc32057c4bb167a 0x1acc4b686310dfe 0x2af2057c4bb015e) (w 0x54c25580a507e6 0x1bfc318896d02aa 0x12ec05785e90e12 0xae416d85e8814b)) (q (w 0x18d431689ad02aa 0x21404180a502da 0x9ac521805b04da 0x7c553840303d6) (w 0x1f7447685b70976 0x1e0c3d4853306de 0x19541c4401f914e 0x21648d85c88107))) (q (q (w 0x1192052c2851805 0xaa2057c5eb12e6 0x258c4954153860e 0x20bc41f41eb89b2) (w 0x4c00283330676 0xcc211bc03710b2 0x2e7c16b835900f6 0x4c002880308d6)) (q (w 0x276203dc29f0286 0x2c00980050286 0xed4275851a8017 0x11ec56885b1038e) (w 0x19744c786711b7e 0x147a0a1c6370c66 0x172c25984b10566 0x249c18e861b0b92))))) (q (q (q (q (w 0x236453e83a7112a 0x198c47588a70fba 0x258c33a89090ce2 0xb5c16f83750cee) (w 0x1ea401b88590306 0x89c2c68385116e 0x1416b8301134a 0x1f5a136c0f30546)) (q (w 0xae630a87330a1a 0xb6e07982a30b09 0x216447682370b6d 0xa8c16b4237806e) (w 0x3a42d0430d81e6 0x1340c9807502c2 0xb6c136833301a2 0xa9a026c30d134a))) (q (q (w 0xb7c2f98201095e 0x64c11f8a4e8327 0x21640c18895009a 0x23ac45b87a9006e) (w 0xb6c1368333046e 0x13618689a50602 0x13411480c30001 0x13601b82db04da)) (q (w 0x225412580e109cd 0x229c3c1875b116e 0x25a0c9c04d0f52 0x29cc37d85cb078a) (w 0x242446388eb05ee 0x1af40da84d90c6e 0x60c44a864f0c66 0x362415c82d88403)))) (q (q (q (w 0xc542df87330182 0x2c41f82ef0402 0x13640da84af11da 0x193c31986710d7a) (w 0x1d6c0c988950496 0xa8c42c8183009a 0x22dc3d488a7006e 0xa5421783148017)) (q (w 0x11f441f831d18a6 0x2e40b88b1d0666 0x24dc25a88ed0b3e 0x18d433288a7095e) (w 0x1802026c637131e 0xac40f3842f1432 0xa541ba8379062a 0x36fc37e8859044e))) (q (q (w 0x1fc416f830b0552 0x3bc46387dd0efa 0x18cc33886370cba 0x6dc10240c195c2) (w 0x14dc36b86e90ab6 0x2adc1f682bd0d0a 0x121423f80c111da 0x13644b4847d0496)) (q (w 0x27544d686bd009a 0x231c57086350c66 0x225407788b7114e 0xaa2060c3850b82) (w 0x10618581250082 0x10a4154828d0129 0x344020815900ee 0x1cc43c1830b03be))))))) (q (q (q (q (q (q (w 0x6040bb88590eb6 0x3040b7818302fa 0x208c45b80a30026 0x20a009c7a90016) (w 0xd8c6704041832a 0x13640da84af11da 0x60457086330d7a 0x10409987830e62)) (q (w 0x4cc3c1819501a2 0x229c45b8013124e 0x1ea444a800b1046 0xe0405e8b628083) (w 0x6fc0ef835f13b6 0x65406880050082 0x4c49381330f06 0x2c41188a7116e))) (q (q (w 0x25a002c7a9112a 0x172426c81b50566 0x18cc1e189090d7a 0x2b3c55886fd0c6e) (w 0x1cc2020c0ef15c2 0xc5c02081810516 0x1416f830702a6 0x4cc3c188eb118e)) (q (w 0x229c45b8013124e 0x1ea444a800b1046 0xedc0c18040800b 0x23ac41188c710b2) (w 0x5f417680408107 0x249c04180050eb6 0x231c44a801311d6 0x208c45b87a9114e)))) (q (q (q (w 0xf2404b40058016 0x172c26c81b50566 0x18cc48486bd0b92 0x5b45588acd0c6e) (w 0x2561c28b668027 0xe7a051c3850cfd 0xe1434240bd870a 0x54e1c289b2824b)) (q (w 0x17da0bbc3850d0d 0xe1415e4193870a 0x77e1c28bd8836f 0xe720f3c3851811) (w 0xe142874201870a 0x8a61c286d2840b 0x94211bc38519d5 0xe1422d4251870a))) (q (q (w 0xa2e1c285c284db 0xada146c3851801 0xe1431442a7870a 0x9f61c2827c8553) (w 0x36a01ec03d12c1 0x119c34c88530efa 0xf405c859f1876 0x2b442b28aa48563)) (q (w 0xade207811110b2 0xb7c15b80e90261 0x19e415884c90526 0x2e425784d90d8e) (w 0x23b42cf803d0bde 0x2d2c5bd403d90f6 0x1b6438583ad085e 0x178c2a982ea8263))))) (q (q (q (q (w 0x2bfc09885a30b66 0x177447b880301d2 0x26b435e896d096a 0x4c601e81b50d7e) (w 0x6b401181930e05 0x1e0c23c813d0272 0x231c09980ef15c2 0x18ec33c84b50fba)) (q (w 0x26b435e89950d8e 0x6b644a81b50d7e 0x2164149c3550731 0x2b840d68783024e) (w 0x225400b89e50266 0xf40da86c70c76 0x4c406183d31046 0x225414387a8835b))) (q (q (w 0x1b1c31d81ad0b62 0x30c411803d036a 0xdcc42d403d8262 0x1ea42e6801e8263) (w 0x6b618c801c803f 0x127a064c0c90039 0x2ac1ef42b1806e 0x3ee20480fa856f)) (q (w 0x222a055c0ab13e9 0x24dc10041cb8396 0x225445387dd116e 0xae60618b1b09fa) (w 0x362416f8af511d5 0x87c4768999041e 0x11ac35d835d06b2 0xae40a281f700f6)))) (q (q (q (w 0x30c160887b1006 0x1ee091803710b2 0x30e0778acb15c1 0x7de4f280ef1681) (w 0x208c40c8d430e31 0xae6176827c843f 0x169c14c819302a5 0xc0c3f54153858e)) (q (w 0x217c0c188bc8533 0x2c3c3df42bd806e 0x48c00182750e4e 0x23cc01b885f134e) (w 0x239c58d86ed0542 0xe422875505be 0xc3aa84e50bf9 0x294c25642d9908a))) (q (q (w 0xb6402d821b0656 0xe00188450542 0xe9406c804514f9 0xc6436d82df0006) (w 0xb6601b885f0542 0x49c16c851515d5 0xd6411d8249195e 0xccc01b82a1037e)) (q (w 0x1e140ea87ea8493 0xa6614c800283ab 0x92414c81d50bf9 0xb5a0eac31900b6) (w 0x926150876904ea 0x1cdc022825f13d5 0x1fac1f4823d0102 0x92400183050606)))))) (q (q (q (q (q (w 0x221c02d81d50ede 0x1e22040c0370632 0x193412f80e109ce 0xc18283030ec2) (w 0x226c4568319110e 0xdb2001c8bd0246 0x2c5c03e825f1412 0x35bc3fe81cd10e6)) (q (w 0x1e143b482d70492 0xdc44380810006 0x1eba001c7af0542 0x239a001c003057a) (w 0xba4597408182ba 0xcfc11685e882bb 0x29c00c823683ab 0x9b2053c0530206))) (q (q (w 0x13741e580190966 0x258c081810109b2 0x2b34029865f0c4a 0x8b606f817d058e) (w 0x137400c813d04f9 0x258c081816d09b2 0x37c0be86250c16 0x12cc2c48ab8846f)) (q (w 0x64c05e829d027a 0x33c30e861f0ca2 0xf3c00d80a908ba 0xacc0be81030202) (w 0xf240a982508153 0x137409e80210966 0x18cc363816d09b2 0xacc05486210c4e)))) (q (q (q (w 0x197c51285cb0592 0x37c11682370dee 0x16a010c49702fa 0x240c1bc83a704aa) (w 0x188431286330cee 0x2a601b885902fa 0x1a8c230801904f9 0x40c3ee88c7112a)) (q (w 0x4f424b817d0152 0x3a406940198f52 0x4fc50e83a70032 0x12c41c540198f52) (w 0x136411781ed0966 0xaec33886bd06f2 0x5b41d283cb0c66 0x40c08080191562))) (q (q (w 0x125c3d4817d0152 0x6f200cc03710b2 0x3fc0ed81d1075e 0x1c4406a40a98512) (w 0x4340278bfb0152 0x2f4c0be80ff02de 0x6043d440a982fa 0x24cc03f40d58e62)) (q (w 0x13c0b781811012 0x118c06a856d00b6 0x13c06a856d00b6 0x1f6a03fcc550a82) (w 0x1943d440d589ca 0x20ac0c1879280cb 0x12bc2f9852e81bf 0x8e4120832e81ff))))) (q (q (q (q (w 0xb7c0e382c482a7 0xccc104838304c2 0x197c3348a570642 0xd6c536417d852e) (w 0x253c2e785ef12fa 0x6060ec8cb9006e 0xa320edcc91064d 0xc0c3fd405780ae)) (q (w 0xec20f6c39305c6 0xa0462a422f83f6 0x1c84003423d8506 0x31544ee83ab0256) (w 0x4ae000816f0316 0x8f42a0865908c5 0x24cc1c382518512 0x132c3c9425582de))) (q (q (w 0x9b449f831e84db 0xd7c11d8261038e 0x10ac1c481bd05be 0x44c0b789330666) (w 0x5bc4998251006e 0x12d451b41138002 0x1d143b0813f052e 0x946199835506c6)) (q (w 0x16a136c1971b61 0x34007427584b6 0x11444594007800e 0x3e06f8834801b) (w 0x99c13481fd07d1 0x2740ff804881bf 0x19445b40498132 0x342b580648133)))) (q (q (q (w 0xd7c4b78d8e80cb 0x363a0feca2f02de 0x28bc0fe8323032e 0x7f4054875883fb) (w 0x63c3ac41fd80fe 0x1e040c481870e5e 0x61e0b78a2f03fa 0x18ec570812700d1)) (q (w 0x44447381b50d8e 0x139c3c08195030e 0x208444980ef114a 0x2d12034c7a7006e) (w 0x23942d182050afa 0xd8c36880b90be2 0x12bc1e084b3024a 0x11dc26c81b5089a))) (q (q (w 0x24244c786bd0786 0x18dc3198ab1159e 0x1a441e8939027e 0x61c46184e70f02) (w 0xdc410889301de 0x2d42034c8a50f4e 0x24e436686350af2 0x34cc00040b981de)) (q (w 0x238447380b9107a 0x2dcc3f885a31b1e 0x239418585d9046a 0x13f4034847d090e) (w 0x1e9c01b8821030e 0x1a62d888a51126 0x4bc47286950f01 0xf043518773090e))))))))) (q (q (q (q (q (q (q (q (w 0x208407781870222 0x1a421b87a7006e 0x1e020c4c893114a 0xf0425b82df15ba) (w 0xa5c09f8a190dfa 0x1a421b8189107a 0x224c0778187114a 0x1a63d380371042)) (q (w 0x13741e180230165 0x14c0778b1518a6 0x197c4b18ac50dfa 0x145a029c29711fe) (w 0x1b1c2d186611592 0x1cba0c4c4d90876 0x49c149418f8aea 0x2b9c570883d0f02))) (q (q (w 0xed40af87a71766 0x1af431d89950432 0x20840c381b50d8e 0x22940348759006e) (w 0x63a0afc89311ca 0x1e045588363084a 0x22940c38133027e 0x2084034875901c6)) (q (w 0x44441e87a7006e 0x224c470815f11ce 0xaa4281864682bf 0x172c1e5801b03e6) (w 0x1bbc08180c70c36 0x265431386610d7a 0x38c0d18aa90d4e 0x4fc02040c785da)))) (q (q (q (w 0x8dc010865f1b0a 0x57c17687a70266 0x22940c388c30fb2 0x1a43ac889301c6) (w 0x1a434d80371042 0x57e2ac805a80d3 0x15a402d83e30d35 0x1d44212870d0ada)) (q (w 0x137c33d869a830f 0x129c2c583e10a76 0x25b43a6874f086e 0x1d4426d86bd142a) (w 0x6fc2578043031f 0x168c668859f030e 0x5bc42483408087 0x2e842b48cd283e7))) (q (q (w 0x1d3c0c784b70e72 0x61c0df874d0ea2 0x7cc2d18cd10b3e 0x92c3a8864d0086) (w 0x18ec49c873a8087 0x7ce3a68c3f0dca 0x15a402d8a710d35 0x1dcc093824b0ada)) (q (w 0x7cc354873b01d6 0x1d443a6874f086e 0x29dc03f41fd8e86 0x33440f9816f0682) (w 0x1b2203fc74f0ea2 0x3ac1ae8773025e 0x4441a081fd0e76 0x1d0c3a8807f0d52))))) (q (q (q (q (w 0x10dc23e8cd1045e 0x111a03fc74d0e9e 0x30fc372863b1272 0x16c10d869a83e7) (w 0x1fe4125856d0ad2 0x1ce40f986a906ba 0x1fc25b84d509a6 0x1d0c3a687510e9e)) (q (w 0x363423e8cd1045e 0x33442d1859f0086 0xde2021c7510c9a 0x19e435e824b0c56) (w 0x1cec50b86b312da 0x10c2ec82df0ea2 0xd043a7847d19a2 0x3ac3b9407f8e8e))) (q (q (w 0x1fc09f803706ae 0x1cec3a7875119a2 0xc3c0c08d8c83e7 0x15ac02d80cb0a52) (w 0x1aa412581110ada 0x1d44326874b03e6 0x10c54685d90baa 0x1d3c21b847d19a2)) (q (w 0x2a8c6c641818e9a 0x12bc0c041fd951a 0x1d44326804303fa 0x56a0c0c47d19a2) (w 0xd0429083870b3a 0x7f443e8a8d02de 0x36c11f876e82b7 0x7fe43e844f0bde)))) (q (q (q (w 0x3a41668cb90bdd 0x11cc1d283150666 0x1cec03f813f085e 0x1d1425782df0e9a) (w 0x1d3c0ad8a8d03fe 0x7f40c0887d1b12 0x10c2ec87510c9a 0xdc3a3847d19a2)) (q (w 0x2b3414a831480ff 0x3ac0f9813f085e 0x1d1425782df0e76 0x176454681fd03fe) (w 0x1934021818102b6 0x1d3c23e8cd10ea2 0x24aa021c07f0e86 0xcec50c86b101b2))) (q (q (w 0x1dea03fc13f142e 0x19f4386407180e2 0x1514135808d0836 0x25b433c86bd06f2) (w 0x31ec09384a90d66 0x2a3410382df1b1a 0x1d443a685d50bb2 0xdc3a383410e9e)) (q (w 0x2363a5804500e2 0x3634035868b18f5 0xc0c352802a81d3 0xea407481ed15e2) (w 0x168c4ba87390ac6 0x1fc3548071011a 0xdc02283410e8e 0x17743a58cd108fa)))))) (q (q (q (q (q (w 0x10dc0218751096a 0x1fe39d874f0e9a 0x8544368b1b19a5 0x17645468d8d061e) (w 0x2363a68cd108fa 0x63c6c681870495 0x2864354808d0b46 0x10dc3b9812f0e72)) (q (w 0x10c3a884b50e9a 0x1cec3a7807f01d6 0x23142b68b08811b 0x3ac50c86a90496) (w 0x1d3421b8043096a 0x1fc3a8873b0e9e 0xd5c1a0407f811a 0x1d44668807f011b))) (q (q (w 0x3a612b805a80ff 0x43c125815b8ada 0x1d443a7823302ae 0x334403f80170086) (w 0x14dc2bc82288303 0x19944d681b703aa 0x2a74366863507da 0x1cec075813f1272)) (q (w 0x1d34242847f0ea6 0x331c0c08743096a 0x1fc021874f0ea2 0x1aa40f288c48303) (w 0x10c2ee87510302 0x1d44668808d00fe 0x1fe04687508087 0x7401289250b55)))) (q (q (q (w 0x13fc0648480811b 0x28e413640c9803a 0x7fa0c0c2b7009e 0x114a0b8c1710b3e) (w 0xd6c064805b011a 0x94022801d0072 0x7432587c88073 0x11401c807102be)) (q (w 0x7443181fb0f92 0x334423e8489004a 0x4a426340398086 0x181c35a82f31726) (w 0x19c40bb80a305de 0x240c50c863307de 0x73a046c0e10586 0x18cc19b867102ca))) (q (q (w 0x213c0868903011a 0x1e7c07088af0f9e 0xb7c36f865a811b 0x222c48182470c6a) (w 0x206414b879f027e 0x28c0b781808147 0x334423e808d006e 0x227421b8483091a)) (q (w 0x222c021879f01c2 0x252c618408d8072 0x15ac02d80cb124a 0x7ec0e488b70ada) (w 0x1dca051c47d19a2 0x31ec093814d140e 0x4346d880a300e2 0x11f401b81fb008a))))) (q (q (q (q (w 0x227421b886b19a2 0x222c021879f01c2 0x1c601c808d106a 0xccc1ac83530155) (w 0x28e3cf85e10ff2 0x16c34d8143050d 0x222c45b856d0ad2 0x38444e843705ce)) (q (w 0x206444580430f3e 0xe4046883500e2 0x13a44bc88f68087 0x213c08887b3166e) (w 0x33440518db10086 0x1c401c808d106a 0x5bc0c0810c8087 0x334423e80390086))) (q (q (w 0x10e4868dd48073 0x16c34d82570195 0x33442b685690ad6 0x5c0ab824b0072) (w 0x82a01cccd10072 0x252038c0c30a0a 0x2bf4455408d87ea 0xbdc2bf8894812b)) (q (w 0x226444580371096 0x2c7414a85928147 0x12bc460878712b6 0x1a8c4d8802f024e) (w 0x38431d8a970dbe 0x17d43d686a70d42 0x28c01b88bb1156 0x10dc43740c38072)))) (q (q (q (w 0x18ec313828a8193 0x32445340cb8cf2 0x50e17b857f0253 0x50c4b8414d8562) (w 0x23b20a6c037029a 0x2bd20afc2f71642 0x57c41988ad0676 0x59601c82f70afe)) (q (w 0xdc01c814d065a 0x1e5411887a8829b 0x53407080370303 0x53601c80a30186) (w 0xdc19680390285 0x50e06180390146 0x18ec31380a7152d 0x22b459584570df2))) (q (q (w 0x15fc0af87cb0f3a 0x217a0afc03905ee 0x50c0af884d0076 0x30c01c80a3006e) (w 0x6020a1c14d0632 0x28c01b814301c2 0x32c35341438072 0x223c17b8477027a)) (q (w 0x1e7c427843701c2 0x50c3e788af113a 0xe405180370186 0xa54066822c8147) (w 0x49c421895b0222 0x1e1c4608ae11206 0x1a9c09986a30c76 0x209c2fa87ad01c6))))))) (q (q (q (q (q (q (w 0xe445588cf0fca 0x92061c0a3004a 0x57a065c57f0252 0x2c406581650632) (w 0x32e07580250072 0x4fc25a88b11019 0x1e4440b888f0d46 0x3ac01282ed019a)) (q (w 0x18c3dc80208253 0x7a4252813f09de 0x10dc35189b1111e 0x9fc1fa805280c7) (w 0x361432f89631172 0x1f2c44f88171066 0x2be457e405380c6 0x14c3c8879d0f26))) (q (q (w 0x21444d8802080a7 0x1e5442687bd101e 0x1fa4469802080c7 0x26c459088290287) (w 0x13040538ae0829b 0x1be4489863b0c4e 0x205c4568b2b0b4a 0x1ca2053c14d0f96)) (q (w 0x29c3c8879d144e 0x14c18c80630222 0xe407580cb0252 0x14e06180a3004a) (w 0x188431d828b0719 0x4d435388350ce2 0x72c10b813f027a 0x223c39480eb05da)))) (q (q (q (w 0x1e7c45d8819086e 0x14c3e788af113a 0x14e05180250072 0x2c84353838d0e25) (w 0x634176889d1a1e 0x4340bd80e1006e 0x374054879f1176 0x20ba029c03900a6)) (q (w 0xbec0da406386ba 0xcdc57181008147 0xa6c30f831d019e 0xfd432880bd02ee) (w 0x136415484310872 0x1af41e1847705de 0x1994311898f0ce2 0x18dc31986fb1562))) (q (q (w 0x210c017813f0c6a 0x21743f288cf0582 0x22ac07084e7006e 0xb545b6402f8f5a) (w 0x23cc3c682710666 0x48c0318a93105e 0x139c3c3802f01a6 0x220c44c87ad01c2)) (q (w 0xdc196402f9156 0x1ea40708018814f 0xbdc01c857f003a 0xbdc01c857f114e) (w 0x14c01c802f014e 0x168c21787be8033 0x12dc09789131572 0x226c1998714814f))))) (q (q (q (q (w 0x29c3ba8063105e 0x212c444879b05ee 0x29e069839b006e 0xcc061c2f7099d) (w 0x27b2053c123014e 0xac402d81310436 0x640538815059e 0xe4029802f006e)) (q (w 0x242452d85bc8033 0x240c4c98637076a 0x1e7c017c0e1027e 0x22ec17b888b014f) (w 0x32e44e8037109e 0x4fc481895d1325 0x222c459879f01c2 0x33c0658dd4819f))) (q (q (w 0xbdc0298039106a 0x227401b884f1176 0x30c3cf40cb8032 0x22ec44580530196) (w 0x201c01b8019109e 0x30e2728c248033 0x71c284861311b9 0x4fc567898b076a)) (q (w 0x4a645587ad0197 0x19dc4c58a0f14cd 0x2c6c3d68237027e 0x210c071812911ca) (w 0x22ac46787e5104e 0x2c401280530072 0x53c01041298032 0x20dc3e68793025f)))) (q (q (q (w 0x20a098c80d0f72 0x9409ac7a9143a 0x15fc02988a706de 0x6405880390252) (w 0x1af4217811e8253 0x23aa08fc4d90312 0x23041b587351282 0x1e1c16f86bd09b2)) (q (w 0x240c27380cb0c66 0x210c07187ad1156 0x32e012882710ba 0x1b442be85010a4d) (w 0x10c42598125040a 0xf0c23b84d9036a 0x2ac4484898f0d7a 0x4fc31b86330df6))) (q (q (w 0x205c40687911206 0x49617682f91036 0x18dc37d87c5103d 0x1e44481813f005e) (w 0xbe0928817101a 0x18dc00989090b89 0x31a0a6c903027e 0x11143d2824d0c1e)) (q (w 0x4c40a687a119ca 0x31e012802f024a 0xb2426c801b0571 0x189c33086bd0206) (w 0x2e7435389950276 0x228a00dc219159e 0x6c1da80c30c1e 0x1f2c44f879d1066)))))) (q (q (q (q (q (w 0x3ac092802f018e 0x25a00dc0250072 0x171453982bf0796 0x40408184d9036a) (w 0x265431386bd0dde 0x38c10c8aa90d4e 0xe400d80ca805f 0x6e094801900a6)) (q (w 0x2d04098814d13c9 0x1f041a88025024a 0x64029803901d6 0x94c02d401b8036) (w 0x197c5338ad10592 0x209c3d682370cee 0x2c445588cf0fca 0x31e2bf8822812f))) (q (q (w 0x139c45f87d50041 0x8602d84450ae6 0x19c431982870065 0xed4061802115a2) (w 0x229c18c8025005e 0x3ac04b857f018e 0x2c400d80530072 0x28402d40978032)) (q (w 0x32e27280a0818f 0x197c5338a0f0591 0x1eb458d82370cee 0x233c3f2882711ca) (w 0x3ac05880391156 0x6404b8b408203 0x128c04180328207 0x12bc2bf836f0826)))) (q (q (q (w 0x50c3d74125804a 0x12d425b81250253 0xd44012811f0632 0xe407581010206) (w 0x64058801b00a6 0x163c2cb4097812e 0x30c1de8417013e 0x2b1c10c409f89ca)) (q (w 0x30c3ae83b5052a 0x40617680e309ca 0x16c011825b055d 0x18ec4ca82870432) (w 0x1eb40da86c70d7a 0x2174071811111e6 0x40e18c8025104e 0x14c40781110a7d))) (q (q (w 0x49604b801b0032 0x2144167812f0f29 0xeec097c2ed0f7a 0x38c18c80390042) (w 0xed406182ed004a 0x49407182ed005e 0x9402980390206 0x8604b801b0032)) (q (w 0x12dc09781110251 0x1f04176811f096a 0xe40108b4101c6 0xc6400c802500a6) (w 0x16a010c0970036 0x228c017c5730776 0x9402980390202 0x44400c88171156))))) (q (q (q (q (w 0x25c010884d06a2 0x29c067401b8036 0xbb4012889d106a 0x31a010cdd51032) (w 0xa1a04bc4e5030a 0x16c053cad111f6 0x1e7c04b88b30ae6 0x22ca04bc819004a)) (q (w 0x213c088809f005e 0x22ec40c886b012e 0x38c0108dd50072 0x6c45d881905da) (w 0x6401280530072 0x861ac83988037 0x1b0a017c0a90035 0x198404482c7052a))) (q (q (w 0x68c02486a700ee 0xed41de83b9082a 0x378c45984e50186 0x21ac0b782b7009e) (w 0xbc45d82ed01c6 0x64012801b031a 0xbc6ea803900a6 0xd74091846a8033)) (q (w 0x5b448181270e8a 0x2bf405886a70c76 0x1d343af874b0192 0x6401c84e70e72) (w 0xbe2be875a8037 0x136421884b3040a 0x263c35e83c308ee 0x18cc4c98ab11212)))) (q (q (q (w 0x1774481813f0c6e 0x14e09180628093 0x7c416385a30109 0x49c4ad832f052a) (w 0x14c3a180cd0026 0x6c024874506ba 0x1d343af874b0ea6 0x1d3c27387390e8e)) (q (w 0x2c2009c0190072 0x9bc19982df0492 0x1d140c981e70e06 0x11e409e81390046) (w 0x26b4602816d1206 0x1afc33c863b132a 0x6d435186c70d7a 0xe40098761096a))) (q (q (w 0x1d343af873d0ea6 0x4e00c874f0e8e 0x2e843b28495020d 0x1c3c55c8739095e) (w 0x10dc01c8745027e 0x2daa00dc0190e9a 0xa7c107807d035e 0xb5c00d871d0246)) (q (w 0x3643a582df0136 0x6e07580190e76 0x6c029c57f0eb5 0x643a3875f0072) (w 0x12dc19c81ea8037 0x734603805a80c7 0x89c19b8d8d0896 0x1d1439e87530bfe)))))))) (q (q (q (q (q (q (w 0x75c15540778542 0x64c025873f03ba 0x26c16b82a300ee 0x1cf416f82f505e2) (w 0x39c07580d90ebe 0x643a6873b01da 0xe400d80530097 0x6e00c87470ebe)) (q (w 0x16941008b2d0e81 0x28544ca84b5086e 0x9c2029c1b50d7a 0x115c3a2873906e6) (w 0x1d84029804b0146 0x4c06c80eb0036 0x1cf401c87510d02 0x1d1c299875f0e9a))) (q (q (w 0x4e00c874f0e76 0x19744c7815d08ed 0x12e31b801b9212 0x12431782910c69) (w 0x1cec0758939027e 0x1d7c3a680390e9e 0x1d143a880370e86 0x12600c80130222)) (q (w 0xadc02783630d55 0x64009804902de 0x5bc355804e8093 0x1d7c39e805304a2) (w 0x1ce402487610a66 0x1cec01c87510266 0xdc3a1874f0e9a 0x9d203bc0190026)))) (q (q (q (w 0x49c3a282af08de 0x5b448184790046 0x1b1c35e863b132a 0x84c1524085836a) (w 0x25e0b787510712 0x1afc2e5802f09ad 0xd543a283130de2 0x25c16f86ab0666)) (q (w 0x1dc042816f009e 0x1cec07581330e72 0x1243b087510e9e 0xe400980370e86) (w 0x4e00c874d0ebe 0xbe3ac85690eb5 0x672009c0190026 0xde4135826505fa))) (q (q (w 0x664a786790c76 0x136445984e51ba9 0x21f416f80190d8e 0x167c2df84af005a) (w 0x184a00cc0130072 0xf9c20b8089071e 0x18fc57f839707ca 0x31aa016c04509ca)) (q (w 0x35bc05f80f70472 0x152024cc3113a6 0x156009859f06b6 0x102400880f70e09) (w 0x20cc01d884480ef 0x4c02280768077 0x12540f688f680ef 0x1de00980770606))))) (q (q (q (q (w 0x15b40368423107d 0xe4024808980b6 0x202a04bc01d01c2 0x78464888670846) (w 0x38401c809709d2 0x1da04dc1bf003a 0x4c04d866f012e 0x76406f407780ee)) (q (w 0x38401c8089012f 0x108c0474089803a 0xe403b808911e2 0x12203bc01d01c2) (w 0x43c4734049812e 0x12458d8a05114a 0x13f4158802d0032 0x4c00b8157003a))) (q (q (w 0x12bc2df8900805b 0x4c01c81b509b2 0x23c07089031232 0x5c0ab88f10f8e) (w 0x1dc00e802d0026 0x2a5c09e828a805b 0x19e431d862705ce 0x203441587b9106e)) (q (w 0x38457e84230d4e 0x182c338828a80ef 0x197c0a5813b0c4a 0xb9c14b8d85159a) (w 0x227c42688171066 0x1de07080770f96 0x20fa044ca630721 0x239a04bca7b02b6)))) (q (q (q (w 0x215c45a8019036a 0x11dc21c80c10ad2 0x18dc319898f0d7a 0xd445a08903027e) (w 0x6600e80130072 0x26e57f83e508d9 0x64272863f07d6 0x55c42084fd012e)) (q (w 0x337200cc013002e 0x15cc07c805b04d6 0x202c419883b108a 0x9ac0b4409f906a) (w 0x2cdc0da87fc8147 0x18cc35e80a319ba 0x23dc01c808f1206 0x644b881a1013e))) (q (q (w 0xc3c0ab884101c2 0x740168077002e 0xb4a00cc0130072 0x7b4016c01101ee) (w 0x3da03bc013008a 0x15b403d409f84ba 0x1dc04f804900b6 0x1de00980450072)) (q (w 0x1ee01581cd0441 0x11403d83030059 0xb603b88f70026 0x23dc274837b0b61) (w 0xb600c8077005a 0x34b40f7835d12f1 0x1de10d87f914aa 0x13ac03dc54d0389)))))) (q (q (q (w 0xb400c801300ee 0x208c0dc88588147 0x28c054c05b0ada 0x37140e240a3805a) (w 0x28c00c85b10163 0x1fe2051c0a311ee 0x2a410680bf94a6 0xb601680190146)) (q (w 0x1144d3809f02ad 0x27e00980170542 0x191413085971771 0x23f416740a3841a) (w 0xcac0938a930666 0x14342eb859518f6 0x2a6106839b0146 0xed431b80610a35))) (w 0x49c14a8993152e 0x30c3990656 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1425561),(1,1135009922716500082),(2,80821755969562),(3,774711504683532321),(4,13087801377),(5,824239553564770330),(6,126456722931745),(7,105565598990369),(8,11544101011),(9,2031768),(10,9335174024612338540658),(11,16711491698),(12,7084387477400190181401),(13,1042382087327481035551121268758),(14,1523798),(15,76170997447695181237723168),(16,6899870508621193519258),(18,1491030),(19,103375185313602399407587400),(21,1121499123901980838),(22,7084234334671894470681),(23,15704719384),(24,240186967199498103152007438358),(25,933918),(26,12282028065),(27,1581239),(28,1245273),(29,5111627768575031486932458081091606),(30,616550661052548466110146215968),(31,7859263322892843270280),(32,1349350269887736214376939605601358411091664922),(33,106114617548896),(34,16711606407),(36,1040432130981994648),(37,710614156798999121878155976726),(38,47691104951059348665462786344465195034),(39,10201727009),(40,86447346525261846580297759),(41,20771641890459601515178760084308377632),(42,9334894775594032234610),(43,2767218795332197548038),(44,427413762655321143917864083924467887513646),(45,1425454),(47,12618437700773613142038),(48,172875367457552457898152110260418746277033121488773142),(49,30409133005208372273917908122161356826),(50,126456722890785),(51,2810212437695649565831720211836131659729297440),(52,1053948427421696097),(53,102815612772491),(54,737327),(55,15435964506),(56,10505725098022843752266862011004689251791003705370),(57,9335110950026084720754),(59,8670811987841111130227),(60,2810231494173581892605498903767154894158880800),(61,1121523315976298668),(62,8670884046535197343878),(63,136899398475800),(64,16913350780),(65,337592013149150625783680413238704514261018),(66,21467500325092851865503607718925294132320157237270),(67,2515266397298923009770605854867484),(68,1072149772228812642387820281878),(69,824254950620209302),(70,307039356319764441765715181596),(71,1884250),(72,8523269556600267137170),(73,9187451422445680271513),(74,103372307702606537484328982),(75,9187518982487471439930),(76,12885819425),(77,616568194941580943352565088370),(79,8523238035801190367346),(80,1058470169796796530),(81,58639802121818136032362610),(82,127006546452649),(83,4766829299326549916224033975959583),(84,22747195276040901380894866104508654650496343334937),(85,58035154658990141859135519),(86,12987624847049795174432),(87,29318849468124207614500886),(88,129205167055020),(89,2028471242300489109506482273075206),(90,2535585955985303265378411156332566),(92,170160459558560586400756081001121018282015),(93,9187577556224219463794),(94,1805998431794724936),(95,6899902034918432391283),(96,616528598082296781915954561042),(100,344385862230143264171385650368692571340822),(101,1058472918575865970),(105,124257364795506),(106,71032915243979706371031154),(107,534854175943384603354314457224),(109,626472924513706957667308994674),(110,704545),(111,12416573606),(114,1116995523670524024),(116,9187537021624992546862),(117,12215058455),(120,129758144094347),(125,127005606903976),(127,129754989305886),(130,106390084357094681826557981),(132,9335174026808475754610),(133,100617059377297),(134,12886147105),(136,16980123835),(137,7121294476901817786401),(138,1121502421430018193),(139,11544100954),(140,14564114486),(141,66801010720483155689808022),(142,1035930730847658123),(149,7084238855321066151969),(150,76169411023194644512243742),(153,29319808829440772280672285),(154,41209962552544998126055449927325778007),(160,11544125608),(162,842259452384034928),(164,12483526811),(165,3383607),(166,164715609056293214607369159134857245483030),(168,3914940843157395123115444261830678),(169,102816216883354),(171,11544100978),(172,1121515617918664857),(177,1139532215182966941),(179,128653330358300),(184,9335174016364054904946),(185,10470162465),(186,26296534919090934823247901),(188,1053947873034772511),(190,1059735010793124028277760385050),(191,842266599142613106),(197,12886179873),(200,842269341948059678),(203,106114483200145),(204,1121502421832638609),(205,1121502421831860254),(210,1121523314097250473),(211,4766938243191594713808690748006430),(213,276878198151856822737083150989925393887339331652485154),(214,704571),(216,138551015473266),(217,124804368777350),(218,12987070831177367224352),(221,873791246241448070),(222,96768768704680),(224,864771402066083873),(225,102816082624666),(226,11745460392),(233,1058472918575865991),(237,129207784300717),(239,36272091640008665385730100),(241,1035927981128999046),(246,1121523313090568307),(247,102815881298076),(250,1139547610090774642),(251,128655074975767),(256,19109802627395240610011181250072821792),(257,6863013050369298194547),(261,2332739577330310856679650824142879),(271,12987327562194717425696),(273,136352529449062),(274,1053944579131547814),(277,129204361732262),(286,97318524526625),(289,4650049758758457268843672161872494016852082710),(295,1058470168991473834),(298,7121289985399368458273),(299,9187537021625127247986),(300,338960287440571752806636129032617186287638),(303,58639802157844183668277362),(305,859166961513258265664530341919),(313,113643491624268673533354039),(315,9150404801458388541468),(316,9335174026812368273522),(317,15618134144918795098628340549300783997374550070572158332174353),(323,708172733763010338040922243103),(326,1697253587065287819270),(327,837769589873172507),(337,100617327632498),(339,3166841946426044148029137236295895989476368410),(340,14315123814493904920648),(342,849264650346164774728439889952),(344,15503646784),(346,111829881506892948957519927),(347,10470228001),(359,105563586183232),(366,37783101264017565484982304),(383,12550275105),(393,1032479775902164654429017956383),(402,27203930336646697224339496),(404,8523413684433464967315),(416,105563317084184),(417,139101979648157),(422,869297544366456986),(423,15704399968),(424,1917018),(427,1121502420288675873),(453,33853022344527157685223464),(455,68312167945452498931728498),(460,846779546028277914),(465,138554237280443),(466,19647258430245742634549270),(467,100617058910266),(480,1135035756072149085),(486,2535541388329872973888874172645402),(489,8671010148973964288114),(491,24831221861),(497,129204361732241),(500,11879669928),(501,1099002566376079474),(509,127004733939783),(512,116562259886225),(514,139103993176234),(516,11544101031),(520,129206173704365),(529,284753715345052498618726211606),(531,128655075106870),(534,11879702673),(543,61356379956211997005307926),(544,139104060145757),(545,1042415336882693115867868577814),(548,75264303281159090401042546),(549,3732416480631746550397719739105311),(554,1121520566325100658),(556,7084391983756851855393),(561,869290945887281182),(564,138555110105305),(567,129205167055002),(568,47150320839994852866514966),(570,18136064199188913963876374),(581,1053922586415644785),(583,127006882013353),(584,824242854582894678),(586,6863017558368448749683),(588,100065826226209),(609,710652844971044110869247524896),(616,12987016787981636993041),(624,864791192133902366),(625,194620672491619),(626,129208120270962),(627,3579078226246335963158),(628,15436898419),(629,15705333875),(630,134155586969714),(643,136355146301553),(645,36574175444400187866800160),(651,134154512908402),(658,1884190),(663,16912195614),(664,1040434330004938867),(666,8523413681683813367961),(668,1032479775976032704315389599826),(671,1135009922649309238),(677,8783303496237146274366720655712288),(678,1121523315976298665),(682,869290946961055897),(695,76471716269595242729095282),(703,36574175444400737622622240),(705,475424591429361582716839133320),(714,134705409581170),(715,7158178972145177116786),(719,139104933027954),(720,124255217016946),(724,138544975421470),(725,9187518983037966016687),(727,100067102228534),(728,1917158),(733,106114483200033),(735,1139547609687761010),(744,15436283928),(754,869297543762387097),(764,136352327729185),(765,126453636219014),(772,1139544861848338609),(773,3514655),(776,15436447912),(779,3549661868815204458824508392079386),(780,1116998272918429726),(781,12987052816778924843040),(790,3416349),(793,3383583),(797,3547423),(799,1058472919582482546),(800,9150449853955188408377),(801,3187043),(804,7158165463548002771082),(809,96718677800160054364004384),(814,3449143),(816,3547447),(818,3416379),(821,71032915171921012888821894),(822,299610809352780439751368302624),(828,3547457),(833,3318087),(836,10552375365456609140758),(839,1040455771018895529),(840,32040223946946570214768650),(841,80273610948638),(849,284755528881373903497283764246),(856,3514715),(866,8523413677836462268531),(870,309514329630138465305336471574),(871,1035927976699158551),(874,129207784300683),(879,3416435),(880,3449203),(886,15705358563),(894,26296202859679909463449626),(903,29319808829438023770046493),(912,53199119357155449502834823),(918,102265050619931),(942,1135043460707270770),(951,846779546565165170),(953,27808651527870649867649046),(962,842274297670320242),(981,1139547610761625714),(984,138555109695602),(985,9298280536463375671411),(987,100061598179351),(989,102266125484090),(992,16644915320),(995,1884256),(998,837755300718526519),(1001,136354877866097),(1008,8670816494190054449266),(1009,96722588789153246367678496),(1020,846779546498056307),(1024,1121523313090437255),(1025,1917102),(1026,58639839069350577887559794),(1033,284755831075917288663650066470),(1048,128658296766492),(1056,107214867447922),(1078,106115422871725),(1099,9334894774494520754291),(1108,136345482371159),(1144,15436562490),(1146,138553901154417),(1147,1884334),(1153,10551947470165694996502),(1157,55917283778202527154577440),(1158,129205569708205),(1160,869298094524981421),(1168,1035907085978312785),(1171,16643915865),(1173,1059731987518848873676346228762),(1175,136351924822074),(1177,869290946692645017),(1179,85769423954013),(1180,86441553801713007995387935),(1182,1058439924568932382),(1183,10469466139),(1184,12987016787981636984849),(1186,1884267),(1190,11437526296992653131814),(1192,37781330205425513064038426),(1194,1044962122311065775),(1201,3514721),(1204,29319845686869884500394006),(1206,3383643),(1208,15436611648),(1211,15436316700),(1212,1135036313881764015),(1213,1040432681274515591),(1215,29319845722916825407553568),(1216,1135033565102694575),(1223,3449175),(1225,26599578080260235488083990),(1226,3383639),(1229,1292563332980850710),(1230,100065961238662),(1231,96768768712843),(1236,136351656386614),(1237,12618392664777339625542),(1239,1116998272918749241),(1240,284755528844466903997535723542),(1252,1058448728581857446),(1254,11437499272096353927190),(1257,127005875372207),(1258,3416411),(1265,1884355),(1266,1916958),(1267,127005875364010),(1271,12618009843415447429145),(1272,15503745190),(1277,8633778846318163386395),(1280,15705358366),(1283,16912711773),(1290,3383667),(1291,12765561280206010277919),(1294,102262097829915),(1295,4685689757393953241241532473016346),(1299,1135043453391888414),(1302,12885639201),(1303,128655746220065),(1306,15975443353523980730400),(1310,1022423230030520473),(1311,11744403495),(1320,842270998598623402),(1321,12685009069),(1324,1860004240370647062),(1328,869298093920878737),(1334,864795044787658908),(1341,15704997946),(1355,10551929440923711389721),(1358,27808651491856696322809878),(1362,11806704430571753766944),(1369,11812552857),(1371,12765709902292852490266),(1373,35063091961364546388115530),(1378,3514711),(1384,96722736381154319414001696),(1386,1040428282691272873),(1387,1040432130579177622),(1388,100616656593031),(1392,10551929453568162258970),(1396,127008761045127),(1406,12618090910408166268950),(1407,136904701657289),(1434,12765664862997775466522),(1435,15705358432),(1439,102816082665617),(1440,15704965174),(1441,54102640413455298880331802),(1458,1121523315305160857),(1465,1121523315305357481),(1467,846779546028187787),(1471,1058452027854921882),(1479,1139539913106604205),(1482,11806479192865622065184),(1488,1139539913106366621),(1508,61816607172050968150277726847409750098),(1513,1425438),(1519,57128644878783260614418486),(1528,1058448728716075162),(1542,12214657078),(1543,15436529718),(1544,103366643761299),(1553,5050894460773731803735194545209366),(1560,1040432681274695830),(1570,1121530463070388391),(1572,1067464173972308107),(1576,127008761045161),(1577,12617969311018801094687),(1578,12886081569),(1590,11544100894),(1596,102816082665626),(1603,127008760971335),(1608,1139539913509036205),(1612,837755298839748666),(1617,96768768680071),(1618,127005338452103),(1619,15704752156),(1624,127005405601927),(1643,1139516820946280621),(1644,869292046606991390),(1646,129204428857517),(1674,85772310077578),(1687,9150625516330956480680),(1719,1040432681274720431),(1725,8671010152272834715817),(1730,11437499272096421175318),(1734,94569275523096),(1735,128654404550762),(1736,824254950418882710),(1737,846779546028318867),(1748,100065758928919),(1752,11544100960),(1762,129205167055017),(1769,9150634526281875972262),(1770,1917024),(1777,843872),(1786,837770698042949747),(1787,1117019716348928166),(1790,1058472918575931567),(1796,12765583798204147130397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076580 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xf4061c2dd12fd 0xd6405582cf140e 0x6c405480610666 0x1545a08351194a) (w 0x55c187820d04ae 0xe404f80251b52 0x4c01680170032 0x1b401e88b680c3)) (q (w 0xe4030805b0ada 0x186009802d0032 0xccc00180c3003d 0x1cc4b887c7140e) (w 0x1bb40ab825f0fc2 0xe406980450736 0x2d0a001c013002e 0x14fc093832b05ce))) (q (q (w 0x9940a9824112e2 0x55c187820d00aa 0x5c00c8003004a 0x23dc0308013005a) (w 0x8c146400380c2 0x31b40248bd28033 0xb2200fc01303da 0xde46c282c7010e)) (q (w 0x12d433c866106ea 0x27bc35189b10d4e 0x7c3c880eb05ce 0x1e543ce879f086e) (w 0xe43cd87a10f16 0xcc00185250006 0x2ea001c10d0006 0x203200fc63f0136)))) (q (q (q (w 0x1eea011c7910846 0x9401c81110846 0xdc0758c6d006e 0x128426f8afe805b) (w 0x175c2d185b90b16 0xb45b983090a56 0x10dc57e86a10dbe 0x3ac01280130072)) (q (w 0x250438d402d806e 0x1a2441a883f032e 0x1af4353863b0846 0xdc0128afd132a) (w 0x1a8c2af80fe808b 0xd84022879f13ca 0x3ac0128039005a 0x45a016c111006e))) (q (q (w 0x964022c2850502 0x205c036883300b6 0x44401683510f3a 0xb601b80eb0026) (w 0xd32024c03b1069 0x2a5c093804901f6 0x4c01687b30846 0xe457e86a70c76)) (q (w 0xc01b802501d6 0x1e7c2d486a280ab 0x31e45bf880280c3 0x2a5c02a8049024e) (w 0x1a9c31d80610846 0x3ac012803915fa 0x156001802d006e 0xa0443682590075))))) (q (q (q (q (w 0x45c1a8806d00b6 0x1543ce889d102e 0x4c01c802d0f66 0xc01b80eb004a) (w 0x15a400281b2805b 0xa04658899f027e 0x29ec0ab804300d2 0x9e401983eb1006)) (q (w 0x5c01b859f0222 0xca406a403b8026 0x30202ac4e504ae 0x2d0402180690ad2) (w 0x10bc21c80551006 0x18dc1da898f08ee 0x25c09f89031326 0x3ac01280130072))) (q (q (w 0xe8c00f4055806e 0x15a401e401f89ca 0x7c401804300d2 0x7e01b80130072) (w 0x55c00f80550065 0xb400b80030076 0x1b4074401f8026 0x7c0ab803d86a2)) (q (w 0x7e009802d002e 0x14942118259102d 0x2c44788611050a 0x3ac01280130072) (w 0x243447b85b1006e 0x7c00185b111ee 0x16c448688f6805b 0x4c00b805582ae)))) (q (q (q (w 0x7e016801f0006 0x13c2dd81151b61 0xc0098357056e 0x108c3a24003803e) (w 0x36340f680eb00ee 0x12dc3b087391742 0x1d6410084af096a 0x1d6c2b6856900b6)) (q (w 0x1cf400980390e9e 0x1cec3a683410ea2 0xc2e884fd0006 0x16c12b8758803f) (w 0x5c6c6856d0ad2 0xc3ad8013003e 0x1d8200fc0030ba2 0x108c25a87450222))) (q (q (w 0x3ac3a7874d0d46 0x4c01c873b06ae 0x7c01b80030ea2 0x1d84042802e805b) (w 0xe439d80eb0076 0x7c01b87430ea2 0xc3a7802d0e9a 0x4c03f80030ba2)) (q (w 0x12c14340038006 0x36141b880588027 0x42c1f48266803f 0x99a016c1d913ce) (w 0x37c618402f885a 0x1244045403981b2 0x242c6fa403b8006 0xe9c6fe892f1086)))))) (q (q (q (q (q (w 0xc00081d90562 0x13ac6e989548097 0xc00081d90096 0x3bc06488448097) (w 0x1ee4320880d00a6 0x20cc49788431056 0x3bc009404f804a 0x18dc4c7805e8027)) (q (w 0x4e07782870026 0x1ed41008bdf0ff1 0x121c0098059902e 0x14cc027821b01ca) (w 0x9427e80030002 0x32402440138096 0x20ac320880d01de 0x94419892f1086))) (q (q (w 0x263c00d80948093 0x141a00dc98f00be 0x1022027c927090e 0x37dc09381d118f2) (w 0x13c00d863702da 0x13ac0248b4103ee 0x402580250026 0x37c33540138006)) (q (w 0x34ba00dc1d913e2 0x80c00d84eb0d8a 0x12e18c80030002 0x10dc49c84430c6d) (w 0x22a4077805b852e 0x82a030c1ad1352 0x18414b843709be 0x412689a91152)))) (q (q (q (w 0x2b52030c1ad0006 0x168c24785ed0a86 0x1b844d5858b076a 0x2cd2034c4df131e) (w 0x1b0435784d100ae 0x1a464389aa80af 0x16bc0e88057131e 0x1dac25788291742)) (q (w 0x80402980e701da 0x208c21b80230e1e 0x205c41387b5051e 0x6b418c84fd049a) (w 0x142c45340238a66 0x108c455884d00af 0x14cc030802301de 0x12c0d680030002))) (q (q (w 0x108c1a840238026 0x12c011804f03ee 0x6a009c013035a 0xc00088350a62) (w 0xc64101801a8047 0x375400180010046 0x20d403084228037 0xc0008533014e)) (q (w 0x222c40c80ef113a 0x213c00d89af1baa 0xac6fa40138026 0x6e001830503b2) (w 0x137c0e3850d1845 0x1eec108822b049e 0x20cc406843701de 0xc23e8b65004a))))) (q (q (q (q (w 0x1fe452980768047 0x8e011802b8436 0x2f432186e71791 0x1a8421086df0552) (w 0x12cc25884b50062 0x10dc10080ef18a6 0x20dc3dc880d107e 0x92018c82b1066)) (q (w 0x12e10d853300b2 0x1adc1a383490989 0x160405e832506ee 0x229c17082e507ea) (w 0x136426e84330786 0x26ac57e805f15a2 0x19c435e83d718a6 0x18dc31986df131e))) (q (q (w 0x12c07782870c6a 0x170427e80230062 0x8e299801b004a 0x6c011802b1069) (w 0x8e00180010026 0x168c55d8a530881 0x14342a785d507c2 0x844648855f09be)) (q (w 0x28d4359402b8456 0x12d419d8a1705ba 0x10dc2d7802b1052 0x9440b880f1046) (w 0xc60018b650036 0x82c31b84df0885 0xa5c07784371272 0xddc19a827a8097)))) (q (q (q (w 0x994392826b084a 0xb2c0a5867107c6 0x45c108822b038e 0x21343e5889f114e) (w 0xc407782970096 0x934001847d16ca 0x14cc00d802509fa 0x6c08c803080b3)) (q (w 0x4dc09d80188063 0x258c0b689ab09a2 0x66077860b158a 0xb945ca81ab06ed) (w 0x1b8c6c2801f05c2 0x6433b865f0cd2 0x21343e5889f114e 0xc407782970096))) (q (q (w 0x170427e824d00b2 0x66299801b004a 0x6444e804b1031 0x9412685330046) (w 0xc00080130036 0xd644fd87728033 0x83444b87f90782 0x7e01284371b1e)) (q (w 0x49c0a289370ee5 0x29ec00f85690386 0x3bc275854d15d2 0x9421b80191682) (w 0xc00080130036 0x646ea801906a2 0x7dc02d8350803f 0x8e27580251682))))))) (q (q (q (q (q (q (w 0x4c00d8019003e 0x1a4a009c0030002 0x14c41ae8b771822 0x661268793127a) (w 0x69c00dc57f0f51 0x12dc3b180190632 0x429982010a5e 0x1e543c584fd0006)) (q (w 0x1e7c3cd84870f3a 0x4c3d689e50026 0x7e18285aa8033 0x24f45b280bf18d9) (w 0xc3c9801f049a 0x804202852e8063 0x24f4018847d02b2 0x13f40018001049a))) (q (q (w 0x1e6c3cf878b0f32 0x19aa018c5330f3a 0x16600183051002 0x31b401583e30259) (w 0x1e7421b879f16ca 0xc6400180010f36 0xae00980190062 0xccc03486670635)) (q (w 0x82463680ff0a92 0x14bc5c784050aba 0x56410083e5095e 0x1e4414b802b08fa) (w 0x4299803100b2 0x1e2c3cc84fd0006 0x1e6c3ce84370f3e 0x4c4f280190026)))) (q (q (q (w 0x74c22c846e8027 0x4c0c580030002 0xae33383208033 0x137c2a884430412) (w 0xa5c59a820b07c2 0x10dc09f80ef04c6 0x3c0168a2d0932 0x412685330032)) (q (w 0x17e462a80dd0006 0x14f401540318026 0x98c14b8b350886 0x3bc17f800f027e) (w 0xb45168499086e 0xc451784eb0ad2 0x37400180010bf2 0x1ea015c01318aa))) (q (q (w 0xa5c105803189be 0x28b41f18499086e 0x14cc00c800f00b2 0x3740018001049a) (w 0xac009800918aa 0x28bc2b480988033 0x9ca00cc0130032 0x2b1437789ab07f6)) (q (w 0x204c3718a15038e 0x9ca015c487056a 0x2b1437780270a46 0x1a0c4a6865f0296) (w 0x138c6fb86cb038e 0xa5c3d4802b09be 0xb424384e10932 0x3c3cf84fd0bf2))))) (q (q (q (q (w 0x429987950322 0x1e7421b8c550006 0x9e00980dd0032 0xc23e8b650389) (w 0xed40d281c48057 0x1b8c562802b1356 0x12641f180dd056a 0x9c018800300b2)) (q (w 0x2462a879d07c6 0x643ca8191001e 0x279400980030002 0xec01240138032) (w 0x9e07789cc8033 0x1c2015c0490f25 0x10dc46f8829052e 0x152c407402d827e))) (q (q (w 0x285c07786b312da 0x93401684b5016a 0x14cc00980030002 0xc0424a402d886e) (w 0xc605881c50006 0xee24387d3124d 0x1e543d686190035 0x1b3c0778c0c8037)) (q (w 0x6e01d801b0846 0x229c40b82e90afd 0x2134024c8a91156 0x1b5400c802b0036) (w 0x4c27481db0062 0x16ba00dc0030002 0x18d2015c0030126 0xac49c80ef0486)))) (q (q (q (w 0x10dc018813f005a 0x13a436a81db0032 0x149400180010026 0x3bc211402b8026) (w 0xac23e81190a4a 0xc436a801911e2 0x400984e903b6 0x4c047801b0006)) (q (w 0x76c05880130f8e 0x4c27480030002 0x1b3c07784268033 0x642d8401b9402) (w 0x4c03240198026 0x4e00987c70032 0x87a00ccc990ee5 0x1844b681990d7a))) (q (q (w 0xc25b870f1c12 0xdc40c8025086e 0x14d42d7402b8026 0x1dac2aa8195147a) (w 0xdc001880d0056 0x1cb400c402b8026 0x28f429a87ba8033 0x12c00c8555032a)) (q (w 0x934001802b01de 0x4c01b8025086e 0x35ec51e81ee8033 0xc088897910da) (w 0x1140a8402b8026 0x205c41987b70e5a 0x45a016c013006e 0x15540ca8a3d0a6a)))))) (q (q (q (q (q (w 0xc0158019005a 0x71200cc5330026 0xae001893307c6 0x5cc2aa8011000d) (w 0x1e001816f1266 0x4c00c816f0056 0xdc0118a7a8023 0x1fe200cc0110026)) (q (w 0x4c01b8353041a 0xd540a087f88047 0x294009803703de 0x6600980190046) (w 0x64011c11304a9 0x4400980031baa 0x9a008c0030002 0x199432e8321147e))) (q (q (w 0x2b8414b86350c6e 0x9439688f1181e 0x40088013006e 0x24cc30840198006) (w 0x4c00c8555032a 0x6600180010022 0x2984559823b0379 0x5bc00389330512)) (q (w 0x2602003c0030002 0xc00084e90222 0x4c00880070032 0x5f45b28cd88023) (w 0x11f424386b10f5a 0x10dc49f870f1c12 0x1e4423187930ec6 0xdc012879f0f3a)))) (q (q (q (w 0xc00080110026 0x6400885248033 0x4c011879e8033 0x8e00180010022) (w 0x14e402940198032 0x289c08284870d7e 0x1ebc29784370f5a 0x1e7423187630336)) (q (w 0xdc012879f0f16 0xc6400180010022 0x8c00980190222 0xce425b86168023) (w 0xc000876b1352 0x121c0a640138e5a 0x6607782770f0e 0x25a40d488cf054d))) (q (q (w 0x4cc05782e906ee 0x640ba8339096e 0x18d4319862d0ce2 0x4400980ef15c2) (w 0x5d2009c72d003a 0x205c3bb88ab05d2 0x26bc0ba87788033 0x7400c80131032)) (q (w 0x24bc01c84e68027 0x20d4001800103b2 0x642248a7a8033 0x400888330eda) (w 0x19ac0b340198006 0x121c2bf82df12f6 0xb3c00e87830f0e 0x40ec89f10022))))) (q (q (q (q (w 0x233c34840238006 0x17429e841d004f 0x121c23f8485124e 0x139c23a8a9d12d2) (w 0xce425b8a1f01b2 0x1cb4167801d0046 0xc00080110032 0x19c406c8a588057)) (q (w 0x22dc19c87e3143e 0xb7c335402d8ef2 0x287c2bf835101ea 0xce445388ab1152) (w 0xb400e80230056 0x1cb40ec89f10032 0xc0008011059e 0x274c1f482688033))) (q (q (w 0x40ec8019002e 0x210a00cc0110006 0x4e009880d0f9a 0x8e00c8011059e) (w 0xe2a015c011012d 0x11fc24283f90b02 0x12dc099815512d2 0x375457086350c5a)) (q (w 0xce417082e506ee 0x18cc3388ca702ea 0x2d0401e81f715c2 0x55c11382570056) (w 0x400c8023002e 0x44167801d0006 0x17401340198e5a 0xf1c1f68431090e)))) (q (q (q (w 0x1dcc2738a9d08ea 0x142011c4b712d2 0x24ac031860b090e 0xce400e802301b2) (w 0x1cb44bb8945011e 0x3122011c8f10f8e 0x165432480f107ce 0x16c40ed822b188a)) (q (w 0xc182801113c6 0x44011801702ae 0x4c011c0030002 0x4416781490032) (w 0x20c419c84708027 0x2acc66e82090036 0x10fa00dc0030002 0x1eac2a780ef140e))) (q (q (w 0xfa41228c0f0b62 0x23c478801b14da 0x8c009801702ae 0x44167801d0032) (w 0x19ac53d40138292 0xe9c2bf82df12f6 0xac441a8843125e 0xc00081d913e2)) (q (w 0x55c11582248033 0xc00081d90022 0x13c30488bc8037 0x4fc4c989510666) (w 0x8242258595076a 0x9ac347848f06a2 0x35bc4e9866b04d2 0x2b5c1808ad901b2)))))))) (q (q (q (q (q (q (w 0x7400880190036 0x40ec89f10562 0x8940ab40198006 0x76400c80170892) (w 0x6600180010022 0x3cc134821d0375 0xc6c88ad9039a 0x1f4208899e8047)) (q (w 0x3cc16880278bf6 0x16c411581d70006 0xb5c15180268057 0x16c411581d70022) (w 0x248405640278056 0x17ec4b1800b0ad6 0x9141bc80f10cee 0x1f1c008826b0506))) (q (q (w 0xb7c2d8822b03ae 0x9940018001004e 0xc00085b10422 0x287409f806e8017) (w 0x16c401181570016 0xc00088f113c6 0x644b880110032 0x5c01381568017)) (q (w 0x400c800b060a 0x222005c0110006 0x142c09a40198cc2 0x20344158843125e) (w 0x44005801d106a 0x76c62885ae8047 0x9e0088b4109ca 0x13940ed8c5102ad)))) (q (q (q (w 0x142c42b402b8022 0x13c041856911ca 0xc00080270056 0xb609f8011003a) (w 0xb445b802b069d 0x2c00180010046 0xf0c01480b28047 0x11e462982c909ba)) (q (w 0x12fc09d814b12c6 0xe943388677055a 0xba419d86530cda 0x2134024889c8053) (w 0x8e005801d0046 0x1b1c62984a30c35 0x3bc02080190d4e 0x20dc4218641125e))) (q (q (w 0x4441a880d1056 0xb600e80030002 0x25c42b5850b11b9 0x4401d8083181e) (w 0xb409f8023003a 0x8e01187c70016 0x186c1e1844d0119 0x1b1c23c8c5309ba)) (q (w 0xba401480190d4e 0x1edc41988ab1152 0x1f2c44f889d102e 0xc0008023109a) (w 0x2c009814f003a 0x5c04b81568033 0x52011c8f10022 0x16fc1a1816302b2))))) (q (q (q (q (w 0x216200ac0110006 0xcec19e81df0172 0xc4c1e3847f07da 0x12d436681b5156e) (w 0x18cc4ea86bd0102 0x2d0407789390c6a 0xa609f85c10022 0xac00a8dd506a2)) (q (w 0x74001800102ae 0x6401180171082 0x5600880130016 0x167c08486ed07d5) (w 0xf34414402d8022 0x12d447a4031901e 0x3bc49c8a9d009a 0x9ac20883e10062))) (q (q (w 0x4fc008802919ba 0x55c01687c7011e 0x6400b8023002a 0xc00080130016) (w 0x1002005c011003a 0x4e04e86ed071e 0x1d41f1899f04ce 0x42c00d8157085a)) (q (w 0x62c0b78001006a 0xc62a80090022 0x267408d8400802b 0x294c0b0816b013a) (w 0x1024068831100ea 0x994133809103a2 0x5bc000842d1962 0xc62a80090316)))) (q (q (q (w 0x25c200ac00b002a 0x540068de30306 0x15a4002400d8016 0x5e4658899f0382) (w 0x4015842d02ae 0x28b409f800318aa 0x3400b800b001e 0x4c0f140058022)) (q (w 0x1c8403a83e3133e 0x14216815704ce 0x3154004800d002e 0x4005816f0316) (w 0xca002c0110006 0xd42002c0050022 0x9c653804f0266 0x375401b801d0013))) (q (q (w 0x1400180010056 0x65449981568017 0x44005800d8aaa 0x2e00280030002) (w 0xec4bb8133181d 0xdc005801d011e 0x3400587c7000a 0x1400180010022)) (q (w 0x55a005c0110066 0x130a006c01119ae 0x24440408ae10666 0x55c01580270086) (w 0xdc00e872d140e 0x4400b800d000e 0x4002800b0616 0x15540ab40078006)))))) (q (q (q (q (q (w 0x152006c0110006 0x2c00b800d000e 0xc00080050022 0x1e12002c0110066) (w 0x1e00881d901be 0x2e001802f0001 0x1c1e980090049 0xc0008011000a)) (q (w 0x1400383d313ca 0x44004c0030002 0xd646528804801f 0x441118157041a) (w 0x123c651401389fa 0x15c40b4015877a 0x15bc3e08067109a 0x27c40058c55002a))) (q (q (w 0x3c1e9801303a2 0x40088007004a 0x7d2005c0050006 0x5c0b8859f01b6) (w 0x1654528400f8022 0x83400885d50027 0xb7c00985d6802b 0x13643638679154a)) (q (w 0x28c286801508fa 0x3294167818b0736 0x4400b8157041a 0x400f800f140e) (w 0x4e002800b0006 0x3f406b803f08a9 0x5fa00ac0110006 0x13b200cc0110b42)))) (q (q (q (w 0x11c00a85830ba6 0x83400c80fd033e 0x4008801702ae 0x2bfc59f80050006) (w 0x55c1068ca50026 0xc0028001003e 0x4e008800b002e 0xf4c652848b0289)) (q (w 0xe64106801f00d6 0xc00083591b26 0x5c002801302ae 0x1dba005c0110016) (w 0x4e106801114a6 0x54c1208d93028d 0x834009811d04ca 0x1bb200ac01102ae))) (q (q (w 0x6e00a80199b8a 0x6c00ec0a10b61 0x1400180010022 0x54000401f8016) (w 0x23a00ac0050006 0x14008853f00f2 0x16542f780030002 0xd6419580110dda)) (q (w 0x4c10680e5003e 0xc00080050016 0xd646c9812b003a 0x834132824500d6) (w 0x14005801f02ae 0x8e00880030002 0xb7c01986fd0a7d 0x942ca8269188a))))) (q (q (q (q (w 0x364c0958399024e 0xd64195829500d6 0x4c011800f041a 0x2c008801f02ae) (w 0x7400280030002 0xc00080050016 0x6400e400f8022 0x44002800b001e)) (q (w 0x55a005c0030002 0x3752007c0110042 0xc000800707a6 0x1e008800b000a) (w 0x6c00ec0a1166d 0x4400280030002 0x2b8200dc00b000e 0x71c14a80ef1336))) (q (q (w 0x9a41958819047a 0x8341ac801304ca 0x1e7c0078db1024e 0xc00080051116) (w 0x3c00c801c801f 0x400880070036 0x1e00580050006 0x21b40ab80170011)) (q (w 0x1c00880030002 0x440654009800a 0xc2f2800c8017 0x2c0048dd4801b) (w 0x40028007001a 0x11a409040098006 0x31405b81f90a2e 0x1bb45f889c91a2a)))) (q (w 0x328c0dd85970eba 0x5c18382850f62 0x44004811d002a 0x1c0068111006e) (w 0x18001000a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h7 h55 h59 h61 h90 h95 h103 h120 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s2076580 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4028,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1009 82),(R u98 Z1932 98),Z3324⟩,⟨⟨(R u7 Z308 7),Z4099,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1210,Z2226,Z3635⟩,⟨Z588,Z1428,(R u55 Z2600 55),Z3874⟩,⟨Z786,(R Z1653 u95 95),(R u55 Z2869 55),Z3956⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4045,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1070,Z2028,Z3432⟩,⟨⟨Z405,(R Z4126 u109 109),Z405,Z405⟩,Z1274,(R (R Z2271 u107 107) u112 112),Z3718⟩,⟨Z615,(R (R Z1473 u31 31) u61 61),Z2656,Z3905⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1730 98),(R (R Z2964 u123 123) u125 125),(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z184,Z4062,Z184,Z184⟩,(R u82 Z1113 82),Z2100,Z3493⟩,⟨⟨(R u65 Z447 65),Z4142,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1341,Z2345,Z3760⟩,⟨Z643,Z1510,Z2732,Z3922⟩,⟨(R u82 Z909 82),Z1799,Z3071,Z3990⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4081 u107 107),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2148 98),Z3579⟩,⟨⟨Z519,(R Z4158 u120 120),Z519,Z519⟩,Z1395,Z2499,Z3837⟩,⟨Z718,Z1541,Z2789,Z3939⟩,⟨Z966,Z1852,Z3196,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4032,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1023,(R u98 Z1942 98),Z3333⟩,⟨⟨Z353,(R (R Z4114 u107 107) u109 109),Z353,Z353⟩,Z1216,Z2230,Z3642⟩,⟨Z595,Z1438,(R u55 Z2613 55),Z3879⟩,⟨Z792,(R (R Z1657 u95 95) u128 128),Z2922,Z3960⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4049,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1077 18),(R u103 Z2041 103),Z3445⟩,⟨⟨(R u1 Z414 1),(R Z4130 u109 109),(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1283 u90 90),(R (R Z2299 u47 47) u61 61),Z3730⟩,⟨Z619,Z1490,Z2681,Z3910⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1736 98),Z2977,(R (R Z3977 u79 79) u120 120)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4066,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1120 82),Z2117,Z3505⟩,⟨⟨Z455,(R Z4146 u120 120),Z455,Z455⟩,(R (R Z1366 u31 31) u59 59),Z2374,Z3765⟩,⟨(R (R Z667 u79 79) u109 109),Z1515,(R (R Z2747 u119 119) u125 125),Z3926⟩,⟨Z935,(R u34 Z1811 34),(R (R Z3094 u59 59) u64 64),(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4085 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u98 Z2157 98),Z3595⟩,⟨⟨Z528,(R Z4162 u120 120),Z528,Z528⟩,Z1401,Z2538,Z3848⟩,⟨Z722,(R Z1548 u90 90),(R u63 (R u55 Z2808 55) 63),Z3943⟩,⟨(R u18 Z972 18),(R Z1903 u109 109),(R (R Z3201 u61 61) u64 64),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4036,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1053,(R u98 Z1950 98),Z3355⟩,⟨⟨Z395,(R Z4118 u107 107),Z395,Z395⟩,(R Z1231 u120 120),Z2235,Z3661⟩,⟨Z604,(R Z1442 u90 90),(R (R Z2641 u119 119) u123 123),(R Z3897 u79 79)⟩,⟨Z797,(R u34 (R u1 Z1668 1) 34),(R (R Z2938 u59 59) u61 61),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4054 u107 107),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1088 18),Z2065,Z3458⟩,⟨⟨(R u1 Z423 1),(R Z4134 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1293 18),Z2330,Z3739⟩,⟨Z625,(R (R Z1499 u95 95) u125 125),(R Z2699 u120 120),(R Z3914 u120 120)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1742 98),Z2991,Z3981⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4071,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u7 Z1135 7),(R u34 Z2126 34),Z3553⟩,⟨⟨Z486,Z4150,Z486,Z486⟩,Z1375,(R (R Z2379 u109 109) u112 112),Z3799⟩,⟨Z681,Z1525,(R (R Z2752 u119 119) u125 125),(R Z3931 u112 112)⟩,⟨Z950,(R u98 Z1827 98),Z3112,(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z276,Z4091,Z276,Z276⟩,Z1190,(R u98 Z2163 98),Z3614⟩,⟨⟨Z532,Z4166,Z532,Z532⟩,Z1407,(R u34 (R u18 Z2560 18) 34),Z3859⟩,⟨Z778,Z1617,(R u63 (R u55 Z2821 55) 63),Z3947⟩,⟨(R u18 Z985 18),(R u34 Z1911 34),(R (R Z3226 u125 125) u128 128),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4041 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1063,(R (R u103 (R Z2007 u71 71) 103) u119 119),Z3385⟩,⟨⟨(R Z401 u71 71),(R Z4122 u107 107),(R Z401 u71 71),(R Z401 u71 71)⟩,Z1251,Z2247,Z3694⟩,⟨Z611,Z1447,(R (R Z2645 u119 119) u123 123),Z3901⟩,⟨Z820,(R u98 (R u65 Z1694 65) 98),Z2958,(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4058,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1103 82),Z2077,Z3465⟩,⟨⟨(R u65 Z440 65),(R Z4138 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1303 18),Z2337,Z3749⟩,⟨Z631,Z1503,Z2706,Z3918⟩,⟨(R u18 (R Z900 u2 2) 18),(R u103 Z1778 103),Z3003,Z3985⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4075 u120 120),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u55 (R u7 Z1145 7) 55),(R u34 Z2134 34),Z3572⟩,⟨⟨Z512,(R Z4154 u120 120),Z512,Z512⟩,(R Z1391 u123 123),(R (R Z2458 u47 47) u64 64),Z3823⟩,⟨Z700,Z1534,Z2768,Z3935⟩,⟨Z961,(R u98 Z1838 98),(R (R Z3120 u123 123) u128 128),Z4007⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4095 u120 120),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1197,(R (R Z2195 u47 47) u59 59),Z3619⟩,⟨(R (R Z561 u79 79) u107 107),Z1414,(R u98 (R u82 Z2586 82) 98),Z3864⟩,⟨Z782,(R (R Z1631 u31 31) u64 64),(R u55 Z2862 55),(R Z3952 u112 112)⟩,⟨(R u82 Z999 82),(R u34 Z1918 34),Z3318,(R Z4024 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4029,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1010 82),(R u98 Z1936 98),Z3325⟩,⟨⟨(R u7 Z314 7),Z4100,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1211,Z2227,Z3637⟩,⟨Z590,Z1429,(R u55 Z2601 55),Z3875⟩,⟨Z787,(R (R Z1654 u95 95) u128 128),Z2872,(R Z3957 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4046 u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1072,Z2029,Z3434⟩,⟨⟨Z406,(R Z4127 u109 109),Z406,Z406⟩,Z1277,Z2283,Z3719⟩,⟨Z616,Z1478,Z2664,(R Z3907 u107 107)⟩,⟨Z830,(R u98 Z1731 98),Z2965,(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z185,Z4063,Z185,Z185⟩,(R u82 Z1114 82),(R (R Z2111 u107 107) u109 109),Z3495⟩,⟨⟨(R u65 Z449 65),Z4143,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1362 u31 31),Z2348,Z3762⟩,⟨Z650,Z1512,Z2733,Z3923⟩,⟨(R u82 Z912 82),(R u34 Z1800 34),Z3087,Z3991⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4082 u107 107),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1178 u71 71) u119 119),(R u98 Z2151 98),Z3589⟩,⟨⟨Z522,Z4159,Z522,Z522⟩,Z1398,Z2511,Z3840⟩,⟨Z719,Z1542,Z2799,(R Z3940 u79 79)⟩,⟨Z967,(R Z1875 u39 39),(R (R Z3198 u61 61) u64 64),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4033,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1046,(R u98 Z1943 98),Z3337⟩,⟨⟨(R u7 Z357 7),(R (R Z4115 u107 107) u112 112),(R u7 Z357 7),(R u7 Z357 7)⟩,Z1222,Z2231,Z3644⟩,⟨Z597,Z1439,Z2623,Z3881⟩,⟨Z793,Z1659,(R (R Z2933 u59 59) u61 61),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4050,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1081 18),(R u103 Z2044 103),Z3449⟩,⟨⟨(R u1 Z415 1),(R Z4131 u109 109),(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1285 u90 90),(R (R Z2300 u47 47) u61 61),Z3733⟩,⟨Z620,(R (R Z1495 u95 95) u125 125),Z2682,Z3911⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1737 98),Z2978,(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z194,(R Z4068 u107 107),Z194,Z194⟩,(R u82 Z1121 82),(R u34 Z2119 34),Z3521⟩,⟨⟨Z460,Z4147,Z460,Z460⟩,(R (R Z1367 u31 31) u59 59),Z2375,Z3773⟩,⟨(R (R Z668 u79 79) u109 109),Z1516,(R (R Z2748 u119 119) u125 125),Z3927⟩,⟨Z940,(R u34 Z1812 34),(R (R Z3096 u59 59) u64 64),(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R Z244 u71 71),(R Z4086 u112 112),(R Z244 u71 71),(R Z244 u71 71)⟩,Z1182,(R u98 Z2158 98),Z3596⟩,⟨⟨Z529,(R Z4163 u120 120),Z529,Z529⟩,Z1403,Z2539,Z3849⟩,⟨Z723,(R Z1551 u90 90),(R u63 (R u55 Z2811 55) 63),Z3944⟩,⟨(R u18 Z981 18),Z1905,Z3221,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4037,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1057,(R u111 (R u103 Z1986 103) 111),Z3357⟩,⟨⟨Z396,(R Z4119 u107 107),Z396,Z396⟩,(R Z1234 u120 120),Z2236,Z3666⟩,⟨Z605,(R Z1443 u90 90),(R (R Z2642 u119 119) u123 123),Z3898⟩,⟨Z814,(R u34 (R u1 Z1669 1) 34),Z2946,(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4055 u109 109),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1089 18),Z2067,Z3460⟩,⟨⟨(R u1 Z424 1),(R Z4135 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1297 18),Z2331,Z3741⟩,⟨Z627,Z1500,Z2700,Z3915⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R Z1745 u66 66) 98),Z2992,Z3982⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4072,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u55 Z1136 55),(R u34 Z2128 34),Z3559⟩,⟨⟨Z498,Z4151,Z498,Z498⟩,Z1381,Z2446,Z3801⟩,⟨Z694,Z1528,Z2753,Z3932⟩,⟨Z951,(R u98 Z1828 98),Z3113,Z4003⟩⟩,⟨⟨⟨Z282,Z4092,Z282,Z282⟩,Z1191,Z2174,Z3615⟩,⟨⟨Z541,Z4167,Z541,Z541⟩,Z1411,(R u34 (R u18 Z2561 18) 34),Z3860⟩,⟨Z779,(R (R Z1628 u31 31) u64 64),(R u63 (R u55 Z2824 55) 63),Z3948⟩,⟨(R u18 Z986 18),(R u34 Z1912 34),(R (R Z3227 u125 125) u128 128),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4042,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1064,Z2011,Z3392⟩,⟨⟨(R Z402 u71 71),(R Z4123 u107 107),(R Z402 u71 71),(R Z402 u71 71)⟩,Z1259,Z2265,Z3697⟩,⟨Z612,(R (R Z1469 u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z3902⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 (R u65 Z1695 65) 98),(R (R Z2959 u123 123) u125 125),(R (R Z3970 u79 79) u107 107)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4059,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1107 82),Z2080,Z3467⟩,⟨⟨(R u65 Z441 65),(R Z4139 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1305 18),Z2339,Z3756⟩,⟨Z632,Z1504,(R u55 Z2712 55),(R Z3919 u79 79)⟩,⟨(R u82 Z901 82),(R u103 Z1779 103),(R Z3015 u90 90),Z3986⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4076,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u55 (R u7 Z1148 7) 55),(R u34 Z2135 34),Z3574⟩,⟨⟨Z513,Z4155,Z513,Z513⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2459 u47 47) u64 64),Z3824⟩,⟨Z701,Z1535,Z2776,(R Z3936 u120 120)⟩,⟨Z962,(R u98 Z1839 98),(R (R Z3122 u123 123) u128 128),Z4008⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4096 u120 120),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1199,(R (R Z2196 u47 47) u59 59),Z3620⟩,⟨(R (R Z563 u79 79) u107 107),Z1425,(R u98 (R u82 Z2587 82) 98),Z3866⟩,⟨Z783,Z1643,(R u55 Z2863 55),Z3953⟩,⟨(R u82 Z1000 82),(R u34 Z1922 34),Z3319,(R Z4025 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4030 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1011 82),(R u98 Z1937 98),Z3327⟩,⟨⟨(R u7 Z317 7),Z4101,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1213,Z2228,Z3639⟩,⟨Z591,Z1430,(R u55 Z2606 55),Z3876⟩,⟨Z789,(R (R Z1655 u95 95) u128 128),Z2878,Z3958⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4047,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1074,Z2031,Z3437⟩,⟨⟨(R u1 Z408 1),(R Z4128 u109 109),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1280,Z2285,Z3722⟩,⟨Z617,Z1479,Z2665,(R Z3908 u109 109)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1732 98),Z2966,(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z186,Z4064,Z186,Z186⟩,(R u82 Z1115 82),(R (R Z2112 u107 107) u109 109),Z3496⟩,⟨⟨(R u65 Z450 65),Z4144,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1363 u31 31) u59 59),Z2354,Z3763⟩,⟨Z652,Z1513,Z2736,Z3924⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u34 Z1802 34),(R (R Z3092 u59 59) u64 64),Z3992⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4083 u109 109),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u98 Z2152 98),Z3591⟩,⟨⟨Z524,Z4160,Z524,Z524⟩,Z1399,Z2525,Z3841⟩,⟨Z720,Z1546,(R Z2802 u120 120),Z3941⟩,⟨Z970,(R u103 Z1881 103),(R (R Z3199 u61 61) u64 64),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4034,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1051,(R u98 Z1944 98),Z3339⟩,⟨⟨(R u7 Z363 7),(R Z4116 u107 107),(R u7 Z363 7),(R u7 Z363 7)⟩,Z1225,Z2232,Z3649⟩,⟨Z598,Z1440,Z2624,Z3895⟩,⟨Z795,(R u34 (R u1 Z1663 1) 34),(R (R Z2934 u59 59) u61 61),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4051,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1083 18),(R (R Z2063 u112 112) u120 120),Z3452⟩,⟨⟨(R u1 Z417 1),(R Z4132 u109 109),(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1286 u90 90),(R (R Z2302 u47 47) u61 61),Z3735⟩,⟨Z621,(R (R Z1496 u95 95) u125 125),Z2693,Z3912⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1739 98),Z2989,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4069 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1129,(R u34 Z2122 34),Z3524⟩,⟨⟨(R Z483 u2 2),Z4148,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1369,(R (R Z2377 u109 109) u112 112),Z3774⟩,⟨(R (R Z670 u79 79) u109 109),Z1519,(R Z2749 u119 119),(R Z3929 u107 107)⟩,⟨Z948,(R u34 Z1813 34),(R Z3097 u64 64),(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4089,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1184,(R u98 Z2160 98),Z3602⟩,⟨⟨Z530,(R Z4164 u120 120),Z530,Z530⟩,Z1404,(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨(R (R Z747 u31 31) u47 47),(R Z1552 u90 90),(R u63 (R u55 Z2815 55) 63),Z3945⟩,⟨(R u18 Z982 18),(R u34 Z1906 34),(R (R Z3224 u125 125) u128 128),Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4039 u107 107),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1058,(R u111 (R u103 Z1989 103) 111),Z3375⟩,⟨⟨Z399,(R (R Z4120 u107 107) u120 120),Z399,Z399⟩,Z1235,Z2240,Z3670⟩,⟨Z608,(R Z1444 u90 90),(R Z2643 u119 119),Z3899⟩,⟨Z815,(R u98 (R u65 Z1689 65) 98),Z2947,(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z4056 u112 112),(R Z139 u71 71),(R Z139 u71 71)⟩,(R u18 Z1094 18),Z2070,Z3462⟩,⟨⟨(R u1 Z426 1),(R Z4136 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1299 18),Z2332,Z3745⟩,⟨Z628,Z1501,(R u55 Z2701 55),Z3916⟩,⟨(R u18 Z890 18),Z1746,Z2994,Z3983⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4073,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u55 (R u7 Z1139 7) 55),(R u34 Z2131 34),Z3560⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z4152,(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,(R (R Z1389 u95 95) u123 123),Z2448,Z3813⟩,⟨Z695,Z1529,Z2755,Z3933⟩,⟨Z952,(R u98 Z1836 98),(R (R Z3118 u123 123) u128 128),Z4005⟩⟩,⟨⟨⟨Z287,Z4093,Z287,Z287⟩,Z1192,(R (R Z2191 u47 47) u59 59),Z3616⟩,⟨Z546,Z1412,(R u98 (R u82 Z2577 82) 98),Z3861⟩,⟨Z780,(R (R Z1629 u31 31) u64 64),(R u55 (R Z2829 u39 39) 55),(R Z3950 u107 107)⟩,⟨(R u82 Z997 82),(R u34 Z1916 34),(R Z3229 u128 128),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4043,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1065,Z2025,Z3412⟩,⟨⟨(R Z403 u71 71),(R (R Z4124 u109 109) u112 112),(R Z403 u71 71),(R Z403 u71 71)⟩,Z1260,Z2269,Z3706⟩,⟨Z613,(R (R Z1470 u31 31) u61 61),Z2647,Z3903⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z1719 34),(R (R Z2960 u123 123) u125 125),(R (R Z3971 u79 79) u109 109)⟩⟩,⟨⟨⟨Z172,Z4060,Z172,Z172⟩,(R u82 Z1108 82),Z2086,Z3488⟩,⟨⟨(R u65 Z443 65),(R Z4140 u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1306 18),Z2341,Z3758⟩,⟨Z633,Z1507,(R u55 Z2716 55),Z3920⟩,⟨(R u82 Z902 82),(R u103 Z1791 103),(R Z3016 u90 90),Z3987⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4077,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1156,(R u34 Z2137 34),Z3575⟩,⟨⟨Z517,Z4156,Z517,Z517⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2460 u47 47) u64 64),Z3833⟩,⟨Z713,Z1536,Z2787,Z3937⟩,⟨Z963,(R u98 Z1840 98),Z3177,(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4097,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1200,Z2223,Z3632⟩,⟨(R (R Z564 u79 79) u107 107),Z1426,Z2594,Z3868⟩,⟨Z784,Z1644,(R u55 Z2865 55),Z3954⟩,⟨(R u82 Z1007 82),(R u34 Z1923 34),Z3321,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4031,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1012 82),(R u98 Z1938 98),Z3328⟩,⟨⟨(R (R u7 Z323 7) u39 39),Z4102,(R (R u7 Z323 7) u39 39),(R (R u7 Z323 7) u39 39)⟩,Z1214,Z2229,Z3641⟩,⟨Z592,Z1437,(R u55 Z2607 55),Z3878⟩,⟨Z790,(R (R Z1656 u95 95) u128 128),Z2912,Z3959⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4048,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,(R Z2034 u39 39),Z3439⟩,⟨⟨(R u1 Z411 1),(R (R Z4129 u109 109) u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1282 u90 90),(R (R Z2297 u47 47) u61 61),Z3724⟩,⟨Z618,Z1481,Z2670,(R Z3909 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1735 98),Z2968,(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4065,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1119 82),(R (R Z2116 u107 107) u109 109),Z3498⟩,⟨⟨(R u65 Z452 65),(R Z4145 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1364 u31 31) u59 59),Z2355,Z3764⟩,⟨(R (R Z666 u79 79) u109 109),Z1514,Z2745,Z3925⟩,⟨Z917,(R u34 Z1810 34),(R (R Z3093 u59 59) u64 64),(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4084 u109 109),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u98 Z2154 98),Z3593⟩,⟨⟨Z525,Z4161,Z525,Z525⟩,Z1400,Z2537,Z3847⟩,⟨Z721,(R Z1547 u90 90),(R Z2805 u120 120),Z3942⟩,⟨(R u18 Z971 18),(R u103 Z1894 103),(R (R Z3200 u61 61) u64 64),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4035,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1052,(R u98 Z1948 98),Z3341⟩,⟨⟨Z379,(R Z4117 u107 107),Z379,Z379⟩,(R Z1230 u120 120),Z2233,Z3651⟩,⟨Z603,(R Z1441 u90 90),Z2636,Z3896⟩,⟨Z796,(R u34 (R u1 Z1666 1) 34),(R (R Z2935 u59 59) u61 61),(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4052,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1087 18),Z2064,Z3456⟩,⟨⟨(R u1 Z421 1),(R Z4133 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1290 18),Z2329,Z3737⟩,⟨Z622,(R (R Z1497 u95 95) u125 125),(R Z2696 u120 120),Z3913⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1740 98),Z2990,(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4070 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u55 Z1133 55),(R u34 Z2125 34),Z3525⟩,⟨⟨(R Z484 u2 2),Z4149,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1370,(R (R Z2378 u109 109) u112 112),Z3794⟩,⟨Z671,Z1520,(R (R Z2750 u119 119) u125 125),(R Z3930 u109 109)⟩,⟨Z949,(R u34 Z1815 34),Z3111,(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z275,Z4090,Z275,Z275⟩,Z1187,(R u98 Z2161 98),Z3613⟩,⟨⟨Z531,Z4165,Z531,Z531⟩,Z1406,(R u34 (R u18 Z2557 18) 34),Z3858⟩,⟨Z777,Z1606,(R u63 (R u55 Z2817 55) 63),Z3946⟩,⟨(R u18 Z983 18),(R u34 Z1910 34),(R (R Z3225 u125 125) u128 128),Z4018⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4040 u109 109),Z88,Z88⟩,Z1059,(R u111 (R u103 Z1995 103) 111),Z3384⟩,⟨⟨(R Z400 u71 71),(R Z4121 u107 107),(R Z400 u71 71),(R Z400 u71 71)⟩,Z1248,Z2242,Z3690⟩,⟨Z610,(R Z1446 u90 90),(R Z2644 u123 123),Z3900⟩,⟨Z817,(R u98 (R u65 Z1692 65) 98),Z2948,(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z158,Z4057,Z158,Z158⟩,(R u18 Z1095 18),Z2076,Z3463⟩,⟨⟨(R u65 Z437 65),(R (R Z4137 u112 112) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1302 18),Z2333,Z3746⟩,⟨Z630,Z1502,(R u55 Z2703 55),Z3917⟩,⟨(R u18 Z894 18),(R Z1769 u39 39),Z2997,Z3984⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4074,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u55 Z1142 55),(R u34 Z2132 34),Z3561⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z4153,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2456 u47 47) u64 64),Z3816⟩,⟨Z698,Z1530,Z2767,Z3934⟩,⟨Z960,(R u98 Z1837 98),(R (R Z3119 u123 123) u128 128),Z4006⟩⟩,⟨⟨⟨Z288,Z4094,Z288,Z288⟩,Z1196,(R (R Z2193 u47 47) u59 59),Z3618⟩,⟨(R (R Z560 u79 79) u107 107),Z1413,(R u98 (R u82 Z2583 82) 98),Z3863⟩,⟨Z781,(R (R Z1630 u31 31) u64 64),(R u55 Z2860 55),(R Z3951 u109 109)⟩,⟨(R u82 Z998 82),(R u34 Z1917 34),Z3317,(R Z4023 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4044,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1069,Z2026,Z3417⟩,⟨⟨(R Z404 u71 71),(R Z4125 u109 109),(R Z404 u71 71),(R Z404 u71 71)⟩,Z1273,(R (R Z2270 u107 107) u112 112),Z3716⟩,⟨Z614,(R (R Z1471 u31 31) u61 61),Z2655,Z3904⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 (R Z1729 u2 2) 34),(R (R Z2961 u123 123) u125 125),(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨Z175,(R Z4061 u120 120),Z175,Z175⟩,(R u82 Z1109 82),Z2089,Z3491⟩,⟨⟨(R u65 Z446 65),Z4141,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1308 18),Z2343,Z3759⟩,⟨Z634,Z1509,(R Z2725 u61 61),Z3921⟩,⟨(R u82 Z906 82),(R Z1796 u107 107),(R Z3017 u90 90),Z3988⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4078,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1176 u71 71) u95 95),(R u98 Z2145 98),Z3578⟩,⟨⟨Z518,Z4157,Z518,Z518⟩,Z1394,Z2488,Z3835⟩,⟨Z717,Z1540,Z2788,Z3938⟩,⟨Z964,(R u98 Z1841 98),Z3195,(R Z4010 u120 120)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4098,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1202,Z2224,Z3633⟩,⟨Z565,Z1427,(R u55 Z2595 55),Z3873⟩,⟨Z785,Z1646,(R u55 Z2866 55),Z3955⟩,⟨(R u82 Z1008 82),(R u34 Z1924 34),Z3323,Z4027⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
