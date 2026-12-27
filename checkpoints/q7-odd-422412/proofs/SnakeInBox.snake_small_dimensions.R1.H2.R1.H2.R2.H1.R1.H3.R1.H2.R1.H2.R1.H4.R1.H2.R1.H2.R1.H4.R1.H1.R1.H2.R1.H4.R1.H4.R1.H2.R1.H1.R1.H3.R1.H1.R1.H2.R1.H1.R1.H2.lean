import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11745444006) (lf 133604958691475) (lf 3522841)) (node (lf 14161240211) (lf 11437260579666835849238) (lf 136903762026649) (lf 3318163)) (node (lf 85837127663781805736280084) (lf 4094107681) (lf 128108608413863) (lf 102264782405656)) (node (lf 7046832169) (lf 129207314768011) (lf 1085497268139327664) (lf 123159664394326))) (node (node (lf 13355901063) (lf 132503030849705) (lf 7852433429) (lf 3440943)) (node (lf 100615582834835) (lf 66524279136297) (lf 120960977551514) (lf 3391851)) (node (lf 2214830105) (lf 56630687948871) (lf 13282196222757367775272) (lf 119857237147676)) (node (lf 58827831877675) (lf 15906611405) (lf 2007157) (lf 131956428636256))) (node (node (lf 11476885643) (lf 100617462112403) (lf 12617996333166656897046) (lf 3350935)) (node (lf 48932092911641) (lf 1116994424494424216) (lf 6376087639) (lf 3252619)) (node (lf 1417385) (lf 7047028807) (lf 130307900334251) (lf 136351119769646)) (node (lf 129205167022219) (lf 62128917192781) (lf 1693419988130267192) (lf 2031736))) (node (node (lf 114910844559497) (lf 7852236853) (lf 66526426882121) (lf 3162443)) (node (lf 12550643867) (lf 846779546229620890) (lf 1859683) (lf 95667175669776)) (node (lf 96218610196615) (lf 58829174317131) (lf 131957301805228) (lf 126456320278586)) (node (lf 15906218155) (lf 132506252353741) (lf 16644964576) (lf 15906218155)))) (node (node (node (lf 9799024774) (lf 3288719377) (lf 133605361344659) (lf 3195173)) (node (lf 29139004497941) (lf 100617327796375) (lf 51133398212635) (lf 3514795)) (node (lf 121508719763613) (lf 1441185969645944864) (lf 1044962122311188646) (lf 123155503644696)) (node (lf 11342766217) (lf 5436448843) (lf 1666395641519816786) (lf 133055269191766))) (node (node (lf 84122371432583) (lf 32439284441139) (lf 14295916693) (lf 3277107)) (node (lf 14429659287) (lf 3825541145) (lf 53332555817037) (lf 3309933)) (node (lf 2214797329) (lf 127007486189767) (lf 132506789404841) (lf 131951865233436)) (node (lf 58827831861259) (lf 12322848423588720623686) (lf 1675403390463148084) (lf 128658296356966))) (node (node (lf 95117487743115) (lf 133602810945683) (lf 119311441649815) (lf 3473729)) (node (lf 119307817394325) (lf 32439015923739) (lf 12986944728738600517712) (lf 3187075)) (node (lf 1368103) (lf 7047028745) (lf 129758144512170) (lf 117659958689846)) (node (lf 1053944579064422538) (lf 62127843385361) (lf 16712114361) (lf 1053944579064422538))) (node (node (lf 1204243) (lf 12148170901) (lf 66526963769417) (lf 3457359)) (node (lf 120409073885339) (lf 4094124077) (lf 194621209395299) (lf 117657408552976)) (node (lf 127004935774343) (lf 58829979607051) (lf 1657386792527921232) (lf 136351925076026)) (node (lf 15906349229) (lf 8855446076609772716176) (lf 3285391) (lf 15906349229)))) (node (node (node (lf 581639) (lf 7583703085) (lf 1089990970954113170) (lf 3326245)) (node (lf 954862087519248530) (lf 101167352037526) (lf 12765570287955624935450) (lf 3342691)) (node (lf 10805797015) (lf 178126521466952) (lf 66528037642343) (lf 133051108442136)) (node (lf 15637815465) (lf 7315529805) (lf 134706483716307) (lf 126458467762266))) (node (node (lf 1138699) (lf 63225475784723) (lf 16443482325) (lf 3473719)) (node (lf 14429642899) (lf 101717107974297) (lf 123709890978005) (lf 3457393)) (node (lf 10805813393) (lf 127008023109831) (lf 1117024664621465768) (lf 113261375242286)) (node (lf 102816082665643) (lf 13960339654) (lf 134706483601589) (lf 1884262))) (node (node (lf 5301739527) (lf 133603213598867) (lf 118761685827734) (lf 3178821)) (node (lf 7969822186296669536392) (lf 11584834533905444192282) (lf 15101305049) (lf 3383707)) (node (lf 30239724199943) (lf 13490512009) (lf 1941613) (lf 128655075131446)) (node (lf 7315234859) (lf 132505178595533) (lf 16711884985) (lf 7315234859))) (node (node (lf 5570224147) (lf 12685058197) (lf 123709622509781) (lf 3408215)) (node (lf 14698111115) (lf 103916399599773) (lf 16242262243) (lf 128652524994576)) (node (lf 127005875298439) (lf 120410416455883) (lf 132507057856721) (lf 123159127523406)) (node (lf 3288719399) (lf 63228026216531) (lf 3449251) (lf 3288719399)))) (node (node (node (lf 10134560903) (lf 91882494582086001678942224) (lf 6241853525) (lf 3162411)) (node (lf 47832447000599) (lf 66524279136309) (lf 121510733373595) (lf 3211625)) (node (lf 1310874) (lf 14228750536) (lf 66527500754985) (lf 100066027552796)) (node (lf 8560118009301034123400) (lf 14832738507) (lf 134156727894194) (lf 136354072559706))) (node (node (lf 2885902347) (lf 63225878437907) (lf 52232775721031) (lf 3391803)) (node (lf 14429905047) (lf 136901614297241) (lf 1008927826794610844) (lf 3424627)) (node (lf 15100813457) (lf 963883583378350214) (lf 1925227) (lf 126455514972206)) (node (lf 129205167038635) (lf 53331750412361) (lf 66528306077785) (lf 133057014022256))) (node (node (lf 1216014781417340934) (lf 3825639475) (lf 66526426882133) (lf 3293509)) (node (lf 50031738707987) (lf 846779546229620890) (lf 15101272273) (lf 3506559)) (node (lf 10846928735012546469894) (lf 14564270217) (lf 1639371844329504812) (lf 113262180548666)) (node (lf 7315365933) (lf 114912858284177) (lf 25636356158) (lf 7315365933))) (node (node (lf 10403111059) (lf 31339772796967) (lf 123709622509721) (lf 3539287)) (node (lf 8043618171440365453450) (lf 516151) (lf 1612345848116297766) (lf 1179664)) (node (lf 3288670247) (lf 120410282221707) (lf 16175145169) (lf 133054732320846)) (node (lf 96768768688294) (lf 133605092925651) (lf 3383707) (lf 96768768688294))))) (node (node (node (node (lf 1138823) (lf 1450033) (lf 133605361377491) (lf 3375389)) (node (lf 14161436819) (lf 11437260579116744491030) (lf 136903761928345) (lf 3375457)) (node (lf 85837127663781805736280076) (lf 4094042145) (lf 127008828350631) (lf 113259898847256)) (node (lf 7046897705) (lf 981897982156300426) (lf 1990771) (lf 126458199326806))) (node (node (lf 13356032135) (lf 132503030849681) (lf 14564368595) (lf 3522863)) (node (lf 118207768879251) (lf 66524279136281) (lf 120410617757850) (lf 3457387)) (node (lf 53328528777241) (lf 56630687883271) (lf 13282196226605859799080) (lf 123155772080156)) (node (lf 32438747488267) (lf 14832738445) (lf 66528306159701) (lf 133055940280416))) (node (node (lf 13624369291) (lf 133602945179827) (lf 12617996333166656798742) (lf 3375425)) (node (lf 84628054252200188107210772) (lf 1531963) (lf 6376087631) (lf 3375481)) (node (lf 1482921) (lf 5973352521) (lf 130307900137643) (lf 1425454)) (node (lf 837765199746654346) (lf 53331750395921) (lf 1693419988130136120) (lf 837765199746654346))) (node (node (lf 114910844690577) (lf 93091568025198314593337364) (lf 66526426882073) (lf 3293515)) (node (lf 14698127515) (lf 102816283967642) (lf 63229100089443) (lf 100065222246416)) (node (lf 127005338443943) (lf 58829979639883) (lf 1974385) (lf 128655343566906)) (node (lf 12685025453) (lf 123709085556881) (lf 3162371) (lf 12685025453)))) (node (node (node (lf 1105927) (lf 7583703087) (lf 981902380739747986) (lf 3227941)) (node (lf 10182981059645553156114) (lf 828762948696850582) (lf 12765570287955625001034) (lf 3539297)) (node (lf 8117288054694580748428) (lf 1441185969377509408) (lf 127558852591782) (lf 126454038577176)) (node (lf 15637749927) (lf 6241755211) (lf 1666395641519816754) (lf 136353804124246))) (node (node (lf 110511187370119) (lf 63225610018867) (lf 14832836821) (lf 3391797)) (node (lf 100615582834823) (lf 8120639529) (lf 53332555816989) (lf 3342701)) (node (lf 6509830169) (lf 113812943986823) (lf 136904835915977) (lf 136349911810076)) (node (lf 10994520702001000833034) (lf 114912858300615) (lf 1675405039931916340) (lf 131956831289446))) (node (node (lf 95118293049483) (lf 102816619585683) (lf 118211661586583) (lf 3506497)) (node (lf 119309428072601) (lf 11584834534455804051498) (lf 12986944728738600517664) (lf 3219847)) (node (lf 30239724216359) (lf 14027399367) (lf 1062978719843958954) (lf 119858981978166)) (node (lf 1417261) (lf 62128917192721) (lf 136905641107641) (lf 1417261))) (node (node (lf 3422724115) (lf 16443154611) (lf 53332287234073) (lf 3490127)) (node (lf 12550627475) (lf 4094124061) (lf 133606435250403) (lf 119856431841296)) (node (lf 100617059360903) (lf 12175256455500821782538) (lf 1657386792527921200) (lf 1523770)) (node (lf 15906218125) (lf 1728595) (lf 3293443) (lf 15906218125)))) (node (node (node (lf 2617434119) (lf 3288670225) (lf 5973385299) (lf 3162407)) (node (lf 954862087519273109) (lf 100617260679318) (lf 12765570287405265141786) (lf 3359079)) (node (lf 10738679958) (lf 1679561) (lf 62129454243913) (lf 136349643374616)) (node (lf 12416524425) (lf 5436448781) (lf 134706483585203) (lf 128657491050586))) (node (node (lf 221195) (lf 32439284424723) (lf 16443416725) (lf 3522871)) (node (lf 118209782145171) (lf 136901614297269) (lf 123709890977997) (lf 3482023)) (node (lf 15100813469) (lf 118211393151111) (lf 1080992019110232232) (lf 117659421818926)) (node (lf 96218878664843) (lf 13893189830) (lf 134706416484532) (lf 131957099724906))) (node (node (lf 5301985297) (lf 837769598330101906) (lf 118211594469526) (lf 3195205)) (node (lf 7969822190145161576584) (lf 103916399648939) (lf 15101305041) (lf 3408255)) (node (lf 56628540203047) (lf 14564335817) (lf 62129722712141) (lf 131953610063926)) (node (lf 4094042157) (lf 114912858316945) (lf 136904835801273) (lf 4094042157))) (node (node (lf 5570453523) (lf 16443220149) (lf 136903762043093) (lf 3424599)) (node (lf 14698373275) (lf 103916332548268) (lf 1892455) (lf 131951059927056)) (node (lf 819750800968704134) (lf 129206509478091) (lf 16175177937) (lf 126457662455886)) (node (lf 3154468903) (lf 50033618214931) (lf 3482023) (lf 3154468903)))) (node (node (node (lf 11208302727) (lf 97318524526737) (lf 7852466261) (lf 3244331)) (node (lf 47832446984211) (lf 3825655849) (lf 120410684874907) (lf 3309929)) (node (lf 1310870) (lf 1630279) (lf 66528037642313) (lf 102265050841116)) (node (lf 1400875) (lf 15906480331) (lf 134156727763122) (lf 1785946))) (node (node (lf 5033385995) (lf 11289920813158069854226) (lf 48934106488855) (lf 3473723)) (node (lf 118209782145159) (lf 833265998702641304) (lf 6510338139) (lf 3506547)) (node (lf 88521223381137) (lf 1035941177416278150) (lf 1630362445917470794) (lf 128654538260526)) (node (lf 102816082649227) (lf 62128917192783) (lf 66528306077753) (lf 136355548954736))) (node (node (lf 1187857) (lf 4094074931) (lf 53332287348809) (lf 3342661)) (node (lf 50031738707979) (lf 103366643826858) (lf 15101272225) (lf 3539327)) (node (lf 10847144907794660253702) (lf 15638012041) (lf 132507057873101) (lf 117660227125306)) (node (lf 11879686315) (lf 132506252353743) (lf 2040049) (lf 11879686315))) (node (node (lf 12013723795) (lf 30239992635415) (lf 136903762043081) (lf 3359067)) (node (lf 1286173) (lf 516143) (lf 1612345848116068390) (lf 85772107743256)) (node (lf 3825541159) (lf 129207314800843) (lf 16175145137) (lf 136353267253326)) (node (lf 96768768688294) (lf 118211795902611) (lf 3211529) (lf 96768768688294))))) (node (node (node (node (lf 1204359) (lf 3288719405) (lf 120410953375891) (lf 3490077)) (node (lf 7748434236364146507923) (lf 101717107957927) (lf 9150593986187708924056) (lf 3440993)) (node (lf 88521223397525) (lf 1441185969646010416) (lf 127558852821190) (lf 117657945423896)) (node (lf 11879653543) (lf 1053955576194228362) (lf 64329148424243) (lf 128657222615126))) (node (node (lf 891803995751907463) (lf 1080961228892078224) (lf 14832804051) (lf 3211569)) (node (lf 10268893319) (lf 3825639449) (lf 1810525) (lf 3178861)) (node (lf 2214830097) (lf 12027736546106405347334) (lf 136905372803303) (lf 126454307012636)) (node (lf 58827831894059) (lf 1695823) (lf 66528306159669) (lf 136354475212896))) (node (node (lf 13624500363) (lf 102816485367955) (lf 12617996332616565440534) (lf 3408193)) (node (lf 84628054252200188107210760) (lf 33539064487979) (lf 6376054863) (lf 3424633)) (node (lf 1482925) (lf 7047094345) (lf 129207851638955) (lf 102266795671606)) (node (lf 1053937981860438154) (lf 62128917192777) (lf 1693419987324829752) (lf 1053937981860438154))) (node (node (lf 792721505079361672) (lf 12416622771) (lf 53332287332377) (lf 3342667)) (node (lf 102814874558603) (lf 1548349) (lf 194620672491619) (lf 102264245534736)) (node (lf 100616656707719) (lf 50033081278475) (lf 62129722695729) (lf 131953878499386)) (node (lf 15906250925) (lf 123709085524113) (lf 3187075) (lf 15906250925)))) (node (node (node (lf 188423) (lf 62125695688721) (lf 1089988771796639890) (lf 3260709)) (node (lf 117108525703317) (lf 101167352135846) (lf 104575551798932480008470554) (lf 3162467)) (node (lf 8117414157133615939732) (lf 630857) (lf 127008761233574) (lf 128653061865496)) (node (lf 12416589993) (lf 7315497035) (lf 1666395641519685682) (lf 1753174))) (node (node (lf 900812294115631238) (lf 32439150206995) (lf 16443449557) (lf 3359031)) (node (lf 118209782161559) (lf 8120639513) (lf 53332555767837) (lf 3285391)) (node (lf 6509830161) (lf 127008023060679) (lf 136904835915945) (lf 1277980)) (node (lf 10994736874783114616842) (lf 114363102478534) (lf 136905641320661) (lf 133056342933606))) (node (node (lf 918828891648401546) (lf 133603213631667) (lf 118761685926086) (lf 3522881)) (node (lf 6789122479188201341064) (lf 11584834534455804051482) (lf 12986944728738600452128) (lf 3416479)) (node (lf 56628003282983) (lf 14564270279) (lf 129758144315562) (lf 123157516910646)) (node (lf 3288703019) (lf 101553901283135817486237712) (lf 16712016089) (lf 3288703019))) (node (node (lf 1812127763) (lf 12685090997) (lf 66526963769369) (lf 3244369)) (node (lf 14698111123) (lf 4094074909) (lf 15705358563) (lf 123154966773776)) (node (lf 127005875364007) (lf 12175328513094859710474) (lf 1657386792527724592) (lf 117661569302606)) (node (lf 1433647) (lf 50033618231379) (lf 3326211) (lf 1433647)))) (node (node (node (lf 4764917767) (lf 7583703081) (lf 6241820755) (lf 3211559)) (node (lf 1237015) (lf 1515577) (lf 121510733439179) (lf 3424615)) (node (lf 10738679958) (lf 1745097) (lf 62129454243881) (lf 1245208)) (node (lf 15637881001) (lf 7315628109) (lf 133605898215603) (lf 131956025983066))) (node (node (lf 352267) (lf 63225878470707) (lf 1761367) (lf 3326265)) (node (lf 12282159239) (lf 101717107875993) (lf 123709890977949) (lf 3506545)) (node (lf 10805780625) (lf 127007486173319) (lf 1117020816129196200) (lf 119858445107246)) (node (lf 129204361732267) (lf 1712209) (lf 136355885252788) (lf 136355146301546))) (node (node (lf 5301985291) (lf 1089971177462849682) (lf 1777753) (lf 3227973)) (node (lf 1269787) (lf 103916399583387) (lf 123709890896033) (lf 3441023)) (node (lf 56628003266567) (lf 15638077641) (lf 62129722712109) (lf 136351656640566)) (node (lf 3288702989) (lf 123709085573321) (lf 1121530463204868280) (lf 3288702989))) (node (node (lf 12013707411) (lf 9002857885867424759956) (lf 119311441764505) (lf 3473751)) (node (lf 120409073868947) (lf 103915929829532) (lf 57731273482279) (lf 133050571571216)) (node (lf 1035923583082487942) (lf 113813212455051) (lf 16175177905) (lf 128656685744206)) (node (lf 11142112670088899674150) (lf 63227757748243) (lf 3514795) (lf 11142112670088899674150)))) (node (node (node (lf 13355786375) (lf 132503030849709) (lf 5973385237) (lf 3309867)) (node (lf 47832446984199) (lf 3825655833) (lf 120960977617098) (lf 3342697)) (node (lf 1261718) (lf 47834058006599) (lf 66528037642281) (lf 113260167282716)) (node (lf 32438747504683) (lf 14832771277) (lf 1099011914909499570) (lf 126458870415456))) (node (node (lf 11476770955) (lf 11289920815357093109778) (lf 12617996333166656897094) (lf 3506491)) (node (lf 7896026202252887867526) (lf 1116994424628740248) (lf 6510338135) (lf 3277173)) (node (lf 1008894837687255184) (lf 1035945575462789254) (lf 1630362445917470762) (lf 131953073193006)) (node (lf 129205167055019) (lf 53331750412305) (lf 66527500640313) (lf 1966192))) (node (node (lf 5436219409) (lf 4094107701) (lf 66526963769431) (lf 3162439)) (node (lf 10537361555) (lf 103366643826842) (lf 15101206689) (lf 83572547584016)) (node (lf 10847144912192706764806) (lf 1663051) (lf 132507057873069) (lf 119859250413626)) (node (lf 12684992683) (lf 123709085573265) (lf 2040033) (lf 12684992683))) (node (node (lf 14161207443) (lf 11437260579666835947558) (lf 119311441666201) (lf 3391835)) (node (lf 51131384569883) (lf 4228309039) (lf 1612345298024710182) (lf 95667712540696)) (node (lf 7046766631) (lf 120410416439435) (lf 132506789224625) (lf 1687630)) (node (lf 11812593834) (lf 133605361361107) (lf 3211535) (lf 11812593834))))) (node (node (node (node (lf 1204363) (lf 3288719401) (lf 133605092909203) (lf 3178789)) (node (lf 46732801122323) (lf 101717107859607) (lf 1794139) (lf 3490145)) (node (lf 103914654638229) (lf 1441185969646010400) (lf 127558852821158) (lf 119856968712216)) (node (lf 12416524455) (lf 1053962173263995018) (lf 63228563054643) (lf 131955757547606))) (node (node (lf 9740205152083120300038) (lf 1466419) (lf 16443416787) (lf 3162419)) (node (lf 12282175639) (lf 8120639541) (lf 53332555817045) (lf 3244397)) (node (lf 6509830173) (lf 118211393167559) (lf 132506789404873) (lf 128653330300956)) (node (lf 58827026554891) (lf 5436465223) (lf 66528305913909) (lf 1835104))) (node (node (lf 909820593553113227) (lf 133603213615283) (lf 119311441748119) (lf 3440961)) (node (lf 101715631349911) (lf 33539064422427) (lf 1843297) (lf 3449251)) (node (lf 12081004712) (lf 7047159881) (lf 129758144512202) (lf 113261912113206)) (node (lf 1053944578930204810) (lf 53331750363153) (lf 16712114393) (lf 1053944578930204810))) (node (node (lf 936845489248239752) (lf 12685058227) (lf 66526426865689) (lf 3359055)) (node (lf 120407060603019) (lf 4094124085) (lf 194621209362531) (lf 113259361976336)) (node (lf 127005875314855) (lf 58829174300683) (lf 62129454063665) (lf 133053390143546)) (node (lf 12684992653) (lf 8265082710607389065360) (lf 3195139) (lf 12684992653)))) (node (node (node (lf 319495) (lf 3288702993) (lf 1089990970819895442) (lf 3309861)) (node (lf 954862087250813074) (lf 101167352135830) (lf 12765570287955625000986) (lf 3309923)) (node (lf 8117414155484147122316) (lf 696393) (lf 1908841) (lf 131951596797976)) (node (lf 11879653513) (lf 6241787981) (lf 1666395090623021106) (lf 123159932829786))) (node (node (lf 900812294652502150) (lf 63225878454323) (lf 14564368533) (lf 3424567)) (node (lf 12282159251) (lf 94300641405253634983526424) (lf 53332555702301) (lf 3375473)) (node (lf 10805813401) (lf 118210990497927) (lf 1117024664621465800) (lf 102266258800686)) (node (lf 10994736881380184383498) (lf 13960339658) (lf 136905641320629) (lf 136354877866086))) (node (node (lf 918828892453707914) (lf 133602945163411) (lf 118761685926038) (lf 3547567)) (node (lf 7969822190145161576596) (lf 11584834534455803985946) (lf 12986944728738332016672) (lf 3359103)) (node (lf 56628540153895) (lf 15638012103) (lf 129207784521898) (lf 126456051843126)) (node (lf 4094009387) (lf 123709085573325) (lf 16712016057) (lf 4094009387))) (node (node (lf 3422740499) (lf 16443187381) (lf 66526426767385) (lf 3359063)) (node (lf 12550627467) (lf 103916399665309) (lf 16242229475) (lf 126453501706256)) (node (lf 127005338427527) (lf 12175328519691929477130) (lf 1657386792259289136) (lf 119860592590926)) (node (lf 3288719403) (lf 63227623530515) (lf 3350935) (lf 3288719403)))) (node (node (node (lf 4765048839) (lf 7583703057) (lf 7852433491) (lf 3326247)) (node (lf 30238247673875) (lf 3825655861) (lf 121510733439131) (lf 3457383)) (node (lf 10738679958) (lf 1745101) (lf 66527500755017) (lf 95667980976156)) (node (lf 15637749897) (lf 14027432139) (lf 134156727894226) (lf 133055537627226))) (node (node (lf 614411) (lf 63225610002451) (lf 48934106587159) (lf 3359035)) (node (lf 14429642887) (lf 136901614297257) (lf 1008927827197329612) (lf 3391859)) (node (lf 15100813465) (lf 127008023044231) (lf 1117024664621220008) (lf 123156980039726)) (node (lf 102815948431499) (lf 53331750412365) (lf 2039929) (lf 1917034))) (node (node (lf 5301985287) (lf 1089973376486105234) (lf 53332287348821) (lf 3260741)) (node (lf 50031738724379) (lf 102816351084699) (lf 15101304993) (lf 3473791)) (node (lf 56628540137479) (lf 15638143177) (lf 1639370194860736556) (lf 1490998)) (node (lf 7315267629) (lf 132505178595529) (lf 778303) (lf 7315267629))) (node (node (lf 14161191059) (lf 1499191) (lf 123709622509769) (lf 3490135)) (node (lf 120409073868939) (lf 516155) (lf 1612345848116297798) (lf 136349106503696)) (node (lf 1035927981128999046) (lf 129207314784459) (lf 132507057660081) (lf 131955220676686)) (node (lf 97318524510375) (lf 120410953392339) (lf 3547567) (lf 97318524510375)))) (node (node (node (lf 11208417415) (lf 97318524493969) (lf 7852499029) (lf 3359023)) (node (lf 10268893331) (lf 8120639543) (lf 120960977617050) (lf 3359083)) (node (lf 1318945) (lf 56630687899719) (lf 13282160193960348811304) (lf 117658213859356)) (node (lf 58827026571307) (lf 15906513101) (lf 133605831098546) (lf 128657893703776))) (node (node (lf 13624254603) (lf 102816619602099) (lf 103366625961301253300994070) (lf 3522875)) (node (lf 1253401) (lf 1116994424628641944) (lf 6510338127) (lf 3342709)) (node (lf 160532187676712) (lf 5436416071) (lf 1630361895557480490) (lf 133052584837166)) (node (lf 129204361715851) (lf 62127843434513) (lf 1693419988130267224) (lf 1982578))) (node (node (lf 97317584773257) (lf 3825639445) (lf 53332287348761) (lf 3342663)) (node (lf 10537361547) (lf 103366643761306) (lf 1013430876934635680) (lf 85771570872336)) (node (lf 100617059377319) (lf 50033081294923) (lf 130307900154029) (lf 123157785346106)) (node (lf 11611234445) (lf 132505178595473) (lf 1974497) (lf 11611234445))) (node (node (lf 12013756563) (lf 11437260579666835947542) (lf 136903762043033) (lf 3490139)) (node (lf 51131384602653) (lf 4094107697) (lf 128108608643271) (lf 100065759117336)) (node (lf 3825606697) (lf 129206509461643) (lf 16174948529) (lf 119861129461846)) (node (lf 11812593830) (lf 120410819158163) (lf 3277077) (lf 11812593830))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b823e1c4030899 0xea23e2c2170416 0xc623e3c3bb097e 0xd2c1d747c986a6) (w 0xc6c27b47cb8766 0x1a4e36886928f9b 0x1e92310c6c70c41 0x1c2a3e7c79d0a22)) (q (w 0x1b4432147d188da 0x1e84236870e8fa7 0xf4c1d747d58f76 0x19362fb864c8faf) (w 0x1f463d787d10f39 0x191c3ecc6c70d89 0x1f7610b830a8fb7 0xc623efc4eb0a09))) (q (q (w 0x1b1c342447d88fa 0x133c362c6c50fc3 0x14442df47e38b86 0x1f9636785d88b7f) (w 0x1b4434147e78bf2 0x1a0c36886ce8fd3 0x1fb626787eb8bb2 0x18da3f7c6930d85)) (q (w 0x1a0430746378da2 0xc443f8c13f0cb2 0x170c3f386c28fe7 0x1fde2f986968feb) (w 0x1f4c30f47f989fa 0x1fee1bd849c8c3f 0xeca3fec31b0765 0xa5414747ff8896)))) (q (q (q (w 0x200e0c585369003 0x1f22402c4030939 0x201e1d887c9872e 0x1aba404c3970761) (w 0xf6418c480b8da2 0xdd418c43d987a6 0x17e417b87e4901b 0x182c36086a68bf3)) (q (w 0x8023f2c13f0aae 0x20460b5880f837a 0xb6a409c15303e9 0x82c1854815849a) (w 0x1e542558728902f 0x206e36c85d89033 0xec240ec2eb0e51 0x1e408c481f8636))) (q (q (w 0xb72411c11b1043 0x46a412c25101d6 0xbe43a24827814a 0x12f43bf482985ee) (w 0x3b424f482b8976 0x1e04260878e905b 0x201c1d9482b9056 0x142c0ca828c900f)) (q (w 0xbdc397482f82ce 0x16f42b7472f85f6 0x1abc18584cf0b7b 0x142a418c6430d06) (w 0x944004483382de 0x1dfc1988790906b 0x20e61ee83b0906f 0x189a41dc1390235))))) (q (q (q (q (w 0x4fc11d86070d92 0x189e05c811c8477 0x16d241ec29f04f9 0xd4c228483f84de) (w 0x8740fe48418696 0x190a422c1b51087 0x5b428348478c6e 0x212e054811a9093)) (q (w 0x1a1a426c2f70611 0x2146325884f8d12 0x19aa334c6b30cd1 0x17c4317466b8d12) (w 0x19ee368867a90a7 0x17d431e48558d06 0x18f636686388beb 0x1e322fac5f50cfd))) (q (q (w 0x2242bc79b0982 0x216e06e885981be 0xeb242ec3d50631 0x12cc42e485f8662) (w 0x1b5636a85d890bb 0x1dfa23ec47508f9 0x1e02430c4c3098a 0xc62431c4bf098a)) (q (w 0x3c40044865879e 0x1e6a434c0ed10cf 0x18b2435c7a70976 0x1f6c2e1486d8da2) (w 0x21c6436864290df 0x1b1c33948738502 0x19be368866e90eb 0x17dc31148778d86)))) (q (q (q (w 0x21e60d981fc8c47 0x1a0a43dc16d0525 0xa7c3d2487d8cde 0x3bc08c487f8e9a) (w 0x8f42f486289103 0x194418845e98c1a 0x4fc2f786109107 0xc4412f87f08bdf)) (q (w 0x18460dd820084bf 0x45a3f8c37d0941 0x1ffc2514885813e 0xb7402082da8fff) (w 0x22264288308910f 0x1d6a445c0f30239 0x22446c75f097a 0x1014227488f8376))) (q (q (w 0x224e07580089123 0x3bc08e489581de 0x226603f8008912f 0x152244dc0b90235) (w 0x3b408b489d89d6 0x22860768008913f 0x199a451c16d03fd 0x19f2333c6830da2)) (q (w 0x2296338867d8d9a 0xec2453c4eb0b3d 0xc9c1d848a98662 0x22b634a84fa9157) (w 0x22b2457c3db0f79 0x14a428545f18be2 0x1fdc33a48ad82c6 0x18ba33ac44309f6)))))) (q (q (q (q (q (w 0xdf424e46218c42 0x22c60b6850a8c5f 0x114459c16d0401 0x22d61d883af067a) (w 0x22de3d683f10f21 0x1b3a45cc2eb0e59 0x1b3e2ec83090fa6 0x1f4e3b082eb0e49)) (q (w 0x1e7a45dc51109f5 0x9a404848bd89c6 0x23060dd81fc917f 0xdcc0da855f0a95) (w 0x1b6634486d88abf 0xfa2461c24b051d 0xec41d98353072e 0x231e2f986b0918b))) (q (q (w 0x2326399845d0e81 0x232e0ee81e90a99 0xfa2466c39f0ac1 0x1a7a467c315062e) (w 0xcd41d846d18da2 0x234e071811c91a3 0xaf615f81430579 0x7fa15fc2090615)) (q (w 0x1b1c35c48d58406 0x1a7e405869e8d73 0xb72405c3330761 0xccc01248d78496) (w 0x1d2c0a9879091b3 0x237606e811691b7 0x1b0a46fc6c30b89 0x2c400448e18c6e)))) (q (q (q (w 0x9b416e48e3816e 0x6c40fe48e584ca 0x23a6079811891cf 0xc1c475c8470599) (w 0x1dc4261878e91db 0x23c636485e291df 0x23ce09f80010c0e 0x170a0d3c19f034e)) (q (w 0x11b42e148f58b46 0x1ade36686b691ef 0x2016c3590059 0xcf21acc5e50bc6) (w 0x841d845e38696 0xecc2f183ae8bcb 0x23e60ed81c68bc7 0x1c4a47dc4250971))) (q (q (w 0xb3a47ec29d053e 0x240618388ff908e 0x240e3b481a50e81 0x24163be84bf0f4d) (w 0x1dba483c0f3093d 0x23be47784bb097e 0xc62484c04505c5 0x8d4168490b87ae)) (q (w 0x17dc31f490d8bae 0x18fe14e87048bef 0x47247bc2a311ed 0x25408e490f8162) (w 0x244e057811c9223 0x18c248ac15309f9 0xdfc1d946318be6 0x104021854e922f))))) (q (q (q (q (w 0x246e2a885489233 0x1db248ec37b0765 0xdec48fc771097a 0xc2a490c8631056) (w 0x14442e24923853e 0x17ce2f98648924b 0x23b62eb82eb11d9 0x2362493c1bd03f9)) (q (w 0x1ac20c7c185031e 0x8d447645f38be6 0x24a603e811c8d63 0x247a495c0410231) (w 0x1f408b486390c6 0x24b6438827e923f 0x1a8a497c0f5093d 0x14fc31d86a38d66))) (q (q (w 0x78c0fe46b3921a 0x7f2499c1dd1263 0x18c434b4935830a 0x1a5e11a82cc8c63) (w 0xec2350c6cd0d41 0x138c29f493787ae 0x24ee2fb82ca9273 0x3ac3ae84bb0ebd)) (q (w 0x12ec3c8493d81da 0x16842e1493f8f3a 0x198636486609283 0x21724a1c8a10f31) (w 0xdec251485d8962 0x1f762eb87dc928b 0x251e39e82090de5 0x251a4a4c1ed0416)))) (q (q (q (w 0xca41d847c58f8a 0x252e00f811c928f 0x113c19384710631 0xc9c228494d88a6) (w 0x9bc160494f88ee 0x254e20184a292a3 0xeca34ac6c70d29 0x12cc25046c78662)) (q (w 0x255e259831892ab 0x7f24acc4b30939 0x8c229492b9256 0x10ac18c495b803e) (w 0x257e02081fc92bb 0x4624b0c02308a1 0x3b408e496389ae 0x259e0a2822492cb))) (q (q (w 0xc62359c4e30d65 0x114a4b4c47108ee 0x89c149496b8666 0x25be0a082c092db) (w 0x11324abc4b112ad 0x137408c49718756 0x25d602183ae92e7 0x18c4140497792c6)) (q (w 0x10c4b9497989f6 0x6fc100497b8766 0x21961ea886492fb 0xa3c4bfc18702e9) (w 0x19424c1c2931303 0x1946188800111e2 0x23c6114823311e5 0x1e624c2c2730b69))))))) (q (q (q (q (q (q (w 0x4624c3c77b0986 0x130c383498981e2 0x934149498b8e06 0x1dbc260876c931b) (w 0x3b408c486190c2 0x264612682e2931f 0x1b9a470c8e11249 0x1dda4c9c6e9098a)) (q (w 0x4624cac787098a 0x222426549978272 0x26661e584ce9113 0x113a35ac6890d69) (w 0x10c42cb499b8806 0x267e1fe849f133b 0xbac475c8eb1099 0x268e1bd83ac9343))) (q (q (w 0x2696229834d089d 0x269e13f88710615 0x222f4c5e9027d 0x1f124d4c0b30176) (w 0x127a4d5c20303fa 0x167a4d6c4a30732 0x1fac26549af849a 0x26ce33e86d29363)) (q (w 0x19424dac5d90916 0x142a4dbc35f06ca 0xe124dcc3550696 0x26ee24f849d0086) (w 0xb72437c86f060d 0xb242c749bd81e6 0xd4401742c98a7e 0x133a00ec193003a)))) (q (q (q (w 0x19421a8c44310fa 0xb6a1f6c3f307da 0x114a1f9c26b04e6 0x24d410049bf8662) (w 0x1b4e36985d8926b 0x270624788550995 0xdb42f686410cc9 0xab42e2436d8002)) (q (w 0x270e09a811a8ccb 0x1662343c6b50d0d 0x38408c46b5849a 0x271e0718118938b) (w 0x44a4e4c0a91385 0x199c1d44113826a 0x1f842654667899e 0x7044c846738ce6))) (q (q (w 0x59c29485068fc3 0x27361dc84ce9397 0x19da4e7c3bd0dc1 0xa4236cc5d90db2) (w 0xc424e8c165056a 0x176c299465b8cb6 0x18b63f4862c93a7 0x45a36bc6d70bb1)) (q (w 0x1a2433b47e9823e 0x27560e088348cef 0x275e12980070385 0x1b6a4ecc1370179) (w 0xb462ec82d10bee 0x4624edc37f0011 0x193c31949dd823e 0x176413f86db0c67))))) (q (q (q (q (w 0x278604c82a313bf 0x278e2268021089d 0x4724f2c12b1361 0x93c00449e78042) (w 0x278c19d844c93d3 0x8c010829093d7 0x27be1dd856c93db 0xa34147801f02e9)) (q (w 0x27ce42a84cc93e3 0x13da4fac39f075d 0x63414849f78a22 0x1a1443a844093f3) (w 0x27f603e828e93f7 0x141a4ffc0210525 0x1662500c52d02ce 0xc42501c5af0486))) (q (q (w 0x8c19c46558caa 0xcd42864a058a0e 0x1414401850c940f 0x18e436686d29007) (w 0xb72504c2cf0c73 0xdfc1d74a0b84e6 0xeba507c009141b 0x284618c886506e6)) (q (w 0x14ca4acc37712b1 0x3cc3974a138316 0x110c43e84c8942b 0x196632c83108993) (w 0x16d250bc3770939 0x28662cb859f04d6 0x13dc27e817d0a45 0x19fe344867e82fb)))) (q (q (q (w 0xe0a50dc0f70945 0x28762a48547008a 0xb3250fc0a70235 0x26cc24746398c72) (w 0x12c43fd49b38bb2 0x1f1e19087c68ff7 0x22510c5dd1431 0xcc42264a2380f6)) (q (w 0x289e511844e944b 0x22fa514c29d0615 0x10c44c2407580ea 0x274605589d0917f) (w 0xd4241ec2f91079 0x12fc3334351897a 0x132625e84c88ccf 0x24e0c4bb1381))) (q (q (w 0x17b400045eb8bd6 0x62f380008bdb 0x4fa2f3c607027d 0x182c09f46078c12) (w 0x182e306813e8c13 0x98a09fc60f027d 0x194c18842638c56 0xc4632b83108c1b)) (q (w 0x98a2ecc6db0bb1 0x1a2430242638d9a 0x180632786008c0b 0x1972307c6c90d19) (w 0x1b24309462b8d92 0x186636486188c27 0x181a000c6cb0001 0x1b2c30646078d96)))))) (q (q (q (q (q (w 0x182636086088c1b 0x182a327c6c10ca9 0x1ab4188460b8d5a 0x194e34086628623) (w 0x19622f5c6810bd5 0x190430b46558d02 0x18d632086348c2f 0x22d22f6c6410bd9)) (q (w 0x136c08d46418006 0x196601180088caf 0xc1a32ec01b02e9 0x14643f9466385d6) (w 0x1f44c145178a2e 0x7740e24681800a 0x204344c2e305ba 0x1f9c321468d800e))) (q (q (w 0x1b061bc84a08d5b 0x1b262e188770881 0x462365c371075d 0x10944ce46cd81aa) (w 0x1664213859e8db7 0x22d6010811a90ef 0x224cec0df0231 0x28b605a8a2b815e)) (q (w 0x102a517c6ad0615 0x17b43484a318106 0x28d605b811a9467 0x1f6e18587db0b89) (w 0x28de28781490a15 0xa3a51cc00501f1 0x200251dc24f015e 0xe5c24e4a3d844e)))) (q (q (q (w 0x290619b8452947f 0x1b22521c64d060d 0x7842b046c98132 0x151c523c54f148b) (w 0x292e04c84409493 0x1b22526c0950235 0x1a6428f46c98546 0x2d408d46998c0e)) (q (w 0x294607984a0949f 0x46a529c1371095 0xdec5244a558bca 0xc2c2f9856e9493) (w 0x1a0604186808be7 0x113a4dac3631369 0x35408a4a578152 0x296e2f786aa94b3))) (q (q (w 0x103a52ec12b060d 0x297e228844d00fa 0x1142530c32d0a09 0xac41474a638152) (w 0x299e2758a1894cb 0x1142534c4eb0a8d 0x2b42284a6b865a 0xe3c1c583a894db)) (q (w 0xdc00685ec94df 0xe042504a718752 0x29d603e800894e7 0x29de2ad83770a8d) (w 0xdbe1d4803706dd 0x1142520c0bb1481 0x17bc34e4a798636 0xc1c42884ca94f7))))) (q (q (q (q (w 0x29fe03a80d094fb 0x2a06286834f0a0d 0x11424fdc9fb0995 0x99c12a4a83866e) (w 0x2a1e1718a8585be 0xc2a197c32f0631 0x2042064a898c86 0x1fc1474a8b8942)) (q (w 0x2a3e190843c951b 0x1a32548c3eb0879 0xcb452f468d8106 0x9344434a5f862a) (w 0x2a561c284a09527 0x291254bc24d0519 0x29162a3854f0742 0x46c54cc0a510d1))) (q (q (w 0x186c0d64a9b8232 0x2dc22841ad8c12 0x186e3f584cc8c13 0xdbe1b786611105) (w 0x5ca330c1310231 0x1fae28385050046 0xa4c148826504ad 0x2a7e05a8171153b)) (q (w 0x151a3e4c4230f91 0x11cc18c4aa18ab6 0x14ac2824aa388f6 0x29862958a60954b) (w 0xc62553c0bb1505 0x1272240c4830902 0x13c03344839516 0x179c30c81aa809f)))) (q (q (q (w 0x1b5435c85888357 0x2a2e12582928b13 0x1242554c11f0235 0x26da42ac4cb10aa) (w 0xfc45474aab8136 0xb6a36cc6d9151f 0x167a556c24d0372 0x1a1c2664aaf8812)) (q (w 0x2ac61728a428d0f 0xb72559c39d0631 0x91c2cd4ab5849a 0x28c42cc4ab78b5e) (w 0x9344f84a318b2e 0x2aee19888069573 0x141255ec37b075d 0xdc42414abf8662))) (q (q (w 0x2b061b983188907 0xdb432f830d0649 0x5401d806d0bda 0x110421e848b091e) (w 0xc360f081c28077 0x86610c86070c49 0x292a1b6c35d0765 0xa542ea45ed88be)) (q (w 0x197e42c81188c4b 0xc9242cc0a50011 0x56220843d002a 0x2a8201dc3f10075) (w 0x19bc21e432586e6 0x1b1636284ca9497 0x2a8610882150bdd 0x270a561c58504fd)))))))) (q (q (q (q (q (q (q (w 0xe644ae4ac5814e 0x2b1e287850a92bb 0x2b2620380b3089d 0xfe4565c5ad0b2d) (w 0x1f5e1b987d6959b 0x113a485c3d11215 0xd344034acf880e 0x2b4e021811895a3)) (q (w 0xfe44854ad58766 0x22aa56bca251152 0x2944e14ad987ae 0x2b76053828e95b7) (w 0xec256fc25105c5 0x19ec01d4ae187be 0xee26586830cde 0xeca571c45d099d))) (q (q (w 0xffc24f4ae5866a 0x6a60d4853e87ff 0x281a573c12f0231 0xcd42854ae982e2) (w 0x103a576c17115d7 0xcc448b4aef8846 0x20403c89be922f 0x14141ab880295e3)) (q (w 0x1aee33b86ba95e7 0xc62552c3291549 0x159c1854af5873e 0x1f6432184cf0b8a) (w 0x206c36a87e7109e 0x2bde19583b08acf 0x298a57cc3f10881 0xfc421e4a6388fa)))) (q (q (q (w 0x2bf6057811695f7 0x229624588a50889 0x200a57fc0d7091d 0x5142b04b0189d6) (w 0x7c53a4b038b6a 0x7fc0b784ec960b 0x2dc3a44b07837a 0x2c263a684bd023a)) (q (w 0x2b92585c0b70239 0xccc2284b0d86f6 0x179c30c81ae961f 0x99c0c281469623) (w 0xb8c10081fd1266 0x15d40fe4b1385be 0x6ec16f4b158a9a 0xe4c20e825e962f))) (q (q (w 0x40c080817f03aa 0x40e06e80088203 0x4fa0eac2ad0ea9 0x97e0ec82ab04ba) (w 0x221c9c1bd05c5 0x13ac2a7441d8082 0xecc1e983869633 0x2c6e0cd81fc87a7)) (q (w 0x126c1d94b1d859e 0x201a58fc96b0666 0xccc590c4510846 0x2c9605b8b2392d6) (w 0xb8a593c9250e9d 0xab453e4b298382 0x81c2f34a7d88da 0xa941834b2b840a))))) (q (q (q (q (w 0x99c17142a585ce 0x2702597c2df165b 0x108c2cb4b318956 0x88c0fe4b33885a) (w 0x2cde0de82de966b 0x2cca59cc57703f9 0x27c08e4b3b89d6 0x15fc0fe4b3d81da)) (q (w 0x24d40bb8200967f 0x8ea5a1c1bf1683 0x8c100423b80e6 0x7fc47c8200968b) (w 0x1284040849c91f3 0x2d2611181fe968f 0x4625a5c1630a0d 0x2d3e0708b4d8266))) (q (q (w 0xe1a5a8c66f11bd 0xef43334b53872e 0x15241cd83828ccf 0xb725abc54f16ab) (w 0x14443ed4b5984a2 0x13ea5adc20b0fb7 0xab428885c50fde 0x2d760c581768fdf)) (q (w 0x291e53484eb148d 0x2d7e12385af0b31 0xb6a5b0c0530e8d 0x1325b1c2df00fe) (w 0x136085810d03ce 0x22085c1490401 0xf5c1d6410d80f2 0x2d9e2d085d496cb)))) (q (q (q (w 0x1a7e29f869f0add 0x2da62268b0508a1 0x13f25b5c42b093d 0x15f40fe46318c62) (w 0x2dae5b5831896db 0x21325b7c0b112c9 0x80c0cd82eb11fe 0x47c2eb81ff0402)) (q (w 0x175c10189a096e3 0x99c17a49a1823e 0xb8a5bac1e316e7 0x2de61008b778512) (w 0xc2a4d3c29d134d 0x2bbc2284b7b90e6 0x2dfe05b800896fb 0x3cc49e80ef1056))) (q (q (w 0x24f63af811b0232 0x128c25084251565 0xecc1d7834b1567 0xecc49088f89703) (w 0xc05b8021003e 0x2e0e2bf88ce9243 0x2d040bb8141038d 0x9ac1294b8591f2)) (q (w 0x2e125c3c59f0b2e 0xa3a5c2cb410082 0x2d4c1d84b898572 0xae409e4b538766) (w 0x80402088f89717 0xec43e48450971b 0x21ce43983068f93 0x2e3e2eb82eb053a)))))) (q (q (q (q (q (w 0x1041d983311681 0x219a5c8c1190086 0x46c5c9c119016e 0x218c4778b9596de) (w 0x227e058889e972f 0x114c227834d0675 0x167a5cdc4051733 0x9ac2cf4b9d8806)) (q (w 0x23ca5cfc4030b2e 0x94c2cf4ba1839e 0x2a1a5d1c403173e 0x175c4d34ba58376) (w 0x26b41a68b6a934f 0x2daa5d3c453089e 0x2dbc0044b6b935a 0x2eae10181fc9753))) (q (q (w 0x5ac47c4bad8616 0x2ec60b68290975f 0x245d9c37d1701 0x241408e80af016a) (w 0x175c47e8872976b 0x2ede5d9890490e7 0x1e9c5dcc4bd0f19 0x15ba5d4cbb71752)) (q (w 0x231c140853f09ea 0x19243c1886d0da2 0x18fc3ee89b90c86 0x1ba42bf878707d2) (w 0x80c031819b0f0a 0xd741bd8371076a 0xecc1d881ff0402 0x8400f80a51612)))) (q (q (q (w 0x2545da8ba9016e 0x175c08c811d023e 0x13d648287a7097a 0x94c2cf86b30f11) (w 0x1d240cd81c7028a 0x167c3c446b38f0a 0x7f44d08227046a 0xdec24d84ed0d66)) (q (w 0x1d241d9878306ba 0x2dc40b5802302de 0x1e9c25e888d0e3e 0x248408d80e301aa) (w 0x3cc07880ed0012 0x248458f890509ea 0x3cc07880ed0012 0x1e5227ac90509ea))) (q (q (w 0x1c1c09e87ef0446 0xa3c2e880cb1286 0x24fc03f8b4103fa 0x1154229831b15e2) (w 0x2dc40a48081089e 0x1c8444a875d0236 0x1dfc592800901ba 0x1e9c25d84f5097a)) (q (w 0x1ace482811d01aa 0x4f418b8145009d 0x32c00e84850582 0x76147815f0ba2) (w 0x1e5415188e11219 0x160438389430f2e 0x150c23e8aa30b3e 0x2e145ae83730a8a))))) (q (q (q (q (w 0x66c0fb801d0e96 0x35408d8b710d66 0x24fc03f88950eba 0xeac06e872115e2) (w 0x113c22a8453064e 0x2c9402180090102 0x13d43bf8905023a 0x763d384bd0976)) (q (w 0x4f43f783df0f29 0x20dc18d83af0236 0x115406e801d0766 0x241408e8081089e) (w 0x12ec38384bd0efe 0x250a027c4f50f4e 0x2a8c3ca85690a22 0x15441cf8573118e))) (q (q (w 0x13bc48685470c76 0x22543ae80d50f2e 0x171c2da439f876a 0x50c1cf859b085a) (w 0x22543a58b8502ee 0x1fc1d98331075e 0xe7e59280090102 0x1744065804f1285)) (q (w 0x5240cd839f051e 0x1c842278b710d66 0x2406e807f0102 0x22543ae80d50236) (w 0x20dc3bf8b25023a 0x13d425e801d0766 0x13e48287a70976 0x1d7406a82271341)))) (q (q (q (w 0x7f406f8721112a 0x13c0208b250236 0x13d43bf8905023a 0xe7e3d384bd0976) (w 0x87427d85110f29 0xac432181470d26 0x2e2c09e87990616 0x18c1cf828f052a)) (q (w 0x2d040fe81490406 0x37c0208201126a 0xc6c41b8331009e 0x47c00e83b3075e) (w 0x2c942eb811b023a 0x12ec27a84bd0efe 0x2d0200ec9050f4e 0xec41d78331008a))) (q (q (w 0xe7e2ed8224809f 0x89c11a859f0f2d 0x2a43838095134e 0x13b40dd875d0e96) (w 0x1141d9844b037e 0x2c400480b91682 0x1dfc00e8905164a 0x1e9c25e84bb09ea)) (q (w 0x2dea31dc203023e 0x8040a486b3853a 0x18ec19883b3008a 0x1c1c04a85d70406) (w 0x2405c874b0152 0x1dfc592801d0162 0x1e9c25d84f5097a 0xa0a31dc11f120a))))))) (q (q (q (q (q (q (w 0x1e5c11a84e30c62 0x13b40a182530b3e 0x20dc198844b02ee 0x1143c983b30636) (w 0x7f43ae8149037e 0x175c31d88c103fe 0x2405c874b012a 0x1dfc592801d0162)) (q (w 0x1e9c25d84f5097a 0x2c40048b91120a 0x1dfc592801d0172 0x12f425d890509ea) (w 0x238c08d401d8f4e 0x20ac477833115aa 0x14340c5817289eb 0x28cc27446318a0a))) (q (q (w 0x1e2606f81148c77 0x37c3ae8b8f0e41 0x2a447188950e0e 0x1fbe08d8119012a) (w 0x2a43f7812b0e0d 0x20ac0a9811b016e 0x24fc00e87350f1e 0x226c41547ef89ea)) (q (w 0x20dc3f7874a906f 0x20de51a80088fdf 0x1c8c470c121171d 0x1c243a680df02a6) (w 0x2dc05480b90012 0x46c08c893d012a 0x1fbc25d87371056 0x13d627a893f003a)))) (q (q (q (w 0x20ac27a80b10235 0xbac092884c89eb 0x25ac21184508fdf 0x4a43ee482b8666) (w 0x1e841ef86ec8fbb 0x1a7a477c20b0412 0xf7c1d987a106ba 0xdb429f469f876a)) (q (w 0x4a418586430da2 0x1384287869f0dda 0x23bc2eb850d0a16 0x2f21b6c01d0e6e) (w 0x1b4619a83311042 0x1b441b6891d0f3d 0x22368c0bf09ea 0x2acc07880ed15ca))) (q (q (w 0x21a408a482186f6 0x1e7c368836d066a 0xdb627a89b91042 0x13d419a88690231) (w 0x29404f80088da3 0x2acc1be8115121b 0x23fc3f7411589ea 0x38c3af872305d6)) (q (w 0x23fe2eb80d501e6 0x454384829d06d9 0x143c34f86ed11fe 0x1b44286850b09c2) (w 0x1e744dc88210f3e 0x52427a827702a6 0x45600e873711de 0x13d408c8a4f10d1))))) (q (q (q (q (w 0x1e7c0d2893c86db 0x13d408a89b91042 0x1d340a9879d0292 0x45600e873706da) (w 0x45408c88d110d1 0x1cdc27a81530f3a 0x4561b6874d003a 0x25405288e10e11)) (q (w 0x21a43af87230236 0x1d3427a80f301c6 0x2e5c08c811506da 0xdb61d08560822b) (w 0xc362a7830d0a8d 0x14321d0c0b1022d 0xbac480469f8662 0x354079888d034a))) (q (q (w 0x7439981190bae 0xecc1bd87850246 0x45425e886309ea 0x45425e863e803b) (w 0x744e3871e8c7f 0x29401087050c7e 0x1d2408a84bd09ea 0x13d44c48009016a)) (q (w 0x7608d8115097a 0x7208ac32d0631 0x263c27a811b1726 0xcc4318401d89ea) (w 0x61c12b828e89eb 0x18fe54e81750286 0x23ca368c86910d5 0x1b420a6c155029a)))) (q (q (q (w 0x7600e81111646 0x179a106c20d0dc9 0xe741f446198c32 0x208635b858c8da3) (w 0x9f2431c62303e9 0xdf4004488d846a 0x23fe1058a2891c3 0xcc436387c9137d)) (q (w 0x187e30f81f48f93 0x1ffa480c35d0a7d 0x4745b780b711c2 0x114200ec01d10d6) (w 0x1bb23ffc357069e 0x74482486b80a6 0x7840f58046803b 0x24160f4856083d7))) (q (q (w 0x2daa490c45514f1 0x24f6229844f065a 0x22aa49fc45508a1 0x3b449449439082) (w 0x263e010850c9253 0x286c20684250941 0xc00380bc9343 0x7600e8bb8937f)) (q (w 0x472514c0210765 0x743d34a33945a 0xa3405a8a22803b 0x10942064a798522) (w 0x2bc60a9879c95cb 0x24da584c07d0b35 0x1494283432b8656 0xf5e1eb833c8a4b)))))) (q (q (q (q (q (w 0x4a42eb80990d65 0x2436486811a926f 0x2c7e08c810d0235 0x23425aec4c10f35) (w 0x1fc08e4b6b89ba 0x2dc60578b6f851e 0x25b25c2c0f90231 0x177400e496d8292)) (q (w 0x2e3e26e89749717 0x725c8c34f0679 0xd3419e4b938bbe 0x2ea61ee83ae972f) (w 0x8045dac2d70525 0xab423187da976f 0xe6c2a747db8bae 0x14c3794bb98a92))) (q (q (w 0xefc2b74bbb8eee 0x2bc6578874c977b 0x15224aac37712a9 0x241416f4bbf8aba) (w 0x1752482cbb90a92 0x17625e0c35306aa 0x27cc248493b9276 0x18724f9c5d70956)) (q (w 0x3cc171461d8bd6 0x2f1607688849787 0xb7a5e3c45d1381 0x5ac1004bc981de) (w 0x5ac05582929797 0x166443b883e979b 0x6340c381fe979f 0x27c075811c97a3)))) (q (q (q (w 0xd8c1de89f297a7 0x2f5603f829293e7 0x46a5ebc21d03fd 0x2f6e52b8bd98196) (w 0xb7a362c6c50b85 0x20c2514bdd9266 0x2f8619a802497bf 0x14325f1ca810671)) (q (w 0x13ac2834be589d6 0x2fa613682da97cf 0x2fae0c6818703f5 0x1a1a5f6c31b0a19) (w 0x1f644a04bef8956 0x2f1e1f88bc697e3 0x23e25f9c4250815 0x292a5fac201036a))) (q (q (w 0x6c45ee4a4b8642 0x474063811897bb 0x2fa61328be8818f 0x1dda5fbc2f90ead) (w 0x1cb25fcc3bd0796 0x2f2c5fb4bfb8956 0x1c6c4f9875c9797 0x27ce3b187590dca)) (q (w 0x2ff606a80ef01e2 0x35407580ed13e5 0x1d7a4f9cbfd0012 0x4dc08d4bfd912a) (w 0x12ac343856e97ff 0x1d7428883cb025a 0x1d943b086e50e36 0x3ac06e80ed0ed2))))) (q (q (q (q (w 0x1d72343c2f70bae 0x3c42b7871b17de 0x14441e5812d01be 0x1d943b086e50012) (w 0x1a1c17b85d70ed2 0x5b45ff8bfd05b6 0x80c10e821b050a 0x2f2c0fe82011266)) (q (w 0x29c15c80c705ee 0x273c266428597ee 0x123c33d86831386 0x29c5ed46878bae) (w 0x9345f8859a939f 0xfc4265873f0d0a 0xfac4e787331192 0xae43a082950bae))) (q (q (w 0x49c50a87350956 0x2fdc0538bff0e6e 0x31c39780e10e2e 0x2c3c3984bcb85f6) (w 0x270434384551192 0x1cdc25581271796 0x384004871717fe 0x1cbc39a80ef01d6)) (q (w 0x35417d8285142a 0x2fdc05382b9018e 0x2fdc15a82b1028e 0x49c46489c0850b) (w 0x2ffc5e587370956 0x3cc39a80a701aa 0x6c417d80e10e2e 0xae415a8285028e)))) (q (q (q (w 0x1a1e0638bf70562 0x1cbc38bc16b03fd 0xad40a381db0d0e 0x1a1e1428bf70562) (w 0x1d9c3ec89410b39 0x132c5e384ed0d0a 0x1174255812702da 0x175c5ff8bfd17ea)) (q (w 0x1da405380d5052a 0x51c39781b50eb6 0x2fdc15882b9056a 0x37438d808100fe) (w 0x1a1c00480ed0eba 0xbdc06382850082 0xa1402086871126 0x2f645b44687818e))) (q (q (w 0xb5c00482930046 0x2506053804101d6 0x4bc4e7840301f1 0x145e6882704ae) (w 0x2044e749c18562 0x250439789c10012 0x2fdc14280410d0e 0xbdc3b540c7818e)) (q (w 0x1cac23686fa850b 0x1e6423687068d0f 0x270602987589283 0x273e22785cb0b2d) (w 0x1c6a50acbf5028d 0xea2587c75f0956 0x3741d04bc786c6 0x2f362038b989797))))))))) (q (q (q (q (q (q (q (q (w 0x46c08c80b71129 0x3ac1d04bd9850a 0x99413682d88743 0x240dd8beb0576) (w 0x31c05b80b90222 0x2df25eccbd9050a 0x2eda5bec95b0046 0x2fdc5edc00902d6)) (q (w 0xa145ec811d01de 0x128c4d6838497b3 0x2f64075890e97df 0x243c0044bd9850a) (w 0x30060b5829297e3 0x1d0a1fdc3fb0631 0x2f665ec8c0385f6 0xb7a602c10f0279))) (q (q (w 0x2d843714c0781e6 0x3026511811c96c3 0x1ec2605cbfb0f35 0x303e2d28c0d8a2e) (w 0x1b12608c0530df1 0x19cc57c46c58bae 0x304e2eb89fa8ce7 0xd961b2835f07d9)) (q (w 0x80260ac16103fd 0x6f45ab4c1782de 0x306600f811a96af 0x203a60dc1bd0a9d) (w 0x247c5f74c1d803e 0x302c3d3491f800e 0x30860b781fe983f 0xf8e1f183e50631)))) (q (q (q (w 0x51a1f2c01f03fd 0x30961108c23843a 0x2efa498c93105b5 0x1142a34c27836a) (w 0xc5c1f34c298a92 0x30ae1dd84cc87cf 0x82c616c5110ad5 0x30c61b18490985f)) (q (w 0x174c0ca83570a6d 0x30d60d2853c9867 0x30de1ab834d0fbd 0x1faa61cc52d0a0d) (w 0x5040da8c3b8a6e 0x141c0c881fe987b 0x142054c3f82c6 0xe040044c418672))) (q (q (w 0x31165e7828e9887 0x94a364c4630d91 0x149c18c4c478522 0x1afc2d44c498ab6) (w 0x4ac14e8a2e9897 0x138c3fc86d6989b 0x22961f888a48ff3 0x1c02464c8c90e6d)) (q (w 0x1bfa627c76908c6 0x14da628c75508c6 0x118c3844c5386aa 0x117c3d24c5588ba) (w 0x1c1262acc550e26 0x2bf262bc78108da 0x95a62cc0af17aa 0x164e13585930106))))) (q (q (q (q (w 0x2db61aa8b6d0a65 0x315e62a8c570f15 0x1db262dc3630f6d 0x27aa62ec70308be) (w 0x1c32226c44d069e 0x167a62fc79f08be 0x1ec12b4c6189da 0xeba631c291051a)) (q (w 0x29c5ff4c6590ca 0x31a60da81fc98cf 0x163a635c1bf03f9 0x1aee1f88af90d76) (w 0x31b60c8818b03fd 0xec2637c8950c4d 0x2cfa5b6cb9116da 0x1f2a59fc9750082))) (q (q (w 0x230a5c8c313070e 0xc841a848c3815e 0x31ce44a811c98e3 0xb7416f81bb1445) (w 0x129424f8c1e98eb 0x25de269897698ef 0x300257cc4c115f1 0x130c5474c018176)) (q (w 0xa9617b82a4951f 0x1b6254fc005153d 0xc02746d98986 0x23fe17c88fe809f) (w 0x1aca48fc0ed123d 0xbe462646b385f2 0x168e2d18c0e989b 0xea5adc2fb16b5)))) (q (q (q (w 0x12f42f6403b8976 0x2bee2608afa8bdb 0x2e92607c4bf1855 0x130c4da4ba5800e) (w 0x29f60958a7c936b 0x2db2452c4c11149 0xbac3674b6d926a 0x10c24c83869857)) (q (w 0x21dc2da85988933 0x31ee0b58a9c98f3 0x281263ec4a5093d 0x13e2502c7df09d6) (w 0xc51c4c7f89c6 0x2e02640c11d1473 0x154c3f94c8386f6 0xef437c4c858aaa))) (q (q (w 0xef438e4c878efa 0x57c0a34c898dbe 0xc8427d4c8b83fe 0x323e040811c991b) (w 0xf5e1d783d70765 0x1df4648c3210f61 0x3256133828e9927 0x2bf219dc33b08a1)) (q (w 0x93c1494c9781ba 0x2e4419e4c99815e 0x178a64ecb531937 0x175c33a4c9f808a) (w 0x141c54085368ceb 0x328e1dd8c709943 0x32963d885110f81 0x329e0578a8d15f9)))))) (q (q (q (q (q (w 0x45a654c59509dd 0x1140e14cab814e 0x5620e1c5490a8e 0x29ec2904cad8c2a) (w 0xfb618f83ec8a43 0x29ee53c816b0011 0x1dc242ac4ab10a9 0x1582657c6ed077e)) (q (w 0xa2a658c5491772 0x2592659c16b016a 0x2f8c2864965815e 0x2a360578a8c97c7) (w 0x32d6001837f0bc5 0x2dbe53d8a2d16dd 0x32de3c78af90f01 0xd8c29f4cb98f46))) (q (q (w 0x31c61de8c709977 0xa3a42ac5d710a9 0x11b43624cbd97b2 0x32fe0d888428d8b) (w 0xba660c1b503f5 0x1e416e402f86b6 0x330e056828e86b7 0x51a5e7c24d179d)) (q (w 0x109c2d94cc5847e 0x6ae0e781aa998f 0x9d6214842704e9 0xb72213cc510e91) (w 0x165a3a4c0f517be 0x100c4f14bdf8806 0x33261c08a1a98a3 0x3312665c15f0401)))) (q (q (q (w 0x333617182df05e2 0x333e177823f05b1 0xa3a668c07905c5 0x334e1268a97003e) (w 0x7c0b28cc5051d 0x335e550865a99ab 0x2be266cc3e50011 0x3946674cdb88c6)) (q (w 0x32c40f28548999f 0x235e46b800899bb 0x128a66fc15f03fd 0x2cc1474ce186ba) (w 0x33960b6828c99c7 0xeba673c3eb18f9 0x59c6624ce9808a 0x2ec2675c28f0522))) (q (q (w 0x8d413f4ced8172 0x33c65f5814699df 0x282c35a4cf397d2 0x10402289529417) (w 0x33de455831899eb 0x725bdc5d716f5 0x6c45b144d389a6 0x1dcc0a9874696c7)) (q (w 0x906120828c99f3 0x1e3a4e0c9c10dc9 0x25e267dc77106c6 0xbdc446497982a6) (w 0x218e43185d8911b 0x33f63aa81530f5d 0x1f0a5d3c403174d 0x1f0a1abc34f06ae))))) (q (q (q (q (w 0x11321a9c34b06a6 0x13fc03d800906fa 0x1b6c62887c30b36 0xd5c18c895d0862) (w 0x127c4d68ba712a6 0xd45d043578806 0xbdc31c444d83ea 0x153c65482e289ff)) (q (w 0x18e650d80f70382 0x1ad236dc1bd1269 0x1dc25d0cbcf0b92 0x10b441f486b90d6) (w 0x32a61058308885b 0x337267fc0a50239 0x472680c5490aea 0x33541484d03816a))) (q (q (w 0x8ce11982829a0b 0x341e1278b09051d 0x32e2584ca231611 0x27c08d4d098cee) (w 0x28be14f8a2e9a17 0x23fa686c24d0b35 0x25ba496c29d125a 0xab452e496f828a)) (q (w 0x344601a81ae9a1f 0x7d2689c251155d 0xe042a74d119a22 0x11a623489cc9a2b) (w 0x318a4e6c0ab0521 0x5bc5034d178b06 0x7d4007815c940f 0x2d2e2948b4a82bb)))) (q (q (q (w 0x328268cc01302b5 0x17ba68dc50718da 0x24c214cc2a10532 0x37444249318376) (w 0x179c309815c910b 0x24060cd890082bb 0x24264ba8909075d 0x14f268ec4ab0c35)) (q (w 0x27d42a34d1f8d46 0x18e24fac37b1492 0xdf458246398702 0x348e1be83ae9a43) (w 0x240617189010941 0x30e2692c16b18e5 0x349e2758c3982c6 0xc694c02316a5))) (q (q (w 0x2ef2695c2011682 0x21dc2054bbd842e 0xef43744d2d8b3e 0x2c7617b8b1c9a5f) (w 0x1b2a698c16303fd 0x17dc58e46cb879e 0xc5c2598482963b 0x12ce1e08cd68907)) (q (w 0x16aa57fc4ab15fd 0x184c2f34417882e 0x34d6099811a9a67 0xeba34bc2f70d2d) (w 0x3472368c7cb0da2 0xd042914d1d85ee 0x24ea291c4f909fa 0xc1249dc2f7034a))))))) (q (q (q (q (q (q (w 0x105c2c74d378c86 0x1afc27284178b16 0x34e62f385ef0c1e 0x287a69dc19d03e9) (w 0x1045c04d3d823e 0x7942a64d3f8a9e 0x6941654d4183b6 0x3516271858e9a87)) (q (w 0x17042e2841b0b51 0x170652d85588837 0x138c36986a10a7d 0x99c136828c94b7) (w 0x351e1278aae84cf 0x1c626a4c15f18c5 0x8244914d4b853e 0x239e10d88e69a9b))) (q (q (w 0xb7417181dd05e9 0x35460ff87429a9f 0x7f26a9c2130615 0xc8448a4d558436) (w 0x116c1dc83509aaf 0x321c571431d863a 0xeec3794ae38f82 0x1bba5fccbf90dce)) (q (w 0x11743dd4d59877a 0x356e26684cb0796 0x1b3a6aec52d0a15 0xef43b74d5f8406) (w 0x23f40ea86fe9ac3 0x358e1de86ea83ab 0x337a6b2c2fb0df9 0x82c3674d67843e)))) (q (q (q (w 0x35ae0b48a809ad3 0x35b637b829f0dc5 0x15324f7c20b13dd 0x2a3c39c4d6f8702) (w 0x2a3e39a87310e7e 0x35c66078851102d 0x35ce25784ad0cb5 0x4fa631c16718c5)) (q (w 0x195415382ab05d2 0x19f41c484909aeb 0x124625486d30c36 0xa4055817117c1) (w 0x35de40b87bc97c3 0x226bcc1b90a91 0x9ac0a34d7b81ea 0x193c33683cc9afb))) (q (q (w 0x19b648187b4879b 0x240e15882431985 0x13fa6bfc20b145d 0x4b436f4d81846a) (w 0x5c40044d83824e 0x54c6464d8589da 0xa7c22e85c4991b 0xbc417781469b0f)) (q (w 0x362e608877c9b13 0x1dea6a5cd4b0e55 0x1f026c6c747053e 0x14c36f4d8f853e) (w 0x364e14b85ee9b23 0x365611a83f10b1d 0x19726cbc1271855 0x36c2f5465d8312))))) (q (q (q (q (w 0xfb422140db81b2 0x76c0a343ed8882 0x36660a98c7e83b7 0x1bba6cdc45d0fe9) (w 0x6943da4d9d80a6 0x5cc6504d9f8ed2 0x2b453f8cc29b43 0x836106876494ff)) (q (w 0x1da26d1c3210f55 0x7845344da588da 0x11b43e04da79632 0x36943804da98e2a) (w 0x36ae64384ce9b4b 0x36b638a845f0f19 0x1c2a6d5cda91b55 0x48c3944daf88be))) (q (q (w 0x8c5cc41238e1e 0x1fb26d8c29108a6 0x23342a64db38776 0x36de62983b09b6b) (w 0x36e61988af308a1 0x36ee3b581a50f6d 0x289452f8d2110bd 0x2afc579880318a6)) (q (w 0x18fa401cca10662 0x217e3408a9d0046 0x114252fc14318c5 0x7042a74c638662) (w 0x237e3f388de9a43 0x113c229834d0909 0x1216587875c869b 0x5d2587c67715f1)))) (q (q (q (w 0xdec1864dbd8046 0x370664387ec9b7f 0x370e387845f0f0d 0x1d6a62fcc5f0f09) (w 0x29e26e2c70108be 0x178a6e3c00902e2 0x3c45d34dc98086 0x37362ca85089b97)) (q (w 0x1dea6e7c0ed15f9 0x12626e8c6f700a6 0x65c01744998732 0x65e05c8cbc805f) (w 0xb3265ec12f1109 0xbdc16742cd85ee 0xb2e17b82ca859f 0x2bfa5e3c4c3178d))) (q (q (w 0x4c44ce4aff8976 0xd6e03d835a9ba7 0x11a2505c23f1415 0x145844469897e) (w 0xafe17d82be897f 0x3532584c26d1929 0xbf46bf4c9585f6 0xb4617b82d09a9b)) (q (w 0x24b24bcc2fd12f1 0xbe4517492d85fa 0x282617b8a08945f 0x19ca6adc4bd1ab5) (w 0xbdc4f944bb8976 0x27ce17b8c2a8ce7 0xfb225ec4bd15c5 0x13ac2cb43ed8982)))))) (q (q (q (q (q (w 0x30ae17b8cee95c7 0x30c240bc2fb102d 0xbdc6a14c318986 0x130626086ba99df) (w 0xf9a35dc2fb1ae1 0xc5c54a43e7862a 0x2a565f7840d084a 0x2e40798b7d18dd)) (q (w 0x7860f0814696fb 0xa2a598c0d71661 0xefc3ac4d438292 0x329c6e34d718dca) (w 0x37566e980089aff 0x1d6a6ebc4e30981 0x35c3964c4f989e 0x2c3e587881a9bb3))) (q (q (w 0x110c57c83210f21 0x377612580089bb7 0x1d6e3ad845d0ebd 0x377e3c184630e15) (w 0x1edc3d88c930ff1 0x1e326f0c7bf0f1a 0x37963d38de388ba 0x2f64148816b18dd)) (q (w 0x57c0fc4c6f8172 0x379e1e586f883f3 0x27aa6f4c6870e45 0x37ae201895912d2) (w 0x200a6a4c1431a91 0x2afc34f8db90316 0x30cc6e682929007 0x1e1c22e87a09867)))) (q (q (q (w 0x1d6c3b44db98f76 0x37b625587989b9b 0x13f26f7c5a50a2d 0xfac18d858f12da) (w 0x98a4b6c44f08a2 0x6c40a340898112 0xdfc6da8a0c9be3 0x25b6271896c9b6b)) (q (w 0x13b26f9c04503f9 0x93c6714df58702 0x224605988909bef 0x5d26fcc2ad16b5) (w 0x82c0fa41758312 0x37ee09587008313 0x1f842768a0b18f1 0x26044c64dfd849a))) (q (q (w 0x3bc6fe4dff849a 0x380e0988afc9c03 0x316264dcc9b0761 0x260a653cca712fe) (w 0x2332702c24b0166 0x7f42a683af03ca 0x25b2466c1bf06fe 0x110c3c6496d815a)) (q (w 0xa4c0418a9c9c0f 0x382e1bd85e29c13 0x2a2a706c4c70bc1 0x1a4c3e649819302) (w 0x230c44b80088f9b 0x131c62b80c7014e 0x2c3c37548c398de 0xc2237ac6f50dd2))))) (q (q (q (q (w 0x12944fd461f8c3e 0x27ee25184a107d6 0x1e32587c1351955 0x31be22a845d089e) (w 0x383e03f80791305 0x2de2708c10d1551 0x80c4604e138376 0x6fc68a4e158d9e)) (q (w 0x386612582e29c2f 0x4ac37d4e1b837a 0x387669e80df024e 0xb6067802d0199) (w 0x1a2a066cd410449 0x145a067c203163a 0x343c15288df05d2 0x2c763f38643055a))) (q (q (w 0xf1c3678d750615 0x1763f3864300ba 0xf14209825919ad 0xc1c4d8849109fe) (w 0x365c06b8d1d15fe 0x1f9c32182eb0956 0x96617b881b0cfe 0xec4337831b1c0d)) (q (w 0x4f426583df0d06 0x47404a80a718ae 0x2a3a209c4c70232 0x232439984cb10fa) (w 0x44c6974491898e 0x117462b876d014e 0x124417d861b1362 0x4f2209c4c70826)))) (q (q (q (w 0x225c08c8b35014e 0x207c57d44918376 0x37f46058412903f 0x1c12209c4c70922) (w 0xab418d871115f6 0x21d41da82bf0762 0x1b543f686f50c9a 0x315c3a182fb0bb2)) (q (w 0x267408e812f012a 0x199a248cdd3098e 0x1cc4370832106c6 0x1ce4464873b0e66) (w 0x32aa333c4c705f6 0x1145bc46e1825e 0x178c24886f5823a 0x12467068dfd0826))) (q (q (w 0x225a333c6671b81 0x124433381bb16f2 0x104c3708c571ba6 0x1de2248c4c71c1a) (w 0x2be445b86678642 0x1e3433784410886 0x4746d580950d06 0x315c6e98491196a)) (q (w 0x38346fe84130dc2 0x1ab415f4491898e 0x333c61146ad85f6 0x2a3e0dd88c1126a) (w 0xab454786ad0e69 0x1b8424887070dd6 0x104e70684131ba6 0x103c18a84230675)))))))) (q (q (q (q (q (q (q (w 0x104e31384128677 0x22211c24b1301 0xfc46a244919c0a 0x104c515811c9303) (w 0x28ae70d80088827 0x168c18581d3060d 0x1fd432184a90f7e 0x168e3f389b111be)) (q (w 0x2be422186670f59 0x7642448a088ccf 0x138c61a853f0b82 0x1edc3d882a70556) (w 0x1dac6dd87bf0b46 0x26c425486d30d42 0x2a3e05c863e8913 0x2a3a19dc33b1731))) (q (q (w 0xaac6a94a8f800e 0x129c254805c96f3 0x26c43f6876b0df2 0xebc59c854a80bb) (w 0x1c5259cc1bf06fe 0x2c7660f8b1d0dc2 0x7fc5eb8221028d 0x16842ce82430512)) (q (w 0x304c15686c507d6 0x1e346e680950e02 0x131c313811d014e 0x129c2548b1c8d8b) (w 0x131c22e87b11362 0x189c3c64b1d85ee 0x104c3b58b1d17af 0xebc2bb854c8827)))) (q (q (q (w 0x15de0df837f18d6 0x31aa58ec22119bd 0x36a2609c1bf1a02 0x1a042cf4c359206) (w 0x324a667c009049e 0x1efc57d831b0762 0x206c3f68677076a 0x8840fc4cd788ba)) (q (w 0x104e209879a83f3 0x235c02280071341 0x2c5c46b4cdf980e 0x34061c089a0962f) (w 0x268268ece1b1456 0x300c51980070dea 0x324c21e46f58826 0xdf46a0c78d1a5f))) (q (q (w 0x1a34004881b0cee 0x129424f84a107d6 0x357c0fe4d459362 0x354e00389a1008a) (w 0x138c25286a11201 0x1edc4d886d30496 0x354c00487b10f7e 0x1bd46a28b1705ca)) (q (w 0x1c68046f58826 0xfac1bd8d2e9203 0x129433b849f0942 0x300c3c689b11036) (w 0x189c20986f51a3a 0x340670a80088deb 0xa441fb817514fd 0x2f6405c86e114ae))))) (q (q (q (q (w 0x131c17d8d651192 0x25b46d4417588aa 0x378c3d887bf0f6e 0x5d436a86950d72) (w 0x1bd423684550826 0x37944488d0082eb 0x5d458b82e51186 0x1bd422a8413098e)) (q (w 0x378c31c849082eb 0x124620986f502ea 0x124451581bd1a29 0x5d620984ef02ea) (w 0x1702248c08313f9 0xb140d083070556 0x163c29f853b0b4a 0x12841f5835d0b12))) (q (q (w 0x1a84252838f093e 0x1fb427186430d72 0x1f9c36a86d31362 0x1ec43df876b0f6e) (w 0x350231cc563050a 0xe041bd8009080a 0x129424f84a107d6 0xa1440d89b10cee)) (q (w 0x383420981750c72 0x5d422e8bd682eb 0x18e6340863e82eb 0xf5c3418a4b0eb1) (w 0x1d8425284950996 0x242c1d843d787d6 0x22466fe80088deb 0x324a461cc910f19)))) (q (q (q (w 0x206c33b843d11c2 0x2326397878d08ba 0x1d64372809518e1 0x1141be8b35023a) (w 0x25b617b87610012 0x243c6837d1925 0x25b440d8677087a 0x232470688910f1a)) (q (w 0x100c448878d08ba 0x127c25083eb0812 0x3432464c41302ea 0x224416e8409117e) (w 0x2e42274891849a 0x11743c68403117f 0x104c0ba89b108aa 0x1cbc4b6c8c9094a))) (q (q (w 0x104c0ba88c91122 0x166c218883e93fb 0x1b12218c24f1476 0x128c21880091bea) (w 0x1b1644882f7094a 0x100c6e683d70f19 0x383426382f70d8a 0x27f44b684131122)) (q (w 0xeb20bac1751192 0x224c0ba43ad9216 0x1e321ebc17501de 0x117463784138172) (w 0x1226244879a8d8b 0x1b143c680b90c71 0x1cbc3a1848908ba 0x1226706856307ae)))))) (q (q (q (q (q (w 0x378231cc10d089d 0x10c1eb85e3050a 0x10424482010292 0x2e419d489182ea) (w 0x1c4488b3f1193 0x122670681750912 0x1fb41da8c9b1bc1 0xa541458149050a)) (q (w 0x1e403f82850b46 0x5d41eb84890012 0x25b614a8ce29123 0x1fc3cd85a31122) (w 0xf5c0ba82850012 0x20463743d78912 0xf5c086c009021a 0x28221ebc1750912))) (q (q (w 0x12263b588b91b76 0xf5e0ba886907ad 0x13bc1eb89191125 0x335c3cd489182ea) (w 0x27f644882850f1a 0x292e4fe8891151d 0x2cd402ec05d0f35 0x10444882851496)) (q (w 0x232253fc1751c1a 0x11743c68a4b1672 0xf5c277800714fe 0x25b42d148c99c1a) (w 0x244fe807f050a 0x1e6c0ba88911192 0x4360ba88c9021a 0x43427789191141)))) (q (q (q (w 0x1baa086c17507ae 0xfcc63c43d79ac2 0x1ad404080090082 0x4340ba824d135e) (w 0x37c60545a389da 0x117439789b10012 0x20046cd48918f1a 0x1e4040859d0b42)) (q (w 0x13b4397889100fe 0x3724339459d8f1a 0x2406f8041166a 0x2cd46e48dc08ce7) (w 0x19ce33980090082 0x19cc03f80791889 0x38343c6845d0b3a 0x168c276810d02ea))) (q (q (w 0x2406f84888b3b 0x5d42d1874301aa 0x12240038cce8913 0x65a244c4ed021a) (w 0x51a339c1470486 0x210c339805d186a 0x240208b1d166a 0x434244859d02ea)) (q (w 0x167a244c5a31c1a 0x12242cec07f0102 0x219c276810d02ea 0x434276859d02ea) (w 0x2fa455c448982ea 0x221c46582f50286 0x24021804101ca 0x5d444885a3849a))))) (q (q (q (q (w 0x1fd2339c10d0912 0x108c3978c6f1002 0x2042cd85a100f2 0x4340ba867300fe) (w 0x19ce70285a28847 0x302c400c1311135 0x260a02ec9b100ba 0x246436280b90b2a)) (q (w 0x19cc397800900ba 0x5d408684890846 0x2c5202ec1751c1e 0x51a211c0430082) (w 0x9bc0af8673908a 0x20414782930b36 0x108c004807f00f2 0x1224706817500ba))) (q (q (w 0x230c548405d821a 0x21d4252877d093a 0x1e3422e86d51362 0x15cc55e46c5996a) (w 0x12e418a842b13d6 0x156c3628403093a 0x10c02080e70a9a 0x131c2d1872f0012)) (q (w 0x4342448e0d02ea 0x1c45040e780ba 0x17602e817501ce 0x15743f183b50b01) (w 0xc540a38535043a 0xa54137883f02be 0xa3c1498c6f0b42 0x1fc03c80810b36)))) (q (q (q (w 0x122402e84230012 0x1767068175021a 0x39e096812b0db9 0x3842086c9dd00b9) (w 0x17602e810d1c3a 0xa546a1410d8f82 0x10ae3138cde82eb 0x12261be89530bc5)) (q (w 0x3e22d1cb2108a5 0x175c47546c58266 0x1f8e09c8a4e8e5f 0x34d407c4845803a) (w 0x22460028003003a 0xa4c31b822719dd 0x187c18481490c86 0x268a450c1a50bae))) (q (q (w 0x1c0a461c37b1566 0x1dcc09287db17fe 0x131410b877b0e3a 0x742ef878d132a) (w 0x21144c980b51716 0x1d6409288ec9193 0x89c3c684c50e3a 0x5c46e38293052a)) (q (w 0xc06a80e31192 0x21144c980b5000a 0x2d444580b5023a 0x171421c84fa9193) (w 0x53409f85190556 0xb3c0d1819d0bd6 0x8e431b86930fb2 0x1cbc3218647045e))))))) (q (q (q (q (q (q (w 0x49417582090fde 0x1fbc42382ce829b 0x7426e8abc845f 0x1c343ed87b2859f) (w 0x1bea21cc7b50f52 0xbac39587290fb6 0x1c0231bc8a10fa6 0x1d943b087ef8fb6)) (q (w 0x26ac21c86370ed2 0x3cc3c68bff1726 0x1cf231bc01d023a 0x18dc3a148478fb6) (w 0x2e2c00182cf0392 0x46c099811f108a 0x2d4464811d01e6 0x63411241c9803a))) (q (q (w 0x29ec0ff8bf50bbe 0x2114002800302d6 0x2d408e80f3003a 0xb3c5b581c8859f) (w 0x2d4464811b003a 0x1f043ed87148393 0x1bcc0a687b8859f 0x53616787bb0e52)) (q (w 0x5343b487ef0ec9 0x1f4c0d2822e829b 0x5343b086ef0e4a 0x1ce442386fc829b) (w 0x1f1421c814d0e82 0x219457b8318829b 0x2f3c669422f8d96 0x18de126882e8873)))) (q (q (q (w 0x2e7c5ef84710b69 0x7245c5801d18a2 0x11441fb832e8b6b 0x1fbe00e896913c6) (w 0x7fc100818d1be1 0x2ec32b801c908f 0x222c54e89610392 0x724450c0bb000a)) (q (w 0x1cb22dac4ed0b6a 0x1432464c76b11da 0x290419b840309e2 0x16d60e485b502e2) (w 0x7420189590fdd 0x23ae632801c9197 0x1cba476c2e50609 0x232c450472f9172))) (q (q (w 0x7260e480bb0b6a 0xfe419745b590ae 0x744b489e308a2 0x228605d8b22865f) (w 0x724448c8910c4d 0x1dca465c5b50176 0x22424b0c7910986 0x13b42da80bb0872)) (q (w 0x25aa448c1c91716 0x20ae002882b081e 0x1be42888bbd0ef9 0xc2c32488c70f7a) (w 0x46c4c5811f055a 0x261c00e85d717fe 0x2ec41589611716 0x21143e281c90b6a))))) (q (q (q (q (w 0x8fc16b8cf092d7 0x25ac53d8c0112de 0x22443138bff1196 0x2e2c0028003003a) (w 0x23aa448c5b50176 0x1dda475c31706e6 0x24fa4b5c7950986 0x26341568b5b0046)) (q (w 0x46c465898b023e 0x16d405d801d17fe 0x1d0c0e48b8b130e 0x2ec19788eb12d6) (w 0x232a49fc1c90b6a 0x258449f816b131a 0x2ec0e4832f11d6 0x30b2197c8910b6a))) (q (q (w 0xc2c32488c71236 0xa4c3e2829505ae 0x2df408f8b5714f2 0x189c08d88451196) (w 0x20ac4c3896112d6 0x175c448832f09de 0x7245c580050006 0x1e6a197c5b50176)) (q (w 0xcba261c77d0986 0x371a197c01d0bbe 0x5c405d80031866 0x2a9c238840f066e) (w 0x290400281c9003a 0x742ef85b5065e 0xcbe6e484888393 0xcbc0048a23155d)))) (q (q (q (w 0x33ba207c4ed0392 0x27a462244899172 0x72400e832f0bba 0x472197c40f09da) (w 0x6ec171440f81e2 0x1f6c2ee877a8b6b 0x1e3426287730e06 0x265c08f8993042e)) (q (w 0x29c51680f10232 0xcbc4ca8845803a 0x22462078008865f 0x7242768d47065e) (w 0xcbc0e48e0a865f 0x2bf426b849e865f 0x224400e840901da 0x7241978995108a))) (q (q (w 0x12742588a20865f 0x351c0e4801d11c2 0x2e45cc48458806 0x211620181c9108a) (w 0x22fa448c2010e85 0x2114276895912d2 0xcbe1978403003a 0x211619780b910ad)) (q (w 0x175c28882ad0be5 0x232e047810e917f 0xf3c43283f91299 0x246e238883e91d7) (w 0x24fe12784070b3d 0x24fc00489750c4d 0x24fe0e4832f10ae 0x24fc4acc4dd0039)))))) (q (q (q (q (q (w 0x166a49fc8450236 0x101c5648a3b1236 0x1774507801d049e 0x7449f84ed11d6) (w 0xcbc42b88450392 0x1cbc6b888be9237 0x10408f898b1356 0x2ffc41d80d501be)) (q (w 0x261c4b586270236 0x3804113801d0bba 0x258400e85dd188a 0x215c5cc84070012) (w 0xcbc48d81c9108a 0x7f402180cc8e5f 0x20ec08e81bf1996 0x1cbc27685951306))) (q (q (w 0x2e642038009003a 0x246c0e4884510ae 0x3dc4d040cd865e 0x12c4206432f800e) (w 0x103600e84a30942 0xfee4a783fb1299 0x1272397c9710939 0x3b41ff437986f2)) (q (w 0x127607887f087ff 0x4723edc7db0e05 0x211605c87f190d2 0x72445fc9650011) (w 0xdf4206491b893a 0x7244b2800901e2 0x10360e48845019a 0x13143b987db0ef5)))) (q (q (q (w 0x29c08f82170f1a 0x264c4ca811d0232 0x2400e80f1132e 0x211420681c912ca) (w 0x103600e85dd0392 0x195c22747db90ae 0x2e400e89130102 0x195e3ed81c90012)) (q (w 0x195c3138b8f0235 0x195e00e87db0172 0x144427d89211249 0x191c3ec86430d26) (w 0x1f6e04086268d27 0x218405c8b990676 0x724066840d0cae 0x10360e48844819b))) (q (q (w 0x33600e85df0199 0x2e6a32bc0f10d81 0x373c00446c18166 0x72400e897709ae) (w 0x1df20e4c8571236 0x724262c78d098a 0x72445480cc8393 0xde61bc89ba819b)) (q (w 0x72242bc20b0ad5 0x33606684c3081a 0x2892206c91709e1 0x2186432896907f2) (w 0x2e408d84dd0199 0x1422066c1c9003a 0x28fc4dd41c98292 0xa7c0a98b7a8a13))))) (q (q (q (q (w 0x18e631c849e922f 0xc62197c37d065d 0x23a43b54327864e 0x49436e491b9172) (w 0x227c32b88369243 0x130c00e84db12d2 0x1d5a268c01d09a2 0x321232bc0cd053e)) (q (w 0x170c47a856d0b4a 0x1f64463851d0a36 0xefc32386490be6 0x1be43be82170fba) (w 0x175c3de87bf0f6e 0x146e00e8139023e 0x195409f822b1079 0x141c2a985550292))) (q (q (w 0x143c652851d0ada 0x19242f9886d118e 0x85c3ee83bf0c86 0x1edc3de86f90efa) (w 0x146c233846f0f7e 0x7409c811f0bae 0x7409b871509e2 0x23d6088849e906f)) (q (w 0x1d5c41b84031336 0x33400e84df0bbe 0x45a41bc4d10cae 0x255c41b4497892e) (w 0x113a41bc7c1003a 0x1ac43b548f591ea 0xc644aa80d501e6 0x1d5c32b87bf0e5a)))) (q (q (q (w 0xfdc099811f019a 0x20dc00e84df11ea 0x137c47a840309a2 0x744ab84d1003a) (w 0x134626284c30f82 0x1b7a32bc4630e05 0x1a4a358c1210252 0x1ef2349c917012a)) (q (w 0x24fe00e88378bbe 0x3343a1804f0011 0x25243498816929b 0x3343ab85df02a6) (w 0x2c45674693803a 0x24fc34987b0929f 0x4dc47e8139023e 0x7445480cd0eae))) (q (q (w 0x202c4a7894d0f82 0x1a4e268801d09b6 0x1f741d887cd0c85 0x1efc38a86f909c6) (w 0x177c3de87b10a22 0x1a4c3e087b7003a 0x4dc09c88fd1152 0x74066875709a2)) (q (w 0x46424c83ae8d27 0x134434984df0933 0x248437d47cd803a 0x1bcc094870e9243) (w 0x46c2248806929b 0x1f34224c01d08e2 0x22238c69309a2 0x2c41fd4693929e)))))))))) (q (q (q (q (q (q (w 0x323c22747cd803a 0x283440580090162 0x201c26d8448900f 0x112600e84d108e2) (w 0x13b4238c8d10011 0x267c0798b86900f 0x532405c0cd07fa 0x47406a80f311f2)) (q (w 0x2c1d880210046 0x201c40584710012 0xdec1b8831907fe 0x4cc09b8139075e) (w 0x255c24e85df023e 0x11243c68b5d003a 0x1024416414d89a2 0x13b44058318900f))) (q (q (w 0x201c2388abd0d96 0x2d7400e8957093a 0x1b2e26884490f1a 0xc641ff8a550011) (w 0x12740a686cb0906 0x2d74268801d12ae 0x1e320a6c4490f1a 0x130c5ae814d1156)) (q (w 0x1d0467e8b7a8893 0x1ec2241c0cd0eaa 0x8042418743122e 0x26ac5bd81491502) (w 0x4442508385008a 0x4e408f8313012a 0x1d5c2ef813703aa 0x13c400e84d7019a)))) (q (q (q (w 0x120c3f787f08907 0x135c47a84030626 0x1282241c01d08ee 0x134605b81111886) (w 0x24365c0f114e5 0x101424184d10fde 0x112418984d711ea 0x120e00e814d08ee)) (q (w 0x7405b886712c5 0x125c22744d1913e 0x11dc24184df09a2 0x1314224814d003a) (w 0x120e0a688ab08ef 0x1ec43de8217059d 0x4e409b811f0df2 0x251c0a642cf803a))) (q (q (w 0x177c3c682cf08ee 0x11da167c01d0906 0x112455e82cf0932 0x2b4426f444988ee) (w 0x11dc0a68315003a 0x1f0a0a6c449059e 0xccc3044115822a 0x11265de86f0859f)) (q (w 0x53600e85dd0299 0x53223bca530039 0x22bc261448389a6 0x17ca24bc14d003a) (w 0x218224cc217194a 0x134600e814d079e 0x5341da85d70931 0x2fe06680bf03aa))))) (q (q (q (q (w 0x2e1a24cc9590299 0x33408c869301de 0x1f341fc82cf0932 0x5341e7886512d2) (w 0x130c26884ed003a 0x2fe09480be89a7 0x13c440183dd0df2 0x7426183db09a6)) (q (w 0x294c38a8497029a 0x125e5ae878d003a 0x125a269c1bb1681 0xeca24bc01d0bba) (w 0x255c28444d7870e 0x53400e83530806 0xe5c1c24353892e 0x125c0a684a11312))) (q (q (w 0x21cc0e480be870b 0x246c53180950e2a 0xd2c42086f9024a 0x255c1f1872d06aa) (w 0x13541ce84b1096a 0x1d5c24b814d003a 0xbb404441c9819a 0x154c32d85ef0456)) (q (w 0x14742dc856d0aaa 0x191432485f3118e 0x1f74237821708ce 0x1cb438a86f90a36) (w 0x47c09981370272 0x5341da801d0bae 0xa7c3df87b70ac6 0x1be2044c0cd0eae)))) (q (q (q (w 0x1cb4464812507c6 0xe141fb80d501c6 0x743b582350a12 0xa7c3df8497029a) (w 0x13c40e480cd0eae 0x24fc1a987c10112 0xbb4079838485db 0x24fc24b81c90112)) (q (w 0x2263e0835309e2 0x7260a6885d0039 0xc644b483f70e5d 0x53400e83d5079e) (w 0x177404484970392 0x7262628089803a 0xbb600e814d115e 0x17ca1a5c0a517fd))) (q (q (w 0x4a449b8335146e 0xed42eb8217017e 0x241ee86f905da 0x53400e886507fe) (w 0x7242418497093a 0x2243c687c10546 0xd2c38a80cd0eae 0x53443283ff0012)) (q (w 0x125c0e4849d003a 0x22600e85dd0906 0x2e5205fc0e31699 0x7260a6801d09ba) (w 0x131203bc077011d 0x1d820e4c4c30392 0x54c0a8814b11e2 0x1c5435889a70d66)))))) (q (w 0x10404a8db50396 0x46c4ce87430f8a 0x2401888cd0232 0x1d5c26e894f059e) (w 0xf741ed80cd09b2 0x1344044814d003a 0xcd8392 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242899462),(10,6937391252185562137352696987500616),(14,1835103),(22,455612715245090992391564951686),(23,128103306305670),(29,19109802627395240610011181250073182240),(38,544755278406032920444406988938),(39,7933036814229268979851),(46,74961887142613322434355294),(58,116560246309013),(59,954879131560116373),(68,1917023),(95,15101288605),(99,12416393279),(102,1094492919434510431),(103,13024189478963041935386),(109,1824007880823758854),(115,83572548182049),(128,386576056749472643801173466243810168381466),(129,86322065784966),(133,11745443879),(134,9150620989088540139614),(137,84672664223889),(138,73450766923757856256327884),(145,8855139800492855271457),(159,222104838832168),(166,1704031),(174,50180425800181033961131493015947657256),(186,824256598410469415),(190,891425031574052344718489616454),(196,11142342361366476963878),(199,7933032294136094572679),(203,118209782366271),(211,32340684347767820887670790),(212,13355924648406880313355),(213,18438258805648117498970122),(214,32038452888361113923944458),(225,8707921672960638042284),(228,1687647),(234,136351656902713),(237,98967926169768),(240,130304208887976),(245,1067464173972308107),(252,1085468127255675049),(262,8855274904080005603375),(268,33851841631294956146851856),(279,1013430326910378119),(281,93694038682141518159069203),(285,34457448261756137867935784),(288,828762948898177171),(300,34155733495851970550038557),(303,1819520777226526777),(305,126034796609696959604080660),(307,103916131229862),(314,7859263338288086687922),(322,1523775),(332,1842038771873669164),(338,1441184319908610073),(350,136351858475160),(351,1441182670238515217),(356,7505387856700126030729720984199195),(357,1414163272303001642),(358,1414163272303001626),(359,118761685901447),(360,423370803921633306),(390,8670987639222433071242),(392,220457719136328),(398,3579060206902842753046),(402,1085496717980852429),(403,968390482010407111),(405,132505044328583),(407,8929210537655454359691),(413,599232500292500697545736077446),(421,15100747911),(422,74961665925842512922214550),(424,29319698144468883111936022),(427,1094502817254269082),(428,213856219643910),(429,103366643605651),(434,27506272503543844001349638),(438,131957301944492),(439,55497418992198156086805039802011418694),(444,8634067138824709456011),(457,1058448728716075162),(463,1121493625538412688),(464,118210050654355),(470,1085484072322023622),(486,33853022367048455967801360),(489,70730204169238078947467402),(491,8043708236831950323793),(492,116562259992721),(498,96768768532615),(499,1008923428546789520),(502,6936839127603273488371326264623110),(505,134702725243050),(509,8302003220902327795859),(518,8929264587998345420939),(519,14698070155),(521,12282159190),(523,112443752355270242096021554),(525,113652751966364216383176756),(526,94018647244934),(529,1085496714557874315),(531,9150548930945954291766),(533,73148092607368896418365574),(534,136355885293753),(536,9150679556779517862035),(540,9150679559526753427591),(548,111229809129352856005836879),(550,50179614501320403205255507223513284614),(564,12987052816778052313120),(568,1040445877024604298),(571,14429659231),(574,119311441690777),(576,136903761952921),(578,8265123232005697019962),(580,11585257898659300130863),(584,116010826260627),(588,1319007),(590,120960977592459),(601,34155733450810477590773809),(605,284755528881373903497283764246),(606,106394622638968621897539616),(607,1099011909875818634),(608,34760233285634986286137366),(612,29319845722928921377816598),(617,8486344547104015343750),(619,8634058125027982229642),(634,69823804979453883109982342),(639,423371354281492506),(651,36573880323514957748928556),(656,36271648864101102147436584),(657,891425031574052344718489354278),(658,1121528813870399654),(687,8670987641972487217325),(691,299615645240557876847072182304),(699,1085496716705521803),(708,4280162592940142247998),(713,134704335896755),(718,133605830647955),(721,118211393142934),(730,842270998598467723),(734,111225640025567413313937456),(735,13872496542763753201752),(736,4132561606655254822952),(748,28991799358),(753,1035945575932575878),(754,114363102060679),(755,213308745809960),(756,34456525915544702910005266),(757,222652312666118),(758,12618009843415447429145),(759,224853617901608),(760,1896072624640409638),(762,2842939),(763,3547451),(764,27716730939),(768,3547417),(770,3514653),(771,216057524879400),(773,220455571390504),(774,216059672625224),(775,3187043),(776,102816082608267),(777,3186983),(779,3350823),(780,164380478373928),(781,3579091739247529934880),(782,164378196393990),(783,18740564029514220810059808),(784,2548015),(785,3547439),(786,1121530463204868153),(787,14429905050),(789,3187015),(790,2892087),(791,990912328639307915),(792,8523413684433464967302),(793,3547447),(794,3350841),(795,8966158060200966676649),(796,66499000725604620498452614),(797,4206335084793312657414),(798,3416379),(799,599232499111764944048062873734),(800,64685206127272410331078795),(806,3547457),(807,218258695880776),(808,3099395317538511470598),(809,3318091),(810,222656742391880),(811,7600743172038122463310),(812,109412615340170),(813,224306009833544),(814,126455515504777),(815,87971467509894),(816,10537353361),(817,11806195462790361382941),(818,1693419987324829721),(819,6937183316948720518830955654995990),(820,3481935),(821,3514703),(822,9150639005139001606187),(823,3383639),(825,1085496714893582504),(826,257522661258232982507863982102),(827,3514711),(829,3383643),(830,3416411),(831,3514715),(832,1035943925054292115),(835,9150287705671201398812),(836,8633918497494601515146),(838,1053958323832209555),(842,3449191),(843,11585073225236054728730),(844,33853797224871843798024232),(847,1040455773166624934),(848,3416427),(849,3481963),(854,423369154452783121),(856,85771570913305),(858,1099011914909311159),(859,3416435),(860,3449203),(861,34155733486838174024327200),(864,69521315270132644193656966),(866,68010120971497080221745290),(867,127008023109834),(868,36574286111353832382849049),(869,129207382007947),(870,1310747),(871,423372453860212768),(872,8855446083207043825808),(873,27918057534),(874,28186492990),(875,28454928446),(876,34760417753075723381891134),(877,129205167055017),(880,100615851294873),(890,132505379922118),(907,100617126535303),(932,986399381686542483),(941,8265105217604838694970),(964,87971467542667),(994,131953073455153),(995,100949475365906288218857546),(996,127008023109782),(997,13893189833),(999,9150621011627119288416),(1000,9150621011629736509529),(1001,1035930179346415677),(1002,9150666047626010296409),(1003,129206509478033),(1004,3449209),(1005,118211661455507),(1007,1094503917638443206),(1008,8966176068551893532811),(1009,123707340234887),(1010,4021867631414115401768),(1011,27716730942),(1012,10335993889),(1013,8560329705972183711912),(1014,3579091737048506679328),(1016,14698070150),(1017,3099395317540793450536),(1018,4464634535077439062072),(1019,3481959),(1020,34760565381074805980643366),(1021,8670983144970466771151),(1022,13893189703),(1023,128107534688406),(1024,118209782194321),(1025,74962330121229603585056975),(1026,1094495670428688586),(1027,133605428519059),(1028,113813212455110),(1030,954876934080757899),(1031,129205167055014),(1032,1058448729051619463),(1033,91277699689437103546294314),(1034,1094478076094898346),(1035,1441214006924009504),(1036,8855419025868775497821),(1037,28723363902),(1038,1080949679992578107),(1039,103370832354893808502767703),(1040,1878064824006098994),(1041,1310867),(1042,133603280773267),(1043,10738671751),(1044,12483739711),(1045,8929206034605582499975),(1046,120960977617043),(1047,1040440377856114857),(1048,8356652372349728772538716555444256),(1049,1044962120431952007),(1050,1094477525801844870),(1051,1843312),(1052,123708951281809),(1053,15100723345),(1054,1396182408629731366),(1055,136355885252793),(1057,132502896615594),(1058,120410953146502),(1059,842274847224881318),(1060,1044962122311065775),(1061,14429716633),(1062,1441184870067208224),(1063,3514721),(1064,2892097),(1065,3449143),(1066,240187873930720264126225162266),(1067,1657386792527921199),(1068,84122774159498),(1069,10537361542),(1070,1013431426891784399),(1071,599232500034174211926862971030),(1073,3468267135425726201894),(1074,123709286916303),(1075,120406926311558),(1076,14698111110),(1077,1008919575893114927),(1078,3383607),(1079,36574286084318489246892064),(1080,2629943),(1082,3449175),(1083,133605831123122),(1084,96768768712843),(1085,1040432131183337622),(1086,2892119),(1087,1117015865104793657),(1088,12550668427),(1089,213310893555784),(1090,87971467567251),(1091,103366643826827),(1092,240188780772721977534689181728),(1093,14698373270),(1094,11437499272096421175334),(1095,842269349062525062),(1096,11409866798),(1097,102814740201606),(1098,12550627462),(1099,12550586507),(1100,98416693690502),(1101,14429905056),(1102,1094504467595583658),(1104,118211393020039),(1105,127005875372207),(1106,34760011924705551143452694),(1107,1094503917571162290),(1108,127008023118031),(1110,1085494517078286505),(1112,1044962120432017583),(1113,127005875364010),(1114,13355974791),(1115,8929260079443331440723),(1116,10469482555),(1117,13208413754460270542886),(1118,8634085096041432768608),(1119,120408805294214),(1120,102816149790859),(1121,8670956116774760267930),(1122,8855446081008020537488),(1123,3481969),(1125,4462655056206179551408873255616652),(1126,1080993117078151307),(1127,1080987070167130256),(1128,127007553347719),(1129,14698127510),(1130,11745411121),(1131,6936818045460759527558),(1132,7933032288087505436807),(1133,8486484158686758821927),(1134,87971467542675),(1135,4464580491881910616120),(1136,986402131471908998),(1137,14429642890),(1138,102816753819802),(1139,102816082665617),(1140,14698373280),(1141,8966131047950527881366),(1142,1441255788768591920),(1143,8265082711149895884847),(1144,17833685210871661313736710),(1145,1918659564040838266886),(1147,13872496542762679066649),(1148,1053944579131490442),(1149,1008927826727501980),(1150,136349642858551),(1151,11806425144171730042905),(1152,73148683042805687247913099),(1153,1094492919233421465),(1154,8855495625550381531290),(1155,120960977617083),(1156,936862534497353867),(1157,132505379938511),(1158,10738671754),(1159,14429667475),(1160,1261591),(1161,12282183827),(1162,13208332681418425950255),(1164,129207784136843),(1166,129207314800838),(1167,1053962723153674387),(1168,702645114417455128),(1169,11806461176817576706080),(1170,13872496541113814548536),(1171,129205167063215),(1172,14698569875),(1173,96768768606347),(1174,34154183771167204275593238),(1175,990912328639144083),(1176,842270998598623371),(1177,12685009069),(1178,11745444009),(1180,13355960682153647882282),(1181,3948026603128125538351),(1182,8523382168583801094294),(1184,9150566928848098377817),(1185,118211393167510),(1186,1058466323049865370),(1188,131951059410991),(1189,11208441991),(1190,1080947483117223969),(1191,133605160050835),(1192,1117027410178801816),(1193,1094495120404332698),(1194,1058469622188712090),(1195,123709890977992),(1197,118211594215559),(1198,121510599155912),(1199,96768768565387),(1201,15101304986),(1203,1080963428250878096),(1207,136351858401432),(1209,15101206682),(1210,114363102093451),(1212,31435871654542306642878486),(1213,1013424829016621195),(1214,129204361674891),(1215,1035929630799093894),(1216,111829881547431942942285874),(1217,8486326530506415587462),(1218,136355885252797),(1222,1094477526070509718),(1223,1040455769877831815),(1224,1094477526070542490),(1227,15100756113),(1228,106389641527148872540094481),(1229,1094495120471548054),(1230,10738704523),(1231,1094498968963555482),(1234,118211594494102),(1236,118209782145162),(1238,120410617782426),(1239,1094498968359362743),(1240,3579091739248066805792),(1241,3468402267056396288026),(1242,3948017612972844769342),(1243,27506161805062804009533446),(1244,127007620407462),(1245,8634067138824709456076),(1246,120409141239986),(1247,963870386017198219),(1248,927843787483856943),(1249,10268885137),(1250,12550668445),(1251,14698152093),(1252,14429659281),(1253,1085494518957400233),(1254,828762947891437703),(1255,75264598406562216347639958),(1256,100616656593031),(1257,1121524415756566696),(1258,8966176068551625236614),(1259,56221766037669437796352171),(1260,68009973379530091767414918),(1261,1058459725509836934),(1262,1261601),(1263,3468267139824309649430),(1264,36573474423075646063656985),(1265,118761685926023),(1266,3579091739248066805785),(1267,13355925639),(1269,8486475169637500305608),(1270,109413756493959),(1271,13577312604388260962351),(1272,8486331036855090659496),(1273,423370803787333661),(1274,1080993118353580239),(1275,13208413754460270772294),(1276,824256049930616982),(1277,4442347877522810263375779480207382),(1279,896316943107408007),(1280,1121523315976364201),(1281,1121529913046130869),(1282,73450914556265487358607560),(1283,1040455772629491847),(1284,423371354281426970),(1285,8966135536155247419546),(1286,129206576603275),(1288,1058469621718966472),(1289,1080992019110232231),(1290,6862999539571422969994),(1291,1058466873409683661),(1292,1117026313418997970),(1293,986403780672577675),(1294,8707921672962785788108),(1295,12282232985),(1297,98416425255046),(1298,1040450275608510671),(1299,7969961829223145488518),(1300,113813010702471),(1301,71031291808897980798419078),(1302,12282159242),(1303,544987235649716256),(1304,9003105606939157643476),(1305,12282183818),(1306,14429716615),(1308,981886983818403975),(1309,133603012305043),(1310,100615380738099),(1312,1040449725516931207),(1313,1950092727538876448),(1314,1080993118353596618),(1315,8966198612941531087050),(1316,8855495625552529318092),(1318,1310743),(1319,12282232967),(1320,120960977551547),(1321,15101255833),(1323,118761685926041),(1324,10738647067),(1325,34760565381074806249078826),(1326,11806353090426855424025),(1327,8929264565456276480169),(1328,1121523315976626377),(1329,118211191816345),(1330,824258249557745814),(1331,9150679564477508780242),(1332,1094504467595583690),(1333,1040450275608436886),(1334,972895730301067417),(1335,12322848430735546228806),(1336,1012735900909727103666564030482),(1338,116008611299462),(1339,1085496717980950733),(1341,828762948495360138),(1342,36573585135081778856820761),(1344,127008761258150),(1345,1040450275608019079),(1346,73146911988722182323912850),(1347,8929066404872709161106),(1348,1855517135095595040),(1349,842273746773524627),(1350,101167351947411),(1353,1094478076094898315),(1354,599233709255209296722970951818),(1355,1094477526137757862),(1356,120406926368919),(1357,14698152089),(1358,8929061901822569136274),(1359,1089998115900416135),(1360,224857711607857),(1361,136903762043084),(1362,1121523315976560841),(1364,1228833),(1365,1845914700889494800027449255190534),(1366,8966176069101918019757),(1368,1950162546661457952),(1369,986403230916870298),(1370,1094478076094898330),(1371,1121529911972421813),(1373,1040450825364340943),(1374,129207314809039),(1375,1044962122311327951),(1376,1058462474557808840),(1377,767558189680284468151704805398),(1378,12282175633),(1379,127006881923177),(1380,1094493471136735379),(1381,1121529913046376658),(1382,1121529913046393045),(1385,13624410251),(1386,113812742340747),(1387,8966203114341128659151),(1388,132505581248713),(1389,10268844167),(1390,101167352135833),(1391,1094477525197996179),(1392,132505044304017),(1393,1099011915513651410),(1394,1089992620221554834),(1395,10537353369),(1396,1040455772629557383),(1397,1044962121035858055),(1398,1044962121035997319),(1399,1089990971155439762),(1400,8486511180284925698087),(1401,9150666051479267909830),(1402,130306356682952),(1404,12618090910408166268950),(1405,12618090910408166268998),(1407,12765583798204147130397),(1408,74962367014719950362837190),(1409,9150688574425945243852),(1410,116009685147786),(1411,8375664079363223412871),(1412,103916131229846),(1413,14429667463),(1414,1058472920723611783),(1415,100615649960081),(1416,32038674276311596202786826),(1417,102816082641050),(1419,6936818045462168944774),(1420,1094503917571096746),(1421,11812593707),(1422,132503433502889),(1423,10738548870),(1425,118211392749703),(1426,14430101639),(1427,931000429492393648415188647990),(1428,1058448728715903115),(1429,213308745850927),(1430,851283146058317978),(1431,102816485294234),(1432,29319808829438023770046493),(1433,133605831155925),(1434,132502896590993),(1435,1058449279075868826),(1437,1094503917571219669),(1438,14698094739),(1439,1085481321395085451),(1440,1035927981598785670),(1441,8671005642625087791238),(1442,109413152407687),(1443,120960977551507),(1444,132502896558225),(1445,1085494518957334697),(1446,15100780698),(1447,15101026461),(1448,1544801199621603384),(1449,1053962173465280650),(1450,71032730812578762820239498),(1451,71032730812578761746538634),(1452,1094478076094660755),(1453,36574175471422334782791712),(1454,14630510679),(1455,1121529913046163637),(1456,927841588460568623),(1457,846779546028318867),(1458,1085481323207401670),(1459,1121523865061097589),(1460,972895730300936330),(1462,70428415458710187276583046),(1463,101167352111242),(1464,12349530259),(1465,103915862720668),(1466,103915862761628),(1467,6899906535768877908119),(1468,11806461176816637050897),(1471,118207634620554),(1472,120410416431258),(1473,1008923428546551952),(1474,8043618173639455817866),(1475,8966135548799832473746),(1476,1121496924475826326),(1478,1053944579131490459),(1479,1013423726417633419),(1480,1053962173465305226),(1483,1035947225669755014),(1484,8486470663288824971398),(1486,1094498968963571890),(1488,1094498966815842487),(1489,73450582456316567458594962),(1490,8929066404873044705419),(1491,1094495120403939478),(1492,123708951314577),(1493,11745443889),(1494,11806704430571552440352),(1495,8633913996643820191879),(1496,1040432681274695830),(1497,120410416038027),(1498,6899906536318566621334),(1499,6899906538517589876886),(1500,129207784546474),(1501,1080977169931173935),(1502,1657386792259280913),(1503,1085496717980573866),(1504,1121530461661241528),(1505,120409074057386),(1506,120407261913235),(1507,12322906976431257542726),(1508,103366643761291),(1509,118208238690451),(1510,73450730012249808406995078),(1511,9150679559526753444023),(1512,12416573609),(1513,12550611091),(1514,824250001677009043),(1515,12282183766),(1516,14429921343),(1517,56524034363530048621920394),(1518,102816082665626),(1520,8523328107792261324935),(1521,8523413693231168536710),(1522,1094503917571063974),(1523,1094503917638443174),(1524,102816753819818),(1525,101716571013289),(1526,127008760971335),(1527,8634062630277010899082),(1528,118207835881606),(1529,995415378779332754),(1530,837765749569536138),(1531,1491007),(1532,1080977169931051089),(1533,85768417288283),(1534,1008891537675518010),(1535,15100747926),(1536,968374537145409671),(1537,1425471),(1538,4543804501660713809402361021595788),(1539,120409141239978),(1540,98416626581638),(1541,119857237205085),(1542,69517699212831160720064556),(1543,12987016787981905813536),(1544,9664323631),(1545,129207784300683),(1546,96768768680071),(1547,127005338452103),(1548,11208491143),(1549,1058470170803527855),(1550,1058448728514551943),(1551,123159933321309),(1552,127005405601927),(1553,1085466478122492072),(1554,132503232192687),(1555,1085496717980590253),(1556,129758144512139),(1557,11437499272096421175318),(1558,13577348635934797389872),(1559,13577348635934797389871),(1560,12765628834750780792858),(1563,1094503917571219657),(1564,1121523315976298665),(1565,614090803558139179633424580776),(1566,5030631863957386563715866889134251),(1567,127008761045161),(1568,65894353330339971014918343),(1569,1058466322579603590),(1570,9150679559526484951190),(1571,56221839824645732097507474),(1572,8892398125847945208020),(1573,1837532977048485940),(1574,436900844592824345),(1575,9150548933144977547322),(1576,1094495120471548039),(1577,1117024664621293736),(1578,1117015863091470423),(1579,1117015867252736089),(1580,100616455323795),(1581,128648968003659),(1582,7896134288640320413774),(1583,8634085150470546735193),(1584,1094503367748239538),(1585,1040450275608486038),(1587,15100993689),(1588,129204428857517),(1589,129204428857483),(1590,15637799081),(1592,255044967790932804960025493521),(1593,12550586502),(1594,6936818041062713122950),(1595,1008921775722152029),(1596,1117026313418735794),(1597,73146875099735434166681735),(1598,120410617364573),(1599,13208386729564038815782),(1600,981886983818363015),(1601,129207314800794),(1603,113259362132049),(1604,7600761199081552486428),(1605,824257699667894444),(1606,108202698242195238399959087),(1609,126457662332999),(1610,11806461172968749006865),(1611,100616052646035),(1612,133602945056915),(1614,70730646931632093517660294),(1615,8486466158037581258886),(1616,9150666051479267508390),(1617,279805582297415733729370046486),(1618,136354877808745),(1619,8486326528306452783238),(1620,11806425148020893278240),(1621,100616052621465),(1622,14462490573459618586630),(1623,8265069165717538734161),(1624,1080993118353195178),(1625,828762948696924295),(1626,1058472370632253579),(1627,846818694760842776950768074774),(1628,846824135148410040490903928854),(1629,13355924648408021327914),(1630,10537345171),(1631,132503701938349),(1632,1058442681200779430),(1633,968375087236792473),(1634,842273747646120104),(1635,134706416476340),(1636,1058466323049701515),(1638,6899906535768945041562),(1640,842270998262898835),(1641,1094477526137757831),(1642,6899911046515666509959),(1644,792729751819272330),(1645,103367622207080622914215958),(1646,1080993118353236138),(1647,599229175598801197092744413318),(1648,120410617364555),(1650,1040432681274720431),(1651,120406858768467),(1652,114363102224523),(1653,8523238036351483216022),(1654,1040449723772100783),(1657,842274846889312426),(1658,1094495120404078731),(1659,968390482077540556),(1660,8486430115490425069607),(1661,8265123242997524987979),(1662,9150620988537844391975),(1663,10336018567),(1665,12282183815),(1666,6899911046515666370695),(1667,1099011912090706067),(1668,1062225701984066208323351543830),(1669,10738671763),(1670,1099011913835569335),(1671,11806461196059500052505),(1672,6126025544605040431963892701560870),(1673,1094498968963342483),(1675,6863017558368784269427),(1676,10847144907794660253719),(1677,9150666051479267565734),(1679,1914089222441812010),(1680,1058470170803527819),(1681,120410483581067),(1682,842273747377643670),(1683,9187573052624927580329),(1684,8634058125025498710151),(1685,70730646931628243549544618),(1686,8966135553199758000274),(1688,127005405601961),(1689,162181455118376),(1690,15100780694),(1691,1855517135364096048),(1692,7504788693721075031186426613301288),(1693,91276187042908412123127846),(1694,12282175521),(1695,8670987648569691422859),(1699,1094498968963309715),(1700,8929061902373466005673),(1701,1116992773615460380),(1702,4464621024276342235168),(1703,842272098311438490),(1704,11812519982),(1706,96218878656657),(1707,108202661326189092844003375),(1708,8486150848334338334799),(1709,871584749912597875665628561425),(1710,1121523314097201318),(1713,8043428987816060264527),(1715,100617059377297),(1716,4169387533112218869792),(1717,1040455772226789511),(1718,1116992772810154000),(1719,1062978719373934731),(1721,1837521980522823709),(1723,11806997105173300895776),(1724,1062978719843836077),(1725,986391133134340230),(1726,134702188298408),(1727,1040432681274572938),(1728,4243174508307478405146),(1729,85771571437601),(1730,8634098644228005576842),(1731,13872496536165609562167),(1732,103916399558813),(1733,13825605679),(1734,1117005969499996217),(1735,16643465271),(1736,702640712008982556),(1737,1842003587367272488),(1738,111829881506892948957519927),(1739,3579091722753446117405),(1740,108203104088588605979025455),(1742,1035907085978165295),(1743,9150639005135377129515),(1744,614090803558139169737283010694),(1745,8855473044873370263623),(1746,9150422813660022513722),(1747,1094503917571096749),(1748,136349643186265),(1749,871584748658467005220858347552),(1750,117657945514073),(1751,8486186877131357364311),(1752,69521167673662056447795350),(1753,34155733495850322625019936),(1755,9150666052577504313512),(1756,9150666047630171045977),(1757,128655343083563),(1758,1035937327380496551),(1759,71032730817082911062605962),(1761,8855401009271242760281),(1762,7896044216647773003834),(1763,1040432681274458250),(1764,8486466158036507517062),(1765,1094495120403906699),(1766,9150593984536695742522),(1768,1117005966950203439),(1769,10537279627),(1770,86321461862534),(1771,284758551601751309691830812694),(1772,85768014356507),(1773,6937153602757642903437406078885910),(1774,842273747645841542),(1775,8486466127797655748697),(1778,123159664599129),(1779,79172421296209),(1780,9150593952648576835612),(1781,601709891971112877298493800648),(1782,9150566911255912357917),(1783,299616854830509825973505589292),(1784,842272098110234792),(1785,111612242813067),(1787,1094492919300546707),(1788,36574175471422334178689049),(1789,837753100084658209),(1791,73450729886136376067539078),(1793,824245053807550609),(1796,8929174493463661822102),(1798,16644964449),(1801,6899906538516784537739),(1803,1058470171944280203),(1804,842273747041992851)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d7450883fd0ff5 0xf5404480cd0f1a 0x3360a6801d0392 0x46436384ef1231) (w 0x7426e808906fe 0x13741678b1f029a 0x1e340a6801d09b2 0xbb606681c916ba)) (q (w 0x12745a38b0d0011 0xdec52484ef12ae 0xf3c04480cd05da 0x740e483d507b6) (w 0xb3c00440cd829a 0x53400e83a109b2 0x1e340e480cd1102 0x2aca167cb5d0932))) (q (q (w 0x33416780f306f6 0x53400e81c907aa 0x1e3423b80cd8112 0xbb64138008859f) (w 0xdec42e849d168e 0x4dc0e482cf16ba 0x2240a6801d019a 0x2263588920803b)) (q (w 0x33638081210e35 0x1bc20a6cdd90f35 0x1b3461841c9825a 0x1c1c0908720859f) (w 0xe16095870c86a7 0x1e7a1cbc12f1095 0x4a437641c98392 0x330a073c0e70e12)))) (q (q (q (w 0xa743ab439d8572 0xf8e2ee87c087ab 0xffe3b783bb0f29 0x1e7a233c5111779) (w 0x2bfc38e4385870a 0x82c182446f8ede 0x120e0ea830a88ef 0x125e08c88811125)) (q (w 0x1b8a24cc2fb1951 0x37c225ac6ef02a6 0x272437244c3848e 0xb7c26182dc898b) (w 0x134641a86888987 0x357226ac21f1a61 0x5bc28644d982c6 0x38458544df866e))) (q (q (w 0x146e08481188a13 0x14763d581530ea5 0x743d28d4d0f41 0x175e00e89b28aab) (w 0x133a21ec01d0879 0x7426544cf803a 0x123e00e848e8997 0x122a246c01d0919)) (q (w 0x74266448b803a 0x110e00e8442899b 0x1102222c01d0889 0x742494441803a) (w 0x10fe00e843e8927 0xea22f9c01d1061 0x744d843a9803a 0x191600e88888c13))))) (q (q (q (q (w 0x277a349c01d1331 0x744f046b1803a 0x1c8600e87e68d67 0x1762397c01d0fe9) (w 0x7436a45d9803a 0x1b4e00e86d28dab 0x1b5a3a0c01d1035 0x7436446d7803a)) (q (w 0x1f0e00e8a708d93 0x29ba168c01d05a1 0x741b747cd803a 0x17e600e85f886df) (w 0x523eec01d14f9 0x743f64015803a 0x1fb600e87f88fcf 0x27922c4c01d0b11))) (q (q (w 0x7462647ef803a 0x1fe600e89f28feb 0x13fa30dc01d0c35 0x7451744ff803a) (w 0x202e00e893a8ff7 0x296a367c01d0d9d 0x74431481b803a 0x210600e8a089063)) (q (w 0x353242ec01d1b2d 0x746b44861803a 0x21ce00e8d8090c7 0x36aa444c01d1bb5) (w 0x7446f489f803a 0x17600e805c9157 0x199a356c01d0d59 0x746d94667803a)))) (q (q (q (w 0x159e00e8566915f 0x962464c01d13f5 0x740864259803a 0x43633f8740803b) (w 0x110a46fc1fd0e85 0x16bc0a348f58cee 0x15c450e49179462 0x76429043e187c2)) (q (w 0x1a2a2b8c56f0ada 0x11ac32d491b9562 0x2144267446588ca 0x80c451874290a3) (w 0x15b2490c3090932 0x1a0c35784cd072a 0x12a426643958782 0x9ac66343b7876e))) (q (q (w 0x9ae2ea828f089e 0x14ca49bc1bf1165 0x3a466647ff8ffe 0x24ee0c68d4881d3) (w 0x2e620bdc17b03e9 0xafa340c0050d02 0x4c408b493f90a2 0x6942ab494781c2)) (q (w 0x14860c1852092af 0x45a0bdc17b02b9 0xc6c22141038206 0x25860778b2892b3) (w 0x34da4b2c7210c85 0xeec42849698e42 0x25b61d8838292d7 0x218a4b8c1430a6d)))))) (q (q (q (q (q (w 0x694168486385f6 0x261e1258cd092ef 0x262607a807d17dd 0xa44147816b1bb9) (w 0x264e33784429317 0x51a4cac1bd1681 0x6ec49a899997ba 0x268e0b6850c9343)) (q (w 0x32824d3c16f18e5 0x26ae2838c6d0af6 0x24124d8c06307d1 0x7f22aec5490aba) (w 0xfc42eb49b396ea 0x27861f8849293bf 0x27960e38003193d 0x2a224f4c29d0e99))) (q (q (w 0x22943ae49f38e42 0xfc422247678ece 0x1d7c331872293f7 0x282609486ac93fb) (w 0x1b5a507c1bd1759 0x85c2b64a11918e 0x27cc46385bc9443 0x85c3fd45bd8dae)) (q (w 0x6d60da8d54945f 0x1762410c8210da5 0x22040044a319486 0x28fe35186d6946f) (w 0x28da521c1e5124d 0x29265e9813515b6 0x1332525c08304a9 0x96c2f44a558796)))) (q (q (q (w 0x296e1dd84ce8bd3 0x1d0234cc1810d31 0xd8c2494a6f8cd6 0x1d2c3a3875107e2) (w 0xdae1c4836a94e3 0x196a539c3b50c35 0x1d5253cc45708b6 0x7c5114a7d964e)) (q (w 0x133a53fc80f0726 0x21f457c4a8988be 0x1b3a547c45f099e 0x1d02548c12505d6) (w 0x2a9e19088f591ea 0x1f9a557c92917dd 0xf1c4414ab185ee 0x38343d043c38786))) (q (q (w 0x2c1427689ae9567 0x6ec0de8a9702da 0x2b3e33b87409573 0x14fa124c2490f7d) (w 0xa7c3b44a3f947e 0x2bde14a89f295a3 0x2a164b081c11509 0x153a57ec23505a1)) (q (w 0x34fa586c37f037e 0x1c6044b1586f6 0x3d43468bee9643 0x21f4267468d800e) (w 0x342594c441164f 0x21446874b398056 0x2d1e0e08bc890a3 0x3ac5aec35b0239))))) (q (q (q (q (w 0x25e6288897896d7 0xa025bdc4cd0f1d 0x82c6a84b7d853a 0x23ec2514b8b8406) (w 0x308c0fd48fb8942 0x1db25c9c23f03f2 0x1de43ba87731302 0x22f43ce47798ede)) (q (w 0x2e5622f86dc917b 0x21d43048ce70881 0x36b43f34b9b8daa 0x1e6c6d68af8973f) (w 0x2f2605a8ddc975b 0x1cd24fdc32113f5 0x1ccc39d87391bae 0x22dc22047338e7e))) (q (q (w 0x110c3c64735954e 0x177465c473b8636 0x1cec1d883b50fce 0x47c17d86d510ea) (w 0x2e439980ef0232 0x2541448bc90c22 0x1d0239dc227049a 0x36b43d3473f85f6)) (q (w 0x2f766e187a0916f 0x2e405385dd116d 0x12409e473b8e76 0x2dd416f40498096) (w 0xbc08c813d00ce 0x3332017c0ef0006 0xeac01781b701de 0x6dc2ee8049008e)))) (q (q (q (w 0x14342838a01028e 0xa2411f81190e76 0x13c45e480ef014e 0x1cd43c6402f849a) (w 0x1b5433b86b90ef2 0x22dc39982fb0e7e 0xc04a84f117c6 0x2f2401780a70172)) (q (w 0x1844113824d0512 0x1b3a017cbc90512 0x1cf44a687c505f6 0xbe2ee802e8093) (w 0xb9407789dd10c5 0x2be2025c743168e 0x12433b899717ba 0x1e5439e87870e7e))) (q (q (w 0xb94077804b0f72 0x934017897d168e 0x2e42ed8289012a 0x1dda017cbc9014e) (w 0x218c3d58bdd154e 0xbec2ee878d17c6 0x13c40538289012a 0x47c0018cdf05ca)) (q (w 0x24042ed832f0232 0x3bc05c824d005e 0x117c65140499792 0x1cf437e87310e72) (w 0x1e341008be30e6e 0xcbc08f80490bba 0x337c27882d30232 0x29c077802f1202))))))) (q (q (q (q (q (q (w 0xa2404a824d0172 0xbe2ed8bc90006 0x1ef2024c4ab0c35 0x32bc3d0404b8416) (w 0x186c3d342d397f2 0x3dc0728c1e8757 0x1036206869e81cb 0x1e522a4c1bd0a91)) (q (w 0xeec62e44bb8976 0xd1429046fd97ba 0x61c47281468e63 0x1cd604c84428e67) (w 0x230466c473788be 0xb6449982248e73 0x1cf6692880e8e77 0x2e451689371969))) (q (q (w 0x1fc0cb8c9c8ef3 0x28b408e800901da 0x8940c68cb2916f 0x7fc47c81b105ae) (w 0x28b408e816b0402 0x22dc03f887a9203 0x28b408e89010012 0x24d4144873a916f)) (q (w 0x1ce407781bb0c22 0x1ce62ef8007112e 0x1dac39e85df116d 0x47408d8b8f05ee) (w 0x28b439c82848e77 0x1ce66018bf70e76 0x2fdc51680ef1c25 0x1cee17b876b1806)))) (q (q (q (w 0xa4c0c68265028d 0x5ac39ec1ff17ea 0x37c06e8b6f0012 0xc6e448b7823a) (w 0x31c5b78bb11203 0x46c08e88b7027a 0x11fc1e88e0c916f 0x123c1f5844f08fa)) (q (w 0xed426686830cf6 0x25d43ae8485027a 0x2c8c5b7886901be 0xbdc3af88b717b2) (w 0x46c08f811d01aa 0x31c16b8cb288fb 0x2409e816b0402 0x11f444b80eb01c2))) (q (q (w 0x2fdc39d811d0236 0x3722063c7391806 0x7fa23ec0411166 0x22cc0b68ce900c6) (w 0x31dc1f98766891f 0xbdc50185d50f1a 0x1e843e7867487e7 0x315c00e87810f3a)) (q (w 0xc54205814707e6 0xec4320831b172e 0x86c0318149050e 0x7f41008b6d166a) (w 0x178c1ae804506fa 0x4644cb848f09da 0x28b43bc8dd308fa 0x2d405780b9014e))))) (q (q (q (q (w 0x25d21f9cd67012a 0x3712247c95f00c6 0x1d7403f8855032e 0x244348bfd0e36) (w 0x35417b816b18e6 0x1ce65ea80088ceb 0x2ed44f2837b01f1 0x19d439c80050402)) (q (w 0x47408d811f06ba 0xd7433a87390666 0x3e608e811b023e 0x3e4468889910f5) (w 0x86c03183af0762 0x123c09889c31076 0x3e61f9811d0236 0x1fc1ae81970bc5))) (q (q (w 0x5b40b580090cea 0x4c424780f903fe 0x20ec4e1811b023e 0x300c06383f3023a) (w 0x3ac5ed40c797ee 0x300c5fb82f70eb2 0x1d6444b811d018e 0x1d6207cc2f7018e)) (q (w 0x2bc00482f70c22 0x300c5fb80f9016a 0x3bc0dd8b77018e 0x3e405a80af0012) (w 0x300c5fb80c70eb2 0x20241d940c785ee 0xec20cbc31901f3 0x140450943339b7a)))) (q (q (q (w 0x19d6017829087e7 0xad40a389311305 0x1c4c4818cc3015a 0x2b240048ad700ba) (w 0x11743e04739849a 0x176c22a87390f1a 0xad407383508e73 0x2a5c1338095028e)) (q (w 0xc6c281878d131a 0x242c1d986c710ee 0x77402283b507be 0xd46549824d19d2) (w 0x140c4c680950991 0xecc43b878d0636 0x10c1da890b0d8e 0xd44171897501ca))) (q (q (w 0x2cc22940e5849a 0x244a1a8c331080e 0x1ce407280091126 0x3963d385db003a) (w 0x242417283b510a1 0x11b4095824d1526 0x341c39982928993 0x21bc2d08739897e)) (q (w 0x264455a81dd05ca 0xab426480091126 0x1326095824d08da 0x26440ee824d0e71) (w 0x13243e04739956a 0x3963d380e50bb6 0x132668680810e71 0xcd4285857911a1)))))) (q (q (q (q (q (w 0x47c527473982e2 0x8c010898c8e77 0x133c48d88148ebb 0xecc1da85450ecf) (w 0x2ac05d8c570762 0x20263ae8cd3052a 0x1e342a2845d0ecd 0xccc59183b3076a)) (q (w 0x2024149816502d6 0xa5412687c10e76 0x10e439c84ed19a6 0x1d9e072875d0bb6) (w 0x1c8440a864311d9 0x1d0c1d988ef0a8a 0xa540b2816b0666 0x20263ae84ed19a6))) (q (q (w 0x1d9c40480b51319 0x1df407284390e72 0x39606385df0bb6 0x10e666984ed1741) (w 0x19ec427848d16f5 0x35dc1f586430c96 0x172408d8d0d023e 0x51c17885e1183e)) (q (w 0x20541718be901aa 0x59466982950a8a 0x24741ae816b0e86 0x2e843ae824d0526) (w 0xccc1d98439076a 0xa4c0b2816b02e2 0x1d74669824d016a 0xec426e8a4e8873)))) (q (q (q (w 0x1df421c875d091b 0xd6a072c0e5018e 0x1d0a21cc98703ba 0xd6c00447679756) (w 0xa541728a309013 0xb544ee8a971526 0x3bc17148519526 0x1332428c24d10a2)) (q (w 0x112c4d748559032 0x21be1d985e309da 0x59c2818a0b028d 0x77402283b310de) (w 0x214407789910fc2 0x77439947e19526 0x24c44bf41dd9322 0xecc5d08503028e))) (q (q (w 0x61c13681dd0086 0x2a4c3f08293051e 0x140c26b426d849a 0x16444998dff114e) (w 0x3d40c3826f028e 0x20fc18b829303ba 0xa3c00484c90b92 0x2d4a26bc26d049a)) (q (w 0x2ab407a8dff0a06 0x51c26b8ab516c6 0x9b400484c904de 0x934149828f030e) (w 0x135e126828f1742 0x26bc5d08b05152d 0x20fe2a285e28fc3 0x2a5c55c8167038a))))) (q (q (q (q (w 0x10e40a389871352 0x1f8400484c904e6 0x214613684d71012 0x211c0e284eb107d) (w 0x10e41398851050e 0x26a400484c9130e 0x9b426b88090fc2 0x39606380e50efa)) (q (w 0xa3c14981dd1569 0x120459c41dd849a 0x884698426d8572 0x13260798d028873) (w 0x133a26bc45d0995 0x19d414647e188ba 0x20fe0b282b70ceb 0x12fa404ca931011))) (q (q (w 0x6e45df44bf800e 0x21be06e8e0290a3 0x210a360c0050d81 0xbf440948438366) (w 0xde631783789027 0x198a317c0071311 0xbec0c4466385ee 0x224e52185488313)) (q (w 0x329a42ec2f710b9 0xbdc5484899800a 0x187e17d861e916f 0x2682215c0ef0855) (w 0x1c54248ed81de 0x246e17d8d769213 0x962498c1d112ad 0x16dc02e4259824e)))) (q (q (q (w 0x11f6001847c80bb 0x1a021f0c3db07c1 0x2ac13640b38166 0x15760de855c84db) (w 0x462340c47f18a1 0x270c3724937826e 0xc2c40b876692af 0x30840c88db692ff)) (q (w 0x242419c3351066 0x81434c4091820a 0x1f2c57a83ae820b 0x261e06b87228f97) (w 0x1f9a1a7c34f07e5 0x36b426743f3990e 0x37ec3af4989886a 0x26a62b08a1c9343))) (q (q (w 0x1f0438a88f70ead 0xab43b44a018f4e 0x6144fc4a438e02 0x2a1662d879a93f3) (w 0x1d12548c2170b79 0xa7c3dd4ab595a2 0x22bc3dd4ab98ea6 0x2b5e10b86ce95a3)) (q (w 0x10f257ac8b90ed5 0x18b42664b398642 0x2d8e0988a4e8c5b 0x128a5b6c3bb0ef9) (w 0x153a572c4a115ca 0x33a20f0c54703c2 0x3ac32c454787b6 0x368c3bb4659901e)))))))) (q (q (q (q (q (q (q (w 0x1c8c09286ec96eb 0x2d043a141259b06 0x2dee1dd876496ef 0x100c4f183810c71) (w 0x2440694639900a 0x9b405582b90056 0xea41c5836e8057 0x9b63e286ce8123)) (q (w 0xb2c01c81cd0359 0x2e414741ad859a 0xd0c08041cd852a 0x2a4c0e288148203) (w 0x86c10f81468687 0x201631985d88437 0x31825c7c0950d61 0xd46127840706a2))) (q (q (w 0x29f22fac5f50d2d 0x248c3da4a7d884e 0x43461847518ea2 0xc8427189f6821b) (w 0x2e5e175871c9247 0x1c1a5d0c1a51081 0x26043d54bab853a 0x1e1c3dc87950f66)) (q (w 0x2f26105856c976b 0x1e4c3bf89230f21 0x77c40a4bd58f32 0x2b443d241df83ce) (w 0xbac42041e78ef6 0x4b437b481581ae 0x145e64ad18f4a 0x322425583d6979b)))) (q (q (q (w 0x1bea1ebc6090fce 0x34ec2f34bd9855a 0x2f6e14b829b1656 0x1102119c09b0465) (w 0x2b0e337886d1586 0xe261c483910a75 0x113a29dc4eb0b39 0x289a23ac3f908ea)) (q (w 0x289e1fc88771666 0x297638988fd14b9 0x1bee37d81270e11 0x1bec09581210e45) (w 0x2cce22e87e68df7 0x4725efc1a51025 0x27c20e4c2392ea 0x270c08c8b35104e))) (q (q (w 0x22ac21d8280883b 0x13e427486910532 0x176431986d70fee 0xf741ed89488533) (w 0x273615c89cc89f3 0x2cd628285cd15e5 0x2cee59d8c370631 0x30ce06a822712ed)) (q (w 0x392508ca110add 0x8fc1604c35874a 0xa4c14880290326 0x36e43f34193804a) (w 0x10cc2ea4c378f42 0x2ac01482b901a2 0x1c5e38b87428867 0x1302626c5cf0ce9))))) (q (q (q (q (w 0x1e543dd809508c6 0x33ac38782270f72 0x6544e8882f1422 0x15e462989490282) (w 0x5c4626850f076a 0x20443a1878d11a2 0x2bb457484e109e2 0xe9407280c7066a)) (q (w 0xcac29a44c18992 0x13040ca85cf0a62 0x14bc41f85328657 0x14c64f0879a8a5f) (w 0xec41aa85790a5d 0xcae260832b13da 0x233c11f85b30ba9 0x20fc2ee89f1118a))) (q (q (w 0x27b41d883a501ca 0x14bc24685e08a5f 0x3e41c388110656 0xc4f683b30992) (w 0x664662448d8982 0x341466a8019051a 0xe1c246857f10a2 0x27b407c83b10766)) (q (w 0x130427784c90006 0x6619583a501ca 0x211c5a9823f13fd 0x666001816b1022) (w 0x1cec11fc6ad0df1 0x6414a81990e86 0x3544f040198992 0x6662a782df06ba)))) (q (q (q (w 0xcae3a087e71a11 0x1e82246c7c513e5 0x1c22260c7a516b6 0x30dc3ce87a51bf2) (w 0xf7439d8c570fce 0x1d0c00c83b507be 0x1302297c3a5018e 0x13063d28709055a)) (q (w 0x1ee40e9841f1bdd 0x37e468789f30b86 0x176432682ad0b8a 0x18241c787210d86) (w 0x2d8c39545338fce 0x14cc3cc85358956 0x31c26486090032 0x195412f4533874a))) (q (q (w 0x218c6178567078a 0x1c1c389870f094e 0x1f9c304838f0a66 0x31c39086af0982) (w 0x315c39d84c9074a 0x1c2c156856684bf 0x97c3d787ab0f3a 0xe94063873b18ae)) (q (w 0x30d43a180190fc6 0xe3c25383cc84bf 0x2bec3f38609063e 0x1cec2ef8c570e12) (w 0x1c2c388873f0cee 0xe9406387070e0a 0x158c264801900b6 0x31c567881e863f)))))) (q (q (q (q (q (w 0x98428b43cd874a 0x22ac25484a703a6 0x182451889f30e5e 0x31c1e687ad0f46) (w 0x1fca1e6c2ad074a 0xe3c0e982070b4a 0x1cbc455841f068a 0x18243f38a3113e6)) (q (w 0x1e32260c7970f1e 0x1cec62b84c1079a 0xab426483a5018e 0x14d4304431f863e) (w 0x315c18f87990f4a 0x14bc12f85df0e76 0xe9406387430032 0x6212fcc350992))) (q (q (w 0x97e12f831f95b6 0x1cec62b86370655 0xed41ef83dd18a6 0x2bb41d280c70992) (w 0x5c40c9809517c2 0x234400c825f066a 0x3314146419384be 0x239c39d89f3052a)) (q (w 0x5ac6b381ff0406 0xe9406380190326 0x3314158828a8327 0x1204219425f83b6) (w 0x2f8419980f907b2 0x1d418a89d2851b 0x4ee06980d10276 0x15444c48bc90f41)))) (q (q (q (w 0x1c846bc884f0d5e 0x1cec1da83870e7e 0x176c19980f90766 0x13bc66a878d1072) (w 0xc669867513da 0x64c41f80190992 0xe940638743063e 0x6660dc81988033)) (q (w 0x1ee43c3879505ca 0x89c40b8a31176a 0x193439f867f09de 0x31c36986b70bb2) (w 0x176c3a1824d074a 0x51c14a873b0992 0x64c41f80190566 0x52405a8292863f))) (q (q (w 0x138c2f7869d0a46 0x28c45da87b304b6 0x1adc10386d70fee 0x82c3dc87ab0da6) (w 0x1e1c3ca819913e6 0x19fc172820b0f72 0x13bc39f8a3113e6 0x72c18f85db01ca)) (q (w 0x6414a82b3028e 0x1d0c41f85b70992 0x64c39d83a5018e 0x5c46268aec8033) (w 0x2bda00cc1930032 0x7fc33a82030e76 0x31c0c9801902d6 0xc50a8019874a))))) (q (q (q (q (w 0x63453d419382d6 0x7fc00180050326 0x1453d419382d6 0x64e00181930566) (w 0xa320ccc3730619 0x5c415c80ab0276 0x4ee00d802302ca 0xfa403a802b0dc1)) (q (w 0x27c4134813b119e 0x120406883330bb6 0x3e4002817102ca 0x273400d81930046) (w 0x207200dc2b90156 0x27cc105876516c6 0xae3a1848d1462 0x27b41d883b5173d))) (q (q (w 0x1e9c1d280c70036 0x6c14a802a8037 0x641d280c70326 0xae0028c7a8037) (w 0x1d652786c51a05 0x176c2ee88a10035 0xc5d7401b8e76 0x20403e81dc8157)) (q (w 0x34612689af1a5a 0x4ee00480f51c31 0x59603e80791289 0x7ea0c9c00309a5) (w 0x72e0b581b1043a 0x9a66fb85d11591 0xa361c98b73166d 0x111218fc20b13e5)))) (q (q (q (w 0x1284605432b959e 0x82c46f4333894a 0x50c4b343cd8406 0xbec2de87e687d3) (w 0x278c3c644338416 0x7fc2bd85068983 0x267c50c44d382de 0x263a291c59d0812)) (q (w 0x5bc68d452f803e 0x141c0ca8ca08a67 0x115422e84c0832b 0x14d65c589f28983) (w 0x4722d9c34b0011 0x27ca2dec16b176e 0x25ac40b45cf823e 0x18de4498cb08ba3))) (q (q (w 0x1b16318844b170d 0x31d447681bb1659 0x171e2e38ae28e23 0xc5423983f913d5) (w 0x1e8e06f811c8f2f 0x65a3d6c2170df1 0x28941fc81978662 0x1f166d7879c8f73)) (q (w 0x2f8c01085bd153d 0x76a3f1c16d1346 0x29ec14989f904ca 0x207e0998c969023) (w 0x34b2417c1371955 0x7dc40848518486 0x1e7c086877083ef 0xbdc08f86ce821b))))))) (q (q (q (q (q (q (w 0x35458d82030232 0xb1e3368769058e 0x18da0adc01702b5 0x28b414942f7837a) (w 0x18de05a85bc8527 0x196a336cb151b7d 0x18243f384a70772 0x1d0442783b708ca)) (q (w 0x81c15489f2876f 0xab4236893e8553 0xe443f244658256 0x3bc00187109023) (w 0x231614e8a309127 0x1cd2473c2a30501 0x99443d473588c6 0x259e0538bb0927f))) (q (q (w 0x2d4a024c1270091 0x2e424b5c3b3008a 0xcf619e85e3008a 0x2a2a4c7c3450d31) (w 0xca45b249a382da 0x6440c2850a935f 0xb6c0f18cf2830b 0x7ee0b681fb19ca)) (q (w 0x339445182431849 0x166c2e489508a17 0x8c41f7858e8b93 0x1a9435383590c9e) (w 0x6042b285590b82 0xd0401b801103ae 0x1b5c3fb8c7f1062 0x28fc1c686d30d6e)))) (q (q (q (w 0x29bc5e3423189c6 0xe3602987028683 0x1b721f7c2170ff1 0x2f943df4559842e) (w 0x210418188308acb 0x129c25488828607 0x193e08f8a348b83 0x28d4352cbcb0011)) (q (w 0xf6467b46a79ba6 0x220e08f89c68d6f 0x1d4a451cb9d0f7d 0x2b924a8c70f0132) (w 0x1e623a4c0f30e92 0x11141f8870708c6 0x206425d49cd8886 0x1efa25dc7a112a2))) (q (q (w 0x13842c3859f8b3e 0xe3436e458787d6 0x274635c8d38871b 0x1efa4e9cadf0f7d) (w 0x26145ac49e3979a 0x9442ce859910ee 0x27ae04c8714930b 0x16c653385b115c5)) (q (w 0x5fc11a82970359 0x27b610e8cc0835b 0x27c625a805319f1 0x1efa44ec89d0f7d) (w 0x160c12b44038806 0x90e12187be84af 0x1efa123c2470f7d 0x16643df45af8b5e))))) (q (q (q (q (w 0x165e2cb87be8b33 0x1efa2cdc59b0f7d 0x20d43df44eb89d6 0x13c62c184f0906b) (w 0x1efa2cac5950f7d 0x160c12a45918b22 0xfe61fc87be84ab 0x1efa1fec3fd0f7d)) (q (w 0x160c20844018802 0x102620487be8823 0x1efa203c4070f7d 0x16b43df424d849a) (w 0x94612887be8b5b 0x1efa127c24f0f7d 0x254c3df4825904a 0x13be2c184ee92a7))) (q (q (w 0x1efa4cfc99f0f7d 0x27543df49f99432 0x26364c687be93ab 0x1efa4ffca670f7d) (w 0x28ec3df47df8fbe 0x21de43b87be942b 0x1efa50ccacd0f7d 0x160c54f4a3b94d2)) (q (w 0x29a658087be94cf 0x18fa537cba30f7d 0x160c54e463f8b06 0x291e52387be953b) (w 0x2e9254fcb5f0f7d 0x273c3df4ac98b06 0x2b365ac87be939f 0x1efa56fcbcf0f7d)))) (q (q (q (w 0x28143df4ae398f2 0x2bb666987be940b 0x1efa35ac6b50f7d 0x2adc3df4a97952e) (w 0x2bde5c387be956f 0x1efa580ccf50f7d 0x2ab43df4a0b9416 0x266e4cd87be955b)) (q (w 0x1efa1abc3570f7d 0x344c3df4b15974e 0x12fe25f87be9637 0x1efa501ca030f7d) (w 0x2c643df4b2d9a5a 0x2d6662287be9633 0x1efa5afcd270f7d 0x369c3df49039206))) (q (q (w 0x200e2c1880296cb 0x1efa42fc58310bd 0x372c3df4b739bd6 0x297e2c18a5e970f) (w 0x1efa5c5c5831a91 0x160c33344318862 0x2e466a387be8ccf 0x20aa5cec5831c11)) (q (w 0x23ac3df482b8b06 0xcee2c1833a91d7 0xcba215c5830855 0x16743df432f8b06) (w 0x2a4e54987be8b3b 0x1efa261c4c30f7d 0x253c3df4115822a 0x134626887be929f)))))) (q (q (q (q (q (w 0x1efa403c8070f7d 0x160c49d49919322 0x2a562c18a949277 0x1efa135c58304d5) (w 0x229c3df4917922e 0x2e8e5f387be914f 0x1efa484c5831211 0x7743df40e581ca)) (q (w 0x202640487be83bb 0x2bba543c583150d 0x1a043df4aef8b06 0x10362c1840c8d03) (w 0x1efa3aec75d0f7d 0x160c5724acb9596 0x18e631c87be95cb 0x1efa1a1c3430f7d))) (q (q (w 0x77c3df435186a2 0x214642887be83bf 0x1efa29dc53b0f7d 0x1b143df4b3b9676) (w 0xae2c1802a8d8b 0x1efa3f1c5830fc5 0x289c3df47b98f72 0x11d623a87be944f)) (q (w 0x1efa525c5831495 0x1e5c3df426984d2 0x34606887be8f2f 0x1efa291c5230f7d) (w 0x32643df45c78b8e 0x142e28587be974b 0x1d222e4c5c90f7d 0x26143df45838b06)))) (q (q (q (w 0x16c62d887be8e93 0x2ef23dfc81d0ec9 0xfac2eb481d8f9e 0x186c22a83ff089e) (w 0x16f24c2c7a70c12 0x23644c24ba7816e 0x2fdc08f822500be 0x17c0c7898480bf)) (q (w 0x35410081ff0362 0x176c05b811b023e 0x2fdc2ee8509183e 0x17e58580f3174e) (w 0x63e30485d70f1d 0x11541f58bf7023e 0x17c0118b6912b6 0x142400185dd183e))) (q (q (w 0x46c58580f301aa 0x63a02fcba7016e 0x47c06a83eb05f2 0x136c22a8ba70eae) (w 0x3cc4ad80b70236 0xc0118b691616 0x8c5b484db183e 0x2c2c07985090006)) (q (w 0x1e920c7c0b70236 0x1fec3e044db9bda 0x17c0c781ff0406 0x2dc08d811f0eae) (w 0x36a43d3405f974e 0x2b3444782de831f 0x236602f80088a13 0x2fba4adc0eb01de))))) (q (q (q (q (w 0x9c404949858806 0x214064842f020e 0x243c46c4085889e 0x101c042409392b6) (w 0x2c41d08251159a 0x225c02f8710810b 0x266202fc95b0126 0x24f2049cb2f0db6)) (q (w 0x2d0a064c0ed080a 0x48439641078006 0x191406784ca84e3 0xe86402888c819f) (w 0x10be3638df30011 0x47404a88050501 0xbe44f9820312be 0xe8406646c78292))) (q (q (w 0x47c08d899d0152 0x52417c805f0d8e 0x1042e781188743 0xe840ff82010406) (w 0x7544f943a185f2 0x1b1e14e87148b9f 0x1041d0811d0152 0x201414181490402)) (q (w 0xa740048701046a 0x2a4058809509be 0x1c4602f80b91052 0x22402c2350d61) (w 0x2c426f87110742 0x1b5c2718d1e8743 0x1e9457f872a8e23 0x23662888c7e9053)))) (q (q (q (w 0x1cc62b687310ad5 0x1c521e2c3c50965 0x121430444b38256 0x1af420b44858ebe) (w 0x1d7c4578758882f 0x8d44bb493d8eca 0x26665678af892b7 0x462179c1e305e5)) (q (w 0xfac2cb4acd90b6 0x2e9e17b87ea9687 0xb2a5d7c4eb05ed 0x49c3af42c7858e) (w 0x1d6c242471b8e36 0x20a43cc475b8ed2 0x2ccc26d872a9053 0x21fc4fe4bb58c36))) (q (q (w 0x261e4c3878e976f 0x2f1e13f8d1904f9 0x2f263ce81270e49 0x228c2ce807b1629) (w 0xfc400a459d94de 0x13fc13085aa94df 0x36611c80d90b1a 0x9f211ccc6d028d)) (q (w 0x2bf4180819b0216 0x18f436a88530d2e 0xeaa085c2350da6 0x307c1698bf7024a) (w 0x12ee6e184ba8b1b 0x182217ec2fd0ead 0x1e6a2d5c61b0dfa 0x13c231ec0991332))))))))) (q (q (q (q (q (q (q (q (w 0xed44c44697837a 0x2f3e0778ac8979b 0x34e25f0c80f09e1 0x2cc43944be585d2) (w 0xa40694b318eca 0x34e2fa8afe8053 0x1bb22facc5d0ee1 0x82445b4aff972a)) (q (w 0x2f9e15686ac972b 0x1e9a1d3c3a715f5 0x1ac22d5cc1f0b56 0xfc42f64c2f93d6) (w 0x30de14f8306986b 0x27cc4528bab0ead 0x1b3c17289bd183e 0x198403183af06ba))) (q (q (w 0xe9406382250272 0x2542bd811f0406 0x2f4c4118245023a 0x8e40c8831b01d6) (w 0x7fc283850d0012 0x6462788a070c22 0x9cc2ea845511e9 0x2dac6c48d4f11ca)) (q (w 0x25451180eb02c6 0x31c00380eb023a 0xc6c2788a07074a 0x2f3c00442458a02) (w 0x281c3e082450a03 0xfa20c8c19109e2 0x230456a857d00c6 0x2e7c3d342458762)))) (q (q (q (w 0x24a449784b1023e 0x245a98bd31046 0xd541da8319048a 0x14141d880f90472) (w 0x31c2788a070322 0x3ac5974191874a 0x2f3c60b8009028e 0x6460c881bd0db6)) (q (w 0x184451689a3111d 0x9160b680191166 0x141627889ab03fd 0xb944368643186d) (w 0x5243ab8b5d0502 0x7541d280c70a0a 0x208c08f85b717a6 0x4740038a7f012a))) (q (q (w 0x9143c6819101d6 0x305c34b8a068323 0x64612281910a02 0x28c40ea8bd30011) (w 0xb5408c811f17ee 0x7fc46081fd02de 0x29451b424585ca 0x75408f8aa917a6)) (q (w 0x2a52280c9690d9e 0x305c00445059252 0x3ac07782d50a0f 0x914101850085ab) (w 0x141a122cbf705ca 0x14060de8b4716d6 0x5bc283cb6b0011 0xa0c25e874c8af7))))) (q (q (q (q (w 0x1b5439088530d06 0x47c09b8135044e 0x4644df82d9012a 0x15ec0dd889701de) (w 0xb665fb878d0292 0x23d22bdcbd310b1 0x15ec62b869797da 0x14042788bf70f1a)) (q (w 0x27322bdc2010376 0x1ac411389bd17da 0x21d40ea8697084e 0x125a213c78d0daa) (w 0x15ec21380a5026e 0x109e28084f117ee 0x14c43be83630f31 0x47c53887510ff6))) (q (q (w 0x47408d80d501e6 0x176432686d30cfa 0x125c04a8426892f 0x80c2808bf70f1a) (w 0x51a16cc2d903fe 0x91416c4427987e 0x3cc2d542458322 0x251c41d811d0df6)) (q (w 0x143411280211386 0x6440ff852517c6 0xb662788c3917ee 0x125e3ab8b7d0e29) (w 0x4644df8135073d 0x16aa1cfc8c101de 0x1774177858d026a 0x176c08f8bf70a0e)))) (q (q (q (w 0x2254582811917de 0xb640b789a7073e 0x6442788c39028e 0x51c16a8b2e85b3) (w 0xb640de86db0a02 0x2f843f142d5848a 0x1d0c0c882d502da 0xb5604a8aa88323)) (q (w 0x295a16cc0950fd1 0x89c27f42ef88f2 0x11e65278008873f 0x20aa015c0bb0055) (w 0xf2c51045018176 0x39419784108a0f 0x2b3c220432f874a 0x14c65a884408a4b))) (q (q (w 0xeb656c880d0759 0x103620689b90f71 0xc622bdc31f0ec9 0x3e427889b907fa) (w 0x1636286891d0bca 0x16ae1d280c70655 0x13234bcde50f81 0x802026c317084a)) (q (w 0x25ec004480d92d6 0x216603e80b70896 0x464004849b1451 0x216420884dd093a) (w 0x2166432842500fa 0x15140de825315c5 0x8041d98b5307d2 0x24582802103fe)))))) (q (q (q (q (q (w 0x140c571486d80fa 0x24041f4820104a6 0x3bc56a892b0082 0x177426e811910da) (w 0xfe41ed83dd00fa 0x2166432885907fa 0x18cc24988db0501 0x7543a085d90cfe)) (q (w 0xe1c0048565104e 0x13406a83b306ba 0x1d5c2ee8ad5170a 0xf7403e83eb012a) (w 0x21643a18429079e 0x21941fe83a5018e 0x13456a8b04809b 0xc6c195404d89ba))) (q (q (w 0xe94063804d079f 0xfe43c683eb012a 0xd4c241404d90ca 0x1d04321867f0926) (w 0xecc06a835d0e42 0x209c08c8021169e 0x13742ee88810012 0x1f41f583fd009a)) (q (w 0x21643a1886509f2 0x1042026c3a5018e 0x1f408c80b701e6 0x1f4440800909f3) (w 0x1c02436c4dd009a 0x23f461586e51412 0x104424e8008914b 0x18cc45288270152)))) (q (q (q (w 0x1d0c03e80950bb2 0x1042452c3a5018e 0x112c56a449d893a 0x1d5c2ee88a49183) (w 0x13741ee885910da 0x1364328425009a 0xec408c844b13b1 0x1f42f28a7512ea)) (q (w 0x1904136404d809a 0x2d3418a811f15ea 0x25d42058119132e 0x177c0048d23065e) (w 0x2d403e83a5018e 0x9b242cc04d0172 0x2bd408c847d0112 0x13740048881133a))) (q (q (w 0xf6c1ee83a5018e 0x21e40b689e487b7 0xf6c42c486d83fe 0x13405380b50172) (w 0x21b40fe404d80fa 0x21665d9840a87b7 0xc5418b89b10c81 0x11f408c83db10b2)) (q (w 0x1f40048779065e 0x21b605c80b5009a 0x192c42789890f4d 0x2f745988794914b) (w 0x31c184849911de 0x1bec1da88a5074a 0x1d0c20983eb15ea 0x13403e80b9065e))))) (q (q (q (q (w 0xf641fe886d014e 0x1f405c849d1ba6 0x21621ecc3d9084a 0xf64467840b01e2) (w 0x28b405c804d00fa 0x133c43e843e87b3 0x2541e783b0893b 0xe94063841307d6)) (q (w 0x176c62b43cf87b2 0x4b41da84cf07b3 0xc6c1ec843e90db 0x19bc427886d0762) (w 0x21f61f586430c96 0x46401f84291809 0x25d41d7840b17e6 0x315422048a59a46))) (q (q (w 0x1a0c33783eb0bb6 0xc2417288a510da 0x16c096820910fa 0x2ca2436c3a5018e) (w 0xed41ef80e715fe 0x198437c487d87d6 0x19bc34184cb183e 0x47c2ed8c55087e)) (q (w 0x25d41d881190636 0xfac04a887d1a46 0xf3c20980a7009a 0x1044501443f945a) (w 0x22c41be84ed003a 0xf6424e487d8766 0xed42be887d0636 0x51c42c83150c82)))) (q (q (q (w 0x2c7423e884307b6 0x4b443687430ef2 0x29c02683eb012a 0xcbc1e78413016a) (w 0x10fc03e80b9145a 0x13e2197c04d0f4e 0x16c4fe823d027a 0x22c01380fb05d6)) (q (w 0x181c2ff86290bf6 0xd24210806b0c16 0x9fc0c081d304c2 0x120c61b80c50186) (w 0x19e432686010c66 0x1e9422086c90a62 0xa741f5809518aa 0x2f4005874d0e12))) (q (q (w 0x2fca013c07d086a 0x14d43d0405b892a 0x2f400f80270bb6 0x1f41d280c7086a) (w 0x1c24197874d053a 0x25944bf4027809a 0x6aa035c3a5018e 0x1ac416285a50426)) (q (w 0x28fc2c485cf1462 0x1c2414e88bd0d5a 0x22e3d2874d0f3e 0x176c04583a10c61) (w 0xfe41ef84f10dda 0x1ac3d083ad0762 0x238c018837f008a 0x9c3c680b70896))))))) (q (q (q (q (q (q (w 0x31c3a68709053a 0x1341f58095074a 0x2c9a013c35d065e 0x315c2f28441076a) (w 0xfac04a878d017a 0x1ae197804d00fa 0x2504255810f0d0d 0xc1c26784cd05ca)) (q (w 0xfc39086430d06 0x10941fb83870086 0xed448583d10852 0x112c1d883a5018e) (w 0x22e01385db00d6 0xcbc04585db03a9 0x9c2ed806a8117 0x1ae045837f11c6))) (q (q (w 0x125a045c0b714e9 0x23fc38540c3812a 0x1d5c06181530a3a 0x1c8432186d510a6) (w 0xcbc1d280c716ee 0x26c408c40c3816e 0x2afc27a8355085e 0x12943168280818b)) (q (w 0x24cc5e0810f11fa 0x4f43ab82bb00ee 0x24d408c83e9044a 0xed41d280c7085e) (w 0x2f04241407787f2 0x252439081870c86 0x1adc03b874302e6 0x13c42c883f90f72)))) (q (q (q (w 0x22a42068149018a 0x2541d280c70186 0x2dc197804d00fa 0xfc022808b088e) (w 0x22c1bf804306ea 0x2e7a035c06b004e 0xec41da83a5018e 0x1f405e8021004e)) (q (w 0x102a013c32f00d6 0x1da2035c31706e2 0x12ac52a40779052 0x1d4c371874b0e32) (w 0x1f44ed408b8e9a 0x124a061c027014a 0x19fc367848b01fa 0x1bb4391873f0412))) (q (q (w 0x307c53940c58f1e 0xcac062831b0762 0x7f2062c3a5018e 0xc6c3a183b11706) (w 0xe94063832b018a 0x46409a812f07d6 0x1e341ae804d012a 0xe1c02280430816)) (q (w 0x1f401380a900d6 0x1f405288e10186 0x1e32013c3b3004e 0x9c18d844b0656) (w 0xfac04a83a5018e 0x1ae097899c804f 0x143420884eb070d 0x2dc582807d0b1a))))) (q (q (q (q (w 0x29d401080f90766 0x19c433e84928187 0x1e743c8870b0bda 0xa040608706818b) (w 0x19fc42984410926 0x54c3a086d50cee 0x31c08c80d5018a 0x8043a1811f074a)) (q (w 0xfac2768545123a 0x2e3a062c3b306ba 0x21dc38a82270182 0x9c3ab83a5018e) (w 0x31c29280a5065e 0x1e341f58095074a 0x1f405b840b0822 0x31e1138b2c8183))) (q (q (w 0x30407dc49b0231 0xecc3c680c3018a 0x29d401080b7014a 0x47c0268095160a) (w 0x13619780270eae 0x47c19788c1137d 0x2b52060c04d004e 0xc6c2d540c3823e)) (q (w 0x1341f580950186 0x9c06080a90f1a 0x13634b85c4804f 0x1d5a060c9f11061) (w 0x30e17e87150c7a 0x472062c09911cd 0x335433a40fd960a 0x318a0b9c1450566)))) (q (q (q (w 0x23420d5ca25004e 0x47211ecc210afe 0x73c58842bb8a5e 0xd26275866c865f) (w 0x6ac19880f91545 0x9c51188a681f3 0x13ac5038b0d023a 0x13ac5d7859c86ab)) (q (w 0xe1e1fe8aca86e3 0x244a1d0c0f303b9 0x2e43e443ad81ba 0x385c6bd8a2a879f) (w 0x20fc0a343d182d6 0x102c4ff417382e6 0x2cd45348b69062a 0x159427585df0bba))) (q (q (w 0x291a1ecc0050006 0x14dc629831312da 0x62c2ef85dd1826 0x13ac31885650fbe) (w 0x100456543db87b2 0x21941f08c5307ef 0x62c00483830762 0x29a418a89fe87c3)) (q (w 0x167c6be8bbf0bba 0x1f7c0c584eb0b2e 0x2efc534440d8aca 0xfe442881470bba) (w 0x1f7c0c584eb062a 0x10461ed840d0aca 0x14ac1448b030b31 0x102c18c8c4908a2)))))) (q (q (q (q (q (w 0x2ee459d840d0822 0x1f7c2b284eb113a 0x291a206c00707b6 0x21dc62485370626) (w 0x28ec0f082431406 0x62c275840d008a 0x10361ed85650fbe 0xc4c06883e10619)) (q (w 0x13ac579853716d2 0x5b41ec87df0316 0x177c206856507b6 0x17744ff43d98bba) (w 0xcb41c180070816 0x2ee458c83190652 0x2812196c3d909d6 0x14dc011800906fe))) (q (q (w 0x13ac2b081411942 0x10041fc85df07b7 0xf645dc8b19113a 0x1774275832d062a) (w 0xa245d38af687c3 0x5042278ca10a6e 0x22742ef856107b6 0xf645dc8b3b1632)) (q (w 0x13ac1968877062a 0x30ea1edc3e10bba 0x158466e81fd0282 0x22741ed824f0bbe) (w 0xcb443b83151772 0x2b020fec5dd09d6 0x101c004432d8652 0x27fc620833707b7)))) (q (q (q (w 0xcb450e83130bba 0x28ec02283d909d6 0x109c4eb432d83fa 0x17741278249187a) (w 0x177c19a89d50012 0xc5418b8877143a 0x13ac51d8045065a 0x291a124c1fd07b2)) (q (w 0x150c18b832d8bbe 0x1faa1f0c1fd0492 0x100627581430486 0x10040f0816704a5) (w 0x311a0f0c4eb1746 0xd3c29b81950286 0x30ea0cac4eb03c2 0x6545718b590286))) (q (q (w 0x101c0048c130382 0x27fc620844b066e 0x13ac18c855b0bba 0x7f4124854307b2) (w 0xc4c196419587c2 0xcb60fe82490a86 0xf8419687cb0329 0x6560fe82490a86)) (q (w 0x1a620fec4b91375 0x9262e285c30b4a 0x1ef2049c1bd0125 0x1c8434184cf1bce) (w 0x2f741e58afe865b 0x1c84341832d1312 0xc7c6178752869f 0x4b43fd43d985f6))))) (q (q (q (q (w 0xf863dd87530de6 0xaa4102825b0bdd 0x1fd41db86b11462 0x2b8a200c12b053a) (w 0x484331440d89d6 0xafe09482be8823 0x104e4378b631ba9 0x108618c8b3b14d5)) (q (w 0xf6e2278a8307b5 0x1f043ab829f1155 0x1d0c3ef850f05fa 0x1f7c2b281710b9a) (w 0x2a0c19b84df08aa 0x289c4ff42fd89d6 0x10962758007080e 0x786129897103c1))) (q (q (w 0x78457181431b41 0xc4c5dc839b037e 0x13ac57b83f90842 0x78617e84250012) (w 0x2cec21083f9089d 0xe6c69081e087f3 0xfe4275855b0012 0x28ec31382fd084a)) (q (w 0x10940048041008a 0x13ac1fc8bb905fa 0x13ac48c811c83c3 0xf6c20385c68737) (w 0xbf40f0839b0012 0x126455c8a3083c3 0xe6e17d87210c86 0xf6e3bb8d8d063d)))) (q (q (q (w 0x1d5c1fcc8610f81 0x15c02a83588843 0x1fec037825b1656 0x1eec55c828104fa) (w 0xf6c21087530a3a 0x15e1cd86d510a6 0x2fba12dc13111b9 0x225c4c544218a0a)) (q (w 0x28b4212c2851806 0x300c14285b5084f 0xa1444a84250512 0x2252212c425016a) (w 0x18442134429816a 0x10966018285084a 0xa12213c4290509 0x16f41424429912a))) (q (q (w 0xbec3a184270852 0x10944728284884f 0x10941428847084e 0xa1c69244279806) (w 0x1d0c1428425084e 0xa1617c875705f6 0x14540098aab02b1 0x13a427b84fd02fa)) (q (w 0x195430b868f0d36 0xd7c1b183210cb6 0x89c2d0859882fb 0xcc3e68650850f) (w 0x11644db848b0926 0x1e0a17cc3f108c2 0xa143f342fb8f8a 0x9061208d16884b)))))))) (q (q (q (q (q (q (q (w 0xbf400f83370ac9 0x6ac23f8802803f 0x13ac021890485fb 0x28c219bc1c11632) (w 0x260a213c2850f7e 0x9ec222442983da 0x231213dc2850fda 0x4dc685442f850a)) (q (w 0x111e1428608887f 0x78222cc16d1749 0x48c26544618162 0xa7415f41239032) (w 0x166c134842c857f 0x101c4a78a15049e 0x101e51e84fe84d3 0x48a216c8d50e85))) (q (q (w 0x1cba091c7a117ba 0x93c5c4448b850a 0x28c22744958142 0x7d614281f48147) (w 0xc22185c2850615 0xa141824309850a 0x9fe142827e860b 0xc1a140c2850501)) (q (w 0xa142f94307850a 0x9f6142827c892f 0x1912141c2850505 0xa14358449d850a) (w 0x137e14286b2899f 0x176227cc2850e41 0xa1436a44fd850a 0x149614286d28a0b)))) (q (q (q (w 0x1b5a298c2850e81 0xa144da4535850a 0x150e14286d88a6f 0x1fb22adc2850fb9) (w 0xa142c4457f850a 0x163614287ee8b13 0x34422c8c2850c35 0xa142264597850a)) (q (w 0x16661428d0e889b 0x206a2d2c2850d9d 0xa1441845ab850a 0x576142815c8b6b) (w 0x22ba2dec2851155 0xa142b345c7850a 0x120e14284828acf 0x277a2e6c2850bad))) (q (q (w 0xa140bd45d7850a 0x1766142892082f7 0x27f22f9c28513e5 0xa145bc45fb850a) (w 0x18061428aa68bff 0x283a304c285147d 0xa145cd4611850a 0x186e1428b9e8c2f)) (q (w 0x20821f9c28507e5 0xa141eb4629850a 0x79e14281e687af 0x2b5a136c28504d9) (w 0xa14518462d850a 0x19161428a908c7b 0x8ca328c2851585 0xa143a84233850a))))) (q (q (q (q (w 0x19c61428bda8cb7 0x432154c2850551 0xa1418f410d850a 0x1236142848c863f) (w 0x29721dbc285076d 0xa14508467d850a 0xa6614282988d0f 0xc0a024c2850091)) (q (w 0xa141184303850a 0x1a6e1428b8e8463 0x2cca1a0c2850681 0xa1423b46b1850a) (w 0x1ace1428bb488ef 0x3022e7c2850b9d 0xa1461b40c1850a 0xcae142832a8d6f))) (q (q (w 0x42a364c2851009 0xa14242410b850a 0x1b3e142893c890b 0x33a369c2850e21) (w 0xa144b440cf850a 0x1b5e1428bc68dab 0xeaa36cc2850eb5 0xa142bd43ab850a)) (q (w 0x31614280c48af7 0xcb2379c285176d 0xa141a7432d850a 0x1c461428998869f) (w 0xf6a200c2850801 0xa1402b43db850a 0x13f4319828080af 0x1d4c3a1851d050b)))) (q (q (q (w 0x1c8607089908a3b 0x190a397c227099d 0x10ac549474189f2 0x196632c80928857) (w 0x1caa122c05f0489 0x80c2d2475197b2 0x1e0e49d82248eb7 0x5da3dcc0f11765)) (q (w 0x85c6b641778282 0x1b8a3e2c5a5060e 0x1b8e3a9874d14aa 0x127a3e4c3b50b21) (w 0x23e43a147dd8806 0x1fb6172863c8fcf 0x16323f7c295155a 0x51c15887151b52))) (q (q (w 0xe840708c1f0fde 0x1dac0ee898d030e 0x1fb41a14187898e 0x28b443d42b1852a) (w 0x36120fdc1fb0376 0x26340ee80ef01d6 0x7ec158896f014e 0x1dac56f84ed049a)) (q (w 0x46c09c8c1083f7 0x240b580e50e86 0x7740c380eb0f4e 0x7ec4b08a2d131a) (w 0x13320c3c76b049a 0xed409c87a7183e 0x1974608806700ca 0x1df4493898d0e86)))))) (q (q (q (q (q (w 0x3ac004801b016a 0x264412689611786 0x2274325884f0e42 0xb940f481e3060e) (w 0x1960ef81b9155a 0x9345768809051d 0x3442e5845080cf 0x246c2875d0d6a)) (q (w 0x26340ee80ef01d6 0xadc159814700ca 0x19614a82c3030e 0x2417880ef1a9d) (w 0x93405780b51012 0x77c1d0806483bf 0x61c15982b7028e 0xccc2ad40658586))) (q (q (w 0x265c3d385db0f82 0x14c02586f90826 0x6ec02287430c3e 0x3bc38a82e30336) (w 0x52400480a705ca 0x2a5c576828f00ce 0x9340728065142a 0x28545768a3680cb)) (q (w 0x1e9a033c065023e 0x353c38a8b4f0256 0x9340ee88e5014e 0x1e9a033c06700ca) (w 0x49c05a871517fe 0x3ac39680090242 0x19403380e101de 0x1e346d68c7080cb)))) (q (q (q (w 0x1e3438a809900cf 0x77e3348534830f 0x2408380f11509 0x209c08d8119013e) (w 0x9dc27980530e86 0xc841de81df0752 0x1e6a0f1c1870f1a 0xef4097872d0092)) (q (w 0x24447804683d3 0x294467f88fb0746 0x29e2023cb3d01e6 0x109410782131b26) (w 0x1edc3fc83610c7a 0xeaa0fdc76b077a 0x116c22b836f0716 0x1e3419083a9098e))) (q (q (w 0x2bd40fd85391562 0x7a424380470ed6 0xc8426383a906ba 0x14c3a1812f0e5a) (w 0x1e341de818703c6 0x306c542404783be 0xea43a1835d1116 0x19427781df00a6)) (q (w 0x1e3419084f3077a 0x29ea0c3c0470eae 0x47415c8b3d01e2 0x1ac421287c11b5a) (w 0x7fa0f1c78d150a 0x240b5820103ee 0x7a608e80ed01e2 0xc440be86bd01b1))))) (q (q (q (q (w 0x116c22b84370f86 0x109453c87f70d72 0xd7c29a85050d62 0xea43a181e90f36) (w 0x61c3b581df00a6 0x1e3419083bd012a 0x78a06cc0470eae 0xd943a1836f0a72)) (q (w 0x14c02883a90f9a 0x115c0ef85910656 0x19c18e8c71014e 0xc84023875701b2) (w 0x29e2023c3bd0f1a 0x26c21d87c30f9a 0x170c2c2827e80a3 0x37c57a4067853e))) (q (q (w 0x47c08c809b81de 0x36600485f30daa 0x524144857f1659 0x2e43c6847d1926) (w 0x1ec407880070236 0x10445984ed0f6e 0x61e52a86f882fb 0x8040be811f0b49)) (q (w 0x257c10180410136 0x1ef4652856a82fb 0x192421182b3118e 0x47c0888309051e) (w 0x90c10185510136 0x257c2a681e5028e 0x10c2a784ef126a 0x1692088c0411166)))) (q (q (q (w 0x1cb450f87150242 0x257c101809b01be 0xf8a088c17d0222 0x3643d3817d853e) (w 0x1dac003800310ba 0x1d5c06f872d01de 0x3664af82030222 0x51a088c3630ef9)) (q (w 0x77e0ff8291031a 0xa440b580030e79 0x78e05a816b101e 0x7a622086770a61) (w 0x47426e8abd1471 0x2d0a0fdc0b50236 0x83e2df8b390b42 0x98a0d4c3670351))) (q (q (w 0xa9c2d38087045a 0x4306860705ce 0xb32043c1590c2a 0x132a01cc2cb0072) (w 0x19bc427844119ce 0x1c0a0acc6430c96 0x22109c77b0546 0x2674486422d9832)) (q (w 0xac604f89c284c7 0x96a178c4eb15ed 0xc04165425b813e 0x13f442985f71856) (w 0x13f2188c2350a0a 0x8c4369431d8c66 0xd0e113859e8463 0x5de0e3817711f1))))))) (q (q (q (q (q (q (w 0xd7e3878b750e69 0x3221b0c1bf1add 0x7ac1b640c98162 0x1b2c1b0838101e2) (w 0x9741a3852083d7 0x1a0c184830b14b6 0x24fc5d843478c86 0x15b40ec834686c3)) (q (w 0x9942cd43658ade 0x20cc3a1426584de 0x6740d188f084df 0x13f42fb82cd1082) (w 0xd9e3108280859b 0x9f21b6c4eb0fd5 0xa0218ec227063a 0x524141436f812a))) (q (q (w 0xe8663487428717 0xe8e37c812d0f4d 0xea62288aef08a5 0x7fc100818d03b5) (w 0x7fe3278008831b 0x1bea100caf510e5 0x6aa1d5c11f1096 0x47c35343bd88aa)) (q (w 0x238c55443e38756 0x10de4d283188847 0x2a43c4864f0205 0xeac1f1811f01ce) (w 0xeae52980888207 0x267408f8bcb03fd 0x7fe08183ab023e 0x108c6e982710e29)))) (q (q (q (w 0x2a441d427183fe 0x40e0ff810304e2 0x7fe43983010d91 0x1d0a138cb490e85) (w 0xa7414242238446 0xeae09886a6850b 0x14121f1c29d0501 0x375214cc2990be2)) (q (w 0x2b6c42d8113013e 0x234419a83d28227 0x44c39343d38006 0x131c1c281c9024e) (w 0x1014058844e8227 0xe16319827e8393 0x4600780110afd 0x1d0a211c6db0e85))) (q (q (w 0x6c43a1421d843a 0x72e0e587428363 0x18f221dc32105f5 0x13643a14453852a) (w 0xa0c113858688fb 0x1d3a263c1531aae 0x13663a3874b0a86 0x21320bdc2e902f5)) (q (w 0x14cc3a144dd85d2 0x24e04987428a43 0x214c43a80670881 0x2ebc3a140678fb2) (w 0x14ce30887428883 0x17022adc1490501 0x2bec19f8a6f0c56 0x14c422384250cee))))) (q (q (q (q (w 0x1d0c6358a7a867f 0x22243b7456b942a 0x141404c88750e22 0x18043ce44d989b2) (w 0x161660d87428adb 0x5b45d883610319 0x6b617f81ac8b0f 0x2c4a2d0cbe50611)) (q (w 0x169e00481bb01ee 0x1eaa2dfc5431ac5 0x1b3a2e0c7730b8e 0xc4c19c45cb9b9a) (w 0x180615c89668be3 0x1042306cd330dad 0x2bd431e4611855a 0x187e2858615852a))) (q (q (w 0x1e9a1dec3bd0f19 0x2d940a346218bbe 0x13ac003837f10a2 0xca429387de8c9f) (w 0x2412788770632 0xc9459d81ab0c9e 0xc9627589cb15d2 0xca6198896b1165)) (q (w 0x125a327c3450491 0x373224bc2170796 0x1e3232ec4550356 0x1a9e22a845d0356) (w 0x1da455a85670ebd 0x1d0a35ac65d0acf 0xd1c2b745878b0e 0x1ad43b243478776)))) (q (q (q (w 0x286050887a8d6b 0xd1a35ec7fb0ead 0x190c26e86c98d5e 0x1b4e43f863c89bb) (w 0x12c4522805b13fd 0x14ec178405b89d6 0x1b5e275899f07fa 0x1e9a36dc29f0c79)) (q (w 0x1a0c3be87bd181e 0x112c5ce472189f2 0x22cc02288f88e7b 0x1e2635b87568e9f) (w 0x1d7c3b283bb0865 0x1041e647ab8eb2 0x5b41208008879b 0x93c05085c88483))) (q (q (w 0x142c0048bd10812 0x16f2050c7b90156 0x4343c745c98d32 0x1a664068742821b) (w 0x14f23e1c0470df1 0x20420ebc1a103ae 0xbfc616856f03b2 0x14f628882a70556)) (q (w 0x1f36156870f0e16 0x181c4fb80171959 0x138c46c81d70416 0x75e386870f0e16) (w 0xe261c485530ad1 0xc7a2a9c6550d51 0x6322b4c8630a7a 0x63660082910486)))))) (q (q (q (q (w 0x106e2f786bf0835 0x1d0c05d816b0319 0x1c3c15684268177 0x90e1218a64831b) (w 0x6d60da8d67028d 0x22303ce0d0f49 0x2ac3a1437986f2 0x115425286388157)) (q (w 0xc9a31cca5b181e 0x22193c5a308ea 0xebc1b9837f07f6 0x2dca1fdcb2311d6) (w 0x1e622d1c403134a 0xc2a32ac7af13f6 0x2dec3ac46a9842a 0x17663a085d88fdf))) (q (q (w 0x1282354c29b0d51 0x1cf428644a1948a 0xc5423d81148e83 0xadc5c541158626) (w 0x11ee60787bc862b 0x13e435783650b49 0x6ac239819686cb 0x52456385bc832f)) (q (w 0x195e32b877a9007 0x20160138a230b3d 0xc62089c1130f3d 0x202627586d714ee) (w 0x20361d98b451681 0x2492408c35d0b55 0x1dcc3bd82130cae 0x42fe47738eee)))) (q (q (q (w 0x135c1de400180b2 0x166298884f088e 0x464411822d1719 0xef60a987b0845b) (w 0x30b440981d10531 0x209c5e685e483a3 0x208c083811b0012 0x34ac020822c8533)) (q (w 0x201c23845fd8232 0x22238c3b5094a 0x24240dc823020e 0x115c1dd8c0f0642) (w 0x14c25a409188b6 0x12d66d286ce88af 0x1c078838115c9 0x28e20280a28d9f))) (q (q (w 0x101631c80910f19 0x18ec04e84c70655 0xc846ab80550466 0x13f4319853902a6) (w 0x46a31cc5050d2a 0x302c23d463b8a5e 0x1212410c531109e 0x6ac3e844859b4a)) (w 0x7d188aa 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,351290667613372422),(8,63229100089351),(10,846849518089030855946956030024),(12,963884132261617799),(13,136903090692231),(14,1117019163707097185),(15,1058472920454586482),(19,14161666199),(20,65288783381669163635449991),(21,7932937721842857205875),(22,455612715245090992391564951686),(23,1121499123834839191),(28,1414163272303001611),(29,19109802627395240610011181250073182240),(35,7895670387640923062289),(36,53332421509149),(37,16106528815),(38,113648177637759674756169784),(39,7933036814229268979851),(40,6774564996098088503714114320130071),(43,74962256289203565623631904),(44,8523328073703642333216),(45,41210936229538910693161489344259833970),(46,1035928528602734689),(47,14429937839),(50,12550856818),(51,127243907144467899847467030),(53,10537345163),(58,68010120971509174245605511),(59,856729468851422489244722987090),(66,968376734557823090),(67,4649870083188351098767924077552176714255253510),(68,85772108693537),(69,7140002459412134470337658932871200),(72,479173070185680136428511368532915827367968),(73,129205166882862),(77,10403012669),(80,4888640140241984819136449702387826),(81,986407080079597715),(85,1053944579668107310),(89,8486470661088258408595),(93,968374534259228718),(95,15101288605),(96,69520835506133846121111594),(97,65893172468450491483480111),(98,11437526309087280939033),(99,8338910223693027098675),(100,127008291610771),(102,837755302798901281),(103,433308333595606010291254722586),(104,8338910223695779127410),(105,2332717292293651395036583345496090),(108,11745321099),(109,1824007880823758854),(114,102816619053134),(115,123155504037921),(116,8080516178031825715357),(124,136904701567183),(125,120410684874912),(126,116009685172362),(128,47189460052425859396275059923991371802),(129,1761313),(130,33853797224871843798065199),(131,1058472368484507787),(133,6456878372194774949914),(134,70730425570698803507068954),(136,113256879054923),(137,128657893703713),(138,9187519000632232583282),(145,871582331471207838678326116464),(146,123155772473377),(157,8080516178031825469574),(159,222104838832168),(166,119857236893723),(172,794823699591872109683300106262),(173,10847144921538958262311),(174,6125540256393235927987932551790632),(178,1058466322848080019),(185,1121499123834781831),(186,824256598410469415),(187,579425458483194356601214550150),(189,50180425797706665224329715836525076522),(190,15099961399),(194,127006882013353),(195,12987156408366782971936),(196,1360149213027319846),(198,72542412068318283310170144),(199,136354475475033),(200,8523359635189950996526),(201,1035930730847658123),(202,1058472921126355058),(203,1121523315238363336),(204,71032730763038616022532234),(211,32340684347767820887670790),(212,13355924648407215857675),(213,127008090284239),(214,777461105199508220569635397678),(216,102815948431406),(218,1058446529827037329),(225,8707921672960638042284),(228,120411020517523),(229,8892172917275247042606),(230,118209782366265),(232,33617905235851354623628034350234858229526753042470),(234,136351656902713),(235,270913263245002115761839449161521399401897226311893016),(237,98967926169768),(238,842273745968218226),(239,6752319075129434095766),(240,1058472920454709362),(241,129204898619527),(243,74962256262181963698995232),(244,48384350765078),(245,1080993117883457675),(250,1360113478899417126),(251,55314887182995331025617034),(252,1085468127255675049),(253,71032693869540023041491079),(254,579423646312085170754906849436),(255,4243016879569996300310),(256,6862891420187701469210),(262,8855274904080005603375),(263,62480652945560966867165760774480781391),(265,9150512885651294593079),(268,33851841631294956146851856),(269,98967926202513),(270,132503030833198),(273,132503030603822),(278,1053944579131441290),(279,1013430326910378119),(280,34760565381062160053256230),(281,11437373171306787553299),(284,128105185665196),(285,34457448261756137867935784),(286,1085494517682266247),(287,79168595681312),(288,571984519989683841333472575603),(289,824258247879999602),(290,74961924054142260266500211),(291,102816485367922),(292,62476170258213150600719049684406378540),(294,102816619585650),(295,100617327632498),(296,102816350888050),(298,819754100241612915),(299,837768498751094899),(300,508960090314203165),(301,86321931640977),(303,3793263735438554786575352534868118),(305,10738704537),(306,115461137539186),(307,103916131229862),(308,118209782112370),(309,616564265231618840321659682931),(310,1080959577744703520),(311,9150666051477992169518),(312,132502292406318),(314,7859263338288086687922),(317,6936868843000473018281953585455155),(318,1396146674501828646),(319,1396146674501828630),(320,1396146674501730326),(321,1396146124410372118),(322,30239120105494),(323,124252666609715),(326,8670811983992618975386),(329,100617260679306),(332,58490798750308143248160182502282682400),(338,1441184319908610073),(340,25841274978329),(344,10268860561),(349,127008760873095),(350,136351858475160),(351,1441182120482643985),(355,6369290704535133238451958136061979),(356,7505387856700126030729720984199195),(357,1414163272303001642),(358,18136064257743956060880902),(359,12765867533777435844687),(360,32438948806682),(361,1080987069696835665),(362,270359),(364,10335035415),(374,87971199074442),(375,123709488251033),(376,71032915243979706371031154),(377,103916332548273),(379,1080993118353318063),(380,471006293541859169428238257925715126272006),(381,8486511197880870289497),(382,72544072590571531473723507),(385,2176927492972508094490),(386,175925887434800),(387,175925887434784),(388,175925887369248),(389,175925618933792),(390,8670987639222433071242),(392,4243016879570600337430),(394,9187316318855106994291),(398,98410049232934),(399,62126165450784),(402,72846451641947425848352882),(403,7933032308978427805810),(404,70730683825120790692946095),(405,47834259308566),(406,1080943081916399648),(407,32038784983802034270830602),(409,909812896971366493),(411,8855495628299160346738),(413,569518312461471699435135221875),(414,579425459663930110100767072390),(415,284757040223115862520848039968),(416,481935193277063238),(417,124258907734067),(419,68462706006797076615730139077420613664),(420,71032915284523648158122098),(421,15100747911),(422,74961665925842512922214550),(423,594278926598772041047759052832),(424,8634044614227690414194),(425,981870490875019297),(426,8671010159968610631794),(427,1049459124130234482),(428,213856219643910),(429,103366643605651),(431,6937178365188563638535128731017271),(432,1040432131384664214),(434,297139765346468063436345835552),(435,1364621477110136854),(437,12175256457150223441930),(438,71032952232041246404968562),(439,1396198901371297830),(440,594282251772267059997515833458),(444,8634067138824708964486),(450,1950089428668399638),(451,1121520566727778418),(452,111234531356220838533414989),(453,1396207697397170198),(454,927825095786094616),(457,1058448728716075162),(458,15200626076826045120544),(459,14429692057),(461,9150666024530091565088),(462,1121514516997619865),(463,98410317701146),(464,129204428841006),(465,15033565217),(467,103367400738063698075721807),(468,8043748798918967836787),(469,14429692049),(470,12282208403),(475,15052980063343929983001),(478,126447528566823),(481,1747449987371507729),(482,4169401056007138213937),(486,85221480210481),(487,127008023109815),(488,71032730817071915745009831),(489,8634116677870652891271),(490,12214280217),(491,65894057930196371574030368),(492,594266230589977039943995088928),(493,74962256181103973447884832),(496,74962256072996693952176176),(497,1396146123604959254),(498,96768768532615),(499,1008923428546789520),(500,131953543487632),(502,6936839127603273488371326264623110),(503,508939195633606673),(505,927820694585802784),(507,1121520566324584562),(508,1116954833686224928),(509,8670983142771040370802),(510,120410819158130),(511,8855419053355559501905),(512,29319808788890782911373334),(513,120410953375858),(514,32156760565629833649086971817806241650558305427488),(515,6752183903911110189082),(516,120410684416114),(518,9150643533478043730034),(519,14698070155),(520,1441184320109912089),(521,12282208401),(523,120906233092572646318964786),(525,930967483754975363213516177448),(526,1085463728202391697),(528,70730241085243671794761843),(529,129205167005742),(530,53332220182560),(531,8855274910680699306016),(532,8486326530504804843567),(533,8080520683831348519046),(534,11140472878),(535,32989040082969),(536,9150580471538589524082),(537,4464621025927287398432),(539,968390482211733654),(540,132506654728361),(541,569520125813064405312535650375),(542,1540279456911474758),(543,15100747923),(544,8855495628299160141870),(545,1540279456911376406),(546,1540278906820018198),(547,53332488683552),(548,111229809129352856005836879),(550,6125438744705404038538038238920710),(553,12415631392),(555,8486322008208714358823),(556,1040432130981781618),(560,1058472920454684786),(562,4464548958985185861649),(563,13577348635934461648913),(564,12987052816778052313120),(567,856720401243413320762238025787),(568,69823546688970116442071121),(570,968391028141899890),(571,1441214007192518703),(572,100616052555914),(573,12987588745134581866528),(574,1121523314097201198),(576,136903761952921),(577,11807033199947459985440),(578,5030592244736534175939894364815392),(580,11585257898659300130863),(581,66528238829624),(582,1080959577744670752),(583,7637740264971633303691),(584,116010826260627),(585,1558295504352788506),(586,1121496922798055538),(587,15200662114420499152913),(588,1441214007192444960),(590,3579082729847909646368),(592,8855495625552529277082),(601,10201341985),(602,5030631860631918042401572102029344),(605,2676394353050239709299016385637093894557196320),(606,106394622638968621897539616),(607,134150553231474),(608,945830146903646297),(609,6936818041063652671602),(610,968376184734171152),(611,7261870192064704909931283600498710),(612,120409074098311),(613,1585320401323098144),(614,1585320401323032608),(615,30790016974870),(616,70729060313450380912541810),(617,1085494518957334663),(618,127005338443921),(619,12987052816778924843040),(620,569518312129322200471960215577),(621,9150593986731289845789),(622,8356649896469834682729152777682976),(623,544983387359035417),(629,129208120270962),(631,15436898419),(632,15705333875),(634,69823804979453883109982342),(636,413),(638,432),(639,32989308665882),(640,8043748803868984664179),(642,420),(643,1657386792527863825),(644,6936818041062712983666),(645,8892371076209278574706),(651,36573880323514957748928556),(653,121508719730842),(654,72544035498902454085812246),(656,9150666051479267237934),(657,1117016967099867250),(658,416),(663,127008760848519),(664,428),(665,11806974655894640771104),(666,424),(667,481935743771099215),(669,1058472916428152946),(670,111225640025576760706310201),(673,4243215057748501389391),(675,1085491219147350155),(676,1062978719843836079),(681,200666509836360),(682,74962256262121486197055520),(684,684626315781218328),(685,1396207697464320022),(686,8670987630975357657242),(687,8670987641972487217325),(690,1058472919313989746),(691,614085966194455548264196816928),(692,111225640025576760706195488),(693,8670798477592051466286),(694,69521499201580148003037206),(696,61146921975063847792725458119500890152),(699,1085496716705521803),(701,8855274856800871374880),(703,517972787932479526),(705,8080637785668333297779),(706,1058470170803527726),(707,127005875159086),(708,63779392733266),(710,53332488683545),(712,53332488618016),(713,134704335896755),(714,124808731189362),(715,747805852612901954708832616486),(716,1441218407722090521),(717,134154512908402),(718,8338914727845095194738),(719,124258908258418),(720,4126073443098576758769617149444126071952048160),(721,581901340000777810079151997042),(722,4026925088),(723,986391134476583046),(725,517972787932512298),(726,136905641074802),(727,136905640812658),(728,9150643533480057020530),(729,123705326977162),(730,26391433527334),(734,66527433523256),(735,4421921855087796122036992874258511),(736,72544035606949261717733408),(739,508960090113040416),(740,2454448891441507397899174631841836),(741,614090803299830722704764780576),(742,50583642456090),(743,1116992773346951200),(744,34155733468823775514845216),(747,517964540790104090),(748,1040432126820319264),(753,1035945575932575878),(754,114363102060679),(755,213308745809960),(756,34456636623030742931537938),(757,222652312666118),(758,12618009843415447429145),(759,224853617901608),(760,963883583713894534),(761,3758489632),(762,8265105228602035347534),(763,3547451),(764,3383355),(765,96722330548270654896406560),(766,579425459663898573357362569376),(767,1441218403963764753),(768,1121523313090617497),(770,3514653),(771,136355549806712),(772,58830449360938),(773,220455571390504),(774,6287799533827022899667315317899304),(775,3187043),(776,1441218405171699737),(777,3186983),(778,102266997800992),(779,66194370657973198062354454),(780,164380478373928),(781,963853889651212320),(782,164378196393990),(783,596756921264649087705716506656),(784,1974368),(785,3547439),(786,1121530463204868153),(787,14429905050),(788,63779392602162),(789,3187015),(790,62126433763345),(791,8634062628076712550547),(792,8523413684433464967302),(793,3547447),(794,3350841),(795,102816619552903),(796,581866276650408881920485548079),(797,127008760922247),(798,4026990624),(799,569508639874179046496250413171),(800,64685206127272410331078795),(802,4464621021529240764433),(806,3547457),(807,511804786755282130628301400631031204552748),(808,1022573837773095336522956595222),(809,3318091),(810,6937198172229634782358807857717270),(811,9150512885652033036366),(812,1058455326389821578),(813,96723216208173269390852128),(814,74961924220789191112073274),(815,87971467509894),(816,10537353361),(817,1441184320109936669),(818,1693419987324829721),(819,846820507706404471567714803734),(820,3481935),(821,3514703),(822,8670987648569691291822),(823,3383639),(824,117276946601783268303298598),(825,1085496714893582504),(826,1121499123901980838),(827,3514711),(829,3383643),(830,96723215838844014482128951),(831,3514715),(832,9187464955233519591538),(835,62129386946608),(836,8633918497494601515146),(838,8634062628076712738963),(841,12987016787981636993041),(842,3449191),(843,136354475982937),(844,8634058125027579314222),(845,83016886444082),(847,1040455773166624934),(848,3416427),(849,3481963),(850,968361891352100998),(851,1040445321497026649),(852,1441214006856851488),(854,30789479956497),(856,544988887064903712),(857,614085967374930066595136536608),(858,5030631862748202404108116278329376),(859,1441218405239021600),(860,3449203),(861,34155733486838174024327200),(862,100063678693408),(864,8486488680436113793171),(866,38386042735230309766337391595998986354),(867,10201014327),(868,8356649896469834682729152039452704),(869,129207382007947),(870,1310747),(871,1058466323317743731),(872,8855446083207043825808),(873,9150593966938469662752),(874,4026990640),(875,71032915284526946693070962),(876,614085967375191324306421792800),(877,66524480462880),(880,100615851294873),(881,871582331471045670604538036256),(889,792356586808438597562869219360),(890,132505379922118),(893,123155772538913),(894,594278926599015239825683587153),(904,517963990832963606),(907,100617126207534),(909,1008908581581832225),(912,1080987069696409632),(919,98410049232918),(920,7464223873909382567510261274902572),(921,842274846687944858),(922,12618117929805699014681),(923,12618009843414642122777),(924,1085494517682331783),(925,12282028065),(926,64987548226604016281632883),(927,3506223),(928,571996610391704227035112325235),(932,1117016964952383602),(935,70730683757550851753107622),(936,1116978479695863836),(941,11878760480),(942,896319142465953906),(947,11408908334),(953,7626800101776549234997265286414391),(956,1058459724167897239),(961,594267440659900176538755268723),(964,1441251944437350432),(971,9187514494833447780466),(977,10537320587),(981,594278926303777245608735531040),(982,9664602161),(988,14698537099),(991,1080966175620202557),(993,7895855038525388480544),(994,96723215973965198516518944),(995,100949475365906288218857546),(996,114905475416096),(997,130306356666570),(998,911196412949403647653559377977),(999,9150621011627119288416),(1000,74961665925839760250421337),(1001,1035930179346415677),(1002,9150666047626010296409),(1003,129206509478033),(1004,3449209),(1005,118211661455507),(1006,990912328974418034),(1007,1058473471284658290),(1008,12987052816778589241376),(1009,69823804974949733793914995),(1010,4021867631414115401768),(1011,1053944578527281198),(1012,10335993889),(1013,8560329705972183711912),(1014,12684034080),(1015,8855364999164914704442),(1016,14698070150),(1017,3099395317540793450536),(1018,53330005327897),(1019,3481959),(1020,32438814507037),(1021,66524144861216),(1022,13893189703),(1023,8855486620552029077654),(1024,118209782194321),(1025,8523287541306391724071),(1026,8338860649461973041266),(1027,120960977100914),(1028,596758131850837812301245366386),(1029,481918149437308975),(1030,8486434630092149088426),(1031,129205167055014),(1032,914293953456300074),(1033,11142297321521979711530),(1034,50031738830877),(1035,1441214006924009504),(1036,8855419025868775497821),(1037,8671005642625087963270),(1038,911198830801367131686362013713),(1039,123707340333203),(1040,8855419025867768717344),(1041,1310867),(1042,103366643572850),(1043,10738671751),(1045,8043748803866770071667),(1046,120960977617043),(1047,123707340308633),(1050,842271545871089778),(1051,1843312),(1052,123708951281809),(1053,15100723345),(1054,1396182408629731366),(1056,32989308600346),(1058,120410953146502),(1060,1044962122311065775),(1062,1441184870067208224),(1063,3514721),(1064,68312352552513623454531698),(1065,3449143),(1066,871582331249567630537861496864),(1067,1657386792527921199),(1069,10537361542),(1070,53330273763357),(1071,569516196250901509626647462003),(1072,544997681010171936),(1073,62126433886240),(1075,120406926311558),(1076,14698111110),(1077,1008919575893114927),(1079,100615851237521),(1080,2629943),(1081,517946946456313882),(1082,3449175),(1084,96768768712843),(1087,1117015865104793657),(1088,12550668427),(1089,14698127393),(1090,87971467567251),(1091,103366643826827),(1092,846820508149126327687409426454),(1093,14698373270),(1094,11437499272096421175334),(1095,842269349062525062),(1096,11409866798),(1097,102816082485387),(1098,12550627462),(1099,12550586507),(1100,1035928531287408787),(1101,14429905056),(1103,106394622638973023098249248),(1104,118211393020039),(1105,1017933926738837618),(1108,127008023118031),(1110,1085494517078286505),(1113,127005875364010),(1114,13355974791),(1115,32438814482449),(1116,10469482555),(1117,13208413754460270542886),(1118,8634112177563386011744),(1119,120408805294214),(1121,8670956116774760267930),(1123,3481969),(1124,542278793642921171429886263318),(1125,4462655056206179551408873255616652),(1126,1080993117078151307),(1127,1080987070167130256),(1128,127007553347719),(1129,14698127510),(1131,6936818045460759527558),(1132,108203325485551235583762470),(1135,11812552750),(1137,14429642890),(1140,14698373280),(1141,8302003222002040750194),(1142,102816418226315),(1144,17833685210871661313736710),(1145,1918659564040838266886),(1147,13872496542762679066649),(1150,136349642858551),(1151,11806425144171730042905),(1152,1035945575932190859),(1153,968374537346556018),(1154,8855495625550381531290),(1155,120960977617083),(1156,8670811987839701573747),(1157,132505379938511),(1158,10738671754),(1159,14429667475),(1160,1261591),(1161,12282183827),(1162,13208332681418425950255),(1163,616562451916671906465533198450),(1164,129207784136843),(1165,1441283825912373280),(1166,129207314800838),(1167,1053962723153674387),(1169,886401642377635721902182555727),(1174,34154183771167204275593238),(1176,13429720619805338624043),(1177,12685009069),(1178,11745444009),(1179,15100756121),(1180,13355960682153647882282),(1184,9150566928848098377817),(1185,118211393167510),(1186,1058466323049865370),(1188,131951059410991),(1189,11208441991),(1190,1080947483117223969),(1191,118761685409906),(1192,8855256894083166822423),(1193,986406529451376754),(1194,1058469622188712090),(1195,837753653397241872),(1196,1540340479873966102),(1197,4243233054552609906714),(1198,121510599155912),(1200,129205167079563),(1201,15101304986),(1205,1053962173465280683),(1207,136351858401432),(1209,15101206682),(1211,481917599077490714),(1212,299615645461810701747874029590),(1214,129204361674891),(1216,111829881547431942942285874),(1218,70730241089747271422132338),(1219,8265123215508995792923),(1220,12987192428367037726752),(1222,842273746773524594),(1223,33853797224876791600390188),(1224,842273747041992818),(1225,1860035030454681622),(1226,8671005645374336917638),(1227,15100756113),(1229,986407080079573106),(1230,10738704523),(1231,1017933926604423282),(1232,1008908581313396769),(1236,72544220164525770350887084),(1238,120410617782426),(1239,1085494517682487497),(1241,851278747609153692),(1244,127007620407462),(1246,120409141239986),(1247,963870386017198219),(1248,927843787483856943),(1249,10268885137),(1250,12550668445),(1251,14698152093),(1252,14429659281),(1253,1085494518957400233),(1254,846825948315481241548315213846),(1255,75263971167721363864731762),(1256,8539191583507310222807736428888104),(1257,842266599142613106),(1262,1261601),(1264,12765664862997775466522),(1265,8486470661086043594866),(1267,13355925639),(1268,1008906378532036633),(1269,83568722632727),(1270,1085496714558021798),(1271,13577312604388260962351),(1274,1080993118353580239),(1275,13208413754460270772294),(1276,1117016966630621298),(1277,103367400792108542871592982),(1279,9150643533480191475826),(1280,13873068559294688067700),(1281,1121520564311597170),(1282,71032952232058840738758770),(1283,1040455772629491847),(1285,8338770595064497520754),(1286,129206576603275),(1289,1080992019110232231),(1290,101167351881842),(1291,1058466873409683661),(1292,1121520566459342962),(1293,986403780672577675),(1295,12282232985),(1297,98416425255046),(1302,12282159242),(1303,544997681010049041),(1305,12282183818),(1306,14429716615),(1308,981886983818403975),(1310,100615380738099),(1312,1040449725516931207),(1313,1116994972370288697),(1316,12550611089),(1317,950359589014364275),(1318,1310743),(1319,12282232967),(1321,15101255833),(1322,12987016787981905428497),(1324,10738647067),(1325,12987016787981637378080),(1327,8523233532751855820915),(1328,1121523315976626377),(1329,118211191816345),(1331,1040433780785995891),(1334,972895730301067417),(1339,1085496717980950733),(1340,1837521980254511180),(1341,828762948495360138),(1342,7626800098753644282063944331755574),(1344,127008761258150),(1346,128657490829387),(1347,6899902032168378056819),(1348,12986944724889504055321),(1349,842273746773524627),(1350,101167351947411),(1351,284755528844462396549617623062),(1354,579422134970316159343226077299),(1356,120406926368919),(1357,14698152089),(1358,6863013045421294633075),(1359,1121520564580032626),(1360,224857711607857),(1362,1121523315976560841),(1366,8670816494190054449266),(1367,8634062628074497925258),(1369,136355549806704),(1370,1116994974383554617),(1371,1121511768487010418),(1372,1117024661197946937),(1373,1040450825364340943),(1374,129207314809039),(1378,12282175633),(1380,6899902034917157068915),(1382,10738704518),(1384,1117015862554853409),(1385,13624410251),(1389,10268844167),(1390,101167352135833),(1392,132505044304017),(1393,1117016964482875506),(1394,8080637785666051260531),(1395,10537353369),(1397,1044962121035858055),(1400,8486511180284925698087),(1402,12483526717),(1404,12618090910408166268950),(1406,517946396431958042),(1408,986406527370879090),(1411,8375664079363223412871),(1412,103916131229846),(1413,14429667463),(1414,1058470171138973835),(1415,100615649960081),(1417,102816082641050),(1418,986406526230118514),(1419,6936818045462168944774),(1420,1058472919582457970),(1421,1017933924859535474),(1422,132503433502889),(1423,10738548870),(1424,98416626655366),(1426,14430101639),(1430,8338910223695174844530),(1431,102816485294234),(1435,1058449279075868826),(1438,14698094739),(1439,1085481321395085451),(1443,129205234262155),(1445,1085494518957334697),(1447,15101026461),(1448,1544801199621603384),(1449,1053962173465280650),(1450,71032730812578762820239498),(1451,71032730812578761746538634),(1453,36574175471422334782791712),(1454,103366643630227),(1455,9187537021625127215218),(1456,927841588460568623),(1457,100615851221127),(1459,1121523865061097589),(1460,972895730300936330),(1462,113257281757265),(1463,101167352111242),(1464,12349530259),(1467,1035927981262946350),(1471,118207634620554),(1472,120410416431258),(1475,986406525961592946),(1478,1053944579131490459),(1480,1017933924591100018),(1481,72844680538322124993282214),(1482,32438747373585),(1483,927827290380279867),(1484,8486470663288824971398),(1486,7785363769252576936051),(1488,481918149437284378),(1489,1058473471284396146),(1490,100616455217266),(1492,123708951314577),(1494,846816881224260179240499732502),(1501,1080977169931173935),(1502,1657386792259280913),(1505,120409074057386),(1506,120407261913235),(1508,1035951070067343393),(1511,842273197621600371),(1513,12550611091),(1514,59487983428382150590640564383324520527),(1515,12282183766),(1516,702645112874147868),(1519,91277847448039477437923375),(1521,8523413693231168536710),(1522,61479228978963046655519744161149763624),(1523,544961395582771217),(1524,102816753819818),(1525,101716571013289),(1527,8634062630277010899082),(1528,118207835881606),(1530,837765749569536138),(1532,1080977169931051089),(1533,85768417288283),(1534,1008891537675518010),(1535,15100747926),(1539,120409141239978),(1540,98416626581638),(1541,119857237205085),(1542,69517699212831160720064556),(1543,12987016787981905813536),(1544,9664323631),(1545,129207784300683),(1546,96768768680071),(1547,127005338452103),(1550,1058448728514551943),(1551,123159933321309),(1552,127005405601927),(1553,114363102052491),(1554,132503232192687),(1555,1085496717980590253),(1556,129758144512139),(1557,11437499272096421175318),(1558,13577348635934797389872),(1560,12765628834750780792858),(1561,806229552631603247),(1562,103367400765086945107173401),(1569,1058466322579603590),(1573,1837532977048485940),(1575,9150548933144977547322),(1577,1117024664621293736),(1578,1117015863091470423),(1579,1117015867252736089),(1580,100616455323795),(1582,7896134288640320413774),(1583,8634085150470546735193),(1587,15100993689),(1598,120410617364573),(1600,981886983818363015),(1601,129207314800794),(1603,113259362132049),(1605,824257699667894444),(1606,108202698242195238399959087),(1609,126457662332999),(1610,11806461172968749006865),(1611,100616052646035),(1614,70730646931632093517660294),(1618,136354877808745),(1626,1058472370632253579),(1627,846818694760842776950768074774),(1629,13355924648408021327914),(1630,10537345171),(1631,132503701938349),(1634,842273747646120104),(1636,1058466323049701515),(1645,103367622207080622914215958),(1648,120410617364555),(1652,114363102224523),(1654,1040449723772100783),(1660,8486430115490425069607),(1661,8265123242997524987979),(1662,9150620988537844391975),(1663,10336018567),(1665,12282183815),(1669,10738671763),(1680,1058470170803527819),(1684,8634058125025498710151),(1685,70730646931628243549544618),(1690,15100780694),(1692,7504788693721075031186426613301288),(1694,12282175521),(1701,1116992773615460380),(1703,842272098311438490),(1704,11812519982),(1707,108202661326189092844003375),(1708,8486150848334338334799),(1709,871584749912597875665628561425),(1717,1040455772226789511),(1718,1116992772810154000),(1721,1837521980522823709),(1727,1040432681274572938),(1729,85771571437601),(1731,13872496536165609562167),(1733,13825605679),(1735,16643465271),(1736,702640712008982556),(1738,111829881506892948957519927),(1740,108203104088588605979025455),(1742,1035907085978165295),(1743,9150639005135377129515),(1748,136349643186265),(1750,117657945514073),(1752,69521167673662056447795350),(1756,9150666047630171045977),(1757,128655343083563),(1758,1035937327380496551),(1763,1040432681274458250),(1768,1117005966950203439),(1769,10537279627),(1770,86321461862534),(1774,842273747645841542),(1775,8486466127797655748697),(1780,9150593952648576835612),(1798,16644964449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84c04c865111ed 0x30d43cd42138e06 0x338430446518e2a 0x141435c858f07d6) (w 0x20c66d483f29053 0x7423e8c7d118ad 0x1d943b4820d0a22 0x13e435784fd0c46)) (q (w 0x14441af41d182a6 0x1e6c1df8340841b 0x1ef437c877d1926 0x57e0af87428683) (w 0x1d0a0dfc1bf0e85 0x5ac3a141bd837a 0x5be0b7874282d7 0x1d0a0b0c1610e85))) (q (q (w 0x7b40e242218442 0x6ee0dd8742838b 0x1d0a0b6c16d0e85 0x87c3a1416382c6) (w 0x6ce0d98742843f 0x1d0a1afc6410e85 0x24cc3a143bf8abe 0x19064be87428abf)) (q (w 0x1faa419c9350e85 0x22b43a147eb83da 0x210e5838742907f 0x18fa186c1ed0619) (w 0x13c3a1463f83da 0x211e5648742809f 0x13d2318c1ed0c61 0x2fd43a144f583da)))) (q (q (q (w 0x21665f587429097 0x1d0a432cb570e85 0x203c3a1486d984e 0x21de53d8742901f) (w 0x1d0a43dcb6f0e85 0xf943a1487d967e 0x2276459874287cb 0x1d0a424c8490e85)) (q (w 0x30543a148a599da 0x22ae5a58742914f 0x1d0a0e1c1ed0385 0x7b442f48ad96be) (w 0x22660f6889890bf 0x1d0a336c1ed0cd9 0x23343a141f983f2 0x22c658b8742915f))) (q (q (w 0x1d0a2bbc5770e85 0x304c3a148b3963a 0x130e26187429183 0x1342344c1ed0d11) (w 0x30843a144d183da 0x19ce3398742918b 0x2ca466c1ed1b79 0x2cdc3a140b383da)) (q (w 0x236e4d9874291ab 0x1d0a1c9c3930e85 0x23b43a1455d8aba 0x15262a4874291bb) (w 0x1d0a21cc4390e85 0x7b434648e1961a 0x239660b87428d1b 0x1d0a247c48f0e85))))) (q (q (q (q (w 0x2e4c3a148e79916 0x1de63bc874291db 0x1d0a136c1ed04d9 0x19643a148ef984a) (w 0x12360f6848c8cb3 0x1d0a362c1ed0d89 0x7dc3a148f59a56 0x1f8e3f1874283ef)) (q (w 0x1d0a20ec41d0e85 0x224c3a141938326 0xbde17b87429127 0x1d0a0ccc1ed0331) (w 0x18dc3a1428d851a 0x134e26987428c6f 0x1d0a47bcc1d0e85 0x142c3a148f99626))) (q (q (w 0x23ee4f687428a17 0x1d0a447c88f0e85 0x8e43a1410b8216 0x33e06787428473) (w 0x1d0a490ca070e85 0x86c3a144d589aa 0x249665f87428437 0x1d0a43cc8790e85)) (q (w 0x41c3a145098a12 0x17e02f8742820f 0x1d0a122c2450e85 0x2e343a14927979e) (w 0x8f611e87429253 0x1d0a1aac3550e85 0xf443a1437186e2 0x24ae4ca874287a3)))) (q (q (q (w 0x1d0a22cc4590e85 0x3643a147838f06 0x14760f6851c81b3 0x1d0a300c6010e85) (w 0x77c3a141eb83d6 0x5de0bb874283bf 0xdb21b0c3610e85 0x78c3a1436d83da)) (q (w 0x169e2d3874283c7 0x1d0a0f6c1ed0691 0x6d43a143498c3e 0xc5618a8742836b) (w 0x1d0a30fc74f0e85 0x8b43a142418482 0x1d3e40d8742845b 0x1d0a406c80d0e85))) (q (q (w 0x17f43a142998532 0xca619487428bfb 0x1d0a050c0a10e85 0x40c3c6402b8056) (w 0x46c54c87008e87 0x1d6419087370232 0x1ee411647378ebe 0x1cdc3b045fd8bfa)) (q (w 0x18c42f883828e6f 0xc6c4014383861a 0x46406c822c8be3 0x206e0118d509007) (w 0x22342f981490859 0x98a497c4fd0c66 0x24bc47e8263825e 0x844173841a9267)))))) (q (q (q (q (q (w 0x1fec31e86c3042a 0x2210ac29f09f2 0x10744138d83110a 0x106e08f812b0e2a) (w 0x169249ac19b0ecd 0x4d454d493b85ca 0x24fe0718c82927b 0x1092193c373064d)) (q (w 0x51c1da82750982 0x8c0b083b10dea 0x89c04a811d10b6 0x52415e883d0502) (w 0x2bd46a883a104c6 0x18f4101863305ca 0x178413b87fb09fa 0x11540674161853e))) (q (q (w 0x3b44a788b9183e 0x47400480d501ba 0x245213ac8e3164a 0x223418d869109d2) (w 0x1a5417383b10bde 0xf7c10282070c66 0x1fec27e85050c7a 0x1ec435681530df2)) (q (w 0x14e40b0829f0ed6 0xa7c49741618bc2 0x11540118b68857b 0x321c00484251aa2) (w 0xdce47183ab13c6 0x11c6c385190431 0xb9c15e83730f1a 0x80c0e986c315ea)))) (q (q (q (w 0x1ec43fd84f90c7a 0xa7c2f085630efa 0x9dc08381610ed6 0x1e3404e88f083a7) (w 0x54c1d58281107a 0x1df43d886f900aa 0x814103863315ea 0x1ab43fd84fd0c7a)) (q (w 0x58414f876b03a6 0x41c20d40558f4e 0xc0c16282cc82c3 0xa0404a809d14b2) (w 0x16f43198519107a 0x1dac3d8815309fa 0x74e14f8743023e 0x1540b0874308ba))) (q (q (w 0x49202ac2770bc2 0x209c20e8009110a 0x1543d34161823e 0x86651c8b0a80ab) (w 0x9f202ac0550f81 0x4dc54d4287850e 0x265c1f2885a857b 0x852166c6e51076)) (q (w 0x2bd41668ca5125e 0x1fec31e8203042e 0x177c02a87bd053e 0x152166c86100aa) (w 0xb3616687bd0bbe 0xc8439a846316a1 0x19dc14f820d0e2a 0x32942b7420d8a62))))) (q (q (q (q (w 0xed410186af129a 0x17941f284f91072 0x1d3c08d88270042 0xb3408f805504ee) (w 0x243410687728607 0x41c1668743023e 0xc0c27c86c304ee 0x83602a85df0f62)) (q (w 0x18cc3b583bd1119 0xb140fa430389fa 0x188c4a481d10daa 0x13f4319815304fa) (w 0x54c14080951076 0xc0c27e863300aa 0x1d0c1068539053e 0x1542ef87b1059a))) (q (q (w 0x1e41f2800880ab 0x85c37b883b132e 0x1543e040798406 0x2644e1870080ab) (w 0x1b940a48281012a 0x17cc10182171aa2 0x11320e8c4fd0c66 0x54c1418233013a)) (q (w 0x204c01a832e813b 0x27469c41f58ec2 0x9740fa823505d2 0x82c43186a9063e) (w 0x18cc31184f90c86 0x83628286b909fa 0x73c0d7806f0c39 0x9f41408035001a)))) (q (q (q (w 0x6be0a98813111a 0x2234173814b1a71 0x6bc3b0823505d2 0x42a0d7c20b08ee) (w 0xa5c0fa410b8d9a 0x15ec10588630d52 0x188c27c86430eca 0x341ac41f589fa)) (q (w 0x179c0a982330506 0xe4165819d1a72 0x6bc180829b052e 0x2d9a006c2350e86) (w 0xfac27d86290a1e 0x254228844f0636 0x1a5427e86330506 0x98c57a41af8a0a))) (q (q (w 0x6b414e87150b4a 0x13f42fb8539125e 0x6ba181c76b059b 0x1c540a9878d08fe) (w 0x23fc14a87b1041a 0x13e432185b7063e 0x14e40fa87bd046a 0x19820d7c30300aa)) (q (w 0x209c372820d90b6 0x1d7c4d0871b025a 0x47c085432f823e 0x1cb412d80088217) (w 0x1c5408f88270746 0x1e9c09383738256 0xe860d78277020e 0x2424080a50051))))))) (q (q (q (q (q (q (w 0x1ef2014ccb50fae 0x188c27c8643001a 0x1ae427e85f70c66 0x6bc1d0876b0a0a) (w 0x177402a85b70a72 0x10142e3400d80aa 0x1e9c3d887bd0efa 0x19ac27c86830a72)) (q (w 0x206a0d7c4870a62 0x3b42d280090406 0x24fc641891d15ea 0x9dc00681af020e) (w 0x98c098834e8743 0x9643c6872d0532 0x1e9c3de879b04ea 0x1dac27c8683020e))) (q (q (w 0xa661d08277001a 0xef665e812f05d9 0x1c541d587ad0fe9 0x307c1de8dad080b) (w 0x1ef43be8c0f0b8e 0xef627c86830f4e 0x9dc08383a10532 0xe863fe89148533)) (q (w 0x106e28286950f62 0xa64336837b09c2 0x106a0d7c00d035e 0x13a43c68095064e) (w 0xb14307809d0506 0x1aa433882970e2a 0x62418f88ff10c6 0x1ec43de804b02a6)))) (q (q (q (w 0x188c27c86430a72 0x1be204ec4fd0c66 0x1cb4029878d0756 0x1df43cd82590c72) (w 0x6bc04e87b10f7a 0x14e414c87a703ea 0x27602a85dd001a 0x47c54d89c70df5)) (q (w 0x1e6c12c8372835f 0xcbc0d787a70f7a 0x6be04e8277020e 0x7d628286950741) (w 0x13840fa893f1791 0x6bc04e866d06f6 0x19dc08f873683eb 0x2743a181f50a62))) (q (q (w 0x1ec431c877c8533 0x340fa8299064f 0x7d60d7809d0e86 0x413e806f0501) (w 0x24014800b052a 0x1b940c4825b006a 0x1c6c3b2812d02a6 0x47c3af87611342)) (q (w 0x15427e86330c46 0x40c65a83a5035e 0x2c0044029813a 0x8cc0d1825b0002) (w 0x54c40984b30e5a 0xe8c3cd8259025a 0x1e9c3d887bd0096 0x13f431986230e86))))) (q (q (q (q (w 0x40c65a8029074a 0x60fa81af013a 0xd74270819b0a95 0x1f1c6ab81890aa2) (w 0x1d943ac815313de 0x13e4357875f0ec2 0x14c433584fd0c46 0x1d0c00085050d2a)) (q (w 0x419381af013a 0x2743a1800d035e 0xe12000c0550bba 0x1c5433c829d0132) (w 0x534069400b8ca2 0x2c1318af50e5a 0x8d43d3879b07e2 0x176c000400b8ed6))) (q (q (w 0x1794640400180aa 0xa609a841c801b 0x2234174814f0bdd 0xedc14e842f054a) (w 0x13f431984f90c86 0x1563fa8714806b 0x1c54037caf5085d 0x352a04ec1370266)) (q (w 0x24bc37981ad10ba 0x13f432185f71266 0x1ad413b853909f2 0x1312069c2770002) (w 0x159c25a85cb0c8a 0x1d7c3f787650ed2 0x53e10b85f2825b 0x34c0968d8f125d)))) (q (q (q (w 0x267435240d384ee 0x18f2096c133146a 0x34c0968af51b1e 0x34c0e8878c81a7) (w 0x34e3b28277156a 0xba417381790c19 0x18cc31e85f3111a 0x16820bcc23509fa)) (q (w 0xa7c14d8297035a 0x190c2fb86b902f2 0x8d42fc84fd0a0a 0x4279853901a6) (w 0x34c085832e81a7 0xa7c52684ce8347 0x36a0d6c11f046a 0x7fc141832b002e))) (q (q (w 0x3654272868f05aa 0x2fc0d6879907e2 0x18cc3a184f30a72 0x8d428286b909fa) (w 0x35445c84fe802f 0x8d414f84cf05b2 0x34c00080170f82 0x216a00bc76b0346)) (q (w 0x39c1118119118a 0x34e08f899d02c2 0x34c09280290df5 0x34e00b80010606) (w 0x5e06985df002d 0x1d92069c09900cd 0x58600b876910c2 0x27420d1c94907c1)))))) (q (q (q (q (q (w 0x141414d829705d2 0x6b63dd831f10c6 0x6b400b88610f79 0x13cc29c8161046a) (w 0x2bf20b0c0170002 0x22343f480d503e6 0x13f42678633012a 0xa7c3b581ad846a)) (q (w 0x163a0d7c161002e 0x54427285eb07ea 0x4fc2f382830c1e 0xe406a819d05b2) (w 0x17dc35c84ff0596 0xc0414d82970c66 0xe60d684fd0a0a 0x1d0c0d78769046a))) (q (q (w 0x4279853902c2 0x6762ef8161802e 0x1a5c026864f0d61 0x1e9c37c83ab0f1a) (w 0x1adc64a820515ea 0x5c279829f0ff6 0x17e436186430ac6 0x5843e080010ed6)) (q (w 0xa7c0d6404d833a 0x13400b876b0f82 0x13609a89be802f 0x7c0f084610d89) (w 0xc6c318416189d6 0x67604a80a50886 0x36e410282e70b91 0xa7c18f87fb0c7a)))) (q (q (q (w 0x1ac41a285bc835f 0xc7c0d787a11b72 0x1cc20d7c29f0f1a 0x2c620e8c2e90fca) (w 0x3f45f141f396aa 0x14ec0a383550b62 0x134c455800908c2 0x6520fac4eb10da)) (q (w 0x14842f080090a46 0x7d627588c103ea 0x58427981af0ed5 0x400b827703ea) (w 0x25430b42338f82 0x94c2064259823a 0x149c20487eb0286 0x13ac36b880913fe))) (q (q (w 0x263c6c3425b83ea 0x1dac17387a70d62 0x1fec361863d040a 0x1e3427984f9053e) (w 0x8cc2b181f502c2 0x1f0413b8001002e 0xc6407e8a808467 0x1b2c186849b06ee)) (q (w 0x96c4ff840900b6 0x58411981950dae 0x9dc00084eb03ea 0x18cc14340fd802e) (w 0x2e8a0b0c4fd0916 0x5842de81490a1e 0x1e9c3a1845d09d6 0x400b80fd053e))))) (q (q (q (q (w 0x3ec18641618f82 0x27fc204805b0d96 0x5840ca86d704b6 0x3f408f810303ea) (w 0x413b801709d6 0x1fbc1058364802f 0xb3202dc7650eb2 0x2f9207dc76b0216)) (q (w 0xc7c43186a9052e 0x190c35c82350f7a 0x13cc29c84f90a0a 0x5c000876b0b6e) (w 0x8d401c874281fb 0x14e407d80fd0ed6 0x5c2ed800109e6 0x245c1df83188073))) (q (q (w 0x2440281e107ee 0x27d4456892111c2 0x74207dc4eb154a 0xc7c354839505ce) (w 0x190c3de804b10c6 0x1dac07ec4f90d5e 0x13cc29c80fb0f4e 0xe400080170b6e)) (q (w 0x36b449e86f88217 0x1df426e8a5b042e 0x58634187a70f7a 0x5820e8c4090b3d) (w 0x9dc2db84f306e2 0x13ac46083bd09f2 0xe400080170ed6 0x3f402d41618216)))) (q (q (q (w 0x14e408581610f4e 0x400b85b709e6 0xc6207ec0170bba 0x42e00383f70332) (w 0xc5c0b0c5610385 0x2cb4129840b028a 0x2a9407d810b05e2 0x462085c4eb13ea)) (q (w 0x230431d80090a76 0x47c01c800109d6 0x3c4250419981fa 0x5040b041c38702) (w 0xddc18c852b06da 0x13ac36b81c3061a 0xc5c0a289a88283 0xbc4596840b04a6))) (q (q (w 0x1c1c1416189d6 0x5042758161000a 0x3f4081810b0332 0xe413b8001002e) (w 0x28a000c0170bb6 0xb9c479401788fe 0x18f40ab80710422 0x18cc4468c2b0be6)) (q (w 0x13e432186a909fa 0x38c10040398352 0x2541c5407181aa 0x43dc811d0fce) (w 0x1a0c63e8c0e8147 0x138c2c783eb09f2 0x1df411a85050d72 0x28c3de87b70f62)))))))) (q (q (q (q (q (q (q (w 0x8d403884fd0c66 0x3f63d3876b0002 0x1b4408783e9011d 0x11401e8d51119e) (w 0x5dc0a480b1009e 0x2540108283067a 0x2bd408e82630cc2 0x2bf416580d505ca)) (q (w 0x9dc47a819b12d6 0x427e85f70c66 0x42e07e876b046a 0x208401a82630e29) (w 0x42c3d8877d0f36 0xd63d3876b01fa 0x46406a809503fd 0xcbc07ec11f0236))) (q (q (w 0x1c40514035806a 0x1df46c7803880e3 0x138c2c785250d42 0x177411a85050d72) (w 0xe601a87b70f62 0x413b809d0bf9 0xb1c4394035806a 0x17dc27c86430d6e)) (q (w 0x27611a800109fa 0x1dac00080350071 0x3f43b540358f7a 0x105a01ac0350073) (w 0x28e0d3860b046e 0x54c5ef82ff1119 0x1edc3d882351016 0x188c31980350ed6)))) (q (q (q (w 0x1caa01ac00109fa 0x27447e82eb04c6 0x2762798179053e 0x1eb207eca61032d) (w 0x1df438a84dd1392 0xa7c27c810b8f4e 0x3f43de8179053a 0x1c207ec4f109e6)) (q (w 0x2c11a84fd0c66 0x2a846b9872c8017 0x303c26e826308b6 0x1e9c3be871514b6) (w 0x13e400580718d06 0x5e414e8297053e 0x27407e878d0f7a 0x1dac000803509e6))) (q (q (w 0x2c2ee809c8017 0x2e01c80350ed6 0xe63d9820b0cb5 0x352a04eca790339) (w 0x82c40b848315ce 0xe6c17584f90c86 0xeac4a440fd84ee 0x1ca43dd87fb035e)) (q (w 0xe44ad80d501fa 0x13cc13b839b05d6 0x1e3201cc4f90c86 0x4bc17e8117013a) (w 0xd1c1ca80550efa 0x9dc3d380390b6e 0x1abc01a84f309e2 0x17dc24485310cee))))) (q (q (q (q (w 0x1aa42f7895b01aa 0xb9c27c86430f7a 0x8d4025880b05d2 0x427e876b0f6e) (w 0x1ef440b817d0016 0xd600584f90c86 0xb6201cc0010f6d 0x6944ad831101aa)) (q (w 0x2c3b580350072 0xd655d81aa8017 0xe604a855b1251 0x145a04ec83b132e) (w 0x6aa07ec38f083e 0x329410a414188fe 0x1dac3de800b0f82 0xe601c811882af))) (q (q (w 0x58608f80010236 0x844152846b0fe5 0x15438a84190952 0xed40548591084a) (w 0x364027811d0f36 0x2c13b82750b3a 0x1ef435484ed0ed6 0x13e00084f90c86)) (q (w 0x2bd437c82170611 0xf1206cc12f026a 0xa942f68a89082a 0x15438a8dad0b1a) (w 0x13c0bbc78d01b2 0x1a0c321876b1006 0x4298867709f2 0x98c202404f8f7a)))) (q (q (q (w 0x2c13b859d1042 0x1df43de800109da 0x247c1bc4179809e 0xcac5428adb07d6) (w 0x1f1c02886f901b2 0x1e340238dad1926 0xeec60784a502f2 0x1ef4027877d0b8e)) (q (w 0x13e434186430f62 0x13e00085310cd6 0x1dac40180f902ed 0x190c3de804f0bc2) (w 0x14c433b84f90d06 0xeac03740d98002 0xa02037c4f90216 0x117c0388051052e))) (q (q (w 0x35440a4806f0f1a 0x303c10182170df2 0x1df42e383bb09ba 0x1a0c319866b01b2) (w 0x1ef427c84fd0a62 0x13cc2f085b70ed6 0x1ec2027c7a7009e 0x1ef410587b717be)) (q (w 0x13c3b584fd0c46 0xdac21240518002 0x29e429f803301b6 0x9e43c684e705a2) (w 0x504329860f02a2 0x4fc2f385ef0312 0xa6c3db8dbb0efa 0x1a8426e82e705d2)))))) (q (q (q (q (q (w 0xc7c02a83950c46 0x13e427e852510c6 0x17842db876b0016 0x82c02884f30002) (w 0xce3d387bd009e 0x49c38a82630e59 0xcc027c7a70256 0x1462f887348067)) (q (w 0x31439a861302b5 0x1aa438a878d0bce 0x1ef413187c1025a 0x19dc17382e915ea) (w 0x14c431e86430c66 0x13cc01984f909fa 0x1563b58d8f02ae 0x1be099899d0459))) (q (q (w 0x409b803917fd 0xcc2ee80548073 0x1541fc87bc80ab 0x1542ee803280ab) (w 0x18cc04e803280ab 0xca038c00109fa 0x13f43198d8f0072 0x1be409487148073)) (q (w 0x363c01c8071013b 0x2b4c5d4403980aa 0xcc2ee803880ab 0x1c3c09087288073) (w 0x133c03682d080e3 0x182401b88f106b2 0x17bc2f3869109ce 0x2f7c0c4800f0296)))) (q (q (q (w 0x1edc17382e91b76 0x1dac005820b08ee 0x13f431184f90c86 0x363c3de80390002) (w 0x472005c0330bba 0x177c005400f9252 0x109407e84468067 0x98c6d48a010b7a)) (q (w 0x1adc1748af505ce 0x1e9c3d887c1053e 0x13e4361864304ee 0x177c00585db0ed6) (w 0xa456840378016 0x2c0b0829f11fa 0xdc27e86330073 0x1f0434b81d280db))) (q (q (w 0x176c01b806d0206 0x16f2019c0330016 0x98c6d48425131e 0x1af41748af505ce) (w 0x1e9c3e0829f0d6e 0xcc279856304ee 0x1dac00584f90c86 0xe201bc00b0bbe)) (q (w 0x13f401b86330bbe 0x6042da40398016 0x1b6150814b0b7a 0x18cc15180510189) (w 0x146298867709fa 0x4142f7830f1895 0x202c36a8229040a 0x147c18785a8818b))))) (q (q (q (q (w 0xb9c2f7869d0d7e 0x170c03680c505d2 0x1b0c3d386971b0e 0x6b40d2829f09f2) (w 0x13cc2b1829f0ed6 0x1d0c081800b0066 0xdc00081130072 0x176c00585df0f82)) (q (w 0x4a438640018016 0x5bc575400b8de2 0xde00087568067 0x1c5c42583e903bd) (w 0x4c406e800902d6 0x1a6201cc11d0236 0x1b63f383b306fa 0x5ac38b81f71121))) (q (q (w 0xe2062c003000a 0x1de42c340398f46 0xacc0da813c81b3 0x22bc43d82b901b7) (w 0xdc3bc811b0072 0xb244f040fd8bc2 0x141435c85310cfe 0x4161f885250d42)) (q (w 0x2bd42d289351081 0x2e4313803901aa 0x44e3dc88be8217 0x47404a80a71759) (w 0x1e343d38c9d1202 0x14c43b586770216 0x178400d811301fa 0x21e447340fd806e)))) (q (q (q (w 0x284c2c985d48217 0x2b423f8291089e 0x36a056c39d0572 0x125443d88230072) (w 0x6c45780090ef2 0x123c056813c81b7 0x2408d80391286 0x6c13480b90c4e)) (q (w 0x16b425b88ca8073 0x29c144859b027a 0xbcc10d8891004e 0x11401f8375023a) (w 0x1c48081190216 0x280c01c85e3193a 0x6c08980db09da 0xe62f080fd006e))) (q (q (w 0x6fc0ed82b30481 0x5b418a889d1aa2 0x33a40318782807f 0x35443f381b30232) (w 0x5b444e803f1252 0x178401c80370036 0x23c179810e815b 0x233c1f486d1027a)) (q (w 0x464674803d00c6 0x22446a887e70c3e 0x3ec30084591252 0xe4056803702da) (w 0x47c58f40398bc2 0x43ab803d8e76 0x1de408d408f8072 0x36e3ab80ad823e))))))) (q (q (q (q (q (q (w 0x23c07dc9010231 0x23e01c8103023e 0x40c08f80fb0459 0x43e494811881fb) (w 0x1d5c047816d015a 0xe60008039023e 0x290c0a7408f8bba 0x1f02093c7650dca)) (q (w 0x193438a872d0c22 0x20ec0938d3509fa 0xdc01c877917fe 0x406d80390bba) (w 0xab463381d681b7 0x1f042d2817f054e 0x1a8457a876b0c7a 0x23c28285250d2a))) (q (q (w 0xdc01c800100de 0x23ac611408f81b6 0x4a613480b90012 0x3274022875b11bd) (w 0x44c57a81290bc6 0xdc055808f00de 0x36c07e80db0072 0x24a44b98ce880df)) (q (w 0x5b406d88910fce 0xe60378039006e 0x22f43c781050f3d 0x178c1ae801d0ebe) (w 0x1e9a037c0ab0f1a 0x36e01b808f803a 0x177c01b8779018a 0x37430a41298072)))) (q (q (q (w 0x189c43e800910f6 0x2ac2ef811300de 0x176c01b80390252 0x874085406f8072) (w 0x42e01c88b3028e 0x4a664e83510011 0x2e94132815f0ce5 0x314004887b0102)) (q (w 0x3163bc8577023a 0x46c3d1848f0279 0x214405c86271206 0x44c09480070216) (w 0x31405584ed0bbe 0x1be01b806f0072 0x2ae03780d9006d 0x1f9c6a8857d06bd))) (q (q (w 0x212434f80d99502 0x5b401c80ab09e2 0x190a055c03700de 0xc6c62b830b1326) (w 0x151c04a80a70406 0x3c6a8806d0fce 0x284194878d1122 0x142c14a816d018a)) (q (w 0xdc01c806f0156 0x3f2007c0390bb6 0x40078757015a 0x13c406c884880db) (w 0xe4036816d015a 0x400787570206 0x3140b6810e80df 0x1d5c08f803900da))))) (q (q (q (q (w 0x3e0378001001e 0x2d408e8b631471 0x1e842b4879c8073 0x3834036c4f90d5e) (w 0x1be303800f0a72 0x189c214807f0c7d 0x1f3418f40a18172 0x2bc3de8bff10c6)) (q (w 0x3c27c86af0012 0x278406a89128157 0xd7405587990012 0x2843c68cb50bc6) (w 0x14c433f84ef0cda 0x3c29c803700de 0xc00280748143 0x13bc33680370142))) (q (q (w 0x1e92037c06f001e 0x2e41fd406d80da 0x2bc127842880eb 0x1d4050ccb50012) (w 0x3c29c8e0d00da 0x7ea036c06f006e 0x1b405a85e11a6a 0x226423c406d806e)) (q (w 0x1b408f8103196a 0x1ea2036c00f006e 0x13e435787b30ad2 0x12343fc8bd880df) (w 0x2ffc09c81271292 0x1c5203ac11b1a6a 0x622055c31f055a 0x10a2056c31f02ea)))) (q (q (q (w 0x2e431380c59866 0x316062811c81b3 0x290a037c06f0f69 0x1d7c18f8075014e) (w 0x1ef203ac7650ed2 0x1d406280a70156 0x3c036806f1c1a 0x1b92055c7c1006e)) (q (w 0xc7c24b8a4315b6 0x13e43b2876900ea 0x89c05687bc80eb 0x188c03a81a512ee) (w 0x35405a806f09fa 0x3c05580b5023a 0x22037c03700da 0x287c057800b00aa))) (q (q (w 0x2e3cf811f0236 0x1c8a03ac85b0199 0x2ae07380091ba6 0x2b3404480551459) (w 0x1d45d082eb0156 0x287c08c80af01aa 0x3834005811f0236 0x1b401b806f001e)) (q (w 0xdc037811f149e 0x12408084ca8017 0x217433184ab01ae 0x14c4427860505d6) (w 0x36a024c4f90c86 0x1caa02ac00b0bbe 0x1c4c10488b7025e 0xf7c3588a890dee)))))) (q (q (q (q (q (w 0x1b6298884f076a 0x1f0437c8be70e29 0x345b1812f00df 0x2d408d800f157a) (w 0x1e9a006c03700aa 0x46c007800d00da 0x177c3b588a10f1a 0x2c02a8037016a)) (q (w 0x25dc2d58342801b 0xfac3db87b11b76 0x19dc276845d087a 0xc6c1d7835d0a62) (w 0x46c3c6806d0762 0x3c006811d01aa 0x2c450876b016a 0x18843e08055006e))) (q (q (w 0x3ec01e400b8016 0x2c08f81030eae 0xe44498400b8002 0x162c2dd88570d0e) (w 0xb1434886ab09ca 0x188c35c815d0bde 0xb9c17482ab0d5e 0xc7c27c84fd0a0a)) (q (w 0x5ea006c20b10c6 0x218c18f862305ce 0x255a01ec20b09fa 0x109452183cb014e) (w 0x1d9432e875f063e 0x2e7202ac00b001e 0x3b446189450a06 0xdec5168009135e)))) (q (q (q (w 0x299c007866d0f72 0xf3c005406d8016 0x23452f802c80eb 0x1c5414a80a7025e) (w 0x824232864d0616 0x242c3f086f90d16 0x299c00783b507be 0x19bc00a402d8016)) (q (w 0xf1c1e186430c56 0x82415684650616 0x21bc37086f90e2a 0xb4506800901ba) (w 0xec1f884a7183e 0x13cc00783a50f36 0x1e340368a670a72 0xdc00586a700ea))) (q (q (w 0x4bc50f40158bc2 0x5600a87a6805b 0x1f0201dc85b0dc1 0x7b41924015802a) (w 0xdc00a800b001e 0x299c45f40158bc2 0x1b63dc80370016 0x22a43c6833f0f35)) (q (w 0xe943538425076a 0x1d6036800b09e6 0xec3e8833f17ad 0x1e64024872b10b6) (w 0xe9403680750ed2 0xdc0058a6709e6 0x11c4212403b8f4e 0x1a9c01d87b900b2))))) (q (q (q (q (w 0x10c4403406d8016 0x1ce400440758812 0xf2046c7b900ea 0x1e7c3d080ab834a) (w 0xf43dd40cd8002 0x154066806d1b3e 0x13cc0078001011a 0xec01b80150016)) (q (w 0xec404a8958802b 0xa5411f40559846 0x1540048a1510de 0xed446888a90f1a) (w 0x1642128677183e 0x2c00786a70a62 0x1f0400a803b006e 0x343de40158f4e))) (q (q (w 0x13cc00780010ed6 0x542ef800b0a72 0x340f68194801b 0x3600a800b001e) (w 0x1d9418f8c671485 0x1ef405587b68077 0x13cc00780010076 0xdc00a800b001a)) (q (w 0x2e3e080150bbe 0x197a006ca1f0df5 0xee5278015992e 0x5402cc11f0019) (w 0x1c5200ac11f149e 0xec3968121143e 0x40058757023e 0x28643e58c288017)))) (q (q (q (w 0x21bc004403b86fe 0x144c2a9406d9ba6 0x29543438557094e 0x1b437c83cb0a0e) (w 0x12641ca82e915ea 0x1ef4025879b0f62 0x190c298884f0036 0x2c00784f90d5e)) (q (w 0x19b429c876b0f4e 0x12e01b84ef001e 0x1e6c6d6815507d9 0x19dc0c4803d0782) (w 0x213c4c484fd0c46 0xc43dc87bd0a62 0x25405780a70012 0x69406c80c50f1a))) (q (q (w 0x3c00087a70f6e 0x1dac02580370036 0x11cc3e540318016 0x1654020854d089e) (w 0x10a408e837f0076 0x6c13480b90012 0x3c01b801b0142 0xcb201dc00b0062)) (q (w 0x374c06c86e11b5a 0x1dac00487b70136 0x1ef44318af50036 0xdc00787a70016) (w 0xc7c14a8a150076 0xc401b800f0f7a 0xc7c14a8b708063 0x374c370834e8077))))))))) (q (q (q (q (q (q (q (q (w 0x1e344318af50136 0xc400d800901f2 0xdc00787a70016 0xec00740318f7a) (w 0x176c01b80310f7a 0x3e00585dd0016 0x43ab85dd0029 0x1be2005c00b001e)) (q (w 0x17cc57a82171002 0x115413582950c7a 0xc543ff80b9084a 0xfc01b80b91c1a) (w 0x2db401b802b1c1a 0x270c37c400f8016 0x1ec438a8047014e 0x13e43418a890efa))) (q (q (w 0xee0058b6c8063 0x109401886011b59 0xf63c6800b0076 0x3e01b8e0d001e) (w 0x2e6442287db0675 0xdc05c802b0016 0x1d042e9844e807f 0xfc0b688a51092)) (q (w 0x13c470680370172 0x2c3be403f801e 0x1041dd80308083 0x13c401f878d0fc6) (w 0x3e01b800b001e 0x2a740b688450675 0xc6005802b0172 0x1c22007c00f0f79)))) (q (q (q (w 0x1bb45628c550cca 0xfe3d2881d0f9e 0x14f2007c00f0f4d 0x11540f385c111b2) (w 0x1a5443188cd08a2 0x52427c86af0a0a 0x2e418f82950522 0x1eac1dd8b96808f)) (q (w 0x140c2a78d9f0866 0x21a402180df0752 0x50c0238a671b8e 0x624546819b04ae) (w 0x188c14881490c4e 0x218c27e8295039a 0xdc05c800b063e 0x38c57a4043801e))) (q (q (w 0x50c05c88cd0752 0x1b2406f8b96808f 0x11c2798dc700b6 0x1fc0c48257039e) (w 0xa4414786270292 0x82c18f8863052a 0x3c27c84fd0c46 0x16dc01b80b90016)) (q (w 0x11bc3ac40438086 0x213c2278c0f07d6 0x190c32584550cf6 0x307c57a8499093a) (w 0xd92023c20b0016 0x12e1dd820b0866 0x29e428a8635055d 0x171c3438a8906ca))))) (q (q (q (q (w 0x218c12e83950776 0x16e10584f9063e 0x16dc39f884f0082 0x4021878d1c1a) (w 0x1fca007c7bd001e 0x1e9a021c4af095a 0x2ec004400f801e 0x71c42c407f8f46)) (q (w 0x1092046c96f0582 0x2e44cd803b08aa 0x307a04dc00f006e 0x26c01d859100fe) (w 0x3c01b82690172 0xdc01e8e0c8077 0x129424e403b8076 0x38c2768a1715ea))) (q (q (w 0x36c44e7843708aa 0x2e4201899b162a 0x10201ec00b0f2e 0x11c40086f900a6) (w 0x3834105803d008f 0xec00780370172 0x1cfc427805a807b 0x16e2db80410002)) (q (w 0xec01e878d1c1a 0x2c545208868807b 0x11c03fc0b90806 0xf401d80370172) (w 0x16c2f0400f801e 0x1ef401d800f0f1a 0x14f42f9400f8f4e 0x1b04018403b8b4a)))) (q (q (q (w 0x22dc395403d8016 0x1562023c0790dee 0x2bd439685a50c22 0x17e4321800f057a) (w 0x3c36780bf008e 0x11e01b803d0ed6 0x14d43fb89230ef9 0x11c3d887b70f82)) (q (w 0xdc01e878d0016 0x2d40578866807b 0xf4023c83b132e 0x1b7a01ec037001e) (w 0x49c2f98411042e 0x207c14a882f0e2a 0x20ec19d84910102 0x3c01580b91732))) (q (q (w 0xf427e864d006e 0x119c372405b8016 0x2c3b487590ec2 0x14d4463803a80f3) (w 0x190403480088077 0x22ec009814905f2 0x1bac19089fb0a86 0x78c01d82170dce)) (q (w 0x19fc33b86690a72 0x4e29a87f70a62 0xf241b48323010d 0x4144fb838903b2) (w 0x236461685a50ade 0x1dbc10b85ff09c6 0x2c00086e70eea 0x193435188c70a4a)))))) (q (q (q (q (q (w 0x14d43fb851109fa 0xec49184488077 0x231c00585110026 0x1caa009c5350fee) (w 0x1bdc10b88b71a6a 0x1c2a009c83b0026 0x169415687d304c6 0x1ebc37782170be6)) (q (w 0x231c41d80790026 0x195c33340138a6a 0x377c444403b8ede 0x273401d83210caa) (w 0x4c04a80a70077 0x14c433b805b0f1a 0xdc005800f007a 0x177400740138f7a))) (q (q (w 0x85c3e985a4807b 0x1b9c5cb862c80b7 0x101c33140698016 0x1bac36f82eb01ae) (w 0x3c2ee80128103 0x2e1c132808c8027 0x2e41778db10b46 0x2c00087570806)) (q (w 0x7ac03a8008810f 0x2d4433408d83c6 0x1caa04dc83b132e 0x1b72050c6f707de) (w 0x83c5de846318ce 0x1b0c33b80a10a22 0x13e42988069118e 0x1e343b584ed0a6a)))) (q (q (q (w 0x13b45c880bf0136 0x4c0438037011a 0x16c3774069801e 0x2e4404d80bf00d2) (w 0x3c01b808d09da 0x3c2ee87bd0026 0x4cc40f865e80b7 0xa542b5406983c6)) (q (w 0x2bd42d2863d0406 0x11e2034c00f00d2 0x21e099881f133a 0x2e46278a430b89) (w 0x1e4288883b158a 0x213203cc7690ec2 0x13f43268af50f5a 0x265c1e68a2c811b))) (q (q (w 0x2bd4046884d1076 0x193429a88c700f2 0x21c27c86c309fa 0x8ea03cc00f006e) (w 0xa9c24984ff0342 0x5fc1b180d7102a 0x1e543dd87b3109a 0x1ca421387650eee)) (q (w 0x404380790f7e 0x14c433f84fd0c9a 0x16c01b800b00d2 0x3c2ee800f0026) (w 0x16e00589c08027 0x2ef437c40698026 0x19244638dd10a22 0xbac6c840798016))))) (q (q (q (q (w 0x367400980790932 0x11c05f80690082 0x2eec0078013006e 0x4c005800f008e) (w 0x10600785dd006e 0x1d845218c4f16b5 0xbac3a840478ed2 0x11c03cc863063e)) (q (w 0x11c0c687ba808f 0x2444d8dd3143e 0xdc09c8a4f1132 0x2a72023c00f0026) (w 0x2cc1d4833b0046 0x14f2011c00b0172 0x14d446387b10682 0x294c69a8078811b))) (q (q (w 0x1a4009800f0172 0x2346e84069806e 0x4c0058863063e 0x11c5dd80690f1a) (w 0xf402080130016 0x21c57a85d88027 0x1ef400780370026 0x2c0008b60801f)) (q (w 0xf650f80e68027 0x47c527806d0019 0x106000800f0eae 0x1cb40908c670e29) (w 0x10408f8a4f00da 0x106000800f0eae 0x40078d3d0ead 0x3e0078041013a)))) (q (q (q (w 0x5ac04740418bbe 0x3c1118d51006e 0x1a0c25e87a6808f 0x72034c00b09f2) (w 0x1a43d3878d0056 0x227c3d3402b806e 0x13e403cc00b0d06 0xae023802a810f)) (q (w 0x11e27c86830979 0x2b6c2078bc50011 0x1c52046c0a7026a 0x1745b18af50b32) (w 0x1f0404684f90c86 0x298c42f844e811f 0x1a41f9878d08aa 0x1e9c0478a77014e))) (q (q (w 0xdc00584ef001e 0x1e9c04788310056 0x1c32034c0370016 0x2e843b187270c22) (w 0x47457a876b01aa 0x190c02e80b516c6 0x23e04687c109f2 0x26e3788b950e4d)) (q (w 0x2763738b950e39 0xbac3318a3d0595 0x69404e80530dbe 0x17dc27c86430136) (w 0x374204dc00b09fa 0x234c04d40a18016 0x28402e80b50ed6 0xdc03487a7011e))))))) (q (q (q (q (q (q (w 0x2d8c60f40698056 0x1e343e0805d09ae 0xdc39f884f0046 0x1c0c5f386e6811f) (w 0x2ae2df8d588137 0xf5c055802d0135 0x23c050845d0d62 0x1a4011878d0f4e)) (q (w 0x8e005802b006e 0x51c251854503f1 0x3b41b08b9d0fc6 0x190400480af0192) (w 0x299c007800b11f6 0x32c160402b82da 0xd8462c81c900d3 0x1f8c05c8031114a))) (q (q (w 0x5b401584f11396 0x3c011800b006e 0x12ac06b80ce8057 0x1bfc38c846d05d6) (w 0x1d143a687550e96 0x2314106827102da 0x3c00080290446 0x26e41a68338811f)) (q (w 0x272c2a0858107ce 0x7e441f8529056a 0xd845ce814711de 0x19041208009015e) (w 0x299c007800b11f6 0x1a462c409b82da 0x229439e844f06c2 0x14343f180b90062)))) (q (q (q (w 0x5b404d84f11396 0x2c015808f006e 0x35fa015c00f0046 0x1c540538135081e) (w 0x2bd431e8295055a 0x8c01b8a6700da 0x29c3f840318f82 0x299c009800b1062)) (q (w 0x8c01580310026 0x4d444d40138f4e 0x37a2018c6d9090a 0x402024c9410092) (w 0x198c2238591029a 0x1cb46058af510ba 0xc427c86030c86 0xdc0118a6700da))) (q (q (w 0x1e2034c7a70026 0xeb400480df0dc2 0x1a4011803714ce 0x14c040402389f2) (w 0x13e43218049014e 0x2c1eb805b013a 0x4c015802300b7 0x1a44358069006e)) (q (w 0x3c2ef800b0056 0x39c5278dd48027 0x1d5c1d68d3d023e 0x8e02080010026) (w 0x4c00080590ead 0x1c2a009c0410046 0x8e381870713f6 0x4e00785db0025))))) (q (q (q (q (w 0x81c10282a70085 0xbac42e863d088e 0x10605c8b148057 0x38c02082590f19) (w 0x10462b87a70026 0xdc07186e10026 0x100c30a8db08083 0x4c00580370172)) (q (w 0xac5ec40438082 0x23242b6877c8057 0x254053804518ae 0x21dc434811d11be) (w 0x18f410182950e2e 0x10c3c680750b4a 0x2bd40058013006e 0xac3e040598082))) (q (q (w 0x290c30d877d0772 0x2c25e808d18ae 0x18f427c86830f1a 0x234384402b95ea) (w 0x1d7c39186ed0c22 0x1694104802b0f4a 0x13e43218af500b2 0xae0218041006e)) (q (w 0xeac27c839700f1 0x16601c801c8087 0xfac03b821900b9 0x1641eb8455089e) (w 0x2e4298867f0016 0xbac1cf81cc80bb 0x1d7c39185fb130e 0x190c015804300ba)))) (q (q (q (w 0x1e2021c03709f2 0x16425e405d805a 0xdc27c86830056 0x2e021878d0016) (w 0x17401cc03900d9 0x10e27c80370056 0x13fc384822715b9 0x261c1758611052a)) (q (w 0x1d7c02187230bf6 0x13e4321800b0f4a 0x3c2ef802b006e 0xae62b86168017) (w 0x103c0788095014e 0x1e9c31e82951b8e 0x1e340208af500ea 0xdc005801300fe))) (q (q (w 0xe401680868083 0xd22016c0370082 0xdc007800b0026 0x2b14024400b805a) (w 0x1e9c02d84470062 0x10401b802d183e 0x2e00785df0016 0x23437d40139106)) (q (w 0x2c3ab8013024a 0x4e00785df0002 0x4c08f80390079 0x3400580010eae) (w 0x40058757023e 0x1ec2000c00f0bbe 0x176c000400b8f86 0x361618001801e)))))) (q (q (q (q (q (w 0x2032007c92b0001 0x39400081bd06f6 0xe941bd858509de 0x13bc17b40138002) (w 0x24c000402d8002 0xde10185ce8063 0xb8c4238a4b17dd 0x1ec201cc001165e)) (q (w 0x91c000403d89c6 0x10e0dc80008083 0x2024c1c10001 0x20d40004059837a) (w 0x17607b800080b7 0x2034c0f50001 0x3bc000406d81e6 0x1de16b800080eb))) (q (q (w 0x203cc0e10001 0xb6c000407f81d6 0x21e16f80008103 0x2046c2e10001) (w 0xb8c000408f85ba 0x26e12680008127 0x204ec1b10001 0x94400040a18376)) (q (w 0x2ce12580008157 0x205dc1b70001 0x221c00040bf912a 0x3264c68000818b) (w 0x2066cb4f0001 0x274c00040cf9086 0x366482800081af 0x206dca1b0001)))) (q (q (q (w 0x211c00040dd953e 0x386603800081bf 0x2071c00d17f9 0x219400040eb97a6) (w 0x3be407800081db 0x2078ca8b0001 0x331400040f397d2 0x3de664800081eb)) (q (w 0x165a07dc35b0001 0x2adc00040fd801a 0x41650580008203 0x2085caad0001) (w 0x22c4000410f9636 0x4a644b8000824f 0x2095c8d70001 0x353c000412d8986))) (q (q (w 0x4fe4e280008267 0x20a0c6890001 0x3484000414b89a2 0x53e4c88000829b) (w 0x20a8c8d50001 0xe4c000415592c2 0x56e483800082af 0x20aec55d0001)) (q (w 0x18bc000415f91ba 0x3a6074800082c3 0x20bac8e90001 0x152400041779492) (w 0x5ee211800082f3 0x20bec68d0001 0x2424000417f8a66 0x6365a380008303))))) (q (q (q (q (w 0x2072c0e50001 0x19d400041978992 0xbe01780008333 0x20cec8ed0001) (w 0x2d7400041a18e66 0x69e0ee8000834b 0x20d4ca870001 0x1d7400041ab937a)) (q (w 0x6be32c8000835b 0x20c9c1930001 0x4ec00041b19126 0x6ce12f80008277) (w 0x20dac28d0001 0x34400041b78c6e 0x6600c800081a3 0x20dcc1cb0001))) (q (q (w 0x1d2400041bb91ee 0x6fe47c8000837b 0x20e0cb2f0001 0x2f0c00041c38b06) (w 0x7262158000838f 0x20e5c88b0001 0x249400041cd911e 0x75e284800083a7)) (q (w 0x2042c0850001 0x914000405f80be 0x76e493800083b3 0x20eec8810001) (w 0x110400041918322 0x78e1e8800083bf 0x20f3cddd0001 0xcdc000417382e6)))) (q (q (q (w 0x196032800083d7 0x20f6c8250001 0x342f440018b4e 0x7de4198146801b) (w 0x7460e6805b03a1 0xcaa0fdc21f114d 0x228400c41ff9926 0x82621685a48403)) (q (w 0x7da106c5ab0f69 0x1df20fbc1d30382 0x78a005c7a70016 0x55c0a7819d09de) (w 0x5ac145414f80b2 0xbd407980090376 0x237c10e80f50102 0x3a40a7805d00d2))) (q (q (w 0x73202ec05903f2 0x1242074c6c10e2e 0x1409382e508a6 0x2845f780e9152a) (w 0x2b8a074c1bf00ba 0x3ce2ed809b020a 0x88407a893b011d 0x3cc0748203043a)) (q (w 0x354202ec05d09da 0x246407640e99a52 0x1dbc5ea879481e7 0x3cc06f80ec820b) (w 0x2460488a5a81bf 0x5fa06fc4ef01bd 0x1f0427e829f0c9a 0x80400e40ed8eae)))))))) (q (q (q (q (q (q (w 0x2740b981cc81e7 0x45c08481b4824f 0x704525807b105a 0x5740ab81510352) (w 0x1eba03dc06d00b2 0x19c3424109841a 0x66c084845d09ae 0x127c25285e103ee)) (q (w 0x254013875706ba 0x1b43c6811d1702 0x1084277805f00f6 0x17c03d81db00da) (w 0x66c2d5406789de 0xb940e180e106ba 0x19c3ce879f0da6 0x2774277805f00f6))) (q (q (w 0x18c08d406780da 0x5ec1d881bb044a 0x7942ba81af001e 0x41c0bc80df11be) (w 0x175a007c4ef00b2 0x175c3cd40638956 0x35403dc78d183e 0x8408e80df80f2)) (q (w 0x3c0c98c9d16a6 0x1942084c05f00ce 0x1edc29b8c1f04c6 0x1df43cd83f10eae) (w 0x3c28288750f1a 0xfc413d411780be 0x1e7c3b883211302 0x45c3a6879d0f1e)))) (q (q (q (w 0x42428288750d72 0x17c033800f0f1a 0x2d4c45a8c9c80cf 0xda084c05f0326) (w 0x167c02d83e519fe 0x13b43dc811d004e 0x45e033806d0062 0x17c62b8cff0001)) (q (w 0x2540e5400180da 0x10240008258829f 0x17c3c6899f13f2 0x19c036803109da) (w 0x75c67f87088003 0x1b4c43a82e50e6a 0x19c02f878d0a0a 0x1dc419087a50e9a))) (q (q (w 0x1e3408b80010f3a 0x1b44ee806d00be 0x13b403b8b2c8003 0x3274010811d000a) (w 0x64c47a8b5300be 0x3b6033800101da 0x1a6c11387ed011d 0x45e67f811d03aa)) (q (w 0x7320a8c4ab1861 0x6fc33e811d013e 0x45c0eb82e50d6e 0x19e27c864300ce) (w 0x2b6c08bcc57088d 0x1e405f84bd183e 0x1a0c3c6875700ce 0x17c076800109f2))))) (q (q (q (q (w 0x209c05f40018f4e 0x6ec3a740678232 0x13c00040ed8212 0x3b6076811a8003) (w 0x1e0435786c3007d 0x38343b884f900be 0x1b4089805d0f7a 0x1c4201fc001032e)) (q (w 0x47404a80a718ae 0x3cc3c7878101c6 0x17c1d2820101ca 0x76681801c80bb) (w 0x1dfc3b681510e3d 0x18c38e40f38f0a 0x8840d940638ede 0x9c44488d51027a))) (q (q (w 0x18c1dd87bd0372 0x14c433f80f30d66 0x5ac52780c901de 0x1d403f8009016a) (w 0x17c00e80d500f2 0x16e42c4401d80ba 0x1fdc1f8854309ee 0x1e7c29a80d109c6)) (q (w 0x1e74190878f09da 0x6dc07140638f02 0x1e943b880630062 0x17c01f805d003a) (w 0x600080150002 0x1a8c62f893905f5 0x167c3c685350c2e 0x24511819b167a)))) (q (q (q (w 0x13b43dc805f16ee 0x2e041ae80950026 0x76036811d004e 0x129400e87c90bc9) (w 0x1b408e8027093e 0xfe0368030803b 0xe40ed8aaf0399 0x17600e803f00da)) (q (w 0x2f40e3812f11b5 0x72c08c8161039a 0x17403681d700be 0x317202ec01d007e) (w 0x1e3419586170876 0x72c1f5809500c7 0x1740018cff17de 0x1b402f801d007e))) (q (q (w 0x8464e401d8f4e 0x64c08e803116a6 0x117c26c403f80be 0x27c0e681a880bb) (w 0x17408e80950046 0x17c29886770f1a 0x236a05ac01d007e 0x734596805b00d6)) (q (w 0x167a035c05f013e 0x1ac05e80ab00fa 0x17c05a81d7023a 0x1ae00e803109da) (w 0x2fea02ec05d0045 0xb4c1ff84470cc2 0x33fc2ed89890dfa 0xfc27c806b0d06)))))) (q (q (q (q (w 0x7402f878d0002 0xed460f8590807f 0xeba035c1af0762 0xed43c887931022) (w 0x17c3c685910bae 0x307c59688f50336 0x1ac27688f500ee 0x1e406a801d00be)) (q (w 0x1ae01f807500fe 0x43ab85db0779 0x1ac01f8075003a 0x254052805c803b) (w 0x13c00e87a6807f 0x4740d88a2c803b 0x284519405d803a 0xa543b385f280d7))) (q (q (w 0x1d403f887b024e 0x54000801d00ba 0xf44144001803a 0x1e24172808f044e) (w 0x13e432187b70f82 0x12c41fe849e802b 0x13b411781d0803b 0x743dc8013037e)) (q (w 0x177c01640138002 0x7ec0a3402d8002 0x127a01ec09d039a 0x1b408e8963004e) (w 0xe40cd801480bb 0x4036802d00ba 0x4dc01b80e8802b 0x17c00780ed193a)))) (q (q (q (w 0x35408889e0805b 0xdc4cb8340806f 0x19fc3fb802d020a 0x76c3db85310a6a) (w 0x400a800f0bbe 0x1b72007c05f0f1a 0x254404c8713145e 0x1e344a88a7d002b)) (q (w 0x7fa016c4f90d86 0x13b44fc83eb029e 0x1b40098031003a 0x3c02f878d0002) (w 0x157c18e80808027 0x5240bd8059044a 0x2ffc0ea85df01de 0x2446f81bb1076))) (w 0x41c3ab803100fe 0x18c00100b2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15436873774),(5,8486511197884494512160),(6,4206132396423546994706),(7,9150620988537508839456),(8,63229100089351),(9,9150621008882970247200),(10,5030631847936204498901083839791127),(11,1121516718168154259),(12,117661637206151),(13,136903090692231),(14,1013430326977052786),(15,1058472920454586482),(17,6937153602761000472082443011293206),(19,14161666199),(20,132501419991086),(21,41210611671366030454820701297696833558),(22,41210936217154370778843544465675911191),(23,136901480046743),(24,1117021915640676398),(25,1044962121035604014),(26,127008023150799),(29,56829527426905171605481103130450649110),(30,810741950969946158),(31,56829162313818116974266173552058966103),(32,12148170866),(33,15772000427),(35,9150512881254523396128),(36,15771984011),(37,4169423581151966388256),(38,7896026207200690184331),(39,1835041),(40,8522940745993075220505),(42,12618509808948608696407),(43,74962256289203565623631904),(45,98415552807026),(47,1761326),(49,313097000393522967832637902965599677710358),(50,1499250),(51,1310873),(52,14698111123),(53,100616790818862),(54,1794203),(55,1116976280135655456),(56,1080949682677350433),(58,1269899),(59,12013887643),(60,1286299),(61,8265123247398859989018),(63,1269907),(64,12617924778),(66,118207835955314),(67,12617859226),(68,85772108693537),(69,7140002459412134470337658932871200),(70,103366039781530),(71,12617924762),(72,58492806419150407278871016666481418272),(73,11946770586),(77,12282388594),(78,11611234350),(80,11476754478),(81,4125801216374110231535199050606415046567591942),(86,747771098652333547634081218592),(89,12282388627),(93,11611234443),(95,1269894),(96,69520835506133846121111594),(97,65893172468450491483480111),(98,12617924747),(99,8338910223693027098675),(100,100616455241842),(102,1843357),(103,1022413883913068590),(104,1017933376915955826),(105,127243907144467899847467033),(107,93468824330354),(108,1080993118353178778),(109,120410617757835),(110,136904365744242),(111,1008926177660985459),(112,14698381482),(114,12281856078),(115,123155504037921),(117,1253523),(118,8486484172436829110318),(120,100616455241875),(122,100617327837352),(123,129207314825355),(124,136904701567183),(125,12617703571),(126,91284894117780385517895718),(128,136903292002418),(129,1761313),(133,1058449278807416946),(134,70730425570698803507068954),(135,124259511984242),(138,9187519000632232583282),(139,74961665921305920362217504),(145,871582331471207838678326116464),(146,123155772473377),(148,1228939),(149,846777345595490438),(150,846769099258085422),(153,98967993155738),(157,986388935117717638),(159,1310877),(160,1053940179675463727),(165,8633769856713981050927),(166,129207784521867),(170,15772041355),(172,794823699591872109683300106262),(173,14765744338),(175,12080734254),(177,127004935774254),(178,1058466322848080019),(181,100616522227758),(182,127005875298350),(183,127004801294382),(186,1794208),(187,1253521),(190,1053962723153567791),(192,1058445978326098035),(194,127006882013353),(195,12987156408366782971936),(196,1360149213027319846),(198,15772123275),(199,136354475475033),(200,1040449173210423342),(202,1058472921126355058),(204,136901547188390),(208,101716369662106),(209,74962256072996693952176175),(210,12617728147),(211,100615649935474),(212,819748601005752435),(213,14698381490),(214,109413688991858),(216,10134577198),(219,12282028078),(221,129202750808110),(222,136354609651826),(224,12148097178),(226,1053936882281431087),(227,14698299562),(228,986391684769210502),(229,1794198),(230,94018043166766),(233,16174653486),(234,136351656902713),(235,846761401334513710),(236,9150625492140961980462),(238,1310859),(239,1080993118688264238),(240,1058472920454709362),(243,100617327558790),(244,48384350765078),(245,1080993118688469106),(246,12617670770),(249,581901642269121693334019063922),(250,1117021915707228206),(254,579423646312085170754906849436),(260,91263492014112),(265,4605615709386669192257265234823796636101754935),(280,34760565381062160053256230),(284,128105185640494),(286,1085494517681938478),(287,79168595681312),(289,824258247879999602),(292,62476170258213150600719049684406378540),(298,819754100241612915),(305,1286297),(307,103916131229862),(310,1080943079433035808),(311,9150666051477992169518),(312,132502292406318),(318,1396146674501828646),(319,1396146674501828630),(320,1396146674501730326),(322,30239120105494),(329,100617260679306),(340,25841274978329),(344,10268860561),(349,127008760873095),(351,1441182120482643985),(359,12765867533777435844687),(361,1080987069696835665),(374,87971199074442),(381,8486511197880870289497),(386,175925887434800),(387,175925887434784),(388,175925887369248),(389,175925618933792),(399,62126165450784),(405,47834259308566),(409,909812896971366493),(421,15100747911),(425,981870490875019297),(427,1049459124130234482),(434,297139765346468063436345835552),(435,1364621477110136854),(438,71032952232041246001872943),(439,1396198901371297830),(444,8634067138824708964486),(451,1121520566727778418),(454,927825095786094616),(459,14429692057),(461,9150666024530091565088),(465,15033565217),(467,103367400738063698075721807),(469,14429692049),(489,8634116677870652891271),(490,12214280217),(492,594266230589977039943995088928),(493,74962256181103973447884832),(497,1396146123604959254),(500,131953543487632),(511,8855419053355559501905),(512,29319808788890782911373334),(513,120410953375858),(521,12282208401),(530,53332220182560),(535,32989040082969),(537,4464621025927287398432),(540,132506654679086),(543,15100747923),(546,1540278906820018198),(547,53332488683552),(555,8486322008208714358823),(556,1040432129102463022),(560,1058472920454684786),(564,12987052816778052313120),(570,968391028141899890),(571,1441214007192518703),(573,12987588745134581866528),(574,1121523314097201198),(577,11807033199947459985440),(581,66528238829624),(582,1080943079164600352),(592,8855495625552529277082),(601,10201341985),(605,2676394353050239709299016385637093894557196320),(606,106394622638968621897539616),(607,134150553231474),(611,7261870192064704909931283600498710),(614,1585320401323032608),(615,30790016974870),(618,127004935594030),(619,12987052816778924843040),(621,9150593986731289845789),(623,544983387359035417),(629,129208120270962),(632,15705333875),(634,69823804979453883109654575),(636,413),(638,432),(640,8043748803868984664179),(642,420),(653,121508719730842),(654,72544035498868365467181078),(656,9150666051479267237934),(663,127008760848519),(664,428),(666,424),(682,74962256262121486197055520),(687,12684992558),(690,1058472919313989746),(696,61146921975063847792725458119500890152),(703,517972787932479526),(712,53332488618016),(717,134154512908402),(722,4026925088),(726,136905641074802),(727,136905640812658),(729,123705326977162),(734,66527433523256),(742,50583642456090),(743,1116992773346951200),(744,34155733468823775514845216),(747,517964540790104090),(754,114363102060679),(761,3758489632),(762,8265105228602035347534),(772,58830449360938),(779,66194370657973198062354454),(780,164380478373928),(781,963853889651212320),(785,3547439),(786,1121530463204868153),(787,14429905050),(792,8523413684433464639535),(793,3547447),(797,127008760922247),(798,4026990624),(806,3547457),(813,96723216208173269390852128),(821,3514703),(827,3514711),(830,96723215838844014482128951),(831,3514715),(832,9187464955233519591538),(841,12987016787981636993041),(842,3449191),(843,136354475982937),(845,83016886444082),(849,3481963),(852,1441214006856851488),(854,30789479956497),(856,544988887064903712),(857,614085967374930066595136536608),(859,1441218405239021600),(860,3449203),(861,34155733486838174024327200),(867,10201014327),(871,1058466323317743731),(877,66524480462880),(881,871582331471045670604538036256),(893,123155772538913),(904,517963990832963606),(912,1080987069696409632),(919,98410049232918),(929,704545),(971,9187514494833447780466),(988,14698537099),(994,96723215973965198516518944),(1002,9150666047626010296409),(1004,3449209),(1006,990912328974418034),(1007,1058473471284658290),(1014,12684034080),(1018,53330005327897),(1021,66524144861216),(1035,1441214006924009504),(1036,8855419025868775497821),(1045,8043748803866770071667),(1051,1843312),(1053,15100723345),(1063,3514721),(1065,3449143),(1066,871582331249567630537861496864),(1072,544997681010171936),(1073,62126433886240),(1077,1008919575893114927),(1080,2629943),(1082,3449175),(1087,1117015865104793657),(1096,11409866798),(1103,106394622638973023098249248),(1105,1017933926738837618),(1122,127005405274158),(1128,127007553347719),(1137,14429642890),(1138,127005002620974),(1151,11806425144171730042905),(1159,14429667475),(1160,1261591),(1161,12282183827),(1165,1441283825912373280),(1174,34154183771167204275593238),(1179,15100756121),(1188,131951059410991),(1189,11208441991),(1192,8855256894083166822423),(1193,986406529451376754),(1194,1058469622188712090),(1198,121510599155912),(1212,299615645461810701747874029590),(1218,70730241089747271422132338),(1220,12987192428367037726752),(1227,15100756113),(1231,1017933926604423282),(1236,72544220164525770350887084),(1238,120410617782426),(1247,963870386017198219),(1252,14429659281),(1262,1261601),(1267,13355925639),(1268,1008906378532036633),(1269,83568722632727),(1282,71032952232058840738758770),(1286,129206576603275),(1295,12282232985),(1297,98416425255046),(1302,12282159242),(1305,12282183818),(1306,14429716615),(1319,12282232967),(1322,12987016787981905428497),(1334,972895730301067417),(1339,1085496717980950733),(1342,7626800098753644282063944331755574),(1344,127008761258150),(1351,284755528844462396549617623062),(1354,579422134970316159343226077299),(1369,136355549806704),(1372,1117024661197946937),(1389,10268844167),(1392,132505044304017),(1394,8080637785666051260531),(1400,8486511180284925698087),(1404,12618090910408166268950),(1408,986406527370879090),(1412,103916131229846),(1413,14429667463),(1415,100615649960081),(1418,986406526230118514),(1424,98416626655366),(1426,14430101639),(1430,8338910223695174844530),(1471,118207634620554),(1501,1080977169931173935),(1523,544961395582771217),(1528,118207835881606),(1532,1080977169931051089),(1535,15100747926),(1540,98416626581638),(1541,119857237205085),(1542,69517699212831160720064556),(1544,9664323631),(1551,123159933321309),(1569,1058466322579603590),(1577,1117024664621293736),(1578,1117015863091470423),(1579,1117015867252736089),(1601,129207314800794),(1603,113259362132049),(1606,108202698242195238399959087),(1610,11806461172968749006865),(1627,846818694760842776950768074774),(1629,13355924648408021327914),(1630,10537345171),(1645,103367622207080622914215958),(1652,114363102224523),(1660,8486430115490425069607),(1661,8265123242997524987979),(1662,9150620988537844391975),(1663,10336018567),(1665,12282183815),(1669,10738671763),(1701,1116992773615460380),(1704,11812519982),(1709,871584749912597875665628561425),(1717,1040455772226789511),(1718,1116992772810154000),(1733,13825605679),(1740,108203104088588605979025455),(1748,136349643186265),(1750,117657945514073),(1756,9150666047630171045977),(1769,10537279627),(1798,16644964449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xc1a01bca7d0ea5 0x9fc113808f05ca 0x24dc0ea802d006e 0x13e432686330d86) (w 0x44cb805f09fa 0x2016c0010bbe 0xe603f80750b66 0x1e3400a80c704fd)) (q (w 0x75401b84fd0c66 0x1a6a00ac4f90d86 0x5441d8059818e 0x1b0c01c81d5006e) (w 0x3c02f800109f2 0x1fc01884ed0026 0x3e00085df005a 0x6ec08d401393ba))) (q (q (w 0xe400940158012 0x13b40ea8058805b 0x1d5c08d80950076 0x1fc00a85310cee) (w 0x3c08f80ed00ea 0x1e34016801300da 0x600085dd00be 0x2007c16b0011)) (q (w 0x56049801380d6 0x79c09482891121 0x46818013002a 0x3c03b82928027) (w 0x4009807500fe 0x1d403f800f1122 0x822000c0010026 0x1adc3dd400f85ca)))) (q (q (q (w 0x10e40a340138ea6 0xb64728008802b 0x140b7803d1121 0x1841f440318002) (w 0x35444688027004a 0x1782012c16f066a 0x840c24037819a 0xe6290811d019e)) (q (w 0xe402d80370265 0x27405081d9028e 0x157c04340378002 0xdc02f81910073) (w 0x57c004403b8002 0x239401d805981ae 0x47201bc001006e 0x1f140094027804e))) (q (q (w 0x265c27c864313ba 0x76409685e105ca 0x401b8143028a 0x404e802c8027) (w 0x33ea01bc07f00ea 0x120a01dc2d30d66 0x196c304803b17fe 0x614010811b023e)) (q (w 0x1b43c681470062 0x80c270819b00f2 0x13e43218521019e 0x1fc00488e504de) (w 0xdc0ec81df00ea 0xc602f80010026 0x17cc0908cbb0e19 0x2b6c0ea877d0f36))))) (q (q (q (q (w 0x14d4351803107d2 0x66c06784e10406 0x24472826f0a42 0xdc0ec81df0e5a) (w 0x1b403c807500fe 0xe2009c0010026 0x17c0c8809d006e 0x39c00740318002)) (q (w 0x7340eb82f5197a 0x11f426a816313ce 0xc400985dd028e 0x22007c09d0002) (w 0x4462811d097e 0x27742d240398406 0x16bc09682e50072 0x4c050800f0286))) (q (q (w 0x70402c400f8062 0xc4000800f11ca 0x1e9c1698590801f 0xf411c81250066) (w 0x17740368c1f006e 0x734000801300f2 0x186a019c00f00fe 0x1e9c37d85cd07fe)) (q (w 0xfa41f5802515b6 0x2cb406780330202 0x35402f8077039a 0x17740368c1f00fe) (w 0x4c00780790062 0x1d403f802d0002 0x642007c001001e 0x3c02f800103a6)))) (q (q (q (w 0x404e80148027 0x1fc06b4015801e 0x57c00a88e50012 0x12f200ac0130002) (w 0x18f40ea887f0052 0x9c298884f05ca 0x177c02082730b36 0x17c3c68143025a)) (q (w 0x3c00985db002a 0x494023401593ba 0x5bc11e8271021a 0x22012c5df183e) (w 0x1e403f802500ea 0x7d400a80d500da 0x1e3400780130bb6 0x22007c05f0002))) (q (q (w 0x116406481b70362 0x4007816d0062 0x73c30c80fc8003 0x8ac14b827c801f) (w 0xec41ef86f88027 0xa6c0078188802b 0x54c1058863102e 0x962638444801f)) (q (w 0x28a013c2310afd 0x7bc3fd85f30306 0x1a546cc86b90022 0x4c013819f0a0a) (w 0x4627e863302a6 0x4e3cd869715f1 0x1e6c3e08cdb0e29 0xadc0b38198804f)))))) (q (q (q (q (q (w 0x1ee40f381408053 0xdfc0a6402d8002 0x2407d80ac8063 0x218c17280810336) (w 0xa3a019c1e70002 0x1a40b280f10342 0x79c09d80430012 0x15cc50640378f72)) (q (w 0xe61bf80490a9a 0x46201dcb090265 0x62201eca35017e 0x2b6c01f812315e2) (w 0x6a4004819b023a 0x213c33b84350002 0x10627e86230a62 0x8a023c2e50349))) (q (q (w 0x19dc04a803f13d2 0x6045f840238a62 0x112c318403f9616 0xeec387404981b6) (w 0x1d5c2c8877d053a 0x12460f87a71236 0x193427881a9008a 0x4740bb800709fa)) (q (w 0x2c2c1d5800117e2 0x1e6a003c78d007e 0x26447f8159151e 0x1e9c38a8dad0776) (w 0xac401fc4350efa 0x1d5c00080090f7a 0x2b9425d87a08093 0x4c42978545007e)))) (q (q (q (w 0x46408e8adb0352 0x6043ab8049000a 0xfe00384350002 0x1260008c090281) (w 0x13608e804d0231 0x10d4026803f0091 0x5140e24007800e 0x1260a081a904aa)) (q (w 0xfc27882bb000d 0xfe1728862800f 0x2eec3d383650ef9 0xb4c4a484f30b6e) (w 0x218a003c001000e 0x1763de8059808e 0x1df43d8809115e1 0x14c4427866b0312))) (q (q (w 0x121c3de84fd0c46 0x4643c681310082 0x240d48b0b0336 0x429c818100ba) (w 0xccc23d4041800e 0x374c022877d0f4e 0x402e80090352 0x8a02fc531109e)) (q (w 0x2c2c3c6891b152a 0xc002811d15b6 0x10427e864d00be 0x302011c0070002) (w 0x2c8404940418336 0x1c060819b0352 0x17e00080231292 0x144a480410351))))) (q (q (q (q (w 0x4003802300be 0x8e60f8720800f 0x17e036804180f2 0x6240914007800e) (w 0x1141338ae50292 0x24c04781330336 0x46408e8135005e 0x2ec07a40619ba6)) (q (w 0xc241728087011e 0x14c442780611292 0x189c27e86230c9a 0x400380290012) (w 0xa3c14a891a8053 0xa2034c0b3015e 0x13f432680691a06 0x2a014c0070002))) (q (q (w 0x213c313800900c2 0x193403486230a62 0x4003802909fa 0x1e02f80071a06) (w 0xfc43c78a550dd5 0x307c18d87bd0656 0x14c40978631109e 0x13404a89bf09e2)) (q (w 0x4740c081dd0f72 0x407c878d0012 0xa6000805d000e 0x143427885450351) (w 0x1419a894b0766 0x246a014c0070052 0x2a402ec7570d8e 0x13f43268001023a)))) (q (q (q (w 0x1a6026800880c3 0x307c27180110dc5 0x26fc09787b10f6e 0x4740c081dd0f72) (w 0x14c442780690012 0xa4003800100c2 0x1ef402c80008023 0x193402e40118022)) (q (w 0x4408e80a509fa 0x2dc41540118002 0x1e406a800700f6 0x4600880bf00da) (w 0x1e8440c85d70f29 0xde01b802c8053 0xa240c4819b0119 0xa540cc811d0292))) (q (q (w 0x4431831f05ca 0x443de84fd0c46 0x1c008801b017e 0x2fa008c9dd000f) (w 0x1e409286fb15b6 0x21fa003c0070022 0x13cc1ed831f0096 0x4d43ea401180ae)) (q (w 0x2524102803d0492 0x2ae43dd84690be6 0xf6c27980110f42 0x1b0c298884f00ae) (w 0x6e000800709f2 0x24212804d17f1 0x6c0088db90f42 0x84a00dc0070002))))))) (q (q (q (q (q (q (w 0x191c3bd87470fb2 0x75424185d10c86 0x1c2201ec20b18aa 0x191c3d2874d01a6) (w 0x82c62a8483007a 0x407587bd000e 0xf4487878c807b 0x36e4124401b8036)) (q (w 0x11a418582051616 0x1e8455c87bb09e6 0xf6c427864d0d86 0x13f427c801100ae) (w 0x1c000801b0a62 0x13d418f851c8037 0x25405484f103aa 0x45f8811d0302))) (q (q (w 0xe6a01ec01b000e 0x43dc8009008e 0x218426d8d5a808f 0x352c55c887f1ada) (w 0x252409785f30116 0x4740ee804d137e 0x12e298884f0f1a 0xb9402581a50011)) (q (w 0x401e80470736 0x6aa00dc01b000e 0xf641728795044e 0x754388839b063e) (w 0x254052878d18aa 0x400d811d1616 0x10cc26d401b800e 0xc7c43f8d4b099a)))) (q (q (q (w 0x1e8201ec531109e 0x14c4427803d10aa 0x2b6c1e58d6c807b 0x82c18f85cf10fe) (w 0x111c4e487d4808f 0xa440c848d0f1a 0xf402387a11572 0x3540368079017e)) (q (w 0x6e00380010036 0x188c17281c90065 0x6c00084fd10c6 0x2c3c37640298f7a) (w 0x1e9415680530e12 0x418f8e0d0ee2 0x1ac2019c01b000e 0x189c3c38db9074e))) (q (q (w 0x1eec3ca85310cee 0xa401987770f42 0x4aa014c01b000e 0xce000886305ca) (w 0x10941da8ce9010d 0x2540538c57196e 0xb943138033023a 0x429888630cee)) (q (w 0x6c0148037000e 0x6c68180071566 0x62014c05f000f 0x1fc00480290a02) (w 0x6c003807500da 0x662ed8007809e 0x6e67c83e30e05 0x19f2014c1810011))))) (q (q (q (q (w 0x89c06282e50db6 0x25405481d5099e 0x19340048757023a 0x111a019c01909fa) (w 0x227c1d58c1f031e 0x47201bc531109e 0x1d343fd81f106de 0x401987a510fe)) (q (w 0xce00c84fd0c66 0x213c004804d0979 0xcc3c680190a62 0xf4026886a807b) (w 0xce01980010012 0x56c17280830355 0x111c32684a5060e 0x243c62b81d509fa))) (q (q (w 0x30c01980eb0032 0x644878c570f1a 0x1e9c000803301d6 0x117c26386fe8067) (w 0x18c30b85f505f6 0x1a5427e86330f1a 0x254015403d8a0a 0x362c3c6811d15b6)) (q (w 0x6401980011616 0x1e3462b80c28057 0x11c56d84bc808f 0x14c44278b0b0f1a) (w 0xcc00080190056 0xce313802b8f4e 0xac01986cf1465 0x4d460f8116808f)))) (q (q (q (w 0x4aa025cdd30232 0x12c51681e70076 0x14c442784bd0826 0x1c2ed86270f1a) (w 0xac68180470056 0x185c3c6403b8f4e 0x29c0178c570f4e 0x11408e81c7012a)) (q (w 0x5f43138a9515ca 0xbe01d802b0002 0x227a01dcc870b21 0x315c0048cb70096) (w 0x19dc04a80a7015e 0x6408e8531109e 0x340c015802f0066 0x7543f6402b8056))) (q (q (w 0x474017c09f01f6 0x1c22019c0290032 0x262437c874d057e 0x14c427e884f0c9a) (w 0x17943c68ae1076a 0x47458580a50042 0x1c01580010066 0x2467481a88043)) (q (w 0xce1ef811d0162 0x2a400c81d5047d 0xac00380010066 0x288c0a04033823a) (w 0x4a023c0010f72 0xac04a80470032 0xcc3c685310cee 0x122009c11d0042)))))) (q (q (q (q (q (w 0x840098003000a 0xe400440038002 0x16003811d015e 0x10941da80550f19) (w 0x315c2988677196e 0x2e40538a2d0bb6 0x140168007012a 0x340c08e80030056)) (q (w 0xc8401240038006 0xdc56d803a800b 0x1e42ed8c1f0f4e 0x1c00180bf00da) (w 0x1b403c80d500f6 0x2fc00140078006 0x37a003c007164a 0x13c003800300da))) (q (q (w 0xba003c9970007 0xa408e80030bba 0xb942ef826c8027 0xc0008009031a) (w 0x1e0098913000e 0xa009c5df1291 0x2f9c38240198bba 0x362a010c78b0dd2)) (q (w 0x960008003132e 0x400c80130b9d 0x82009c003132e 0x2542988677004e) (w 0x189c00c802d023a 0xc01289970026 0x4a003c001000e 0xa003c0071a06)))) (q (q (q (w 0x1e4ee8007126e 0xc7c41b4013817e 0x40098a4f03aa 0x8600c80030272) (w 0x82c32680ff0609 0x1c439684fd0bae 0x7541a985df0e86 0x6401080bf149e)) (q (w 0x35400180010272 0x86003806d00f2 0x6403c808900dd 0x1e00380010042) (w 0xc003834b0025 0x17cc0298d6c8007 0x20ea003c94907b6 0x1c2a009c3dd0bca))) (q (q (w 0x214c000829d000a 0x192002c69510ea 0x1b44a540198006 0x47c09f86fa8043) (w 0x9e03c89dc804b 0x21458a80f716fd 0x632014c06d0806 0xae08188e3007e)) (q (w 0x401580410239 0xc01487bd0206 0xc646b581468057 0x267c1bb80430012) (w 0x128406c80dd021e 0xb600184eb03d6 0xb9425988630001 0xd9c0c4402f8356))))) (q (q (q (q (w 0x1c243a68af1053a 0x40e3819b005e 0x1b401e8000805f 0x1c24496874c8067) (w 0xbc11389dd0066 0x1ef404a806d0002 0x1b4016802f8396 0x14b450240338056)) (q (w 0x10c4d481470626 0x7ac0f984eb01ba 0x1440b403789d6 0x262427e86850c9a) (w 0x12cc1dd80010eae 0x1d345788284800b 0x244400080050e12 0xe62008794800b))) (q (q (w 0x1d4c3d0870f12a2 0x8a002c001000a 0x1df400280790df6 0xac3c68033006e) (w 0x1aea011c5e10006 0x12944ae85ad0c4a 0x1f741ab89ad0632 0x1b42018953022a)) (q (w 0xae08180030002 0x1aec60583ab1821 0xf5438a40338206 0x1ef4000802b0066) (w 0x382015c77d0f4e 0x26b402281fd0a36 0x100c4a987dd130a 0x1b1c019403780da)))) (q (q (q (w 0x1c2414e831e8067 0xcc3fa87028077 0x1e5c3ab80370076 0x40c3de820b0056) (w 0x8e00180230002 0x1df410583bb06c9 0x104002402b8f4e 0x1ef401584f3005e)) (q (w 0x1e3400085b7004a 0x17ca002c77d0046 0x754000820b0206 0x185a011c7bd000a) (w 0x1c3c4a8803900da 0xc7c3bb87530f42 0x8c3c6802518ae 0x16000800503aa))) (q (q (w 0xa0413e80970019 0x10bc10287b102a6 0x414e87f50552 0x13f431981030006) (w 0x162ed80048047 0x254004872f02a9 0xc23081e1003e 0x8e0118714803f)) (q (w 0x7e3d38757003e 0x1b40708b011309 0x302c6d484468057 0x1a0c081889f0756) (w 0xb9401587a709f2 0x7c08180030c7a 0x53200fc00503aa 0xdb40b480091886)))))))) (q (q (q (q (q (q (w 0x29dc18c85271502 0x6f4000806d133e 0x3032015c00309d6 0x8141c7841f04c2) (w 0x1ac424585bd09ae 0x1f0431e85f30f4e 0xbe00084f90d06 0xce11389eb099d)) (q (w 0xbc3e080510e29 0x1e3462b80250eae 0x1600281d5003e 0x400d84570501) (w 0x7e04c838c8037 0x22017c5dd0009 0x7ac0de8a810042 0x255418c84eb0056))) (q (q (w 0x76001806d003a 0x7c24188710035 0x6e00081d51292 0x1e3400d813902e9) (w 0xbc00e80030052 0x6e00285df000a 0xc000819500ad 0x6c01780050bbe)) (q (w 0x7608f81748037 0x1c9438e832112f1 0x3343a181210132 0x1474319828119fa) (w 0x43a1809909fa 0x144434a8c8c803f 0x1c4c387870b0a0a 0x754002801f0e06)))) (q (q (q (w 0x1200fc0010e86 0x740ca801f0bbe 0xbc00280030036 0x2774003401b8eae) (w 0x40368997005e 0xc7c3de4007800a 0x142ef8006803b 0x1df416787b6800f)) (q (w 0x75400e8000803f 0x9c0384021805e 0x1cb407f801e804f 0x9c23b80cd06a6) (w 0x13e429886430cfe 0x6c0028021023e 0xbc0ea80070002 0x1600c80050bbe))) (q (q (w 0xc7c35680150f79 0x72003c0010662 0x176c38a8001053a 0x141d280e50eae) (w 0x62c62940158006 0xcd43ef85650af2 0xc40de800911a2 0x8fa00cc00309d6)) (q (w 0x6ac062800907a6 0xb940f680190002 0x1e3401980030c7a 0x3943ab81d5000e) (w 0x1400a8003074a 0x660368c82800f 0x742ef80230f4d 0x394003801503aa))))) (q (q (q (q (w 0x140008003074a 0x7a4039800c800f 0xc04c846309be 0x81c003878d0e2a) (w 0x1f0431e85f3040a 0xe94072801503aa 0x1d5c0008003000a 0xc00283a501ca)) (q (w 0x2fc0098088800f 0x9408f8119027e 0x42a002c005000e 0xe6425c40078fda) (w 0x228c02d837901b6 0x143408403002e 0x1be2006c003070e 0x13e432187c1192a))) (q (q (w 0x176c036802c8027 0x342c31d8008802b 0xc0f584eb000a 0x1a0c0c387a6802f) (w 0x307c3de801b89f2 0x5c09a812f003b 0x362a00ac005002a 0x40028175026a)) (q (w 0x1ee467f814a802f 0x40368017003f 0x5600a80050006 0x1200bc1dd05d9) (w 0x307c00d402180ce 0x8409a812f0037 0x5600a8021800a 0x1ef2011c0bf00d1)))) (q (q (q (w 0xd40084015802a 0x405487bd08ea 0x4600a80050006 0x15c2012c1770009) (w 0x35b41e5869308b6 0xc7c43086a9052e 0x1abc34186430416 0x155401281a309f2)) (q (w 0x443c6839b0eae 0x46000801509e6 0xc000806d003d 0x4c0004015800a) (w 0x442ed80250eae 0x4408f80668023 0x98c0024011800a 0x97400787568027))) (q (q (w 0x188c48d83090f62 0x4266868b0c9a 0xe5c0148c1f0f4e 0x25240018539000a) (w 0x2c0008011004a 0x2eec008802505a6 0x82007c001004a 0x3e3de800f0032)) (q (w 0x141cb800d0035 0x445dd800b09da 0x2e0008025001e 0x3601280130039) (w 0x3400a800b00ad 0x13c0088001001e 0x8c4e480048017 0x3600282b115b6)))))) (q (q (w 0x1f02007cd6d047d 0x19340078757192a 0x2c00085db09fa 0x600683a3001a) (w 0x409b843f002d 0x1c2764001800a 0x4940658a6d01a2 0x2b6c0b88bff143e)) (q (w 0xad40048147035a 0x1b403c807f052a 0x69c147824300ea 0x404d80a70192) (w 0x50006 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h32 h55 h59 h61 h62 h79 h95 h96 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R Z1181 u71 71) u95 95) u119 119),Z2100,Z3439⟩,⟨(R u65 Z450 65),(R Z1366 u59 59),Z2265,Z3756⟩,⟨Z694,(R u32 Z1618 32),Z2630,Z3924⟩,⟨(R u18 Z983 18),Z1898,(R Z2908 u119 119),Z4115⟩⟩,⟨⟨(R u65 Z129 65),Z1215,(R u34 Z2137 34),Z3539⟩,⟨Z541,Z1403,(R (R Z2326 u111 111) u125 125),Z3803⟩,⟨(R u32 Z789 32),Z1763,(R Z2671 u50 50),Z3951⟩,⟨Z1032,(R u98 Z1948 98),Z2965,Z4137⟩⟩,⟨⟨(R u65 Z237 65),Z1264,(R Z2193 u59 59),Z3613⟩,⟨Z584,(R Z1446 u96 96),(R u63 Z2394 63),Z3854⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),Z2733,Z4032⟩,⟨Z1069,Z2025,(R (R Z3093 u59 59) u64 64),(R (R Z4167 u62 62) u126 126)⟩⟩,⟨⟨Z398,(R u18 Z1306 18),Z2231,Z3661⟩,⟨(R u79 Z647 79),(R Z1498 u125 125),Z2488,Z3900⟩,⟨Z949,Z1855,(R (R Z2805 u114 114) u126 126),Z4059⟩,⟨(R u82 Z1109 82),Z2051,(R u128 (R (R Z3316 u96 96) u126 126) 128),(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u32 Z1190 32),Z2109,Z3489⟩,⟨Z471,Z1381,Z2285,Z3763⟩,⟨Z713,(R (R u32 Z1630 32) u64 64),(R Z2644 u123 123),Z3931⟩,⟨(R u82 Z999 82),(R u34 Z1906 34),(R (R Z2933 u59 59) u61 61),Z4121⟩⟩,⟨⟨Z172,Z1236,(R u98 Z2152 98),Z3559⟩,⟨(R u79 Z545 79),(R u32 Z1411 32),Z2331,Z3816⟩,⟨(R u32 Z794 32),Z1778,Z2680,Z3957⟩,⟨Z1043,(R Z1979 u55 55),(R (R Z2990 u50 50) u62 62),Z4153⟩⟩,⟨⟨Z276,Z1271,Z2205,Z3617⟩,⟨Z604,Z1464,(R Z2456 u64 64),Z3866⟩,⟨Z917,(R u34 Z1815 34),(R (R Z2748 u119 119) u125 125),Z4039⟩,⟨(R Z1075 u81 81),Z2030,(R u128 Z3110 128),(R Z1075 u81 81)⟩⟩,⟨⟨Z406,(R u82 Z1322 82),Z2240,Z3684⟩,⟨Z654,(R u32 Z1502 32),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3907⟩,⟨Z953,Z1872,(R (R Z2880 u55 55) u64 64),Z4063⟩,⟨(R u82 Z1120 82),Z2063,Z3324,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u32 Z1197 32),(R Z2116 u97 97),Z3496⟩,⟨(R Z510 u66 66),(R (R Z1392 u95 95) u123 123),(R Z2300 u61 61),Z3774⟩,⟨(R u79 Z751 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2652,Z3937⟩,⟨(R u82 Z1009 82),(R u34 Z1917 34),Z2946,Z4127⟩⟩,⟨⟨Z194,Z1245,(R u98 Z2160 98),Z3577⟩,⟨(R u79 Z551 79),Z1423,Z2356,Z3829⟩,⟨(R u79 Z805 79),Z1789,(R Z2695 u114 114),Z4022⟩,⟨Z1051,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3001,(R (R Z4157 u62 62) u126 126)⟩⟩,⟨⟨(R u7 Z307 7),Z1280,(R (R Z2221 u111 111) u123 123),Z3632⟩,⟨Z615,(R Z1473 u61 61),(R u128 Z2473 128),Z3881⟩,⟨Z934,(R u98 Z1829 98),Z2753,Z4045⟩,⟨(R u18 Z1083 18),Z2040,(R u128 Z3116 128),(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z421 1),(R u82 Z1331 82),Z2250,Z3718⟩,⟨(R u79 Z659 79),Z1534,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3913⟩,⟨Z963,Z1880,Z2897,Z4105⟩,⟨(R u7 Z1135 7),Z2076,Z3333,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1205,(R u34 Z2128 34),Z3517⟩,⟨Z522,Z1398,Z2311,Z3794⟩,⟨(R (R (R u79 (R Z774 u71 71) 79) u95 95) u111 111),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2656,Z3944⟩,⟨Z1021,(R u98 Z1936 98),(R (R Z2960 u123 123) u125 125),Z4131⟩⟩,⟨⟨(R u1 Z211 1),Z1254,Z2175,Z3591⟩,⟨(R u79 Z557 79),Z1430,(R Z2381 u126 126),Z3837⟩,⟨(R u79 Z812 79),(R Z1794 u97 97),Z2700,Z4028⟩,⟨Z1058,Z2016,Z3085,Z4162⟩⟩,⟨⟨(R (R u7 Z322 7) u15 15),(R u18 Z1290 18),Z2226,Z3639⟩,⟨Z637,(R Z1494 u95 95),(R u128 Z2478 128),Z3885⟩,⟨(R Z938 u17 17),(R u98 Z1840 98),(R (R Z2779 u50 50) u62 62),Z4053⟩,⟨(R u18 Z1094 18),Z2044,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z443 65),Z1343,Z2256,Z3724⟩,⟨Z669,(R u63 (R u32 Z1560 32) 63),(R (R Z2616 u55 55) u59 59),(R (R Z3917 u62 62) u126 126)⟩,⟨(R u18 Z971 18),Z1887,(R u128 Z2902 128),Z4111⟩,⟨(R (R Z1176 u71 71) u95 95),Z2093,Z3341,(R (R Z1176 u71 71) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1182,Z2102,Z3451⟩,⟨(R u65 Z452 65),(R Z1367 u59 59),Z2269,Z3758⟩,⟨Z695,(R u32 Z1620 32),Z2636,Z3928⟩,⟨(R u18 Z985 18),(R Z1900 u97 97),Z2912,Z4118⟩⟩,⟨⟨(R u65 Z130 65),Z1218,(R u98 Z2145 98),Z3543⟩,⟨Z542,Z1404,(R (R Z2328 u111 111) u125 125),Z3806⟩,⟨Z790,Z1766,(R Z2673 u50 50),Z3952⟩,⟨Z1037,(R u98 Z1949 98),Z2968,Z4138⟩⟩,⟨⟨(R u65 Z238 65),Z1265,(R Z2195 u59 59),Z3614⟩,⟨Z588,Z1447,(R u63 Z2396 63),Z3858⟩,⟨(R u82 Z907 82),(R u34 Z1810 34),Z2736,(R (R Z4033 u62 62) u126 126)⟩,⟨(R Z1070 u81 81),Z2026,(R (R Z3094 u59 59) u64 64),(R Z1070 u81 81)⟩⟩,⟨⟨Z399,Z1311,Z2233,Z3668⟩,⟨(R u79 Z648 79),(R (R Z1499 u95 95) u125 125),Z2499,Z3901⟩,⟨Z950,Z1866,Z2859,Z4060⟩,⟨(R u82 Z1113 82),Z2052,Z3317,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨Z88,(R u32 Z1191 32),(R Z2112 u97 97),Z3491⟩,⟨(R Z484 u2 2),(R Z1388 u95 95),(R Z2297 u61 61),Z3764⟩,⟨Z719,(R (R u32 Z1631 32) u64 64),(R (R Z2645 u119 119) u123 123),Z3934⟩,⟨(R u82 Z1000 82),(R u34 Z1910 34),(R (R Z2934 u59 59) u61 61),Z4122⟩⟩,⟨⟨Z176,Z1239,(R u98 Z2154 98),Z3564⟩,⟨Z546,(R u32 Z1412 32),Z2333,Z3817⟩,⟨(R u32 Z796 32),Z1779,Z2681,Z3959⟩,⟨(R Z1044 u17 17),Z1985,(R (R Z2991 u50 50) u62 62),Z4154⟩⟩,⟨⟨Z281,Z1273,Z2211,Z3618⟩,⟨Z610,(R Z1469 u61 61),(R Z2458 u64 64),Z3868⟩,⟨Z922,(R u98 Z1826 98),(R Z2749 u119 119),Z4040⟩,⟨Z1076,Z2031,Z3113,Z1076⟩⟩,⟨⟨(R u1 Z414 1),(R u82 Z1323 82),Z2241,Z3686⟩,⟨(R u79 Z656 79),(R u32 Z1503 32),Z2525,Z3908⟩,⟨Z960,(R Z1874 u33 33),(R (R Z2881 u55 55) u64 64),(R (R Z4064 u62 62) u126 126)⟩,⟨(R u82 Z1121 82),Z2064,Z3325,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1199 32),(R u34 Z2119 34),Z3498⟩,⟨(R Z511 u66 66),(R (R Z1393 u95 95) u123 123),(R Z2302 u61 61),Z3784⟩,⟨(R (R u79 (R Z771 u71 71) 79) u95 95),(R u98 Z1735 98),Z2653,Z3938⟩,⟨(R u82 Z1010 82),(R u34 Z1918 34),Z2948,Z4128⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1247,(R u98 Z2163 98),Z3579⟩,⟨Z554,Z1424,Z2357,Z3830⟩,⟨(R u79 Z807 79),Z1790,(R Z2696 u114 114),Z4023⟩,⟨Z1052,(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z3016 u114 114) u126 126),Z4158⟩⟩,⟨⟨(R u7 Z310 7),(R Z1282 u81 81),(R (R Z2222 u111 111) u123 123),Z3633⟩,⟨Z616,Z1478,(R u128 Z2475 128),Z3882⟩,⟨Z935,(R u98 Z1836 98),Z2756,Z4046⟩,⟨(R u18 Z1087 18),Z2041,Z3117,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z426 1),(R u82 Z1332 82),Z2252,Z3719⟩,⟨(R u79 Z660 79),(R (R Z1548 u96 96) u126 126),Z2594,Z3914⟩,⟨(R Z964 u81 81),Z1881,(R u128 Z2899 128),Z4108⟩,⟨(R u7 Z1141 7),Z2077,Z3335,(R u7 Z1141 7)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1211,(R u34 Z2131 34),Z3521⟩,⟨Z528,(R u32 Z1399 32),Z2320,Z3799⟩,⟨(R (R (R u79 (R Z775 u71 71) 79) u95 95) u111 111),Z1746,Z2664,Z3945⟩,⟨Z1023,(R u98 Z1937 98),(R (R Z2961 u123 123) u125 125),(R (R Z4132 u62 62) u126 126)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1259 u17 17),Z2179,Z3594⟩,⟨Z558,(R Z1441 u96 96),(R u63 Z2385 63),Z3840⟩,⟨Z814,(R Z1795 u97 97),(R (R Z2721 u55 55) u61 61),Z4029⟩,⟨Z1063,Z2019,Z3086,Z4163⟩⟩,⟨⟨Z353,(R u18 Z1293 18),Z2228,Z3641⟩,⟨Z638,(R (R Z1495 u95 95) u125 125),(R u128 Z2480 128),Z3886⟩,⟨(R Z940 u17 17),(R u98 Z1841 98),Z2782,Z4054⟩,⟨(R u82 Z1103 82),Z2045,(R u128 (R u127 Z3295 127) 128),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z446 65),Z1355,Z2257,Z3733⟩,⟨Z671,(R u63 (R u32 Z1562 32) 63),(R (R Z2619 u55 55) u59 59),Z3918⟩,⟨(R u18 Z972 18),Z1892,(R u128 Z2903 128),Z4112⟩,⟨(R (R Z1177 u95 95) u119 119),Z2094,Z3352,(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1184 32),Z2103,Z3456⟩,⟨Z455,Z1369,Z2275,Z3760⟩,⟨Z698,(R (R u32 Z1628 32) u64 64),(R (R Z2641 u119 119) u123 123),Z3929⟩,⟨(R u82 Z997 82),(R Z1901 u97 97),Z2922,Z4119⟩⟩,⟨⟨(R Z139 u71 71),(R Z1234 u96 96),(R u98 Z2148 98),Z3546⟩,⟨(R u79 Z543 79),(R u32 Z1406 32),Z2329,Z3810⟩,⟨(R u32 Z791 32),(R Z1769 u33 33),Z2678,Z3955⟩,⟨Z1038,Z1958,Z2969,Z4139⟩⟩,⟨⟨(R u65 Z239 65),Z1267,(R Z2196 u59 59),Z3615⟩,⟨Z590,Z1452,(R u63 Z2399 63),Z3860⟩,⟨(R u82 Z910 82),(R u34 Z1811 34),Z2745,Z4034⟩,⟨(R Z1072 u81 81),Z2028,(R (R Z3096 u59 59) u64 64),(R Z1072 u81 81)⟩⟩,⟨⟨(R Z400 u71 71),(R u82 Z1316 82),Z2236,Z3670⟩,⟨Z652,Z1500,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3902⟩,⟨Z951,Z1867,Z2872,Z4061⟩,⟨(R u82 Z1115 82),Z2055,Z3318,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1192,(R Z2114 u97 97),Z3493⟩,⟨Z498,(R (R Z1389 u95 95) u123 123),Z2298,Z3765⟩,⟨Z720,(R u34 Z1719 34),(R (R Z2646 u119 119) u123 123),Z3935⟩,⟨(R u82 Z1007 82),(R u34 Z1911 34),(R (R Z2935 u59 59) u61 61),(R (R Z4123 u62 62) u126 126)⟩⟩,⟨⟨(R Z190 u66 66),Z1241,(R u98 Z2157 98),Z3572⟩,⟨Z548,(R u32 Z1413 32),Z2342,Z3823⟩,⟨(R u32 Z797 32),Z1780,Z2682,(R (R Z3960 u62 62) u126 126)⟩,⟨(R Z1046 u17 17),(R (R Z2005 u111 111) u119 119),Z2994,Z4155⟩⟩,⟨⟨(R Z296 u66 66),Z1274,(R (R Z2217 u111 111) u123 123),Z3619⟩,⟨Z612,(R Z1470 u61 61),(R Z2459 u64 64),Z3875⟩,⟨Z924,(R u98 Z1827 98),(R (R Z2750 u119 119) u125 125),Z4041⟩,⟨(R u18 Z1077 18),Z2034,(R u128 Z3114 128),(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z417 1),(R u82 Z1325 82),Z2242,Z3691⟩,⟨(R u79 Z657 79),(R u32 Z1512 32),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3909⟩,⟨Z961,(R Z1875 u33 33),(R (R Z2883 u55 55) u64 64),Z4103⟩,⟨Z1129,Z2065,Z3327,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 Z1200 32),(R u34 Z2122 34),Z3500⟩,⟨Z512,Z1394,Z2307,Z3787⟩,⟨(R (R u79 (R Z772 u71 71) 79) u111 111),(R u98 Z1736 98),Z2654,(R (R Z3939 u62 62) u126 126)⟩,⟨(R u82 Z1011 82),(R u34 Z1922 34),Z2958,Z4129⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1248,Z2170,Z3587⟩,⟨(R u79 Z555 79),Z1428,Z2359,Z3831⟩,⟨(R u79 Z808 79),Z1791,(R Z2697 u114 114),Z4024⟩,⟨Z1053,Z2011,(R (R Z3017 u114 114) u126 126),Z4160⟩⟩,⟨⟨(R u7 Z316 7),(R Z1285 u81 81),Z2223,Z3635⟩,⟨Z618,Z1481,Z2476,Z3883⟩,⟨Z936,(R u98 Z1837 98),Z2757,Z4048⟩,⟨(R u18 Z1088 18),Z2042,(R Z3121 u123 123),(R u18 Z1088 18)⟩⟩,⟨⟨(R u65 Z440 65),Z1337,Z2253,Z3721⟩,⟨Z663,(R (R Z1552 u96 96) u126 126),Z2598,Z3915⟩,⟨(R Z966 u81 81),Z1882,(R u128 Z2900 128),Z4109⟩,⟨(R Z1151 u55 55),Z2080,Z3337,(R Z1151 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1212,(R u34 Z2132 34),Z3524⟩,⟨Z532,(R u32 Z1400 32),(R (R Z2323 u111 111) u125 125),Z3800⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),Z1751,Z2665,Z3949⟩,⟨Z1025,(R u98 Z1942 98),(R Z2962 u123 123),Z4135⟩⟩,⟨⟨(R u65 Z226 65),(R Z1260 u17 17),(R Z2191 u59 59),Z3595⟩,⟨Z562,(R Z1443 u96 96),(R u63 Z2388 63),Z3847⟩,⟨(R Z829 u96 96),(R Z1796 u97 97),(R (R Z2722 u55 55) u61 61),Z4030⟩,⟨Z1064,Z2020,Z3091,(R (R Z4164 u62 62) u126 126)⟩⟩,⟨⟨(R u7 Z363 7),(R u18 Z1299 18),Z2229,Z3642⟩,⟨(R u79 Z645 79),(R (R Z1496 u95 95) u125 125),(R u128 Z2481 128),Z3895⟩,⟨(R Z941 u17 17),Z1852,Z2783,Z4055⟩,⟨(R u82 Z1107 82),Z2046,(R u128 (R u127 Z3296 127) 128),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z447 65),(R Z1363 u59 59),Z2258,Z3735⟩,⟨Z681,(R u63 Z1571 63),(R (R Z2620 u55 55) u59 59),Z3922⟩,⟨(R u18 Z974 18),Z1893,Z2904,(R (R Z4113 u62 62) u126 126)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2096,Z3384,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u32 Z1187 32),Z2106,Z3488⟩,⟨Z469,Z1375,Z2276,Z3762⟩,⟨Z709,(R (R u32 Z1629 32) u64 64),(R (R Z2642 u119 119) u123 123),Z3930⟩,⟨(R u82 Z998 82),(R Z1903 u97 97),Z2932,Z4120⟩⟩,⟨⟨(R Z164 u2 2),Z1235,(R u98 Z2151 98),Z3553⟩,⟨(R u79 Z544 79),(R u32 Z1407 32),Z2330,Z3813⟩,⟨(R u32 Z793 32),Z1777,Z2679,Z3956⟩,⟨Z1039,(R u7 Z1965 7),Z2981,(R (R Z4140 u62 62) u126 126)⟩⟩,⟨⟨(R Z244 u71 71),Z1268,Z2200,Z3616⟩,⟨Z597,Z1455,Z2435,Z3861⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1813 34),(R (R Z2747 u119 119) u125 125),Z4038⟩,⟨(R Z1074 u81 81),Z2029,(R u128 Z3109 128),(R Z1074 u81 81)⟩⟩,⟨⟨(R Z402 u71 71),(R u82 Z1319 82),Z2239,Z3680⟩,⟨Z653,(R u32 Z1501 32),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3906⟩,⟨Z952,Z1868,Z2878,Z4062⟩,⟨(R u82 Z1119 82),Z2059,Z3319,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u32 Z1196 32),(R Z2115 u97 97),Z3495⟩,⟨(R Z509 u66 66),(R (R Z1390 u95 95) u123 123),(R Z2299 u61 61),Z3773⟩,⟨Z722,(R u34 Z1720 34),Z2647,Z3936⟩,⟨(R u82 Z1008 82),(R u34 Z1916 34),(R (R Z2938 u59 59) u61 61),Z4124⟩⟩,⟨⟨(R Z191 u66 66),Z1242,(R u98 Z2158 98),Z3575⟩,⟨(R u79 Z550 79),Z1418,Z2344,Z3826⟩,⟨(R u79 Z804 79),Z1781,(R Z2694 u114 114),Z4018⟩,⟨(R Z1048 u17 17),(R (R (R Z2008 u71 71) u111 111) u119 119),Z2995,Z4156⟩⟩,⟨⟨(R Z298 u66 66),Z1277,(R (R Z2219 u111 111) u123 123),Z3620⟩,⟨Z614,(R Z1471 u61 61),(R Z2460 u64 64),Z3880⟩,⟨Z926,(R u98 Z1828 98),(R (R Z2752 u119 119) u125 125),Z4044⟩,⟨(R u18 Z1081 18),Z2039,(R u128 Z3115 128),(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z420 1),(R u82 Z1329 82),Z2243,Z3716⟩,⟨(R u79 Z658 79),Z1532,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3912⟩,⟨Z962,(R Z1877 u33 33),(R (R Z2884 u55 55) u64 64),Z4104⟩,⟨(R u7 Z1132 7),Z2074,Z3328,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 Z1202 32),(R u34 Z2125 34),Z3506⟩,⟨Z515,(R u32 Z1395 32),Z2309,Z3789⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u98 Z1739 98),Z2655,Z3943⟩,⟨(R u82 Z1012 82),(R u98 Z1932 98),(R (R Z2959 u123 123) u125 125),Z4130⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1251,Z2174,Z3589⟩,⟨(R u79 Z556 79),Z1429,(R Z2376 u126 126),Z3835⟩,⟨(R u79 Z810 79),Z1792,(R Z2699 u114 114),Z4025⟩,⟨Z1057,Z2013,Z3071,(R (R Z4161 u62 62) u126 126)⟩⟩,⟨⟨(R u7 Z319 7),(R Z1286 u81 81),Z2224,Z3637⟩,⟨Z628,Z1490,(R u128 Z2477 128),Z3884⟩,⟨Z937,(R u98 Z1839 98),(R (R Z2778 u50 50) u62 62),(R (R Z4049 u62 62) u126 126)⟩,⟨(R u18 Z1089 18),Z2043,(R u63 Z3246 63),(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z441 65),Z1341,Z2254,Z3722⟩,⟨Z664,(R u63 (R u32 Z1557 32) 63),(R (R Z2615 u55 55) u59 59),Z3916⟩,⟨(R Z967 u81 81),Z1886,Z2901,Z4110⟩,⟨Z1156,Z2091,Z3339,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1214,(R u34 Z2134 34),Z3536⟩,⟨(R u79 Z539 79),(R u32 Z1401 32),(R (R Z2325 u111 111) u125 125),Z3801⟩,⟨Z777,Z1754,(R Z2670 u50 50),Z3950⟩,⟨Z1027,(R u98 Z1943 98),(R (R Z2964 u123 123) u125 125),Z4136⟩⟩,⟨⟨(R u65 Z227 65),Z1262,Z2192,Z3596⟩,⟨Z565,(R Z1445 u96 96),(R u63 Z2390 63),Z3849⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1800 34),(R (R Z2726 u55 55) u61 61),Z4031⟩,⟨Z1065,Z2021,(R (R Z3092 u59 59) u64 64),(R (R Z4166 u62 62) u126 126)⟩⟩,⟨⟨Z396,(R u18 Z1302 18),Z2230,Z3651⟩,⟨(R u79 Z646 79),(R (R Z1497 u95 95) u125 125),(R Z2483 u111 111),Z3896⟩,⟨Z948,Z1854,Z2789,Z4056⟩,⟨(R u82 Z1108 82),Z2047,(R u128 (R u127 Z3298 127) 128),(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z449 65),(R Z1364 u59 59),Z2259,Z3739⟩,⟨Z687,(R u32 Z1617 32),Z2623,Z3923⟩,⟨(R u18 Z981 18),Z1894,(R u128 Z2905 128),Z4114⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2097,Z3417,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
