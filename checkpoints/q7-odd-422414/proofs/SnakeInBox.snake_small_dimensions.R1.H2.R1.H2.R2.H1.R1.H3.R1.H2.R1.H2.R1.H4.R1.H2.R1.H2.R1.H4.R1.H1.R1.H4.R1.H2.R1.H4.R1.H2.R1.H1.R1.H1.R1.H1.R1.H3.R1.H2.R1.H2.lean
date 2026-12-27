import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2546415 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 1966192) (lf 141838208024582) (lf 141838208024582)) (lf 106114751766673) (lf 50033618231379) (lf 13724918087124272185396)) (node (node (lf 5570256915) (lf 123159932829786) (lf 5570256915) (lf 5570256915)) (lf 35737953558581) (lf 136903762043081) (lf 8657969217)) (node (lf 990879889489035404) (lf 106115221553312) (lf 53332555800657) (lf 3277117)) (node (lf 58827026554891) (lf 6241755211) (lf 62129722712141) (lf 3391851))) (node (node (node (lf 891803995751907463) (lf 100067235512366) (lf 891803995751907463) (lf 891803995751907463)) (lf 32439150206995) (lf 981902380739747986) (lf 1990871)) (node (node (lf 3691175955) (lf 136355548954736) (lf 3691175955) (lf 3691175955)) (lf 1116994424628740264) (lf 120410684874907) (lf 3211535)) (node (lf 106113677893777) (lf 118211393167559) (lf 123709823844512) (lf 3195211)) (node (lf 3288703019) (lf 5436465227) (lf 139104396091565) (lf 3424627))) (node (node (node (lf 909820593553113227) (lf 117660227125306) (lf 909820593553113227) (lf 909820593553113227)) (lf 1089973376620331187) (lf 14832836821) (lf 16712016089)) (node (lf 3959660571) (lf 102816283967642) (lf 53332555702301) (lf 3326245)) (node (lf 3691372583) (lf 15638012103) (lf 1908841) (lf 3473751)) (node (lf 3288719399) (lf 62128917192783) (lf 132507057856689) (lf 3359103))) (node (node (node (lf 647215) (lf 138551351017536) (lf 647215) (lf 647215)) (lf 16443187381) (lf 14564384967) (lf 139104597410012)) (node (lf 120409073868947) (lf 95509714830349899516968988) (lf 139103322218653) (lf 3391797)) (node (lf 7046897705) (lf 12175256455500821782538) (lf 1925227) (lf 3490145)) (node (lf 62125695688721) (lf 114912858284177) (lf 1666395090623021106) (lf 123154966773776)))) (node (node (node (node (lf 9799024774) (lf 100066027552796) (lf 9799024774) (lf 9799024774)) (lf 132504104607913) (lf 63228026216531) (lf 139104664576213)) (node (node (lf 14161191059) (lf 136354072559706) (lf 14161191059) (lf 14161191059)) (lf 66524279136297) (lf 1794139) (lf 3195139)) (node (lf 221207) (lf 1745097) (lf 53332287299617) (lf 3440961)) (node (lf 10994736881380184383498) (lf 5436448781) (lf 68727060930637) (lf 3539307))) (node (node (node (lf 1138699) (lf 102266795671606) (lf 1138699) (lf 1138699)) (lf 63225878470707) (lf 5973385299) (lf 2039929)) (node (node (lf 5838659591) (lf 138555109113976) (lf 5838659591) (lf 5838659591)) (lf 33539064422427) (lf 120410617757850) (lf 3244315)) (node (lf 105563922071696) (lf 117661570236615) (lf 1859683) (lf 3440975)) (node (lf 3288702989) (lf 114912858300615) (lf 1135037413930401964) (lf 3277173))) (node (node (node (lf 918828892453732493) (lf 131953878499386) (lf 918828892453732493) (lf 918828892453732493)) (lf 3825639475) (lf 14832803989) (lf 136905641238713)) (node (lf 6107127827) (lf 68723839311931) (lf 123709890977997) (lf 3244331)) (node (lf 100617059377319) (lf 14027399305) (lf 8121032777) (lf 3359067)) (node (lf 96768768688294) (lf 53331750395921) (lf 132506990739632) (lf 3473791))) (node (node (node (lf 97317584773257) (lf 128656685744206) (lf 97317584773257) (lf 97317584773257)) (lf 31339772796951) (lf 53332287348821) (lf 139104597410012)) (node (lf 981886983818403986) (lf 35738221944865) (lf 9298154428528259072156) (lf 3473719)) (node (lf 12416589993) (lf 129206509478091) (lf 1630362445917470762) (lf 3260771)) (node (lf 62126769446953) (lf 132506252353741) (lf 134706483585203) (lf 136349106503696)))) (node (node (node (node (lf 581639) (lf 117658213859356) (lf 581639) (lf 581639)) (lf 8855301943827497320616) (lf 12470404365078758055954) (lf 139104933028021)) (node (node (lf 12013756563) (lf 133055940280416) (lf 12013756563) (lf 12013756563)) (lf 11511308765289750364200) (lf 50033349713947) (lf 3293443)) (node (lf 4362346525) (lf 47834058006599) (lf 106390194929471084095471648) (lf 3195205)) (node (lf 102816082649227) (lf 15906480331) (lf 13429788191944845393964) (lf 3342701))) (node (node (node (lf 614411) (lf 119858981978166) (lf 614411) (lf 614411)) (lf 11289920813158069854226) (lf 7852466261) (lf 66527500640313)) (node (lf 118209782145159) (lf 1414163272303001626) (lf 68725987057755) (lf 3440927)) (node (lf 1417385) (lf 5436416071) (lf 1982691) (lf 3244369)) (node (lf 11611234445) (lf 13960339654) (lf 62129722695729) (lf 3375481))) (node (node (node (lf 647185) (lf 113262583201856) (lf 647185) (lf 647185)) (lf 3825639445) (lf 48934106488855) (lf 68727329366077)) (node (lf 50031738707987) (lf 68723570860077) (lf 121510733455517) (lf 3440943)) (node (lf 95668787273862) (lf 1663051) (lf 13282196226605859799080) (lf 3490139)) (node (lf 11745444006) (lf 62128917192721) (lf 1990771) (lf 85771570872336))) (node (node (node (lf 936845489248239752) (lf 138552290541646) (lf 936845489248239752) (lf 936845489248239752)) (lf 1396146674501828630) (lf 66526426882121) (lf 8658067577)) (node (lf 85837127663781805736280084) (lf 11806492703664571285536) (lf 794719) (lf 3211577)) (node (lf 15637881001) (lf 129206509461643) (lf 130307900137643) (lf 3424615)) (node (lf 97318524526737) (lf 123709085524113) (lf 2007157) (lf 1490998)))) (node (node (node (node (lf 13355786375) (lf 131951865233436) (lf 13355786375) (lf 13355786375)) (lf 8855301943827363070096) (lf 133605361361107) (lf 1117027414004367540)) (node (node (lf 46732801122323) (lf 133056611369066) (lf 46732801122323) (lf 46732801122323)) (lf 106115288719529) (lf 12765570287405265141786) (lf 3482023)) (node (lf 6510092321) (lf 47834057990151) (lf 123709890896033) (lf 3162439)) (node (lf 837765199746654346) (lf 14027432077) (lf 132507057873069) (lf 3457393))) (node (node (node (lf 13624254603) (lf 136351656640566) (lf 13624254603) (lf 13624254603)) (lf 133603213615283) (lf 14564368595) (lf 13872528070709319761976)) (node (lf 117659959222406) (lf 12550815914) (lf 68725718605853) (lf 3195173)) (node (lf 1368103) (lf 7047094345) (lf 196819561496646) (lf 3342675)) (node (lf 15906218125) (lf 62127843434573) (lf 13577380161132188991536) (lf 3219847))) (node (node (node (lf 5301985291) (lf 128655746220096) (lf 5301985291) (lf 5301985291)) (lf 12416622771) (lf 12617996333166656798742) (lf 14020102025498824900668)) (node (lf 120407060603027) (lf 35738221912093) (lf 139103322218709) (lf 3162419)) (node (lf 3825541159) (lf 58829979639883) (lf 136355549880520) (lf 3318163)) (node (lf 35737416622121) (lf 132505178595533) (lf 63228563054643) (lf 105562780467216))) (node (node (node (lf 1543675923) (lf 131955757547606) (lf 1543675923) (lf 1543675923)) (lf 12416639143) (lf 123709622509781) (lf 8658034801)) (node (lf 720662262378037388) (lf 12953518256) (lf 6376054863) (lf 3440955)) (node (lf 58827026571307) (lf 1053962173263995018) (lf 1062978719843958954) (lf 3211625)) (node (lf 132503030849705) (lf 8265082710607389065360) (lf 68727329415221) (lf 1753174))))) (node (node (node (node (node (lf 1138823) (lf 1982578) (lf 1138823) (lf 1138823)) (lf 132504104607917) (lf 63227757764691) (lf 13724936101522781667380)) (node (node (lf 5570453523) (lf 128657491050586) (lf 5570453523) (lf 5570453523)) (lf 66524279136309) (lf 136904298930389) (lf 8657838145)) (node (lf 2214813719) (lf 630857) (lf 53332555800609) (lf 3350935)) (node (lf 58827831861259) (lf 7315497035) (lf 62129722712109) (lf 3441003))) (node (node (node (lf 110510650499207) (lf 105564793733166) (lf 110510650499207) (lf 110510650499207)) (lf 63225878454323) (lf 1089988771796639890) (lf 1990839)) (node (node (lf 5838659603) (lf 138554572243056) (lf 5838659603) (lf 5838659603)) (lf 1531963) (lf 120960977617098) (lf 3244303)) (node (lf 123705863938193) (lf 113812943986823) (lf 123709823778976) (lf 3244363)) (node (lf 4094009387) (lf 5436465223) (lf 132507057627309) (lf 3178869))) (node (node (node (lf 86321394720907) (lf 119859250413626) (lf 86321394720907) (lf 86321394720907)) (lf 1089971177462849682) (lf 16443449557) (lf 16712016057)) (node (lf 6107144219) (lf 35738222026805) (lf 68725987057693) (lf 3211559)) (node (lf 3154436103) (lf 13490512009) (lf 8121098345) (lf 3490135)) (node (lf 3154468903) (lf 53331750412305) (lf 132507057660081) (lf 3383707))) (node (node (node (lf 9961593105863934033926) (lf 117661569302606) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 1098979476296319124) (lf 14430134471) (lf 16980541676)) (node (lf 120409073868939) (lf 1581121) (lf 139103053717661) (lf 3359031)) (node (lf 11879653543) (lf 12175328513094859710474) (lf 59930565173323) (lf 3514795)) (node (lf 35737416605713) (lf 132506252353743) (lf 16443662563) (lf 128652524994576)))) (node (node (node (node (lf 1105927) (lf 102265050841116) (lf 1105927) (lf 1105927)) (lf 132503030800529) (lf 50033618214931) (lf 139104664576181)) (node (node (lf 10403111059) (lf 138553095848026) (lf 10403111059) (lf 10403111059)) (lf 66524816023605) (lf 51133398278219) (lf 3227907)) (node (lf 1288081172622163990) (lf 1745101) (lf 106390194929471084095537232) (lf 3522881)) (node (lf 102816082665643) (lf 7315628109) (lf 68727060930605) (lf 3178861))) (node (node (node (lf 106507) (lf 105565330604086) (lf 106507) (lf 106507)) (lf 63225610002451) (lf 6241820755) (lf 66528306077785)) (node (lf 5838921751) (lf 32439015923739) (lf 1810525) (lf 3490077)) (node (lf 123156108116112) (lf 113263121064070) (lf 7718396003) (lf 3457359)) (node (lf 7315267629) (lf 114363102478534) (lf 1135039063399170220) (lf 3309941))) (node (node (node (lf 139275) (lf 133053390143546) (lf 139275) (lf 139275)) (lf 4094074931) (lf 1761367) (lf 1121530463204868280)) (node (lf 3959644171) (lf 33539064504349) (lf 139103322218715) (lf 3309867)) (node (lf 96218610196615) (lf 15638143177) (lf 8121032745) (lf 3391835)) (node (lf 96768768688294) (lf 62127843418129) (lf 132506990543024) (lf 3506559))) (node (node (node (lf 114910844690577) (lf 131955220676686) (lf 114910844690577) (lf 114910844690577)) (lf 31339772698647) (lf 66526426882133) (lf 139104597410012)) (node (lf 981886983818403978) (lf 35737953509409) (lf 6510338139) (lf 3506487)) (node (lf 11879653513) (lf 129207314784459) (lf 1630362445917274154) (lf 3309923)) (node (lf 62126769446929) (lf 123709085556881) (lf 16309313715) (lf 138548129792016)))) (node (node (node (node (lf 2617434119) (lf 119857237147676) (lf 2617434119) (lf 2617434119)) (lf 8855234388183685070992) (lf 12470512451469814947858) (lf 136905641074869)) (node (node (lf 14161240211) (lf 136354475212896) (lf 14161240211) (lf 14161240211)) (lf 11511308769138242388008) (lf 12765570287955625001034) (lf 3326211)) (node (lf 6509830173) (lf 5302198343) (lf 106390194929471083827036192) (lf 3227973)) (node (lf 129205167055019) (lf 13758980237) (lf 13429788193594314162220) (lf 3285391))) (node (node (node (lf 2885902347) (lf 123157516910646) (lf 2885902347) (lf 2885902347)) (lf 11289920815357093109778) (lf 5973385237) (lf 13872528070710125199448)) (node (lf 100065692762246) (lf 1414163272302936090) (lf 53332555816989) (lf 3490079)) (node (lf 1482921) (lf 5973286983) (lf 7047241799) (lf 3260753)) (node (lf 15906218155) (lf 13893189830) (lf 62129722499121) (lf 3424633))) (node (node (node (lf 5301985297) (lf 117660629778496) (lf 5301985297) (lf 5301985297)) (lf 7852204085) (lf 47834326425623) (lf 68727329235005)) (node (lf 50031738707979) (lf 68723570860061) (lf 139103053766861) (lf 3457327)) (node (lf 100066833784966) (lf 50033081294923) (lf 136905372803273) (lf 3539291)) (node (lf 1450033) (lf 101553310987325458780586000) (lf 64329148555347) (lf 95667175669776))) (node (node (node (lf 936845490254913676) (lf 119861129461846) (lf 936845490254913676) (lf 936845490254913676)) (lf 1396146674501730326) (lf 66526963769429) (lf 8658067569)) (node (lf 85837127663781805736280076) (lf 11806492703664302850080) (lf 6376087639) (lf 3309881)) (node (lf 15637749897) (lf 129207314768011) (lf 129758144512202) (lf 3457383)) (node (lf 132503030849709) (lf 132505178546321) (lf 68727597867123) (lf 1523770)))) (node (node (node (node (lf 11208417415) (lf 133051376877596) (lf 11208417415) (lf 11208417415)) (lf 1466419) (lf 133605361377491) (lf 2040051)) (node (node (lf 116558702747794) (lf 136355146301546) (lf 116558702747794) (lf 116558702747794)) (lf 136902151184567) (lf 121510733439179) (lf 3514795)) (node (lf 35736342732817) (lf 5302181895) (lf 123709622460577) (lf 3211591)) (node (lf 1053937981860438154) (lf 15906611405) (lf 139104127639757) (lf 3482023))) (node (node (node (lf 11476885643) (lf 138550679928886) (lf 11476885643) (lf 11476885643)) (lf 102816619585683) (lf 14832804051) (lf 16712114409)) (node (lf 1269787) (lf 12550815898) (lf 68725987057749) (lf 3227941)) (node (lf 30239724216359) (lf 7047159881) (lf 196819561496614) (lf 3359063)) (node (lf 1433647) (lf 53331750412361) (lf 13577380161132188794928) (lf 3375485))) (node (node (node (lf 385031) (lf 131954281152576) (lf 385031) (lf 385031)) (lf 12148170901) (lf 12617996332616565440534) (lf 14020102025498824769596)) (node (lf 102814874558603) (lf 68723839311917) (lf 123709890928797) (lf 3277107)) (node (lf 7046766631) (lf 50033081278475) (lf 136355549880488) (lf 3375457)) (node (lf 62125695688745) (lf 114912858316945) (lf 1666395641519816786) (lf 113259361976336))) (node (node (node (lf 3422740499) (lf 133055269191766) (lf 3422740499) (lf 3422740499)) (lf 12282388647) (lf 136903762043093) (lf 8658034785)) (node (lf 990879889489084564) (lf 12953518240) (lf 778327) (lf 3506491)) (node (lf 58827831877675) (lf 1053962173398212746) (lf 129207784521898) (lf 3309929)) (node (lf 106114751783057) (lf 8855378520966094717072) (lf 68727597867093) (lf 1785946))))) (node (node (node (node (node (lf 1204359) (lf 2031736) (lf 1204359) (lf 1204359)) (lf 132503030833297) (lf 63228026200147) (lf 13724936103172250435636)) (node (node (lf 10403094675) (lf 131956025983066) (lf 10403094675) (lf 10403094675)) (lf 35737953558569) (lf 136904298930377) (lf 3162371)) (node (lf 270363) (lf 178126521466952) (lf 70925010313297) (lf 3375425)) (node (lf 10994520702001000833034) (lf 6241787981) (lf 68726792478797) (lf 3457387))) (node (node (node (lf 109962438189190) (lf 131953073193006) (lf 109962438189190) (lf 109962438189190)) (lf 63225475784723) (lf 1089990970819895442) (lf 1761463)) (node (node (lf 47832446984211) (lf 136355683172466) (lf 47832446984211) (lf 47832446984211)) (lf 33539064487979) (lf 120960977617050) (lf 3162391)) (node (lf 123708011454621) (lf 118210990497927) (lf 123709555343520) (lf 3342667)) (node (lf 7315234859) (lf 5302214727) (lf 139104127393965) (lf 3195253))) (node (node (node (lf 918828891648401546) (lf 123157785346106) (lf 918828891648401546) (lf 918828891648401546)) (lf 1089973376486105234) (lf 14564368533) (lf 16711884985)) (node (lf 50031738724379) (lf 35738222026797) (lf 105181121517887267174711324) (lf 3326247)) (node (lf 3691307015) (lf 14564335817) (lf 7584161865) (lf 3539287)) (node (lf 1360113478899417126) (lf 62127843434513) (lf 132506789224625) (lf 3408255))) (node (node (node (lf 1187857) (lf 119860592590926) (lf 1187857) (lf 1187857)) (lf 1499191) (lf 972895731106496662) (lf 16980541660)) (node (lf 837755303000948874) (lf 35738222010417) (lf 139103053652125) (lf 3408183)) (node (lf 12416524455) (lf 12175328519691929477130) (lf 58830516477995) (lf 3539297)) (node (lf 62126769446957) (lf 123709085573265) (lf 16443662515) (lf 131951059927056)))) (node (node (node (node (lf 188423) (lf 105563585773596) (lf 188423) (lf 188423)) (lf 132504104607889) (lf 63227757748243) (lf 134706483601589)) (node (node (lf 12013723795) (lf 128657893703776) (lf 12013723795) (lf 12013723795)) (lf 66524816023593) (lf 51133398278171) (lf 3260675)) (node (lf 1318945) (lf 14228750536) (lf 106389051217826615441096736) (lf 3547567)) (node (lf 129204361732267) (lf 14027432139) (lf 62129722466349) (lf 3244397))) (node (node (node (lf 221195) (lf 113261912113206) (lf 221195) (lf 221195)) (lf 63225878437907) (lf 7852433491) (lf 66528306077753)) (node (lf 47832446984199) (lf 11584825526706189451290) (lf 53332555817045) (lf 3359007)) (node (lf 123158188531868) (lf 117661167575174) (lf 194621209395299) (lf 3490127)) (node (lf 7315365933) (lf 114363102478534) (lf 1974385) (lf 3342709))) (node (node (node (lf 139271) (lf 136351925076026) (lf 139271) (lf 139271)) (lf 7852171315) (lf 48934106587207) (lf 2072701)) (node (lf 6107127819) (lf 68723570860085) (lf 123709890977949) (lf 3326251)) (node (lf 100617059360903) (lf 14564270217) (lf 66528037642313) (lf 3440987)) (node (lf 11812593834) (lf 62128917192777) (lf 132506722107568) (lf 3539327))) (node (node (node (lf 792721505079361672) (lf 133054732320846) (lf 792721505079361672) (lf 792721505079361672)) (lf 30239992635415) (lf 53332287348809) (lf 1056863)) (node (lf 981886983751221386) (lf 11806492703664571351088) (lf 6510338135) (lf 3522871)) (node (lf 15637815465) (lf 129207314800843) (lf 1630361895557480490) (lf 3342691)) (node (lf 91882494582086001678942224) (lf 132505178579089) (lf 16309182643) (lf 1277980)))) (node (node (node (node (lf 4765048839) (lf 123155772080156) (lf 4765048839) (lf 4765048839)) (lf 8855301943827497320592) (lf 12470512453668838203410) (lf 139104664330421)) (node (node (lf 14161436819) (lf 138553498501216) (lf 14161436819) (lf 14161436819)) (lf 106115288719541) (lf 12765570287955625000986) (lf 3350935)) (node (lf 4362346513) (lf 5839069255) (lf 123709890961617) (lf 3293509)) (node (lf 129204361715851) (lf 14832771277) (lf 139104396091627) (lf 3375473))) (node (node (node (lf 5033385995) (lf 128655075131446) (lf 5033385995) (lf 5033385995)) (lf 102816619602099) (lf 7852499029) (lf 13872528070710125199416)) (node (lf 117657878806662) (lf 1414162721943142426) (lf 68725718605909) (lf 3522847)) (node (lf 1482925) (lf 7047028807) (lf 7047241767) (lf 3162451)) (node (lf 11879686285) (lf 1712209) (lf 62129454063665) (lf 3449251))) (node (node (node (lf 385035) (lf 119859653066816) (lf 385035) (lf 385035)) (lf 7852236853) (lf 12617996333166656897094) (lf 68726792364093)) (node (lf 85232590957988797898440714) (lf 35738221977629) (lf 121510733389981) (lf 3522863)) (node (lf 1384489) (lf 58829174317131) (lf 136905372803241) (lf 3244381)) (node (lf 35737416622125) (lf 101553901283135817486237712) (lf 64329148555315) (lf 100065222246416))) (node (node (node (lf 936845490254913672) (lf 123159664394326) (lf 936845490254913672) (lf 936845490254913672)) (lf 1396146124410372118) (lf 66526963769417) (lf 8658067553)) (node (lf 121506840682651) (lf 106115288670369) (lf 6376087631) (lf 3359035)) (node (lf 1400875) (lf 981897982156300426) (lf 129758144512170) (lf 3506535)) (node (lf 106114751783081) (lf 132506252353681) (lf 66528306159701) (lf 1572928)))) (node (node (node (node (lf 13355901063) (lf 136349911810076) (lf 13355901063) (lf 13355901063)) (lf 32439284441139) (lf 120410953375891) (lf 2040023)) (node (node (lf 116560313360530) (lf 138554169589866) (lf 116560313360530) (lf 116560313360530)) (lf 136902151184565) (lf 121510733439131) (lf 3547567)) (node (lf 53330676293661) (lf 5839052807) (lf 123709823844560) (lf 3342663)) (node (lf 1053944578930204810) (lf 15906480269) (lf 139104127639725) (lf 3506545))) (node (node (node (lf 13624369291) (lf 105565599039546) (lf 13624369291) (lf 13624369291)) (lf 133603213631667) (lf 16443416787) (lf 16712114393)) (node (lf 1946378259) (lf 12550750362) (lf 53332555767837) (lf 3260709)) (node (lf 3154452519) (lf 14027399367) (lf 196819561267238) (lf 3408215)) (node (lf 26941189349415) (lf 62127843434569) (lf 13577380161131920359472) (lf 3391869))) (node (node (node (lf 647175) (lf 133053792796736) (lf 647175) (lf 647175)) (lf 16443154611) (lf 119311441748167) (lf 14020102025498287898684)) (node (lf 120407060603019) (lf 68723839311901) (lf 139103322218701) (lf 3309875)) (node (lf 3825606697) (lf 58829174300683) (lf 131957033337000) (lf 3408225)) (node (lf 35737416622097) (lf 123709085573321) (lf 1666395641519816754) (lf 117657408552976))) (node (node (node (lf 5570224147) (lf 136353804124246) (lf 5570224147) (lf 5570224147)) (lf 828762948696850582) (lf 123709622509769) (lf 8658034753)) (node (lf 990879889489084556) (lf 12953452704) (lf 778319) (lf 3522875)) (node (lf 32438747488267) (lf 1679437) (lf 1941613) (lf 3342697)) (node (lf 132504104607919) (lf 8855446076609772716176) (lf 68727597867061) (lf 1835104))))) (node (node (node (node (node (lf 1204363) (lf 2064508) (lf 1204363) (lf 1204363)) (lf 106114751733905) (lf 63227623530515) (lf 139104933028083)) (node (node (lf 12013707411) (lf 133055537627226) (lf 12013707411) (lf 12013707411)) (lf 66524816023607) (lf 1117012018962530504) (lf 3187075)) (node (lf 270359) (lf 1679561) (lf 53332555735073) (lf 3408193)) (node (lf 10994736874783114616842) (lf 7315529805) (lf 68726792478765) (lf 3506539))) (node (node (node (lf 109962438246537) (lf 136351119769646) (lf 109962438246537) (lf 109962438246537)) (lf 32439284424723) (lf 1744981) (lf 136355683942582)) (node (node (lf 3691175943) (lf 138554706460786) (lf 3691175943) (lf 3691175943)) (lf 33539064487963) (lf 120960977551514) (lf 3277079)) (node (lf 123708011454609) (lf 118211393151111) (lf 1013430876934635680) (lf 3408207)) (node (lf 4094042157) (lf 12322848423588720623686) (lf 1080994218401956012) (lf 3228021))) (node (node (node (lf 918828892453707914) (lf 128655343566906) (lf 918828892453707914) (lf 918828892453707914)) (lf 1482805) (lf 16443482325) (lf 136905641238745)) (node (lf 3959644179) (lf 35738222026781) (lf 123709890978005) (lf 3162411)) (node (lf 10846928735012546469894) (lf 15638077641) (lf 7584161833) (lf 3211609)) (node (lf 97318524510375) (lf 62128917192781) (lf 132506990739664) (lf 3441023))) (node (node (node (lf 114910844559501) (lf 123159127523406) (lf 114910844559501) (lf 114910844559501)) (lf 31339772796967) (lf 1777753) (lf 16980476124)) (node (lf 981870491076804746) (lf 35738222010401) (lf 8265136760400524181660) (lf 3424567)) (node (lf 15637749927) (lf 120410416455883) (lf 1630362445917470794) (lf 3162467)) (node (lf 35737416572945) (lf 132505178595473) (lf 134706483716275) (lf 133050571571216)))) (node (node (node (node (lf 319495) (lf 113260167282716) (lf 319495) (lf 319495)) (lf 7084346957107568115856) (lf 63228026183699) (lf 139104933028053)) (node (node (lf 14161207443) (lf 131956428636256) (lf 14161207443) (lf 14161207443)) (lf 11511056563710617616424) (lf 51133398212635) (lf 3285391)) (node (lf 2214830097) (lf 1630279) (lf 106390194929471084095537184) (lf 3178821)) (node (lf 129205167038635) (lf 14832738507) (lf 13429734148749316948012) (lf 3309933))) (node (node (node (lf 352267) (lf 117659958689846) (lf 352267) (lf 352267)) (lf 11289668611578937106450) (lf 6241853525) (lf 66528305946681)) (node (lf 10256777044238822162438) (lf 1414163272303001642) (lf 53332555817037) (lf 3408159)) (node (lf 160532187676712) (lf 1646665) (lf 1917155) (lf 3178833)) (node (lf 11879686315) (lf 13960339658) (lf 62129722695761) (lf 3252619))) (node (node (node (lf 385041) (lf 138550948364346) (lf 385041) (lf 385041)) (lf 4094107701) (lf 48934106587159) (lf 68727329366109)) (node (lf 6107389979) (lf 33539064438813) (lf 139103053766869) (lf 3408175)) (node (lf 100067236446375) (lf 8560262142083443769480) (lf 66528037642281) (lf 3473755)) (node (lf 11812593830) (lf 53331750363153) (lf 1085497268139327664) (lf 1179664))) (node (node (node (lf 936836693155217544) (lf 136353267253326) (lf 936836693155217544) (lf 936836693155217544)) (lf 1396146674501828646) (lf 66526963769431) (lf 25636634718)) (node (lf 1286173) (lf 11806492703664571351072) (lf 6510338127) (lf 3178809)) (node (lf 12416524425) (lf 120410416439435) (lf 130307900334251) (lf 3408231)) (node (lf 106114751783085) (lf 132506252353737) (lf 1099011914909499570) (lf 1425454)))) (node (node (node (node (lf 11208302727) (lf 128653330300956) (lf 11208302727) (lf 11208302727)) (lf 8855301943827497287824) (lf 120410953392339) (lf 1135043461982863540)) (node (node (lf 7748434236364146507923) (lf 131957099724906) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136901614297269) (lf 12765570287955624935450) (lf 3449251)) (node (lf 6509830161) (lf 5839118407) (lf 123709890961569) (lf 3342661)) (node (lf 129205167022219) (lf 15906513101) (lf 132507057873101) (lf 3441009))) (node (node (node (lf 10403029131) (lf 131953610063926) (lf 10403029131) (lf 10403029131)) (lf 102816485367955) (lf 7852433429) (lf 13872528070710125068344)) (node (lf 117659959222418) (lf 102816351084699) (lf 68725718605901) (lf 3178789)) (node (lf 12081004712) (lf 5973352521) (lf 7047012391) (lf 3277139)) (node (lf 15906250925) (lf 53331750412365) (lf 13577380161132188991568) (lf 3187075))) (node (node (node (lf 647179) (lf 123158187999296) (lf 647179) (lf 647179)) (lf 93091568025198314593337364) (lf 12617996333166656897046) (lf 14020102025498824900700)) (node (lf 102814874558611) (lf 68723839311925) (lf 139103053766813) (lf 3211569)) (node (lf 3288670247) (lf 58829979623499) (lf 132506789159081) (lf 3342685)) (node (lf 62125695688749) (lf 123709085573325) (lf 64329148424243) (lf 102264245534736))) (node (node (node (lf 1204243) (lf 128657222615126) (lf 1204243) (lf 1204243)) (lf 12416639155) (lf 12691900403601495457864) (lf 8658067521)) (node (lf 121506572230797) (lf 106115221553312) (lf 778331) (lf 3391803)) (node (lf 32438747504683) (lf 1053955576194228362) (lf 129758144315562) (lf 3178857)) (node (lf 97318524493969) (lf 8855446076609906966728) (lf 66528306159669) (lf 1687630)))) (node (node (node (node (lf 13356032135) (lf 138548935098396) (lf 13356032135) (lf 13356032135)) (lf 63225610018867) (lf 133605361344659) (lf 2039991)) (node (node (lf 1237015) (lf 133057014022256) (lf 1237015) (lf 1237015)) (lf 136902151184553) (lf 121510733373595) (lf 3383707)) (node (lf 53330676293649) (lf 12027664488512367419398) (lf 1013430876934635680) (lf 3162443)) (node (lf 1417261) (lf 1695823) (lf 139104396091597) (lf 3391859))) (node (node (node (lf 13624500363) (lf 113262180548666) (lf 13624500363) (lf 13624500363)) (lf 133603213598867) (lf 14295916693) (lf 16712114361)) (node (lf 1946378251) (lf 102816283967642) (lf 68725987057741) (lf 3309861)) (node (lf 3691323431) (lf 14564270279) (lf 196819158614054) (lf 3424599)) (node (lf 3288719403) (lf 44535523123217) (lf 132507057856721) (lf 3416479))) (node (node (node (lf 5301985287) (lf 136352327729216) (lf 5301985287) (lf 5301985287)) (lf 12416622741) (lf 14564384979) (lf 139104664527069)) (node (lf 120409073885339) (lf 95509714816837451367415836) (lf 123709890863261) (lf 3326259)) (node (lf 7046832169) (lf 58829979607051) (lf 136355079848104) (lf 3440993)) (node (lf 62126769446959) (lf 132505178595529) (lf 1666395641519685682) (lf 119856431841296))) (node (node (node (lf 3422773267) (lf 138552827412566) (lf 3422773267) (lf 3422773267)) (lf 1515577) (lf 136904298930391) (lf 8657969249)) (node (lf 990878240020267148) (lf 106115221553312) (lf 1843297) (lf 3178813)) (node (lf 58827831894059) (lf 5436448843) (lf 68727060930667) (lf 3359083)) (node (lf 132503030849681) (lf 1728595) (lf 66528305913909) (lf 1917034))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x208e0f081eb1045 0x208c3e981df0fb1 0xf0427783a68fa7 0x22ae1a2830c9047) (w 0x22b61d9833d075d 0x1ab2457c30f0a71 0x1ed436846ad8f86 0x22ce2a188929163)) (q (w 0x42a45ac7c30e09 0x13ac08c88b7819e 0xeba45cc889109a 0x1a7438548bb87b6) (w 0x22f63da87b28e17 0x1e5e3d987b50f2d 0x1d7a45fc0cf1089 0x144a3afc7b30f6a))) (q (q (w 0x230608c87b389e2 0x1d6a461c5430c65 0x1f0433748c58d5a 0x1f0c3e0469f8d3e) (w 0x2326337875b118f 0x1f0c37a48cb8a26 0x1dce34c87728deb 0x231c3d848cd8a7e)) (q (w 0x233e461866f118f 0x22aa468c36d0945 0x23561d888d3871a 0x1f0446bc7c30f29) (w 0xf6c1f0830c91b3 0x1ad634e86b491b7 0x1aec46ec7af0f19 0x1c4a46fc12f0b22)))) (q (q (q (w 0x2376182859111ba 0x712470c19303a1 0x77c17948e38282 0x239e3e5866e91cb) (w 0xec2474c2c71031 0x58c0a948eb861e 0xeca476c1cd03a2 0x4543f048d591aa)) (q (w 0x11bc3fc48ef8232 0x23ce31885bc91e3 0x1d6c3ca82f30a26 0x8fc00448f58e0a) (w 0x1b663db86d891ef 0x23e609782310d6e 0xbb247dc28704dd 0xf6418648fd8592))) (q (q (w 0x198a47fc33d0656 0x1bd438249018366 0x1a3c35e812e9207 0x241e2ca85c6920b) (w 0x1484291843911a5 0x1c4a469c4a7094a 0x16542b949098f5e 0x24360c880089217)) (q (w 0x243e15d82bd0476 0x1d763de87bf0eb9 0x1d82488c3e30a49 0x1e6c39549138ec6) (w 0x245610482fe8e57 0x1ff248bc3ef0a49 0x1cb248cc7f50d06 0x1a5c373472d8ec6))))) (q (q (q (q (w 0x246e46285108d2f 0x24763de87bf0e0d 0x374004491f85e2 0x36c004492181b2) (w 0x1f0c3a4492381ae 0x249634d86fa8e93 0x1d4237bc7bf0ded 0x1a0c4224925924a)) (q (w 0x19dc44a4927907a 0x220434188549253 0x248c49088429257 0x24b634a87169243) (w 0xc32497c6c1060a 0x137426c893187ba 0x24c2499c5210a4a 0x1f1c33749358992))) (q (q (w 0x137426c830c8f8f 0x134c1b384a6926f 0x1b4e34c86d29273 0x3a6075800701d1) (w 0x1b8a075c3d70619 0x9cc38286e38f86 0x1cfe3da873e9277 0x24fe22c893d8d62)) (q (w 0x1ac239dc7c30e75 0x1a7436a49418d2e 0x250e0f782fc8dab 0x20e24a2c4d30619) (w 0x20be419882f08de 0x1ef239dc73b0eb5 0x1a6c35949478f7e 0x215c14388928d67)))) (q (q (q (w 0x1ee435c49499066 0x14424a5c12f0de2 0x4da34dc69b0ec2 0x1a3c36d494d83de) (w 0xc12347c6bd0466 0x1a5436046bd8e1e 0x94438b8695825e 0x7d44a64251860a)) (q (w 0xbe40d782b88d83 0x1ae635c812e929b 0x15da4a7c1930391 0x7f417c49518326) (w 0x8f611e880292a7 0x24da4aac23b0011 0x1efc3a5495787de 0xa4a4adc73d12b3))) (q (q (w 0x1a0442f495d9296 0x19c4449495f8cf2 0x19fc44949618cea 0x19ec42f49638cf2) (w 0x19f4449496590ae 0x1b9a4b2c9650d06 0x80c17e46e79162 0x259e33988009163)) (q (w 0xe3c1864969900e 0x25ae1eb85230756 0x207a4b6c36f0945 0x1f024b7c2c9058e) (w 0x1f0633782f1116a 0x6cc0e448b585ba 0x25c61f181f30b96 0xa424b9c5430a79)))))) (q (q (q (q (q (w 0x14ac44642919296 0x205406188809297 0x25de0c881cc92eb 0x157a47fc8ff0b99) (w 0x25e62e585c9068e 0x22823e5c7630f95 0x258e4b1888f0cf6 0x17324bdc2350571)) (q (w 0x1e624bec3450696 0x12e444046998d32 0x1dfa3ccc815112a 0x5fc15947c38f86) (w 0x4d4150497f85a6 0x77417949818262 0xaf404882429307 0x1ed43d049858572))) (q (q (w 0xde237cc6f9130f 0x26261d883b3071a 0x16a23bfc8d70efd 0x235e2e685c9072e) (w 0x157c2e6498b82e2 0x16a41838397131b 0x26464c5898f92f2 0x1294254838f06ed)) (q (w 0x26560b4820e9327 0x265e32d891d05dd 0x1ff24ccc1411061 0x1ec431c499b89e2) (w 0x267e12c82ba933b 0x4da4d0c1af026d 0x7440c589a382d2 0x1edc34249a5839e)))) (q (q (q (w 0x4bc00086b7134f 0x26ae0bc81811353 0x264a3cfc7bf0f3d 0x18743fc49ad883a) (w 0x226c1438858935f 0x26ce1a885669363 0x26d630d861d10f5 0x26d4452862110f9)) (q (w 0x26de31287f0936b 0x24dcc21b04f9 0xcb2342c6870d0a 0x6bc17c4687867a) (w 0x741d849bb8336 0x26fe2f985de937b 0x1a1e1d98687075d 0x73c4e0c1af0339))) (q (q (w 0xa1c40249c383a2 0x271e10482f8938b 0x209e426817f104d 0xc324e4c17f0fe5) (w 0xeac2d589cb87be 0x129c23184170736 0x1a7437e49cd8952 0x1bf62f9865a8d3b)) (q (w 0x1eea4e7c1410a7d 0x130c32b49d18dea 0xec01e857a93a7 0x275e1b683b293ab) (w 0x15ec2b981b31399 0x2736310853106da 0x17242e5834707f1 0x276e14382f293b3))))) (q (q (q (q (w 0x27761e881e10b79 0x19824efc5950ae9 0x7c0e749e18be2 0x27960c981cc93c7) (w 0x16f24f3c5f10cc9 0x165433049e987a2 0x27b631287f893d7 0x14c24f7c16302a1)) (q (w 0x188c29849f18c36 0xebc19083fc93e7 0x18ac2ed43fd8766 0x2516267894493eb) (w 0x110c30c49f78946 0x176c2be89e093f3 0x27f607084a493f7 0x118c190894512d9))) (q (q (w 0x25124ffc36f0766 0x28061d984a30642 0x732501c79b0f09 0x199c502c1b3036e) (w 0x28260b181cc940f 0x118e1d984631401 0x1e02500c2290561 0x282e37287818f7e)) (q (w 0xbe2506c43d0845 0xf7c1d84a0f8532 0x284e12e82429423 0x15b250ac5c30b4d) (w 0x14ac4da4a178a56 0x1e843da8782936b 0xaba3d0c5db0ace 0x15f42b34a198d3a)))) (q (q (q (w 0x287622386669437 0x1cd638787b70e69 0x1c7a50fc5a1026d 0x17cc438471f8f6e) (w 0x24d626389349443 0x1472511c5210a4a 0x74c0e74a2587c6 0x28a60e985ba944f)) (q (w 0x209641281dd0fc9 0x2092515c1bb03be 0x15fc32e48258fa6 0x28be20d84a8945b) (w 0x1dc2518c57f0b75 0x132418647718f6a 0x28ce169880c8f6b 0xeb251ac4410619))) (q (q (w 0xc841d54a37803e 0x28ee09a82189473 0x171c2e5816d0abd 0x11e423e830c947b) (w 0x2906242830c947f 0x26aa521c33f0619 0x131c3da4a45863a 0x85c09882148f6b)) (q (w 0x85e2958858842b 0x15aa4fdc9fb0acd 0xf740754a479406 0x29261f183aa81d7) (w 0xc1400089a70e1d 0x87411389a88e1f 0xbec0b482a0934f 0xfbc1864a4b85fa))))))) (q (q (q (q (q (q (w 0x14941ca8520949b 0xc1c1858487149f 0x294e1f8830c94a3 0x1482497c92f025d) (w 0x198252ac523068a 0x1a0c4304a578886 0xf442894a598cea 0x1e763b1879c94b7)) (q (w 0xeaa52ec165026d 0x132c3324a5f86da 0x298e02787d494c3 0x1a3c09748219042) (w 0x299614a86c08d1f 0x148a533c7bf0d5d 0x18da534c12707d6 0x17cc463c66f118e))) (q (q (w 0x2326464850e94d7 0x124c536c9590f89 0x19d42588a6f8cde 0x18842984a7189d6) (w 0xd4c1ad870e94e7 0x128c01e837694eb 0xb741774a77894a 0x17a430c4a798cee)) (q (w 0x48c1fd4a7b84ba 0xc2c184851d0a42 0x29fe1cd85a894fb 0x2a062b682ab0bc1) (w 0x2a0e2a085f10c65 0x144a542c57f0acd 0x1d2a39dc4590e76 0x2424398474b94ce)))) (q (q (q (w 0x1c3a1e9c3d3060a 0x2902484c40b0802 0xfa45264a418906 0xd640618496949b) (w 0x171c0db8a7e94cf 0x1e6c3a74a878b9a 0xd642b684930f0a 0x1e1612e82b88e9f)) (q (w 0x42a3cdc8c50a25 0x43c3f648c58182 0x12c424b4a898f9e 0x282650481d09517) (w 0x1c92546c03d075d 0x41b186930e06 0x2a462cd8572951f 0x1e743b04a9386d2))) (q (q (w 0x1ee43a384768ec3 0x16da23bc3050e22 0x9c23a3c545079a 0x166409b479d9282) (w 0x2a5614f81369283 0x42a3cdc79b0215 0x144a49fc0ab127e 0x1f2c3a14a978776)) (q (w 0x2a6622c87cb8cde 0x66254dc7c50cdd 0x130c4644a9d8366 0x2a8625888c8953f) (w 0x19bc3de87bf0f89 0xc123e2c6570f7b 0x5bc17f47178e2e 0x2a963dd86589547))))) (q (q (q (q (w 0x2a9e2d581b30af5 0x2a623a1c7630e85 0x1a743e64a998156 0x2aae33782b51553) (w 0x1f34376c70d0dd9 0xeba386c66f04e2 0x1bb413a4aad87c6 0x2ac6243851c955f)) (q (w 0x42a559c2530c05 0xe5c28e4ab58156 0x23643374ab78736 0x1c543ac87aa91b3) (w 0x14e2301c3050c06 0x1c4c1824ab98a86 0x2aee30386608e27 0xeba55ec0cf0569))) (q (q (w 0xc340758abf86d2 0xdac26484a29583 0x2b1606784969587 0xc121b2c03106c9) (w 0x24b436247158e2a 0x2372362c147060a 0x1d7c31948dd8356 0x18063d586008ebf)) (q (w 0x14e429f815b0aa1 0x2b1e2008a74925b 0x1d4239ac7350609 0x38c25447518ec6) (w 0x2aa6554866e9593 0xdd2565c0ab04e1 0x2b362ba8573007e 0x4da554caa90561)))) (q (q (q (w 0x1252567c20b040a 0x1492536c66f14da 0x2342568c5230882 0x15042e44ad3898e) (w 0x2b5e18b83a695ab 0x22411c3171045 0x274432d4ad9811a 0x2096171882493a3)) (q (w 0x2302461c6791185 0x13dc45b48c18d06 0x2a2e2758a8a916f 0x29f252dc67f14b5) (w 0x13b439d4a7d89b6 0x2a862758aa08e77 0x25aa3cdc4f10f35 0x19dc45a496b860e))) (q (q (w 0x23d633e88f4916b 0x2348c6910001 0x1a2400046938d26 0x1a2e34580008d13) (w 0x4ba000c68d0001 0x1aec097468d8d6e 0x4be35f812e8d6f 0xc1212bc6e104ad)) (q (w 0x1f3433743058e22 0x19be3e4866e8d77 0x1aaa12bc7bf04ad 0x1edc3b346ab8ec6) (w 0x1b863db87188d7f 0x1b1a352c7b70d49 0x1ee439046c78f6e 0x1c663dc87a48e23)))))) (q (q (q (q (q (w 0x1ae2344c7b90d11 0x1ee418246b98f72 0x1c863d787a6860b 0x1ada345c7af0d15) (w 0x1ebc38946b78f5e 0x1d8e3c987688e27 0x2399c7930e65 0x1d6434840018f26)) (q (w 0x1c563ac87148d23 0x1b7a366c7030d99 0x1c0c34946df8e06 0x1c0e21e8a7a8d27) (w 0x23f23acc3971429 0x13ec55a47678cee 0x1e4e33a8aa08ed3 0x1c523d2c4fb1531))) (q (q (w 0xeaa3d3c47108d6 0x42422d47af861e 0x1f1c4ac873f0932 0xd6456b47b79536) (w 0x1efe4ac87268f73 0x16a40db81311319 0xbba3e6ca3d0f93 0xe6c2e548fd858e)) (q (w 0x285619b892e931b 0x29ee2a4854b125d 0xaea54cc03b0335 0x1a7c3824aa18126) (w 0x2b5e46c85ba956b 0x1b7256dc209026d 0xd9c1d74add8d22 0x2b862cf8a3c95bf)))) (q (q (q (w 0x171c2e681b70b51 0x2b96051869295c7 0x2a6a573c2db0d29 0x1a4c3b64ae992b2) (w 0x2bb6091852295d7 0xbca577c4df07d6 0x1a4c39c4af1956a 0xbe257ac41315e7)) (q (w 0x15fc56b4af784fe 0x2ec1ff84a495af 0x128a57dc45715f3 0x1acc0854afd871a) (w 0x74c17e4aff91ce 0x2c0e2078a749603 0xbea582c7bb0cb5 0x1d443ba4b0784fe))) (q (q (w 0xd6418b85390926 0x2a5614e8a949613 0x195a585cab505dd 0x251c24985db0ac6) (w 0xc19683b08ac7 0xebc587c379161b 0x2c4e2eb865a9623 0x28a258ac201026d)) (q (w 0x10f43324a298afa 0xb7448f865a962f 0x16aa48fc5f30972 0x2a9c2b94b198366) (w 0x2c6e38a877a954f 0x1e3a58ec5951599 0x6b43c7c58f0e2a 0x159c5018740963f))))) (q (q (q (q (w 0xd6418b852b08aa 0x12841d74b218812 0x162c2c4892e9647 0x2c9e2c3892e964b) (w 0x1982594c60f0cc9 0xd442514b2b8c1e 0xdb45534b2d87fe 0x2ec10d82ba965f)) (q (w 0x2cce4c3874c9663 0x15ca59ac5410b8d 0x6942c94b37871e 0x1cd42094b398ace) (w 0x1cd61ac8a6e8827 0x1c72537c05d0e1d 0x13941864b3b8d26 0x1a543c84b3d89c6))) (q (q (w 0x295e2208a56967f 0x163a5a0c57f0cad 0x83417e458f8f1a 0xd0419e85c69687) (w 0x172c1a385c8968b 0xc640068458968f 0x18cc55986388633 0xe141c083a69567)) (q (w 0xc400686929693 0xe441bb4b4b874e 0x1c4c3aa84c4969b 0x165c1b585728eab) (w 0xd961b283a6969f 0x16dc2de838b11b9 0xe042b348dd8a86 0x8341804b518716)))) (q (q (q (w 0x1d763ae850e8603 0x4da5a0c5f31681 0x17a415d4b5384ba 0x178c2ba4b558cca) (w 0x2cd659a853896af 0x42a5acc0df0575 0xd2c483491b9236 0x1c141794b5b868a)) (q (w 0x2d7e06d82bc96bb 0x24c2114b61832e 0xdac5618b63894e 0x148a5b2c30b0992) (w 0xa343b34b67949a 0xb243e04b6983d2 0x2db62be85ce96d7 0x11525b7c0a914e9))) (q (q (w 0x18bc32d4b71862e 0x2a8604a8aa096e7 0x2dd615d81af1531 0x2c9414681e905d9) (w 0x197432d85fd0bf6 0x16262c485b696ef 0x11e42904b798772 0xddc2534b7b96ce)) (q (w 0x108c003809316fb 0x17c45304b7f94ee 0x16542988acc9703 0x2e164f388c69707) (w 0x134626a84d10619 0x15cc2bd839b1631 0x2c66364818689ab 0x2e260d08b878d6e)))))))) (q (q (q (q (q (q (q (w 0x198234dc69b11cd 0xd444fd4b8b8b3e 0x27ee25284a707fe 0x2e3620680a308b5) (w 0xc325c7c5970ae5 0x11ec1864b918aa6 0xe544554b938902 0x165c2e348ab8882)) (q (w 0x2d8e5b184a2972b 0x12925cbc2c905dd 0xdac5484b9981b2 0x2a462ce866686d7) (w 0x225cdc6110cc9 0x1a4c3924b9d81c2 0x2e341b2805700ba 0x1b1c0c24b9f862e))) (q (q (w 0x261c2ed4ba18d1a 0x150429e4ba38f8e 0x435380ae974b 0x2e9e30881368d4f) (w 0x4da581c4051605 0xb143464ba9846a 0x2eb61da85cc9757 0x2e525b8c40916e1)) (q (w 0x1f2c5b84b95949a 0x2ebe10285ce8f97 0xc325d8c57d0cc5 0x16843314bb3872a) (w 0xc342cf8aba976b 0x2d8a55dc419128a 0x2ede59784d50616 0x2d8a5dcc43911a1)))) (q (q (q (w 0x1ae436b4bbb86ce 0x1c7c1b14bbd83da 0x934302471f8d7a 0xc325dfc5db0bc2) (w 0x16743314bc18c1e 0x111c21e88d09787 0x2f16594830c887b 0xc325e3c30b1775)) (q (w 0x2eda595c9451656 0x1d842dd4bb786da 0xc342cd86668ec3 0x2ee62208bb89793) (w 0x2e3a5e5c7030cd1 0x2c8c2534b8f86d2 0xc7a591c36d11a2 0x14ec18280150e36))) (q (q (w 0x1c6e182871a979b 0x1a525e7c30909cd 0x14ea5e8c1e503d2 0x18d25e9c54b027e) (w 0x38c0044bd584ce 0xd441d74bd781c2 0x2f6e09082fa97b3 0x10c4300c7150c01)) (q (w 0x2f7632e865704aa 0x171a45dc3691175 0xf644e54bdf8722 0x28e61ef8a389397) (w 0x16545ad8a570619 0x2f8e05588b697c3 0x2b8a3e4c3910f91 0x1f2451e4be597be))))) (q (q (q (q (w 0x2f9e36d822e8f93 0x2c660d1868b1631 0x1eaa5f4c21b0bc1 0x11bc2894beb8e2a) (w 0x2fbe0c1856c97db 0x144a5ccc41f1731 0x167c333475f8ebe 0x2fce1af869297e3)) (q (w 0x169a5fac3970619 0x16d41794bf78616 0x22f438285130c72 0x239c3e3869f1226) (w 0x2fe619183b08b6b 0x11525fdc40908ad 0x150c2de4bfd8812 0x300647b82ba97ff))) (q (q (w 0x300e249895b08b5 0x2d8a492c9250565 0x3016520847f0992 0xec25e4c9371791) (w 0x1b7c38b4c07867e 0x302e1268c09845e 0x14942918485126d 0x303e3058662981b)) (q (w 0xaca608c20315b5 0xe6c2e34c138d3a 0x168454a4c15861a 0xc3421c8a76982f) (w 0x306e04a84229833 0x289260ec3d71481 0x191c2e34c1f8996 0x198a610c59f0cc2)))) (q (q (q (w 0x1d8452d4c23836e 0x17ec592476187a2 0xe4c0224c258bfa 0x309e2f988c28727) (w 0x15e2614c0c50929 0x252431a45798bce 0x1a3436381888bcf 0xe2421982509857)) (q (w 0x3cc078815d0352 0x9460c982c08353 0x10ce2a6854f1649 0x1a4a2a6c473125d) (w 0xbba2a7c0c70196 0x196a616c28b05ae 0x30be16b82ef04a6 0x30c60ea81d90d19))) (q (q (w 0x30ce06480cd0d21 0x30d626f84db0619 0x30de0ea81d9025d 0xaf261cc0df0579) (w 0xc45474c3b8326 0x30fe00f81d0987b 0x310625380930945 0x2e562418b951481)) (q (w 0x310e22084390949 0x311629785ef0c4d 0x311e24c895b08a9 0x121a624c2390571) (w 0xe441ba4c4b8886 0x2aca626c57b0aea 0x2d542524beb97d6 0x148a5aac4d701be)))))) (q (q (q (q (q (w 0x80417e4c4f87ca 0x8fe11f82ba98a3 0xebc1d8838f1485 0x314e34188e69487) (w 0x195a62ac16702a5 0x24415c4c578c56 0x4e40e84c59857a 0x2cd63b98b3498b7)) (q (w 0x129262ec3270761 0xf7c1d54c5f928a 0x318e35b872298c3 0x319609881f312f1) (w 0xbca633ca851129 0x10ec5d9493b9276 0x6725d9c4a9094e 0x270c47681530262))) (q (q (w 0x4da634c8ed0076 0x161c32c4c6b8366 0x31be0d189a898db 0x14b2638c1910579) (w 0xf9c3f04aeb95d6 0x31ce0ef81dd111e 0x2a762bd8a9d0ae5 0xecc1d7833d1765)) (q (w 0x50c09e89a8867b 0x1be637c85de8287 0x1a325d9c2290bbd 0x1c6c18f46c78d8e) (w 0x31d63cf85de8e37 0x9ba63bc6d50389 0x80c17c4c798452 0x31f649c830c98f7)))) (q (q (q (w 0x2b24211843b094d 0x5dc0be89a89593 0x320621d842298ff 0x317a641c3231421) (w 0xec2642c30d0832 0xf7c5718c878682 0x133c58b8c5e9913 0xb341574c8b8612)) (q (w 0x136c0754c8d843a 0x16943334c8f8a4a 0x324e29585689923 0x32562928ad11485) (w 0x220a64bcc1d0a45 0xd041964c998a56 0x327619f832c9937 0x171a64fc52b0bb9))) (q (q (w 0xe442bd4ca18aa6 0x13c3ed4ca38aea 0xca40104ca580c2 0x32a61e285bc994f) (w 0x20ca655c79310a9 0x2a7c40c4cad8282 0x2ac22b4caf9146 0x215c08b87d89963)) (q (w 0x32d625888069967 0x3044074cb78ff6 0x30440c4cb9907e 0x130c2874cbb9092) (w 0x16662cc8574997b 0x16da65fc3d10f9d 0x3d42744cc18ce6 0x1aea661c51d0a4a))))) (q (q (q (q (w 0x33161648a199432 0x1b2a663c06110a1 0x332e0c28cc98d22 0x33362be84ab0ccd) (w 0x1092667c18b0399 0x1862668c49d0876 0x4da669c663088e 0x11bc4294cd58316)) (q (w 0x336604a84a899af 0x214a13bc2770571 0x5940e44cdb862e 0x334c5484cdd82d2) (w 0x10ec2104cd38b3a 0x287650e86188843 0x337e0e8818d1385 0x15d2670c5a118c9))) (q (q (w 0x33960c68ce38b3a 0x185a673c2590571 0xf444354617943a 0x12cc40f4a1d8786) (w 0xa5409b4ce98962 0x33b652685cc99d7 0x33be42284b31015 0x54a678c5950b91)) (q (w 0xd641d34cf382ca 0x33ae14c8cea99eb 0x33a440984c31115 0x33de510886c99d3) (w 0x226267cc5f714f5 0x17cc3f34cfb8be6 0x181c3314cfd8fd6 0x34060b489a099ff)))) (q (q (q (w 0x11a681c3171059 0xe6603680750732 0x2012682c0530fa9 0xe6c2d348f191e2) (w 0x199433181931a0f 0x342e1308ce71a13 0x313252ec99f14b9 0x64c2bd4c4d8326)) (q (w 0x337666e81369a1b 0xbfa3cccce90f31 0x341c3324d0f853e 0x119c2904d078cc6) (w 0x342c17d4d118956 0x188424e84209a17 0x52c0e744218bde 0xfae1f58a52893b))) (q (q (w 0x4da689c01b039d 0x139a68ac1f903e6 0x2cf41ca8937128a 0x6342cc4d17888e) (w 0x93c1c28a149a33 0x195c2db81a702ba 0x285633985b90cb2 0x73a68dc3c10a21)) (q (w 0x16e268ec16902ca 0x34860ef8d1f8a86 0x199a370c6e10d19 0x345c3334d238b2a) (w 0x18443314d178cc6 0x349e14f82f89a4b 0x198a694ca4d0a39 0x18443304d2b8b2a))))))) (q (q (q (q (q (q (w 0x1d1636a87449a5b 0xc32697c359092d 0x37c2524d3187e6 0x34d60bf85689a67) (w 0xeba69bc03d01d9 0x19ec4544d3986da 0x215a4b0c961112a 0x19ba494ca591252)) (q (w 0x300a466c52b119a 0x27b43f84a598812 0x34ee2048c289807 0x201469ec46f0ff9) (w 0x7d414c82fe9a7f 0x350e69f87f89a83 0xbe26a2c3591139 0x352609b8d4783de))) (q (q (w 0x217a6a5c3b50a39 0x335e30f862519ae 0x199c01b839d0089 0x32926a6c0fb0202) (w 0x35461f18d4f87ea 0x354e0b68167039d 0x22b2644c3071911 0x235a6aac30706f2)) (q (w 0xf044164d578aaa 0x13344694d59906e 0x148c23c80ea9ab7 0x357e51f85249abb) (w 0x1a4a6b0c0611059 0xc326b1c71700aa 0x6dc3ac4d658c2a 0x33460498cd08eb3)))) (q (q (q (w 0x32ca1c9c0390725 0x7c0a94cb391de 0x34f669e87f89acf 0x28c2562c4f71589) (w 0xf7c6504a318ce6 0x1bf633886fc9ad3 0x32c2516c6731459 0x13cc5fd4cb189f6)) (q (w 0x299e27a8a6697f7 0x2dc23dcc4f50f71 0x13ec5c64b7189ea 0x35ae1a28c06971b) (w 0x314a616c6711859 0x19fc68d4c5389e2 0x334e09a8cd29a37 0x25aa690c6791a41))) (q (q (w 0x187451e496b8616 0x1f2e27a87ca9adb 0x342a521c4411485 0x4c46ab4d0b826a) (w 0x233e33c88ce9aaf 0x1d3a535c67114d5 0x13e418c474f89ea 0x247e338891e8633)) (q (w 0x311a4cbc677132d 0x19fc3b04c4789e6 0x30be33b8c2e8ec3 0x33e23afc67b0ebd) (w 0x120c6024cf98bea 0x2c2627c8b08980b 0x2e7a3dbc4fd0f6d 0x1405c4b9f89fa))))) (q (q (q (q (w 0x19fc3a340b7816e 0x1d1e3398b788173 0x346a5bcc4f317f9 0x19e45a04bfd89de) (w 0x346e4558a429683 0x2e0a39ac4f50e69 0x19dc5b54b83860e 0x331633b8cc496d7)) (q (w 0x2c8252cc4f314b1 0x19e446e44f989f2 0x2c8616387c091bb 0x18a6b7c1b30b4d) (w 0x14c26b8c68b0d46 0x260417c4d738bd6 0xf424f83789aeb 0x2254089881e9aef))) (q (q (w 0xc00280e49af3 0x35f60ff8cec9af7 0x24ba6bfc4ab0949 0x14ac29d4d81835a) (w 0x36161b6833c9b07 0x31526c3c581125d 0xa5417c4c55803e 0x21c41e187ea9b13)) (q (w 0x1f441e1880e9b17 0xfc0d9819c9b1b 0x187c2af4d8f8ae2 0x364e6c481369b23) (w 0x73a6cac3170a79 0xc5c4384d978272 0x366e0a489789b33 0x1a1a6cecd550659)))) (q (q (q (w 0xd446234d9f807e 0xa3a623c3af061e 0x22a2147c6b90de2 0x28d429246f18a86) (w 0x1a4251aca510a46 0xfc0cc4da18062 0x51a0ccc5750ae6 0xf144334da38d86)) (q (w 0xb4c37e43c58fc2 0x369e1b688ac9b4b 0x16aa6d4cbb71111 0x226a6d5c5751946) (w 0x27540044dad8a86 0xc1b886869b5f 0x22045fd88749b63 0x17cc43f4db39122))) (q (q (w 0x15b26dbc87b1b6b 0xc241954db986b2 0x36ee23083aa8657 0x11a6dec1fd05f9) (w 0x35c0044dbf873a 0x370e04582ba9b83 0x4d44bd8a990575 0x22c0a8827c9b8b)) (q (w 0x132c3334151800a 0x283a6e4c5951b8f 0x185c5da4a0f8412 0x49c17d4bb58b42) (w 0x37364bd81369b97 0x373e45185f3113d 0x25ee4bd81c705f1 0x1c026e8c1a31741)))))) (q (q (q (q (q (w 0x278c1d94701920a 0x374e2f9883893c7 0x375614f81f505f1 0x316415e803d01cd) (w 0x376628d83ae9baf 0xaea6edc5430c69 0x20d266cc0e119b2 0x37762be857f12a2)) (q (w 0x2f605f80bd0d25 0x7326efc0df094d 0x81c5d44de183fe 0x2f4438b4de38402) (w 0x185e30b86629bcb 0x341c30b8bf70c31 0x375a6f3c26117ef 0x6dc30b4de9893e))) (q (q (w 0x6dc2ba4deb97ee 0x10245844ded9b56 0x37be1a884a89613 0x1bf26bfc3ff1afd) (w 0x2c1237ec6710f7a 0x11c431947bd8d3e 0x2c163388b250866 0x33726f8c22904e1)) (q (w 0x13ec3fc4cdd99ce 0x37d619083b09be7 0x1324263830d1be6 0x19b449d4df79336) (w 0x37e627b87fa9277 0x18844014df79bee 0x37e26fec5f31bf7 0x37de4cd8df7126a)))) (q (q (q (w 0x37dc27ec4fd0fed 0xffc37c82b49bef 0x1be625384a30176 0x50a6ffc1411059) (w 0x30440942cf859e 0x2c262958b089c03 0xec4701cca50fdd 0x1994220830d067e)) (q (w 0x167c3ac85c10c96 0x8344a986630b2a 0x80c4e38ba705f2 0xd644404e0585f2) (w 0x33c7004e0790ce 0x198c60b8e049c03 0x9ba60bce050c7e 0x14ac0a08d351416))) (q (q (w 0x10b458d4a0b8452 0xcd40af85510706 0x14fc2b685e10bba 0x5fc50581c50a76) (w 0x280c3b986d30a56 0x9bc372879f0dd2 0x1fe2372c1410452 0x5fc41a4a0b8156)) (q (w 0x19ec34d4b1b9052 0x3ec01b80449c0b 0x19ec46540378202 0xc0ce81cc9c13) (w 0x3836061880a9c17 0x1fc2707ce0b02a5 0x13c3e74e119416 0x15f41a8856a9c27))))) (q (q (q (q (w 0x31de63b86ba9c2b 0x173270bc1411071 0x2ac1394e1987ce 0x7140178c6e9c37) (w 0x387613f82f698df 0xbc2671c18f19c5 0x89c13a4e1f83be 0xe761ce85aa844f)) (q (w 0x38860ac8253025d 0x24a6494861112c9 0x36ca711c06110cd 0x10245d94e258e86) (w 0x28ac3e9885a9767 0x1a0433e88a08fa7 0x2bc61438af09c4f 0x125a714c1fb05f9))) (q (q (w 0x28243f74925924a 0x38ae0d586589413 0x2b9a716c4bb0e29 0xf1c2c44ae785ae) (w 0x38be01781888b13 0x1c5a718c1f7026d 0x15ea719c4bf0976 0x38bc0e24e3586e6)) (q (w 0x2a5e23a8a969c5f 0x142a716c4bf1c59 0x350c4634c5798ae 0x38e616d82909c6f) (w 0x38ee2dc862d0cb1 0x16e271ec0d70575 0x14ea328c6350ca2 0x12c42884e3f8282)))) (q (q (q (w 0x11cc23a8b249c83 0x39160a681ce9c87 0xeba723cd431191 0x6ac3c74e4986de) (w 0x392e06586848f1f 0x163a726c36d1559 0x304c35d458f8d6e 0x13c408c8b0a8d6f)) (q (w 0x304e1f285249617 0x149429084db07d5 0x133409288d29c9f 0x394612f803691a7) (w 0x2eea729c3d715bd 0x39025ddc30b0992 0x1a12720c67307a2 0x5d40e54e55814e))) (q (q (w 0x3419b870e8397 0xe24015843700f2 0x42c28785110cb6 0x244c3dd80f301e2) (w 0x1bec37a86ab0d66 0xb4c06084c30562 0x254a015c67509e2 0xf1c6f2407984b2)) (q (w 0x3ce075851c81e3 0x18121c4c4b31851 0x154c6764437885a 0x2d9c24185208c0b) (w 0x38de4cd8e369bcb 0x376a72bc6070cc9 0xcd42a84e598cf2 0xc322a8c53b0a7e))))))))) (q (q (q (q (q (q (q (q (w 0x396e2e5897d0736 0x9ba72ec20d1c31 0x9d209dc2890276 0x29c4d44e5f8212) (w 0x31c7254e618142 0x3952731c68d1c97 0x396c2914e558142 0x14ea732c20d15a2)) (q (w 0xa7417d4e678a5a 0x196a735c1371cd3 0x5fc50c4e6d8962 0x39be52089169433) (w 0x3ac738ca410a49 0x2902739c4db09be 0x39d6291852509be 0x178273bc60f1395))) (q (q (w 0x1a4221bc5dd086e 0x71273cc05b00aa 0x18243324e7b82ee 0x39fe2ca85ca9cfb) (w 0x2bb2740c3f50a45 0x49c6274aed87ea 0x3a162208e5a9d07 0x10862f780930841)) (q (w 0x1482743c3e30b99 0x1742a74e89926e 0x15ec01d833c9d17 0x3a3e7168c369d1b) (w 0x3a460d781b70aed 0x172c2e685a31721 0x2e461f68d308b47 0x98433145a38b46)))) (q (q (q (w 0x1782749c1371a63 0x2d1c68b4e958a56 0x12ac3354e978b96 0x3a6e14688de9d33) (w 0x164a59fcb3f0b25 0xd441d64e9d8706 0xe0c3c885929d3f 0x2a6c3c0856c9d43)) (q (w 0x1df42a84ea38a56 0x6ac2c74ea58d2a 0x2daa753c38b0b1f 0x396c2924ea983be) (w 0x30da72dc52315a2 0x155c1864eab9cf2 0x2f665ec856a8aaf 0x279a756c3f1126d))) (q (q (w 0x17cc40f4eaf89c2 0x32ac4304eb19036 0x3ace14388089957 0x8ca75ac409137d) (w 0x12c44444add95ba 0x6445af4eb79152 0x11bc1e1886e96bf 0x35275cc50f0a22)) (q (w 0x1c206ac68b0d52 0x73c3f746a9876a 0x74c09c81c11d77 0x2b7603f8adc9d7b) (w 0xa1475fc1e705e5 0x2ac3ce87689d83 0xb7e38082de8f3b 0xc5c4e747018496))))) (q (q (q (q (w 0x3b16140868c9d87 0x3b1e02b805d01a9 0xc4423683bb0e75 0x1cee02787d08623) (w 0x3ae4287846f0fd1 0x20746c68bec9d73 0x22a46c58bec9d93 0x2fb675c8ec90986)) (q (w 0x28743ed83c10fc9 0x30ce02d8c32943b 0x1ef275cc673111d 0x82c2e647bd8962) (w 0x732764c3e70aaa 0x1fc2765c18b03e2 0x27143fa4ecd938a 0x3b3e0a481ce938b))) (q (q (w 0x77c3e04ed183ee 0x3b5621587549da7 0x113e3a8844f0929 0x1f9246cc8d90b79) (w 0x16c6b14ed7809e 0x125c207842906fe 0x23244ac8337092a 0x30c2598a9b0d36)) (q (w 0x3b6602787e89ac7 0x2324473844f15fd 0x1c0cd8c58889f 0xa1c3ea4edb8486) (w 0xbbc0ee8edd8fd2 0x15045d64edf85e2 0xfc2b88b4c975b 0x214402987d8969b)))) (q (q (q (w 0x206416e88a29dc3 0x206406188849dc7 0x3b9e342878a9dcb 0x3ba626084bd0e2d) (w 0x1af2775c2d50d29 0x1a0c4294eed88e6 0xb7437e4eef90ea 0x113e067844e9de3)) (q (w 0x1ada779c0cf15fd 0x33c1648b6b037e 0x21cc05588309deb 0x3be6064870e9def) (w 0x195c32d8387163d 0x25641bf8496963f 0x3bee2578a9b0d36 0x39a77ec3b500dd))) (q (q (w 0x3b8a77fc003000a 0x38ca780c2ef11ca 0x1e4c41d4f0395ce 0x3c1e06788289e0b) (w 0xf52784c4ab1a45 0x226a785c7130e62 0x1afc7334827904e 0x399e16387d08d7f)) (q (w 0x2bc2786ce551861 0x38f2787c67d03be 0x10cc2de4e3d8476 0x3bd633b8ef49e23) (w 0x2aa2769c6811da5 0x2c0c24a4f138452 0x5046ca4f15892e 0x3c5e18b853e9b2b)))))) (q (q (q (q (q (w 0x1a4278cc2390575 0x15fc4354f1b805e 0x3acc40e4f1d90d2 0x20b4143886e9d67) (w 0x3c8614086949e3f 0x232a791c4d70ccd 0x2c82792c46d0776 0x220a08ec683023a)) (q (w 0xb82793c89d0962 0x100c3874f299516 0x3cb6089880c9e57 0x203255ec17f1579) (w 0x12cc5334f2f8966 0x2fec08184949e63 0xd7c24c4f338812 0x268279bc0cd1e6b))) (q (q (w 0x3cc44054f3982da 0x5046c14f31908e 0x3cf65b888689e77 0x213279fc04f0fc5) (w 0x1f427a0c8491bb6 0x341a7a1c113022e 0x19d44514f45826a 0x4d41094f478cfe)) (q (w 0x22cc6544f498266 0x3d2e08788149953 0x3d363eb80c10fa1 0x1fd27a7c52b1a69) (w 0xf444654f518232 0x45c58a87ce9ea7 0x3d5e08987ec9eab 0xbec17c820d0255)))) (q (q (q (w 0x2224067884c9eb3 0x3d761e187ce9eb7 0x1f5a7afc5110fee 0x130c3f64f61809e) (w 0x3d96261881c9ec7 0x3d9e40784c310e1 0x3da645184c31031 0x3d7a7b5c0610fed)) (q (w 0x3d944544cb5996a 0x3db63cc88c89ecb 0x3dbe10381211a1d 0x3dc63fb83c11001) (w 0x1f3a723c7991c8d 0x22c409b4f73822e 0x245614c89149eeb 0x21c27b6c4ff1ed9))) (q (q (w 0x36dc32d4f779e3a 0x2727bcc87f10fa 0x27607c80fd0892 0x3f6090820105ed) (w 0x1f1c57f873f15f5 0x3dee05d833c95f7 0x2bfa7bec1211685 0x2faa7bfc0611972)) (q (w 0x4d45da4beb886a 0x6662ca8198976b 0x22da7c0cbb50a62 0x34e249ecbfb127a) (w 0x362417d821300d6 0x187c6698137052a 0xbec07a8f589f07 0x4dc14a8dc51a46))))) (q (q (q (q (w 0x305c5da8ba90576 0xaec6458c1a9f0b 0x306e06f84d71a66 0x1fea645c3c11195) (w 0x33c4454cb5996a 0x4846284f87909e 0x1f7c06787d69f13 0x3da27c5c10b009e)) (q (w 0x29ac44f4f8d8782 0xf047b34f8f9146 0x1bc2289c50f0a26 0x231c31c8eb10986) (w 0x227231cc7c7117a 0x3e3a378c84f02fe 0x18e62878f650c72 0x3ac6312861f10f9))) (q (q (w 0xf0c7b28f890fd1 0x3e4643788cb1192 0x22826e2c2351b89 0x33f44614f939f1e) (w 0x15ea67ec7e90fca 0x1a7c4ce4f95832e 0x3e5e5da8136933b 0x283c7c24f99982e)) (q (w 0x308e6118d069f0b 0x9127cdc5431339 0x33bc4214f9d84ba 0x3e7e0eb812e99df) (w 0x1ec41e383cd17d5 0x1a7c70488c9119e 0x43417d4beb8a86 0x3e8e0db82129f43)))) (q (q (q (w 0x3e9640580c31085 0x2772788cf110b75 0xdb454e49dd8a86 0x23662a188d89f4f) (w 0x2f6c6a18f631191 0x189427f88071f42 0x347a7b1c61f1c26 0x1fac3f187e50afe)) (q (w 0x225c6e78c9e9f43 0x15fc67d4fa9913e 0x13fc3128e3699f7 0x188c40185f304fe) (w 0x3d8c14d8805100e 0x3d8e31188029c6f 0x3e5a7d5cbdb1c25 0x188c7d582950532))) (q (q (w 0x27727cbce37182e 0x20144eec69f0f2a 0x2f6c3e78fab8c3e 0x1f3a7d6cf971002) (w 0x201409b8f8913ba 0x3eb414a829b0532 0x2ed24eecf971002 0xa6409b8f978c46)) (q (w 0x13fc60b8f59052a 0x2a727acc9dd1c6e 0x3eb61b686251b62 0x14ec03d8223059d) (w 0x5fc2958aab0d6e 0x14c42a18fad0ffe 0x1dc403080550fee 0x358c57f87c70ff6))))))) (q (q (q (q (q (q (w 0x188c401861f100a 0x1fb40608f570376 0x3d6440087f313ba 0x8c473c86dc859f) (w 0x231445b88128463 0x27ee29589fa93bb 0x2ec060881b102e 0x1d6c2898cae9eb3)) (q (w 0x14ac3ff45138d3e 0x199c07a82bc995f 0x3e141098fa3035e 0xbec09582f90c46) (w 0x8247d588009f0b 0x13fc0dd87cf1f0a 0x3e161678e3705f2 0x1840738f830fed))) (q (q (w 0xaec6e2819702a2 0x378c09b86230572 0x2f6c1068201040e 0xb3c0dd82f91f0a) (w 0x6cc13b4dc59c6e 0x4dc31186171bc7 0x371414a829b0532 0x3632167c2cf1c6e)) (q (w 0x232c6c5cd8b0986 0x28b44424d8d9192 0x1fac7a988a29b8b 0x3d4e2f988ce9c6f) (w 0x1b403983490049 0x1b61c78d76804b 0xe721a4c1b91b7d 0x6ec3e941b98372)))) (q (q (q (w 0x1f4e27a8cf4873b 0x3cda1c4c4eb0711 0x305c5da44f789ee 0x2360468dc299eb) (w 0x1622472c68111c9 0x13bc54b45898ce6 0x274e33a89d289df 0x390254bc6791a3d)) (q (w 0x3d547a84d1f89d6 0x36fe26c86649aef 0x18120a8c09102a1 0x13ec49f46058612) (w 0x13c6278891a89f7 0xaa48dc6831615 0x19d43de402b8226 0x24fe6f482bc8f7b))) (q (q (w 0x3cca276c4ed17d9 0x19ec62b44f389e6 0x2fb63388f109617 0x358a5bbc68116ed) (w 0x19ec2774c5789d6 0x358e33a8e6c89df 0x36fa697c4f51a5d 0xa544bd4dbf8c12)) (q (w 0x2bc633e8af092f7 0x168a56bc67315ad 0x13ac3de45a3840a 0x13d627a8f1489d7) (w 0xbea3dec11318ad 0x228262bc8b119d6 0xf4467e4dc39f52 0x10ec1858b7c99fb))))) (q (q (q (q (w 0x221221dc9930846 0xe5451e4b7d952e 0x198c22384e7060e 0x2fc46b24de98cce) (w 0x39064a28d658cca 0x66a736c13904f9 0xa5417d4f11835e 0x22c448a81369e2b)) (q (w 0x3cde78a81369e67 0x158a7aac57f1119 0x1ff22b1c9590f3e 0x27c6d94f83859e) (w 0x3e160938e129b67 0x12ac6a54f839f06 0x84c0d782769a97 0x29441fd8a348427))) (q (q (w 0x3ea66888a6a84ef 0x1bf27d5c4c71499 0x6ec1094fa99f52 0x3e0c17d82fd0532) (w 0xa5414c82fd162a 0x1fb2109cf8305f6 0x13c3f54fad8972 0x14941da8bec9f5f)) (q (w 0x119c3f9846b059a 0x200c4038a6b1f52 0x74c40088050ff2 0x3e0c17d82fd04fe) (w 0x1e5416787fd0426 0x3e0c62b42138d3e 0x1162109c61f0426 0x3e0c17d42cd862e)))) (q (q (q (w 0x223c6a18f9a97db 0x27e43324fa99126 0x334c6114fb18a42 0x3ec426c8619026e) (w 0x9fc14c82fd1f52 0x84c78a82cf17da 0x3e0c78a8f331f06 0x301c51a42138c3e)) (q (w 0x15fc54b42cf8a4a 0x84e31182128c33 0x1fba5f6c4cb0a45 0x1e5c4614c0783ea) (w 0x84c6034797952e 0x253e0a4894e9e67 0x3cce14c8f3305f1 0x22342bf85f30f2d))) (q (q (w 0x1e5e44a8891111e 0x232c3d88cfd1001 0x4346a187970d3e 0x1fbc17c81fb03a6) (w 0x34fc3b047978426 0x228444d87e90afe 0x1e5c449887d1152 0x43417c81d303f6)) (q (w 0x33f23b0c2130fde 0x1a7c4658f8f0f62 0x1e5e6a1827f021a 0x48434f875b0c71) (w 0x350c13f810d0f2e 0x225453588908c73 0x350c13f86390f2f 0x3d940908cfc8c73)))))) (q (q (q (q (q (w 0x1a7c46488cb0f62 0x350c31c88931142 0x373231cc10d0ec2 0x33f444247618326) (w 0x38dc46587b10962 0x350c086869f1192 0x22447a9888e99fb 0x38de6a18cfd112a)) (q (w 0x2106420846f1089 0x43450e8d3d1195 0x1f8465488669a7b 0x1a7c3ca8d3d111e) (w 0x74c2988e37176e 0x34fc4654ca985f2 0x21f445087e907a2 0xbe40fd8ca91126))) (q (q (w 0x2edc69e4ca9821a 0x144a67ec53119fa 0x33f40908e47176e 0x9fc298810d0f2e) (w 0x1fbc31c8ca91a86 0x1e4c6d445138426 0x224c45481371f22 0x32a414a8d430a26)) (q (w 0x1fbc799810d0a62 0x2f9a289c6390426 0x17cc40146398002 0x150c31a8797900e) (w 0x15fc4034be79002 0x1e5440087ff152e 0x1ec45f34ca98d3e 0x74c17c827f0d3e)))) (q (q (q (w 0x32a64028ca917cf 0x1fbc3b081ef13c9 0x20043cb88ce99fb 0x200c6d288068f2f) (w 0xed428e84ab0fda 0x1a7c3ca87bb0b7a 0x1e5c40084670a86 0x33f44028be70fe6)) (q (w 0x49479982131952 0x114455c45138a26 0x1fb440188c50a56 0x2f9e6f181368f2f) (w 0x32a644e8d991199 0x33f60e481b318c9 0x32a64538ca910fd 0x362409b827919f9))) (q (q (w 0x1fbc0fe8a0f12a6 0x1f82289c5130426 0x1fba67ecf431e96 0x299417d4d3d8426) (w 0xbf428982130fde 0x36f43f742138a26 0x299636087ee8a27 0x202a6d2c5431001)) (q (w 0x36a64278845153e 0x1a7c3ad8a5b0f9d 0x11bc43f4de38ffa 0x188c1094e37912a) (w 0x17d438d42138c4a 0x3cce38e831e9c8f 0x28527a5c52b1139 0x3041584f53964a))))) (q (q (q (q (w 0x399673285249ecb 0x34f25becb7d1111 0x43457f4d3d8c4a 0x25ec13e809f0176) (w 0x2ea46f582bb05ea 0x84c69e81f503de 0xa645f3861692f7 0x84c4bd82f91b12)) (q (w 0x1d840fa894e92f7 0x3c546f5476199a6 0x34f43b0897b05fa 0x33846c947618426) (w 0x1d824a7ca0f03fa 0x84c69e894f0c46 0x1ec12582308ec3 0x74c5d88a968463))) (q (q (w 0x20046a18de292f7 0x7ec17c4bb1821a 0x1fea5d8cd3d1762 0x1fb43f988031a76) (w 0x15f433584ab0ff2 0x1d440e98a9714c2 0x230c2f881251002 0x200417c87c7117a)) (q (w 0x2f9e473866f0d32 0x1fcc3ff87970ff1 0x20044028be70f2f 0x4341098bb1024a) (w 0x1f1c3b888e70d66 0x3e6c4024be78ec2 0x36266a18d3b9002 0x34ea59dcb3b063d)))) (q (q (q (w 0x49440088050f2e 0x1dc45f3827f1b12 0x1d8447387c70d66 0x33ac5d84797821a) (w 0x1e5e109879719a6 0x1af475e83cb0b79 0x1144051868512e6 0x223a1e5c00d0096)) (q (w 0x2ec6450887908de 0x9fc2f8897b05f1 0x1a6469d88051186 0x20043e3866f117a) (w 0xf2c57f497b8426 0x19bc06087710d32 0x150c3f687cf0f8e 0x20143fc847108d6))) (q (q (w 0x25ec40087f3021a 0x1d843cb8125024e 0x1d86420884c8797 0x4da1e5c6230795) (w 0x3c5469e89431a82 0x4e44e143cb8796 0xf2e31283ca8f2f 0x84c1e5894f1a79)) (q (w 0xf2e08b8a5a8427 0x21062a189e91f41 0x20044038c271005 0x13fc6a1869f0f62) (w 0x36741d8494f8c46 0x253e312894e92f7 0x38b45738c370f81 0x31024f4c8c91c66)))))))) (q (q (q (q (q (q (q (w 0x1d746b14a5b86da 0x1354620475d8962 0x18944784be786da 0x1fec3de880291e3) (w 0xc8463e4c278fda 0x20fc779886498fb 0xa341458d8099a7 0x34ee23789ec99d7)) (q (w 0x1a543e081ad152d 0xa2c21a871717a2 0x1e547cd88cf051a 0x65471a4d3d8d3e) (w 0xf1c1e68d3c9a83 0x34f669d8e091192 0x2ae42e9845513d9 0xed442883b1061e))) (q (q (w 0x233c5f58e091916 0x1f1c3b888e70e86 0x2ba2e9cd3d19ae 0x84c2e940af8d4a) (w 0xb022e9c94f0c9a 0x2152352c1930476 0x2ba4a7c8c91e5e 0x3bec57f86bd001a)) (q (w 0x46479640af90e6 0x34f608c885099af 0x3d426c0c4d70949 0x20042e98d898426) (w 0x3c941e780628ba7 0x1a4c34587170d46 0x3c6a6c9c00d0146 0x20126f1c12f001a)))) (q (q (q (w 0x91c09b45d38ba6 0x3c5616286949c6b 0x260a78dc4d71039 0xc543874ab5956a) (w 0x2fec5bc80a90146 0x103c1c38c089e4b 0xb5c2b187c50bba 0x2a6c7bc8e371b6e)) (q (w 0x1a7c3dd87c7130e 0x1e4c403456390f6 0x309e61387ee9e5b 0xeba797c0c30fd9) (w 0x1e647784f79807e 0x158a778c88b1026 0x11cc23a88770a56 0x1e64464869b08de))) (q (q (w 0x17dc6044f8389fe 0x1dc5d185e10662 0x24295840908aa 0x12bc793887f114e) (w 0x23247048793095a 0x1f1c4c388e70e86 0x14ac2b1869a9813 0x38dc43d88770962)) (q (w 0x3024237847308ea 0x102474a45638fea 0x12c458f869a9813 0x1a9635280089d2b) (w 0x21822b1c4ff0ac5 0xbba7c7c85d14d6 0x229c67c82f3034e 0x26744638705095e))))) (q (q (q (q (w 0x3e3c34f88c90f26 0xa342a489e899f3 0x17cc5358c2d0c66 0x1a7c38287c7117a) (w 0xec45b887f693d3 0x1d0c4018b79061e 0x11bc4738e09076a 0x123c35b4f8f8ff2)) (q (w 0x34d42b68b3f035a 0x2184145828d0a56 0x1bc44538cf91e4e 0x1e4c54d8781109e) (w 0x3e3a793c8c9095e 0xcc44844f8f8c4a 0x3e4622c8457063a 0x232425784ad1b25))) (q (q (w 0x3afe1468ebe9f43 0xc327c7c6231f1d 0x2a0c4834fa995c2 0x22f425583b513d6) (w 0x2a0e3e388c91c12 0x17845d183311815 0x239c3a1840916f2 0x3c92605c7c7130e)) (q (w 0x3ec62048f3d09ee 0x3ec67d8806110d9 0x6627d9c7f90d0e 0x14ac6054fb5976a) (w 0x212c42380771817 0x13dc3424fb78012 0x3eee0fc8ece9f73 0x3ef618583d91f51)))) (q (q (q (w 0x3a5634f87bb1d29 0x14e41d5831710c9 0x15f42e385411936 0x14ac751856906a2) (w 0x1dc43c083b502fe 0x1f1c54d88cb1106 0x210c4f4888b1506 0x29ea7dfc46f110e)) (q (w 0x30b431986590356 0x12ec2f982c916d6 0x1a7c3dd87b10e0a 0x3f0646588c9070a) (w 0x3f0e0fc81490391 0x3a3a7c7cf8f0ff5 0x2dac61686fd08ea 0x1a7c38282c913d2))) (q (q (w 0x14f6198853c9d1f 0x3f1643f8d9908a9 0x2a84004803f0579 0x232425584a5094e) (w 0x19642a08b6c9543 0x2a847c74b6d8c66 0x27ec42c48f191e2 0x201c74788029543)) (q (w 0x23c43f787f50fe6 0x38ac3e04e8f8426 0xce47198ae70d2a 0x1eec145828d0c66) (w 0x23244658a6b0f62 0x38b219cc5f30d3e 0x72409781390a7a 0xd442b5817502f6)))))) (q (q (q (q (q (w 0x129c146864f0c5a 0xed461682ef16da 0x1eec3b887810956 0x232c0e987050f62) (w 0x1a7c3e38a9b1192 0x212c44c82c916d6 0xa3459f453d8672 0x17dc152817b05de)) (q (w 0x2e8c2f0856d0ace 0x129425383ff06a2 0x261c3c084ab070a 0x2324465852b0e0a) (w 0x227434f87c71536 0x16b429e88a7109e 0x1fd419c88028a7b 0x2420e8fc48673))) (q (q (w 0x129c1ff837306da 0x23243a184ab094a 0x1fd429e833911ce 0x174c7c788f11d1e) (w 0x199219ccd3b0426 0x2a8442e437384ba 0x27ec1d888688a7b 0x21b2316c30f062e)) (q (w 0xc3c18b862d0762 0xed425283ff08aa 0x1d0c4c387810956 0x2a6c54188c91196) (w 0x1fe423788e70f8e 0x3e3c2e983390c4a 0x18b666d88508673 0x3db219cc6230671)))) (q (q (q (w 0x21ea478c00901ae 0x248c42988731f06 0x99431288f108de 0x21ee15183390426) (w 0xce443d80db184d 0x221c4f4888a90f7 0x1fbc69d8f2710aa 0x174c2d6821310f6)) (q (w 0x221c4908ef090f7 0xa8c27f856310aa 0x247c3fa45638c4a 0x1fec40388030fda) (w 0xec06d81cd03a6 0x158c43d83390426 0x158e19c821304ca 0x1fec34387931951))) (q (q (w 0x21ec0e88139007a 0x34ec31283390076 0xed44bd8ca890f7 0x9f409c88cb0f26) (w 0x22c0488cf904fe 0xce4109887b0012 0x222c7e0884290f7 0x21ea48fc855110e)) (q (w 0x158c109891f0c4a 0x130c40645639a76 0x2a7c40b487b90c2 0x25bc35b817f0de2) (w 0x13fc6d488c910f6 0x36341da8a8c8de3 0x1bc43f78de11196 0x247e05d803b01ba))))) (q (q (q (q (w 0x74c490c1750399 0x21ec4b787c10d6e 0x1fbc27f8da91192 0x247c00480d90de2) (w 0x158c69d8bd70176 0x158e19c85d30426 0x1bc629889d511e1 0x11d44398db71d29)) (q (w 0x1bc471b846f08e6 0x15842d684ff0c4a 0x2e7419c85630ba6 0x158c298833913aa) (w 0x23c67df88548de3 0x247e69d8f2d0ff5 0x4bc36b8e7903d9 0x684124828d0d72))) (q (q (w 0x1f0455482ef00ca 0x23444b78d8b0d6e 0x36a438284ab10f6 0x13fc34f88c91196) (w 0x2403b809301b2 0x34ec29889d50176 0x84c2b186f1123e 0x7b619c85d30b5a)) (q (w 0x12cc40d8f251021 0xd842b64563895a 0x1a2c4d580610e46 0x12f405480a31b26) (w 0x204c439852b15fe 0x1d0c2b188871106 0xe1454d878111ce 0xa2c31288c91196)))) (q (q (q (w 0x23242558b85051a 0x2ec01480db129e 0x7b419c82130012 0x158e29883391b5e) (w 0x206c4088c0b102d 0x1b5e1c284ad0966 0xc3c18b83b110c9 0x221c4418873119a)) (q (w 0x189413e81390dae 0x12ac1da8b8504fe 0xa8c13288c91196 0x16546f4407780ee) (w 0x24404580d700ee 0xce42e984ff0ac6 0x1f424a407783da 0x2bc2598aff0ea2))) (q (q (w 0x1894439881111ce 0x99400480db015f 0x11cc23783390176 0x2ba2b1c07708ea) (w 0x2ec132856301ae 0x11d4239846f0672 0x1de19c8bd700ee 0x12b43438fb11f41)) (q (w 0x34dc3fc87fb1f22 0x1d0c19c80ed0052 0x232c1c288e70ea2 0x34ec31280771192) (w 0xde47d98754815f 0x1154183832f0856 0x1d0c3fc830f065a 0x3b61c288e70ea2))))))) (q (q (q (q (q (q (w 0x1d0c3fc84ad1f61 0xec41c288e70ea2 0x3bc46487ef01da 0x7b4326800701d2) (w 0x2bc69d88cb076a 0x1fbc47880770672 0x1dc10987f90ba6 0x3cf479a8f2481d3)) (q (w 0x15c6c940ed8812 0x3bcc4bd80ed10da 0x1d443a184ad1f6e 0x232c1c283b511ce) (w 0x3a40dd87fb1192 0x34ec00380bb04ca 0x1dc3fc8339015e 0x34c413e40af8c4a))) (q (q (w 0x3eec4bc81c7026e 0x319400480910116 0x16544ef8fb513aa 0x7b42988339015e) (w 0x1992057c0770ba6 0x2401e84a3141a 0x2bc19c88c90956 0x27bc2e640e983da)) (q (w 0x2440a8827d02ce 0x3b65c2827f0116 0x2bec25e81831b25 0x217442c880d1d46) (w 0xe1425587f9107a 0x364a2b1c8c91196 0x3a8c25e8afb005e 0x12ac42588471016)))) (q (q (q (w 0x1b5e46488cb070a 0x11541978b211da9 0x734187832d03a6 0x6742b186d70762) (w 0xd4407681bb19c2 0xe146208bf114ee 0x232c2558743076a 0x24c06c88c911ce)) (q (w 0x193419c80e9000e 0x7b405784890ba6 0x1de03b82130ff2 0x2172049c03d0d0d) (w 0x3a642c883d1e9e 0x1de69d862500ed 0x15cc076c49f0ccd 0x7b405780770b2a))) (q (q (w 0x188c19c85d30a62 0x14ac6dc40779b12 0x20120f6c851015f 0x9fc736433980ee) (w 0x1b5e2068f2a8ac7 0xec403783431619 0xf9c724434387ce 0x23c61b38a408de3)) (q (w 0x108a48fc1690431 0x494291494f8872 0x28fc4cd497b899a 0x27ee0a689c293d3) (w 0x2a0e00380e31591 0x1fba550c6251be5 0x316c3f74ac9839a 0x159c3bf85b695f7))))) (q (q (q (q (w 0xe445b1466d8cda 0x11f47d4477f8616 0xf8c5b6c47f08f2 0x309e0c9820e9817) (w 0x316e1b78a8d094d 0x199a632c41d13f9 0x3aa654ca3f072e 0x64c3f74cdb882e)) (q (w 0x28fc22f8ac299f3 0x34de1b38a3e88bf 0x24ea69dcaa10fe1 0xeaa49dc2870282) (w 0x266c69b84a308ba 0x37cc4cd851d09fa 0x209449d8d3a8757 0x2cc00d89c30fde))) (q (q (w 0x266c07281250fea 0x22c04f810d1542 0x15fc295866c81cb 0xed440085430ffe) (w 0x200c403899b07c6 0x19b60e98eba88bb 0x1f0c3ca8a31009e 0x226c4da87e9150a)) (q (w 0x117400d88a11152 0xea4232808b0166 0x2a8425284a306a2 0xf5c4f4844b07ca) (w 0x266c1d583e3076a 0x266c1d58cdb09fa 0x336c46840b389fa 0x117430e80b288bb)))) (q (q (q (w 0x2ce4cd84fd0756 0x199c3ac8d750b4d 0x39422ecd330252 0x25b429083e51542) (w 0xf8c1ee8ad3178a 0x128c1d4846507ae 0x3ac20b84a51952 0x13f44cd83ab0166)) (q (w 0x1fbc22e89c281cb 0x1fa4004801b009e 0xea4232808b01ca 0x25b425284a3178a) (w 0x1484075841715a6 0xf8c55080b31952 0xeac1eb83dd07ca 0x22e6f9899b09fa))) (q (q (w 0x37e2059c2870fe9 0xda451f408b8116 0x28f42cb8a3e81cb 0x22a1b4ca2508fa) (w 0x3aa045cdf30c42 0x37dc04543ab9b7e 0x117624d83ac8117 0x147208dc11b0f9d)) (q (w 0x106453b44fd8f6a 0x46c3f647c38616 0x3960728dba8237 0x1bc03a81b5008d) (w 0x1d616e8a2c80df 0x20d4404897f1051 0x24ee2bf856a836b 0x171c0b681af184d)))))) (q (q (q (q (q (w 0x2a124b6c5cb0aea 0x1d443f497f8a56 0x266e408887710f2 0x1fca4dac075106d) (w 0x644476496f92de 0x2a861c6837693d3 0x192a3e1c7b50f85 0x5dc4d34ad384fe)) (q (w 0x18843fc4c2782fa 0x336e1cb85729953 0x228a699c9c51055 0x222a69dc6790ce2) (w 0x362644e88711a5e 0x22826c5cdc51105 0x1f7a6c6c6710ce6 0x334c0458ef300a2))) (q (q (w 0x33c24a4cd38116 0x1443f54d938116 0x36be7b987fc9b53 0x215269ecd3d10cd) (w 0x3d443fe4db78232 0x214408f87da9b77 0x22c5b547db90ce 0x2ba60458ae896d7)) (q (w 0x28c26e2c1111025 0x7cc3f74de99602 0x37de1048d0e9be7 0x251c5b94df9826e) (w 0x22c54d88c91236 0x36de6db888096e7 0x36ba4c6c3951319 0xe6c51e4e2b9686)))) (q (q (q (w 0x3a444c6439b872a 0x254c3f7498d871e 0x39b608a87ce9c93 0x9ca747c3f10a49) (w 0x1802748c289027e 0x1a7a300c4310776 0x49473a469f8116 0x34ee69d88a89d2b)) (q (w 0x223a76ac1110fd9 0x7d46874ef19eaa 0x3c9e6ea81369e4b 0x3cae43283c11109) (w 0x216a79ac3591509 0x20524afc95f1c4e 0x335e66b88570222 0x2d1a713c1ff039d))) (q (q (w 0xc1c5e74f3d8b2a 0x3d3e145868c979f 0x216a7aac1df05d9 0xad27b6c67f0d06) (w 0x19ec4374f8382fe 0x49c7474f8f90ce 0x1ff433d88049d1f 0x4347148dae9f23)) (q (w 0x3ea60908e289f43 0xbca474c8e910b5 0x81c6874fb19d9a 0x3b5676a87f49a1f) (w 0x3ece40f811110c1 0x34ea7dbc6711009 0x5043ea4d3b9b1a 0x335611c8cd49b1b))))) (q (q (q (q (w 0xaea600cb5f1801 0x104a66ac2bd19aa 0x7e424e441388e6 0x219c33a88709f77) (w 0x1ff433a88069f7f 0x2d7c6e08c009f83 0x21a478e856896bf 0x3bc444a4c0190e2)) (q (w 0x3bc60e981cc9b83 0x225278ec141106d 0x1f5a75ccf471d72 0x22c3e34f4780a2) (w 0x3f1605086928f8f 0x224a778cef105e5 0x4643fe4fc78232 0x341c6118d749f93))) (q (q (w 0x29b60458a6c9f97 0x3f362ca8d171479 0x42a67bccf710dd 0x22c22a410b8116) (w 0x143e045850e88ab 0x125224bc08b092d 0x22c24944958116 0x144604585108927)) (q (w 0x142a286c08b0a19 0x22c22c450b8116 0x116e045845a88b3 0x126222bc08b08ad) (w 0x22c47a44998116 0xe9e04583a691eb 0x232245ac08b1169 0x22c53548c98116)))) (q (q (q (w 0x231604588c494d7 0x231a386c08b0e19 0x22c35d48c78116 0x2a6e0458a9a8d77) (w 0x19ba473c08b11cd 0x22c1b2466f8116 0x2d2e0458b4a86cb 0x2bfa555c08b1555)) (q (w 0x22c5a44aff8116 0x232e04588ca9693 0x30a2662c08b1989 0x22c4664c298116) (w 0x2e8e0458ba2919b 0x2c823afc08b0ebd 0x22c34d4b218116 0x233e04588ce8d37))) (q (q (w 0x1bf23e2c08b0f89 0x22c55446fd8116 0x249604589249553 0x3822578c08b15e1) (w 0x22c7024e098116 0x28660458a189c0b 0x3aa256bc08b15ad 0x22c3e04ea98116)) (q (w 0x2c2e0458b0a8f83 0x31da751c08b1d45 0x22c2274c778116 0x3bee0458efa889f) (w 0x3d7a35bc08b0d6d 0x22c08e4f5f8116 0x3bd60458ef4823b 0x3b4a787c08b1e1d)))))))))) (q (q (q (q (q (q (q (w 0x22c7894ed38116 0x2fae0458bea9e27 0x3e4a7cdc08b1f35 0x22c1664f938116) (w 0x277604589dc859b 0x32f27c5c08b1f15 0x22c65a4cbd8116 0x2676045899c996b)) (q (w 0x2a7a7bfc08b1efd 0x22c1094a9f8116 0x1de04580768427 0x1d7255ac08b1569) (w 0x22c2e9475d8116 0x322e0458c8a8ba7 0x23622dac08b0b69 0x22c77948d98116))) (q (q (w 0xf2e04583ca9de7 0xce25c2c08b1709 0xe44587408b8116 0xce61f185cb075e) (w 0x2f7a7e7cc211481 0x2f7e1f18a410c82 0x3f463fa8677100d 0xeba7e9c74308b1)) (q (w 0x1fba478c3e311e2 0x186c4014fd583fa 0x3f6609c8eba9faf 0x116a492c0c51249) (w 0x1ed46f24fdb862e 0x34a43098c109fbb 0x2a1c69c8ca48c27 0x305c32586130a32)))) (q (q (q (w 0x254c3f782f9024e 0x171427e461385f6 0x184e17c86130aa6 0x29027eec4851fb9) (w 0x146c28b85c70efe 0x174430986411fba 0x1732309c61d1fae 0x1fbc32182f51aa2)) (q (w 0xbd42e48c6b039a 0x184c321829d053e 0x379448b87b48eff 0x184e30986450efe) (w 0x6cc17c86430b91 0x190c54a89528c87 0x256424a4643839a 0x10243fd46458d5e))) (q (q (w 0x6340e6477f88b6 0x42c45b8e0c831b 0x3f7602787dc9c1b 0x29647efc04f0fbd) (w 0xd445ef8a250956 0x35441d883af061e 0x38443098127194a 0x1fe430e8fd70c3e)) (q (w 0x190a6a8c7ef0c3a 0x2612321cd5103fa 0xbe26a8c2f9053a 0x4d44c24fe1952a) (w 0x35440c58fe09fc7 0x15ea7f0c61b1aa3 0x341a7f2c1931bae 0x27c47f28807174e))))) (q (q (q (q (w 0x201c5d38a609fcf 0x7bc32181251fce 0x190c4b38fe103ea 0x14441c585ba92cf) (w 0x2e9e1e3875b0f2a 0x3f861db84af0a21 0x1c3a044c08901fd 0x142a7f3c42b0102)) (q (w 0x19ec23788e71226 0x19e03381008a17 0x2dda080c6b50d75 0x1aec34f870b0f76) (w 0x2a6a5bbc6770592 0x5fc5554fe9928e 0x3fb616e8e1e9fd7 0x297e1a2833f14bd))) (q (q (w 0x23822bbc93f0aed 0x5340e84fef829a 0x38404789929fe3 0x17845998498811f) (w 0x3fce03b885e9667 0x29b27fac487156d 0xfb45954ff78812 0x8a43ce4ff987e6)) (q (w 0x3ff63a18b789ff7 0x12627ffc3b5074d 0x1a0440050018812 0x226a802c7f52007) (w 0x7e43f750078a56 0x402e33e8804a013 0x164a3a5c74b0931 0xe3c1ba500d9dce)))) (q (q (q (w 0x1d163a2845a86eb 0x54c00b8d67069d 0xe9c596845aa01f 0x1ba4375872b0e86) (w 0x1c401c83488dd3 0x1a0442b46eb875e 0x20aa596cf6d111e 0x3db642c885d0dca)) (q (w 0x223444886e51065 0x1b943418f6c8dcb 0x3db63318fd08dcb 0x2894808cdf5126d) (w 0x257c809c3e31816 0x40567e8861d12ca 0xeba805d00b0fe9 0x40667bc901786f2))) (q (q (w 0x3f4426c84dd1262 0x192c0b48e929263 0x17142e189cb0c1e 0xe3c1d745c5835e) (w 0x24c459685c52032 0x18ec5c549319fa2 0x4064596859f0b8e 0x3f42749cfd10a3a)) (q (w 0x2f0432545c58b8a 0xf741eb8d5302d2 0x171459682150432 0x3f440d789311d26) (w 0x13645e24215a016 0x2cb41ee83d7061a 0x16847b643d79fa2 0x367a2e2cfd10c1e)))))) (q (q (q (q (q (w 0x3a4e0ce8d9f8006 0x1a1a6cfcd9f0335 0x367c4bb837913c6 0x40541ec85c51d26) (w 0x402c1eb82151396 0x3de42cf901687af 0x4a429243d98b96 0x3f44596851d09c2)) (q (w 0x3f4410a83d707b2 0x272c55f830c842b 0x183c33143d79ad2 0x40142ca900b07ae) (w 0x85610a83d99fa2 0x1716446868310b1 0x25de42e8ffb1055 0x1a0c4488ffb1065))) (q (q (w 0x7243f7497792ee 0x2afe1f1891893c7 0x249c749cce71309 0x18a430f861b0dca) (w 0x16fc68b46e584fe 0x5a42e64ffb8c96 0x154c58850178aaa 0x39fc2e585cd0b3e)) (q (w 0x170432486629623 0x33c4bb46499622 0x96415c89271966 0x186c2d081370c3e) (w 0x3bbc49586490b8e 0x9fc7e89015042a 0x19268058abf202e 0xec4191861f11d9)))) (q (q (q (w 0x24dc6b485a1041e 0x85480b8649144a 0x40548058abf1622 0x1a0c44846499fa2) (w 0x15a4074901b8a56 0x3a649385c502fe 0x407641986831055 0x1e2436a81c50282)) (q (w 0x7e43f7817f01d2 0x147449381370b8a 0x187c308865f130a 0x16842ca85c10c96) (w 0x3f4430d81d30afa 0x407e3338fd08f13 0x2c344ef8379071e 0x1e246b483af0a62))) (q (q (w 0x2afc58886490c36 0x85480590151fa2 0x2f1210ac7f52006 0x132c28e8e5307ba) (w 0x8547e88b2d0c93 0x405c3254abfa016 0x384422d4b0d8aaa 0x402a801c3b1061e)) (q (w 0x159a80bcfd11652 0x280c3cf853d2036 0xffc80187410e7a 0x272c777861f094a) (w 0x15f41b685c506a2 0x2d8c1b3830d1ad2 0x307c80b90150c36 0x2afc7e8900b042a))))) (q (q (q (q (w 0x1e2413f89768a7b 0x27f449389c11966 0x1a0c42e47898176 0x320c00449779122) (w 0x173429e84a10f12 0xdb41868d690aa6 0x2d8c4e5836706de 0x402c30d861f202e)) (q (w 0x85455f8c1f1dde 0x102250d0151fa2 0x1061b78a8d1ef2 0x85425088ad1289) (w 0x267c4e1453d9fa2 0x83c020853d093e 0x2c343258137201e 0x197c2ca85cd0092))) (q (q (w 0x35a41ef85530b42 0x12844a284d309ae 0x402c10a861f157e 0x22425240419fa2) (w 0x35ac020404981b2 0x85630d89768113 0x2514250c4430cc9 0x2240208367061a)) (q (w 0x7443f7453d9fa2 0x120c30d8b628f13 0x40544af8b2d0996 0x270629e8fd10082) (w 0x310421c8abb0845 0x10480a894513ee 0x270429e8fd10112 0x2aec55689649577)))) (q (q (q (w 0x246229ec53d1382 0x2c3a4e0d005155a 0x257c1f183d91f7a 0x22480a8fd112ca) (w 0x102044c9c10a7a 0x20044e0808917be 0x10648c87f50d02 0x3f42044c6651fa1)) (q (w 0x23521ecc51d0942 0xf64250c487067e 0x14747e8895f1816 0xf647e7900487b3) (w 0xec21eccfd10a3a 0x24a4332453d8032 0x3b2480f85a1026e 0x1041ec8965165a))) (q (q (w 0xf9459643d99fa2 0x1b9246ac04107ce 0x7fc32587ef1b3e 0x168c2e689070cbe) (w 0x251426785531ad2 0x259446a80411fa2 0x192a48ccb2d0b5a 0x16542e089310dca)) (q (w 0x24a40ff87ef0b5a 0x24645888205026e 0x1047648fd111aa 0x4dc6928965165a) (w 0x3f4448c8b11040a 0x2cb476488d507b2 0x259430e89650082 0x167c6b5830c8083))))))) (q (q (q (q (w 0xf6402084411fa2 0x171a372cb2d11aa 0x2cb402086e50c82 0xec2020c8d512ca) (w 0x29643fd46e5968a 0x402c7eb861f1c22 0xc8418784ab0ff2 0x132c1d883af06a2)) (q (w 0x23541ec8041126e 0x1a0c43340419fa2 0x1d021ecc04110a2 0x13e45b8857d166a) (w 0x1f8246ac52b062e 0x10ac2828713077e 0x10dc1558d2f0932 0x7cc3908137048e))) (q (q (w 0x164c3f7878d03fe 0x1f4c6dc817b02fe 0x1cb43a887810f3e 0x193429c87750ede) (w 0x16b44b286291fa2 0x14ac1ec8359165a 0x103c1168b32877f 0x60c0bd900c8a0b)) (q (w 0x1dbe74c8d2e8e43 0x1c846dc87870ea2 0x1dd61ac864d0a0a 0x1d3c4c384350bb5) (w 0x1af46dc84050f06 0x34c06886850e42 0xefc189831b0eea 0x2cb42d68fd10c9a)))) (w 0x1dfc52b07b2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(18,6494010606653822566534),(21,563003283695091741),(27,66498447125093785481150608),(32,13893107841),(36,990912325082046604),(51,66498631615052520713519249),(54,128657693171867),(55,62871669612204502599942280),(58,114852565058373786924490781),(59,9150409292967616389217),(60,1085473625216540847),(68,134155184111745),(69,1116993321895460961),(70,12550594707),(71,70730241049204429214081162),(73,963884130113773702),(78,6641548528797816602764),(87,13355960682152842616874),(89,105561236906039),(91,14362787991),(92,1657386792527863881),(94,224852074258438),(106,27202970889757340920266758),(114,8670983143871089344719),(116,7342831510231344271116176435544111),(117,123709286916303),(118,1139540462795317403),(120,279803768429039432424491483185),(121,1013430876934668495),(126,869295894763380881),(128,2351232),(133,157232310468630),(141,85771571175457),(142,436884901942657053),(151,222104838832168),(157,11437526291494759424041),(161,1918673077040152985610),(168,6789226073525710971027),(198,129204428857517),(204,76473450479738993033724076),(212,386576056749472643801173466243810168381466),(218,6369256027706776000641441565368346),(220,138554573168781),(229,96768768655403),(246,896330855206393169521058250794),(265,136352395354240),(266,1121519465403523186),(267,1053947873639292992),(275,11437247068317056942099),(280,4206132398073284255767),(286,102816619585650),(287,133603213394067),(296,1058448728716075162),(299,126034796609696959604080660),(315,614090803336724210853124243600),(327,2361439976303886696488),(328,4427475312559356477480),(358,1540279456911450134),(359,9150598488137800474784),(367,37478951172067865624117276),(384,1085473625417711761),(386,216059672625224),(392,38689205287875036433350678),(396,1540279456911450119),(405,117111814414470),(412,596757829398017483857800528048),(414,120410416431258),(417,72845676770578048991985803),(420,130302598029450),(434,827043686533867342118183862342),(436,614091105937163543278098448591),(437,1139539913509396685),(441,139102986346675),(442,995415378242396298),(452,12765583798204147130397),(457,111611974123661),(460,53199082463666751790989448),(461,1117025213571768520),(462,1080969473349263407),(467,1504246261309063238),(469,1139544311488717007),(479,182604036195570499089195686702770631931376621578715195),(482,8265069165717538734161),(485,1585329197751664657),(489,29017319088589939268976656),(491,9187564045975697391823),(492,123158188269646),(501,123709286916241),(510,72543814286610505391489168),(521,2454453841690544221455374980022290),(528,9003105606939358675099),(537,37783396483989687744757812),(539,921139219441970303187357696050),(541,599233709255209296722970951818),(542,1103511116020621519),(551,38689205310399632579715104),(554,1540279456911474758),(555,1540279456911474710),(556,1540279456911376406),(557,1540278906820018198),(558,8154447284910453022918),(559,1058469622188810455),(561,1139531116678078666),(571,4427619445341766123592),(585,1558296054712647754),(586,1558296054712647706),(587,1558296054712582170),(588,1558295504352788506),(590,96768768680071),(592,1117012018962530511),(616,121510733349021),(618,9298240006267967611082),(629,563013731606028348),(630,58491143595836943550005854831098126368),(631,12987052816778052313120),(632,38689205310393581574504470),(633,856757874586225719177231654945),(634,856689267197407851383156326406),(635,1558304301049856011),(636,34760602292575703849951311),(637,3247018808627060539418),(638,1013430327178821832),(642,34760233285627287825498131),(645,544988887400505424),(646,12986944727638820388896),(647,12987084341976316444704),(648,12987084341976316379168),(649,132504104468526),(670,114363101945991),(678,299610809242050439560963653672),(679,224854087524358),(680,108816532174566936275124262),(683,1085495617529675945),(689,824256598410469415),(699,8707921670211926048924),(700,74055672631994578025996458),(708,13577366650333038387277),(711,33853944816841031007215656),(716,1085496717980573866),(721,1121528812594897041),(730,316949224232501751111798423584),(738,1053965470992965738),(745,1117024661265186913),(755,62478746394127924395127306217507848288),(768,2434178864865358158090130040651828),(769,37481017459623294560436276),(770,1121528813467541680),(777,1121528813467689153),(779,1139547061408858292),(780,13577366654731688960048),(790,963883582840430656),(796,17531416866987303042629638),(801,1121528813467476129),(802,1292583676697788442),(804,9335174021314005106895),(808,62481180045575623294736281731837919280),(822,11140472878),(823,3473536),(834,213856219643910),(835,117661637361798),(836,216055242899462),(837,218254266155014),(838,213308745809960),(839,34456525915544702910005266),(840,222652312666118),(841,224851335921670),(842,224853617901608),(843,3449143),(844,3481969),(845,576514084792041504),(846,3547451),(847,3383424),(850,71031291808897980798419078),(851,3173083187703512645638),(852,792713258406576209),(853,3514653),(854,3383583),(857,3514655),(858,3547423),(859,576493741612023834),(860,216057524879400),(861,3539072),(862,213310893555784),(863,14353179240691906969638),(864,106114953126063),(866,207996898847090930422877839366),(867,164380478373928),(870,3350827),(873,3481903),(874,3547439),(875,34759827421229969580310534),(876,3186995),(879,3350835),(880,179773641162792),(881,3383607),(882,1085497266528706761),(883,2548015),(884,770065203435651097029996232726),(885,71636529590043332133920904),(886,3547447),(888,1085487920612253835),(890,3383611),(891,3416379),(892,544759813427198308464242081834),(894,563016481593065532),(896,37478951172067315868303388),(897,136355885244595),(901,3547457),(902,576491542320398358),(903,3099395317538511470598),(904,3219787),(905,218258695880776),(906,222656742391880),(907,224306009833544),(908,3219829),(909,25995004526041467670028294),(911,32039633624114613744893962),(912,2515296122368783587787465577086982),(917,3481935),(918,3514703),(921,3285329),(922,4722848418613416312911),(925,85771571027996),(927,3449175),(929,3514711),(930,1364638521352568854),(931,13577366650333038239821),(932,3383643),(933,1292583126337929242),(936,3514715),(938,37480131907821365445066780),(940,130307833077937),(942,316950433269001831834041417760),(943,36574286156395326617550880),(944,9150593984536695742522),(945,3285347),(947,11806479192865622130736),(948,1288077325875019802),(951,856730980746647791837794394138),(952,3449191),(953,3481959),(959,12618554794363857715222),(960,3416427),(962,134702725243050),(964,11409866798),(967,33853944816845430664527921),(969,563003285842886688),(971,1053944579131260967),(972,1135030266030686301),(973,38689205292379183065022486),(974,3209985700644520198170),(975,3416435),(976,35063092006408789468790858),(978,576509136654090295),(979,1824024375511933004),(983,114363102478407),(985,12987084341976047943712),(986,123709890977992),(987,38688983926947801589170246),(988,12322906976431727312975),(990,4722884450159214059549),(991,2842959),(992,576496490458251296),(993,73450877631245545411035336),(994,576529479565672540),(995,3440768),(996,76171477306278364961136840),(997,4722884446860478177359),(998,76171477306278364961145032),(1001,12322906976431257542726),(1005,8265069192107898028065),(1040,100067236249654),(1041,12322934001328026411082),(1042,1080959577744744497),(1043,9150639005139001606187),(1047,9150593984536427307062),(1056,61149599567608196705190767747211730992),(1085,9298023790046486437952),(1109,14832836817),(1110,13893189833),(1111,196825936887906),(1112,132504104575136),(1113,1117015860474355808),(1114,562985690770702365),(1115,1288079525166710806),(1116,708176663915671775896394014742),(1117,129206509478033),(1118,3449209),(1119,1008908577555570715),(1120,1585320401054597185),(1121,1693419988130340952),(1122,1288061931168702486),(1123,576527280542253112),(1124,576514084792107040),(1125,576514084523606048),(1126,576523981403242534),(1127,66528239034456),(1128,1058466873409683663),(1129,1013430325634900122),(1130,596749967321406325365473468495),(1131,9298244509318241452204),(1132,576527280340860976),(1133,116562259992721),(1134,7464233779847732975256647779352648),(1135,37480722275684918531293224),(1136,129205167055014),(1137,1360117327257264170),(1138,11806425149669892284448),(1139,3506304),(1140,8855301932278463569979),(1141,13960339527),(1142,100067303571590),(1143,123154966519841),(1144,9187564039927309738191),(1145,911162559004888571988586995760),(1146,1020099166546597742856454406176),(1147,1094477525801844870),(1148,34456378341592113233592338),(1149,11437526296992653131814),(1150,96718788228419618752167965),(1151,8892375595203142484102),(1152,139104596893867),(1153,2629947),(1154,220455571390504),(1155,1139543212648366288),(1156,27506272503542194532073478),(1157,1139543212648317130),(1158,842269349062525062),(1159,842273747377537158),(1160,1085491219751624864),(1161,3514721),(1162,1085473625350676640),(1163,1085491219751575712),(1165,53330676514872),(1166,3121473),(1167,8855301948225745158288),(1168,11812593707),(1169,102814874558598),(1170,27808651491857247890653213),(1171,1008911882130563130),(1173,1008926176184377434),(1174,108816532174566936275386438),(1175,3099395317540793450536),(1177,1139534415280070816),(1178,1013431426891784399),(1179,139103322218696),(1180,1139531116141191322),(1181,13356005721448724906026),(1182,34759975017706603835293718),(1183,995407130629849244),(1184,1085497818096238760),(1185,106114617548960),(1186,139103053766856),(1187,3416445),(1188,9150593972441799458873),(1189,1053965465825337440),(1190,869297544769192109),(1191,1089990421198299282),(1192,1062978718233223343),(1193,132504104665263),(1194,842273747645841542),(1195,1139543211977187537),(1196,3416411),(1197,2842967),(1198,4427506839406015512616),(1200,138555109933185),(1201,136355549806721),(1202,136354475802753),(1203,616562148762758185440349790337),(1204,16913399937),(1205,1013423729370775712),(1206,596758434229898198144056254608),(1207,1135009371148263485),(1208,8892344067255361183910),(1209,1612355194635993126),(1210,1008926173768187931),(1211,1089994268011929714),(1212,1117025214578163880),(1213,1013430326641827997),(1214,132505715417264),(1215,13356005722548639457354),(1216,136351858475181),(1217,96718788228417968880746513),(1218,1089973926376145066),(1219,3449203),(1220,1053962173465280650),(1221,76171219020309195453202601),(1222,1085496717645291693),(1223,76171477306278362813399208),(1224,76171477306278363417411756),(1225,8634062630277010899082),(1226,7084382987553988771984),(1227,37783211921949166198521888),(1228,981884780365078567),(1229,7707939643711617809718839538794561),(1230,576527279736946744),(1231,102816753819802),(1232,98967926169768),(1233,101716906614956),(1234,842274847224881318),(1235,17833685210871661313736710),(1236,1918659564040838266886),(1237,32340684347767820887670790),(1238,70730241089747271422206090),(1239,2039894),(1240,9150639008432972570679),(1241,1630414672786972770),(1242,7707909915617228704051703931387933),(1243,1761334),(1244,828762947891413043),(1245,8633945522390900760714),(1246,114363102060679),(1247,13651153631026661179442),(1249,1053944579131490442),(1250,136352327213111),(1251,132504104665257),(1252,102261762416683),(1253,132505379938511),(1254,9298217479472999424154),(1255,1612342547366469679),(1256,11622025295916583059516),(1257,14020088509751603503133),(1258,129207784136843),(1259,129207314800838),(1260,72846488503903778604712080),(1261,96718788480624496352821280),(1262,10552519480646496944150),(1263,1139543212648317098),(1264,139104060407925),(1265,96768433111086),(1266,129205167063215),(1267,16980344949),(1268,842273197621600390),(1269,1139544862318485724),(1270,1499222),(1271,97318457368710),(1272,2040035),(1273,1859767),(1274,111830102944390724457275474),(1275,1139531116342493384),(1276,1117027414004408500),(1277,8633913996643820191879),(1278,990912328639144083),(1279,1139531116678078603),(1280,11585073225236054728730),(1281,3481963),(1282,15906234541),(1283,139102986297517),(1284,11409891374),(1285,14361747479),(1286,1103514963975757970),(1287,132504104657065),(1288,132505044328646),(1289,1103514961828012178),(1290,63145794036037720617211347521329856569),(1291,1630366294207971370),(1292,4722848401019082522671),(1293,1630433364417462346),(1294,1080977169931051089),(1295,1139543212782157992),(1296,9298086821201158496334),(1297,1013430327178813600),(1298,1085491220020134095),(1299,11745411121),(1300,13577871088677286715472),(1301,1080943079768596527),(1302,14020088508102268911676),(1303,1094495120404332698),(1304,13577366650333239574576),(1305,7084252354570109820987),(1306,9150598488137800417440),(1307,936862535503896711),(1308,1085485721589465289),(1309,8855301946026721869968),(1310,1117025214578426056),(1311,123709622509772),(1312,136904298930380),(1313,121510599196879),(1314,264945465163319868501751300114),(1315,1914089222441615402),(1316,1085491219147604166),(1317,1116998822675251360),(1318,132506252378321),(1319,123709555318944),(1320,1117016417008984224),(1321,1013426478418329745),(1322,123709823721632),(1323,139104060383445),(1324,34760011924705551143452694),(1325,1058466873409659027),(1326,842274846687944858),(1327,1058466323519627465),(1328,139104597319899),(1329,100065222246447),(1330,106114953125934),(1331,12765628834750780792861),(1332,1013430876196315281),(1333,563016481593032760),(1334,576511335945879578),(1335,3099408830540040781834),(1336,563003285842837578),(1337,1859799),(1338,27506161805062804009533446),(1339,8634067138824709456076),(1340,11806479192865420607517),(1341,4464584989983174459436),(1342,8855450584058294812829),(1343,1135037413930541228),(1344,7505387856700126030729720984199195),(1345,8929210537655118815371),(1346,13356005721448725102666),(1347,9298244509318241820880),(1348,10470162465),(1349,12765709902292852490266),(1350,114363102093451),(1351,32039412254177976394006534),(1352,139103993299117),(1353,1139539913509298381),(1354,136902151184556),(1355,1657391190910009392),(1356,1053937981860438171),(1357,3408000),(1358,8670987639222433071242),(1359,4722929486155286315037),(1360,1053957225595887754),(1361,869291496448458889),(1362,15200693646216236204092),(1363,9298240006267967471818),(1364,576493741612089370),(1365,576493191252230170),(1366,132506252337354),(1367,1950088878576943126),(1368,74961702841849758124474568),(1369,7627107077052457967525339046019156),(1370,4722659247634904252433),(1371,130307229155533),(1372,1612355194636222534),(1374,11585037213481465954351),(1376,1058469621718966472),(1377,1058469622188753101),(1378,1558296054712582203),(1379,225331384349031170059056332806),(1380,11812552750),(1381,1396163716999209010),(1382,8707921672962785788108),(1383,132503232192657),(1384,123709354016928),(1385,1121530463204868153),(1386,132506990280809),(1387,563012083009585200),(1388,98416425255046),(1389,1085473625149415596),(1390,34456525915544701768908806),(1391,120410483581133),(1392,9335169526509732470984),(1393,9298244509318241714380),(1394,1842020077893926918),(1395,1842040971433844776),(1396,2842752),(1397,4206335084793312657414),(1398,1085491220019650705),(1399,123708816728209),(1400,544971292731113504),(1401,186368428949510),(1402,34457559077345609161719814),(1403,12953452601),(1404,120960976576539),(1405,11408883751),(1406,990912328639324365),(1407,70370891874326),(1408,12953321521),(1409,34759974995184208725999622),(1410,62476251402708055010567876863376916520),(1411,12953321529),(1412,34760565385577307505877071),(1413,7708187196958688130282974519984208),(1414,9187577559522083471529),(1415,579421832738870292026138124488),(1416,626472924402985975673557475504),(1417,940873120095320660024565923891),(1418,869293696008650897),(1419,139102986608851),(1420,32038784929753889262092294),(1421,8633913996085943459883),(1422,76473450479738995181469900),(1423,63140926257732844179407098236942032968),(1424,4722659249284238802973),(1425,1058466873409667279),(1426,37783101318056363772248104),(1427,309517956997911143298609086504),(1428,139104932823253),(1429,9335174027361318961352),(1430,131956429291649),(1431,76171182131347190535807180),(1432,12549775387),(1435,1062978719844114637),(1436,7383693401798483610300883088785451),(1437,25994783138088232987738118),(1438,139103053611165),(1439,37480832969660159670714408),(1440,114852565094406983399596124),(1441,132504104468625),(1442,132506990485703),(1443,132506990485680),(1444,1504253408134668358),(1445,123624987840968476690931730),(1446,130305953980587),(1447,1085496717980950733),(1448,1630361895557636173),(1449,134702188298408),(1450,1139544311085883549),(1451,1103515515208163498),(1452,120409074057373),(1453,1139543212648243401),(1454,15200693613226860347424),(1455,1094477525533565062),(1456,129205166907531),(1457,8929215044004330766538),(1458,8929282601297611768013),(1459,1085491220020101280),(1460,96718677800186443045756969),(1461,562985691509030944),(1462,9335137992516851917008),(1463,225331384385924658206475477010),(1465,316950433453469273119349243936),(1466,8633918497494803005611),(1467,37783396483980339681173563),(1468,12618090910408166268998),(1469,1085491220020125856),(1470,111230326070590208595410992),(1471,599233709292125307270466224332),(1472,139103322202229),(1473,76473487400253688167121097),(1474,9335043363591919697976),(1475,32038452888361113923944458),(1476,32038452901873012317683722),(1477,1139544862318362829),(1478,1540294300318351379),(1479,1085496717980852429),(1480,132505379938449),(1481,136903762043084),(1482,9187564045425740357849),(1483,96718788498638895130804256),(1484,1094495670428213395),(1485,139104932823221),(1486,986391133134340230),(1487,6937411063155642348049608341053516),(1488,17531343052985563827470346),(1489,576524531696156754),(1490,196828218310694),(1491,124524082295749764014538784),(1492,842273747646120104),(1493,14314966168713455632424),(1494,132502963167313),(1495,8892393620597372199057),(1496,9150666047630171045977),(1497,111829918476942290041921591),(1498,1139547061408899245),(1499,623994928667413969166757707983),(1500,1058466323519676623),(1501,8929237562002467578061),(1502,33851841631294956146851856),(1503,921139219441970303187357958226),(1504,1139547611365736648),(1505,139104597401773),(1506,1139547609688015048),(1507,8929215044004330725581),(1508,1139539913442230472),(1509,9335169523761758757043),(1510,7261360159257325169754642554880071),(1511,1008927827197239452),(1512,1842034374364004401),(1513,1612355193629237289),(1514,930969599633468175430514532391),(1515,120409073868934),(1516,13356379571894910541866),(1517,106115221397649),(1518,63140926257734053179022696360545189960),(1520,1139543212648243404),(1521,10551947485560669921312),(1522,9298244509318241714379),(1523,76171182131347190535807123),(1524,1666430276136091730),(1525,316950131222090942202740670496),(1526,1139534415481405600),(1527,13355924648406880313355),(1528,139104395952333),(1529,15089918587487354241030),(1530,130306356682952),(1531,76473708765688922161709228),(1532,114363102470279),(1533,12618090910408166268950),(1534,12987016787981905813536),(1535,13577380165530570850352),(1536,896344759624742151614636867626),(1537,704566),(1538,9187568543526937108682),(1539,106114751733806),(1540,13651108587332195508274),(1541,9335137992516851917007),(1542,1139547610023592096),(1543,139104530301109),(1544,132504104632497),(1545,1013428677307007121),(1546,8892375600151817486536),(1547,139104932995265),(1548,70730278001255868154872008),(1549,9335142492817742848157),(1550,1121520016837714127),(1551,9335137992516986142927),(1552,76473745654662473696542925),(1553,1139544862251368625),(1554,37783396502006285545832488),(1555,17833685210873310782750726),(1556,12765561280206010277917),(1557,32038674276311596202786826),(1558,11806479223652350337056),(1559,114859759342597481028821024),(1560,1747432393037717551),(1561,222657211916315),(1562,123709890822301),(1563,1819489987075645487),(1564,120409073991837),(1565,129205167055002),(1566,3911061066183835009030),(1567,109413152407687),(1569,120411087610010),(1570,74962403881174953736192178),(1571,515045625596097268704669745178),(1572,133603213615274),(1573,1117027412326662344),(1574,71032730812578761746538634),(1575,1013430876330262673),(1576,106114483224721),(1577,28723388481),(1578,128106460790951),(1579,132504104657056),(1580,12550750355),(1581,990912328505090187),(1582,118211460325511),(1583,1139531116342476954),(1584,1085481323207401670),(1585,181972664418344),(1586,990912328974688403),(1587,896344759033901351275193958474),(1588,8633913996094064517254),(1589,130304208887976),(1590,114852675792886373519163437),(1591,6125438744705404038538038238920710),(1592,102816082509963),(1593,67707557569739948162424879),(1594,1878064824006098994),(1595,576487143736950822),(1596,11437499272096421175334),(1597,132504104665261),(1598,76472638732920062094139546),(1599,17833574512392270791196678),(1600,1089992620221554834),(1601,132505044328583),(1602,9335146996416699236506),(1603,128107064975561),(1604,1135039612953682121),(1605,4722875442959758254112),(1606,11585118260682304167978),(1607,8302030247448095752349),(1608,139102986543277),(1609,1630366294275350570),(1610,1013431426153570464),(1611,9187491979584358441120),(1612,1053962167290454106),(1613,128107467563142),(1614,119311374540934),(1615,1666395641519890482),(1616,1121528814205796553),(1617,129207784546474),(1618,13825605679),(1619,64685132308752224188694663),(1620,1990742),(1621,76170370280882236046180384),(1622,1008906378531954727),(1623,15704416355),(1624,1540279456911474743),(1625,123158188392481),(1626,871585958027251672001020698656),(1627,138553095626845),(1628,927843788289327131),(1629,1080966175620202523),(1630,106390195055573522660458525),(1631,79172421296209),(1632,13577366650333306880080),(1633,623989789920938291659305222299),(1634,562985691509047338),(1635,113262583087151),(1636,164378196393990),(1637,17531121683048928624328710),(1638,16979435613),(1639,102816149790893),(1640,133055739748507),(1641,539804123670973337397513945110),(1642,1094477525533655194),(1643,123158188490785),(1644,120410080764051),(1645,1058470171273437386),(1646,842274846889312426),(1647,837765749569536138),(1648,1139547061341249709),(1649,1139539913509134509),(1650,1139539913509036205),(1651,102816753819818),(1652,1135026963334570077),(1653,299614435835041842712264810553),(1654,1085495068646342832),(1655,8265123232005697019962),(1656,1139543212648366256),(1657,101717040750726),(1658,1139543762806513837),(1659,9298276038911934242894),(1660,129205167022126),(1661,73148645725928042867335277),(1662,123155772473377),(1663,139104933011692),(1664,101716906614955),(1665,927841584635502646),(1666,819734302320672815),(1667,1139544862251368620),(1668,76473561182699992212930731),(1669,76473413397078220452782240),(1670,1058470170803527855),(1671,1121502421430042769),(1672,123705796304985),(1673,96768768532615),(1674,132503232192687),(1675,139104060317896),(1676,1085496717980590253),(1677,14832836815),(1678,12416573609),(1679,106390084321065885076029457),(1680,13577348635934797078575),(1681,139104396075228),(1682,139104932954293),(1683,136902151110825),(1684,1085491220020134100),(1685,139104597450987),(1686,1139547610761887925),(1687,12765628834750780792858),(1688,139104060121269),(1689,1116998272918487097),(1690,13355929156955920621615),(1691,8302021240799134081227),(1692,129207314809039),(1693,138555110064257),(1694,1008919579114192929),(1695,136354474958935),(1696,1058470171944280203),(1697,136354475982937),(1698,9298212923638247186507),(1699,106115221545133),(1700,869295895233290408),(1701,123709554401361),(1702,76472675432724834878128272),(1703,1085491219281854511),(1704,75264561364439886183399599),(1705,15637799081),(1706,1053962173465305226),(1707,9298280541963685331113),(1708,8855364996965891448886),(1709,1013430323420307610),(1710,8302025744398761451680),(1711,1013428127618662560),(1712,113261911916591),(1713,14020088509750865256508),(1714,1139543211641471157),(1715,109413622153383),(1716,1121528814205788361),(1717,14564319433),(1718,1085497266998477000),(1719,1080994218401956011),(1720,2877899250978227568646),(1721,1859763),(1722,1116998822675218605),(1723,810745250980831265),(1724,1135030261869674529),(1725,102265051635847),(1726,8892375602350840471697),(1727,120406858768467),(1728,1139531116342124698),(1729,1612351895698735142),(1730,129207314800794),(1731,279807396055062014500664606760),(1732,856730678146176996341057290266),(1733,940906974040123966614305194044),(1734,819734300173066256),(1735,130305752514731),(1736,128106527908008),(1737,1558296054712647739),(1738,13208337178971343347759),(1739,11812593703),(1740,1135020364117237831),(1741,74962293209700666021634215),(1742,70730204191756077151371398),(1743,8634040110627459268779),(1744,222656137936902),(1745,14462490573459618586630),(1746,16107118697),(1747,129207314800841),(1748,138548129792079),(1749,9298240006267967209642),(1750,1117021358032502889),(1751,15033565217),(1752,129206979256459),(1753,846824135148410040494594981976),(1754,9298122849998177460310),(1755,1008926176184057889),(1756,13355924648408021327914),(1757,15033958433),(1758,132504104591520),(1759,139104530211029),(1760,9298240005718076661856),(1761,916151800548492188690219401266),(1762,981870486714064929),(1763,139104060448987),(1764,1139543212648308955),(1765,123708011643025),(1766,842273747176341672),(1767,9298249016208954138736),(1768,18438258805648117498970122),(1769,9150404784419448447030),(1770,136902151102633),(1771,981896331747737756),(1772,1013429227063165089),(1773,13872528070710125273144),(1774,500184299868763656465291255862),(1775,990912328102273181),(1776,132502896590993),(1777,1918659565691582210066),(1778,1121528813467697312),(1779,626472622319213125292392915116),(1780,111228296568403003400085584),(1781,76473708765688922161709233),(1782,9298240006267967250602),(1783,120410617364555),(1784,11437499272096421175318),(1785,132503030833198),(1786,118211460325577),(1787,1121528811319795872),(1788,9187564022332506079392),(1789,1761394),(1790,118205889585269),(1791,927841584031326247),(1792,119857236893723),(1793,13825851536),(1794,544988887400448032),(1795,8265123242997524987979),(1796,544988887132012576),(1797,8633913992795529773191),(1798,10552375365460568571926),(1799,579412160151577621492919500967),(1800,14362787863),(1801,1179695),(1802,1630433370859986986),(1803,1116992771199459367),(1804,1085495067438088337),(1805,1396163716999208998),(1806,106114684551225),(1807,96718788444595699669393440),(1808,1819518574713471015),(1809,123159127523375),(1810,1062225701984066208323351543830),(1811,132502896558225),(1812,106114617442449),(1813,1085490668451921953),(1814,1824026575072108616),(1815,747805852612901954708832616486),(1816,810745251451207825),(1817,1837537373954220104),(1818,11544100917),(1819,9298167937122211668057),(1820,309521279994284988099239247912),(1821,63145794043468081231188187460934246448),(1822,102816619405459),(1823,1612345847780401199),(1824,1139543211574362293),(1825,309521583996843517607345029160),(1826,100617126535303),(1827,2454461274770835405505767825530886),(1828,132504104665134),(1829,213858971246598),(1830,1085496717913841871),(1831,1013428674152865937),(1832,544755279328478220417351524496),(1833,123709756661965),(1834,213858702778378),(1835,139104933011676),(1836,1693419988130340920),(1837,1085491219214500000),(1838,1085495067438227601),(1839,1396146124410372123),(1840,2029376059480614297610),(1841,2176950012070290743302),(1842,8892344067806324850833),(1843,5756032705081943482384),(1844,136902151151776),(1845,1121502421631434912),(1846,9664208929),(1847,9187564039926302974112),(1848,1121520016233693344),(1849,9187491980133442781341),(1850,1121520016233332893),(1851,9335174032310597722319),(1852,27179474962),(1853,11142099159290017587238),(1854,139104530170069),(1855,1139543212648169648),(1856,1085491220019675281),(1857,1013430876330533009),(1858,1085489020795486384),(1859,1085495068646301872),(1860,1139534415280013472),(1861,224855429963803),(1862,8670987648569691422859),(1863,1013428676904624273),(1864,1396182408629657622),(1865,1089973926577488042),(1866,1121520016233603229),(1867,139104396083376),(1869,2515318405289453831147565816905772),(1870,13429788193594314154028),(1871,114363102445643),(1872,15053101672080754696236),(1873,576523981403275306),(1874,886401340035432769567691440166),(1875,33853944816850376856051752),(1876,4612194960923368480800),(1877,292762566370123794),(1878,1139534415615631505),(1879,139103321694325),(1880,12281905238),(1881,9150404801458388541468),(1882,111830250545370408986271794),(1883,9298276025712023183453),(1884,138554573062273),(1885,11812519982),(1886,401447),(1887,96718788480624495413166097),(1888,96718788228417418722279441),(1889,13208310157373579124783),(1890,14314966166514163875880),(1891,3320769749525998034962),(1892,1121528812259319953),(1893,102816082665617),(1894,136351656190009),(1895,100617126535337),(1896,100617059377297),(1897,508942496047685664),(1898,12886179873),(1899,131951059927087),(1900,136349106503727),(1901,599233708074473546525510582444),(1902,9150404794861318774800),(1903,6490985146439458115534816635379744),(1904,927847086018789423),(1905,9298239962829606625341),(1906,1080983767806246939),(1907,200662080110598),(1908,1837521980522823709),(1909,15089729419808250069021),(1910,14315218390085811142728),(1911,1008923977161121878),(1912,96720522695278442079256608),(1913,576510784042172438),(1914,4612095881731566329888),(1915,981902378725490711),(1916,27506161791550352840015878),(1917,4722803382066446860314),(1918,720655664368648273),(1919,119857237680263),(1920,6490995067489639504846907622416416),(1921,37782510950181813489213480),(1922,76169041687463665823301664),(1923,837769592356388891),(1924,139104396075101),(1925,33853022367048455967801360),(1926,19647073944799953952104458),(1927,4464621008333423632416),(1928,1053939631262097546),(1929,4722884429816101527578),(1930,15089729419809256800296),(1931,1612342548507516966),(1932,133603213615258),(1933,9335169515515353694236),(1934,1080963973643624487),(1935,9150512902143969075257),(1936,15089729417609965043752),(1937,139104060399773),(1938,1121502421832769696),(1939,1121502422168363180),(1940,471003302292031396619141248257605373231130),(1941,8855419053355559501905),(1942,1134960438518939680),(1943,10469728283),(1944,856725236208822016331158773818),(1945,15052930516600733884422),(1946,109412398870107956041179215),(1947,869295344940548256),(1948,128105185681579),(1949,13208386729564038422575),(1950,1139543212648112304),(1951,128652524994607),(1952,931005871798696969020778168376),(1953,85771571437601),(1954,1139544862251368629),(1955,102264245706810),(1956,1080963428250927248),(1957,1135035757280256099),(1958,837755302261776400),(1959,14315218372491477352488),(1960,12885696545),(1961,4237642504136466491769222900821201007961079848),(1962,96718788444595699669467183),(1963,10469777441),(1964,61484137663799689551050788428042428443),(1965,1117012566838542363),(1966,79171347423311),(1967,106393072833234457305251872),(1968,102264245534767),(1969,1499250),(1970,1414163272303001629),(1971,9298086840441269624910),(1972,9298239962829606887517),(1973,1687599),(1974,134156257853569),(1975,1121502421430018193),(1976,131955220553809),(1977,9664471073),(1978,1085473625149341856),(1979,9298240005716868702286),(1981,120410416431131),(1982,132504104444049),(1983,62266542601580736218923030),(1984,76473708765689471984681134),(1985,11585037195888675905562),(1986,123708011454511),(1987,1135026965348057115),(1988,106114483200145),(1989,86446239720610822038487062),(1990,76171181775491893016797263),(1991,1117015866715676750),(1992,16644833409),(1993,76171477310785256679997496),(1994,1058470170803527819),(1995,1139547061341315245),(1996,9335142504910961410216),(1997,576527280340926520),(1998,1103514962096447634),(1999,14905478146905801613352),(2000,123158255755297),(2001,8855504605810728960144),(2002,981886983817609243),(2003,71032730817082911062605962),(2004,106114617417873),(2005,1085491220087267537),(2006,85770296336475),(2007,138548129792047),(2008,96723215973956399202172960),(2009,1135012669683630113),(2010,626472622208528154501192302766),(2011,16644055165),(2012,117580801586356887660675078),(2013,132502896582791),(2014,9335169526509665362120),(2015,1135030265225158734),(2016,16913268865),(2017,1085468127255675049),(2018,1842002485707882502),(2019,1117015860943790113),(2020,15032918049),(2021,76473708774696121416556726),(2022,1139547061341741256),(2024,16913006721),(2025,1932092624492609558),(2026,132504104607790),(2027,2039922),(2028,11811536935),(2029,1540278906820091926),(2030,117657408553007),(2031,119856431841327),(2032,106390194929469433955590176),(2033,1089973926376087722),(2034,8670987648018593210524),(2035,28110587807869520008265734),(2036,3121280),(2037,4722848400468722704410),(2038,792320315381066004991593152541),(2039,1058448729051619463),(2040,100617059385479),(2041,74960485190063720978194496),(2042,74962145586225525290541256),(2043,4722884447410435317786),(2044,76473745654671269923790993),(2045,626472924513770024006822985912),(2046,15827824379233628250182),(2047,1504317179809054790),(2048,12765664862997775466522),(2050,16107700353),(2051,1117021358502338659),(2052,132503030800430),(2053,16644571265),(2056,9335065932723656458447),(2057,1139543211977138383),(2060,8634058125577939419307),(2062,1008911881862127670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546415,get4 s2546415 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546415 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12345df84350f41 0x12362b38783130e 0x1412069c0d30edd 0x123424940d181a2) (w 0x1eb438b84050932 0xc4c06980d10d26 0x1d4429d8539002a 0x159c3c187870ee2)) (q (w 0x15043238555077e 0xdf42cf85cb0b8e 0x14ac46a8eef1726 0x2cb42338fd10c9a) (w 0xf641ac89650c52 0x3464b2892b042a 0x34e4a28c211831 0x1e0c3b88ec31a09))) (q (q (w 0x82c0fc87ef01d2 0x14ac15183d9165a 0x1ae2074c5c512ee 0x15a40ad877902f6) (w 0x280c29c853f125a 0x384422c87410ee6 0x187c0748137048e 0x14ac59685ad0c52)) (q (w 0xf6418b85c512ee 0xcbc4b284811dde 0x32842be85a108ce 0x34430d80d312fa) (w 0x25940208fd10b8a 0x190448340d1965a 0x2cb44b28fd101a2 0x3a63238f6c81a3)))) (q (q (q (w 0x25947e88595120e 0x3a42e3415b965a 0x852074cb2d12ca 0x2594233892b09f2) (w 0x10da105ceef07b2 0x5d438c82b90436 0x1e7c49685690ef2 0x1d0439e87731406)) (q (w 0x19341238e1108b2 0x2cb42d6862908ce 0xcbc1ec8eef062e 0x25dc2958fd10c3e) (w 0xefe2e289650c36 0x7e40cd803f1505 0x186c1df8137130a 0x2e4c2d0857d0c3e))) (q (q (w 0x25947e88b2d0b3e 0x2e4c10580d312fa 0x1714074857d0b3e 0x3f44068892702b6) (w 0x34659689650082 0x14c77086830fc1 0x13e2069c3d90082 0x3bbc1ec84670afa)) (q (w 0x29dc49585c508f6 0x10445583ed17c2 0x2e4421c861b12ee 0x3f444b28b2d01a2) (w 0x3f440688b9114ae 0x34e06980e9965a 0x7cc0fc8d2d026d 0x56e59689651fa2))))) (q (q (q (q (w 0x56c2e486471715 0x1fbc07483f9072e 0x344455834501a6 0x1047e88965165a) (w 0x34428a808881a3 0x145428d8b670886 0x694159408981a2 0x3b3469940d3835a)) (q (w 0x56e26e8bf081d3 0x82e0688a412015 0x3f4426e80891841 0x226068900b0416) (w 0x4012068c0410fed 0x1efc24940898112 0x82e18b8409074e 0x3a221a2c8e10fdd))) (q (q (w 0x197c2e34397922e 0x183c31d8a4d1a52 0x167c2ca8a76877f 0xfb668a87ee87b3) (w 0x1a121fcc61d1ddd 0xed43e9831b005a 0x123425587a30a3a 0x178424c849300fe)) (q (w 0x1e1c4c3872d0ea2 0x18a429585670f06 0x2e0c49b444386b2 0x15f4221447b8996) (w 0x22432689371942 0x402c7eb84091fa2 0x35f2221c519200a 0x110c3ef89370aa6)))) (q (q (q (w 0x401403080510fde 0x110e7e884d92016 0x1cfc24c810908b5 0x1ee4393872912b2) (w 0x1024240c359062e 0xed41fa80510fbe 0x3f5c04484430a3a 0x27aa221d0052016)) (q (w 0xfd402887e31782 0x123628e83e907de 0x24da23dc47b0fc5 0x1fbc23d81ff0c0a) (w 0x110c246806100a2 0x174404480411fa2 0xe5c802900b1fae 0x110e80280891fa2))) (q (q (w 0x11ee3f086830fb1 0x25da246c9f11639 0x17141ac861b0416 0x3f441da8395091a) (w 0x4014495900b0082 0x2c244bb40418956 0x39fc2a085c50c36 0x3f4425580410b9a)) (q (w 0x40140ff892b2016 0x82e5cd81368083 0x17342e585550b42 0x123680590051fa2) (w 0x171424084090429 0xed45c8860f13d6 0x11ec0ff8041091a 0x24ac03080510fde)))))) (q (q (q (q (q (w 0x402c8028fd10886 0x1041fc900a8083 0x14430e87dc842b 0xfe46be87ee87f3) (w 0x136449b80610aa6 0x14741fa83f88887 0x3f4402082150886 0x10680590050112)) (q (w 0x132c28e8b291499 0x183c5698e1a842b 0x3fe45c886e90b7e 0x82a1fcc0ab076a) (w 0xc5c1fc85cd0aaa 0x73c80e8eef0272 0x7fc30f861d140e 0x1843f7805108f6))) (q (q (w 0x2248058041042a 0x1732105d0051fa2 0x25145c883f98aa6 0x11ec0ff820b099e) (w 0x85403080510fde 0x40140448fd10082 0x16843334041a016 0x82e25589e08113)) (q (w 0x2d72020c04101a1 0x102424a40d18d3e 0x110e4a28664842b 0x11ee4258a591085) (w 0x2c4431d85c10cc5 0x3bcc42a44818c3a 0x83c1a1810d01a2 0x1041bc803903a2)))) (q (q (q (w 0x24cc3fe403983a6 0x11ea1a1c10d1ea2 0x38441d783510072 0x359c18785a10c36) (w 0x187c13f83b10266 0x167c80c8ce70ff2 0x187458889070b8e 0x120432586650956)) (q (w 0x4047c540398c22 0x90c76482c10fde 0x1c09b8a8d11da 0x187c1d783790006) (w 0x102422d41018c36 0x38441a1810088f7 0x40642d0861f0082 0x241c2e3859f0c3a))) (q (q (w 0x2caa01cc0390902 0x251459441019ad2 0x4da1a1cadf061a 0x3d6457f4481961a) (w 0x38443f989870f02 0x1244c287c71536 0x7e40228cb31b3e 0x316c00481371d92)) (q (w 0x2b7c60f861b0082 0x168430f85950c3a 0x197c24040458b9a 0x25a022c5a1008a) (w 0x1261d7849b00da 0x108c546836f0951 0x199405b80490012 0x1844325825904be))))) (q (q (q (q (w 0xc242a98c83008a 0x2b7c08085950686 0x186c30f861d0072 0x11634f87048073) (w 0x215c42288fd1029 0x25e34d80498082 0x4dc1ef85a11a2d 0x272c59e8b288203)) (q (w 0x40401c434387be 0x10402280968203 0x73c6cf409784fe 0xed41a18097130a) (w 0x4c41f383e31966 0x5a467881650c36 0x183c30e85550c96 0xe4080861f1396))) (q (q (w 0x27747068842812f 0x13c405d899f0203 0xed428887650d6a 0x123630e8e108903) (w 0xa5c24684810ff9 0x18441a184431ff6 0x32cc1ef8041012e 0x25e01c83e707c6)) (q (w 0x1992022c04505dd 0xe404b84ab1cee 0x25e2ca8d168073 0xd0e7a188ef10ad) (w 0xe362b9838d1599 0x199a221c1f3199d 0x1fda240c5a1131a 0x1a64337448d8072)))) (q (q (q (w 0xf601e83748937 0x23ca278cf1f10a1 0x13e633780d10d32 0x342282c74308b5) (w 0x31d454d451b83be 0x12641d2845a8aab 0x17161f385ca8b7f 0x17260c981fd0399)) (q (w 0x19ba302c36d0951 0x12c4287463b948e 0x4cc09a82108dd3 0x62c0f781cc8423) (w 0x1c9e14e82f88e33 0x2a92394ca030cdd 0x1cf62bf86730d3e 0x14423a0c5f11a0d))) (q (q (w 0x6cc30b474f87a2 0x33fc749476f9d26 0x1a3a3bac1af036e 0x9bc139824b00f6) (w 0x79438586ed05de 0x1de606886bb03d2 0x3bc2347c24b0d1d 0x33342dd47838326)) (q (w 0x266a3c3c3d10e9e 0x1e86408887f0986 0x1efe09a86111a0d 0x185a408c7850cc5) (w 0x99c2a8484b9a62 0x23ce39688e691ab 0x18ea48cc98118f5 0x2a6415c463b86b2))))))) (q (q (q (q (q (q (w 0xd6424c49278576 0x20b441a84091253 0x18bc5d9492b9062 0x1bb40558cb11be2) (w 0x1d344c3873f0ea6 0x3fa432e474d8812 0x118623083b09263 0x49c4afc0510fa9)) (q (w 0xebc1c78b0e92cb 0x10a4018870e92ef 0x3bec6148ac500fa 0x2bfc473800d0ea2) (w 0x1a6c46483370182 0x266e1bf8360931b 0xbc006817b1351 0x2a6c37b8aff0566))) (q (q (w 0x11a423687169383 0x278647987b893bb 0xef61de83b90e2d 0x27ae17e8d0105f5) (w 0x1a6a503c3211421 0xd3a508c6750986 0xd3e28c89370a2e 0xc5c523cfd311cd)) (q (w 0x24c6164893094af 0x2542541c5f30f89 0x79c7a749518b2a 0x79e17882ef03c6) (w 0x15e62ce85791785 0x16763f2805110d5 0xb02546c11111f9 0x10454d42c184f6)))) (q (q (q (w 0x22d608888b49533 0x2162394c7290ad9 0x1162552c8170222 0x20f255dcb791dee) (w 0x212255fc84d050e 0x215a569c885019e 0x2d5460d4b099ea2 0x2c3e2f282ba961b)) (q (w 0xbe2557caaf0d75 0x17cc2ee4b118542 0x4c42d089789653 0x2cce1148aaa965b) (w 0xae259ac1df0389 0x17ac29786630ade 0x2f84246456f8bc6 0x116c21484148bc7))) (q (q (w 0x165c1eb4b5588b2 0x2d76161812e87af 0x395415882c30d19 0x392c7624b718212) (w 0x269c5b88aff0e1a 0xb8c02086bb0d3a 0xdc40ca857a96e3 0x15c02e8b709727)) (q (w 0xbcc16282851783 0x10434f870505e2 0xa941774bc385c6 0x1040ab815d04de) (w 0x4b40394bdf85c6 0x306e1b68e8c9833 0x241a1fbca7d07ed 0x2382483ce7f02da))))) (q (q (q (q (w 0x29f60c981cd02c6 0x27aa610c9f10ae9 0x19a620c2fb04b2 0x22ac742406780d6) (w 0xbc448e8d6298b7 0x23246bf8456923b 0x28c263ac7c70e7e 0xc5c23d4a3183be)) (q (w 0x1c40d8819a88f7 0x24cc60e8c0c999b 0x137626e8c9099e3 0x220a24dc49b0b79) (w 0x221e4438c91993e 0x239a680cc9f102d 0x10244434d058082 0xb3443248878bbe))) (q (q (w 0x15de0cb8576859b 0x345642d8ee305e1 0xf1650e83c5111d 0x15d250ec1d301a1) (w 0x10fc2114d2d8326 0x10fe02787e08847 0x34ce7c78c171f7d 0x136c09183eb1ce9)) (q (w 0x148c2418a529acf 0x294e5778d670a42 0xbfa6b3c6b50215 0x29626bec12703f6) (w 0x2fe45604a59861e 0x7c4c44d7f81d6 0x39de30f82129c1b 0x3a16556861f0f91)))) (q (q (q (w 0x24fa049c0030125 0xae415e837301ea 0xebc3ac8d169d13 0xe446b74e8d915a) (w 0xaec746806d0cce 0x341c0e786c104ba 0x4da746c7190326 0x181c6114e999d9e)) (q (w 0x200433c88049d87 0x187c767ce771d8b 0x157c72e8e129dc3 0x25841f183b10646) (w 0x4941b684e89dc7 0x289418383091912 0x3b8c64e832d1222 0x25841f183b1075e))) (q (q (w 0x1fbc312861f1cee 0x258473b44e99dc2 0x3b8450784e89cef 0x3b8e7c8821289d3) (w 0x188c7c04eef982e 0x3bbc2744f1f982e 0x287c2e54eef9dc2 0x287e14c829507c6)) (q (w 0x24cc56884610941 0xf8c60b8a1f05ea 0x148c6b5893685eb 0x1992230c3e31266) (w 0x24ce31284a19896 0x287e49b8a25182e 0x1d4c34e8f831e7d 0x1fcc7ef80cf092e)))))) (q (q (q (q (q (w 0x9f410d83af06a2 0x2d61f187ef016a 0x27bc05a80071aa9 0xd0419183210b9a) (w 0x289460f84ab0762 0x11840938a1f1ad6 0x3c7c77783e305ea 0x2d63fb8ee109d2)) (q (w 0x358a17ac67110dd 0x25c2274cd930bae 0xa5414c813704f2 0x25c47cb896092e3) (w 0xa6c14c8213026e 0x2d43fb8953052a 0x127c27340b59dc2 0x16542b980f5088e))) (q (q (w 0x26ec6918b8f1a56 0x4dc01d829512a6 0x14c45d482b90576 0x34cc73b8cf5141e) (w 0x187c1098ee1016a 0xaec0a880e68537 0x165450785771752 0x54663d8dc91a46)) (q (w 0x201c30f8fb70425 0x2d414d812502a2 0x2ea449341519dc2 0x2d463d8151141e) (w 0x2d677089531dc2 0xa6414a8f991dc1 0x3edc40340b5816a 0x187c05a821302a3)))) (q (q (q (w 0x2d63118ee118ae 0x214c42e8c0910a9 0x134c5e3421390b2 0xa662ab8cec852b) (w 0xa6e186897d1a51 0x169a2abc46f1185 0xeca2bbcd6f1fc6 0x143a429c32706ce)) (q (w 0x105c62f485d88de 0x23943f749618612 0x203408787d892e3 0x305c246410f8236) (w 0x190e3218040891b 0x32f22ccc18f0b31 0x134c5f849bb8cea 0x27be33b8b9689a7))) (q (q (w 0x102507c6811c3d 0x19fc3a746138c26 0x1ba633a86e88e9f 0x1da50fc347190d) (w 0x19d43ae40778cf6 0x1a063408fec8ebb 0x23a5cbc67f174d 0x19f475f408f800e)) (q (w 0xda61f18368974f 0x3fca1cdc3070735 0x259c0204bc78082 0x178e60b85e292cf) (w 0x236254fc675153d 0xf9c37248d98cf2 0x2aee2258aba983f 0x24721fbc30907ed))))) (q (q (q (q (w 0x10468a491d8d06 0x16d634185b498af 0x2dca328c6790ca1 0x19ec42046838d06) (w 0x19f633e8b849083 0xbc6171804105e1 0x3e6a03bc62900ed 0x19c45414b738cf2)) (q (w 0x19de33b89309507 0xfda498c67f1915 0x4d43b743f78616 0x1ef633d87bc8edf) (w 0x1082587cb0f0bdd 0x15be15d86650ade 0x14725c2c0ab1fb5 0x3c56e43ab8756))) (q (q (w 0x386c56582d5005a 0x1ad437682ef0ed2 0x26044a64c8b8e16 0x22b45fa83ae929b) (w 0x31b61688c6c97eb 0x3ffa65ec1250a41 0x19e43f24ced86a2 0x2f8453b4d158fd2)) (q (w 0x2fb45b383e90872 0x12642ec8db887d3 0x1fac33887e897c3 0x34ce4e487fe97db) (w 0x2d46b5c0510f9d 0x22c405acee3024e 0x372448a8f369b93 0x2d630f8ecf016a)))) (q (q (q (w 0x1fb20a4c1490fdd 0xc0248ac8071422 0x7743e74301824e 0x221e3cf88869b93) (w 0x144270fc0b50fe9 0x3d5c3fe4cb7996e 0x3afe1b981369cef 0x7322d5c5ab1599)) (q (w 0x3ce42e34ecf9bda 0x328c2cb838d0b96 0x2194067883e9dc3 0x24a606789289dc7) (w 0x1ff2777c0c30ff5 0x35144454f1f9196 0x45c1e1869a9a8b 0x3ce61248adc9e6f))) (q (q (w 0x223c44988b30bcd 0x3f1c42f45e792c6 0x2afe55f88289e87 0x20dc42d82871141) (w 0x199c51482f89e9f 0x2636259898c9453 0x27ba7a8c9311141 0x1443ec4f59850e)) (q (w 0x1f027bcc8511edb 0x12c44384f8183d6 0x3e3e030886a9f07 0x201a7c1cf8310c9) (w 0x2ec57f4f918ca6 0x3e6618b84549f2f 0x16f42dc83c11eed 0x129c64084a89f37)))))))) (q (q (q (q (q (q (q (w 0x28f423e851c9903 0xb2411488a69f6f 0x30527dfc2b3056a 0x2142220c4411156) (w 0x340a60ac85b0782 0x1f02681c4551962 0xeec7194fc7904a 0x2e227e7c50f0f66)) (q (w 0x2e2615882af0066 0xec20d4c3370351 0x2fc41864fd19396 0x11bc6544bf1967a) (w 0x3fa606f8d5a9fa7 0xfda7f6c3490ccd 0x28fc1f283eb07ea 0x13f21fbcaef1abe))) (q (q (w 0x3f943f744fd91e2 0x3fce2708a889fcb 0x399a7fcc0b50fe1 0x276c44d4e6780a2) (w 0x217a4edc859106a 0x3fee020885b17fe 0x151c2a28d871135 0x361e2de85bb0a86)) (q (w 0x34ba67fccff1005 0x14ac55c4ae995d2 0x3302801c3171fff 0x22c468a4cc18afe) (w 0x38047d2500598a2 0x1916322810a9f4b 0x1fd4400878312e1 0xb1c42849718082)))) (q (q (q (w 0x257c416500b901e 0x403657f80ab12bf 0x37c2807c17f0d6d 0x4056358869715ee) (w 0x2ece3cf89e71765 0x200a80bc0b51495 0x3c1c418501b8452 0x40766a987ee9e0f)) (q (w 0x3d3a80fc9e50fdd 0x408602082ef141e 0xd643378a030acd 0x408e020885510b2) (w 0x20e2812c1111031 0x16ec76b50278156 0x1fbc412866f0d32 0x29dc1f281cd0fea))) (q (q (w 0x2a4426e80b50082 0x1c0c2d081b70afa 0xed433381b30572 0x199430f89f90a3a) (w 0x302444b4825826a 0x40a643c889f110a 0x40a4815c1df0b75 0x1f1c33789870d32)) (q (w 0x10466787ef0fea 0x86c0db857d016a 0x168454881b30572 0x27e428e83b50cce) (w 0x209409a86650c3e 0x24c07348258c4a 0x316415e862513f3 0x209427084cb0366))))) (q (q (q (q (w 0x40a630f86169523 0x40a2548c1351522 0x1843f75029826a 0x28168148a05205b) (w 0x2224441900310e5 0x3fdc3128862a007 0x2ec502886510da 0x10481481b3057a)) (q (w 0x209426584ab016a 0x2cc42aa48259522 0x2092436c4091fee 0x2f3429c48258c46) (w 0x2a461308664940b 0x2cc64378f511125 0x1444460846d1dd1 0x2fec4ad8c28979b))) (q (q (w 0x47c3f44c298812 0x8e44f54f519126 0x1a32814c2bb057a 0xa041428c311cf6) (w 0x89e05282269cf7 0x120e24184851581 0x2b061bf83870acd 0x40be0b081590a75)) (q (w 0x40c608685231965 0x39f21ebc30b07ad 0x2d3c77044e389c6 0x3b8629588469cfb) (w 0x232a819c52b1069 0x1e74419503588de 0x40e60bf88e2a06f 0x297e5dc8a5f0619)))) (q (q (q (w 0xaca5dcca730af5 0x241c10742b393a2 0x2cdc58e49d19cfe 0xd4450d4b378b2a) (w 0x216c08a87e49437 0x39b673687f4a077 0x1d36204874d1b25 0x36ea81ecd9b039d)) (q (w 0x1344468503f816a 0xc246c284191af6 0xf940918ad091a3 0x22be2a088ae95a3) (w 0x410620480cf0931 0x267c06f811b01a1 0x2d4020827f134a 0x1ffa4d2c1cf03a6))) (q (q (w 0x741d983511d46 0x2d4020823504fa 0x5347f781d102ea 0xadc00e827ca087) (w 0x7443118c810766 0x30b45825045829a 0x227454b811519f6 0x109c751889b0fc6)) (q (w 0x841918deb061a 0x74c0ba80b50082 0x3a8c6d64b058c3e 0x2c144de83b50b7a) (w 0x1a7c38587950f62 0x7e40b588010d76 0x104821813702aa 0x7440c58175016a)))))) (q (q (q (q (q (w 0x188c7f781cf03a6 0xd9c401814d0c3e 0x5344d2904506a2 0xd824d2c7f90c46) (w 0x2c161c181ad18c6 0x31dc01881591926 0x318e127866f1406 0x1784206902f1355)) (q (w 0x5d42b282b90436 0x1e7c337877318c6 0x1f04068824f1536 0x318e02787e68acb) (w 0x2fa22b2c11b0aca 0x5d44d582b9081a 0x1dcc2958ea3205e 0x410e54d879f0cde))) (q (q (w 0x34412787f918c6 0x46c2b28c638f82 0x159624480df0ff2 0x2d40208c630fdd) (w 0x129421180fa98c7 0x434659810f099a 0x1594640835118c6 0x26943f7800b0082)) (q (w 0xe7c31180b51c3e 0x2bfc02a8ae48847 0xed408d87d1179a 0xebc05d80df0fc2) (w 0x1f740058c81155a 0x15f456a853a8acb 0xd447518567037a 0x7743f3852b0aca)))) (q (q (q (w 0x244c21181d31456 0x19bc50187731a0a 0x10470f89a50fde 0x1fbc79f8623016a) (w 0x38ba211ce1f134a 0xb6436582d50286 0x1f443488fc7073a 0x28c02780550aca)) (q (w 0x2bfc48986d50ff2 0xa8c0208d050d76 0x2ec2b087ef0016 0xdb464080df0236) (w 0x387c05a89a50846 0x10f4332411b8c46 0x15cc5db8bf5128a 0x34e46d3853107ce))) (q (q (w 0x3c7a211c62306da 0x2d4020903f1a7e 0x15961f283b50ff2 0x25141f083db178a) (w 0x377c48a43db87c2 0x201c4bf8802934b 0x19bc50187ff1002 0x26941a880b50082)) (q (w 0x25fe31183b507ce 0x15a43f781751fe1 0x223c446894b2056 0x2d40208dc11122) (w 0x269481f897e934b 0x1a7c3ca866f1406 0xf9c1f280b50082 0x1a6a4bfc623076a))))) (q (q (q (q (w 0x25fc25584d119ae 0x1e5450183db134a 0xf841f2869f0cde 0x2d402083b507ce) (w 0x319a1edc6230846 0xf86447888d1296 0x133428f894f0949 0x43406f903f09a3)) (q (w 0xf6c05a8ed50c46 0x14e228fce1f0236 0x14ac6c385670b5e 0x1a7c3ca8ea302f2) (w 0x200c3378a030ee6 0x147424384270ffe 0xd4405a8041127e 0x3c44666494f83be))) (q (q (w 0xebc475894e92ff 0x24fc28e8a410c46 0x20041d78ed3049e 0x10435d870b1e02) (w 0x1fbc4bf8bf9016a 0x2ea413e494f8a7a 0x74c4d2c0d104fe 0x73c76589bd03ee)) (q (w 0x2d4020894f029a 0x26f66418e84929f 0x253c06f812309a1 0x188c2118bbb137a) (w 0x147c70f811b07b6 0x253e4bf82bc89a3 0x253c0e78ecb1c61 0x6415d894f846a)))) (q (q (q (w 0x108c06f83b1003e 0x26f670f811b07b6 0x2d456f812d00dd 0x33ec690453d8a7a) (w 0x410c44d889d0aae 0x1ec43ca83e10f42 0x19bc501869f0f76 0x229c261807487c3)) (q (w 0x1d644c881b1122 0x3b4c03a824f07c1 0x1eec3cf87ef1b86 0xadc34f8a9b03a2) (w 0x13444de87cd129e 0x2c05a80410a3e 0xc8c1b386230846 0x387c1ed83af0032))) (q (q (w 0x187c00180050236 0x9fc00f827d0436 0x37ac3754075803a 0x26aa1f0c5ad0c2e) (w 0x2e34751828d0516 0x227c43c88971142 0x28f456786ea8a3f 0x1d0c1f0851e8aaf)) (q (w 0x37ac0e743e191ce 0x2c342ab83e10fde 0x187c13e823500ea 0xc8c00f8019003a) (w 0x2c05a8041061e 0xf6c13f84230c46 0xec4002811b1c3e 0x387c1ed83af06a2))))))) (q (q (q (q (q (q (w 0x1fba00cc0050236 0x26f429e40759c8a 0xc70f83db09a2 0xb5475543e1800a) (w 0x359c43c88190146 0xaf43f780bb11ca 0x306402381b103a2 0x335c068804503a6)) (q (w 0xc70f83db0032 0x1aec38583e1052a 0x6c631180b50082 0x6c461c8d6f1e45) (w 0x188c1f082950846 0x335c50e8c188363 0x187c51e8b0d0692 0x2d402081b11906))) (q (q (w 0xc70f83db0032 0x320c49941b187c2 0x147452086670b4e 0xf6c0d884cb104a) (w 0xf8414a8e1f0846 0x24fc7f641b18c46 0x43417981d300e2 0x30e435d806f0e16)) (q (w 0x53400b8a3712fe 0xf6c1f082950362 0x2d402084230032 0x46c31180031c3e) (w 0xd2c4884019800a 0x339a038c55b0abe 0x16644b681370ae2 0xc8c1ef8c6106f2)))) (q (q (q (w 0x2d46c88003060e 0x5c431185310032 0x46c30f855a8237 0xd1c1d8411b82e2) (w 0x6c630f85590646 0x115c126807b0c71 0x11bc29584f70bb6 0x1f843f184091812)) (q (w 0x1f743f387df0fd2 0x1d443a18265009e 0x10454d879f11ce 0x354c19c87ef016a) (w 0x2c6aa855f02da 0x6c430f86230546 0x1faa19cc0190006 0x1f9c3ef87e91d6a))) (q (q (w 0x2a6c3cf804f07b7 0x6c41f183b087bf 0x2744641809687c3 0x32dc6d94423816a) (w 0x59c0b980211a86 0x1041da83470abe 0x108c1d88019016a 0x10447387431226)) (q (w 0x6c42cc861f016a 0xce47f786230a62 0x59e1f08e1f11de 0x3f341a3c3df1fb9) (w 0x7c00e827d0436 0x3fbc3f781670646 0x1040d8861f0672 0x46c3118019016a))))) (q (q (q (q (w 0x59e05a8cb28237 0x1fa43f585430ca1 0x307429041b1822a 0xf7e73a83399ce6) (w 0x111407543e1821a 0x209481885211a9a 0x43c1f081b11fe6 0x4340b382ed2076)) (q (w 0x34438587950f62 0x1041ce86bb0d3e 0xe7613f8e1f016a 0x7440e7818b123d) (w 0x2d41ce87ef029a 0x3440d882ec873b 0x1ec43ca86bb0e16 0x221c54d41b18d3e))) (q (q (w 0x229c30c889887c3 0x17cc71c4423914a 0x18bc5bc44d1849e 0xf8426888a91116) (w 0x9941ed81150f82 0x2a6c3cf88e70e86 0x21da1edc0b50082 0x108c1ed887d1ffe)) (q (w 0x9f410d8deb0362 0x4cc0aa87950ee6 0x1a7c337830f003a 0x62c4c481d30432) (w 0x3fbc40081cf0c3e 0x2d4020814d03a2 0x6431180031c3e 0x5d463b41b1873a)))) (q (q (q (w 0x10413e81390572 0x384c3f7439d816a 0x38920d8c1b107b7 0x350c1f0c8e71196) (w 0xed41f181670c3e 0x10404f801d0762 0x6c43118019016a 0xed4465843e8847)) (q (w 0x1040d883e302ce 0x86c1ce44d1816a 0x1024317827f0aaa 0x22444498c73156a) (w 0x2d402087e11102 0xe742378ed8873b 0x59c2118e1f09a2 0x6431181b107c6))) (q (q (w 0xd1a1cec61f1fba 0x86c31180b50082 0x187c0b1890704fa 0xe444ca820f06f2) (w 0xebc2e685c7036e 0x2d43f78423073a 0x6c408d80190006 0xf8c2308be482c7)) (q (w 0x59e0868167155a 0x83e05a80411349 0x74c0e8818b1c3e 0x740a681cf03f2) (w 0x59c00c80031312 0x46c0d881631fde 0x33aa0b1c5650237 0x3b4c69085b5079a)))))) (q (q (q (q (q (w 0x1fec4028801095a 0x1ff446588c9070a 0x10434f87951c3e 0x350c81f8019016a) (w 0xe1c2fa83d282cf 0x236469088c3062a 0x200c4008b7903be 0x19440287fb0ff2)) (q (w 0x1ec43ca8d050e86 0x46c0b384ff0d3e 0xe7c05a80410032 0xe1c1e941b19c3e) (w 0x11ac0ef88d91a42 0x20143fc880108e2 0x1e540328e1f0362 0x2d4020839f0d3e))) (q (q (w 0x1fbc08d816709fe 0x290c29141678c46 0x6c6086903f1222 0x28d480081231e5d) (w 0x46c5568c8306a2 0xd1e3fc80190ff6 0xc541c284ad1e15 0x1ff45bc88cb1192)) (q (w 0x1d440d883471a86 0x1fe44018d050e86 0x2d4020839f0ff6 0x16b400c811b00ca) (w 0x196311816302ce 0x3b2c70f903f041d 0x7476881cf03a6 0x238400c80031312)))) (q (q (q (w 0x7608d8065029a 0x40644bb830b1561 0xc6aa801d07ca 0x1940a688e103a2) (w 0x6630f80190236 0x761c981b90ae5 0x201a032cea9100d 0x3b5208dc7f313de)) (q (w 0x9120b1c10d07be 0x27ea0b3c27d0c46 0xc4f441b18006 0x83e0998a3a8373) (w 0x114464862f09d5 0xbb42d88658848b 0xa343188f52868f 0x119c65843938516))) (q (q (w 0xf7e4ad8494873b 0x14c2211c7510925 0x7f43608ecf1892 0x235a24ac19313ca) (w 0x2a544c744d1999e 0x333c32684d102e2 0x2ba443344d192a6 0x12c434d44f7911a)) (q (w 0x134725451f8cea 0x48c1fb453d8216 0x16cc721875e87ef 0xf3471945578b62) (w 0x357a2acc8c91c12 0x27922adcb7b1f56 0x26ea2b2c1931bda 0x29a4520461988de))))) (q (q (q (q (w 0x39a44f546238a42 0x132473787b48ebf 0x306c7d347a19bca 0x19bc5018bd88fbb) (w 0x206e26b8dde8fcf 0x32457f807d0931 0x1162443c8e70ea2 0x2742448c31708de)) (q (w 0x1aac0d44899976a 0x239c54f8a11008a 0x3a2468541a98986 0x2d40c98d0d130a) (w 0x227e1c388de8d57 0x2842268c1fd09a1 0x1ec66448a58782 0x25e79e8096914f))) (q (q (w 0x237e0c588251fc5 0x16fe20580a30b7d 0x11445a58b4913b9 0xecc01f898888a3) (w 0x241e6b781cc91df 0x2b9c39e82530089 0xa1c022425397a2 0x11cc464491f95ce)) (q (w 0xf240978e2d0e2a 0x30b45d381e3079e 0x1da1e7c69f0e0a 0x31541d8494f829a) (w 0x25c73f495b839e 0xdb419383b2812f 0x256e4ad85cc92db 0x1c324bfc9171869)))) (q (q (q (w 0x10457f8045054e 0x17040e6499585c6 0x26961838ae08b83 0xaf24dec3511501) (w 0x27462bf856902ea 0x1c4c11284070bc1 0x2cfc3c5878d0d0a 0x6ac0af85b10b26)) (q (w 0x31dc19a80310022 0x1e7c33787731b06 0x14ac39483831536 0x39607287f6844b) (w 0x19bc3b987af1571 0x11e43fb80eb0cf2 0x29ea203c47f100a 0x19642b4824f0346))) (q (q (w 0x1ec43dd8a030c66 0x2e8c34f866f0856 0x17cc3388a6b1506 0x3ef451e88070afa) (w 0x164e295880506fa 0x361c0e981bd13c5 0x5d40d281390662 0x1ca429d8ab90ace)) (q (w 0x1e543b98a03140a 0x19bc2fb85f506a2 0x150c46784070d3e 0x14ac2c988010cf2) (w 0x119c22586211006 0xdf423f880508fa 0x11e43fb80eb147e 0x1fdc07580e50ffe))))))))) (q (q (q (q (q (q (q (q (w 0x17cc46740e588f2 0x20144018bc9100e 0x11e423e84670c42 0x165c7db440788fe) (w 0x101c4008a4d0736 0xe6e23c8a3f08fe 0x1cf2203c9c30fdd 0x137468345938be6)) (q (w 0x233c2f885f3100e 0x20144008a3f08ce 0xe6c310880308fe 0xe6c5268b6c8737) (w 0x3a4463447988f2 0x201440386710c4a 0x165e02987ee89bb 0xc043e782f903fa))) (q (q (w 0x119c26e88c704fe 0x201c338839b01ca 0x37f423f880508f2 0x11fc4028479100e) (w 0xe6e6fe880481cb 0xc0618080530f9d 0xf8c53f8a071479 0x1fbc18087f7144a)) (q (w 0x254c13f8c7b01ca 0x35d446b430184fe 0x249a23cc0b503fa 0x504137821b129a) (w 0x18d42a084790fde 0x1a7c37687b10602 0x19c405a87f10d76 0xc06403839b100a)))) (q (q (q (w 0x4340e98af11805 0x1fb461a8917168e 0x195c32d857d05ba 0x19c4072844b0956) (w 0xfd46b54479900e 0x1376512851d0fee 0x39434f87bb08f2 0x19c41cd83010fea)) (q (w 0x732180c807100a 0x1f14255851d0b86 0x200c69685f30afa 0x3940c9862114e6) (w 0x14721cdc8070ce2 0xda607283691a9e 0x172c7d583e30719 0x15d40ba88e303a6))) (q (q (w 0xda425586570afa 0x1aec34f86d50f76 0x2014403867114e6 0xe6c3f786250fe2) (w 0x20144038dfd100a 0x12ac5bd43018602 0xb244f7865b021a 0x201433887f501d2)) (q (w 0x1fb4092897e86d3 0x394255865b05a6 0x49c6b587f68737 0xda41cd8521144a) (w 0x1aec34f870b0f76 0x2014403867101ca 0x201c6fe83010fe6 0xc0630e8625100a))))) (q (q (q (q (w 0x35aa1b4c8f30fa5 0x256454d8041024e 0x1fdc5c187ff14ce 0x1fec49b84ab072e) (w 0x13843f686210996 0x37d418080e51a52 0xc045268d29126e 0x1443fb439b81ca)) (q (w 0xe6c26c84dc88f3 0x1fda180c0e50602 0x406c601439b9b0a 0x201a26ec44b0c42) (w 0x3abc6ed46718592 0xb243d887ed100e 0x104789869f058e 0x237c683478d8fea))) (q (q (w 0x150c3ff8f3b0fde 0x201c2f8866f0ee6 0x1f1c45e8ddb0be6 0x1042258c03138a) (w 0x187440283011002 0x3fca3d7c6211006 0x43476a852107ee 0x17cc40387af12e2)) (q (w 0x1aec45e870b1bb6 0x200c02080e50f8e 0x18744e288050c42 0xc04400844b1806) (w 0x1fec5c088068f5f 0x33c08189ef1bb6 0x1e3438687050f62 0x1ebc3f984dd0d3e)))) (q (q (q (w 0x300c4018805138a 0x200422586210c3a 0x40e3fa80410602 0x3b5426ec4e10a41) (w 0x4545b5478d821a 0x8b435347af83d6 0x18d417585bc8d4f 0x1f4e2958f348f8b)) (q (w 0x2d02479c67917fd 0x177248bccc11a96 0x201c7e585f117aa 0x1dcc4c38d83122e) (w 0x1f1c3ca87b10f76 0x1ffc295869f0cde 0x2d43f8867901ca 0x150c31088030206))) (q (q (w 0x245e1808801100a 0x1aac4a6c04f0fdd 0xc043108a730206 0x15944a64971922e) (w 0xc04539891712e2 0x1e5458088f2922f 0x49c29283b50d3e 0xc04400867901ca)) (q (w 0x245c3e748f38206 0x23ce30e880511e6 0xb4e33982d31551 0x16f40e982fd0205) (w 0xed42a1869f0f2a 0x200430e88050cf2 0x248459949178602 0x1f3c0f080c10fde)))))) (q (q (q (q (q (w 0x245c09281270fda 0x1a7c3ca85bd03a6 0xed42a186211006 0x200433c88f30fe6) (w 0x1fc430e88050602 0x201a48bc103016a 0x1fc411482d32022 0x1fb4060851d016a)) (q (w 0x1fcc0818525024a 0x2004072891711e6 0x1f3c23c8dfb0602 0x40c48b8525024e) (w 0x12bc35e40e581ca 0x6f415742d3895a 0x2002180c22918f2 0x19ec33f8805182e))) (q (q (w 0x2ccc57c855488f3 0x81c6bb49178452 0x43417d82fd04c2 0x253613f870c9243) (w 0x140c23984331615 0x17cc53586350a12 0x1a7c3dd87b10eb6 0x11e440344338cea)) (q (w 0x23b43f745098cea 0x3dbc7c48e6a8ceb 0x16ec0118efc92e3 0x15f459e80f70012) (w 0x34c43328b6101ae 0x341c40081d3133e 0xbf44b890171242 0x36bc6288b4305f6)))) (q (q (q (w 0x1ff4284810d1eae 0x1e543ad87868047 0x342c4b3880481ef 0x7d440081370cf2) (w 0x11e43fe80b503fa 0x1e1c6a886268f0f 0x11e43fe80e511be 0x280c6494479816a)) (q (w 0x15f40ba866f0f0f 0x35444258e930ffe 0x200c05a82f913ca 0x1a7c07b484b88f2) (w 0x23cc3fe880103a6 0x4340fd87cf08f2 0x7bc0fa81371a16 0x35cc35540f783fa))) (q (q (w 0x64e0fe81930572 0x2d423c8e8d2019 0x1fe4685810d03f6 0x2ec3c281c701ee) (w 0x64c611825d0576 0x7bc0fa813703fa 0x64e6f38d0681ef 0x15ba07bc0f71095)) (q (w 0x59415b81370c16 0x1c640e681cf14ba 0x144437416585f2 0x182c68444798fd2) (w 0x7d40f781371892 0x3de07b816503fa 0x3dc4400867f0d35 0x1fbc33f843e82cb))))) (q (q (q (q (w 0x20ca0fac7ef1dae 0x1ff2355c8370cfe 0x18fc48045098a12 0xbe409a81b30c2e) (w 0x1e1605a8fe3035e 0x24040d786071ae9 0x13c68a484b816a 0x38443038aff1203)) (q (w 0x181c30d8fca8c0f 0x2ec05a87ef024e 0x1e1442582bd01ee 0xbf43ba8a4a8c0f) (w 0x1dd609a80b505f6 0x199c72b8fa31ae9 0x181a490c131016a 0x15e2303c775021a))) (q (q (w 0x248407a8607127e 0xaf415c8775024e 0x15e63c280f71096 0x15e4303cc171231) (w 0x23243fe4579816a 0x25fe07a812a92cf 0xbe463d82011242 0xaf43ba857901ee)) (q (w 0xa822bcc7851096 0x4c43c285790c36 0x21b22bcc0b5026a 0x4ac26b8fdf03ea) (w 0x1e163f784ab1006 0x132c1a78a591fbd 0x1fe42b983510f0a 0x27c42558803182e)))) (q (q (q (w 0x17c407b87ef1c22 0x81c0b5816d0cbe 0x27ac2bc81371a4e 0x184430d80b5130a) (w 0x66c003824282d7 0x18444c2816b124e 0x186c2bc80f7016a 0x7d41e283e082d7)) (q (w 0x119c28b8d1b19b2 0x15c4103864b021a 0x349c0b4816d13d6 0x186c09b89850486) (w 0x198c05a8e1101ee 0x305c2bc816b1a0e 0xca4010800883eb 0xadc64083af179e))) (q (q (w 0x2de05b8571032e 0x53c05b8e890af5 0x49c090806b00d2 0x8dc17c82fb1f46) (w 0x186c0fa813304b2 0x198c07b80b513e2 0x305c2bc816b1a0e 0x1124042809a80d7)) (q (w 0x2de14e82628137 0x81c32585170255 0x4dc693816902da 0x1d7c07a809b016e) (w 0x5ac03582bb0572 0x19fc440406b8af2 0x3dc1ed409b910a 0x4dc6938207016f))))))) (q (q (q (q (q (q (w 0x1ae2bc806b1736 0x98412c856f0c4d 0x49c07ac2fb1496 0x2de03580b5016e) (w 0x3d603580b501e9 0x259a095cf970575 0x258c09583730956 0x182c11c856e829f)) (q (w 0x2d4708814e82d7 0x1ac07a810d1a86 0x253417c414f816e 0x86c3f88e13040e) (w 0x15e40a7813712c6 0x3dc3f78e11016e 0x384409580b500d6 0x2dc4b180f5021a))) (q (q (w 0x3842095c0b500d6 0x2dc3fe414f816a 0x1994255850c82db 0x249c2e685e5076a) (w 0x82417c809702e2 0x2d4313816b026e 0x271a0fac57901ee 0x5ac139813704fe)) (q (w 0x7d43b286270dda 0x5b40a7810d0af2 0x3d409587ef0282 0x2d405b806b1a86) (w 0x1ae05a87f101ee 0x191205bc67b0f65 0x179450940f58956 0x3047b0412b8122)))) (q (q (q (w 0x39d20b5c73b15fe 0xe5a0b6c4db149a 0x7d6265846107d2 0x4da1a7c61d00d5) (w 0x3a4c11c81690eea 0x34cc15c82fb05fa 0xfa60ba8041016a 0x11260208ce705f5)) (q (w 0x22c409b82091315 0x102286c0411a76 0x143414f89691eea 0x5d41f480410892) (w 0x112460889688a1b 0x143417f817507d2 0xbd443843e98082 0x112617d804085eb))) (q (q (w 0x14363f586730fc9 0x145e115821f1355 0xfa63ff83e91391 0x1ac3df86211309) (w 0x10405a8eb912c6 0x25a41a780408adf 0x34ec479806a8af3 0x5d4020856f0af2)) (q (w 0x15be3ff817f0fe6 0x9fc17c820d0f9d 0x42c358869704e2 0xae415e821b0176) (w 0x34cc027810d0082 0x15e60ba83e90ade 0x3afa2f2cff90081 0xbe4104820d12fe))))) (q (q (q (q (w 0x10415e82b918f6 0x19cc3108e928ce7 0x2ac3fc88f31f82 0xfa42b785e50af2) (w 0x1fcc02080b502ea 0x1021f4c7ff02fe 0x114c3fc45098a12 0x14ac2f0853f0c3a)) (q (w 0x9d43b886cf0f3e 0x50447186d10d2e 0x15e61d88ca48adf 0x1796020820d1c25) (w 0x1fe2310c64302a1 0x17944b4467381ca 0xa746e58f488cf7 0x10405a8ec30482))) (q (q (w 0x1b4609389008d9f 0x13c802473b8082 0xbec12c8169026e 0x6ec02086cf0e76) (w 0x1020b4c67b0bca 0x187402086d1202e 0x5a40358c2304ba 0x142433d85e50082)) (q (w 0x9043b78eda82d3 0xd3c12c8041016a 0x96402080b50482 0x49c30d89008483) (w 0x3a1c65245e58082 0x17947eb82a102e2 0x142409382410ba2 0x2d417e82f904b2)))) (q (q (q (w 0x9060b481bb0082 0x544321804f0a19 0xbf42848041024e 0x5a612081690082) (w 0xbf2120c4cb0949 0x143628480410c42 0x188410182091cd5 0x179602085090a1a)) (q (w 0x148a33dc1bb124d 0x1b3e1f18071150e 0x171a368cca91005 0x14c17a473b8696) (w 0x142431082090d9e 0x104286820d17da 0xffc3a242f58bca 0x74c3f88c4511c6))) (q (q (w 0x38443fc865f11fe 0xc845a283230682 0xfa405a83b1061e 0x24dc26c8c1702d2) (w 0x255c3fb82f50082 0xcfc2bc432185ea 0x167c3328a3f1896 0xf8c7418a250b8e)) (q (w 0x1fdc17a8041182e 0x302c51243238642 0x1fdc512834b0942 0xbd460b83210646) (w 0x2d448c42f58082 0xbd42844321982e 0xc8e80a810a85eb 0x249a1a0c5411cb9)))))) (q (q (q (q (q (w 0x2d458844a199ea 0x18417a450d8082 0x17963e1880285eb 0x2112310cb750571) (w 0x3f5a33fc8490cfe 0x8a42b746cf8bb2 0x74c1f487f30adf 0x3b0c0b486211006)) (q (w 0x19ca0b4c1bb05ea 0x15ba310c0c10f3a 0x188440c87d103c2 0x43417a83e90452) (w 0x49409382f904fe 0x1fcc020816905fa 0x1041a7861b1006 0x188a0b4c7ff0a12))) (q (q (w 0xfa60938c0d1d5a 0x6ec02080b51041 0x2d417a86ab07d2 0x19ca0b4c1690082) (w 0x3254741456f8156 0x5a4762462187ca 0x5a617a896905ea 0x1124566829d1281)) (q (w 0x184c6fb8911149e 0x3f5c2e885310082 0xbd43208b9485eb 0x33c465242f582d2) (w 0x10417a896907d2 0xbd47c2804085eb 0xb2c11182b085eb 0xfa617a81508597)))) (q (q (q (w 0x6642ca8c0f0a61 0x39433c806b1002 0x4d417a81bb100a 0x11261f4804102d2) (w 0x4dc17c82011201 0x2d417a84490542 0x80c04b42018082 0x5a40208201026e)) (q (w 0x80617a81510892 0xfa47628209012d 0x5a402082f50402 0x3d45d941698a12) (w 0x1abc06780ab0812 0x383c0e740f597c6 0x1040b487ef016a 0x5a407b87ee8403))) (q (q (w 0x347428640f78082 0x1040b487ef05f2 0xbd602082f91522 0x17340b880f70401) (w 0xbe405a8981012e 0xbd402082fd0a32 0x3b1207bcec50a12 0x5a43f780f703fa)) (q (w 0x169448340f78082 0x18fc3318d071846 0x3dc60b81690fde 0x37543df8d490082) (w 0x5a43f780f7182e 0x2a5407b41718082 0x3c9c3f742018082 0xbd602080f702d2))))) (q (q (q (q (w 0x4342048fa50c89 0x186c40182fb0ff6 0x1ac708804101ee 0xbec30e81250ff2) (w 0x12ac02080b501ee 0x3d43fc43e98cca 0x186c40182fb021a 0x305c04d80b50d56)) (q (w 0x1ac33f804101ee 0xbd430883e90c3a 0x80402080f7182e 0x184453085088137) (w 0x375409b809b01ee 0x5a43f7804101ee 0x3d60f7818c8137 0x5a43f781710136))) (q (q (w 0x2d5c330409b8082 0x5c604f846481ef 0xbf20a8c09b02a1 0x1fbc0fe85090c86) (w 0x25a40a8804102d2 0x409c43e40418136 0x21642c9885a8137 0x40943e0415190c2)) (q (w 0x104424885b11d2 0x29b43dd8b1282d3 0x7be020869f1552 0xa2c1468b251c75) (w 0x1c5c5e8804105da 0x94612887ee8403 0xbd608689431611 0x4347ab89711b5d)))) (q (q (q (w 0x1047aa43e989fe 0x142602088e68893 0x210a24dc0410935 0x36b444b450d8f5e) (w 0x10242f98ba28b4b 0xb2415845cd8082 0x3242df4613819e 0x186e55c885a8b7f)) (q (w 0x2e22311cab91091 0x18fe0ae82290502 0x2ccc11481c3155d 0x106c40146438082) (w 0x8e611c88028837 0x200a306c60d1005 0x17bc401460b8c16 0x191647b88028bdf))) (q (q (w 0xbca2f5c5eb1005 0x10417642f38082 0x90e2e8824285db 0x1eca212c5d10849) (w 0x10428746618082 0x182630488028a1f 0x18ca31bc0410c6d 0x10431a46338082)) (q (w 0x106620c88028c6b 0x200a20fc41f1005 0x17a440145ed8bda 0x16ee02085ba8bd3) (w 0x195a2dbc0410b6d 0x10432e46578082 0x16e602085b88cbb 0x144232cc0410cb1)))))))) (q (q (q (q (q (q (q (w 0x10432d45118082 0x189e2e886268cb7 0x16f2177c04105dd 0x28bc40145bd8082) (w 0x19e62e88a0c8ce7 0x2322298c5d10a61 0x104386467f8082 0x1c36020879a8d57)) (q (w 0x200a3a2c0410f49 0x1043db475f9b7e 0x1a7e020869e8edf 0x1aea3bac041118d) (w 0x1043e346bb8082 0x1e6e0208a9a8f0b 0x1cd2337c0410cdd 0x10455947358082))) (q (q (w 0x1ebe0208aaa8f4b 0x2f723d9c04115fd 0x17445bf47b78082 0x1f0e2e88b628f7f) (w 0x1f2a3e3c5d116c9 0x174460247cb8082 0x21b62e88bb69097 0x232a463cb991005)) (q (w 0x321440148c98082 0x239e2e88cd09197 0x2332210c4211005 0x8fc40148cd8082) (w 0x23ce0208ba2847f 0x1a6a47bc0411641 0x17445da469b8082 0x24062e88dce91ff)))) (q (q (q (w 0x2fda30bc5d10c2d 0x10455449078ba2 0x24860208a189233 0x3a8a3e0c0410f81) (w 0x10463b49278082 0x113e020844e9283 0x2c7a4a6c0411305 0x10477d49638082)) (q (w 0x1ade02086b692d3 0xc424b8c0411d81 0x10427643118082 0x25fe0208f5e89db) (w 0x3c4a4c1c0411e81 0x1045f5498b8082 0x27262e88f92938f 0x32d24f2c5d119e9))) (q (q (w 0x17446e149e98082 0x2676020899c93f7 0x2ad2506c0411efd 0x1042e94a198082) (w 0x28ae2e88fb48ba7 0x22a517c0411de5 0x2d7c401408b8082 0x28ee0208fb0946f)) (q (w 0x200a525c0411de1 0x1045364a4f99aa 0x29760208cd294b3 0x3f82533c5d119ed) (w 0x1047fb4a6d8082 0x10ee2e8843a94ff 0x2612540c5d11d25 0x10406849858ba2))))) (q (q (q (q (w 0x284e2e88a1281a3 0x2cca546c0411519 0x1044e04a9b8082 0x1de602087789383) (w 0x3b7a47ec04111f9 0x10427c4a9f8082 0x79e02081e689f3 0x1ca252bc04114ad)) (q (w 0x10431d47298082 0x1e0e02087828c77 0x27824c6c0411319 0x10442e49e18082) (w 0x2aa60208c7490bb 0x291a2bbc5d10aed 0x10465b4a478082 0x84e2e882129557))) (q (q (w 0x322a1d5c3ab1005 0x174414a4aaf8082 0x15560208554852b 0x31b2558cb0f1005) (w 0x17447f14ab38082 0x2b362e88c80956b 0x200a567c0412019 0x1047c04ad5a052)) (q (w 0x116020804495c3 0x3efa572c0411fd5 0x1047e74ae98ba2 0x2bfe7e9880295f3) (w 0x3e6a580c0411799 0x1045144b098082 0x276e02089da9453 0x200a50ec0411439)))) (q (q (q (w 0x3c6440144e389c6 0x2c3662488029617 0x13da587c041201d 0x10428d44f78082) (w 0x2c4e0208f368a37 0x2262159c0410565 0x10412248998ba2 0xd1e0208346848b)) (q (w 0x6a258fc5d11f39 0x234440141a98082 0x1566020855891a3 0xf8602085d107c1) (w 0x221a3f3c0410fcd 0x174446f48878082 0x94e020825291bf 0xf3a48fc041123d))) (q (q (w 0x10481a43cf8082 0x89602082249643 0x1f121b4c04106d1 0x10448b47c58082) (w 0x64e2e88192922f 0x5aa4b3c04112cd 0x174425040418082 0x3de07b880282d7)) (q (w 0xbc2250cedd0fb1 0x1a3416282ad0342 0x1c2c142828104d2 0x23a442442ad8d3a) (w 0x7b60f688548ba3 0xaf2401c35917c1 0x1eea11fc23f121a 0x17cc31a48e98d3e)))))) (q (q (q (q (q (w 0x21441e1869a964b 0x2d061da85109667 0x19ba5a5cecd01a1 0x2d5e43487878f0e) (w 0x2d7e440846f1111 0x20b25b0c2c90cb1 0x211a31dc8350c76 0x150c6c14b63919a)) (q (w 0x211c79d882896cb 0x3c61e680f096db 0x1fb25bacf3b1055 0x1ea421b4b7f8966) (w 0x2dd65ba88589703 0x21244228931107d 0x2e5611486aa9707 0x37ea5ccc22915c9))) (q (q (w 0x1f0a473c46511ce 0x1e1221cc4a30872 0x2ece5fd8ba38e7e 0x1a1406680312001) (w 0x382433f833105a6 0x1d445d980a30152 0x37743f74bb58a12 0xfe60ff83f8976f)) (q (w 0x32f25ddc1231c9d 0x357a5e4c1251aba 0x2f2461a84df07ba 0x323c29043dd824a) (w 0x2f260068da089bf 0x2f3638389470cb1 0xce609283391d29 0x3baa1dec3bd0b6d)))) (q (q (q (w 0x1fa44ee82f112e2 0x1c14237881d10be 0x13fc1a1869f0cfe 0x2f5634f8704979f) (w 0x19fa5eccaf110ad 0x1fbc76c8bd908de 0x81410181f30686 0x132c26b84ab03a6)) (q (w 0x25142d087f9168e 0x3f5c2d086671bf6 0x1a6c1da8ca0968f 0x2f762d08ca097b3) (w 0x3a5c2cbc1f30b2d 0x2f645ee8b910fc2 0x132c4a284cf091a 0x1ff25ecc5a10956))) (q (q (w 0x132c5ec84670a1e 0x2f6634f875b0956 0x2f621f9c3f3175d 0x25142a983f30686) (w 0x279426b84cb0b42 0x23fc2d08667168e 0x3d4442f4b47968e 0x11bc2cb87e0975f)) (q (w 0x2f663c288bd0c6e 0x1b9618689cb0dc9 0x17c43fc8bd90fb6 0x23fc2d086630c12) (w 0x199c2728203175e 0x22c41a18b2d0b42 0x8145964203821a 0x119c3ba42038406))))) (q (q (q (q (w 0x80c4028a4d0a4a 0x168433185f10c12 0x37ea101c8ff021a 0x2712101c20311fe) (w 0x80e101810d1162 0x4346f289571819 0x80c60b8dba8687 0x199a101c2030686)) (q (w 0x2cf21a1c5a109c2 0x26ba272c08917ba 0x1cac440888d0f72 0x14c459b866f0d36) (w 0xe7c25585a119fe 0x2d1c27283b5091a 0x139604483430406 0x12ac272846712cd))) (q (q (w 0xd0e10183430112 0x287459644e591fe 0xd0c10187f5050e 0x15046ca87f88c13) (w 0x17141f9886f1bf6 0x40e416f43f3840a 0x25340ee89710502 0x1dc41f98a9f0fd2)) (q (w 0x1aec3c2870b0daa 0x182442f889b17e2 0x9943268ce10fde 0xd0c0778203033e) (w 0x18262d084e509c6 0x2bc442b8b330fb1 0x1e143b88e3e8f73 0x1ee44e585c70a82)))) (q (q (q (w 0x1dcc33747b98a52 0x1504458c53b0fb7 0x14c43789cb0b8e 0x14a43dc87e91c2e) (w 0x7cc4d087ef13be 0x182404b81d3040a 0x80c098813504ca 0x138425584e30686)) (q (w 0xc842d084e50cce 0x7ce132860680a7 0xc860688bcf10ad 0x1ea43be88d5086d) (w 0xa0414289050d2a 0xd0c50e8e968687 0x16840cf864d0b5a 0x1e144c387710406))) (q (q (w 0x181e0ec8ea489cb 0x120458e839f0bc5 0x191c6b484408903 0x18262d0848d10d2) (w 0x3a5c2d185970fc5 0x198c30786090b42 0x1684272852b0cce 0x2d1c29884810c52)) (q (w 0x36e40ba898489cb 0x22ac2e3459790b2 0x2dd42a08597091a 0x199c29584430fde) (w 0x139442a883d10b2 0x168409a82650902 0x280c3c287710a62 0x23fc5a381f30cde))))))) (q (q (q (q (w 0x277c64c834289cb 0xabc14380c502ea 0x16b416388fd1402 0x14c4101819f0c9a) (w 0x1aec34e870b0452 0x13943c289870ee2 0x3160f987f5168e 0x23fc2f884811a01)) (q (w 0x261c06285a10cc6 0x14c427282290f0a 0x122062cb4700a6 0x2f3c3fc40499292) (w 0x28643f444819bf6 0x1e143b8885f07e6 0x173c50e87f487e7 0x22f41f986350a82))) (q (q (w 0x1fbc2f882030f0a 0x111c526893719c2 0x168467f86670cc6 0x7cc4e281f3018a) (w 0xfce2d080c519fe 0xdf4255819f0901 0x814132894903a6 0x139c1ca85cb03e6)) (q (w 0x2d1c1f98663088e 0x168467f80530cce 0xc843fc4481818a 0x74c10284811bf6) (w 0x139c1be83950b96 0x33fc255844707e6 0x7cc06286670cc6 0x16845a3820300a6)))) (q (q (q (w 0x12ac5144053833e 0x316337869b0d32 0x2dca0cfc10d1c55 0x1d3440e41f388de) (w 0x1fea101c8131016 0x119c10187f31852 0x4341f88e8f181a 0x2d43f8856f1512)) (q (w 0x3b5403587f91cee 0x39dc26584ab126e 0x15ea101ce7701ca 0xd443ff81750a62) (w 0x33c5628abd1536 0x1d4401187f30452 0x1a7c284869d0f2a 0x135c25587fb0d76))) (q (w 0x2d47d087ef0fe2 0x80e10184e11b76 0x81620483df17f5 0x1bb4114814104e9) (w 0x190c1070d76 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(12,963884132261617799),(14,76171182131347187381174413),(17,13577943172114210578465),(18,6494010606653822566534),(21,563003283695091741),(27,66498447125093785481150608),(28,9335174030109896728768),(30,995415378242396315),(32,6862891436129814577174),(34,35738154893344),(36,6490985159134950370192605347315744),(41,139104395567159),(50,9297667955645594591264),(51,8117508742071639507089),(53,139102583791803),(54,128657693171867),(55,62871669612204502599942280),(56,9150634522982065963168),(58,100617126207534),(59,100614307520609),(60,1085473625216540847),(68,139104395952301),(69,136351723864161),(70,12550594707),(71,8634062628076712550547),(73,117661636976779),(75,139104396075184),(77,1117010367546851351),(78,6641548528797816602764),(87,13355960682152842616874),(89,105561236906039),(90,1581239),(91,12987052816778656350240),(92,1657386792527863881),(94,224852074258438),(98,76471679362562207540445216),(104,35737886392352),(105,1414190210337841178),(106,27202970889757340920266758),(114,1843415),(116,136352328237113),(117,123709286916303),(118,1139540462795317403),(120,34155733450810477121011761),(121,1013430876934668495),(122,129205569708205),(123,9335115480016474161266),(126,869295894763380881),(128,10552519497145680920598),(129,15101255872),(133,157232310468630),(135,105563586428961),(141,11807051216539154317344),(142,436884901942657053),(149,134702389682331),(151,222104838832168),(157,11437526291494759424041),(161,1918673077040152985610),(164,100616656707630),(167,14362877975),(168,623994323982949520452337795132),(173,139104395993293),(177,1121520016166486049),(178,1080977166776893472),(179,56221839838157080735432850),(180,8855301948774091194416),(181,626470506292979724547169566835),(182,9187564039927443488925),(184,972895731106496535),(198,129204428857517),(201,76473708756678421083684979),(204,76473450479738993033724076),(207,132506185113633),(212,309514328670817695982334222362),(216,1053944579668435079),(218,6369256027706776000641441565368346),(220,102816552444043),(229,96768768655403),(243,117277610963797497126060049),(246,896334482500707629042877595690),(247,37783175028475312430604314),(249,544997683829071928),(250,1139543211977171104),(256,4237642536536581450522740695042061408007585844),(257,139103052914721),(258,34760011924706101771321366),(261,139104059564125),(263,1080969475833340048),(264,1080969475833340078),(265,916146359275373151250528337970),(266,12765664863547799822362),(267,1053947873639292992),(274,307043890381960361028383752230),(275,11437373171306787553299),(280,4206132398073284255767),(284,102816485367922),(286,102816619585650),(287,842269347921576050),(288,1139534415481421978),(289,819754100241612915),(290,309521583406471142754828648480),(296,1058448728715903022),(297,1012672735236750103585097056288),(299,126034796609696959604080660),(315,614090803336724210853124243600),(327,2361439976303886696488),(328,4427475312559356477480),(330,9335038907277064642675),(332,8892344070006086434985),(333,8892344074404670046384),(342,8783244019498880289936320820887575),(345,37783211921946417352228890),(352,842273747042099354),(357,11585073224685896048666),(358,103371201285257938969747478),(359,9150598488137800474784),(361,1747449987975569480),(367,37478951172067865624117276),(374,1441187618913452080),(375,1441187618913452064),(376,1441187618913386528),(377,1441187618644951072),(378,1008902535408779297),(384,6369444173129812637842476311650351),(386,216059672625224),(392,3579060206902842753046),(396,1540279456911450119),(400,517946396431999009),(401,477898052143236709364678213654),(405,117111814414470),(412,1121520016166494365),(414,120410416431258),(416,1085481322602963049),(417,503677388511116232134092314182000595886124),(418,129205166981166),(419,7708107968795989421022639869624376),(420,130302598029450),(423,139104932602043),(434,827043686533867342118183862342),(436,481935193277063238),(437,1139539913509396685),(441,139102986346675),(442,995415378242396298),(452,12765583798204147130397),(454,8707921672962785812686),(457,517290344743233387603466977292448157933625),(459,1139543211977146528),(460,53199082463666751790989448),(461,129207314366542),(462,1540350375411466295),(467,1504246261309063238),(469,9335065932173967745138),(478,123324010913296564550795343),(479,9335174032310597853400),(482,1080987069696835665),(485,1585329197751664657),(487,309521583406421588864202440721),(489,29017319088589939268976656),(491,1121528814138679501),(492,76473450488742895968469198),(493,1425552),(494,1013428127551463581),(496,554663031952743786333545431062),(500,136902150463521),(501,123709286916241),(502,132503232192558),(507,123709487816849),(508,9187564030580252598417),(510,72543814286610505391489168),(515,1053944578527281198),(521,2454453841690544221455374980022290),(524,120410819158130),(525,120410953375858),(527,120410684416114),(528,9003029042994028437618),(529,1932094823784398922),(530,981901281160478835),(537,309521584070648508298478125089),(539,921139219441970303187357696050),(540,8117553800061971415155),(541,579422134970316159343226077299),(542,1103511116020621519),(543,123154966773807),(544,1085495068377948360),(545,132503701938349),(548,11806425149670160793647),(551,3579082731498989117472),(552,6774564996098088503714114319867922),(554,1540279456911474758),(555,1540279456911474710),(556,1540279456911376406),(557,1540278906820018198),(558,8154447284910453022918),(559,1058469622188810455),(560,1139543211977072800),(561,1139531116678078666),(571,4427619445341766123592),(572,136353267449976),(573,12618090910408099094550),(577,1121525514932789455),(582,1139547611097399374),(585,1558296054712647754),(586,1135036311667171503),(587,1558296054712582170),(588,1558295504352788506),(589,62129386946608),(590,96768768680071),(592,9150449851753615007760),(616,8892384591956231446653),(617,139104395944141),(618,9298240006267967611082),(622,1139534415279685789),(623,1013428677307007133),(625,139102516387954),(628,63145347823026137458639241922992365619),(629,563013731606028348),(630,7140032177226189398194071995605024),(631,12987052816778052313120),(632,9150512907648506642489),(633,856757874586225719177231654945),(634,856689267197407851383156326406),(635,70730425516595134570651674),(636,36574175408367542557081632),(637,3247018808627060539418),(638,75264524615084520771281096),(642,1932092074401251350),(644,428),(645,544988887400505424),(646,65893319920804791843299345),(647,1585320401323098144),(648,1585320401323032608),(649,132504104468526),(651,284758549830683712087677796358),(653,508942495779250208),(655,563003285842821152),(664,1859699),(670,14352854951277199802385),(678,299610809242050439560963653672),(679,224854087524358),(680,108816532174566936275124262),(682,63779392602162),(683,20771641892937597656682705808196436000),(684,123315045831708287037014048),(685,8892344073855115559072),(689,824256598410469415),(690,9298240006267967332527),(695,15099944983),(699,72544293987523164351414387),(700,114362498023471),(708,13577366650333038387277),(711,33853944816841031007215656),(713,4612231017211802509372),(716,1085496717980688557),(718,131955220938864),(722,1117024664687558761),(725,623994324019996184319509495980),(730,36574175444400737622622240),(731,1657386792527921232),(732,1657386792527921200),(733,1657386792527724592),(734,1657386792259289136),(735,12766687180113188610067),(736,1085497817961980074),(738,1085497266461343889),(740,1085496715766096047),(742,4612231017210795745367),(744,8855301948774091194429),(745,136355549470817),(753,9335174030111171772494),(754,70730462468694406227099762),(755,931005871798868140995419996256),(756,134704335839346),(757,15235178610),(758,14161436786),(759,1099002567986659442),(768,2434178864865358158090130040651828),(769,37481017459623294560436276),(770,1058466323049865370),(771,59485386977855613393712923313938202662),(773,139104664068210),(774,134704470073458),(777,11585118278275161350194),(779,1139547061005746291),(780,106390084357094681826557981),(781,108207716157422347206836288),(784,1013423728565158033),(785,108207716130400749442613306),(787,136353804632179),(790,963883582840430656),(793,1693419988130267224),(794,1693419988130267192),(795,1693419988130136120),(796,17531416866987303042629638),(797,70729761325728686972256298),(799,52174531574125303540517569615538561070),(801,4243016879570935824406),(802,842271545871089778),(804,9335174021314005106895),(808,7627097172625338603273428251639856),(811,1711436585663037532),(812,1711436585663037500),(813,1711436585662906428),(814,1711436585126035516),(816,1585320401054597152),(822,11140472878),(823,424),(824,138542827675707),(825,986406529451376754),(826,100066967732270),(827,563009333223759931),(828,1103499570611110003),(829,1053945129088679983),(830,9335043359741414219832),(831,53332488683552),(832,96718677764131256539545629),(833,37783396411922745173442592),(834,213856219643910),(835,117661637361798),(836,216055242899462),(837,218254266155014),(838,213308745809960),(839,34456636623030742931537938),(840,222652312666118),(841,224851335921670),(842,224853617901608),(843,3449143),(845,53332488618016),(846,3547451),(847,413),(850,71031291808897980798419078),(851,284752203117718200870749945862),(852,792713258406576209),(853,30790016974870),(854,3383583),(857,3514655),(858,3547423),(859,32989308600346),(860,216057524879400),(861,432),(862,213310893555784),(863,14353179240691906969638),(864,106114953126063),(866,207996898847090930422877839366),(867,164380478373928),(870,3350827),(871,136895842115635),(872,933974),(873,3481903),(874,3547439),(875,34759827421229969580310534),(876,3186995),(879,3350835),(880,179773641162792),(881,3383607),(882,1085497266797142220),(883,2548015),(884,12987070831177367224352),(885,71636529590043332133920904),(886,3547447),(888,1085487920612253835),(890,3383611),(891,3416379),(892,544759813427198308464242081834),(894,563016481593065532),(896,37478951172067315868303388),(897,136355885244595),(901,3547457),(902,3579064711049474424854),(903,3099395317538511470598),(904,3219787),(905,218258695880776),(906,222656742391880),(907,224306009833544),(908,106115422871725),(909,25995004526041467670028294),(911,32039633624114613744893962),(912,2515296122368783587787465577086982),(915,136902151151792),(916,58830449360938),(917,3481935),(918,3514703),(921,3285329),(922,481935743771099215),(925,1085497267132694729),(926,563013732679901244),(927,3449175),(928,1139542662824951925),(929,3514711),(930,48384350666807),(931,13577366650333038239821),(932,3383643),(933,1292583126337929242),(935,12987016787981905428497),(936,3514715),(938,37480131907821365445066780),(940,130307833077937),(942,37783211944481459865616416),(943,139103322153074),(944,9150593984536695742522),(945,3285347),(947,11806479192865622130736),(948,1288077325875019802),(951,3357699279667998572614),(952,3449191),(953,3481959),(954,66528238829624),(956,282284483509808785101831847968),(959,12618554794363857715222),(960,3416427),(961,96722736381154319414001696),(962,420),(963,63229167231018),(964,11409866798),(966,1139534415279947809),(967,33853944816845430664527921),(969,563003285842886688),(971,1053944579131260967),(972,1135030266030686301),(973,416),(974,3209985700644520198170),(975,3416435),(976,1121528813467689120),(978,931043344219167655751412547668),(979,1824024375511933004),(983,32438948806682),(985,2147696662),(986,123709890977992),(987,7707625170669437038695704552898632),(990,4464630033127280336925),(991,579422437386274564424498511987),(992,35738154827808),(993,8117553798412569755763),(994,7627097171416228316218063256559649),(995,8670983144970533838963),(996,76171477306278364961136840),(997,517963990832963663),(998,76171477306278364961145032),(1001,109412398879118454434783311),(1005,359),(1006,8670987648569691291822),(1011,936862529195171882),(1025,7343088965789655503642497999257626),(1032,1139540460647653546),(1037,1139531115805499549),(1040,100067236249654),(1041,12322934001328026411082),(1042,1139534413333717165),(1043,9150639005139001606187),(1047,9150593984536427307062),(1056,7464550728467797449360258563317808),(1061,9187491979034602586227),(1065,986406529787338887),(1070,12987052816778924843040),(1078,623994324019996184869802205299),(1085,9298023790046486437952),(1091,50032745381907),(1096,12618117935304398200854),(1100,5132063720829809704225343093735539),(1103,37480722275687667310362664),(1106,4612194978516896579613),(1107,1346604327673872390),(1110,13893189833),(1111,196828219367522),(1112,6980124710),(1113,1117015860474355808),(1114,68723839205405),(1115,1288079525166710806),(1116,708176663915671775896394014742),(1117,129206509478033),(1118,3449209),(1119,1008908577555570715),(1120,1585320401054597185),(1121,1693419988130340952),(1122,1288061931168702486),(1123,990912325082046578),(1124,53332220182560),(1125,9335038901779036323954),(1126,63229099819046),(1127,66528239034456),(1128,71032472535644281364340850),(1129,1013430325634900122),(1131,9298244509318241452204),(1132,66528037437488),(1133,116562259992721),(1134,7464233779847732975256647779352648),(1135,9335065914029274144883),(1136,129205167055014),(1137,1360117327257264170),(1138,11806425149669892284448),(1139,8154433776309922652310),(1140,381),(1141,13960339527),(1142,100067303571590),(1143,1053962173465280683),(1144,9187564039927309738191),(1145,63779392733266),(1146,1020099166546597742856454406176),(1147,292766414593589277),(1148,34456378341592113233592338),(1149,11437526296992653131814),(1151,1139547061341233267),(1152,9298239943588489093232),(1153,2629947),(1154,220455571390504),(1155,76473708756678420748140659),(1156,27506272503542194532073478),(1157,1139543212648317130),(1158,842269349062525062),(1159,842273747377537158),(1160,1085491219751624864),(1161,3514721),(1162,1134992874514546720),(1163,66499000275189672045895722),(1164,32989308665882),(1165,53330676514872),(1166,309520072249192106574746091552),(1167,123617277286585553232658464),(1168,481918149437308975),(1169,102814874558598),(1170,27808651491857247890653213),(1171,63229099851818),(1172,12765628834200420999227),(1173,7018293144695921571928420030791706),(1174,108816532174566936275386438),(1175,3099395317540793450536),(1176,508960090113040416),(1177,9335169514965464318135),(1178,1013431426891784399),(1179,139103322218696),(1180,1139531116141191322),(1181,13356005721448724906026),(1182,34759975017706603835293718),(1183,995407130629849244),(1184,26391433527334),(1185,106114617548960),(1186,139103053766856),(1187,3416445),(1188,9150593972441799458873),(1189,1053965465825337440),(1191,824254950284402785),(1192,9335137998013403193519),(1193,132504104665263),(1194,842273747645841542),(1196,3416411),(1197,8892267506062165672111),(1198,4427506839406015512616),(1199,113261912653878),(1200,1139531116678127770),(1201,7707625169460437423097580949741640),(1202,8301904127963744034870),(1204,436899196801646618),(1205,1013423729370775712),(1206,1058466323385409671),(1207,1135009371148263485),(1208,11806208971389213605905),(1209,1612355194635993126),(1210,1008926173768187931),(1211,70730314890238766813405384),(1212,1117025214578163880),(1213,1013430326641827997),(1214,132505715417264),(1215,12987435648586110173216),(1216,136351858475181),(1217,113648177709801875295387704),(1218,842273197957398643),(1219,3449203),(1220,1053962173465280650),(1221,517946946456313882),(1222,436899195593687069),(1223,76171477306278362813399208),(1224,76171477306278363417411756),(1225,8634062630277010899082),(1226,2398342472750273396758),(1227,37783211921949166198521888),(1228,981884780365078567),(1229,12175256457150223441930),(1230,66527433523256),(1231,102816753819802),(1232,98967926169768),(1233,101716906614956),(1234,1139547061341520077),(1235,17833685210871661313736710),(1236,1918659564040838266886),(1237,32340684347767820887670790),(1238,70730241089747271422206090),(1239,2039894),(1240,9150639008432972570679),(1241,1630414672786972770),(1242,7707909915617228704051703931387933),(1243,1761334),(1244,828762947891413043),(1245,12987070831177165439005),(1246,7505387883296789250697935456788507),(1247,13651153631026661179442),(1248,264937304471315608136763785234),(1249,1053944579131490442),(1251,37481165033591828564869152),(1252,76171477301709337948520504),(1253,132505379938511),(1254,9298217479472999424154),(1255,1612342547366469679),(1256,109414686451030577359183970),(1257,14020088509751603503133),(1258,129207784136843),(1259,129207314800838),(1260,72846488503903778604712080),(1261,792356587177400500631468638240),(1262,1837521980254511180),(1263,1139543212648317098),(1264,481935193746833487),(1265,96768433111086),(1266,1139543209829310579),(1267,16980344949),(1268,106394770266998495117058080),(1269,106114953076896),(1270,1499222),(1271,11806479192865622130720),(1272,2040035),(1273,1859767),(1274,111830102944390724457275474),(1275,1139531116342493384),(1276,8043744300267545518226),(1277,916151800548483178184443822130),(1278,990912328639144083),(1279,1139531116678078603),(1280,11585073225236054728730),(1281,3481963),(1282,886396503815591451386064765000),(1283,132505581248713),(1284,11409891374),(1285,14361747479),(1286,7600896313664087523350),(1287,11806425149670160719904),(1288,563003285104230429),(1289,1103481976277581939),(1290,63145794036037720617211347521329856569),(1291,1630366294207971370),(1293,1630433370859987042),(1295,15638061257),(1296,9298086821201158496334),(1297,1013430327178813600),(1298,1085491220020134095),(1299,11745411121),(1300,111230510447945214348632144),(1301,626472622171607639805522198643),(1302,14020088508102268911676),(1303,50031738748950),(1304,111225787599529898595065903),(1305,7084252354570109820987),(1306,9150598488137800417440),(1307,842269348122902642),(1308,1085485721589465289),(1309,11807033199941621514272),(1310,1117025214578426056),(1311,123709622509772),(1312,136904298930380),(1313,121510599196879),(1314,264945465163319868501751300114),(1315,48384350666774),(1316,1085491219147604166),(1317,11806704430571753766944),(1319,842269348861263986),(1320,1117016417008984224),(1321,1121520013012082833),(1322,123709823721632),(1323,48384350740502),(1324,50583642456090),(1325,1058466873409659027),(1326,65894058065304357844549654),(1327,1058466323519627468),(1328,139104597319899),(1329,100065222246447),(1330,106114953125934),(1331,9298276019114752237646),(1332,1013430876196315281),(1333,563016481593032760),(1334,12986944727088460570656),(1335,3099408830540040781834),(1336,563003285842837578),(1337,1859799),(1338,27506161805062804009533446),(1339,8634067138824709456076),(1340,11806479192865420607517),(1341,4464584989983174459436),(1342,129205167055017),(1343,517964540790104090),(1344,842274847359058035),(1345,563016481593196636),(1346,13356005721448725102666),(1347,9298244509318241820880),(1348,10470162465),(1349,12765709902292852490266),(1350,1441187618846343197),(1351,32039412254177976394006534),(1352,139102986379445),(1353,1139539913509298381),(1354,136902151184556),(1355,1657391190910009392),(1356,3408064),(1357,517946396431958042),(1358,8670987639222433071242),(1360,1053957225595887754),(1361,869291496448458889),(1362,1053947876390813729),(1363,9298240006267967471818),(1364,66194370657973198062354454),(1365,12987642854850899345440),(1366,132506252337354),(1367,8782565635006665274859172003053597),(1368,8338874180054748971122),(1369,14020088509751536082989),(1370,842273197487636595),(1371,130307229155533),(1372,1612355194636222534),(1373,103371201177185291808202822),(1374,11585037213481465954351),(1375,9150449853955188408377),(1376,1630361895557537869),(1377,1058469622188753101),(1378,1558296054712582203),(1379,225331384349031170059056332806),(1380,11812552750),(1381,1396163716999209010),(1382,8080637785666051260531),(1383,7600878292671192629274),(1384,1013427028039540881),(1385,1080983769819512859),(1386,869297543158382706),(1387,563012083009585200),(1388,98416425255046),(1389,1085473625149415596),(1390,34456525915544701768908806),(1391,120410483581133),(1392,508942496047562769),(1393,9298244509318241714380),(1394,481917599077490714),(1395,1842040971433844776),(1396,777502511240898437642916806682),(1397,4206335084793312657414),(1398,1085491220019650705),(1399,123708816728209),(1400,544971292731113504),(1401,186368428949510),(1402,34457559077345609161719814),(1403,12953452601),(1404,123323420671523352985853984),(1405,11408883751),(1406,990912328639324365),(1407,66528104685657),(1408,1010265461108056599137121206301),(1409,34759974995184208725999622),(1410,269898132273184108093777444874),(1411,12953321529),(1412,7464550728467797728579036809797680),(1413,102816485163122),(1414,102816485294194),(1415,481918149437284378),(1416,9150454355355659272360),(1417,53332488609809),(1418,869293696008650897),(1419,139102986608851),(1420,32038784929753889262092294),(1421,8633913996085943459883),(1423,1103484175300837491),(1424,544988887064903712),(1425,1058466873409667279),(1426,13872514559911175979064),(1427,309517956997911143298609086504),(1428,13651153631026661310514),(1429,9335174027361318961352),(1431,76171182131347190535807180),(1432,74962256262181963698995232),(1434,11142342363015744405542),(1435,76473450479738995382894798),(1436,7383693401798483610300883088785451),(1437,25994783138088232987738118),(1438,139103053611165),(1439,37480832969660159670714408),(1440,1585381974309830688),(1441,132504104468625),(1442,132506990485703),(1444,1504253408134668358),(1445,1116992767508480032),(1446,130305953980587),(1447,1085496717980950733),(1448,1630361895557636173),(1449,134702188298408),(1450,846853145309220564801958363154),(1451,8634004031248475471914),(1452,120409074057373),(1453,1139543212648243401),(1454,14905261979072161218600),(1455,9150593986729276547159),(1456,14020088509751603241019),(1457,8633913959253377761318),(1458,13208413755560453562406),(1459,1085491220020101280),(1460,96718677800186443045756969),(1461,562985691509030944),(1462,886435797151788246415526281263),(1463,225331384385924658206475477010),(1464,160950038792278780001248165894),(1465,66528037503032),(1466,886435797373149175300040949807),(1467,37783396483980339681173563),(1468,12618090910408166268998),(1469,1085491220020125856),(1470,111230326070590208595410992),(1471,85768417288283),(1472,990463861641951598581708652594),(1473,72543814246066556087255072),(1474,1540278906820091959),(1475,32038452888361113923944458),(1476,6368939076971017257972522568499240),(1477,1139544862318362829),(1478,1540294300318351379),(1479,1085496717980852429),(1480,132505379938449),(1481,1058470171138973835),(1482,517946396499173398),(1483,15200626076826045120544),(1484,4243233054552609906714),(1485,139104932823221),(1486,986391133134340230),(1487,6937411063155642348049608341053516),(1488,17531343052985563827470346),(1489,343),(1490,196828218310694),(1491,11806461178465904492561),(1492,842273747646120104),(1493,14314966168713455632424),(1494,132502963167313),(1496,9150666047630171045977),(1497,517963990832963606),(1498,299616249703454173364455268384),(1499,500184299868538469886584078382),(1500,129207046324394),(1501,123709554925713),(1502,33851841631294956146851856),(1503,921139219441970303187357958226),(1504,23878683279861125979897888),(1505,2914878330061172637728),(1506,1139547609688015048),(1507,9150449852302700060736),(1508,222656137977874),(1509,9335169523761758757043),(1510,1445724207648178236),(1512,1842034374364004401),(1513,1612355193629237289),(1514,321),(1515,120409073868934),(1517,106115221397649),(1519,6491138615640113003696900110884896),(1521,10551947485560669921312),(1522,9298244509318241714379),(1523,76171182131347190535807123),(1524,1666430276136091730),(1527,13355924648406880313355),(1528,1139543211104600221),(1529,15089918587487354241030),(1532,114363102470279),(1533,12618090910408166268950),(1534,12987016787981905813536),(1536,896344759624742151614636867626),(1539,106114751733806),(1540,13651108587332195508274),(1542,1139547610023592096),(1544,132504104632497),(1545,1013428677307007121),(1546,8855365002463449587776),(1547,139104932995265),(1548,67707520608741792905568396),(1549,1058470171944542347),(1551,1085497266461548689),(1552,136905037275306),(1554,37783396502006285545832488),(1555,17833685210873310782750726),(1557,32038674276311596202786826),(1558,11806479223652350337056),(1559,114859759342597481028821024),(1560,1747432393037717551),(1561,222657211916315),(1563,1819489987075645487),(1564,120409073991837),(1565,129205167055002),(1566,3911061066183835009030),(1567,109413152407687),(1568,106114885968032),(1569,120411087610010),(1571,515045625596097268704669745178),(1574,71032730812578761746538634),(1575,1013430876330262673),(1577,28723388481),(1579,792357796324581029851909455904),(1580,12550750355),(1581,132505983983792),(1582,118211460325511),(1583,1139531116342476954),(1586,990912328974688403),(1588,8633913996094064517254),(1589,130304208887976),(1591,6125438744705404038538038238920710),(1592,102816082509963),(1596,11437499272096421175334),(1597,132504104665261),(1598,76472638732920062094139546),(1599,17833574512392270791196678),(1601,132505044328583),(1603,128107064975561),(1604,1135039612953682121),(1606,11585118260682304167978),(1608,111834272372428192889913394),(1610,1013431426153570464),(1611,9187491979584358441120),(1613,128107467563142),(1614,119311374540934),(1615,1666395641519890482),(1617,129207784546474),(1618,13825605679),(1619,64685132308752224188694663),(1621,76170370280882236046180384),(1622,1008906378531954727),(1623,15704416355),(1624,1540279456911474743),(1625,123158188392481),(1628,927843788289327131),(1629,1080966175620202523),(1631,79172421296209),(1633,623989789920938291659305222299),(1634,562985691509047338),(1635,113262583087151),(1637,17531121683048928624328710),(1643,123158188490785),(1644,120410080764051),(1645,1058470171273437386),(1646,842274846889312426),(1647,837765749569536138),(1648,1139547061341249709),(1649,1139539913509134509),(1650,1139539913509036205),(1651,102816753819818),(1652,1135026963334570077),(1654,1504317188130594886),(1655,8265123232005697019962),(1656,1139547610023583904),(1657,101717040750726),(1660,129205167022126),(1662,123155772473377),(1665,12618500788002036047954),(1666,3506368),(1667,1139544862251368620),(1669,76473413397078220452782240),(1670,1058470170803527855),(1671,1121502421430042769),(1672,123705796304985),(1673,96768768532615),(1675,139104060317896),(1676,1085496717980590253),(1677,14832836815),(1679,106390084321065885076029457),(1680,13577348635934797078575),(1681,139104396075228),(1682,139104932954293),(1684,1085491220020134100),(1685,139104597450987),(1686,1062978719843836079),(1687,12765628834750780792858),(1690,13355929156955920621615),(1691,8302021240799134081227),(1692,129207314809039),(1694,1008919579114192929),(1695,136354474958935),(1696,1058470171944280203),(1697,136354475982937),(1698,9298212975317508284491),(1699,106115221545133),(1706,1053962173465305226),(1707,9298280541963685331113),(1708,8855364996965891448886),(1709,1013430323420307610),(1712,113261911916591),(1713,14020088509750865256508),(1714,1139543211641471157),(1718,1085497266998477000),(1719,1080994218401956011),(1720,2877899250978227568646),(1724,1135030261869674529),(1725,102265051635847),(1726,1013416031379906705),(1727,1058469621718966407),(1728,1139531116342124698),(1729,1612351895698735142),(1730,129207314800794),(1732,856730678146176996341057290266),(1733,940906974040123966614305194044),(1734,819734300173066256),(1735,130305752514731),(1737,1558296054712647739),(1739,11812593703),(1740,1135020364117237831),(1741,74962293209700666021634215),(1742,70730204191756077151371398),(1743,8634040110627459268779),(1745,14462490573459618586630),(1746,16107118697),(1747,129207314800841),(1748,138548129792079),(1749,9298240006267967209642),(1751,15033565217),(1752,129206979256459),(1754,9298122849998177460310),(1755,1008926176184057889),(1756,13355924648408021327914),(1757,15033958433),(1758,132504104591520),(1760,9298240005718076661856),(1762,981870486714064929),(1763,139104060448987),(1764,79169199677487),(1766,842273747176341672),(1768,18438258805648117498970122),(1769,9150404784419448447030),(1770,136902151102633),(1771,981896331747737756),(1772,1013429227063165089),(1775,990912328102273181),(1776,132502896590993),(1777,1918659565691582210066),(1778,1121528813467697312),(1780,111228296568403003400085584),(1783,120410617364555),(1784,11437499272096421175318),(1785,132503030833198),(1786,118211460325577),(1788,9187564022332506079392),(1789,1761394),(1791,927841584031326247),(1792,119857236893723),(1793,13825851536),(1794,544988887400448032),(1795,8265123242997524987979),(1796,544988887132012576),(1797,8633913992795529773191),(1798,8634058125025498710151),(1800,14362787863),(1802,1630433370859986986),(1804,1085495067438088337),(1805,1396163716999208998),(1806,106114684551225),(1807,1499200),(1808,1819518574713471015),(1809,123159127523375),(1811,132502896558225),(1812,106114617442449),(1814,1824026575072108616),(1815,747805852612901954708832616486),(1817,1837537373954220104),(1818,11544100917),(1819,9298167937122211668057),(1820,309521279994284988099239247912),(1822,102816619405459),(1824,1139543211574362293),(1826,100617126535303),(1827,2454461274770835405505767825530886),(1828,132504104665134),(1829,213858971246598),(1830,1085496717913841871),(1832,544755279328478220417351524496),(1833,123709756661965),(1834,213858702778378),(1836,1693419988130340920),(1837,1085491219214500000),(1838,1085495067438227601),(1839,1396146124410372123),(1840,2029376059480614297610),(1841,2176950012070290743302),(1842,8892344067806324850833),(1843,5756032712778793328699),(1844,136902151151776),(1846,12886081569),(1848,1121520016233693344),(1852,27179474962),(1853,960732746783178471124440047654),(1854,8892389113699075989684),(1856,1085491220019675281),(1857,1013430876330533009),(1859,1085495068646301872),(1860,9334966834837874622625),(1861,224855429963803),(1862,626470203065400640909358751910),(1863,1013428676904624273),(1864,1396182408629657622),(1867,139104396083376),(1868,824257699667894444),(1869,2515318405289453831147565816905772),(1870,13429788193594314154028),(1871,114363102445643),(1872,15053101672080754696236),(1874,886401340035432769567691440166),(1875,33853944816850376856051752),(1876,4612194960923368480800),(1877,292762566370123794),(1880,12281905238),(1881,9150404801458388541468),(1883,9298276025712023183453),(1885,11812519982),(1886,401447),(1887,1139531664017686696),(1891,3320769749525998034962),(1892,1121528812259319953),(1894,136351656190009),(1897,508942496047685664),(1898,12886179873),(1899,131951059927087),(1902,9150404794861318774800),(1904,1053944575104409658),(1905,981897980947316763),(1906,1080983767806246939),(1907,200662080110598),(1908,1837521980522823709),(1910,14315218390085811142728),(1911,14629969947),(1914,4612095881731566329888),(1915,981902378725490711),(1916,27506161791550352840015878),(1919,119857237680263),(1921,37782510950181813489213480),(1922,76169041687463665823301664),(1923,981886985562406939),(1924,139104396075101),(1926,19647073944799953952104458),(1927,4464621008333423632416),(1928,1053939631262097546),(1930,15089729419809256800296),(1931,1612342548507516966),(1933,9335169515515353694236),(1934,1080963973643624487),(1936,15089729417609965043752),(1937,139104060399773),(1938,1121502421832769696),(1940,471003302292031396619141248257605373231130),(1941,8855419053355559501905),(1942,1134960438518939680),(1944,856725236208822016331158773818),(1945,15052930516600733884422),(1948,34456525938062699905761286),(1949,13208386729564038422575),(1950,1139543212648112304),(1953,1117015865776078881),(1954,1139544862251368629),(1955,102264245706810),(1957,1135035757280256099),(1958,837755302261776400),(1959,9150666030035837517881),(1963,10469777441),(1964,96718677800160054364004384),(1965,1117012566838542363),(1966,79171347423311),(1969,1499250),(1970,1414163272303001629),(1971,9298086840441269624910),(1972,9298239962829606887517),(1973,1687599),(1974,105562780590144),(1975,1121502421430018193),(1977,9664471073),(1979,9298240005716868702286),(1980,113262583742528),(1981,120410416431131),(1982,132504104444049),(1985,9298140911124588765262),(1987,1135026965348057115),(1989,86446239720610822038487062),(1990,76171181775491893016797263),(1991,131955220676655),(1992,138546317598781),(1994,1058470170803527819),(1996,1540279456911474767),(1999,14905478146905801613352),(2000,123158255755297),(2002,119859250954267),(2004,106114617417873),(2005,1085491220087267537),(2006,85770296336475),(2007,138548129792047),(2009,1135012669683630113),(2012,117580801586356887660675078),(2013,132502896582791),(2014,9335169526509665362120),(2017,1085468127255675049),(2018,1842002485707882502),(2020,15032918049),(2022,1139547061341741256),(2024,132505379922118),(2026,132504104607790),(2027,2039922),(2028,11811536935),(2029,1540278906820091926),(2031,119856431841327),(2034,8670987648018593054766),(2035,28110587807869520008265734),(2036,1013430325232271517),(2042,74962145586225525290541256),(2044,1581110),(2045,111230326070575913064988720),(2046,15827824379233628250182),(2048,12765664862997775466522),(2049,7261716727096987752094959770746959),(2051,1117021358502338659),(2052,132503030800430),(2053,7600923335263932358715),(2057,1139543211977138383),(2059,136352395329696),(2062,15637749806),(2063,129205167063086),(2064,6490985163970653630572395663581216),(2065,70730204092622452745166912),(2066,1080949679992610849),(2070,1425487),(2071,196819158507561),(2073,1053942376081154102),(2075,554652147266809534891753209882),(2076,11142315338119982219311),(2078,9150670557824788332719),(2080,12765664862997775466555)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546415 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe56201843511e5 0x3ec12d80870485 0x12ac4bf43df8576 0x100e2368a7487e7) (w 0xbba240ceb71125 0x96417c44e5850e 0xbb65ea82ec89cf 0x165e4b78a3310c1)) (q (w 0x262c53f86530aa9 0x28b22d0c2290812 0x15fc3c345a391d2 0x18262a586348b9f) (w 0x16d2307c3b50b6d 0x1a6a323c28708de 0x7ac2dd465381e2 0x33c3a5469987a2))) (q (q (w 0x146c41e474b916e 0x117428e474d9092 0x1416282850888bb 0x22a23dcc11910b5) (w 0x25bc41e48ab9c6e 0x22e442f45978b2e 0x159c0d28cca91ab 0x105c075845c91d3)) (q (w 0x23f61b7833c88bb 0x39f24a6cb7f0ff5 0x1443f04957971e 0x2bcc20a496790ce) (w 0x295c28284290102 0x1ecc016805d062e 0xbcc0e98096882b 0x68c615496f850e)))) (q (q (q (w 0x132c5ad8d28938b 0x133c5e24a198612 0x28761638f64899f 0x289e3858a2705e5) (w 0x5346a08b9d0d49 0x28ce5c885ca8d4b 0x29360f5811501a1 0x178418783ff08c9)) (q (w 0x13342934a9f8a72 0xdb466d8d388a4f 0xedc2884af3965e 0x118e1b68462963b) (w 0x1fbc4708a7d02a5 0xc3420b89f682a7 0x1be1a6806e93ef 0x19ca53ec3730485))) (q (q (w 0x33c3fd467386da 0x2cce7f38456965b 0x9d470d802d1e71 0x2d1e35a86ed0ed2) (w 0x20020fbc1f70fdd 0x1a7c3ad8aab197e 0x2d6e78288329557 0x20dc3f2811f15e1)) (q (w 0x194a08fc8a110b6 0xb7c259865385d2 0x180a5bfc1e503d2 0x4082257c4af095a) (w 0x146a301c69f0e0a 0x146a5c7c86b09e2 0x1a125cec2e301d2 0x30c402cc05f00b2))))) (q (q (q (q (w 0x9bc578807b0496 0x3c744508f4f04e6 0x1a5c5c78b9d106e 0x17e17186030f0a) (w 0x34402d81c1168d 0x42a5c7c0ab0d76 0xccc3194b9d9866 0x348a5d7c5490a72)) (q (w 0x65c4ef4b37966e 0xb45a4870e832f 0x11ac53a84930932 0x2452235c40908e2) (w 0x11bc05b49159eba 0x2f3e590886e816f 0xb4a5ecc6b50d75 0xeec02b8bdd9caa))) (q (q (w 0xda25f0c8c90cfe 0xda628082d30666 0x1406236846914e9 0x29d63b480bb1875) (w 0x2fae42d85d10089 0x88c0d0815d1bc5 0x246435b8beb02d2 0x40942e888490f66)) (q (w 0x28dc3f7416990b6 0x291c1d188c8946f 0x27267a789c897d7 0x9d471081450d21) (w 0x5a25f6c0ab1596 0x3aac4a041699976 0x2fde295889697eb 0xedc18b8b490d35)))) (q (q (q (w 0x1745f5869313ba 0x142439687b30196 0x25ae187896a97ff 0x2ce61ac8b391b71) (w 0x143c374824d095d 0xcc445e875b0c6e 0x1c343ce86b10d5a 0x12be055876909f6)) (q (w 0x1cc402b804b07a9 0x12b416987131caa 0x1aec376827289f7 0x18de41b87ef1e3a) (w 0x2592386c2db14f5 0x5b46f24713816a 0x1cc6089898c82db 0x21023cec61f1265))) (q (q (w 0xa8c52e48418b5a 0x259613f82f29267 0x1c22580931599 0x26364f68f6306de) (w 0x1f0252ec0c10d6d 0x31a2601ced50b2e 0x6e4539833d1836 0x1a1c4c6836f0006)) (q (w 0x1412539c36f0006 0x1d3c3ea4c058156 0x2a22605c8371066 0x2ee46d84c0f899a) (w 0xee47e803b06de 0x13c3f18d8d1199 0xecc343830f1bf6 0x26341b780030de2)))))) (q (q (q (q (q (w 0xdbe53987ef0076 0x37ec378ce110f65 0x263447e80bb1773 0x1c942c083609837) (w 0x20a43498d350e52 0x40cc41a88371636 0x1e6c3c080ab0146 0x6d44ff883a9637)) (q (w 0x1aec34e80dd0176 0xec4c688fd01c6 0x23320daca730fde 0x50434985451e66) (w 0x27fe5cc884916da 0x1fe40da80a10ffe 0x1ecc3b8800d1636 0x12241cf8c1b0f0a))) (q (q (w 0x29cc3f780bb0052 0x23f4071803b06de 0x37ec04941b5931a 0x190c3f94b1b91fa) (w 0x2ec3f887f90156 0x2c6c4c68a730fde 0x9d260dc8fd01c6 0x16c0a089ff0456)) (q (w 0x1aec3768643108e 0x112c08387850ee2 0x6d43f88b1b1836 0xa41cf803b06de) (w 0x2ec53987ef131a 0x1eca01dc8fd01c6 0x296c00441b58156 0x11a43aa436f8076)))) (q (q (q (w 0x1a6c4608b4908da 0x1a7c3ad866f0e56 0x230620d84a48c87 0x23a61ac88e91b71) (w 0x11423edc7db1b05 0xe147f34451814a 0x14d42dc48fd8662 0x263634f89410f2a)) (q (w 0x20142a18651100d 0x1a7c3d8879505da 0x74c0ef807485db 0xa3434642ed85da) (w 0x30b43e080d105b6 0x46a328c69f0e0a 0x331208dc69f0e0a 0x9fc3f9827d0436))) (q (q (w 0x3314403411b8236 0x9fc4dc49ff8fe6 0x59a4dcc2ef0562 0x39620b3c1cf1346) (w 0x217c43089a38be6 0x1ec4176c80105da 0x9845308f630d3e 0x337c0b3827f052e)) (q (w 0x53405a80050006 0x1ec405a82ec94b7 0x27fc3fa42ed8d3e 0x3d8c10d8b1f14c2) (w 0x7440ba8a5b04fa 0x53405a800511c2 0x840348a5093ff 0x1a62d583070652))))) (q (q (q (q (w 0x35fc70f8ad11805 0x59c10781d300d2 0x2d4002800319be 0x18944f9861f039e) (w 0x1a64ff814d11c2 0x2df42048d930fe5 0x1a7c28487950ea2 0x3afc33184ab0afa)) (q (w 0x3d8c58f87f900d2 0x74c13e861f0c4a 0xc66f81670266 0x23844ff81cf000a) (w 0x3443fa4069829a 0xbb413f8a910406 0x1a413f82971ec6 0x59c0e781d3016a))) (q (q (w 0x534470800319be 0x170c1c64069800a 0xcfc010429787c6 0x862928a35069a) (w 0x2d47bc811b100d 0x43471381d102ea 0x73c29882970042 0x23847b1861f0c4a)) (q (w 0x329a08dc14d00d2 0x15c451e4027804e 0x46c176caad1906 0x187c0e78531052e) (w 0x5340e880691ec6 0x74414b82ed166e 0x3d8c30f8531039e 0x28f208dc14d00d2)))) (q (q (q (w 0x147421c85710e76 0xa5c1f78026852f 0x187c713813303a2 0x59c08d8e4d0c4a) (w 0x2384002800319be 0x9e0348f63029a 0x3eac26681290041 0x187c312811b004e)) (q (w 0x53405a80691c4e 0x9e5b588068043 0x11ec18b8b8d1d8d 0x387c01387f280d3) (w 0x53447081cf03a6 0x33c6ad87fa804f 0x201c16486b70176 0x2d476a810d0fe6))) (q (q (w 0x5d405a80270fea 0x9e0a688e103a2 0x80c3c68a550f39 0x1be208dc0b5021a) (w 0x17c46c787fb054e 0x19943338a2f0f66 0x138470f87c10fe6 0x1ad4080416782ea)) (q (w 0x19e425282978d76 0x59c6bd80050cca 0x27c05880270236 0x840e881cf03a6) (w 0xa5a058c14d11c2 0x46c0b380b10996 0x74c010809f004e 0x53447081d1039e))))))) (q (q (q (q (q (q (w 0xd745f740219ec6 0x2641108256804f 0x1ae4161828b0bfe 0x51c3618689060a) (w 0xabc01982b08133 0x246413487b28163 0x1dcc4c383428237 0x1e14068852b058a)) (q (w 0x2bc45b587c10cde 0xbc5c34167912e 0x246454d82c50443 0x95e14082850452) (w 0x34e16880d30cb9 0x9a63fe81fb1ee5 0x36ec14bc10d05f9 0x45e08b87e485db))) (q (q (w 0x2182182c1191079 0x8943c343298232 0xe362488be8869b 0x4145fd850314fd) (w 0x14043b74503820e 0xc5c3e584090b7e 0x140628487510e86 0x7ec6be8cf3039d)) (q (w 0x6a43e045ab816a 0x15f43c341a985ba 0x1a2609c88cc8bff 0x1be6500890309c9) (w 0x244c02b84ef17b9 0x101423a870e8e77 0x143c288837f0062 0x1d444898ac50712)))) (q (q (q (w 0x2fcc38b437f8966 0x25a424b800d081e 0x1d4406187b314b2 0x103c54743898a12) (w 0x3e0c5458a590062 0x143e284875110e2 0x1a4a33ec4ab0cf9 0x17427a470f8192)) (q (w 0x2154067883c89eb 0x1ecc27d84f48edf 0x13ee34282d289eb 0x123c1d380110666) (w 0x2a0a247c0570192 0x3bb45f0479d8962 0x13d2470c0571caa 0x1d441db83bb0782))) (q (q (w 0x55c5de44f58a12 0x2bc447d82c3058a 0x364302490389ca 0x1a5c3c240d9883a) (w 0x8a458386aa883b 0x2d419087f08c0b 0x2d44c080fc8643 0x4dc103829681fb)) (q (w 0x36bc7ab83e901fa 0x2f6c6d740fd89fe 0xbb214bc4ff1eae 0x36bc19087ef03f6) (w 0x201a176c4ff1bf6 0x1a7c21987950046 0xbb43f98f7d1002 0x3f4123829704fe))))) (q (q (q (q (w 0x3d5c1f488051bf6 0x1ff2011c4ff1b5e 0x82403840fd81ca 0x396c23e847f0882) (w 0x1c61f1891116f6 0x1a741588c270d6d 0x3eb437e42098d76 0x238c3738272852f)) (q (w 0x8e01180fc85db 0xfa644781131031 0x8e01180e51b75 0x2252182c3051089) (w 0x38044c543298652 0x446088880a8867 0x11f64c582e71729 0x1fba27fcde10fdd))) (q (q (w 0x86c35546b783fe 0xd1e1a386348dcf 0x7bc1228c2f0c01 0x12c428f87931ac6) (w 0x1e6c4a389690592 0x92122c69f0e0a 0x50a012c1330422 0x1972108c941005a)) (q (w 0x16e40978507034e 0x162461287150b6e 0x193c2db45078bf6 0x18cc28383cd0a16) (w 0x1e543d882890506 0x1e6c34f899d128e 0x99c157428988de 0x1643468e7b02ee)))) (q (q (q (w 0x1b54142828105ce 0x99e26887ee80b3 0x1d6c5178a6d11c1 0x23843d944d18d3e) (w 0x1bb43cb82748a0f 0x2eb44ce450b8d76 0x3243d945fb9192 0x3c00888cc8c03)) (q (w 0xd8618183608c67 0xce01980350e51 0x71201ac22904e9 0x1fba0e2c15d02b2) (w 0x31c5ff465d8e32 0x62c3f747198ed2 0x19f633e867e8317 0x1fba3cbc4d71029))) (q (q (w 0x292c3f7498194ea 0x27fe61d87ee933b 0x292e6298bb51ff9 0x2cca52dc1830d09) (w 0xcc4008802d070a 0x291c3d9867f0e86 0x2ecc1f088810a12 0x19fc47e88c887c3)) (q (w 0x115c3d9802d0022 0x219c22c85090e86 0x23f62848a570e86 0xb323c1c7830fdd) (w 0x15c36b42cd9766 0x1cac5a483bb1f32 0x19fc46480a90e7e 0xc5c52b87850cde)))))) (q (q (q (q (q (w 0x29d668687ee94e7 0x400245fc8bf1101 0x14243a88969187a 0x18fe172863e951f) (w 0x2ac01a4ad19be2 0xc5c5a48b9e806b 0x2ec4583cbfd0782 0x14243a1872d14e6)) (q (w 0x2ac5688bc29637 0x215c43388451066 0x1aec376879b0dee 0x2cce2378a4a963f) (w 0x1a146b882d30e9d 0x2eb6055893c973f 0x1fe441f876114e5 0x2ac539882c976b))) (q (q (w 0x28c0548fb897bb 0x226c204844f05a6 0x11bc3b08b5f11aa 0x221246ac7f908da) (w 0x23f25f4c85b1496 0xd745374bdd97ba 0x208c5838b49171a 0x1b5a1aecbfd062e)) (q (w 0xf344644a6f972e 0x222c28687de97df 0x2dac31f89ee8a1b 0x1e6c37b869f0e0a) (w 0x20ec5f1884e8def 0x2ac23d4be39116 0x2ffe75486f697e7 0x271a495c7691255)))) (q (q (q (w 0xa1c2574c0388de 0x306e4e38838895f 0xa220c6c1f10319 0xf044f041f18a86) (w 0x2224450889b0513 0x7fc51949e190de 0x307623784789467 0x308e5fe885d10dd)) (q (w 0x11bc612c41510dd 0xe8424b4c2791fa 0x33c3f94c298d36 0x20a427788e09857) (w 0x14244898a6d109a 0xda672a83689863 0x15c41c889b17c2 0x30d611489029867))) (q (q (w 0x1204258873b1075 0x1cee28487b31852 0x1a12618cc311089 0x20d435e8359110e) (w 0x13bc2688c3b80ae 0x29b46148c33095a 0x142402e87b31226 0x31162b787f09867)) (q (w 0x20e445482c91401 0x1d845254c4990be 0x60c5b84c4b8ff2 0x31e405382c502ae) (w 0x28bc37c8af11536 0x21bc434882d09e2 0x1bb4428883f1dc6 0x3d6443846f98d76))))) (q (q (q (q (w 0x214441f886f105a 0x2afc535884e98a3 0xa1c81b4a6b909a 0x314e417846f0452) (w 0x2d72623cc470761 0x1a440f38ba7058a 0x1d94025870b0d0a 0xed41f380b70faa)) (q (w 0x20cc05180a9188e 0x33c6298bad127a 0x12bc41d40b78812 0x12be45488ab112a) (w 0xb0c01781e91cc1 0x1ebc5e18a2f058a 0x20e445082291232 0x11d45f04765819e))) (q (q (w 0xf4447a44d189a2 0x48c62748f583d6 0x16d4422493d89c2 0x11f25aec84d157e) (w 0x13445174bad8156 0x1c5c78a89c089a3 0x25a425683cd0146 0x20d42278b21145e)) (q (w 0xa1c4a4828b051a 0x74c0e5444f819e 0xedc25f851097c3 0x311e11182908a23) (w 0x25242508f091625 0x348a250c0d109e2 0x2bc441d4c5389ae 0x395429e4c5596d6)))) (q (q (q (w 0x153c28889dc8a7b 0x1a7c3d9805d0eb6 0x7a45e04beb97d6 0x26525e0cbc303ca) (w 0x2f0e3f880ab050e 0x132c079843d14c1 0x4347408e6c887b 0x21241e08e0498c3)) (q (w 0x318e41f884d108a 0x2282633c0ab17d5 0x2872611c85d1846 0x213441c881d0452) (w 0x30d661a883a98d3 0x1efa636c28d1779 0x12ec3c747bf962e 0x2c5e0558b948f1f))) (q (q (w 0x13bc38b847315f1 0x5ec1574af98a22 0x31ce1148aca972b 0x304163811b1519) (w 0x2aa208dc69f0e0a 0x1eca63ac7b30176 0x29c7e24c779d16 0x3745504c8198ee)) (q (w 0x148c2908d5b0872 0x1fc6b840dd899a 0x313c7364439805a 0x3cc44224c85821a) (w 0x2202645c843107e 0x402c58744f789ee 0x381c8004c8f80c2 0x2c7734c939102)))))))) (q (q (q (q (q (q (q (w 0x15c03b8b39110e 0x20a47708a6d06b2 0x20fc4268845108e 0x2ce634f875b1086) (w 0x1acc47e88b716bd 0xcc427d4c998a12 0x14243a18b7900aa 0x219227dc8c90cfe)) (q (w 0x13ee3f784fb14e6 0x4dc75f8a9104f9 0x67427d814d1f86 0x12ac044808b0006) (w 0x1d4435988d50cfe 0x28c054809f0a12 0x14c459b87f91932 0x22fc649888c8113))) (q (q (w 0x1d4431287f90112 0x2262988b370a12 0x20cc4168f071865 0x1e0459c80891062) (w 0x2cdc2848a990ea2 0x2262d6864d0a62 0x20a44a78e271e8d 0x67641f884d108a)) (q (w 0x7fc3e08e672015 0x28ac2ca903d03a6 0x297227dcc530a62 0x314c4044a5d858e) (w 0x5d40ce84fb14ba 0x2242988a2b13be 0x20a43128bb4833b 0x32e464744fb908a)))) (q (q (q (w 0x29ca59cc06110d2 0x30440e8b7988de 0x2de65bc889a98a7 0x2c042958ac113b9) (w 0x1a7c3ad881d14e6 0x253c00189c2991f 0x1a4c5bc8c8f00ee 0x1ecc05480a300ae)) (q (w 0x1fdc31287f918a6 0x14fa5bcca990f02 0x205418b88f71d7a 0x1fe45bc894b10ce) (w 0x1dc459c87ef0c4a 0x2de60ce84fb0f0a 0x135c53b86250f7d 0x224269819d16f2))) (q (q (w 0x6840288c6c8f7f 0x30454682cb14ba 0x1c144048b39023a 0x20cc35d869d0d3e) (w 0x176a165c839105a 0x135c53b83ff13ce 0x13ec3df90330596 0x134c0ce8785130e)) (q (w 0x1282044c5ad0112 0x99404b81d303fe 0x6762988a2b0112 0x46c80584d11025) (w 0x322c0248c691402 0x1a7c38282651f4a 0x1aec34e85090ea2 0x1aac0d087008597))))) (q (q (q (q (w 0x2bc427280af17a6 0x211c55f8ee11862 0x994421883f109a 0x1e143b8869f0e0a) (w 0xb2c0778a990f02 0x1d440678c328597 0x14448144a18a12 0x994250888909a3)) (q (w 0x1e1434b869f0e0a 0x1be443244a18452 0x128603084a089f7 0x1284449806109a1) (w 0x994165822909f6 0x1e1434b869f0e0a 0x1c547748b1c8943 0x134616a812f0d2a))) (q (q (w 0xb7c2fb824b0bb9 0x69c23984d10df3 0x1394277867d17a6 0x211455f8ee115e2) (w 0x994326883f109a 0x1dc434f875b0e0a 0x26a2380c785130e 0x4fc0a280270142)) (q (w 0x14ac4ca82c3058a 0x205c75984e511f6 0x1a7c382826518d2 0x1aec34e87850d2e) (w 0x177a3dfc11b0452 0x261c53b83ff13ce 0x1efc40745df8f0a 0x8a408d85df09ae)))) (q (q (q (w 0x1e0425084d30e02 0x1934044819d1532 0x259413e40898b5a 0x40f410d81d3038e) (w 0x1c2c34e809f056a 0x410420487530e96 0x3f320cec175019e 0x222444080771906)) (q (w 0x277c31287f9033a 0xdb41a885951456 0x24920cec5311216 0x2cf22efc4b3058e) (w 0x1fe2380cd23140e 0x177c4048701016e 0x5d441988391062 0x242c1b6835113be))) (q (q (w 0x2b1205bc19d0a62 0xad437d87511e12 0xd444ef8175019e 0x67611485311216) (w 0x4fc0a28e4b1755 0x23ec15a82af048e 0x7e437186f5026e 0x22244b780970e0a)) (q (w 0x1fcc05b8229033a 0x3464485817506da 0x2242988a2b13be 0xebc4d28378816f) (w 0x1fbc02787d707ce 0x213403b80030362 0x33bc1c4880a833b 0x1be20fcc843108a)))))) (q (q (q (q (q (w 0x11cc23a81f901de 0x13940e981a70bf6 0x20a455f8af117a6 0x2114044864d033a) (w 0x1aec3858ee1108e 0x1e144c38771109a 0x286c51e419d816e 0x1f5c1f38c83075e)) (q (w 0x1dc0d887ef009e 0x27da0fcc847109a 0x159c1a882b59472 0x74c3b08e970afa) (w 0x20a455f8af10cfa 0x1e040ce84d303f2 0x21144238ee11532 0x67605b8089109a))) (q (q (w 0x1ca42b388870e41 0x11da0fcca2f001a 0x14e446a833b0896 0x272c18788c9084e) (w 0xd441d783b3076a 0x1d443b8878103f2 0x1e1454c89690d66 0x226c06785090a56)) (q (w 0x1fe219dc5ad1112 0xecc1da83271642 0x320c7de8379075e 0x193419d80770006) (w 0xe260ce80b70112 0x159c562838b03f1 0x2e9c2a486c48bbf 0x109c4668539009e)))) (q (q (q (w 0xf9c4e5830f0fc2 0xd441ab83af0766 0x343b887810bbe 0x1e1454c87510e16) (w 0x224c28486bb145e 0x16b44a58881111a 0x14e424589f48bbf 0xed41878e051c12)) (q (w 0x7e41a883af0766 0x25a43b889870f02 0x20d481987851532 0xcec1c488311e0e) (w 0x2242d6864d0bbe 0x1fba0fcc19d016e 0x2af454d83898396 0x1aec34e8229019e))) (q (q (w 0x14ac3158a9e8bbf 0x119c3ff85df1922 0x23ec2fd87f90272 0x261c0e9809f0156) (w 0x2bc44ca86970ee2 0xcec14382290f0a 0x7e405b80890c9a 0x2e9c6b8433b833a)) (q (w 0x5ec0c1870516e2 0x2e6434f86330142 0x22344498a2f1536 0x7e419d8881117e) (w 0x67405b8089073e 0x135c47b881c83f3 0x3f0c4bc866703a6 0x159c0ba88270afa))))) (q (q (q (q (w 0x129a19dc89b0e52 0x177e05d80c11e36 0x1c8c18783611259 0x1a1434583b30eee) (w 0x1ecc05480a30062 0xd4415a87f90bbe 0x1dc4244839f0b5a 0x3c8c63443618f0a)) (q (w 0xd842b3833b0afa 0x1aec54c869d0f02 0xcee269889b0a56 0x25844e58c7d0761) (w 0x1a9c50e43618176 0x17ec79188088bf7 0x1ca42b381830afa 0x1ecc00686252066))) (q (q (w 0x1aec34e844b06c2 0x1a340bd892686c3 0x296c2b545fb9c96 0xb1459f862b8d1a) (w 0x2a405185fb1382 0x19f463a828b051a 0x2c84237885d070a 0x16b432683610ff2)) (q (w 0xd863ff869f0eb6 0x2c842fdc3b5075d 0xd841a882b50ff2 0xd44315436189a6) (w 0x2843fc857d056a 0x4c0ab8e970ffe 0xb0c16289951596 0x139414388fb03a6)))) (q (q (q (w 0x1e041b0822915e2 0x1e1454c87050d2e 0x7e419d84d30d3e 0x22604480b7033a) (w 0x1ff205bc3ff1379 0x312c42640898112 0x17dc5bf419d908a 0x2bc4272898308e6)) (q (w 0x7e64148abf16ba 0x1c143d8819d0c4a 0x211442488430d3e 0x676044864d109a) (w 0x20e400685011d61 0x1acc444886f1172 0x292c79542b58a12 0xcee3fc8b2108de))) (q (q (w 0xd8604482b5136e 0x18ae444876510dd 0x55c73181cb1535 0xb0c16281390026) (w 0x139447d81d3132a 0x1fbc3158af1050e 0xd84132822900be 0x1a5c34f87050112)) (q (w 0xc5c23541cb8f0a 0xd8605184091f32 0x17dc0d08bdf170d 0x20cc2f38a9b15e2) (w 0x1741b087f90c4a 0x219c0308a2f00ae 0x72c44088bf1126 0x1a7c3d887050112))))))) (q (q (q (q (q (q (w 0x14243a887430e5a 0x2a3a0e5c7850d2e 0x23940c343618146 0x1a4434286cb055a) (w 0x262c050802f058a 0xd8475888391536 0x228445c80cf001a 0x1a7c38286bb1112)) (q (w 0x61e1cf85090d66 0x3c4820811d0ea9 0xf3414585f506a2 0x2fa42da88c3075e) (w 0x11bc42e83b5070a 0x1d6c31287f91642 0x14243a8869f0f62 0x175c5d78a04823b))) (q (q (w 0x12643d784ad0bb2 0x1ec4018802f158a 0x1dc428487510d3e 0x1c441b142ad8f0a) (w 0x35c403188870d42 0xb0c1628e9a879b 0xf34301851b1a42 0x23d40068361055a)) (q (w 0x20dc2a18a2f12d2 0x1a7c3ca88311e0e 0x2a6c0e08388855b 0x4e400981571cc6) (w 0x74c4ca82c3058a 0x2bc414384e511f6 0x61c08e82ad0452 0x1e1434b869f0e0a)))) (q (q (q (w 0xe0461e411d873e 0x3453f90410146 0x7940f48220830f 0x2bc454d8f0f0bee) (w 0x1fe431288330bce 0x224c4478a2f030e 0xe7c08e8881117e 0x14243d887510396)) (q (w 0x1584044864d0d3e 0x2f0441c411d833a 0x21bc58387f90c4a 0x1a7c3ad88a1109a) (w 0x61e28487430e5a 0x2a6c0cec5d31071 0xdb42bd85df02ea 0x14c44268893030e))) (q (q (w 0x1fe20c3c4890ac2 0x18943fb81c19636 0x13bc23988dc855b 0xd861e0893117fa) (w 0x11d432980f111b9 0x13942da82c308e6 0xd8441684f115e2 0x15843268801055a)) (q (w 0x22408e81870912 0x1a7c3ca875b0e0a 0xed459040f18fe6 0xab63128d390ff2) (w 0x150c2db83b51a71 0xdb42b9857d1002 0x14c434f879501e2 0x3c6044811d030e))))) (q (q (q (q (w 0x36041ff81090a09 0xc5c05d80c1102a 0x1e2c1dc85908703 0x1a1424d8a97058a) (w 0x2a402b8ebd1372 0x4e41c087b3013e 0x1fe418b8b8d12e6 0x150c2b0864d0c4a)) (q (w 0x211434f87950e0a 0x1e143b885090e86 0xe0643386bb0d3a 0x19a45e8857d0779) (w 0x135c2f885f70bea 0x20cc02485e715e2 0x61c2a188670702 0x1c14044888f023a))) (q (q (w 0x3c434f87b10f2a 0x205426b8b228093 0x5d42db8a5d076a 0xdb42b9857b0afa) (w 0x1a7c2a187950092 0x61c0788845111e 0x12608e80890a62 0x99415a86250675)) (q (w 0x18ac42640f18112 0x19341658828823b 0x128441b41878092 0xad602480890c9a) (w 0x1c5c04c8e5518ed 0x14e45a8831b0d7a 0x14ac0f281e9004e 0x2d9427c84730a86)))) (q (q (q (w 0xad41e0893117fa 0x47427781870396 0x1d6c078805f09f6 0x1e043c287710d3e) (w 0x3c604480491532 0x210a08ec0890ba5 0x1c14426884903f2 0x2dc20c3c69f0f62)) (q (w 0x5ec0c18d7112e2 0x29c0508b991536 0x226c45c8839019e 0x1acc34f87051112) (w 0x221c6b841cb8a12 0x26241d9802906a2 0x1a9a014c39f0376 0x146c55e8055089e))) (q (q (w 0x18cc18780290fde 0x20c48198a2f1572 0x1a743c28771106a 0x72c40088f50d76) (w 0xe7c08e864d030e 0x224024869f01e2 0x2a6c0c18d7083f3 0x29c05087ff1cc6)) (q (w 0x9c40f281e90586 0x2bc41438f0f09ca 0x200447a81f90452 0xe7c08e81870396) (w 0x1a7c382864d01e2 0x22402487850d2e 0x1a1420286bc81e3 0x24a41898b51110e)))))) (q (q (q (q (q (w 0x219c27b8e07004e 0x223444085090ea2 0x72e47781d0830f 0x160c161822d0285) (w 0x34847698abd00aa 0x7440e587ee83a3 0xc3c00a8139030e 0x224c4478ab916ca)) (q (w 0x220445f888d108a 0x1a7c3ca80f11296 0x1aec34e87850ee2 0x2240248a990f02) (w 0x794268875481e3 0x2bc42728bd308e6 0x20a45c184ef16a2 0x2124770883f18c6))) (q (q (w 0x1d6c382884d108e 0x61e3c287710d3e 0x2d442628c810ead 0x2ff4217811b004e) (w 0x21bc59888390a56 0x1a7c3ad889b1142 0x7a400a80988397 0x2ae40138b5103ca)) (q (w 0x13bc1e08bfd0936 0x20d4416903316ca 0x150c3c0869f0eb6 0x2a7a013c7850ee2) (w 0x27c23387ff0a56 0x9c404cc5b50ff2 0x9c11482870c8e 0x61c0e588010a86)))) (q (q (q (w 0x1a5c326811d00be 0x1e043c289870ee2 0x122404480491532 0x1b8418f402781e2) (w 0x11d400a81e504aa 0x2bc427286471306 0x2d743118b6517a6 0x21247708829157e)) (q (w 0x1ec4382884d108e 0x17e3c287710d3e 0x135c08ec9e70bb9 0x20e4634852b0452) (w 0x1a743c289871136 0x2d4438d41878d76 0x2c84702842708ea 0xe7c1da88db1192))) (q (q (w 0xb0c02a8b048397 0xec209ec13d0e52 0x2ae418780150396 0x20d43ea903316ca) (w 0x1a7c47a8a990f02 0x26520e5c7850ee2 0x8a414386470132 0x61c40085430396)) (q (w 0x9c1cf85d300be 0x1243c289870ee2 0x15b2013c0f10112 0xe943f785bd17c2) (w 0x1e544338e230746 0x4f4769405f8d3e 0x1a7c3ca8d2102fe 0x17c1cf803b080e))))) (q (q (q (q (w 0x2ae45b288b30272 0x22344228893111e 0x3c424480271296 0x1e1454c87710f02) (w 0x73a013c0890092 0x1fbc0ff8049929e 0x1d44067873a80bf 0x182448f40898a12)) (q (w 0x2be43128829157e 0x213c41f8bb50be6 0x1a7c3d8875b109a 0x3c5c3fc4099804e) (w 0x3c613e86250272 0x21bc04f8beb13d9 0x17742fc8b88827b 0x261c3b880f10436))) (q (q (w 0x3c635d869d0f0a 0x2e242ea858f0cb1 0x33140ba8fc2830f 0x61c1238223026e) (w 0x6ec68c813d01e2 0x1eec2d685610a62 0x21bc28886bb0d3a 0x57413f82c90eb6)) (q (w 0x2dac34f870513de 0x3c6454886f205a 0x2dac32d878f0cb1 0x201c2f985110592) (w 0x1d6c2d6856109de 0x163a09ec69f0f76 0x196c32c828d097e 0xb244f78b6b185a)))) (q (q (q (w 0x4f44388a67030f 0x1c142d6856101e2 0x1bda078c69f0f76 0x22a441c813d80c2) (w 0x5040288bbc8397 0x23ec16182c502ae 0x74641d822909ca 0x7e632c828d0b1d)) (q (w 0x144416489ef185a 0x72c62a81d10be6 0x16b404c80f118a2 0x1a7c3dd875b0e0a) (w 0x158401387850d2e 0x19641468ea68133 0x27bc5b58c2d0cb6 0x224c44a85f30592))) (q (q (w 0x1eec04c80f1908a 0x1584013869f0e0a 0x33c0f740998b5a 0x72e45488891d6e) (w 0x19dc72284ab06dd 0x15cc37b857d1072 0x72c3ee836d0376 0x22a41648b6b03a6)) (q (w 0x258a0e5c561109a 0x147c3c9847308ea 0x74634f87bb0962 0x18d4541854b1e05) (w 0x2afc2be847509ca 0xab42b98a6b1052 0x17cc0e8884306da 0x1c142b08531109e))))))))) (q (q (q (q (q (q (q (q (w 0x39820f7c69f0f62 0xb0c162802f17be 0x315441d84e515d2 0x28bc59987f90c4a) (w 0x1a7c382888b1f0e 0x1aec34e87850d2e 0x7fc2f9818683ff 0x61e34f87bb0e0a)) (q (w 0x78c16180a71cc5 0x13945688ae9174e 0x2d8215ac83b186a 0x15f40ba82b50be6) (w 0x6ec2b9857b18aa 0x61c3ee836d055a 0x158429881cb03de 0x1a5c34f87bb0e0a))) (q (q (w 0x3c435d869d0f0a 0x9c34f87050f76 0x26604c85ad0ac2 0x1d244a384e90c25) (w 0xb2438287070dea 0x61e4b6800881e3 0x201a06cc03b01b2 0xa345c341cb804e)) (q (w 0x265c01781a1185a 0x12c448e82b301e2 0x3bd416485f3019e 0x11d41c9863481e3) (w 0x1e543d887bb08e6 0x150c2f9869f119e 0x7be4268849109e 0x2f9c436803b030d)))) (q (q (q (w 0x1e541b0887103fe 0x22a4451869f0eb6 0x61e0f785610a62 0x6764508bff0339) (w 0x7fe3ae88cf1109 0x3c44428bff1061 0x7fc23787f90c4a 0x3c60ce85f30592)) (q (w 0x16cc3fc81c1179d 0x1d6c3dd86590c4a 0x2bcc400869f16d6 0x6742f982c90a62) (w 0x7bc0c380f10912 0x3c601385610132 0x3d3c46784750725 0x1143ca87bb0976))) (q (q (w 0x17cc164869f0d06 0x7bc0c3819d01e2 0x1ff404c8561004e 0x16141e783d48133) (w 0x2be43288a830d36 0x1b7c36c87331c5a 0x1a6a078c6db0dba 0x3c0c2398a7b1582)) (q (w 0x2f4c535863505b6 0x8bc132828709ca 0x2ebc2ee808301e2 0x1dc44c38781185a) (w 0x16b438589130f62 0x23cc34f87851532 0x7bc35d85f30a12 0x2134423884f1dc2))))) (q (q (q (q (w 0x61e62385dc81e3 0x6760bd85870ad1 0x61a0e0c5f90521 0x1e144c381c104ca) (w 0x2fd20c3c26502ba 0x32c06382230286 0x1fbc4138b0f1242 0x61c02241c19136)) (q (w 0x2ef20c3cb6b0592 0xa04065868d0a7a 0x6ec0c388391892 0x1e040ae819d0382) (w 0x2dac02286b30d3a 0x142429586bb1532 0x72c16485ad1136 0x61e013809901e2))) (q (q (w 0x1eec25f828b03f1 0x1a7c5b58683008a 0x398c58741c18592 0x6ac0e080490fde) (w 0x74c145828d0cb2 0x1a7c5b580450f76 0xb242d680770016 0x40cc5d7892e8093)) (q (w 0xa1c145828d1566 0x1eec3b884bf0976 0x1a0c02281c10f62 0x17cc164869f0f0a) (w 0x72c0c385f30092 0x9c04c80f10b5a 0x15fc05c8e328093 0x226c4508a2d04a6)))) (q (q (q (w 0x61e34f87bb0f2a 0x2eba0e0c557112d 0x6ac0e0892f0a56 0x1a0c32c84bf0976) (w 0x5740c385f3185a 0x201c1648b6b13de 0x1c143d887bb0ee2 0x3c4024869f0f0a)) (q (w 0x24ba024c099004e 0x2acc0ae8b510856 0x11437e8c2d175e 0x1ec43dd87710f02) (w 0xb245b588f30e0a 0x17cc34f87851532 0x22344228893112a 0x9c04c80491296))) (q (q (w 0x15a474e8728804f 0x1e443d68437054a 0x261c16182c50d2a 0x6ac2b440498f0a) (w 0x55c3ed409982f6 0x114068804902be 0x2f2439440f18a56 0x8b415382a50f66)) (q (w 0x1a5409787ad086e 0x1e144c382c3058a 0x2d141d8837482af 0x3f343338a1907de) (w 0x277c48581950b2a 0x57e01385311456 0x201a0c3c56f1be1 0x4c52b415f82be)))))) (q (q (q (q (q (w 0x233429c81470c62 0xec2009c52b062e 0x6c45128147993a 0x1b0c00987f707c6) (w 0x1fc435c84e10ff2 0x1dc43ff87ed0206 0x1182009c1bb0f0a 0x1fb43fb87cf0246)) (q (w 0x4c3f78061009e 0xb1c0138287051a 0x3592009c2c50586 0x167c270829b0612) (w 0x65674c81cf1b36 0x1a5c0c387ed0fe2 0x338406881d30f0a 0x34d475087288383))) (q (q (w 0x72e295817f0d2a 0x72c3f141ef902e 0x7640f784e115da 0x3440e087ef03ba) (w 0xb1c16182c50026 0x57c2d68805004e 0x4e3f98a990f02 0x30450e822d1381)) (q (w 0x1aec34e87ed0ffe 0x706022828d0516 0x1fc40e98ce10329 0x37243f74195804e) (w 0x7042708aed032a 0x1fcc00987c109ca 0x2014013869f0e0a 0x227a009c80702be)))) (q (q (q (w 0xb9454b85bd035a 0x20042a1828b051a 0x3964400415f8ac2 0x1fb427086650be2) (w 0x57c163869f0f62 0x29720afc69f0f2a 0x15f430741958442 0x48c33385230383)) (q (w 0x1f3c0ca87ed09c2 0x150c0f581df03ca 0xa2c34f87951002 0x57c02287c1051a) (w 0x9c00988050ac2 0x17c4467415f8fe6 0x15f42c0866b0f4e 0x2a5c3fc812f09c2))) (q (q (w 0x1ffc40081030fda 0x1a7c3ca828d05ca 0x65616282c3058e 0x14e400ac0151b45) (w 0x7a45b2852b0d72 0x174440b854311ca 0x14740e0866a8397 0x2dcc72c84670be2)) (q (w 0x72c27088010a86 0x1ec43ca8705030e 0x1e143b886970d3e 0x34416282c3058e) (w 0x5455c4187832a 0x2d9404c81df0d72 0xa343ff88010a56 0x1143e084e50516))))) (q (q (q (q (w 0x9c3f9815f030e 0x1a7c3828013100a 0x2a643c087850ee2 0x16042db4013900e) (w 0x57475340159582 0x2dac4f786fd0cb2 0x17cc61687f30592 0x1a7c38287bb100a)) (q (w 0x57e2b085ad0026 0x1c5a0c3cbcd05dd 0x1a543fc8baf072a 0x1ec43ff81030a56) (w 0x6ac3c287710d3e 0x57414586590716 0x2dac02286fd0f76 0x1fcc16485f30d3e))) (q (q (w 0x4c013815f100a 0x4bc3d387f882bf 0x6ac40081031186 0x57414586590716) (w 0x11437e87b10f76 0xb242f9869f16d6 0x57c01388050fe6 0x1dba009c7f50026)) (q (w 0x2702013c0bb094e 0x1ecc48c807b0446 0x360405b802682bf 0x1dbc060880d09ae) (w 0x1e144c3883d0176 0xe22013ca990f02 0x12ec53d40b783a6 0xf042478bfc832b)))) (q (q (q (w 0xfac52a8a348357 0x70627083f70246 0x21ba0e5cb2d0fe5 0x1054282830f1fa2) (w 0x12247b188390156 0xb0c162821083bb 0x1fbc4138ed303be 0x35c40f58b9683df)) (q (w 0x6c441c8cb113ba 0x2c2a781ef0376 0x21bc1b6803b0012 0xd4406380cb1046) (w 0x14243a1872d0d3e 0x29347b18ecc8363 0x6c444981c10fd2 0x10643fc81dd1142))) (q (q (w 0x360446088c707fe 0x22a42ef881d09ae 0xf520d8c0c10176 0x1154162831503ce) (w 0xffc397868d1f32 0xa2c14684a51c96 0x19f425583850152 0x11bc590885d1552)) (q (w 0x1c1405d8dfb0ff2 0x14243a1869f0eb6 0x360440a41c18b5a 0x132c3cb41dd8482) (w 0x20cc055899483cf 0xe743f841eb9292 0x79c7b181eb1a52 0xffc20d84190ff2))))))) (q (q (q (q (q (q (w 0x2ec00981c103ba 0x201c28487430182 0x4c0e587f30362 0x3d8c60d8f4e8383) (w 0xcc43aa84350eea 0x2ac25283ff08aa 0x217455484ab070a 0x37ec3fc846f1642)) (q (w 0x1a7c3ad80c10912 0x1fcc0d885090e86 0x70400981cb0176 0x7ae0098f628383) (w 0x77420d87f91786 0x1fcc0d880c10382 0x201c00981cb0176 0x70605586d08363))) (q (q (w 0x6c40098f631771 0x11bc60d88368027 0x7be51987ee8363 0x224a0fcc0ab1121) (w 0xb6c3e041ff8116 0x126425a8af48423 0x15c1ac8d2f110e 0x1ecc284800d0ea2)) (q (w 0x32243e48aac8443 0x1a3c138422387c6 0x3a44f7422d9d22 0x4c34f87050fe6) (w 0x30dc328401383d6 0x30b402a8e790d0a 0x3b1a0f5c69f0e0a 0x1a3a117c6ab00fe)))) (q (q (q (w 0x1a5c16d807f1d22 0x1163c280450d56 0x9063b480bb1b09 0x30a2009c0130fe9) (w 0x94e42885090ea2 0x16fc23d80a908d5 0x1d0c39687cb062e 0x4a138c5090ea2)) (q (w 0x41c23d428d9b76 0x1d0c3fc888910de 0x1fea148c0230a12 0xa4401187f904e2) (w 0x3212153c7f70026 0x8c3fc8a7f0956 0x4c15381cb0ff6 0x11c448442a7851a))) (q (q (w 0x41c02e805714ae 0xab601187f90932 0x3e64282847116dd 0x12dc25a82ad0916) (w 0x14243a887430b7e 0xace01187f9062e 0x10041a987a70f49 0x1a7c3d88a59092e)) (q (w 0x1ea43b585090ea2 0x122c7cc42b58ec6 0xad45a482ad0f4e 0x1d443a1872d0ed6) (w 0x8c3fc83170a12 0xd645a482ac856b 0x8c3fc83171a5e 0xc0c1c288dc855b))))) (q (q (q (q (w 0x16041c285b6858f 0x242400789728597 0x2a5a181c471089a 0x230c5b9864f05d6) (w 0xa2c2fe83468627 0x1fe40838a568637 0xebc3fb43318046 0x119c24b83510662)) (q (w 0xfd457685250956 0x1d4476a810d1cda 0xbac2de433b8a12 0x148c23383b516e6) (w 0x150c08684e109ba 0xab415a852c85d7 0x2ae428487510e5a 0x150c17588711b32))) (q (q (w 0x3b5401187f91002 0x1e143b8869f0f2a 0x30ac19d8800855b 0xcc215ac013051a) (w 0x1fe43a3835b0606 0x150c34f87950046 0x125c52c87850ee2 0xab43fb85090ea2)) (q (w 0xa344028c2b0676 0xc0e15a8013054e 0x11c4164831b0401 0x12d41598313107e) (w 0x1c143fc8303096e 0x1a7c3dd87b10f2a 0xa34615833b055a 0x8c40282b5054e)))) (q (q (q (w 0xbac40342018026 0x1a7c3ca8ed51002 0xa344028c2b0676 0x1d1447c42ad8026) (w 0x34c18d831508e2 0xb245b4861316ee 0x1c1452c840b0fe6 0x1a7434f87bb0f62)) (q (w 0x193c3e240d38d76 0xc4c23883d30b6e 0x1fe406984b7096a 0x1ec43ca8119022a) (w 0x150c1cf80230d3e 0xcec10082ad1002 0xa3415388051856 0x2002069c7fb0026))) (q (q (w 0x4340fa8ed505d6 0x46634f8795100a 0xffc2938ced0945 0x133422c845b08ce) (w 0x1fe40868317020e 0x14243a1872d0046 0x4c1468ed50fee 0xc4c516410781a6)) (q (w 0x1ffc40088070592 0x149c59184670fe6 0x4644028e6d07ca 0x3b542668c61020e) (w 0x1e543d887bb051a 0x34c009810d0d3e 0x34e10b861a8027 0x21aa009c0130fe9)))))) (q (q (q (q (q (w 0x41e7958ad309ea 0xbca08cc0ab07c1 0xb244c541e983d2 0x2b4c4518849106e) (w 0x7a614281e88403 0x1fe2146c61f0025 0x20fc02e861d0a02 0x4f444542a79086)) (q (w 0x26ba09ec8651062 0x25a4287824517c6 0x4f451780cf001a 0x14c42b08b37054e) (w 0x26ba09ec5090d66 0x20a45c181ab0ed2 0x1d6c421883f1092 0x142439686b30d3e))) (q (q (w 0xab630e8012848b 0x21944188bc11109 0x28c201882c8567 0x2ac8008bdd08d2) (w 0x33c156800d0ff2 0x4f412282b3145e 0xa3400985090ea2 0x4a09ec0131fae)) (q (w 0x24ac4d74245854e 0x1d4435980cf054f 0x1fec12280130a12 0x4c7eb813d051a) (w 0x1354253413d8ffa 0x6640d78096848b 0x2774539419993be 0x3bc1db86428567)))) (q (q (q (w 0xc5c5c681690566 0x190a077c5090e86 0x1d6c07783c11602 0xaca077c3170d3e) (w 0x15c34980ef0a22 0x1d6c18b8b8d00ba 0x3be28487430d3e 0x1e8c1ff8469177d)) (q (w 0x4247258d8111fa 0x261c41f80bb1972 0x1eca0b4c64d0f0a 0x2641a1422f845e) (w 0x2c0204cc52b01e2 0x1a434986d7076e 0x11b45c6850500ae 0xc5c055876900ba))) (q (q (w 0x1d6c41f882917ba 0x14243a186b30d3e 0x1acc05587188567 0xbae3f882b58a12) (w 0xbac246846717b9 0xa3430e87f90566 0x1bdc44e42eb8026 0x2a402b86928607)) (q (w 0x14445f589dd171a 0xad441d8bdd062e 0x14243a1869f0eb6 0x4e46ff80b68627) (w 0x8a401a8b6b198a 0xacc189882d10e2 0x1a5c175861d0ff2 0x2de14680130f0a))))) (q (q (q (q (w 0x59a175ce7b18f1 0x3bc41640998132 0x2b442c685b881df 0x14ac29a89a913ba) (w 0xad40b4886b1bfe 0x56400782810d26 0xd44ca802d018e 0xacc07780ab0ed2)) (q (w 0x1a7415687f917ba 0x1aec3ca86b30d2e 0x18a434f85090f0a 0xa3409e84890026) (w 0x2b846b840ef816e 0x37fc01680c70592 0x1da4438886b001e 0xacc3f88313006a))) (q (q (w 0x1acc34b861d0ff2 0x2dc07785090f0a 0x1ed20b4c28d0026 0x234a146c5211d1e) (w 0x1ecc50682ad8176 0xa36093828c8567 0xc4e33086e91e55 0x22dc0808fa90fbd)) (q (w 0x1fec79687fc8203 0x15c640431588ce 0x224444888b15f2 0x31d2044c69f0eb6) (w 0xac3f6431b88de 0x1bcc149402b900e 0xcee37782928663 0x1eca1a3ca2f0ff5)))) (q (q (q (w 0x23143f641cb8396 0xf8c09282ce86a7 0x2ac086860486b7 0xdbe3f880230ff2) (w 0xe0651187b5192d 0x9a6086826905fd 0xa7c14e82f5026d 0xa7e2f88554853b)) (q (w 0xbd62918a5507f5 0x38743554385981e 0xe4e70e82728713 0x397a1cac1cf0272) (w 0xe761148b990282 0x1e1434b87ff1ff2 0xede0a080348747 0x76c0eb89a704e9))) (q (q (w 0xee606590390282 0xc6c0e28c8d0661 0x223c31b88a31cf2 0x5fc05a82e30772) (w 0x1b543c286970ffe 0x31c05586bb0d3a 0x1424359805b0ed2 0x385425343318fde)) (q (w 0x269a1dcc4d71e46 0x32ec0ebc1db03ae 0xee481c814104ea 0x2ec065805b0662) (w 0x5fc7fc80ab0ed2 0xe8c6fd87f90ffe 0x1a5c28486b30fde 0x1e0435d86d50f0a)))))))) (q (q (q (q (q (w 0x74c1c941db8f36 0x1e1434b90390282 0x434198c6bb0daa 0x2ac1c9c0b50fe2) (w 0x1fe40ed83bd8fe2 0xe8c3ff80b51bf6 0x8c458741db8fde 0x3c1c4188a2f15ca)) (q (w 0x1fbc1d187ff016a 0x1da4368423183b6 0x397c02d81d6879b 0x32c56990390282) (w 0x1aec36a87850d2e 0x8c428486b3079a 0x76c3f783a30ffe 0x8c1de87f883b7))) (q (q (w 0x1ffc05a87ef03b6 0xecc61f88ec83b7 0x9542a389a88463 0x17842ee8a9f00fa) (w 0x1e144c387710562 0xac604f86bb0d3a 0x17842ee842d0821 0x1ce41dec52b0747)) (q (w 0xf3e05580a70a9e 0x31c0678785130e 0x5ec3c343d38452 0x14ac2ee8e210b06) (w 0x37c413a800f0d22 0x1e144c3869707a6 0xf4e11480c70196 0x6742ee8bed135d)))) (q (q (q (w 0xf4c45189fb0a56 0x1e144c386970452 0x31c065879b0f02 0x1a6c1e387b687a7) (w 0x15ac1a884a70956 0x1e6c3c0869f0f76 0x2fb439e43d58afe 0xf5415582a902f6)) (q (w 0x31c06587850d2e 0x2ac554846d0636 0x3f5c45543d58176 0x2ac55487ff07aa) (w 0x2ec21eac0bb0ffa 0x2ac55483d51fae 0x1ffc1e98dfb0ff2 0xf4e05d8ff90ffa))) (q (q (w 0x2ff4154899b0ad5 0x1c947198d8b0d36 0x1e0434f87bb0eb6 0x402154c57f0f36) (w 0xaa42a780a7009a 0x2b4c7c3857f0172 0x1ffc06780cb07a6 0x1a7c3ca81db0ffa)) (q (w 0x4067fc85090d66 0x60c00087370779 0x12246fd82291536 0xaa63fc8785130e) (w 0x68c0c183150561 0x262c1148a9b0a56 0x18a158c7b3014e 0x1a8c7198bfd0e9e))))) (q (q (q (q (w 0x15aa031c68b0d26 0x2e40318031005e 0x1a7c3ca875b0afe 0x1ffc403879b0f02) (w 0x29c05087fd0376 0xebc08343158f66 0x147c1a88dfb076a 0xc5445188851516)) (q (w 0x1fe405080a70552 0x1ffc08087690f66 0x1d4435981db0ffa 0x2812080cff90a12) (w 0x5ec1c385af17da 0x15b42b3869b17fa 0x129419783510956 0xffc2168c5f0952))) (q (q (w 0x8a429585e10bba 0x1dc434b869f0eb6 0x1e6c3c08785130e 0x2d4429982ca820f) (w 0x1d5c3a78b55098a 0x1d6c2a78d710e72 0x14243a1869f0f2a 0x32c060879b0f02)) (q (w 0xaa60678415018e 0xaac36783b91039 0xc7413a853f0a0a 0x1e143b88697028a) (w 0xb2e05d879b0f02 0x2aa416584690551 0x37ec3fc80ab0636 0x31c065864d020e)))) (q (q (w 0xa82083c0bb0182 0x4c46a385551fae 0xe442d385f1026a 0xaac1ff8665094e) (w 0xee46c084d71e46 0x6ec05a81071976 0x41e05d879b0f02 0x22245a8852b1fad)) (q (w 0x9fc05c8e590eaa 0x199c51485f10afa 0xf2c255842f0cca 0x3ea43ef83d10e9e) (w 0x33c0838ad31f4a 0x1ec43ca875b0182 0x19343cd87810d3e 0x20f)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(9,16644571322),(10,111234531356220838533414989),(12,963884132261617799),(14,76171182131347187381174413),(16,1058469619772547207),(17,1761313),(18,594269253974829103140647829638),(19,626455695180450689506892840987),(20,4746623651680836168893726309089286),(21,1134992874514374706),(25,58830448975883),(26,11437499287489785290790),(27,66498447125093785481150608),(28,9335174030109896728768),(29,14698537099),(30,995415378242396315),(32,6862891436129814577174),(34,20771641887971328507953267703533494294),(36,492749472769627473792103522737424108576808),(41,139104395567159),(44,71950834144088291674063033848939421714),(47,8892154881982526660654),(49,58488567395540522852730430733863174150),(50,9297667955645594591264),(51,8117508742071639507089),(52,846785746698603313703514497046),(53,139102583791803),(54,128657693171867),(55,537328848719651893593303556234),(56,8892344071655555342496),(58,100617126207534),(59,100614307520609),(60,1085473625216540847),(68,41875712459469586382806157190779822112),(69,136351723864161),(70,12550594707),(71,8634062628076712550547),(73,117661636976779),(75,139104396075184),(76,276899940642670960994690248978943539500836729546792992),(77,1117010367546851351),(78,6641548528797816602764),(87,13355960682152842616874),(88,1414163272303001611),(89,105561236906039),(90,1581239),(91,4888615373884416520144908452372512),(92,1657386792527863881),(94,224852074258438),(98,76471679362562207540445216),(104,35737886392352),(105,886437612311450138730952179776),(106,27202970889757340920266758),(108,1058466323385409693),(110,579423948543549079409344618611),(114,1843415),(116,136352328237113),(117,123709286916303),(118,1139540462795317403),(119,5132004289128236565232275467804704),(120,60150082125198666234387618910563663904),(121,1013430876934668495),(122,129205569708205),(123,9335115480016474161266),(126,1761376),(128,623994323983093675227596939296),(129,15101255872),(131,2821370977570201770658076322751046226538659867),(133,157232310468630),(135,105563586428961),(136,837755296960430113),(139,1080943082923106337),(140,554663031952743786334015381536),(141,292766415063351325),(142,13651730146204790308914),(143,614090802119094952709451423792),(149,134702389682331),(151,222104838832168),(157,11437526291494759424041),(158,67707889606682459985420320),(161,1918673077040152985610),(163,977398780843909254),(164,100616656707630),(167,14362877975),(168,623994323982949520452337795132),(169,1058448728984174638),(171,20605468108577185647626643623637221408),(173,139104395993293),(175,34760565187400778536714266),(177,1121520016166486049),(178,1080977166776893472),(179,4868357695575536137075507874627616),(180,554659404363947973620892442656),(181,626470506292979724547169566835),(182,1121528813467205789),(184,972895731106496535),(195,37783211994006760236449824),(197,102815948431406),(198,129204361732241),(201,76473708756678421083684979),(202,309521583701641567032568086572),(203,9335137998015013806219),(204,9335137998015013798062),(206,13356005718149585920045),(207,132506185113633),(212,4612122903327518466074),(213,7140235158587364105593138566135835),(216,41210936098284923925831769304081023008),(218,47832447057946),(220,102816552444043),(224,7650861079),(226,1360118426701742121),(229,119859249938454),(232,309521584107537497796823965728),(235,279792282563706816537764642822),(237,72544183262016678439272507),(238,9335038905074483724316),(243,1139532216457232412),(244,11806425149669825126432),(245,37783396267782815871025158),(246,896334482500707629042877595690),(247,1085497266796634158),(248,37783396483983089466794017),(249,544997683829071928),(250,1139543211977171104),(251,97318121644078),(252,12618117935304398200887),(255,1117015865172213880),(256,623994323392626722030972960833),(257,139103052914721),(258,34760011924706101771321366),(260,18136064257743956060880902),(261,139104059564125),(263,1080969475833340048),(264,562985690770808864),(265,916146359275373151250528337970),(266,12765664863547799822362),(267,1053947873639292992),(272,309519468155217192280496799770),(273,9298276038364058362063),(274,307043890381960361028383752230),(275,11437373171306787553299),(278,51510039290496299143034191344147021842),(279,222853085496380382776201019414),(280,932356185755345066),(284,102816485367922),(286,102816619585650),(287,842269347921576050),(288,86446867058562753167286304),(289,819754100241612915),(290,76171182131347190535766170),(296,1058448728715903022),(297,510089328204000906956270469146),(299,284758247968199724199957610522),(307,8892384591956231036974),(308,1008912431752536097),(312,544998782938046543),(315,614090803336724210853124243600),(324,4169446099150908874831),(326,1013430327178698897),(327,2361439976303886696488),(328,9150566958536456036385),(330,9335038907277064642675),(331,5755947167478973161532),(332,8892344070006086434985),(333,8892344074404670046384),(334,75263897281652132657233953),(335,134697892593714),(339,57494912203409125649105994701355614234),(342,1013430325634899995),(344,343041848662285591389266536826464154943514),(345,557139213967972880006074597398),(346,3579060206901903417376),(352,842273747042099354),(355,911161350079068966706133762125),(358,103371201285271682865094678),(359,9150598488137800474784),(361,1747449987975569480),(367,37478951172067865624117276),(373,7870342540319347485069841906655270),(374,16926990832651539952484374),(375,1441187618913452064),(376,1441187618913386528),(377,1441187618644951072),(378,72543851202616101191286928),(384,6369444173129812637842476311650351),(385,5111746610819134821233990375424032),(386,1008911882129981473),(392,3579060206902842753046),(393,871582331249792817666055667744),(396,1540279456911450119),(397,8080218893171848118294),(400,869257953960910881),(401,477898052143236709364678213654),(404,1135030264285593633),(405,117111814414470),(408,58336574236427044149125142),(412,1121520016166494365),(413,14315213868342094233640),(414,120410416431258),(416,1085481322602963049),(417,503677388511116232134092314182000595886124),(418,129205166981166),(419,119850727112726),(420,130302598029450),(422,37480943641114653558652966),(423,139104932602043),(425,1288115259294613526),(429,74962293160178114631311517),(430,3925396716716939097656730598709166489347883040),(432,7464798281412636652810498103435296),(434,827043686533867342118183862342),(436,2170458016069233113461031004463114),(437,1139539913509396685),(439,869294791358636065),(441,139102986346675),(442,995415378242396298),(447,71282305730283684380924220596509884422),(448,9187491979033931481248),(450,594279229014937612811603410977),(452,7121235933950925750294),(454,111832242766699426004688923),(457,7120925130050762973206),(458,93698872256075965349158934),(459,1139543211977146528),(460,53199082463666751790989448),(461,129207314366542),(462,11437499298484901568559),(465,916177787546131378791088799762),(467,1504246261309063238),(469,9335065932173967745138),(475,11437499287489785290799),(479,9335174032310597853400),(482,1080987069696835665),(485,1585329197751664657),(486,1288092169281994778),(487,61479127547103150478876064623542591506),(491,1121528814138679501),(492,76473450488742895968469198),(493,1425552),(494,1013428127551463581),(495,66497819980831275630149747),(496,554663031952743786334015193110),(500,1080987066341130273),(501,123709286916241),(502,132503232192558),(505,12987503236668535349280),(507,123709487816849),(508,9187564030580252598417),(510,72543814286610505391489168),(521,2454453841690544221455374980022290),(522,4206263020606298783766),(524,120410819158130),(526,311),(527,120410684416114),(528,9003029042994028437618),(529,1932094823784398922),(530,981901281160478835),(537,8043483040905179914295),(539,921139219441970303187357696050),(540,2877921784370265456646),(541,579422134970316159343226077299),(542,9335110970919221919951),(543,123154966773807),(544,1085495068377948360),(545,132503701938349),(548,11806425149670160793647),(552,6774564996098088503714114320130071),(555,1540279456911474710),(556,1540279456911376406),(557,1540278906820018198),(558,68010158000122907034509510),(559,1058469622188810455),(561,1139539913039601871),(571,4427619445341766123592),(572,136353267449976),(574,34759015656392787813941270),(576,9298276029017134923869),(577,1121525514932789455),(582,1139547611097399374),(585,1558296054712647754),(586,1135036311667171503),(587,1558296054712582170),(590,96768768680071),(599,2810231492345568855069737275295586036127891482),(615,9335174018015067472072),(616,479133691218048271657400916156215307010077),(617,139104395944141),(618,9298240006267967611082),(623,1013428677307007133),(625,139102516387954),(626,11806461178467179749408),(627,106115020251312),(629,563013731606028348),(630,7140032177226189398194071995605024),(631,12987052816778052313120),(632,9150512907648506642489),(633,856757874586225719177231654945),(636,36574175408367542557081632),(638,75264524615084520771281096),(639,132502560841774),(641,12618090913706902478881),(642,47834259308566),(643,2454411749915450809180565459435546),(644,428),(645,70729023424457031457062934),(646,76170370253886478483144769),(648,12987070831176561827872),(649,132504104468526),(651,284758549830683712087677796358),(653,508942495779250208),(655,563003285842821152),(664,1859699),(678,299610809242050439560963653672),(679,224854087524358),(680,108816532174566936275124262),(682,63779392602162),(684,123315045831708287037014048),(685,8892344073855115559072),(689,824256598410469415),(690,9298240006267967332527),(695,15099944983),(699,72544293987523164351414387),(700,114362498023471),(708,13577366650333038387277),(713,4612231017211802509372),(715,1135012671697158205),(716,1085496717980688557),(718,131955220938864),(720,37783175023969513712836634),(721,563012083009683516),(722,1117024664687558761),(725,1013416030775681158),(730,36574175444400737622622240),(731,1657386792527921232),(732,1657386792527921200),(733,1657386792527724592),(735,12766687180113188610067),(736,1085497817961980074),(738,1085497266461343889),(740,1085496715766096047),(742,4612231017210795745367),(743,563013182924087338),(745,136355549470817),(753,9335174030111171772494),(754,70730462468694406227099762),(755,931005871798868140995419996256),(756,134704335839346),(757,15235178610),(758,14161436786),(759,1099002567986659442),(765,13893189713),(767,130299846287402),(768,50029926727699),(769,614090802119094909275252056096),(770,7121163851618144673814),(771,59485386977855613393712923313938202662),(773,139104664068210),(774,134704470073458),(777,11585118278275161350194),(779,1139547061005746291),(780,106390084357094681826557981),(784,1013423728565158033),(787,136353804632179),(790,963883582840430656),(793,7718395911),(794,1693419988130267192),(796,17531416866987303042629638),(797,70729761325728686972256298),(799,6368961373794592712843636861444142),(802,842271545871089778),(803,36574175444400187866800160),(804,9335174021314005106895),(811,1711436585663037532),(814,106115422855214),(822,11140472878),(823,424),(824,138542827675707),(825,8670956121173276180594),(826,100066967732270),(828,1103499570611110003),(829,1053945129088679983),(830,76469022639588679740751904),(831,53332488683552),(832,96718677764131256539545629),(833,37783396411922745173442592),(834,213856219643910),(835,117661637361798),(836,91816939315270),(837,218254266155014),(838,213308745809960),(840,222652312666118),(841,224851335921670),(842,224853617901608),(843,3449143),(844,13577312604388260847633),(845,53332488618016),(846,3547451),(847,413),(850,71032730817071915745009831),(852,792713258406576209),(854,3383583),(857,3514655),(858,3547423),(859,132503030603822),(861,432),(862,213310893555784),(863,14353179240691906969638),(864,106114953126063),(867,164380478373928),(870,3350827),(872,933974),(873,3481903),(874,3547439),(879,3350835),(882,1085497266797142220),(883,98410049232918),(884,12987070831177367224352),(885,71636529590043332133920904),(886,3547447),(888,117659958247450),(891,309519770349661499355042267168),(894,563016481593065532),(897,136355885244595),(901,3547457),(902,309521583701583010890825310260),(903,1842022277185617926),(905,1013416029835616310),(906,222656742391880),(907,224306009833544),(911,32039633624114613744893962),(915,136902151151792),(916,58830449360938),(917,3481935),(918,3514703),(920,53332421337117),(922,481935743771099215),(927,3449175),(928,1139542662824951925),(929,3514711),(930,48384350666807),(932,3383643),(934,72542633564303475236790304),(935,12987016787981905428497),(936,3514715),(938,37480131907821365445066780),(940,130307833077937),(943,139103322153074),(947,11806479192865622130736),(948,1288077325875019802),(951,981890284365807643),(952,3449191),(953,3481959),(956,282284483509808785101831847968),(959,12618554794363857715222),(960,3416427),(961,96722736381093845670412320),(962,420),(963,63229167231018),(964,11409866798),(966,1139534415279947809),(969,563003285842886688),(972,1135030266030686301),(973,416),(974,4612231017211466883163),(975,3416435),(976,1121528813467689120),(983,32438948806682),(985,2147696662),(986,123709890977992),(988,1080969471202172961),(990,4464630033127280336925),(992,35738154827808),(993,8117553798412569755763),(995,8670983144970533838963),(998,76171477306278364961145032),(1001,109412398879118454434783311),(1005,63229100097574),(1006,8670987648569691291822),(1011,936862529195171882),(1025,7343088965789655503642497999257626),(1032,1139540460647653546),(1037,1139531115805499549),(1040,100067236249654),(1042,1139534413333717165),(1047,9150593984536427307062),(1056,911200039874400415334211002416),(1061,9187491979034602586227),(1065,986406529787338887),(1070,12987052816778924843040),(1085,9298023790046486437952),(1091,50032745381907),(1096,12618117935304398200854),(1100,5132063720829809704225343093735539),(1106,4612194978516896579613),(1107,1346604327673872390),(1109,9298276029016866521177),(1110,13893189833),(1111,196828219367522),(1112,6980124710),(1113,1117015860474355808),(1114,68723839205405),(1117,129206509478033),(1118,3449209),(1119,1008926175781453851),(1120,990912328974418034),(1124,53332220182560),(1125,9335038901779036323954),(1126,63229099819046),(1127,66528239034456),(1128,71032472535644281364340850),(1129,1013430325634900122),(1131,9298244509318241452204),(1132,66528037437488),(1135,9335065914029274144883),(1136,2454411749915450809180565459435543),(1137,1360117327257264170),(1138,11806425149669892284448),(1139,8154433776309922652310),(1140,60149737269758787654810196241998233606),(1141,13960339527),(1142,100067303571590),(1143,1053962173465280683),(1144,9187564039927309738191),(1145,63779392733266),(1146,124523824041332731275378705),(1149,11437526296992653131814),(1150,8265069134929467801622),(1151,1139547061341233267),(1152,9298239943588489093232),(1154,220455571390504),(1155,76473708756678420748140659),(1156,27506272503542194532073478),(1157,1139543212648317130),(1158,842269349062525062),(1159,842273747377537158),(1160,1085491219751624864),(1161,3514721),(1162,9297861653862831218720),(1163,66499000275189672045895722),(1165,53330676514872),(1168,481918149437308975),(1169,102814874558598),(1171,63229099851818),(1173,57494912166266088324436146942078353434),(1174,108816532174566936275386438),(1176,508960090113040416),(1177,8043708236829399711766),(1178,1013431426891784399),(1179,139103322218696),(1180,1139531116141191322),(1181,13356005721448724906026),(1182,1139534414675681425),(1183,995407130629849244),(1184,26391433527334),(1185,106114617548960),(1186,139103053766856),(1187,3416445),(1188,9150593972441799458873),(1189,1053965465825337440),(1190,119857237205085),(1191,824254950284402785),(1192,9335137998013403193519),(1193,132504104665263),(1194,842273747645841542),(1195,1085496717980836020),(1196,3416411),(1197,8892267506062165672111),(1198,4427506839406015512616),(1199,113261912653878),(1200,1139531116678127770),(1202,1441253589946597408),(1203,123159127916640),(1204,436899196801646618),(1205,1013423729370464327),(1208,11806208971389213605905),(1209,1612355194635993126),(1210,1008926173768187931),(1211,70730314890238766813405384),(1213,1013430326641827997),(1214,132505715417264),(1215,12987435648586110173216),(1216,86446866914381592246206496),(1218,842273197957398643),(1219,3449203),(1220,1053962173465280650),(1221,517946946456313882),(1222,4169450603847161864234),(1223,76171477306278362813399208),(1224,76171477306278363417411756),(1225,8634062630277010899082),(1226,2398342472750273396758),(1228,981884780365078567),(1230,11806681854848652394528),(1231,102816753819802),(1232,98967926169768),(1233,13872514559911176052792),(1235,17833685210871661313736710),(1236,1918659564040838266886),(1237,32340684347767820887670790),(1238,70730241089747271422206090),(1239,2039894),(1240,9150639008432972570679),(1241,1630414672786972770),(1242,7707909915617228704051703931387933),(1245,12987070831177165439005),(1247,13651153631026661179442),(1249,1053944579131490442),(1250,32038784983802034270830602),(1251,37481165033591828564869152),(1252,623996742055949712130306867288),(1253,132505379938511),(1254,9298217479472999424154),(1255,1612342547366469679),(1256,109414686451030577359183970),(1257,14020088509751603503133),(1258,129207784136843),(1259,129207314800838),(1260,72846488503903778604712080),(1261,792356587177400500631468638240),(1262,1837521980254511180),(1263,1139543212648317098),(1264,614090803668783618573036429399),(1265,96768433111086),(1266,1139543209829310579),(1268,106394770266998495117058080),(1269,106114953076896),(1271,11806479192865622130720),(1272,2040035),(1273,1859767),(1276,8043744300267545518226),(1277,916151800548483178184443822130),(1278,990912328639144083),(1279,129205166882862),(1281,3481963),(1282,886396503815591451386064765000),(1284,11409891374),(1285,14361747479),(1287,11806425149670160719904),(1288,563003285104230429),(1289,1103481976277581939),(1290,63145794036037720617211347521329856569),(1291,1630366294207971370),(1295,15638061257),(1296,9298086821201158496334),(1297,1013430327178813600),(1298,1085491220020134095),(1299,15975668589031089176608),(1303,50031738748950),(1304,111225787599529898595065903),(1306,9150598488137800417440),(1307,842259450974584878),(1308,1085485721589465289),(1309,11807033199941621514272),(1310,1117025214578426056),(1311,123709622509772),(1312,136904298930380),(1313,121510599196879),(1314,264945465163319868501751300114),(1315,48384350666774),(1316,1085491219147604166),(1318,62126769504273),(1319,842269348861263986),(1320,1117016417008984224),(1321,1121520013012082833),(1322,123709823721632),(1323,48384350740502),(1324,50583642456090),(1327,1058466323519627468),(1328,139104597319899),(1329,100065222246447),(1330,106114953125934),(1332,1013430876196315281),(1334,12986944727088460570656),(1335,560804450630298467830773527373399300587526),(1336,563003285842837578),(1338,1058470170803527726),(1339,8634067138824709456076),(1340,11806479192865420607517),(1342,9335043393282626437235),(1343,517964540790104090),(1344,842274847359058035),(1346,13356005721448725102666),(1347,9298244509318241820880),(1348,10470162465),(1349,12765709902292852490266),(1352,139102986379445),(1353,1139539913509298381),(1354,136902151184556),(1356,3408064),(1357,517946396431958042),(1358,8670987639222433071242),(1360,1053957225595887754),(1361,869291496448458889),(1362,1053947876390813729),(1363,9298240006267967471818),(1365,9298239996916614832160),(1367,8782565635006665274859172003053597),(1368,8338874180054748971122),(1370,842273197487636595),(1371,130307229155533),(1372,1612355194636222534),(1373,103371201177185291808202822),(1376,1630361895557537869),(1377,1058469622188753101),(1378,1558296054712582203),(1379,225331384349031170059056332806),(1380,11812552750),(1381,1396163716999209010),(1382,8080637785666051260531),(1383,7600878292671192629274),(1385,1080983769819512859),(1386,869297543158382706),(1387,563012083009585200),(1388,98416425255046),(1389,1085473625149415596),(1390,34456525915544701768908806),(1391,120410483581133),(1393,9298244509318241714380),(1395,1842040971433844776),(1397,4206335084793312657414),(1399,123708816728209),(1400,544971292731113504),(1401,9298240006267967594703),(1403,12953452601),(1404,123323420671536547729367072),(1405,11408883751),(1406,990912328639324365),(1407,66528104685657),(1409,34759974995184208725999622),(1411,479174403896110729694757194832913682260000),(1412,7464550728467797728579036809797680),(1413,102816485163122),(1414,102816485294194),(1416,9150454355355659272360),(1417,53332488609809),(1418,869293696008650897),(1419,517961789863297079),(1420,32038784929753889262092294),(1423,304927232276735537453013825187724801720352),(1424,544988887064903712),(1426,13872514559911175979064),(1427,309517956997911143298609086504),(1428,13651153631026661310514),(1429,9335174027361318961352),(1430,14630215707),(1431,76171182131347190535807180),(1432,74962256262181963698995232),(1433,36574249231378683204739104),(1434,11142342363015744405542),(1435,9335137998015014060238),(1437,25994783138088232987738118),(1438,139103053611165),(1439,37480832969660159670714408),(1440,1585381974309830688),(1441,132504104468625),(1443,8782565635006407006921444038983686),(1445,1116992767508480032),(1446,130305953980587),(1447,1085496717980950733),(1449,134702188298408),(1450,846853145309220564801958363154),(1451,8634004031248475471914),(1452,120409074057373),(1453,76170591596771825752129568),(1455,9150593986729276547159),(1457,8633913959253377761318),(1458,13208413755560453562406),(1459,1085491220020101280),(1461,562985691509030944),(1462,886435797151788246415526281263),(1464,160950038792278780001248165894),(1465,66528037503032),(1466,886435797373149175300040949807),(1469,1085491220020125856),(1470,111230326070590208595410992),(1472,990463861641951598581708652594),(1474,1540278906820091959),(1477,1139544862318362829),(1478,1540294300318351379),(1479,282276625491981290012196331552),(1480,132505379938449),(1481,1058470171138973835),(1482,11585037196439035723821),(1483,15200626076826045120544),(1485,139104932823221),(1486,14943150779229098213398),(1487,479136349937740878711208204686630452281350),(1488,17531343052985563827470346),(1489,343),(1490,196828218310694),(1491,11806461178465904492561),(1492,842273747646120104),(1494,34759827340155829298143258),(1495,13873563898624420364361),(1496,9150666047630171045977),(1497,517963990832963606),(1499,500184299868538469886584078382),(1500,100063208800282),(1501,123709554925713),(1502,33851841631294956146851856),(1503,921139219441970303187357958226),(1506,1139547609688015048),(1507,9150449852302700060736),(1509,9335169523761758757043),(1513,1612355193629237289),(1514,321),(1515,120409073868934),(1516,287),(1517,106115221397649),(1518,554659403994693326676949655584),(1522,9298244509318241714379),(1523,76171182131347190535807123),(1526,767558188647140692636528164874),(1527,508960090112991264),(1528,1139543211104600221),(1529,12618090910408099094583),(1531,1080992561147805795),(1532,114363102470279),(1533,12618090910408166268950),(1534,12987016787981905813536),(1536,896344759624742151614636867626),(1537,37481165033591828564860960),(1538,47834259308599),(1539,106114751733806),(1540,13651108587332195508274),(1541,871582331471045670604538036256),(1542,1139547610023592096),(1543,1013431426891251745),(1544,132504104632497),(1545,1013428677307007121),(1546,8855365002463449587776),(1547,139104932995265),(1548,67707520608741792905568396),(1549,5030488229360820918221381906645024),(1550,9150512881254523412567),(1551,1085497266461548689),(1552,136905037275306),(1553,871584749913088770774127009824),(1554,614080523592990807284137590806),(1555,5030592241107100120202929118642198),(1558,11806479223652350337056),(1559,114859759342597481028821024),(1563,1819489987075645487),(1564,120409073991837),(1565,38883610500587131393532508961075625990),(1568,106114885968032),(1569,120411087610010),(1570,15100985367),(1574,71032730812578761746538634),(1575,1013430876330262673),(1579,792357796324581029851909455904),(1580,12550750355),(1581,132505983983792),(1582,118211460325511),(1586,990912328974688403),(1587,37782510923164063612985376),(1589,130304208887976),(1591,6125438744705404038538038238920710),(1592,102816082509963),(1593,11437499287489785298999),(1594,8080110801832988901398),(1596,11437499272096421175334),(1597,132504104665261),(1598,76472638732920062094139546),(1599,17833574512392270791196678),(1601,132505044328583),(1602,1013430876330524705),(1603,128107064975561),(1604,1135039612953682121),(1606,11585118260682304167978),(1610,1013431426153570464),(1613,128107467563142),(1614,119311374540934),(1615,1666395641519890482),(1617,129207784546474),(1618,13825605679),(1621,76170370280882236046180384),(1622,1008906378531954727),(1623,15704416355),(1624,1540279456911474743),(1625,123158188392481),(1628,927843788289327131),(1633,623989789920938291659305222299),(1634,562985691509047338),(1635,113262583087151),(1637,17531121683048928624328710),(1643,123158188490785),(1644,120410080764051),(1646,842274846889312426),(1649,1139539913509134509),(1650,1139539913509036205),(1651,102816753819818),(1652,1135026963334570077),(1656,1139547610023583904),(1660,129205167022126),(1662,123155772473377),(1665,12618500788002036047954),(1666,3506368),(1667,1139544862251368620),(1669,76473413397078220452782240),(1671,1121502421430042769),(1672,123705796304985),(1673,96768768532615),(1675,139104060317896),(1677,14832836815),(1679,106390084321065885076029457),(1682,139104932954293),(1685,139104597450987),(1686,1062978719843836079),(1687,12765628834750780792858),(1690,13355929156955920621615),(1691,8302021240799134081227),(1694,1008919579114192929),(1695,136354474958935),(1696,1058470171944280203),(1697,136354475982937),(1698,9298212975317508284491),(1706,1053962173465305226),(1707,9298280541963685331113),(1708,8855364996965891448886),(1712,113261911916591),(1718,1085497266998477000),(1719,1080994218401956011),(1720,2877899250978227568646),(1724,1135030261869674529),(1726,1013416031379906705),(1728,1139531116342124698),(1729,1612351895698735142),(1730,129207314800794),(1732,856730678146176996341057290266),(1734,819734300173066256),(1735,130305752514731),(1739,11812593703),(1742,70730204191756077151371398),(1743,8634040110627459268779),(1746,16107118697),(1747,129207314800841),(1748,138548129792079),(1749,9298240006267967209642),(1751,15033565217),(1752,129206979256459),(1754,9298122849998177460310),(1755,1008926176184057889),(1757,15033958433),(1758,132504104591520),(1760,9298240005718076661856),(1762,981870486714064929),(1763,139104060448987),(1766,842273747176341672),(1768,18438258805648117498970122),(1769,9150404784419448447030),(1770,136902151102633),(1771,981896331747737756),(1772,1013429227063165089),(1775,990912328102273181),(1778,1121528813467697312),(1780,111228296568403003400085584),(1783,120410617364555),(1784,11437499272096421175318),(1785,132503030833198),(1786,118211460325577),(1788,9187564022332506079392),(1789,1761394),(1791,927841584031326247),(1793,13825851536),(1794,544988887400448032),(1795,8265123242997524987979),(1797,8633913992795529773191),(1798,8634058125025498710151),(1800,14362787863),(1804,1085495067438088337),(1805,1396163716999208998),(1807,1499200),(1809,123159127523375),(1811,132502896558225),(1812,106114617442449),(1815,747805852612901954708832616486),(1817,1837537373954220104),(1818,11544100917),(1820,309521279994284988099239247912),(1822,102816619405459),(1824,1139543211574362293),(1827,2454461274770835405505767825530886),(1828,132504104665134),(1829,213858971246598),(1830,1085496717913841871),(1832,544755279328478220417351524496),(1833,123709756661965),(1834,213858702778378),(1836,1693419988130340920),(1837,1085491219214500000),(1838,1085495067438227601),(1839,1396146124410372123),(1840,2029376059480614297610),(1841,2176950012070290743302),(1842,8892344067806324850833),(1844,136902151151776),(1846,12886081569),(1848,1121520016233693344),(1852,27179474962),(1853,960732746783178471124440047654),(1857,1013430876330533009),(1859,1085495068646301872),(1860,9334966834837874622625),(1862,626470203065400640909358751910),(1867,139104396083376),(1871,114363102445643),(1874,886401340035432769567691440166),(1883,9298276025712023183453),(1885,11812519982),(1887,1139531664017686696),(1892,1121528812259319953),(1897,508942496047685664),(1898,12886179873),(1899,131951059927087),(1902,9150404794861318774800),(1904,1053944575104409658),(1905,981897980947316763),(1906,1080983767806246939),(1908,1837521980522823709),(1911,14629969947),(1915,981902378725490711),(1916,27506161791550352840015878),(1919,119857237680263),(1926,19647073944799953952104458),(1928,1053939631262097546),(1934,1080963973643624487),(1936,15089729417609965043752),(1938,1121502421832769696),(1940,471003302292031396619141248257605373231130),(1948,34456525938062699905761286),(1949,13208386729564038422575),(1950,1139543212648112304),(1953,1117015865776078881),(1954,1139544862251368629),(1955,102264245706810),(1957,1135035757280256099),(1958,837755302261776400),(1959,9150666030035837517881),(1963,10469777441),(1965,1117012566838542363),(1969,1499250),(1971,9298086840441269624910),(1972,9298239962829606887517),(1973,1687599),(1974,105562780590144),(1975,1121502421430018193),(1979,9298240005716868702286),(1980,113262583742528),(1981,120410416431131),(1982,132504104444049),(1985,9298140911124588765262),(1987,1135026965348057115),(1989,86446239720610822038487062),(1990,76171181775491893016797263),(1991,131955220676655),(1992,138546317598781),(1994,1058470170803527819),(1999,14905478146905801613352),(2000,123158255755297),(2002,119859250954267),(2004,106114617417873),(2007,138548129792047),(2009,1135012669683630113),(2013,132502896582791),(2017,1085468127255675049),(2020,15032918049),(2024,132505379922118),(2026,132504104607790),(2027,2039922),(2028,11811536935),(2029,1540278906820091926),(2031,119856431841327),(2034,8670987648018593054766),(2036,1013430325232271517),(2042,74962145586225525290541256),(2044,1581110),(2045,111230326070575913064988720),(2048,12765664862997775466522),(2049,7261716727096987752094959770746959),(2051,1117021358502338659),(2052,132503030800430),(2057,1139543211977138383),(2059,136352395329696),(2062,15637749806),(2063,129205167063086),(2065,70730204092622452745166912),(2071,196819158507561),(2073,1053942376081154102),(2076,11142315338119982219311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546415 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10dc170837f0745 0x95437f87a30e6e 0x60c2ee8e550002 0x8a454d852b0346) (w 0x1da43c289871316 0x29c05085090d66 0x1fe46fd80018f66 0x40432681070ed2)) (q (w 0xb8c7fc85090d66 0x4060ed87fd0ffe 0xa72083c0ab0c09 0x20140c1c26905c6) (w 0x1fe4134827f03e6 0x4043fe88010046 0xffc14f410183b6 0x3e4448b41db8cca))) (q (q (w 0x5d415781650956 0x36ac35d869d0452 0x2ec122836d01ea 0x33c3fd81010a62) (w 0x5920f9c0b50fe2 0x19cc46082558956 0x2ac6c28c2684d3 0x9a67eb82690ff2)) (q (w 0x14b423a84731409 0x2242a7876d0ab2 0x150c2c487850ee2 0x25ca044c69f0f2a) (w 0x1e143b881450022 0x2244ee8558853b 0x150c2c4829d0a9e 0x9a45698f871eb6)))) (q (q (q (w 0x1e5406780bb0ac2 0x4040f98fd70d3e 0x22605a87f1016a 0x7ce1e382c70d35) (w 0x39645b984310d7a 0x1c7418f897304d6 0x20141b08e550a9e 0x1d6c32680cb014e)) (q (w 0x1dc434f87b10f2a 0xf14062426b8f0a 0x4e46c281cf03f6 0x9ac6f8827504fe) (w 0x2ec3c286970ac2 0xc3419788010452 0x2ec3fc861d12c2 0x404298808906d6))) (q (q (w 0x1bbc123829284d7 0x5640e78e4b0d82 0x2b2c18d8139001e 0x8a413580ab006a) (w 0x9ae3c2869705c6 0x3ea4253836d12bd 0x2d4135880909ae 0x40404480c10176)) (q (w 0x306a135c0cf0ff6 0xa7e41b8293905e 0x9a45698c031eb5 0x37ec7eb87f9053e) (w 0x2d4044864d04d6 0x22606780bb0202 0x1a3413f813f18f1 0x17416882f71c96))))) (q (q (q (q (w 0x323415781fb0242 0xdb40ba896710ce 0x2ec44a82451b56 0x20cc11480c1102a) (w 0x76c0ee4245816a 0x14c4114824503ce 0x30441980bb01ea 0x1aec34e87850d2e)) (q (w 0x361443341db816a 0x37ec3fc80ab082a 0x22441988bf03b6 0x33c05d8101016a) (w 0x2840178b188113 0x76e006898b1536 0x6ec04487b30fe2 0x2ee405a81010ac2))) (q (q (w 0x1eca044c089016a 0x37fc13a41dd8382 0x1f747b541e780c2 0x14c404487ef0202) (w 0x9a609d868c848b 0x2e5c39883631e51 0x31fa135c8a11112 0x93c30e826b0276)) (q (w 0x1a2c63c86ff0e46 0x5dc0e181bf0d0a 0x28405380550ff2 0x1ecc3b4898b1536) (w 0x8a41228b2d00c2 0x1fbc080856105c6 0x14243a886b30d3e 0x4ee04487850d2e)))) (q (q (q (w 0x21ac15581d711c5 0x18402d8d8503ce 0x1a5c05d80cb0382 0xf3435d86d50f0a) (w 0xf32122c5090d66 0x2d409d8245165a 0x142435987ef0202 0x2fba044c7fd0112)) (q (w 0x2247fc413b88ea 0x91619087ee8113 0x222135c1050111 0xe5214fc0b506de) (w 0x1fe2150c7850d2e 0x31ba154c02303e2 0x40bc10489a7034e 0x9cc113821d15d6))) (q (q (w 0x16c02a814104ea 0x9ac7d087ef0557 0x1a5c3b886d5053e 0x4042b087850d76) (w 0x1fc401187f90156 0xcb2044c089016a 0x369c4eb830d11a2 0x33c11483ce8203)) (q (w 0x365c13a426b818e 0x1a5c4c3826b053f 0x1ffc11481fd0f0a 0x5d43d7426b8112) (w 0x7f4114826b039a 0x254a0e6cff90112 0x73c09c827304fe 0x7040fe87850d2e)))))) (q (q (q (q (q (w 0x7367fc8089039a 0xe720e7c3e712b5 0x1fa2135c7850d2e 0x37ec3fc831b1fae) (w 0x1acc0e08f8b009e 0xb1e3f7826b0a12 0x5743fc831b0675 0x37ec10e82731c96)) (q (w 0x3b8c0f38dff2072 0x1e1434b80b505c6 0x16c03086bb0daa 0x1f9a0aec26b0382) (w 0x5741f385c50afa 0xb1c1e6820d02fe 0x1fbc28486b304d6 0x2243ff81cd1ff2))) (q (q (w 0x363c1f984a682bb 0x9fc63c81390392 0x25c4e689d912a6 0x1fe43fd81fd169e) (w 0x2ec0ae80890156 0x1a5c34f875b019e 0xa7a0e4c5310f0a 0xaa0e6c7850d2e)) (q (w 0x72404b82291f52 0x7f40ae8229039a 0x2d7c464402b8112 0x309c4ad8d85076a) (w 0x7047eb8dfb0ff2 0x7f40ae80b50056 0xae06780bb0112 0x5742b081db0645)))) (q (q (q (w 0xac04481fd0376 0xae7fc802b03ba 0x79c13a87dd1331 0x1a5c08481c98fde) (w 0x8a429880cf0f0a 0x83413487e883bb 0x31e413f824f05f2 0x5dc0278e550386)) (q (w 0x2a6c4c5869702fa 0x1fe430e82290f0a 0x1fbc05a81dd0156 0x1ecc044815d0056) (w 0xac0ae80b503ba 0x1f7c1a0853a82fb 0xe6a0eecee31332 0x13c57581dd00c2))) (q (q (w 0x2d43c2877100b6 0x31c05d80610ac2 0x5f43f780cf0196 0x1ecc044815d0056) (w 0x2d43f8817d0382 0x7f41c4402b8ffa 0x8c3fc80ab021a 0x8a412280b50fe2)) (q (w 0x22401580b50fe2 0x5f60868dbc82bb 0x1ffc0be83310fdd 0x1fe4055810d0112) (w 0xac05a87f10046 0x350c52b87f68383 0x7f40c18daf039e 0x1fc401187f90156))))) (q (q (q (q (w 0x41401541dd816a 0x1dc436a82aa820b 0x2ac3c286bb0d2e 0x2d43f880230ff2) (w 0x15840ee87ef020a 0xac044815d0382 0x1d3c19a8ee88057 0x1a4c06a8b631b06)) (q (w 0x270c11581391ae2 0x1d6c244803b0a16 0x6ec3c287710d3e 0x211c3198ee10066) (w 0xac3f94033873e 0x29c0508b3a8057 0x173c1a640898156 0x9d402d851681ab))) (q (q (w 0x2962082c7850d2e 0x12c405c83571212 0x1a7c3ca857f1516 0x3520aec5090ea2) (w 0x151c115821f148a 0x5045b6827516c6 0x1dc434b88471052 0x3ce413940d58f0a)) (q (w 0xb40a0805b04ea 0x1a7c3ca81f28383 0x1bb40e0810a83bb 0x15bc01541c18d6a) (w 0x10f455b8b2e83cf 0x189a0f9c36d0ae6 0xdb40f9884b08be 0x7ce298802b016a)))) (q (q (q (w 0x2d410ec1e70fe1 0x9140f981ca848b 0x9a60f387b283e7 0x402135cff9165a) (w 0xac0f98dfb1ca6 0x4040a783468203 0x4060f987f31bf6 0x49440780510fa1)) (q (w 0x37c40fd827f05f6 0x1e1434b8229039a 0x1fbc3f887b30182 0x53e01580b50566) (w 0x1fe44698415101d 0x1ecc05d80c11bf6 0x3060a7802b0912 0x1fcc0808245068e))) (q (q (w 0x53e389882c8203 0x2d4708856f0ab6 0x14c45a787f30182 0x7ce01581011c9a) (w 0x122441f84150da1 0x91401581011c9a 0x393412280c103e6 0x1eca060c1010056)) (q (w 0x9ac3f94101848a 0x1eca060c0c103e7 0xfd4732426b8ade 0x43430287f2853f) (w 0x1fc401187f90156 0x297a155c0b50182 0x3942163ca231ca6 0x137c17d8a511a36))))))) (q (q (q (q (q (q (w 0x2a24165c023021a 0x18847eb82a10d82 0x1fc43fc80ab01ea 0xb460868023016a) (w 0x304c23388eb08b1 0x1fe4055810d07ca 0xb8605a87f10046 0x75c8178c6f0411)) (q (w 0x9cc13a8aeb0492 0x13c76b8d8d044e 0x1fec067805500b6 0x1dc416887ef05c2) (w 0x1e143a186d50dda 0x2ac2b085090d76 0xb1c05a87f10ff2 0xaac3f9810d0046))) (q (q (w 0x148a0ebc02b0182 0x75c104c3e3192a 0x75e060810d0056 0xb1e3fb846714ad) (w 0x1fe4055802b051a 0xa3605a80230fe2 0xb460868c0f0a41 0x115c1ff8ac30709)) (q (w 0xac14682d108ce 0x1fc43fc80ab021a 0x8c0eb85090e86 0x3292168c0b50182) (w 0x5f4060428d851a 0x1fbc14f8ca482fb 0xac168817d82fa 0xb460eb80c1021a)))) (q (q (q (w 0xb86060810d1c51 0x17452c8ac71589 0x33c2df832f0956 0x1fec3fb827705ea) (w 0x8c3fc810d14a2 0x9de28487510e86 0xac7eb82e10fe6 0x75c16882ab0182)) (q (w 0xb1e1638bba8557 0x1fba168c1d71ed5 0x75c0be82d10556 0x306060810d0056) (w 0x11143d980bb01f5 0x148c29080eb03ce 0xac07dc125099a 0x1f5c1fb87f882fb))) (q (q (w 0x20fc0f3805114ae 0x1334290846702fa 0x2d4414802b024a 0xecc2c189b282fb) (w 0x2d8c817830f025e 0x1343488add1dc2 0x9fc1248d7d0fae 0x2fc4e1813904e6)) (q (w 0x79c28587b300fe 0x1dc435d86ed0076 0xac3cd87810f0a 0x30442380b51052) (w 0x16ac4a18e0a809b 0x1443eb812703f6 0x5f4405804d107e 0x13601580c11092))))) (q (q (q (q (w 0x1fc40f382ad0f65 0x188205fc0b50056 0x79c1a9417d824e 0x2d43f885090d66) (w 0xda026c0bf009a 0x2a240758943088a 0x288c7298c0f0a46 0xbd205fc10d02fa)) (q (w 0x32c41ff8e2915fa 0x1d0c290852308ce 0x38a4544417d8a12 0x1fc405f817d099a) (w 0x13408680230ff2 0x1fc2026c0b50056 0x2fe05a802b01f6 0x87401586210081))) (q (q (w 0x298a07dc0bf016a 0x3ec093804103ce 0x1fbc05a802b017e 0xe4c3ff40fb809a) (w 0x1fe405580c10fe6 0x3ec05a87f10046 0xaca07dc04d0fde 0x1343f7802b03ce)) (q (w 0xa3405a87f101f6 0x13602687ef01f6 0x3a0c264806f0f69 0x10409383e51826) (w 0x10605f803b0056 0x148c51a834b150d 0x1c451187a103ea 0x7f44ad406f87c6)))) (q (q (q (w 0x1c601583e3016a 0x49c02081e71041 0x13403887ef00de 0x2a2401580b50182) (w 0xf8c4bd806f024e 0x106015804d0182 0x29545b380dd0bc9 0x13409284cd16f6)) (q (w 0x1be06080410056 0x1345a18dbd1c05 0x1447a640718082 0x53a05fc7b31972) (w 0x1c409380bf0ade 0x1bc01580b50082 0x4345a18a888083 0x106026806f0082))) (q (q (w 0x13609283e5059d 0x2624477800311d9 0xc3c02683db016a 0xf7423387f90e8a) (w 0x1fc4092833909be 0x304020802b016a 0x1347d28100809b 0x125c3fd406f8082)) (q (w 0x1d1418783ad06a2 0x304c74184670956 0x1047d2810d07ca 0x14243a887f90fe2) (w 0x2a2401580b50046 0x72a026c04d00de 0x2d402083f71c22 0x3d1c771406f8056)))))) (q (q (q (q (q (w 0x1bc122810b1266 0x1424359804d0082 0x2ac02682c680df 0x1fc403780230ff2) (w 0x3f5a038c02b016a 0x1c43f98277020e 0x49403780230ff2 0x10401580b50fe2)) (q (w 0x3e94134406f809a 0x2d43f8804100de 0x2fe71487ee80e3 0x434026c04d1ed6) (w 0x1bc0388a8900e2 0x1c60928b4280df 0x4940b683dd06b5 0x1fbc0fe82a08183))) (q (q (w 0x1c406080dd994a 0x2d43f881250ade 0x9aa038c06f0056 0xac02080711f4a) (w 0x82405a804d12be 0x372026c02b00de 0x1fe43f880ab1686 0x2d4104804d0046)) (q (w 0x7ca015c06f0056 0xae015810d0082 0x273a020c4ab0d35 0x24c4451404d844a) (w 0x3e0c240846f0626 0x288464f406f9846 0x13469a407190de 0x11cc0ee86bc809b)))) (q (q (q (w 0x201a060c13b138e 0x24543fb40dd9422 0xffc6f7872881f7 0x4063c289870bc2) (w 0x39431341078a56 0x5f60fd87ee829f 0x72e51184850701 0x75e1f183d71ce1)) (q (w 0x13f428e8553150d 0x1fba0eec3e311e2 0x52c3f7414d829a 0x66e0dd819a8297) (w 0x1fba0c8c1910fdd 0x6ec54e41c7838e 0x7ce63887ee83cf 0x1fba0facd0b0fdd))) (q (q (w 0x37543f741fb989a 0x82668987ee83fb 0x1fba10ec49d0fdd 0x1e43f7422599ba) (w 0x9160dd87dc80f3 0x1fba134cfc30fdd 0x6ec0cc426b921e 0x9de6a087ee8333)) (q (w 0x367a146ca4f0fdd 0x17243f742a18376 0xab669687ee8557 0x1fba159cce50fdd) (w 0x25443f742d19726 0xbd60dd8f1085c3 0x1fba17bcfbb0fdd 0x6ec44c43139d1a))))) (q (q (q (q (w 0x6e60dc87ee862b 0x1fba190c5650fdd 0x237c3f74323892a 0x5ae0dd816a8663) (w 0x1fba19dc5c10fdd 0x253c3f7434192b6 0xd2e48687ee868f 0x1fba1a9c4430fdd)) (q (w 0x8fc3f7435b87f2 0xd8e51387ee847f 0x1fba1b5c6a50fdd 0x389c3f7436f8a16) (w 0x8601087ee86ff 0x1fba012c1bb0049 0xcc3f740f581ea 0x73e0e787ee8067))) (q (q (w 0x7220e6c1cd0fdd 0xa43f741bb8376 0x72611887ee8053 0x1fba0c6c18d0fdd) (w 0x3c943f741838306 0xe0601187f88463 0x1fd21c2c02b0025 0x1dc435f43878056)) (q (w 0x3062a187850182 0x1621c4c02b1b75 0x36143b74059844e 0xe4e01587690176) (w 0x1da456581450871 0x1bb435a8849149a 0x1bb470d8c730d76 0x2e7a0a2c39f0d76)))) (q (q (q (w 0x32420485050022 0x36141f0884308da 0x1da405580bb005a 0x1a7c3ad88451092) (w 0x1fe41cf86bb0d6a 0x27742c686988023 0x22fc1f08e6315a6 0x3c6c2854f1ae2)) (q (w 0xd405d802d018e 0x1fe41cf87690156 0x51414282810022 0x1e541c3861d0ff2) (w 0x1aec37686b50d3e 0x461c28fd7070a 0x2c7a063c61d0709 0x31c3fc802b01de))) (q (q (w 0x441c3856104ca 0xac6dd83851fae 0x50402d8c6e8023 0x1aec36a8843110e) (w 0x89c0568c6e81df 0xa940a2c14104ea 0x77c7698b3501de 0x50435d86ed0daa)) (q (w 0x386c14282811002 0x79c1a883930282 0x187412287f91b62 0x1aec37686b513e2) (w 0x2712077c3850022 0x5120f3c8e3005e 0x146c12781e70452 0x1c140ef8ed303d2)))))))) (q (q (q (q (q (q (q (w 0x1aec37686d50d3e 0x9d422889ae828b 0x8a40a0893117fa 0x215c42d8851182a) (w 0x1a7c3ad802b107a 0x142439686bb0dda 0x18740a287f8854b 0x3f5c40082a5028b)) (q (w 0xe14008856101de 0x68c45381888023 0x9bc139802f001a 0x11240a088e318f2) (w 0xe2400840ef83be 0x21ac02c8c788023 0x3c73140599e3a 0xb140c4c0350ed2))) (q (q (w 0x2c5c140863f0f82 0x1aec34e86ed0d6a 0x1c142b081e9054b 0xa1415242c58d3e) (w 0xb1440042a5962e 0xe1c06387f90fe6 0x166c520878c818f 0xc5c1d383510ae6)) (q (w 0x33c41c0802b107e 0xb160868c0d076a 0x29047368aef1da9 0xac06383938f1a) (w 0xe147eb8011070a 0x7a414081e6872b 0x21243a681df1da6 0x1a7c382802b107a)))) (q (q (q (w 0x20020f3c6bb0daa 0x158401587f5028a 0x420a2c385072a 0xe14284872d058a) (w 0x1a12162c1450a62 0xe6e1138275001a 0xabc0bb868d0282 0xb9c14282810162)) (q (w 0x3be114838101de 0xb1467887f500b2 0xac0a2810d0702 0x1c14008856104ca) (w 0x1a7437686d50d3e 0x3f5c1c283950d76 0x392c0ed4011870a 0x69c16180a70d1a))) (q (q (w 0x16648d80d1132a 0x331a0a2c6f7100d 0x19440041778056 0x79c008802b0fea) (w 0x1682063c0c70ac2 0xca41c08db7019e 0xabe1c480c683cf 0x43476a8a531cd9)) (q (w 0x3e1c0ed87b28587 0x294c3eb41db8dee 0x4460868111022a 0xb161c08f871759) (w 0x133426383eb021d 0x1f1c5208e710a42 0x43e011810d0056 0x10cc52980cf0a19))))) (q (q (q (q (w 0x43c16282c91316 0xabc00888010222 0x460868387070a 0x89c05680b10d09) (w 0x31a087ce7b04ea 0x9043fc40118022 0x1ad408d881f01b2 0x3f5c1c240c78d76)) (q (w 0x178a008c01101b3 0x31a088c39f1526 0x1bdc1cf8b4f0bc6 0x14c4088856103b6) (w 0xbaa063c3850022 0x28bc0a080551caa 0x398413a411b9116 0x7540ec82810162))) (q (q (w 0x2dac4f782c90282 0x8a406382450236 0x1b5434f87050fe6 0xe1c35d869d0dda) (w 0xe1400885310222 0x73a06cc0d9018f 0x36ec06c41118d6e 0x108c28440d98056)) (q (w 0x31c08681d68237 0x3f5c1c2801101b2 0x2dc41e40c7870a 0x34aa05bc02b108a) (w 0x3cf480489a10c22 0x2d3c2ca89df1656 0x2144633886081b3 0xad444a41cf90ae)))) (q (q (q (w 0x1fe40e786f710e2 0x14c42b080d90c3a 0x31c1c2802b016e 0x73e0158dbb0022) (w 0x1dbc43084b104a5 0x75e015885710aa 0x2cdc2b080b703b6 0x31c0088531039e)) (q (w 0x7640f3830483b3 0x4401581cf166e 0xe147eb8531018e 0x5de0638177039f) (w 0x6ea0ecc39b1cf5 0x122430e87f90156 0x9941c286bb0dda 0x2dc1148177027a))) (q (q (w 0x4429880c70056 0xedc41e40b7839e 0xe0435d86ed0056 0x3f5c05b81cf1f92) (w 0x36459b40b7870a 0xe142b087f3028a 0xe1c0088531018e 0x2c40de81d881b3)) (q (w 0xb245b58cc513de 0xe1c30e87f9100e 0x1bb434e87f30452 0x1a7c35d87050daa) (w 0xe1429880d90332 0x2c61c28fd70022 0x2cdc3f985970865 0x43406385310f42)))))) (q (q (q (q (q (w 0xe1400880b70162 0x2c4086816d0056 0x3f5c0088385016e 0xc043b34011870a) (w 0xb2438586ed0d3a 0x2de0ef85b88163 0xac41e81691089 0xd92063c02b060a)) (q (w 0x36639287170666 0x1da20a2c0ab06dd 0x212442280ab0066 0x1fe400886bb0d6a) (w 0x133a019c3850c3a 0x440a241698612 0xec0198229028b 0xce1c2861d0ff2))) (q (q (w 0x1c566803f0f11 0xd40a280bb0272 0xcc06382290ed2 0x1bb435a861d0ff2) (w 0x285a019c3850d76 0x1a1c5b8835102f6 0x1da401a80cb001e 0x1e0435d86ed0d6a)) (q (w 0x10da007c7f90f36 0x1e8c5b8852b033a 0x2b2c72580cb0502 0x1aec37686b50ed2) (w 0x261c114879b0f02 0x1a7c38281e90f0a 0x9c000403f8606 0xac42b8859042e)))) (q (q (q (w 0x95a000c64d0022 0x9e02c8883019e 0x14ac0ab8b2d02bd 0x1c140f4864d0c52) (w 0x7a401380598d3e 0x9e008869f0e0a 0x2b4c07882e51315 0x1e6c3c0889702ce)) (q (w 0x16444640cf8022 0x4400080cf004e 0xcc1c286290c9a 0xac410940278fe6) (w 0xac42d876f10b2 0x8a40088785130e 0x3c005803e819f 0x8040f4861d0ff2))) (q (q (w 0x1c1413280cf0606 0xe1431480110d3e 0x3e01387f30066 0x31c015813d0001) (w 0x409e81d68003 0x60158033001e 0x2fb44ae80cb08f9 0x2ac01a8acb02b2)) (q (w 0x8a41c086bb0dda 0x1e042f9819d0bf2 0x178420685dd0f36 0x8a43c289870a56) (w 0x36ec000400f8702 0xd8443440018056 0x1d6c44688971136 0x262013c69f0f2a))))) (q (q (q (q (w 0x261c3cd87810ee2 0xa944d740338f0a 0x47201ac02b0026 0x1e144c384cb195e) (w 0x1fcc11480010022 0x40c0c487f8807f 0x1ad4403819d0bf2 0x1e6c3c086bb0dda)) (q (w 0x8a43c289870bba 0x1a7c382802b03d2 0xc0c00088010a56 0x4401f8099870e) (w 0x1874505403f8fe6 0x4c60489ae818f 0x261c015885510b2 0xd4065c0110f0a))) (q (q (w 0xd601f87f30452 0xe1431480590065 0x4432680cb006a 0x2643f98229007e) (w 0x1ffa019c7f30022 0x139440240358022 0x216201fc69f0e0a 0x216c42888550fa6)) (q (w 0xe4c009405990c2 0xcc00080138056 0x45452987e28133 0x201a065c10d154a) (w 0xe143fa80cb001e 0xcc04c87f30002 0x2e02000c02b0022 0x18cc4d589050456)))) (q (q (q (w 0x283c1408b350346 0x1d340a085430a8e 0x2db4423883d1092 0x1c14132802b1dc2) (w 0x1dc435d86d50d3e 0x40088785130e 0x40e42d88d34801f 0x216c42c821716ea)) (q (w 0xb9463c403384ca 0x8a449081412072 0x3c01980350133 0x1aec37686d50056) (w 0x1e6c3c087850ee2 0x3e32680010022 0x1b5401580331079 0x1e043c287710d76))) (q (q (w 0xce00080110f36 0x1784067c24d11e5 0x29459a84531356 0x5044e78547015a) (w 0x2db4423884901aa 0x1aec36a82651dc2 0x443c289870ee2 0x225a052c0330002)) (q (w 0x1b5434f870501de 0x4435d869d0dda 0xe0405280330002 0xe040528099001e) (w 0x1aec37686d5001e 0x20fa007c0330002 0xd441d283b5075a 0x273c5428a31061e))))))) (q (q (q (q (q (q (w 0x3b844238849109e 0x1e143b8869f0f2a 0x4008879b0f02 0x225a052c00f0066) (w 0xcc000801100ca 0xe02032c0a5001e 0x2c41648141021e 0x8a404c889d00ca)) (q (w 0x4019800f014a 0x1aec36a86ed0d3a 0xa545e240018022 0x45452987ea801f) (w 0x3f5a019c10d1f66 0x19b2000c3850002 0x11bc33e40658272 0x5e40ea88e2814b))) (q (q (w 0x2c65ca8342815b 0x31e406ac06501a1 0x2c2077c6bb0dda 0x1aec34e852b0092) (w 0x8a43cd87810ee2 0x1261428785130e 0xe14314864d0b5a 0xe1c01a80ef0002)) (q (w 0xd61c28fd70fe6 0x85c0bf81410099 0x1e6c3c0877110b2 0x2643ff404d8f0a) (w 0x26635d86ed0daa 0x1934008802b009a 0xe147eb80350fe6 0x1360568342806b)))) (q (q (q (w 0xd400983890069 0xc1c2208b8a8027 0x1fd4338803e806b 0xfe009802b0fe6) (w 0x15f432a8b410b95 0x74c56481750f0e 0x1d6c38282ef01a2 0x5d456440b18d3e)) (q (w 0x1245b58cc503a6 0x1c144f780f08093 0x1243cd87810d3e 0x1fcc11483870606) (w 0x4400980010b5a 0x181a024c03f0c52 0x1c1417780d105ae 0x3be3c287710d3e))) (q (q (w 0xa04078c2851d49 0x213c0a080ad01de 0xac423883d1dc2 0x1aec36a80010b5a) (w 0x4400987850ee2 0x26604c87f48207 0xfc31480490206 0xfe1c480110056)) (q (w 0x184c52987a11b89 0xac1c280331cda 0x1aec34e803f0002 0x12408683870026) (w 0x1fca000c7f30452 0x4008802b0132 0xc3c5d28be48003 0x464e58fd1075e))))) (q (q (q (q (w 0x61c280011fad 0x4e1fa86b71cb5 0x3a000c0010fe1 0xc2c0b4400f928a) (w 0x430f83848057 0xfe6ce89888003 0x12628d85631669 0x39e431c87ab086d)) (q (w 0xeba04cc05b00aa 0xc5c3fb410397ca 0x4c736410f8efe 0x4561e18b208027) (w 0x47644d88690fc6 0x4f628487430599 0x220a2c2a30001 0x33e4298827718b2))) (q (q (w 0x29f415c41578002 0x55c00282bd093e 0x14c467c857b0642 0x127c53e41578002) (w 0x46fd806a82b3 0x4dc6038ac882bf 0x467c865d161a 0x215a0b3c1570fea)) (q (w 0x59e0b380b50ba6 0x1a7c38280e90f05 0x30e466b800105c6 0x40b382e319f2) (w 0x467c82b882cf 0x33e41b681c882d3 0x7dc1e2416d8002 0x5a43ca8ba90b76)))) (q (q (q (w 0x40e988010d3e 0xacc2be89e306da 0xab41b583210af6 0x40b38cf90a62) (w 0x5b20b3c1671ec6 0xdb453a85311ec6 0x56415e41698002 0x5660008c590002)) (q (w 0x187c0b381571fad 0x3142ce415782ce 0x5f40e38313078a 0x1ff40c5819305f2) (w 0x316000806b0046 0x31640b3ca131a0d 0x40628ab50572 0x135c1b9890682db))) (q (q (w 0xec20bbc00116b2 0x199c255869b076a 0x24e44b0857718fa 0x3b20bdc0010c4e) (w 0xc9c42983b30aee 0x40c880e10012 0xe0c16a8b3e81db 0x1e1c27282d90e52)) (q (w 0x206444b8bf717a6 0x1a7c38288371142 0x391a0bfc66f0ee6 0x179c14e8539002a) (w 0x224c44688b31296 0xcbc0bf817b1066 0x3b449c8961061a 0x1e54313844b02ee)))))) (q (q (q (q (q (w 0x280c3b9869f0f62 0xe7c0c5864d0cde 0x55c0b681750fea 0x15dc33540158002) (w 0x135c6c089390e06 0x3b600080df16b2 0x199a0bbc1d31695 0x5d43c3857d04aa)) (q (w 0x1ec43a085e682f7 0x1934013869f02f6 0x36045a68bca82f7 0x37c40d8b5909ae) (w 0x540bd41898002 0x40c5815702da 0x335c0768188802b 0x560ab816d002a))) (q (q (w 0x20d4076cafb16c9 0x3b442d417b850e 0x5ec7a7419390b2 0x1c144028193133a) (w 0x335c33787730d3e 0x55c00a8c3902da 0x86c08340158002 0x41e00080df16b2)) (q (w 0x2ae41a8830f0765 0x19bc3b9852b0e52 0x173c454417b82ea 0x5ee0ba817b0327) (w 0x16142c38baf0a99 0x24044dd8bd3043e 0x228c5fb89fb0f0e 0x1fb40bd88371142)))) (q (q (q (w 0x1d6c3ff87fd020e 0x19bc3b9869f0f62 0x5ee0ba8785130e 0x22742d289b11649) (w 0x1a7c3d888351136 0x67601186268333 0xe9455c417b82f6 0x1dcc2958c010e52)) (q (w 0x1ca20ddc66f1406 0x228c5fb8a110742 0x22820ddc1bb10d6 0x44c0dd41bd8326) (w 0x1ff408387ed037a 0x41e0bd81750ffe 0x20120bdcdc10f0d 0x19bc3b9880101da))) (q (q (w 0x75661c8000839f 0x2c2409c81d313c5 0x1a7c3ca854316ca 0x2c9a0ebc66f0ee6) (w 0x2f4c10f89d308e6 0x240428884ef1376 0x21ac4518bf713f6 0x1eec3ad81d7106e)) (q (w 0x261c33787730d3e 0x73c3ff41d78f0a 0x560ab8015020e 0x164c0a884e51075) (w 0x20ec7bd8768820f 0x1fe449385cf06a2 0x1ffc0a8c6bb0d6a 0x5430e806b02ae))))) (q (q (q (q (w 0x540c188010002 0x1da405d82bc839f 0x5d43f881d98002 0x1ad430e87f9039e) (w 0x73e00a81830d76 0x201a0edc34f0001 0x20040ba81e78b9e 0x55c3ff81db0403)) (q (w 0x39543d14213802a 0x2ec1ff87b3177e 0x1ca41a884a70946 0x15c29584ab085e) (w 0x20ec438893117fa 0x1e144c3869f0eb6 0xaf400042278b9e 0x18e05080628453))) (q (q (w 0x20b2120c00d1012 0x3412088a500c6 0x89c017857f0172 0x200434f87950eb6) (w 0x8a405d87b3100e 0x73c10981d503b6 0x55c3ff87fd0306 0x22b2031c0150c52)) (q (w 0x5d43ff892706a2 0x540ab861d001e 0x18740a88800801f 0x55c05cc7ff02ea) (w 0x22320a8c00f002a 0x173c194417b82f6 0x3c0a888010ffe 0x3e0ba806302ae)))) (q (q (q (w 0x20a8c2350001 0x8e400041cf846e 0x63e0c780008427 0x211accf90001) (w 0x38c00042378c8a 0x386070800081c7 0x206fc0df0001 0x36c0004239856e)) (q (w 0x35e06b800081b7 0x2120c2b90001 0xaec0004245857e 0x8ce0a28232849b) (w 0x20c2c1450309 0x62c000423d847a 0x6460c880008317 0x211dc23b0001))) (q (q (w 0x3164000425393fa 0x7ce0f9800084ab 0x212bc1451995 0x7ec00041f583ea) (w 0x9961a2800083f7 0x213bc99f0001 0x2ea4000429d99ce 0xa965db80008547)) (q (w 0x2e82156cdd70001 0x5146e842af828a 0xace66c80008563 0x215ac1451c5d) (w 0x51416f4225844a 0xae65eb8000856f 0x215dc9230001 0x9ac00042bd927e))))))))) (q (q (q (q (q (q (q (q (w 0xafe51b800084d7 0x2146c28d0001 0x3e5400042c59bbe 0xb3654080008593) (w 0x216ac9850001 0x27fc00042d99fca 0x946128800085bf 0x2047c08f0001)) (q (w 0xaac00042e59022 0xb9e33d80008557 0x2175c1450ef1 0xb840004301a03e) (w 0x236046800085c3 0x2181c7830001 0xb0400043058cba 0xc4e2bb80008583))) (q (q (w 0x21a2cc650001 0x338c000434f96b2 0xdae0a28aae86cb 0x21b7c5990001) (w 0x3a2400043739562 0xe1655a80008707 0x21c3c8250001 0x3fa4000438995aa)) (q (w 0xe6e5858000872b 0x21cecb0d0001 0x6e4000426784ce 0xe8e0a286388373) (w 0x2190c3210001 0x6400043238646 0x1ae03580008033 0x2198c3310001)))) (q (q (q (w 0x2744000416b82d6 0xd2e1a58000874b 0x21d3c3df0001 0x8fc000435386a6) (w 0xeb64aa8000847f 0x20a9c1530001 0x5145a343b39036 0xee60a28b8e876f)) (q (w 0x20cbc1970001 0x373400043bd9302 0x671e80008787 0x1a21e2c14511d1) (w 0x5140224069828a 0x8be0a2822e808b 0x702116c1450459 0x51404c41c1828a))) (q (q (w 0x2c1c30e88768133 0x1224446889710d2 0x19bc395869f0eb6 0x540ab85090e86) (w 0xa040684145801e 0x214441685b3025e 0x11a45fe869b0e2a 0x1f0c5ee84ab08da)) (q (w 0x4dc0aa861d0ff2 0x16042c183511a4a 0x14ac3c387290afa 0x18c0ba869f0eb6) (w 0x5401581450316 0xffc4c9402b801e 0x2ac18b80bb08b6 0x219c30e87f90ed2))))) (q (q (q (q (w 0x1ad4400802b1066 0x55c28487430d76 0xae0078191002a 0x12ac1d0c3a10d35) (w 0xb163948351058a 0x30bc58982851779 0x20647b48c5714f2 0x2fdc3c38587058a)) (q (w 0x20dc42d886b1146 0x1a7c3dd8705044e 0x55c0a2802b02f6 0x5d403180150c52) (w 0xecc194400f801e 0x335c49385cf06a2 0x5d400788010ffe 0x4da007c06302ae))) (q (q (w 0xc4c692802b9412 0x5161c2861d052a 0x1304050869301b1 0x17402b87b3085e) (w 0x2ec4988bfd0782 0x205c0a2822910d2 0x122441a888d112e 0x19bc395869f0eb6)) (q (w 0x349416a40d983aa 0x187414a8313028b 0x1e1c2be814482f7 0x16ec3e08c14828b) (w 0x1e542c181a10346 0x40cc2f042278d3e 0xa56050807b00fa 0x514017822704ad)))) (q (q (q (w 0x1ecc14a800d01b2 0x335c0bd82290176 0x20043c2898703aa 0x130c4da40d98ffa) (w 0x20cc41d88351012 0x18743fc81d91056 0x1ad434f87bb03aa 0x18c00780d90d76)) (q (w 0x7220a2c157002a 0xbc12b417b86a2 0x37c29583a48393 0x20043ff8cd70652) (w 0x18c00780d9028a 0x55c3378a03002a 0x35bc2f4866a801f 0xd3c26b89391b02))) (q (q (w 0x194060401581be 0x57c32689db1136 0xdaa031c69f0e0a 0x20744ee81e91e42) (w 0x2ac18d8c7510be 0xa4c34f87050d76 0xd442b585810b06 0x232c6fd87f9115a)) (q (w 0x280c0af864d1272 0x1da414940658cde 0x19405d8dfb0ff2 0x54326817500c6) (w 0x1b42031c6bb0d6a 0x215c4a4881506d6 0x18c40040659066 0x1aec00a815f00ca)))))) (q (q (q (q (q (w 0x872031c157001e 0xe6c14680c194ca 0xdca06cc0df057e 0x5161a58237083e) (w 0xe6c09b8c07043a 0x2022113c1910316 0xa4e41c883b0c32 0x2ec6fd87f90ed2)) (q (w 0x89e3fe80d9044e 0xb1644d893b1151 0x2ac41d893b1069 0x19bc50182c50636) (w 0x1da405580448627 0x22844518f4f008b 0x1aec35a883710b6 0x25240228894869f))) (q (q (w 0xb14189883310ae 0x19bc50186bb0d6a 0x1945908838808b 0x2ec06f83b50ed2) (w 0x1141a8833d075e 0x89c6fd87f9069e 0x1a7c35d875b0d6a 0x5d400781570a5e)) (q (w 0x1160078fd700c6 0x872031c31b1849 0x2ac031422783ee 0x1fe43f887fd0912) (w 0x3f5c00780451bf6 0x7640d84045801e 0x1aec35a880500ca 0x57c6fd87f91fae)))) (q (q (q (w 0x114007864d03aa 0x7640ea829280c7 0x1940ec883280cb 0x1d6c35a8dfb0ff2) (w 0x114007869f0d76 0x1160078fd700c6 0x20ec41581a91011 0x3b5400a81d480c7)) (q (w 0x3d5a00ac02300d6 0x7c4194406581b2 0x19406ccf431002 0x3c00a87f10702) (w 0x3e3fe8157008a 0x264c1ff8d3f1a05 0x37c3f640158322 0x44c5d18381002a))) (q (q (w 0x11400781570ffa 0x35e4154881c801f 0x1ac0ea811307d2 0x3c6dd80230ffa) (w 0x36ea007c0450fe2 0x11400780158306 0x1163128018801f 0x1ff2032c09f0f65)) (q (w 0x3c30f800f0ba6 0x55e0708008801f 0xec425283b50081 0xc343138327082e) (w 0x106641833d06ce 0x20bc2378b8510dd 0x176a0d4c7f91a06 0x6c6819883b1ba6))))) (q (q (q (q (w 0x232423381710f65 0xc341d88417076a 0x320c3138853064e 0x3f544c74171801e) (w 0x5c60b887fc83ab 0x8244be88e71521 0x7661928fd51c92 0x1442be81ef0fb1)) (q (w 0x85c42c88510ad2 0x30620f7c23502ea 0x74c0288edd1722 0x1c1417787c109e2) (w 0x25c43e741f18d3e 0x1fb44bf84bd09a2 0x4b451d8399034e 0xffc2f885db2066))) (q (q (w 0x119400b8b570cca 0x25f475d857d11ce 0x1c140ba8e970412 0x1e144c3869f0eb6) (w 0x7bc0f88325065e 0x189c0ec866f1406 0x134c0238e410612 0x2411a817106a6)) (q (w 0x2ec06f819101c2 0x7640f78177001e 0x19bc5018e410612 0x644070800902e2) (w 0x5e00786270176 0xd4c00b82f7026d 0x6440708009001e 0x21ec1d08728802f)))) (q (q (q (w 0x76610b885910a2 0x74c35b8af108f1 0x18c0ec898f03e3 0xd4c00b82f703aa) (w 0x240b88175001e 0x2ec06f819101c2 0x5e12687fd046a 0x272c6418adf0619)) (q (w 0x7545d181a883ab 0x107c20c87fd0012 0x644007837307fe 0x8d429780171bf6) (w 0x106430685ee83b3 0x82617b81d5026e 0x402474b865f07b1 0x263a149c60b026e))) (q (q (w 0xa4c27686b7044e 0x1fe40d483ff0bde 0x1a7c3ad80df1bf6 0x2410485090e86) (w 0x5c0c881d901c2 0x8d400783530a5e 0x8243b488328413 0x76405d86bb0d6a)) (q (w 0x5e00b8dfb0ff2 0x316c23283a90681 0x94c4c983ed0c4e 0x2b6404a81cf0566) (w 0x8e40c8800f0696 0x1040ecc235002e 0x10600780170472 0x826446894b0201))))))) (q (q (q (q (q (q (w 0x4b44bf83b500e5 0x11c25581770d36 0x4cc0c48ebf09a6 0x644002824300f2) (w 0x3d2a023c69f0eb6 0x85c02390070be6 0x1e142aa89870bc2 0x824020899307fe)) (q (w 0x764002824300f2 0x8d40ba800f06a6 0x5c11c821b0322 0x11e17b828c8083) (w 0x5c11c8041046e 0x25fa00bc00f0322 0x215a020c69f0eb6 0x1ce7ea883303e2))) (q (q (w 0xd4c75f84ab0081 0x1fd40f880628083 0x240b880730082 0x3f5435b90090482) (w 0x37c07180e11592 0x5c00782290176 0x84c1f68ac88083 0x3c00b80410482)) (q (w 0x3c1558dba802f 0x4342898dba8083 0x5e007801700c7 0x192c2338e1111f9) (w 0x38416682411426 0x3084020833b05be 0x18743fc823502d2 0x10600b800f1fae)))) (q (q (q (w 0x310c0ea89cb028d 0xe630e8c170072 0xcf41a889270ffd 0x3f5c020822902ea) (w 0x6d43f84073802e 0x18743fc80730176 0x60c6594073802e 0x3c00b811100e6)) (q (w 0x264c04a824c80e7 0x3f5c30e81f30876 0x1040398017025b 0xc5c344837e828f) (w 0x2b3c3b48835105a 0x51c05d86bb0d6a 0x3c7eb861d0ff2 0x51e0208073002e))) (q (q (w 0x60c66b80df0259 0x5c0208073028e 0x2b246f983c2802f 0x9aa020c23504d2) (w 0x51e00b8073808a 0x6441bb82b30875 0xb044f1417189a6 0x5c6020862502e2)) (q (w 0x263c4c8814904f9 0x10ec11d808f0307 0x1040c581910c4a 0x2252047c1710c3e) (w 0xd1c10d894b1652 0x23c402824513c6 0x187c3c2898702e2 0xa8c12640418082))))) (q (q (q (q (w 0x3d8c0208df32012 0x10600b800f028e 0xd2a047c0450011 0x1040708ac900ea) (w 0x19413e4075802e 0xc240f780d104fe 0x2ec0e389a11c82 0x280c05a80df19ae)) (q (w 0x38c070808f0cde 0x37cc15181d30082 0x5c00780752012 0x1d48048df30786) (w 0x2052032c00f002e 0x201c07d8857116a 0x1d40e986b700ca 0x23c05a80df19ae))) (q (q (w 0x3c02080e301c2 0x3e00b8f63002e 0x93400bc1cf120d 0x19616f818b0083) (w 0x383475d40758696 0xb7c0f98075011f 0x2d2c3fa4075801e 0xb7c03a81d302da)) (q (w 0x335c59e83a680eb 0x7cc6aa8075021a 0x8a400782df02da 0x62c00b834a80eb) (w 0x7cc29881fb049a 0x59a00bc00f00ea 0x9340c58017000a 0x1d40f9853103f6)))) (q (q (q (w 0x1ffa00bc229001e 0x86c4fd817503ce 0xc843c28987049a 0x139441b40758a62) (w 0x5c03a40e3820e 0xc8410087fe802f 0x2b0438640758a62 0x147c10f863508e6)) (q (w 0x27ec4e48bf71146 0x221441b89011e9e 0x19bc501869f0f62 0x6640718785130e) (w 0x20ea07dc6bb0e16 0x2bc3aa41078b9e 0x1e1c239838b0afe 0x1c44988bfd0276))) (q (q (w 0x280c34f875b13f6 0x6f43c289870cde 0x51e09089e880e3 0x160c41d81e9056d) (w 0x3ec038824b0afe 0x1aec38581bb01c6 0x6f43378a0300b2 0x8a2071c1990f0e)) (q (w 0x2846b84017802e 0x11bc3a28c1a81f7 0x262418783270ff2 0x20040dc864d047e) (w 0xa320b8c805046a 0x335c65982bf044e 0x354175418982be 0x20cc447894910ae)))))) (q (q (q (q (q (w 0x6240af800f02e2 0x141a06ac229002e 0x21544e381ab14da 0x1a7c3ad882b10a2) (w 0x5c609d85090e5a 0x1aec1138edd06c5 0xa340b888f50296 0x1a7c0af864d047e)) (q (w 0x35400b800f1002 0x2ff41b487b28297 0x21bc44480570356 0x52c45088391662) (w 0x1424013875b0e5a 0x354326800f0d3e 0xa243dc414b846a 0xe043ff8d3d1b6e))) (q (q (w 0x5c007815f0296 0x8a43fe823501aa 0x301c047823e81ab 0x3c0a5c39b026e) (w 0x62611a818b0372 0x32ac3238b5b1061 0x1fe41a7880508de 0x35400b81891bf6)) (q (w 0x8d40a54189801e 0xe043f880d90316 0x35400b800f0312 0x36611487fd0372) (w 0x3564418851f1075 0x1be03786d08297 0x35434f875b002e 0x1fda00bc0d9001e)))) (q (q (q (w 0xe040118e111122 0x5c1c089e101ab 0x3c11a85090e86 0x5e3fe822901b2) (w 0xa1c68385f11cb1 0x8d434f87b10316 0x34187802881b3 0x20c481987b31572)) (q (w 0x23d406c866f0ee6 0xa611a869f0176 0x2bc415d81d3011d 0x6e4014883702fe) (w 0x2014326823502ea 0x5c007816d0fea 0x306a014c075046a 0x37ec3fc846f0156))) (q (q (w 0x37ec04d80758f66 0x2ec32687b31002 0x57204dc029002e 0x15ac3fc8ef706be) (w 0x1d4006857f1bf6 0x19bc50181750f66 0xa400b80bb001e 0x3ea014c2350ffe)) (q (w 0x1ecc1af8d1f001a 0x20e416288a91112 0x5d41cf87ff0052 0x19bc501869f0eb6) (w 0x2ec11a88010136 0x23ba014c00f002e 0x11bc11a8745061e 0xa43f888050702))))) (q (q (q (q (w 0xe0c0fa4029801e 0x12ac033407585aa 0x2df400f84970762 0x1e24004820f04b6) (w 0x90412a82d503a6 0x1e543a8830105b2 0x15f40dc869f0a12 0x15ec03a83510aea)) (q (w 0x19e05d85310642 0x9543c48e0d0011 0x5c00780670372 0x3d401540678052) (w 0x13e47fd409b873a 0x6341da811f1192 0x1e2400f802b0762 0x9040e98213046e))) (q (q (w 0x6e434f87950602 0xa4033809b100a 0x8dc7068788803f 0x19c00f809b8482) (w 0x7e01481b9001e 0x2eca033c2130055 0x1fc41c08db70156 0x5f4076811681b3)) (q (w 0x1ffc33782fd0ee6 0x14c406c806b0642 0xe042378023021a 0x19c12040d9900a) (w 0x19e0af8cb3031a 0x1ee409c85431161 0xc84294832304ca 0x3c04d406780ce)))) (q (q (q (w 0x201400f80d900ce 0x7e00781b90052 0x9b44018b651109 0x1ecc0dd8f7700e2) (w 0x1ffc0de814b0f0e 0x1d4400b80bb018a 0x19bc50187730a12 0x8d40ba801f001e)) (q (w 0x20c4057882c8053 0x18d41058e0480cf 0x1a7c3d885b10b66 0x2bc43540718afa) (w 0xa1c03840c5910a 0x2bc444407195e2 0x19c062807110de 0x1934013878703da))) (q (q (w 0x5d411a802901c6 0x7c007866f1406 0x3164ea81fa8053 0x74c0be88410b39) (w 0x75c3f6814705fa 0x36634f87950eb6 0x22844378eb717f9 0x1d6c3ff816d01b2)) (q (w 0x14c406280290d3e 0x3660078017003e 0xe1412a81670481 0x7c29880c50052) (w 0xbc2014c00f002e 0xa5412b81a10346 0x1643d980a7005e 0x364014814b01c6)))))))) (q (q (q (q (q (w 0x1c2c5018987018a 0x14c435d866f0f0a 0x7c00b80bb001e 0xc0c1b084f08053) (w 0x1aec385856102e2 0x200434f87950eb6 0x2014037864d02be 0x7c007869f0eb6)) (q (w 0xa40af402f8052 0x35c41aa86bc814f 0x16d401884731caa 0x1c414380a10ad6) (w 0x23d409d866f1406 0x722038c00d0d3e 0x2bc4050807103ca 0x5c43d987f1001a))) (q (q (w 0x1c6400864d004e 0x1ecc5fe805706d1 0x20e4598886f1112 0x9c3ad880100e2) (w 0x7c053864d0d3e 0x5c05d802f0052 0x1a7c3ad806f001e 0x5e00f800f0052)) (q (w 0x9e43290031109 0x14243a180d51009 0x5e3fe801f002e 0x1ecc3a890011ded) (w 0x2ec00fc7f90a12 0x8d42bd835105be 0x29bc44240298a62 0xc3c0e985050812)))) (q (q (q (w 0xfc4c4800b011e 0x2ac1f0802d08da 0x86c126402f8d3e 0x20d44188c0900df) (w 0x261c3fc81b9005e 0x33c1d1402f8f0a 0x20d481984091812 0xc477b80a30152)) (q (w 0xbc00f810b0ed2 0x261c35d86b50ff2 0xf2a014c0290f0a 0x35c4349896913ba) (w 0x3bdc05180a9106e 0x7c08587690062 0x1d6c35d86b50ff2 0x187401480bb0d3e))) (q (q (w 0x7ea014c39f1fae 0x27c4017c0c503e6 0x9341c6872880e3 0x1e144c388690a56) (w 0x2212053c22902ea 0x20da067c86506ba 0x33c05381ab17e6 0x2f74495846d08d2)) (q (w 0x1d0c3a8861d0ff2 0x142435a875b0e5a 0xa403886bb0d3e 0x33e00780171fae) (w 0x1aec35a80bb054d 0xa403885090ea2 0x5c00780cf1fae 0x2243bb892c8053))))) (q (q (q (q (w 0x221c1e240719caa 0x3567bb8b56819f 0xa206cc0bb05bd 0x563fe8017002a) (w 0x302400bc0bb00dd 0x3f5c30e87f90ed2 0xaa014c8811066 0xae11a859505ca)) (q (w 0x195c31a84bf0329 0xb6c16b8947117a 0xc0c0c387070e12 0x222c42a85f3050e) (w 0x36424b40e39062 0x195c3dd874906a2 0x38c40385f30962 0x15d42bd857d0646))) (q (q (w 0x20141a9802b0a62 0x12bc43040d9846a 0xef4356875b0dd2 0xaac6fd87f908de) (w 0x8a405d83530056 0x8d440280d90ff6 0x2a2a071c00f002a 0x21743ad874902f6)) (q (w 0x20ec2588dfb0ff2 0x8a405d87fb01c6 0x541a9802b01b2 0xae11a8805001e) (w 0x11b4169831d0d09 0x116c24980c9019a 0x1fec204900117f6 0x1abc35889590e7e)))) (q (q (q (w 0x15ec1a880ab077a 0x1fe43f8823513e2 0x3c0158fd70c3a 0x13fc659402b8ffa) (w 0x5401582ab01b3 0xf4128402b846a 0xb8429885eb01ee 0xf611a89df0b2a)) (q (w 0xc0a071c531005d 0x1aec14380ed8e16 0x3de41d88a910c2 0x37ec3fc8bd90779) (w 0x18bc4ce40fb81c6 0x1aec3c981d10e16 0x3ec41c88311056 0x15842d682ab01ee))) (q (q (w 0x54015803d046a 0x3b435d403d801e 0xaac01e88571292 0x3c01580e31fae) (w 0x8d415580d9002a 0x5d43c3402b802a 0x1ffc74b8ac90afa 0xac7ea815f007b)) (q (w 0x17fc74b40d9802a 0x1fd457881d30ffe 0x2672076c80502ea 0x20143fa828717aa) (w 0x345c6b640ed81da 0x15b42be83511472 0x3de3378a030ad2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12282208403),(7,15034179630),(8,108208159100018628035731494),(9,8892344059008016302113),(10,131956429209646),(11,417819),(12,117661637206151),(14,76171182131347187381174413),(15,65894353195179196775923738),(16,1058469619772219438),(17,1761313),(18,594269253974766044499191840815),(19,7261716728910966795396092814843994),(20,7505199730317486688618194785796128),(21,129207650140206),(23,1058470171877425198),(25,76171514127685822959853601),(26,9335151512112833700045),(27,66498447125093785481150608),(28,9335174030110098055322),(29,14698537099),(30,9335137997461901959214),(31,8634058128876473761926),(32,626472622134709618369514070131),(34,13893034119),(35,1085452181652258862),(36,6125740840159916422228289282981920),(38,33801217607749371673604789211028465840052479909935),(41,139104395567159),(44,7342856270845887760129682026946624),(47,8892154881982526660654),(49,132506183909409),(50,626472622134425881696915054638),(51,896334482500662593046603808810),(52,103367400720044347804049430),(53,16980295873),(54,128657693171867),(55,1261619),(56,7261399777570265365407512758771722),(57,113811735658542),(58,626470202917826685570567266350),(59,100614307520609),(60,1085473625216540718),(68,2878016373708214689802),(69,136351723864161),(70,1237139),(71,70730204160213833235882030),(73,117661636976779),(75,139104396075184),(76,7504798598752878612126940182994962),(77,70730204160210534700826670),(78,6641548528797816602764),(82,76469022639588129984938016),(83,70729761199631745696776219),(86,11142315341418517094445),(87,13355960682152842616874),(88,4888370234250439271277276699148320),(89,105561236906039),(90,1581239),(91,13577312604388730609711),(92,41875732781498108360441722497384996896),(94,224852074258438),(95,106113610686510),(96,869293695471509550),(98,8670987648019868114990),(99,16710557719),(101,75264266360652638584315937),(103,60149737269758787654882253836975685638),(104,35737886392352),(105,886437612311450138730952179776),(106,76171182126832588811780138),(107,10537361555),(108,1139533863980548142),(109,10537361547),(110,1134960437780283421),(111,14698127515),(112,14698111123),(113,1058465773024862254),(114,1843415),(116,136352328237113),(117,123709286916303),(118,5132063720829772738637262452277280),(119,20771621600619938595407555982069645344),(120,59485386977855613393735444610945482790),(121,1013430876934668495),(122,129205569691694),(123,76473450389656549823627306),(126,1761376),(128,66194370739048437453832234),(129,9298244509318241714383),(130,284758549830665695489943715862),(131,76169041768540555018944554),(135,12618554844393515966486),(136,1085481321864765486),(138,4464548962835624099857),(140,554663031952743786334015381536),(141,50583642456138),(142,614088989246703207151989088288),(149,134702389682331),(150,9187532511430510329902),(151,222104838832168),(158,8043708220888427716630),(161,1918673077040152985610),(162,559615092755095888628296859694),(164,100616656707630),(166,100616522227758),(167,136354542829683),(168,12282405043),(169,129204831174702),(171,120406926246022),(172,76472638678860372011991155),(173,139104395993293),(175,16980123762),(177,1121520016166486049),(178,1080977166776893472),(179,626470204061475276895525421171),(180,129207314800686),(181,76473450475217250927140911),(187,1116992775024812064),(193,41875712501564383459045878105183010862),(194,1342097980676988938),(197,11611234350),(199,15772000427),(200,11476754478),(201,76171476761277382731325482),(203,1139543212648317067),(204,623996742056138868816710885482),(205,1053936882281431087),(206,136351656599585),(207,132506185113633),(212,846825948537121443643881431122),(216,916151800548456127999377031222),(220,12214951982),(222,76171477301712086929072170),(224,15975393808429716078614),(226,1360118426701742121),(227,97318256042030),(229,1121520016971915424),(230,792663774342791190),(231,12148170899),(237,16980582593),(238,76171514199766513521221839),(244,11806425149669825126432),(245,37783396267782815871025158),(246,896334482500707629042877595690),(249,10335903790),(251,97318121644078),(252,12618117935304398200887),(254,136902151053358),(255,1117015865172213880),(257,139103052914721),(258,34760011924706101771321366),(264,562985690770808864),(266,12765664863547799822362),(267,1053947873639292992),(270,96768365748270),(272,309519468155217192280496799770),(273,9298276038364058362063),(274,101716369686574),(276,1392794),(278,6287846593078161507475916186632210),(279,27203745779124620390268950),(280,1121502421430042670),(281,1378164161628233746),(282,15771983918),(284,12013887643),(286,12282388594),(287,84671388860462),(288,1458346),(289,819754100241612915),(290,11946770586),(294,1458330),(296,129204562903086),(298,1392787),(299,1697298636805591089158),(306,15771942958),(307,1085496166009774126),(309,100615649804334),(312,544998782938046543),(315,12416622746),(326,92369312432174),(327,2361439976303886696488),(328,9150566958536456036385),(330,13651644556921148727315),(331,5755947167478973161532),(332,8892344070006086434985),(333,8892344074404670046384),(334,12416622762),(335,1085491218207735953),(336,8634040110627325042735),(337,100617327837352),(338,61057469068393686743040046),(340,4612231016111216713761),(342,119860391919772),(343,1918668573440794230794),(344,2250736989464842010634),(345,14698496147),(346,91284894117780385517895718),(348,14698111110),(350,121509659361436),(351,86320656302126),(353,136904298725409),(354,896344759919890009515996299306),(355,8301962661013930827798),(356,129207784521867),(357,5030594717292325109778235694120993),(358,101717040775283),(359,9150598488137800474784),(360,1058470171138678830),(361,1747449987975569480),(362,100067639115891),(367,15771844654),(370,139104060088490),(371,128654807236655),(374,16926990832651539952484374),(377,1441187618644951072),(378,1053939631060500527),(379,132502493650990),(384,15772024878),(386,12953428014),(392,3579060206902842753046),(394,5132063720829809704225341080231983),(396,1540279456911450119),(400,1135039063265132590),(405,117111814414470),(408,1139534412393635886),(412,1121520016166494365),(414,120410416431258),(417,503677388511116232134092314182000595886124),(418,120960977658003),(420,130302598029450),(421,94018043166766),(422,37480943641114653558652966),(423,5111781310922340041770924101001248),(425,16174653486),(429,9187564030580252352558),(433,15975628001108501577760),(434,139103993348269),(439,132506923581613),(442,995415378242396298),(447,132502292406318),(448,704545),(451,139103321907373),(452,106113610760306),(457,1139547610023460897),(458,123709756276893),(459,1139543211977146528),(460,53199082463666751790989448),(461,12147966066),(462,12148097138),(465,1992482575180009390086),(469,9335065932173967745138),(470,100617327558790),(475,1072090531616979522691956654086),(476,34457595885250522737139744),(479,9335174032310597853400),(482,7342497225312352008637223834566662),(494,1013428127551463581),(502,132503232192558),(510,72543814286610505391489168),(521,2454453841690544221455374980022290),(524,120410819158130),(526,311),(528,9003029042994028437618),(530,981901281160478835),(541,579422134970316159343226077299),(543,123154966773807),(557,1540278906820018198),(558,68010158000122907034509510),(561,1139539913039601871),(571,4427619445341766123592),(572,136353267449976),(577,1121525514932789455),(582,1139547611097399374),(585,1558296054712647754),(587,1558296054712582170),(618,9298240006267967611082),(623,1013428677307007133),(625,139102516387954),(626,11806461178467179749408),(627,106115020251312),(629,563013731606028348),(631,12987052816778052313120),(632,9150512907648506642489),(633,856757874586225719177231654945),(641,12618090913706902478881),(642,47834259308566),(644,428),(649,132504104468526),(653,508942495779250208),(655,563003285842821152),(664,1859699),(680,108816532174566936275124262),(682,63779392602162),(695,15099944983),(700,114362498023471),(721,563012083009683516),(731,1657386792527921232),(733,1657386792527724592),(738,1085497266461343889),(742,4612231017210795745367),(743,563013182924087338),(745,136355549470817),(753,9335174030111171772494),(758,14161436786),(765,13893189713),(768,50029926727699),(769,614090802119094909275252056096),(779,1139547061005746291),(784,1013423728565158033),(787,136353804632179),(790,963883582840430656),(793,7718395911),(797,70729761325728686972256298),(804,9335174021314005106895),(822,11140472878),(823,424),(826,100066967732270),(828,1103499570611110003),(831,53332488683552),(832,96718677764131256539545629),(833,37783396411922745173442592),(834,213856219643910),(835,117661637361798),(837,218254266155014),(841,224851335921670),(842,224853617901608),(843,3449143),(845,53332488618016),(847,413),(852,792713258406576209),(857,3514655),(858,3547423),(859,132503030603822),(861,432),(867,164380478373928),(870,3350827),(873,3481903),(874,3547439),(879,3350835),(882,1085497266797142220),(883,98410049232918),(885,71636529590043332133920904),(886,3547447),(888,117659958247450),(894,563016481593065532),(901,3547457),(903,1842022277185617926),(907,224306009833544),(911,32039633624114613744893962),(915,136902151151792),(916,58830449360938),(922,481935743771099215),(929,3514711),(936,3514715),(940,130307833077937),(943,139103322153074),(948,1288077325875019802),(952,3449191),(953,3481959),(959,12618554794363857715222),(960,3416427),(962,420),(963,63229167231018),(964,11409866798),(969,563003285842886688),(972,1135030266030686301),(974,4612231017211466883163),(975,3416435),(985,2147696662),(986,123709890977992),(990,4464630033127280336925),(992,35738154827808),(998,76171477306278364961145032),(1005,63229100097574),(1047,9150593984536427307062),(1070,12987052816778924843040),(1091,50032745381907),(1109,9298276029016866521177),(1111,196828219367522),(1113,1117015860474355808),(1117,129206509478033),(1126,63229099819046),(1127,66528239034456),(1131,9298244509318241452204),(1132,66528037437488),(1136,2454411749915450809180565459435543),(1137,1360117327257264170),(1138,11806425149669892284448),(1141,13960339527),(1143,1053962173465280683),(1149,11437526296992653131814),(1150,8265069134929467801622),(1151,1139547061341233267),(1155,76473708756678420748140659),(1157,1139543212648317130),(1160,1085491219751624864),(1161,3514721),(1165,53330676514872),(1173,57494912166266088324436146942078353434),(1174,108816532174566936275386438),(1178,1013431426891784399),(1179,139103322218696),(1182,1139534414675681425),(1184,26391433527334),(1189,1053965465825337440),(1190,119857237205085),(1195,1085496717980836020),(1199,113261912653878),(1202,1441253589946597408),(1205,1013423729370464327),(1208,11806208971389213605905),(1210,1008926173768187931),(1211,70730314890238766813405384),(1219,3449203),(1220,1053962173465280650),(1222,4169450603847161864234),(1223,76171477306278362813399208),(1224,76171477306278363417411756),(1225,8634062630277010899082),(1230,11806681854848652394528),(1233,13872514559911176052792),(1236,1918659564040838266886),(1237,32340684347767820887670790),(1238,70730241089747271422206090),(1239,2039894),(1240,9150639008432972570679),(1247,13651153631026661179442),(1255,1612342547366469679),(1258,129207784136843),(1261,792356587177400500631468638240),(1262,1837521980254511180),(1266,1139543209829310579),(1269,106114953076896),(1273,1859767),(1276,8043744300267545518226),(1281,3481963),(1284,11409891374),(1289,1103481976277581939),(1290,63145794036037720617211347521329856569),(1295,15638061257),(1298,1085491220020134095),(1306,9150598488137800417440),(1309,11807033199941621514272),(1310,1117025214578426056),(1311,123709622509772),(1312,136904298930380),(1313,121510599196879),(1315,48384350666774),(1316,1085491219147604166),(1320,1117016417008984224),(1324,50583642456090),(1328,139104597319899),(1330,106114953125934),(1332,1013430876196315281),(1334,12986944727088460570656),(1336,563003285842837578),(1339,8634067138824709456076),(1340,11806479192865420607517),(1342,9335043393282626437235),(1343,517964540790104090),(1347,9298244509318241820880),(1348,10470162465),(1349,12765709902292852490266),(1354,136902151184556),(1356,3408064),(1360,1053957225595887754),(1361,869291496448458889),(1363,9298240006267967471818),(1365,9298239996916614832160),(1371,130307229155533),(1372,1612355194636222534),(1373,103371201177185291808202822),(1380,11812552750),(1381,1396163716999209010),(1387,563012083009585200),(1388,98416425255046),(1389,1085473625149415596),(1393,9298244509318241714380),(1395,1842040971433844776),(1400,544971292731113504),(1401,9298240006267967594703),(1403,12953452601),(1404,123323420671536547729367072),(1407,66528104685657),(1409,34759974995184208725999622),(1416,9150454355355659272360),(1418,869293696008650897),(1433,36574249231378683204739104),(1434,11142342363015744405542),(1439,37480832969660159670714408),(1449,134702188298408),(1450,846853145309220564801958363154),(1455,9150593986729276547159),(1458,13208413755560453562406),(1478,1540294300318351379),(1485,139104932823221),(1486,14943150779229098213398),(1491,11806461178465904492561),(1495,13873563898624420364361),(1496,9150666047630171045977),(1497,517963990832963606),(1506,1139547609688015048),(1507,9150449852302700060736),(1513,1612355193629237289),(1517,106115221397649),(1522,9298244509318241714379),(1523,76171182131347190535807123),(1528,1139543211104600221),(1531,1080992561147805795),(1532,114363102470279),(1533,12618090910408166268950),(1538,47834259308599),(1539,106114751733806),(1540,13651108587332195508274),(1541,871582331471045670604538036256),(1543,1013431426891251745),(1544,132504104632497),(1550,9150512881254523412567),(1551,1085497266461548689),(1558,11806479223652350337056),(1559,114859759342597481028821024),(1563,1819489987075645487),(1565,38883610500587131393532508961075625990),(1568,106114885968032),(1570,15100985367),(1575,1013430876330262673),(1582,118211460325511),(1589,130304208887976),(1591,6125438744705404038538038238920710),(1597,132504104665261),(1601,132505044328583),(1602,1013430876330524705),(1603,128107064975561),(1604,1135039612953682121),(1613,128107467563142),(1614,119311374540934),(1617,129207784546474),(1618,13825605679),(1622,1008906378531954727),(1625,123158188392481),(1633,623989789920938291659305222299),(1652,1135026963334570077),(1662,123155772473377),(1665,12618500788002036047954),(1666,3506368),(1667,1139544862251368620),(1671,1121502421430042769),(1672,123705796304985),(1687,12765628834750780792858),(1691,8302021240799134081227),(1698,9298212975317508284491),(1706,1053962173465305226),(1707,9298280541963685331113),(1712,113261911916591),(1730,129207314800794),(1732,856730678146176996341057290266),(1746,16107118697),(1748,138548129792079),(1749,9298240006267967209642),(1751,15033565217),(1754,9298122849998177460310),(1757,15033958433),(1763,139104060448987),(1769,9150404784419448447030),(1772,1013429227063165089),(1778,1121528813467697312),(1780,111228296568403003400085584),(1786,118211460325577),(1788,9187564022332506079392),(1789,1761394),(1795,8265123242997524987979),(1800,14362787863),(1804,1085495067438088337),(1805,1396163716999208998),(1807,1499200),(1809,123159127523375),(1817,1837537373954220104),(1818,11544100917),(1820,309521279994284988099239247912),(1828,132504104665134),(1833,123709756661965),(1834,213858702778378),(1836,1693419988130340920),(1838,1085495067438227601),(1839,1396146124410372123),(1840,2029376059480614297610),(1844,136902151151776),(1846,12886081569),(1852,27179474962),(1857,1013430876330533009),(1859,1085495068646301872),(1867,139104396083376),(1871,114363102445643),(1883,9298276025712023183453),(1885,11812519982),(1892,1121528812259319953),(1897,508942496047685664),(1898,12886179873),(1902,9150404794861318774800),(1906,1080983767806246939),(1911,14629969947),(1915,981902378725490711),(1916,27506161791550352840015878),(1919,119857237680263),(1926,19647073944799953952104458),(1934,1080963973643624487),(1949,13208386729564038422575),(1954,1139544862251368629),(1969,1499250),(1971,9298086840441269624910),(1973,1687599),(1974,105562780590144),(1975,1121502421430018193),(1980,113262583742528),(1982,132504104444049),(1990,76171181775491893016797263),(1991,131955220676655),(1999,14905478146905801613352),(2007,138548129792047),(2026,132504104607790),(2027,2039922),(2028,11811536935),(2029,1540278906820091926),(2031,119856431841327),(2042,74962145586225525290541256),(2048,12765664862997775466522),(2051,1117021358502338659),(2052,132503030800430),(2057,1139543211977138383),(2059,136352395329696),(2062,15637749806),(2065,70730204092622452745166912),(2071,196819158507561),(2073,1053942376081154102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546415 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xac407dc1e30f81 0x5d44ce828b055e 0x1aec3858ba701ee 0x40cc41587d50096) (w 0x44407688351072 0x5401580d90c4e 0x215414380a481db 0x11c01f40a59112)) (q (w 0x11e6fd87b30176 0xafc2718c8317e1 0x11e055804681ef 0x20c441784b30cfd) (w 0x1fe407b80471012 0x6e400780ed1bf6 0x1fe2023c0150056 0x187423387f10232))) (q (q (w 0x3b61cf848d1fae 0x3c07680470ff9 0x26447244047802a 0x40744c740ed9faa) (w 0x2bc40e980f791ae 0x20141a987f50217 0x11c00a835301da 0x2e9c34a41178056)) (q (w 0x11cc38b870b185a 0x1aec415858708ea 0x1e743c9851f0792 0x20c441d87d501da) (w 0x44408b88351072 0xac023801506a6 0xd4c0764117801e 0xac02380150233)))) (q (q (q (w 0x37ec42e87f8823f 0x74c04782bf19d2 0x1a7c3ad87f515e2 0x11c0dc811f100a) (w 0x45e08b800f0056 0x1c5c3858ba715cd 0x20ac23a84730d06 0x12c428f83c90d76)) (q (w 0x20ec3ea82670f26 0x44408b88391062 0x3c0158047002a 0x47e54a8e48822f) (w 0xed44c488af0205 0x215410b88610a3e 0x38d2081c66f0ee6 0x6b40e98b3f1aae))) (q (q (w 0x4ee2d6891b01a2 0x4ec1a181ad01f5 0x16b43c3872906ae 0x261c33787730c52) (w 0x25c444e852b0f0a 0xac207dc6bb0e16 0x74c3e080d10502 0x12c07d81751592)) (q (w 0x1c2c1a987eb12e2 0xe441d7404b8d76 0x3ee1a985cb0b52 0xdf4204840508ed) (w 0xebc1a8837914e2 0x1e4c28f83b5066e 0x18a408881b90096 0x3c0dc81030ff6))))) (q (q (q (q (w 0xac0238117023e 0x1f02025c01506a6 0xed407d81d31c72 0x12c428f902f185e) (w 0x40cc41d882b0162 0x1dcc02588351062 0x1a7c337870b0f76 0x47c314800f0d76)) (q (w 0xd4c0158047022e 0x1ff408b8fd7002a 0x4342898cb2808f 0x11e00a8111008e) (w 0x12e00780d910a9 0x17444381a504ad 0xd6481180af00ae 0x12c4288859042e))) (q (q (w 0x11c007866f1406 0xf400a404b8056 0x14476e403d8056 0x1adc02580d109e2) (w 0x5401e81d31faa 0x294418403d808e 0x20ac0fc88508097 0x5c0e640a590be)) (q (w 0x1aec35a80ab0ed2 0x29b418c8c3a802f 0x20e4416882f09de 0x1d0c34f875b0ff2) (w 0x1adc60e40af8a12 0x2bc055801711fa 0x1d0c0d4804b0802 0x37ec0af87f90a12)))) (q (q (q (w 0x11c00a800f007a 0x2f4c57340178056 0x222c272852b15f2 0x20c443288891106) (w 0x1a7c3ad86bb0e16 0x42a01ec66f0ee6 0x103c1e2404b86a6 0x401c39a805d00ae)) (q (w 0x12c75b886f1136 0x12e01e866f1406 0x13ac0d186cd0309 0x374c033805715f2) (w 0x20d441c882d1076 0x3b43fa803d0096 0x280c34f875b06a6 0x3c00b80150cde))) (q (q (w 0x1c3a01ec02b008e 0x2be4110805d00ae 0x214442a8859014a 0x1a7c3ad886110be) (w 0x23ea025c5090e86 0x1b7c050813f0466 0x30b453c822f15ce 0x222c14384e515f2)) (q (w 0x1bb438588651112 0x29634f875b0d76 0x13bc44388e10459 0x2274438835914da) (w 0x1a7c3ad86bb0dda 0x2bc57f8792815f 0xa1c57884e5034e 0x3be2057c6bb0e16)))))) (q (q (q (q (q (w 0x34bc39a84290776 0x147c02e805714da 0x3adc437889b0f26 0x1d6c05280af1152) (w 0x29628487510d3e 0x221c538846f0825 0xd6453684ef0f26 0x20e4418882d1076)) (q (w 0x46402580a5106a 0x5c01e869f0eb6 0xac0238015001e 0x2f43be40178ffa) (w 0x14ac1888069125a 0x220c77b805d062e 0x19bc3b9874310ca 0x1aec35a87f91256))) (q (q (w 0x1a4a01ec5090ea2 0x29b468189dd00ba 0x102406480cd014e 0x1d0c34f875b007a) (w 0x1ad43fc892b0176 0xf628487510d76 0x187401e80291119 0x1aec35a86290b5a)) (q (w 0xa67eb8785130e 0x22746a2852b019d 0xf602b866f1406 0x540078029002d) (w 0x54031802b008e 0x5e022808a802b 0xa616883ad0481 0x14c411a8015008a)))) (q (q (q (w 0x3d8c0078531005e 0x11401f402b802a 0x6440498244805f 0x21d4604821b005e) (w 0x22043c289870c4a 0x3c0158017111a 0x47443b4017802a 0x1f7c08a8872808f)) (q (w 0x2ccc431404b90ca 0x101439a406390a2 0x1a4c342871705a6 0x29b402b84ef110e) (w 0x11c025806306b2 0x2c312869f0eb6 0x32cc05a807700be 0x3c2e9880500be))) (q (q (w 0x5c0158015016a 0x12e02e83c4808f 0x9c41c0888700ae 0x224c4a58e0710ce) (w 0x280c0238881111a 0x3c01580170cde 0x5430f80151ec6 0x56295804a801f)) (q (w 0x1ed200bc231026d 0x3c1a289351bea 0xae114834b0c4e 0xec422e89350949) (w 0x189c19e8d37064e 0xd2a015c00f0056 0x7cc1148235135a 0x4da023c02b0c4e))))) (q (q (q (q (w 0x394007404b8182 0x8a411a843b00bf 0x11c002802b03e6 0x3ac5fc830c8057) (w 0x131c20c84a4808f 0x514729804680c7 0xec0b482290a5e 0x512031c00f00c6)) (q (w 0xb7c29782290322 0xe6c02540698056 0x129c550851c8097 0x264c2f6824c8117) (w 0x18c16f80690006 0xc9c47740038056 0x189c80980650696 0xae007800305be))) (q (q (w 0xa62031c1ed10b1 0x4dc1f684650656 0x9340e7809515b2 0x1040ad8627147e) (w 0x62c00782df0696 0x59c12640418322 0x6c4d8836280cb 0x10943c38465106a)) (q (w 0x1364031857d064a 0x29f403c8663126e 0x28fc12682431426 0x14032815b0c4e) (w 0x1aec3378a030082 0x3c00182df0056 0x220a00dc18b02ea 0x1eca015c88b0b9e)))) (q (q (q (w 0x1fb40618041988a 0x1dcc5b2406587ba 0x19b457840698cde 0xc3c03480d30272) (w 0x6f4337877311de 0x1940ba8199020e 0x5d400788010056 0xb7c00d8191007e)) (q (w 0x38443bf40658006 0x23bc18783270ff2 0xb7c284874300ca 0x3c16f82230006) (w 0x2ac08740658036 0x1fe420481b100d3 0x261c284874300be 0x200401580650f0a))) (q (q (w 0xc16f81750036 0x18c0bb80f680f3 0x62c0ba807901da 0x1943378a030036) (w 0x221200dc00305be 0x139c121402b8056 0x1e6121824c80cb 0x218200dc01b0451)) (q (w 0x6c11f409395e2 0x296152863a812b 0x62c00d804b0129 0x24dc24383aa8097) (w 0x1d7c0c880031aaa 0x6c0078dfb046a 0x13c41438f6c814f 0x1bb44af84791596))))))) (q (q (q (q (q (q (w 0x8fa057c7f90d76 0x6c1cd8137043a 0x1bc05740b18316 0x12c05881f71bf6) (w 0x6c1cd8137014e 0x15fc04940a78316 0x2d54248856b058a 0xb404086930e72)) (q (w 0x1acc05587690a0a 0x19bc50185090e86 0x1a7c38289db069e 0xc3c19387f90fe2) (w 0x2c04788ef03a6 0x6440ba801b012a 0x8d400180a70096 0xedc02e84f0805b))) (q (q (w 0x3f6405586ed1c36 0x20c4052883a80bb 0x37ec40087f900ba 0x64411a837b02ea) (w 0x12c05386bb005a 0x1fd2001c0030036 0x1c1400181d31476 0xa32001c04b0d3e)) (q (w 0xc05380f72012 0x8a400d82350316 0x20d408388368007 0x1f942e787e28037) (w 0x19c41a402d9b52 0x3bfc49e82188097 0xcc40a98a090602 0x14c42bd832100ea)))) (q (q (q (w 0x189c62e867480bb 0x176007805d07c6 0x19e05d8041001d 0x138433240038006) (w 0x95412080e70256 0x23e77f803e80eb 0x2b2476a839d14c9 0x8c31382df01be)) (q (w 0xb7a049c2350006 0x24c11a80e300ba 0x4dc60382fe80bb 0x8d407a839d044a) (w 0x4e40748e1a8127 0xe0435d86ed04ca 0x43402e80930fe2 0xc3c4c4405d8006))) (q (q (w 0x674001409388b6 0x2963108a88812b 0xb3a053c10d0711 0x43464284df0a2a) (w 0x29c057ced50046 0x2c604a800f0006 0x23a05ec0df1511 0x2f401189eb0596)) (q (w 0x26c007810d0c42 0x3c3108305017a 0x25405880af021a 0x174001800f0372) (w 0x4e0868012811f 0x3b5204dc62d01a5 0xb1c1c040af81be 0x1fc41c080ab1cda))))) (q (q (q (q (w 0x3c05380b19daa 0x29e04a808f0006 0x2a245288421006d 0x27ac17d826104be) (w 0x4340c58239017e 0x299417e40378046 0x4340078037073a 0x25402e852f0006)) (q (w 0xc04780b1014e 0xc242ae4003801e 0x73c004864b008e 0x93409b8b5304b2) (w 0x394c0ee8a4103fa 0x62c007861d00d6 0x62c7348016806f 0x49c028802c802f))) (q (q (w 0x76c08f80d5002e 0x3c0ba818b006e 0x8a40f982df0006 0x207c2e78816805b) (w 0x15bc3d98ee50186 0x49408f802b0036 0x5d40c5801703b6 0xb41148003001e)) (q (w 0xb60018fd705be 0x3c01680bb0081 0x15ec0ac8320805b 0x8a201bc23504a2) (w 0x394c52086490172 0xc0078531006e 0x11fc68187f88083 0x3f6c3fc404788ce)))) (q (q (q (w 0x35400d856f0c3a 0x22c11481750996 0x1d0c4c983ff008e 0x14c401b81f30a12) (w 0xde00780030082 0xc0b4803903b9 0xb7c0964039801e 0x19c00180370072)) (q (w 0xdc403a82de806f 0x8d42bd80e30642 0x3ca01cc531001e 0x2aec5e284670616) (w 0x26246aa830f126e 0x3c001861d0ff2 0xdc01c85090e86 0x2ac04940418372))) (q (q (w 0x1d0c015801b0812 0x11e3fc81b90a12 0x11c028c1750451 0xe400180410c3a) (w 0x1a43fc4041806e 0xc0ba804b0c3a 0x14243a18a990f02 0x10401b802d0072)) (q (w 0xd201cc0670452 0xd652086410c7a 0x24dc28c835b0251 0xe5c1df866509c2) (w 0xb40078003006a 0x1874001402d8072 0x25dc50f8a86806b 0x37643208be48083)))))) (q (q (q (q (q (w 0xf8c0208de5144a 0x3c001802d006e 0xaf201ac0350072 0xb7c6618a2509b6) (w 0x8d42bd8ca30906 0x3c00183e3006a 0xb401c80370a62 0x1bc4084810e805b)) (q (w 0x18743fc85090e86 0x3f5c01b802d0006 0xfc4544402d8006 0xe5429285210f6a) (w 0x29a45444035821a 0x121452087b51daa 0xd60868395006a 0x4340b183390149))) (q (q (w 0xde0078003005a 0x168a00bc0170451 0x32c0198ad705d2 0x280c1c9880100b2) (w 0x37a444140338cde 0x2ec53f8d89110a 0x8c019806b002e 0x12ac29283b50702)) (q (w 0x14243a8810d0a42 0x4a00bc69f0f2a 0x38c00b8353023e 0xc0168035006e) (w 0x25ac5234017801e 0x119c5208e11027a 0x3c0018017006a 0xb40118381021a)))) (q (q (q (w 0xa2001c0031fae 0x3c0108f630a62 0xae200bc2350006 0xb7c001800f0042) (w 0x844f980c48043 0x5e16f80170006 0xfa010c0730005 0xc022819100be)) (q (w 0xb630f80028053 0x3b52019c26b0005 0x10ec7b14035872a 0xc0c88033000a) (w 0x8a400b802100be 0x544483823c8067 0x62c00b8003049a 0xe041388290806f))) (q (q (w 0x1ffa01cc02b01aa 0xc7b1803d0b9e 0x9341d6800b002e 0x3d8c01580d50072) (w 0x840ba8191006e 0xcc0018801002e 0x2e001861f0452 0x93415182f70759)) (q (w 0x6440c580030016 0x5240e3898e8017 0x221c00a40218316 0x214442a835900ae) (w 0x563378a0310b2 0x3fd2005c00b0451 0x169c31283070616 0x62c00b80031b8e))))) (q (q (q (q (w 0x189401f4033801e 0x64400b8003008a 0x2c0c43140378066 0x85424b8a59065e) (w 0x14243a884ab126e 0x226c23388ce807f 0x15f42d38787156e 0x3600687b28083)) (q (w 0x104333803f0406 0x1dcc01b8625004e 0x20040ba80bb0cde 0x5c68385f10006) (w 0xcc007800b0316 0x217a013c0031ec6 0x3aec0e982f30136 0x1ecc04f827d04fe))) (q (q (w 0x5340228625015e 0x2ec05a80e10696 0x1aec385800b0472 0x5c001866f0ee6) (w 0xde0c9889a8067 0x64400b802f0005 0x9f40e98964805f 0xb7414b403f9d76)) (q (w 0x53401f40418fda 0xf402080d70696 0xe43d9800d013e 0x17c017806301aa) (w 0x280c019802b006e 0x2d435d866f0e16 0x2c11c81750176 0x9c00b80031002)))) (q (q (q (w 0x29da013c0031ec6 0x29841a58679008a 0xc00780e10996 0xa6a015c00b002e) (w 0x21413186150cbe 0x9e409b834b1d2e 0xfc0a4814d038e 0x1aec38587b3013e)) (q (w 0x56c0158029002a 0x8e40c580bb002e 0x18947b180b50026 0xc005800f004e) (w 0x27c01f8f78802b 0x1aec38580b50f66 0xd2c022837f0057 0x4c11c80bb01c2))) (q (q (w 0x54010800b016a 0xc00b8027001e 0x27c35b8182805f 0xbc01487b30056) (w 0x9c00980150042 0x2d4007818b0472 0x2c05d8003002e 0x241a007c2410017)) (q (w 0x9ec3c4401382a2 0xb4001800f0016 0x20bc2048c048007 0x1d0c3fc8abb16be) (w 0x3a4137400b8a12 0x222c5998894801f 0x5e4a6869a802b 0x8c09087fd0bf6)))))))) (q (q (q (q (q (q (q (w 0x8603583fd00d6 0x16dc0f085430fd1 0x49c1d783b50b76 0x1a7c3ca80211002) (w 0x1aa2010c0030566 0xd2417c801702de 0x8c09082070ffa 0x84652812700d6)) (q (w 0x66c2b8859b0566 0x185c2be8c6b0366 0x90c30e80070006 0x5e126806b1882) (w 0x1fea010c12113d5 0x9e3f688050f7a 0x3102014c7fd0042 0x2f9c1268029024e))) (q (q (w 0x397c24b40298a62 0x302c3fd83510282 0x3fc08684ab09aa 0x1424489875101f2) (w 0x93410d87850d2e 0x9bc0e98af68057 0x1e6460581411282 0x244c298802b19fa)) (q (w 0x86c3c286970a12 0x934043814f049a 0x63c5f38029003a 0x2c4200ec1750a62) (w 0x7417a819b0262 0x5c0018079000e 0x3747c68f66803b 0xa63f68e2302ca)))) (q (q (q (w 0x1fb401481131c45 0x860108ca48053 0xe62014c0290005 0x1c01481271546) (w 0x32940c78137040e 0x5c00e80790042 0x18406a40218006 0xc00e80210053)) (q (w 0x1fb200ec01702ea 0x384408687b31dde 0x10fa010cf6f1a1e 0xc19c8daf1556) (w 0x102425c84928057 0xac7d787ed1fbe 0x1e4002868706a2 0x1fe428487510042))) (q (q (w 0xc2988af30c3a 0x63c09b801d002e 0x1b9a002c0031ed6 0x6bc17c824d04fe) (w 0x18743fc82a10156 0x5c0ba801b003a 0x140148003000a 0x8a40018175002e)) (q (w 0x1a5c0a0826e800b 0xc3f880e90f0a 0x5e002824d0436 0x1b4c00dc1df11c5) (w 0x143fa401d8cde 0x14400d80028043 0x6e010866f0da6 0x263429b8b8d0131))))) (q (q (q (q (w 0x77c34f8795016e 0xa633786d3166a 0x4bc0a180a31739 0x1b4c59a8029035a) (w 0x3b4c28d824f0cde 0x1fe40aa805100aa 0xd9430e8831026e 0x18400d882d1b0a)) (q (w 0x193400b86290a62 0x1e7c68287430d66 0xc01080051532 0x68c36382b48053) (w 0x5d403f81008057 0x180411487b31062 0x40cc41a8099052a 0x193400b86290036))) (q (q (w 0x93c0028a990f3e 0xc0108ed30a36 0x7200dc8010052 0x763f887f500a2) (w 0x8610f828104dd 0x30dc3e082db0569 0x221c3458e790d92 0x22ec4428aa706a2)) (q (w 0x3e3c02d805515e6 0x13c3f288a30ac2 0x3ba014c66f0da6 0x2fdc44b80ad01e2) (w 0x1dcc34b80210052 0x216c33787850da6 0x7441b88a31e3a 0x1400185310036)))) (q (q (q (w 0x3e7a002c0170c52 0x1b4c4a081c51cf2 0x91200bc1410cde 0x8ac10f801702ea) (w 0x50470d82750436 0x5e05587850d2e 0xe0200dc1410005 0x200400187f1002e)) (q (w 0x1c0cd4005800a 0x27946088243012e 0x185a00bc229049a 0x39e200ec0050b2a) (w 0x226c61b88fb0456 0xb61a688cc8053 0x19bc36988e30052 0xa63c286970042))) (q (q (w 0x2bc40d190070685 0xa40df80d10f82 0x261c33787730b5a 0x193400d80298f0a) (w 0x15f430b401b8006 0xf9c1d8402f8f0e 0xc3c030882d0067 0x1f5401781c30a7e)) (q (w 0x6c8198835009e 0x1fd4001866f0ee6 0xc0028017003a 0x255c03085e28037) (w 0x39543bb401d8006 0x55408281810aa2 0x14c4e78137069a 0x20ac42c82170282)))))) (q (q (q (q (q (w 0x19bc3b9864d0b5a 0x4dc7648868805f 0x13c01680378fc6 0x13201cc14100c2) (w 0x6fc01b80d10a56 0x16b401c8061009e 0x19bc3b986d30c52 0x19340298785130e)) (q (w 0x7401780378fe2 0xc00b801b0c52 0x1baa00bc0050a62 0xf9c2e2813702e6) (w 0x3dac3e78f7d1c32 0x1b4c471804f03a6 0xdbc02880030cde 0x6e00287f10a62))) (q (q (w 0x8413980551e19 0x22a4430828715e2 0x760a087850d2e 0x5043fa806f11f5) (w 0x6c00187850d2e 0x26a461b8210805f 0xebc1a888871cf2 0x5546c283e71112)) (q (w 0x4dc43787e90042 0x154027802f10be 0x50400e805b00c2 0x14c41b780170006) (w 0x1e1434b801b000a 0xebc1a88886805f 0x7ac6c283e71062 0x13c3ea805b1ac2)))) (q (q (q (w 0xbc41d882b1072 0x5c00280030036 0x87c141826e8037 0x5e47308104805f) (w 0x23345e9834d0302 0x19bc3b9889d0a56 0x1e1434b8141005e 0x14ac03785dc805f)) (q (w 0x17cc3c289870ffe 0x1fa201cc003005e 0x184027886f1cba 0xe4803853b0a82) (w 0xc33787730282 0xa540f587f48073 0xf602d8785130e 0x9ca01fc3e711d5))) (q (q (w 0x1a5c01780b3007a 0x21ba017c1410f0a 0x1fa418780610066 0xbc803804f139e) (w 0xc01c866f0ee6 0x161c01889a8805f 0xc63c387290c66 0x20cc1258e330df9)) (q (w 0x358411183a30d26 0x2ebc041805b00aa 0x40cc41c8dd30bba 0x261c01781b11076) (w 0x19bc3c287b10ee6 0x14001801b0d3e 0x1bc13a4017802e 0x50430e87f90156))))) (q (q (q (q (w 0x9d200dc7850d2e 0x1e1434b8141018e 0x58470d402f8006 0x14ec2a88335063e) (w 0x26ba01cc141139e 0x6c001403d8a0a 0xf200bc0170037 0x14ac2ec87e3007e)) (q (w 0x1a4c3bd871d0072 0x31c017822b1cf2 0x19bc3b986290b5a 0x18402d87850d2e) (w 0xbe001804f00aa 0x92481789ab0061 0x1ecc139827500fe 0x3cec466833500e2))) (q (q (w 0xbc43488710a56 0x50402d806100aa 0x19bc3b986290b5a 0xc600187850d2e) (w 0x37e200bc0170fe1 0xcc3fb403f86de 0xf4187803f1cda 0x1dec38e80390bb2)) (q (w 0x18402a8e790d26 0x8ac0ce862900b6 0x1e143b9869704ea 0x16b400181410cde) (w 0xe043f880ab021a 0xce0028531002e 0x14ac059902f0aa1 0xbfa01cc5ad1362)))) (q (q (q (w 0xe201ecc7b15b6 0x1dec01e87f7005e 0x9fc11580611cf2 0x4340a0827304ea) (w 0x1dcc1c087f10156 0xc3c286970cde 0x1600b80050066 0x1b4c47181d305f1)) (q (w 0x9dc00bc1750cde 0x1600180050452 0x1a5c126821b001d 0xc0a080050f0a) (w 0xac59a40058036 0x77c76988e5050a 0x28542c5828e801f 0x396446781c50852))) (q (q (w 0x20e46e98543137e 0x1600287f08037 0x4d4173825d1e89 0xbe19a80888057) (w 0xc3c1da8e9f0e51 0x2d9455c88d90386 0x2502019c66f0ee6 0x15c41d740398282)) (q (w 0x1c9a01ec5c507ce 0x290c246403f841a 0xc9c70840419736 0x3dac10685c30af2) (w 0x86c00482f904ea 0x15d4120829d04aa 0x144ea803902ea 0x1e1434b81410a62))))))) (q (q (q (q (q (q (w 0xf43e740478006 0xf6030804f0fee 0x11c0e982f9059a 0x321c2af40478006) (w 0x1f5472e803f07ce 0x11c030882d009e 0xf201fc1330006 0xc01f82d51822)) (q (w 0x201c4d18804807b 0x36aa01fc27f1002 0x187401f8135002e 0x1ec429887690ff2) (w 0xf428486b30d3e 0x5e00180050176 0x221c30e83a30035 0x2a9c0ba8351003e))) (q (q (w 0x2bcc45d8dab1062 0x20ec41687d5106e 0x340278055002e 0x1405d853100c2) (w 0x1e54123813505c6 0x1b4c34f87bb0f62 0xf43c289870cde 0xfc17c40178006)) (q (w 0xb540ba803903a6 0x1fe430e869f0f62 0x142435980170ed2 0xc00280bb007a) (w 0x12ac7418832802f 0x2a9c1a884971516 0x1f5457988bb1062 0x13c00b883b105a)))) (q (q (q (w 0x14c428480610ea2 0xc01e80050176 0x13c0f587e8802f 0x1fd40f588048037) (w 0x28400680c7003a 0x1405d80030f66 0x7a46374017802e 0x5c3f8401d83be)) (q (w 0xdd422386e4802f 0x199c331849f071e 0x14c42ca81971216 0x15ec5ed82ac803f) (w 0x9c07e403d859a 0xe40e982fd0242 0x18743e7803d02ea 0x13c29887f908c6))) (q (q (w 0x1405d87b30156 0x72013c003002e 0x1fd440086030042 0x3401381410c3a) (w 0x19bc369869f0e0a 0x1fe405087850d2e 0x5c00f87b30156 0x1fdc00280bb0006)) (q (w 0x363f8800300c2 0x23343f485490111 0x1f343ff83e71e76 0xc2c0188c890282) (w 0x50433787730022 0x151404440118006 0x14ea00bcf3b119a 0x1dcc5fb89cf005e))))) (q (q (q (q (w 0x1ffa00ec1410cde 0x4400e8141002e 0x13c030866f0ee6 0x3405d80550f66) (w 0x2332008c003000a 0x21a400fcf3b005e 0x1dcc0a08011004f 0x1543d980610cde)) (q (w 0xc00280bb001a 0x1d641d78f6a8023 0x29f403282e500da 0x5ac04882390486) (w 0x5d401687fe805f 0x1934017802b05aa 0x10401b402b8282 0x1f8c42c83e70052))) (q (q (w 0x1dcc00f81410c9a 0x9a00fc1410cde 0x50400b40278282 0x2164010800e802f) (w 0x9c00f801d002e 0x18402a81410056 0x1c1405d87b3009e 0x1aec37686d50d3e)) (q (w 0x4400187850ee2 0x363f8800d000a 0x3e44588ab17f5 0xa008ce1f0019) (w 0x187c00640179ed6 0x20403f89be803b 0x261c3d9805b03d6 0x1f42aa401f8f0a)))) (q (q (q (w 0x28c300402180f6 0xec1d6824c804f 0x7aa014c03b02ae 0x21fc6da801f0042) (w 0xb22015c05b10fa 0x234024402d86e2 0xc12081750012 0x387c400802f875a)) (q (w 0x14c401686bb0daa 0x77c0194031808a 0x223c44688931296 0xe1c00982e6806f) (w 0x227429580328027 0x9404e40339152 0x1c00181230086 0x9c3ef400781b6))) (q (q (w 0xba00dc05b0036 0x1a043f6801b000e 0x1c2c0ef802b0066 0x174c01b8013009e) (w 0x1b540148625016a 0x1e00180310d76 0x22145fb85cd1145 0x4c00388a110f2)) (q (w 0xa43128011006e 0x7401880030ba6 0x5c022800d002e 0x544544007801a) (w 0xacc004401190fe 0x4e016801906da 0x222440e80c32001 0x25d4800401590fa)))))) (q (q (q (q (q (w 0x28f200dc88110ea 0x6c1f18315183e 0x24000801500ee 0xc485859506a2) (w 0x189400c802d016a 0x2a40f540018a62 0x5600e88048013 0x7c01080090055)) (q (w 0x400a88070be6 0xc31280131c3e 0x14243a88531000e 0x60068017003a) (w 0x2605a8bc710ad 0xb9a009c6250019 0x2224604821b11fe 0x1e144c3889b10fa))) (q (q (w 0x5403b87fc802b 0x173443a40158032 0x7fc03b894b1102 0x6400480150022) (w 0x9544fc82288013 0x6dc57184e10542 0x3a1c2e38307144a 0xec464d832d193a)) (q (w 0x64014800907c6 0xc00380010026 0x600e8017001a 0x39a417e8b151b5d) (w 0x3b540004007821a 0x43401a8dba8013 0x36ec000400d8002 0x43468780068023)))) (q (q (q (w 0x32b45b28892800f 0x33f400387ed0226 0x1e143b880b50ffe 0x20146d28f3a8027) (w 0x1dc400981cb0ffe 0x2bcc06f88010f0a 0x1ac3f88531000a 0x434001800d016a)) (q (w 0x3600b80010046 0x119c27984ab189d 0x1d443a1810d09be 0x1fec73683810a12) (w 0x400b80110012 0x1c6d74009801a 0x22041548888800f 0x32b43ed4013910a))) (q (q (w 0x10bc25b871f1166 0x40042818bb10666 0x3c0098bb3042a 0x1d443a180070016) (w 0x154011806b0a12 0xe0405a87f10156 0x2ecc6888214800f 0x2ac05d80070ff6)) (q (w 0x2405a87f1000a 0xc00685090ea2 0xe7c0008381021a 0xd4408d4007802e) (w 0xcfc3fd8a490812 0x3b5451a84ab099a 0x4448881630a46 0x8c0868e6d07ce))))) (q (q (q (w 0x5c00380010702 0x81405d80048013 0x119c2558c0f0ff6 0x244414f85230156) (w 0x2d40cf87f107c6 0x43400b80070012 0x3f5c000c0010702 0x1e0008dfa800b)) (q (w 0x1fe43fa83b90fe1 0x1c00280e90006 0x386a003c0011ec6 0xe040018141083a) (w 0x36ec16180e90fe2 0x1e0008f63000e 0x46fd8e110381 0x1c05a80030d76))) (q (q (w 0x2600380b50fe2 0x74c0ba827f05d9 0x417e839d05f6 0x5040118e11021a) (w 0x1c05a80090fe2 0x2408690170006 0x5000e 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h7 h12 h31 h51 h55 h59 h61 h76 h79 h94 h95 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u115 := (R u51 Z2594 51)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3919 u12 12) u76 76) u79 79)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have good : Claims4 f s2546415 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z3936 u12 12) u76 76),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1222,Z2065,(R Z2989 u50 50)⟩,⟨⟨(R u1 Z424 1),Z4124,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1395,Z2257,(R u63 Z3273 63)⟩,⟨(R Z723 u94 94),(R (R Z1658 u94 94) u128 128),Z2446,Z3602⟩,⟨Z1039,(R u34 Z1910 34),Z2756,Z3803⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4017,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1241,(R Z2112 u97 97),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R u15 Z524 15),Z4163,(R u15 Z524 15),(R u15 Z524 15)⟩,(R Z1444 u76 76),Z2320,Z3384⟩,⟨Z817,Z1777,(R (R Z2484 u111 111) u128 128),Z3663⟩,⟨(R u18 Z1077 18),(R u7 Z1962 7),Z2794,Z3837⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4054,(R Z244 u71 71),(R Z244 u71 71)⟩,(R Z1283 u81 81),(R u98 Z2154 98),(R u123 Z3105 123)⟩,⟨(R u15 Z621 15),(R (R Z1499 u95 95) u125 125),Z2344,Z3496⟩,⟨(R u51 Z935 51),(R u98 Z1828 98),Z2647,Z3721⟩,⟨(R u7 Z1135 7),Z2019,Z2898,Z3880⟩⟩,⟨⟨⟨(R u15 (R u7 Z320 7) 15),Z4078,(R u15 (R u7 Z320 7) 15),(R u15 (R u7 Z320 7) 15)⟩,(R u82 Z1329 82),(R u123 Z2204 123),(R (R Z3224 u125 125) u128 128)⟩,⟨Z663,Z1526,Z2371,Z3564⟩,⟨(R u18 Z985 18),(R Z1874 u33 33),Z2700,Z3762⟩,⟨Z1192,Z2044,(R (R Z2938 u59 59) u61 61),Z3909⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3944,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1226,Z2076,Z2997⟩,⟨⟨(R u65 Z441 65),Z4131,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1403,Z2276,Z3319⟩,⟨(R u15 (R u7 Z735 7) 15),(R u98 Z1736 98),Z2453,Z3616⟩,⟨(R Z1048 u17 17),(R u34 Z1918 34),Z2767,Z3809⟩⟩,⟨⟨⟨Z194,Z4034,Z194,Z194⟩,Z1248,(R u34 Z2119 34),Z3071⟩,⟨⟨(R u15 Z530 15),Z4167,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1455,(R (R Z2328 u111 111) u125 125),Z3445⟩,⟨(R (R Z824 u76 76) u79 79),(R (R Z1793 u97 97) u115 115),Z2488,Z3683⟩,⟨(R u18 Z1088 18),Z1985,(R Z2804 u114 114),Z3847⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4061,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u18 Z1290 18),(R u98 Z2161 98),Z3112⟩,⟨(R u15 Z631 15),Z1504,Z2357,Z3521⟩,⟨Z948,(R u98 Z1838 98),(R u51 Z2655 51),Z3733⟩,⟨(R (R Z1177 u95 95) u119 119),Z2026,(R (R Z2907 u119 119) u128 128),Z3884⟩⟩,⟨⟨⟨Z396,Z4109,Z396,Z396⟩,Z1344,Z2224,(R (R Z3228 u94 94) u125 125)⟩,⟨(R Z667 u79 79),Z1620,Z2380,Z3577⟩,⟨(R u82 Z1007 82),Z1881,(R (R Z2722 u55 55) u61 61),Z3771⟩,⟨Z1200,Z2051,Z2948,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3950,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1230,(R Z2086 u33 33),Z3004⟩,⟨⟨(R u65 Z449 65),Z4138,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1418 u12 12),Z2294,Z3325⟩,⟨(R u15 Z780 15),Z1751,Z2459,Z3633⟩,⟨Z1063,(R u98 Z1937 98),(R Z2778 u50 50),Z3817⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4040,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1259 u17 17),(R u34 Z2131 34),Z3091⟩,⟨Z558,(R (R Z1470 u31 31) u61 61),Z2332,Z3463⟩,⟨(R u82 Z906 82),(R u34 Z1800 34),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115),Z3691⟩,⟨(R u82 Z1108 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z2872,Z3858⟩⟩,⟨⟨⟨(R u15 (R u7 Z309 7) 15),Z4067,(R u15 (R u7 Z309 7) 15),(R u15 (R u7 Z309 7) 15)⟩,(R u18 Z1302 18),Z2179,Z3195⟩,⟨Z637,Z1509,Z2362,Z3539⟩,⟨(R (R Z966 u81 81) u115 115),Z1852,(R Z2673 u50 50),Z3739⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2031,Z2912,Z3896⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4113,(R Z402 u71 71),(R Z402 u71 71)⟩,(R (R Z1364 u31 31) u59 59),Z2231,(R u63 Z3265 63)⟩,⟨Z694,(R Z1630 u31 31),(R u63 (R u15 Z2392 15) 63),Z3582⟩,⟨(R u82 Z1011 82),Z1894,Z2736,Z3787⟩,⟨Z1211,Z2055,Z2965,(R (R Z3923 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3957,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1234,Z2096,(R Z3015 u114 114)⟩,⟨⟨Z469,Z4159,Z469,Z469⟩,Z1425,(R Z2302 u61 61),Z3335⟩,⟨(R u15 Z787 15),Z1764,Z2476,Z3642⟩,⟨(R Z1070 u81 81),(R u98 Z1944 98),Z2783,Z3829⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4048,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1268,(R u98 Z2145 98),(R Z3096 u59 59)⟩,⟨(R (R Z563 u76 76) u79 79),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2339,Z3489⟩,⟨Z917,(R u34 Z1811 34),(R (R (R u51 Z2615 51) u55 55) u59 59),Z3706⟩,⟨(R u82 Z1121 82),Z2014,(R Z2881 u55 55),Z3868⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4074,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u82 Z1316 82),(R Z2195 u59 59),(R Z3199 u61 61)⟩,⟨Z651,Z1514,Z2367,Z3553⟩,⟨(R u18 Z972 18),Z1866,(R (R Z2694 u114 114) u115 115),Z3756⟩,⟨Z1187,Z2040,Z2932,Z3903⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4120,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u123 Z1376 123),Z2250,(R u63 Z3269 63)⟩,⟨(R Z718 u94 94),(R (R (R Z1654 u94 94) u95 95) u128 128),(R u63 Z2399 63),Z3593⟩,⟨Z1027,(R Z1903 u97 97),(R Z2751 u125 125),Z3794⟩,⟨Z1215,Z2059,Z2972,(R (R Z3929 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3937 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1223,Z2067,(R Z2990 u50 50)⟩,⟨⟨(R u1 Z426 1),Z4128,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1398,Z2261,(R u63 Z3274 63)⟩,⟨(R u15 Z725 15),(R u34 Z1719 34),Z2448,Z3613⟩,⟨Z1043,(R u34 Z1911 34),Z2757,Z3805⟩⟩,⟨⟨⟨Z174,Z4019,Z174,Z174⟩,Z1242,(R Z2114 u97 97),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R u15 Z525 15),Z4164,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1447,(R (R Z2323 u111 111) u125 125),Z3385⟩,⟨Z818,Z1779,(R (R Z2485 u111 111) u128 128),Z3665⟩,⟨(R u18 Z1081 18),(R u7 Z1965 7),Z2795,Z3842⟩⟩,⟨⟨⟨Z275,Z4055,Z275,Z275⟩,(R Z1285 u81 81),(R u98 Z2157 98),(R u123 Z3106 123)⟩,⟨(R u15 Z622 15),Z1501,Z2345,Z3500⟩,⟨(R u51 Z936 51),(R u98 Z1829 98),(R u51 Z2652 51),Z3722⟩,⟨(R u7 Z1141 7),Z2020,Z2901,Z3881⟩⟩,⟨⟨⟨(R u7 Z323 7),Z4103,(R u7 Z323 7),(R u7 Z323 7)⟩,(R Z1337 u94 94),(R u123 Z2210 123),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z664,Z1606,Z2374,Z3572⟩,⟨(R u82 Z997 82),(R Z1875 u33 33),Z2706,Z3763⟩,⟨Z1196,Z2045,(R u123 Z2940 123),Z3913⟩⟩⟩,⟨⟨⟨⟨Z88,Z3945,Z88,Z88⟩,Z1227,Z2077,Z2998⟩,⟨⟨(R u65 Z443 65),Z4132,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1407,Z2281,Z3321⟩,⟨(R (R u15 Z747 15) u31 31),(R u98 Z1739 98),Z2456,Z3619⟩,⟨Z1051,(R u34 Z1922 34),Z2768,Z3810⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4035,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1251,(R u34 Z2122 34),Z3085⟩,⟨(R u15 Z531 15),Z1464,Z2329,Z3456⟩,⟨(R (R Z825 u76 76) u79 79),(R (R Z1795 u97 97) u115 115),(R u51 Z2499 51),Z3684⟩,⟨(R u18 Z1089 18),(R (R Z2005 u111 111) u119 119),(R Z2805 u114 114),Z3848⟩⟩,⟨⟨⟨(R u15 (R u7 Z302 7) 15),Z4062,(R u15 (R u7 Z302 7) 15),(R u15 (R u7 Z302 7) 15)⟩,(R u18 Z1293 18),Z2170,(R Z3123 u128 128)⟩,⟨(R u15 Z632 15),Z1506,Z2358,Z3524⟩,⟨Z949,(R u98 Z1839 98),(R u51 Z2656 51),Z3735⟩,⟨(R (R Z1178 u71 71) u119 119),Z2027,(R (R Z2909 u119 119) u128 128),Z3885⟩⟩,⟨⟨⟨Z399,Z4110,Z399,Z399⟩,Z1349,Z2226,(R (R Z3229 u94 94) u128 128)⟩,⟨(R Z668 u79 79),Z1623,(R u63 Z2385 63),Z3578⟩,⟨(R u82 Z1008 82),Z1886,(R (R Z2724 u55 55) u61 61),Z3773⟩,⟨Z1202,Z2052,(R u123 Z2953 123),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3951,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1231,(R Z2088 u33 33),Z3007⟩,⟨⟨(R u65 Z450 65),Z4139,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1420 u12 12),(R Z2297 u61 61),Z3327⟩,⟨(R u15 Z781 15),(R u51 Z1752 51),Z2460,Z3635⟩,⟨Z1064,(R u98 Z1938 98),(R Z2779 u50 50),Z3823⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4041,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1260 u17 17),(R u34 Z2132 34),(R Z3092 u59 59)⟩,⟨(R (R Z559 u76 76) u79 79),(R (R Z1471 u31 31) u61 61),Z2333,Z3465⟩,⟨(R u82 Z907 82),(R u34 Z1801 34),(R u51 Z2597 51),Z3692⟩,⟨(R u82 Z1109 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z2875,Z3860⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4068,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u18 Z1303 18),Z2185,Z3196⟩,⟨Z638,Z1510,Z2363,Z3540⟩,⟨(R (R Z967 u81 81) u115 115),Z1854,Z2690,Z3741⟩,⟨Z1182,Z2033,Z2920,Z3900⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4114,(R Z403 u71 71),(R Z403 u71 71)⟩,(R (R Z1366 u31 31) u59 59),Z2235,(R u63 Z3266 63)⟩,⟨Z695,(R Z1631 u31 31),(R u63 Z2394 63),Z3586⟩,⟨(R u82 Z1012 82),Z1898,(R (R Z2747 u119 119) u125 125),Z3789⟩,⟨Z1212,Z2056,Z2966,(R (R Z3924 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3958,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1235,Z2102,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z4160,(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,Z1427,Z2307,Z3337⟩,⟨Z791,(R u51 Z1765 51),Z2479,Z3644⟩,⟨(R Z1072 u81 81),(R u98 Z1948 98),Z2787,Z3830⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4049,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1273,(R u98 Z2148 98),(R u123 Z3099 123)⟩,⟨Z618,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2341,Z3491⟩,⟨Z922,(R u34 Z1813 34),(R (R (R u51 Z2616 51) u55 55) u59 59),Z3716⟩,⟨Z1129,Z2016,(R Z2883 u55 55),Z3873⟩⟩,⟨⟨⟨(R u15 (R u7 Z317 7) 15),Z4075,(R u15 (R u7 Z317 7) 15),(R u15 (R u7 Z317 7) 15)⟩,(R u82 Z1322 82),(R Z2196 u59 59),(R Z3200 u61 61)⟩,⟨Z652,Z1515,Z2368,Z3559⟩,⟨(R u18 Z974 18),Z1867,(R (R Z2695 u114 114) u115 115),Z3758⟩,⟨Z1189,Z2041,(R (R Z2933 u59 59) u61 61),Z3906⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4121,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u123 Z1382 123),Z2252,(R u63 Z3270 63)⟩,⟨(R Z720 u94 94),(R (R (R Z1655 u94 94) u95 95) u128 128),(R u63 (R u15 Z2401 15) 63),Z3595⟩,⟨Z1032,(R Z1904 u97 97),(R (R Z2752 u119 119) u125 125),Z3799⟩,⟨Z1216,Z2060,Z2977,(R (R Z3930 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3938 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1224,Z2070,(R Z2991 u50 50)⟩,⟨⟨(R u65 Z437 65),Z4129,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1399,Z2266,Z3317⟩,⟨(R u15 (R u7 Z726 7) 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2449,Z3614⟩,⟨(R Z1044 u17 17),(R u34 Z1916 34),Z2761,Z3806⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4030,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1245,(R Z2115 u97 97),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z528,Z4165,Z528,Z528⟩,Z1452,(R (R Z2325 u111 111) u125 125),Z3422⟩,⟨Z819,Z1781,(R (R Z2486 u111 111) u128 128),Z3670⟩,⟨(R u18 Z1083 18),(R u7 Z1971 7),Z2799,Z3843⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4056,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1286 u81 81),(R u98 Z2158 98),(R u123 Z3107 123)⟩,⟨Z628,Z1502,Z2354,Z3506⟩,⟨(R u51 Z937 51),(R u98 Z1836 98),(R u51 Z2653 51),Z3724⟩,⟨(R (R Z1151 u31 31) u55 55),Z2021,Z2904,Z3882⟩⟩,⟨⟨⟨Z353,Z4104,Z353,Z353⟩,Z1341,(R Z2218 u111 111),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R Z665 u79 79),Z1617,Z2375,Z3574⟩,⟨(R u82 Z998 82),(R Z1877 u33 33),Z2719,Z3764⟩,⟨Z1197,Z2046,(R u123 Z2942 123),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3946,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1228,Z2080,Z3001⟩,⟨⟨(R u65 Z446 65),Z4136,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1412,Z2283,Z3323⟩,⟨Z777,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2457,Z3620⟩,⟨Z1053,(R u98 Z1932 98),Z2769,Z3813⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4038,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1254,(R u34 Z2125 34),Z3086⟩,⟨Z532,(R Z1468 u31 31),Z2330,Z3460⟩,⟨(R (R Z826 u76 76) u79 79),(R (R Z1796 u97 97) u115 115),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3686⟩,⟨(R u18 Z1094 18),(R (R Z2006 u71 71) u111 111),Z2859,Z3849⟩⟩,⟨⟨⟨(R u15 (R u7 Z305 7) 15),Z4063,(R u15 (R u7 Z305 7) 15),(R u15 (R u7 Z305 7) 15)⟩,(R u18 Z1297 18),Z2172,Z3177⟩,⟨(R u15 Z633 15),Z1507,Z2359,Z3525⟩,⟨Z960,(R u98 Z1840 98),Z2664,Z3737⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2028,(R (R Z2910 u119 119) u128 128),Z3886⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4111,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1355,Z2228,(R u63 Z3235 63)⟩,⟨(R Z670 u79 79),(R Z1628 u31 31),(R u63 Z2388 63),Z3579⟩,⟨(R u82 Z1009 82),Z1892,(R (R Z2726 u55 55) u61 61),Z3774⟩,⟨Z1205,Z2053,(R u123 Z2954 123),(R (R Z3918 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3952,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1232,(R Z2089 u33 33),Z3010⟩,⟨⟨(R u65 Z452 65),Z4140,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1421,(R Z2299 u61 61),Z3328⟩,⟨(R u15 Z785 15),(R u51 Z1754 51),Z2472,Z3639⟩,⟨Z1065,(R u98 Z1942 98),Z2781,Z3826⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4045,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1262,(R u34 Z2134 34),(R Z3093 u59 59)⟩,⟨(R (R Z560 u76 76) u79 79),(R (R Z1473 u31 31) u61 61),Z2335,Z3467⟩,⟨(R u82 Z910 82),(R u34 Z1802 34),(R u51 Z2598 51),Z3697⟩,⟨(R u82 Z1114 82),Z2011,Z2878,Z3861⟩⟩,⟨⟨⟨(R u15 (R u7 Z314 7) 15),Z4069,(R u15 (R u7 Z314 7) 15),(R u15 (R u7 Z314 7) 15)⟩,(R u18 Z1306 18),(R Z2191 u59 59),Z3197⟩,⟨Z643,Z1512,Z2364,Z3543⟩,⟨Z970,Z1855,Z2691,Z3745⟩,⟨Z1184,Z2034,Z2921,Z3901⟩⟩,⟨⟨⟨(R Z404 u71 71),Z4115,(R Z404 u71 71),(R Z404 u71 71)⟩,(R (R Z1367 u31 31) u59 59),Z2240,(R u63 Z3267 63)⟩,⟨Z701,Z1649,(R u63 Z2396 63),Z3589⟩,⟨Z1023,(R Z1900 u97 97),(R (R Z2748 u119 119) u125 125),Z3791⟩,⟨Z1213,Z2057,Z2968,(R (R Z3925 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z3959,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1236,Z2103,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4161,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,Z1433,Z2309,Z3339⟩,⟨Z793,(R u51 Z1766 51),(R (R Z2482 u111 111) u128 128),Z3651⟩,⟨(R Z1074 u81 81),(R u98 Z1950 98),Z2788,Z3831⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4050,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1274,(R u98 Z2151 98),(R u123 Z3100 123)⟩,⟨(R u15 Z619 15),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2342,Z3493⟩,⟨(R u51 Z924 51),(R u98 Z1826 98),(R (R (R u51 Z2619 51) u55 55) u59 59),Z3718⟩,⟨Z1130,Z2017,(R Z2884 u55 55),Z3874⟩⟩,⟨⟨⟨(R u15 (R u7 Z318 7) 15),Z4076,(R u15 (R u7 Z318 7) 15),(R u15 (R u7 Z318 7) 15)⟩,(R u82 Z1323 82),Z2198,(R Z3201 u61 61)⟩,⟨Z653,Z1516,Z2369,Z3560⟩,⟨(R u18 Z981 18),Z1868,(R (R Z2696 u114 114) u115 115),Z3759⟩,⟨Z1190,Z2042,(R (R Z2934 u59 59) u61 61),Z3907⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4122,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1388 u95 95),Z2254,(R u63 Z3271 63)⟩,⟨(R Z721 u94 94),(R (R (R Z1656 u94 94) u95 95) u128 128),(R u63 (R u15 Z2402 15) 63),Z3596⟩,⟨Z1037,Z1905,Z2753,Z3800⟩,⟨Z1217,Z2063,Z2978,(R (R Z3931 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3939 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1225,Z2074,Z2992⟩,⟨⟨(R u65 Z440 65),Z4130,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1401,(R Z2273 u76 76),Z3318⟩,⟨(R u15 (R u7 Z729 7) 15),(R u98 Z1735 98),Z2450,Z3615⟩,⟨(R Z1046 u17 17),(R u34 Z1917 34),Z2762,Z3808⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4032,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1247,Z2117,(R u123 (R Z3068 u115 115) 123)⟩,⟨⟨(R u15 Z529 15),Z4166,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1453,(R (R Z2326 u111 111) u125 125),Z3427⟩,⟨Z823,Z1790,(R Z2487 u128 128),Z3682⟩,⟨(R u18 Z1087 18),(R Z1979 u55 55),(R Z2802 u114 114),Z3845⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4060,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1288,(R u98 Z2160 98),Z3111⟩,⟨(R u15 Z630 15),Z1503,Z2356,Z3517⟩,⟨(R Z938 u17 17),(R u98 Z1837 98),(R u51 Z2654 51),Z3726⟩,⟨Z1156,Z2025,(R (R Z2906 u119 119) u128 128),Z3883⟩⟩,⟨⟨⟨Z395,Z4105,Z395,Z395⟩,Z1343,Z2223,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R Z666 u79 79),Z1618,Z2377,Z3575⟩,⟨(R u82 Z1000 82),Z1880,(R (R Z2721 u55 55) u61 61),Z3765⟩,⟨Z1199,Z2047,Z2947,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3949,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1229,Z2083,Z3003⟩,⟨⟨(R u65 Z447 65),Z4137,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1415 u12 12),Z2285,Z3324⟩,⟨(R u15 Z779 15),Z1746,Z2458,Z3632⟩,⟨Z1058,(R u98 Z1936 98),(R Z2776 u50 50),Z3816⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4039,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1256 u17 17),(R u34 Z2128 34),Z3087⟩,⟨(R Z536 u12 12),(R (R Z1469 u31 31) u61 61),Z2331,Z3462⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1799,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115),Z3689⟩,⟨(R u82 Z1103 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z2871,Z3854⟩⟩,⟨⟨⟨(R u15 (R u7 Z308 7) 15),Z4064,(R u15 (R u7 Z308 7) 15),(R u15 (R u7 Z308 7) 15)⟩,(R u18 Z1299 18),Z2174,Z3194⟩,⟨(R u15 Z634 15),Z1508,Z2361,Z3538⟩,⟨(R (R Z965 u81 81) u115 115),Z1850,Z2665,Z3738⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2029,(R Z2911 u128 128),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z401 u71 71),Z4112,(R Z401 u71 71),(R Z401 u71 71)⟩,(R (R Z1363 u31 31) u59 59),Z2229,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z671,(R Z1629 u31 31),(R u63 Z2390 63),Z3581⟩,⟨(R u82 Z1010 82),Z1893,Z2733,Z3786⟩,⟨Z1210,Z2054,(R Z2963 u125 125),(R (R Z3922 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3956,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1233,Z2091,(R Z3013 u114 114)⟩,⟨⟨Z455,Z4158,Z455,Z455⟩,Z1424,(R Z2300 u61 61),Z3333⟩,⟨(R u15 Z786 15),(R u51 Z1763 51),Z2474,Z3641⟩,⟨Z1069,(R u98 Z1943 98),Z2782,Z3828⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4046,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1267,(R u34 Z2137 34),(R Z3094 u59 59)⟩,⟨(R (R Z561 u76 76) u79 79),Z1490,Z2337,Z3488⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1810 34),(R u51 Z2604 51),Z3703⟩,⟨(R u82 Z1115 82),Z2013,(R Z2880 u55 55),Z3866⟩⟩,⟨⟨⟨(R u15 (R u7 Z315 7) 15),Z4070,(R u15 (R u7 Z315 7) 15),(R u15 (R u7 Z315 7) 15)⟩,Z1311,(R Z2193 u59 59),(R Z3198 u61 61)⟩,⟨Z650,Z1513,Z2365,Z3546⟩,⟨(R u18 Z971 18),Z1860,Z2692,Z3749⟩,⟨Z1186,Z2039,Z2922,Z3902⟩⟩,⟨⟨⟨Z406,Z4119,Z406,Z406⟩,(R u123 Z1371 123),(R Z2247 u12 12),(R u63 Z3268 63)⟩,⟨Z706,(R (R Z1653 u94 94) u95 95),(R u63 (R u15 Z2398 15) 63),Z3591⟩,⟨Z1025,(R Z1901 u97 97),(R (R Z2750 u119 119) u125 125),Z3793⟩,⟨Z1214,Z2058,Z2969,(R (R Z3928 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3960,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1239,Z2109,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z512,Z4162,Z512,Z512⟩,Z1438,Z2311,Z3341⟩,⟨Z797,(R Z1768 u33 33),(R Z2483 u111 111),Z3661⟩,⟨Z1076,Z1958,Z2793,Z3835⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4053,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1280,(R u98 Z2152 98),(R u123 Z3101 123)⟩,⟨(R u15 Z620 15),(R (R Z1498 u94 94) u125 125),Z2343,Z3495⟩,⟨(R u51 Z926 51),(R u98 Z1827 98),(R (R (R u51 Z2620 51) u55 55) u59 59),Z3719⟩,⟨(R u7 Z1132 7),Z2018,Z2897,Z3875⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4077,(R u7 Z319 7),(R u7 Z319 7)⟩,(R u82 Z1328 82),(R u123 Z2199 123),Z3220⟩,⟨Z654,Z1525,Z2370,Z3561⟩,⟨(R u18 Z983 18),Z1872,(R (R Z2697 u114 114) u115 115),Z3760⟩,⟨Z1191,Z2043,(R (R Z2935 u59 59) u61 61),Z3908⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4123,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1394,Z2255,(R u63 Z3272 63)⟩,⟨(R Z722 u94 94),(R (R Z1657 u95 95) u128 128),Z2435,Z3598⟩,⟨Z1038,(R u34 Z1906 34),Z2755,Z3801⟩,⟨Z1218,Z2064,Z2981,(R (R Z3935 u12 12) u76 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
