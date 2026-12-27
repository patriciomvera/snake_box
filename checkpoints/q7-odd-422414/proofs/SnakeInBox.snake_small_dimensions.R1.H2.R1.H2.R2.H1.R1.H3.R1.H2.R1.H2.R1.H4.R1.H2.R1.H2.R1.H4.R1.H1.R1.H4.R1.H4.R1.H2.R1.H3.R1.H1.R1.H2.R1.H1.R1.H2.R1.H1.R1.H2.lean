import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2539868 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 103366643826842) (lf 3178821) (lf 17314168838)) (node (lf 10671562903) (lf 6241755211) (lf 86871887822876) (lf 10671562903)) (node (lf 10805829777) (lf 120960977617098) (lf 10805829777) (lf 10805829777)) (node (lf 97318524510375) (lf 1666395090623021106) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 112161729937549) (lf 4228341807) (lf 3408225) (lf 112161729937549)) (node (lf 50029859676187) (lf 12322848423038629232654) (lf 1490998) (lf 50029859676187)) (node (lf 127005338443943) (lf 121510666272924) (lf 127005338443943) (lf 127005338443943)) (node (lf 63225878470707) (lf 208914994790492) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 113260302041231) (lf 1745101) (lf 3424627) (lf 113260302041231)) (node (lf 85837127663781805736280076) (lf 16309199059) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 32438747504683) (lf 194621209395299) (lf 32438747504683) (lf 32438747504683)) (node (lf 12685058197) (lf 3514795) (lf 12685058197) (lf 12685058197))) (node (node (lf 1728663) (lf 13490512009) (lf 3539327) (lf 1728663)) (node (lf 87971601793174) (lf 14564352199) (lf 87971601793174) (lf 87971601793174)) (node (lf 7315234829) (lf 7047274537) (lf 7315234829) (lf 7315234829)) (node (lf 31339772813337) (lf 3244331) (lf 31339772813337) (lf 31339772813337)))) (node (node (node (lf 2617434119) (lf 4094124085) (lf 3342663) (lf 2617434119)) (node (lf 1499287) (lf 14027432139) (lf 128653330300956) (lf 1499287)) (node (lf 10805780625) (lf 1810525) (lf 10805780625) (lf 10805780625)) (node (lf 96218677297294) (lf 1099011914909499570) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 25840603766799) (lf 4228243487) (lf 3539297) (lf 25840603766799)) (node (lf 50029859659787) (lf 114363102445710) (lf 1523770) (lf 50029859659787)) (node (lf 126455515512999) (lf 778271) (lf 126455515512999) (lf 126455515512999)) (node (lf 12550840499) (lf 778303) (lf 12550840499) (lf 12550840499))) (node (node (lf 97316510998665) (lf 1468229558448218118) (lf 3449251) (lf 97316510998665)) (node (lf 8117414157133615939724) (lf 1990867) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 58827026554891) (lf 16242262243) (lf 58827026554891) (lf 58827026554891)) (node (lf 30239992635415) (lf 3244315) (lf 30239992635415) (lf 30239992635415))) (node (node (lf 945853788618670228) (lf 1663051) (lf 102264245534736) (lf 945853788618670228)) (node (lf 1318945) (lf 14094483606) (lf 1318945) (lf 1318945)) (node (lf 12685025453) (lf 129758144512202) (lf 12685025453) (lf 12685025453)) (node (lf 3825655833) (lf 3178801) (lf 3825655833) (lf 3825655833)))) (node (node (node (lf 109962438312073) (lf 4094009373) (lf 3490127) (lf 109962438312073)) (node (lf 84628054252200188107210760) (lf 14832771277) (lf 119857371365406) (lf 84628054252200188107210760)) (node (lf 1482925) (lf 6241869853) (lf 1482925) (lf 1482925)) (node (lf 11879702697) (lf 7852679253) (lf 11879702697) (lf 11879702697))) (node (node (lf 43432789794827) (lf 1548449) (lf 3457383) (lf 43432789794827)) (node (lf 12550643867) (lf 5436465225) (lf 1687630) (lf 12550643867)) (node (lf 7046897705) (lf 1585318752055656528) (lf 7046897705) (lf 7046897705)) (node (lf 16308953267) (lf 3195139) (lf 16308953267) (lf 16308953267))) (node (node (lf 7674638256168252850312) (lf 126457663258823) (lf 3391869) (lf 7674638256168252850312)) (node (lf 17044242358287) (lf 7852433429) (lf 17044242358287) (lf 17044242358287)) (node (lf 129205167038635) (lf 1612345298024710182) (lf 129205167038635) (lf 129205167038635)) (node (lf 101717107957927) (lf 3490079) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 954862087519273109) (lf 12175328519691929477130) (lf 1179664) (lf 954862087519273109)) (node (lf 18143888220177) (lf 729113) (lf 18143888220177) (lf 18143888220177)) (node (lf 15906349229) (lf 7315742765) (lf 15906349229) (lf 15906349229)) (node (lf 12416639129) (lf 3391803) (lf 12416639129) (lf 12416639129)))) (node (node (node (lf 2885902347) (lf 12685058205) (lf 3391835) (lf 2885902347)) (node (lf 7969822190145161576596) (lf 44535523139599) (lf 102266795671606) (lf 7969822190145161576596)) (node (lf 30239724199943) (lf 121510733455517) (lf 30239724199943) (lf 30239724199943)) (node (lf 797232803100295312) (lf 16443408564) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 96217938927759) (lf 103366442483872) (lf 3309933) (lf 96217938927759)) (node (lf 14698143899) (lf 114912858284177) (lf 133055537627226) (lf 14698143899)) (node (lf 15637749927) (lf 1585317652275527712) (lf 15637749927) (lf 15637749927)) (node (lf 7852171285) (lf 3326211) (lf 7852171285) (lf 7852171285))) (node (node (lf 1466517) (lf 7047159881) (lf 3408255) (lf 1466517)) (node (lf 86441664369572064459407374) (lf 14832836821) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1417261) (lf 127558852821158) (lf 1417261) (lf 1417261)) (node (lf 101167352135830) (lf 3309861) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 30238650327047) (lf 119860593524939) (lf 113259898847256) (lf 30238650327047)) (node (lf 88521357631641) (lf 1794139) (lf 88521357631641) (lf 88521357631641)) (node (lf 11142112670088899674150) (lf 1990771) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 11584834534455804051482) (lf 3522875) (lf 11584834534455804051482) (lf 11584834534455804051482))))) (node (node (node (node (lf 1543626759) (lf 103366643761306) (lf 3293509) (lf 1543626759)) (node (lf 12282175639) (lf 6241787981) (lf 102265050841116) (lf 12282175639)) (node (lf 88521223381137) (lf 120960977617050) (lf 88521223381137) (lf 88521223381137)) (node (lf 96768768688294) (lf 134156727894226) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 1171471) (lf 4228341791) (lf 3440993) (lf 1171471)) (node (lf 50029725442059) (lf 113813078204559) (lf 113262180548666) (lf 50029725442059)) (node (lf 127005875314855) (lf 121510263619740) (lf 127005875314855) (lf 127005875314855)) (node (lf 102816619602099) (lf 208914994790460) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 113261375783055) (lf 14228750536) (lf 3252619) (lf 113261375783055)) (node (lf 121508719730837) (lf 133605361361107) (lf 121508719730837) (lf 121508719730837)) (node (lf 58827026571307) (lf 133606435250403) (lf 58827026571307) (lf 58827026571307)) (node (lf 9002857885867424759956) (lf 3547567) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 1466523) (lf 14564335817) (lf 83572547584016) (lf 1466523)) (node (lf 87971601793166) (lf 14497235142) (lf 87971601793166) (lf 87971601793166)) (node (lf 11879686315) (lf 1621353597059530792) (lf 11879686315) (lf 11879686315)) (node (lf 3825655861) (lf 3309867) (lf 3825655861) (lf 3825655861)))) (node (node (node (lf 22541666230281) (lf 4094124077) (lf 3162443) (lf 22541666230281)) (node (lf 12282224791) (lf 14832738507) (lf 1277980) (lf 12282224791)) (node (lf 160532187676712) (lf 6241869909) (lf 160532187676712) (lf 160532187676712)) (node (lf 1450033) (lf 133605831098546) (lf 1450033) (lf 1450033))) (node (node (lf 43432789811215) (lf 11732412989545260630046) (lf 3342691) (lf 43432789811215)) (node (lf 50031738740763) (lf 113813011087502) (lf 133053390143546) (lf 50031738740763)) (node (lf 126456052383911) (lf 6376087631) (lf 126456052383911) (lf 126456052383911)) (node (lf 133603213615283) (lf 25636356158) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 114910844559497) (lf 13893181639) (lf 3187075) (lf 114910844559497)) (node (lf 8117414155484147122316) (lf 16309248211) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 58827831861259) (lf 1892455) (lf 58827831861259) (lf 58827831861259)) (node (lf 11437260579666835947558) (lf 3490077) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 29139004497941) (lf 58829979639883) (lf 113259361976336) (lf 29139004497941)) (node (lf 2214846493) (lf 1777753) (lf 2214846493) (lf 2214846493)) (node (lf 11879686285) (lf 129758144512170) (lf 11879686285) (lf 11879686285)) (node (lf 3825639449) (lf 3424567) (lf 3825639449) (lf 3825639449)))) (node (node (node (lf 1006739467) (lf 12685107381) (lf 3162451) (lf 1006739467)) (node (lf 119309428007049) (lf 15906611405) (lf 1294366) (lf 119309428007049)) (node (lf 12081004712) (lf 761941) (lf 12081004712) (lf 12081004712)) (node (lf 11879702673) (lf 958549) (lf 11879702673) (lf 11879702673))) (node (node (lf 25840603750407) (lf 1515697) (lf 3178857) (lf 25840603750407)) (node (lf 14698127515) (lf 5436465169) (lf 133054732320846) (lf 14698127515)) (node (lf 11879653543) (lf 1585318752055656480) (lf 11879653543) (lf 11879653543)) (node (lf 16308986035) (lf 3227907) (lf 16308986035) (lf 16308986035))) (node (node (lf 7674638256168252833928) (lf 7047028807) (lf 3416479) (lf 7674638256168252833928)) (node (lf 86441664369572614550798358) (lf 14564368595) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 129205167055019) (lf 128108608643271) (lf 129205167055019) (lf 129205167055019)) (node (lf 101717107957911) (lf 3522847) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 1237015) (lf 129206509478091) (lf 85772107743256) (lf 1237015)) (node (lf 2214830105) (lf 14564368537) (lf 2214830105) (lf 2214830105)) (node (lf 15906218125) (lf 1639370194860736556) (lf 15906218125) (lf 15906218125)) (node (lf 12416622745) (lf 3440955) (lf 12416622745) (lf 12416622745)))) (node (node (node (lf 5033517067) (lf 12684992669) (lf 3490139) (lf 5033517067)) (node (lf 7969822190145161560200) (lf 12322848423588720623686) (lf 113261912113206) (lf 7969822190145161560200)) (node (lf 56628540203047) (lf 121510733389981) (lf 56628540203047) (lf 56628540203047)) (node (lf 1466419) (lf 206715971502136) (lf 1466419) (lf 1466419))) (node (node (lf 113810124972175) (lf 178126521466952) (lf 3285391) (lf 113810124972175)) (node (lf 120409073901723) (lf 1728595) (lf 1884262) (lf 120409073901723)) (node (lf 12416524425) (lf 1859683) (lf 12416524425) (lf 12416524425)) (node (lf 12685058227) (lf 3350935) (lf 12685058227) (lf 12685058227))) (node (node (lf 1728661) (lf 14027399367) (lf 3441023) (lf 1728661)) (node (lf 88521357615255) (lf 16443449557) (lf 88521357615255) (lf 88521357615255)) (node (lf 4094009387) (lf 127558852591782) (lf 4094009387) (lf 4094009387)) (node (lf 101167352037526) (lf 3326245) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 10671562903) (lf 128656686547147) (lf 119856968712216) (lf 10671562903)) (node (lf 10805829789) (lf 12765570287955625001034) (lf 10805829789) (lf 10805829789)) (node (lf 11142112670088899674126) (lf 1666395641519816786) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 11584834533905444192282) (lf 3277119) (lf 11584834533905444192282) (lf 11584834533905444192282))))) (node (node (node (node (lf 2617368583) (lf 102816283967642) (lf 3342661) (lf 2617368583)) (node (lf 12282224791) (lf 7315529805) (lf 113260167282716) (lf 12282224791)) (node (lf 10805813401) (lf 120960977551514) (lf 10805813401) (lf 10805813401)) (node (lf 96768768688270) (lf 134156727894194) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 17043571204103) (lf 4228309039) (lf 3490145) (lf 17043571204103)) (node (lf 50031738724379) (lf 114363102478534) (lf 119859250413626) (lf 50031738724379)) (node (lf 127005875364007) (lf 778331) (lf 127005875364007) (lf 127005875364007)) (node (lf 12282405043) (lf 208914994659388) (lf 12282405043) (lf 12282405043))) (node (node (lf 113261375897743) (lf 1630279) (lf 3375481) (lf 113261375897743)) (node (lf 6936696433977169445004) (lf 16309248211) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 32438747488267) (lf 15705358563) (lf 32438747488267) (lf 32438747488267)) (node (lf 1499191) (lf 3383707) (lf 1499191) (lf 1499191))) (node (node (lf 1728667) (lf 15638143177) (lf 85771570872336) (lf 1728667)) (node (lf 87971601760398) (lf 14497235094) (lf 87971601760398) (lf 87971601760398)) (node (lf 12684992683) (lf 15638003880) (lf 12684992683) (lf 12684992683)) (node (lf 31339772715033) (lf 3457327) (lf 31339772715033) (lf 31339772715033)))) (node (node (node (lf 92919001391241) (lf 4094124061) (lf 3342667) (lf 92919001391241)) (node (lf 1253401) (lf 15906480331) (lf 102265185058846) (lf 1253401)) (node (lf 1417385) (lf 6241869901) (lf 1417385) (lf 1417385)) (node (lf 1369121227708629008) (lf 2007157) (lf 1369121227708629008) (lf 1369121227708629008))) (node (node (lf 43433863553039) (lf 1548473) (lf 3408231) (lf 43433863553039)) (node (lf 10404224882845128286218) (lf 1712209) (lf 119860592590926) (lf 10404224882845128286218)) (node (lf 7046766631) (lf 6376087583) (lf 7046766631) (lf 7046766631)) (node (lf 12550856883) (lf 3162371) (lf 12550856883) (lf 12550856883))) (node (node (lf 7674566190327676371080) (lf 15503794375) (lf 3219847) (lf 7674566190327676371080)) (node (lf 8117414157133615890572) (lf 5973385299) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 10994736874783114616842) (lf 1612345848116297766) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 11437260579666835947542) (lf 3359007) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 10537345173) (lf 50033081278475) (lf 119856431841296) (lf 10537345173)) (node (lf 2214846489) (lf 729173) (lf 2214846489) (lf 2214846489)) (node (lf 15906250925) (lf 129758144315562) (lf 15906250925) (lf 15906250925)) (node (lf 12416639157) (lf 3522871) (lf 12416639157) (lf 12416639157)))) (node (node (node (lf 1812062219) (lf 12685107373) (lf 3277139) (lf 1812062219)) (node (lf 6789122479188201341064) (lf 15906480269) (lf 119858445107246) (lf 6789122479188201341064)) (node (lf 1368103) (lf 761933) (lf 1368103) (lf 1368103)) (node (lf 11879686289) (lf 958517) (lf 11879686289) (lf 11879686289))) (node (node (lf 43432789794823) (lf 1515681) (lf 3309929) (lf 43432789794823)) (node (lf 120409073885339) (lf 5436416017) (lf 126458467762266) (lf 120409073885339)) (node (lf 12416524455) (lf 1585318752055590944) (lf 12416524455) (lf 12416524455)) (node (lf 1482805) (lf 3260675) (lf 1482805) (lf 1482805))) (node (node (lf 1237141) (lf 5973352521) (lf 3359103) (lf 1237141)) (node (lf 86441664369572614550798350) (lf 14832804051) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 102266259734699) (lf 127008828350631) (lf 102266259734699) (lf 102266259734699)) (node (lf 100617327796375) (lf 3178789) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 17044108140551) (lf 129207314784459) (lf 86871619387416) (lf 17044108140551)) (node (lf 2214830097) (lf 14564270233) (lf 2214830097) (lf 2214830097)) (node (lf 1433647) (lf 130307900154029) (lf 1433647) (lf 1433647)) (node (lf 12416524441) (lf 3473723) (lf 12416524441) (lf 12416524441)))) (node (node (node (lf 95118293082253) (lf 851282596235411612) (lf 3318163) (lf 95118293082253)) (node (lf 1269787) (lf 12322848423588720623630) (lf 119858981978166) (lf 1269787)) (node (lf 10847144907794660253702) (lf 121510666338508) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 32439284441139) (lf 206715971371064) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 113811198713999) (lf 1679561) (lf 3482023) (lf 113811198713999)) (node (lf 14698373275) (lf 185823505580115) (lf 1917034) (lf 14698373275)) (node (lf 15637881001) (lf 63229100089443) (lf 15637881001) (lf 15637881001)) (node (lf 16443154611) (lf 3449251) (lf 16443154611) (lf 16443154611))) (node (node (lf 1269911) (lf 14564270279) (lf 3473791) (lf 1269911)) (node (lf 88521357615247) (lf 16443482325) (lf 88521357615247) (lf 88521357615247)) (node (lf 4094042157) (lf 127008761233574) (lf 4094042157) (lf 4094042157)) (node (lf 100617260679318) (lf 3211559) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 12282175639) (lf 1679437) (lf 126454038577176) (lf 12282175639)) (node (lf 88521357598865) (lf 12765570287955625000986) (lf 88521357598865) (lf 88521357598865)) (node (lf 11142112670088899641358) (lf 1666395641519816754) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 103916399648939) (lf 3350935) (lf 103916399648939) (lf 103916399648939))))) (node (node (node (node (lf 4764852231) (lf 1548349) (lf 3211591) (lf 4764852231)) (node (lf 1302679) (lf 5436448781) (lf 119857237147676) (lf 1302679)) (node (lf 10805813393) (lf 120410617757850) (lf 10805813393) (lf 10805813393)) (node (lf 96768768655502) (lf 134156727763122) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 43431850270727) (lf 4228309023) (lf 3514795) (lf 43431850270727)) (node (lf 32437673615371) (lf 114363102478478) (lf 128655343566906) (lf 32437673615371)) (node (lf 100067236446375) (lf 778319) (lf 100067236446375) (lf 100067236446375)) (node (lf 133602945179827) (lf 208914457788476) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 97316511015049) (lf 1468216364308684806) (lf 3424633) (lf 97316511015049)) (node (lf 8117414157133615939732) (lf 1794259) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 58827831894059) (lf 16242229475) (lf 58827831894059) (lf 58827831894059)) (node (lf 31339772698647) (lf 3522841) (lf 31339772698647) (lf 31339772698647))) (node (node (lf 1728691) (lf 14564270217) (lf 86871082516496) (lf 1728691)) (node (lf 87421510402190) (lf 14497136790) (lf 87421510402190) (lf 87421510402190)) (node (lf 15906218155) (lf 1925227) (lf 15906218155) (lf 15906218155)) (node (lf 3825655849) (lf 3522863) (lf 3825655849) (lf 3825655849)))) (node (node (node (lf 110511187435657) (lf 4094074909) (lf 3359055) (lf 110511187435657)) (node (lf 84628054252200188107210772) (lf 13758980237) (lf 113260301500446) (lf 84628054252200188107210772)) (node (lf 1482921) (lf 761947) (lf 1482921) (lf 1482921)) (node (lf 11879702701) (lf 958579) (lf 11879702701) (lf 11879702701))) (node (node (lf 25840603750411) (lf 1548465) (lf 3424615) (lf 25840603750411)) (node (lf 10671595675) (lf 5436465229) (lf 126457662455886) (lf 10671595675)) (node (lf 7046832169) (lf 6375989279) (lf 7046832169) (lf 7046832169)) (node (lf 133603213631667) (lf 3187075) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 7674638256168252850316) (lf 15503843527) (lf 3375485) (lf 7674638256168252850316)) (node (lf 1302559) (lf 7852433491) (lf 1302559) (lf 1302559)) (node (lf 102816082665643) (lf 1612345848116068390) (lf 102816082665643) (lf 102816082665643)) (node (lf 11437260579116744491030) (lf 3473695) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 99516339658901) (lf 12175328513094859710474) (lf 126453501706256) (lf 99516339658901)) (node (lf 2214846481) (lf 729161) (lf 2214846481) (lf 2214846481)) (node (lf 12684992653) (lf 129207784521898) (lf 12684992653) (lf 12684992653)) (node (lf 12416639145) (lf 3359035) (lf 12416639145) (lf 12416639145)))) (node (node (node (lf 2885804043) (lf 12685107357) (lf 3359067) (lf 2885804043)) (node (lf 7969714099905612644488) (lf 1695823) (lf 1425454) (lf 7969714099905612644488)) (node (lf 30239724216359) (lf 761885) (lf 30239724216359) (lf 30239724216359)) (node (lf 11879653521) (lf 16443654356) (lf 11879653521) (lf 11879653521))) (node (node (lf 43433863667727) (lf 1450145) (lf 3244397) (lf 43433863667727)) (node (lf 12550660251) (lf 114912858316945) (lf 1785946) (lf 12550660251)) (node (lf 11342766217) (lf 1585318751787155488) (lf 11342766217) (lf 11342766217)) (node (lf 4094107701) (lf 3293443) (lf 4094107701) (lf 4094107701))) (node (node (lf 1269909) (lf 7047094345) (lf 3383707) (lf 1269909)) (node (lf 86441664369572614550765582) (lf 16443416787) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 128654538801323) (lf 127558852821190) (lf 128654538801323) (lf 128654538801323)) (node (lf 101167352135846) (lf 3227941) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 30238650343447) (lf 129207314800843) (lf 102264782405656) (lf 30238650343447)) (node (lf 2214797329) (lf 119311240331416) (lf 2214797329) (lf 2214797329)) (node (lf 25841409253391) (lf 15906472108) (lf 25841409253391) (lf 25841409253391)) (node (lf 11584834534455804051498) (lf 3506491) (lf 11584834534455804051498) (lf 11584834534455804051498)))) (node (node (node (lf 112710479126669) (lf 4228341815) (lf 3375457) (lf 112710479126669)) (node (lf 32437673631771) (lf 12322848423588720590862) (lf 126456051843126) (lf 32437673631771)) (node (lf 100617059377319) (lf 121510666338460) (lf 100617059377319) (lf 100617059377319)) (node (lf 63225610018867) (lf 206715166064696) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 113811198828687) (lf 1745097) (lf 3391859) (lf 113811198828687)) (node (lf 85837127663781805736280084) (lf 185825116192851) (lf 1982578) (lf 85837127663781805736280084)) (node (lf 1400875) (lf 194620672491619) (lf 1400875) (lf 1400875)) (node (lf 16443187381) (lf 3482023) (lf 16443187381) (lf 16443187381))) (node (node (lf 1466519) (lf 15638012103) (lf 3506559) (lf 1466519)) (node (lf 88521357582479) (lf 14832803989) (lf 88521357582479) (lf 88521357582479)) (node (lf 7315365933) (lf 7047274569) (lf 7315365933) (lf 7315365933)) (node (lf 1515577) (lf 3326247) (lf 1515577) (lf 1515577))) (node (node (lf 1253527) (lf 5436448843) (lf 1245208) (lf 1253527)) (node (lf 10805829785) (lf 12765570287955624935450) (lf 10805829785) (lf 10805829785)) (node (lf 11142112669538808283150) (lf 1666395641519685682) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 103366643826858) (lf 3547567) (lf 103366643826858) (lf 103366643826858))))))
set_option maxRecDepth 65536 in
private def p2539868 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf32260c2630485 0xbc423f43cd88ae 0x131615b82a68987 0x98c17b44c7807a) (w 0xbd617a82428993 0x108e22384490845 0x35c1e6c3cd083d 0x117e22f83aa888f)) (q (w 0x35c265c3d10782 0xf1422a83aa899b 0x1152267c445078b 0x11561d5841f08ae) (w 0x115c1f744d1866e 0x100c20e83d887df 0xe721ecc23b0216 0xefc21844cf899e))) (q (q (w 0x762269c3510863 0x9dc18044d5826a 0x136609c836489af 0xaa4144c2890981) (w 0xadc15c824289b7 0x1f40d881d8856f 0x1376031838a8573 0x5e21e9c3c307a5)) (q (w 0xc4424544df8236 0x2ac06a44e1896e 0x136e26d82aa89c7 0xe0a0bdc14702f5) (w 0x139616082e505b6 0x3920dfc1bf0731 0xf940be44e7846a 0xf3e06b83cf077e)))) (q (q (q (w 0x108622884530841 0x392274c08101c1 0x109c21244eb8102 0x13b607f84e8884b) (w 0xfaa208c4270821 0x115c20b43bd877a 0xfc220bc41f07d7 0x116c1d544ef88a6)) (q (w 0xbd617982f488b7 0x7e21dfc3bf07c9 0x10f422e44f18336 0xf9a1f2c3ab07ca) (w 0x4940ee43e78786 0x13ce2298450887b 0x39a1e0c3c107a1 0x100411d43d1807e))) (q (q (w 0x42c1dd83da89eb 0xf6e05b84e88777 0x39a27bc4550669 0x2e407044f98176) (w 0x103e22b840e89f7 0x114c20c4457883e 0x92e12582a88833 0x7fa1e7c229079d)) (q (w 0x7620d1c2130346 0x1f603e84fd835a 0xdb60b2817106d9 0xce2220c4490881) (w 0x11141cf44ff8846 0x140615682a8873f 0xf54281c44b0759 0x524282c10b0002))))) (q (q (q (q (w 0xbc41ce41438286 0x10fe229843e8293 0x2283c14702fd 0xdfa1d6c3af075a) (w 0x2ec18143af871e 0xc9419384ac8a13 0xf0e1e183f88a17 0xbc427f81e90291)) (q (w 0xfe603980e68293 0xc0a27fc11b06a1 0x5a40c2450d817a 0x4cc0c2416982ca) (w 0x6161e181f68267 0x2e405b83250949 0x144619284b48a1f 0x1004209c44b0825))) (q (q (w 0x102e225840a8a27 0x10ba225c2c5060d 0x1354094442f8892 0x135612782aa8893) (w 0xb9228ac2d90485 0xa2c181451784ba 0x146e05c80e68a33 0x1002224c44903b9)) (q (w 0x100611d80010a06 0xc82281c1af03b9 0xb9218fc31f0482 0xb741c14321858a) (w 0xb0e16183030a3b 0xba228fc2770549 0xf3419945178a2e 0x146628c8306879b)))) (q (q (q (w 0x133a290c355068d 0x11541994523871e 0x149e20c84588a4b 0xc0217dc3ab05f6) (w 0x984008452984f6 0x34a09dc13b04c3 0xba2295c0ab0446 0xc3c17f452d849e)) (q (w 0x4ce09981888a5f 0x14aa298c2b1066d 0x11641d545338996 0x14de18b85248a6b) (w 0x116229cc30f0a49 0x11461d5845108a6 0x101411d44598742 0x14ee0d88386880b))) (q (q (w 0x118222ec45d0755 0x7ee1d581fb0786 0xb6c29ec05f05c9 0xfb229fc3830716) (w 0x73423083ed87fe 0x94417145418756 0xe2c0de83988a87 0x4a40eb41bd8706)) (q (w 0x151e1a181bc8a8b 0xd7220bc4170669 0x14d226cc35709b2 0xbfa1f8c3f108a6) (w 0x100c11d44538156 0x9d613a83008807 0xac14e84570669 0x8ee289823a8a93)))))) (q (q (q (q (q (w 0xda220dc4270835 0xfc40fc427984f2 0x144e031830287e3 0x149e1d5852705f9) (w 0xb8a2a5c2170401 0xac06a42e3849e 0x14ae196852a8a9b 0x14e2297c3250a5d)) (q (w 0xedc0004539864a 0xee61dc8000876f 0x21d8c3b10001 0xed400043b38766) (w 0xed61ea810a8003 0x8aa085c3d70215 0x11841d5422b87f6 0xf2e21383ca8757))) (q (q (w 0xec21e3c3ff078d 0x110c1d943b1889a 0x42e221810a8767 0xeda000c43b0001) (w 0x107420143b7883a 0xf5e1fe83de87ab 0xf621dcc3fd0771 0x11221efc35f06c2)) (q (w 0x5940ab43fb80c2 0x14720b2c2050402 0xb5c1c543fd85aa 0xaec1c343ff870a) (w 0x107616482e88807 0x109e22f83c101a5 0xdda216c4f30859 0xda41b7816782ce)))) (q (q (q (w 0x110e03982e68877 0x57c1b983d50871 0xf5613b843a82bf 0xfea21cc2bb05c9) (w 0x101c12443fb80ce 0x8ee11d82be8493 0xdca15fc26b05f5 0xaec17e42fb886e)) (q (w 0xd0c1b44373813a 0xb6c1608382886f 0xc0616383008877 0x113616280b30605) (w 0x11861d284210665 0x97e1ae825f06b1 0xd0c21b828b04f1 0x10de03181d884f3))) (q (q (w 0x10e228ec4510749 0xc64121443980e6 0xa4c0b343198636 0xe9a0b3c36906de) (w 0xb4c144431b8842 0xdbc1ba81548513 0xa44260437586d2 0x18c101442185b2)) (q (w 0x11041bd44c183fe 0x5440ff454f88b6 0xb2c1c54551835e 0x155614882428aa7) (w 0x135a2abc0d105f9 0x102c137455985a6 0xb5c26b426f89ea 0x18417342d785ba))))) (q (q (q (q (w 0x1562205c2e3049e 0x194182455985b2 0xe922adc27709ae 0x99426c455d871e) (w 0x108e211833284cb 0xbfa145c28b0a29 0xb9226cc45f0836 0x13122afc2c90112)) (q (w 0x9cc15244c584e6 0xa9616482e484e7 0xf522b0c1b30409 0x184171437586ea) (w 0x19402e852c85c7 0x996132835687ab 0x3822b1c1b30401 0xc6c1994565810a))) (q (q (w 0xec072431b862e 0x8614780208077 0xb1c17482a3060d 0xa8e0a98204851f) (w 0x61a29cc2f10a71 0x29c1dc45678326 0x15ae05483b68ad3 0x15b610181bb0409)) (q (w 0x6222b7c2c90a59 0x44a095c1330256 0x332099c21b0432 0x60a02bc0c900ae) (w 0x7d408940c98242 0xcb406a418983e6 0x3d424042198142 0x90c16c83028ae3)))) (q (q (q (w 0x15d619484928ae7 0x9742b9c5190ae5 0x146a2bbc2e905ca 0x21c2ba4579810e) (w 0xc1416a85548af7 0x146a12dc25b060e 0x137216ac5750af6 0xa2417344dd8592)) (q (w 0xdc41d142898552 0xb5616a850a8747 0x15d427dc08709f5 0xb9412e82508a37) (w 0x1556163825185d2 0x15f604382c70aed 0x15fe28580b90ae9 0x15fc285857d0ae9))) (q (q (w 0x15f609281da8a17 0x142c2bfc03f0af1 0x160619284b70aea 0x49a2c1c2db0731) (w 0x49e1ab835d0272 0x38209cc325096d 0x9141a84357810e 0xaac12d82a686bb)) (q (w 0xaae28d813884b7 0xe92093c24f024d 0xcec1c68351085a 0xf621a8c38b070e) (w 0xa1c0b082570262 0xe941d381b905a2 0x2fc06083390396 0x10941de844f069e))))))) (q (q (q (q (q (q (w 0xfcc1f784310796 0x6840fc83f507ee 0xc5c10683510972 0xaac04e80e90752) (w 0x160419284950236 0xbac1928487093a 0x112417482e5048a 0x2bc03180650a22)) (q (w 0x160405c83d50a1e 0x36e155857501b6 0x15d406d857b01cd 0x4c621f837e81b7) (w 0x72a0b0c3e702f1 0xa2429641798342 0x136a0dcc24f09aa 0xd6a12bc2d305c2))) (q (q (w 0x36c16a4289849e 0xb560b3830481b7 0x15ca170c17106ed 0xc1617482e5049a) (w 0xaac06f80dd051d 0x4e42ba80db0a16 0x376030838681b7 0x87c0ce820903ed)) (q (w 0x4e619e837c81bf 0x6761b5828d06dd 0xb6016803708cd 0xb4247802908d5) (w 0xa3601b84cc805b 0x12a4249809f0915 0xdac1708202851f 0x6141d54203833a)))) (q (q (q (w 0xc4420b82fe830b 0x2ec10242ab8752 0xe141ff81be85c3 0xd46211839c8673) (w 0x15921adc03f0251 0x9ea1b7c1dd00c6 0xe761838519007e 0x139a1d3c2b30961)) (q (w 0x14b41ad43f38116 0x12a4110849686b7 0x11dc079848287eb 0x94409283f4882f) (w 0x7741f9813506b6 0x4d6045806500c6 0x11ea0eec2f108e5 0x8d4070435b85e2))) (q (q (w 0x87c25081350116 0x9ac14d41358952 0xfce05783568537 0xd5a1fac2c904a1) (w 0x146413d4357816e 0xe742bc427b860e 0x2ee0a980bb058e 0x4d20a4c38f0291)) (q (w 0x12ca09ac23506ae 0xea41a8439d871e 0x10b611284968847 0x11ae24982270941) (w 0xe34201449586ae 0x89e11384928807 0x762259c26b05fd 0xffc1cc43398672))))) (q (q (q (q (w 0x9dc1534385870a 0x12e602f81d687ff 0x134c22e44d583b6 0x29426c44d3867a) (w 0x87c25040a58442 0xdbe042836e843f 0x1366172806703b1 0x20c26c44db8116)) (q (w 0xd14090811289b3 0xc2418184e089cf 0x101401783b88a17 0x114e19684528a1f) (w 0x138a288c32f0a99 0xafa196c223065a 0x9dc12d42bf8656 0xc6e1d4831a84b7))) (q (q (w 0xea60f781ed0225 0x138e0ec806704a1 0x2bc2b2451b826a 0x15ce09a84368a9b) (w 0x97e1ac825f06c9 0x135409a82230925 0x10dc2b24135843e 0x15cc0734365810a)) (q (w 0x21610f803f010a 0x4d4092808b0a35 0x88c2498085043e 0x39e0aa836a810b) (w 0x2161108085092d 0x4d61b5819d06ed 0x68a0cec1530981 0x762088c11102ae)))) (q (q (q (w 0xc5c21141578106 0xe3c25f41a385e2 0x88604481d8843f 0x1452111c2150981) (w 0x108e17282e904ba 0xdaa0d6c1ad0441 0x15720b6c13502da 0x100c1d2443788a2)) (q (w 0x36c21b440385fa 0x3260c880c8886f 0x6840e6445182a6 0x12bc08d849a8a2b) (w 0xcb404f8486895f 0x3cc231451b81aa 0x2140bc456581ea 0x5860b083aa82f3))) (q (q (w 0xfc22b9c2c50aed 0x3740ec43f1810a 0xa541bb40dd8362 0xdde01b83ce852b) (w 0xc721cbc2db072d 0xf3e06380c5003e 0x60a2bac2290925 0x14f20c1c1ff03a2)) (q (w 0xc4c20241d180ce 0xbbc29841ff862a 0x26004811c8a63 0xeee0f381e30775) (w 0x13a225cc4b90af9 0xe407144e9815e 0x38e11884c08073 0xeb218dc0f30635)))))) (q (q (q (q (q (w 0x42c17d44c1814e 0x13cc20c84028217 0x100e03c83ac85f7 0xb4400182550801) (w 0xcd41d282870026 0x2fc06a80d30666 0xf04212844f0182 0x7e41fb83ef0796)) (q (w 0x214106809f062e 0x79c28240138652 0x45c0e540bf80f2 0x3440e740c183ce) (w 0x13041da428782fe 0xa1c1058119022e 0xf9c0fd81f701be 0x2141d583c307da))) (q (q (w 0x466177833081bf 0x61604281470309 0x13c418780ab05f5 0x114a0fbc0850156) (w 0x49425c42d184d6 0xbee01b832c824b 0x1352194c0850789 0x1cc0ed43a5823e)) (q (w 0xf2e0bf80d7022a 0x13321d3c3a708e1 0xacc25643ef8056 0xfde1998337061e) (w 0x143a25cc30f0a39 0x864166827f0066 0x9541e982fd05fe 0x13dc1d585250832)))) (q (q (q (w 0xce05083110a6a 0x1352050c30f08d9 0xf0410c41238246 0x57e142815e84ab) (w 0x13dc20c827f05fd 0xfc2142c30d0a6a 0xf2405642fd8342 0xac408c40ad8766)) (q (w 0x6ae0d582008233 0x121c01b80eb0a35 0xf2625284ad0922 0x11b607580ef08c9) (w 0x12f210cc2190791 0x119a243c4a9028e 0x1232236c46d0ae2 0x120a278c4a3006e))) (q (q (w 0x13ce28d82198432 0x11ec23b82fb08e9 0x3ac239450f88f2 0x3cc240451b81da) (w 0x11e2240c51b08ea 0x15d4279451b85e2 0x12a417d84b689e7 0x143e178850e85f7)) (q (w 0x146c15982f108c5 0x119228ec333066a 0x11ce2b2847301ee 0x86624684f10431) (w 0x1472246c3170915 0x130c199453d861e 0x3bc07b84748acb 0x119c076846281ef))))) (q (q (q (q (w 0x3cc245446781ee 0xf34295457188fe 0x65411c43cd861e 0xf342564579820e) (w 0xc3c25b43cd8946 0x85610a85508af7 0x151c27281d50aa5 0x1546162834304be)) (q (w 0x150a2bec1b10441 0xbda2c0c23f05b6 0x16040df443b8876 0xe1c0e982508b03) (w 0x160616281d38b02 0x6fc12082dd0a51 0xb762a885808483 0xb1416e82410a75))) (q (q (w 0x17c0ed42418afa 0x14a60f7812285bb 0xb14294808904a1 0xb742a242418482) (w 0xb5c0df45298252 0xb142a885290a76 0x1546044852c8a77 0x6f4272805f0aa5)) (q (w 0x14ec2a884e5868a 0xb5c1cc453b858a 0x7bc2a884e501ba 0x904162853b021e) (w 0x14ac1e440dd82ea 0x159421483d30432 0xbea10cc57509c2 0x12c419b842907a6)))) (q (q (q (w 0x155c1e44241874e 0x107c1e983eb09e6 0x138410c85650852 0xd6c1fb42d78aea) (w 0xbee28e853d0142 0xb62ba802d088e 0x8e21ccc51b0799 0xe641bb818b0266)) (q (w 0x1cc08a802d020e 0x1cc10c81d903ae 0x86c2bc437783b2 0xf261aa82e88733) (w 0xe6401643cd83b6 0x93421d402d8432 0x1cc17482e5079a 0xddc0d38113005a))) (q (q (w 0x6fc16d855e8433 0xb2410c81b1070e 0x86607680dd011a 0x902126c0ab0951) (w 0xbec21483d30a1e 0x23416b81130732 0x1cc016424181da 0x90415d82510226)) (q (w 0x2340ba8545034e 0xb610c80ed01ba 0x86401682c903a5 0x37616d8388805b) (w 0xb601681ef0af9 0xb9a0e9c57b0665 0xbc40e9421984ca 0x4ec13382e683a7)))))))) (q (q (q (q (q (q (q (w 0xd0c22440118022 0x1384292413b8672 0x4ec2b783448483 0x5d404481b10672) (w 0xea4110402d805a 0x107209dc1af042a 0xd14044850306aa 0x6bc09d8111070a)) (q (w 0x12da016c175005a 0x28401484a9065a 0x132c22a80a18666 0x4ee29184be8223) (w 0x12c20d7c24f0431 0xb8a10ac575051a 0xdd210cc24f04ca 0xac427a426584ee))) (q (q (w 0xa0c2588313075a 0x99e22a8333066e 0x8d4119801100a1 0x13414a80e68023) (w 0x142c13081070732 0x19c03183cd05d2 0xab41d3801103b2 0x11422a8333066e)) (q (w 0xbc4076808d02ea 0x902026c5750112 0x76411a822d018e 0xc741ea806700b6) (w 0xb4c264851f04e6 0x134296824f05ce 0x15d4076808d05e2 0x8bc028404d8112)))) (q (q (q (w 0x142c1308107018e 0x19c031805905d2 0xab41d3801103b2 0x4619983370612) (w 0xf4c0bf801901a9 0x114008842907ce 0x85403a8267005e 0x15d404480ed011a)) (q (w 0xd2412f811502ea 0x6bc178802d009a 0x224016804d0692 0x76c11680c68023) (w 0x1124094806300b2 0xc2408884e1020e 0x112200cc1750a4a 0xc2400c83fb0a26))) (q (q (w 0x2242ba80ed0a4a 0xb9200cc1750022 0x4400c82eb07f6 0x74a008c1750112) (w 0x76403183fb0606 0x149421283090112 0x48c076857508be 0x460ba801103de)) (q (w 0x4200cc1550269 0x77c09d401185e2 0x442ba808909fa 0xe7a008c2f1005a) (w 0x2ac256402d878a 0x35c069803709e2 0x97417b404d8aea 0x31a028c2e505d2))))) (q (q (q (q (w 0x44249405b820e 0x12a4009848a8023 0x20c0ec819b00eb 0x34e10e8238811b) (w 0x282073c1bb02ad 0xf0415683a70a3e 0xf1422f84d1083e 0x58c26a816d0a42)) (q (w 0x55a050c1750332 0x1cc2134111834a 0x31c024809d012a 0x1494184806d019a) (w 0x41409182390142 0x33610d81128143 0x11fc09181330141 0x2862ba80110afa))) (q (q (w 0x44c008811108fd 0x3bc09184710732 0x11b404640a18142 0x48c0888112811b) (w 0x2340848239032a 0x446008847f0142 0x13a0aac0eb0915 0x13841568277008a)) (q (w 0xdb40b7852509a2 0x15d40ba80e7043a 0x554117808d0212 0x284008847f0222) (w 0x2862438160808b 0x97c08a82390316 0x4cc08281230692 0x442be847f0246)))) (q (q (q (w 0x142a088c0450aea 0x3540ec809d00ce 0x5bc02780230106 0x62c11c80e7043a) (w 0x13441e082ad0142 0x97c08a845f0a4a 0x23408481230692 0x15f423f80450222)) (q (w 0x4440aa85750022 0x3bc01483ca808b 0x286008847e809f 0x11405082eb09b1) (w 0x39e15c80a0808b 0x8e40cc816302d9 0x43400c41118266 0x28404681050222))) (q (q (w 0x5d402280e7068e 0x4340cb80d2811b 0xe6400c40d3821e 0x34c2944019868e) (w 0x424073801901a7 0x23402281750142 0x13e243804e8033 0x12fc25e821f0271)) (q (w 0x39e0ba8528811b 0x252027c04f08e1 0x4dc0ab81d500da 0x11408280e709aa) (w 0xf9c02740e78142 0x15d422f83ab0782 0x42406940198032 0x5d405080e70032)))))) (q (q (q (q (q (w 0x11fa00cc493008a 0x46008801903e2 0x4405081f100f9 0x6629b848a8023) (w 0x11600880fb0a99 0x4400c82eb09b5 0x12a2022c04508e6 0x116022804f810a)) (q (w 0xd9203ec5710a49 0x11602280110202 0x4402280ff06c9 0x1441aa80dc808b) (w 0x8d402240a185d2 0x3941ea804281a7 0x440ba808b01c2 0x4a41b740dd81a6))) (q (q (w 0x5d406980dd01cf 0x34e02281ef0022 0xb242af80a106dd 0x1140f8808b0362) (w 0x39c00880d30202 0x440ba80d30202 0x68a050c04503de 0x11dc2558483071e)) (q (w 0x3760428417010a 0x4ea073c1010a99 0x38403282e505d6 0x40407380dd0116) (w 0x77c0f880a101a6 0xa52022c011008a 0x3e427440a182e6 0x37604281f881a7)))) (q (q (q (w 0x5ea073c0850455 0xcac14d40f9810a 0x4461938530821b 0x4a091c08503f5) (w 0xcbc146401381d6 0x4de11482868253 0xca09cc32503ed 0x3fc2754033864a)) (q (w 0x586042851482ab 0x462060c2250181 0xcac2594119864e 0x5be19284b882c7) (w 0xca094c2290251 0x23425d403381d6 0x8d404584fc811b 0x1141ab80450022))) (q (q (w 0x2d42a540118022 0x22e0b88134808b 0x91a05ac2450885 0x15a41a682530812) (w 0xcf426983ef004a 0x12f425d84710952 0x133422d842f097e 0x8640d74025884e)) (q (w 0x83404f80dc82e3 0x5ce0f783a481bb 0x44a008c011092d 0x7bc1168183029e) (w 0x440d681ed0466 0x3b407b846282f7 0x14d421f808c81ef 0x60416e4183809e))))) (q (q (q (q (w 0xd1c0cd818302da 0x4d4027802482db 0x124c07b81150302 0x7640ab81d700e6) (w 0x5ec1a3836502da 0x440c9818f046e 0x63c0d38112804b 0x4401282210322)) (q (w 0x7ac0ac83d8804b 0x44c1b0835f0626 0xd3c141810508fe 0x134429280190976) (w 0xbac08a82450276 0x6940e881db05d2 0x10bc0b9805f00ce 0x3a4254808508b6))) (q (q (w 0x5ec00880250472 0x6611081b10442 0x1d2012c11f0265 0x8840cd81bb019a) (w 0x6411883650926 0x1d6008817b02e6 0x119c041802503b5 0x441b2807508da)) (q (w 0x44a012c0190462 0x6ec271803d02d2 0x135408f80890442 0x660088019004a) (w 0x4600c81250021 0x5ec02784c30275 0x6600881f103be 0x2241c382db00a1)))) (q (q (q (w 0x64164855f0362 0xf6a008c01103e2 0x59c180401981fa 0x40c04a402584ee) (w 0x40c062407580da 0x2561c784608107 0xf7a066c3fd0639 0xe4c198852f04fe)) (q (w 0xb420f8419072a 0xc3c1e28535099e 0x3de0448572805b 0x143207ec0890aa9) (w 0x3742514103858e 0xa9208ac48f090a 0xb1c13d411f810e 0x1ae035808e824b))) (q (q (w 0x23e25b82d10925 0x4d611e823f0639 0x36c08d83e502fd 0xd0c14980cc8277) (w 0x23c25e40cd84f2 0x1064258811f011f 0xc2406d80850a6a 0x4d41648542823f)) (q (w 0x23a08fc11f019a 0x36c04285350832 0xb6417b80d30962 0xc2408f831f026a) (w 0x9441b980e0811f 0x106425b80db0102 0x362040c0db0a6a 0x9b414c802d017e))))))) (q (q (q (q (q (q (w 0x4e422982090416 0x124c25d84a10156 0x14d420c84ef0962 0x117c21283310782) (w 0x20425b80db010a 0x21417b8011020a 0x23c06680db05d6 0xb64184831f026a)) (q (w 0xd6c292402d823e 0xdc09d408181b6 0x2fe1598548811f 0x58c00a80270159) (w 0x107c20783eb053a 0x36c13582b3066a 0x2b606d80be804f 0x158a05fc2ed0475))) (q (q (w 0x9ac25e40cd8162 0x332069c0db0542 0xc7c01684a9042e 0x2b607780ac805b) (w 0x33625d811b0941 0x12ec250808f0925 0x38606d8526811f 0x35a08fc0db06a1)) (q (w 0x36c19b40d781b6 0x4e606d8332826b 0x36206ac0db01a9 0x36c17f40d981b6) (w 0x56606d833482af 0xa7a0b4c0db0539 0x36c150416d81b6 0x5ee06d84cc82e7)))) (q (q (q (w 0x148a0c0c0db0a49 0x36c2a0418381b6 0x66606d83c4831f 0xeaa0d1c0db099d) (w 0x36c22d41a581b6 0x6b606d8534834f 0x11720d7c0db08bd 0x36c09141b181b6)) (q (w 0x6ee06d84268247 0x13420e9c0db0651 0x36c05241d581b6 0x75e06d854e814b) (w 0x11620ecc0db09ed 0x36c1f841db81b6 0x61606d818483d7 0xa1206fc0db01bd))) (q (q (w 0x36c2b241ed81b6 0x7c606d82fc83df 0x1f2026c0db0099 0x36c008407d81b6) (w 0x25606d80948023 0x6ba06dc0db0a65 0xac06b41f784aa 0x2d605a816c83f3)) (q (w 0x7ee157830d02b1 0x14b204fc09f01a9 0x115c0ac4209858e 0x8661fd8250842b) (w 0x14e04b842100a5 0x194029809305c9 0x24e1e981a480a7 0xbc409c409781b2))))) (q (q (q (q (w 0x98c12e851e81b3 0xa601480d4843b 0xc1a098c1310359 0xc3c09c422184ee) (w 0x2b613580ac8457 0x762111c14f0445 0x21c1e8422d861e 0xaa412e828a845f)) (q (w 0x8441da4233854e 0x93425b420f841e 0x8d60d081228423 0x9ba11bc0b10189) (w 0x1104046423d859a 0x89c04b423f834e 0x2dc1174097819e 0x12c424980850952))) (q (q (w 0x89e00884a1085a 0x33c120c01108d5 0x40401d4227844e 0xb141e483448077) (w 0x7d411c424d8aa6 0x137a084c109032e 0x21404f4197844a 0x136067804c813f)) (q (w 0xca06dc08501b5 0x89409d40338452 0x86604482188277 0x9a047c575011d) (w 0x82c1d14027815a 0xbc40798094815b 0x14e42484095862e 0x1dc24e422988ea)))) (q (q (q (w 0x3b4040425588f6 0x128a040c49108f6 0x97624784ad0156 0x98616481b30715) (w 0x7be0f78425035d 0x12c2131c07f00e9 0x1a2133c493006e 0xac40ff426f80fe)) (q (w 0x5a209ac139026a 0xd0c26e426b84d6 0xb0417982e484e7 0x9fe160853e84f3) (w 0x90a0cbc147032d 0xa8a10ec559043a 0x84c0d542858366 0x8405083688357))) (q (q (w 0xb2c16181bc8143 0x4f412f41bd89ba 0x22c1b5413d86b2 0xd4c02f82e88117) (w 0x128212fc383070e 0x89624b8011044a 0x4424a815301c5 0xfca071c04f044a)) (q (w 0x28c155428781f6 0x1aa051c22704da 0xdc41da83f903c2 0x2741d6820f0636) (w 0x9ac0b18023000e 0x89c05184bd021a 0x90407d84e101c6 0x103c21483c705f2)))))) (q (q (q (q (q (w 0x3a4115841f07d6 0x1ae008804f092a 0x13c24a810108e1 0x12820f0c2410022) (w 0x89c0f082b300d6 0x1222035c2f10022 0x242013c465004e 0x407383f903ca)) (q (w 0x58c0118007013a 0x33c113810d04d6 0x28c0058175097a 0xf1c0428101004e) (w 0x107c1f5840f0852 0x138411382b302b2 0x3a417c824101f6 0x1ac1788011092a))) (q (q (w 0x89c042802703c2 0x40407480e3044a 0x13c24a80fb09c2 0x11fc17c82410022) (w 0x44027849501fe 0x22c0ce40078482 0x8540b4400b82a6 0xc1c18182690612)) (q (w 0x7e401580b4804f 0x13e003847a8057 0x1ae185830d09e9 0x12fa045c14701bd) (w 0x5d409340918aa6 0x24e04980d48147 0xb8205ac0230255 0x12fa071c27b00ce)))) (q (q (q (w 0xfd425f40e78ac2 0x4ae01b8092821b 0x12fa0b1c2c5097d 0xd0c25f419d870e) (w 0x6ce0d984be83c3 0x12fa0f2c3790691 0x112c25f41f98592 0x8561bc8346841f)) (q (w 0x12fa113c547097d 0x158c25f426b889a 0x87e1bc821e84db 0x12fa146c321097d) (w 0xde404642938ae6 0x3de07b84be811b 0xe72016c02d097d 0xde41cb429586f2))) (q (q (w 0x93612684be8537 0x12fa11fc379047d 0x6ac25f426184c2 0x9ce13984be8357) (w 0x12fa12fc25f097d 0x9fc25f4285850a 0x9e613c84be84ff 0xa120dec1bd097d)) (q (w 0x88c0898451042a 0x2c0a980b70ada 0x1e003849c850b 0x38a118c23104d9) (w 0x13a05dc2850176 0x13840f780070292 0x4411783a70176 0x3fc08080fb01d2))))) (q (q (q (q (w 0x1e05b83570462 0x1402027c1a1031d 0x1c12040bb8046 0x73400481ca81c7) (w 0xc6405980c68013 0x5260398292818f 0x3520e6c1e10379 0xc12117c0310152)) (q (w 0x86610c82c70112 0x40e081805f0845 0x11d2107c277041d 0xb6402840d981b2) (w 0x224104405185ca 0xc4425b4231824e 0x9fc11342418302 0x6e20f0c1e103f2))) (q (q (w 0x38c112422780e6 0x1aa042c0850952 0xf04158822f0806 0x2140d781d50302) (w 0xec4158824881c7 0x104403c816902e6 0x5ce04281af02f6 0x124a112c085035d)) (q (w 0x12a40d0848b0026 0x128405c80bd0166 0x68410681ea8027 0x836008801283d7) (w 0x87426b829107fd 0x244146810d068a 0x8c032806300ba 0x124c04e8093041a)))) (q (q (q (w 0x124a048c0850172 0x244049c48b01d6 0x4a048c0b30172 0x244031805d087a) (w 0x8361ea84b08027 0x2740d783c10a22 0x2cc04980910926 0x125a10ec0850172)) (q (w 0xf5412682670ace 0x6bc1e0809f0046 0x2f4254849300ba 0x2e405980930916) (w 0x244139821d08e2 0x83205ec08500c6 0x2f400984970256 0x24c0488493013a))) (q (q (w 0x4e04280b90166 0x130c08f409181ee 0x2e623f81e90612 0x2e405ec0ed0925) (w 0x17c23f819d071a 0xc0c149808700fe 0x2e625081630026 0x2e207bc5830339)) (q (w 0xc1407e40918122 0x3f618282508173 0x19c009805f0aed 0x19c28c8102823f) (w 0x79411841038026 0x23400980910442 0x88404881ad087e 0x6840428013058e))))))))) (q (q (q (q (q (q (q (w 0x12a404880110942 0x24210ec57f041b 0x11fc03b84a9009e 0xb1c08f806900da) (w 0x21410e84930026 0x1a4036847f03d2 0x8c608f82c70026 0x10da124c1e908fd)) (q (w 0x82126c085040e 0x31411c816b0326 0xc1c1818309049a 0x2440ef8249020a) (w 0x15400982c7041a 0x8c4039804f0462 0x8604284a90122 0xf0409f80b5013d))) (q (q (w 0x5c404281af0246 0x6840e2822103ca 0x24c147848b0952 0xb1c10e84930042) (w 0x8610680910026 0x84027c0110941 0x8408f80448043 0x15428c832280ab)) (q (w 0x8400982c70a1a 0x1fc04a847e813f 0x81c04f82df00d2 0x154245811f0402) (w 0x4c163850d0122 0x17c07e40218042 0x40c100405580ce 0x4fc04740958026)))) (q (q (q (w 0x4c1828219040a 0x1cc0ba80210962 0x8425884930252 0x10c00c8070813f) (w 0x13e40e082df0186 0x27c043850900d2 0x5d40098021012a 0x1a610b85708033)) (q (w 0x1a41ed80450125 0x6604a801901d2 0x6424b82a304f5 0x15416380130042) (w 0x12f200cc0210026 0x22405c4045867a 0x15616380210026 0x11fc03b81e9031d))) (q (q (w 0x21425081a10926 0x1b406e848a80d3 0x12840d0806904de 0x4c0d684ef00aa) (w 0x124c04880190952 0x1a604282c7023e 0x13ea038c01309da 0x1a2043c06901f6)) (q (w 0x1c4124408989f6 0x9a049c0550942 0xfe401183a7058e 0x12c4009809302c2) (w 0x69c1de84a90042 0x15425080910032 0x224080808500d2 0xe4238402780d2))))) (q (q (q (q (w 0x122c01380e901e2 0x11fc0348013010e 0x24c0c7402780e2 0x84009804307f2) (w 0x15425081a100d2 0x9c04880190952 0x40427d4019810a 0x66200cc01900d2)) (q (w 0x2bc2464021810a 0xec238402789da 0x8f201cc48b01ea 0x60400d8147056a) (w 0x4ec07081d903da 0x8c01f8497014a 0xa5c01d815508e2 0x60200dc0850976))) (q (q (w 0x6c25b403b810a 0x6405b84a9013a 0x2bc01c80270916 0x128427683d500f6) (w 0x1044069401b8022 0xba413981af048a 0x6403284b7021a 0x8c0f580850962)) (q (w 0x27403d80ff01ca 0x2bc24580b70952 0x6c00884a109da 0x13842b881388037) (w 0x66420f82870986 0x9e04280190036 0x26c030805f01ed 0x414036800d00ea)))) (q (q (q (w 0xc3c01d4039821e 0x10e00c84b7007f 0x79c0c581970215 0x6d411c83e70416) (w 0x6940b781a303b6 0x125c1c68583037e 0x14b4263819d0976 0xb414584a900c6)) (q (w 0x128402b8237018a 0x9f428b82790022 0x7c00c84b7061e 0xb9417a80ef08e2) (w 0x11fc03681f900fe 0x124c075848b01da 0x21402180e9004e 0x4cc0c48038803f))) (q (q (w 0x11c4245801f0436 0x3b407780eb08fe 0x7e01384930086 0xbac261807f05c9) (w 0x5f200fc1f9003e 0x2140bf4039810a 0x15604280d68087 0x72a030c08501a9)) (q (w 0x2140e74069810a 0x1d6042817a80e3 0x63a03dc0850305 0x2140d24087810a) (w 0x24604281a68113 0xafa049c0850361 0x2140dd4095810a 0x27e04281d48137)))))) (q (q (q (q (q (w 0x762052c08503ad 0x2140b740af810a 0x2de04281ec816b 0x38203ec08500f9) (w 0x2140fb40b9810a 0x34e04281308187 0x7ba06ac085047d 0x21411440d7810a)) (q (w 0x206042808081bb 0x4aa014c0850051 0x21401540e1810a 0x396042822c8057) (w 0x22076c0850a0d 0x2141174009810a 0x216042824081e3 0xc0a077c0ef0925))) (q (q (w 0xa0405740f582c6 0x89420882af02d2 0x13d4176803a81ef 0x38c17684f481f7) (w 0x8941e080f10806 0x774270807c81c7 0x2f407980e907e6 0x1f407484fa80fb)) (q (w 0x141203ec47f017a 0x101a05ec141028a 0x7d413140f38762 0x20a006c07d001a) (w 0x44c00e805700a6 0x8e40f9807f00da 0x4cc00680e900fa 0x8cc016401d801a)))) (q (q (q (w 0x31403181c30536 0x12402580c700ae 0x98c04c800f008e 0x44c0f9806f00fe) (w 0x65400680e900fa 0x122c0068133003a 0x11c2006c49301d6 0x1f400d800d01de)) (q (w 0x3e03f810c801b 0x6e173825705d1 0x7604d84390171 0xe8417782ed02bd) (w 0xb601f80e5016a 0x125a023c0350ad1 0x53c24b40498446 0xc405380968097))) (q (q (w 0x79c08e83dd0762 0xfb40d0816100e2 0xee421540538112 0x55a031c34100af) (w 0x38a036c0af0532 0x10940fd84990222 0xc3c036406f844a 0x1b611283c100c2)) (q (w 0x252015c2eb0055 0x8ac2538119017e 0x1f605581fb061e 0x1fe157831502b1) (w 0x20e0a683b707c5 0x27c1e984110055 0xae1598089044a 0x44420282ed0269))))) (q (q (q (q (w 0x4b4004407f80fe 0xf5c1dd839b02f2 0xe3c056808b00fe 0x1e402a40098342) (w 0x1d4023809a812b 0x11c03c83b8808f 0x2660188060812f 0x89420d80ab00d9)) (q (w 0x113c187802c80db 0x92c121402d8042 0x131423e8279056e 0x1cc24f846f00ee) (w 0xfc175801c815b 0xbbc11d401d861e 0xfc05b80b90726 0x25205ac30f005a))) (q (q (w 0x107c03f4095806a 0x36c2568021008e 0x26c20f807c808f 0x129425181e10042) (w 0x15a404c4047808e 0x8420f807f012e 0x1e403ec2250782 0x12b412e801c8133)) (q (w 0x26602380cf0132 0x264252806f0945 0x1fa023c011008e 0x11c027406f8772) (w 0x9740028052808f 0x1d404d804d00e2 0xef411283c1019e 0x72026c1a10122)))) (q (q (q (w 0x1f425640538156 0xd2c026807900a6 0x1ac07d4047808e 0x7ec04a80f1075a) (w 0x11c25284a30222 0x84112841f0782 0x126c036849c808f 0x11e02380110932)) (q (w 0xecc1f080090299 0x7c4030815b002e 0x111420f8079046a 0x8941e081d3089e) (w 0x13d2004c091077a 0x5b426082b10722 0xb9c15d824506fe 0x1104112841105ca))) (q (q (w 0x15a40ff404d8122 0xbac04f803b0562 0x2406880f7009a 0x68403c80730696) (w 0x45c0ae818c8013 0x9c40c280ed01f2 0x29c20683e902e6 0x38407b85690982)) (q (w 0xac1f38009006e 0xbe41a581a10112 0x2602384a900f2 0x107c018803500dd) (w 0x26004802100ea 0xb9417a80b30a31 0x68408a83af0576 0xf0c04884410946))))))) (q (q (q (q (q (q (w 0x51402b402b8112 0x22c06f837d067e 0x24422081a1052a 0x1dc01584788063) (w 0x2402380cf00e6 0xf74018811c8057 0x540f380050762 0x1d404d808700e2)) (q (w 0x68404883bd0056 0x161a580090946 0xec184826b0919 0x11c039828d05d6) (w 0x73413d4009800a 0x11c04d809d02c6 0x160278009000a 0x6841c0833b02e1))) (q (q (w 0x1104039852d0576 0xad420040098122 0x129423480a90616 0xa0c03c803d0012) (w 0xf04030809f0076 0x1cc0dc8023044a 0x26002840b05d6 0x49c19d838f06f5)) (q (w 0x4404884410012 0x14039852d0576 0x2600280730412 0xbac15482ad013d) (w 0x1d4011840b049e 0x260048005002b 0x93c03a80bb013d 0x4400484a08057)))) (q (q (q (w 0x1cc0fc852c8013 0x102c17580090056 0x12da002c00d000a 0xb3c15e4009803a) (w 0x232015c38106fa 0x1404884410342 0x140278345037a 0xcf425d40318422)) (q (w 0x52c00084150056 0xbe40de81a1046a 0x12d2000c0910882 0x4004401d803a) (w 0xd14018809b00f2 0x34002804f097a 0x12c404b807e8003 0x27400082d504ee))) (q (q (w 0x74c20f8215014e 0x1284108802b800a 0x3c06b40318022 0x1410780f50612) (w 0x4018809d0422 0x5c0ad8082801f 0x128400181f1046a 0x26c11283c100c2)) (q (w 0x41b38175001e 0x135c12840038022 0xa34175803b0612 0xc04d807302c6) (w 0x5e000800f000a 0x5c1b380b5096d 0xe00780010006 0x3e09484af00e1))))) (q (q (q (q (w 0x5e40db80c10769 0x12bc01781410806 0x38403081f1046a 0x44132800f0056) (w 0x8941e084970002 0x8540018091077a 0x2f2007c1a1000a 0x5dc0bc81b70182)) (q (w 0x1840f8823500f2 0x68400782110136 0xef411283c1092e 0x12c2007c0030122) (w 0x1d4094802304b6 0x11e200bc09d0292 0xc2426b827505ea 0xa340b182eb0076))) (q (q (w 0x38404d807300ee 0x3842584017802e 0x6c08d835c8057 0xbc031802b015a) (w 0x18403980790046 0x5c10880290136 0x41b38011001e 0x10bc11283c1092e)) (q (w 0x13c00280030122 0x3cc1234001801a 0x4254400380f2 0x156c18480ae8003) (w 0x124a002c51f055a 0xe3c01640018002 0x60138000801f 0x4e4184855b09c1)))) (q (q (q (w 0x125a00bc225084a 0x61c24b401b82a6 0xae0c884968053 0x125a016c121092d) (w 0x5d40b2403189ce 0xde1518496806b 0x125a005c00b092d 0x32424b4007800e)) (q (w 0xf602284ba8077 0x2022c19b0119 0x84c00040478352 0x13e0a88000809b) (w 0x200dc01b0001 0x85c00040538366 0x18e058800080af 0x2035c2010001))) (q (q (w 0x12c000406d840a 0x1be0fe80008097 0x203bc0e70001 0xd4000407d8406) (w 0xde01b8000806b 0x2024c0490001 0x6ac000407f84c2 0x2e00580008107)) (q (w 0x2043c56d0001 0x13842ae4001800e 0x84227820700ae 0x1104022806a800f) (w 0x1c10a800b0122 0xd1403f400b8032 0x2c03b800b0036 0x6400484928017)))))) (q (q (q (q (q (w 0x4006800b013a 0x15e00d81248017 0xf0402a80c304a9 0x5c40054055844a) (w 0x22e01b807783ca 0xa240fc858304bd 0xdc04180310816 0x12c045800b00fe)) (q (w 0x1ac02b80068063 0xc6036801f0062 0x122a01bc01b00ed 0x42402a805100b6) (w 0xac01480230082 0x9ec0898493005a 0x19c02c804700be 0x1bc025801b006e))) (q (q (w 0xc4029800b0062 0xac09e82388053 0x2c0238113005a 0x14a015c06f0096) (w 0xa4074802b03ca 0x44a00dc0310036 0x2c01d80870092 0x6e009800b8036)) (q (w 0x122c17282eb0109 0x2c02e806300ca 0x4008800d0036 0x85401280068003) (w 0xf3c16c81d08017 0x1ac02c810700b6 0x36401980808037 0x6c24584e10902)))) (q (q (q (w 0x44c0848225084a 0x854012800b009e 0x33409b81568017 0x374250808104d2) (w 0x3a4082830902ce 0x89420d80c50196 0x2441de8093077e 0x2200dc06b0336)) (q (w 0x10c038849301a2 0x6c23684a1019a 0xef404983bf042a 0x164035819b0122) (w 0x2c050800700d6 0x4fc10a804f004a 0xd40cd80d4800f 0x12c2003c001000e))) (q (q (w 0x4fc0008007011e 0x1c10a807c800f 0x1c022806c8013 0x1e00480910882) (w 0x260cf81e300d1 0x10d4209856b0579 0xb3412c83630866 0x72403d839b01a6)) (q (w 0x842228117038e 0xe6a005c079071e 0x10c0a181e7025e 0x2600580090072) (w 0x1c026804700d5 0xe1298002800f 0x19417282eb002d 0x26c039826700c6))))) (q (q (q (w 0x27411283c100c2 0x2e2498001000e 0x4e04e80130039 0xf427f80030699) (w 0x38408d80930862 0xf04030802f0136 0x2c009809d044a 0x12842498001000e)) (q (w 0x1e113809a8007 0xd9c00c800f096d 0x12f410f80088017 0xd2c010844507da) (w 0x1d403c808907ce 0x411283c100c2 0x4005800304ce 0xe3c05240098926))) (q (q (w 0x5c4296833b0576 0x52005c07500e6 0x2c011800701a2 0x28a003c0030012) (w 0x14248400b83ca 0x93c20582eb007e 0x2c00380030012 0x128400180010012)) (w 0x7c013800d0022 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2539868 : (runProg 5 (evenMask 217) (s2539868,get4 s2539868 0) p2539868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h55 h56 h59 h61 h67 h69 h73 h95 h96 h107 h123 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u48 := (R (R (R Z4137 u56 56) u112 112) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u60 := (R (R (R Z4163 u56 56) u120 120) u124 124)
  have u62 := (R (R (R Z4164 u56 56) u120 120) u126 126)
  have good : Claims4 f s2539868 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R Z1496 u95 95) u125 125),Z3632,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨(R u107 Z545 107),(R u34 Z1910 34),Z3940,(R u107 Z545 107)⟩,⟨(R u96 Z811 96),(R (R Z2323 u111 111) u125 125),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1156,(R (R Z2938 u59 59) u61 61),Z1156,Z1156⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u63 Z1568 63),Z3759,(R (R Z296 u66 66) u69 69)⟩,⟨Z622,(R Z1984 u55 55),(R (R Z4046 u56 56) u120 120),Z622⟩,⟨Z950,(R (R Z2379 u112 112) u126 126),Z950,Z950⟩,⟨Z1248,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z1248,Z1248⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u98 Z1739 98),Z3837,(R (R Z348 u67 67) u69 69)⟩,⟨Z695,(R u107 Z2093 107),Z695,Z695⟩,⟨Z1025,(R (R (R Z2513 u17 17) u33 33) u50 50),Z1025,Z1025⟩,⟨(R u82 Z1331 82),Z3337,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u98 Z1829 98),Z3886,(R u73 (R u65 Z447 65) 73)⟩,⟨(R (R Z773 u95 95) u111 111),(R u107 Z2198 107),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u18 Z1095 18),(R u60 Z2656 60),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z1397,Z3521,Z1397,Z1397⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u62 Z1507 62),Z3651,(R u1 Z102 1)⟩,⟨(R u107 (R u73 Z554 73) 107),(R u98 Z1932 98),Z3956,(R u107 (R u73 Z554 73) 107)⟩,⟨(R u96 Z820 96),Z2329,(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2962 u123 123),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z308,(R u63 Z1573 63),Z3764,Z308⟩,⟨Z633,(R (R Z2009 u111 111) u119 119),(R (R Z4061 u56 56) u120 120),Z633⟩,⟨(R (R Z966 u67 67) u81 81),(R u63 (R u48 Z2392 48) 63),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R u73 Z1267 73),(R u63 Z3246 63),(R u73 Z1267 73),(R u73 Z1267 73)⟩⟩,⟨⟨Z391,(R (R Z1770 u33 33) u43 43),Z3861,Z391⟩,⟨Z721,(R u107 (R u73 Z2106 73) 107),Z721,Z721⟩,⟨Z1039,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1039,Z1039⟩,⟨Z1355,Z3445,Z1355,Z1355⟩⟩,⟨⟨(R u73 Z455 73),Z1852,Z3902,(R u73 Z455 73)⟩,⟨Z777,(R (R (R u107 Z2222 107) u111 111) u123 123),Z777,Z777⟩,⟨(R u82 Z1113 82),(R (R Z2747 u119 119) u125 125),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u60 Z1404 60),Z3545,(R u60 Z1404 60),(R u60 Z1404 60)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u62 Z1520 62),Z3686,(R (R Z191 u66 66) u67 67)⟩,⟨Z590,(R u98 Z1942 98),Z3971,Z590⟩,⟨(R u82 Z910 82),(R u48 Z2333 48),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u96 Z1213 96),(R u60 Z2968 60),(R u96 Z1213 96),(R u96 Z1213 96)⟩⟩,⟨⟨Z315,(R u128 (R u96 Z1648 96) 128),Z3789,Z315⟩,⟨(R u73 Z650 73),(R u48 Z2016 48),(R (R Z4110 u56 56) u120 120),(R u73 Z650 73)⟩,⟨(R u18 Z985 18),(R (R u48 Z2456 48) u64 64),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u73 Z1277 73),Z3319,(R u73 Z1277 73),(R u73 Z1277 73)⟩⟩,⟨⟨Z404,(R (R Z1795 u67 67) u97 97),Z3874,Z404⟩,⟨Z735,(R u34 Z2137 34),Z735,Z735⟩,⟨Z1058,(R (R Z2620 u55 55) u59 59),Z1058,Z1058⟩,⟨Z1369,Z3465,Z1369,Z1369⟩⟩,⟨⟨(R Z511 u66 66),(R Z1877 u33 33),(R (R Z3914 u56 56) u120 120),(R Z511 u66 66)⟩,⟨Z788,(R u60 (R u48 Z2242 48) 60),Z788,Z788⟩,⟨(R u82 Z1120 82),(R u62 Z2762 62),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u96 Z1426 96),Z3591,(R u96 Z1426 96),(R u96 Z1426 96)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u96 Z1538 96),Z3735,(R u1 Z211 1)⟩,⟨Z614,Z1962,Z4034,Z614⟩,⟨Z934,Z2362,Z934,Z934⟩,⟨(R Z1231 u120 120),(R (R (R Z3017 u114 114) u124 124) u126 126),(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩,⟨⟨Z334,(R u96 (R Z1653 u95 95) 96),Z3816,Z334⟩,⟨(R u73 Z657 73),Z2044,Z4130,(R u73 Z657 73)⟩,⟨(R u82 Z1000 82),(R (R u48 Z2461 48) u64 64),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u18 Z1308 18),Z3327,(R u18 Z1308 18),(R u18 Z1308 18)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u34 Z1813 34),Z3882,(R u73 (R u65 Z440 65) 73)⟩,⟨Z750,(R u98 Z2154 98),Z750,Z750⟩,⟨Z1076,(R (R Z2642 u119 119) u123 123),Z1076,Z1076⟩,⟨(R (R Z1390 u95 95) u123 123),Z3495,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z529,(R (R Z1900 u69 69) u97 97),Z3928,Z529⟩,⟨Z804,Z2276,Z804,Z804⟩,⟨(R Z1151 u55 55),Z2912,(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨(R Z1470 u61 61),Z3596,(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z1497 u95 95) u125 125),Z3639,(R u1 Z99 1)⟩,⟨(R u107 Z548 107),(R u34 Z1916 34),Z3945,(R u107 Z548 107)⟩,⟨Z814,(R (R Z2325 u111 111) u125 125),Z814,Z814⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2959 u123 123) u125 125),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z300,(R u63 Z1569 63),Z3760,Z300⟩,⟨Z627,Z1997,Z4053,Z627⟩,⟨Z952,(R (R Z2381 u112 112) u126 126),Z952,Z952⟩,⟨Z1262,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z1262,Z1262⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3854,(R (R Z349 u67 67) u69 69)⟩,⟨Z716,Z2096,Z716,Z716⟩,⟨Z1027,Z2525,Z1027,Z1027⟩,⟨Z1337,Z3339,Z1337,Z1337⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u98 Z1836 98),Z3895,(R u73 (R u65 Z449 65) 73)⟩,⟨(R (R Z774 u95 95) u111 111),(R (R (R u107 Z2217 107) u111 111) u123 123),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1103 82),(R (R Z2670 u50 50) u56 56),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u60 Z1398 60),Z3524,(R u60 Z1398 60),(R u60 Z1398 60)⟩⟩⟩,⟨⟨⟨Z158,(R u62 Z1509 62),Z3661,Z158⟩,⟨(R u107 Z557 107),(R u98 Z1936 98),(R (R Z3957 u56 56) u120 120),(R u107 Z557 107)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u48 Z2330 48),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1182,(R (R Z2964 u123 123) u125 125),Z1182,Z1182⟩⟩,⟨⟨Z309,(R Z1574 u32 32),Z3774,Z309⟩,⟨Z634,(R (R Z2010 u111 111) u119 119),Z4062,Z634⟩,⟨(R (R Z967 u67 67) u81 81),(R u63 Z2396 63),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨Z1268,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z1268,Z1268⟩⟩,⟨⟨Z398,(R u107 Z1777 107),Z3866,Z398⟩,⟨Z722,(R u73 Z2109 73),Z722,Z722⟩,⟨Z1043,Z2594,Z1043,Z1043⟩,⟨(R Z1363 u59 59),Z3456,(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩,⟨⟨Z471,Z1866,Z3906,Z471⟩,⟨(R u48 Z781 48),Z2223,(R u48 Z781 48),(R u48 Z781 48)⟩,⟨(R u82 Z1114 82),(R (R Z2748 u119 119) u125 125),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u60 Z1410 60),Z3575,(R u60 Z1410 60),(R u60 Z1410 60)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u96 Z1527 96),Z3697,(R u1 Z195 1)⟩,⟨Z611,(R u98 Z1948 98),(R (R Z3977 u56 56) u120 120),Z611⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u62 (R u48 Z2341 48) 62),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u96 Z1216 96),(R u62 (R u60 Z2977 60) 62),(R u96 Z1216 96),(R u96 Z1216 96)⟩⟩,⟨⟨Z317,(R u128 (R u96 Z1650 96) 128),Z3793,Z317⟩,⟨(R u73 Z651 73),(R u48 Z2020 48),Z4111,(R u73 Z651 73)⟩,⟨(R u82 Z997 82),(R (R u48 Z2458 48) u64 64),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u73 Z1280 73),Z3321,(R u73 Z1280 73),(R u73 Z1280 73)⟩⟩,⟨⟨Z405,(R u34 Z1802 34),Z3875,Z405⟩,⟨Z747,(R u98 Z2145 98),Z747,Z747⟩,⟨Z1064,Z2623,Z1064,Z1064⟩,⟨Z1370,Z3467,Z1370,Z1370⟩⟩,⟨⟨Z512,Z1881,Z3918,Z512⟩,⟨(R u48 Z790 48),(R u107 Z2253 107),(R u48 Z790 48),(R u48 Z790 48)⟩,⟨(R u82 Z1121 82),(R (R Z2776 u50 50) u56 56),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u96 Z1432 96),Z3593,(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u96 Z1540 96),Z3739,(R u1 Z213 1)⟩,⟨Z617,(R Z1979 u55 55),Z4038,Z617⟩,⟨Z935,Z2364,Z935,Z935⟩,⟨Z1235,(R (R u60 (R Z3093 u59 59) 60) u64 64),Z1235,Z1235⟩⟩,⟨⟨Z335,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3823,Z335⟩,⟨Z660,Z2064,(R (R Z4154 u56 56) u120 120),Z660⟩,⟨(R u82 Z1010 82),Z2488,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u82 Z1319 82),Z3328,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u98 Z1826 98),Z3883,(R u73 (R u65 Z441 65) 73)⟩,⟨Z751,(R u98 Z2157 98),Z751,Z751⟩,⟨(R u18 Z1081 18),(R (R Z2645 u119 119) u123 123),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3496,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u73 Z539 73),(R (R Z1901 u69 69) u97 97),Z3930,(R u73 Z539 73)⟩,⟨(R u96 Z806 96),(R Z2297 u61 61),(R u96 Z806 96),(R u96 Z806 96)⟩,⟨(R Z1153 u55 55),(R (R Z2933 u59 59) u61 61),(R Z1153 u55 55),(R Z1153 u55 55)⟩,⟨(R Z1473 u61 61),Z3610,(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z1499 u95 95) u125 125),Z3641,(R u1 Z100 1)⟩,⟨(R u73 Z550 73),(R u34 Z1917 34),Z3949,(R u73 Z550 73)⟩,⟨(R u96 Z815 96),(R (R Z2326 u111 111) u125 125),(R u96 Z815 96),(R u96 Z815 96)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2960 u123 123) u125 125),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z305,(R u63 Z1571 63),Z3762,Z305⟩,⟨Z628,(R (R Z2005 u111 111) u119 119),Z4055,Z628⟩,⟨Z961,(R u63 (R u48 Z2385 48) 63),Z961,Z961⟩,⟨(R u73 Z1264 73),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u73 Z1264 73),(R u73 Z1264 73)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1746,Z3858,(R (R Z352 u67 67) u69 69)⟩,⟨Z718,(R u107 Z2102 107),Z718,Z718⟩,⟨Z1037,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1037,Z1037⟩,⟨Z1341,Z3341,Z1341,Z1341⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u98 Z1839 98),Z3896,(R u73 (R u65 Z450 65) 73)⟩,⟨(R (R Z775 u95 95) u111 111),(R (R (R u107 Z2219 107) u111 111) u123 123),(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1107 82),(R (R (R Z2699 u114 114) u120 120) u124 124),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1402,Z3540,Z1402,Z1402⟩⟩⟩,⟨⟨⟨Z184,(R u62 Z1510 62),Z3670,Z184⟩,⟨Z565,(R u98 Z1937 98),Z3965,Z565⟩,⟨(R u82 Z906 82),(R u48 Z2331 48),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R Z1208 u32 32) u56 56),Z2965,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩⟩,⟨⟨Z310,(R u128 (R u96 Z1645 96) 128),Z3786,Z310⟩,⟨(R Z639 u9 9),Z2011,Z4104,(R Z639 u9 9)⟩,⟨(R u18 Z974 18),(R u63 Z2398 63),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u73 Z1273 73),Z3317,(R u73 Z1273 73),(R u73 Z1273 73)⟩⟩,⟨⟨Z401,(R u107 Z1780 107),Z3868,Z401⟩,⟨Z723,(R u34 Z2119 34),Z723,Z723⟩,⟨(R Z1046 u17 17),(R (R Z2616 u55 55) u59 59),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z1364 u59 59),Z3460,(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩,⟨⟨(R u73 Z486 73),Z1867,Z3908,(R u73 Z486 73)⟩,⟨(R u48 Z784 48),(R u60 (R u48 Z2235 48) 60),(R u48 Z784 48),(R u48 Z784 48)⟩,⟨(R u82 Z1115 82),(R (R Z2750 u119 119) u125 125),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u96 Z1421 96),Z3579,(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u96 Z1528 96),Z3703,(R u1 Z205 1)⟩,⟨Z612,(R u98 Z1950 98),Z4024,Z612⟩,⟨Z917,(R u62 (R u48 Z2343 48) 62),Z917,Z917⟩,⟨(R u96 Z1222 96),(R u62 (R u60 Z2978 60) 62),(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨Z318,(R u128 (R u96 Z1651 96) 128),Z3799,Z318⟩,⟨Z654,(R u48 Z2029 48),Z4127,Z654⟩,⟨(R u82 Z998 82),(R (R u48 Z2459 48) u64 64),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1288,Z3323,Z1288,Z1288⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R u34 Z1810 34),Z3880,(R u73 (R u65 Z434 65) 73)⟩,⟨Z748,(R u98 Z2148 98),Z748,Z748⟩,⟨(R (R Z1070 u69 69) u81 81),Z2636,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z1381,Z3488,Z1381,Z1381⟩⟩,⟨⟨Z517,Z1886,Z3919,Z517⟩,⟨(R u48 Z792 48),(R u107 Z2258 107),(R u48 Z792 48),(R u48 Z792 48)⟩,⟨Z1129,Z2789,Z1129,Z1129⟩,⟨(R u96 Z1437 96),Z3594,(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩⟩,⟨⟨⟨Z287,(R Z1551 u126 126),Z3756,Z287⟩,⟨Z618,(R Z1982 u55 55),Z4040,Z618⟩,⟨(R Z940 u17 17),(R (R Z2376 u112 112) u126 126),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1236,(R (R u60 (R Z3094 u59 59) 60) u64 64),Z1236,Z1236⟩⟩,⟨⟨Z336,(R u98 Z1735 98),Z3830,Z336⟩,⟨(R u73 Z663 73),(R (R (R Z2086 u9 9) u33 33) u43 43),(R (R Z4158 u56 56) u120 120),(R u73 Z663 73)⟩,⟨(R u82 Z1011 82),Z2499,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u82 Z1323 82),Z3333,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u98 Z1827 98),Z3884,(R u73 (R u65 Z443 65) 73)⟩,⟨Z752,(R u98 Z2160 98),Z752,Z752⟩,⟨(R u18 Z1087 18),(R (R Z2646 u119 119) u123 123),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3500,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u73 Z541 73),Z1905,Z3934,(R u73 Z541 73)⟩,⟨Z808,(R Z2299 u61 61),Z808,Z808⟩,⟨(R Z1154 u55 55),(R (R Z2934 u59 59) u61 61),(R Z1154 u55 55),(R Z1154 u55 55)⟩,⟨Z1478,Z3613,Z1478,Z1478⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z1500,Z3644,(R u1 Z101 1)⟩,⟨(R u107 (R u73 Z551 73) 107),(R u34 Z1918 34),Z3951,(R u107 (R u73 Z551 73) 107)⟩,⟨(R u96 Z817 96),(R (R Z2328 u111 111) u125 125),(R u96 Z817 96),(R u96 Z817 96)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2961 u123 123) u125 125),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z307,(R u63 Z1572 63),Z3763,Z307⟩,⟨Z632,(R (R Z2008 u111 111) u119 119),Z4060,Z632⟩,⟨(R (R Z964 u67 67) u81 81),(R u63 (R u48 Z2390 48) 63),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨Z1265,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z1265,Z1265⟩⟩,⟨⟨Z385,(R (R Z1768 u33 33) u43 43),Z3860,Z385⟩,⟨Z720,(R u107 (R u73 Z2103 73) 107),Z720,Z720⟩,⟨Z1038,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1038,Z1038⟩,⟨Z1349,Z3439,Z1349,Z1349⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u98 Z1840 98),Z3897,(R u73 (R u65 Z452 65) 73)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R (R u107 Z2221 107) u111 111) u123 123),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1109 82),Z2700,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u60 Z1403 60),Z3543,(R u60 Z1403 60),(R u60 Z1403 60)⟩⟩⟩,⟨⟨⟨Z185,(R u62 Z1519 62),Z3680,Z185⟩,⟨Z588,(R u98 Z1938 98),Z3969,Z588⟩,⟨(R u82 Z907 82),(R u62 (R u48 Z2332 48) 62),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u96 Z1210 96),(R u62 (R u60 Z2966 60) 62),(R u96 Z1210 96),(R u96 Z1210 96)⟩⟩,⟨⟨Z314,(R u128 (R u96 Z1647 96) 128),Z3787,Z314⟩,⟨(R u73 Z645 73),(R u48 Z2013 48),Z4108,(R u73 Z645 73)⟩,⟨(R u18 Z983 18),(R u63 Z2402 63),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1274,Z3318,Z1274,Z1274⟩⟩,⟨⟨Z403,(R u107 Z1789 107),Z3873,Z403⟩,⟨Z724,(R u34 Z2125 34),Z724,Z724⟩,⟨Z1051,(R (R Z2619 u55 55) u59 59),Z1051,Z1051⟩,⟨(R Z1367 u59 59),Z3464,(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩,⟨⟨Z497,(R Z1875 u33 33),Z3912,Z497⟩,⟨(R u48 Z786 48),(R u60 (R u48 Z2240 48) 60),(R u48 Z786 48),(R u48 Z786 48)⟩,⟨(R u82 Z1119 82),(R (R Z2752 u119 119) u125 125),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u96 Z1425 96),Z3589,(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u96 Z1529 96),Z3733,(R u1 Z206 1)⟩,⟨Z613,Z1958,(R (R Z4030 u56 56) u120 120),Z613⟩,⟨Z922,(R u62 (R u48 Z2345 48) 62),Z922,Z922⟩,⟨(R u96 Z1225 96),(R (R (R Z3012 u114 114) u124 124) u126 126),(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨Z320,(R u128 (R u96 Z1652 96) 128),Z3813,Z320⟩,⟨(R u73 Z656 73),Z2041,(R (R Z4129 u56 56) u120 120),(R u73 Z656 73)⟩,⟨(R u82 Z999 82),(R (R u48 Z2460 48) u64 64),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u18 Z1299 18),Z3325,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R u34 Z1811 34),Z3881,(R u73 (R u65 Z437 65) 73)⟩,⟨Z749,(R u98 Z2151 98),Z749,Z749⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2641 u119 119) u123 123),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3491,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z518,Z1892,Z3924,Z518⟩,⟨(R u48 Z795 48),(R (R Z2275 u112 112) u124 124),(R u48 Z795 48),(R u48 Z795 48)⟩,⟨Z1141,(R (R (R Z2805 u114 114) u120 120) u126 126),Z1141,Z1141⟩,⟨(R Z1469 u61 61),Z3595,(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩⟩,⟨⟨⟨Z288,(R u63 Z1566 63),Z3758,Z288⟩,⟨Z621,(R Z1983 u55 55),Z4044,Z621⟩,⟨Z948,(R (R Z2378 u112 112) u126 126),Z948,Z948⟩,⟨Z1239,(R (R u60 (R Z3096 u59 59) 60) u64 64),Z1239,Z1239⟩⟩,⟨⟨Z346,(R u98 Z1736 98),Z3835,Z346⟩,⟨Z694,(R (R (R Z2088 u9 9) u33 33) u43 43),(R (R Z4162 u56 56) u120 120),Z694⟩,⟨Z1023,(R (R (R Z2511 u17 17) u33 33) u50 50),Z1023,Z1023⟩,⟨(R u82 Z1329 82),Z3335,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u98 Z1828 98),Z3885,(R u73 (R u65 Z446 65) 73)⟩,⟨Z755,(R u98 Z2161 98),Z755,Z755⟩,⟨(R u18 Z1094 18),(R u60 Z2655 60),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z1394,Z3506,Z1394,Z1394⟩⟩,⟨⟨(R u107 (R u73 Z542 73) 107),(R u34 Z1906 34),(R (R Z3936 u56 56) u120 120),(R u107 (R u73 Z542 73) 107)⟩,⟨(R u96 Z809 96),(R Z2300 u61 61),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨(R Z1155 u55 55),(R (R Z2935 u59 59) u61 61),(R Z1155 u55 55),(R Z1155 u55 55)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3620,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2539868 ok2539868)
