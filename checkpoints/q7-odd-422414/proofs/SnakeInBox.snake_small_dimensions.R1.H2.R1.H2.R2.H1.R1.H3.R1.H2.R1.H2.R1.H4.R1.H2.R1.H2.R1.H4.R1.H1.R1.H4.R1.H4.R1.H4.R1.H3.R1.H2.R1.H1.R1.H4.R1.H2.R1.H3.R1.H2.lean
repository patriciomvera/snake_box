import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2575404 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 95668115193886) (lf 90119) (lf 90119)) (lf 352291) (lf 9298010295745849426076) (lf 7852679219)) (node (node (lf 112710479093899) (lf 12885450816) (lf 112710479093899) (lf 112710479093899)) (lf 129204361715851) (lf 129207314784459) (lf 3260675)) (node (lf 29138736029715) (lf 797232803100295312) (lf 14564253847) (lf 3408193)) (node (lf 85231410240267290920763402) (lf 35737953558553) (lf 2883676) (lf 3539313))) (node (node (node (lf 4764803079) (lf 12482723875) (lf 4764803079) (lf 4764803079)) (lf 1876137) (lf 680003) (lf 16443662549)) (node (node (lf 3154370575) (lf 16912449603) (lf 3154370575) (lf 3154370575)) (lf 12684992683) (lf 14832771277) (lf 3490065)) (node (lf 100615582834835) (lf 133602810945683) (lf 1777865) (lf 3424585)) (node (lf 120409073868939) (lf 12953526425) (lf 15637995687) (lf 3383707))) (node (node (node (lf 13745036271623) (lf 16912449571) (lf 13745036271623) (lf 13745036271623)) (lf 12282290311) (lf 1876173) (lf 17248887001)) (node (lf 1224988445433233416) (lf 1360113478899384334) (lf 63228026183699) (lf 3178789)) (node (lf 31337759301641) (lf 7852171285) (lf 8191345281055680184474) (lf 3473755)) (node (lf 12684861581) (lf 103366643761306) (lf 1630362445917470762) (lf 85772107743256))) (node (node (node (lf 9597722763) (lf 13087719478) (lf 9597722763) (lf 9597722763)) (lf 15637881001) (lf 12101532535098123534344) (lf 139104664527037)) (node (lf 5570224147) (lf 35737416622097) (lf 7852466261) (lf 3457327)) (node (lf 17044376608787) (lf 3825655831) (lf 121510733455517) (lf 3309929)) (node (lf 10671595665) (lf 106115557187765) (lf 110016824868412175078228012) (lf 10469269532)))) (node (node (node (node (lf 9518817198302440800262) (lf 10603749406) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1400995) (lf 1441187618913452080) (lf 134706483716307)) (node (node (lf 112711552868493) (lf 15369502784) (lf 112711552868493) (lf 112711552868493)) (lf 8633913990596238000266) (lf 1053962173263995074) (lf 3449251)) (node (lf 117108525670547) (lf 1466419) (lf 14966907031) (lf 3522881)) (node (lf 120407194837147) (lf 12416639157) (lf 16309379299) (lf 3252619))) (node (node (node (lf 2617434119) (lf 548899) (lf 2617434119) (lf 2617434119)) (lf 1026919682631073954) (lf 1728707) (lf 16980549845)) (node (node (lf 96216999387271) (lf 128657491050586) (lf 96216999387271) (lf 96216999387271)) (lf 11879686285) (lf 15906480269) (lf 3277079)) (node (lf 10268893319) (lf 133603213598867) (lf 51133398212635) (lf 3408207)) (node (lf 8043618172539877081226) (lf 33539064422427) (lf 127558517047462) (lf 10939924496))) (node (node (node (lf 84122371432583) (lf 105564793733166) (lf 84122371432583) (lf 84122371432583)) (lf 3825541159) (lf 4899528711) (lf 140753864818904)) (node (lf 9731956877) (lf 97318524477583) (lf 14295916691) (lf 3309861)) (node (lf 48932092846089) (lf 16443154611) (lf 1810525) (lf 3318163)) (node (lf 1302559) (lf 35738222026805) (lf 129207851638955) (lf 95667712540696))) (node (node (node (lf 10403045515) (lf 128655075131446) (lf 10403045515) (lf 10403045515)) (lf 58827831894059) (lf 13490512009) (lf 1153060608667254972)) (node (lf 82814444134824463330082835) (lf 3288702993) (lf 16443416787) (lf 3309875)) (node (lf 32437539397651) (lf 11437233557518980268054) (lf 139103053717661) (lf 3457387)) (node (lf 12953313425) (lf 103916399665309) (lf 139104127393965) (lf 102265050841116)))) (node (node (node (node (lf 1597575) (lf 15369224222) (lf 1597575) (lf 1597575)) (lf 434211) (lf 106115557171377) (lf 134156727894226)) (node (node (lf 1140973579) (lf 14630469699) (lf 1140973579) (lf 1140973579)) (lf 4094009387) (lf 1679437) (lf 3383707)) (node (lf 1237015) (lf 63225878437907) (lf 122060287819926) (lf 3227973)) (node (lf 120407060603019) (lf 101717107875993) (lf 893029) (lf 3187075))) (node (node (node (lf 13355786375) (lf 14630469667) (lf 13355786375) (lf 13355786375)) (lf 96218610196615) (lf 696393) (lf 942135)) (node (node (lf 6420178585566483398790) (lf 15705350250) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 15906218125) (lf 22414966798) (lf 3391773)) (node (lf 12282159251) (lf 1482805) (lf 1558296054712582170) (lf 3162451)) (node (lf 10478164998020038606868) (lf 1414162721943142426) (lf 7047028777) (lf 105562780467216))) (node (node (node (lf 900812294652502150) (lf 11677769774) (lf 900812294652502150) (lf 900812294652502150)) (lf 7046897705) (lf 1630343) (lf 140753059381432)) (node (lf 11879456905) (lf 96768768688270) (lf 16309182611) (lf 3326247)) (node (lf 10330573028832560988168) (lf 12685058197) (lf 6241869853) (lf 3473761)) (node (lf 157232243359758) (lf 68723570860085) (lf 1062978719843958954) (lf 13087473688))) (node (node (node (lf 13624369291) (lf 12482797626) (lf 13624369291) (lf 13624369291)) (lf 102816082665643) (lf 15638012041) (lf 2097374)) (node (lf 10403111059) (lf 106114751783085) (lf 14564368533) (lf 3359035)) (node (lf 50031738724379) (lf 100617327796375) (lf 1135028616763703452) (lf 3342701)) (node (lf 12953264273) (lf 139100906021021) (lf 7315726385) (lf 119857237147676)))) (node (node (node (node (lf 1335443) (lf 11677319203) (lf 1335443) (lf 1335443)) (lf 1417379) (lf 1153027620096901296) (lf 2007157)) (node (node (lf 3154255887) (lf 15704342595) (lf 3154255887) (lf 3154255887)) (lf 7315267629) (lf 14027432139) (lf 3326217)) (node (lf 30238247673863) (lf 100617462112403) (lf 5973286937) (lf 3162439)) (node (lf 102815008776331) (lf 12953526453) (lf 1941733) (lf 3416479))) (node (node (node (lf 11208417415) (lf 15704342563) (lf 11208417415) (lf 11208417415)) (lf 11342766215) (lf 1745091) (lf 17248985273)) (node (node (lf 783713206245908614) (lf 16913309820) (lf 783713206245908614) (lf 783713206245908614)) (lf 26941189316623) (lf 14027423888) (lf 3440927)) (node (lf 12282159239) (lf 3825639445) (lf 121510733373595) (lf 3211609)) (node (lf 14832345243) (lf 102816351084699) (lf 15638012073) (lf 15369109520))) (node (node (node (lf 2885804043) (lf 138550143057966) (lf 2885804043) (lf 2885804043)) (lf 15637749927) (lf 4899528713) (lf 1711436585663037500)) (node (lf 1812111379) (lf 35737416622125) (lf 5973385299) (lf 3309867)) (node (lf 14563877013) (lf 1499191) (lf 6241755165) (lf 3195235)) (node (lf 14966579355) (lf 68723839311925) (lf 7315742797) (lf 128653061865496))) (node (node (node (lf 9887797121271134789642) (lf 15369453626) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 129205167038635) (lf 7181393995) (lf 3162371)) (node (lf 14161240211) (lf 106114751783057) (lf 14564352199) (lf 3277117)) (node (lf 50029859659787) (lf 100617260679318) (lf 14967070879) (lf 3441009)) (node (lf 105563720712336) (lf 139101174472861) (lf 24696913968) (lf 133051376877596))))) (node (node (node (node (node (lf 155655) (lf 100066161770526) (lf 155655) (lf 155655)) (lf 417827) (lf 9298023808193998979228) (lf 64329148424243)) (node (node (lf 112711552835723) (lf 13087801408) (lf 112711552835723) (lf 112711552835723)) (lf 129205167022219) (lf 120410282221707) (lf 3293443)) (node (lf 10182981059645284720658) (lf 864788446912544912) (lf 14967005383) (lf 3440961)) (node (lf 87421711769747) (lf 35737953542169) (lf 2883672) (lf 3277173))) (node (node (node (lf 1543626759) (lf 12483584058) (lf 1543626759) (lf 1543626759)) (lf 1482925) (lf 811075) (lf 16443662517)) (node (node (lf 87420906365067) (lf 16913031292) (lf 87420906365067) (lf 87420906365067)) (lf 11611234445) (lf 15906513101) (lf 3522833)) (node (lf 10268893331) (lf 102816619585683) (lf 14564270233) (lf 3162443)) (node (lf 6862900449933387776138) (lf 12416524441) (lf 15235342503) (lf 83572547584016))) (node (node (node (lf 40133852209159) (lf 16912769148) (lf 40133852209159) (lf 40133852209159)) (lf 6715398561535624495238) (lf 1876181) (lf 17248886969)) (node (lf 1225005488064806924) (lf 1360112928808026126) (lf 12470512450370236071954) (lf 3195173)) (node (lf 48929945346057) (lf 12416622771) (lf 999920078253867162) (lf 3490139)) (node (lf 14832607389) (lf 846779546229620890) (lf 1630362445917274154) (lf 86871619387416))) (node (node (node (lf 10403029131) (lf 119858981978166) (lf 10403029131) (lf 10403029131)) (lf 15637749897) (lf 14027399367) (lf 1153060609204256988)) (node (lf 3422773267) (lf 4362477615) (lf 5973385237) (lf 3506479)) (node (lf 17044376608779) (lf 3691405351) (lf 139103053766861) (lf 3342697)) (node (lf 12953313437) (lf 106115557187757) (lf 139104127639757) (lf 10940022812)))) (node (node (node (node (lf 1138823) (lf 13087522846) (lf 1138823) (lf 1138823)) (lf 1466531) (lf 175926223011896) (lf 134706483716275)) (node (node (lf 112711552966797) (lf 128655746220096) (lf 112711552966797) (lf 112711552966797)) (lf 8633913991695749628042) (lf 981896882577490058) (lf 3482023)) (node (lf 954862087250813074) (lf 32439284441139) (lf 122060287918278) (lf 3547567)) (node (lf 102814874558611) (lf 106115288719529) (lf 8929278099347788546210) (lf 3277175))) (node (node (node (lf 4764917767) (lf 1597475) (lf 4764917767) (lf 4764917767)) (lf 1368103) (lf 1859779) (lf 16980549813)) (node (node (lf 96217938927759) (lf 133055537627226) (lf 96217938927759) (lf 96217938927759)) (lf 15906250925) (lf 8707854109071898132620) (lf 3424537)) (node (lf 12282175639) (lf 6863008549520194945170) (lf 50033349713947) (lf 3457359)) (node (lf 1286173) (lf 1414163272303001642) (lf 15570878630) (lf 95667175669776))) (node (node (node (lf 92919001391241) (lf 11677491246) (lf 92919001391241) (lf 92919001391241)) (lf 7046766631) (lf 1468213065706651654) (lf 140753864818872)) (node (lf 9731956873) (lf 96218744414351) (lf 133605361361107) (lf 3326245)) (node (lf 10330428896601853558792) (lf 12685090997) (lf 6241869909) (lf 3375457)) (node (lf 17044242358287) (lf 35738222026797) (lf 129758144512202) (lf 100065759117336))) (node (node (node (lf 11476787339) (lf 133053121708086) (lf 11476787339) (lf 11476787339)) (lf 90067113590792198824411146) (lf 14564335817) (lf 1139544861982818492)) (node (lf 10403094675) (lf 35737416572945) (lf 14295916693) (lf 3359031)) (node (lf 50029725442067) (lf 101717107957927) (lf 139103053652125) (lf 3506539)) (node (lf 10537345169) (lf 139100906021045) (lf 1135037413930598572) (lf 105563585773596)))) (node (node (node (node (lf 1204363) (lf 128653464518686) (lf 1204363) (lf 1204363)) (lf 368681) (lf 12953559217) (lf 134156727894194)) (node (node (lf 1140973575) (lf 14631329882) (lf 1140973575) (lf 1140973575)) (lf 7315234859) (lf 6241755211) (lf 3424519)) (node (lf 17044108140563) (lf 92487031301390908245950482) (lf 122059885166742) (lf 3260741)) (node (lf 120409073885339) (lf 12416639145) (lf 958565) (lf 3219847))) (node (node (node (lf 10134610055) (lf 14631067738) (lf 10134610055) (lf 10134610055)) (lf 11745435815) (lf 11953940565911115726914) (lf 25099649078)) (node (node (lf 711647915559436422) (lf 16241279077) (lf 711647915559436422) (lf 711647915559436422)) (lf 8707709976289488486540) (lf 22414934030) (lf 3522845)) (node (lf 100615985488007) (lf 4094074931) (lf 1558295504352788506) (lf 3277139)) (node (lf 10478164998020038606860) (lf 103916399648939) (lf 1621353596925313064) (lf 9664225296))) (node (node (node (lf 1138699) (lf 15369355310) (lf 1138699) (lf 1138699)) (lf 11879653543) (lf 1646665) (lf 2072701)) (node (lf 14027202705) (lf 96768768655502) (lf 133605361344659) (lf 3162411)) (node (lf 10268893321) (lf 16443220149) (lf 68725718605853) (lf 3490145)) (node (lf 157232243326990) (lf 68723570860077) (lf 129207784521898) (lf 119856968712216))) (node (node (node (lf 13624500363) (lf 13087752250) (lf 13624500363) (lf 13624500363)) (lf 96218878664843) (lf 1663051) (lf 2105597)) (node (lf 12013723795) (lf 97318524526737) (lf 16443482325) (lf 3391803)) (node (lf 32437673615379) (lf 101167352135846) (lf 1135028616763637916) (lf 3285391)) (node (lf 86871888822416) (lf 139101174472885) (lf 24696946792) (lf 10469810204)))) (node (node (node (node (lf 1597587) (lf 11678277678) (lf 1597587) (lf 1597587)) (lf 1482915) (lf 1597507) (lf 68727329415221)) (node (node (lf 2080497675) (lf 15705071722) (lf 2080497675) (lf 2080497675)) (lf 7315365933) (lf 14832738507) (lf 3195149)) (node (lf 30238650327047) (lf 133602945179827) (lf 1549287205720621080) (lf 3211591)) (node (lf 120407194820747) (lf 12416622745) (lf 2007269) (lf 3473789))) (node (node (node (lf 13355901063) (lf 15704809578) (lf 13355901063) (lf 13355901063)) (lf 100617059360903) (lf 1679561) (lf 16443580633)) (node (node (lf 783713206178758790) (lf 133056611369066) (lf 783713206178758790) (lf 783713206178758790)) (lf 25841409253391) (lf 14027391120) (lf 3473695)) (node (lf 6715326495144419672198) (lf 7852204085) (lf 122610245001371) (lf 3277145)) (node (lf 121506572230805) (lf 846779546229620890) (lf 1925227) (lf 128652524994576))) (node (node (node (lf 5033287691) (lf 102266795671606) (lf 5033287691) (lf 5033287691)) (lf 12416589993) (lf 7047159881) (lf 1711436585662906428)) (node (lf 5570207763) (lf 3288719405) (lf 7852433491) (lf 3326251)) (node (lf 14564139161) (lf 3825655859) (lf 8389369885) (lf 3342691)) (node (lf 87421577519247) (lf 68723839311917) (lf 68726792478797) (lf 133051108442136))) (node (node (node (lf 86321394720907) (lf 128655343566906) (lf 86321394720907) (lf 86321394720907)) (lf 129204227498123) (lf 6107521035) (lf 3187075)) (node (lf 14161436819) (lf 106114751766673) (lf 14564352151) (lf 3326269)) (node (lf 50031738740763) (lf 1515577) (lf 1826975) (lf 3457393)) (node (lf 105563586494608) (lf 139100905971869) (lf 1990771) (lf 138548935098396))))) (node (node (node (node (node (lf 286727) (lf 102265185058846) (lf 286727) (lf 286727)) (lf 811043) (lf 1581121) (lf 7718330451)) (node (node (lf 95118293082253) (lf 119859653066816) (lf 95118293082253) (lf 95118293082253)) (lf 6862972516324592599178) (lf 129206375243915) (lf 3326211)) (node (lf 10182981059645553156114) (lf 864788446912512144) (lf 14967005335) (lf 3473729)) (node (lf 87421711769739) (lf 35737953443865) (lf 1859683) (lf 3162487))) (node (node (node (lf 2617368583) (lf 12885426211) (lf 2617368583) (lf 2617368583)) (lf 1876141) (lf 1630403) (lf 139104664576213)) (node (node (lf 96216999387275) (lf 14630559834) (lf 96216999387275) (lf 96216999387275)) (lf 15906218155) (lf 15906611405) (lf 3424531)) (node (lf 100615985504407) (lf 133603213631667) (lf 1777817) (lf 3195211)) (node (lf 8043492070650799079562) (lf 7084382990303170461848) (lf 15571108038) (lf 85771570872336))) (node (node (node (lf 9740205152083120300038) (lf 100067235512366) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1384489) (lf 1026937276964864194) (lf 17248755897)) (node (lf 1225005488064806920) (lf 97318524510375) (lf 14698586323) (lf 3227941)) (node (lf 48932092846103) (lf 12685058227) (lf 999920078253801626) (lf 3539291)) (node (lf 121508719730837) (lf 102816283967642) (lf 1630361895557480490) (lf 10200834072))) (node (node (node (lf 11476770955) (lf 12214640694) (lf 11476770955) (lf 11476770955)) (lf 8560118009301034123400) (lf 14564270279) (lf 1153060609204256956)) (node (lf 5570256915) (lf 3288719377) (lf 14564368595) (lf 3522863)) (node (lf 32437673631771) (lf 3691405335) (lf 121510733389981) (lf 3359083)) (node (lf 10671562897) (lf 106115557187741) (lf 139104127639725) (lf 95667980976156)))) (node (node (node (node (lf 1204359) (lf 119857371365406) (lf 1204359) (lf 1204359)) (lf 1859747) (lf 175926223011888) (lf 134706483585203)) (node (node (lf 918828891648401546) (lf 133053792796736) (lf 918828891648401546) (lf 918828891648401546)) (lf 1417261) (lf 1053954476615417994) (lf 3514795)) (node (lf 954862087519248530) (lf 32439284424723) (lf 122060287918230) (lf 3178821)) (node (lf 120407060603027) (lf 106115288719513) (lf 827491) (lf 3342711))) (node (node (node (lf 79187223900077411688054791) (lf 1335363) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 10846928731713944436742) (lf 598083) (lf 16443416757)) (node (node (lf 96217938911371) (lf 138553095848026) (lf 96217938911371) (lf 96217938911371)) (lf 12684992653) (lf 5033746447) (lf 3522841)) (node (lf 100615985488019) (lf 8929043885775664726162) (lf 1558296054712647754) (lf 3490127)) (node (lf 33537051025421) (lf 1414163272303001626) (lf 15168225446) (lf 100065222246416))) (node (node (node (lf 900803498022609030) (lf 13087653934) (lf 900803498022609030) (lf 900803498022609030)) (lf 3825606697) (lf 1646791) (lf 140753864687800)) (node (lf 11879456911) (lf 792729753094504590) (lf 16309248211) (lf 3162407)) (node (lf 10330573011789929414664) (lf 12416622741) (lf 6241869901) (lf 3408225)) (node (lf 1288046537603203086) (lf 35738222026781) (lf 129758144512170) (lf 102264782405656))) (node (node (node (lf 13624270987) (lf 138550679928886) (lf 13624270987) (lf 13624270987)) (lf 90068884478223274941366282) (lf 15638077641) (lf 9445872510601273245884)) (node (lf 12013707411) (lf 4362477609) (lf 14832836821) (lf 3424567)) (node (lf 32437539397643) (lf 101717107957911) (lf 1135028616763703500) (lf 3539307)) (node (lf 12953297049) (lf 103916399599773) (lf 1067481769849749676) (lf 10469531676)))) (node (node (node (node (lf 1335435) (lf 133051511095326) (lf 1335435) (lf 1335435)) (lf 10773348927599370633250) (lf 12953526449) (lf 134156727763122)) (node (node (lf 25840603766799) (lf 1597541) (lf 25840603766799) (lf 25840603766799)) (lf 4094042157) (lf 7315497035) (lf 3211529)) (node (lf 17044108140551) (lf 92487031319405306755432466) (lf 1777753) (lf 3293509)) (node (lf 102815008776339) (lf 12416639129) (lf 1876195) (lf 3375485))) (node (node (node (lf 11208351879) (lf 1335397) (lf 11208351879) (lf 11208351879)) (lf 100616656707719) (lf 1646787) (lf 17248985321)) (node (node (lf 783705509597364358) (lf 16242221170) (lf 783705509597364358) (lf 783705509597364358)) (lf 1433647) (lf 183623408467982) (lf 3359007)) (node (lf 10671546503) (lf 3557187605) (lf 121510733439179) (lf 3342675)) (node (lf 10537361557) (lf 103916399648923) (lf 1908937) (lf 13087408144))) (node (node (node (lf 5033271307) (lf 128654538260526) (lf 5033271307) (lf 5033271307)) (lf 12416524455) (lf 5973286983) (lf 68726792364093)) (node (lf 7674638247921714299016) (lf 96218677297294) (lf 8929206032956583854226) (lf 3195179)) (node (lf 12416393367) (lf 16443154581) (lf 8389369941) (lf 3514795)) (node (lf 10671579287) (lf 68723570860061) (lf 1941613) (lf 10201374744))) (node (node (node (lf 7453250302387237781643) (lf 119859250413626) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 129204361732267) (lf 6107537483) (lf 17249050817)) (node (lf 14161207443) (lf 106114751783081) (lf 16443416725) (lf 3506491)) (node (lf 50029859659795) (lf 101167352135830) (lf 1135028616360984732) (lf 3375473)) (node (lf 105563720745112) (lf 106115557073053) (lf 202317388120112) (lf 15369207836)))) (node (node (node (node (lf 873787397950750854) (lf 12214255651) (lf 873787397950750854) (lf 873787397950750854)) (lf 1417385) (lf 581699) (lf 13724904574675183108148)) (node (node (lf 2080497671) (lf 16241279043) (lf 2080497671) (lf 2080497671)) (lf 7315234829) (lf 15906480331) (lf 3326221)) (node (lf 10256632912558071889926) (lf 102816485367955) (lf 1777877) (lf 3260743)) (node (lf 120409073901723) (lf 106115288604825) (lf 15638225095) (lf 3506557))) (node (node (node (lf 13356032135) (lf 16241279011) (lf 13356032135) (lf 13356032135)) (lf 12282355879) (lf 1745097) (lf 16443580601)) (node (node (lf 1187857) (lf 138554169589866) (lf 1187857) (lf 1187857)) (lf 1360113478899417126) (lf 1728595) (lf 3490079)) (node (lf 1253401) (lf 4094074901) (lf 120410684874907) (lf 3359067)) (node (lf 121508719730843) (lf 103366643826858) (lf 59930564976683) (lf 133050571571216))) (node (node (node (lf 2885902347) (lf 105565330604086) (lf 2885902347) (lf 2885902347)) (lf 15637815465) (lf 5973286921) (lf 1711436585126035516)) (node (lf 1812127763) (lf 35737416622121) (lf 5704933397) (lf 3359023)) (node (lf 7969822186296669536392) (lf 31339772698647) (lf 105181121517887267174711324) (lf 3178857)) (node (lf 999886538786652302) (lf 68723839311901) (lf 8389501005) (lf 138548666662936))) (node (node (node (lf 112709673787531) (lf 133053390143546) (lf 112709673787531) (lf 112709673787531)) (lf 102816082649227) (lf 7181262859) (lf 3195139)) (node (lf 7748434236364146507923) (lf 106114751733905) (lf 14967054535) (lf 3350935)) (node (lf 50031738707987) (lf 35737953558581) (lf 23623073880) (lf 3482023)) (node (lf 1335331) (lf 139100905906333) (lf 7852679267) (lf 10603487262))))) (node (node (node (node (node (lf 548871) (lf 105563719991326) (lf 548871) (lf 548871)) (lf 1368227) (lf 35738222010417) (lf 7718199347)) (node (node (lf 112710479126669) (lf 12885729344) (lf 112710479126669) (lf 112710479126669)) (lf 8633859947400709554314) (lf 129207314768011) (lf 3350935)) (node (lf 86321931657363) (lf 864788446778294416) (lf 14161600663) (lf 3506497)) (node (lf 102815008792731) (lf 106115288719541) (lf 13060808269526108487714) (lf 3211639))) (node (node (node (lf 4764852231) (lf 12886237248) (lf 4764852231) (lf 4764852231)) (lf 1876149) (lf 1663171) (lf 139104664576181)) (node (node (lf 87420906365063) (lf 15369715802) (lf 87420906365063) (lf 87420906365063)) (lf 12685025453) (lf 14832738445) (lf 3277077)) (node (lf 10671562903) (lf 133602945163411) (lf 1794139) (lf 3359055)) (node (lf 8043618171440365453450) (lf 1531963) (lf 15571108006) (lf 86871082516496))) (node (node (node (lf 9740205152083657170950) (lf 102266258800686) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3288670247) (lf 1630279) (lf 15638143161)) (node (lf 1225005488064790536) (lf 97318524510351) (lf 16309199059) (lf 3260709)) (node (lf 48932092846101) (lf 12148170901) (lf 999919527894007962) (lf 3244381)) (node (lf 8117414155484147122316) (lf 1548349) (lf 130307900334251) (lf 10939990040))) (node (node (node (lf 13624254603) (lf 15369420854) (lf 13624254603) (lf 13624254603)) (lf 1400875) (lf 15638012103) (lf 1153060609204125884)) (node (lf 5570453523) (lf 4362477613) (lf 14832804051) (lf 3162419)) (node (lf 50029859676187) (lf 3691307031) (lf 139103053766813) (lf 3391851)) (node (lf 12953313433) (lf 139101174472891) (lf 130307900154029) (lf 100066027552796)))) (node (node (node (node (lf 1335431) (lf 10604027934) (lf 1335431) (lf 1335431)) (lf 368675) (lf 175926222979120) (lf 133605898215603)) (node (node (lf 1171471) (lf 138551351017536) (lf 1171471) (lf 1171471)) (lf 3288703019) (lf 1053962173196812426) (lf 3547567)) (node (lf 954862087519273109) (lf 63225878470707) (lf 118761350283414) (lf 3195205)) (node (lf 102814874558603) (lf 12953526455) (lf 860261) (lf 3449251))) (node (node (node (lf 11208302727) (lf 1597603) (lf 11208302727) (lf 11208302727)) (lf 100617059377319) (lf 630857) (lf 9298262528114529304756)) (node (node (lf 96217938911367) (lf 15704342629) (lf 96217938911367) (lf 96217938911367)) (lf 15906349229) (lf 22414966854) (lf 3244315)) (node (lf 10671546515) (lf 8929061900174174208146) (lf 1558296054712647706) (lf 3539279)) (node (lf 51131384569883) (lf 1414163272302936090) (lf 1908841) (lf 102264245534736))) (node (node (node (lf 900812294115631238) (lf 119858445107246) (lf 900812294115631238) (lf 900812294115631238)) (lf 7046832169) (lf 13490512007) (lf 134155989614776)) (node (lf 14026940559) (lf 96768768688294) (lf 14698569875) (lf 3211559)) (node (lf 10330573028832560988180) (lf 16443187381) (lf 8389369947) (lf 3440993)) (node (lf 157232243359766) (lf 68723839311931) (lf 129758144315562) (lf 105563317338136))) (node (node (node (lf 11476885643) (lf 105565599039546) (lf 11476885643) (lf 11476885643)) (lf 90068884532266470469812234) (lf 15638143177) (lf 2105567)) (node (lf 14161191059) (lf 4362477585) (lf 16443449557) (lf 3522871)) (node (lf 50029725442059) (lf 101717107859607) (lf 995415378645057692) (lf 3244397)) (node (lf 12953297041) (lf 139100906021037) (lf 1135037413527748780) (lf 13087506460)))) (node (node (node (node (lf 1597579) (lf 138549069316126) (lf 1597579) (lf 1597579)) (lf 1384611) (lf 17248559281) (lf 133605831098546)) (node (node (lf 2080514063) (lf 1876163) (lf 2080514063) (lf 2080514063)) (lf 3288702989) (lf 7315628109) (lf 3260681)) (node (lf 30238650343447) (lf 102816619602099) (lf 5973385241) (lf 3342661)) (node (lf 120407194820755) (lf 106115288703129) (lf 1908965) (lf 3391869))) (node (node (node (lf 13355835527) (lf 1876131) (lf 13355835527) (lf 13355835527)) (lf 12282306727) (lf 1679555) (lf 17248985305)) (node (node (lf 783713206245908618) (lf 16912449637) (lf 783713206245908618) (lf 783713206245908618)) (lf 26941189349391) (lf 14027423944) (lf 3408159)) (node (lf 12282224791) (lf 4094107701) (lf 121510733439131) (lf 3178841)) (node (lf 12684861595) (lf 103916399583387) (lf 1908905) (lf 119856431841296))) (node (node (node (lf 1812062219) (lf 133052584837166) (lf 1812062219) (lf 1812062219)) (lf 11342766217) (lf 7047028807) (lf 1711436585663037532)) (node (lf 1204243) (lf 1450033) (lf 1744981) (lf 3244331)) (node (lf 12416393365) (lf 9002857885867424759956) (lf 8389369933) (lf 3539297)) (node (lf 10671579279) (lf 35738221977629) (lf 8389501035) (lf 15369175064))) (node (node (node (lf 1155085) (lf 12483076154) (lf 1155085) (lf 1155085)) (lf 102815948431499) (lf 7181279307) (lf 2105537)) (node (lf 12013756563) (lf 97318524493969) (lf 14967054547) (lf 3522875)) (node (lf 32437673615371) (lf 101167352037526) (lf 1827035) (lf 3408241)) (node (lf 105563720745104) (lf 139101174472877) (lf 24696946736) (lf 128653330300956)))) (node (node (node (node (lf 1105927) (lf 12215148598) (lf 1105927) (lf 1105927)) (lf 1482921) (lf 614467) (lf 16980549875)) (node (node (lf 3154239495) (lf 16241942642) (lf 3154239495) (lf 3154239495)) (lf 11879686315) (lf 13758980237) (lf 3457297)) (node (lf 87421443301523) (lf 133603213615283) (lf 14564368537) (lf 3342663)) (node (lf 120409073868947) (lf 12953526441) (lf 15638225063) (lf 3539325))) (node (node (node (lf 7305658333200028598407) (lf 16241680498) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11745419399) (lf 1745101) (lf 16443449529)) (node (node (lf 26939175854093) (lf 138554706460786) (lf 26939175854093) (lf 26939175854093)) (lf 1360113478899417102) (lf 63228026200147) (lf 3522847)) (node (lf 31337759301653) (lf 7852236853) (lf 999920078253867210) (lf 3391835)) (node (lf 12684861589) (lf 103366643826842) (lf 1630362445917470794) (lf 138548129792016))) (node (node (node (lf 5033385995) (lf 12214362166) (lf 5033385995) (lf 5033385995)) (lf 12416524425) (lf 7047028745) (lf 139104664527069)) (node (lf 3422740499) (lf 3288719401) (lf 6241853525) (lf 3408175)) (node (lf 1269787) (lf 3825655847) (lf 139103053766869) (lf 3211625)) (node (lf 10671595673) (lf 95509714816837451367415836) (lf 8389500973) (lf 86871887822876))) (node (node (node (lf 95118293049483) (lf 138550948364346) (lf 95118293049483) (lf 95118293049483)) (lf 129205167055019) (lf 99740291233316286277107722) (lf 3227907)) (node (lf 1220629) (lf 864788446912544936) (lf 14967054487) (lf 3375425)) (node (lf 50031738707979) (lf 35737953558569) (lf 23623073880) (lf 3506545)) (node (lf 319523) (lf 7084401006900703232156) (lf 7852679251) (lf 10940039198))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1782460c4cd0a15 0xbbc42448c38b22 0xb8c3d848c585ca 0x1112462c8c50f56) (w 0x1e8435a446b88d6 0x1bfa464c6ff118f 0x5ec0e748cb8f42 0x233e07883be919b)) (q (w 0x1c1a468c68f0e11 0x234e35e840f0d1a 0x111246ac5890b49 0x1e8436e48d78a46) (w 0x236e463874a91b3 0x237e2c188dd83a6 0x1bc2470c8db0b05 0x238e3a586f18f42))) (q (q (w 0x85438a87490d91 0x23840e748e58866 0x1b7646586dc91cf 0x23a6213842b0b95) (w 0x1dd2475c4cd0a7d 0x12ac22248ed8f42 0x23c62c485ca91df 0x744479c68f0d7d)) (q (w 0x1c443c4876e91eb 0x1a822f0c4330bc2 0x23de3bf86a18eaa 0xf0247cc27f05a9) (w 0xc941ba48fb84ce 0x23fe46c877491fb 0x1aea480c2e3081d 0xdd2481c6e10efa)))) (q (q (q (w 0x16242e649058222 0x19bc0cb8542920f 0x242e0bd81d09213 0x2014486c269057d) (w 0x8fc2d5490f9002 0x82c194801c9223 0x1b043c886e69227 0x772189c2150626)) (q (w 0x245633786e7826e 0x14248bc3cf0811 0x240c0e84919805e 0x247608b81d29237) (w 0x199248fc3430655 0x1bfa490c2a1054a 0x24961d589238de2 0xb02493c3cf0816))) (q (q (w 0x1aec494c68b0dc2 0x8f42d3492b83a6 0x24be2928650925b 0x74a498c61f0c29) (w 0x21fa499c40d1192 0x21ba49ac88f07ca 0x24d649a83f907e2 0x24de3cb87990e99)) (q (w 0x2b400e49398b02 0x24ee4228861103e 0x1d4a49ec6910f29 0x2506383893f8eaa) (w 0x251620689438b02 0x1cb2395c77d0e55 0x251e371872d8eaa 0x1602344c6890dd9))))) (q (q (q (q (w 0x7360e686ed91b6 0x25263cb87990e01 0x1d4c34687070819 0x6340c8801c9297) (w 0x253e3d0873c929b 0x1a3437a49518e96 0x254e3cc86f28deb 0x1bd43a149558d6e)) (q (w 0x208c4a688748deb 0x20cc00e474390e6 0x62c0c788339126 0x1e523a1c7430326) (w 0x228c00e4957929e 0x209c00e49599086 0x208c00e48279106 0x1dcc363482390e6))) (q (q (w 0x40e08182150d4e 0xb3a46bc51f11ad 0x1a2c370495b847a 0x24a649487048dc3) (w 0x257600b801b0345 0x14fa41bc8370039 0x1baa4afc4270852 0x258637f86eb8f42)) (q (w 0x198a4b1c3090759 0x1ad24b2c5990b36 0x1a3c3c046b591da 0x1c2638489678bf2) (w 0x207e430881f0039 0xb424b4c68f0dc9 0x8f41bc496b84e6 0x25be2b1844492db)))) (q (q (q (w 0x1af24b8c7990f2d 0x1494326468d8d1a 0x25ce1d0861f0d7b 0x15dc4bac6750ce1) (w 0x25e61ca837492ef 0x19924bdc70d0865 0x8a24bec5990b36 0x1b2a421c8b91086)) (q (w 0xb52343c2150d0e 0xdac00e86cb80d2 0x9c41e083bd01ee 0x260630f864c92ff) (w 0xf8c20c829f0779 0x26162cd86129307 0x1bc1de49878b2a 0x1ac1e24989877e))) (q (q (w 0x263646c874a9317 0xde24c7c4cf0a19 0x20ca4c8c2070416 0x264e0ce8199032a) (w 0x7724cac27f059d 0x26660cc8997815a 0x266e21284290a25 0x267634887270965)) (q (w 0x1d2a4cfc27f0b9d 0x268e2c089a1933a 0x1c9a4d2c61f0c25 0x24a4206493d927a) (w 0x26a611e82d2934f 0x1d2c4d5c7a10e4d 0x26be3cc873e935b 0x19224d8c5890c2d)))))) (q (q (q (q (q (w 0x1cac35d49b38c3e 0x16aa4dbc4b3136b 0x8f416a49b9847a 0xf3c1e687fa9377) (w 0x1fe41e6887c937b 0x1f941ee8858937f 0x109421585ac9383 0x271646981d29387)) (q (w 0x1b2e13e86cb0781 0x271e40d884d0039 0x26464cd89910039 0x18424e4c3470219) (w 0xb424e5c5950b36 0xff40e349cd84fa 0xbd416949cf8ad6 0xc5c1de49d1845e))) (q (q (w 0x166c32549d387c2 0xc8c1ba49d58b2e 0x1a2c3bd41218242 0x162a4ecc5f913af) (w 0x276e00b80710b9e 0xa844eec2af0b9d 0x166425185ee93bf 0x1e863d0876493c3)) (q (w 0x278e1ea8269075d 0x1d924f2c2e1081d 0xc8c1df49e791da 0x27ae4a4840a93d3) (w 0x27b61a1834b077d 0x248e20589230759 0x1b044f7c7910cf1 0x10324f8c2150012)))) (q (q (q (w 0x224f9c2bf0dba 0x170233cc67b0cf2 0x1dda33dc6910eca 0xa7c144476592e2) (w 0x1bcc3cc86de8eef 0x27d627385748de7 0x1bda4fbc19d0a85 0x1bc43ca468f8d1e)) (q (w 0x1bc03885d28def 0x27ee2ea865893f3 0x27f6035806d0ba5 0x17e4393c8ed0e4d) (w 0x1a2e345870491db 0x15ba4ffc26705a9 0x1a2c3bd4a0189e6 0x25ba501c40f0d17))) (q (q (w 0x67c2a1496f8abe 0x281e3be8768940b 0x282615082a705a1 0xb52505c25305a1) (w 0xc3c1d64a0d80de 0x283e13485c2861f 0x19a23b3c7990ecd 0xafa508c3c70baa)) (q (w 0x10a42a348ff91fe 0x1e443984a13884e 0x1e4439147318e1a 0x28561f386668e47) (w 0x197250bc2d70bed 0x13342a34a198bae 0x28762eb85f69437 0x144a50fc3d50fd5))))) (q (q (q (q (w 0x1112510c039007a 0x88c1834a2389da 0x289e15383fe944b 0x18ba514c4e70889) (w 0x28ae3248651069e 0xc0e182821d0605 0xc162d786190c91 0xe92516c5af0ca1)) (q (w 0x23fc2fb4a2f8686 0x1b964b386e49463 0x1f1e3e887c70039 0x1a4634887950cb9) (w 0x10cc00489ef0e19 0xc2c18689f08e1b 0x85e10b801c8617 0xf12186c32506f1))) (q (q (w 0xf8c1e04967864a 0x21141c087c893df 0x28d64a5857e9467 0x15c62b8843f0ae5) (w 0x14322b9c7550efd 0x13cc3084a37899a 0x132e26585431473 0x28ee2dc85210c91)) (q (w 0x28f632482610c99 0x28fe25084a701a9 0x29060e788db0afd 0x290e2a3849b0a85) (w 0x1ada522c3250c2d 0x11ec3864a478f32 0x1624308470d88ea 0x292e4aa83ae9493)))) (q (q (q (w 0x1232526c2af0cc5 0x293e2a1853f00e2 0x198c1a582af0451 0x102a528c64d147a) (w 0x1a4439e4a5387ba 0x26b42be46918a5a 0x175c2df4a558962 0x21741e7886c94af)) (q (w 0x1cfa52cc6770ce6 0x14c4466873f948e 0x59c2984a4782f6 0x1df43a04a5b88f2) (w 0x171429687698ed2 0x9cc1144a5d88f2 0x297e11f8233003a 0x29861a483530779))) (q (q (w 0x25c470c8e103a1 0x29960b281ce94c7 0xb52533c54f0a61 0x25442bf4a0b9416) (w 0x172a535c52f14d3 0x15cc3a94a6d8bc6 0x29be19286128ae7 0x1c0420583830a35)) (q (w 0xf6432e87970f32 0x1e4c3648739042a 0x10cc38a870f0e92 0x160c4d684ae94e3) (w 0x29d628e850e94e7 0x1e5c3cc874d0afd 0x29de31086108f2f 0x17ca53cc3f10fc9))))))) (q (q (q (q (q (q (w 0x10ca53dc57f0ae6 0x162453b47178e2e 0x29fe0aa83a494fb 0xf3c20589490cb9) (w 0x2a0e33b86709503 0xa12542c2831225 0x1602543c32b0026 0x1bdc32e48e391c6)) (q (w 0x211c1ea83ad1513 0xc2407b801d0342 0x21344a687e502be 0x236c0e7494d9036) (w 0x1d5c4688a5291b7 0x1bbe38586ee9517 0x2a36285803b0a19 0x1932545ca8b0afd))) (q (q (w 0xf541d64a8f8686 0x2a4e1de88469523 0x12bc54ac7270be5 0x2a6628a8650952f) (w 0xec1bb4a9b8b5e 0x14542bf4a9d807a 0x8dc5428a86953f 0x16dc2d285a7007a)) (q (w 0x185c2e983490452 0x12742f385890c22 0x214c40d8a7d088a 0x2a241d54a7d909a) (w 0x25442c04a87879e 0xf1c1e78a929513 0x2a8649c865c9527 0x1602551c3c1108d)))) (q (q (q (w 0x2a963bd877d0ea2 0x1d442c14aa78be6 0x1dee2f9877b0efa 0x247a554c25b06ed) (w 0x1864309864f06d6 0x1e7400e86570506 0x169c3aa845109f2 0x15f42d787530b4a)) (q (w 0x174c42c854f14f6 0x1114427849d0bc6 0x206c26384d1099a 0x29f42ea884d10a6) (w 0x3d41ba4aab8b12 0x2abe3398670955b 0x16dc2d382550ca1 0x93c2708a709563))) (q (q (w 0x17dc32b845b05ce 0x1d543bf879d0be6 0x19dc42485810ea6 0x131c22284910ce2) (w 0x214c42888191096 0x153c53e85d5109a 0x11142f3822889c3 0x19343a9c4e90c46)) (q (w 0x29f23aac5891562 0xd0c1144a71899a 0x187c55887550c26 0x138442c85e50ce6) (w 0x214c40d8aab0a2a 0x213c2c48a7d109a 0x16bc53d44e194e2 0x17542a785030b4a))))) (q (q (q (q (w 0x169a555c58914fa 0x2ad62db8ab3846e 0x2ade311831b0c25 0x13942738a510ccd) (w 0x29462f1861f088a 0x8a42f384c70889 0x1d543a986130686 0x216455585151562)) (q (w 0x19bc538884f14a2 0x2134429881b09c2 0x10ca270c58914fa 0x29a429647118e22) (w 0x17cc3b286568ea7 0x29460bd88468eab 0x29c6339861f0cc5 0x99c53ec4730b9d))) (q (q (w 0x2ae60bd83b09557 0x185255dc39506ed 0x14c255ec6230636 0x1c542194abf82f6) (w 0x2b06345840c8e2b 0x74a561c6230c29 0x1afe38581110d7e 0x12c4562c9ad0b01)) (q (w 0x1852564c097158f 0x29e44234a8f951e 0x10ca53cc17b02ce 0x26842c147318e62) (w 0x2b2e0d085469343 0x1cf2566c5490b01 0x198a39ec40b1196 0x1cc24548cb8abe)))) (q (q (q (w 0x2162567c5cd0b96 0x2b462a4854f0cc6 0x72569c72d0965 0xa1256ac0f7151a) (w 0x7256bc3b30542 0x2b542654ad981e6 0x13bc30b884d1036 0x213424585770c22)) (q (w 0x172c483843f00e6 0x1432265c4e10b12 0x18d42d38a2115b2 0x184442686710c6e) (w 0x196a56ac81b0c2e 0xf3c1d58ad98dee 0x9e420c88471092 0x16dc31e8229053e))) (q (q (w 0x186413388531036 0x90a56dc3490612 0x13f400e8ab1064e 0x2b6c2d285a7007a) (w 0x19bc33488590a9e 0x185c0398ad70c22 0x213c24d881b120e 0x213426584450902)) (q (w 0x13842c485cb10a6 0x16242e5807315aa 0x742265c4e1120e 0x111c259481b812e) (w 0x2b5e1c0840e95ab 0x2b6e1ba803906e5 0x2b7604b89b703a1 0x246256fc38f0c99)))))) (q (q (q (q (q (w 0x3b44e4491984ae 0xcbe105832e9393 0x18ba121c2070485 0x8342c5462f8b36) (w 0xcb6105832c8b17 0xa1226ac42909a9 0x82414442858412 0xa1e10482868513)) (q (w 0xcaa245c4270915 0x824145432b8416 0x17b62cc85ec8517 0x1222246c4270919) (w 0x109c2474489884e 0x17be2cc85ee891f 0x247a2f5c5990bd5 0x15dc50d491f8416))) (q (q (w 0x2b8e20288c495c3 0x9b23bbc2090eed 0x1074225426d8402 0x11fe20f847e8897) (w 0x16ca137c20104dd 0x164c30e45b38b1e 0xc5610183148c3b 0x9aa261c4210985)) (q (w 0x7fc116426b8402 0x8161028586845b 0x14422c3c08b139d 0x80c18949cf8af6) (w 0x297e1048a5e8627 0x1c324edc20d13b5 0x8644bf470d883e 0x1a0e341800892ff)))) (q (q (q (w 0x22342c6850011 0x19fc004467d8cfa 0x2634080088cff 0x3a2016c6930059) (w 0x1b0410a40e98d4a 0x1a4e36182148d03 0x852352c6c50429 0x1b2410a46c18d8e)) (q (w 0x1b0e3878432842b 0x1182219c7130865 0x1e2c31944618e42 0x1b1e3c386328d8b) (w 0x18ca364c78d0c65 0x1e6435846338f0a 0x1aae3c786aa8d63 0x3a2016c78f0059))) (q (q (w 0x1e3c23040e98f1e 0x1a7e3be869e88c3 0x1ab2351c70b0d45 0x1c2c35946ad8e16) (w 0x1c2e3c887188d67 0x1b4a366c7910d99 0x1e4431946d38f22 0x1c3e3c987588c67)) (q (w 0x1b5234dc7930d35 0x1e4c39246d58f26 0x19f63c9867c8e27 0x1b0a349c7930d25) (w 0x1e2433f46c38f26 0x1a963c486a48cff 0x1c72388c7890e21 0x1dcc34b47198ee6))))) (q (q (q (q (w 0x263b980088d2f 0x10ca360c7730d81 0x1d2434144338ee6 0x1c563a487148d07) (w 0x1a7234cc6fd0d31 0x1bf4368469d8dfa 0x1b6e37e86da8da3 0x1a1237dc6fd0df5)) (q (w 0x81c00e46858dfa 0x86e10d801c840f 0x72106c20d0039 0x82400e41fd83fa) (w 0x82e105801c8413 0x7210cc2190039 0x20d400e46fd905a 0x1c863ff801c8e3b))) (q (q (w 0x72392c83f0039 0x20ec00e47498fc6 0x763d4801c8eb3 0x8a2007c00f0451) (w 0x641144015802a 0x8a641782288033 0x8162c684230409 0x162a3b9c897106d)) (q (w 0x10ac106458b8b2a 0x7f641581fc841b 0x1c7237ec41b0df9 0x225c114471d912a) (w 0x1c8640587208453 0x1d22392c89f0e49 0x226c3ac47498fde 0x763da801c8eb3)))) (q (q (q (w 0xcaa3bec06f13b5 0x26bc39447858482 0x1e260b88a908f0f 0x247a3c5c8f31199) (w 0x3c105478d86da 0xf34205478f802a 0x1e4e03782868f23 0xf141df82a1050d)) (q (w 0x1ea600980f90f33 0x17da1d4c3a90b85 0x7423f1c40d0d16 0x1a0c37447ff8e7e) (w 0x20ae2738a388dd3 0x20b630984e90c2d 0x12d4417c9b503a1 0x20de39f8532906b))) (q (q (w 0x20ee33382af0bd9 0x14c241fc3db0d0d 0x154c0b8865d12ae 0xf3c56049db87aa) (w 0x2a462a98a5a9473 0x1972560c9d70bed 0x1ac1434ae5878e 0x6400789c695cf)) (q (w 0x12f430a4ae9802a 0x12c2576c30915d7 0x2bbe04b882f905e 0x2bc6193812d06e9) (w 0x271a579c3e70cd1 0x211a57ac1310272 0x102c3f283cf0326 0x11442894af794a6)))))))) (q (q (q (q (q (q (q (w 0x2bee260870c95f3 0x12ba57ec52f0a62 0x23442054aff888e 0x2c0e4ab852e9603) (w 0x11e432b893d095d 0x11e4348493d8bae 0x2c0c32d46918bae 0x14ba581c3d502e2)) (q (w 0x180e32d87890c06 0x73c582c8c90815 0x285e2ea8a16960f 0x199a584c1cf1001) (w 0x2bfc2854b0b87e2 0x2c3615285ee95ff 0x271a587c1110a21 0x17542f94b118146))) (q (q (w 0x81a58ac6631627 0xc244824b17806a 0x2a3407889c69633 0x1c44e34b1b8a1a) (w 0x2a3429f854301e2 0x2c7e2628b1d8a1a 0x2392581c5531605 0x271a590c5df0bba)) (q (w 0x1962591c19b032e 0x175c2f94b2592e2 0x17fc56c8788964f 0x1e2256cc5530c0e) (w 0x20ec3314b298d1e 0x14fa595c6291077 0x12f42864b2d88e6 0xdec30c864c965f)))) (q (q (q (w 0x154c0b886029663 0x1c26384840e8c07 0x2cce0b385530a5d 0x200259ac0370a25) (w 0x24fc2c14b378af6 0x2ba259dc7071673 0x1cc42614ae990a6 0x2cf6013844a8e63)) (q (w 0x1c7a59fc4b1095e 0x130402b80270d0a 0x14c425784b1167e 0x49c2864b418a5a) (w 0x15ac2224b438af6 0x1f9433485698ad2 0x214c426816714f2 0x172c239852c94f3))) (q (q (w 0x2d162658589097a 0x144a5a3c8d10e5d 0x14c42238a79166e 0x1d2c4d5894f095e) (w 0x1c6c59e4b378afa 0x2cf636184b1095e 0x142a5a4c5d70cad 0x14b45a5c447097a)) (q (w 0x3d426a4b4d895e 0x2bf25a7c5110a16 0x14ba57ec1d10046 0x2d4e0af8b51897a) (w 0x2bf60bd8afd1199 0x2cfa5aac44d0b49 0x1ccc38d84c30862 0x2d5e07280090cfa))))) (q (q (q (q (w 0x14c42968057004e 0x26ac4a784af0962 0x18425acc57d0e96 0x2d762778b5b898e) (w 0xdda5adc62516b5 0x124c2574b5f846e 0x2d8e1fd8ae896c3 0x157638887470ab9)) (q (w 0x15142678191138d 0x11fa3a3c5770a7e 0x16e25984af00b6 0x271a5b2c13915f1) (w 0x133458e4b67899e 0x1a1c3b14b1d8aee 0x2dae3cb865a96d3 0x113446a846f0a15))) (q (q (w 0xa841424b6d8996 0x2dc6243854496df 0x11cc2584b738342 0x17ba5bbc08f16eb) (w 0x174c27082a50876 0x169a5bcc58911e2 0xa1a5bdc5ad08ce 0x73a5bec3c507de)) (q (w 0x239a5bfc11111e6 0xf9c1e04b8182be 0x2e161e68a349707 0x2b3a5c3c55b0afd) (w 0x2e262c488f10936 0xcb25c5c4510a21 0x2e361e283c1068a 0x12ba5c7c6ed039d)))) (q (q (q (w 0x2e4e2398b91958a 0xa0c5cac18f0781 0x3c407b8374972f 0x2e6e22385a49733) (w 0x57c4b14b9d8b5e 0x1ea25cfc5430c2a 0xf1c32d47a981f6 0x172c13c85ee9743)) (q (w 0x9e41e04ba38ba6 0x17ca5d3c3e3174b 0x11345a74ba98bba 0x4445974bab887a) (w 0x2eb62398544965f 0x2ebe35b89af1665 0x14ba5d8c32506e5 0x26c4f84b2f965e))) (q (q (w 0xf5c1768113022a 0x103c0e781d1052a 0x2ece46888f30816 0x11125dac37b0815) (w 0x2c325dbc5650ac2 0x2c362e585d3094a 0x9b25dcc6190c95 0x2e2a5ddc6a50dae)) (q (w 0x121c4e38bbd826a 0x6242a18545099e 0x160c2ad85150fca 0x24525dfc5790b02) (w 0x2f062bc854516ee 0x9045e1c6410b55 0x2f0459184511716 0x26ac3188845026e)))))) (q (q (q (q (q (w 0x15e43388bbf0e96 0x4d42884bbf9002 0x21645df88569783 0x7ec1208b10977f) (w 0x14942678bb70b56 0x144428985210c82 0x245404784b3088e 0x4dc2bc8853109a)) (q (w 0x14dc5b28b22922b 0x21145418671122a 0x16043a589ab0c62 0x1524400857910ae) (w 0x15e43384537977e 0x2c463398801122b 0x2c8e02d872312f5 0x213a227c44f0a21))) (q (q (w 0x14de42785371622 0x12c4588c7270bed 0x78404788c5177f 0x15140ee847303c6) (w 0x10625e2c5790312 0x21245e3c38f0cee 0x197416b83c71382 0x1d344eb89710bee)) (q (w 0x1f942ad85810ea2 0x18c44228137178a 0x213c42c88550bae 0xf545504bc59002) (w 0x2f1442b4bc98ab6 0xf41214bc58a6e 0x2f3633989149797 0x2f2e2d38bcb0b49)))) (q (q (q (w 0xde41bb8343065d 0x2f460998241179f 0x213a5e9c5150b05 0x2f164008bc5179a) (w 0x114c5e48bb70fc9 0x1b5c23e85b304d6 0x1a9452b85c10ec6 0xa5430d85fd0d0e)) (q (w 0x17dc32b865d049e 0x214c42685d70be6 0x1d2c3d0881910a2 0x1d344b8875113ae) (w 0x21545e6c5490b02 0x14842884bd590b2 0x211409b8bd7889a 0x14543264bd98c62))) (q (q (w 0x2f545ec896e97b7 0x214c4268537178a 0x213c400857910ae 0x14440478ad48a6f) (w 0x14742224ad583ba 0x16d45aa4bc58a42 0x2f5609c8b8a96ab 0x174c267806f138d)) (q (w 0x1114240853f0a8a 0x2f66429884d16aa 0x271c22684cf0a15 0x21342408487088a) (w 0x17545e44bdd90a6 0x271c0d0877d108e 0x15143a384cf0fca 0x2f545ec8bdd0a7e))))) (q (q (q (q (w 0x214c58f8631108a 0x10325ecc84f10ae 0x1d1c10a89c105ce 0x45404d82410d06) (w 0xe1451983830226 0x2bdc0e781d10b56 0x234447984f902be 0x1f243ab853f0a8a)) (q (w 0x2f1429285830902 0x21245ec85150c82 0x214c42686710cee 0x14dc40c884b10a2) (w 0x213c2bb8859109e 0x13b4250846a9467 0x2bde2da8a2a88d7 0xf3c32d8b310815))) (q (q (w 0x11cc29a8afe97b3 0xf3c4a68aa297bb 0x17bc32e89df1526 0x21642ea84a50b8e) (w 0x2c6a4a6cb0d0a92 0x1df642985470efa 0xf3c1d586010cb5 0x133c4e38283108e)) (q (w 0x25342e782670efa 0x19dc4248bdd161a 0x18c44228bd50ce2 0x1d3434789ab12e2) (w 0x215c2c087570e96 0x7d23bec54910b2 0x14942b286710cee 0x214c426877d178a)))) (q (q (q (w 0x14dc51985770392 0x277c3344537909e 0x15dc338477d8bca 0x1942519c673129b) (w 0x28cc4274a938742 0x19dc54945378a6e 0x120c5b3850a9527 0x16d454b8445088e)) (q (w 0x1d1c51584730b5e 0x15dc429884d163e 0x2d9e1e7840a9547 0x1f925efc7610b65) (w 0x2f542c0855b1546 0x21642bb8631108a 0x16841bb4aa390ae 0x2c7c5154be18a22))) (q (q (w 0x1d444eb85f30b5e 0x2a8e42985771546 0x133c5f1c18d0a85 0x15dc3a38483138e) (w 0x27042ad8aa08e8f 0x212422287470fca 0x2a8c33b8b1f16aa 0x18c4422857717aa)) (q (w 0x215c429884d0bae 0xf3c206474790b2 0x13e45968a729543 0x2a8e2bb8515088e) (w 0x275c2f985af0b4a 0x175c28a85830ea2 0x2154426858b0e8e 0x1d1e29b884f10b2))))))) (q (q (q (q (q (q (w 0xe412a836f0485 0x7d21b7c5110b52 0x28cc3a34b1f8256 0x18ec58a4747909e) (w 0x192a58ac6730b5e 0x2cb6339862b0712 0x216442a8bcd10ad 0x11341b78650979b)) (q (w 0x15dc5e285b506df 0x2f34339896f0ac6 0x213429b858b0e8e 0x29b229bc84f10a6) (w 0xfac33347478902 0xcb2536c6730c56 0xef45e6c3c101ee 0x2f9e2d785a497cb))) (q (q (w 0x4dc2868b5315a9 0x13a42d0864e96a7 0xe54286851106ee 0x2e5c05d4be98256) (w 0x270402880d5108e 0xaac15888c5079e 0x17dc32e821d055e 0x212442c85d50bde)) (q (w 0x12b428c846097d7 0x102c32e85f10282 0x23344858afd14ce 0x1d3c0bd83cf1542) (w 0x253c3ab88f311a2 0x16043a689710e96 0x27a44e345f18a9e 0x14bc5cb815f13d3)))) (q (q (q (w 0x19742ff83c71382 0x18c442288590cae 0x2cbe59781ce95fb 0x2bfe25e852b15fd) (w 0x424098832301f9 0x173c14189c70992 0x1f245f585f1108e 0x111425b84d717d2)) (q (w 0x20644288853109a 0x1d344b8875113ae 0x57c5ea85271756 0x14b423981670fca) (w 0x2d4c4008b2f15fe 0x1d5c4798631108a 0x1d2c4a788571356 0x14dc42c854f0b02))) (q (q (w 0x42633886771092 0x4c426bc32306f1 0x168c14189c70be3 0x2bf42ea85cb0b9e) (w 0x5ec21f8847169e 0x2bfc29684730212 0x2f545a98801165e 0x253c4b88631108a)) (q (w 0x1d2c3a688f31356 0x19dc42485810eae 0x153c42b85270ce2 0x2112084c53710b2) (w 0x143a57ec6310726 0xddc2748b2f8b42 0xe5409586510c9a 0x195c18285f296a7))))) (q (q (q (q (w 0x1d344b8875113ae 0x44425e8a74860b 0x271a53ac1cf0a5e 0x4e409883c7172e) (w 0x12f42ff850f0cb6 0x19325d5c631108a 0x19bc3168be98712 0x211c1f68ba48c5b)) (q (w 0x59c3f2817b15d2 0x16dc2ce8a7502be 0x21413c82b294eb 0x103c571884705ae) (w 0x21241e383cf1382 0xe4c1c7865b15d2 0x1924328861906f6 0x19bc42c862d14ea))) (q (q (w 0x1112316c57b1002 0x2134567862d15ee 0x19bc29b852710a6 0x1f945d588468c5b) (w 0x12bc0b3817b088e 0x26ac2a7852d0a62 0x1d344b8874b129e 0x44425e850e94eb)) (q (w 0xefa567c1cf0a5e 0x2ba457bc3e9062e 0x5ec3f2884704f2 0x1674567815f02ce) (w 0x29d423985cf0b96 0x18b421f8a2b0b6e 0x253c4b883050baa 0x1d2c3a688d111e6)))) (q (q (q (w 0x153c42985810eae 0x20043378631108a 0x215c42c85370af6 0xff433441098212) (w 0x28f45b1462d8bca 0x194253ac6730cce 0x18ac57485b715fa 0x15443f2862d14ea)) (q (w 0x2ba253ac6730a92 0x16bc3288b2d0726 0x19cc2ea85e50be6 0x2d8e1c9865095fb) (w 0x2ecc3f24bab8b6e 0x21342228a790ad6 0x2064425885110a6 0x234420583c70cd2))) (q (q (w 0x14ac5674bb38ce6 0x2fae229844d1682 0xdec1c78bb31091 0x47432486510c52) (w 0x242e586a90b3a 0x14c404d809d08e6 0x29e40e781d1159e 0x206442584c117d6)) (q (w 0x253c4d5875711e6 0x1d444eb8afd0e96 0x19c42bd88010b02 0x211429b8a750ce6) (w 0x2b3e08488570c62 0x173c596827915d1 0x5ec23985b5108e 0x2b3c297852d14f2)))))) (q (q (q (q (q (w 0x253c4eb8afd1756 0x20042c0874b0ea2 0x18c442286710af6 0x19cc42b853714ea) (w 0x1bd429741098212 0x28e651c85f88deb 0x1dd42fe87a114ad 0x16bc2eb85f30eaa)) (q (w 0x153c42a847910ae 0xc142c04a758a6e 0x16fa567c5d7060b 0x1ca43b38afd8bfa) (w 0x1694223893d095e 0x21642a78a750bae 0x11e4426858b10ae 0x24f629b810910aa))) (q (q (w 0x2ece1fd83fd15d1 0x271c0e3807f0bd9 0x2f5427584c9087e 0x2002264c50b169e) (w 0x13242bd83c114a2 0x1814133853302be 0x253c3d085bf0b86 0x2a5c2f984470eea)) (q (w 0x215423c85270baa 0x19a442b8631108a 0x15242a887e51766 0x13262db85af0ce6) (w 0x11544d5894f1681 0x2a5c2f98a7b0eea 0x29e440044eb88f2 0x14c42968aff0af6)))) (q (q (q (w 0x2a5e5628a8914a3 0x16d426484eb0baa 0x215c40c884b0b5e 0x14dc084885508f2) (w 0x19a2264c93d0ce6 0x2d5422284eb8bd2 0x18ac5d58bb315d2 0x18c432488450c52)) (q (w 0x214c2a485510fca 0x4242c5853710ae 0x132449e8673109a 0x2ba42f48a96958b) (w 0x21145aa8bab088a 0x1924314862b0c62 0x21342c5885710a6 0x14dc084885508f2))) (q (q (w 0x2b14264893d0ce6 0x132625f8afa8213 0x5440a683370209 0x44409b880102ce) (w 0x72c2038150820b 0x15ec20c88011092 0xf1c35381050a26 0x111c22c865b0012)) (q (w 0x12f42ff84bf0982 0x12bc5a0802700ae 0x212c52a8a670a5a 0x1ab431888451032) (w 0x1d2c4a789ab0eae 0x153c2be874d12e2 0x4dc584414d85ae 0x167c1bb41518222))))) (q (q (q (q (w 0x19c427f85cb080f 0x275c2fc814d08e6 0x15f453d87510baa 0x16bc323864114ea) (w 0x211429b854f0a2a 0x215c29287c90c62 0x1164082414d8212 0x144c32d86a712f6)) (q (w 0x12fc26080090cf2 0x9c02b84bd0bfe 0x12c4533852d088e 0x26ac4a78971095e) (w 0x1d5c3a5874d0d5a 0x206442588510afa 0x41631888450a9e 0x196c1e38b9713d1))) (q (q (w 0x57c2ff87e5108e 0x162c120816702f6 0x16ac4008a670a5a 0x41427e857b0b4a) (w 0x215c3188845109a 0x1d344b8874b129e 0x41628a854f0afa 0x10c22485b108c1)) (q (w 0x1b5c33f87110d4a 0xec42ef83d104da 0x181c29586570cb6 0x21442ff84bf0982) (w 0x11ec23c88191096 0x23141e78a348087 0x20040f181e11092 0x14bc0b8817b0fca)))) (q (q (q (w 0x214c5e284910086 0x215c29287c9109a 0x253c3ab868f0e9e 0x15f43a689710e96) (w 0x42428a85370a9e 0x144c2d185ca8893 0x195c0a885d506ee 0x211425e85ff0a56)) (q (w 0x2ba20a8c4730c62 0xddc1ba8237062e 0x1186141827915ea 0x173c1e085d515c9) (w 0x14bc0af846108f7 0x1914224884702a2 0x253c3ab88f30ce2 0x15f43a689710e96))) (q (q (w 0x11e442a84730a2a 0x153c3188845020a 0x124429287c9029a 0x21344298857178a) (w 0x2ba20a8c5370212 0x112613c84610712 0x195c42385d50b9e 0x18c442285ff0086)) (q (w 0x10e23c885508e6 0x5ec423844908f5 0x10c297444982be 0x16ac40082370892) (w 0x21540a884fd0af6 0x25c4082847308f2 0x1d343a7868f129e 0x5342be87570e96))))))))) (q (q (q (q (q (q (q (q (w 0x2f1429284910f92 0x21342a78631108a 0x145442b853710a6 0x2abc42c40438212) (w 0x129459b41058086 0x1d444eb8b150a92 0x2f1433985150b06 0x536290884d10a6)) (q (w 0x15242a8862d0fc9 0x11264a8853082a3 0x2ba453c81510afe 0x16ac2c582370bc6) (w 0x20040a68b2d0b4a 0x13f42bd84ff09ee 0x19cc28a8537020a 0x18c4422804310b2))) (q (q (w 0x14844268853178a 0x101a0a6c10910ae 0x2ec06a41518c8e 0xa7c13d82a308d6) (w 0x8dc1208ae90efa 0x54459685ab1232 0x200453c8a630f56 0x41427e857b09fe)) (q (w 0x21542f185cb0b9e 0x14940a6847308f2 0x18c44228bc50a42 0x14dc42b8853109a) (w 0x216433981090a2a 0x13f42d240438086 0x13845348b44820b 0x119427c84ca8213)))) (q (q (q (w 0x253c296414d91aa 0x13845448b4482a3 0x101e42c854f0b6a 0x2fa2230c4670a15) (w 0x101c021446b8c46 0x2de42238b92880f 0x10c2a7840711aa 0x15dc5b6440790b2)) (q (w 0x134c30b447b899a 0x101c23d884e897f 0x2b4408444078086 0x53428a846f09c2) (w 0x29c2084c61f0ce6 0x21342da84e11712 0x19cc29381090c92 0x25bc53841098c3e))) (q (q (w 0x536429884d09c2 0x11ee232846f11a9 0x11ec265c5b50c91 0x187c084884f029a) (w 0x42602184070ce6 0x53640c884b16b1 0x532203c5d714f5 0x11e4270c0430bf6)) (q (w 0x21642a7851510aa 0x2ecc3f2452b8212 0x14de2a485510cce 0x536339814d0b6e) (w 0xfe44248b3b0815 0x154433387e5078e 0x192c270837b0a92 0x215423c85fb029a))))) (q (q (q (q (w 0x10c30f86730a2a 0x2b3a0a6c1090a56 0x2a2453344e18a9e 0x1a9e2eb8aa68a57) (w 0x138642a84e110b1 0x1d2c4d5894f1699 0x138433786d78b02 0x21642a7885508f2)) (q (w 0x275c5898a5089c3 0x1d2c3a889ab129e 0x16bc23c85b50b02 0x19cc021861f0c92) (w 0x28f429b84e110aa 0x53427086730c3e 0x16ca0a6c1090086 0x1e0c3af861d0862))) (q (q (w 0xcfc14a86c10d26 0x17dc32b865d049e 0x1d443a689d712e2 0x17ec2eb84070afa) (w 0x101e08b81ce867f 0x10c6252849d0a7d 0x215440c8851067d 0x29c219fc0430a2a)) (q (w 0xcfc42c84e18ac6 0x13342bb8bc50862 0x4240218853109a 0x144a19fc14d109e) (w 0x2a8c47385378222 0x15dc2a1815f0a2a 0x15dc2a181891002 0x21642ad87e5099a)))) (q (q (q (w 0x15240a6884f0086 0x10c45e2461d867e 0x29c4218c4cd0aee 0x213419f85490c3a) (w 0x10c0a6884f10a6 0x2c742a48304867f 0x27040c88b1a8c3b 0x25c45ee865d15c2)) (q (w 0x16043a5874d1356 0x175c30e86771092 0x15242bb84cd10b2 0x1284222461d963a) (w 0x187630e88548e23 0x10a3a7c325077d 0x11844b7461d8c3a 0x213458e84cd0aee))) (q (q (w 0x19cc30f864910a6 0x534427833f0c3a 0x1852021c0430212 0x1382084c623063e) (w 0xf020a6cbc50862 0x15ba19fc27913be 0x19cc538866507e2 0xf8c20c44318c3e)) (q (w 0x13862c48b5488c3 0x14ba30ec72f0965 0xf54301477d8396 0x1e0e15282848c07) (w 0x193a3d5cb2b0889 0x15cc2fb47c986f6 0x20665db85448fcb 0x211e17382ed0d0d)))))) (q (q (q (q (q (w 0x17d2426c15f03a1 0x192c20c85af05ae 0x214e24d8a2290a3 0x215626881310a19) (w 0x151a42cc4c714ed 0x143248cc4d3033e 0xd14195493d89a2 0x27a619086149383)) (q (w 0x2e2a514c49b1451 0x134c5f14a518066 0x29de27284d494eb 0x16dc53cc3a30ca1) (w 0x160c2b985f894f7 0x2a8e48983be952f 0x199a562c62b0c99 0xe409d4ad18c56))) (q (q (w 0x2ba61cf865095cb 0x18ba57ac2ab0cc9 0x2bfe3258afb89de 0x2daa3f2c7e50b05) (w 0x99c2e04b098ab6 0x2c560b8852e9627 0x81a58dc5af0bf1 0xb4a58ec03901ea)) (q (w 0x4d40ee4b2b847e 0xf1c1e0885a966f 0x21b41f887e69683 0xb425a2c54f0aa2) (w 0xb5c17188451276 0x21b42a78a34969b 0x21a25a7c67314b2 0x175c0cc83c10506)))) (q (q (q (w 0x19cc52c886d10b6 0x296620685f7078e 0x180443685490cb5 0x218c18986730a8a) (w 0xeac1c1817102d2 0x1f2c1e6840b075e 0x7840f2885b0fce 0x1cc42287ad04fa)) (q (w 0xb9c176826700de 0x29645a682e305de 0x234434789d712e2 0x160c3ab87510e9a) (w 0x5a640f866f10ca 0x138c19c80db0205 0x14bc1268297028e 0x102c20681b30362))) (q (q (w 0x1d2c46886b3129e 0x5a42c083cd0eae 0x1f9c42d88630aa2 0x57c0c281990336) (w 0x36e40f8865103a 0x17542eb85cf10d1 0x10345508b408207 0x51c13382be828f)) (q (w 0x218a0a3c8d112d2 0xa5e2a4854f0a8a 0x28d219cc55b1515 0x21a2271c3dd0ab6) (w 0x2f405a4a5984fe 0x2a2e00982b5001a 0xf742ad82e31469 0x7840f487e710ba))))) (q (q (q (q (w 0x2a2e54587ad1683 0x2a2c5a6c67310d9 0x3415a80b49517 0x1d5c2c04b598026) (w 0x21b4171814716db 0x7843f385510ce6 0x218c33b885d16b2 0x145428680f9099e)) (q (w 0x4bc047866f1516 0x1d5c14b85809517 0x2d340a3c66f028e 0xb94034806d011e) (w 0x2a2c40f80a30f5a 0x2a2e33b885c852f 0x11bc2d54297852e 0x2de6385844a96b3))) (q (q (w 0xa4419b82490d02 0x103420782bf0582 0x12cc22c867710ba 0x25a435189ab018a) (w 0x160c3ab874b11a2 0x7c0478865103a 0x19bc01985110a2a 0x29c3d682e5006e)) (q (w 0x111c4d14297852e 0x1f9c43185130aa2 0x19bc0c1819701f2 0x2bc49d812f011e) (w 0x268222cc297108a 0x144c4d1c515088e 0xf125c9c66f0a1a 0x21a442d8b9784fe)))) (q (q (q (w 0x12c4297847902e2 0x16043a589ab129e 0xbbc5a74bb38aa2 0x14544348b9710b6) (w 0x26ac2588ad508f2 0x1f9c0f1885d0e96 0x3ec26788631766 0x2ac3d68b93097a)) (q (w 0x4bc3378459011e 0xa5c42280af1276 0x16042a78b4c88b3 0x2e4c267886308b2) (w 0x2bc49d812f011e 0x17e214bc297108a 0x2fc34087170b62 0x6c414e834109b6))) (q (q (w 0xf545e48b090366 0x1d444eb87570d66 0xf3420640bf8b06 0x21b433a885d05de) (w 0x19e434288d1017e 0x244535875708ea 0x15442c18a730126 0x144c28a84471726)) (q (w 0x1f9c431885b0a1a 0x60c0cb819501f2 0x219440e885f01ae 0x2be2048c66f02be) (w 0x2a8454540bf8cde 0x14bc431819d10b6 0x8220d9c15f097a 0x105c16880bf00de))))))) (q (q (q (q (q (q (w 0x14940fd40bf90c2 0x2e4c04c8845017e 0x23444a781b30a1a 0x156c2c087570e96) (w 0x24405e866f052e 0x2fe339886d0fce 0xb4c037823f103d 0xb5c172884505a2)) (q (w 0x2fe0488297017e 0xb5c1728b2b1089 0x153c4a18aa08367 0x216c0d98b4d053b) (w 0x61c42e881f10c6 0x2fc0f181850312 0x174a048c2970122 0x99c16840bf8b12))) (q (q (w 0x1a3c1718845075e 0x216c1e682d702be 0x7a442e81e10fce 0x2d320d9c7ad052e) (w 0x1f9c1a0c5810ab6 0x6cc3ab87ad03c2 0x11e42984459833a 0x9fc4a788690b63)) (q (w 0x21141a082d10e96 0x2c00681a705c6 0xb5c0f4885d02be 0x218c0f087e70aa2) (w 0x11663d6829708b2 0x6540d987570681 0x7a442e845901b6 0x6ce3d681e10fce)))) (q (q (q (w 0x15445c285150a19 0x65407c886310b6 0x1f9c0f4885d032e 0x1eb433781d503c2) (w 0x25441a044598366 0x145428684bd0a5e 0x7843f3855102be 0x24ee3d6866f03aa)) (q (w 0x21142eb8a590205 0xf745a0865d0207 0x14c4239867310da 0x1d2c3a6894f12e2) (w 0x15440d3893b0afe 0x7843f3815f0a4e 0x217422c80db0016 0xd0206dc7ad03d2))) (q (q (w 0xf342068707127e 0x36c431819d10b6 0x21740d981e10fce 0x75404887ad03d2) (w 0xa5c3378b370123 0x6ce09781dc81b7 0xa5e14b866f0122 0xd06177855b1289)) (q (w 0x7940ef87ad0fce 0xe0c590865c88b3 0x25c4205840d049a 0x16043ab874d11a2) (w 0x1f2c432881d10be 0x145c33b885d08b2 0x217422c87cb0a32 0x1a2c50e44598cee))))) (q (q (q (q (w 0x21a452cc40d1277 0x15143d6848705de 0x153c3f3886303c2 0x207c22c85490ab6) (w 0x19bc048829702d2 0x2d3406d867710ba 0xb9404c814682d3 0x1eb4039827d108a)) (q (w 0x1f9c42d81e10782 0x19cc43683dd079e 0xa5c40f8169078e 0x24433b885d01b6) (w 0x36e36e82be8123 0x51e0b981770d09 0xf64205833b0cb5 0x16b42e482d482d3))) (q (q (w 0x5e43414297847e 0xe0c205433b82ea 0xd141e244598792 0x5440f4a8b8782) (w 0x29aa584c8670032 0x3c5844b218aa2 0x2cde2c28be69613 0xf025a0c0a905a5)) (q (w 0x16245ae4b4d84fe 0x2e161a28666969f 0x1dde169877705a9 0x2ece2a280f90a7d) (w 0x122a5eec2330b4d 0x2f8e2e985cd093a 0x2c225f3c9ad0961 0xca41df4b0990ce)))) (q (q (q (w 0x207c48984be97d7 0x188c3094bed90c2 0x8cc1674bef863e 0xf8c1f08b0897e3) (w 0xf0407b83bc97e7 0x2fde0b381d097eb 0x19bc1bb86450a21 0x2fee1e383ae97f3)) (q (w 0xf544f186f71431 0x2ff64b785428def 0x14425ffc22b0581 0xafa58ec50b163a) (w 0x1b941604c0192d2 0x287413488fe9807 0x1114276854291ff 0x4bc0cb81dc980b))) (q (q (w 0x30261a28402980f 0x29dc2884c0b854e 0x303e079820a981b 0x151c2a284e70e21) (w 0x18441a4832a8e23 0x133430b4c118c2e 0x18441a486169827 0xa444f84c15899a)) (q (w 0x30541958616982f 0x2f143264c19899a 0x307613e8b8c9837 0x2a82602ca431809) (w 0xdda49dc2ef1276 0x81c16a4c1f847a 0x9641214c218412 0x17ba611c5a50b5a)))))) (q (q (q (q (q (w 0x1bcc1d54c25894a 0x174c3c185ca8de7 0x309e22684448f07 0x1994614c4a50add) (w 0xb943d74c2b8cce 0x30be1718ad6985b 0x17ba36ec6dd0579 0x1bcc1614c31855e)) (q (w 0xd401b85ac9867 0x14342268c04986b 0x1442602c99b0a26 0xf1c4f94c37889a) (w 0x65c07a81dc9873 0x6242b385449877 0x2df65be83be987b 0xddc1b98133181d))) (q (q (w 0x151c25289f4987f 0x1852620c5cf0a8a 0x87c0274c4381ea 0x311e2e788a8988b) (w 0xcaa624c61f14dd 0x126c1a285d10766 0x312e2f186630cca 0x199429a83b30ba1)) (q (w 0x10a45e245358cc6 0x184c30880fb1896 0x10c22e8c6730c3e 0x89c2cc832b0a6a) (w 0x3ec6258b5d0ba2 0x19cc30f86130c22 0x17941f786648863 0x247c1a185970f1e)))) (q (q (q (w 0x19cc3268a3d0c92 0x184421480fb0862 0x174a218c61f0c26 0x201229ac5cd093a) (w 0x1e9a2e8c7af15ba 0x160a5aec0990142 0x13dc3384be797ce 0x21642224c4b8c22)) (q (w 0x313e1718a02989b 0x13341e080710915 0x14d42e985cd055e 0xd0c3c7891f04f2) (w 0x19242cb8a3d0c9a 0x184421480fb1896 0x30c41e04c4b8c26 0x201a618c5350b9a))) (q (q (w 0x2c442574c518142 0x174c2e684730baa 0x9ac34186d89623 0x2bce33a8af298a7) (w 0x22d400a800f0e49 0xbd4178800e98ab 0xbd4178878e98af 0x54007882298b3)) (q (w 0x1e1c2584c5b90f2 0x82410382ce8f0f 0x31761148015001e 0xb441678069162d) (w 0x316e00c8c5a962f 0x2c5a62fc1990781 0x6462e4c6197ea 0x318663083c098bb))))) (q (q (q (q (w 0x204462e8c6384e2 0x543904c659016 0x12c2633c811001e 0x646334c698e4e) (w 0x644134c679022 0x31ae444800f002a 0x2212636c0af104d 0x2b46364c6f88f2)) (q (w 0x6540cc882698db 0xf1415083be98e3 0x31d607d854698e7 0x169a63bc5890b59) (w 0xd2c1de4c798b12 0x96c12a82ce98f7 0x31fe22385ac98fb 0x1232640c3ef17c9))) (q (q (w 0x1dda246c5471486 0x1732641c2d504ea 0x28241e04c858bca 0xd0c63d4c8784e2) (w 0x153c2a887fa98f7 0x322e55285f89913 0x772477c4bb11dd 0x15443f44a0d941a)) (q (w 0x323e23c84ae991b 0x3032648c4790961 0x1e3a649ca21007a 0x325645887bb05e6) (w 0x15ec09a80af03b9 0x824267848c992f 0x15ec0ce8a13192e 0x264264bc27f04fa)))) (q (q (q (w 0x8ec1bc4c99826e 0x28c05389909937 0xf02053c1370af6 0x2d40ee4c9d833a) (w 0x1fc42ad88ac816b 0x187c3324c9f9912 0x176e2ed86569943 0x2f8a2f6c4a50bd9)) (q (w 0x9fc2e94ca384fe 0x2bae30c8aea994b 0x329e5f580f90c29 0x199a654c5d71025) (w 0x4ea2f6c6650bda 0x2caa655c50d151a 0x8c45a04cad986a 0x2a405287208463))) (q (q (w 0xcc01c82d2995f 0x18ac1fe8c669963 0x154440b87df0cd2 0x303a659c66f0a9e) (w 0x6442a24cb59962 0x20343ef8cb7890e 0x19bc2a4854f0ab6 0x173403985ca9973)) (q (w 0x12e421d84ba9977 0x298403783be8973 0xb3a25dc34906a6 0xa2265ec2a50556) (w 0x31f465fc2d300d6 0x330612d8255043a 0x11a661c3e70831 0x160c259845d0042)))))))) (q (q (q (q (q (q (q (w 0x5c437a4047818a 0x331603881a28deb 0x331e31583eb0cc9 0x2054664c6311005) (w 0x330e1cf8cc29997 0x192a666c6311029 0x64c2a14ccf873e 0x334e1fd866699a3)) (q (w 0x203266ac2690b81 0x4c3c14cd78a9e 0x319c11b82330656 0x184430b8623150a) (w 0x169a66cc5891016 0x15dc6024cdb8b6e 0x1144268872099bb 0x201c1718b1099bf))) (q (q (w 0x2d7416b80d499c3 0x12ca671c2c3057a 0x3362672c0d516ba 0x319c2db85a7007a) (w 0x33662c488f1054a 0xf41198a850509 0x202c63385b70b4e 0xc9c3904ce78b12)) (q (w 0x33a62d38bcb007a 0x12bc3ef8b290e5d 0x1c8407b80ed038e 0xcaa594c309088e) (w 0x2ca4006803b06ee 0x201467485a10c7a 0x874150827904ea 0x126c24f880d19ce)))) (q (q (q (w 0x14d466c84730902 0x1884408880b088a 0x11342c486170c46 0x1842594c81719be) (w 0x2ca62c48b2919be 0x319c2f28921120d 0x19cc309831b156a 0x33662c4861f0862)) (q (w 0x338266fc5030ce1 0xb444008cdf0cee 0xaac4fe84470c22 0x3364594827b0b9a) (w 0xb945884cdf8b12 0x35411e87a71002 0x1114231846916f6 0x19c1558cdf0c42))) (q (q (w 0x9ec2e985cd0a6a 0x202c18d8ab518ce 0x2ca44fe84471022 0x30c2033c58919b2) (w 0x2c462e9846380e2 0x202c311832b150a 0x2ca4009800b0b12 0x20125bdc06719b2)) (q (w 0x32e41338a85150e 0x17bc40385d50a6a 0x337c62586771976 0x202c184806716f6) (w 0x2ca400588170b12 0x251c671406799b2 0x2004129825719ca 0xa040328c6713c2))))) (q (q (q (q (w 0x27861158267054a 0x20444058535184d 0x2a162c48067105a 0x23c44fe844713c1) (w 0x319c2db85a700e6 0x33645948a8504f6 0x162403386130c46 0x308c55b8c6680cf)) (q (w 0x964005828104f6 0x19c46a85890b5a 0x3ec11f872093c3 0x2fbc3088613050a) (w 0xa946338a858c46 0x23542c485ad04b2 0x2a12543c9e100ce 0x19c2c485ad0446))) (q (q (w 0x1e143904a8593c2 0x1d12594c0fb0f0b 0xbc2968ce312d2 0x2c743908cb3186a) (w 0x1264240880d09a2 0x16d431d84451452 0x12f45948613105a 0x99c11588111016)) (q (w 0x2a1c478847313c2 0x9e413a88010546 0x16b412c8a8518ce 0x20b603388d50b12) (w 0x1e1400683271845 0x152433447858b5a 0x1e1441686169453 0x2a14633827504f2)))) (q (q (q (w 0x16242d6825913c2 0x31323c2c06711aa 0x14d403388d50b6a 0x202c40885890f0a) (w 0x1e162da844480cf 0x19b2416c0710351 0x1942336c56907fa 0x3ec19749e1871e)) (q (w 0x22f2542c3490c1a 0xd241b94a8788f2 0x2dee09887209653 0x313617883f70831) (w 0x1064659c2d71915 0x32ee03582ce9973 0xddc1b980f3065d 0x32ee65d82d299b3))) (q (q (w 0xafc2588aab1025 0x20064008b5d121e 0xb4a487c0671029 0x264266fc25d04b2) (w 0x4dc3738199032a 0x338e05689cc99c3 0x33962ca823318b9 0xefc1e0827d181d)) (q (w 0x15242a18c9e99cf 0x1b0c003822c99d3 0x16cc3ae875f0d9a 0x2c22003c58f0496) (w 0xd5a675c2fb05fa 0x196c07f83090c32 0x254c4b881b1075a 0x251207fc3d50d62)))))) (q (q (q (q (q (w 0x10ac2c54ced879a 0x23062bb88c08b17 0x30f2373c57b0dcd 0x19dc4f04c3d8af2) (w 0x214e213885293c3 0x3282663c673198d 0x18944654ca18ce6 0x232e2bd8c068c4b)) (q (w 0x30ea3c7c0190f1d 0x19d46264c078af2 0x313609c8c9a9877 0x1cc2527c95f149d) (w 0x345e847318842 0x1c46509871097a3 0x19b2629c20118a5 0x14745a9466d844a))) (q (q (w 0x325644d8c9496a7 0x1eaa64dc15b03f5 0x15ec56a47ab8ce6 0x2dc00580b895ab) (w 0x1734039848a816f 0x8a43c740b98b96 0x2b7e33b8ade8f1f 0x3072653c329194d)) (q (w 0x15ec6704c1d8026 0x2b661ea8ad899c3 0x2cd262dc87918b5 0x8ec5e74b358066) (w 0x2c00681a299df 0x239614d88e499e3 0xa22679c3f30831 0x33d61678cbb054a)))) (q (q (q (w 0x209a4edc47913b5 0x2e267bc0170036 0x33e622080b98b32 0xd141ba4cfb8b2a) (w 0x33fe150895a99fb 0x2862680c03306ed 0xde2681c74d12e2 0x31b4682c12d064e)) (q (w 0x31ac13982189a0f 0x33de67b831b064e 0x2c5a2e0c5d70b81 0x1cc1424d0980de) (w 0x16ca685c5cd0b96 0xd241ba4b6996d2 0x8f41b94d0d8c96 0x173429a85ee9a1f))) (q (q (w 0x344e00c8c209a23 0xbd41148c57002a 0x15ec4cd4c5785e2 0x11e42994d15826e) (w 0x346623c85c49a2f 0xb3a68dc0f10349 0x1a40594d1d84ea 0xf8c1f08c5c9a3f)) (q (w 0x1e4e3c983be9a43 0x348e1f0822313a6 0x1712692c12b06e9 0x57c53547698ed2) (w 0x34a615283bc9a4f 0xb36166836b0779 0x83247bc8f70189 0x165400780150032))))) (q (q (q (q (w 0x34b618b878e9a57 0x1182697c019040d 0x13a43174d3185e2 0x1be636086f89a67) (w 0xe7c69ac2f50831 0xf0403881a49a6f 0x31d41df4d3997ea 0x9fc6304c75833e)) (q (w 0x109c21b8ba29a77 0x13343084ba38856 0x34fe2668a8c9a7b 0x35060b181610d09) (w 0x1a126a1cd030b01 0x64c2a24d45822a 0x28643b28a1c9a8f 0xf041f68d2c8ecb))) (q (q (w 0x2a416a4d49878a 0xbec17e8d2c9a97 0x353e19283bc9a9b 0xdd21ddc18b0775) (w 0x35461928bb10072 0xe411a8d2d06e9 0x34de33b8d36846b 0x288a6a9c0690e41)) (q (w 0x1434289899b08ca 0x2dee6268b7a9447 0x1c826aac4510b55 0x17ca6abc011002e) (w 0xd46804d5993ae 0xc9418b862e9a03 0xf140348a089ab7 0x357e11d82d49abb)))) (q (q (q (w 0x32ea6aecd5d0779 0xcc6a94d61854e 0x358e15585cc9aa7 0xb943d34d659a22) (w 0x35a609883749acf 0xdd41bb82371a59 0x35b63ba8a1c9ad7 0xf8c1f0823718cd)) (q (w 0x14bc575865a9adf 0xe2c6b7837295d7 0x35be1f183e118ce 0x27826b8c4791025) (w 0x4e41bb4d7395fe 0x16dc57f8baa9aeb 0xf8c1f08c670716 0x35bc33b83e7064a))) (q (q (w 0x35be033881295ff 0x2a7c3284d77902a 0x24fc1cf86770b6e 0x19c4098a190f3a) (w 0x1f7c1e38ccd0ab6 0x319c1f3881707ca 0x2bfc40183e307c2 0x192c57d86508f3b)) (q (w 0xe7c57dc5b7153f 0x333609b8c1e95ff 0x35e663d8c7d1a55 0x35ee1c483931a55) (w 0x2b826bec3eb077d 0x10226bfc06f00e6 0x643e344099252 0x1f5c00787d7002a))))))) (q (q (q (q (q (q (w 0x1ea63d486148f8f 0x1f5e52686730ccd 0x6400a800f0eb1 0x9c45fa4a4d9162) (w 0x6400782089b03 0x361618c83729b07 0x242c6c3c1650fe1 0x16bc5dc4d8983a2)) (q (w 0x362e30f864a9773 0x2c226c3c17b1b0d 0x11e45234d8d8c62 0x363e1f383bc948f) (w 0xb3a6c8c3e70cc9 0x15444194d9384ce 0x5400c800f0e92 0x365e31888629b2b))) (q (q (w 0x36660b8817b0fbd 0x21a26cdc1670fd1 0x240c4854d9d9922 0x263415f4d9f857e) (w 0x315600c8c54931b 0x368615f89470961 0x368e13480951b3d 0x30162bb84cd1809)) (q (w 0x11be233846f1181 0x214c415859d1181 0x284c570846f088a 0x13342bb85431486) (w 0x160405088dc9b4b 0x369e05084b491bb 0x29ba642c2791909 0xb8c2064da98c72)))) (q (q (q (w 0x36b61c0840a9b57 0x17ba621cc0f1885 0x92c2d944a98952 0x36be1c783728497) (w 0x2ba633b85b715d1 0xd4c25d88cf040d 0xd3c1b983750072 0xb8c49544bb8692)) (q (w 0x2844954db18142 0x36d605081d29b67 0x196c2bf861917b5 0x166c2cb86489b6f) (w 0x22f448b888a9b73 0x36f612d82fe9b77 0x36fe1de836b059d 0x36426e0c3250c29))) (q (q (w 0x3cc2864d918cea 0x28da6e1c66f01f6 0x8f465e4dc58cde 0x20fe1ec883e9b8f) (w 0x1c5a02cc05904dd 0x174a6e4c5570aaa 0x1641604dcb890e 0x1bcc15e4059857a)) (q (w 0x37362fd8cd88de7 0xaf415f80250459 0x62c18e83be804b 0x17cc22d85829b9f) (w 0x357613e8d5c9ba3 0x926e9c18b077d 0x73a366c6810d9a 0x134c5024dd58222))))) (q (q (q (q (w 0x27ae4f586589baf 0xb422f0c4970bc1 0x376e4fe8dd98502 0x25aa4e6c0a51399) (w 0x153c2c04ddd814a 0x37863428dc89bbf 0x378e342871f0895 0x19e26f2c309124d)) (q (w 0x8cc66d4de782ee 0x37a617785f899b7 0x1bb26f5c2d705a1 0x26bc5754ded8a9e) (w 0x23c1694aeb92e2 0x37c665f8bf09bdf 0x1932020c0410181 0x19e26f9c6230732))) (q (q (w 0x24fc2c04df5813a 0x156c47183ac9bef 0x2e3a6fcc3d502ca 0x28a26fdc17b0a9e) (w 0x28a62fb85810baa 0x1c1438389d7127e 0x37fe39f8a5a9bfb 0x101c46386ff1b59)) (q (w 0x380e2a88b149c03 0x199a702c1650759 0xd6c1d64e078c3e 0x23443478e098816) (w 0xeaa705c5810eae 0x236437882bd06c6 0xd6c1af86f286c7 0xf3c1b186ff122e)))) (q (q (q (w 0xd761ae81d286c7 0x196a0b9c1731bcd 0x162421846f38a9e 0x245e07d832a8863) (w 0x379e14a829b0bed 0x102617080950811 0x258c2a7817b15d5 0x1c043788e0d82f6)) (q (w 0x10cc3624e0f8dfe 0x1b0c39c851a9c23 0x2ee65dc86588e73 0x384e14f82ab0b9d) (w 0x29661e782e314b1 0x307c1b98cbb1969 0xeb270ac23d196b 0x231c37888cd1632))) (q (q (w 0x2c660bd840d0dfe 0x572559c2611565 0x11e46d04e178222 0x386e31585ec9c33) (w 0x38761a2834b06e5 0x242a5bacb750b9d 0xc9c25f4e1f8142 0x283e23c8a0e897f)) (q (w 0xdda710c22f19b1 0x388e0e9822b0222 0xafa712c06d1c25 0xc52713c2e10132) (w 0xfb458443158dd2 0x8ec65a46e987d2 0x9f45ca4e298022 0x38ae0c78d48972b)))))) (q (q (q (q (q (w 0x12cc716c4470b55 0x5410383789c5f 0x34b41148019001e 0x38ce15181c69c63) (w 0xefc1e282a10805 0x74c48182c29c6b 0x25c43378db69207 0x36de463874b0d6e)) (q (w 0xae471bc2d30085 0xae616b808f0456 0x38e10180e30629 0xbae1bf82eb081d) (w 0xf7a18ace330781 0x307c02146f98df2 0x38e604a89329c67 0x10a71dc5890a69))) (q (q (w 0x9fc6a54e3d990e 0x1f7c2bc87f09a97 0x38e271fcc890ab6 0x14545744e3985c2) (w 0x118414f89ee9c83 0x9641bb4e438cde 0x29060b38a409c8b 0xefa723c5b70b55)) (q (w 0x392e0e18e498372 0x192a726c4f31ab5 0x26470c4e4f8b6e 0x394617982d09c33) (w 0x2844014e5384e2 0x38b61158e2c9cab 0x395e17b822f05a5 0x39661178aa905a5)))) (q (q (q (w 0x360e11480151b05 0x6e45368e070659 0x193272dc3f10316 0x19bc72ec62b0736) (w 0x71c2f1808c9cbf 0xa940098107050e 0x19bc7038669065a 0x2724079815c811b)) (q (w 0x28f44c08629065a 0x397c337804b0746 0x27263378db8820f 0x272472f81070f1d) (w 0x12c1d1815c820f 0x269451e8d2a8097 0x692730c66f0c3e 0xb02731c019002a))) (q (q (w 0x25a4732c9e506be 0x1a2c2fa4e6791a2 0x34a61f78d289cd3 0x22d2520c5511481) (w 0x2341df4e6b9396 0x88c1528bcc811b 0x1e4e3c983bc979b 0x2e9262ac8b518a9)) (q (w 0x26342c04ba587de 0xb8c6fe8900931b 0xb8c2fb4e6d8cde 0x39c624385ce9cdf) (w 0x24fc2fc8a9b0b05 0x1034382870713ae 0x81c1b94a9b85c6 0x39d600780151ce7))))) (q (q (q (q (w 0x259273bc0990f61 0x19bc22084430ade 0x18bc30485ac8887 0xbc018850f09d2) (w 0x88c0ae8471009e 0x1494326892f043a 0x153c0e644e98cde 0x4a44ac87430e42)) (q (w 0x62c0da84e90222 0xe9c0fb8b5d031e 0x39ba0dac1d902be 0xb8c62841cd954a) (w 0x275c25985f909d3 0x16043a587511356 0x3ac27a810c8c5f 0x16b4304858a821b))) (q (q (w 0x90c31784470a1e 0x874021815d0092 0x43449785af03b2 0x7ac33785250c9a) (w 0x11e453340498446 0x2034409894f0c5f 0x16045c7874b102e 0x7640af80490222)) (q (w 0xcb430585d28093 0x2a961de8bf51a72 0x3e4091859d0a1d 0xabc03885cd034a) (w 0x76413c8aa513be 0x1934024822303d6 0x19bc64f8525125e 0x15dc02181b503d6)))) (q (q (q (w 0x6d63ba85f88093 0x10c46286e5057d 0x1efc2a787b683b3 0x99c5ae81d88dcb) (w 0x19bc49785af0086 0x1240ef83ed0782 0x39e62bd81f68093 0xb8c64540498092)) (q (w 0x39f63768bf69cf7 0x201c4428c510fd6 0x10c740ce7b1cff 0x19bc49785af03ca) (w 0x15dc0f58c9f03d6 0x74440340498092 0x1d5c46888f3081e 0x10c5ae88c50b02))) (q (q (w 0x23144c64e8382be 0xf04133898d8086 0x10c5ae83ed1d06 0x335e66b88169d07) (w 0x1cec24988870865 0x1bfc28d84b113ca 0x107422a84df0e56 0x2b7453186bb118e)) (q (w 0x57c18a4e8583a2 0x15243728cd71d0a 0x10c5ae83ed1d06 0xd9c1604e838aee) (w 0x3a0a742c6ff11b2 0x55c1bd813d03be 0x742741ce790092 0x25044804e878dda)))))))))) (q (w 0x39fc0218e898b02 0x7940218577193e 0x1241bd8e8303d6 0x1e3c6c183c48093) (w 0x10c2d78e7a9cff 0x1d07 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,3874194599633979097127),(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(18,91284746309640615218200616),(22,127242025229758921382625287),(32,10035141375435468800007),(33,1425454),(35,7140235206648326454113541548023822),(36,623989184498667171627671068825),(37,7969754632302258978961),(44,747805852612901954708832616486),(45,12323911287395169435718),(51,133606434652190),(70,23112481472864262100164101485940887042511300927632),(72,141299459285046),(83,824246152782291087),(90,549697971582620330679600234630),(91,95668115996815),(92,1058471821681836236),(95,133606435012778),(109,1445681871819456526),(113,282270278373146871828672757766),(116,127242468005662085500534803),(127,8458230325794783856397525666996250),(129,61057653792546199668441134),(130,127558517252313),(131,5132001816270103577132967065231505),(132,133604757168309),(134,1103480875222524053),(144,842274297670213779),(163,123615100291544634567647238),(166,9335147001365508333762),(168,1860037229746470986),(180,14020966716625669070901),(185,117570471193471488694116358),(217,999886538786627726),(218,27649703984),(230,59379802447919),(236,7084333429811447152654),(254,80273610948643),(258,23757471843),(259,873790146729820294),(260,873792345753075846),(261,873796743799586950),(262,124804368777350),(266,14905419600110310195234),(267,873791246241448070),(268,873793445264703622),(269,873797843311214726),(276,107214464712872),(278,1324087979945549830),(280,792729753027223687),(282,68915671629080378624761991),(289,819750800968704134),(293,197919140020263),(309,10994520702001000833034),(310,10994736874783114616842),(311,10994736881380184383498),(322,837765199746654346),(323,1053937981860438154),(324,1053944578930204810),(325,1053944579064422538),(331,8670884054231241834631),(334,562999985562935344),(348,3288653839),(358,465521978879489530049099808910),(373,1441187618577784849),(385,105564995960976),(386,1153040260252139612),(389,16616688732438838669006218255830958086),(390,1094477526070509718),(391,11585073225236054728730),(393,282280554095039643588122443794),(394,66497856896844568011686036),(405,837769598330101906),(406,1089971177462849682),(407,1089973376486105234),(412,562998336295469085),(413,122407096840658888262115334),(415,1058456975657246874),(416,562985691575984145),(430,10551794345579810906126),(433,37781330205429361757511722),(439,77379812762522044486721710),(468,109411771653769707727052827),(477,6936818042713054355603),(515,1288059732078313497),(516,19647258430253989441560593),(536,139104530292918),(537,14794739153262386675778),(545,1139536614773178524),(548,1589821252104175642),(549,179225227747334),(551,999917878022160519),(556,1441187618846318617),(560,9445602263284059603117),(561,76170997623361410262450315),(565,1153055109766635701),(567,133606300934345),(573,133606435135689),(575,12175328519691929477130),(580,128657491853515),(581,119860459298954),(582,8634076146023963771018),(583,128657491845258),(596,138554371309709),(604,1712272),(605,1103488573884522677),(607,1094498968963309715),(609,1522279351851835410),(612,284756435538809090376894529542),(613,140753864687817),(618,1089990970819895442),(619,842273746773524627),(624,16309379273),(625,562998336295403549),(628,864777993162448911),(629,9445872497405053075629),(661,563000537063702554),(666,129207784546474),(667,122059885166615),(686,2515266406971510306941989988876316),(692,9335079443521531822237),(696,138553297944732),(697,3023201),(707,9334975834338937225364),(709,16242262243),(728,1558304301117038618),(729,197919140020264),(736,1630371791766306858),(744,6862900443330613035034),(749,14020088509751536353357),(752,2515288693821595332952751874785324),(757,138554371817644),(758,9445872510601138765996),(759,138554371571884),(760,102816619479187),(769,940939013525403965817992208413),(782,28991602702),(786,9445872510051517423829),(790,9445872505652396794013),(791,1558314197728321562),(793,26106282038),(822,633901773675279393490155708573),(828,14351864145614343323654),(829,1860046026913366058),(830,14499438098204019736582),(831,14647012050793696149510),(832,14315123789751604543522),(833,14942159955973048975366),(834,15089733908562725388294),(835,15089887040847405711394),(836,3449143),(837,3023169),(838,3514655),(839,3547451),(840,4612167954171159003196),(841,14499591230488700059682),(843,3285257),(844,3350793),(845,3219725),(846,3350797),(847,3481873),(848,3514641),(849,3547409),(850,14647165183078376472610),(851,68726658236508),(853,3449113),(854,3547417),(856,3416349),(857,3547421),(858,3023135),(862,140753864425625),(863,238054401105934),(864,14794739135668052885538),(865,14499591248083033849922),(866,26844479542),(867,26307608630),(868,27381350454),(869,846779546028261515),(870,50180385215554181418736295569766285346),(872,3350823),(873,3186987),(874,3219755),(875,999917870706810954),(877,3350827),(878,1445681871819456550),(880,3481903),(882,1135026962529230864),(883,100615985512590),(884,6973711533059362496566),(885,3383607),(886,2351196),(887,3547447),(888,3383611),(889,1711436585662898236),(890,11621863147636018077725),(891,37782879880552540019073050),(892,2515266397298923014271456770277404),(893,3350845),(894,80273610948675),(900,57178967179312),(901,3187015),(902,247615514018863101733507317766),(903,3219811),(904,68916963058805820916039834),(905,3219787),(906,14942313105852063088706),(907,15052993570294320398402),(908,3285319),(910,80273610948709),(912,711649014735487006),(913,3187019),(914,1089951383434608754),(915,3023183),(917,3481935),(918,3514703),(920,34458075586179676921987090),(924,30226429389155004641198104),(926,190769629986872),(927,2842911),(929,707150362641645626),(931,1139539913509396685),(932,702641815480746012),(935,1094478076094898330),(937,414381199403401290),(938,563013732344332380),(940,1053922586415644778),(946,563008783467905072),(947,3416427),(948,1562807901146923050),(953,125903880405126),(955,8633913992245169733770),(957,7248609368),(958,104575478007447634317598735),(961,8670987639222433071242),(962,1049464071731642562),(963,23287382030),(964,11585118278274758623261),(965,1950108670390165526),(966,837771247530205330),(967,1026919683100868776),(968,1441187618846343197),(969,8633923006042299809964),(971,25569230936),(972,8633918497494601515146),(974,869298644481982494),(976,3383659),(980,73753441168057331587858579),(981,76473192193793466381697218),(995,810742502202212376),(996,134155989614649),(1003,1153060609204125869),(1009,59377990467632),(1010,7248478256),(1023,190767348006926),(1024,6775072594736872621056168506556446),(1036,564567761377705758646892470426),(1037,157232243359761),(1039,819735405792378934),(1041,837749804301860922),(1043,864771402066083904),(1045,133605831188693),(1046,8043694749126906568850),(1047,40684010815502),(1049,981864992377716826),(1050,333304857412976654),(1051,1292583126337929242),(1053,9445872510601139028172),(1055,123617277192009961460531234),(1057,1135006073687965820),(1059,15089887047994768236578),(1062,157240564899854),(1064,111230621236496047931850860),(1065,1026942225639629000),(1066,1094496769738727571),(1068,16309305557),(1120,133605361385670),(1121,13429788191944845393964),(1122,105564794388529),(1123,3383583),(1124,2629919),(1125,120407194755214),(1126,1288079525166702614),(1127,846779546229465235),(1128,3547457),(1129,157784281120816),(1130,133606435258566),(1131,1026940025743884441),(1132,3383599),(1133,194065882890262),(1134,50580689248278),(1135,48380592177166),(1136,48380592209934),(1137,2580572),(1138,18112759891526742782501747786997104674),(1139,48380592209942),(1140,15839617219),(1141,1094496770007457994),(1142,22482321456),(1143,4787213233618450761585851674787980),(1144,133606502392010),(1145,3547423),(1146,238046348001294),(1147,1661854651919745032),(1148,1058448728514674830),(1149,103366643630123),(1150,1094477526137757846),(1151,4612167936026331176974),(1152,175926222979119),(1153,1734183115005848895502),(1154,101167352135703),(1155,133606502391978),(1156,9482617366215348445331),(1157,1288079525166702606),(1158,11142315338119512449038),(1159,129203220398110),(1160,127556637810823),(1161,8965991420966902775942),(1162,17181663391),(1163,950361788171845811),(1164,8966117539350199099539),(1165,166578092195854),(1166,1288059732078305294),(1167,837771247731761298),(1168,1153060609203740843),(1169,2398346977999235465242),(1170,1445688469694595114),(1171,4611978784842518511658),(1172,1445681871819423758),(1173,1771099121151404851214),(1174,127558516924591),(1175,140753059119257),(1176,139104530088114),(1177,2398346971950243561486),(1178,851266649557827642),(1179,3121505),(1180,3121244),(1181,563008781655957521),(1182,1094496769738457235),(1183,3514721),(1184,2892097),(1185,2629724),(1186,50581897445424),(1187,2744623),(1188,3121473),(1189,194068164870192),(1190,2097371),(1191,3383643),(1192,2892123),(1193,3416379),(1194,2580767),(1195,3121499),(1196,1134987379708313724),(1197,100617126535338),(1198,878304192523108507),(1199,122060556427459),(1200,2629943),(1201,1414228693312036890),(1202,140754468774108),(1203,1094477526070542490),(1204,3547439),(1205,792729753295634571),(1206,100617260753046),(1207,9335079443522806939842),(1208,3416445),(1209,1153060609136795801),(1210,16980361409),(1211,16980336833),(1212,100617260572822),(1213,14315123807345938333762),(1214,140754468774076),(1215,480377561656164984347566645382),(1216,1153060609136984248),(1217,9445602263284059619501),(1218,133606032556210),(1219,16309330098),(1220,103366643826827),(1221,842270997189091467),(1222,7084333429810641846286),(1223,999919528296235155),(1224,8191178609932020826246),(1225,842260551895662682),(1226,1058448728581857446),(1227,8191142586083341156491),(1228,8191196638075298168971),(1229,14899765398),(1230,27716534286),(1231,1062978718233223343),(1232,5906153486),(1233,14564253710),(1234,139104530219186),(1235,2398346971951317434382),(1236,100617126535310),(1237,3383631),(1238,2892111),(1239,3416411),(1240,133606435078322),(1241,1153060609137115352),(1242,2744607),(1243,19260817422),(1244,127556637876399),(1245,100617059385486),(1246,1134992872366907451),(1247,8929061886975671803965),(1248,851282596369686674),(1249,1597606),(1250,2398328957551734079502),(1251,783706608773414958),(1252,15369756888),(1253,16309330130),(1254,842269899086766219),(1255,118760544657558),(1256,869295345141883022),(1257,869297544702107818),(1258,17181745336),(1259,3481969),(1260,28522119216),(1261,4612172466017123393565),(1262,1058456975791464618),(1263,129206173802669),(1264,127557845917879),(1265,94905289007684416478355482),(1266,1441187618644942865),(1267,3023211),(1268,1099011913835520147),(1269,4612208495362153349176),(1270,102816753819802),(1271,869297544030929050),(1272,2028404384168011861222355525255174),(1273,2398346971951317467150),(1274,1135028616293875868),(1275,8191345281055680061599),(1276,129207784136843),(1277,1711498158918238268),(1278,129207784038539),(1279,96218408665131),(1280,1103503419372044444),(1281,202864257859632),(1282,8191345281055680061587),(1283,3481963),(1284,103915594293390),(1285,96218677321870),(1286,67101840096722676924661899),(1287,13355929156955450859567),(1288,1153060607592603709),(1289,122060489121946),(1290,9445872510600199282875),(1291,24698003633),(1292,1711436585058926652),(1293,1094496769940209818),(1294,202318528995376),(1295,7084252354570109820987),(1296,122059884912775),(1297,8412715218238961189014),(1298,864790646137094288),(1299,7084401006900703273116),(1300,13578389046073532842032),(1301,77380550704348085270282452),(1302,140751985377385),(1303,7084382990303103352984),(1304,486415151189540878),(1305,2072795),(1306,414379548592275504),(1307,1094496769940324502),(1308,563007132388515888),(1309,140753864564905),(1310,140753864687785),(1311,8154384215269987958920),(1312,409875946682949654),(1313,999919527894032538),(1314,1094498968359362743),(1315,3948017612971300872214),(1316,134156727967954),(1317,1292566082363932698),(1318,1053941280395296874),(1319,8634076146574324023500),(1320,122060287369351),(1321,1441220604597829661),(1322,50583441063950),(1323,1630371791766306890),(1324,563008781655957551),(1325,12765628834750780399645),(1326,3948044635120968810538),(1327,68915929865478613935382674),(1328,134702725243050),(1329,48380592209937),(1330,1288061931101593622),(1331,1558314196654440474),(1332,23287529560),(1333,414381199403401242),(1334,139102986395829),(1335,1099011914909311159),(1336,139104530301148),(1337,5906186310),(1338,8966117539901095518355),(1339,1089990971155439762),(1340,1153049062452568217),(1341,140751985254553),(1342,129758144053323),(1343,7084382990303170461847),(1344,4612172457769041354808),(1345,1818817),(1346,134704335896755),(1347,1135035757280059467),(1348,2842716),(1349,102816485294234),(1350,122060287918215),(1351,9445831977653528838325),(1352,12765709907790410276893),(1353,127557845917849),(1354,22482354280),(1355,6980042800),(1356,140753059119193),(1357,1153022664039170095),(1358,109413756493959),(1359,9445868005901865517236),(1360,1441220604597854256),(1361,73449401725068866288173190),(1362,40712374276968590292078443919377154204),(1363,7248609372),(1364,824256049930616982),(1365,129758143275051),(1366,950360688727310483),(1367,2072798),(1368,140752656728233),(1369,124257230577833),(1370,15168102569),(1371,133605830877365),(1372,11584965138294637936671),(1373,100616455266454),(1374,133604757135541),(1375,12765561280205473407007),(1376,28522151984),(1377,133604757119154),(1378,1153060607324782773),(1379,6174621710),(1380,50582501187601),(1381,8191340772507713495179),(1382,2883805),(1383,1153040260252131420),(1384,1153060607593250997),(1385,28790276110),(1386,1504321033469116566),(1387,1441187618577842201),(1388,4612203982417885093917),(1389,101167352135815),(1390,38484987559953),(1391,134154915684535),(1392,133605361270938),(1393,95667175825457),(1394,6715367030839668039826),(1395,1053937981860438159),(1396,14497095849),(1397,1032515441575152628765896966170),(1398,134156726722611),(1399,40684010815505),(1400,1094475876803010707),(1401,1139540462862344379),(1402,9445872510598051668141),(1403,842273747780214938),(1404,122059884773511),(1405,9445868005898644258985),(1406,13355969693751284949066),(1407,9445868005899248238761),(1408,238048629981240),(1409,4612208486017445355549),(1410,157784281153592),(1411,2398346976348290105366),(1412,819754099772031030),(1413,9445872510600199233693),(1414,1135036313882042570),(1415,122060287819799),(1416,9298217483319410770059),(1417,1630397080600928354),(1418,12765561280206010277917),(1419,7158129430352400441490),(1420,455617246170867498827846647839),(1421,24697970736),(1422,8191327255111224582282),(1423,864791744373555351),(1424,409875950105501722),(1425,6774587281134452704859812604198978),(1426,1878069771875745852),(1427,202318528995432),(1428,1103483076057931942),(1429,96768768458887),(1430,139103791669429),(1431,1049457474527355030),(1432,140751984828473),(1433,12765709898993713274909),(1434,122059884716167),(1435,13288415331),(1436,3514456),(1437,2629720),(1438,100948995664980433105911874),(1439,183640319934536),(1440,792729752825897095),(1441,118761349963929),(1442,6973711533054328791094),(1443,2744641),(1444,1711436585663029340),(1445,122060286877767),(1446,1058449279075868826),(1447,133606435135701),(1448,1558361475721682970),(1449,140751784042649),(1450,1851593),(1451,6774607083036556160683792234790918),(1452,119310502117542),(1453,139104530219221),(1454,86871082655759),(1455,101167352062102),(1456,183624683593798),(1457,1153049062452682921),(1458,122059885043847),(1459,1441220604597854264),(1460,31737992437986521172475938),(1461,563013731270459452),(1462,3539036),(1463,851282595832750218),(1464,8670969634721742667915),(1465,8670969634721742938251),(1466,1504332033685798926),(1467,22416023695),(1468,213859844022278),(1469,55314924076476331686182942),(1470,76473192009122789901680778),(1471,238054401105946),(1472,85218056986646),(1473,1139516821147566234),(1474,9445872510600199184563),(1475,193522435817501),(1476,8966180598542350631106),(1477,122060287426695),(1478,8929066404872709161106),(1479,50579615465494),(1480,6174621766),(1481,141301338259470),(1482,846779546028187787),(1483,1058448728716075162),(1484,101167351947411),(1485,15571107911),(1486,15167463495),(1487,6369280803736230665563365718851643),(1488,1711471770639171676),(1489,138554237280443),(1490,1139539910891774106),(1491,1058452027854921882),(1492,202318528970829),(1493,140751985369257),(1494,999920078253408331),(1495,10588994098295986184221),(1496,1094477526137757862),(1497,999920078253801619),(1498,175934276116540),(1499,8412710713539151020189),(1500,114857398425086569049038908),(1501,2150183021712667094620374800023562),(1502,122060287500423),(1503,59378594349070),(1504,999917877820907655),(1505,141301808414886),(1506,125358889861314),(1507,106115490046128),(1508,68726724976669),(1509,1044959370579132584),(1510,73148756690155549895319725),(1511,8929061901822569136274),(1512,1089973376687267975),(1513,2883801),(1514,122060287697031),(1515,14899814550),(1516,940931153368163991241764642875),(1517,140753864425561),(1518,127558516859049),(1519,222108395831336),(1520,8597182656225532633238),(1521,1058470171877130378),(1522,8929070911221921120426),(1523,5906186254),(1524,1153055659522449589),(1525,1094478076094660755),(1526,601707171482019217629267410998),(1527,133605830910133),(1528,96768768688297),(1529,7121294495598012334134),(1530,103366643761299),(1531,1288079523287638030),(1532,1157533968167649430),(1533,1414234190802927642),(1534,626466576841461225469494444186),(1535,1360178899908419598),(1536,1950085030084952078),(1537,468400752680026126),(1538,1094500068474699926),(1539,986404327542382734),(1540,9298023808193931870364),(1541,9298023808193931911324),(1542,73148203422954522642923666),(1543,873796744135131270),(1544,8966135548799832473746),(1545,133605831172274),(1546,133605831172277),(1547,16616688737389691836617105506075492358),(1548,8966135553747634798738),(1549,9445831969406386192568),(1550,8929066404873044705419),(1551,101167352111254),(1552,7158124910807975280774),(1553,1017922379652120710),(1554,138554371711148),(1555,1026937276964856002),(1556,1067474622353146012),(1557,77380587606835734288760988),(1558,837748699420827695),(1559,1441187618577834009),(1560,9298217483319410770074),(1561,18136064235225958058344462),(1562,15167774855),(1563,122060287844502),(1564,6973162020229423120398),(1565,1139516820946280621),(1566,1139531115805270173),(1567,7158165463547197513866),(1568,623992812383074786120691843226),(1569,73753440987893553203069062),(1570,900819440941211782),(1571,8707845098571758911578),(1572,1139544311555645623),(1573,9445831977654804037814),(1574,100617260753031),(1575,202864257859631),(1576,864777994169081871),(1577,163425616307353245215308726278),(1578,1089970077414260850),(1579,8412584591307564245134),(1580,564559297937638673671957897362),(1581,837768498281513018),(1582,8412526042313250930856),(1583,846779545692659851),(1584,7158183480145401471146),(1585,7158183480145401471149),(1586,465521978694990563564387024926),(1587,810742502202261534),(1588,24763777038),(1589,864790096045736000),(1590,7084337941660231131200),(1591,981890279064297536),(1592,7084391984856363483200),(1593,102816283992218),(1594,8191340768108727459987),(1595,133606434980006),(1596,133606435258534),(1597,102816753819818),(1598,101716571013289),(1599,15167963207),(1600,76473487157030168680571050),(1601,6862977020473640075402),(1602,1139539913509134509),(1603,842269349196808334),(1604,138548934844507),(1605,6980075568),(1606,837755298839748666),(1607,183625623232582),(1608,183625623232526),(1609,73148203422930330165854343),(1610,4746529559774594979481672800354320),(1611,986391134476787871),(1612,8191178614879823151238),(1613,977386684672082064),(1614,986391685037899935),(1615,138553096110173),(1616,139104530301116),(1617,8670987648018593210506),(1618,1058470170803527855),(1619,1099011912359174291),(1620,1053929182612791326),(1621,67103352927907749632868498),(1622,124256626532487),(1623,6457072074813548388382),(1624,96768768532615),(1625,11879120988),(1626,7158165463547868733606),(1627,8670969634721742692491),(1628,9445602263833814827100),(1629,96768768655499),(1630,130303873360038),(1631,70729023428980979902275750),(1632,1053944579802652841),(1633,9445872482560438042793),(1634,7490215850328657715346),(1635,139104060137653),(1636,100066162270238),(1637,133053122068510),(1638,101167352111263),(1639,1153055660596273321),(1640,8191345281055680061597),(1641,9445872510600199184541),(1642,13355929156955920621615),(1643,1135026963468754974),(1644,8929061902373466046630),(1645,15168037033),(1646,1026941125657837718),(1647,128104850071694),(1648,842273746303697030),(1649,842269899086880907),(1650,8375632554165831827623),(1651,58639839069350577686372486),(1652,9298158927726081425501),(1653,7121262966551994310710),(1654,414366903805804573),(1655,73146875099735434166681735),(1656,837756402579759239),(1657,9445872482560236757168),(1658,8744810635517526139046),(1659,4929100957977402469016370397888576),(1660,129207986045146),(1661,15772459226),(1662,851281496925184150),(1663,851280946699559085),(1664,101167351849095),(1665,1589839395119923260),(1666,1094475325906346131),(1667,601696894284332867983982583872),(1668,7158129430351393734795),(1669,8707921672960638042284),(1670,9445777902020192542870),(1671,101167352135855),(1672,1135036313881641130),(1673,4624869764775942602002249773301894),(1674,13087727775),(1675,1558304301049856026),(1676,1630361895557619754),(1677,8043492070650799120522),(1678,1058442681200779430),(1679,711653962940539014),(1680,68915893012529460567990440),(1681,70729281732942006387622062),(1682,101167352135833),(1683,698108525884932178),(1684,1139541010403442861),(1685,124806650757288),(1686,8412557571359201657000),(1687,564559297457987292910505246854),(1688,9445602263284059594925),(1689,1135041812513841332),(1690,9445602263833815408809),(1691,106115489980585),(1692,65893947393870761792094364),(1693,8670843516337842946223),(1694,134156727894235),(1695,1094496769940324487),(1696,123615100178952994481725446),(1697,68726658138172),(1698,1012654900665982928595003260938),(1699,8191345281055143190685),(1700,68915671624569631903293594),(1701,8670811983992216232071),(1702,68915893003520062491336849),(1703,1094478076094898346),(1704,1094477526137757831),(1705,5829869268257387700254),(1706,15570616455),(1707,107212988104734),(1708,28522152040),(1709,9298262511619103187123),(1710,842270998598623371),(1711,824254950485901447),(1712,851276548451647627),(1713,1058470169125691562),(1714,1135036313881682090),(1715,711647909250457630),(1716,101167352135827),(1717,8412557571909225906326),(1718,226507784806448),(1719,133601266843678),(1720,1053929180330811422),(1721,633901471370019495290552639668),(1722,101167352037511),(1723,86869069873182),(1724,8375664084311025746090),(1725,124806986391724),(1726,1139513522210095258),(1727,133605361016971),(1728,846779546028318867),(1729,1026919682631098536),(1730,828762948898177171),(1731,981870484633411611),(1732,10552519480646496935950),(1733,1153060609137115320),(1734,819754099772031091),(1735,1139516821147631786),(1736,1139544861982597307),(1737,96768768655403),(1738,68916815309192502525001821),(1739,119858982183002),(1740,711654509138894875),(1741,6862891406993494630427),(1742,12323478983612450652174),(1743,27505239328232134907518990),(1744,333292763858944014),(1745,32342123247851515010080785),(1746,1094502817858281626),(1747,1504242962169978911),(1748,9482720952853525373111),(1749,175926223011887),(1750,1441187618913443865),(1751,106115154460838),(1752,292759816852725782),(1753,216198623187427350),(1754,157233317142550),(1755,10589435502189645365308),(1756,17181745368),(1757,792357796103220073476047437872),(1758,864792845160399020),(1759,56826413437437686773571754),(1760,1099011913835569335),(1761,141301741150355),(1762,1157558709595603094),(1763,130304410247341),(1764,15053106169082238533698),(1765,1058470171944239243),(1766,6863017558368784269427),(1767,846779546430840979),(1768,202333762715721),(1769,846779546229514387),(1770,157240296464410),(1771,8966117539901095764115),(1772,1058442681200525451),(1773,1058470169058599051),(1774,792729753295659147),(1775,23623344219),(1776,2535548816574497813491397035114502),(1777,21763284487978060213207046),(1778,6604497364079528575018),(1779,24696561709),(1780,202317119365137),(1781,96218677100593),(1782,19261268059),(1783,96768768655375),(1784,70729023428980979902259366),(1785,1153055109766717621),(1786,117570471080879847869898762),(1787,3514460),(1788,562982392370028573),(1789,562999985160052758),(1790,1445796234854367280),(1791,10588913034053053308957),(1792,2398346975798534291481),(1793,1558295504352665629),(1794,11584825526706189361181),(1795,1153060609137017020),(1796,96725650417215588662698010),(1797,3394493676527645286426),(1798,1032536902406527517464153514015),(1799,97025262704693799339647007),(1800,34458075586175828362805302),(1801,129206173704365),(1802,873799495061995695),(1803,7969822186296535220247),(1804,3948013085731368288273),(1805,9445872505100493562028),(1806,103916131229862),(1807,1288079525166833695),(1808,73146875104243433854066857),(1809,10552366373101231136782),(1810,1058443230822129803),(1811,1360122824748253201),(1812,828762948562706567),(1813,68915671624569631903293579),(1814,15569838119),(1815,183634012454926),(1816,68915671624575129729958038),(1817,101167351906350),(1818,76169411027718040785748122),(1819,96768164479022),(1820,2398346971400487747601),(1821,133606435037354),(1822,842268248410013742),(1823,9298163401636813971486),(1824,12953395289),(1825,8228117154419229171866),(1826,1049439880529387670),(1827,13288939686),(1828,995398884292706461),(1829,121508585685149),(1830,9298262516566905512115),(1831,140753864425641),(1832,788225053955334286),(1833,842269349196734606),(1834,819741997224288271),(1835,824254950418817166),(1836,824254950418858126),(1837,77380587350110762104496283),(1838,1153060607324758169),(1839,1139533315768230041),(1840,76473524212666594382725292),(1841,564566551012904980684949651611),(1842,792372901440348734391310229518),(1843,130868618297737561342353422),(1844,176478864867376),(1845,15369650290),(1846,9335056907372392284207),(1847,202317387800623),(1848,1062978719373934731),(1849,58639691477385238230941830),(1850,4624869765985163605556354891448466),(1851,864770297587687439),(1852,122608432677008),(1853,57180779192367),(1854,414381195577761806),(1855,8412557569709464420506),(1856,65893541430376104500887599),(1857,128104782331969),(1858,11843057419692470886414),(1859,50579615465486),(1860,50581897412655)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575404,get4 s2575404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91402386970e75 0x1a7c395874b0a36 0x231c26f84550f1e 0x298c56e83bd0d76) (w 0x1a5e0af81b703a2 0x6fc1318e171c71 0xf141e0878f078e 0xb8409e8a610d2e)) (q (w 0x98c13381d884c7 0x2d7474186e519ae 0x16bc292864d1392 0x10c0ef866f125e) (w 0x29ec3118c6a83b3 0x76442e8631111a 0x766292866f0c9a 0x360c1de81b70789))) (q (q (w 0x7641cd83a30f1e 0x76602485251392 0x23cc4f2835d0581 0x98e17088d112d2) (w 0x25120ecc57703b1 0x76473c435d87ba 0x1a5e3c78e3483b3 0x19bc49785af1d01)) (q (w 0xe8c7318696928b 0x14944e489450736 0x7ac0f28577193e 0x126021804903b2) (w 0x1d5c1e088f31099 0x7664c6858104ce 0x1be234bc26316d9 0xb0419b82910492)))) (q (q (q (w 0x25a44f2840d057e 0xb842c0875711a2 0x2516432881d0f5a 0xafc1be82910df1) (w 0x25a44f282eb081a 0xb842c0875711a2 0x7643fe880f0f4e 0x2d7432983a7128a)) (q (w 0x76440342eb8086 0x7660218b5d05d6 0x1cec21986311165 0x124c26f84550a36) (w 0x12c42598583083e 0x98e131872f0eae 0x2361f8808d0781 0x111434681d11aad))) (q (q (w 0x24bc15f85b90dc6 0x99c2f183a3118a 0x34a41de87931b06 0x2340af818b1cb6) (w 0x152433386690c52 0x2d740d583f103b2 0x15ec72f89c903ee 0x124021866f0a4a)) (q (w 0x17543c08e6e811b 0xbae5e68d2883b3 0x179413c8aa50cc9 0x3ac02544338cde) (w 0xefc0d28d830246 0x15dc0838989077a 0x19a2025c5251cbe 0x16bc73d854905d6))))) (q (q (q (q (w 0x39b41bd892f1302 0x2fda075c5250cde 0x16e62a882eb9bfe 0x201c62888851116) (w 0x12c21980eb0fd6 0x149472f85770886 0x16bc53c8d948097 0x275c49f85f90b02)) (q (w 0xb8c20687050e0e 0x398c1e240eb8cde 0x18c444644339b06 0x41c73080eb10ba) (w 0x397c02583c707de 0x7ac2bb85250886 0x16f4623404b83ca 0x160423985290baa))) (q (q (w 0x24fc0e884b11cde 0x99c46389ab13ae 0x27cc37f87050e0e 0x3ae05082e3081a) (w 0x10c024804b0119 0x12e3378b528093 0xddc02584d5165d 0x1494095892f064a)) (q (w 0xe5409085771a4a 0x2b4a024c0490cde 0x23cc5fb404b888e 0xc244828a64811b) (w 0x16bc54b41079b6e 0x1cee11b8cd88243 0x397c51e83fd18b5 0x98c43f861f1c0e)))) (q (q (q (w 0x19bc34b85490a9e 0x1b8a482c875027a 0x2a14160850f0096 0xddc1ba864d0456) (w 0x241442d812b072a 0xb842bb866f0a4a 0x15ec0fb8b5d0f5e 0x1b8437f8e648097)) (q (w 0xd841b38408920b 0x218c45683cf1c72 0x231c482886c8813 0x102470f829d0d76) (w 0x1e3c730440985c2 0x187c1fe8a3d120b 0x1a5c2a482631c0e 0x2dd2131c9c90cde))) (q (q (w 0x21a4133872b03b2 0x368c6cf86bb11e6 0x397c13188631c3e 0x76609e82e10812) (w 0x10c4462890d0f75 0x18c43de8ded0f7e 0x1edc70f86bb0dc2 0x2d742bb81d90f5a)) (q (w 0x2cba0ecc5250af6 0x24bc3268377150a 0x98e09583951a4a 0x10c337852503b2) (w 0x8ac1bd837683b3 0x3832204c2c1081e 0x12a34bc953079e 0x7dc024804303b2)))))) (q (q (q (q (q (w 0x4ac55d404b8af6 0x2846468e7c83b3 0x3aa4a2c8750fd2 0x3ae2bb87f1079a) (w 0x1fec4c0837b1201 0x1f9c31887f91bda 0xc4a4c6c8c70dfe 0xcd4303835b10ca)) (q (w 0x6c407382d905ba 0x380c206840b075a 0x1ac44c683cd0aa2 0x1bfc35b89af12a6) (w 0x3ac0bd8263118e 0x2846c4866f0a4a 0x10c4a285770086 0x12c0f585770092))) (q (q (w 0xff41bd8e6c8097 0x29ec40a8c671302 0x3ae72f866f0c62 0x149407582631005) (w 0x203414e88170cde 0x201402182e10aee 0x1a5402340eb8af6 0x1e9c07581f6808f)) (q (w 0x3ae2bd80490096 0xf346cc8e0b1005 0x98e40687df0aa2 0x19bc13183951535) (w 0x15ec3ef83cd0aee 0x12c40280eb03d6 0x12e2bd80490086 0x160422a854b0e71)))) (q (q (q (w 0x2b74440888714c6 0x4f43d884b108ea 0x15dc442857b100e 0x98e2a8858081d7) (w 0x1d2c07581eb0fd6 0x5ec35d88c70e56 0x201c62888851216 0x15ec2bb804b10de)) (q (w 0x38a024c0490086 0x10942d2404b87b2 0x2c6c32840eb8856 0x1e0416cc66f0a2a) (w 0xcd613b83c085bb 0x1a56005800d0349 0x1ac600a8d2d1af9 0xcd2219c78f0865))) (q (q (w 0x340d4433587da 0xf1c15949458016 0x19bc2b584ea931b 0x96466c44eb87fa) (w 0x279633786511302 0x39ca4f9c78f1ce9 0xd846d94a798416 0x1bfc7044a9b86be)) (q (w 0x2a9635b88c712a6 0x2aee2f283fd1941 0x173a1c8c39116bd 0x13ac13c85e50916) (w 0x9542d34ad38aee 0x60258dc26115bb 0x396072867f0d5e 0x606401857910c5))))) (q (q (q (q (w 0x1d5233fc2410419 0x16bc30c86af8bae 0x1494337892f0c9a 0x2d4e2d78b26965f) (w 0x14ba5b6c631121d 0x1d22264c5310992 0x2dd600a800f0032 0x316a5e6c3a31c9d)) (q (w 0x22a2623c3fd07f6 0x247a6abc8bd0a9e 0x247e308861301f6 0x368e337852514f5) (w 0x192a35ec66f0d79 0x15dc4424db78c46 0x2ae61348ab89bdb 0x2afa6ffc55114b5))) (q (q (w 0x195a3b4c2690ed2 0xa7c6c14e0992ae 0x6431887249c17 0x385e584800f002a) (w 0x218a71cc16503a1 0x59c5774e4f8aee 0x21a43f387ad08f2 0x39863188ccb1cb7)) (q (w 0x79c73086311c9d 0x393e02481ed03e2 0x16e2046c08d0e89 0x15dc40a88ab0142) (w 0x22ec0f687f90af6 0x393e02180491c9e 0x38e2730c0a117ed 0x21ec40987f70142)))) (q (q (q (w 0x20340508d889cc7 0xfcc6954e6590ea 0x154473e4e6d87ee 0x12433789729ce7) (w 0xfcc2f649739c9e 0x2fdc7324e4f8446 0x1eec47f87be9ceb 0x242c40b4e798f5e)) (q (w 0x39945978e7d90fe 0x16043ab88f31cc6 0x2d741d08577193e 0x1240f681f103ce) (w 0x2ba2597c9730086 0x19bc4ea84330a4a 0x10641f085770742 0x19bc230866f0742))) (q (q (w 0x9744974e818742 0x3a0e1d0866f0602 0x205a745c7811439 0x275c746c81316a6) (w 0x16043ab875111ea 0x57c2bb892f193e 0xe847408e831c86 0x7b40f881e716ba)) (q (w 0x1243378973165e 0x23454848f58086 0x39cc2bb88a8811b 0x27ca4b9c8130fee) (w 0x8dc4f9c2290032 0x15dc095844306ee 0xfdc47a838d03da 0xc02597c04907e6))))))) (q (q (q (q (q (q (w 0x19a2740c21f0446 0xaac49f8e83959a 0x94c16083010dc6 0x2d7409583770456) (w 0xb5c02181f103ce 0xe343378b2f0832 0x25ca597c04911ea 0x284402497396ba)) (q (w 0x3a460f880489d1f 0x3a4e40288ff102d 0x30b4619c2691865 0xdd41bb83090456) (w 0x21fa74acb5d0256 0xb0461988d91ada 0xdd41bb83090456 0x30ce5ae8e950256))) (q (q (w 0x1fea6b6c12b11e9 0x30c0e88a1d035a 0x2364350868d0eea 0xddc11582c10dc6) (w 0xb5c73c8e931ada 0x25cc61983c70832 0x3a440f681e716ba 0xe34021866f165e)) (q (w 0x35aa0d6c04911ea 0x327a350c2e50f72 0x24fc3dcc5810aee 0x8ac35082c10dc6) (w 0x19bc230812b06ee 0xe340f681f116ba 0x74471f88168d43 0x1a3449f815f0b02)))) (q (q (q (w 0xb0418086e31c86 0x4ac1bb822b04a6 0x7c45ae86a105ae 0x6b40f68b2f03ce) (w 0x12447a838d0086 0x1a865b68802835b 0x365247ac2e50bf1 0x231c3a585811b46)) (q (w 0x110c02483f307ee 0x39d43f449738aee 0x25cc5b6cd89165f 0x2d740f681ad0d42) (w 0x1240f8804303ce 0x12433784190aee 0x275c3a58a2892e7 0x2db433786bb118e))) (q (q (w 0x7b40d685770d42 0x7c402181e716ba 0x25cc024841305ae 0x1d5c4798b6c8827) (w 0x15dc64f85810d42 0x11cc577497396ba 0x104c4b94a2982ca 0x79c0f881ed035a)) (q (w 0x2fea209c0490086 0x28a400e497384ce 0x6400a8b750ba6 0x342c2cc8d83001e) (w 0x28a662d8c671a56 0x104e02483a10825 0x2806332849b1401 0x2db65f28d39017d))))) (q (q (q (q (w 0x2fee60087570afd 0x30066958cf90865 0xf841f18c338aee 0x384c29d8d3899f3) (w 0x7c41808ba704f2 0x7b40f38cf90832 0x104c02481ad0cde 0x36561f28cf89adb)) (q (w 0x30ca6d1c1ed0091 0x2db2619c39703ce 0x2fa5b6c279072e 0x9e45f28b6d0a76) (w 0x36546d18c33174e 0x6b46b6839703ce 0x24ba209c4130092 0xe761ce866f0b6e))) (q (q (w 0x992209c0490826 0x1754518453b8456 0x2d745634a3184ce 0xfdc2398c9f03e2) (w 0x34941a28a2913be 0xe340f681f10aee 0x6b420981e70086 0x37dc3714a298092)) (q (w 0x327c5ae8b6d8582 0x384c5008668974f 0x8ac5d383010556 0x79c021812b06ee) (w 0xb5c0f881ed035a 0xe343378a290832 0x28062bb80490826 0x300413c8d391c25)))) (q (q (q (w 0x1c82514cd25062e 0x44411589c71b66 0xdd41b98adb1312 0x10644a68a28974f) (w 0x28040f681e719f2 0x104c1c681ad0cde 0x4ac1c840498092 0xdca024c4130092)) (q (w 0xfcc4f941ad846e 0x26240d2438d87ee 0xf540834391877e 0x21d43f888ad1bf2) (w 0x19bc0828ab0820f 0xabc1fd8c6a820b 0x187c3378a710cce 0x5400788328827))) (q (q (w 0x362c66c4a018032 0xfcc33782370b6e 0x2e9a1c6c38d07ce 0xb5c6a68375119e) (w 0x30a2514c66f0832 0x2b7c33386650a3a 0xbec17e89f30c56 0x110c337841903e6)) (q (w 0xe3c1c6838f0aee 0xad402485770886 0x28064538a00871b 0xaac72181b90cd1) (w 0xfe420c897d13e6 0x388c1604ba78cde 0x3a0a600c96911e6 0x30a61fc866f0556)))))) (q (q (q (q (q (w 0x1d5c61482b50601 0x19bc1fc841903de 0x97454c85829867 0x2d7460087571866) (w 0xe3c20c81ef05ae 0x2a661c683f90cde 0x1d2c4b489ab1001 0x2e9c1558c290eae)) (q (w 0xb5c0f7881113e6 0x2e9e33783f90832 0xddc614c5090b55 0x2e9c619c25304ba) (w 0x3a0433783f90832 0x19bc1c7841903de 0x2a6415a838d07f2 0x21bc5d2888a871b))) (q (q (w 0x15dc442890b08f2 0x26ac0e884b102be 0x2a663ab874b11e6 0x2e962c58b550f55) (w 0x16042a484130c5a 0x19bc63584eb1532 0x21ba209c8831112 0xe242094ba79216)) (q (w 0xe344038c510726 0x18b430f8ba48827 0x2a642c085490cce 0x222433784eb07fa) (w 0xe344038c511106 0x2bdc5d388849533 0x2e960e8815f0aee 0x19bc2bf854915a1)))) (q (q (q (w 0x2e9c28a8ac4974f 0xfec5d288c70e96 0xe344038c510cde 0x24d447d4ba78826) (w 0x8ac48582c310de 0x57c2bb8377110a 0x23cc0e981d10222 0x14545d54cf992d2)) (q (w 0x31ac67c87570b06 0x19bc2098a99174e 0xe344038c510ca6 0x2a661c48ac48827) (w 0x1241c6841303e9 0x360c6c7438d856a 0x2e9e0f087b08827 0x23c21c6c57b0719))) (q (q (w 0x2cba67cc0bf054a 0x3992597c8051d1e 0x34e63ab88f30aee 0x300440082ab0601) (w 0x25a416b82b516ba 0x35b63a589ab0eae 0x160466b8c0105b9 0x149c16b8b5d0b06)) (q (w 0x20326b6cd6d05bb 0x36566008d8f8aee 0x368e16b875716ba 0x36543c082d90b05) (w 0x368c16ccb5d05ae 0x19bc20c81ef1ada 0x38fc2c04d6d871e 0x327c0834d95902e))))) (q (q (q (q (w 0x368e69c87b8820f 0x8ac0888db31b29 0x27cc1a4837306ea 0x15fc28a89c915be) (w 0x23cc70f4e239912 0x3fc6334e3f8eae 0x366471f88170fbe 0x1d342938c89165e)) (q (w 0x368c711875711e6 0xb5c6b681f305f6 0x124337838f0832 0x14544f040ff856a) (w 0x20042ea87e49adb 0x25a415a8b5d1802 0x1d5c3a589ab1003 0xbf412e8d6d0b06))) (q (q (w 0x3fc1c5841905ae 0x272451440ff8cde 0xad416c85830a2a 0xb66337841901fe) (w 0x7bc4e4cc890b01 0x19bc20c82d905ba 0x28460042d9871e 0xb5c15a8a291022)) (q (w 0x82a16ec66f0832 0x63c405822b1aea 0x390c60082c10646 0x2d740f983011306) (w 0x25a415a804905ba 0xe3c337841905ae 0x3fe07f82d90eae 0x3fc1c58c330831)))) (q (q (q (w 0x13fc56f40ff8cde 0xb661a2835306ea 0x34e46ca8577020d 0x398a083c0ff07ea) (w 0x14c4134847313be 0x253c5978d99075e 0x1d5c3a588f30d1e 0x41c2938c891392)) (q (w 0x275416c89f307ea 0x41e07f83c70cde 0xf841f189d513e5 0xe3c07f866f020e) (w 0x9a429a88a8820f 0x224c1d58bc504ce 0x35cc305857710ea 0x96418489e10c96))) (q (q (w 0x74c088837706ea 0x88410f83c70cde 0x7bc5ae83e50716 0xb646b3880085b3) (w 0x1d2c479868f1356 0xf941c585830eae 0xb6608381ef01fe 0x275c2bb88f50f6d)) (q (w 0x1aec0e98d8e85bb 0x9641bb811105ba 0xb6428a89e10b5e 0x41c0f78b5d0716) (w 0x192c27f8e4485b3 0xb761c5866f15be 0x23cc4b886f31cf9 0x160a180c7570e9a)))))))) (q (q (q (q (q (q (q (w 0xb7430c83011c82 0xf1c0f78b5d05b2 0xb6607f83e5020e 0x237416ec1111ad5) (w 0xe2c1108577193e 0x87c16c84010f3a 0x3fe07f8107043a 0x1eda083ce610ff5)) (q (w 0xb9416042d98132 0x3fa180c7b705b2 0x387466c40ff8af6 0x20062c4887a8f3b) (w 0x237247ac54f1bd9 0x1bb470f49c98222 0x21bc2bb88850a9e 0xe3407f8807111e))) (q (q (w 0x11e467c888a93c3 0x15ec4f04a2988e6 0x1fac0c98af693c3 0x2cbe2a7855b110a) (w 0x2e965d28bf70fd5 0x1d2c2bf851517d1 0x22146288ba5118e 0x19bc25d8b2f0aee)) (q (w 0x3fc4038883111e 0x23d444744bb871a 0xb0c123822c91eb 0xf043678267057e) (w 0x57c0bc867d07da 0x74406e81150fd6 0x25a447981d317ee 0x20941ac857f0eae)))) (q (q (q (w 0x1f3c47a88851102 0xe3407f82b50092 0x1cfe39f85b0965f 0x1c342584ba583a2) (w 0x74c0e880dd022a 0x1d5c3a588f31356 0x2cbc28b85190b02 0x23d42bb888518a2)) (q (w 0x1f3c40384bb18d6 0x221c41282b50092 0x15ec4f0838d01fe 0x23cc16e81d28977) (w 0x153c444857f0eae 0xdda16ec88f110a 0x14545b182591392 0x31442a7839305ba))) (q (q (w 0x19bc4038577110a 0x8741c680ff111e 0x3fe2bd89e10976 0xb763c7867713a9) (w 0x1cea1c6c78f1349 0x3fc54144bb843e 0x3c42a3470d880a 0x106415481c68e77)) (q (w 0x168c28948f587ea 0x21fc0bd88ac9393 0x2cbe0bd87ae93c3 0x2d8e09881390419) (w 0x2f9a5f4c0d30955 0x9a445e4c018142 0x28446f4c3390fe 0x322618b8d2291bf))))) (q (q (q (q (w 0x340e2ad8d030afd 0x54114800f1a5d 0x17b657a85ec9a47 0xeb257acc8d10e9) (w 0x59c43a4c8d9b32 0x7446c48d2f8fd2 0x12cc5ce85f89a73 0x4ac5f0892e973b)) (q (w 0xb9454b492f8a4a 0x299446687f09acf 0x8dc12e85a69adb 0x246e48d82be9b1f) (w 0x2f225bac7f516e9 0x1bd43c44d958bae 0x29e41208c3e8deb 0x66c4e58c048f13))) (q (q (w 0x2643de4c3f899a 0x12a615884a89b47 0x34fa086c3550219 0xad446243558aee) (w 0x34fe3398d8a918b 0x36920edc1db1aa5 0xfa46e74d538b2e 0x36963398e069b17)) (q (w 0x37724c0c6731301 0x63c19a4dcf85e6 0x311e1f88c46866b 0x2d72661c6731985) (w 0x16dc0824ddd8392 0x34361c48d0c820b 0x2bfa467c0f3119d 0x4dc5bd4aff843e)))) (q (q (q (w 0x310e0068c4296f7 0x33f2569c33515a5 0x163c5b44cfd8696 0x1ea619487a896d3) (w 0x27922f0c5910bc1 0x284c40c49e58726 0xc2e101830a9033 0x76a6b9c38f1ae5)) (q (w 0x19dc57f41db81e2 0x310e00d8c4295ff 0x35ca4f2c21f13c9 0x324c6704d738cee) (w 0x75e09b81d7033a 0x303659a80371819 0x104a649c2a51b05 0x5c459044138f1e))) (q (q (w 0x37b621486109643 0x381e13482e50f75 0x1bda04ac09517ed 0xabc68846f782e2) (w 0x38fe191820a9c47 0x390613f8ba318c1 0x391611e89c31c29 0x153c2bf4e618086)) (q (w 0x2c3e2238b0e9cc7 0xb42732c267075d 0x2bb458a4e7584ea 0x2c56378894f075a) (w 0x1062710c21f1c41 0xb9447f4e7d85e2 0x3a0e1ea8e049d03 0x1f7c40685530ded)))))) (q (q (q (q (q (w 0x1eba37bc8051026 0x25643a87e9012a 0xc4c36780030459 0x3352001c2030d26) (w 0x91c001858d0b22 0xebc16182950666 0x1b84134890d1572 0x1adc35d89530ece)) (q (w 0xc2455c400382f6 0x91e65f82ce8407 0xa562c089510b61 0x2032189c1710aa2) (w 0x2012199cd991b0e 0xc70f4095812a 0xc8c6b440038142 0xdcc16283bc8b1b))) (q (q (w 0x2ae61388d82858b 0x3162162cd2d0589 0xdcc70a8323062e 0x2946ec4c59847a) (w 0x33561048d10997f 0x3524c7c131131d 0x13a416141c18382 0x1e5c37944e9857a)) (q (w 0x3ec5e74d118a9e 0xfbc3584dd986f2 0x2ac0fd4e918782 0x3a4413b86b09d27) (w 0x3a462ea866a8d63 0xf141df82671871 0xefc19182089873 0x63c3ef4e958782)))) (q (q (q (w 0x61c3a44e978332 0x1b742064e99832a 0x3a6e0cb8c988dbb 0xf126e5c2811b95) (w 0x345c4424e9d8646 0xd1c0e34e9f9116 0x3a8e05686e69d43 0x71a752c8d11b55)) (q (w 0x35946ed44f589ea 0x7843db4ddb8502 0x2ab607d8aac9d4f 0x5725c2c3491709) (w 0x1faa234c46508d2 0x3a6a754c88f0ab6 0x3e430b4e9b8336 0x16c44094eab81ee))) (q (q (w 0x3abe415856c9d5b 0x3ac664e806b0dcd 0xb4c16a825b1571 0x9e42f385ce9573) (w 0x30360068c0c8bcf 0x25ae62b896b0029 0x14fa5bec32316f9 0x10942854eb38906)) (q (w 0x13e429f4eb58852 0x240417189289d6f 0x28162678a049253 0x262a759ceb3149d) (w 0x262e67083250332 0x293e52784870a7d 0x3ae63bb806f0a81 0x1f6275dcab30975))))) (q (q (q (q (w 0xb5c6c94ebd822e 0x3a0604c8e809b27 0x335275fc12f1279 0xbbc3b24cd58432) (w 0x33561068cd49d83 0x28625b8c19b16e1 0x3ad46134ec387ba 0x28bc3094c279182)) (q (w 0x2752517c64d147a 0x3b161138221074a 0x1ef445d893b10f9 0x3b061ee8ec09d8f) (w 0x10ac214801b1821 0x3b2e0af83ac9d93 0x10a766c2e30e11 0x30cc70c4ecf9376))) (q (q (w 0x3b4645e87bf115a 0x3b4e45e85b11159 0x22a2244c49b0911 0x3b4c2978ed59432) (w 0x1b0276bc971135e 0xa3c2c98733049a 0x136c2618aa102d2 0x276a2c9c40b0cb6)) (q (w 0x2214445888f0bae 0x39c2c946c18fd6 0x1d64523883281cf 0x276e08881390e42) (w 0x287276cc17b0a5d 0x45c5234c6998d2 0x255e4ab8a18948f 0x15c276dc94f0b61)))) (q (q (q (w 0x175c1d44edd83c6 0x253c2d884791432 0x1d344b8874b0f42 0xf3c76a4edf8afe) (w 0x7843dd4ee1910a 0x1e5c7704ee385de 0x2b5e1778ad68f2f 0xf3c1d780e10b25)) (q (w 0x222c0bd88cd1db2 0x25c476f88131072 0x2344479868f129e 0x15fc3ab874b0e9a) (w 0xea42d840e18f2e 0x164e3d0894f08f2 0x218c772c0971239 0x287416b8bc70f6e))) (q (q (w 0x1d5c47981c303de 0x3622773c75113ae 0x361c05089e312aa 0x2e62ca80b892ab) (w 0x15b24b1c96315d5 0x19c24f1c43b087a 0x2645634aeb8af6 0x1efc1708ed09dd3)) (q (w 0x12947574ed1874e 0x258a757cb890b12 0x258e37f87010de2 0x323a775c6ed1035) (w 0x142c4d58eed888e 0x1a4450c84bd0f2a 0x3bc6268832a9ddf 0x10a779c45b16d1))))))) (q (q (q (q (q (q (w 0x255c2d84ef594b2 0xebc07383ac92af 0x1d5c3a6868f1dae 0x39e2c089370b02) (w 0x295c09b85851821 0x1e5425e87a10a1a 0xe9c23c8a190d22 0xa72348c57b1d7e)) (q (w 0x222a348c6911dc6 0x1a462bd86911dde 0x15f4593824f1de5 0x164c3a58775143a) (w 0xf4c412888b0bae 0x1a44127c3cf07a2 0x5ec4b180e687a7 0x17ec41c888b1026))) (q (q (w 0x2c9c2238b3681cf 0x1e844eb8c8f0b7e 0x175c3ca879b1356 0x39c2c9c4791432) (w 0x15c4757824f07a6 0x3cc3c640e78a92 0x175c70485b087a7 0x1e361ca8d248d23)) (q (w 0x39a3cdc57b1779 0x254c70648399dba 0x18424b1c6b7126f 0x2d4a59bc6490b3a) (w 0x204c2eb8a0f13ce 0x1a3c101861293cf 0x16c43b487450b0a 0x37ea101c17b08f2)))) (q (q (q (w 0x1f644348745822e 0xe844f382030ed3 0x80e33b864d0c92 0x14b24f3c11711b9) (w 0x23cc4a7890b1ae2 0x160425e87570e96 0x23c0598cb10a1e 0xbc40f78cbb05a6)) (q (w 0x10c695859d0b3e 0x19241018399123e 0x19dc1d38adf0c9a 0x16c43dd420395d2) (w 0x195c654817b1dd6 0x1d2c3a6894f12e2 0x18645dec1ef0b02 0x15242b88eaf0406))) (q (q (w 0x3bc2073c83901ce 0x193430886130732 0x10a101c67715be 0x2cdc28548398142) (w 0x349649c8ee095bf 0x35c607385491d5e 0x15247578acf1151 0x39e0738d710cee)) (q (w 0x21b2567ca89157d 0x2344751840f0702 0x3b443ab82ef0086 0x7842c087dd0f7e) (w 0x2b3c40b818503be 0x256445688bd08f2 0x2b3c40b8ebf0f36 0x15c475788bd08f2))))) (q (q (q (q (w 0x39c44788ad0a92 0x22f423c8ace9ae3 0x35c42bd8eaf102e 0x2b3e07388ad0a92) (w 0x3abc45e84790dad 0x1b5e07388ad0a92 0x5ec0f78eeb0f7d 0x1b5c2bd8571102e)) (q (w 0x152407388ad159e 0x1b5e5348abe81cf 0x3b7c44582e30539 0x23446d6888a94d3) (w 0x3b7c3ec857d0eae 0x19c43228ccd0122 0x1e5c1278a690086 0x1524757852501c2))) (q (q (w 0x93e07385150bf6 0x93a2bec69b0ebd 0x18ec308424f9506 0x3862fd80e08d37) (w 0x204a3cbc47914ad 0x1e842c287970ed2 0x160c30c874b0c22 0x3fc7194769977a)) (q (w 0x1da62028769071e 0x22a44068ee70afd 0x13fc3b485490fa6 0x145427b80e10ae2) (w 0x93c2bd85250a92 0x130a070ceaf01ce 0x1cd41c0814f09ba 0x144c342886d0222)))) (q (q (q (w 0x23c22380270dce 0x12f42bd8a55095e 0x5ec0be852d102e 0x3b4c23c815f02fe) (w 0x228442085fb117a 0x26ac3ab86ad115a 0x1f742bf874b129e 0x3abc2a485150a4a)) (q (w 0x5f607380e1111e 0x15240f186d7102d 0x145445688bd08f2 0x3842b8817d1d5e) (w 0x165c5e540e181ce 0x185a073c5950442 0x5f62868c1101e6 0x165c4e585030b49))) (q (q (w 0x2d6c2b7417f8b2a 0x93e5c48589094a 0x10a227c139089d 0x2abc07044dd8502) (w 0x1cd61ca81f48adf 0x24c23b4c5b50ad1 0x12252ac50507a6 0xe941538921059e)) (q (w 0x139c615834b07fe 0x247c2cf859d0a1e 0x29a659b850e923f 0x28f43248735123d) (w 0x260452a86730c3e 0x17ca567c57b074e 0x2b3a59bc9010d16 0x187c3248db90ed2)))))) (q (q (q (q (q (w 0x1da62b780e10ce6 0x143a567c6751c9d 0x1114273850b14aa 0x328425285b50b3a) (w 0x192451e82031cda 0x19d430f89811b72 0x80e07083a70ed2 0x10a3b4c12b183d)) (q (w 0x2bb42974b899372 0x1d5c3478d99191a 0x15fc576c74b129e 0xf1c28a856f0af6) (w 0x19cc30f84ed1856 0x15be2a480e10406 0x10a58ac1711629 0x218c1718bbd9c2a))) (q (q (w 0x2344205837b0702 0x28d42bf82d70eae 0xf1c28a8549110a 0x19cc30f84ed1856) (w 0x15bc29287d301c2 0x16dc69f4c8d8406 0x2b3c1fb8a01073e 0x13b4615856f191a)) (q (w 0x38430f82030ce6 0x14b439e88888adf 0xdec23c83c707f2 0x2754458897d097a) (w 0x15bc2b488a71396 0x148407086730a92 0x93c070456f8406 0x2e42b4473d8ade)))) (q (q (q (w 0x14842b7873d0ad6 0x15b205cc0e10406 0x1b5a070c4370872 0x10a44ed850f0a2a) (w 0x202c00d8017084a 0x224c44d84791a2a 0x1844070865f0b96 0x10ac21484271d92)) (q (w 0x2e62a483a70172 0x1fec45e8a5b102d 0x101e0b384068407 0x1edc46c82e50369) (w 0x2ebc04a41b58602 0x21d443f87e9100a 0x1fdc5998812812b 0x1ec2180c52d08f2))) (q (q (w 0x10de462888b1c32 0x1d221cc9491b55 0x9c43c7456f815a 0x11e456446d7863e) (w 0x276e6588b8a8e7b 0x2e2a551cb951545 0x24c07241298252 0x12c429685b100ae)) (q (w 0x16043a589ab129e 0x20243fe87a708f2 0x1b5c1df40939026 0x8fc5a040e58782) (w 0x74439f87ba8daf 0x244c3cc473f9dd6 0x90409c830c959f 0x1bc0c582089683))))) (q (q (q (q (w 0x2472646cd4f0e9e 0x281c3cb4d71936a 0x62c1064a078e82 0x38365ca8aa31c13) (w 0x1dd270ccdf70ed5 0x9ac50e805d1db6 0x8143ad86db108e 0xf6470c8a570b86)) (q (w 0x11e42c985d707b6 0x21ec43b887f10de 0x3832135c2b51042 0x34aa36dca8d0386) (w 0x9c432185b706ae 0xef422889110376 0x18243078e0d077e 0x16dc6aa820c8377))) (q (q (w 0xf146c1827d14be 0x6ec0de83e907da 0x6ee2ca84d10c1e 0x17ec13586710db6) (w 0x114448843578a92 0x15be0c3856e8db7 0x4ec03a808f1725 0x8341d9856f037a)) (q (w 0x185419486db1c1a 0x2f1431b8641094e 0x6ec2ca83570a4a 0x15242fd826b0ce2) (w 0x8f431c8bb086af 0x19c40dd83571b82 0x6ee2a485fb04d6 0x16dc16a82711a55)))) (q (q (q (w 0x8fc28785ab0066 0x3f4106435788a2 0x182c63e850904fa 0x16dc51e86510b56) (w 0x7141f68d2b0466 0x4241ab8e0d037a 0x2a2429741c58cde 0x15be1df815f06af)) (q (w 0x15bc1f483ed1a55 0x12f43078609147a 0x7163378549038a 0xb54047873f0125) (w 0x9c415982f302be 0x35542db8d2b01ca 0x16540d58e0d047e 0x1cfe1198e468adf))) (q (q (w 0x1cfc69583ed0add 0x13f425284a70212 0x15ec0e28bc509ee 0x17ec13585950376) (w 0x8fc2d641bb8a92 0x8241de41c588a2 0x2a8c2b7c9130316 0x336c73f475b972a)) (q (w 0x7143ad81bd07da 0x20ac5f7856d0882 0x17ec2a4826b0376 0x6ee2b884890172) (w 0x21fc135ce190f2d 0x63c489448990f6 0x10da551c3bd0782 0xe8c65581e11d12))))))))) (q (q (q (q (q (q (q (q (w 0x2624305864f06f6 0x42469588cf050e 0xa1e13380430a1a 0x9dc4898dd30411) (w 0x2a346468aa3050e 0x29fe10e8a7e850f 0x1224285859d050d 0x2e42b881bb0b0a)) (q (w 0x30bc3ec42878a92 0x2a8e68c888b10d2 0x1d5c3a588d10f42 0x63c1e082670afe) (w 0x374e28a8585041a 0x38366e9818b17d5 0x732704c18f1c11 0x38340214e479952))) (q (q (w 0x38362928549191a 0x393e40b87971025 0x1d2c47987a11b6a 0x4d4021857f0eae) (w 0x383422885130222 0x161424482870a2a 0x152405c85710376 0x21a44f387d8850f)) (q (w 0x193411183a49c1b 0x183c7244e6d947a 0x15c42c28489050e 0x29a2143c5490172) (w 0x4ec307860b1ba6 0x32347048beb077e 0x19343058e4a9ba7 0xe42d585b7074a)))) (q (q (q (w 0x2d0422881090a1e 0x12405c85850912 0x1e4a724c5490cde 0x392430786091cda) (w 0x12245a080490cde 0x39262a480b90b0a 0x38362d88e0d1d59 0x57c1e082671545)) (q (w 0x23444a787a11c1a 0x14542bf87570e96 0x10c6e98b411c92 0xa1c337857b0092) (w 0x15c40dd85850912 0x6b2143c5490172 0xa1a0d6c3251af6 0x732143c5710386))) (q (q (w 0x21bc02184898bae 0x2862551c87b10fe 0x2d0464644398872 0xaf41bd853a991b) (w 0x1d5c4688969081e 0x10dc6c185b70b02 0x134489826704ee 0xefc1e08303118a)) (q (w 0x10c0c381df03c2 0x10de0c7856e809b 0x32ac3068add0c9d 0x36cc049453b8b6e) (w 0x143451f8111118a 0x1834115825304ae 0x14ec1d1864f0b4e 0x1ac13b8d830b6e))))) (q (q (q (q (w 0x2fac1df83c11226 0x11040d58549086e 0x2a8c5f7804d17de 0x14ee02184410a92) (w 0x2c2288b1d0b59 0x15245518c8d0a76 0xcd400a453b8386 0x28fe21b8ace8adf)) (q (w 0x143c30681b90f31 0x2d042d68a2f0072 0x28be2a48aa308a2 0x28bc56781bd147d) (w 0x19bc02481050ade 0x2a8c5f784410a76 0x45c6da41bd8a92 0xa6c1af86cc8a77))) (q (q (w 0x7346d5858f066e 0x7fc1718c8b1d12 0x16a4776888a945f 0x26ac274822b145e) (w 0x1d5c3a588d112d2 0x360c12285b70afe 0x10dc1e0826704ee 0x14540218bef147e)) (q (w 0x3832026cbef009a 0x57c0c3857f12a2 0x23c5fd44378a2a 0xf0446281dd04ce) (w 0x367251fc1e1026a 0x28446e836786ce 0x2b7611585a91d1a 0x275c56e88fb09d1)))) (q (q (q (w 0x1d2c3a889691356 0x10dc51f857f0eae 0x1342288b410086 0x149428a84410a92) (w 0x13f434d85a4809b 0x70c026443789ee 0x15b455181bd086e 0x278c0dd82871056)) (q (w 0x1362b880b90a92 0x8fc2d585af154d 0x2c4a0ddc75b08a2 0x336c3d082cf0b0a) (w 0x28043ca82d70466 0xfa41f68ed50eca 0x22a42eb81bb078e 0x6ec0e6884e8377))) (q (q (w 0x21d444288a90bae 0x2e42a4804d115a 0x2b243d7404d8ae2 0x19c42bd880503de) (w 0x6ee33b887b08f2 0x34dc0bf81b901c9 0x6f61f286770ce2 0x26ac16183671b69)) (q (w 0x1d5c3a5896911e6 0x99c5ae80930b02 0x15240dc81ef0782 0x78c02183e50356) (w 0x6ec1f281bd191a 0x78c40640938a92 0x1f4c427886313ce 0xf940f681bd191a)))))) (q (q (q (q (q (w 0x1524026809310ea 0x822026c5710172 0xf1c630409384fa 0x267a0dcc40b05ae) (w 0x1320ddc4a50936 0xe04744404d9d5e 0xb8c74782be837b 0x78e1408b628387)) (q (w 0xf1c143c3811601 0x15fc61587cd0eae 0x152428a84ed0a4a 0x295448f43678ce6) (w 0x260451e86490ce2 0x19cc437885b06ce 0x2f1426543678c3e 0x11062b58569086f))) (q (q (w 0x134339861f06ce 0x1321b3c0b910f2 0x2a246ff44cb92ea 0x132c2bd856d900a) (w 0x21ec43a85490fd2 0x19d430f84410172 0x2e443c804d06ce 0x27121b3c04d0862)) (q (w 0x19c2220c09705de 0x1a6e2bd84cb8122 0x103a3cac04903e9 0xbec21941b98372) (w 0x3a4c0ee42fb85fa 0x213e557804c85fb 0x7d21c6cd2b0719 0xaac63048fb8af6)))) (q (q (q (w 0x10cc1f782711942 0x149472f8049147a 0x213c2bd844311f6 0x13430f867306ce) (w 0x110e27b89308867 0x29a42bd86950275 0x2fd461584e715be 0xe641d08c931706)) (q (w 0x12945e28981147a 0x10cc1f38d9112fa 0x13430f867306ce 0xfc44be84368867) (w 0x15a42b586730c3e 0x10cc33983f112fa 0x14b21b3c04d06ce 0x353a219c4790f0e))) (q (q (w 0x10ca21bc74f00de 0x143c06a84bd011e 0x11b465082b10556 0x2954482846708e2) (w 0x26042358649188e 0x15ac2b48bc51476 0x2b243d7856d0fd2 0x11e4427857b100a)) (q (w 0x19cc1b3854910f6 0x21d443c804d0c3e 0x11ac62d44678172 0x2aec2b48bc51476) (w 0x21e430f86730ad6 0xd9c05c8467049e 0x6b469540b9809a 0x83421b83eb07de))))) (q (q (q (q (w 0x37042688c491682 0x1341b380b90c3e 0x2e630f8610809b 0x134215842901c2) (w 0x31340988208809b 0xc2449140e186f2 0x8f460f837906f6 0x34b463d8374835b)) (q (w 0x31f41bb424f9c62 0xb52127c24f045e 0xc8c1b8820b0066 0x119e0198d5e86cf) (w 0x10a238cd610d95 0x23c04c856d85a2 0x1e1e2158dec8d97 0xd1416e83e30655))) (q (q (w 0xbac3f442dd8832 0x284a175c87510f6 0xe6462e484f92ba 0x23346cd48fb873e) (w 0x25c0e94905839e 0x17dc14d8b68923f 0x253445549318bf2 0x45c5c7816712bb)) (q (w 0x7c466587f90fb6 0x19dc1ac81e903de 0x279e0198c0c93c7 0xb8c4808e851389) (w 0x2841718a139536 0x25c739895c9477 0x7b43de8ccb0ff2 0xd6433b81f103ce)))) (q (q (q (w 0x13c086815c83cf 0x1e6c09381df15aa 0x23cc4d5891f102a 0x1c243c0877506c2) (w 0x22343de82ef1bd2 0x73a027c52503ce 0x2344479840d035e 0x322c384878106c2)) (q (w 0x15444ae410d8bf2 0x25761ee865a835f 0x1a040b181611be9 0xd841be81cf03a6) (w 0x58e13882b282c3 0x58420583c7137e 0x18ac2228e170112 0x17544ae88bf0c52))) (q (q (w 0x23cc4eb89710be6 0x1d5c3a8874d11a2 0xb9c17681af0b02 0x332c3fc810d05ae) (w 0x22d402781e503d6 0x20f444e88b3113e 0x186453d81e7111a 0x19442da85af0c9a)) (q (w 0x248a027c3590a4a 0x2a94532836506c2 0x21f43fc89bf02ca 0x23445b388be821b) (w 0x12cc222872f0b0e 0x1434223844d098a 0x242c45585770a22 0x2234292889f116a))))))) (q (q (q (q (q (q (w 0x9c41e04a3f83ce 0x57c51f887d07da 0x1ce251fc0971036 0x160422a849309be) (w 0x1d2c25984b10b06 0x28fc35d88c70e56 0x77c3de8ccb012e 0xd6444e88b303d6)) (q (w 0x227c0dc4a3f827a 0x2a6e64f858094ab 0x9c464087b90ce1 0x9c452a8707127e) (w 0x385c0f3888d021a 0x22d4292835914f6 0x26fc13886ca821b 0x103c20584b305ae))) (q (q (w 0x1d5c3a588d11356 0x1ef422381af0b02 0x20542bd81e50a22 0x385c51f87f9021a) (w 0xdec1cd815502ae 0x79c44688b5009e 0x13e292835914f6 0xb842598e670e5d)) (q (w 0x14443de8da3088e 0x14942bd812703ca 0x332a086c1e7111a 0x13c42b810d1476) (w 0x13e0f3888d06b2 0x1104086cb0f0965 0x1fe40f587bd012e 0x26ac49f85810ab6)))) (q (q (q (w 0x223429286ff0e0e 0x19cc45f866f03ce 0x7ac3de4155809e 0x103c52982ef0ff2) (w 0x22fc0f3888d02aa 0x5820aac04f0ce6 0x55e1bf855b0dda 0x1cac3a58693008d)) (q (w 0x1aec46383db0d3e 0x25c177891f1266 0x1604173894a808f 0x1fe41ee855b02ae) (w 0xdfc02387bd03d6 0x22cc0aa836106fa 0x223409e883d113a 0x13c33988bf03ce))) (q (q (w 0x1ef41ee8340808f 0x20540ef81e50ff2 0x13c33988bf008e 0x24ca023c1e7111a) (w 0x3972027c09705de 0x4040a541558ce6 0x1a644238685008a 0x27428b85190e2e)) (q (w 0x24fc48e85830136 0x1c0c38388c70d56 0xbb41c081170dfe 0x145c28c871682af) (w 0xcf406c89f082c3 0x24740a7809b013a 0x160c3ab88f30d5a 0x2ac20a7c11711ce))))) (q (q (q (q (w 0x2f9470b827f0b16 0x21f43fc867109d6 0xcc41e483d7117e 0x14540b08847107e) (w 0x55c6d683c7029e 0x22cc45a82e705da 0x1f6c1c0883d113a 0xd6451d8043008e)) (q (w 0x5d42ae41e78922 0x28ac6a086850ca6 0x145428b851902c2 0x24fc0e785810b06) (w 0x1bfc38385af118e 0x103c384809b013a 0x10fc24881e7138a 0x20f444e88b3116a))) (q (q (w 0x11c3ed8381022e 0x1c541228bde83cf 0x125c28b8519074a 0x17dc2c08583069e) (w 0x275c49f86510c92 0x1c2438287070b5e 0x385a19ec405081e 0x9fc138858b19b6)) (q (w 0xcc41e4887d17ca 0x5846d68847078e 0x28ec021883d02ae 0x22d40f38bc5067a) (w 0x11c3ed8381113e 0x55e459889d06b2 0x22fc7208b6710f9 0x162c22684450c52)))) (q (q (q (w 0xe04558873f147a 0x22d45e280470fb6 0x17741824341913e 0x17ca182c83f1b92) (w 0x26ac4eb8b3f092a 0x2cfa1ebc74b0ea2 0x16042498497152a 0x1c7c3b185b307ae)) (q (w 0x21f41388c8087af 0xc1445f83c91c2e 0x10c6d683c70682 0x211c19882d71476) (w 0xcf441e82ed07ae 0xe0444f88b5178a 0x22741ac80470fb6 0x3640a543059166))) (q (q (w 0x26c04e8685008a 0x231c355891d039e 0x1a6418286ff0e06 0x20f428c815707ae) (w 0x2f1419e82ed022e 0xe0444f88b503ce 0x22741ac80470fb6 0xa1c3ab40459166)) (q (w 0xbb40228583029e 0x79c5e2833d05ce 0x22cc44f88b5017a 0x1f6c1c0883d113a) (w 0x1161ac8ccb008e 0x1ef206cc34f0749 0x45c1c080450882 0x11c3ed83591996)))))) (q (q (q (q (q (w 0x278c0d787f8808b 0x1ef4022888d03de 0x3041748078808b 0x112c0008021018a) (w 0x1c5c361869d0e36 0x6ac28b85190926 0x22cc0f985830b02 0x1a7c05e87db113a)) (q (w 0x12cc25888c70e96 0x45c0e986bb0e56 0x11404b80470fb6 0x582000c3591996) (w 0x160c2c0883f0926 0x1bfc3a584b11b5a 0x1aec46382ed0e56 0xe0408b81d3138a))) (q (q (w 0x20fc5b081608043 0x1d2c6d685830b02 0xcc470b40458dfe 0xc2c43e80e31ca6) (w 0x231c37581cf06d2 0xae41698233008a 0x22d416b82e705da 0x11043de8a3b0086)) (q (w 0x26c04781170702 0x19dc4468021013a 0x1f6c0008673117e 0x22cc44e883d008e) (w 0x582022c3591996 0x22ec4cf887d028e 0x17dc50e85d5092a 0x11cc41e889d1166)))) (q (q (q (w 0x24fc0e785830f02 0x1bfc38388d1118e 0x12c1b440bd881e 0x1bbc6d68b67039e) (w 0x11439788d111e6 0x45c25680bd0572 0x26c51d80430702 0x19dc4468021013a)) (q (w 0x1f6c0008673117e 0x22cc44e883d008e 0xda2022c3591996 0x73c1ec82b901c6) (w 0x1bbc6d68b67081e 0xe0408b88d111e6 0x14642ab8b3c8097 0x1d5c2c185810a2e))) (q (q (w 0x274022804b0e5e 0x22fc44680210136 0x332c00086730cee 0xd6441e889d1166) (w 0x2cfa000c0470fb6 0x22ac38d8189175a 0x155c2a786c30ff2 0x145c28c85490ab6)) (q (w 0x22cc3ab85830b02 0x15ec02387db113a 0x7843de40218002 0x294c20787f905de) (w 0x402387db0702 0x114541888c808b 0x42bd802111a2 0x1140f4888c8043))))) (q (q (q (q (w 0x2f65758000808b 0x15ec0108aaf117d 0x11445f40218002 0x8439788d10002) (w 0x6bc2c040458f7a 0x11433981e10ff2 0x844d5874b0002 0x19dc05e40458f7a)) (q (w 0x23440228ad7111a 0x11c3ed80210e5e 0x11e41348da08043 0x11e33b8aea808b) (w 0x26ac1608e2d0965 0x23245b340bd91b2 0xdec16b8bbc8183 0x38e2068dab0816))) (q (q (w 0x52e1c48b290c99 0x53e177837b0e11 0x8ac42b8da31805 0xbbc0a78377183e) (w 0x53e3de802110d6 0x8f442b8da30581 0x55e010886b0456 0x16bc0ab8da31c5d)) (q (w 0x23644d589d71bd2 0x1ef417786ff0e0a 0x79e08681d2835f 0x35a20f4c8c71356) (w 0xb8c44642878632 0xba6010886b0e1a 0xc1606a808503e9 0x3362185c4d90e61)))) (q (q (q (w 0x125c2fb433d8296 0xd063a587750b02 0x4f428d86330e6d 0xf1c1e0434f8042) (w 0xf5e05088148793 0xa6c3398a2d0be9 0xe1441f8215117e 0x1c5438b837b0706)) (q (w 0x1dd41a089011b56 0x20f444e88b30dfe 0x84435870d111a 0x1c1412589d889b3) (w 0x17433c840f0eba 0xafc0898115028a 0xf5c0e982c103a2 0x1f6c26c88c711b2))) (q (q (w 0x145441e889d069e 0x84435870d111a 0x284259434f902a 0x146e2a6858087af) (w 0x1fe41f6808502c5 0x1c5c0b98d4110fa 0x17dc2ea849712f6 0x20f444e88b30b02)) (q (w 0x74406287bd05e6 0x231c4eb869f127e 0x1c1438381150286 0x271462a87db0dfe) (w 0xdec1c48395081e 0x34ca042c02110d6 0x50e1ba850d0692 0x275c1a088e50bed)))))))) (q (q (q (q (q (q (w 0x1aec4638383070a 0x58e0e989c51266 0x19bc0a1c6730285 0x1c242d786510c9e) (w 0x22cc0b18111028a 0x21ac28a883d113a 0xd3c02180850042 0x1da43ed4163902a)) (q (w 0x84435808502c6 0x2161a78043102a 0x58e11e8c590679 0x33641a481210c95) (w 0x385462c837305ae 0x10c44f88b5047a 0x22341c786770e1a 0x48628a802110d6))) (q (q (w 0x10c44f88b502c5 0x22341c786770e1a 0x486090802110d6 0x160a0b1c1310e49) (w 0x1a7c3a580c50292 0x1aec46382ef0882 0x23c05281d30f7a 0x126425b41498242)) (q (w 0xd064da84b0867b 0x84435889f1c29 0x8460f886a896f 0x1a4e010886b026e) (w 0x58a34cc5010ca1 0x19ac45f41638272 0x21f464585491472 0x34b42e38e1d0692)))) (q (q (q (w 0xa7c2d7858b001e 0x119c4dc873f0b5a 0x8f41b98c0f0076 0x84435889f116a) (w 0x171e09084b705ae 0x52c3398a39117d 0x24b42d685af0a02 0xa0443e832f0b16)) (q (w 0xdcc0a489bb04fa 0x205425b82d7047a 0x4ac3ed80130242 0x21ac34981110b8e) (w 0x844358c1f0042 0x20544db890a8293 0x15dc2bd84471156 0x320c286850f011e))) (q (q (w 0x315444f88b5178a 0xdac6ec887d0726 0x21ac0a4838906da 0x15e417e44b78042) (w 0x5940b888151156 0x102c37f86f1075a 0x12dc2c387f9137e 0xdb419780f701da)) (q (w 0xdec09084050612 0xe541c9838918aa 0x21f4010886b0292 0x21ac0b18378896f) (w 0x161e11e81638042 0x12de010886b096e 0x1ef22e3cdfd081d 0xb5c17782cd0152))))) (q (q (q (q (w 0xfbc6c087250b8e 0x31541bd84b704e2 0x21ac0a483930712 0x25fa166c1210042) (w 0x3154005889f07de 0x21ac0a483930712 0x2940fc44b78042 0x5241ca8121080a)) (q (w 0x171a335c02110d6 0x4840a4837b05ae 0xb44056866a8d27 0xe4c1c48c5504e6) (w 0x1a4c010886b0292 0x38e440a466b859a 0x231c4dd808f015a 0xff420587f90dfe))) (q (q (w 0x12dc43e866b078e 0x31541bd82cd04e6 0x21ac0a483930712 0x26ea166c1210042) (w 0xe4c1c48c5504e6 0x12de010886b0292 0x12dc05280ad03f1 0x21ac0a48395080a)) (q (w 0x1a1225bc1210042 0x14646e4866b8226 0x16040e881d300be 0x2bc40a84b10b06) (w 0x20f444e88b3003e 0x1bfc4d588c7011e 0x21200fc707127e 0x48428c851705de)))) (q (q (q (w 0x5241ca87db0726 0x23c2c1802110d6 0x2163de8707127e 0x4b42c1851515a9) (w 0x26ac010886b010a 0x1c94383893f0dfe 0x372402f86848d27 0x22cc28c85810962)) (q (w 0xe543ed883d113a 0x22fc010886b0292 0x74c08a8583059a 0x23c055881503a2) (w 0x24fc37f89ab118e 0x7c39280d70e0e 0xe543ed82cd117e 0x12dc010886b0292))) (q (q (w 0x60c0cb8a9a8d57 0x1c9435580850d26 0x1f6c383893f003e 0x844358149072a) (w 0x7e25b82cd117e 0xb3a042c3230775 0x9c40428725006a 0xb5c3fc887d078e)) (q (w 0x103c5298b670816 0xe2462a837b003e 0x8443581490726 0x12dc16688bf0242) (w 0xe241978162803f 0x21ac392823b0292 0x26ec43540858042 0x161a00fc01f0042)))))) (q (q (q (q (w 0x1bfc37883ab0612 0x9c443e83cf16ce 0x22fc25b801f04ce 0xe2462a837b059a) (w 0x8443581490726 0x162c496401f8242 0xe4c1c48c5504ea 0x524321802110d6)) (q (w 0x17547384163803e 0x1ef417785f71d8e 0x22ac4c780851b9e 0x1c1c4eb893f1bbe) (w 0xdec43e8b670e0a 0x21ac1c9838918aa 0x191433781210042 0x7c33988bf0292))) (q (q (w 0x64c6a4408582c6 0x1fe42ad8580859b 0x24fc6ef88ab059a 0x58c04281b90e0e) (w 0xe4c00f8673117e 0x227c45a814906f6 0x7e010886b0242 0x2052042c25b1c41)) (q (w 0x526010886b026e 0xd3a0b1c2490579 0x7c42b85190a2e 0x7c0508856869f) (w 0x145c70843bb8292 0x16042498519096f 0x227445984b10b06 0x84435812b0fb6)))) (q (w 0x231c3a586bb0e56 0x52408883bb03a6 0xa41248c168293 0xb0415f80dd00ba) (w 0x23cc4b481d303a2 0x249866e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,133051511095351),(1,34458333872108710631170079),(3,3874194599633979097127),(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(15,16241778802),(16,16241279031),(18,91284746309640615218200616),(22,127242025229758921382625287),(32,10035141375435468800007),(33,1425454),(34,3948013091778749390862),(35,1581215),(36,14966702233),(37,589389831006857680577628890794578243829766),(38,16309264602),(39,292766963208470545),(44,747805852612901954708832616486),(45,12323911287395169435718),(51,133606434652190),(66,8929061901823307538601),(70,4612167953617376223246),(72,141299459285046),(73,7158178969948368552070),(74,5111707018198229858482824394784815),(83,824246152782291087),(90,549697971582620330679600234630),(91,95668115996815),(92,139104530219218),(94,1860114192674447374),(95,133606435012778),(96,1292601816894627896),(108,9039769388963176186008),(109,1445681871819456526),(112,58639654561377445085495434),(113,1441258545667907644),(114,73450656103665879947215002),(115,15369420974),(116,127242468005662085500534803),(117,1900739),(127,122607827943471),(129,61057653792546199668441134),(130,15168430249),(131,86447493964088853303517215),(132,133604757168309),(134,1504324335828131854),(144,16241279040),(148,122060287451271),(161,636375235828360906887405166742),(163,123615100291544634567647238),(164,16241582194),(165,1153040264145051814),(166,9335147001365508333762),(167,8928899750792017018945),(168,1860037229746470986),(170,139102717911193),(171,11142923383449278365744),(176,15052993573043099418649),(177,11142090152090762821673),(180,14020966716625669070901),(185,117570471193471488694116358),(190,73450582469827917707165878),(191,16309330143),(192,1004402778501988382),(214,55314813283370765346365466),(215,11843899645603843940399),(217,999886538786627726),(218,8043428991664350683174),(220,96721223748140282277273656),(221,1058467422225785007),(222,414366903537360921),(224,62871116281940435107168392),(225,91280762281304401788657706),(226,15168036999),(230,59379802447919),(235,599230081297019199089445920914),(236,12282282137),(237,85222285762590),(241,8670992132375961755799),(243,12323713192791694893070),(244,1860108706390466574),(254,80273610948643),(257,856730678145906752875624366171),(258,23757471843),(259,873790146729820294),(260,873792345753075846),(261,873796743799586950),(262,124804368777350),(266,14905419600110310195234),(267,873791246241448070),(268,873793445264703622),(269,873797843311214726),(276,107214464712872),(278,1324087979945549830),(280,792729753027223687),(282,68915671629080378624761991),(289,819750800968704134),(291,8633913992795529773222),(292,71946493676245460195525294270208794638),(293,197919140020263),(295,68915671624572380950904982),(305,23623065629),(309,563008783870820443),(310,10994736874783114616842),(311,10994736881380184383498),(322,837765199746654346),(323,101167352160403),(324,1053944578930204810),(325,1053944579064422538),(330,58830046847002),(331,8670884054231241834631),(334,562999985562935344),(348,3288653839),(354,4624854911611423452702424729747624),(358,68916852234211894783967389),(364,981863889644150799),(366,633883637574132679281430823058),(372,133048557772847),(373,579421831705618373486062067726),(381,4624929189827279971894504673476753),(382,549703412339126928166935003286),(384,856725235175804363596653879378),(385,105564995960976),(386,4219216619733752382352090463322248),(389,34458075608697675058839570),(390,1094477526070509718),(391,11585073225236054728730),(393,58829979475997),(394,66497856896844568011686036),(405,837769598330101906),(406,1089971177462849682),(407,1089973376486105234),(409,981871590654828571),(410,102815948316811),(412,562998336295469085),(413,122407096840658888262115334),(414,14027415752),(415,1058456975657246874),(416,19260850190),(423,8928935763094683385881),(426,133605361385607),(427,50583642456090),(430,563000535318659101),(433,37781330205429361757511722),(435,480377259277109102104450097290),(439,77379812762522044486721710),(454,9335147001362890719400),(456,65893393987040002270527634),(462,122608499892377),(468,109411771653769707727052827),(484,102815746965565),(489,102266997989527),(491,183623139844127),(515,10551947467966604615705),(516,792372905794208187097280798734),(521,76472970675220451356410024),(536,139104530292918),(537,481935743771099150),(539,1094478076094898315),(540,4612167954169413992495),(544,292764764185214993),(545,1139544311354564786),(548,1589821252104175642),(549,179225227747334),(551,999917878022430855),(556,1441187618846318617),(560,9445602263284059603117),(561,76170997623361410262450315),(563,824254950485975175),(564,7416487435122425118868),(565,1153055109766635701),(567,133606300934345),(568,842269349196906635),(573,133606435135689),(575,12175328519691929477130),(580,563008783467946031),(581,119860459298954),(582,8634076146023963771018),(583,128657491845258),(596,16913375373),(603,282280555386419826685196550169),(604,1712272),(605,1089973376754573481),(607,1094498968963309715),(609,1522279351851835410),(612,7017998479299053705291418459914246),(613,122058005798966),(618,1089990970819895442),(619,842273746773524627),(620,8356951984969702833900054257197081),(622,129204093018158),(624,16309379273),(625,562998336295403549),(628,11142698198513597366310),(629,1139533315029967005),(634,74054823978158554413744268),(653,23623065677),(661,563000537063702554),(666,129207784546474),(667,122059885166615),(669,1288059733152096281),(686,2515266406971510306941989988876316),(692,9335079443521531822237),(694,96768432914478),(695,8412557569709195894923),(696,138553297944732),(697,3023201),(702,2957581),(709,16242262243),(710,102816686727315),(713,563008783468159036),(728,1558304301117038618),(729,197919140020264),(732,481935189988319246),(736,1630371791766306858),(739,9445872479803470708784),(744,6862900443330613035034),(749,14020088509751536353357),(752,307042076882487431396084695084),(755,1058458625931436205),(757,138554371817644),(758,9445872510601138766001),(759,138554371571884),(760,102816619479187),(769,940939013525403965817992208413),(782,28991602702),(786,9445872510051517423829),(790,9445872505652396794013),(791,1558314197728321562),(793,26106282038),(821,1012654900665982928595003195398),(822,633901773675279393490155708573),(828,14351864145614343323654),(829,1860046026913366058),(830,14499438098204019736582),(831,1022417731935420554),(832,14315123789751604543522),(833,14942159955973048975366),(834,15089733908562725388294),(835,15089887040847405711394),(836,3449143),(837,3023169),(838,3514655),(839,3547451),(840,4612208494814209728538),(842,981871590655615111),(843,126039482375444899868139551),(844,1153049061311840407),(845,12215115830),(846,3350797),(847,3481873),(848,129204831371294),(849,3547409),(850,14647165183078376472610),(851,68726658236508),(855,563013732277223516),(856,76472970648196653763477643),(857,3547421),(858,3023135),(862,134155385372825),(863,238054401105934),(864,76170960693838416429187131),(865,14499591248083033849922),(866,26844479542),(867,26307608630),(868,27381350454),(869,96768431890447),(870,50180385215554181418736295569766285346),(872,3350823),(873,3186987),(874,3219755),(875,96768768483463),(877,15570690183),(878,2398346971951317467174),(880,3481903),(882,1135026962529230864),(883,100615985512590),(884,6973711533059362496566),(886,2351196),(887,3547447),(888,3383611),(889,1711436585662898236),(890,37782326473739374294351901),(891,579421831705627415874185322526),(892,2515266397298923014271456770277404),(893,3350845),(894,80273610948675),(900,57178967179312),(901,3187015),(902,12953509935),(903,3219811),(904,68916963058805820916039834),(905,3219787),(906,14942313105852063088706),(907,15052993570294320398402),(908,3285319),(910,80273610948709),(912,711649014735487006),(913,3187019),(915,3023183),(917,3481935),(918,3514703),(922,864792845562921116),(924,30226429389155004641198104),(925,8191340772507713200275),(926,481935743770681361),(927,13288988841),(929,707150362641645626),(930,4612095878432762880025),(931,1139539913509396685),(932,702641815480746012),(935,1094478076094898330),(937,414381199403401290),(938,563013732344332380),(940,1053922586415644778),(941,73449401725068867697614982),(946,563008783467905072),(947,3416427),(948,101167352111257),(953,125903880405126),(955,8633913992245169733770),(957,7248609368),(958,104575478007447634317598735),(961,8670987639222433071242),(962,1049464071731642562),(963,16376553667),(964,7158165463546727645322),(965,1950108670390165526),(966,12282380441),(967,1026919683100868776),(968,1441187618846343197),(969,8633923006042299809964),(970,1004408281698123932),(971,1630371791766306907),(972,8633918497494601515146),(973,14496817287),(974,8929075414271926919334),(976,3383659),(980,9003105611335123452051),(981,76473192193793466381697218),(995,810742502202212376),(996,134155989614649),(1003,1153060609204125869),(1009,59377990467632),(1010,7248478256),(1023,190767348006926),(1024,1094499516503900218),(1036,68916963058801972490772634),(1037,157232243359761),(1039,819735405792378934),(1041,837749804301860922),(1043,864771402066083904),(1045,133605831188693),(1046,8043694749126906568850),(1047,40684010815502),(1049,981864992377716826),(1050,333304857412976654),(1051,1292583126337929242),(1052,11677196303),(1053,9445872510601139028172),(1055,123617277192009961460531234),(1057,1135006073687965820),(1059,15089887047994768236578),(1062,157240564899854),(1063,8191340764260302307484),(1064,111230621236496047931850860),(1065,1026942225639629000),(1066,1094496769738727571),(1068,16309305557),(1120,133605361385670),(1121,13429788191944845393964),(1122,105562780344367),(1123,3383583),(1124,2629919),(1125,120407194755214),(1126,1288079525166702614),(1127,103366643605651),(1128,3547457),(1129,157784281120816),(1130,133606435258566),(1131,1026940025743884441),(1132,3383599),(1133,194065882890262),(1134,50580689248278),(1135,48381665992726),(1136,48380592209934),(1137,2580572),(1139,48380592209942),(1140,15839617219),(1141,1094496770007457994),(1142,22482321456),(1143,4787213233618450761585851674787980),(1144,133606502392010),(1145,3547423),(1146,633891798155465475254576693396),(1147,1661854651919745032),(1148,1058448728514674830),(1149,8412584594056276205740),(1150,1094477526137757846),(1151,4612167936026331176974),(1152,175926222979119),(1153,1734183115005848895502),(1154,10552375365460568563734),(1155,133606502391978),(1156,9482617366215348445331),(1157,1288079525166702606),(1158,11142315338119512449038),(1159,129203220398110),(1160,127556637810823),(1161,8965991420966902775942),(1162,17181663391),(1163,950361788171845811),(1164,8966117539350199099539),(1165,1771099123350428139534),(1166,1288059732078305294),(1167,157232243326993),(1168,1153060609203740843),(1169,2398346977999235465242),(1170,1445688469694595114),(1171,4611978784842518511658),(1172,292764765259087886),(1173,1771099121151404851214),(1174,127558516924591),(1175,1153043562747060377),(1176,111223832010440666041876514),(1178,851266649557827642),(1179,126039482375444899532595231),(1180,3121244),(1181,563008781655957521),(1182,1094496769738457235),(1183,3514721),(1184,2892097),(1185,2629724),(1186,981886983952621703),(1187,2744623),(1188,3121473),(1190,2097371),(1191,3383643),(1192,2892123),(1193,3416379),(1194,539789009847558706420095639581),(1195,4612167954171158822938),(1196,1134987379708313724),(1197,100617126535338),(1198,14020088509750529499165),(1199,122060556427459),(1200,2629943),(1201,86749393237969451354644511),(1202,140754468774108),(1203,1094477526070542490),(1204,3547439),(1205,68915892971990466314748043),(1206,100617260753046),(1207,9335079443522806939842),(1208,3416445),(1209,1414234198319259674),(1210,16980361409),(1211,16980336833),(1212,100617260572822),(1213,14315123807345938333762),(1214,140754468774076),(1215,480377561656164984347566645382),(1216,139104530137272),(1217,9445602263284059619501),(1218,133606032556210),(1219,16309330098),(1220,103366643826827),(1221,8965959893569145757830),(1222,8707655931444491026493),(1223,999919528296505491),(1224,8191178609932020826246),(1225,842260551895662682),(1226,1058448728581857446),(1227,8191142586083341156491),(1228,8191196638075298168971),(1229,14899765398),(1230,27716534286),(1232,5906153486),(1233,14564253710),(1234,139104530219186),(1235,2398346971951317434382),(1236,100617126535310),(1237,3383631),(1238,2892111),(1239,3416411),(1240,133606435078322),(1241,1153060609137115352),(1242,2744607),(1244,127556637876399),(1245,100617059385486),(1246,1134992872366907451),(1248,851282596369686674),(1249,1597606),(1250,2398328957551734079502),(1251,783706608773414958),(1252,1022439175298015382),(1253,16309330130),(1254,842269899086766219),(1255,118760544657558),(1256,869295345141883022),(1257,869297544702107818),(1258,17181745336),(1259,3481969),(1261,999917876344643719),(1262,1058456975791464618),(1263,129206173802669),(1264,9298140900131283918875),(1266,9335056922773676286121),(1267,1089993170245247111),(1268,1099011913835520147),(1269,4612208495362153349176),(1270,102816753819802),(1271,869297544030929050),(1273,8412544060560386654376),(1274,1135028616293875868),(1275,8191345281055680061599),(1276,129207784136843),(1277,1711498158918238268),(1278,129207784038539),(1279,96218408665131),(1280,981883686357368922),(1281,202864257859632),(1282,999920078253678739),(1283,1562817797355749467),(1284,103915594293390),(1285,96218677321870),(1286,67101840096722676924661899),(1287,13355929156955450859567),(1288,1153060607592603709),(1289,2398324453953180524558),(1290,9445872510600199282875),(1291,24698003633),(1292,1711436585058926652),(1293,1094496769940209818),(1294,202318528995376),(1295,7084252354570109820987),(1296,122059884912775),(1297,8412715218238961189014),(1298,864790646137094288),(1299,7084401006900703273116),(1300,8965982406065160544320),(1303,792372902436517949817808551975),(1304,1067447123152592910),(1305,2072795),(1306,414379548592275504),(1307,1094496769940324502),(1308,563007132388515888),(1309,35737819275295),(1310,140753864687785),(1312,409875946682949654),(1313,999919527894032538),(1314,1094498968359362743),(1315,32342160285460898355863577),(1316,134156727967954),(1317,1292566082363932698),(1318,1053941280395296874),(1319,8191345281055680200843),(1320,122060287369351),(1321,1441220604597829661),(1323,1630371791766306890),(1324,563008781655957551),(1325,12765628834750780399645),(1326,3948044635120968810538),(1327,68915929865478613935382674),(1328,134702725243050),(1329,48380592209937),(1330,1288061931101593622),(1331,1558314196654440474),(1332,9445831977653528838294),(1333,414381199403401242),(1334,139102986395829),(1335,1099011914909311159),(1336,139104530301148),(1337,5906186310),(1338,8966117539901095518355),(1339,1089990971155439762),(1340,7158165463545855164550),(1341,140751985254553),(1342,129758144053323),(1343,7084382990303170502807),(1344,4612172457769041354808),(1345,1818817),(1346,134704335896755),(1347,1135035757280059467),(1348,2842716),(1349,102816485294234),(1350,122060287918215),(1351,9445831977653528838325),(1352,12765709907790410276893),(1353,127557845917849),(1355,6980042800),(1356,1153060607324774581),(1358,109413756493959),(1359,9445868005901865517236),(1360,1441220604597854256),(1362,10588723865274370416666),(1363,7248609372),(1364,824256049930616982),(1365,129758143275051),(1366,116010826260627),(1367,2072798),(1368,140752656728233),(1369,124257230577833),(1370,15168102569),(1371,133605830877365),(1372,68915671633582329186009230),(1374,133604757135541),(1375,12765561280205473407007),(1376,28522151984),(1377,133604757119154),(1378,1153060607324782773),(1379,6174621710),(1380,50582501187601),(1381,8191340772507713495179),(1382,2883805),(1383,601709588411321238805166506118),(1384,1153060607593250997),(1385,9335110969817562456221),(1386,1504321033469116566),(1388,4612203982417885093917),(1389,101167352135815),(1392,133605361270938),(1393,95667175825457),(1394,6715367030839668039826),(1395,1053937981860438159),(1396,14497095849),(1397,2097311),(1398,7160294778276284340555670570369083),(1399,40684010815505),(1400,1094475876803010707),(1401,1139540462862344379),(1402,981886983817895994),(1403,842273747780214938),(1404,122059884773511),(1405,9445868005898644258985),(1406,13355969693751284949066),(1407,138554707026089),(1409,4612208486017445355549),(1410,157784281153592),(1411,2398346976348290105366),(1412,819754099772031030),(1413,9445872510600199233693),(1414,1135036313882042570),(1416,9298217483319410770059),(1418,1022612225890252600466699935773),(1419,7158129430352400441490),(1420,455617246170867498827846647839),(1421,15168118953),(1422,8191327255111224582282),(1423,864791744373555351),(1424,409875950105747485),(1425,6774587281134452704859812604198978),(1426,1878069771875745852),(1427,202318528995432),(1429,96768768458887),(1430,139103791669429),(1431,6862837363796154212368),(1432,140751984828473),(1433,12765709898993713274909),(1434,122059884716167),(1435,486445938723192879),(1436,3514456),(1437,2629720),(1438,100948995664980433105911874),(1439,183640319934536),(1440,133603213631623),(1441,118761349963929),(1442,6973711533054328791094),(1443,2744641),(1444,1711436585663029340),(1445,122060286877767),(1446,1058449279075868826),(1447,133606435135701),(1448,1558361475721682970),(1449,202325776900203),(1450,1851593),(1451,6774607083036556160683792234790918),(1452,119310502117542),(1453,139104530219221),(1454,86871082655759),(1455,101167352062102),(1457,124806851911818),(1458,122059885043847),(1459,1441220604597854264),(1460,3874140543242431954978),(1461,563013731270459452),(1462,414357557151580174),(1463,851282595832750218),(1464,8670969634721742708875),(1465,8670969634721742938251),(1466,810742502202245148),(1467,22416023695),(1468,213859844022278),(1469,6752310067928769839134),(1470,626468388938756412872705859722),(1471,238054401105946),(1472,85218056986646),(1474,1153060607593193651),(1475,193522435817501),(1476,127556637876270),(1477,122060287426695),(1478,8929066404872709161106),(1479,50579615465494),(1480,6174621766),(1481,141301338259470),(1482,846779546028187787),(1483,1058448728716075162),(1484,101167351947411),(1485,15571107911),(1486,1657508296481177614),(1487,6369280803736230665563365718851643),(1488,1711471770639171676),(1489,138554237280443),(1490,3948017612969421783054),(1491,864778550166159376),(1492,202318528970829),(1493,140751985369257),(1495,10588994098295986184221),(1496,1094477526137757862),(1497,999920078253801619),(1498,175934276116540),(1499,8412710713539151020189),(1500,114857398425086569049038908),(1501,2150183021712667094620374800023562),(1503,59378594349070),(1504,999917877820907655),(1505,141301808414886),(1506,125358889861314),(1507,106115490046128),(1508,68726724976669),(1509,1044959370579132584),(1510,140753864302745),(1511,8929061901822569136274),(1512,1089973376687267975),(1513,2883801),(1514,122060287697031),(1515,14899814550),(1516,940931153368163991241764642875),(1517,140753864425561),(1518,127558516859049),(1520,8597182656225532633238),(1521,1058470171877130378),(1522,8929070911221921120426),(1523,5906186254),(1524,71334740848004539675189388),(1525,1094478076094660755),(1526,601707171482019217629267410998),(1527,133605830910133),(1528,96768768688297),(1529,7121294495598012334134),(1531,1288079523287638030),(1532,1157533968167649430),(1534,626466576841461225469494444186),(1535,1360178899908419598),(1536,48383478063135),(1537,468400752680026126),(1538,1094500068474699926),(1539,986404327542382734),(1540,9298023808193931870364),(1541,9298023808193931911324),(1543,873796744135131270),(1544,8966135548799832473746),(1545,133605831172274),(1546,133605831172277),(1548,8966135553747634798738),(1549,9445831969406386192568),(1550,8929066404873044705419),(1551,101167352111254),(1552,7158124910807975280774),(1553,1017922379652120710),(1554,138554371711148),(1555,73450656256805862215680204),(1556,127558315458711),(1557,77380587606835734288760988),(1558,837748699420827695),(1559,1441187618577834009),(1560,9298217483319410770074),(1561,9298212957725321977899),(1562,15167774855),(1563,122060287844502),(1564,56523849801464234482458638),(1565,1139516820946280621),(1566,1139531115805270173),(1567,1094495116645810315),(1568,623992812383074786120691843226),(1569,1099011909875818634),(1570,900819440941211782),(1573,9445831977654804037814),(1574,100617260753031),(1575,202864257859631),(1576,864777994169081871),(1577,163425616307353245215308726278),(1579,8412584591307564245134),(1582,8412526042313250930856),(1583,846779545692659851),(1584,7158183480145401471146),(1585,7158183480145401471149),(1586,465521978694990563564387024926),(1587,810742502202261534),(1588,563008782259847182),(1589,864790096045736000),(1590,7084337941660231131200),(1591,981890279064297536),(1592,7084391984856363483200),(1593,102816283992218),(1594,8191340768108727459987),(1595,133606434980006),(1596,133606435258534),(1597,102816753819818),(1598,101716571013289),(1599,15167963207),(1600,76473487157030168680571050),(1602,1139539913509134509),(1603,842269349196808334),(1604,8633945524040772264110),(1605,6980075568),(1607,183625623232582),(1608,183625623232526),(1609,1067478468093370536),(1610,4746529559774594979481672800354320),(1611,986391134476787871),(1612,8191178614879823151238),(1613,977386684672082064),(1614,986391685037899935),(1615,138553096110173),(1616,139104530301116),(1617,8670987648018593210506),(1618,1058470170803527855),(1619,1099011912359174291),(1620,1053929182612791326),(1622,124256626532487),(1623,6457072074813548388382),(1624,96768768532615),(1625,11879120988),(1626,7158165463547868733606),(1627,8670969634721742692491),(1628,9445602263833814827100),(1629,96768768655499),(1630,130303873360038),(1631,1058442681200550027),(1632,1053944579802652841),(1633,1139516821147615401),(1634,7490215850328657715346),(1635,139104060137653),(1636,100066162270238),(1638,101167352111263),(1639,1153055660596273321),(1640,8191345281055680061597),(1641,9445872510600199184541),(1642,9298217465724473000070),(1643,1135026963468754974),(1644,8929061902373466046630),(1645,15168037033),(1646,1026941125657837718),(1647,128104850071694),(1648,842273746303697030),(1649,842269899086880907),(1650,8375632554165831827623),(1651,58639839069350577686372486),(1652,9298158927726081425501),(1653,7121262966551994310710),(1654,414366903805804573),(1655,73146875099735434166681735),(1656,837756402579759239),(1657,9445872482560236757168),(1658,8744810635517526139046),(1659,4929100957977402469016370397888576),(1660,133606435012781),(1661,15772459226),(1662,103916131229846),(1663,851280946699559085),(1664,101167351849095),(1665,563008783199469597),(1666,1094475325906346131),(1667,601696894284332867983982583872),(1668,7158129430351393734795),(1669,8707921672960638042284),(1670,1153049060238074006),(1671,101167352135855),(1672,563013731203350588),(1673,4624869764775942602002249773301894),(1674,13087727775),(1675,1558304301049856026),(1676,1630361895557619754),(1677,8043492070650799120522),(1678,1058442681200779430),(1679,711653962940539014),(1680,68915893012529460567990440),(1681,1026919682631073959),(1682,70730204092631798191439931),(1683,698108525884932178),(1684,1139541010403442861),(1685,124806650757288),(1686,8412557571359201657000),(1687,8043618171433854951451),(1688,9445602263284059594925),(1689,1135041812513841332),(1690,9445602263833815408809),(1691,106115489980585),(1692,10552519497145680912398),(1693,8670843516337842946223),(1694,134156727894235),(1695,139104530268344),(1697,68726658138172),(1698,1012654900665982928595003260938),(1699,8191345281055143190685),(1700,68915671624569631903293594),(1701,8670811983992216232071),(1702,68915893003520062491336849),(1703,1094478076094898346),(1704,1094477526137757831),(1705,133606300934298),(1706,15570616455),(1707,1135035763588415581),(1708,28522152040),(1709,9298262511619103187123),(1710,842270998598623371),(1713,1058470169125691562),(1714,1135036313881682090),(1715,57180510609425),(1716,101167352135827),(1717,8412557571909225906326),(1718,10552519480646496935958),(1719,133601266843678),(1720,1508736113819459598),(1721,9298249011815740006580),(1722,101167352037511),(1723,86869069873182),(1724,8375664084311025746090),(1725,124806986391724),(1726,1139513522210095258),(1727,133605361016971),(1728,846779546028318867),(1729,1026919682631098536),(1730,828762948898177171),(1731,981870484633411611),(1732,10552519480646496935950),(1733,102816485187731),(1734,819754099772031091),(1735,124257096310953),(1737,96218407903275),(1738,68726657867805),(1739,119858982183002),(1740,711654509138894875),(1742,12323478983612450652174),(1743,27505239328232134907518990),(1744,333292763858944014),(1746,139104530170044),(1747,1504242962169978911),(1748,9482720952853525373111),(1749,175926223011887),(1750,1441187618913443865),(1751,106115154460838),(1752,292759816852725782),(1753,216198623187427350),(1754,157233317142550),(1755,1153055110840385717),(1756,17181745368),(1757,792357796103220073476047437872),(1758,864792845160399020),(1759,56826413437437686773571754),(1760,1099011913835569335),(1761,141301741150355),(1762,1157558709595603094),(1763,130304410247341),(1764,15053106169082238533698),(1765,1058470171944280203),(1766,6863017558368784269427),(1768,202333762715721),(1770,157240296464410),(1771,8966117539901095764115),(1772,8929174493463661822102),(1773,1135036313881665675),(1774,79167991570447),(1775,23623344219),(1776,2535548816574497813491397035114502),(1777,21763284487978060213207046),(1778,6604497364079528575018),(1779,24696561709),(1780,202317119365137),(1781,96218677100593),(1783,96768768655375),(1784,70729023428980979902259366),(1785,1153055109766717621),(1787,3514460),(1788,562982392370028573),(1789,562999985160052758),(1791,1558304301049438237),(1792,2398346975798534291481),(1793,1558295504352665629),(1794,11584825526706189361181),(1795,8633724777281293246507),(1796,1022419930287661190),(1797,1026919682966642856),(1799,97025262704693799339647007),(1801,129206173704365),(1803,8929251052458102587560),(1804,2973788),(1805,9445872505100493562028),(1807,1288079525166833695),(1808,8929061902373466005673),(1809,9298226495469085237418),(1810,1058443230822129803),(1811,1360122824748253201),(1812,828762948562706567),(1813,68915671624569631903293579),(1815,183634012454926),(1816,68915671624575129729958038),(1817,101167351906350),(1818,76169411027718040785748122),(1819,96768164479022),(1820,1288061931101593614),(1821,133606435037354),(1822,842268248410013742),(1823,7158178974346951868550),(1824,9298217462428689891503),(1825,8228117154419229171866),(1826,101167352119471),(1827,70727990181583634257272862),(1830,9298262516566905512115),(1831,109417084888066270725627934),(1832,788225053955334286),(1833,842269349196734606),(1834,819741997224288271),(1835,824254950418817166),(1836,824254950418858126),(1837,70728875764939349811445791),(1840,101167352119342),(1841,193522435842136),(1842,1414224295265525786),(1844,176478864867376),(1845,15369650290),(1847,202317387800623),(1848,1062978719373934731),(1849,50029859676174),(1850,1058442681200779406),(1851,864770297587687439),(1852,623992508823116454513606787086),(1853,57180779192367),(1854,9445602263833815408813),(1856,563008781253206033),(1857,11585118260681968443421),(1859,50579615465486),(1860,50581897412655),(1861,237502901084208),(1863,837756396002205711),(1864,1139544860908814445),(1865,7084337941660902293647),(1866,58639839069354975732777094),(1867,842258351797813276),(1868,6899798441129537486876),(1869,8191340757661420576902),(1870,842273747041992851),(1871,104580717454782197068726298),(1872,66497856869826268782346380),(1873,824254949747802251),(1874,238048629981231),(1875,981872140478005264),(1876,1135012669683376192),(1877,133605830647955),(1878,104580717184511244448808986),(1880,66195625441946408410366091),(1881,8634076146574324023435),(1882,14899937475),(1883,8191345281056149946567),(1884,318541185977553827233825055170418691063950),(1885,1089995367121346729),(1886,8633760831917237985303),(1887,1094496769738530963),(1888,4612167954169413738513),(1889,14020088504802727174173),(1890,1153047411574620312),(1892,133603750527158),(1893,1414215499172503602),(1894,57178967179311),(1895,100616723611694),(1897,104581381609640741120475162),(1898,114856586921469712085499964),(1900,12765561280206010277919),(1904,940905160060981640721525850171),(1906,1288059732078305297),(1908,50582501318673),(1909,50579615465489),(1914,783695061820383291)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x374014805d0d09 0x36d40e882c1057e 0xafe05088c711b2 0x103c20682490e5d) (w 0x7a422386ff07ae 0xd3c3ed80490a22 0x48441e889d1166 0x215c05085150292)) (q (w 0x230a0f4c815003e 0x10bc1a7c2691542 0x2da4366887d0ede 0x94414d8d6b0d4a) (w 0x103c206837b066e 0x1f943ab88d112d2 0x22cc45a85831ace 0x484010886b107a))) (q (q (w 0x7c42b82e90292 0xacc03b80c68777 0x1b34498826708be 0x103419b8251078e) (w 0x25a435189d7081e 0x1d5c3a885d511a2 0xa342c18d670fca 0x23643ba893080ef)) (q (w 0x53c0ab845b04a2 0x84435883d06ee 0x103c19b837b0292 0x215c17481af081a) (w 0xeea063c121003e 0x1ef418180c700ee 0x1014010883d1166 0x7c42b82e90242)))) (q (q (q (w 0xa6c319868080ef 0x10342fb833704a2 0x1d4446889d7081e 0x22cc54b85830eae) (w 0xba40908021107a 0x2da2063c01f10ae 0x58c366414984a2 0x73424a8b3e829f)) (q (w 0x12dc26c85591356 0x1fe43ed85190a2e 0x1b1438c81e103ca 0x1dc090889d1166) (w 0x215c17481e90a2a 0x7e01080c7003e 0x234420782490819 0x23444b484088043))) (q (q (w 0x19440a1864e80ef 0x4860098d08818f 0x13c41a381590215 0xf041df8065038e) (w 0x28520a1c18f0026 0xf1c74841578cea 0x23444eb840d1cde 0xb8c2c187570ea2)) (q (w 0x6be1ee8daa82c7 0x14b20f4c19d0a89 0x2cc50442498a9e 0xc0e0528e5285d3) (w 0xeee19180f10789 0x3d60cf80f50919 0xb52204c7270965 0xdc469682cf1c4a))))) (q (q (q (q (w 0x281c548449584fa 0x136609c8826896f 0x156630a86390ce1 0x16b22c3c39306e9) (w 0x75c1bb4693847a 0x4d40ca857b1aa2 0x1a9660582d083af 0x199a355c9d7164d)) (q (w 0x1ab6315864d0696 0x344a362c49b0915 0x2f92366c015001e 0x3c441346eb98f6) (w 0x5ec41b890a8e07 0x1c6e0cc86b08e33 0x21d2392c08f0eed 0x2a62393cd6d120a))) (q (q (w 0x8bc65a47318ce6 0xbbc2fb47378726 0x1dbe13a8e508ec7 0x38a3dccc5705a5) (w 0xd1430a47bd91a2 0xe2c69a435386a6 0xb1420c47db8cde 0xb163378d310fb6)) (q (w 0x27441178cbb0165 0x89c1f082c4902b 0x20f623c8c68858b 0x204a42bcaf505d5) (w 0x1f7c402880d0626 0x42407c821a90d7 0x22762ce864890fb 0x25a4207835f0579)))) (q (q (q (w 0x284509489f91a2 0x73c0af80e49157 0x103c2068361078e 0x3182459c8d111e6) (w 0x22d613883e305e2 0x194245dc3991b6d 0x36a06cc64901b2 0x36e17189010142)) (q (w 0xb5412e808f1c5d 0x390245fc23317e2 0x230e1578c850556 0x14c2472c0fb0659) (w 0x88c70d49058aa2 0x252e1778a1c9267 0x267e1f683e918b9 0xb041618e071859))) (q (q (w 0x24160b88904936f 0x150a4dfc58917c5 0x2c124e8c53f198a 0x29418349d9878e) (w 0x9f44f1ccbb05aa 0xb54034836693e3 0x8f45d8436786e2 0x1bde37b8816940f)) (q (w 0x1f7c3f88abf0fd1 0xaf617182bc9427 0xb12203cbaf080d 0xf8c6df42c5870e) (w 0x19bc69882f104e2 0x25864b08b66942b 0x28ae6d5868b1cdd 0x23e2516c2671b41)))))) (q (q (q (q (q (w 0x28fe13f82d104a6 0x295613f82f717e1 0x38da54ac28318bd 0x151a54cc2d705c6) (w 0x2eaa4fac54513ea 0x353405b4a9b8cee 0x2a6c3c784611a62 0xdb433b89d5062e)) (q (w 0x2c403489ee9537 0x1184698829f1a9a 0x275401983170f1e 0x16aa058c36d0cee) (w 0x2c42db89ef8a02 0x7e2058c3711536 0xdb405280ad0ed2 0x270a058c0ad0162))) (q (q (w 0xc8c105876986e2 0x2a8e2db878e9537 0x1bce20689490de5 0x205a4a4c1391535) (w 0x287254dc813164e 0x13d46ad4abb85c6 0x15e44fb44f59c9a 0x2b5e1ee843893ef)) (q (w 0x26ea56ec2d50085 0x2c64a4827d0162 0x15ac0a14adf8086 0x63c3588bab178a) (w 0x16aa0a1c9d5002e 0x158c6158af58c76 0x2bd43334b01887e 0x5c5e285011602)))) (q (q (q (w 0x17a45d5878e95eb 0x1e141b689d5062e 0x19443268629002e 0x25244ea814315ea) (w 0x1e16334836d06e2 0x2eac3c78cb30565 0x19442d783c100c6 0x2bd4326865f0a92)) (q (w 0x50c3c2837113aa 0x197e4a4831706da 0x197c1dc8bab0d61 0x25241b8814315ea) (w 0x2b2a0a1c36d13aa 0x382c6a4465f89f6 0xc9454f89d504ba 0x25240c7831706da))) (q (q (w 0x2a8c13b82b28f0b 0x13fc32f85710f0a 0x2f1424d84a7094a 0x252400b8e4d0c9a) (w 0xc5c1b68a9f13aa 0x42a32fc3250286 0x71c326815909e2 0x13d618b832309ea)) (q (w 0x50c18b836d15f5 0x14242d64785864a 0xb5c20c81f495eb 0xf040d08c9f1916) (w 0x2a7c13b85af0256 0x63c03f84f49603 0x197c3c2878f1602 0x4dc4a48317064a))))) (q (q (q (q (w 0x1fe0a1836d13aa 0x7d20a1c2e3111d 0x1245d5878f07c6 0xad403f89d50ce2) (w 0xc5c1b6813715be 0x197e73d880689eb 0x13d627a84ff0ce1 0x352232fccd70cbd)) (q (w 0xc5c27a83f115f6 0x1fc1d983b513aa 0x352203fc32506da 0x36d440344f58b6e) (w 0x1e1646888f3081a 0x2b7e6da89b51b4d 0x205c40682e30de5 0x29f456f46f3900e))) (q (q (w 0x142c55a84470b16 0xfb46a485ef0de6 0x4441e383b5163e 0x166c30c81370cee) (w 0x356c21f8a4f0c6e 0x252433783171a66 0xc9403f86731c9a 0x1bce0c78b1e876b)) (q (w 0x19dc37983b50781 0xed64a4813700fe 0x9dc2c58ab50f1d 0xc5c2cd83b50506) (w 0x13d21dac3251292 0x237c63344f58b2e 0x145406580cd04ca 0x10c08884f50c9e)))) (q (q (q (w 0x2de1e083ed016e 0x2da066c9ef0c9d 0xc5c1da8b1f00d2 0x19dc021837106da) (w 0x1fc4a481370162 0x2c41da8042816f 0x1e1439784b0876b 0xcf23c2c8c516ba)) (q (w 0x54c0fa433d88da 0x11cc3c2833d01aa 0x302c60482ad00ea 0x4441e083c709ea) (w 0x2dc05880430ce6 0x252409b807f0cee 0x1fc33b89490de6 0xdc41b680cd026e))) (q (q (w 0x335c723407f876a 0x169a058c807102e 0x165c55140b78b16 0x1fc13b8283016e) (w 0x25241b88317064a 0x6840c78c9e80ff 0x3361418b10816f 0x11c20a9c5970b4d)) (q (w 0xdac4f8436d847a 0x8842cb89d51ae6 0xc9413e836d049e 0x1e3a127c07f062e) (w 0xddc1c98d7b02a6 0x35aa0a9c07f062e 0x1fc0a9836b13aa 0x2841718c0282a7))))))) (q (q (q (q (q (q (w 0x16bc07f85770cbe 0xc5c1928a9f0086 0x1246a681f286db 0x8ac1b5836d08c2) (w 0x93c0a98335044a 0xe3c19a81f4849f 0x54c1278377072a 0xe4c6b5415380fe)) (q (w 0x93e03f83170f1e 0x10a0a9c57b02a5 0xdb650a83358e1a 0x93a1dac27f0b99) (w 0x19bc1b6838f13aa 0xb1411789f2849f 0x233c5d1821a858b 0x274c1f08c890506))) (q (q (w 0x19bc4ea82c513e6 0xdd456d8237071e 0x93c6d7866f1306 0x1c344e3436d871e) (w 0xdb41f38989119e 0x260c1ba8adb058a 0x19bc1c78daf13aa 0x2534026424f849e)) (q (w 0x23a414442c58cde 0xe2c65d82cf196a 0x27ca1b6c2f5045e 0x32d21f0cc5d0822) (w 0x8bc1c58e210f0e 0x19841f983e105ea 0x24b21c5c59907ee 0x33fc5e343e18b2e)))) (q (q (q (w 0x11e441743f385e2 0xe1e1c38c1e8823 0x52a236c54f0e79 0xe1c11e814b89fe) (w 0x7bc40a43878cde 0xdb41c584011c52 0x27544f987db05ea 0x93c2bd866f071e)) (q (w 0x2eaa127c38707e6 0x175c445436d89fe 0x17e42f9814305c6 0x25b46ae8d1a870f) (w 0xe3e17980428717 0x25c0218e530f59 0x1b721f9c08f0142 0x99c1e3822b05c6))) (q (q (w 0x9544f68d8289eb 0x13d627a80428cbf 0x1062330c4570be5 0xb44690827111f6) (w 0x1c3633a86688de7 0x91a3c2c0f70411 0x17b2123cc5d045e 0xf5445645ed8c3e)) (q (w 0x26bc1d685311426 0x361c6c486b712a6 0x205603f83768fb7 0xee01e803b0619) (w 0x2612474c24106f1 0x259c150865f1a56 0x23ee1a58255064a 0x82410684291489))))) (q (q (q (q (w 0x1d3a4a4cd4f119e 0xc941ba837911f6 0x23ee1118c808e9f 0x77240ac81506e5) (w 0x2f1422749858266 0x1664649444f888a 0x304c26689c8938f 0x631880009393)) (q (w 0x263a4e9c0131885 0x66474c498f8aee 0x23ae2bb88ea93ab 0x26ca4f7c57b1d7d) (w 0x15e40f449b38ce6 0x27c633b8df283d3 0x3a6a4f9c5771409 0x5c0904a058af6))) (q (q (w 0x1ab633986ac8243 0x2b1245dc6771175 0x10dc4a44a158ce6 0x252675a8b1c886f) (w 0x3d24c5c00b1315 0x4c5be40f58026 0x230e46183b4949f 0x17b2499c6731265)) (q (w 0x8a436645ed8ce6 0x1b361008bba8453 0x3ac21b3c3b906cd 0x6ac4aa4a7d8332) (w 0xd3e149834e92ab 0xaf2428c67710a1 0x15dc6134a2f945e 0x1bce33b86f29547)))) (q (q (q (w 0xd522c9c54f0b25 0xbbc3df4ac58a4a 0x2bee16b86d715b7 0x2c061f783eb1a55) (w 0x199a1a0c34103a5 0x11441064b019602 0x2c3e16b8dee960b 0x301428981971609)) (q (w 0x2c162668577187e 0x2b9c0358a510431 0x2c4e28483769623 0x23c0508e750085) (w 0x2c7e1348902963b 0x104e1f3897d0825 0xcd433b824f0ce1 0xcd623c8874849f))) (q (q (w 0x156c2a287430fd1 0x7e2594c5270a92 0xf4c30a4b3f8af6 0x201c628871896c3) (w 0x8625bec88510de 0x19f25c1c1390262 0x8b436784b5083e 0x37449481ff0052)) (q (w 0x231c4d58db503a2 0x8b617588048053 0xbae64f86ed1b11 0x2ed469f422d845a) (w 0x17cc0ab85af100e 0x17541e38aed100a 0x154430f8a711b4a 0x275c3ab88d10fbe)))))) (q (q (q (q (q (w 0x1f7c2a885810ea2 0x3704402467d901a 0x18643268aed09ee 0x398c19c8d1106f6) (w 0x15dc40685510cde 0x1f7c127880707ba 0x2cc44ae46cf8af6 0x1d34468897114a6)) (q (w 0x1b3c28a85810eae 0x205c2a8824f100e 0x1f7c33782c50cfa 0x1b3e2bd8577101a) (w 0x15dc40682630fbd 0x18642ed42638af6 0x2d4c0b586490616 0x1a844098ead0602))) (q (q (w 0x1d344a789d712e2 0x1464131874b0ea2 0x154440785fb0a2a 0x19bc162867d102e) (w 0x1f0c2bb880d0fbe 0x195a131c6cf0af6 0x4641b4430b9952 0x1ccc2d580090456)) (q (w 0x130c27e837b0612 0x136c324864b0c2a 0x5bc25e830b0c32 0x16c45a9830102d6) (w 0x1bbc4a789d712e2 0x1d2c3a8874d1026 0x98c73186a10eae 0x19f440b86cf1006)))) (q (q (q (w 0x1f0c40687df0aa2 0x19bc2fd88090ffa 0x466162857b0aee 0x296c5208ebd10d1) (w 0xb4c11986f282d7 0x1edc021888505f2 0x26c04e804b0e4e 0x45c772808f0142)) (q (w 0x22443e98863123a 0x1d5c479816b114e 0x12e2bf874b129e 0x25c444283dd1da9) (w 0x6c20b7c5770e9a 0x222c1ee8339027e 0x296c0b38a410fb2 0x17ec025824f02de))) (q (q (w 0x253c3ab86b30aee 0x12e08c857f0e96 0x12f415783531499 0x29c46d280431cae) (w 0x28404b87bb0a5e 0x296c0b38203011e 0x253c3ab88f317ee 0x16bc2f9413f8e96)) (q (w 0xf1c205837b1a7e 0x22145388da50baa 0x15dc127813f115a 0x23442bd8119058a) (w 0x4fe3a889d70eae 0x1c9c6d681571109 0x218c6d28117078e 0x4fc0b588ad0fa6))))) (q (q (q (q (w 0x234416285770096 0x1d2c4a7875711e6 0x314a025c1190afe 0x247414980a1013a) (w 0x16143f38d190b7e 0x5e425e86111b82 0x284c55f875302ea 0x1f043f884790b62)) (q (w 0x15dc02587ed0fee 0x1e844a7875711e6 0x15ec08c857f0e96 0x35945c2878e8097) (w 0x27f448382d10556 0x16b410582330502 0x13442818613038a 0xb143378a490b12))) (q (q (w 0x4fe3c3857719f6 0x2a820abc7ff0a5d 0x242a0b5c3cf1c1e 0x218a0b7c3cf12c6) (w 0x22b20d8c7d3022e 0x278476942038406 0xc43f4263902e 0xa4e40b88bd115a)) (q (w 0x15ec2bb822d0231 0xc0631d850e845b 0x10a421280eb0f0e 0xc0618086108617) (w 0xc0427b860d0c99 0x169461188b5074a 0x5fc082878f0cde 0xca4192813b0616)))) (q (q (q (w 0xbec0f944c38af6 0x19bc31e81f508c2 0x2f2c45a80d885f7 0x13f4281861105f6) (w 0xc2c489856f0986 0x19bc09d81050f1e 0xc940bf857b0aee 0xc0c0fb42fb8652)) (q (w 0x2a4c489830b8ade 0x1494024857b01d6 0x11860bf81050f1e 0x1243378d310615) (w 0x153c3aa44c38f1e 0x1d6441989590bae 0x11842d7863d0986 0x15dc30880b90c32))) (q (q (w 0x1e3c46183290af6 0xbec024817f020a 0x244c45a830a88c3 0x4143c784610852) (w 0xbec024817f0af6 0x2f7412e8bf085f7 0x221451484b08617 0xda41bd838105ba)) (q (w 0x1aec16b86890e56 0x2846da8db30d72 0x15dc33781170612 0x16b41158329064a) (w 0x99c4df8d9c85bb 0x1aec370872b0586 0xfb418a446190c6 0x2fdc0e887e702be)))))))) (q (q (q (q (q (q (q (w 0xb7443183f308c2 0x8ac19282c50aee 0x21341e042dd8b5a 0x71a18ac3ed0546) (w 0xc561f68315109a 0xc5618a8bf70f81 0x99c4df8c910fb1 0x1aec370872b0586)) (q (w 0xb743e980a1062a 0x2164085800b058a 0x5fc11c878f0652 0x10c22885ad0456) (w 0x15dc17d81c50092 0x16bc6d28a9a85bb 0x12f466b8150862b 0xc541808da50eea))) (q (q (w 0x19c6b783ed08f2 0x1e3c16e880d0232 0x16942d682390072 0xbec0e284510092) (w 0x5fc162857b0aee 0x2d4c4d2881682a3 0x11e4299874113ae 0x10a16ec80d1ade)) (q (w 0x23c37282fb9ca6 0x12c46f483870b02 0x1d2c59385af111e 0x14cc3a0894f0e56) (w 0x31cc0af85af08f2 0xc5459388ac862b 0x355c1ab43158b5e 0x31cc0af83151152)))) (q (q (q (w 0x6e613881b8862b 0xfcc05083610086 0x253c74f81d1039e 0x1e043ba88d111e6) (w 0x269431e8983062a 0xb7430984290cde 0x140c2d28c7302be 0x15dc2bd8617097a)) (q (w 0xfbc6948668862b 0x9e44df43f38cde 0xdd418a446193f2 0x348c639863d08c2) (w 0x140c2d285ad04b2 0x54430b86130a0a 0x12aa0a8c17f0aee 0x2c5c17982ab0972))) (q (q (w 0x6a4611827300c6 0x1eda031c945105a 0x1ebc3d887bf053a 0xc5657782dc8353) (w 0x278404b8c691aad 0xa7440344619592 0x130e4068805102e 0xbcc0d4831508c2)) (q (w 0x1b44b582d105ae 0x24ec442431588e6 0x355c372854f10ea 0x10ca230c9e10eaa) (w 0x11844068d6f19ae 0x7446ac86ba88c3 0xabc20c846105ba 0x29425c84ab0baa))))) (q (q (q (q (w 0xc5403a808f0592 0x16bc00580831846 0x16b42d282591a46 0x355c3958c908107) (w 0xc560e881570d76 0x1aec45486ab1159 0xb7405081d1062a 0x2c7a16ec9a50b5e)) (q (w 0xc5645488750362 0x5ec2a7843310f5 0x11864f080a1062a 0x35bc40b8cd70d5d) (w 0x136c23082dc89b7 0x86216ec5af134a 0x19bc0e28a5f0106 0x18c4d28619097a))) (q (q (w 0x1414309863d06ea 0x348c42c8b55088a 0x16b40bf85a504b2 0x185c21484d10a06) (w 0x15dc2bd82c502a2 0x12416e80428107 0x8ac30c84bd0106 0x1414309863d06ea)) (q (w 0x185c28185ad0b4a 0x20e2bb857b02a2 0x2d740da8d9f0129 0x2df418281c715c6) (w 0x106461a802f0216 0xa8410480490086 0x12141338275053e 0x38ec2398499093e)))) (q (q (q (w 0x19bc26d808319f2 0x8ac2d78619097a 0x18f41ba8063134a 0x2d5422285050c26) (w 0x169412c8d2310b2 0x134428185ad02fe 0xb140a886170852 0x345a017c5770af6)) (q (w 0x13dc326406382f6 0x16b4542836b0cde 0xbc28184d10656 0x18f4589408382a2) (w 0x194204ac5a70b5a 0x6d633784fd0b42 0x6d416ec3010b49 0x184404a837106d6))) (q (q (w 0x362204ac083005e 0x2e2180cd871496 0x327c11644618106 0x28241fa84db811e) (w 0x32415945058aee 0x1a42064c0b30596 0x21fc43d87e902ce 0x238c1d842b390ea)) (q (w 0x327c08c82b31b0e 0xb4413382a3038e 0x15dc162857b0192 0xb440e384da8193) (w 0x141406489c70562 0xb142bb83a505e2 0x26f449140c98486 0x21ac1598d870d82)))))) (q (q (q (q (q (w 0x7ac17442b3993e 0x2a4c159808b038e 0x15ec16285770192 0x26fa064c37b0486) (w 0x6d406482b384ea 0x13f42bb82430b42 0x22406784aa8193 0xb1465e87770166)) (q (w 0x2262bb848f0af6 0x327c37b80a10459 0xe1a067c57b0aee 0x28425989ab0eea) (w 0x10c06788f50162 0x15dc33780890092 0x34ba044c57b058a 0x23145ae891b0fb6))) (q (q (w 0x71c0288305193e 0x12402180bb0832 0x127c133829f0542 0x26fc1598473067a) (w 0x18f4044806719f2 0x111c06485a70b5e 0x2d543c7844505ba 0x3b40798461020a)) (q (w 0x304400680131d56 0x184430c80951d92 0x54401783090106 0x15ec2bb866f02fe) (w 0x185a017c859058a 0x2aa2028c4d10652 0x11e438c406784a6 0x205c456887f117a)))) (q (q (q (w 0x21ec0b7888a8107 0x269a044c8131152 0x19bc73e409585c6 0x326036848e8177) (w 0xbc416782a10831 0x33e33780490742 0x41600680130165 0x2d74021827105a9)) (q (w 0x2a1c4564151811e 0x6d605082fa82ff 0x12c20a8c08f02a2 0x285c20c42b382fe) (w 0x2bbc37242dd8cd2 0x11242c042e999ae 0x3a2a174c47905d2 0x22b443188851166))) (q (q (w 0x3baa182c2e9101a 0xc144098c951aae 0x165416b83250652 0x22d42c48d2b05e6) (w 0x34ac215857718c6 0xbc3058b010af6 0xf040af866f058a 0xcf62c4802e860b)) (q (w 0x11266ab8b530c91 0x1d2c2c185810a2a 0x1aec463817f13ae 0x35ba230c1d1105e) (w 0x2d74230880d05d2 0x11860508460893f 0x118405881ef0231 0x19bc2bb857b093e))))) (q (q (q (q (w 0xc140248043067a 0x182c58083c102be 0xc1633782c5005e 0x6c42c0854f0565) (w 0x1a34396893f1b6a 0x17046ab44618142 0x4441a088dd02fe 0xe1c721864714d2)) (q (w 0x16bc05085770cde 0xb0c11585ab0ed6 0x28423086e30efe 0x386468c44618aee) (w 0x11844068d6f19ae 0x10c228857b0aee 0xee413b82090092 0xc14133827904e2))) (q (q (w 0x183c69585850856 0x182c58083250652 0xc1633782c5005e 0x11863378bdb0095) (w 0x127e2bb8c9f074a 0x12e425588d70c91 0xd42cf820d0606 0x12450482cf0192)) (q (w 0xca42ca842b093e 0xab460583b3064a 0x182c5808577055e 0xf8c1f6866f058a) (w 0x16240178d2b060a 0x15ec3ca40c9805e 0x14940e88118855b 0x23c2d1850f0dda)))) (q (q (q (w 0xa9c50484d1059e 0x35741de820d1a36 0x327c0af82ad04e2 0x15dc34a82c507e6) (w 0x34ac0648c730af6 0x275c1c342ad805e 0x143c08881cf0d76 0x36432685af0c12)) (q (w 0x15ec2bb80b10cde 0x8ac4b484e881b3 0x18ec2c185ab0eae 0x36428a84f70c2a) (w 0x9c40248043074a 0x38241de845104ce 0x57c2bd82ad07da 0x34ac06483f318e6))) (q (q (w 0x366017833d058a 0xab631f84f70c29 0x131c2da81ef11dd 0x1ea430a8649034a) (w 0x31cc2ca82c50af6 0x2624247842b116a 0xef415182a50aee 0x19bc4c182ad07c6)) (q (w 0x16ac4678ae4854b 0xf5a181c57b0a1e 0x4642c0874b1356 0x111c2288e09193e) (w 0xa94304863d0606 0xf8c0218049055a 0x19bc06c88b51306 0xfcc2bb8c730856))))))) (q (q (q (q (q (q (w 0xcf41628d2b0192 0x28474340d9805e 0x1240218119193e 0x3645a08e090716) (w 0x15dc639815f0af6 0xb1469580c907e6 0x1bb439340c9805e 0x81c268850f0222)) (q (w 0x1ee44b586d70b46 0x2ec04782ad03e6 0x10ac2828119045a 0xbc4064857b0b2a) (w 0x15dc64f802f1a56 0xe842cf865081b3 0x3643378525019e 0x1b2a067c02f1a56))) (q (q (w 0x1e842588d1904ce 0x11e42c0874b1356 0x20346b78cd70f4e 0x1eec52387ae81b3) (w 0x21ea152c7ad0f46 0xa94775873d02f6 0x11e44f08aee854b 0xa946ab854f0dca)) (q (w 0x1e4020844a855b 0x5844bd869d0e16 0x11f423b85550a32 0x12c425985810b06) (w 0x231c34f872b0e96 0x1f4c77280970d76 0x22a445688630f6e 0xa341568891114a)))) (q (q (q (w 0x7bc0f680d90083 0x16142bb80cf0356 0xbc4127857b0192 0xbc2c4802f1a56) (w 0xbc61348d18819f 0x24fc70f8cd70b01 0xbc43b6876b11e6 0x215c0f782ac8607)) (q (w 0xc1612788051d1e 0x28415281ef05d5 0xc1418188131aae 0x7bc0204303849e) (w 0x21d4050895505d6 0xc0c454880d115a 0x1624020c24f0b0a 0x33c175c0490086))) (q (q (w 0xbc695857b0aee 0x7c411640cf8192 0x327c2bd808f020a 0x56c02541f18aee) (w 0x2ec2d1850f0a2a 0x16240f88a090f72 0x183c3058d2b0b2a 0x32419580f3005e)) (q (w 0x15dc64f80cf049e 0x34ac2bd857705d6 0x102025c0c9005e 0xb4424580430b9e) (w 0x105415182b10116 0x71c47a810503da 0x3b402583f503de 0x33c195801301ee))))) (q (q (q (q (w 0xb142bd85770cde 0x93c064802f1a56 0x1041fb8da48083 0x1060178d2b058a) (w 0x12e6d282af14e1 0x22e162802f1a56 0x175c5df893b0669 0x2ee0d480970112)) (q (w 0x2214445817b05d1 0xba445e40cf90de 0x2ec076c8ad13c2 0xb5c17984c3019e) (w 0x221449d87b68177 0xba20f6c8a910ea 0x21ea0f8c73d165e 0x1d3406781f10d2e))) (q (q (w 0x3b40f6854f0b02 0x7ac50940cf81b2 0x222a06cca9108f2 0x253c06c887b0d2e) (w 0x153c2c0874b0e9a 0x364692887481b3 0x16043a5894f04c6 0x3b61b08b6681b3)) (q (w 0x327c05d80d9019d 0x161406781eb10d6 0x104024808b0176 0x15ec0178d2b0192) (w 0x22e01785890aee 0x33e0458041167d 0x201c3e183811501 0x200c40b8cd7100a)))) (q (q (q (w 0x20ba06cc8171952 0x3020f5c9e102fe 0x1f4c44281d30702 0x30643188750362) (w 0x3040f6c54f04d5 0x3640f8c1eb0112 0x10406485850af6 0x15dc01785890116)) (q (w 0x22a42eb867a845b 0x45c2058dfb0dfe 0x1f4a131c3cf0702 0x21a2158c7d90b26) (w 0xac413188630b26 0x7b443d4263879e 0x1d143e741ed90ea 0x7b4131885d110a))) (q (q (w 0x45c3c5876c84c7 0x21fc45e87dd1a32 0x98c158c8ad10da 0x23c168826701b2) (w 0x1042c2857b045a 0xbcc2c480c90116 0xbc2bb80cf1a56 0x8b661982b0819f)) (q (w 0x16142c480a103e1 0x201c0de87c284c7 0x10c131880319ae 0x3240178577019e) (w 0x12c2bd80410116 0x22e0178d2b058a 0x203440282f11add 0x6f6162804a819f)))))) (q (q (q (q (q (w 0x201c6b783cf0b25 0x98e4068817100a 0x284174c9a90085 0x5ac0b782d7011e) (w 0x3b843de879e82df 0x2e920b7c3cf02de 0x5ec11e80bb1bde 0x3fc442888b0086)) (q (w 0xdec6f2416f82de 0xb3c65a826701c2 0x15dc11e80bb1976 0x153c4428ef50af6) (w 0x15ec2bb816f1aae 0x1614215857703da 0x23c0f5416f8b12 0x10c11e80bb05a6))) (q (q (w 0x15dc2fd816f0526 0x2ee2c483590af6 0x22417188ff03d9 0x2ec131416f8142) (w 0x2ee0de85770af6 0x1e9a0dec2f3197d 0x22a0f6c80705de 0x34ac06480410176)) (q (w 0x5bc1494041805e 0x2d72045c5fb0162 0x33c014808f0382 0xffc20586ff0f42) (w 0x198c33384a3078e 0x85c029808b1076 0x3fc2d5844708a2 0x10c1bd826104be)))) (q (q (q (w 0xddc3058327048e 0x19bc0338379061a 0x161421582c50aee 0xd64122821d0b2a) (w 0x104017833d046e 0x104337836d0af6 0x21a4001885a8053 0x33a045c80310c6)) (q (w 0x30bc37f88ab0f42 0x28ec3e140bb85c6 0xa404585850176 0x15dc2bd833d005e) (w 0x11e41a040bb8bf6 0x3144064c7cf022e 0x2ec40388851116 0xcf42bb85fb0116))) (q (q (w 0x194205dc57b0052 0x13f432840cf8b6e 0x19bc2db816f8e7e 0x10c10bccc10383) (w 0x2ee19e80410176 0x10405d82170091 0x57c74340bb867a 0x15dc08c8c9f1c6a)) (q (w 0x23c1d185b71366 0x165411981c11572 0x13f451e860b0176 0xbc33780410e7e) (w 0x91e4ce86fe842f 0x221444585931269 0x1d6c1e382470816 0xdec22383a7042e))))) (q (q (q (q (w 0x1cfc2bb808f0856 0x2ec2ca81c11572 0x10411985b71aaa 0x33a10bc02f067a) (w 0x1cbc468890106f6 0x33e4d084b30a2a 0x201c42e8d710f9d 0x222a067c0cf0966)) (q (w 0x201c42e88850192 0x3674010872e8193 0x28ec431881d10ca 0xfc42e3424785c6) (w 0x4643e180b10702 0xb8c12380b19006 0x15dc2bd80c90cde 0x10433780cf083a))) (q (q (w 0x12402180bb067a 0x33e2bd8029042e 0x19bc17180a10161 0x33c2bd8c510aee) (w 0x2ec10b80490086 0xe74014c029067a 0x33946f840b18082 0x333a05dc2f5043a)) (q (w 0x10433785b70c3e 0x377418a40cf8052 0xf1c2008d1103de 0x16ac11582530832) (w 0x192c28a84fd0c32 0x8b42db8ae9073e 0x19bc021824f043a 0x3a043d342178aee)))) (q (q (q (w 0x35bc402881703de 0x16142bb821710d6 0x10405d80430162 0x33c014857b005e) (w 0x35bc2c988168163 0x41c45640bb901a 0xf9464f8b6b0dda 0x182c0218793078e)) (q (w 0x192c28a81c10c32 0x19bc2db8ae9073e 0xa406780b1043a 0xa62bb802f0082) (w 0x35bc40b8cd704d5 0x15ec2bb8029101a 0x162401780cf0b0a 0x110c3564029805e))) (q (q (w 0xa4162866f170a 0x1efc0f787fa805f 0x278408b8a631482 0x13dc29281090fba) (w 0x205c456886d0a2a 0x15ec2bb802f13e2 0x188c01440418052 0x194c66b8cb88163)) (q (w 0x13dc1a988bb0b5e 0x1041cc866f13e2 0x33e01485770af6 0x292423081ef0549) (w 0x27c427b81090a9e 0xa402080b10732 0x175c3bd40cf819e 0x14540678a491152))))))))) (q (q (q (q (q (q (q (q (w 0x27c427b88bb0b5e 0xa42bb80410162 0x1041cb86bc8083 0x27a2020c0290162) (w 0x1af2058c02909a2 0xa431180290736 0x34e43be81b0819f 0x1bfc463894f0e4e)) (q (w 0xdec1a5840b0722 0x185425e84f70c9a 0x33c08c857b0cde 0x327c01486230162) (w 0x2922083c577005e 0xd0c326846109ee 0x188c067866f020e 0x15dc0178c9f0052))) (q (q (w 0x1fa41ee887e820f 0xc7c1c841c1937a 0x15dc08383c70382 0x188c058802f0af6) (w 0x145454740b18052 0x45c2038a41097a 0x22143e787eb111e 0xbc058862310ba)) (q (w 0x15dc33780cf0232 0x334a017c0410052 0x140c2d640b18c4e 0x41e2c48a49019f) (w 0x7c2067c0cf0c21 0xd2408380cf0b0a 0x10415a80490142 0xa401780b1063e)))) (q (q (q (w 0x15dc2bd866f058a 0x22c51d80c8819f 0x90c0058285137e 0xad40508049019e) (w 0x88c10f85770bf6 0xa418f857b0082 0x184425e84328117 0x161406080890a9e)) (q (w 0x22b2044c1f103d6 0x12ac60d40c18182 0x48441680d30bd6 0x15dc156807b038e) (w 0xbc05882270446 0xd1c18f866f058a 0x1e1c19083450686 0x22c02180290692))) (q (q (w 0x25841b4407b8af6 0x6c445688750702 0x32643188850fa6 0x1ec10d823f0eed) (w 0x15dc044808f0192 0x19bc162802f0162 0x1e1c190831f0612 0x1040458043027e)) (q (w 0x1af401483490af6 0x32601483430692 0x15dc044807b0e49 0x19bc162802f0162) (w 0x4fc064822b063e 0x15ec020808b0086 0xd2435e80290692 0x1c2203dc0290686))))) (q (q (q (q (w 0x3042d783810572 0x221435e864b0fa6 0x15dc064807b10c6 0xb1401780b10082) (w 0xd0c18f83490cde 0x1a8406c407b8052 0xc7c1a1807b0d7a 0x15ec02085770692)) (q (w 0xb14014802f0162 0xf3c05d407b8cde 0x204a044c817100a 0x161425e8a5d0d42) (w 0xef41338bef0212 0x201c66b808907d2 0x6c45c74089901a 0x22e08484bd06ae))) (q (q (w 0x16243c98afb0e11 0x356205dc5af111e 0x73c70086bb0caa 0x218c44281b10fa6) (w 0x88c04580bb0a9e 0xdec5f783bf02be 0x19242d7864d0736 0x42470484f70c46)) (q (w 0x2241f483bf17de 0x19bc16280b100f6 0x15ec0148041005e 0x1af43e9408b8aee) (w 0x2d9c6d6837b0c46 0x22144568875079e 0x19bc16280b110c6 0x15dc0148041005e)))) (q (q (q (w 0x11e440040bb8116 0x12f45448ed90a5a 0x1ec04486130c2a 0xbc33782c50162) (w 0x15dc2bd80290082 0x30601486230116 0x30606089430175 0x275c2c484f70891)) (q (w 0x188c38286130c2a 0x30403d88ad0176 0xb14014802f0162 0xac205dc5770cde) (w 0xe6c2cf804313fe 0x1934324808f0142 0x162425e84f70106 0x188c30986150b0a))) (q (q (w 0x22c06080bb0a9e 0x15ec02085770112 0xb14014802f0162 0x11aa017c07b0cde) (w 0xa4017866f09ee 0xa6014802f157a 0xbe2e589c70ba5 0x1060cd8197104d)) (q (w 0x1bc2e785e31789 0x173a03dc4870a8a 0x12042f1870d16de 0x33ca03dc56300f6) (w 0x20e33982f90732 0x2262c48ab1005d 0xbc3118ab71895 0x22e7528756805f)))))) (q (q (q (q (q (w 0x1a02058c28113c5 0x93432e81690532 0x196205dc40d0816 0x3064b8876715fa) (w 0x160c51c845b1b91 0x1bfc17182bf0b02 0xf3c6d58707127e 0x17414786cc8193)) (q (w 0x2f82067c3ad0756 0xe42069c12b072a 0x1b436240d9919e 0x59c6cc87e8820f) (w 0x6d208ccd8710ea 0x187c51e413f811e 0x23c050856c836b 0x7c611e804283d7))) (q (q (w 0x85e3e983811109 0x17e2116cae10099 0x90e22d845d11ee 0x6d46dc834b0719) (w 0x6d63398da51302 0xa4263851f0a19 0x97e4a080e2848f 0x9a41b142638afe)) (q (w 0xa3e49f8acc84d7 0x197a149c63110b9 0x181468c429984f2 0x11e44d787670a5a) (w 0x223c161854f0dbe 0x10c14c888b149e 0x16342f8822b0596 0x2224133806b0412)))) (q (q (q (w 0xa4c4f3808f1106 0x15ec0ee85270bf6 0x11e42a78ee88527 0x1d92152c88b110a) (w 0x29f42a483c7118a 0x1ac444782a503d2 0x1b44458889043a 0x31b40218035104e)) (q (w 0x1b9c74e80a70f62 0xf141b58d6a855b 0xab4158c1371112 0x223c1c9871a855b) (w 0x22244f382a5104e 0x1ec463680430af6 0xe540fd42a5814e 0x29c1528393059a))) (q (q (w 0x222415684d706ee 0xa9609b874f0dce 0x173c528806d104d 0xf0416682af1936) (w 0xab64448d2d04f2 0xab409b839306ed 0x29c1bb83790af6 0xab6373813709ae)) (q (w 0x1b44ef83931a59 0x279c14988270782 0xde41bb82ad110a 0x15ec373888909ae) (w 0xab609b874f111a 0x1b415889dd1529 0xac615686e700d6 0x163419182990789))))) (q (q (q (q (w 0xab401a82b1104e 0x71a14cc6e71112 0x1394085844f0aca 0x2cd4680815b1936) (w 0xa8c05388271622 0x2b9c19183170766 0xa4c4428c970f32 0x223414c82a500d6)) (q (w 0x222409b86e70e9e 0x6d2085c57b1106 0x13046f1415b8096 0x16c4296802700ae) (w 0x26ac4a78c91095e 0x28c42e9405788f2 0x19042d241b58b96 0x2d3c23d84448527))) (q (q (w 0xa8e3378bc08533 0x2052152c8c51439 0x98469642ad8c86 0xac62cb837706f2) (w 0xae65b388c91199 0x2632162c00d19dd 0xbae207840b05ae 0x318a17ac2e3152d)) (q (w 0xf1c0e0804305ae 0xc0e2058901081e 0x23141e083c7134d 0x2664051806b0086) (w 0x77404780350e92 0x8ac33b87eb0cde 0xc140eb89d4860b 0x7420ebc07f102a)))) (q (q (q (w 0x1d5c4798c1f1072 0x9043a480b70b02 0x75c3ef807f102a 0x269a182c15f0ce6) (w 0xb8c1e083c70142 0x35ac3a4804304ee 0x1fac3fa8241183e 0x2054182807f0456)) (q (w 0x19dc19181d70fbe 0xf1413e84f483af 0x262440a86770fd6 0x2dc5c7427783ae) (w 0x19cc13b815f1d2e 0x9de0eb83750222 0xe413b858d0e91 0x75e40a81d706ea))) (q (q (w 0x35a46e1851504c5 0x19dc3f581c10fde 0x19bc674867303ae 0x98e5cc8aad0ce6) (w 0x10c11d812114f1 0x1bfc2068dab05ae 0xddc18483ad0de2 0x1fac0e087ef06ea)) (q (w 0x19cc0eb87e90cee 0x10a13bc15f04c6 0x36ac16b81218242 0x4dc3ef4305881a) (w 0xc1437f88c7039e 0x19dc3f581c10e92 0x57c131867303ae 0x33c218ac2770222))))))) (q (q (q (q (q (q (w 0x75c13b83150266 0xc56056804284ef 0xd41778749134e 0x7743d2822b011e) (w 0x70409281e506ee 0x9dc131867303ae 0xd633786770fd6 0x98c3a480a30dcd)) (q (w 0x34044c2433584ee 0xcd40fd433d8cde 0x19dc13b8035067a 0x1fdc62087f0806b) (w 0x1e94177893b053a 0x1fac33987fb0cde 0x32402143358cee 0x1ac19a80a5067b))) (q (q (w 0x1fb43f087f300da 0x19dc3f586730ff6 0x2c646f58042866b 0x1fdc3f88c9f0872) (w 0x12a403e85cf13ea 0x19cc0e087fb00ea 0x1fac01a87df066a 0x1fa413b866f0cee)) (q (w 0xc24492407583ae 0x7043f78d0f01c6 0x1fa433b87eb0ce6 0x1d419e826703ae) (w 0x1fec3f687e10fe6 0x1fac01a87df0ce6 0x1d60eb87e90cee 0x1fb43f087f30191)))) (q (q (q (w 0x75c3f486730ff6 0xd43ef86770fd6 0xcd403a80731d9e 0x1fa413b80350fbe) (w 0xa3c2a2407583ae 0x1fdc3f88707090e 0xbbc49d8b191542 0x7043fd80750f4a)) (q (w 0x9dc0eb87e90ce6 0x1f7c33786770fd6 0x8ec6ba4075806a 0x1d43a480c90086) (w 0x1fa413180350fbe 0x1fb43f087f303ae 0x19dc3f586730ff6 0x111c14b8042806b))) (q (q (w 0x12c425780c9011e 0x1fc42a4854508e6 0x1f843f9829d0b02 0x1bfc4d5866f0fda) (w 0x1fec5508707127e 0x33c433b87eb0ce6 0x203ac1c9074e 0x286464f8ce9099a)) (q (w 0x19bc67880750fee 0xf3c1d380350fce 0x2a8438089710392 0x19dc3f586730ff6) (w 0x26c22a8de080eb 0x12c4257809d0b06 0x1fcc2a48bb308e6 0x1fec33787ed0fc2))))) (q (q (q (q (w 0x26ac2c080d70ce6 0x2a84383893f0dfe 0x19cc3fd86770fd6 0x5ac18787f880fb) (w 0x1d2403e87f10232 0x2a8437f86f100ea 0xf3c1d380350fce 0x19dc3f586730ff6)) (q (w 0xd8439340758392 0x24dc38086b716ce 0x1f9c3f886310ff2 0x1fec1e783a7006a) (w 0x1f633b87eb0ce6 0x1f0409185251b89 0xf3c01a87e71c02 0x19dc3f586730ff6))) (q (q (w 0x354c32740c980fa 0x290c2ba84ed09e6 0x134c064815f0a86 0x32603e86730cde) (w 0xd43f381c90001 0x1b5c3a440c98192 0xbbc02187a50192 0x1fac03a82d705c6)) (q (w 0x57c0d940758cee 0x102c37f86f1075e 0x1d240f287c10702 0x2ac16882670dae) (w 0xb8c17780430f4a 0xd43f3866f05ae 0x1fac33987fb079e 0x32603a87df0cee)))) (q (q (q (w 0x1fe426883211585 0x301a06bc7e70c62 0x15244848bb316ee 0x19bc6ef85810fe2) (w 0x1c1c49f86ff1356 0x1fac33987fb1542 0x111c151416b8cee 0x6ce2c184af0a2a)) (q (w 0x327c31883550ff1 0x24fc2c185810a2a 0x19cc3fd8aa10e0e 0x5ac3a486770fd6) (w 0x1f9c03a87df0192 0x3ec5c94075806a 0x23c02182e31872 0x275409781dd05fa))) (q (q (w 0x19bc33b87eb001a 0x5742348c448193 0x2d0c6e180ef1c6a 0x19dc33985250a22) (w 0x47c33781e5001a 0x1d43f489d50192 0x244c71a40c9801a 0x19cc3f7800101ae)) (q (w 0x3be00687e70cee 0x32403a87e9006a 0x185431b850c823f 0x3dc07880f90002) (w 0x1f9c33780c9023e 0x28845e14001806a 0x114433784cd1182 0x28845e18a8c8193)))))) (q (q (q (q (q (w 0x1e6208fc4510cde 0xa4c48888d50c1e 0x1a9c3fb415d8c82 0x25242d58c770b5e) (w 0x1fec33781a502ba 0x19cc0648c9f08a2 0x5720b5c749023e 0x5ac3cd85151a4e)) (q (w 0x1fc464f811f097a 0x18c43fc84510192 0x3263a487e70ce6 0xd403a87e90002) (w 0x299c5ab852c8003 0x120c5e288c080eb 0x1fc464f8074823f 0x12c42238027023e))) (q (q (w 0x1fd44d5894f095e 0x1fec3f687e10fde 0x9e23987f900a6 0x19bc64f84cd19d1) (w 0x9c3a580758b02 0x1fe4000867300e2 0x47e01a87e70c62 0x10c3f482d719c5)) (q (w 0xe046178b67081e 0x19cc3fd81e50f82 0x1f9c2c0875711a2 0x19dc3f58001006a) (w 0xb5c17b88b282bb 0xc1450d416b939a 0x5ac0e087e900fa 0x5743ef8a3b0086)))) (q (q (q (w 0x1fe4339866f0fea 0x1d5c468811f0c62 0x401a87e70b02 0x1fda000c6770fd6) (w 0x1d8c4a585d511e2 0x1d444eb80010f4a 0x1fe433987fb0b02 0xd43f3811f0c62)) (q (w 0x327a000c6770fd6 0x47c000854911d6 0x1f9c33986310ff2 0xb8c2b64001806a) (w 0x27343d2403585ae 0xb5c17780430fd2 0x1fec207890116ce 0xdec33b87eb0ce6))) (q (q (w 0x47e4a1807d8002 0x2dd40aec9430605 0xe240ebc39302d7 0x19dc3f586730fde) (w 0x57211dc00106f6 0x19dc3f586730fde 0x2ae20aec00106f6 0x2dd41d182551d26)) (q (w 0x98e00086770fea 0x27b413bc1950191 0x411d815d04c6 0x35c064415d823e) (w 0x1e9206bc0010712 0x45c12d82310882 0x19dc3f587e7074a 0x8ee3e0800106f6))))) (q (q (q (q (w 0x1fac33987ef03ad 0x75e000837b0cee 0x75c11d83a302d5 0xdec3f586730fde) (w 0x1f7c33b80d70002 0x1fda0aec11f02ba 0xf1c4ef89711432 0x1fbc1818d810e02)) (q (w 0xdec3f586730ff6 0x5743a486770002 0x18c43f3416b823e 0x2dd465383930ff2) (w 0x5743a4816b0806 0x18e433b867301ae 0x3a2206bc11f0002 0x19dc3f5800106f6))) (q (q (w 0x102a06bc0d70086 0x704000837b1286 0x19cc06b86770fd6 0xc3c47587f881af) (w 0x75447487e7023f 0x1bfc37883ad0612 0x7a40e087e90816 0x41bd86770fd6)) (q (w 0x2ecc3a4854502be 0x35c2a48673193e 0x4fc0e8415d8cde 0x3c18186ff118e) (w 0x1fbc3fa83890726 0x41bd86770fd6 0x68c3ef874902be 0x327c2a28bb302ba)))) (q (q (q (w 0x35c2a4866f0ce6 0x2ecc0ae81a30192 0x19bc3398c9f0a8a 0x47209fc0d70a92) (w 0x1a143548161023e 0x160c01180df0012 0x24fc0e881cf075a 0x1bfc38388c70de2)) (q (w 0x1f7c0e087e900fa 0x1fcc029819b0342 0x19dc3f587ed0fc2 0x15140af87fb0aae) (w 0x15243378673193e 0x17543f1400981ae 0x1fa41d782670b9e 0x327c2a2815f0382))) (q (q (w 0x1bc433780d70a92 0x275c4a587f70dfe 0xdec177840f0e0a 0x1fec33b87eb0002) (w 0x2409f87a50ce6 0x7a440d87de8047 0x103c37f88c70046 0x2409f87a505de)) (q (w 0x152464f854502be 0x1fac339866f01ae 0x26000837b0cee 0x394c55c825516e9) (w 0x1a5429e8a8c8047 0x2400086450cde 0x1fc464f852a81af 0x1fec06b8749033e)))))))) (q (q (q (q (q (w 0x2403884730ce6 0x284011804281af 0x2bbc41787a5011e 0x1f7c00484730fea) (w 0x8e00080d713da 0x1f9c0648631004d 0x19bc0ee807f01e6 0x2ddc0ce80090ce6)) (q (w 0x299c3f8819d1c6a 0x1fec37f89ab129e 0x2423986770ce6 0xc0c1318042804f) (w 0x19cc3f780271202 0x41bd86770fd6 0x1c413b40278046 0x8c01389ed0712))) (q (q (w 0x321a011c0090002 0x57c4f68263015e 0x6ca013c0010046 0x1bfc38389ab127e) (w 0x1d2401380431202 0x41bd86770fd6 0x370a013c00908e6 0x27b43398e350c8a)) (q (w 0x19dc000802302be 0x100c03f8a7e8193 0x1cc03683c103ba 0x2433780c9004e) (w 0x57c4f686731c6a 0x9e33b80010046 0x9c3ef88ab0fcd 0x100c643804305c6)))) (q (q (q (w 0x1b44f680730782 0x4004802302be 0x1cd433986770fd6 0x1fe01380010cee) (w 0x1bfc4d581510961 0xe4c1b58b750606 0x11cc1bd87eb0fde 0x27b43398e350012)) (q (w 0x19dc000802302be 0xcb2064c0270fbe 0x1c1c49f8dc300ea 0x27b43398e350c8a) (w 0x19dc000802302be 0x3bc3a440d78192 0x10c5ba87a50462 0x240418182d705de))) (q (q (w 0x1fc06480d7081e 0x8c0af89ed004e 0x19dc3f586730fde 0x1fe2011c00106f6) (w 0xc3c29c853d173e 0x18e4337815f034e 0x1fac0e080090002 0x19cc01187e90cee)) (q (w 0x1c1c49f8074804f 0x8c33981c10816 0x41bd86770fd6 0x19bc4e9893c80eb) (w 0x1fc013807480ff 0x191431c86310ff2 0x70420586ff0de2 0x19dc3f580230ce6))))) (q (q (q (w 0x9e3f3800106f6 0x111c4a48b8317f1 0x191433787ef095e 0xe4c5ba800908e6) (w 0x102c37f89ab0712 0x704000837b004e 0x19cc33b87eb0046 0x155422a8b3c8003)) (q (w 0x160425785830aae 0x1bfc38389ab127e 0x24239800100fa 0x1fb43f986730ff6) (w 0x2610f8a248003 0x1732011cb3b1201 0x67460c40279c46 0x1d66028b05032e))) (q (w 0x1f661185071821 0x7c03fc0290ce1 0x19c431b8a488193 0x17e412582c081af) (w 0xdf85ca 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17248256028),(1,34458333872108710631170079),(3,3874194599633979097127),(4,105565264421008),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(15,1982578),(16,8782530966338704686193726175043598),(17,48382874157103),(18,91284746309640615218200616),(19,1135036313881780394),(20,1990879),(22,127242025229758921382625287),(23,9445827469656525979816),(26,93468018352177),(29,1094484123408851079),(32,8080538682834816122944),(33,1425454),(34,3948013091778749390862),(35,1581215),(36,14966702233),(37,139104530170029),(38,16309264602),(39,292766963208470545),(40,133605830910099),(43,1022573233015055640627622985762),(44,747805852612901954708832616486),(45,12323911287395169435718),(49,12765628834200420835359),(51,100617193595030),(58,8966144560946620915862),(59,130872972157190267312922638),(61,344404806021305008135420651728900122427566),(62,601707170264511586369126154374),(63,2097395),(65,1139516820744954001),(66,8929061901823307538601),(68,9445827469655854891188),(69,194068164870191),(70,4612167953617376223246),(72,141299459285046),(73,7158178969948368552070),(74,292766964282343438),(83,824246152782291087),(88,71031476240308272547283083),(90,549697971582620330679600234630),(91,1135009920837574749),(92,139104530219218),(93,7870515857365382719099762832277538),(94,1860114192674447374),(95,133606435012778),(96,126035128898816856807784508),(99,73148572375853143183253654),(100,2097266),(102,1135036313881763979),(103,52174349017582079009859655311515041832),(105,1049460773465022617),(107,1094503916967239890),(108,65893393987040002270527639),(109,292764765259120671),(111,111234458420405627988877326),(112,58639654561377445085495434),(113,1441258545667907644),(114,73450656103665879947215002),(115,15369420974),(116,127242468005662085500534803),(117,1900739),(118,11806479192865622122519),(122,8634076146022420242579),(127,122607827943471),(129,61057653792546199668441134),(130,86871284777103),(131,121510666264719),(132,133604757168309),(133,7084391998050771615808),(134,1504324335828131854),(140,8043618172539943247899),(144,96767426256942),(148,122060287451271),(161,1135012667535532079),(163,123615100291544634567647238),(164,3874140545991747928098),(165,9445737369073656053911),(166,9335147001365508333762),(167,50180385222982426264936842372453842978),(169,77380550618754950318416011),(170,139102717911193),(171,3394610782210705539086),(173,139104530170072),(176,15052993573043099418649),(177,9335151500558296686639),(180,14020966716625669070901),(183,9445777923460736344233),(185,117570471193471488694116358),(190,73450582469827917707165878),(191,1135035763588563019),(192,1004402778501988382),(212,76170370280931168071581712),(214,55314813283370765346365466),(215,1441220604597755933),(216,8043600154838469697559),(218,8670987639213171007502),(220,96721223748140282478600248),(221,1058467422225785007),(222,1058442131310518411),(224,1135009371148263485),(225,91280762281304401788657706),(226,15168036999),(230,59379802447919),(236,12282282137),(237,85222285762590),(241,8670992132375961755799),(243,12323713192791694893070),(245,96768432005135),(246,864777999537807390),(248,12282290222),(254,80273610948643),(257,856730678146176969954925969500),(258,23757471843),(259,873790146729820294),(260,873792345753075846),(261,873796743799586950),(262,124804368777350),(266,14905419600110310195234),(267,8043645190834743615543),(268,873793445264703622),(269,873797843311214726),(276,8412526041763293757582),(278,133605495488666),(282,68915671629080378624761991),(289,400860502231752718),(291,133604958216342),(292,1558314196654506058),(293,197919140020263),(295,1581239),(303,1589877333371134012),(309,37782879758955350617096239),(310,10994736874783114616842),(311,10994736881380184383498),(322,837765199746654346),(323,101167352160403),(324,1053944578930204810),(325,1053944579064422538),(329,141302412550342),(330,58830046847002),(332,8966176091094164013250),(334,562999985562935344),(338,13577668408551911809071),(342,1157553209889710246),(344,8597025012095827361942),(345,12323560077001569042446),(348,37782289463144991978414102),(350,1360122824748253222),(351,124836680609126723541549087),(354,8929061901823173116039),(358,68916852234211894783967389),(364,981863889644150799),(366,111230621277043288320737464),(372,100617126264878),(373,96722773211589328304087096),(376,13355924648408021164079),(378,57180510756911),(381,842268247806033966),(384,65892212823396703455666190),(389,124256559382697),(390,1094477526070509718),(393,58829979475997),(394,87420772114478),(405,837769598330101906),(406,1089971177462849682),(407,1089973376486105234),(409,981871590654828571),(412,562998336295469085),(413,122407096840658888262115334),(415,1058456975657246874),(416,40684010782734),(423,7383589410300383460056998363914283),(426,133605361385607),(427,50583642456090),(430,563000535318659101),(433,37781330205429361757511722),(435,58639802157850232190361751),(439,77379812762522044486721710),(454,9335147001362890719400),(455,97318390079534),(468,109411771653769707727052827),(474,1062978719843836079),(477,842273747041968275),(484,102815746965565),(489,102266997989527),(491,183623139844127),(496,125909249482927),(516,24763744270),(520,481935189988294670),(521,77380587377135108715020456),(536,139104530292918),(539,8965964399369407094918),(549,179225227747334),(556,1441187618846318617),(561,76170997623361410262450315),(563,824254950485975175),(566,563008783400558609),(567,133606300934345),(568,842269349196906635),(575,12175328519691929477130),(580,563008783467946031),(582,8634076146023963771018),(586,4766930814040091064588401508540555),(603,4612167957469693468701),(604,1712272),(605,1089973376754573481),(607,1094498968963309715),(612,7017998479299053705291418459914246),(613,122058005798966),(618,1089990970819895442),(619,842273746773524627),(620,7084373966059203543104),(622,129204093018158),(624,16309379273),(625,562998336295403549),(628,11142698198513597366310),(629,1139533315029967005),(653,23623065677),(666,129207784546474),(667,122059885166615),(669,1288059733152096281),(684,1094496769336090802),(686,2515266406971510306941989988876316),(692,9335079443521531822237),(695,8412557569709195894923),(696,138553297944732),(697,3023201),(702,2957581),(707,100617260703894),(709,16242262243),(710,102816686727315),(713,68726658129980),(728,1558304301117038618),(729,197919140020264),(732,481935189988319246),(736,1630371791766306858),(744,6862900443330613035034),(752,307042076882487431396084695084),(755,1058458625931436205),(757,138554371817644),(758,1139544312092524721),(759,138554371571884),(769,940939013525403965817992208413),(782,28991602702),(786,9445872510051517423829),(790,9445872505652396794013),(791,1558314197728321562),(793,26106282038),(816,202317387866183),(821,1012654900665982928595003195398),(822,633901773675279393490155708573),(828,14351864145614343323654),(831,1022417731935420554),(832,14315123789751604543522),(833,14942159955973048975366),(834,15089733908562725388294),(835,15089887040847405711394),(837,3023169),(838,3514655),(839,3547451),(840,4612208494814209728538),(841,124258102993071),(844,1153049061311840407),(845,12215115830),(849,3547409),(850,623979815212848661163731550350),(851,68726658236508),(854,139102986633397),(858,3023135),(863,238054401105934),(864,76170960693838416429187131),(865,14499591248083033849922),(867,26307608630),(868,27381350454),(870,262473513392659557448776220682),(872,3350823),(873,3186987),(874,3219755),(875,96768768483463),(877,15570690183),(878,2398346971951317467174),(880,3481903),(882,1135026962529230864),(883,100615985512590),(884,6973711533059362496566),(885,8929070911222122463402),(886,2351196),(890,37782326473739374294351901),(892,2515266397298923014271456770277404),(893,3350845),(894,80273610948675),(897,7084247865269100265536),(900,57178967179312),(901,3187015),(902,1139540462862344380),(903,3219811),(904,68916963058805820916039834),(905,3219787),(906,14942313105852063088706),(907,15052993570294320398402),(910,80273610948709),(912,711649014735487006),(913,3187019),(917,3481935),(918,3514703),(920,139102717927605),(923,873798944836411561),(924,30226429389155004641198104),(925,8191340772507713200275),(927,13288988841),(929,707150362641645626),(931,1139539913509396685),(932,702641815480746012),(935,1094477526070411414),(937,414381199403401290),(940,1053922586415644778),(941,73449401725068867697614982),(945,202317387800593),(947,3416427),(948,107214666096791),(951,1058442131310518414),(953,125903880405126),(955,8633913992245169733770),(957,7248609368),(961,8670987639222433071242),(962,7158142938951252525190),(964,7158165463546727645322),(966,12282380441),(967,1026919683100868776),(968,1441187618846343197),(971,1630371791766306907),(972,8633918497494601515146),(973,14496817287),(974,8929075414271926919334),(976,3383659),(981,76473192193793466381697218),(995,810742502202212376),(996,134155989614649),(1003,1153060609204125869),(1009,59377990467632),(1010,7248478256),(1034,102816686727334),(1036,68916963058801972490772634),(1039,819735405792378934),(1041,837749804301860922),(1043,864771402066083904),(1045,133605831188693),(1047,40684010815502),(1049,981864992377716826),(1050,333304857412976654),(1051,1292583126337929242),(1052,11677196303),(1054,563008783400697870),(1055,123617277192009961460531234),(1057,1135006073687965820),(1059,15089887047994768236578),(1063,8191340764260302307484),(1064,13577902622674798444652),(1065,1026942225639629000),(1066,1094496769738727571),(1068,16309305557),(1086,73449401720561968193028230),(1102,1153055660260917447),(1103,15975173132048042156074),(1114,873804443132747949),(1119,183630187282601),(1120,133605361385670),(1122,105562780344367),(1123,3383583),(1125,120407194755214),(1126,1288079525166702614),(1128,3547457),(1129,157784281120816),(1130,133606435258566),(1131,1026940025743884441),(1132,3383599),(1133,194065882890262),(1134,50580689248278),(1135,48381665992726),(1136,48380592209934),(1138,1089987120515678387),(1139,48380592209942),(1141,133605428519114),(1142,22482321456),(1145,3547423),(1148,1058448728514674830),(1149,9335142475223409205418),(1150,1094477526137757846),(1151,4612167936026331176974),(1152,175926222979119),(1153,1734183115005848895502),(1154,1558295503815794717),(1155,133606502391978),(1157,1288079525166702606),(1158,11142315338119512449038),(1159,129203220398110),(1160,127556637810823),(1161,8965991420966902775942),(1162,17181663391),(1163,950361788171845811),(1164,8966117539350199099539),(1167,157232243326993),(1168,1153060609203740843),(1171,4611978784842518511658),(1172,292764765259087886),(1173,1771099121151404851214),(1174,127558516924591),(1175,1153043562747060377),(1176,111223832010440666041876514),(1177,139103925928117),(1180,3121244),(1181,563008781655957521),(1183,3514721),(1184,2892097),(1185,2629724),(1187,2744623),(1188,999917877820973194),(1189,1657393389530259473),(1190,2097371),(1191,3383643),(1192,2892123),(1193,3416379),(1195,4612167954171158822938),(1196,1134987379708313724),(1197,100617126535338),(1199,122060556427459),(1202,140754468774108),(1203,1094477526070542490),(1204,3547439),(1206,100617260753046),(1207,9335079443522806939842),(1208,3416445),(1209,1414234198319259674),(1210,16980361409),(1211,16980336833),(1212,100617260572822),(1213,14315123807345938333762),(1214,140754468774076),(1215,480377561656164984347566645382),(1219,16309330098),(1220,103366643826827),(1221,1094477526070452363),(1223,120411020255379),(1224,8191178609932020826246),(1225,842260551895662682),(1226,1058448728581857446),(1227,8191142586083341156491),(1229,14899765398),(1231,68915745429563624255717533),(1232,5906153486),(1233,14564253710),(1235,2398346971951317434382),(1236,100617126535310),(1237,3383631),(1238,2892111),(1239,3416411),(1240,133606435078322),(1241,139104530268376),(1242,2744607),(1243,91282533294879697443012622),(1244,127556637876399),(1245,100617059385486),(1246,1134992872366907451),(1248,851282596369686674),(1249,1597606),(1250,2398328957551734079502),(1251,130304208887976),(1252,8966117539348588322966),(1253,16309330130),(1254,842269899086766219),(1255,118760544657558),(1256,549711876443407409131537268882),(1258,842260551895662620),(1259,3481969),(1260,157792602693688),(1261,999917876344643719),(1266,9335056922773676286121),(1269,4612208495362153349176),(1271,133605159592083),(1272,133605159870645),(1273,120960977428627),(1275,990912328639144095),(1276,129207784136843),(1277,1711498158918238268),(1278,129207784038539),(1279,96218408665131),(1280,981883686357368922),(1281,202864257859632),(1282,986388934379659398),(1283,1094477526137757871),(1285,96218677321870),(1286,67101840096722676924661899),(1287,13355929156955450859567),(1288,1153060607592603709),(1290,139102717935797),(1292,1711436585058926652),(1294,202318528995376),(1295,7084252354570109820987),(1296,122059884912775),(1297,8412715218238961189014),(1299,7084401006900703273116),(1300,8965982406065160544320),(1301,59377990467631),(1302,770156221432193038),(1303,96725207816957757546119208),(1305,2072795),(1306,414379548592275504),(1307,1094496769940324502),(1308,563007132388515888),(1309,35737819275295),(1310,140753864687785),(1311,1058448728514699406),(1313,999919527894032538),(1314,1094498968359362743),(1317,1292566082363932698),(1320,122060287369351),(1322,1058448728514699409),(1323,1630371791766306890),(1324,563008781655957551),(1325,12765628834750780399645),(1328,134702725243050),(1329,48380592209937),(1330,1288061931101593622),(1331,1558314196654440474),(1333,414381199403401242),(1334,139102986395829),(1335,1099011914909311159),(1336,139104530301148),(1337,5906186310),(1338,8966117539901095518355),(1339,1089990971155439762),(1340,7158165463545855164550),(1341,140751985254553),(1345,1818817),(1349,102816485294234),(1350,122060287918215),(1356,91268995096625),(1358,109413756493959),(1359,9445868005901865517236),(1360,1441220604597854256),(1361,8966144560948903051468),(1362,10588723865274370416666),(1363,7248609372),(1365,129758143275051),(1366,116010826260627),(1367,2072798),(1368,140752656728233),(1369,124257230577833),(1370,15168102569),(1371,133605830877365),(1373,1657393389530259503),(1376,28522151984),(1378,133605360869511),(1379,6174621710),(1381,8191340772507713495179),(1382,2883805),(1383,601709588411321238805166506118),(1384,1153060607593250997),(1385,9335110969817562456221),(1386,1504321033469116566),(1387,4612167954169413885981),(1388,4612203982417885093917),(1389,1134986279256596529),(1390,93469629595694),(1391,333304858486759446),(1392,133605361270938),(1396,14497095849),(1397,2097311),(1399,40684010815505),(1400,1094475876803010707),(1401,1139540462862344379),(1402,124259780575383),(1403,842273747780214938),(1404,122059884773511),(1407,138554707026089),(1409,4612208486017445355549),(1411,2398346976348290105366),(1412,819754099772031030),(1413,9445872510600199233693),(1414,1135036313882042570),(1415,96218407903247),(1418,1022612225890252600466699935773),(1419,7158129430352400441490),(1421,15168118953),(1422,1058442681065398287),(1424,409875950105747485),(1425,6774587281134452704859812604198978),(1426,1878069771875745852),(1427,202318528995432),(1428,549711573584655091987544514618),(1429,96768768458887),(1430,139103791669429),(1433,12765709898993713274909),(1435,486445938723192879),(1436,3514456),(1437,2629720),(1442,6973711533054328791094),(1443,2744641),(1444,1711436585663029340),(1445,122060286877767),(1446,1058449279075868826),(1448,1558361475721682970),(1449,202325776900203),(1450,1851593),(1452,119310502117542),(1453,139104530219221),(1454,86871082655759),(1455,101167352062102),(1456,9003105598140916899991),(1457,124806851911818),(1458,122059885043847),(1459,1441220604597854264),(1460,3874140543242431954978),(1461,563013731270459452),(1462,414357557151580174),(1464,8670969634721742708875),(1465,8670969634721742938251),(1468,213859844022278),(1469,6752310067928769839134),(1471,238054401105946),(1472,85218056986646),(1473,873798944634888330),(1475,193522435817501),(1476,127556637876270),(1477,122060287426695),(1478,8929066404872709161106),(1479,50579615465494),(1480,6174621766),(1481,141301338259470),(1482,846779546028187787),(1483,1058448728716075162),(1485,15571107911),(1486,1657508296481177614),(1488,1711471770639171676),(1491,864778550166159376),(1492,202318528970829),(1496,1094477526137757862),(1497,999920078253801619),(1499,8412710713539151020189),(1500,114857398425086569049038908),(1506,125358889861314),(1508,68726724976669),(1509,1044959370579132584),(1510,140753864302745),(1511,8929061901822569136274),(1512,1089973376687267975),(1513,2883801),(1514,122060287697031),(1515,14899814550),(1516,940931153368163991241764642875),(1522,8929070911221921120426),(1523,5906186254),(1524,71334740848004539675189388),(1525,1094478076094660755),(1526,601707171482019217629267410998),(1527,133605830910133),(1528,96768768688297),(1529,7121294495598012334134),(1531,1288079523287638030),(1534,626466576841461225469494444186),(1535,1360178899908419598),(1536,48383478063135),(1537,468400752680026126),(1538,1094500068474699926),(1541,9298023808193931911324),(1543,873796744135131270),(1544,8966135548799832473746),(1545,133605831172274),(1546,133605831172277),(1548,8966135553747634798738),(1550,8929066404873044705419),(1551,101167352111254),(1552,7158124910807975280774),(1553,1017922379652120710),(1554,138554371711148),(1556,127558315458711),(1557,77380587606835734288760988),(1560,9298217483319410770074),(1561,9298212957725321977899),(1562,15167774855),(1563,122060287844502),(1565,1139516820946280621),(1566,1139531115805270173),(1573,9445831977654804037814),(1574,100617260753031),(1575,202864257859631),(1576,864777994169081871),(1582,8412526042313250930856),(1585,7158183480145401471149),(1586,465521978694990563564387024926),(1587,810742502202261534),(1589,864790096045736000),(1590,7084337941660231131200),(1591,981890279064297536),(1592,7084391984856363483200),(1594,8191340768108727459987),(1595,133606434980006),(1596,133606435258534),(1597,102816753819818),(1598,101716571013289),(1599,15167963207),(1605,6980075568),(1607,183625623232582),(1608,183625623232526),(1612,8191178614879823151238),(1614,986391685037899935),(1615,138553096110173),(1616,139104530301116),(1617,8670987648018593210506),(1618,1058470170803527855),(1619,1099011912359174291),(1620,1053929182612791326),(1622,124256626532487),(1623,6457072074813548388382),(1624,96768768532615),(1627,8670969634721742692491),(1629,96768768655499),(1630,130303873360038),(1632,1053944579802652841),(1633,1139516821147615401),(1635,139104060137653),(1636,100066162270238),(1638,101167352111263),(1640,8191345281055680061597),(1642,9298217465724473000070),(1643,1135026963468754974),(1644,8929061902373466046630),(1645,15168037033),(1646,1026941125657837718),(1647,128104850071694),(1648,842273746303697030),(1649,842269899086880907),(1651,58639839069350577686372486),(1653,7121262966551994310710),(1654,414366903805804573),(1658,8744810635517526139046),(1659,4929100957977402469016370397888576),(1660,133606435012781),(1662,103916131229846),(1664,101167351849095),(1665,563008783199469597),(1666,1094475325906346131),(1667,601696894284332867983982583872),(1669,8707921672960638042284),(1670,1153049060238074006),(1671,101167352135855),(1672,563013731203350588),(1674,13087727775),(1676,1630361895557619754),(1678,1058442681200779430),(1679,711653962940539014),(1681,1026919682631073959),(1682,70730204092631798191439931),(1685,124806650757288),(1686,8412557571359201657000),(1691,106115489980585),(1693,8670843516337842946223),(1694,134156727894235),(1697,68726658138172),(1698,1012654900665982928595003260938),(1699,8191345281055143190685),(1700,68915671624569631903293594),(1701,8670811983992216232071),(1703,1094478076094898346),(1704,1094477526137757831),(1705,133606300934298),(1706,15570616455),(1707,1135035763588415581),(1713,1058470169125691562),(1714,1135036313881682090),(1715,57180510609425),(1717,8412557571909225906326),(1723,86869069873182),(1724,8375664084311025746090),(1725,124806986391724),(1726,1139513522210095258),(1727,133605361016971),(1728,846779546028318867),(1729,1026919682631098536),(1730,828762948898177171),(1733,102816485187731),(1734,819754099772031091),(1735,124257096310953),(1737,96218407903275),(1738,68726657867805),(1739,119858982183002),(1742,12323478983612450652174),(1746,139104530170044),(1747,1504242962169978911),(1748,9482720952853525373111),(1749,175926223011887),(1750,1441187618913443865),(1752,292759816852725782),(1754,157233317142550),(1756,17181745368),(1757,792357796103220073476047437872),(1758,864792845160399020),(1763,130304410247341),(1764,15053106169082238533698),(1765,1058470171944280203),(1766,6863017558368784269427),(1768,202333762715721),(1770,157240296464410),(1771,8966117539901095764115),(1772,8929174493463661822102),(1773,1135036313881665675),(1775,23623344219),(1777,21763284487978060213207046),(1778,6604497364079528575018),(1779,24696561709),(1787,3514460),(1788,562982392370028573),(1789,562999985160052758),(1791,1558304301049438237),(1793,1558295504352665629),(1794,11584825526706189361181),(1796,1022419930287661190),(1797,1026919682966642856),(1801,129206173704365),(1803,8929251052458102587560),(1807,1288079525166833695),(1808,8929061902373466005673),(1811,1360122824748253201),(1813,68915671624569631903293579),(1815,183634012454926),(1816,68915671624575129729958038),(1817,101167351906350),(1818,76169411027718040785748122),(1819,96768164479022),(1820,1288061931101593614),(1822,842268248410013742),(1823,7158178974346951868550),(1824,9298217462428689891503),(1826,101167352119471),(1831,109417084888066270725627934),(1833,842269349196734606),(1834,819741997224288271),(1835,824254950418817166),(1836,824254950418858126),(1837,70728875764939349811445791),(1840,101167352119342),(1841,193522435842136),(1842,1414224295265525786),(1844,176478864867376),(1845,15369650290),(1847,202317387800623),(1848,1062978719373934731),(1849,50029859676174),(1851,864770297587687439),(1852,623992508823116454513606787086),(1856,563008781253206033),(1857,11585118260681968443421),(1860,50581897412655),(1863,837756396002205711),(1866,58639839069354975732777094),(1872,66497856869826268782346380),(1873,824254949747802251),(1875,981872140478005264),(1876,1135012669683376192),(1877,133605830647955),(1881,8634076146574324023435),(1882,14899937475),(1883,8191345281056149946567),(1884,318541185977553827233825055170418691063950),(1885,1089995367121346729),(1888,4612167954169413738513),(1889,14020088504802727174173),(1890,1153047411574620312),(1892,133603750527158),(1893,1414215499172503602),(1894,57178967179311),(1895,100616723611694),(1900,12765561280206010277919),(1904,940905160060981640721525850171),(1914,783695061820383291)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x222a077c67315d5 0x2a9208ec7bb05de 0x45c473411f879e 0x184c26889c0827f) (w 0x1eea0a8c61f0172 0x57616c82f10132 0x18c400f867700fd 0xeb40b887c080ff)) (q (w 0x102c1ad82170702 0x26f43ab88d10d1e 0x5ae64f86c10afe 0x1fc292851501de) (w 0x69e318801f0b12 0x4d4097819b0419 0xa426680751486 0x270475041b38b2a))) (q (q (w 0x18dc57541d58656 0x6140ea84fb0c2a 0x4bc09a820d0102 0x2f140d981a7009a) (w 0x18c400f842b0b2a 0x36ea0ebc359074e 0x5744db890d06be 0x1d2c46889690f42)) (q (w 0xe9c46285830eae 0x1d442ea8ac082bb 0x23140ae858314e2 0x6144cb804303c2) (w 0x161403f85150052 0x6cc02681a70b12 0xd642158595178a 0x7a60eb8631003e)))) (q (q (q (w 0x2bac10bc6410db5 0x5760f0815c8463 0x83407782310086 0x69c2c2807f0a2a) (w 0x2f140d9858903d2 0x18c400f842b0b2a 0x14540ae423186b2 0x69c2c4858500fe)) (q (w 0x10ac2ca8bc50366 0x576318801f06b2 0x17540f088c50fc9 0x1fc28a815d14e2) (w 0x2f140d981a7009a 0x7c1ac842b0b2a 0x23c4d0415d8c62 0x5740218777034f))) (q (q (w 0x134428984470b46 0x16240eb81e90462 0xe9c318801f0052 0x2b6c207415d8a2a) (w 0x24ec3d141d796ce 0x75c1c087dd0fb2 0x1d4647888483af 0x5aa0f4c8891116)) (q (w 0x14540ee88cb0306 0xa406b807f0a4a 0x1344097815d0172 0x7a2118c631003e) (w 0x1d2c46889ab03ae 0x8c405585830eae 0x144c06b80b9088e 0x7c01484d1025e))))) (q (q (q (q (w 0xd6429285150c62 0x164a055c15d00fe 0x175c23c8a670752 0x75c447888b110a) (w 0x1d2c468894f0f42 0xa4a0f4c5830eae 0xa433880d709f2 0x5460a88da48463)) (q (w 0x5440b581e103d1 0x2ac60c804d0462 0x14541d38631003e 0x57403f83590a4a) (w 0x1d6452c88268157 0x7840b541e992b2 0x5ae03f85250a2a 0x65c4e5812f19b9))) (q (q (w 0x5aa11dc4cd1832 0x8ec02681510462 0x18c400f83a702ba 0xa94445416b86b2) (w 0x275c11881d7111e 0x160c3ab875111a2 0x8ec026815102d6 0x1fc0ae80ab0086)) (q (w 0x14541d38631003e 0x3352055c3590a4a 0x54621885891bb6 0x24ec6ca8ea70fe1) (w 0x14b20aec3cf0b26 0x153c23c858112a2 0x5ae33b815d110a 0x184c28386350b49)))) (q (q (q (w 0x2040c281d503ba 0x22b422283130002 0x304425e816b1172 0x2164056804d13de) (w 0xa40558eb516aa 0x7c1ac83a70476 0x380c3fb40818c62 0x1d2c08e894f03c2)) (q (w 0x22a44458581053a 0x54404088bd1aae 0x8ec0148eb50f36 0x27bc60884bd0cee) (w 0xd64318801f0156 0x5744ac4081874e 0x19dc04088270eb2 0x3ad43cd89ef02a2))) (q (q (w 0xe9c11d80290156 0x2bac1ac8631003e 0x47644e850a8103 0x12e20aecb610c9d) (w 0x111411484ab05ee 0x17ac0ae86210c46 0x9cc0398065009a 0x167465d82d51afe)) (q (w 0x1434285844d0b46 0x5ae2ca8029155e 0x2b42d185071419 0x25c477088ac83af) (w 0x1e4437f8701162a 0x327c00086c1079a 0x1cc032822d038e 0xd2c1bd84cd00de)))))) (q (q (q (q (q (w 0x144409383a5069a 0x193c33b8cc103ae 0x2b4575816b0c12 0x1e6c4f78151041a) (w 0x2abc04083a71d6a 0x18c400f83590052 0x33b436041c78156 0x42668c9f05ae)) (q (w 0x71c168830703c2 0x144409383a50446 0x193c660867703ae 0xe9c056816b0c12) (w 0x1e6c1068eb502a2 0x2abc0408aeb13de 0x18c400f80ab0052 0x2fa418341c786b2))) (q (q (w 0x9cc03980650bd6 0x111465d82d5009a 0x71c39f85b50b3e 0x5ac26684c703ae) (w 0x8340568aeb0cee 0x54455780810b2a 0x1e6c0148eb5074e 0x18c400f80ab13de)) (q (w 0x6cc4e8408186b2 0x54626680291832 0x5ae10680af0eed 0x6ce04782c91c5d) (w 0x39020e3c57b03b9 0x75e13f80271aca 0x2b1a118c2e516d9 0x151c2a184730a92)))) (q (q (q (w 0x1d2c566853e8477 0x74441788c708e6 0x298211dc23b02be 0x19bc568426384fe) (w 0x9de1a1896c84e7 0x135a147c66b02c1 0x94c2d54297847a 0x8fc6a542a384ba)) (q (w 0xb261538d78854b 0x42e1278c710215 0xb3c68782c90779 0x16bc47642c9847a) (w 0x11cc01b85ab0962 0x34b41538e1312fe 0x23e4047888904b6 0x8f444182cf05ae))) (q (q (w 0x22fa168c24f04fe 0x1ec416cc91f136a 0x44453c80a5092a 0x201c1688c1f1a02) (w 0x2224441832318da 0x93c13f823d11f2 0x119c4fc882685a3 0x25b45cb82c901e2)) (q (w 0xb26127827f05a2 0xc1a168c0690e05 0x8f4167824f1c26 0x1b40528d0f18fa) (w 0x16bc0d942f19376 0x93c178882685fb 0x382178c96d0262 0xbc41408883047a))))) (q (q (q (q (w 0x33da178cc4d049e 0x39141678cad04c2 0x241a181c23d049e 0x9747058c6b0556) (w 0x31e42c4831b0606 0xbc411e824f1112 0xc64058821a8607 0x220c0e28d630f1e)) (q (w 0xbc411e824f1112 0xc161648303010a 0x2f3c68080b1181d 0x220c3c783190686) (w 0xc0c178823d1112 0x143a187c24f0592 0x2682195c59d0c8e 0x15ec223850d0a2a))) (q (q (w 0x3ec19580b31372 0xcbc1e9800d0026 0xc3c11182f319b2 0x8f44dd808f060a) (w 0xb24181808505e2 0xc6426c8bce8167 0x21405982811c16 0xb2411e824f1112)) (q (w 0x1e3a059c30305e2 0xb3c1a182750726 0x222417880b31c8a 0x2ce1278849047a) (w 0x222c25a898f18dd 0x212434984470166 0x2c9c44740fb849e 0x3ec4d586650eea)))) (q (q (q (w 0xa8431e86470c86 0x391467a82890432 0x23c163806b186a 0x16bc445823d1106) (w 0x2124059858b125a 0x37ec44240fb849e 0x1cc4403888f0a8e 0x2bd428086e70a0e)) (q (w 0x444349823d049e 0x93c42480b30b16 0x4c0378073179e 0x3ec16987771c16) (w 0x8f4444886f1d76 0x93c42480b30b16 0x339c6c78cb081f7 0xecc1dc8d2d0562))) (q (q (w 0x222444180fb04e2 0x2cc2c5892d047a 0x38207dc24f1092 0x220c1c48e0b1976) (w 0x343c559823d1112 0x2124059858b01f6 0x23b425940fb849e 0x111c49685af0513)) (q (w 0x23c059858b0d26 0x3ec16782d71376 0x3ee1278849047a 0xcaa150c24f1a0d) (w 0xdc4b689b90c1e 0x32ec4138cb1195a 0x93c07d8849047a 0x324446088848563))))))) (q (q (q (q (q (q (w 0xa243ba84471356 0xa262d786470bf2 0x1dd450e85ed111d 0x26e422384b31356) (w 0x96c18382a70512 0x3ec059888b05ae 0x414158824f1092 0x212411e80fb0542)) (q (w 0xb644034289849e 0x39141638c1f0222 0x8f407d82a10512 0xac612788490f62) (w 0x28a4163cae11109 0x1b41588c6b0682 0x29e418d811105a2 0xa246878c1f1a02))) (q (q (w 0x220c1508807020a 0x93c07d8849047a 0x1d9c68c82c68513 0x1cc22384b30e52) (w 0x343c54e8c0f00de 0x97412d85851372 0x220c1838d8f00ce 0x99c07d80b31116)) (q (w 0xa2416989bb053e 0xa261278849047a 0xa8609b8097100d 0x23c169824f00ce) (w 0xa844b642b1847a 0xa7c1588c6b0636 0xa2404789bb05a6 0x93c424823d0f62)))) (q (q (q (w 0xe24687428981f6 0xbdc63580fb0636 0xa24127884905e6 0x209c19380e0853f) (w 0xa7c1678cbb0dae 0x212411e80fb0512 0x343a07dc24f1106 0x1cbc56a42898612)) (q (w 0x247a14fc13700ee 0x7a086c097021a 0x15344bd42a198ee 0x2f1455142b18a96) (w 0x7a163c5650ac2 0x25c3d642c99826 0x10ac2138ca485a3 0xbc630b801e85b3))) (q (q (w 0x172c2e684731459 0xc160268a708607 0x2852151c4fd0545 0x15dc246430f978a) (w 0x3ea18dc4cf0633 0xbcc114432781fe 0xf3c1d6432b85ee 0xfa4695432f82f6)) (q (w 0xcf6376891e866b 0x7a1a0c0a11015 0xc7c00f4345899a 0xc86190801e863f) (w 0x7a1a3c623003d 0x185400f43498c26 0xd362c4801e8697 0x162a1a9c913003d))))) (q (q (q (q (w 0x182c00f43698bf6 0xdb6307801e86d7 0x1352196c5fb0659 0x187c00f43798bf6) (w 0xe2e263801e870f 0x7a1c8c4d3003d 0xc9400f439789a2 0xe76310801e864b)) (q (w 0x7a194c329003d 0x291400f439f95c2 0xe8e538801e8743 0x7a186c30d003d) (w 0x235400f43a996b6 0xece578801e875f 0x7a1dcc82b003d 0x216400f43d38c4a))) (q (q (w 0xfa6270801e87c7 0x2f421f9c8c1003d 0x53400f43f58bf6 0x100642a801e829b) (w 0x7a203c919003d 0x306400f441594ea 0x10e660a801e8867 0x7a220c5fb179d)) (q (w 0x2fbc00f44439896 0x113e2fd8c1c8893 0x7a230cbed003d 0x329c00f446797d6) (w 0xd561aa801e88d3 0x7a235cd3d003d 0x29bc00f44779aa2 0x11f66a7801e88f7)))) (q (q (q (w 0x7a245cbb1003d 0x17ec57f448f9942 0x426084801e892b 0x7a24fcc11003d) (w 0x23f400f44a99afe 0x130e6a9801e896b 0x7a263cc05003d 0x11bc00f44cd9b52)) (q (w 0x134655b801e88df 0x7a269cda5003d 0x2fc00f44318862 0x13566eb801e817f) (w 0x7a26cc5fb1c2d 0x17ec3ce44db99f2 0x12ee2fd84ba89c3 0x7a272c5fb1c41))) (q (q (w 0x17ec6ec44bf897e 0x13d64c5801e89e7 0x7a27bceab003d 0x1d6c00f404d809a) (w 0x5f60be801e89f7 0x7a280c8eb003d 0x2a8c00f40e581ca 0x1416764801e8a07)) (q (w 0x7a28fcacf003d 0x17ec042452b92ce 0x31e2fd80c6810b 0x2f9229cc5fb0dd5) (w 0x156400f453d8bf6 0x2e605c801e8a7f 0x7a2a3c9b3003d 0x21f400f454b93e2)))))) (q (q (q (q (q (w 0x1586503801e8ab3 0x2a7a2b6cc79003d 0x1d3c00f45898bf6 0x10de21b801e8b17) (w 0x29da2e3c5fb1719 0x272400f45cd8bf6 0x176e562801e8ba7 0x7a2f6c987003d)) (q (w 0x17ec47d403b8076 0x12e025801e8be3 0x7a1c6c38d003d 0x22400f422d845a) (w 0xa6014801e8113 0x7a028c051003d 0x54400f402f805e 0x1d603a801e82a3))) (q (q (w 0x7a14cc299003d 0x17ec162407d80fa 0x5760ae801e858b 0x7a0adc15b003d) (w 0x91c00f4605946e 0x17ee2fd88e4848f 0x7a06bc0d7003d 0x26c400f46099a0a)) (q (w 0xb1e163801e8c17 0x24ba00fc305003d 0x114401f4305872a 0x1b6a01fc30701a2) (w 0xb4c138803f19be 0x8fc057813505aa 0xb4c20b8aea807f 0xfe057803f047e)))) (q (q (q (w 0x34623380930781 0x26ac02b8457191d 0x16042eb874b154e 0x2074431886910da) (w 0x100a02bc63110be 0x61c023857b155e 0x66401f82190436 0x24c10583bd032a)) (q (w 0x82e0cc803f032a 0x15ec33882931d69 0x66401f8195041a 0x3262105c20b084a) (w 0xd1424644178af6 0x6fc1a8810e891b 0x143407e815909e2 0x4bc1948467072e))) (q (q (w 0x164c41940fd8af6 0x75c1e38759091a 0x2abc66d895901ca 0x18c407e820d0ee6) (w 0x3f6105803f0af6 0xf12087c417103d 0x1a6c19184d70596 0x3f4087812f03ba)) (q (w 0xfe105803f0af6 0x11c6718a0b060d 0x82c1e083ed03c2 0x1a9401f827d015a) (w 0xf041e280ad008e 0x3bc105803f04fa 0x65c2678cdc807f 0x2b63478e64808f))))) (q (q (q (q (w 0x21a207ec63110b5 0x2a0c42e4159991e 0x6ec02181af037f 0x170413385388417) (w 0x217430c85fd10a2 0x28647618b49078e 0x15dc10588690bae 0x21845e2857110da)) (q (w 0x1e843ab88d110ce 0x25c43a889d70e96 0x15243f3857f0e9a 0x2bac401420b8a2a) (w 0x1d2c4a7886914b6 0x330a194c5150afe 0x28bc42e89750546 0x10c26c8267048a))) (q (q (w 0xca40dd85e70b9e 0x19cc2b18cc710c6 0x1d5c46889690416 0x2f14252849b0afe) (w 0x219c43085150a92 0x9c42f841bb8fce 0x19c427e873f1612 0x218a105c67314da)) (q (w 0x1b5c599881f13e6 0x1eb42ff894f139a 0xb5c1778b6b0e96 0xf74271855b170e) (w 0x1f9c28a820b10da 0xa8e01f88030376 0x29b469b89c70a79 0x10621a8c3e715e6)))) (q (q (q (w 0x19dc1cc81f305f2 0x7cc45a8b0883e7 0x21741a8849517e6 0x14940dd88610546) (w 0x36ac42e41f3807e 0x1d5c46883c707ce 0x178c19442a38afe 0x218c2a882a30cd2)) (q (w 0x6ec28a86731466 0x21845e281f30086 0x2fda0ddc7e710ce 0x19c42bd88031caa) (w 0x253443142a38086 0x6bc42e86770546 0x1d5c46888f30086 0x14540dd886d170e))) (q (q (w 0x7d20ddc1f30fce 0x1494339840515d6 0x219c5e241f390da 0x5b436642a390c2) (w 0xeb417182e71432 0x180434789710756 0x9343ab874d0c36 0xce42718b8716d6)) (q (w 0xf3428a88650ab6 0x7cc0dd885b0fce 0x21b41ea8d0282db 0x6ec42d851512ee) (w 0x21a43f3816d10ba 0x7cc189886283e7 0x1f9c0dd885b10d2 0x20c58e8c5c83e7)))))))) (q (q (q (q (q (q (q (w 0x298c3d68e7305f2 0x200c19988630e7e 0x19c4575857709fa 0x19dc3f3851510ce) (w 0xec455589048107 0x1d5c3a5868f129e 0x2c842a886070afe 0x15dc03d417182e2)) (q (w 0x178c041817110c6 0x21740dd885b0a2a 0x21845e287e702da 0x19c203dc1f310ce) (w 0x18043018e830302 0x2dac347894f12e2 0x156c3ab874b0e9a 0x1ec43683d5170e))) (q (q (w 0x216c3f385150cee 0x1ee0b6885d0376 0x1d4c2398dab0205 0x344432e885d0bfe) (w 0x23442a783c707ca 0x398c3a689710eae 0x40e184834a8107 0x4320b6c6e91699)) (q (w 0x75a086c8c71356 0x11945ac4171869a 0x36ac1718e688303 0xa6443385028377) (w 0x2184433855f0ac6 0x13dc07984c683e7 0x2e2126c4330592 0x236c5c340b9868a)))) (q (q (q (w 0x57c40180b910da 0x33442a189f70fce 0xd1401485130222 0x219c12683f30a2a) (w 0x290c5e285028173 0x219c1a2802910c2 0x35467581f485f3 0x23c289803105a2)) (q (w 0x200c0e781d10222 0x15fc3a5819d118e 0x129c1aa85db0a2a 0x6842ba84610942) (w 0xa417c815f0326 0x219c1268439068a 0x288a018c3b90a92 0x15fc2b1875716fe))) (q (q (w 0x200c1aa85150062 0xa40d0819d08c2 0x1524433824d068a 0xbe61dc82f88063) (w 0xc617c815f0061 0x11841aa851514e5 0x2e423981a1088e 0x93401885010a86)) (q (w 0xc61a2802910ce 0x2e61a2802915f1 0x44409a88e71005 0x57c1aa85150172) (w 0x2e601483450a86 0x23c72a87771089 0x111424085d3106a 0xd2c223846509de))))) (q (q (q (q (w 0x3dc40185130c0a 0x207c26a819701e2 0x11cc0af80710172 0x219c43085010a86) (w 0x40a05cc3450052 0xf545b583ad0c32 0x14da07bc86d10b6 0x8344018b8f08a2)) (q (w 0x3dc20381a1033a 0x214c3f3822d02be 0xd140148bb712de 0x1d5c34785490062) (w 0x218443380b90b06 0x28846aa40f78a2a 0x4ea081c1a1041a 0x40c246800b0996))) (q (q (w 0x6ac2ba81f301ea 0x148c23784ed0062 0x2e407b843b1446 0x40e43383450052) (w 0x11cc52b829910d1 0x159c0c9886d073e 0xc42c281030fce 0x21842c1874b0f42)) (q (w 0x219c05c843b0a2a 0xd34434410381ee 0x65e2c2886d14ae 0x1f9c53284cb1005) (w 0x23cc01881970ace 0x160c3a587a10eae 0x10ec51181110a2a 0xd1401480b901ee)))) (q (q (q (w 0x40e081885b10ce 0x200c09a819b021d 0x8b40af80f1171e 0x288c088810308e6) (w 0xd1401480f70876 0x3de43380b90a92 0x200c081c0911229 0x65e1a68030826b)) (q (w 0xf542a489390cb5 0x25bc4368bb70fce 0x219c07b83f3089a 0x4d20cdc8610172) (w 0x18641a583091bf2 0x1f9c1a2885b0336 0x11344b7886d176e 0x2e443380f707e6))) (q (q (w 0xb5442240b990c2 0x12a4239806d15be 0x3d4401881f1596 0x65c2d180b90206) (w 0x111c1aa8031068a 0x3dc302811107e6 0xcdc37c40318052 0x36ac17a829b04a2)) (q (w 0x1d5c4688e6f1202 0x2e62c1875113ae 0x200c72a815f11c1 0x3d64338c3d1032) (w 0xfe42c1808b10b9 0x15ac24e8669078e 0x1ec28a80f50ce6 0x21b442282a30876)))))) (q (q (q (q (q (w 0x26b46ce408b8aee 0x3d642280990b06 0x21741708b3b0819 0x178c33483c707f2) (w 0x211407a86730ad6 0x78466440f590da 0x160c3ab88f31c3e 0x22c43180f50f5a)) (q (w 0x1ec422851510b6 0x275c16e408b8546 0x160c05c875110ba 0x21b41d3881d10ca) (w 0x6ac4228b0b0c7e 0x22c1f886730a2a 0xa8c436807b0ad6 0x395417180208117))) (q (q (w 0x7bc0f0885d1006 0x1d5c42f881d10ca 0x37a07ac5150b06 0x177c02a80790afa) (w 0x30c06284b108be 0x359c17287e50132 0x26ac4eb80f50f5a 0x1d2c3a889690d46)) (q (w 0x6ac28a85830eae 0x2114151849100f6 0x15ac1a840558116 0x57c5a6886880f3) (w 0x15dc4318a6308da 0x1eb403c886d1506 0x382203cc1ef07ca 0x22e6518b4d054a)))) (q (q (q (w 0x21a41b48b530b49 0x1d445ca89d70116 0x20e4318e630106 0x20c436856b0415) (w 0x1ec28a857709fa 0x31d2041c0550546 0x207c43184730dd2 0x111c4e6815914e6)) (q (w 0x16bc50e85a505ae 0x71466d85d70ef6 0x1d2c4d5886906d2 0x22e2c1875113ae) (w 0xa9445f8e0902d9 0x26ac045827f03ae 0x2abc43685830e96 0x145403c81f90106))) (q (q (w 0x200c02a82a300f6 0x64440f40798a4a 0x28441d64083831a 0x14cc53986070cc2) (w 0x1d2c4a787570d1e 0x22e2c1875113ae 0x178c33489730b9d 0x22c239847910d2)) (q (w 0x153c158886d0ce6 0x216c42f88650a92 0x22e2c187570d1e 0xeb41d8829104d9) (w 0x22c76c85b10c0e 0x253c33c86830db2 0x1d5c3a581130d1e 0x27404d858311ce))))) (q (q (q (q (w 0x1f2c0bd885f103a 0x200c03c885b0a4a 0x15428a82a3056a 0x200c28a817b11c2) (w 0x6fa045c07910b6 0x2ee2061c5771542 0x1d444eb8b270bae 0x12aa06fc74d12e2)) (q (w 0x33c240860113f6 0x3ada067c86510d2 0xda4060829308e6 0x33c2dd85d701be) (w 0xbbc1bd87ad010e 0x11641e78b6705da 0x21b40618a8310ba 0x159429287cb056a))) (q (q (w 0x25c4347857700f6 0x160c3ab88d10e9a 0x218c28a82a300aa 0x2abc03c885b0116) (w 0x1e604588630aee 0x1c444a682170105 0x10ec43380790932 0x15dc151807b00aa)) (q (w 0x1a6c02ac08b10c6 0x2fc413f836880f3 0x19a203dc25b1636 0x205425d4087820e) (w 0x22e17f8dbd04a6 0x223a060c2d91a75 0x10a061c1c1143e 0x338440840cf925a)))) (q (q (q (w 0xc0c120808f0142 0xed402185970b4e 0xffa06fc5990b2a 0x24b443340f58ace) (w 0x3de2cb85950c62 0x89c2f689171cd5 0x11ac64788a68207 0x111c15e86e30e5a)) (q (w 0x16542d385a50456 0x88463585970b36 0x22c41348225044e 0x21e42cc85951a16) (w 0xf82083c2250086 0x41e08381030b2a 0x89c4be80f512c9 0x4e416240f5844a))) (q (q (w 0x3d633980f4826b 0x19cc6dc85251d89 0x41e07b810682b3 0x111c15e8947191d) (w 0x229c2d385a50456 0x88463585970b2a 0x10c1348225044e 0x41c68588b101ea)) (q (w 0x21e411285990b2a 0x16642ca8d0a81eb 0x24b40814107844a 0x1654083816d81ee) (w 0x16540b641078b2e 0x41c4588ef50b2e 0x31ac43c80f51086 0x3d611282270442))))))) (q (q (q (q (q (q (w 0x4ac1ca8525018d 0x1a2c55d41078092 0x19cc1bd88431202 0x165c2cd8db90c9e) (w 0x894113822118d6 0x22e4339897c82db 0x275c6d58abb078e 0x160c3ab875111a2)) (q (w 0x37c458816d0a2a 0x88463582e301ea 0x122206fc225044e 0x37c073416d8a9e) (w 0x13ec3fa40df8086 0x210c2c983c707ba 0x11ac0e28159114e 0xed407b88b108f6))) (q (q (w 0x16642cd859501be 0x89c1108c6b112e 0x40a06fc0f5044a 0x89c33a84130c62) (w 0x93c43382250442 0x11e43a940e781be 0x36e4458854f0a2a 0x11ac33b8443114e)) (q (w 0x16543188e6b097a 0x37c12788670b36 0x89411080e71086 0x5ec41b40df844e) (w 0x70443740e7919a 0x1b942c040c38186 0x3de318886c81eb 0x39e45680e710fd)))) (q (q (q (w 0x222c4378d95111d 0x15cc6ef41038fd6 0x37ec4364159943a 0x636401886310b6) (w 0x10fc2b283790099 0x66e06f8444832f 0x25ba0dfc0df11ad 0x37c00c41c181be)) (q (w 0x5606f80148033 0x2f12007c0df001d 0x37c3d541ef81be 0x53606f814c83e7) (w 0x15a20fcc0df176d 0x37c3c7420b81be 0x88606f8bfc842f 0x214a112c0df19b9))) (q (q (w 0x37c696422781be 0x9b606f8d4884a3 0x35aa11ac0df0469 0x37c263429181be) (w 0xa8e06f8e308527 0x2062152c0df1b05 0x37c07242c581be 0xb6606f856e81cb)) (q (w 0x8a216ec0df0a05 0x37c166422981be 0xb9606f899e859b 0x38aa17cc0df1c15) (w 0x37c69142ff81be 0xc2606f838c8607 0xa6203ac0df00e9 0x37c163429981be))))) (q (q (q (q (w 0xca606f832a858f 0x11a187c0df061d 0x37c126404781be 0x936318802881bf) (w 0x926210841f0491 0x175c3d087750bed 0xb8c211841f14ae 0xcac55788a08657)) (q (w 0xa82195c24d1102 0x82415284510472 0x66c29a828304f2 0x11241f483e300a2) (w 0x18c444c841b069a 0x12ba11cc84b0656 0xb72195c41f083a 0x7c1e98563029a))) (q (q (w 0x1d9c2df85d50cc6 0x107c1c3832b0e52 0x8e2199c4230836 0x19cc199423980fe) (w 0x8e4438826b1142 0x14d2199c84b05c6 0xf8c1b1819b04ce 0x10c41f4834d1142)) (q (w 0x220417183331132 0xd6420d863100fe 0x1fe11c88711096 0x107c20e85491721) (w 0x5c621881708473 0x9243a0872b095d 0x107c20e8aaf1142 0x37a199c24d0493)))) (q (q (q (w 0x12ba19cc34d02e2 0x226452b876b0e5a 0x224455788a10672 0x108c20f841d0666) (w 0x1fc126863106b2 0x1bf45e9840080ff 0x26ac3a582391d66 0x107420f84af16ca)) (q (w 0xd1403f885f0052 0x12a424380be8473 0x8e41a684bf0dfa 0xa403f885f16ca) (w 0x15e45b84239868a 0x224401482488667 0xb8414f42398472 0x133c37e8ea31096))) (q (q (w 0x3bc450854f1122 0x29cc28a850d14a2 0x23c0f087b3158e 0x220420f841d0dce) (w 0x217c09b857b049e 0x173428840ef80fe 0x110437e8a21007a 0x6240c381850306)) (q (w 0x217c09b857b0472 0x338201ec0ef00fe 0x145403b8bd5011e 0x12bc53982e30e5e) (w 0x93c440841f083a 0x1fc42f81370af6 0x38a077c03f1096 0x21c41e684af168e)))))) (q (q (q (q (q (w 0x106c20f841d01de 0x93c440803d0fda 0x381201ec07f10be 0xb8c03b40ef879a) (w 0x10746d380a10e5e 0x220401e8809083e 0x61e03f885f049e 0x202420f841d15bd)) (q (w 0x61e0c38111007a 0x1dd42e28d930bf1 0x12bc39489ab0ece 0x8f4211841f083a) (w 0x16ec1b4892d0b5e 0x212c03f885f0472 0x2c3c0e94249830e 0xa7e46888f3081e))) (q (q (w 0x107c20e872f095d 0xcc40a485f885c3 0xbe420683cb081e 0xb4c438808505ae) (w 0x20a404789bb11f2 0x92444c8881085a 0x26ac3ba82e111a2 0x61c425823d0656)) (q (w 0x8e403f885f049e 0x85c16b8d1c810b 0xdec1a18393081e 0x74c088896d183e) (w 0x220401e8809010a 0x1fc42f823d049e 0x92444c81871096 0xf617088f311a2)))) (q (q (q (w 0x1fe126832710b9 0x21604d817903a1 0x5e601e81131a89 0x23c0f58a8b0651) (w 0x7ae19a80e4830f 0x162211cc3130fd5 0x19c2124c5b70726 0x378a07fc0b301fe)) (q (w 0x374015845700be 0x300446f89a111c2 0x11f2015c03d0142 0x234c0e8405f836e) (w 0x10341b383c881bb 0xdec37f837306ee 0xb5c0e880dd118e 0x9fc47c82cf011e))) (q (q (w 0x8f44e182b501f6 0x9e411a8208836f 0x4c411242358506 0x12040cd424d899e) (w 0x9040c084c5058a 0x66a0c0cbd516ca 0x2ecc0d142e1898a 0x308441c41a38a8a)) (q (w 0x822195c08f0e42 0x292c0e74331872e 0xd0e2db856c866b 0x4c00681e10169) (w 0xa6205ac12d0306 0xa44cd86050e8e 0xa6461b4183869a 0xd46014899b0336))))) (q (q (q (q (w 0x266c2868b8b0661 0x190422143318052 0xebc15082410c76 0xd340148b8b08a2) (w 0xd442f1801e86c7 0x60e1a683a90306 0xa641a8838b0a19 0x6d214cc0291336)) (q (w 0x520dac8c516ba 0xd461a68ab509a2 0x95c0ee80d50369 0x5433b834304a6) (w 0xd344fe89f90112 0xc040ab88748113 0x3540dd8c5081ab 0x243c64f80c30232))) (q (q (w 0xd242d781dd03aa 0x87c2a583471796 0x127c27c84bd0112 0x175425183511846) (w 0xa0c11685cb0086 0x194242828104f6 0xa400989f913fa 0xa6429a826706c6)) (q (w 0x35a009c183069a 0x4c1048331072e 0x14d41b180291336 0xb22009c34d0532) (w 0x266c25482930f0a 0xa6429a80130052 0x1fa009c34d06c6 0x19639788d105d6)))) (q (q (q (w 0x22665189f9089d 0xa9206ac2591029 0x10c0c38e531cae 0x373206bc08f0142) (w 0x114415041579b0a 0x14f20c1c3630072 0x4120c3c3ed04f2 0x118a0daca3f14aa)) (q (w 0x6ee14180bf069a 0x4a0eac23d0c11 0x250c5b341dd825e 0xf1c74a42578a9e) (w 0x73c042817884f7 0xa8601e86828533 0x1572175c03d0d09 0xf438a4301807a))) (q (q (w 0xd0e01e897a8663 0x1b0a1a4c03d0e2d 0xf433c4351807a 0xd9e01e8b2286c7) (w 0x51a19dc03d0675 0xf46e44147807a 0x5ce01e817286e7 0x821bcc03d0bc1)) (q (w 0xf40b04021807a 0xafe01e82be82c3 0xac21c5c03d0e71 0xf414742b1807a) (w 0x17e02f852a807b 0x4e421b89d91b69 0x72408c428f8222 0xe362bb86048233))))))))) (q (q (q (q (q (q (q (q (w 0x61a0a9c66f02a5 0xa40be41878446 0xea62bb85d282fb 0x5821d5c5770919) (w 0xeb62c185810a9a 0xebe68683890d31 0x216c3f38d9510d9 0x6bc3ef43b190d2)) (q (w 0x150a0d7c807102e 0x45c07343b5868a 0x144c3ee8817097a 0x114411f852502d6) (w 0x2c4368b8b038a 0xdb45b2416b801a 0xdb662681c50052 0x144c1a2817f02d5))) (q (q (w 0x5ae014836d08a2 0x5ac01980390eed 0x1102019c1830016 0xa3c44741398272) (w 0xea4456416b849e 0x90470487fb0b72 0x22f40b5830d0b16 0xc941bd84cd069a)) (q (w 0x80a0b5c87f0142 0x68403880b7017e 0x14ac02f83bb12b2 0x240c35b8267135e) (w 0x11dc088822b1b6a 0x7240b584b50916 0x10c064887f0142 0x10dc1ba405f874e)))) (q (q (q (w 0x17a038c32508ee 0x4444b640bf8ac2 0x14ac1e3815f160e 0xe4c4218271077a) (w 0xc9405f837b0712 0x17e02f824f111e 0xec23d863f0a21 0x6640ca89590cfe)) (q (w 0x17c40b830d0b16 0x66471a40bf8052 0x4cc21b895907da 0x2fc192824f025a) (w 0x205c1c483931086 0x50c36e40bf80be 0xf14133827d0086 0x8ac4ac83c70332))) (q (q (w 0xecc245847700e2 0xc9402f8817017e 0x1d8202fc24f111e 0x28401040bf8662) (w 0x32da064c04305c6 0x141410441338aee 0x1a4c3c1828a8287 0x1094106863110c2)) (q (w 0xa120b5c209084e 0x50c349828b09b6 0x109c212820d02d6 0x398c05c41438412) (w 0x44449f850f0a2a 0x7f416189030dc6 0x8ac21284290e3a 0x209c1d383411386))))) (q (q (q (q (w 0x10943498043049e 0x2e60d58721041a 0x224c3a185770589 0xe9c21384350172) (w 0x2fdc2bb88928173 0x1b8c088868d1336 0x8ac1a082c31206 0x1c8405c87491386)) (q (w 0x10c0a182671a2a 0x83410484250d26 0x9c412c83028173 0x109461180eb0b5a) (w 0x18c418f82f081d7 0x824214820d01d6 0x2e605c881f0286 0x3ae2a786ed1215))) (q (q (w 0x50e4af8567109d 0x11a0b5c2811ce1 0x6c05c4047825e 0x1fa070c0e1189a) (w 0x19a466b412f938a 0x396411441fd8a92 0x26e40d98509075e 0x16bc664824f0116)) (q (w 0x15ec014866f1916 0x16043a589ab05ae 0x323c15d80588117 0x10bc22b834f0966) (w 0x1a043b886d31262 0x1243e183850d0e 0x1ff440782b5029e 0x38cc2fb840d066e)))) (q (q (q (w 0x322c2d7865109fe 0xa342bb880d0cde 0x26ac3ab896911a2 0x16043a889d70e96) (w 0x15ec127880706b2 0x103c193405986f6 0x234466480590367 0xa404585810eae)) (q (w 0x7f2045c2d70af6 0x1382101c2a70556 0xfec633825b04a6 0x974614420987e2) (w 0x15ec633806704a6 0x1f7c101820904e6 0x1524014880d0aa2 0x15dc0458cd70cde))) (q (q (w 0x15ec0148cc90af6 0x332428a873080cf 0xe241ba408b946a 0x87c664825101b2) (w 0x22c1e383cd100a 0xa440687df0aa2 0xc3a045c57b0aee 0x3661fd82730ad6)) (q (w 0x202c0458cc90712 0x2d7a045c57b0052 0x3544f2420389fe 0x19bc1c982030ca2) (w 0x22c6338cc901ab 0x522045c57b0052 0x103c2c1833708b6 0x80e37f874b081a)))))) (q (q (q (q (q (w 0x15440fe83fd0fbd 0x24fc2fb85810baa 0x2034382870713ae 0xda45aa81f28413) (w 0x15242f285e904a7 0x103c1e3805903fa 0x22c6648209081a 0x202c2bb80290cde)) (q (w 0x93c66440598af6 0xa402c808b900e 0x22c01440598af6 0xda431e85a68117) (w 0xe2463382751242 0x256c11e8e450726 0xb8c021866f1992 0x19c02c808b0052))) (q (q (w 0x319440240598af6 0x1cdc1e383cf0712 0x1d5c46880e31c8a 0x201c17185810086) (w 0x335c033880b049e 0x15ec02c88170aee 0x19e2bd80291992 0x1d5c66488d10365)) (q (w 0x335c033837b0b02 0x15ec2bb802900b2 0xf1c0a989888117 0x20542068241040e) (w 0x1d5c40288d10b1a 0x20344058581053a 0x16466b881700ce 0xa466483270116)))) (q (q (q (w 0x265202cc57b0aee 0x5ba033c0890b3e 0x226337825b04ba 0x2bd4045c277183d) (w 0x2c45b14153847a 0x9f412880e082df 0x6ce4ad823d04e2 0x19944ad83ef144d)) (q (w 0x93c33789210cda 0x5ba0fec23d197a 0x2267228c1f0112 0x8f41b4824f1af6) (w 0x93c044416f8052 0x226014823d06d2 0xddc6e684711705 0x3732104c2230052))) (q (q (w 0x13ac12942518296 0x94e014866f0c5a 0x9660e8809d0991 0x8f4045832905a5) (w 0x23c05081110086 0x1d5c47988e1039e 0x354124425d8b06 0x3bc2e842498cde)) (q (w 0x181c2568043036e 0x14bc29880a10f76 0x59c5fb8dff04ba 0x1d5c34788f30aa2) (w 0x3be2c1874b129e 0x35c13c8c910fed 0xf0418b8249054a 0xf1c0af8119077e))))) (q (q (q (q (w 0x1fbc3d280e304ba 0x1d2c4d5875711a2 0x90413d40d78b06 0x16b40718af705b2) (w 0xda444d887b156a 0x8dc13085aa8233 0x2bdc19f82a30522 0x173c13a816e82cf)) (q (w 0x70c2ea80430b96 0x112c6f3826f0cc2 0xcec071871f0db2 0x59c410887302f2) (w 0x45423984470232 0x2f9c2598c910222 0x1fc2bd802903a6 0x26ac4b488d1049e))) (q (q (w 0x2143a889d70e96 0x57c2c1875711e6 0x54a08cc05902f6 0xdec17983290112) (w 0x10c11e829f05a6 0x46404780a10396 0x93c03f805904ba 0x6ca044c5830eae)) (q (w 0xf04021824905f2 0x4643d780a115ee 0x38c1e3815f02f6 0x3bc06b80890f6a) (w 0x15dc2bd802900b2 0x1d5c468824f00fe 0xbe416940898b06 0x22c72c823d1376)))) (q (q (q (w 0x44406bc0430117 0x23840e7808f0142 0x1d5c47980590112 0x50406240898b06) (w 0x1a8c19e82ef081e 0x2f9c3ab852911a2 0x22404b8a630b06 0x226127807f00b2)) (q (w 0xf437d821107bd 0x4542a7854d02c2 0x11d43858342812f 0x26ac25984b10896) (w 0xb9c04b85810e96 0x4540a2840f0816 0x23cc042890b03a6 0x39cc28c851711a2))) (q (q (w 0x16cc1bc85f2812f 0x80a062c2ed05ce 0x10342fc85f70536 0x231c00286ff018a) (w 0x1c2c3af81d10896 0xd0c1a8854f0a52 0x12c4648851b0b02 0x1cbc3ab87810966)) (q (w 0x1628c8517012e 0x1e0464783790bed 0x23341ef40978e5e 0x10342078383028a) (w 0x25e04b88d111e6 0x5d42fc86b5039d 0x84c0bc82eb0b66 0x1d7c2258097041e))))))) (q (q (q (q (q (q (w 0x5841a8870b0df6 0x153c2a8854d0562 0x27404d85190a2e 0xdec3284097800a) (w 0x1d5c2d788d1081e 0x145404b85811916 0x16044a884c8818b 0x40407486b881df)) (q (w 0x31416b89a881d3 0x1404780a10086 0x93c03f80890cde 0x30442d408980b2) (w 0x18c43298b6700ae 0x102c1e3840f05ae 0x1ec4998d8c8183 0x18c44308c631a76))) (q (q (w 0x27408982a080f7 0x116448588cd042a 0x304436807b10b6 0xb5c17682e7078e) (w 0x2404207840b0086 0x214318881d06f6 0x24fc14c83ac80f7 0x1bfc383817b118e)) (q (w 0xf1c5a2840b10b6 0x11340cd85e30cd2 0x9541b486290b56 0xe942db8ab1147a) (w 0x207402c85490d5a 0x22403c840510c2 0x19bc09e80290c62 0x23cc03d40c186f6)))) (q (q (q (w 0x1ee2c0875711a2 0x1ec2a780c110d9 0xa4318808900b2 0x19c42d407b8aee) (w 0x23444b8804317b2 0x1d5c3a682d705c6 0x153c2c08c8b00ae 0x18c403c866f10da)) (q (w 0x13ac0fa40678b5e 0x28543148b090336 0x19442da85b700ce 0x19bc202807b0c9a) (w 0x22403c8861027a 0x15ec2bb80290c62 0x1f9c0508e7280f7 0x66c61d84eb0086))) (q (q (w 0x218450a86291612 0x1062060c66f0c9a 0x1d3416b89711742 0x21b42a785811916) (w 0x18642d785b50182 0x2ba4337864d0ca2 0x61c42d40c180f2 0x316739890b0fce)) (q (w 0x284168876f0085 0x1d5c47980c5011e 0x153c2c08057018b 0x2c2402bc63110da) (w 0x2ba402c80c10732 0x15dc014863100f2 0x1f5c10587e68203 0x2f2c050863d1ce6))))) (q (q (q (q (w 0x44e430866f0086 0xc4c3f3820b04a5 0x2d5408988b510b6 0x2c24430836910d2) (w 0x2ba402c80c10732 0x1602089c02900f2 0x17943868549018a 0x2c2408083f70226)) (q (w 0x1fc57480c10732 0x164044807900f6 0xde203dc0290c62 0x160473785170a32) (w 0x843ab87810b06 0x21a03fc0a105c6 0x256c4dd85cf054e 0x179403f804304ea))) (q (q (w 0xa34329866f0b76 0x7f431e820880ff 0x2d54111823d125a 0x1cbc3c08b9c810f) (w 0x10c05082e30042 0x16403f8369010e 0x218c19388311126 0x15dc014863100f6)) (q (w 0x307c17a804280ff 0x2cb428a84ff0b5e 0x1fc50083890e62 0x18c443180d5064e) (w 0x1fe2bb802900f6 0x155c02e81150079 0x36c06e812f0056 0xdec1718ecd1d12)))) (q (q (q (w 0x93c418866f0b12 0xa43188863064e 0x1ec2bb807f115a 0x16402180a10446) (w 0x843c085f880bb 0x28402e85af05c6 0xc9c41880590086 0xa4318807b10c6)) (q (w 0x379443a405d8aee 0x6cc65d826701c2 0x8f4193857712b6 0x19417e87088113) (w 0xb5c17c82a91376 0x371c104837b0112 0x88c10e805d047a 0x218c193824f1126))) (q (q (w 0x1fc45680290c62 0x280202ec07b0aee 0x942032c3890726 0x19bc11e8c1f102a) (w 0x52c1bb40898052 0xf3c04a40c58cde 0x256032829110ea 0x8ac04a81111b61)) (q (w 0x10c0508327018a 0x1642bb80650112 0x1941248a0080cb 0x218c03f88ad00ba) (w 0x15dc014863100f6 0x54007871c80bb 0x732007c2490032 0x33f461540158a9e)))))) (q (q (q (q (q (w 0x36431584ff0a3a 0x10c00a88b70e62 0x225433783890112 0x219419388a50b22) (w 0x15dc014863100ba 0x163c28a877a802b 0x1fca032c05d0b22 0x18a40cd8e7309d6)) (q (w 0x194328864d0b6a 0x19bc04480430142 0x3c452889500b2 0x1743188865002a) (w 0x2cda032c5770052 0x219419385910b1e 0xdec014805d0c62 0xb5c384407b80ca))) (q (q (w 0x21c1b4827512b6 0x1941bd807b0086 0x3c19388950b1e 0x1743188865002a) (w 0x153c553400f8052 0x1644452800f116e 0x3e2bb805d0b1e 0x5602483950111)) (q (w 0xb8c2c080210ead 0x15dc3e983270a9e 0x3c00a87c50faa 0x16404480430142) (w 0x1f1c2a4825280bb 0x1f043ab80d90b02 0x1f4c1718e730042 0x1f443e287d50aee)))) (q (q (q (w 0x35402c80a1001e 0x224021805d0fba 0x1760078015064e 0x3a2422685b51711) (w 0xc9c12985490416 0xe243e3837b0fa2 0x54007805d0726 0x54127857b03ea)) (q (w 0x1f3446881b880cb 0x3a2412b87570086 0x1f742a787d10b02 0xe241c987c700ca) (w 0x543e9805d06f6 0x560078577064e 0x176442817b10dd 0x21a2032c6310f95))) (q (q (w 0x5546478b090c5a 0xe2c43687e708aa 0x152426f854f0aa2 0x1d2c2c085830a36) (w 0x19bc35d88c70e56 0x94c584407b90ca 0x154443687e702aa 0x218c43085490a9e)) (q (w 0x18c403c866f14f6 0x21a203fc5770052 0x37fc04782d10ede 0x2b4c42d40879ce6) (w 0x2d5412c836902f6 0x1f9c129820b08a6 0x1240aa8b09010e 0x1ec4308865103a))))) (q (q (q (q (w 0x218c03c866f14f6 0x16043a689af0c62 0x164007806500fe 0x12600a85770052) (w 0x15e318805710c5 0x1944060806710b9 0x12402b8d8d0736 0x18c4431807914f6)) (q (w 0x3c00a80650cde 0x3e2bb802900b2 0x5619083470695 0x144a014c4830589) (w 0x12600789cf0b9a 0xb4c16a825b05f1 0x18c66b852c80af 0x323c23c8729135e))) (q (q (w 0xe5406980c680b3 0x17aa031c00f0256 0xcb41e14065855e 0x1ee0078a8280cf) (w 0x22b203fc5491d65 0x21e3f8888509c6 0x10a044c5b50381 0x2242a3409584e2)) (q (w 0x28fc021408982b6 0x31639f80428183 0x392069c3cb0819 0x10a06ac1eb07da) (w 0x7a402140d982e2 0x3862d782f481b7 0x39610081ff0585 0x21ea080c3951c89)))) (q (q (q (w 0x4440d641138c5e 0xcbc1bd8288822b 0x233435b89530572 0x4560bd83cf022a) (w 0x26ea08cc1110025 0x17e2097c08b03c6 0x23c045413d8406 0x11e4001882f0086)) (q (w 0x22a001c17b06b2 0x17d20a0c08f0222 0x16020a2c58f0b22 0x32dc40f414b8aae) (w 0x143422684cf03f2 0x3c43085111716 0x4f63ba813c82a7 0x4f20aac2230161))) (q (q (w 0x130a069c6ff01a6 0xdc4607856d13f2 0xd3400981830592 0x59e3498042827b) (w 0x6442a1802905c1 0x141c2794029801e 0x26ec039877682df 0x8f40ab8a7882e3)) (q (w 0x47e08f81ce82af 0x8f44dd84a90eed 0x8ec0478e8f0086 0x64600781c9068a) (w 0x74a0d9c00f0ce1 0x2294340411b8236 0x8ea0b9c17b02e6 0x372c05c41b7801e)))))))) (q (q (q (q (q (q (w 0x72e05480428373 0x2aba0f1cb250d6d 0x39401041eb801e 0xc4407440e592d2) (w 0xd8c14c88470982 0x15341588349007a 0x26c04e80ef012e 0x1628c80050a2e)) (q (w 0x1f3201ec2750549 0xb5c423810102c2 0x208443b85f91752 0x26e176840e812f) (w 0x25c22d814916d2 0x21cc07183db1042 0xb3c1c4803c812f 0x2c9c16b887b1c8a))) (q (q (w 0x8f42d785b70bf2 0x111c0d3812e807b 0xf449689b906d2 0x25c40b480c9012e) (w 0x1d443a688d113ae 0x21fc2a785810eae 0x25e43b882110ea 0x32607581151071)) (q (w 0x3a6473814111c1 0x145400280630fb9 0x45445b884101d2 0x2104069400582f6) (w 0xb8c70f829d118e 0x74a002c0050086 0x5dc0a38179013a 0x3a46ea81ac81d3)))) (q (q (q (w 0x20c403187d302c2 0xdca074c515114a 0xafc1eb8a3908ae 0x52c074804305c6) (w 0x26ac49f85830b02 0x38c37f8707118e 0x20c445288ad079e 0x1604b80051126)) (q (w 0x1d2c286894f16a1 0x18c42c0811100f2 0x3c0bd854f1bf6 0x3a61be8172812f) (w 0x3f407b80971b2d 0x24b2002c1eb000a 0xd3464580430b5e 0x9bc43d88470386))) (q (q (w 0x2143cb816907b6 0x23cc3d0897101c6 0x1d3410288d112d2 0x1c3c36a87570e96) (w 0x153c36386c90b02 0x21cc43b882110fe 0xac204bc3590392 0x2e3c3ee88b70a32)) (q (w 0x4440958dfb11ce 0x32445e40ef82f6 0x18cc07780130006 0x16a001c09706b2) (w 0xd4422a845b164e 0x52c2aa86c70e26 0x275c49f85830b02 0x1bfc38287071356))))) (q (q (q (q (w 0x229445683cf01c6 0xd6400188751126 0x26a001c00503d6 0x379c05d405b86fe) (w 0x5a419d8363042a 0x27408d409782ea 0x44c08c8b8e8137 0x21402d809b012e)) (q (w 0x23cc4a789d712e2 0x1d2c3a8874d11a2 0x216c2a785810eae 0x16e43b882110fe) (w 0x153c4ab801310d1 0x6344368111079e 0x37ea042c17b0392 0x256204bc25706c2))) (q (q (w 0x66c1cb85350502 0xd341f483e302fa 0x2d2c25740bb9146 0xcc05d817f01ce) (w 0x145451d872b0086 0x5ec46688e70d76 0x16205dc00f012e 0x143428884bd088e)) (q (w 0x45c45e87dd0a4a 0x72405d81110232 0x16c042800f012e 0xe5c178405983d6) (w 0x14d41408833181e 0x4c0c183e30336 0x16e449834d07d2 0x374404e802d0ef1)))) (q (q (q (w 0xe2c0b9845508ba 0x2d9c6d6837d06be 0x51c1a4402d879e 0x231c4eb809b1ba2) (w 0x160c01686ff0e0a 0x2d9c04d80e8805b 0xb43ab88d111e6 0x34942ab8555023e)) (q (w 0x175c3f182ed05ce 0x28ec021805b1152 0x21d41e788a51062 0x99c0528034805b) (w 0xd941cb89271066 0x1f8c02187b706c2 0x296449d8b8b0a1a 0x6c445485250bae))) (q (q (w 0x218c01681110232 0x22b40078875079e 0xc00281eb00b2 0x161c482868007) (w 0x26ac3ab88f303cd 0x7ba016c00f0e96 0x9046aa40358902 0x32ec70980b080b3)) (q (w 0x5bc411873f090e 0x16e267823d026a 0x11cc28a8bd51651 0x1d5c25885830b02) (w 0x10c17180210e5e 0x208443b81b700b6 0x4c40dc405b801e 0x4d4045812f1376)))))) (w 0x16c0478e8f0086 0xc0e481eb10fe 0xb7 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17248256028),(1,981890284365815839),(2,12282405011),(3,3874194599633979097127),(4,105565264421008),(7,223),(9,15771811954),(10,115460868825202),(12,98967590600851),(14,657604719695413264),(15,139104060391538),(16,1072086299564922611997169934350),(17,48382874157103),(18,91284746309640615218200616),(19,1135036313881780394),(20,8117553790714780033163),(21,472926342539919391),(22,194078298071054),(23,9445791435910093799538),(24,120408737988662),(25,9297996778896633069682),(26,1058466323519594690),(29,896319142465953906),(30,111229772425054380473950266),(31,12550791327),(32,8080538682834816122944),(33,1425454),(34,3948013091778749390862),(35,14698143891),(36,8043672216284825796723),(37,139102986281074),(38,14832844914),(39,292766963208470545),(40,124257364500594),(42,977381185301667894),(43,833264898855452814),(44,15570755719),(45,581889853766483248781017432095),(46,8043645209524696244251),(47,1135009922716500082),(49,118759537975411),(50,138554371817661),(51,465521978768795551508016021619),(56,846779546632380530),(58,986388384623804530),(59,130872972157190267312922638),(60,119309226369078),(61,193),(62,559605119523002516699394130034),(63,8634076146023963648093),(64,96217938223159),(65,8080493645739030790198),(67,76170370280914671773614128),(68,1139531116745080946),(70,4612167953617376223246),(72,141299459285046),(73,7158178969948368552070),(74,102815948431406),(83,824246152782291087),(85,119307682406455),(86,1950152650922614810),(89,129204897710126),(90,8191178623127032930451),(91,1135009920837574749),(92,94018043199622),(94,1860114192674447374),(95,1625854446699905096),(96,1058448728111824942),(97,1135012671697158205),(98,13288939566),(99,70125888864895906037809267),(102,1135036313881763979),(103,127558516924462),(104,58639839069350577686233202),(105,1855518784564363298),(106,68613440133636077340803186),(107,100615381434414),(108,1058448728984010798),(109,623992509044612545269120155707),(110,2398328957551734112270),(111,1017933924792713330),(112,128099010748463),(113,1441258545667907644),(114,130869909614858717284786190),(117,562999985160052750),(118,11806479192865622122519),(122,1585405621930426384),(125,12281446446),(127,140753260437568),(129,9298212961028018503744),(130,86871284777103),(131,1044935730542092403),(132,115461271756914),(133,842273746303631424),(134,1860108706390466577),(135,716152614362857526),(140,15771516951),(142,9445831968857838518482),(144,96767426256942),(148,122060287451271),(151,1058470719284174990),(153,1058466873409249419),(154,837770147750010995),(156,6863013045421026107507),(158,1058466321975926898),(159,396347005858955289),(161,9335052420823920361630),(162,24696889392),(165,23623344205),(166,1139531116812189810),(167,50180385222982426264936842372453842978),(168,544759813538194061720565203058),(169,71032472549141334405070902),(170,71031476267331519578947723),(171,480376957082565700990937383027),(172,68726658129968),(173,139102986633330),(174,73753035258635561605455986),(176,1837523629521862681),(177,9335151500558296686639),(179,124258102992942),(181,1062978719373975691),(182,563008783400837167),(183,7785422317698141175923),(184,70729650663319880548532366),(188,15089589791725851959306),(191,1135035763588563019),(192,581898921927665044350129356935),(193,15771689074),(195,8670811987840976789619),(200,70730240959130235159658527),(203,995411529884213394),(205,116561924391106),(209,549711876443371380334518304906),(212,76170370280931168071581712),(215,96723363592961483933605918),(217,256),(218,8670811983992417665171),(219,120410616356878),(221,1135036311264125042),(222,1058442131310518411),(223,119310703411353),(224,1139532216458084546),(226,15168036999),(227,87421510402190),(229,79724190687278),(230,59379802447919),(234,824254949747744882),(235,1135036313881764015),(236,12282282137),(237,85222285762590),(238,129203287777394),(241,1292601820317581372),(244,623992509044486440081238220847),(245,253),(246,864777999537807390),(247,14564294850),(248,12282290222),(249,9335106464569808715970),(252,995415927595483293),(259,873790146729820294),(262,124804368777350),(267,98968060395688),(268,873793445264703622),(269,873797843311214726),(272,76472749431397802879500442),(274,120410617364630),(275,121510599155912),(276,810744151738220686),(278,121509592121458),(280,414357006791614478),(282,581890458266291085233161035922),(284,7084252344676317134907),(285,999919527892606990),(289,400860502231752718),(291,117108257243250),(293,197919140020263),(294,120408805425299),(295,1581239),(303,1589877333371134012),(305,1103511113872875695),(309,37782879758955350617096239),(310,6899906535768945041562),(329,120406859235442),(330,58830046847002),(331,842273747377504403),(334,562999985562935344),(338,98967590625448),(342,1157553209889710246),(345,12323560077001569042446),(350,1360122824748253222),(355,995415927192526962),(358,8080516178031825715357),(366,986407079878688882),(370,6973711529761297465501),(372,100617126264878),(376,124258908258418),(380,98967926169768),(381,842268247806033966),(383,6899906535768945041547),(384,307039356319764441765379637276),(386,140752388022425),(388,1139509673315336306),(389,124256559382697),(390,842273746773524594),(394,87420772114478),(396,1053962723422060682),(397,1053962719663906954),(402,102816619585650),(405,7158048349614041513999),(409,1058466873409265803),(410,2213875024314985824278),(412,1058466321170554994),(417,1747451636638908488),(418,14698569842),(419,16443154546),(421,134154512908402),(422,15772442738),(425,7158178972145177116786),(426,120411019862130),(427,50583642456090),(430,563000535318659101),(435,826975986466607996198707593286),(436,15705333875),(437,134705409581170),(439,77379812762522044486721710),(451,16980549746),(454,120411019985010),(455,97318390079534),(456,120410684416114),(459,14161174642),(462,16443416690),(463,120410080493682),(464,1017928977057505394),(465,139104060407922),(469,1053962719663833202),(472,9298212957729215184950),(474,999920078253408370),(476,124259646742642),(491,183623139844127),(500,15772229746),(505,120411020378226),(506,837770146676269171),(516,24763744270),(520,481935189988294670),(522,8191345281052122964082),(523,824246152782233734),(536,139103992987762),(544,6863013045421294633075),(545,9445831973256153186418),(548,124257364779122),(551,6899902034917157068915),(564,1098981675721973874),(566,563008783400558609),(573,1099002566443196530),(575,12175328519691929477130),(581,842274297670320242),(583,139104060145778),(603,4612167957469693468701),(604,1712272),(609,128107802738802),(614,9482644370219249098866),(617,139102986403954),(619,842273746773524627),(622,129204093018158),(626,6863017558368448749683),(628,11142698198513597366310),(633,7785363769252576936051),(634,842273746303672434),(635,124255217016946),(640,120960977551474),(642,107214867447922),(655,579414578187675272741955616882),(661,842273747041992818),(669,1288059733152096281),(670,6936818044912748806259),(671,999914578413764722),(675,139103791939698),(684,58639802148829836312887410),(696,138553297944732),(707,100617260703894),(709,842273745968218226),(710,102816686727315),(713,68726658129980),(729,197919140020264),(739,6899902032168378056819),(742,981904029939548275),(757,138554371817644),(759,138554371571884),(765,950359589014364275),(773,129206710583410),(782,28991602702),(831,1022417731935420554),(835,15089887040847405711394),(839,3547451),(840,4612208494814209728538),(841,124258102993071),(845,12215115830),(851,68726658236508),(863,238054401105934),(868,27381350454),(872,3350823),(875,96768768483463),(877,15570690183),(880,3481903),(883,100615985512590),(886,2351196),(890,37782326473739374294351901),(912,711649014735487006),(913,3187019),(917,3481935),(925,8191340772507713200275),(929,707150362641645626),(940,1053922586415644778),(945,202317387800593),(948,107214666096791),(955,8633913992245169733770),(957,7248609368),(964,7158165463546727645322),(966,12282380441),(972,8633918497494601515146),(973,14496817287),(976,3383659),(996,134155989614649),(1009,59377990467632),(1034,102816686727334),(1039,819735405792378934),(1041,837749804301860922),(1043,864771402066083904),(1050,333304857412976654),(1054,563008783400697870),(1055,123617277192009961460531234),(1103,15975173132048042156074),(1122,105562780344367),(1123,3383583),(1128,3547457),(1132,3383599),(1134,50580689248278),(1136,48380592209934),(1139,48380592209942),(1145,3547423),(1151,4612167936026331176974),(1152,175926222979119),(1159,129203220398110),(1160,127556637810823),(1172,292764765259087886),(1173,1771099121151404851214),(1174,127558516924591),(1177,139103925928117),(1181,563008781655957521),(1183,3514721),(1184,2892097),(1185,2629724),(1188,999917877820973194),(1189,1657393389530259473),(1196,1134987379708313724),(1199,122060556427459),(1204,3547439),(1212,100617260572822),(1223,120411020255379),(1224,8191178609932020826246),(1225,842260551895662682),(1229,14899765398),(1232,5906153486),(1233,14564253710),(1235,2398346971951317434382),(1237,3383631),(1244,127556637876399),(1245,100617059385486),(1249,1597606),(1258,842260551895662620),(1259,3481969),(1261,999917876344643719),(1269,4612208495362153349176),(1273,120960977428627),(1279,96218408665131),(1281,202864257859632),(1282,986388934379659398),(1285,96218677321870),(1287,13355929156955450859567),(1294,202318528995376),(1301,59377990467631),(1308,563007132388515888),(1309,35737819275295),(1313,999919527894032538),(1320,122060287369351),(1323,1630371791766306890),(1324,563008781655957551),(1333,414381199403401242),(1337,5906186310),(1341,140751985254553),(1349,102816485294234),(1350,122060287918215),(1356,91268995096625),(1360,1441220604597854256),(1366,116010826260627),(1373,1657393389530259503),(1382,2883805),(1387,4612167954169413885981),(1388,4612203982417885093917),(1390,93469629595694),(1399,40684010815505),(1409,4612208486017445355549),(1414,1135036313882042570),(1419,7158129430352400441490),(1429,96768768458887),(1436,3514456),(1446,1058449279075868826),(1450,1851593),(1458,122059885043847),(1465,8670969634721742938251),(1468,213859844022278),(1469,6752310067928769839134),(1472,85218056986646),(1476,127556637876270),(1477,122060287426695),(1479,50579615465494),(1481,141301338259470),(1483,1058448728716075162),(1485,15571107911),(1491,864778550166159376),(1497,999920078253801619),(1508,68726724976669),(1510,140753864302745),(1513,2883801),(1514,122060287697031),(1515,14899814550),(1523,5906186254),(1528,96768768688297),(1535,1360178899908419598),(1537,468400752680026126),(1541,9298023808193931911324),(1543,873796744135131270),(1552,7158124910807975280774),(1553,1017922379652120710),(1554,138554371711148),(1560,9298217483319410770074),(1561,9298212957725321977899),(1562,15167774855),(1575,202864257859631),(1576,864777994169081871),(1592,7084391984856363483200),(1597,102816753819818),(1598,101716571013289),(1599,15167963207),(1605,6980075568),(1607,183625623232582),(1608,183625623232526),(1614,986391685037899935),(1615,138553096110173),(1620,1053929182612791326),(1622,124256626532487),(1623,6457072074813548388382),(1629,96768768655499),(1636,100066162270238),(1638,101167352111263),(1642,9298217465724473000070),(1643,1135026963468754974),(1645,15168037033),(1674,13087727775),(1679,711653962940539014),(1685,124806650757288),(1697,68726658138172),(1699,8191345281055143190685),(1707,1135035763588415581),(1723,86869069873182),(1726,1139513522210095258),(1728,846779546028318867),(1733,102816485187731),(1734,819754099772031091),(1738,68726657867805),(1749,175926223011887),(1754,157233317142550),(1765,1058470171944280203),(1766,6863017558368784269427),(1773,1135036313881665675),(1775,23623344219),(1787,3514460),(1789,562999985160052758),(1796,1022419930287661190),(1811,1360122824748253201),(1819,96768164479022),(1820,1288061931101593614),(1822,842268248410013742),(1823,7158178974346951868550),(1831,109417084888066270725627934),(1834,819741997224288271),(1837,70728875764939349811445791),(1840,101167352119342),(1847,202317387800623),(1851,864770297587687439),(1852,623992508823116454513606787086),(1856,563008781253206033),(1860,50581897412655),(1863,837756396002205711),(1876,1135012669683376192),(1882,14899937475),(1884,318541185977553827233825055170418691063950),(1888,4612167954169413738513),(1893,1414215499172503602),(1894,57178967179311),(1895,100616723611694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2575404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1a4c01e84470811 0x843c0403d925a 0xf402182e31576 0x1502010c82110ee) (w 0x5bc03786a70a92 0x26ec0b887770b5e 0x10c11e892d0d26 0x21fc010808f1d1e)) (q (w 0x16c43d836903d6 0x8600780030392 0x84439813d0321 0xa40fa40218006) (w 0x3c290836e807b 0x1604061825e80b7 0x3732037c54903f2 0x19c4321815702aa))) (q (q (w 0x21600785b7026a 0x17e445b80e50f01 0x22e05082e31472 0x22c021823d0109) (w 0x23c11d40978b5e 0x24b44dc812f02de 0xd0a04dc00f047a 0x124c23f84df0e46)) (q (w 0x12c42c1858108aa 0x1cbc3ab805307ae 0x163c26780e519aa 0x284171808b036e) (w 0x25c02c809b0086 0x16ec0f580210a4e 0x2c344af40978006 0xc04b842b084e)))) (q (q (q (w 0x143204bc00f03d6 0x12cc28a872f0d7e 0x3ae204dc00f1342 0x26c04789bb02e2) (w 0x1a4c223816f00de 0x3c2da8369047a 0x2760b785ac8137 0x16bc04d808b0085)) (q (w 0x25c0f580210006 0x1cbc5cd83d68137 0xb8c045858f01ca 0xda449680430142) (w 0x6c34980da8163 0x4405dc425002e 0x25c1b480b10136 0x2eca04bc02103d6))) (q (q (w 0xd6007898f006a 0x4f41a6876905e1 0x22204dc3450026 0x3c0a18089829a) (w 0x1be0e4806f0163 0x10ec21e852105b9 0x10c11e81708193 0x14040db808f0142)) (q (w 0x32404d834500de 0x1bc21580ba80df 0xd145b2809b0162 0x8404b800f0392) (w 0x148401640218006 0x1be2a481f90b02 0xfca04bc39309c9 0x149409d409b888e))))) (q (q (q (q (w 0x4400d899b1d6a 0x43406940bb801e 0x47206dc00f05de 0x1cec05c40e7801e) (w 0x168c16a82810b92 0x1434546850b011e 0x2e60078369036e 0x8340b581bd0bdd)) (q (w 0x3a60cd85b50db6 0x173c3ab81650159 0x65c25285810fce 0x27fc19a40ad8a92) (w 0x20c08880390152 0x5aa01cc15f02a6 0x1f9c0d18bc90baa 0x120405685450072))) (q (q (w 0x2e426784c501d2 0x21b41e781c90176 0x207403c80db0f5a 0xe6007836910b6) (w 0x160422d8555000d 0xb401589a70bba 0x28404582e31456 0x7e40fa408b879e)) (q (w 0x143407881230a86 0x7246e58cd5099e 0x133c40f40a9801e 0x7e404180290a86) (w 0x2d540e280a90762 0x21b404580430072 0xc42d881d00f2 0x72401080bb03d6)))) (q (q (q (w 0x542014c631001e 0x1d0c0788b8f0a92 0xe7416e8a4302be 0xfcc088859d02ba) (w 0xd14293838d06aa 0x2e0201cc00f01be 0x1f34041ca43022e 0xe428a852503de)) (q (w 0x3c01883450a0a 0x2e3c03f820c8073 0xb74521815f01e2 0x4442ce815d073a) (w 0xd341a2838d07e6 0x20c3ee407f801e 0x1fc28a852503de 0x72405883450066))) (q (q (w 0xd5403f4033801e 0x234407688e680ff 0x160c521875702be 0xcc03f851503de) (w 0x3c1a28a3b0086 0x290c3478eca8067 0x27ac16e879f06b6 0x57430c839d0cb2)) (q (w 0xd141c683f30b3a 0xe2041c00f079e 0x141401880df0066 0xce01480210006) (w 0x2c0c2a986010de9 0x21b42a783568073 0x377c43f408b897a 0x3c09440a990ea)))))) (q (q (q (q (q (w 0x2c659c876a815b 0x144a05cc00f0a21 0x3c28540db801e 0x3b6007854481d3) (w 0x2642077c00f0a19 0x3c52140f7801e 0x4060078b6481fb 0x2e2a086c00f16e5)) (q (w 0x3c5ea4113801e 0x45e0078414822b 0x252208dc00f0441 0x3c4ed411d801e) (w 0x48e0078a50823f 0x31a094c00f1a8d 0x3c29f40c7801e 0x4f60078304825f))) (q (q (w 0x6020a0c00f17ad 0x3c05a4143801e 0x3e00783b4816b 0x10a0a3c22f0085) (w 0x8fc021414984fe 0x5464888042829b 0x10a057c0af0085 0x9f40214153859e)) (q (w 0x576165804282ab 0x10a052c0a50085 0xbdc02141698466 0x5be505804282d7) (w 0x10a0b8cb2b0085 0x113c02141739842 0x5de15a8c2282eb 0x10a0bdcbf10085)))) (q (q (q (w 0x31f4021417d962e 0x63665d80428303 0x10a0c8cccd0085 0x2dec02141979b02) (w 0x69e6ed80428347 0x1e620d6ccdb0085 0xad428f41b1856a 0x6f60e280428373)) (q (w 0x10a0e1c6d70085 0x1b6c021411f823e 0x79e1148042838b 0x10a0facb4d0085) (w 0xb9402141f9972e 0x7fe657804283fb 0x10a100c30b0085 0xad403e420384c6))) (q (q (w 0x816656804280fb 0x10a040c0810085 0xa5c02141d783ae 0x24e04980428413) (w 0x10a083c2b5020d 0xfc02140d181a2 0x82e19c8042807f 0x2d206ac0d50085)) (q (w 0x6d402140b5856a 0x7560ea8042836b 0x10a02bc0570085 0xad402d4085810a) (w 0x25e04b804280b7 0x10a0abc1570085 0x2b6401c4043826a 0x4c0ee807c8073))))) (q (q (q (q (w 0x201203ec34d0306 0x4d603d886f0052 0x21ba074c59d01d1 0x2212107c07b0066) (w 0x8464478dfb0416 0xc1ac86310415 0xd64218807b0422 0x16ec6bb820f0232)) (q (w 0x37c44240038c62 0x28ec03d888f1bf6 0x35dc08c820f0006 0xd341ac84310b76) (w 0x77441140038c62 0xd3400181a70306 0x2041ac86310862 0x18c4001807d0006))) (q (q (w 0x624007400386b2 0x15242ad88750fd2 0x280a03ecd430b26 0x1f3417787630702) (w 0x30c0f081df0f5e 0x18c4107880500fa 0x21fc2eb807b10de 0x1f6001887b03d6)) (q (w 0x175449f8acd0745 0x4666d58a2b0e0e 0x123c2a485d50399 0x46608c83c709a6) (w 0x1d8c04c85bd0961 0x1ec01941899c4e 0x82e08c8806834f 0x14940af813f0f9d)))) (q (q (q (w 0xb1c03f800f0a2a 0x1ec441835901be 0x1742a7829480ff 0x201c081807f110a) (w 0x222c03e86310102 0x1ec0f5888f0006 0x1fc0758884827f 0x4fc0e48c510206)) (q (w 0x1f400181eb111e 0x40a03fc07b0c62 0x201c081ce81174e 0xc445807d00fe) (w 0x4fc03d81eb111e 0x1ec019881680ff 0x7260d3807e827f 0x11cc28a80b114ad))) (q (q (w 0x37c28085850106 0x32a46a1854919ae 0x4fc1e781c91aee 0x1fc0f586310006) (w 0x2061ac807d0102 0x137c15e80bf0495 0x16042ec88d908b6 0x17e473780d30b06)) (q (w 0x30cc44f87570f02 0x1f445e8841116e 0x1fc171800303d6 0x26c1b340838102) (w 0xa7422d85551aae 0x160c2c0814b0156 0x24fc0d385f91aee 0x1c1c45789ab13ae))))))) (q (q (q (q (q (q (w 0x2a8413586ff0e0a 0x1f431882e30106 0xc040807f03d6 0x1efc0bf8aee8007) (w 0x252c3db407d902e 0xe240ab407f9152 0x3b3c71b84dd05f2 0x2060f889c3012e)) (q (w 0x200a00ac3970029 0xc03d885d0052 0x2e22041c0b30053 0x26ac2598447010a) (w 0x38c04086ff011e 0x205c1e7804303e2 0x1ec09a80211016 0x20e041802903d6))) (q (q (w 0x1ec42e80331005 0x21605980338006 0xcc04bc021121d 0x20e042807b0106) (w 0x38e2037c06f0265 0x1bc0008ea90dda 0x201c4418cd501fe 0x5940a187ea80df)) (q (w 0x45428a88e102be 0x22140db84cf00de 0x31440f5888f01d6 0xa403d8883100e) (w 0x1c82037c083026a 0x156c01a87df0266 0x24fc02c85810a92 0x28e4383880d0b5e)))) (q (q (q (w 0x7ac40b8aa1053a 0x1bc010880b05c6 0x20c03d81350052 0x1be33980fe806b) (w 0x2214042c345036d 0x3144037888f01d6 0x20c03d886f100e 0xcc04b80350066)) (q (w 0x16a01ac07b006a 0xf4413405b8b6a 0x70462881b7099e 0xf603d8883100e) (w 0x133c01e82410271 0x16c09e8c51036e 0x201c01480fb0ce6 0xf601a836900f6))) (q (q (w 0x1ec02e84111109 0x186c1e881e280bb 0x1be0bc868703a6 0x14540b0802d0295) (w 0xae015877a8107 0x1f3c029806f0105 0x263c031811503d2 0xb7c16d802b0a2a)) (q (w 0xf444785d711fe 0x222c07d8c5100ba 0x1ec4128887100e 0xf601a81350052) (w 0x2740778c0f0345 0x63432381f10086 0xb5c0f880cf1cc2 0x205c65483cf0fc6))))) (q (q (q (q (w 0x202c09a836903d6 0x1ec01a803d0042 0xe1401240538052 0x58400386d11d9a) (w 0xb8c00185170a32 0xdec3158dcc800f 0x1244003802302c6 0x8e11581c103e6)) (q (w 0x17642d4800701c1 0x20346478a0f088e 0x1f0c274822b0046 0x16c46c89ab0f42) (w 0x205c33980d3027a 0x14c13482e314b2 0x1ff4407880b1026 0xa409a803d0042))) (q (q (w 0x1e01a807b06d2 0xcc03d802101f5 0x45c0ff82e88047 0x1e9c2a48cd705ae) (w 0x24ec6a187e30fbe 0x205c65483cf1b2a 0x2014403881303d6 0xcc01a807b0046)) (q (w 0x21402e4023800e 0x1ec010888b18a2 0x8c0038033006a 0x296410588168043) (w 0x8440288071026 0x1ec01a80070046 0x86001869b000f 0x23c07789a301b5)))) (q (q (q (w 0x10c0f8808109e6 0x8e0108007026e 0x33c04e864701dd 0x1c09b81f10322) (w 0x8e01183690042 0x8ac3d885490461 0x1104053808f0666 0x10402386e7104e)) (q (w 0x961fa813700f6 0x11044628e7717fd 0x1d5c05a81e112d2 0x153c01c85810fd6) (w 0x222a014c07b10de 0xa444280250206 0x1ec43781eb111e 0x8400381370046))) (q (q (w 0x133c036810e804b 0xa60e0811b01da 0x11c66a8acd0665 0x195418040339a2a) (w 0x90c0d584df092e 0x269c2c185810bee 0x29c1158e7903f6 0x514293807b0882)) (q (w 0xcc2fc85af020e 0x23c03b87810eae 0x50450286e70052 0x1c68a83f5026e) (w 0x8401282e30006 0xfd4502824d0046 0x1872014c021000e 0x250c6d5403380ee)))))) (q (q (q (q (q (w 0xd603d8c9f0186 0x111c373808f0065 0x2d40878049030a 0xfd401481eb006a) (w 0xc09b802505c6 0x8e00380210046 0x35c057831501ed 0x8c010813703aa)) (q (w 0x4045024025800e 0xa609b83450526 0x7844628e770089 0x222c01488850472) (w 0x21bc42e81370026 0x1fa001c00300f6 0x1e0415980a9053a 0x26403b872f0eae))) (q (q (w 0x46401a81e10352 0x8409b80290026 0x1c03d800305c6 0x2032001c023004a) (w 0xe9c00140079c9e 0x8e18e80028043 0xa012c3eb0005 0xa0c001402984f2)) (q (w 0xd60a480028067 0xa01cc3530005 0x67c001403d8342 0x10e0c980028083) (w 0xa022c19d0005 0x63c00140478332 0x16e0ca800280a7 0xa02ec18b0005)))) (q (q (q (w 0xf040014063877a 0x1de1df800280df 0xa03fc3c50005 0x2540014081864a) (w 0x2560aa80028107 0xa04bc3230005 0xfb4001409987de 0x2761db80028137)) (q (w 0xa010c0210e85 0xe8400140a79326 0x2ae18680028153 0xa057c10d0005) (w 0x112400140b19862 0x2d60ba80028167 0xa05fcc9d0005 0x11a400140c398e2))) (q (q (w 0x35e71e800281a7 0xa06fc4d70005 0x9b400140e198f6 0x3ae23d800281c7) (w 0xa076c48b0005 0x35f400140f78212 0x4060cb800281ff 0xa081c4cd0005)) (q (w 0xbec00141099b16 0x45e2c68002821b 0xa08dc9d50005 0x6c400141339c12) (w 0x4e60dc8002826b 0xa094c1290005 0x14f4001413d8a56 0x50e0fa8002827f))))) (q (q (q (q (w 0xa0a2c1f90005 0x15640014149859a 0x5560fe80028297 0xa060c0c10005) (w 0x27cc001415785fe 0x58e40a800282c3 0xa0b2c58b0005 0x2dc00141758b8e)) (q (w 0xee01d8002816f 0xa028c0510005 0x75c00141798406 0x616156800282ff) (w 0xa0c5c4f50005 0x824001410b8216 0x63e5458002831b 0xa049c0930005))) (q (q (w 0xfc00140d181a2 0x36606c8002807f 0xa0c8ce3f0005 0x8d400140d581aa) (w 0x61e0c380028327 0xa0cac1b50005 0x33400141978376 0x17e02f8002819b)) (q (w 0xa038c0710005 0x5bc0f3400380ce 0x51c0b1406781ae 0x17410d40d78726) (w 0xe240b1414780a6 0x35c041815d054a 0xd418d809282bb 0x19e0c780668333)))) (q (q (q (w 0x5560aa809b060d 0x22120cec3910631 0x222c44787b108da 0x5ac68f80c0833f) (w 0x3e406d40c182f6 0x13dc0bdc5a301e2 0x36a0d0c15302fa 0x18c402a40db8b46)) (q (w 0x66604a819880ab 0x18c44348d4310d9 0x1dc1e38199193e 0x24c01180ff0212) (w 0xd41b481ad054a 0x153c64540238106 0xb5c318886d10c6 0x3fe2fe869080ef))) (q (q (w 0x8c01a83690379 0x1040de80928047 0x426011803506d2 0x8142d385af00ed) (w 0xd41b481eb029a 0x3e402a80ee806b 0x42401a809301e2 0x17ec11240238046)) (q (w 0x63c0ba807f01e6 0x56440640358046 0x15640b81ed1026 0x61c0ba8195042d) (w 0x26c6c64077828a 0x26c03740038006 0xda410080030032 0x54a001c02300ee)))))))) (q (q (q (q (q (q (q (w 0x17ec6078c0b01b6 0x5fc0a28143016a 0xc01181eb00f6 0x234047810c80ef) (w 0x21b443187e71cb6 0x18c46648d8d10d2 0x1dc1b48201011b 0xd401181eb0006)) (q (w 0x100a001c023031e 0x6cc09f82190cee 0x7ac0218041007a 0x10401e821a806b) (w 0x5f201ac03500ef 0x34ac153815302f6 0x7ac0bf813f0182 0x20d205ac0230006))) (q (q (w 0x1d64195847918fe 0x14c01082070e42 0x234010c15f00ba 0x7ac05a83690402) (w 0x14e0118003006a 0x218c327808b01d1 0x5e4070863100f2 0x1760af81eb02fe)) (q (w 0x1f9c2a980ff096d 0x3324434886d10c6 0x14c0a3805d0c62 0x7ac001815f006a) (w 0xa9c09f40038046 0x31403d83070012 0x2b740a981cb006e 0xe0118003029a)))) (q (q (q (w 0x5ac13280cb1c6d 0x13c49f80f48047 0x67c54c840d0e0e 0x444011810500aa) (w 0xd2c097863701de 0x1ec0d981eb072e 0xf1c0ce85b702d2 0x36404980d10072)) (q (w 0x20c15280950006 0x20c15280c508a2 0x7bc11684aa8047 0x16dc0c0836b0c9e) (w 0x26c0aa85eb035a 0x1b4037807b03d6 0xe405284b900c2 0x2940fb806700fe))) (q (q (w 0x1fc06c807b0072 0xd6001802300ce 0x54c06282a71a55 0xd40a68037186a) (w 0x8e011806f00ce 0x3e4069863701dd 0x2740d9809301e2 0xa9406284510006)) (q (w 0x8201ac0230106 0x1a40b740218266 0x100c0318039042e 0x1f41ae819e8073) (w 0x5cc01e80b700aa 0xe3c1538d1f0202 0x6840af81eb05ae 0x7ac01080010072))))) (q (q (q (q (w 0x8c06c807b0366 0x48a000c003006a 0x8601b81510c82 0xd4000814d15ba) (w 0x5410640018366 0x4059818f012a 0x327c64540158006 0x3640e283ab0b5e)) (q (w 0xb5c01081708047 0x35404a80150046 0x87c0d981eb031e 0x5600180010166) (w 0x193c28a8a6b010d 0x38456e82d70b3e 0x1dc0348121016e 0x7ac0a581330126))) (q (q (w 0x12f41a380b300f6 0x8607b80f902be 0x23cc3d081cf000d 0x4442fc87810eea) (w 0x7142d786410226 0x70c16b81b303d6 0x1904004811e800f 0x6cc02181c5000e)) (q (w 0x840af80b30b0a 0x1ec00080d9002a 0xd140d240078006 0x3e4010800b000e) (w 0xc00080f7002a 0x50c0718c0a8003 0x6ca001c24f028a 0xc1b480cf030a)))) (q (q (q (w 0x4f40f580d702a6 0x58c1c4805702ba 0x2e22001c00103e2 0x1c840d98037030a) (w 0x1a406e81db031a 0xdec07d800302be 0x5740a982d7011e 0x7c40b1838900ae)) (q (w 0x2f2000c03f0002 0x240476686ff0b5e 0xcc2e7400385c6 0x4a43f34007890e) (w 0x16042ad84730a92 0x21b43ab872f0962 0x217443282e301ca 0x246ef88628013))) (q (q (w 0x217417180e50eae 0x403d886d10ca 0xb8c1ee87e28013 0x472a8008802b) (w 0x260f586311006 0x1c03782af1849 0x1e057803d0066 0x6cc120818500b1)) (q (w 0x3354020824c8043 0x240f580070042 0x45c2e68b928047 0xb446e86450222) (w 0x223c4428ddf0a9e 0x37da01ac0a1049e 0xb040ab86e3193e 0x335411582370326)))))) (q (q (q (q (q (w 0xc1bd811702c6 0x4050803505c6 0x2c201ac1b30042 0x3bc01485a301f2) (w 0x161c32280190172 0x4c406f8117000a 0x840d98cd50322 0xe4c11b8162800b)) (q (w 0x7ac01180348033 0x25046ef40218012 0x1c0ab880d035e 0x6400288170066) (w 0x24127800103d6 0x1cc41340058042 0x22140b081290292 0x16046ef85491d52))) (q (q (w 0xac28a8115005a 0x223c412888b0bae 0x31a003c0a1049e 0x4442d7893f17a6) (w 0xb044958c030dc6 0xc1bd81630456 0x1c001c2e30142 0x1400080090032)) (q (w 0x168405c400783d6 0x8629281070256 0x5244808267029d 0xf6c3ef88d112d2) (w 0x543c08cd707b2 0x175c55d81cd1456 0xd6400c81eb102e 0x14409880f0ffa)))) (q (q (q (w 0x24127880705c6 0x24ca002c001000e 0x33466a4007804a 0x105c22880488013) (w 0x6cc3188090802b 0x156c56b4023800a 0x8601081d8804b 0x1ac01080e303f5)) (q (w 0x6437384170146 0xdec494810a8033 0x1b9c1ba822b011e 0x6404b812d01be) (w 0x16ac323879a8033 0x9043c486e7006e 0x400c800b001a 0x52005c023000a))) (q (q (w 0x11402d8005026e 0x14011800b008e 0x154c760400580f6 0x30c3ac801d12b2) (w 0x16c02380a70236 0x4c028813a8017 0x140c18005069a 0x4440af8164801b)) (q (w 0x140008db503a2 0x9a009c0010142 0x2ab407680710326 0x6cc1a6860b0206) (w 0x3400ac0050102 0xfcc442400d83d6 0x160c64884470a2a 0x222c002801987ae))))) (q (q (q (q (w 0x1aec3958c51001a 0x201c29d88c70e96 0x7600087cf10ba 0x6600280190001) (w 0x8600080050231 0x72011c0050111 0x20f443140278042 0x28ec434886d0062)) (q (w 0x4050800505c6 0x9e013801d001a 0xa6002820b0001 0x46548c4f1cdd) (w 0x3401488170057 0x1f0c00e88030702 0x28400c401d804e 0x1d2c35d872b0002))) (q (q (w 0x344458013118e 0x8ac0764019803a 0xb8c48082c106f6 0x1bfc00c80050002) (w 0x28435d88c70dc2 0x4e00e80010026 0xf1c03840198052 0x32a40158a2b06f6)) (q (w 0x1402f80050002 0x3400c8013100e 0x60c004400d803a 0x141a681dd03d6) (w 0x27c5bc875c8013 0x2f9c3bd84570b66 0xc2428a8a73048a 0x12c0ad84790baa)))) (q (q (q (w 0x8c0268885003e 0x144458001000e 0x2fc1e38d428027 0x3c1d580730a92) (w 0x287200cc045073e 0x275c25885c3056e 0x1d2c3a889ab0f42 0x6444284791bbe)) (q (w 0x14009888f0bae 0x34004888b0002 0x66004800c8027 0x89c1ce87c91d11) (w 0x130c07e819b0a92 0xd141cf80c9001e 0x760028001008a 0x24fc0f0818901e9))) (q (q (w 0x327c46c89ab13ae 0x1bfc38287071aae 0x28aa00fc9011d12 0x21b436485d7107e) (w 0xe1440e886510d2 0x8e00280010702 0x1f743ec816d0fa5 0x400e801f0046)) (q (w 0x3400980190042 0x3ac31f811c8027 0x16c103867f0076 0x4dc09a80ab06ea) (w 0x1404080010316 0x4c00681eb002a 0x1214017400d80f6 0x14453d819b19aa))))))) (q (q (q (q (w 0x3429283e90306 0x110c1ce8005069a 0x4e002834d0862 0xd340c1805119a9) (w 0x19cc0028197000a 0x7ac00a40138026 0x314404240138026 0x3a00ac001000a)) (q (w 0x3e0218005058e 0x5400cca3b0001 0x540028030802b 0xee427380e6802b) (w 0x6fc2a385b50336 0x12c04c848f094a 0xe1c3398bcd0612 0x1e002800d000e))) (q (q (w 0x1494628802d0b01 0x223c2a78001001a 0x1c00c8015110a 0x5b443640198026) (w 0x21a4431885d0042 0x5400c80010026 0x73200cc029002b 0x943ef800f19ae)) (q (w 0x400c88171952 0x4c00a8813100e 0x2043c6800c801f 0x1d2007c00f000a) (w 0x4e0068005024e 0x3a004c009001d 0x19403740138026 0x1b4030806b0956)))) (q (q (q (w 0x2c0cd8139038e 0x14940568141048e 0x340028001024e 0x79425c800f000e) (w 0x1c00681df0ae2 0x6009800f0012 0x4040812512f1 0x1ec0068005001e)) (q (w 0x2002c42b0003 0x10a400040078022 0x2e21280008013 0x2006c0170001) (w 0x59c05d400f8036 0x4600580050002 0x4e00083590175 0x93c05480031105))) (q (w 0x4405801310c2 0x60088009000a 0x14005800702ed 0x1c000810f06b2) (w 0x401f800d001e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h39 h48 h56 h59 h80 h95 h107 h115 h119 h124 h125
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u40 := (R u56 (R u48 (R u39 Z2019 39) 48) 56)
  have u43 := (R u107 Z2170 107)
  have u112 := (R u48 Z2435 48)
  have u51 := (R u115 Z2594 115)
  have u120 := (R u56 Z2859 56)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575404 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3963,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 (R u1 Z836 1) 18),Z1551,(R u59 Z2916 59)⟩,⟨⟨Z282,Z4065,Z282,Z282⟩,Z1065,Z1886,Z3323⟩,⟨Z462,(R Z1231 u120 120),(R u107 Z2205 107),Z3615⟩,⟨Z639,Z1400,(R (R u48 (R (R (R Z2459 u16 16) u40 40) u47 47) 48) u64 64),Z3832⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3985,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z909 82),(R u34 (R u1 Z1668 1) 34),(R u124 Z2994 124)⟩,⟨⟨(R u39 Z320 39),Z4101,(R u39 Z320 39),(R u39 Z320 39)⟩,(R u82 Z1107 82),(R u98 Z1942 98),Z3397⟩,⟨Z541,Z1271,(R u124 (R u107 Z2257 107) 124),Z3654⟩,⟨Z664,(R u124 Z1439 124),(R u115 Z2630 115),Z3881⟩⟩,⟨⟨⟨Z146,Z4015,Z146,Z146⟩,(R u115 Z963 115),(R u98 Z1740 98),(R u124 Z3114 124)⟩,⟨(R (R Z375 u16 16) u40 40),(R (R Z1154 u31 31) u55 55),Z2083,Z3488⟩,⟨Z573,(R u18 Z1308 18),Z2324,Z3738⟩,⟨(R u80 Z711 80),(R (R Z1497 u95 95) u125 125),(R (R Z2722 u55 55) u61 61),Z3918⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4037,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1011 82),(R Z1824 u40 40),Z3221⟩,⟨(R u1 Z421 1),Z1190,(R u34 Z2131 34),Z3540⟩,⟨Z619,(R u59 Z1351 59),Z2362,Z3799⟩,⟨(R u80 Z805 80),Z1527,Z2778,Z3941⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3967,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R u65 Z862 65) 82),(R (R Z1628 u31 31) u64 64),Z2946⟩,⟨⟨Z289,Z4072,Z289,Z289⟩,Z1074,(R Z1899 u103 103),Z3333⟩,⟨Z492,Z1235,(R u107 Z2214 107),Z3619⟩,⟨Z648,(R u124 Z1424 124),(R u115 Z2525 115),Z3854⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3989,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 (R Z916 u66 66) 82),(R u98 (R u65 Z1694 65) 98),(R u124 Z3003 124)⟩,⟨⟨Z332,Z4128,Z332,Z332⟩,(R u82 Z1114 82),(R u98 Z1950 98),Z3427⟩,⟨(R u107 Z547 107),Z1280,Z2285,Z3682⟩,⟨Z670,Z1455,(R (R u115 Z2644 115) u123 123),Z3899⟩⟩,⟨⟨⟨Z172,Z4019,Z172,Z172⟩,(R u18 Z972 18),(R u39 Z1753 39),(R u124 (R Z3118 u123 123) 124)⟩,⟨(R u80 Z381 80),Z1161,(R u107 Z2094 107),Z3495⟩,⟨Z585,(R u82 Z1323 82),Z2329,Z3756⟩,⟨Z724,Z1501,Z2745,Z3922⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4045,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1038,(R u98 Z1829 98),(R Z3227 u125 125)⟩,⟨Z429,(R u56 Z1198 56),(R u98 Z2151 98),Z3560⟩,⟨Z624,(R Z1362 u31 31),Z2374,Z3806⟩,⟨(R u80 Z811 80),Z1532,Z2799,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3974,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z887 18),Z1643,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u39 Z304 39),Z4083,(R u39 Z304 39),(R u39 Z304 39)⟩,(R u18 Z1081 18),Z1905,Z3341⟩,⟨Z512,Z1254,(R (R u107 Z2221 107) u123 123),Z3635⟩,⟨Z653,Z1428,(R u34 (R u18 Z2560 18) 34),Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3997,(R u65 Z118 65),(R u65 Z118 65)⟩,Z949,(R u34 Z1720 34),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z347,Z4144,Z347,Z347⟩,(R u82 Z1121 82),(R (R (R (R u39 Z1982 39) u40 40) u47 47) u55 55),Z3452⟩,⟨(R u107 Z554 107),Z1288,(R (R Z2300 u47 47) u61 61),Z3697⟩,⟨(R Z694 u16 16),(R (R Z1473 u31 31) u61 61),(R u56 Z2666 56),Z3903⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4026,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z985 18),(R u115 (R u107 Z1792 107) 115),(R u124 (R Z3122 u123 123) 124)⟩,⟨(R u80 Z396 80),(R (R Z1179 u95 95) u119 119),(R u107 Z2106 107),Z3506⟩,⟨(R Z590 u16 16),(R u82 Z1331 82),(R u48 Z2333 48),Z3761⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1507,(R Z2751 u125 125),Z3927⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4051,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1051,(R u98 Z1841 98),(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127)⟩,⟨(R u65 Z443 65),Z1210,(R u98 Z2158 98),Z3589⟩,⟨Z628,Z1381,(R Z2378 u112 112),Z3817⟩,⟨(R u80 Z820 80),Z1536,(R u56 Z2872 56),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3981,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z902 82),(R Z1654 u95 95),Z2965⟩,⟨⟨(R u39 Z310 39),Z4093,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u18 Z1089 18),(R u98 Z1932 98),Z3359⟩,⟨Z520,Z1264,(R u48 Z2241 48),Z3642⟩,⟨Z658,(R u124 Z1433 124),(R u98 (R u82 Z2586 82) 98),Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4007,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u115 Z953 115),(R u98 Z1732 98),(R u124 Z3110 124)⟩,⟨⟨(R Z351 u103 103),Z4152,(R Z351 u103 103),(R Z351 u103 103)⟩,Z1135,(R (R (R Z2061 u103 103) u112 112) u120 120),Z3463⟩,⟨(R u107 Z558 107),(R u18 Z1302 18),Z2311,Z3726⟩,⟨(R u80 Z701 80),Z1490,(R u124 Z2693 124),Z3911⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4033,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1000 82),(R u34 Z1803 34),(R (R Z3199 u61 61) u64 64)⟩,⟨(R u1 Z411 1),Z1184,(R u34 Z2119 34),Z3524⟩,⟨(R u80 Z604 80),Z1341,(R u48 Z2344 48),Z3767⟩,⟨(R u80 Z754 80),Z1513,(R u56 Z2756 56),Z3935⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4058,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1058,(R u39 Z1866 39),Z3317⟩,⟨(R u65 Z450 65),Z1216,(R u107 Z2198 107),Z3602⟩,⟨Z633,(R (R Z1393 u95 95) u123 123),(R u127 Z2424 127),Z3828⟩,⟨(R (R u80 Z828 80) u112 112),Z1542,(R (R u56 (R (R Z2884 u40 40) u55 55) 56) u64 64),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3964,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 (R u1 Z838 1) 18),Z1552,Z2922⟩,⟨⟨Z283,Z4066,Z283,Z283⟩,Z1069,Z1887,Z3325⟩,⟨(R Z483 u2 2),(R Z1232 u120 120),(R u107 Z2207 107),Z3616⟩,⟨Z645,Z1406,(R (R u48 (R (R (R Z2460 u16 16) u40 40) u47 47) 48) u64 64),Z3847⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3986,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z910 82),(R u34 (R u1 Z1669 1) 34),(R u124 Z2995 124)⟩,⟨⟨Z328,Z4102,Z328,Z328⟩,(R u82 Z1108 82),(R u98 Z1943 98),Z3399⟩,⟨(R u107 Z542 107),Z1273,(R u107 Z2258 107),Z3661⟩,⟨Z665,(R u124 Z1440 124),(R u115 Z2636 115),Z3895⟩⟩,⟨⟨⟨Z150,Z4016,Z150,Z150⟩,Z964,(R u98 Z1742 98),(R u124 Z3115 124)⟩,⟨(R (R Z377 u16 16) u40 40),(R (R Z1155 u31 31) u55 55),(R Z2088 u43 43),Z3489⟩,⟨Z574,(R u82 Z1316 82),(R Z2325 u125 125),Z3739⟩,⟨(R u80 Z713 80),(R Z1498 u125 125),(R (R Z2724 u55 55) u61 61),Z3919⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4040,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1012 82),(R u98 Z1826 98),(R Z3224 u125 125)⟩,⟨(R u1 Z423 1),(R u56 Z1191 56),(R u34 Z2132 34),Z3542⟩,⟨Z620,(R u59 Z1356 59),Z2363,Z3800⟩,⟨(R u80 Z806 80),Z1528,Z2787,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3968,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 (R u65 Z864 65) 82),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2947⟩,⟨⟨Z293,Z4074,Z293,Z293⟩,Z1075,(R Z1900 u103 103),Z3335⟩,⟨(R Z509 u66 66),Z1236,(R (R u107 Z2217 107) u123 123),Z3620⟩,⟨Z650,Z1425,Z2539,Z3855⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3990,(R u1 Z103 1),(R u1 Z103 1)⟩,Z917,(R u98 (R u65 Z1695 65) 98),(R u124 Z3004 124)⟩,⟨⟨Z334,Z4130,Z334,Z334⟩,(R u82 Z1115 82),Z1955,Z3434⟩,⟨(R u107 Z548 107),Z1282,Z2294,Z3684⟩,⟨Z671,(R (R Z1469 u31 31) u61 61),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3900⟩⟩,⟨⟨⟨Z184,Z4020,Z184,Z184⟩,(R u18 Z974 18),(R (R Z1770 u43 43) u51 51),(R u124 (R Z3119 u123 123) 124)⟩,⟨(R u80 Z384 80),Z1167,Z2096,Z3496⟩,⟨(R Z586 u16 16),(R u82 Z1325 82),(R u48 Z2330 48),Z3758⟩,⟨Z735,Z1502,(R (R Z2747 u119 119) u125 125),Z3923⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4047,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1044,(R u98 Z1836 98),(R Z3228 u125 125)⟩,⟨(R u65 Z437 65),Z1199,(R u98 Z2152 98),Z3572⟩,⟨Z625,Z1369,Z2375,Z3808⟩,⟨(R u80 Z814 80),Z1533,(R Z2801 u120 120),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3976,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z890 18),(R u80 Z1646 80),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u39 Z307 39),Z4084,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u18 Z1083 18),(R u34 Z1910 34),Z3343⟩,⟨Z513,Z1259,(R (R u107 Z2222 107) u123 123),Z3637⟩,⟨Z654,(R u124 Z1429 124),(R u34 (R u18 Z2561 18) 34),Z3868⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3998,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u115 Z950 115),(R u34 (R Z1729 u2 2) 34),(R (R u59 (R (R Z3042 u43 43) u51 51) 59) u60 60)⟩,⟨⟨(R Z348 u103 103),Z4147,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1126,(R (R (R (R u39 Z1983 39) u40 40) u47 47) u55 55),Z3458⟩,⟨Z555,(R u18 Z1293 18),(R (R Z2302 u47 47) u61 61),Z3703⟩,⟨(R Z695 u16 16),Z1478,(R (R Z2671 u51 51) u60 60),Z3904⟩⟩,⟨⟨⟨Z194,Z4027,Z194,Z194⟩,(R u82 Z997 82),Z1799,Z3177⟩,⟨(R u80 Z399 80),(R (R Z1180 u95 95) u119 119),Z2109,Z3517⟩,⟨(R u80 Z596 80),(R u82 Z1332 82),Z2339,Z3762⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1509,(R (R Z2752 u119 119) u125 125),Z3930⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4052,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1052,Z1852,(R u127 (R u124 Z3291 124) 127)⟩,⟨(R u65 Z446 65),Z1211,(R u98 Z2160 98),Z3591⟩,⟨Z630,(R (R Z1389 u95 95) u123 123),(R Z2379 u112 112),Z3823⟩,⟨(R (R u80 Z825 80) u112 112),Z1539,(R (R u56 (R (R Z2880 u40 40) u55 55) 56) u64 64),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3982,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z903 82),Z1659,Z2972⟩,⟨⟨(R u39 Z315 39),Z4094,(R u39 Z315 39),(R u39 Z315 39)⟩,(R u18 Z1094 18),(R u98 Z1936 98),Z3373⟩,⟨Z529,Z1265,(R (R Z2247 u43 43) u60 60),Z3644⟩,⟨Z659,(R u124 Z1436 124),(R u98 (R u82 Z2587 82) 98),Z3877⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4008,(R u65 Z129 65),(R u65 Z129 65)⟩,Z960,(R u98 Z1735 98),(R u124 Z3111 124)⟩,⟨⟨(R Z352 u103 103),Z4159,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1141,(R (R (R Z2062 u103 103) u112 112) u120 120),Z3464⟩,⟨Z559,(R u18 Z1303 18),Z2317,Z3729⟩,⟨Z704,(R Z1494 u95 95),Z2700,Z3913⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4034,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1007 82),(R u34 Z1813 34),(R (R Z3200 u61 61) u64 64)⟩,⟨(R u1 Z415 1),(R u56 Z1186 56),(R u34 Z2125 34),Z3525⟩,⟨(R u80 Z610 80),(R u59 Z1345 59),(R u48 Z2345 48),Z3774⟩,⟨Z761,Z1515,Z2761,Z3937⟩⟩,⟨⟨⟨Z275,Z4060,Z275,Z275⟩,Z1059,(R u39 Z1867 39),Z3318⟩,⟨(R u65 Z452 65),Z1222,(R u107 Z2200 107),Z3604⟩,⟨Z634,Z1394,(R u127 (R u107 Z2427 107) 127),Z3829⟩,⟨(R (R u80 Z829 80) u112 112),Z1545,Z2912,Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3965,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u18 (R u1 Z840 1) 18),Z1606,(R u59 Z2926 59)⟩,⟨⟨Z287,Z4069,Z287,Z287⟩,Z1070,Z1888,Z3327⟩,⟨(R Z484 u2 2),(R Z1233 u120 120),(R u107 Z2209 107),Z3617⟩,⟨Z646,Z1411,Z2488,Z3850⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3987,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z912 82),(R u98 (R u65 Z1689 65) 98),Z2997⟩,⟨⟨Z329,Z4125,Z329,Z329⟩,(R u82 Z1109 82),(R u98 Z1948 98),Z3405⟩,⟨Z544,Z1274,(R u124 (R u107 Z2259 107) 124),Z3663⟩,⟨Z666,Z1441,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3896⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4017,(R Z164 u2 2),(R Z164 u2 2)⟩,Z970,(R u98 (R Z1745 u66 66) 98),(R u124 Z3116 124)⟩,⟨(R (R Z378 u16 16) u40 40),Z1156,(R u107 Z2091 107),Z3491⟩,⟨Z575,(R u82 Z1319 82),(R Z2326 u125 125),Z3741⟩,⟨Z716,(R (R Z1499 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),Z3920⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4042,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1021,(R u98 Z1827 98),(R Z3225 u125 125)⟩,⟨(R u1 Z424 1),(R u56 Z1192 56),(R u98 Z2145 98),Z3543⟩,⟨Z621,(R u59 Z1357 59),Z2364,Z3801⟩,⟨(R u80 Z808 80),Z1529,Z2788,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3971,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 (R u65 Z866 65) 82),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2948⟩,⟨⟨(R Z296 u66 66),Z4076,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1076,(R Z1901 u103 103),Z3337⟩,⟨(R Z510 u66 66),Z1247,(R (R u107 Z2219 107) u123 123),Z3632⟩,⟨Z651,Z1426,(R u34 (R u18 Z2551 18) 34),Z3857⟩⟩,⟨⟨⟨Z113,Z3991,Z113,Z113⟩,(R Z941 u51 51),(R u34 Z1714 34),(R u124 Z3007 124)⟩,⟨⟨Z340,Z4132,Z340,Z340⟩,(R u82 Z1119 82),(R u39 Z1971 39),Z3439⟩,⟨Z550,Z1285,(R (R Z2297 u47 47) u61 61),Z3686⟩,⟨Z679,(R (R Z1470 u31 31) u61 61),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3901⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4021,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u18 Z981 18),(R u115 (R u107 Z1780 107) 115),(R u124 (R Z3120 u123 123) 124)⟩,⟨(R u80 Z387 80),(R Z1176 u95 95),(R u107 Z2102 107),Z3498⟩,⟨(R Z587 u16 16),(R u82 Z1328 82),(R u48 Z2331 48),Z3759⟩,⟨(R (R Z746 u16 16) u47 47),Z1503,(R (R Z2748 u119 119) u125 125),Z3924⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4049,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1046,(R u98 Z1837 98),Z3229⟩,⟨(R u65 Z440 65),(R u56 Z1200 56),(R u98 Z2154 98),Z3575⟩,⟨Z626,Z1370,(R Z2376 u112 112),Z3809⟩,⟨(R u80 Z815 80),Z1534,(R Z2802 u120 120),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3978,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 (R Z900 u2 2) 18),(R u80 Z1649 80),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z308,Z4089,Z308,Z308⟩,(R u18 Z1087 18),(R u34 Z1911 34),Z3352⟩,⟨Z517,Z1260,Z2223,Z3639⟩,⟨Z656,(R u124 Z1430 124),(R u98 (R u82 Z2577 82) 98),Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4003,(R u65 Z126 65),(R u65 Z126 65)⟩,Z951,(R u98 Z1730 98),(R u124 Z3108 124)⟩,⟨⟨(R Z349 u103 103),Z4148,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1129,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3460⟩,⟨(R u107 Z556 107),(R u18 Z1296 18),Z2307,Z3706⟩,⟨(R u80 Z698 80),Z1479,(R u124 (R u115 Z2681 115) 124),Z3905⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4029,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z998 82),(R u34 Z1801 34),Z3197⟩,⟨Z402,(R (R Z1181 u95 95) u119 119),Z2115,Z3519⟩,⟨(R u80 Z597 80),(R u82 Z1334 82),(R u48 Z2341 48),Z3763⟩,⟨(R u80 Z751 80),Z1510,Z2753,Z3932⟩⟩,⟨⟨⟨Z244,Z4055,Z244,Z244⟩,Z1053,(R u39 Z1854 39),(R u127 Z3294 127)⟩,⟨(R u65 Z447 65),Z1213,(R u98 Z2163 98),Z3595⟩,⟨Z631,(R (R Z1390 u95 95) u123 123),(R Z2381 u112 112),Z3826⟩,⟨(R (R u80 Z826 80) u112 112),Z1540,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3954⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3983,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z906 82),(R u34 (R u1 Z1663 1) 34),(R Z2989 u60 60)⟩,⟨⟨(R u39 Z318 39),Z4097,(R u39 Z318 39),(R u39 Z318 39)⟩,(R u18 Z1095 18),(R u98 Z1937 98),Z3380⟩,⟨(R Z536 u43 43),Z1267,(R u124 (R u107 Z2252 107) 124),Z3647⟩,⟨Z660,Z1437,(R u115 Z2623 115),Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4011,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u115 Z961 115),(R u98 Z1736 98),(R u124 Z3112 124)⟩,⟨⟨Z353,Z4161,Z353,Z353⟩,(R (R Z1151 u31 31) u55 55),Z2064,Z3465⟩,⟨Z565,(R u18 Z1305 18),Z2320,Z3733⟩,⟨Z707,(R (R Z1495 u95 95) u125 125),Z2710,Z3915⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4035,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1009 82),(R u34 Z1814 34),(R (R Z3201 u61 61) u64 64)⟩,⟨(R u1 Z417 1),Z1187,(R u34 Z2126 34),Z3536⟩,⟨Z615,Z1349,Z2354,Z3793⟩,⟨(R Z776 u95 95),Z1516,(R u56 Z2767 56),Z3939⟩⟩,⟨⟨⟨Z277,Z4062,Z277,Z277⟩,Z1063,(R u39 Z1868 39),Z3319⟩,⟨Z455,Z1225,(R u107 Z2201 107),Z3613⟩,⟨Z637,Z1395,(R (R u48 (R (R Z2456 u40 40) u47 47) 48) u64 64),Z3830⟩,⟨Z830,Z1546,(R u59 Z2914 59),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3966,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 (R u65 Z859 65) 82),Z1617,(R u59 Z2928 59)⟩,⟨⟨Z288,Z4071,Z288,Z288⟩,Z1072,Z1898,Z3328⟩,⟨Z486,(R Z1234 u120 120),(R u107 Z2211 107),Z3618⟩,⟨Z647,Z1421,(R Z2512 u51 51),Z3852⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3988,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z914 82),(R u98 (R u65 Z1692 65) 98),Z2998⟩,⟨⟨Z331,Z4126,Z331,Z331⟩,(R u82 Z1113 82),(R u98 Z1949 98),Z3417⟩,⟨(R u107 Z545 107),Z1277,Z2276,Z3680⟩,⟨Z669,Z1447,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3897⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4018,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z971 18),Z1746,(R u124 Z3117 124)⟩,⟨(R (R Z379 u16 16) u40 40),Z1158,(R u107 Z2093 107),Z3493⟩,⟨Z581,(R u82 Z1322 82),(R Z2328 u125 125),Z3745⟩,⟨Z722,Z1500,Z2733,Z3921⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4043,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1023,(R u98 Z1828 98),(R Z3226 u125 125)⟩,⟨(R u1 Z426 1),(R u56 Z1197 56),(R u98 Z2148 98),Z3553⟩,⟨Z622,(R u59 Z1361 59),Z2365,Z3803⟩,⟨(R u80 Z809 80),Z1530,Z2789,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3973,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z886 18),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2958⟩,⟨⟨Z300,Z4078,Z300,Z300⟩,(R u18 Z1077 18),(R Z1904 u103 103),Z3339⟩,⟨(R Z511 u66 66),Z1248,(R (R u107 Z2220 107) u123 123),Z3633⟩,⟨Z652,(R u124 Z1427 124),(R u34 (R u18 Z2557 18) 34),Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3992,(R u65 Z117 65),(R u65 Z117 65)⟩,Z948,(R u34 Z1719 34),Z3016⟩,⟨⟨Z343,Z4143,Z343,Z343⟩,(R u82 Z1120 82),(R (R (R (R u39 Z1979 39) u40 40) u47 47) u55 55),Z3445⟩,⟨(R u107 Z551 107),Z1286,(R (R Z2299 u47 47) u61 61),Z3688⟩,⟨Z681,(R (R Z1471 u31 31) u61 61),Z2647,Z3902⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4024,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z983 18),(R u107 Z1781 107),(R u124 (R Z3121 u123 123) 124)⟩,⟨(R u80 Z388 80),(R (R Z1177 u95 95) u119 119),(R u107 Z2103 107),Z3500⟩,⟨(R Z588 u16 16),(R u82 Z1329 82),(R u48 Z2332 48),Z3760⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1504,(R (R Z2750 u119 119) u125 125),Z3925⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4050,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1048,(R u98 Z1839 98),(R u127 Z3251 127)⟩,⟨(R u65 Z441 65),(R u56 Z1202 56),(R u98 Z2157 98),Z3579⟩,⟨Z627,Z1375,(R Z2377 u112 112),Z3813⟩,⟨(R u80 Z817 80),Z1535,(R Z2805 u120 120),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3980,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z901 82),(R u80 Z1652 80),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u39 Z309 39),Z4090,(R u39 Z309 39),(R u39 Z309 39)⟩,(R u18 Z1088 18),(R u34 Z1922 34),Z3355⟩,⟨Z518,Z1262,(R u48 Z2236 48),Z3641⟩,⟨Z657,Z1432,(R u98 (R u82 Z2583 82) 98),Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4004,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u115 Z952 115),(R u98 Z1731 98),(R u124 Z3109 124)⟩,⟨⟨(R Z350 u103 103),Z4151,(R Z350 u103 103),(R Z350 u103 103)⟩,Z1132,(R (R (R Z2058 u103 103) u112 112) u120 120),Z3462⟩,⟨(R u107 Z557 107),(R u18 Z1299 18),Z2309,Z3725⟩,⟨(R u80 Z700 80),Z1481,(R u124 (R u115 Z2682 115) 124),Z3908⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4031,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z999 82),(R u34 Z1802 34),(R (R Z3198 u61 61) u64 64)⟩,⟨Z406,Z1182,Z2117,Z3521⟩,⟨(R u80 Z603 80),Z1337,(R u48 Z2343 48),Z3764⟩,⟨(R u80 Z752 80),Z1512,(R u56 Z2755 56),Z3933⟩⟩,⟨⟨⟨Z247,Z4057,Z247,Z247⟩,Z1057,(R u39 Z1855 39),(R u127 (R u124 Z3297 124) 127)⟩,⟨(R u65 Z449 65),Z1214,(R u107 Z2197 107),Z3596⟩,⟨Z632,(R (R Z1392 u95 95) u123 123),(R u127 (R u107 Z2420 107) 127),Z3827⟩,⟨(R (R u80 Z827 80) u112 112),Z1541,(R (R u56 (R (R Z2883 u40 40) u55 55) 56) u64 64),Z3956⟩⟩⟩,⟨⟨⟨⟨Z88,Z3984,Z88,Z88⟩,(R u82 Z907 82),(R u34 (R u1 Z1666 1) 34),(R u124 Z2992 124)⟩,⟨⟨(R u39 Z319 39),Z4098,(R u39 Z319 39),(R u39 Z319 39)⟩,(R u82 Z1103 82),(R u98 Z1938 98),Z3395⟩,⟨Z539,Z1268,(R u107 Z2253 107),Z3651⟩,⟨Z663,(R u124 Z1438 124),(R u115 Z2624 115),Z3879⟩⟩,⟨⟨⟨Z139,Z4012,Z139,Z139⟩,(R u115 Z962 115),(R u98 Z1739 98),(R u124 Z3113 124)⟩,⟨⟨Z356,Z4166,Z356,Z356⟩,(R (R Z1153 u31 31) u55 55),Z2070,Z3467⟩,⟨Z568,(R u18 Z1306 18),(R Z2323 u125 125),Z3735⟩,⟨(R u80 Z709 80),(R (R Z1496 u95 95) u125 125),(R (R Z2721 u55 55) u61 61),Z3917⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4036,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1010 82),(R u34 Z1815 34),Z3220⟩,⟨(R u1 Z420 1),(R u56 Z1189 56),(R u34 Z2128 34),Z3538⟩,⟨Z618,(R u59 Z1350 59),Z2361,Z3794⟩,⟨(R u80 Z804 80),Z1525,(R u56 Z2768 56),Z3940⟩⟩,⟨⟨⟨Z281,Z4064,Z281,Z281⟩,Z1064,Z1877,Z3321⟩,⟨Z459,(R Z1230 u120 120),(R u107 Z2203 107),Z3614⟩,⟨Z638,Z1399,(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z3831⟩,⟨(R u18 (R u1 Z833 1) 18),Z1547,(R u59 Z2915 59),Z3962⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
