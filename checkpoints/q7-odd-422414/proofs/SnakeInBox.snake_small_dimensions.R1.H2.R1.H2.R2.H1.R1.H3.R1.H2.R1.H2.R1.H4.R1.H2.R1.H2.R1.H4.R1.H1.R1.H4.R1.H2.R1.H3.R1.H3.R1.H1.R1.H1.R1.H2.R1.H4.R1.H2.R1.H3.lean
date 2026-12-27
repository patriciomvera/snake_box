import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2568015 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3482023) (lf 90119) (lf 90119)) (lf 335911) (lf 50033081294923) (lf 1925227)) (node (node (lf 25840603750407) (lf 15369175064) (lf 25840603750407) (lf 25840603750407)) (lf 97318524510351) (lf 16174948559) (lf 16443662547)) (node (node (lf 47832447049751) (lf 16241680498) (lf 47832447049751) (lf 47832447049751)) (lf 16443154581) (lf 118211661586583) (lf 3162371)) (node (node (lf 8117414155484147122316) (lf 126458199326806) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100906021037) (lf 139103053652125) (lf 3440961))) (node (node (node (lf 4765048839) (lf 3473785) (lf 4765048839) (lf 4765048839)) (lf 58827831877675) (lf 981897982156300426) (lf 62129722712109)) (node (node (lf 113811198828687) (lf 10469810204) (lf 113811198828687) (lf 113811198828687)) (lf 7583703085) (lf 50033618214931) (lf 112434676557187076642734132)) (node (node (lf 7896026205551489900690) (lf 133052584837166) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 991287) (lf 119311441666201) (lf 3522833)) (node (node (lf 10671562897) (lf 15704342629) (lf 10671562897) (lf 10671562897)) (lf 1745097) (lf 133606435250403) (lf 3440975))) (node (node (node (lf 92919001391241) (lf 83572547584016) (lf 92919001391241) (lf 92919001391241)) (lf 129205167022219) (lf 15906513101) (lf 9298240007368016167116)) (node (node (lf 3422773267) (lf 119857371365406) (lf 3422773267) (lf 3422773267)) (lf 1466419) (lf 1744981) (lf 66528306077785)) (node (node (lf 32437539397643) (lf 113262180548666) (lf 32437539397643) (lf 32437539397643)) (lf 1414163272303001642) (lf 121510733373595) (lf 3309861)) (node (node (lf 1859747) (lf 133056611369066) (lf 1859747) (lf 1859747)) (lf 118211393167559) (lf 56631493189671) (lf 3391835))) (node (node (node (lf 13624270987) (lf 131951059927056) (lf 13624270987) (lf 13624270987)) (lf 15906218155) (lf 114363102478478) (lf 132506789224625)) (node (node (lf 99516071190675) (lf 13825064995) (lf 99516071190675) (lf 99516071190675)) (lf 133603213631667) (lf 9003002018649834406036) (lf 139104664395965)) (node (node (lf 120407194820755) (lf 16107044931) (lf 120407194820755) (lf 120407194820755)) (lf 4094124077) (lf 12839352759550854397980) (lf 3309875)) (node (lf 56628540153895) (lf 5973352521) (lf 62129454243913) (lf 3309929)))) (node (node (node (node (lf 1335431) (lf 3424627) (lf 1335431) (lf 1335431)) (lf 335881) (lf 58829174300683) (lf 1630362445917274154)) (node (node (lf 113809185431691) (lf 133051108442136) (lf 113809185431691) (lf 113809185431691)) (lf 96768768688294) (lf 14027432081) (lf 16309313747)) (node (node (lf 118207768879251) (lf 16912769148) (lf 118207768879251) (lf 118207768879251)) (lf 3691405335) (lf 1777753) (lf 3260675)) (node (node (lf 1288046537603203086) (lf 14362280022) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 851282596235411612) (lf 6376087583) (lf 3178821))) (node (node (node (lf 13355786375) (lf 3391869) (lf 13355786375) (lf 13355786375)) (lf 58827831861259) (lf 5436448843) (lf 68727060930605)) (node (node (lf 1187857) (lf 131951865233436) (lf 1187857) (lf 1187857)) (lf 91882494582086001678942224) (lf 102158438020455122562727954) (lf 1135041812513980628)) (node (node (lf 1253401) (lf 12214362166) (lf 1253401) (lf 1253401)) (lf 991285) (lf 1794139) (lf 3375389)) (node (node (lf 1286297) (lf 16241279077) (lf 1286297) (lf 1286297)) (lf 1876181) (lf 1876069) (lf 3244369))) (node (node (node (lf 900812294652559497) (lf 10939924496) (lf 900812294652559497) (lf 900812294652559497)) (lf 8633913990596238000266) (lf 1695823) (lf 1974385)) (node (node (lf 12013707411) (lf 128653464518686) (lf 12013707411) (lf 12013707411)) (lf 63225475784723) (lf 6241853525) (lf 8658034777)) (node (node (lf 32437673615371) (lf 15369453626) (lf 32437673615371) (lf 32437673615371)) (lf 103916399648939) (lf 120960977617050) (lf 3162411)) (node (node (lf 1417379) (lf 16107110512) (lf 1417379) (lf 1417379)) (lf 127008023109831) (lf 1612345298024710182) (lf 3539291))) (node (node (node (lf 774704907479523466) (lf 85772107743256) (lf 774704907479523466) (lf 774704907479523466)) (lf 15906349229) (lf 62127843434573) (lf 132506722107568)) (node (node (lf 954862087519248530) (lf 14630469667) (lf 954862087519248530) (lf 954862087519248530)) (lf 1482805) (lf 48934106587159) (lf 139104597278908)) (node (node (lf 120409073868947) (lf 119860592590926) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860085) (lf 14832853149) (lf 3506487)) (node (lf 88858040197222780681601030) (lf 14027399367) (lf 66528037642313) (lf 3441003)))) (node (node (node (node (lf 89070240874630) (lf 3277173) (lf 89070240874630) (lf 89070240874630)) (lf 15637749927) (lf 99740291233316286277107722) (lf 129207851638955)) (node (node (lf 113810124972175) (lf 10469269532) (lf 113810124972175) (lf 113810124972175)) (lf 1450033) (lf 132505178546321) (lf 1099011914909499570)) (node (node (lf 118207768879239) (lf 113261375242286) (lf 118207768879239) (lf 118207768879239)) (lf 100617327796375) (lf 66526426882073) (lf 3350935)) (node (node (lf 10551960965571011592206) (lf 126458467762266) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 581699) (lf 14832836817) (lf 3342661))) (node (node (node (lf 11208417415) (lf 3539325) (lf 11208417415) (lf 11208417415)) (lf 102816082665643) (lf 6241787981) (lf 139104396091627)) (node (node (lf 11879456911) (lf 10603487262) (lf 11879456911) (lf 11879456911)) (lf 132503030849705) (lf 120410819158163) (lf 1990887)) (node (node (lf 10268893333) (lf 12214640694) (lf 10268893333) (lf 10268893333)) (lf 991257) (lf 51133398212635) (lf 3440927)) (node (node (lf 1335331) (lf 16912449637) (lf 1335331) (lf 1335331)) (lf 56630151028807) (lf 958565) (lf 3342675))) (node (node (node (lf 5033287691) (lf 9664225296) (lf 5033287691) (lf 5033287691)) (lf 3020251149) (lf 12322848423588720590862) (lf 13577380161132188991568)) (node (node (lf 14161207443) (lf 138549069316126) (lf 14161207443) (lf 14161207443)) (lf 63225878437907) (lf 14564368595) (lf 68727329366109)) (node (node (lf 85232590957988797898440714) (lf 133053390143546) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 846779546229620890) (lf 1810525) (lf 3408175)) (node (node (lf 1876137) (lf 16912449656) (lf 1876137) (lf 1876137)) (lf 963883583378350214) (lf 128108608413863) (lf 3309923))) (node (node (node (lf 17043571204107) (lf 95667712540696) (lf 17043571204107) (lf 17043571204107)) (lf 26941189349391) (lf 62127843434513) (lf 64329148555315)) (node (node (lf 17044108140551) (lf 1876131) (lf 17044108140551) (lf 17044108140551)) (lf 499765) (lf 12617996333166656897094) (lf 1056863)) (node (node (lf 8043618171440365453450) (lf 128656685744206) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 4094074909) (lf 121510733389981) (lf 3391803)) (node (lf 127005338443943) (lf 14564335817) (lf 132506789404873) (lf 3178861)))) (node (node (node (node (lf 2617368583) (lf 3375481) (lf 2617368583) (lf 2617368583)) (lf 1044931881915957384) (lf 129207314800843) (lf 129207784521898)) (node (node (lf 113811198697611) (lf 10469531676) (lf 113811198697611) (lf 113811198697611)) (lf 3288719377) (lf 63227757764691) (lf 66528306159669)) (node (node (lf 118209782210711) (lf 15369355310) (lf 118209782210711) (lf 118209782210711)) (lf 100617260679318) (lf 14564384981) (lf 3547567)) (node (node (lf 87421577519247) (lf 14630715482) (lf 87421577519247) (lf 87421577519247)) (lf 630857) (lf 14765719760) (lf 3244363))) (node (node (node (lf 9740205152083657170950) (lf 3441023) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 129205167038635) (lf 14832738507) (lf 139104127639725)) (node (node (lf 3422724115) (lf 102265185058846) (lf 3422724115) (lf 3422724115)) (lf 797232803100295312) (lf 981902380739747986) (lf 1892535)) (node (node (lf 17044376608779) (lf 131953610063926) (lf 17044376608779) (lf 17044376608779)) (lf 33539064487979) (lf 12765570287955624935450) (lf 3178789)) (node (node (lf 811043) (lf 133056342933606) (lf 811043) (lf 811043)) (lf 56630151012359) (lf 2007269) (lf 3473751))) (node (node (node (lf 11476770955) (lf 9664503824) (lf 11476770955) (lf 11476770955)) (lf 7315365933) (lf 114912858267791) (lf 111225898279994892218925104)) (node (node (lf 7748434236364146507923) (lf 12215148598) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816619602099) (lf 16443449557) (lf 14020102025498824900668)) (node (node (lf 102814874558603) (lf 14630469699) (lf 102814874558603) (lf 102814874558603)) (lf 846779546229620890) (lf 51133398229021) (lf 3211569)) (node (lf 1026919682631073954) (lf 1646665) (lf 15503777959) (lf 3424615))) (node (node (node (lf 43432789811215) (lf 113259898847256) (lf 43432789811215) (lf 43432789811215)) (lf 1360113478899417102) (lf 114912858316945) (lf 1666395641519816754)) (node (node (lf 30238650327059) (lf 15704809578) (lf 30238650327059) (lf 30238650327059)) (lf 12148170901) (lf 119311441748167) (lf 1056893)) (node (node (lf 10478164998020038606860) (lf 138552290541646) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 8389107741) (lf 16980353229) (lf 3522875)) (node (lf 127005338427527) (lf 14564270217) (lf 1080992019110461640) (lf 3375473))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3539313) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046766631) (lf 58829174317131) (lf 58830516477995)) (node (node (lf 43432789794823) (lf 126454038577176) (lf 43432789794823) (lf 43432789794823)) (lf 97318524477583) (lf 14027448465) (lf 16443662515)) (node (node (lf 84023517546404981246148614) (lf 983075) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1098981675319574676) (lf 14430134423) (lf 3187075)) (node (node (lf 1302559) (lf 128657222615126) (lf 1302559) (lf 1302559)) (lf 139100906021021) (lf 9298154428528259072156) (lf 3473729))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (lf 32438747488267) (lf 1053955576194228362) (lf 68726792478797)) (node (node (lf 6420178585566483398790) (lf 15369207836) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 3288670225) (lf 63227757748243) (lf 139104664576213)) (node (node (lf 7896026202252887867526) (lf 11677925422) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8120623145) (lf 14564368537) (lf 3178773)) (node (node (lf 1302681) (lf 15705350250) (lf 1302681) (lf 1302681)) (lf 1876169) (lf 1053968771944571042) (lf 3457359))) (node (node (node (lf 756688309946753158) (lf 85771570872336) (lf 756688309946753158) (lf 756688309946753158)) (lf 6862972516324592599178) (lf 15906611405) (lf 8855504637150434525356)) (node (node (lf 5570256915) (lf 10604027934) (lf 5570256915) (lf 5570256915)) (lf 32439284441139) (lf 5973385299) (lf 8121131113)) (node (node (lf 50031738724379) (lf 117660227125306) (lf 50031738724379) (lf 50031738724379)) (lf 1414163272303001626) (lf 120410684874907) (lf 3326245)) (node (node (lf 368681) (lf 15704457322) (lf 368681) (lf 368681)) (lf 127007486189767) (lf 1612345848116297798) (lf 3440987))) (node (node (node (lf 11476885643) (lf 133050571571216) (lf 11476885643) (lf 11476885643)) (lf 12685025453) (lf 114363102445710) (lf 132506990739664)) (node (node (lf 117108257235091) (lf 13825761358) (lf 117108257235091) (lf 117108257235091)) (lf 133603213598867) (lf 1761367) (lf 139104127525053)) (node (node (lf 102815008776331) (lf 16241279043) (lf 102815008776331) (lf 102815008776331)) (lf 4094124061) (lf 14832853205) (lf 3359031)) (node (lf 30239724199943) (lf 7047094345) (lf 62129454243881) (lf 3342697)))) (node (node (node (node (lf 1204363) (lf 3473779) (lf 1204363) (lf 1204363)) (lf 860201) (lf 58829979607051) (lf 1630361895557480490)) (node (node (lf 96216999387271) (lf 10201530392) (lf 96216999387271) (lf 96216999387271)) (lf 96768768688270) (lf 132505178579089) (lf 16309313715)) (node (node (lf 87421443301511) (lf 100067235512366) (lf 87421443301511) (lf 87421443301511)) (lf 3691307031) (lf 66526426882133) (lf 3285391)) (node (node (lf 1288081172555055126) (lf 138552827412566) (lf 1288081172555055126) (lf 1288081172555055126)) (lf 1135011022027194524) (lf 6376054863) (lf 3195205))) (node (node (node (lf 10134610055) (lf 3416479) (lf 10134610055) (lf 10134610055)) (lf 90067113590792198824411146) (lf 6241755211) (lf 110016382146554406048989228)) (node (node (lf 10035389090457605750796) (lf 133051376877596) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 97318524526737) (lf 120410953392339) (lf 1135041812513980596)) (node (node (lf 1677910037) (lf 113261912113206) (lf 1677910037) (lf 1677910037)) (lf 8120606745) (lf 52233044189267) (lf 3522845)) (node (node (lf 1286289) (lf 16242221170) (lf 1286289) (lf 1286289)) (lf 125358554317000) (lf 827491) (lf 3342673))) (node (node (node (lf 1138699) (lf 95667175669776) (lf 1138699) (lf 1138699)) (lf 1417261) (lf 43435743043599) (lf 62129722695761)) (node (node (lf 14161191059) (lf 131951999451166) (lf 14161191059) (lf 14161191059)) (lf 32439284424723) (lf 7852466261) (lf 8121032793)) (node (node (lf 50029859659787) (lf 126456320278586) (lf 50029859659787) (lf 50029859659787)) (lf 103916399648923) (lf 120960977551514) (lf 3244331)) (node (node (lf 1482915) (lf 138554572243056) (lf 1482915) (lf 1482915)) (lf 118211393151111) (lf 15638257891) (lf 3342685))) (node (node (node (lf 918828891648401546) (lf 86871619387416) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906218125) (lf 44535523155985) (lf 1085497268139327664)) (node (node (lf 954862087519273109) (lf 14631067738) (lf 954862087519273109) (lf 954862087519273109)) (lf 434227) (lf 52232775721031) (lf 139104060407996)) (node (node (lf 120409073868939) (lf 13825253454) (lf 120409073868939) (lf 120409073868939)) (lf 33539064438813) (lf 139103053766869) (lf 3522871)) (node (lf 88859811120682653817520134) (lf 14564270279) (lf 66528037642281) (lf 3457387)))) (node (node (node (node (lf 1105927) (lf 3309941) (lf 1105927) (lf 1105927)) (lf 11879653513) (lf 120410416455883) (lf 129758144512202)) (node (node (lf 113811198713999) (lf 95667980976156) (lf 113811198713999) (lf 113811198713999)) (lf 3288719405) (lf 16174948497) (lf 2007157)) (node (node (lf 100615985488019) (lf 117659421818926) (lf 100615985488019) (lf 100615985488019)) (lf 12282388647) (lf 66526426865689) (lf 3449251)) (node (node (lf 10671579287) (lf 128657491050586) (lf 10671579287) (lf 10671579287)) (lf 614467) (lf 1810649) (lf 3211591))) (node (node (node (lf 13355901063) (lf 3359103) (lf 13355901063) (lf 13355901063)) (lf 96218878664843) (lf 7315529805) (lf 132507057873101)) (node (node (lf 14027202705) (lf 10940039198) (lf 14027202705) (lf 14027202705)) (lf 132503030849681) (lf 133605361377491) (lf 1990871)) (node (node (lf 972861642219094152) (lf 15369420854) (lf 972861642219094152) (lf 972861642219094152)) (lf 8120508441) (lf 50033349713947) (lf 3473695)) (node (node (lf 319523) (lf 16913309820) (lf 319523) (lf 319523)) (lf 56630687899719) (lf 1876195) (lf 3359063))) (node (node (node (lf 2885902347) (lf 113259361976336) (lf 2885902347) (lf 2885902347)) (lf 7315234859) (lf 12322848423038629232654) (lf 13577380161132188991536)) (node (node (lf 12013756563) (lf 11677319203) (lf 12013756563) (lf 12013756563)) (lf 92484965266054652776169490) (lf 14832804051) (lf 68727329366077)) (node (node (lf 102815008792731) (lf 12483231802) (lf 102815008792731) (lf 102815008792731)) (lf 103366643826858) (lf 68725718605909) (lf 3457327)) (node (lf 1482925) (lf 1035941177416278150) (lf 15504007367) (lf 3342691))) (node (node (node (lf 17043571204103) (lf 100065759117336) (lf 17043571204103) (lf 17043571204103)) (lf 26941189316623) (lf 12396576851988690042896) (lf 64329148424243)) (node (node (lf 30238650343447) (lf 15435874339) (lf 30238650343447) (lf 30238650343447)) (lf 958517) (lf 12617996333166656897046) (lf 25636634718)) (node (node (lf 8043618172539877081226) (lf 131955220676686) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 8389107765) (lf 139103053766813) (lf 3440955)) (node (lf 100616656707719) (lf 15638077641) (lf 132506789404841) (lf 3244397)))) (node (node (node (node (lf 4764852231) (lf 3408249) (lf 4764852231) (lf 4764852231)) (lf 1400875) (lf 120410416439435) (lf 1941613)) (node (node (lf 96217938911367) (lf 113260167282716) (lf 96217938911367) (lf 96217938911367)) (lf 7583703087) (lf 63228026200147) (lf 68727329415253)) (node (node (lf 118209782145159) (lf 126455514972206) (lf 118209782145159) (lf 118209782145159)) (lf 450613) (lf 119311441764505) (lf 3383707)) (node (node (lf 87421510402190) (lf 138553095848026) (lf 87421510402190) (lf 87421510402190)) (lf 696397) (lf 1859683) (lf 3342667))) (node (node (node (lf 92918464454791) (lf 3473791) (lf 92918464454791) (lf 92918464454791)) (lf 102816082649227) (lf 15906480331) (lf 139104396091597)) (node (node (lf 1812127763) (lf 10603749406) (lf 1812127763) (lf 1812127763)) (lf 1080961229026328720) (lf 1089988771796639890) (lf 1761463)) (node (node (lf 32437673631771) (lf 133053121708086) (lf 32437673631771) (lf 32437673631771)) (lf 33539064487963) (lf 12765570287405265141786) (lf 3195173)) (node (node (lf 1368227) (lf 15436021862) (lf 1368227) (lf 1368227)) (lf 56630687883271) (lf 1892455) (lf 3490135))) (node (node (node (lf 13624254603) (lf 15369109520) (lf 13624254603) (lf 13624254603)) (lf 11879686315) (lf 113813078204559) (lf 132507057856721)) (node (node (lf 1220629) (lf 12482723875) (lf 1220629) (lf 1220629)) (lf 102816485367955) (lf 16443482325) (lf 14020102025498824769596)) (node (node (lf 120407060603019) (lf 1876035) (lf 120407060603019) (lf 120407060603019)) (lf 102816283967642) (lf 68725718605853) (lf 3309873)) (node (lf 1368103) (lf 5436416071) (lf 1044962122311188646) (lf 3457383))) (node (node (node (lf 43433863553039) (lf 117657945423896) (lf 43433863553039) (lf 43433863553039)) (lf 1360113478899384334) (lf 14027448521) (lf 1666395641519685682)) (node (node (lf 47830836371475) (lf 16107044899) (lf 47830836371475) (lf 47830836371475)) (lf 16443154611) (lf 14564384979) (lf 8658034801)) (node (node (lf 12684861595) (lf 119861129461846) (lf 12684861595) (lf 12684861595)) (lf 103916399665309) (lf 14832738461) (lf 3350935)) (node (lf 8486285992611741450374) (lf 15638012041) (lf 1080992019110461608) (lf 3408241))))) (node (node (node (node (node (lf 1138823) (lf 3359091) (lf 1138823) (lf 1138823)) (lf 401449) (lf 58829979639883) (lf 1630362445917470794)) (node (node (lf 43433863667727) (lf 128653061865496) (lf 43433863667727) (lf 43433863667727)) (lf 96218744414351) (lf 132505178595473) (lf 134706483716307)) (node (node (lf 87421443301523) (lf 1335416) (lf 87421443301523) (lf 87421443301523)) (lf 1499191) (lf 14430036119) (lf 3195139)) (node (node (lf 17044242358287) (lf 131955757547606) (lf 17044242358287) (lf 17044242358287)) (lf 139100905971869) (lf 6376087639) (lf 3522881))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (lf 58827831894059) (lf 1053962173263995018) (lf 68726792478765)) (node (node (lf 7600770206283894702214) (lf 126454307012636) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 7583703081) (lf 63228026183699) (lf 134706483601589)) (node (node (lf 7896026205551489900678) (lf 138550143057966) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 8120623129) (lf 14564270233) (lf 3211543)) (node (node (lf 1302673) (lf 16107044965) (lf 1302673) (lf 1302673)) (lf 1745101) (lf 1089997568963535010) (lf 3490127))) (node (node (node (lf 900812294115631238) (lf 86871082516496) (lf 900812294115631238) (lf 900812294115631238)) (lf 8633913991695816810658) (lf 15906480269) (lf 9298226494919463764140)) (node (node (lf 5570453523) (lf 15369224222) (lf 5570453523) (lf 5570453523)) (lf 63225610018867) (lf 6241820755) (lf 8121131097)) (node (node (lf 32437673615379) (lf 119859250413626) (lf 32437673615379) (lf 32437673615379)) (lf 1414163272302936090) (lf 120960977617098) (lf 3162407)) (node (node (lf 10773348927599370633250) (lf 138554169589866) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 113812943986823) (lf 1612345848116297766) (lf 3473755))) (node (node (node (lf 13624369291) (lf 9664659472) (lf 13624369291) (lf 13624369291)) (lf 11879686285) (lf 113813011087502) (lf 132506990739632)) (node (node (lf 117110136316053) (lf 14362001443) (lf 117110136316053) (lf 117110136316053)) (lf 8929043885775664726162) (lf 52232775721043) (lf 139104597410012)) (node (node (lf 120407194820747) (lf 983107) (lf 120407194820747) (lf 120407194820747)) (lf 8389107771) (lf 14832853197) (lf 3408183)) (node (lf 56628540203047) (lf 7047159881) (lf 66527500755017) (lf 3359083)))) (node (node (node (node (lf 1335435) (lf 3506547) (lf 1335435) (lf 1335435)) (lf 11879653543) (lf 99739700883462732043010058) (lf 130307900334283)) (node (node (lf 113809185431687) (lf 138548666662936) (lf 113809185431687) (lf 113809185431687)) (lf 96768768655502) (lf 16174948553) (lf 16309182643)) (node (node (lf 100615985504407) (lf 102266258800686) (lf 100615985504407) (lf 100615985504407)) (lf 30239992635415) (lf 66526426882121) (lf 3293443)) (node (node (lf 1288081172555055118) (lf 14630559834) (lf 1288081172555055118) (lf 1288081172555055118)) (lf 499761) (lf 6376054815) (lf 3227973))) (node (node (node (lf 11208351879) (lf 3441021) (lf 11208351879) (lf 11208351879)) (lf 90068884478223274941366282) (lf 7315497035) (lf 110016824868412175078228012)) (node (node (lf 10035389090457605750792) (lf 10469965852) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 132503030849709) (lf 118211795902611) (lf 1103514964915290292)) (node (node (lf 5972893719) (lf 117659958689846) (lf 5972893719) (lf 5972893719)) (lf 335897) (lf 51133398278219) (lf 3359007)) (node (node (lf 1253521) (lf 983141) (lf 1253521) (lf 1253521)) (lf 1630279) (lf 860261) (lf 3162451))) (node (node (node (lf 1812062219) (lf 100065222246416) (lf 1812062219) (lf 1812062219)) (lf 3288703019) (lf 12322848423588720623686) (lf 62129722695729)) (node (node (lf 10403111059) (lf 133051511095326) (lf 10403111059) (lf 10403111059)) (lf 63225878470707) (lf 7852499029) (lf 13872528070710125199448)) (node (node (lf 50031738740763) (lf 128655343566906) (lf 50031738740763) (lf 50031738740763)) (lf 103916399583387) (lf 990912328639266970) (lf 3309867)) (node (node (lf 1417385) (lf 16241328242) (lf 1417385) (lf 1417385)) (lf 127007486173319) (lf 15638257863) (lf 3318163))) (node (node (node (lf 918828892453707914) (lf 10200834072) (lf 918828892453707914) (lf 918828892453707914)) (lf 1433647) (lf 62127843434569) (lf 1990771)) (node (node (lf 1237015) (lf 1876003) (lf 1237015) (lf 1237015)) (lf 4094074931) (lf 52232641470535) (lf 1139544861982818492)) (node (node (lf 6862900449933387776138) (lf 15369617486) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 68723570860077) (lf 121510733455517) (lf 3211577)) (node (lf 100617059377319) (lf 15638012103) (lf 108807751456828358694338600) (lf 3506539)))) (node (node (node (node (lf 2617319431) (lf 3342709) (lf 2617319431) (lf 2617319431)) (lf 15637815465) (lf 129206509478091) (lf 129758144512170)) (node (node (lf 96217938911371) (lf 100066027552796) (lf 96217938911371) (lf 96217938911371)) (lf 3288719401) (lf 8855378520966094717072) (lf 68727597867123)) (node (node (lf 118208171532435) (lf 119858445107246) (lf 118208171532435) (lf 118208171532435)) (lf 12282388631) (lf 66526426767385) (lf 3482023)) (node (node (lf 10671579279) (lf 131956025983066) (lf 10671579279) (lf 10671579279)) (lf 680003) (lf 1810641) (lf 3293511))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (lf 129204361732267) (lf 7315628109) (lf 132507057873069)) (node (node (lf 7674638247921714299016) (lf 95668115193886) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030833297) (lf 120410953375891) (lf 1990839)) (node (node (lf 1269787) (lf 126456051843126) (lf 1269787) (lf 1269787)) (lf 11511308763640348606488) (lf 12765570287955625001034) (lf 3490079)) (node (node (lf 352291) (lf 128658296356966) (lf 352291) (lf 352291)) (lf 56630687948871) (lf 1908965) (lf 3408215))) (node (node (node (lf 5033385995) (lf 117657408552976) (lf 5033385995) (lf 5033385995)) (lf 4094042157) (lf 114912858300615) (lf 13577380161132188794928)) (node (node (lf 14161240211) (lf 11678277678) (lf 14161240211) (lf 14161240211)) (lf 92487031301390908245950482) (lf 16443416787) (lf 68726792364093)) (node (node (lf 102814874558611) (lf 138550948364346) (lf 102814874558611) (lf 102814874558611)) (lf 103366643826842) (lf 51133398294557) (lf 3506479)) (node (lf 1876141) (lf 1035945575462789254) (lf 15504007335) (lf 3359079))) (node (node (node (lf 43431850270727) (lf 102264782405656) (lf 43431850270727) (lf 43431850270727)) (lf 25841409253391) (lf 14027448525) (lf 63228563054643)) (node (node (lf 47830836387863) (lf 15436374118) (lf 47830836387863) (lf 47830836387863)) (lf 7852236853) (lf 12617996333166656798742) (lf 8658067577)) (node (node (lf 10478020865789331144716) (lf 133054732320846) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 4094009373) (lf 16980353237) (lf 3473723)) (node (lf 100617059360903) (lf 14027399305) (lf 128108608430249) (lf 3342701)))) (node (node (node (node (lf 2617434119) (lf 3424633) (lf 2617434119) (lf 2617434119)) (lf 32438747504683) (lf 129206509461643) (lf 68727060930667)) (node (node (lf 113810124955783) (lf 117658213859356) (lf 113810124955783) (lf 113810124955783)) (lf 62125695688721) (lf 63227623530515) (lf 68727329415221)) (node (node (lf 6715326495144419672198) (lf 128654538260526) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 450601) (lf 14564384969) (lf 3293449)) (node (node (lf 10671595673) (lf 15435874405) (lf 10671595673) (lf 10671595673)) (lf 11953940565911115726914) (lf 63229100089443) (lf 3359055))) (node (node (node (lf 110510650499207) (lf 3506559) (lf 110510650499207) (lf 110510650499207)) (lf 129205167055019) (lf 13758980237) (lf 139104396091565)) (node (node (lf 3422740499) (lf 113260301500446) (lf 3422740499) (lf 3422740499)) (lf 1080961229026295952) (lf 1089990970819895442) (lf 133056343752886)) (node (node (lf 50029859676187) (lf 12214796342) (lf 50029859676187) (lf 50029859676187)) (lf 33539064422427) (lf 121510733439179) (lf 3227941)) (node (node (lf 1400995) (lf 138553901154406) (lf 1400995) (lf 1400995)) (lf 98530627489893313900199942) (lf 57731273482279) (lf 3211609))) (node (node (node (lf 10403045515) (lf 126453501706256) (lf 10403045515) (lf 10403045515)) (lf 12684992683) (lf 114363102478534) (lf 132507057856689)) (node (node (lf 10182981059645284720658) (lf 12483584058) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 133603213615283) (lf 14832803989) (lf 14020102025498287898684)) (node (node (lf 120409073885339) (lf 15435874371) (lf 120409073885339) (lf 120409073885339)) (lf 1548349) (lf 68725718556701) (lf 3162419)) (node (lf 30239724216359) (lf 5973286983) (lf 1908841) (lf 3506535))) (node (node (node (lf 25840603750411) (lf 119856968712216) (lf 25840603750411) (lf 25840603750411)) (lf 1360112928808026126) (lf 132505178595529) (lf 1666395090623021106)) (node (node (lf 30238650327047) (lf 16107462768) (lf 30238650327047) (lf 30238650327047)) (lf 12685058197) (lf 14564384967) (lf 1056889)) (node (node (lf 14832345243) (lf 14362124374) (lf 14832345243) (lf 14832345243)) (lf 139100906021045) (lf 16980353181) (lf 3375425)) (node (lf 8486322021408760414342) (lf 8560262142083443769480) (lf 1049465172316979368) (lf 3441009))))) (node (node (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (lf 7046832169) (lf 50033081278475) (lf 1630362445917470762)) (node (node (lf 96216999387275) (lf 131951596797976) (lf 96216999387275) (lf 96216999387275)) (lf 792729753094504590) (lf 16174948557) (lf 134706483585203)) (node (node (lf 100615582834835) (lf 16912449571) (lf 100615582834835) (lf 100615582834835)) (lf 3691405351) (lf 972895731106496662) (lf 3227907)) (node (node (lf 52228882915343) (lf 133055269191766) (lf 52228882915343) (lf 52228882915343)) (lf 139100905906333) (lf 6376087631) (lf 3547567))) (node (node (node (lf 11208302727) (lf 3375485) (lf 11208302727) (lf 11208302727)) (lf 58827026554891) (lf 1053962173398212746) (lf 68727060930637)) (node (node (lf 7600842263877932630150) (lf 128653330300956) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 7583703057) (lf 102157552558725185994768402) (lf 139104664330421)) (node (node (lf 7896026205551422750854) (lf 102266795671606) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 434201) (lf 977398781112287384) (lf 3244315)) (node (node (lf 10537345169) (lf 16108003440) (lf 10537345169) (lf 10537345169)) (lf 1876173) (lf 1089999767986790562) (lf 3539279))) (node (node (node (lf 900812294652502150) (lf 9663963152) (lf 900812294652502150) (lf 900812294652502150)) (lf 8633859947400709554314) (lf 8707854109071898132620) (lf 9298240007367613317292)) (node (node (lf 10403094675) (lf 126454441230366) (lf 10403094675) (lf 10403094675)) (lf 63225878454323) (lf 7852433491) (lf 70926621024345)) (node (node (lf 50029859659795) (lf 12483076154) (lf 50029859659795) (lf 50029859659795)) (lf 1414162721943142426) (lf 990912328639266970) (lf 3211559)) (node (node (lf 1384611) (lf 133057014022256) (lf 1384611) (lf 1384611)) (lf 127007083520135) (lf 1612345848116068390) (lf 3490139))) (node (node (node (lf 13624500363) (lf 138548129792016) (lf 13624500363) (lf 13624500363)) (lf 15906250925) (lf 1712209) (lf 132506990543024)) (node (node (lf 954862087250813074) (lf 14362632278) (lf 954862087250813074) (lf 954862087250813074)) (lf 8929061900174174208146) (lf 48934106587207) (lf 139104597409980)) (node (node (lf 120409073901723) (lf 117661569302606) (lf 120409073901723) (lf 120409073901723)) (lf 33539064504349) (lf 16980353243) (lf 3424567)) (node (lf 56628003266567) (lf 5973286921) (lf 66527500754985) (lf 3391851)))) (node (node (node (node (lf 1335443) (lf 3539315) (lf 1335443) (lf 1335443)) (lf 11342766217) (lf 99740291179273090748661770) (lf 130307900137643)) (node (node (lf 96217938927759) (lf 86871887822876) (lf 96217938927759) (lf 96217938927759)) (lf 96218677297294) (lf 14027399313) (lf 133605898215603)) (node (node (lf 100615582834823) (lf 11677491246) (lf 100615582834823) (lf 100615582834823)) (lf 1396146124410372118) (lf 48934106505241) (lf 3326211)) (node (node (lf 1288081172555022350) (lf 15369715802) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 175930450870320) (lf 6375989279) (lf 3293509))) (node (node (node (lf 13355835527) (lf 3473789) (lf 13355835527) (lf 13355835527)) (lf 90068884532266470469812234) (lf 5167996941) (lf 110016824881924623227781164)) (node (node (lf 10035389090457605734408) (lf 138548935098396) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 97318524493969) (lf 133605361361107) (lf 1135041811574325428)) (node (node (lf 5972893705) (lf 119858981978166) (lf 5972893705) (lf 5972893705)) (lf 991273) (lf 51133398278171) (lf 3408159)) (node (node (lf 86871888822416) (lf 1876088) (lf 86871888822416) (lf 86871888822416)) (lf 47834058006599) (lf 893029) (lf 3293523))) (node (node (node (lf 2885804043) (lf 102264245534736) (lf 2885804043) (lf 2885804043)) (lf 4094009387) (lf 12322848423588720623630) (lf 62129454063665)) (node (node (lf 12013723795) (lf 10604183582) (lf 12013723795) (lf 12013723795)) (lf 63225610002451) (lf 6241820693) (lf 2072701)) (node (node (lf 85231410240267290920763402) (lf 131953878499386) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 102816351084699) (lf 120410617757850) (lf 3359023)) (node (node (lf 1482921) (lf 138554706460786) (lf 1482921) (lf 1482921)) (lf 1035945575865450695) (lf 15638257831) (lf 3514795))) (node (node (node (lf 1171471) (lf 10939990040) (lf 1171471) (lf 1171471)) (lf 26941189349415) (lf 44535523123217) (lf 64329148555347)) (node (node (lf 17044108140563) (lf 1335397) (lf 17044108140563) (lf 17044108140563)) (lf 3557187605) (lf 47834326425623) (lf 1139544861982818492)) (node (node (lf 8043492070650799079562) (lf 126457662455886) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 68723570860061) (lf 139103053766861) (lf 3359035)) (node (lf 96218610196615) (lf 13490512009) (lf 108807751488355205353373736) (lf 3539307)))) (node (node (node (node (lf 1543626759) (lf 3252619) (lf 1543626759) (lf 1543626759)) (lf 15637749897) (lf 129207314784459) (lf 129758144315562)) (node (node (lf 113810124955787) (lf 102265050841116) (lf 113810124955787) (lf 113810124955787)) (lf 62125695688745) (lf 1728595) (lf 66528306159701)) (node (node (lf 100615985488007) (lf 11677769774) (lf 100615985488007) (lf 100615985488007)) (lf 12282290327) (lf 12691900403601361141784) (lf 3514795)) (node (node (lf 10671546511) (lf 133055537627226) (lf 10671546511) (lf 10671546511)) (lf 811075) (lf 1777873) (lf 3342663))) (node (node (node (lf 7305658333200028598407) (lf 3408255) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 102815948431499) (lf 14027432139) (lf 139104127639757)) (node (node (lf 1204243) (lf 100066161770526) (lf 1204243) (lf 1204243)) (lf 132503030800529) (lf 133605361344659) (lf 1892567)) (node (node (lf 17044376608787) (lf 128655075131446) (lf 17044376608787) (lf 17044376608787)) (lf 1531963) (lf 12765570287955625000986) (lf 3522847)) (node (node (lf 417827) (lf 131956831289446) (lf 417827) (lf 417827)) (lf 47834057990151) (lf 1941733) (lf 3424599))) (node (node (node (lf 5033517067) (lf 119856431841296) (lf 5033517067) (lf 5033517067)) (lf 7315267629) (lf 114912858300559) (lf 13577380161131920359472)) (node (node (lf 14161436819) (lf 12214255651) (lf 14161436819) (lf 14161436819)) (lf 92487031319405306755432466) (lf 14832836821) (lf 14020102025498824900700)) (node (node (lf 120407060603027) (lf 14362001475) (lf 120407060603027) (lf 120407060603027)) (lf 103366643761306) (lf 68725718605901) (lf 3522863)) (node (lf 1876149) (lf 1035945575865442438) (lf 127008828350631) (lf 3408231))) (node (node (node (lf 25840603766799) (lf 10201096216) (lf 25840603766799) (lf 25840603766799)) (lf 1360113478899417126) (lf 132505178595533) (lf 1666395641519816786)) (node (node (lf 47832447000599) (lf 15704342563) (lf 47832447000599) (lf 47832447000599)) (lf 12685058227) (lf 12617996332616565440534) (lf 8658067569)) (node (node (lf 10478164998020038606868) (lf 13825409102) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 8389107757) (lf 14832803997) (lf 3506491)) (node (lf 127005875364007) (lf 15638143177) (lf 132506789159081) (lf 3285391)))) (node (node (node (node (lf 4764917767) (lf 3449251) (lf 4764917767) (lf 4764917767)) (lf 58827026571307) (lf 129207314768011) (lf 62129722712141)) (node (node (lf 113811198697607) (lf 119857237147676) (lf 113811198697607) (lf 113811198697607)) (lf 3288702993) (lf 63228026216531) (lf 112434528969722038816768052)) (node (node (lf 7895918115861830975622) (lf 131953073193006) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 450585) (lf 14564384921) (lf 3490065)) (node (node (lf 1302685) (lf 15436914790) (lf 1302685) (lf 1302685)) (lf 1679561) (lf 106993846205060452603936802) (lf 3408207))) (node (node (node (lf 110511187370119) (lf 3539327) (lf 110511187370119) (lf 110511187370119)) (lf 129204361715851) (lf 14832771277) (lf 139104127393965)) (node (node (lf 5570224147) (lf 117658348077086) (lf 5570224147) (lf 5570224147)) (lf 1080961228892078224) (lf 1089990970954113170) (lf 70926621122649)) (node (node (lf 32437539397651) (lf 138550679928886) (lf 32437539397651) (lf 32437539397651)) (lf 32439015923739) (lf 121510733439131) (lf 3260709)) (node (node (lf 1466531) (lf 131957099724906) (lf 1466531) (lf 1466531)) (lf 98531217785703672605851654) (lf 57731273252903) (lf 3359067))) (node (node (node (lf 11476787339) (lf 128652524994576) (lf 11476787339) (lf 11476787339)) (lf 11611234445) (lf 936862535504150670) (lf 132507057660081)) (node (node (lf 86321931657363) (lf 1335363) (lf 86321931657363) (lf 86321931657363)) (lf 102816619585683) (lf 16443416725) (lf 139104664527069)) (node (node (lf 102815008776339) (lf 15704342595) (lf 102815008776339) (lf 102815008776339)) (lf 4094124085) (lf 68725718491165) (lf 3277107)) (node (lf 56628003282983) (lf 7047028807) (lf 66528037642343) (lf 3211625))) (node (node (node (lf 43432789794827) (lf 10201374744) (lf 43432789794827) (lf 43432789794827)) (lf 97318524510375) (lf 114912858284177) (lf 16443662563)) (node (node (lf 47830836371463) (lf 16241279011) (lf 47830836371463) (lf 47830836371463)) (lf 16443220149) (lf 14430134471) (lf 1056881)) (node (node (lf 121508719730837) (lf 15369683030) (lf 121508719730837) (lf 121508719730837)) (lf 103916399599773) (lf 139103053717661) (lf 3408193)) (node (lf 1384489) (lf 1663051) (lf 1080992018976014504) (lf 3457393))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x274e153829b1095 0x27561c883970b85 0x275e0d981b90b89 0x11824ecc3f10755) (w 0xfa423049db88ce 0xeb42e149dd88ca 0x27864e9865693bf 0x1f524f1c07704f1)) (q (w 0x20d439647d5906a 0x1df24f3c77d13cb 0x279c1c749e9906a 0x27b60a6818a93d7) (w 0x1e124f7c47908c1 0x4d41aa47858e32 0x27ce40f881c93e3 0x207c3fe49f58f02))) (q (q (w 0x14841d5481d903a 0x27de41a874e8a43 0x1b324fcc2a70cad 0x20f437949fb8bbe) (w 0x1cd44ffc71713fb 0x1bca501c18f1403 0x2064502c71b1066 0x170c3ea8818940f)) (q (w 0x1dba504c5df13f6 0x1f343a04a0b906a 0x28361ce81c50f1e 0x1724507c7150fb5) (w 0x284e50389fa9423 0x15123a7c9e90e9d 0x10dc4ec4a158832 0x20d43fc49d988c6)))) (q (q (q (w 0x1bcc32b8833142f 0x11fc1d54a198bbe 0x1c6439b447988f2 0x1cf440b87f288ff) (w 0x1c7a316c1c50c5a 0x8f4147471f8f9e 0x286e0f282768e6f 0x22a250ec9f70ff1)) (q (w 0xeb42314a1f86c6 0x281e50386cc9443 0x1192511c14d0319 0x177c4f049d993b2) (w 0x2896112827893c3 0x289e0df82e30021 0x1d72514c48308c5 0xb5439c875d9046))) (q (q (w 0x4640cd42d5838a 0xfb42e885fc9457 0xf4c23b83aa945b 0x18430b4a2f87d2) (w 0xd744f84a318516 0x97413086e693e3 0x28d6505877c9467 0x1e3251bc6310cc5)) (q (w 0x18c43094a39902e 0xe3c4f3818e9477 0x28fe1c18354947b 0x209a520c8e70021) (w 0x20043d14a438e36 0x1e963e787a4948b 0x1c4c3b34a478eaa 0x20a4415877e8e27))))) (q (q (q (q (w 0x2302524c38f0ecf 0x56c0084a4b8b0a 0x20d43df4a4d82ae 0x294638b8776949f) (w 0x1cbc529c82b0ee1 0x294652887c694ab 0x293646e8a4d1289 0x564475c8eb0021)) (q (w 0x2936526815d02aa 0x4252bca4f104d 0x23740084a599212 0x296e23d83aa91bb) (w 0x296a52ec3c908b9 0x20e43794a5b8aca 0x15e42ba83aa9073 0x15bc209854a94bf))) (q (q (w 0x146e28d852094c3 0x14862c3858b12f5 0x209a531c7150ea5 0x11d41d54a6593ee) (w 0x23442c6898a94cf 0x22f42c6896694d3 0x163c2c588be94d7 0x23c40084a6b94d6)) (q (w 0x20d43b148f18756 0x1ef4412878a8ec7 0x16bc3024a6d873a 0x1c5c3b44a6f8b56) (w 0x16dc2dc86e494e3 0x1ede40f87b694e7 0x29de27a8a758e62 0x1cb23d9c8350f65)))) (q (q (q (w 0x1104372472d942e 0xc3a53cc3ab0d5a 0x42538c73514e2 0x200441d48d991b2) (w 0x1d4e379875314f7 0x1c643ab4a7d84f6 0x1e863db87a08eaf 0x29fe49683211311)) (q (w 0x20a2540c56f0755 0x1c5c39a4a839056 0x1db4412873a950b 0x2840cd476d838a) (w 0x2a26050828a950f 0x1cd413d87170ea9 0xb5c385875e8e2f 0x239c0ec470b8e7e))) (q (q (w 0x1e241ce475592fe 0x16dc2dc86e691cf 0x26cc48481d89517 0x71438887429213) (w 0x1d0e20d854a8e23 0x66a546c0d10a91 0x57c4754a8f82ce 0xa22548c16702c6)) (q (w 0x2540cd4a93847a 0x57c0084a9582c6 0x8f430b4a9782c6 0x2a6e0b080109533) (w 0x1ed454ec82b0f81 0x2a8637a88d0953f 0x118a551c6fd119d 0x1bf44c44aa58782)))))) (q (q (q (q (q (w 0x2aa65228732954f 0x1c5c0c44aab88a2 0x13740bf80e88e2f 0x16344894aad85fa) (w 0x1840514aaf916a 0x25fa558c46308ba 0x63a559c8c50b1a 0x163c45a4ab594ee)) (q (w 0x292c45f4ab79222 0x16342c4897a9497 0x106c2a24a4b9496 0x2aee0fb828e9573) (w 0x2af64dc849f1321 0x2afe1b28363115d 0x1bcc1c789e91065 0x22924f4c3791067))) (q (q (w 0x2542560c94b06c6 0x2492561c8ab06c6 0x2662562c89306f2 0x171a563c8cf0b12) (w 0x163c4bb45c78bbe 0x16344c44ac9919e 0x1db419a4acb919e 0x23540084335935a)) (q (w 0x235647180108edb 0x2334471c59d1191 0x3a617c80e8959b 0x264567c23b0515) (w 0x28be517866895a3 0x17f20fdc1bb03f5 0x2b4e333866507e6 0x252c463813b1149)))) (q (q (q (w 0x20f63e7883c95ab 0xfdc33447358e6a 0x1c543ff4ad787e2 0x2b6e41a87e495b3) (w 0xf342314add9032 0x1c6c3b7834495bf 0x2b8622a86628edf 0x1dcc571c81f1011)) (q (w 0x119421b84248ee7 0x1f92573c46315cb 0x2ba632987e5942e 0x20d44024aeb8c0e) (w 0x2bbe1e5846295db 0x15242a784390845 0x24bc0f2899095e3 0x2bd656d882695e7))) (q (q (w 0x2bb43fc4af78c0a 0x1b6c521880495f3 0x1bc4166836f0cf2 0x2bee3f286089487) (w 0x206a57ec5b70c89 0x28d41a1481b9506 0xd6c12e824695ff 0x27454b8b0186aa)) (q (w 0x208c3804a97812e 0x71400187391607 0x2c1e10f8227160b 0x250445c8091109d) (w 0x2c2e34a88ce9613 0x2bc2586c82b100d 0x89413e4b0f896a 0x2a5e16f8a969623))))) (q (q (q (q (w 0x1f5e403882b0fad 0x201e4dd86b71311 0x2342589c3211385 0x1acc4c44b0b9616) (w 0x1ad44c34b15939a 0x24ea58cc92d162f 0x2c6658c86bb0d66 0x1d3e13c874f071d)) (q (w 0x2c6e378829906ca 0x2c6a58ec2c10631 0x1c040014b1f844a 0xfa41ea47018e06) (w 0x119423086b90e07 0x14005841b0246 0x1fee54187fa8247 0x118a091c1230335))) (q (q (w 0x2a340cd4b218066 0x5940914a8d82c2 0x2c8e34a867a8247 0x1c0e232870308c1) (w 0x1d42592c25b0491 0x2b842ed47519056 0xa3c592828c95c3 0x6ec0de828e964b)) (q (w 0x222a592cb25164f 0xd12594c31f0642 0x8944914a35946a 0xc844854b2b92a6) (w 0x2cbe0b38548965b 0x182a598c3cb15cd 0x104c2324af595ea 0x2cd623e83aa9667)))) (q (q (q (w 0x12ac221845d0c8e 0x2cde2a7854b09fe 0x1b6a38cc7190ef1 0xc844bb47798d2a) (w 0x2cee0f285c89673 0x2cf60e085b30b49 0x186259fc3650db1 0x11925a0c06300ca)) (q (w 0x98459b4b438832 0x2cf420c86190c26 0x186259bc6b70d66 0x18525a2c05f00c2) (w 0x285c3ce4b478c62 0x1c5638a87828f3b 0xa3250bc6930dc9 0x8f41454b49806a))) (q (q (w 0x1c5638a87fe9697 0x1b925a6c35d0dd1 0x1b8c3094b4f8c62 0x1ad435c85a496a3) (w 0x2a062b58a8096a7 0x12d42a74b558a8a 0x13643564b5782d2 0x146c084850696b3)) (q (w 0x19dc30d8a1696b7 0x2d7634986e8942f 0x1faa5afc1690a91 0x1dd63ba87eb9002) (w 0x2d8637582ff0dc9 0x2d8e13082670515 0x2d9612e82630515 0xa2a5b3cb630dd6))))))) (q (q (q (q (q (q (w 0x18c1474b69841a 0x2db6166834296d7 0x2c9e0088b270ed9 0x89430487750689) (w 0x2dbe41587e68eeb 0x118a5b8c4d50975 0xabc1464b7388fa 0x201c2ce8b1496eb)) (q (w 0xd7430d86ea96ef 0x202440f87e896f3 0xd02404c6770c0a 0x17c43314b7b8e32) (w 0x287650e827896fb 0x9e43a8c7510fcd 0x59c1ad47e78c16 0x2e0626d86ea96ff))) (q (q (w 0x1e243d6c8230f59 0x25e25c1c39d094e 0x2a6c4cc4b858d2a 0x296e2b18a5a9537) (w 0x159c5c3c4810b31 0x274050876c9713 0x2e3620c854e9717 0x2c061ad81bd1601)) (q (w 0x152c2a281690975 0xfbc1f68218971f 0x247c14c88609723 0x2e56136829b1727) (w 0x1b725c9c9d31725 0x187432a4b978c3a 0x1f6640f87d89733 0x118240fc3c908c9)))) (q (q (q (w 0x15941d54b9b80ba 0x2e7e26b83aa973b 0x15125d0c0a108c1 0xf0422e4ba38aca) (w 0x2e9e0e982be974b 0x198c33382150bf9 0x146428e83aa9753 0x2eb613183889757)) (q (w 0x141a5d7c4810ccd 0x10e429e8bb19756 0x1c6c40286769767 0x158c5ce471b8b3a) (w 0xaf40e682ba900b 0xaf650b86048577 0x285e3788af70db9 0x299a57bc7eb0c11))) (q (q (w 0x287432a4a6788f6 0x9e453286dc943b 0x299637882250c3a 0x11925daca6304f1) (w 0x120422e4bb78142 0x21be43780109773 0x1e225ddc7f90ca9 0x1e261ce80031606)) (q (w 0x2c0e16182cb1609 0x1abe37082ff0d5d 0xeaa0e3c1c70021 0x16144b346e1891a) (w 0x25b2290c52112d2 0x29025dec97f0b16 0xd6a5dfc8d50b16 0x13643724bc185c2))))) (q (q (q (q (w 0x21542c588529787 0x26142c58972978b 0x25ec0a1889c978f 0x244c2c289149793) (w 0x21ec2c2887c9797 0x26142c28994979b 0x168e2d985a2979f 0x117257fcaff071d)) (q (w 0x159c3744bd18832 0x2f5603b884c97a7 0x1522385c70b0389 0x62a5ebc54f0872) (w 0x2cf25ecc58d01ea 0x20ac39745d78bae 0x2f7654e883697b7 0x16925efc6f30a6a))) (q (q (w 0x1e222d2c6b30d6e 0x1b92200c401080e 0x194211440784d2 0x1ab25f0c5490a8a) (w 0x19125f1c2fb0d0e 0x59c1aa46458886 0x182c19f867c97cb 0x2f9e30e8604867f)) (q (w 0x27b43e0cbdb0f81 0x1ea25edc14d0a72 0x1ea6239839d1472 0x28e629285230755) (w 0x2fa614885dd0cd1 0x14e2370c4870dc1 0x19125f5c405027a 0x2fb6334866304ce)))) (q (q (q (w 0x2fbe17d82ff06a5 0xa3a5f8c13b0315 0xb45584b6996d2 0x1945cd4bf388c6) (w 0x20de41b86f29737 0x1cd637987350319 0x1f1c33b87cf1019 0x27fe4ff87c6901b)) (q (w 0x184a5fac33110e1 0x20ec3794bf78c6e 0x1e8c400c8011077 0x62a5fcc4530f47) (w 0xd741ab4bfb9402 0x2ffe03c8a0297fb 0x30062798a75031d 0x40453bca770315))) (q (q (w 0x301610681fa9807 0x20f6379883d0f75 0x28044f64c0789ea 0x20ae41588369813) (w 0x302e36b88299052 0xe72072c0e50265 0x29ec3ed47918f22 0x247c2ef85c30de6)) (q (w 0x29ee04b819a8fb7 0x1ffa3b3c7670db9 0x200632887ff9002 0x301a3ddc7cf0f75) (w 0x6b44254c078202 0x1c6441f4c0d88e2 0x1942607c6f3068e 0x2cb2608c9fb103a)))))) (q (q (q (q (q (w 0x1daa609c9230d6a 0xdbc449476b8f0e 0x305e2338650982b 0x3066230802f08b9) (w 0x306260dc36f0685 0x68c45a4c1d8902 0x117460c83d4983f 0x308e080818a9843)) (q (w 0x309622184410b31 0x309e19881ad10e1 0x307c4384c2993a6 0x30b62ef85c29857) (w 0x1b5a3c6c78d0739 0x1dc23fdc6510ff6 0x20ae1a287719056 0xeac53384151841))) (q (q (w 0x30c656286da985f 0xe725d1c4171745 0x1f341d8878f8f1e 0x1ffc4f04c338b86) (w 0x172410185ee986b 0x1f3c3e342038b86 0x1f3e0b5854e8f8f 0x246a61bca13123d)) (q (w 0x30dc48d47db8fb6 0x247c61a891a986f 0x30e66138494986b 0x10823b8c7710685) (w 0x30ee30a861300ce 0x1b9261ec5631429 0x31063518c3f8aea 0x2f763798bdd0a6d)))) (q (q (q (w 0x1132621c5dd0cc9 0x9741214c45876a 0x209c6184c478692 0x4f429b87bf106a) (w 0x1efe49288930b0e 0x63241ac0790319 0x212a555c0791556 0x3240744c4980f2)) (q (w 0x168e0e085a281d3 0x1aa2173c1bf05cd 0x16e435646a98b72 0x169e0e085a68d5b) (w 0x90a172c1bf05c9 0x6f41224243837a 0x9260de8248848b 0x7f2123c1bd048d))) (q (q (w 0x16d451641fd8376 0x1aae2dc86aa945b 0x17ea321c5b70c85 0x16d42fc45fb8b6a) (w 0x17fe2da85fe8bf3 0x1902323c5b70c8d 0x16d42fe46418b6e 0x2e2e04b8b8a8bfb)) (q (w 0x2d4a5acc5b916b1 0x16e45f14b538382 0x1abe26d86ae97c7 0x311a2d2c1c10b49) (w 0x6d41164c47837e 0x27ee37d89fa845b 0x103a208c3930821 0xe4c206440f8726))))) (q (q (q (q (w 0x8be0da822e881b 0x17ba2f6c5ad0bd9 0x16c435045ef8b5a 0x1a7e2d8869e8d43) (w 0xb4a16bc1b705ad 0x6cc0f442d3836e 0x18be2d7862e83d3 0x12a2315c5af0c55)) (q (w 0xe5425344a9872a 0x8ae0da822a894f 0xefa0f5c1b303d5 0xe441de43bf8722) (w 0x167e0dc859e877b 0x28224f6c58913d9 0x241454d4a098df6 0x48e04b81229537))) (q (q (w 0xcd216ac1b705a9 0x6d458343359206 0x10061c98400960f 0x27a2555c58f1555) (w 0x3c54b49e98df2 0x29e65398a78952f 0xa386c70d0005 0x1c14001470f8e1e)) (q (w 0x1c1e38380028e0b 0x712001c7090005 0x1cec0e247098e72 0x1cee39e81c48e73) (w 0x71239ec73f0389 0x1e2c1ce41c58e82 0x1bce41f86f2873b 0x1caa390c7870e41)))) (q (q (q (w 0x208c3a2472b8f0e 0x1d0641187488e7f 0x1ce2382c8250e09 0x20941ce4739904a) (w 0x1c1e40b8706873b 0x1e3239dc8170e75 0x1fdc0014745902e 0x1cf63fb873c8007)) (q (w 0x1e5238ec7cd0e39 0x1f343d747498f9a 0x1c363e6870c8f0f 0x1c3a3c5c7cd0f1d) (w 0x6ec008470f8ef6 0x72e0e580108377 0x420e0c1c10021 0x6f400841b18362))) (q (q (w 0x6fe0df8010837b 0x420e4c1c90021 0x23bc008477b91be 0x1e3e45980108f1b) (w 0x423cac8f50021 0x23f400847af9202 0x1fde48280108f9b 0x4240bc8f90021)) (q (w 0x240ec40119092 0x3600681d88013 0x167a007c00f03b1 0x169a0ecc5ab072e) (w 0x844516459f8b66 0x208e26a8be28b4f 0x308a357c5b90d5d 0x16245ed48258b1a)))))))) (q (q (q (q (q (q (q (w 0x212637d89e0907f 0x2a5a459c58d180d 0x142c3c548df8142 0x147c5fa48ef8a1a) (w 0x23e61d6845c91eb 0x14ec27b818508a5 0x20ec54e87b7148a 0x248a47ec8371072)) (q (w 0x101462249018dfa 0x7342fe8668920b 0x2ea44f0cafd04ce 0x2a5e0a18c1a945b) (w 0x194c5edc38d0db1 0x20ec41b8ad91506 0x3400481be97c7 0x22d40a68bd8980f))) (q (q (w 0x306e0d4819f10e2 0x2832611c4430ccd 0xa441c74c4587c2 0x313640d89fa9897) (w 0x313e2f285e71419 0x1b6a628c7870ec1 0x18c1234c15982a 0x315612e838a98a7)) (q (w 0x315e00580d51601 0x14da62cca050ef9 0x209c54e86db13e2 0x19524f8ca05106e) (w 0x316e4e987ff8ffe 0x308262ec70d0ec1 0x4f44124c5f8826 0x318e31d8ba898c3)))) (q (q (q (w 0x114c632caa90319 0x31a60c688b498cf 0x1174635c0610849 0x99c57e4c6d88c6) (w 0x190a637c6630cd2 0x30fc638c6e904d2 0x31ce4e98654987f 0x1c4263ac4670906)) (q (w 0x2b141c74c7786ee 0x31242274c7993a6 0x2faa624c4670926 0x1d9c1c74c7b8ab6) (w 0x31f638787d28ecf 0x91a3d1c7a3089d 0x81416a4c7f80be 0x320e38787b09903))) (q (q (w 0xdd4642c32f1609 0x5c03880fb06e2 0x1df40c6818b071e 0x2e4c4fe8a05150a) (w 0x3196632844e990f 0x3192644c00702e1 0x2832632c07908e2 0x18743ff4c8b8442)) (q (w 0x32365c988328fff 0x1bac2f982630571 0x323e31d86630cce 0x6940cf8ac51919) (w 0x4d424b85489923 0x22d407a8bd909e6 0x27f454287bb1922 0x324e5008bd89923))))) (q (q (q (q (w 0x1d603a83b908a1 0x1b6a64ac4a50801 0x32665628c979052 0x2cb264dc9250d2a) (w 0x327e5e58c9d8d76 0x158c2bb85511936 0xeac2ba8c131242 0x295c29b4c9b9232)) (q (w 0x14dc54f84f294af 0x328624f851101ea 0x2fd264dcc9b1245 0x329645a8ca38346) (w 0x1f72653cbfb1169 0xed42e185350f8e 0x1f0429b4ca9880a 0x32b630d86669957))) (q (q (w 0xdbc0a18a570db5 0x141ea846294af 0x32c62128caf80c2 0x1b6c54b86730a6d) (w 0x2c34160867a952f 0x2fd24f8c83713e2 0x4f46494cb38352 0x6940d688b510e2)) (q (w 0x14342784c93892a 0x3ec07f844b0802 0x1eec5428bfb031a 0x20dc54e853b13fa) (w 0x32de26a86e8996b 0x156c1bc8a490db5 0xe0c3744a498d2a 0x32ee13086469973)))) (q (q (q (w 0x292265ec6130c32 0x2de463a4c299852 0x28143be87f9071e 0x24945bcc48313a6) (w 0x32cc4498c931852 0x304c490891f1936 0x31d464e891298eb 0x31d64918c9b0b32)) (q (w 0x242a649c02d0375 0x148c5fa4cbf8d72 0x24641d58c751983 0x3d46004c759246) (w 0x2c3433b4c018a22 0x33163188c3a9987 0x22d4449813d1969 0x234c48b81a30352))) (q (q (w 0x1e409e8734998f 0x68c0d488b51126 0x1664249884b17ea 0x1cd664d8b871222) (w 0x1ee263ecc7d03b1 0x167427886050fd6 0x332624f8405076a 0xeac63a8cc10e69)) (q (w 0x2f9a39ac9231232 0x1a542ce89fb15ba 0x31d60b3854a95bb 0x245c2a48135190d) (w 0x332e42588d3121e 0x31f2646c3791919 0x19dc07f80fb00e2 0x4d4360818b031a)))))) (q (q (q (q (q (w 0x2b642a588490cb2 0x180420c89e515da 0xe3c321877d0f06 0x1b941ae82690c36) (w 0x1354646892517a6 0x22d44498ccb092e 0x6a44e9884b092a 0x144443881ad0346)) (q (w 0x24641d588d3121e 0x247c60989211936 0x3cc5fd465988ce 0x22d443886bb1216) (w 0x166424a81a5035a 0x64c6534c7d9936 0x31f422a8bb101da 0x12ac2a28549026a))) (q (q (w 0x326c2cc89190756 0x326c61c859898fb 0x22d464388929873 0x243c48b81a30352) (w 0x3242643c84b11a6 0x4d4643887116f2 0x2de6241891f0a92 0xeb40c6806f08c9)) (q (w 0x1ecc2a584f1026a 0x190c3be841913ca 0x1b941ae8269071e 0x22d4646892517a6) (w 0x224c24181a313a6 0x247c5bc84971966 0x30e45bc84d517ea 0x166463e89130cb2)))) (q (q (q (w 0x196664d89190756 0x150c5cd8c190ed9 0x245432c892296f3 0x11409946598e6a) (w 0x280441a8ca49873 0x1e46004c7d826a 0x27f43d28c489803 0x2fd448881a3116a)) (q (w 0x244463e854b07fe 0x1664249884b170e 0x245449186591936 0x24641d58cc10e6a) (w 0x30a444946599246 0x2ade6518ab68e6b 0x2ec45ad81110ed9 0x2fd448c81a3155e))) (q (q (w 0x15240328ab708aa 0x1db62cc8c9f0a8a 0x1db42558ca3155d 0xcc4491476d993e) (w 0x1db42918ab790e2 0x326c48c83ab0cb2 0x4ec41a46599246 0x68c1548561116a)) (q (w 0x1c4443887590f96 0xca430e86230e72 0x1b6410282570662 0x11fc1b2838f0db6) (w 0x2814379877d104e 0x188e34a88d3122e 0x28323b6c55b14ad 0x244a52bc6290c4e))))) (q (q (q (q (w 0x31c43724bb1893e 0x31c609a85489893 0x31f61ff81350a95 0x20ca643c4191979) (w 0x50c54b4c8d86ca 0x1c5432b4a978ab6 0x326e1da85c29923 0x14da648cc91071d)) (q (w 0x292264fc13d0ab6 0xbfc3754ca38522 0x24945b08a78994f 0x247c65988931852) (w 0x19641d28441090e 0x29e660989211246 0x6a44258c0110e1 0x156c3df4c018356))) (q (q (w 0x1efe44986cf0d2a 0x32d454e85550a6d 0x1ab265ac13d106e 0x32cc4494cc185fe) (w 0x328c4494ccb9852 0x1664221857b0cce 0x248c665891f090e 0x332e60989210cb2)) (q (w 0x24942bc8a790b31 0x29e648a86591996 0x332e09a82c106a9 0x281a406c80d0a69) (w 0x1a5431986630bba 0x2f7e2028bde940f 0x33063728cc10dd5 0x1812666c4390c25)))) (q (q (q (w 0xeaa667c4050b3a 0x1bac2c0c57f0b02 0x334e38887f499a3 0x33045e1c4d71785) (w 0x17ac102865699ab 0x336630e86d699af 0x2ea2315c7f30c55 0xfa43314cdb8d6e)) (q (w 0xfcc3324cdd87da 0xddc0e24cdf8cce 0x338e2d0861299c3 0x1132672c6b11241) (w 0x32fa673c4310856 0x32fe33d84f30612 0xb4a674c43b0845 0x95436c4ceb8612))) (q (q (w 0xbac0e286290caa 0x1e2c3e881d90cf2 0x1a5466b86cd0bd2 0x2a0c41c89f315c6) (w 0x339441d8ad9106e 0x234c48789170c02 0x3142534ce59236 0x184a676c6790cee)) (q (w 0x1812677c633082e 0x1f8a215c4350856 0x1a5466c4cf18e22 0xd6c1c0824699b3) (w 0x1ba4343835499e7 0x338c21c8c3a8d0f 0x1cfc0f445a18b42 0x33d617b82e499c7))))))) (q (q (q (q (q (q (w 0x33e61ad8cf786ae 0x33ee1f883f7146d 0x12ea67ec15906ad 0x2e8c67fc54b01aa) (w 0x34061d28565082e 0x340e2cc852517e9 0xe84682c9190dc2 0x123c3138c729a0f)) (q (w 0x28e4606859919ca 0x2b6448c833110e2 0x27cc34a89fb1076 0x1964683891f1072) (w 0x30dc65f84991246 0x20e457187b70d2a 0x248c48986591a0e 0x189c1b686d898e7))) (q (q (w 0x1f443e988ef0e22 0x19dc33d81d9058e 0x113466b83b509ce 0x245c2888871181a) (w 0xdb634a88d3121e 0x2a0c3d28ad918e6 0x20dc4fe883b15c6 0xffc683891f1072)) (q (w 0x180449189130a8a 0xdbc64b44e78cb2 0x1a542a885691126 0x341449147d19246) (w 0x32fc61b490f8742 0x2a0c3d28ad906da 0x27f441d87b715c6 0x243c48f8839106e)))) (q (q (q (w 0x12ec06a854b07fe 0xe843e884e7092e 0x1a544898d010cb2 0x180449189251242) (w 0x29e42848a0686db 0x139e32c8923090e 0x1f460cf8c011169 0x248c4898915093e)) (q (w 0x249434a876d1126 0x248c4898915093e 0x246a1b6c92106da 0x126427883b5197e) (w 0x121c2cc86230a12 0x1edc49186951226 0x188e294883915c6 0x2484311890f0cb1))) (q (q (w 0x187459f4623923a 0x248434a8623123e 0x247441b8a831246 0x15442b48c148c47) (w 0x248c49086950c46 0x224a311c8371506 0x245424f876d1836 0xdb4379847f0c46)) (q (w 0x249449086951226 0xfdc637436d9246 0x304c1b6890c8c47 0x248468084e686db) (w 0x186c33544e78cb2 0x27a41c682910db2 0x1b340d485dd1126 0x1a542cc85090a4e))))) (q (q (q (q (w 0x196424383a51246 0x20dc541883913e6 0x245424f8bde8edb 0x24743b685510aca) (w 0x2484489865909ce 0x15442b48c9889cf 0x248434a890f0edb 0x243649284e71246)) (q (w 0x127c487855113e1 0x1a54489890d122a 0xdb427389231242 0x15a461844e7924a) (w 0x1f443df490d8aa2 0x1efe489849f1246 0x139a487c3b509e1 0x6a456244e79826))) (q (q (w 0x2e3a4f8c5990a4e 0x187436c89f1086e 0x1a542b28d01123a 0xe9449189251242) (w 0x307c29349f18cb2 0x27c448a8a790f7e 0xdb44928659074a 0x139c48f88371506)) (q (w 0x2434681436d9242 0x249434a88371506 0x243606b8c568f7f 0x123c61a86b91659) (w 0x27c649087bf08ce 0x127c49187d10e69 0xdb44f889151226 0x249449084e7123e)))) (q (q (q (w 0x274c4f4436d9246 0x139e0d481ad1126 0xdb239ac525156d 0x309c63c436d9826) (w 0x27c665985828fa3 0x19623e8ccb30fa1 0x281e2cc848d090e 0x23d450387d1123d)) (q (w 0x248c1b686f30f0a 0x248434a876d0fa3 0x27c23b6c923124a 0x164c53c839f0742) (w 0x1acc3b687d11246 0x17c4637436d86da 0x23d425d476d873e 0x15142a5859901aa))) (q (q (w 0xdb4660843b0882 0x20d23e8c3a51246 0x22d4425813d1956 0x68c0d688930aaa) (w 0x149c24f81a9198e 0x19641d289231226 0x1f4448a8a7911ea 0x1f4649189210cb2)) (q (w 0x247c233848f18b5 0x330430d8a070b32 0x27c63e883a106da 0x354503c4230a95) (w 0x29e65f084bb0016 0x1f42596c35d17a5 0x32923e8c9f10e6a 0x17c459e49f1996a)))))) (q (q (q (q (q (w 0x2cfe3188a371876 0x27f43e38beb1949 0x15f444985511246 0xdb43e88567122a) (w 0x245c24f89f0971f 0x10024f8c92311a6 0x62c24d84a501e2 0x21c409e85370a72)) (q (w 0x245c0d281ad116a 0x11c44fc48d391a6 0x177c469884b122f 0x27c448986b71236) (w 0x20ec54287c715b2 0x247459f891f13fa 0xf644498915171e 0x15e42be85670b2a))) (q (q (w 0x24643e8855114be 0x248c490836d0892 0x15b41d5436d9826 0x110c65d456d8ae2) (w 0x8b22b8c6130c32 0xaf23e8c73b0e96 0x15242a5849707fe 0x128c07d84f6857b)) (q (w 0x234e31986129097 0x15124f8c6330cc5 0xd941c749f999fe 0x30063f08202971f) (w 0x1baa5fbc41717ed 0xb92606c6390702 0x30561a9835701a6 0x306e38487410455)))) (q (q (q (w 0x307e41c8ae30ced 0x1962613c25b0571 0x28da618c3a1074a 0x126c64a4c358dc2) (w 0x243e24f890e98af 0x243a4f8c6e113e1 0x3cc0c5483d907a 0x110c21d854498b7)) (q (w 0x31e621f83aa98e7 0x23e264ac63d0dcd 0xdbc54b48f987fe 0x13c447c8534952f) (w 0x27e23d9c7b3149e 0x293e6438571074a 0x325e50a84d113f1 0x326622e83eb1841))) (q (q (w 0x31a2652c4d11429 0x27e25c5c06f1716 0x9841214c698826 0xaa439c87589957) (w 0x136c26a8a148eb3 0x293e20c8a4e996b 0x330265dc56d0a95 0x118265fc3ab0c6e)) (q (w 0x135c6524cc780be 0x335e1e1845c994b 0x2de2469c41511a5 0x38c06c4b7981aa) (w 0xa84152871099cb 0x179c0f085c499ff 0x341640d86cc83c3 0xb52683c101031d))))) (q (q (q (q (w 0xffc2304d0985d6 0x1e2c409869e9a17 0x2e7e21c8b9e9a1b 0x343e25b81690a9d) (w 0x198a4f7c41513dd 0x11dc59a4d118876 0x344e23e8ba4966b 0x33ec68acbc30755)) (q (w 0x31ac2314d178c62 0x27b2635c3c914ba 0x10ec4f04d198202 0x34466888c6e93c3) (w 0xd6a4f0c9e11751 0xd2c2a44d1b85c6 0x347e3af82d29a3b 0x170a690c2c10cf9))) (q (q (w 0x12c42a44d2387c6 0x349e35584e09a4b 0x34a61d2863b1981 0x2e2c0c681611169) (w 0xeaa5c5c06f026a 0xe943214d2b8882 0x29845bc85449a5b 0x28045c54a618826)) (q (w 0x2de61e284629403 0x14ea5c5c49f09e5 0x118c1ff83c91762 0x127c2784bb188c2) (w 0x34c634a8c369a5f 0x2482699ca2706a9 0x6a455b4d359826 0x14d454f84f69a6f)))) (q (q (q (w 0x248c5d48d309a73 0x24446188a670792 0x34c6284891906da 0x30de49186b7186d) (w 0x336e22e843b19b5 0x336c698861b1815 0x2eac4918695186e 0x24446188a670a3a)) (q (w 0x24542ad891906da 0x142469b8893124a 0x1b6c34a8922986f 0x127c3d98827158a) (w 0x299c2848c371226 0x24641b689111862 0x224c49289150ab6 0x29441a247b39a6e))) (q (q (w 0x247c614892294a3 0x34dc4498925122a 0x199c6518922958b 0x16642c18c25158a) (w 0x30c453389150f66 0x224c48c836d1222 0x151a3d9c9251a6e 0x117423084f91402)) (q (w 0x299c5d585650826 0x24641b689111862 0x19643df89228a8f 0x30c453387bf8aca) (w 0x1ecc48c836d1222 0xe7c27385269403 0x1962273c91f1862 0x280449184e71a06))))))))) (q (q (q (q (q (q (q (q (w 0xdb44888c3114ce 0x24943d985471232 0xfac5e88c6e89cf 0x30c4533865907ee) (w 0x15946344a019232 0x151c2738a01158b 0x19b41b689111862 0x1efc2cc44e78f66)) (q (w 0x24646188a6709ce 0x34d43d9836d1222 0x151e52f8cbe89cf 0x139c48c8c310e6a) (w 0x246c2ce87da8e6b 0x299c2318bb1075a 0x24641b689111862 0x68c47a85268f67))) (q (q (w 0x1eca3dfcc311246 0x22d409e818d00de 0x11fc65988930f7e 0x248c4fe87c70de6) (w 0xe7c1f58c6c8f67 0x299c39a891d0f66 0x24641b689111862 0x1bba39ac921122a)) (q (w 0xae40e982630d5a 0x85447a8527035a 0x297c31d86670cc6 0x24646188a670cb2) (w 0x248c1b6891109ce 0xfac67d8c6c8f67 0x1cd43d987bf873e 0xdb44888c3114ce)))) (q (q (q (w 0x248a39ac4e71232 0x4f461547b3993a 0x27f43e385370662 0x248c3d98913093e) (w 0x224c4908551122a 0x299c39a85990afa 0xdb448889191862 0x2fd239acc1309ce)) (q (w 0x166453089231472 0x299c27387350ace 0xdb448889191862 0x139e66187b486db) (w 0xdb239ac0d70975 0x99c373436d9202 0x1f6e21e806a8f67 0xd5a45ac1430a6d))) (q (q (w 0xd8c41948f58476 0x2446198893c9203 0x24fa48ac23d06b5 0x1874575491986f2) (w 0x298610d828a9403 0x17ae2f485eb14ad 0x1b6a575c24106b5 0x1c225d8c37305e6)) (q (w 0x2e3a5fac293052a 0x1c32609c365146a 0xeaa614c1470296 0x18ba615c57b0aee) (w 0xa540e24c318866 0x59c2a74c378526 0x327617b835a98d3 0x3446c4ca386ae))))) (q (q (q (q (w 0x1baa659c933001e 0x246594cbf8aea 0x330e2e782889967 0xa3266dc3830dd5) (w 0x8f41ab4d038116 0x34d6330828c9a63 0x34d269bc2ad0515 0x26423245cf8b9e)) (q (w 0x34ee26884b89a6b 0x34f65b481fd051d 0xa3a69fc2f70dd1 0x19b42eb4d41806a) (w 0x325e20c8c968baf 0x15125cec4d71739 0x2ad26a1c54b01aa 0x13442a44ab581ea))) (q (q (w 0x2842314d4589ae 0x153c11e84229a8f 0x1af26a4c35b17ae 0x351a6a5c5a30d22) (w 0x2a7c2784ae595ca 0x10ec2104a9f8a76 0x15226a6c6190c2a 0x15cc0ae83830d0e)) (q (w 0x32ce4998cb28d0f 0xa326a7c2e306a9 0xfb42fe4d518126 0x99c3754d538b9a) (w 0x8440fe4d5584c6 0x35660f882889aaf 0x356e1ab80d306a5 0x6326aec2630ccd)))) (q (q (q (w 0x1ab26afc13d0b12 0x15226b0c68109aa 0x2c3415e4d639502 0x188c4f04d6596de) (w 0x1a613280688c47 0x1172132caf90ca1 0x186c3034af988fa 0x1f5e3eb86769acf)) (q (w 0x1e626b4c2fb05c9 0xab45694d6b8e76 0x9bc3034d6d839a 0x283c3f586530b8a) (w 0xe2a6b7c6f115b2 0x33c0df4d7185ee 0x152c2698c789ae7 0x7341244c798a9e))) (q (q (w 0x18c5928d3d03fa 0x93c5824d759a7a 0x35e611d8cf89aef 0x35ee0de81bb051d) (w 0x191a6bec363071d 0x32ac3094d7f8886 0x1d443044cab8c32 0x11841f48c788ea3)) (q (w 0x106430c4d8188ca 0x79c0ef8b049b07 0x36162ce867683bf 0x1c223b9c7730cf5) (w 0x2c3433d4d878e82 0x362e3ab82769b13 0x36361cb85ab1609 0x191a6c7c36f1151)))))) (q (q (q (q (q (w 0xd743a74d9184d2 0xa645c74d938436 0x26fc58f89ca9b2b 0x2c7e4a78861123e) (w 0x365e0b080d10335 0x366608b81131481 0xd6a679ccf306a9 0x152a6c9c3551b26)) (q (w 0x1f3c6cdc4bb09a6 0x206e40d86d89b3b 0x2dca6cfc33110f5 0xfb42314b73878a) (w 0x358a6d0c47d18de 0x15ae1d0856b196e 0xf5265bc06f0335 0xda41a04da388fa))) (q (q (w 0x18fc37542c38586 0x2f34198899886d3 0x18fe2c28a4b0346 0x297a6d2c6951335) (w 0xde436e4da78786 0x1420e87029b53 0x36b61f683d49b57 0x19e26d7c3eb07a9)) (q (w 0x10ec30c4db18b3a 0x2144224db38c2a 0x1dc4294db580f6 0x11426dacdb5117a) (w 0xf3c01b4db7876a 0x36ee23886569b73 0x280a3a9c75304f9 0x4042794dbd810a)))) (q (q (q (w 0x22f409d889a9b7f 0x4ec4544dc19282 0x18526e1c94f1196 0x5f42c14dc58c6a) (w 0x36441ab4dc78b32 0x1bca6c8cdb30c2a 0x37261b28b7b96f6 0x372e115870d0e99)) (q (w 0x26ac00680090f5d 0x6f40dd82889b9b 0x324a6e7c00d0012 0x324e145828900ba) (w 0x324a6e8c16306ad 0x3c6e74dd39ab6 0x374e6e983569b9f 0x134c25e4dd58462))) (q (q (w 0x343c74dd78a7e 0x231400788c50012 0x1b9c26d86ac9bb3 0x2bf26eec6eb1bb7) (w 0x377e33286690882 0x66a6f0c09b16c9 0x72a6f1c10502be 0x153a6f2c0950136)) (q (w 0x1ad425d4de781ae 0x37ae5a98d4c9bd3 0xe0431c8ddb1819 0x37b61c08c149bb7) (w 0x1ab26f7c4d30971 0x8d45924b819702 0x18f46b64df1851e 0x8d431c86149adb))))) (q (q (q (q (w 0x8c45b283568c73 0x1aae5c086aa9be7 0x2e060ea863515a5 0x19926fac6e10cd1) (w 0x10142264df78c62 0x37ee03182489bf3 0x25d26fec16706ad 0x1a544e04b85970a)) (q (w 0x380634a89969bff 0x24d2701c3b51255 0x110c3214e058b3a 0x38261be83529c0f) (w 0x18626a6c23d1a99 0x1ac46a54e0b847a 0xe7c1d085829a97 0x8f435885a28b07))) (q (q (w 0x353c06a8d5b0d22 0x383e30e88c89c1b 0x381e3738e070dd1 0x3846144823d1bbd) (w 0x1a44359853f1bdd 0x340e0f78d028a7f 0x384e01580310519 0x385615882ad1bb1)) (q (w 0x311270bc2351b89 0x95410282f10862 0x194c36c86d70ca2 0x145452b4c458dee) (w 0xe2195c3330656 0x71200ac3e7002a 0x2b412880150e3a 0x2343c740158156)))) (q (q (q (w 0x177c32940398112 0x3762199c29b0157 0x33aa1f3c2b5056e 0x1db228ac2eb017a) (w 0x2d3a38ec3a10dc2 0x1baa3b6c631194e 0x10143d14ca794be 0x1bc14547a38b0e)) (q (w 0x3866032816c99d7 0x1b9a70dc6e10b31 0x10144604e1d8c62 0x388620285389c3f) (w 0x170a711c15d0a91 0x187440047d78fae 0x89430348018dee 0x389e20c84609c4b))) (q (q (w 0x38a6241809308c1 0x28462ce8a111075 0x38ae4a9851110e9 0x1aec49185111225) (w 0x21ea485c90b10e2 0x17fa716c8730d76 0x14443fb4e2f87e6 0x9a45694e3190de)) (q (w 0x7d401b4e3383aa 0x125271ac09b022e 0x6ea71bc3a1074a 0x271271cc16102ca) (w 0x17c1444e3b880a 0x28c611f8a309c7b 0x36d271ece3d0519 0x233271fc4810926))))))) (q (q (q (q (q (q (w 0x8441464e418d62 0xe7c6d04e43842a 0xe7c21289dc9b43 0x66c142835a9c8b) (w 0x2b3a723c11305be 0x8ec6b94e49812a 0x24aa725c35506ae 0x1a9c1d54e4d810a)) (q (w 0x2e7628e8b9c9c9f 0x16925a9c5b316a5 0x138c31f45a58b66 0x375e06a8dd68c7f) (w 0x19123edc05b0fb5 0x4646cc46458b6e 0xe604880389b33 0x2e625c7c6f9171d))) (q (q (w 0x3c6034b998dee 0x1de637a8778980f 0x36fa5cbc6f7172d 0x16145c54dbf8b1a) (w 0x35b60ea8d6c9717 0x2faa69bc2351a6d 0x161c4824beb8b0e 0x327e2c48c9e920b)) (q (w 0x31ea41ac58f1069 0x16245114c7b8b0e 0x243e2c3890e9ca3 0x1efa425c58d1095) (w 0x163468347bf87e2 0x36360dc8d8c9a0f 0xcca6edc1d31bb5 0x161465043338df6)))) (q (q (q (w 0x34362d88d0c9943 0x372a41ec5871079 0xea42b54dcb836a 0x2e060e68b808ad7) (w 0x1fea509c6fb1425 0xe7c62f47fb8dee 0x292637a8a4898bf 0x295a632c58f18c9)) (q (w 0x161454f4a578b5e 0x34e62c28d38953f 0x2ec22f5c5ad0bd5 0x6cc0ef4bb18df2) (w 0x313e2d68c4e83bf 0x32a255ac58d1569 0x163c47e4ca98b16 0x2f8e37a8be291fb))) (q (q (w 0x48609080070249 0x3832092c5851a5d 0x1bec66c42e385c6 0x304e37c8c1299b3) (w 0x35e2697c6f91b29 0x161c5ef4d798016 0x2cfe1cf8b3e97bf 0x3232572c0a115c9)) (q (w 0x1be46e44c8d8df2 0x33262c58cc89b2b 0x2cf26e4c2610c85 0x1092706c5d50d16) (w 0x5b2729c0650a82 0x38a272ac005000e 0x16742e24e578832 0x32260028c889cb3))))) (q (q (q (q (w 0x283272dc4191b01 0x17446ab4e5d8c3e 0x840f445d1806a 0x398613082489cbf) (w 0x3982731c60f00ce 0x2bf2730c2891c7a 0x76c1464e65873e 0x368c5db4e6780de)) (q (w 0x16dc3324bb79742 0xed44de4da38b6a 0x1ae40fd4e6992f2 0x7b45694e6b839e) (w 0x39942fe4e6d83ee 0x39be72283d49ccb 0x19c3814ae595ca 0x39ce0318c929ce3))) (q (q (w 0x39d64de85df13a1 0xe9426984950b31 0x19c1214e778742 0x7a2121c6150c26) (w 0x33c42f64e798e8e 0x39f604e8b729cf7 0x39fe08981171af5 0x3a0604f80990f1d)) (q (w 0x191a741c09f1641 0x2732742c6151b66 0x270a743c9b90bbe 0x1ba2744c9b50bbe) (w 0x3c6bd4e8b8712 0x7d408b83189d1b 0x3400787f69d1f 0x66a748c9af0012)))) (q (q (q (w 0x1a544c54e938226 0x182a74bc9871d2b 0xe841e94e99880a 0x36426881329d37) (w 0x8f46e94e9d81c6 0x3a86066816e9d3f 0x1b2751c2350511 0x24c05a406d888a)) (q (w 0x3a9602e80a4888b 0xc62753c0cd06a9 0x7ee00380cd03f6 0x3252754c49f0ced) (w 0x1baa64ac63d0d56 0x156c6504eab8ace 0x144c1954ca1827a 0x26ac34a89b28657))) (q (q (w 0x1a546e64ead935e 0x3400787f714b2 0x702757cead0012 0x16cc004800d001e) (w 0x3ace16c8c069d63 0x271a75ac00f0375 0x265a75bc9cb0d2a 0x306a75cc8ab0ab6)) (q (w 0x2d242324ebb849e 0x1a5449e4b49813e 0x233275fc93b1d7b 0x1940b74ec19616) (w 0x2e2a761cd5b06ae 0x165c64c4ec581ea 0x5a46f383549d8f 0x187454c89369bcf)))))) (q (q (q (q (q (w 0x4dc3874ec98c36 0x5742a541398272 0x3b361bc8b969d97 0x1f3a760c6b51d81) (w 0xacc14547cf883e 0xd5c1bf8eb29d9f 0x22c1474ed186b6 0x3b5617083529da7)) (q (w 0x1e3a76bc6b91679 0x14445c54ed980ba 0x3b7629385989db7 0x381c6ee8d2d0d59) (w 0x3b7e2a08ec29a5b 0x3b62770c2df06a5 0x2d1439b4ed98056 0x3b9616c83529dc7))) (q (q (w 0x3b9e69682671bb9 0x39e2774c29d1089 0x39946ef4eeb8e72 0x3bb61ff854e9ccb) (w 0x20a637a88290ef1 0x22f2777c1691925 0x14343664ef1876a 0x3bce37a8a570bd6)) (q (w 0x36a277ac37d06a9 0xe3a77bc61d0dea 0xa6c77cc6f506f2 0x154477b88310f0a) (w 0x163435b887a9df7 0x207c52d8bcc9dfb 0x86c30483ff1742 0x28477c82910516)))) (q (q (q (w 0x209c438878515b6 0x220477b8efb1062 0x187477e886b0aa2 0x2f345338c6a9def) (w 0x21a42b4857b0aee 0x15ee44088851dee 0x220452d86b71799 0x221c2bd888a98d7)) (q (w 0x22341e18bd10e3a 0x158c2b285670756 0x220463586b7179a 0x237c68d86bc8af7) (w 0x1d3c10d822510ea 0x21bc42083790532 0x28404e809110e2 0x21ac44686f100de))) (q (q (w 0x31ae442887b0b1a 0x18741bc82a70ecd 0x36840d288871082 0x106420d888518d6) (w 0x15ec37885510a82 0x158c1d5856910d2 0x159c44685651102 0x1d9e43d858d10d6)) (q (w 0x185c443861d1109 0x2a0c36e861b0cc6 0x1d3c1c7821b0efe 0x24442083790532) (w 0x118443883ed00de 0x15443b38ba108ba 0xeac2b488690de2 0x22342b288810ac6))))) (q (q (q (q (w 0x21ec2c6886b0ace 0x86c57a87788ecf 0x21d41aa835b06ba 0x38b444586951486) (w 0x150420d802b1ae6 0x117423183ff1766 0x22342b488690aa2 0x22242ce84e30ace)) (q (w 0x22142bd88830d66 0xeac3b383c117a2 0x1d9e2b288810ac6 0x18fc438cb291c59) (w 0xa9c64847678ece 0x222c2ef86f106f2 0x15dc420888d10d2 0x299c2418a5f110e))) (q (q (w 0x1d9c233847b0902 0x15de440857b1106 0x15dc43c858b10e1 0x34007886e8aef) (w 0x15ee44080091102 0xd1a203c4070dd1 0x151409a84970ee6 0x2440b43478a96)) (q (w 0x1d9e4d1800f001a 0x6f23b9c2311ab5 0x2352438c00f0012 0x25b4007800d0012) (w 0x25bc0f2892a9487 0x2e8609d889e95eb 0x28925d9c18d1ca2 0x26423a8c2250ea2)))) (q (q (q (w 0x5345d04c6b8b3a 0x3246202883e9743 0x3bde08080f310f5 0x3be64938225126d) (w 0x1401682490515 0x50c0a6888e9df7 0x3bfe09e88969dfb 0x21d445c80f51285)) (q (w 0x21cc07a892c9e03 0x34008492d9dee 0x3c00487949e07 0x3732782c99f001a) (w 0x291c2274dcd801e 0x362c3794a4784f2 0x24f40f289ba9b17 0x3c2624286689e0f))) (q (q (w 0x1ad44a18101124d 0x163c6334f0b8d66 0x3c3637b883a98cf 0x3c3e1da808508a5) (w 0x9ec13b804f1aed 0x3c4e1da8c669e23 0x71278ac29b071d 0x3c5e2d8820105e6)) (q (w 0x3c6608481110379 0x26d278dc4d90d51 0x114422783b5080a 0x1bfc37e89c89e3b) (w 0x3c8630e8e249e3f 0x14e2791c1a314d5 0x7bc1464a5194a2 0x19a41488b8e83df)))))))) (q (q (q (q (q (q (q (w 0x288a792cbb907da 0x1df445f8a4b13ca 0x15a4792819f12f6 0x1b72511c46100de) (w 0x1e145c74f258df2 0x22741b78f251062 0xa4466e861b1446 0x19a41f58e1b0aa2)) (q (w 0x1b845dc83ab07da 0x1dc45f4a2392fe 0x31de1b98c769e4b 0x3c9e5258a4f14d5) (w 0x1862794c04f045d 0x3ca413d4f2b883e 0x640f54f2984ee 0x1c2439f827704f2))) (q (q (w 0x14ac2628b829e5b 0x2e0e0468ade8a57 0x1712685c06f1a15 0x397e2ef8c2d1cbe) (w 0x397a797c08f14d5 0x397e38487d50e7e 0x2b3a797c0931e5d 0x1fac3034acf810e)) (q (w 0x3cce04c828a9e63 0x2c9279ac4191a85 0x106460c4f37813e 0xd1463e860a9e73) (w 0x118263eca0b15b6 0x1c0279dc0890836 0x106460e4f3d8292 0x18ae39d862a9e7f)))) (q (q (q (w 0x227239dc4930ccd 0x33742314f418352 0xe845114f439752 0x185a511c4811842) (w 0x3d1e3198f45882a 0x3d2631984170c2d 0x3d2e53584191495 0x2f227a6c13b1e81)) (q (w 0x69442a4bc9833e 0x3d460d1887a9e9f 0xd14530c06f14c1 0x11d462f4f53831a) (w 0x11fc38c8f529eab 0x2b161d28ac49ea7 0xc3c03781db050d 0x3d6607e87009eaf))) (q (q (w 0x19a27adc5f31bed 0x1bca1fac3fb07ea 0x337c5404f539ea6 0x355e0168d569ebb) (w 0x1a827afca670b31 0x133c06e4f61898e 0x133e2b38a4a81bb 0x1c227b1c2cd0ee1)) (q (w 0xa6c6464f6586d6 0x17241ef85ee9ecf 0x6141874f698b8a 0x51479e4f6b84fa) (w 0x26127b6c7091e7b 0x3dbe30d861d175e 0x2dea7acc0f91eb1 0x3d8433e4b7b844a))))) (q (q (q (q (w 0x1f43864f618cf2 0x1a8c3744f718102 0x194c1f185ec9ee7 0x17b612a82590caa) (w 0x124c7bac6310ccd 0xa6c14c898510aa 0x24b445f4f778522 0x3dee28485989ef3)) (q (w 0x14fe34880d50a7d 0x3d027bec4810cd1 0x67c44e4f4186c6 0x1ad453f4f7f86c6) (w 0x2d140318d809f03 0x99c30b4f838c32 0x8941a04f8584b6 0xd040608d089f0f))) (q (q (w 0x167433e4d09868a 0x38f412482889f13 0x2df27c6c1ed1f17 0x334c3174f8f8922) (w 0x3e46216862e99a7 0x12462f884910cd1 0x18ba22fc3ff08bd 0x182c388842d0fea)) (q (w 0x3e3c6684f939c4a 0x20dc5b7860a99a3 0x1f8c7b44f8f8b3a 0x3e5e0d4887a9f2b) (w 0x1b6421a82570c55 0x1ad44c38e971052 0x28144138329065e 0x23944be8649191a)))) (q (q (q (w 0x250c4c583650df2 0x21ea7ccc60114fe 0x3e6e42a8331035a 0x3e644c28c8d054e) (w 0x30ca7ccc9431316 0x13144b381c5189e 0x10ac33b8f6f0c4a 0x3a5c414859d0db2)) (q (w 0xca41978f81130e 0x209c5b78b0d0fb2 0x281441b88390522 0x26047cc8983191a) (w 0x1be4472897d12ae 0x26244a1898b06ca 0x292a619ca7f0d72 0x288c5354f998346))) (q (q (w 0x3e6468081a31e96 0x26244a1833110f6 0x3d427ceca7f0d6a 0x27cc36c89fb0656) (w 0x255c3bf87811506 0x3d3a195c8e512fa 0xcac5c78f4f854e 0x2cf47ce89851e4e)) (q (w 0xd9437c86b51d2e 0x29fc4c489431316 0x1b32195c9811866 0x313c29585c307ba) (w 0x314163842b0c4a 0x36c43bc86d9098a 0x2bb454189f31b0a 0x1dfc3c087d515b6)))))) (q (q (q (q (q (w 0x285a295c59d0efa 0x288c5c383ff0aa2 0x25fc7aa8f6f1472 0xcc443d8f991e46) (w 0x16742958b8f0522 0x255c35a89871d2e 0xd9437c88e512fa 0x29fc4c489431316)) (q (w 0xcac4c189811866 0x209c1508e5e8f03 0x1b641948b8f065e 0x261c74b859d0a56) (w 0x1e044c2861d0d6a 0x255c4c0832b1306 0x1be418288e512fa 0x26244a1898b06ca))) (q (q (w 0x29fc35c8c3314fe 0x185412d8b808f03 0x1ae41954a178486 0x34bc7cd432b94fe) (w 0x23944be89570a56 0x2602295c3650df2 0x260c2958a238d72 0x3e044c38e970656)) (q (w 0x262c4c487811866 0x250a195ca7f1286 0x12047a1452b9792 0xcc47cb889c8f03) (w 0x1bf41c783631703 0xa441c68f529867 0x1bf4502877d1866 0x250c4bd814d1312)))) (q (q (q (w 0x2e064808b80989f 0x121c2104e5f8dfa 0x199c3098a310902 0x3d3c4c24a318c62) (w 0x30cc1488a311e47 0x313c45f8a050efa 0x2d4c4a189890dfa 0x367a518ca7f0656)) (q (w 0xe3437e8f531e9a 0x3c9e14889891286 0x1db4375819f0711 0x3c8c7a1c6311ada) (w 0x1df46198f27117e 0x1ae45188567140a 0x29fc19589890dfa 0x67443d4a319286))) (q (q (w 0x24041988f23913a 0xee450849018dfa 0x1c0405081db12ce 0xb44384828b0512) (w 0xca410d82290442 0x3dfc1a28343065e 0x20dc52989010522 0x1bf4472897d12ae)) (q (w 0x22fc2958a231203 0x250c4c38989189e 0x29fc35a8a311306 0xa2c5b38dfa8a57) (w 0x397c0c6829100de 0xaf409a8901117e 0x20dc5428b6f161a 0x1ae44c0859d13fa))))) (q (q (q (q (w 0x28c44c1852b0ace 0x29fc4a186b5130e 0x14ae4c486fd0656 0x1bf41958f771701) (w 0x250c29589131312 0x28c67b88c369203 0xb1c1688e511cbe 0x255c4fe8c0f150a)) (q (w 0x89437e88e512fa 0x17dc1d54b81829a 0x29fc5c08b16989f 0x244c48089831286) (w 0x3d42480c9890a56 0x240445f8b178662 0x1bf462c49019312 0x3ddc6194b819312))) (q (q (w 0x15145b886e498b3 0x38941ff861b1a86 0x26045b7859d1f1e 0x1ad44c386b9106e) (w 0x260c4a1822514fe 0x25ec2b38b8118b2 0x1bf429589131202 0x14ae19589431312)) (q (w 0x240637e838d0155 0x3d0a3c0c0a10f01 0x3d2c3c085210ace 0x2d4c35c897f0c26) (w 0x1e042904b8194fe 0x2f823c0c97f1496 0x34a46608b8709aa 0x1e042b38cd50dca)))) (q (q (q (w 0x29fc35a86b91702 0x14ac7cc8d9e8f03 0x115c71b4b819312 0x5ec1c48b671e5e) (w 0xbfc26a85490a8a 0x1bac3728cc10b32 0x1e045c0856719aa 0x14ac1958a7f0d6a)) (q (w 0x1df45e4876e8f03 0x89452586f1071e 0x1ae45a98a168edf 0x199c148876f1306) (w 0x14843c089130902 0x14ac5258f7f14fe 0x1aac5194bc99286 0x90c30a81d304ba))) (q (q (w 0xa6c3b7898316a6 0x1ad47bf8bc9130a 0xcac53f89431496 0x1dbe3c089130a56) (w 0x35845c38a1717c1 0x1ae466a8d2916a6 0x1b9417f8a7f0d6a 0x330217fc5670dd6)) (q (w 0x32d450a86130d0a 0x1a1653586e51e96 0x89451281870689 0xd7445f86851306) (w 0x69442441878dd6 0x1ae42cc898108ce 0x2b640c386b519aa 0x1df43c189f71416))))))) (q (q (q (q (q (q (w 0xbfc4c2829b071e 0x1dbc2b386eb06ba 0x29fc4a187811226 0x262429586f10656) (w 0xbfe51c8d9e830f 0x1dbe4bf8685970e 0xc5c71c8de50335 0x67c730838903ea)) (q (w 0x13445e985990cbe 0x2f8453c84b109aa 0x18ec31e876f14d6 0x159c0c389890c62) (w 0xcac5c0852b0d6a 0x1c54619478194fe 0x395c42a82a70156 0x350c22b85988e2b))) (q (q (w 0x27c5e98a4116b2 0x74c5b182690132 0x262456287150c86 0x1c564c285670c36) (w 0xe3c19883631e45 0x3d3c05588030f0a 0x1e044c2871514d6 0x250c35a86b91302)) (q (w 0x262429586f114fe 0xcac5c081870c36 0x1e0668586088e2b 0x18ec3b78b1714d5) (w 0x159c0c389890a56 0xe3a195c32b1702 0xcc43c2887b1e82 0x288c14d83331006)))) (q (q (q (w 0x14ac3788a7f1286 0x26140c3861b1312 0x61e38a89130656 0x22ba195c0611f09) (w 0x9e2295c8ab0d2a 0xc8444a471580f6 0x1e0e24f8b228edf 0x341a16bcc5d05ad)) (q (w 0x8ec67e491380f2 0x285e2f98f0893ef 0x288e1aa8c5506b5 0x546383872702a1) (w 0xdb2519c09f0519 0x1bc0ed8273051a 0x30416b4b178522 0x2645b442d7836e))) (q (q (w 0x2f2618d87089703 0xa3a619c23d1da5 0x1bc6834c55813e 0x317603b884298b3) (w 0x327a67ec3fb0089 0x29b428b4d0b893e 0x37960408c2894db 0x37ee11882ab0515)) (q (w 0x21ca71cce4d116d 0x542488cb291222 0x3dc4354e4d91d2 0x63a72bc4e3125a) (w 0x20ca72fc0f5010a 0x344384e618536 0x3b4e31b8f4490e3 0x3c8e007800d02dd))))) (q (q (q (q (w 0x29f2793c07710c1 0xdd40e24a7d83ca 0xa6c1c7832f0652 0xad415b8c069e83) (w 0x15445ae867a856b 0x37364d58dcc96bb 0x3d0e43283211099 0x33a27a2c38f0532)) (q (w 0x272a674c0670c1e 0x5ba7a6c8a906f2 0x4f44ca4f4f80ba 0x21c41ad4f519152) (w 0xc844674f53980e 0x24ba7bbc8b71edf 0x1e227bfc97b0202 0x2a146af4f85828e))) (q (q (w 0xefe1ee83be9f2f 0x3e66002800702dd 0x3e6e0068eb31de9 0x3c0e004800f1e05) (w 0x5ce002800702e5 0x270a7cec14d124d 0x1c940814b2b9656 0xe441c98c668207)) (q (w 0x319e1f18d0c8e4b 0x3c2250bc2b7142d 0x3982686c2b70bee 0x1c9c0a74e618dfe) (w 0x41c3c7414f8e0e 0x3e7e1da85c88e4f 0x37627d0c04f0e19 0x25ca7d1c37f06f6)))) (q (q (q (w 0x1d527d2c9710c3a 0x1dbc4564fa786f6 0x2ce659c892a8edf 0x3ea665983211d21) (w 0x34004800f0f99 0x26944b08a0c9f57 0x9a46ef4a0d91f6 0x15442a64fad8cca)) (q (w 0x18743fd454d87fe 0x52c205853a9f5f 0x85412d88708817 0x3ece0f28e589f63) (w 0x3196202813d18c9 0x3ed64a982251385 0x26fa774cee91195 0x23427dbc94f044a))) (q (q (w 0x22e27dcc9551ca2 0x28727ddc941010a 0x71a50ec21b0c36 0x244754fbd883e) (w 0x222a475c00f001a 0x269c7d54fbf81ea 0x3f061da89b69f57 0x3c0a475c98f11d5)) (q (w 0x1dc4274f0390b6 0x21e46e08bd89f87 0x3e967d289789b83 0x262c4c48e970db5) (w 0x6343e08e209f8b 0x3f2620c8caa9f8f 0x1cd2121c6310485 0x15cc71183550ad6)))))) (q (q (q (q (q (w 0x3ee44cd473582ba 0x25540a6899a9f73 0x255411289c49f97 0x3f3e35d89889f9b) (w 0x3ad27e8c2410c31 0x381a75ac00d0012 0xf244ec47b38f66 0x3f5617d82e69fa7)) (q (w 0x25127ebc5f31bbd 0x36c27ecc897027a 0x3f6e4e389bf1d6e 0xc626ffc61d1bfd) (w 0xfec5f9813301d2 0x28b41d083ed07ee 0x227a074cc6f0b6a 0x302a5f9cbf113da))) (q (q (w 0x6f430c4fdd8c3a 0x105c2b889f89fbf 0x1ec4bb4fe1874a 0x10e47294fe390ca) (w 0x1b6135806c9ca7 0x3b62135c0a11d01 0x6cc78b41998332 0x395e1828e569d03)) (q (w 0x36da38ec3a30e39 0x161c6fc4db78b16 0x245e37f89169bf3 0x27c2205c5890815) (w 0x33c75349f1874e 0x3b662c58f0e9d4f 0x2b4a055c6fb0155 0x15d461f4ad39b46)))) (q (q (q (w 0x39ee2d68e7a987f 0x39da64ac1d31929 0x6d460d4e7789a2 0x3aee0da8eba9837) (w 0x7ea723c15f1c8d 0x16bc31541fb81a6 0x397e2c58e5e8c57 0x3932601c58d1805)) (q (w 0x16bc6694e4d92b2 0x28be6d18a2e99a7 0x17b22c2c5851e39 0x6dc58141c38386) (w 0x2c0e2c78dbc8bdb 0xd5a39ac3830e69 0x161c5fc4dbd9dbe 0x3b7e37f8f4097f3))) (q (q (w 0x66200ac1b50029 0x161c7104199819a 0x1a8e3518c3e8b0f 0x3f823ffc6f70ffd) (w 0x1846ce4c3f99de 0x45c08981bc99df 0x27247ed89b69c43 0x134c1d28a069e1f)) (q (w 0xd6a503caf10976 0x2ac4ca4f17837e 0x3d0613088709e3b 0x2a043748d291c9d) (w 0x76c18c4fdb83ae 0x3f9612d82469fc3 0x231a7f3c00b19dd 0x14444204ef19de2))))) (q (q (q (q (w 0x32d471b4fe990ca 0x2f4c5ac86ad0b32 0x3d45f84feb8ace 0x25142ad88969fdb) (w 0xbdc73583189fdf 0x3fc61da89909cd7 0x2aa7f9c4f51716 0x11c46db4ff58c3a)) (q (w 0x26ec7f189771fef 0x9a47424fe390ca 0x2ac40e89fa9ff3 0x187440d89fa903b) (w 0x249448d890b0d2a 0x248448f8923123a 0x242e0f68a929037 0x207248dc2df037d))) (q (q (w 0x2e6248ec61d0d2a 0xc68f491f95f6 0x26042888882924b 0x252c288891c95f7) (w 0x250c4aa8951129e 0x2b4a48ec94d10ea 0xfd402249439cca 0x1b642ad852a87eb)) (q (w 0x14ae36c8e010dba 0x231a68fc0991b55 0x252c44188a51fda 0x38cc4a14e019302) (w 0x2b409786cc9c67 0x200c3fe872113e6 0x2172056c4711b76 0xef2097c9b7053a)))) (q (q (q (w 0x15c60d47978f2e 0x14c6298860880af 0x31123fec28108c1 0x4ec1a14a5794ae) (w 0x2662732c36f1837 0x2e8278ec9911e3a 0xd027fdc1351ac6 0x370445e4ffd8436)) (q (w 0x3ffe30d881c9b83 0x400677e8ba11181 0x3a1271ec1ed1c79 0xcc44375003837a) (w 0x401614d827690df 0xc62803cb8b1d0d 0x391e16f81131c8e 0x40267238a950f99))) (q (q (w 0x3e6a805c6bb030d 0x3e6a806c3570702 0xd6a11bd00d046e 0xb7c0de4f9b9ae6) (w 0x1c9a806c35706aa 0x8fc7954727821a 0x8f416f835a9e57 0x40462b98548a01f)) (q (w 0x3e860e280171f41 0x28aa809c1ed001d 0x15cc4564a2b812a 0x405e0898a86a02b) (w 0x1fda80cc4190e05 0x25d280dc15f02c6 0xc540cd501d876a 0x19c663501f86b6)))))))))) (q (q (q (q (q (q (w 0x40860438ece998f 0x3c5a7c4c49f1f11 0xc6278bd00f047a 0x40744dc5023820e) (w 0x289280ecb8b09ea 0x318c1d550258532 0x38f61588e3c98c7 0x409644290251081)) (q (w 0x90c5a3825d1929 0xe9c21d8ba88487 0x409e636845d073e 0x40a61d2847718c5) (w 0x40ae15881ed0511 0x4034033800b1b39 0x23d48064dfd9bfa 0x40b60df8cf291eb))) (q (q (w 0x368c7aec6e31eb9 0xea41d089e0a05f 0xbee17d8d3ea063 0x4ca69fc3850301) (w 0x1172819c3eb07de 0x93416a5035966a 0x844602866885ab 0x33406981fb0632)) (q (w 0x19402e870283f7 0x40e622b8420a06f 0x40ee46485871179 0x3b3a81ec59d1d31) (w 0x1214231503f8126 0x3cee2428f3aa083 0x5ca57fc6f115fd 0x260a0b8c171033e)))) (q (q (q (w 0x2f420b9c8c90b1a 0x2ba2821c41918f2 0x2ba63788f210c3a 0x3212790ce770975) (w 0x282c1a28223043a 0x2bfc3be82c705a2 0xd8c37882991afa 0x88e51a8d7c843b)) (q (w 0x25dc505c33110f1 0x61c57fc58b146b 0xcc47164c858346 0xc140d18aff1312) (w 0x411e1988884a08b 0xcc443a50499386 0x4136198888ca097 0x31f43be504f93a2))) (q (q (w 0x27341b18d7d0b3a 0x222263ec6f1115a 0x21fc4208869043a 0x31f4198887710da) (w 0x894609904f0ace 0x304e8258952843b 0x894111421d843a 0x8744a588a51582)) (q (w 0x2e4c8248ab70de2 0xe2417b8318843b 0x40c45e18bd304d2 0x166401a852709b2) (w 0x30742408e5308c6 0x147e4821d1cfa 0x67c0d181a50026 0x2740cd8167026a))))) (q (q (q (q (w 0x1ad435c8b53022e 0xe247f5421da08a 0x307452782bf039e 0xa346f88b250832) (w 0x2d4c35a821d03ea 0x2740cd819f02ce 0x1408b81a5208a 0x88e198886a843b)) (q (w 0x3ffa55bc58d0352 0x3ffe37486eb0d26 0x35941b1877f071d 0x22e43788e55111e) (w 0x2ba446884cf156e 0x2b2c465829b0bbe 0x1634466859d1172 0x28e41114ab782e6))) (q (q (w 0x2784574c4cf170e 0x2adc60e848116e6 0x3f240c3858d118e 0x2d4c5658ab3000a) (w 0x29ac35a8ac50d72 0x1f9a6b2c21d155e 0x2adc14c8c1d07fe 0x231c42282250b3a)) (q (w 0x61c2c688b9119a 0x1bc0468fc902e6 0x29ac0028aaf1aca 0x1ae435a8b53043a) (w 0x32d40bd8bd28fcf 0x30745338e55149e 0x2c9420c8e271cb6 0x1ad43f381f5013e)))) (q (q (q (w 0x29ac559800516a6 0x13ac3eb47e7843a 0x207640e84e589ca 0x13ac7ff4ab78c3a) (w 0x1f541c78c2d06ba 0x212440187f90f0a 0x6b451c859908ce 0x1634378833110d6)) (q (w 0xa6c5658ab3099e 0x16345668aaf1196 0x3b0455b8a6889d7 0xa6c2ef8acd09d6) (w 0x163446588c7119a 0x3d5435a81731596 0x8745578a6b0d72 0x541ae8ffe956f))) (q (q (w 0x1c8413c827b071e 0xca403b87850eae 0x21544018331065e 0x166423384831092) (w 0x1bc4267829b05fe 0x2abc5358f551566 0x1ae44c088bf12fa 0x2adc4c2821d1596)) (q (w 0x33b462882d2802b 0x336417584c5018a 0x202c41786771b62 0x29a474b861d1ade) (w 0x26142ce85df002a 0xc1455b8b191302 0x1f9c19b8acb0a52 0x2abc35c86b502e6)))))) (q (q (q (q (w 0x2acc5744015843a 0x19da17fca6b1596 0x1f5457685c309da 0x177427286cd1032) (w 0x2b3417f8ec11a22 0x1bc42c688c7119a 0x307435c86b51596 0x1a1217fca6b0902)) (q (w 0x29ac5658ab3099e 0x15a407481ae8d0b 0xfdc046802b1c36 0x28b4688903116e6) (w 0x307424082ff0d0a 0x1ae47aa8ab3002a 0x358a00ac21d14d6 0xd341be8d610742))) (q (q (w 0x133c37586e51982 0x2b3440e40e99566 0x2334760861d0bbe 0x1ad42c688cb118e) (w 0x177c50042ff8d72 0x2c644c089850b3a 0x37240748a6905fe 0x5cc56583050de2)) (q (w 0x86c35c8f550d6a 0x7d4146829118aa 0x29ac00a809f0fce 0xdf47ed42ff843a) (w 0x2dcc1588a2d0012 0xa3411882ff0902 0x540fa809f18aa 0x2acc35a86b91eaa)))) (q (q (q (w 0x563f3821d14d6 0x1864643834d17a5 0x32d45a982ff8832 0x11ec23a8a6718f2) (w 0x5420c8c1d1832 0x8745598a6b0fce 0x8760fa8f36802b 0x1a16462858f12d9)) (q (w 0x1c86463858f12dd 0x1f9e465858f12e5 0x31f240ec15d0301 0x270c59589230532) (w 0x280643289531376 0x2f3200ac6bb0029 0x2ade4c481a30662 0x1aec00a863f1496))) (q (w 0x2ba60508d7a802b 0x25e2576c23b06b5 0x1e3a5e6c8d10b1e 0x231a628ca410b1a) (w 0x232a63cc9810b1a 0x1c6a63ec9850b1a 0x27ec504881909da 0x4ed89ca))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,12282028127),(28,932325396946477086),(43,247610677356250354299502420008),(52,797222905616375946),(54,130302598029450),(58,100949106390483070995275783),(85,13577348635934797389872),(86,21270102391356940924473125724779323406),(110,10183021592041931055122),(114,7969952806079227412616),(116,5132048864037590736352247914152031),(129,118477903405421912725274630),(144,963870386419859607),(145,8080637788415165923467),(146,12618090910408166268998),(151,8855473062466562695215),(156,123615100178952994481725446),(167,1338782645162543749576811622776838),(168,1825580289944514897476308764278790),(184,8043618170890005594247),(185,1053959971152937055),(195,14362820694),(204,85222285762590),(216,80273610948643),(221,91819019944070),(222,94018043199622),(223,98416089710726),(224,124804368777350),(225,911232676960712175905661231149),(226,14905419600110310195234),(227,92918531571846),(228,95117554827398),(229,99515601338502),(236,194620672491619),(239,2089335797133173826439968242941962),(240,13208413748962376736809),(244,10846928735012546469894),(245,10847144912192706764806),(247,792729753027199111),(253,596756619844850922741820448902),(254,1035927981128999046),(257,7302553858654636807934968194465862),(270,70729798237272470224715911),(273,86871620132894),(277,10994520702001000833034),(278,10994736874783114616842),(279,10994736881380184383498),(283,76472970648196653763477643),(289,76473487400253688703828142),(290,1053944579064430763),(291,1053937981860438154),(292,1053944578930204810),(306,13688060625574446301264),(309,932341339932188702),(346,8892357563211104788625),(349,131953275027600),(350,7505387898412236316570225952514146),(353,11585118260682304167978),(361,11289668611578937106450),(362,2312442299146564760276648040136722),(363,282270278373146871828672757766),(369,9003105586046356021395),(370,1089971177462849682),(371,1089973376486105234),(381,139102986346675),(383,4949502225542595383057993164087451),(405,1058443230822129803),(409,13577348635934797389871),(410,4427461800660425834520),(415,7505387856700126030729720984199195),(419,544759813427198308464242081834),(436,1139531665762648237),(438,11677712430),(462,14499591248083033849922),(478,12027664488512367419398),(479,12027736552154121953286),(499,8892141388778314014750),(506,8892123369431062618246),(512,2028466290842674116885172300431366),(515,139104597278893),(517,12765628834200420605963),(518,12175256455500821782538),(519,12175328513094859710474),(520,12175328519691929477130),(533,1630361895557636173),(546,62871780364736984255660168),(559,936862535235256395),(572,1026937277300465809),(575,3547423),(584,1085494517279621265),(595,12470404365078758055954),(596,12470512453668838203410),(615,1139532216122196063),(626,287236849568908836341021352023),(627,1544798451580813394),(629,344405969339219944229935307278453847089239),(630,20106926480521241309552498935390265431),(650,168229171781655),(653,1026940026482163865),(656,119861130412127),(661,63143441566232495411131400889119375420),(664,109411771653780155100643355),(671,9003105606939358675099),(675,9335142501614775599304),(678,986403777450582091),(693,1139531116543705242),(694,1026942225773822109),(696,9298240006267967611082),(699,121506236194840),(701,810742502202212376),(704,1139536064882999453),(705,1135028616763613340),(706,827014676888993628745944915982),(707,12765628834750780792858),(719,16242262243),(720,73450951463264434129682638),(721,15705358563),(722,1859799),(723,15637995687),(739,13208413754460270542886),(743,8892380109248801398926),(744,128106460790951),(747,124807925784691),(757,2535600816102142132265419658395682),(758,2028404386284037923462673126735878),(759,13282196226605859799080),(764,131957033582792),(765,131957033582760),(766,128108541313192),(767,131957033337000),(785,5111763977949803476796947828408523),(789,277331515939561726010775109666),(790,2515288693821595256373964144181282),(791,13429788193594314162220),(796,1139539913509036205),(799,14630510679),(800,1135039063399416012),(801,1080994218401956012),(802,1135037413930541228),(803,1135039063399170220),(812,918844286824349742),(834,125907907100767),(835,1139544311085883549),(847,13724918087124272185396),(848,13724936103172250435636),(849,9335147007963584700620),(852,138554908754132),(853,1103514965451964596),(854,134706416484532),(855,16443482301),(880,132506453704913),(889,28992077918),(896,14351864145614343323654),(897,8486466158039661658246),(898,14499438098204019736582),(899,14647012050793696149510),(900,14315123789751604543522),(901,2312442300355490579888528234397714),(902,14942159955973048975366),(903,15089733908562725388294),(904,15089887040847405711394),(905,3449143),(906,11142189231282564972561),(907,14508844000472308809646094),(908,3547451),(910,1135039612953878729),(911,3514641),(912,1035941174596911199),(914,355821206282387470),(915,6752197464743073595422),(917,3547421),(918,3023135),(922,9335142492817742848157),(923,1058448728514674830),(924,14499591230488700059682),(925,132506990280849),(926,14794739135668052885538),(927,3186983),(928,3186987),(929,990912328437547147),(930,14647165200672710262850),(932,3318087),(935,4722636725238720970766),(936,32644945066125572801159182),(937,4722789847075960176654),(938,963869287847886934),(939,3547439),(940,2271877479334687806636249575604240),(942,3186995),(945,3383607),(947,1053941280395296874),(949,3547447),(950,1139543212648267957),(951,12215091228),(952,4722789854223926706202),(953,846779546028318867),(954,32644945066126123295170586),(956,14020088512500852293692),(957,80273610948675),(960,109415461452963107158966287),(961,111830250545370408986271794),(962,3547457),(963,3318099),(964,2028448957264014187361744988487686),(965,14942313105852063088706),(966,80273610948709),(967,711649014735487006),(968,15052993570294320398402),(970,1035908187906162790),(971,15052930516600733884422),(974,3023183),(976,2810191),(977,4722848418062922276878),(978,3514703),(980,247613398288011824690650169360),(982,3187027),(983,1089951383434608754),(985,9335151511563211866289),(987,3449175),(989,3514711),(991,9335137988668561154249),(992,2842911),(995,3514715),(998,1080944184179867760),(999,1058466323049701515),(1000,2150183021712667094620374800023562),(1002,3383655),(1003,35063091988392191936053318),(1004,3449191),(1005,111611974123661),(1010,3023211),(1011,1080977170870698079),(1013,3481963),(1019,80273610948728),(1021,37783212016548400826384464),(1022,7674777890848593273003),(1023,4612194984015461744688),(1024,4612194984016132948048),(1026,125359158419656),(1027,8053899350),(1028,35063092006408789468790858),(1030,287236849347507371761057022026),(1035,1053922586415644778),(1037,343044839871536195210678183567133537386542),(1038,66499000599488434212601996),(1039,1040449725315760270),(1041,16443400371),(1042,1288077325875011610),(1044,4612231017210527318076),(1045,4722789854223926640666),(1049,70375052902448),(1050,1288072926217846801),(1051,27918336094),(1052,28186771550),(1053,28455207006),(1054,38689869442725882091987023),(1055,3394610777814538117142),(1060,111227595520068409375907920),(1061,12618090908207934595091),(1079,684627416971264121),(1080,1026919682631098536),(1113,4722762847470307696671),(1114,104575551798932480008347677),(1129,1085496717980852429),(1130,927821796849270862),(1132,819735405792378934),(1134,837749804301860922),(1135,70729798241776068778418319),(1137,8633787858466026315806),(1139,14315123807345938333762),(1141,981883686357368922),(1143,122408203798455938494070850),(1144,7822338331537795268742),(1146,6936818045462168944774),(1148,114363101438023),(1150,316940156329556390618482655263),(1152,13577348635934797389885),(1154,100949254004974105169363023),(1156,1135006073687965820),(1157,8670811988390934077609),(1158,1053958323832209555),(1159,103367400792108542938767439),(1160,1491096),(1161,10551929466763845296145),(1162,1058448728716075162),(1163,1657386792259280913),(1164,1135007165749575709),(1165,842273747645841542),(1166,343044839871536195212154076228615865319472),(1167,309519165960727831065789857834),(1170,1338782651207984607975840436797446),(1174,963870386016215063),(1185,76171219020333934464827560),(1257,95667176218673),(1258,196819561537603),(1259,196819561537571),(1260,8412692695292820635790),(1261,113813010628689),(1262,113813011112078),(1263,1612398074985767010),(1264,623994626214575619725585899720),(1265,11142049619144025038865),(1266,3383583),(1267,2629919),(1268,68725785362461),(1269,157788509012016),(1270,1288079525166702614),(1271,1058459725644046478),(1272,1085496718383546573),(1273,3449209),(1274,3088705),(1275,846779546028187787),(1276,8929215044004330766538),(1277,13872496542763753201752),(1278,28723642462),(1279,23287824478),(1280,329432215763844110074550417587762241667167),(1281,576512431430483982),(1282,27717009502),(1283,599233709255209296722970951818),(1284,36574286196931022469922886),(1285,113259899199566),(1286,594245071879327059109264850984),(1287,3481959),(1288,38689869460746878073749542),(1289,4464634545523806421080),(1290,1058466873409683663),(1291,1085494517682217105),(1292,38690090848697360352673840),(1293,11142297321521979711530),(1294,586835264922934209310628372494),(1295,1080949679992578107),(1296,114363101986887),(1297,9298001285247925452954),(1298,11142315338119512449038),(1299,1094477525801844870),(1300,113812742217870),(1301,7932924206644854997131),(1302,623994626214575619725585907912),(1303,72846340956976084891861126),(1304,2028404384168196360188290884845583),(1305,932341891634348167),(1306,13825671246),(1307,1139543212648366288),(1308,125358889861273),(1309,1139543212648317130),(1310,38689094485796358988152846),(1311,1139513522008596634),(1312,963850593868234838),(1313,927840490828922958),(1314,3481935),(1315,232756908816962640674497576974),(1316,4612231017210325631005),(1317,119861130018911),(1318,707150362641645626),(1319,623994928667413969166757707983),(1320,232760536037143348928926007322),(1321,3416379),(1322,2580767),(1323,284383374490713567236697926273087931102226819888513058),(1324,1134987379708313724),(1325,1026942225773895887),(1326,1040449725382910154),(1327,139103523545288),(1328,96768767647759),(1329,3481903),(1330,20771479611372406942638275606601916430),(1331,125358554357967),(1332,1135024764445753439),(1333,117661569892447),(1334,297135835857880420980431011864),(1335,199018786103370),(1336,1292563332980850710),(1337,16980418780),(1338,2810143),(1339,28413003779752411055472662),(1340,599233709292125307270466224332),(1341,932332544376094859),(1342,38689426680315922522431502),(1343,14362787926),(1344,1139536064883155144),(1345,3416445),(1346,3514655),(1347,932341340804694166),(1348,932341891634380959),(1349,16980418748),(1350,990912325216264334),(1351,986391133402873998),(1352,842260551895662682),(1353,1058448728581857446),(1354,842269348257251467),(1355,63145348290971402350547985950191345693),(1356,1062978718233223343),(1357,5866762749257175728218),(1358,3416411),(1359,27506309415048039130251290),(1360,1134993976173994014),(1361,10604257310),(1362,968388282987126926),(1363,14362353750),(1364,2744607),(1365,2951834874649078087697),(1366,121508719665298),(1367,963865988372881454),(1368,62871780463815627174445190),(1369,125908443971679),(1370,3247018808625449869326),(1371,981902377182027862),(1372,990912328639307915),(1373,1040432130981970062),(1374,8929260079443331440723),(1375,138548934582331),(1376,1035930179346415677),(1377,1089973374874959933),(1378,1089991520709894349),(1379,119857371611231),(1380,113260301844575),(1381,117658348355679),(1382,8929278060856559296542),(1383,842269899086766219),(1384,932347939015483531),(1385,1085497268004847784),(1386,8486340030308973068315),(1387,132505715417264),(1388,3481969),(1389,3383659),(1390,309521584070648513799190675530),(1391,1040445877024571527),(1392,596758434119240261596547211430),(1393,3449203),(1394,38884584370724171464149310769110007942),(1395,8634058125027579117706),(1396,7637740263871517638790),(1397,1058448728715903115),(1398,842270998598467723),(1399,968388282986643591),(1400,8634062630277010899082),(1401,8486484158686758821927),(1402,8486430115490425069607),(1403,1914089222441615402),(1404,1085481323207401670),(1405,8486466127797655748697),(1406,1135037413930401964),(1407,113259898986583),(1408,8633918497494601515146),(1409,576504186167091222),(1410,2028404384168011861222355525255174),(1411,2170465435547780508135207559380998),(1412,6862832853051513225232),(1413,1134993975368638494),(1414,3416435),(1415,70730241089747271422206090),(1416,11142315338119445266446),(1417,15704342583),(1418,8053997654),(1419,51680335159311),(1420,7651115062),(1421,37782437010069385881198606),(1422,100616455241779),(1423,5111761502068101349323393093853198),(1424,936862532081139847),(1425,13651153631026661179442),(1426,8633913992245169733770),(1427,657603620183785518),(1428,1245239),(1429,1053944579064004651),(1430,139104597270589),(1431,990912328639144095),(1432,70730204196259672953536647),(1433,986402131606552718),(1434,1085492868750647503),(1435,76170997632377407489564826),(1436,13825917006),(1437,13208332681418425950255),(1438,16242229475),(1439,626470808782878213465190285513),(1440,129207784136843),(1441,1058466322848465038),(1442,129207784038539),(1443,1139543212648317098),(1444,932356185352691847),(1445,1058448728581857422),(1446,139104597278781),(1447,1139544862318485724),(1448,9335110971469111836861),(1449,1859767),(1450,9335079442422691348680),(1451,986406529451647123),(1452,134706416525492),(1453,68916704763853643288092819),(1454,111834973213594453799485490),(1455,990912328639144083),(1456,139104060407989),(1457,130303873360014),(1458,103915594293390),(1459,1139531663749259406),(1460,96218677321870),(1461,788221204657979531),(1462,11585073225236054728730),(1463,3416427),(1464,1103514963975757970),(1465,1085481323139809415),(1466,788222854663643278),(1467,65977879126102),(1468,936862535436583047),(1469,38689574254271261716135983),(1470,1085497268072218825),(1471,986391134678106271),(1472,932341341543014539),(1473,1040445877024596103),(1474,9298248997517256466510),(1475,132505916866767),(1476,1139543211574493391),(1477,12618090910408166268950),(1478,1058466323049865370),(1479,175930249535536),(1480,905332938320978086),(1481,131953073455153),(1482,131951059410991),(1483,14020088508102268911676),(1484,13577366650333239574576),(1485,114363102093451),(1486,1026942225773961431),(1487,1026942225639629000),(1488,981870484633411611),(1489,129207314825421),(1490,968388282987135177),(1491,1080963428250878096),(1492,8892393619499203035336),(1493,125358889951436),(1494,851282596235452572),(1495,132506990534832),(1496,208915598639157),(1497,86446239585475346231975950),(1498,1914056233065988110),(1499,596756620066319953411897024646),(1500,132505044336838),(1501,15200693639618629337136),(1502,125908444364895),(1503,7896134285344537362527),(1504,1094477526070542490),(1505,139104060383445),(1506,963883579619401744),(1507,1080981572138434655),(1508,14315123791400871985186),(1509,981902378188660782),(1510,1135020366399242335),(1511,1080983771698561119),(1512,1058466322915647686),(1513,139104597270716),(1514,6715263390866586460175),(1515,120410617782426),(1516,1288077324264357913),(1517,14020102025498824900657),(1518,4722789871818260496410),(1519,4722848418613416312911),(1520,8634067138824709456076),(1521,37783396497502685851615326),(1522,986391685037965471),(1523,13356005721448725102666),(1524,132505110650929),(1525,104576031414278396255133725),(1526,76171219020335037466517712),(1527,134702725243050),(1528,10551960980964509982742),(1529,86446239585475346231975958),(1530,14315123789751940145186),(1531,1139539913509396685),(1532,4722776353871411855374),(1533,576512431430516758),(1534,102815746965565),(1535,4722789864667407892497),(1536,8194979881215310306588647251050566),(1537,3247018808627060531226),(1538,1035925232752582790),(1539,1026919683100868776),(1540,4722789871266356781078),(1541,4722929496601989464156),(1542,1139539913106481325),(1543,4722789853673566847002),(1544,2596448045819939095722619451408464),(1545,12483493946),(1546,8929070911221921120426),(1547,13577744960948678787176),(1548,114363102478471),(1549,11584825526706189361181),(1550,132505044336775),(1551,4722888963654916227154),(1552,8486466158589753508040),(1553,1085489020191482032),(1554,15906570445),(1555,797232803033186448),(1556,122407096840658888262115334),(1557,125359158263965),(1558,13208413754460270772294),(1559,71032878431571747421151432),(1560,13429788193594314203180),(1561,8670811983992216232071),(1562,9335137998015416795348),(1563,14905419600110645796898),(1564,534850549461060152197859377286),(1565,8707921672962785788108),(1566,1058466323251216591),(1567,76171255918323485374070989),(1568,139104530301141),(1569,132506990280809),(1570,4237642504136466491770432380115204790121152546),(1571,851278747542053002),(1572,9335151511563212128460),(1573,175933739761724),(1574,14056963983500848717912),(1575,8892380107599735521449),(1576,7895918112562423578719),(1577,1053937981860438171),(1578,932341341542989959),(1579,2332724719933924086383570313297926),(1580,1288108114348269599),(1581,10551960978765486702617),(1582,5756032695184325312527),(1583,8486488679886492393677),(1584,10551947485560401289245),(1585,76473450457222096153608392),(1586,34156102417216046910119953),(1587,2434178864865653283477311055216692),(1588,986403780672577695),(1589,8486484121854260568154),(1590,8634058125577939419334),(1591,9298244509318241714380),(1592,120960977616923),(1593,130306826453197),(1594,990912328102273183),(1595,15089999657227509891106),(1596,1035945572643422303),(1597,104576695564619044209549341),(1598,1080981568917209183),(1599,1053937981860438159),(1600,282280554095039643588458020882),(1601,12507189738243388162054),(1602,963883582438498399),(1603,76171182131347190535807180),(1604,981886983818403975),(1605,145657470096019569166547312004427082432546),(1606,68725785452592),(1607,626470506182420868841535291536),(1608,32342160285471893740576790),(1609,792729753094414482),(1610,1139543762806472877),(1611,73148683047312037668110543),(1612,8486479672687237652682),(1613,13208337187768711700559),(1614,851283146058317978),(1615,12765709898993713274909),(1616,309521584070549423607439925273),(1617,102816485294234),(1618,1058466323519676623),(1619,1139540463399272636),(1620,2170475350252355925755882562535503),(1621,8670987639222433071242),(1622,132505111232621),(1623,69521130771167260804972683),(1624,4746653365566915466453483746058440),(1625,819754099772031030),(1626,1103511116020621519),(1627,87421510402063),(1628,1139544860908806301),(1629,8412701696994047139994),(1630,9298240006267967471818),(1631,139104060350652),(1632,1139543762471190740),(1633,1049465718582927530),(1634,76473450479738995181469900),(1635,114363102224523),(1636,284758853980834210783664201807),(1637,103366642786331),(1638,1062978719844114637),(1639,109412029912708484048838735),(1640,626470506366937860168507170961),(1641,307042983687456028022492430370),(1642,1139543762471190745),(1643,1040445877025063113),(1644,114852565094406983399596124),(1645,1139540462862295197),(1646,132506990485703),(1647,132506990485680),(1648,122106119917489475364913186),(1649,14351810109017361276934),(1650,64383048328715367900954771),(1651,12322848430735546228806),(1652,130305953980587),(1653,96768768688143),(1655,599229175598796675348692066443),(1656,13318999609771288756258),(1657,76473192009122789901680778),(1658,1089975025887764626),(1659,73146911988722182323912850),(1660,8929066404872709161106),(1661,1139543212648243401),(1662,1049431081818857606),(1663,15089945614031377539106),(1664,1090000317138518221),(1665,792729753027223687),(1666,14056995511447220715608),(1667,1288077325875011598),(1668,6368958896100940945218756199923752),(1669,104576695600647841765384221),(1670,1085481323140030609),(1671,1094495119531794579),(1672,9298244509318241714379),(1673,1085485721589465289),(1674,9335115476167982416072),(1675,9335137998015148269772),(1676,10551947485560669921311),(1677,1094477525197996179),(1678,8117553796212002873523),(1679,8671005660219421614219),(1680,1666430276136091730),(1681,13208332681419164295238),(1682,990912328840200339),(1683,623994927929458630678025765012),(1684,1139543762806735053),(1685,1067478470241165512),(1686,76473487395749536770457772),(1687,1441220604195102737),(1688,1058449279075868826),(1689,8965964399367460831366),(1690,932356186829086859),(1691,1085496714558021774),(1692,27808651550416138681237526),(1693,981904030141407378),(1694,8486322025257252274310),(1695,76472675473255582055694476),(1696,896312544523829383),(1697,120960977551507),(1698,120411087610010),(1699,936862535235526815),(1700,542281213413427157804422217866),(1701,73753441168072177142382770),(1702,71032730812578761746538634),(1703,1094478076094660755),(1704,932341891634348177),(1705,15637995688),(1706,139102986313901),(1707,1049465169229701263),(1708,1040428282691272873),(1709,103366643761299),(1710,1085497266528559277),(1711,1288079523287638030),(1712,16443400372),(1713,9335079442422691332250),(1715,1630433364417462314),(1716,1103514961828012178),(1717,12212194965348715659298),(1718,1139543212312354989),(1719,8620303888645783627377463232553007),(1720,1135011021960085660),(1721,98416425255046),(1722,579425458483194356600140841094),(1723,16616688737389691836617105506075492358),(1724,8929066404873044705419),(1725,788210208669253766),(1726,1441222253462552605),(1727,1135039063399309484),(1728,8412701699742960402574),(1729,1058470171944542378),(1730,13651113095330943262802),(1731,11031603344631304355874),(1732,1878064824006098994),(1733,4722789847626051567654),(1734,29922832695026112912244742),(1735,8855139785649448001595),(1736,76171182131347188388020378),(1737,56523849801498869098733582),(1738,563001634427650090),(1739,986404327542382734),(1740,824246153117778006),(1741,73148092724475682144600210),(1742,599229175598864247485581377675),(1743,117657945710678),(1744,9298244509316563935374),(1745,16175112368),(1746,9298140864396686942298),(1747,9335092958170114023623),(1748,14020102025498287898653),(1749,8671005660219421343883),(1750,1049465171377447046),(1751,1035947225669755014),(1752,13651113095330943262770),(1753,129207784546474),(1754,927828394320977935),(1755,12322888959833724805134),(1756,4665484109443757495728421985124487),(1757,111225898279992691517685777),(1758,66800641758581733673123996),(1759,12617969311018801094687),(1760,708163969013848120577982390350),(1761,8855274911783164182555),(1762,1085496717980573866),(1763,76170370389031857075880091),(1764,1080994218401956011),(1765,163425616307353245215308726278),(1766,1089970077414260850),(1767,8412526042313250930856),(1768,846779545692659851),(1769,846779546095444138),(1770,846779546095444141),(1771,133055739748507),(1772,810742502202261534),(1773,1139543762403811501),(1774,1139543762470928564),(1775,9298244509318241452204),(1776,851276548451590279),(1777,842260551761551502),(1778,1002758937318736161087940681743),(1779,986399381686542483),(1780,963886882651299986),(1781,71032804599555056316268682),(1782,76473487157030168680571050),(1783,995415378779332754),(1784,6862977020473640075402),(1785,842269349196808334),(1786,1085495068847669424),(1787,1139543212648366256),(1788,12322906976431257542726),(1789,842269349196734606),(1790,4908885406505379406583762569609350),(1791,73148645725928042867335277),(1792,5801338663746843266007961497813086),(1793,7600878270131204579382),(1794,8486321992267675230262),(1795,9335151511563211866284),(1796,1139513522210095274),(1797,1058470170803527855),(1798,15235178663),(1799,8633787863964255625246),(1800,623994626140594960057253593254),(1801,96768768532615),(1802,8892141388779454971934),(1803,1085496717980590253),(1804,7490215850328657715346),(1805,1085492869287575764),(1806,1139544862318485692),(1807,8043492043707663343646),(1808,824252750724522122),(1809,990912328639144093),(1810,13355929156955920621615),(1811,1058466322915647630),(1812,113813010899089),(1813,837753099548024890),(1814,83568655515672),(1815,131957033410728),(1816,5608467799828595417175),(1817,76171219020333935337275560),(1818,7305734908138730094727),(1819,1080981022584717456),(1820,7600878300365559554063),(1821,9298212923638247186507),(1822,1085468127255666827),(1823,1085482419764977679),(1824,127004197142558),(1825,128104850071694),(1826,8634058125027780444298),(1827,842273747377578131),(1828,842269899086880907),(1829,6936818041062713122950),(1830,539769060099315557196938428422),(1831,9335156008563756302517),(1832,1288079525166702606),(1833,128657693171867),(1834,837756402579759239),(1835,711652309847171095),(1836,13208386729564038815782),(1837,8670996655768945770638),(1838,153825742750172195952898288667683769876514),(1839,10551929466763308425241),(1840,62128715694127),(1841,130305752514731),(1842,11585118260681968443421),(1843,96768767614991),(1844,9298194954321929101383),(1845,6973693518111499796614),(1846,72846488521905530851418279),(1847,4746653365566915461945481910894726),(1848,69521130766643865874161798),(1849,792729752087707787),(1850,1135033558256984169),(1851,1080981022718935184),(1852,14462490573459618586630),(1853,297137347494716228791800496162),(1854,1085481323139948679),(1855,6752296548333794738314),(1856,222109200908327),(1857,936862533691826311),(1858,9298240006267967209642),(1859,1089997561312190569),(1860,1053968764226060393),(1861,76473561092627450245251228),(1862,564555066033151200969620537478),(1863,824256600089026695),(1864,98967590600824),(1865,824246153319178382),(1866,9298122849998177460310),(1867,9298249001915302977622),(1868,13355924648408021327914),(1869,1035945026109628550),(1870,64381867629007709475594376),(1871,1058449279075877039),(1872,8043492070650799120522),(1873,1058442681200779430),(1874,7600770212331275804806),(1875,103366643605651),(1876,13651113095330339184727),(1877,139104060399804),(1878,138554707320949),(1879,9298248983227028275317),(1880,124806650757288),(1881,8412557571359201657000),(1882,1026919682631073959),(1883,9298249016208954138736),(1884,8929206002164486258781),(1885,247606446115881703097323814922),(1886,819723859510845494),(1887,1089971173771354166),(1888,1135007722015465502),(1889,65893947393870761792094364),(1890,103367400738063698075312153),(1891,1035947225669820618),(1892,500184299868763656465291255862),(1893,990912328102273181),(1894,14020088508102268911645),(1895,1085463728873414798),(1896,68915671624569631903293594),(1897,1139539912234213546),(1898,1094478076094898346),(1899,16242204855),(1900,100949106358957323512569887),(1901,103367622207080622914215958),(1902,8117531279314652823704),(1903,1000352270272777460026809008157),(1904,846779546565165203),(1905,8670987630975357599883),(1906,846779546565255338),(1907,76473487395749536770457777),(1908,8855148803289835233310),(1909,2028374673607142817089751238328326),(1910,120410617364555),(1911,8080516174183870578843),(1912,8486430102296889712670),(1913,4192710258614144095408718211193115768867061794),(1914,1139513522210095258),(1915,963853886832238615),(1916,8633913996085943459883),(1917,70729023428980979902242951),(1918,711654509138894875),(1919,6862891406993494630427),(1920,7896044219949998620695),(1921,810742502202146832),(1922,1035926881885814886),(1923,1035927977906790439),(1924,1085495067438088337),(1925,1094476967924981783),(1926,233104854622302),(1927,916151800327122249307646722098),(1928,3367548648892260790728930442054176270729756678),(1929,31133049944370581283749902),(1930,1441222257086529583),(1931,71031291808897980798419078),(1932,968367938397724810),(1933,138554908754137),(1934,111230030877649032968880176),(1935,1966209),(1936,73148867487726778214138000),(1937,564566551012904980684949651611),(1938,7895918079570966880271),(1939,8855085735302731653135),(1940,747805852612901954708832616486),(1941,1058470171944280203),(1942,411078048925814595148352666896638757109794),(1943,963866537256673375),(1944,1914089222441812010),(1945,932341891634380939),(1946,1058466873409659027),(1948,1058466322915647623),(1949,1085487920612253835),(1950,117570471193471488694116358),(1951,1085496717511090311),(1952,1067478468093370536),(1953,12214992912),(1954,11806735941479722090543),(1955,1085496716705767594),(1956,1085496717511073962),(1957,1058463573800632415),(1958,1135039057962598461),(1959,8043492070650799079567),(1960,8855419025868774957083),(1961,8412557569709464420506),(1962,1035948325181448397),(1963,767576023550124882096065527823),(1964,117570471175457090184601610),(1965,9335137998015349260457),(1966,76473450448211049077776560),(1967,1026941675816779983),(1968,921139219441970303187357696050),(1969,38689869402176441069002778),(1970,960671695881713977011655163933),(1971,563012082136997935),(1972,891425031574052344718489354278),(1973,6288294709540321106910483858055195),(1974,16616688732437931716369072554770653190),(1975,10603651102),(1976,122406174417886809864421391),(1977,1139544311153205436),(1978,1139543212648169648),(1979,12215107614),(1980,7896026205551489368087),(1981,14765654105),(1982,132506722099376),(1983,8043744286519219970071),(1984,16309207126),(1985,71032804635591001771688075),(1986,136128068440738034159215693611858126782470),(1987,11585037196439035723823),(1988,111829881547431942942285874),(1989,8633913992795529773222),(1990,70729023460506727251017897),(1991,38689869460746878073782314),(1992,13429788193594314154028),(1993,33067857343278268256500813882572209388418291269666),(1994,1010267275345448851108805279782),(1995,1932094270001618958),(1996,981871590655615111),(1997,6899847980176555196550),(1998,6863008500583537827867),(1999,13208332681419566997542),(2000,16616688715104353277841031299877453839),(2001,6973711525362110013470),(2002,9298240005716868702286),(2003,64684505060910222651138134),(2004,100067639132328),(2005,1080962878159519856),(2006,9298244509318241558704),(2007,37783212016547851070570576),(2008,1049464069583937707),(2009,108203104088588605979025455),(2010,1053944575439527979),(2011,8855491099955487432747),(2012,86447494243346119557873678),(2013,7600896314764337471503),(2014,8670956114573656211590),(2015,684613119896707095),(2016,8855473044873370263623),(2017,6862837345655286128655),(2018,940910601112712702931940065340),(2019,264947581558443103175456276494),(2020,71032730817082911062605962),(2021,9298140900131283918875),(2022,9298212957725321977899),(2023,12281905238),(2024,1058470170803527819),(2025,69823878775441777262977166),(2026,1103514962096447634),(2027,76171219020334484220641449),(2028,8043618171433854951451),(2029,76473487400244890865991861),(2030,38690238436166247341867100),(2031,8670987639219748421766),(2032,100617260548135),(2033,827013467077969007503118884911),(2034,1053939631262097546),(2035,73148092724462484783751307),(2036,684626314170916880),(2037,626470808745984725866184605840),(2038,86441664482177448642060313),(2039,8043618171438351753274),(2040,8486484108109022879815),(2041,6937153602757642903437406078885910),(2042,111225787635561995961163824),(2043,100949475365900790123339790),(2044,76171182140359338062487722),(2045,626466576398653769611267530779),(2046,1414224295265525810),(2048,981871590654828571),(2049,623994324019996159026714984582),(2050,1360149213027319846),(2051,6937183316945289473972841579470870),(2052,594267742891346064199224705136),(2053,12483747926),(2054,6936818045460759527558),(2055,8670811988390866796691),(2056,1139531116342124698),(2057,68915524037108992392355987),(2058,1139532216457429020),(2059,7637776301465502171283),(2060,71032878391039350438740102),(2061,842260551895662712),(2062,6937183316948720518830955654995990),(2063,6899906535768341037198),(2064,1085463728873414795),(2065,824256599484997779),(2066,747786511497275891038583717902),(2067,72846414743955678869184710),(2068,76473450457222095818039496),(2069,1085468127255675049),(2070,626468388938715869480406302854),(2071,9335137990317962666160),(2072,76171219020333936948150475),(2073,905332936777318548),(2074,8892357580805170086086),(2075,8486466158036507517062),(2076,8043721780623295242378),(2077,856725236946700783730016108570),(2078,109412029908202684592807978),(2079,1085481321395208337),(2080,1085481322938507406),(2081,71032804604059206840533146),(2083,128653061988458),(2084,15704719466),(2086,138548666663033),(2087,16912679036)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568015,get4 s2568015 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568015 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x292c5358ac509d5 0x1c6e16f8cf289d7 0x292c275818702d2 0x27ea275c01518a2) (w 0x3b046b784e51042 0x177c2c688cd159a 0x15445af818699db 0x20bc6c28cd9092e)) (q (w 0x3a5c2ce8d6f1016 0x29a430e8ced130e 0x292c35a8aaf09d6 0x314456585df02e6) (w 0x13ae63c8c7d002a 0x2c945b386a72025 0x115c25880e309c2 0x21ac51c859914ce))) (q (q (w 0x29ac5628ab30662 0x292c2678d431596 0x314427586b50b1a 0x372407440e3802a) (w 0x2b140b482df06b6 0x61a074ca4b14d6 0x314435a80e901c6 0x3b0427640e3802a)) (q (w 0x177c2c688cd159a 0x1fe44138c4481d3 0x2b745f3851315b6 0x13862ce861d0bbe) (w 0x209c1d687d51859 0x154452d8cd908ba 0x2aa275c59d1a86 0x2b6c3fc882717b6)))) (q (q (q (w 0x167427583ff17ce 0x187407489871d2e 0x5cc56580e314d2 0x1ad45358ab30de2) (w 0x314463e8c791496 0x133c6a140e3802a 0x31440718419149e 0x292c35a8b3d002a)) (q (w 0x5ac6ce40e394d6 0x366c2a740e98016 0x2c20d903702e7 0x5407186b51496) (w 0x6b42bb40e394d6 0x13ae2b38646899f 0x10e2fd804307f9 0x25c21fec58f12e9))) (q (q (w 0x2332276c8c90b1e 0x1aec07143fd87fa 0x326456c8c1681c7 0x2b744fd83ff1042) (w 0x177c30e86f10a12 0x2b7447c8a088c8f 0x26ac4d18ead0b3a 0x3ab430e8c108fab)) (q (w 0x177c37889a31366 0x18143f286509043 0x9946c247e58de2 0x2f4a132c6f10c3a) (w 0x33540e9826916b2 0x325c321482f8ace 0x2b142b38cd5105e 0x21d43c28d7c91f3))))) (q (q (q (q (w 0x2124198880310d2 0x35ea401c6f113a6 0x48c40180a1151a 0x6940cf81a3002a) (w 0x23e42cc846701c6 0x40b2401c5670d6a 0x106c22b8d971af6 0x16640b3854b0a92)) (q (w 0x5846924a098ace 0x200c0918794955f 0x2abc0d180151412 0x1ad447c859914ce) (w 0x200e071856714e6 0x200c80c81952085 0x23e42cc847b07aa 0x29cc07186b5002a))) (q (q (w 0x5943a148038ace 0x1fdc40187cc9413 0x23e42cc8a67155e 0x1aec53986b5002a) (w 0x200e07185671412 0x23e61d2843b13f1 0x350c0b98165177d 0x61c2c58a0a95bb)) (q (w 0x6945b3c0a71e2e 0x107c5df8161151a 0x20bc47c8a390c86 0x200c56e8a7319aa) (w 0x5435a80e30ace 0x5845b38a8c97b7 0x38dc53c841f177e 0x166421b81a3034a)))) (q (q (q (w 0x159c4018add17b6 0x2d9e00a86b501c6 0x2d9c4c4858b12ed 0x191a2c5c6bb1006) (w 0x205c3ca87af0d2a 0x191e52c87cd0fee 0x2afc40d82250e9d 0x274c500891d2092)) (q (w 0x69403788df163e 0x2a3480b81a3033e 0xc14378864702c2 0x2cf42c58a4f002a) (w 0x191e0718a090d6a 0x2a32401c86f0fed 0x68c4018d4308ae 0x5450486470b32))) (q (q (w 0x1394626464781c6 0x187436b85df0b3a 0x205c3ca87af0d2a 0x29643e68a410fee) (w 0xde453246d78de2 0x274449188ad12a6 0x237c58f90490662 0x69403785771726)) (q (w 0x58480b819b0346 0x162c52780e30226 0x15a42a886b5167a 0x106c0b9481b8c8e) (w 0x5440d86d702ca 0x2cf42c58a4f01c6 0x1aec32385510d6a 0x1ad479085488c8f)))))) (q (q (q (q (q (w 0x191c5df8165034a 0x3b7236bc0e3002a 0x2b240dc39f086e 0x259c43d85df1d2e) (w 0xa9c57f89811312 0x68c0d2806f178a 0x1bc408981610336 0x2f1c2c580e30d6a)) (q (w 0xe2c6fe40ad8c8e 0x2bfc0e781cd030e 0x4342c985950086 0xf5c2c586b50336) (w 0x38c0b281a50ad2 0x1b5c2b185650756 0x2ef400a80ad177e 0x1840b940438c8e))) (q (q (w 0x2b45df81650086 0x191c07186b5002a 0xd6c0c340438d76 0x1c0c0cd8067062a) (w 0x10c31f8015206e 0x364a056c0e3012e 0x2f2c4e9818705be 0x66c80b806f0122)) (q (w 0x61a1ebc63f0de2 0x29045e783d702be 0x2b431f8d99002a 0x2b635d804301c6) (w 0x10c05686bb0a41 0x2e6c35a81728087 0x120400a8c510836 0x3512056ca4b0086)))) (q (q (q (w 0x2c456b8c6303f6 0x3a071c4631562 0x404481580cb1a7e 0x6bc39a81570492) (w 0x118c0718f2f00d6 0x345c35a882f1b5e 0x542b38b871472 0x10c2408c5f1566)) (q (w 0x38e056800b1496 0x2acc7638f4b0c45 0x7ee525848118be 0x368419884cf0145) (w 0x9846de8b3d1f92 0x2c45d7894304d2 0x36b42fb80a315f2 0xeac2b48c6f1b42))) (q (q (w 0x317c0fd8b870ac6 0x2b2c5598a4b0902 0x36b40588df487af 0xf5c80c8bd10146) (w 0x2acc24080150d6a 0x2e1c2b180ad0016 0x292c02180e303f6 0x1b6c2728d0487af)) (q (w 0x3b044668acd06ca 0x1bc40c3858d1172 0x21c2267cacb14d2 0xd6c06c823101c2) (w 0x6bc08384cf05be 0x3cbc57c853d0a82 0x36842ee8dad0bee 0x2b463c801518de))))) (q (q (q (q (w 0x158c1d585690aa2 0x317c07181fb170e 0xf5c35a8ab30902 0x37d2056c0431496) (w 0x2f4430c8dad0502 0x2d4c0568f4b2032 0x7ec5c3856307ae 0x10c240801501c6)) (q (w 0x318a056cab31496 0x1512071c5190a3a 0x3442083cbb909f2 0x28b20fdc9e10b6a) (w 0x38a1ebcc6f0b6a 0x1aec05640e38902 0x2b5c6028318815b 0x351425d80d70a4e))) (q (q (w 0x351c0ca81970a92 0x2e1c51c8daf08c6 0x120400a856714e6 0x10c05686b51eaa) (w 0x7ec1fb8d10899f 0x1fda272cc990832 0x2c6c491458b8662 0x254c43289d11656)) (q (w 0x1bc2c588df0662 0xf5c6d68da11a8e 0x6947aa801517da 0x2e1c0d185770246) (w 0x120405684cf09ca 0x39ac1c544e58086 0x65c65582391bfa 0x40645db8619032a)))) (q (q (q (w 0x13922c5cb3d0832 0x48c2c58c6f0b6a 0x120400a81a3033e 0x10c05686b51eaa) (w 0x18fc55b4123899e 0x198a056c123015a 0x2b2091c5b50b6e 0x134453c40ad8d76)) (q (w 0x1ad46948d1717c2 0x2ef429080430ace 0x40c453c44cf815a 0x2b5c141831889cb) (w 0x15241d580a701ae 0x44c0b08aaf151a 0x2ef4272841f177e 0x1ad456e81a5099e))) (q (q (w 0x29ac02180150a42 0xe9440d4283815a 0x5456e81a30506 0x2b453585210d6a) (w 0x321453542838b26 0x403c3228666899f 0xd6c05382310502 0x2efc08982df0336)) (q (w 0x540d284cf02ce 0xa0c2cc856714d6 0xa0e05685210086 0x407a272c31506b5) (w 0x36742c5ccef00ce 0x133c0b382830016 0x2b453585210d6a 0x2abc2c58bbe8507))))))) (q (q (q (q (q (q (w 0x1b842b181670a96 0x1ad400a8bbd0506 0x2b453580430a42 0xf4a00ac0ad099e) (w 0x1aec00a404387da 0x106c5cd854a802b 0xa0e25a8b5e815b 0x133e5d5844119a9)) (q (w 0x24aa00ac6b90029 0x148600a88b70b1e 0x2eaa2c5cac90642 0xc8445b458f8826) (w 0x163600a858d0c47 0x18fe4cf8821134d 0x41e08381230b1d 0x269c4d987d5135d))) (q (q (w 0x1adc284858f133e 0x151427c845c8c8f 0x162c08386470daf 0x29cc2c786d6820f) (w 0x2852083c58b020e 0x162c0838bd109f2 0x163453f41078b32 0x163656584f9802a)) (q (w 0xc944354107820e 0x321c35b863e8c8f 0x14245d585b3135e 0x5419888728c7f) (w 0x3340b681a91652 0x3afc27089348daf 0x24a446b893110e6 0x24e449b893f1276)))) (q (q (q (w 0xc9444344e1802a 0x2e6439681888fab 0x4be42e812f00ee 0xa3410d8291123d) (w 0x18740978659051e 0x4be37888c7136a 0x1cb630e859d0fc9 0x177c39683251109)) (q (w 0x120423387d5025e 0x4be23a847b0906 0x4be09783251119 0x138409783251111) (w 0x120400a811d0062 0x349c478412f81da 0x4c608881310396 0x1dc148828d0cb1))) (q (q (w 0x11fc3fc81891732 0x21945f387ef15b6 0x233c4e889c316ee 0x47409780311392) (w 0x141c07680cd0262 0x4d41ff845708aa 0x1bc455c85490a8a 0x138c23d8483002a)) (q (w 0x1adc23384750c7e 0x4762c581070902 0x268c4cf85df04c9 0x26cc4d589af1d5a) (w 0x125c2558a67134e 0x120423386b7023a 0x299a08ec58b020e 0x285464384ab0b66))))) (q (q (q (q (w 0x41c08e84750902 0xc8446c411d8b16 0x388c0d78111025f 0x2ae424180150dae) (w 0x151422a8507019a 0x299c2558549099e 0x162c083811d14e6 0xa7403b87168263)) (q (w 0x6ba0c4c0151e0e 0x62432c8b251c46 0x21943fb81110062 0x33409889c9119e) (w 0x115c22a850701da 0x2ae42a48545026a 0x299c2558c3d0d6e 0x1bc408e8a73099e))) (q (q (w 0x11d423d84830902 0x3a2083c58b020e 0x41c2c641118836 0x22dc2c4892e820f) (w 0x10545d5411d802a 0x2ea43198baa8263 0x2e1c28e813114ba 0x2b1c190811c8313)) (q (w 0x16343598107023b 0x99672b8f78820f 0x115623a86a314cd 0x4242bb44758902) (w 0xac190833111b2 0x118c29e841b0a0e 0x41c00a83c11a26 0x158c2b281230756)))) (q (q (q (w 0x2d6c46c44cf820e 0xac190801509c2 0xffc29e841b0a0e 0xeac1e0845d08c6) (w 0x159c64386b70ac6 0x3ea2270c5a50aca 0x16260eb81d103aa 0x542c984cf09c2)) (q (w 0xeaa267c58b020e 0x2ca2270c51d135e 0x141c01587f70212 0x1174231853d0836) (w 0x24f44d783ab0782 0x159400a84cf09c2 0x1acc2c581070ac6 0x3c641928576899f))) (q (q (w 0x185429e841f0a0e 0x186c30e84ed0ae2 0x1c8434a85df0ff6 0xfa42d286b71592) (w 0x2f3437083ab0fce 0x154434283fd0a42 0x119c2b185650ace 0xff608384cf0b22)) (q (w 0x267c4d185df1f5d 0x269c4d989af1d5a 0x169435b8c8714b6 0x159c2a883fd0902) (w 0x133c23381070aca 0x2b2c27c81078d66 0x2e8a083c11d020e 0x29cc2a38bab0966)))))) (q (q (q (q (q (w 0x68c488411d8a32 0x56083801507fb 0x41e1d284af17c1 0x409a267c51110f1) (w 0x68c59444e189fa 0x13e628f891089db 0x1182290c1c92005 0x7042904547832a)) (q (w 0x15de6b9819a8a43 0x24ac42689171271 0x163630e86088b17 0x16460af81630f99) (w 0xd6a2c9c23b1a79 0x10dc211463f99ea 0x1b5e190893e8d0b 0x24e2378c9a70755))) (q (q (w 0xc7c44347178642 0x66a396c9390e43 0x110430947d5813a 0x1f9e00a8a048fcb) (w 0x1fbe37d86f51395 0x1fee37a86f71391 0x230445e8bdf1191 0x540a685369037)) (q (w 0x20be03c88669043 0x27fa478c0151919 0x7943a9491d802a 0x10fc6114753802a) (w 0x247e70788ca887f 0x2f9a3f7c7ef13a1 0x546ca4923880a 0x278637e89769367)))) (q (q (q (w 0xa324ffc6fd1331 0xacc2484a018566 0x28263188cde940b 0x231a50ac3290e11) (w 0x3bf41a14a2d985a 0x20ce00a88329497 0x296637c86fd13a1 0x1d4a3f7c7fb0fdd)) (q (w 0x8c46034a5d810a 0x7347eb4a6585ba 0x29ae4fb8d3294d3 0x29961ab8a6506a9) (w 0x5640aa81bd1925 0x2ace00a8fc6951b 0x70255bc2b103dd 0x6f41a94ab982aa))) (q (q (w 0x27dc5358a2702aa 0x29ae0ac8ab893ef 0x232a55cc23b0379 0x29764db893914ba) (w 0x2f7241cc0151071 0x387c4644ac7802a 0x2a2c3188ca69593 0x2b6e5c289769597)) (q (w 0x63a0c5c0150315 0x54278418f802a 0x63600a818c89e3 0x14e20c8c0150321) (w 0x5429b4539802a 0x14d600a85348a6f 0x13da27ac01509e9 0x5427944f7802a))))) (q (q (q (q (w 0x14ee00a853a89e7 0x1142227c015089d 0x542264451802a 0x114e00a8452889b) (w 0x280a51ec0151479 0x544f44a03802a 0x2b7600a8bf093d3 0x1bca57fc01517c5)) (q (w 0x5441b46f3802a 0x27f600a89fc906f 0x203241dc0151075 0x54607480d802a) (w 0x2c7e00a8bfa9637 0x1d254bc015152d 0x546734075802a 0xdb600a836c96cf))) (q (q (w 0x200245ac0151169 0x545084801802a 0x2dde00a8c1e9423 0x316a509c0151425) (w 0x545234b85802a 0x2e6600a8c0a948f 0x20a25d1c0151765 0x543b84829802a)) (q (w 0x294600a8a508ee3 0x2dea5d7c0151e19 0x543ff4b7b802a 0x2ece00a8f668fff) (w 0x362a5dec0151f1d 0x5453e4bbf802a 0x2c5e00a8b1694fb 0x2ffa415c0151055)))) (q (q (q (w 0x547304bc5802a 0x2f2e00a8f62978f 0x3fca5e6c0151fb9 0x545f94bcf802a) (w 0x2f7600a8e0097b7 0x40725f1c0151fd9 0x5450c4bf1802a 0x29de00a8a769433)) (q (w 0xa3a00ac0151811 0xb7c18881bf0056 0x2fee7cb89fc97e7 0x247637c891d18f5) (w 0x199c610843b1961 0x3d453b4bff8902 0x3016145836c94ef 0x13d2604c06f00f6))) (q (q (w 0x99445b4c0b8f76 0x50c5284265925a 0x303e53a84f694a3 0x3046145802d03f9) (w 0x305e1448d570515 0x161620285851305 0x27b60c589ed1dfd 0x3d4a60fcf2510a9)) (q (w 0x1e40c74c239e46 0x8f47618618988b 0x314603b818e989b 0x4ec6be89e70319) (w 0x316e044846293cf 0x60263cc2a710c5 0x4ec0c640cb8196 0x31f60ae8ed08303)))))))) (q (q (q (q (q (q (q (w 0x3216002800b023d 0x323626280c30f11 0x35da64bc20104ed 0x2ec029801d0402) (w 0x63c0c6827b04f2 0x3266178847f0eae 0x273a655c63d1ab9 0x82c73d4cd98c3a)) (q (w 0x325e64b8f2c99cf 0x32663c28c99071d 0x42e08581050f5d 0x1bca676c1350321) (w 0x58c5754cef88fe 0x3416541883695d7 0x20aa689c00b1ce5 0x1f9c5dd4d258436))) (q (q (w 0x11e1fc80469777 0x2c6a693c2911065 0xd744194d33844a 0x35161bc8f149a7f) (w 0x2f426abc4372071 0x278a6aec3f107d6 0x7d439b429d853a 0x315404c81be93c7)) (q (w 0x2ffc2fb8f7c9acb 0x5a40688af09adf 0xa24195828e9aef 0xcae11d83111d66) (w 0x326bec23d1a79 0x361611d8b691be6 0x36426c5ceb306b5 0x2b1a31ac6150c6a)))) (q (q (q (w 0x28246534d91893e 0x313c61a4d938c62 0x366e24f853a9b2b 0x32a26cec59d1385) (w 0xa046134ca98b3a 0x108621c84209bfb 0x632700c27b06d9 0x3a32707c7a708fe)) (q (w 0x34dc006c00d0012 0x2d402d806c9a6f 0xacc222405b88c2 0x28246fe8614888b) (w 0x118c81386311b2a 0x15d42bc8a5f0782 0x48c0718b870ace 0x169435b8f1f0902))) (q (q (w 0x19fc3734d9594b2 0xae45a38cab167a 0x249a613ca59184e 0x20fc6fec9530642) (w 0x1b9c099837d01da 0x2d4c0e0867f01c2 0x6bc5a38b3d1d62 0x351c04f82811546)) (q (w 0x15f42a88c271ada 0x17dc1fd8cdf13fe 0x118c03083ff0cc6 0x159c66e90271772) (w 0x48c5c38a5f16fa 0x19fe52c8f1f0902 0x273241fc6fd12a5 0x127c3488c278dfa))))) (q (q (q (q (w 0x4cc4454e1f892e 0x13dc06d812b01da 0x1f0c39587b702ee 0xd8c0a188b50f92) (w 0x15f42a886fd115a 0x31b41f783ad13fe 0x2e1c52f85790ace 0x3c7c240812314b2)) (q (w 0x233a06dc337030e 0x1ddc5428c6107fa 0x50c35a8343127a 0x1bf445689cd06c6) (w 0x36c24f8e1f0582 0x27fc2be8337030e 0x159c63683c30b46 0x29645c38a5f0af2))) (q (q (w 0x36e78f84810246 0x356c80d8b9b02dd 0x1bf478f848106ae 0x15f46ca80db107e) (w 0x31b41e286e30dbe 0x15e42b3867f0c62 0x48c52c8b8714be 0x3912095cf1f0902)) (q (w 0x4ac66382470502 0x18c463683ed1efa 0x15e452f867f0c7a 0x12045c381230ace) (w 0x91a095ca591e3e 0x96c66384250ffa 0x11ec37f86f084b7 0x15d42bc825b0902)))) (q (q (q (w 0x26473843ef94b2 0x19fe1228249000a 0x91c63f80051ce1 0x1dde6d38c6c8de3) (w 0x1f2649c81a90e41 0xa223fec4810245 0x1b7c2cc48b59822 0xa445448b929823)) (q (w 0x369e1ff8d9a98ff 0x3a2a70fc31f1271 0x73c0e38d61121a 0x65405085490572) (w 0x276456b81af1cfa 0x198c31e83a30742 0xfac5e88f1f07ee 0x149452c856707e2))) (q (q (w 0x1bf44e14d618256 0x20fc1c1881c9c6f 0x73c00380e70ea2 0x29641b682b90146) (w 0x3a42073c06f0522 0x32c2a447518dfa 0xe140e580cb82ae 0x39c158809f0ea2)) (q (w 0x14946b0819f1c6e 0xe844ec8ad70ace 0xfac5e8861b0746 0x18f43ed841b07fe) (w 0x29641f883f70cc6 0x40d43df812b1e3e 0xe841d183eb1e3e 0x6ba073c12b14b2)))))) (q (q (q (q (q (w 0x28e4231817b032a 0x2a0426c86e90902 0x104c1d584d11ac6 0x296407387fd0256) (w 0xdb401a8b24832b 0x20fc1c487750396 0x5ec0d78aaf165e 0x186c2688e371472)) (q (w 0x1364374835d1786 0xdb21f8c13514b2 0x116c1f8481d851e 0x134431e8d63032a) (w 0x1ff454083ab1786 0xffc52c80e70256 0x3c7c20c841b0826 0x71c0e58750832b))) (q (q (w 0x2b46a183f18392 0x3c7c2408567183a 0x222a056ca59032a 0x61c55a81958dfa) (w 0x13640d786e90706 0x323c55183ab1472 0x14246ca8099012e 0x296452f806f0256)) (q (w 0x2abe24087fd01ce 0x148c55ac6b91221 0x6a403486669ac3 0xeac293863b088e) (w 0x4ac5578d6114be 0x2ee41d68d951842 0x1ff40738a5908c2 0x3c7a034cf1f0902)))) (q (q (q (w 0x4ac52c84151a2e 0x40a4658444780d2 0x3c7c4d78481088e 0x2b40738d9514b2) (w 0x22b2557c6fd00d2 0x2a8c0cf8d618dfa 0x18fa72bc143029a 0x18fe52c86e90d72)) (q (w 0x20fc24f8e57153d 0x2a7e336863f030e 0xeb454f86b1184d 0x184032848108c6) (w 0x3c7c4ff800b00ce 0x136426b8447084a 0x14246ca83a9074a 0x1a41ff80ad0256))) (q (q (w 0x323c52c40ad955e 0x2d843a844479e3e 0x198c2f98447055a 0x28e45cf843b0cce) (w 0x3c7c29387fd0902 0x39c0958d9514b2 0x1a60568aaf00d2 0x199c29380b11fa5)) (q (w 0x2b61cf83a50c76 0x2762073cb7d1a29 0x12441f5812b8162 0x11141b644478756) (w 0x151403683ff0eea 0x652222c61b1e76 0x111463683ad14ee 0xdf40c3883f1ff6))))) (q (q (q (q (w 0x136426886e906ba 0x18f43a884470742 0x2eac68b8e3701ce 0x2a8c50b8047015a) (w 0x29645398b831e3e 0x6ac0d285990a12 0x11a056c069035a 0xe2472a8445039e)) (q (w 0x6b40d581a5107e 0x38dc5e1863d00d2 0x4d426c86e906ba 0x3b1c65784251ac6) (w 0xe9468b80ad01c6 0x166426883a114e6 0x16a023cf1f14b2 0x1d44046803b056e))) (q (q (w 0x11c5af837d07e2 0x345c374863d084a 0x13642688bc3195e 0x1a40d583a1074a) (w 0x296453980e31d8e 0xee05685991e3e 0x149c1f5812b15ad 0x29cc78f80e30076)) (q (w 0x1a40d6859914b2 0xa4231403b815a 0x2b62418068808f 0x199c66e80b108c5) (w 0x1b7c06d883e81c7 0x18c42bc8c6d0782 0x1ff452f87bf01c6 0x2b401d856700d2)))) (q (q (q (w 0x2c42308dbd14b2 0x31b41f68f7d07de 0x69407186310dc6 0x159c03487fd14be) (w 0x2b401d857d0af2 0x31b201dcf1f14b2 0x1fc4317406987da 0x91c03380e8815b)) (q (w 0x36e01d89e08163 0x352a073c6fd1375 0x24f2074c69116a6 0x4ae37e888b01ee) (w 0x148c1f7c6b51221 0x176c00383d087e3 0x17cc334820d0c7e 0x18243a880e70436))) (q (q (w 0x186c31e837d1992 0x395c41f8cd50dd2 0x1fac54e853b026a 0xe8428487b90f6a) (w 0x36c202859709b2 0x309c24f859f1c6e 0x27fc28c8aa707e2 0x13441d48d1717c2)) (q (w 0x296401d84d7074a 0x2e2c35c812a888b 0x111448780e70a46 0x142428c8aa701b6) (w 0x2f844ff83f1184e 0xec26b84d11a2e 0xfc61d283a914b2 0x14d2222c56714f1))))))) (q (q (q (q (q (q (w 0x186c54e8cd50aa2 0x243c664849f0f6a 0x2a9c22289ff080a 0x142452c8bab01ce) (w 0x111e71b803b13c2 0x75c0e881d50ea1 0x135e2bc8d288923 0x2ad226cc6fd1279)) (q (w 0x135c68b84471472 0x309c1f88a590922 0x29642dd8c62888f 0xfdc2cb849107e2) (w 0x17cc655875087e3 0x2d842cb83f101ce 0x165c3318a590dd6 0x18ec51c83ee87e3))) (q (q (w 0x111c2488a5907e2 0x297c29283ee87e3 0x2964223849107e2 0x111e35c893887e3) (w 0x13c21f8c3f11e3d 0x1e8427b44e789ce 0x148e39b836c8a33 0x244231fc5590f11)) (q (w 0x1e860d187758d76 0x1efe24f87b5954e 0x1efc0d183ef184d 0x37dc2e58ad287df) (w 0x9740e68d55168e 0x18c43b68cbf0712 0x386c2cc843717c2 0x67c2b38545165e)))) (q (q (q (w 0xec52c849113fe 0x125c1f787bf87e2 0x101440643ef9e3e 0x20fc16684d8901b) (w 0x1d44553837d0d76 0x32ac2ee85f71952 0x19f430d86e70cc6 0x296478f859d0c0a)) (q (w 0x1f0c57187c50fd6 0x17de1f784050a6a 0x17dc3a8cab501cd 0x297c2ca8b3f1c6e) (w 0x12440d1803b0aa2 0x27fc3368a591e3e 0x1f0e0d18ab48bef 0x13472b863f029d))) (q (q (w 0x3041c883b90762 0x113c29d8535036e 0x1e943e3867d089a 0x1fa43f685b115c6) (w 0x39c2ce86051012 0x38dc30d84050f86 0x2d3c37284670982 0x60c2fb85991c36)) (q (w 0xfc478f849107de 0x1ed20a7c9ff14b2 0x16645228467120a 0x203433b85511016) (w 0x2cf46628e370b3a 0xfbc1f8803b0b76 0x296478f866d09ae 0x53e0a7869313fe))))) (q (q (q (q (w 0x166436f8b7d14bd 0x68c0a787508763 0x283c3ef8202829f 0xe4c201880b073a) (w 0x19dc2d686c707ca 0xed43eb84e71012 0x9d440e439d8b3a 0x181c03781db0436)) (q (w 0x283c3f58db70b92 0x222a201c3b5148a 0x13dc27886bf025a 0x16741ce84030f72) (w 0x68c1f78649076a 0x1f0c073439d9e3e 0x2a9c71b861b073a 0x13542558b4f0dca))) (q (q (w 0x166470d84670982 0x53c29485670f7e 0x29641f88f1f0922 0x4ac1da8518829f) (w 0x27fc35a8aa7120a 0x386c23381070d66 0x68c1f7803b0b32 0x309c1f88f1f0922)) (q (w 0x1f0c71b80e7029e 0x4ae35a812a820f 0x101455383b51a72 0x15442b389ff0d66) (w 0x68c1f78e37020e 0x39c0a78c2714b2 0x4ac27b41078f86 0xed42e187dd0f76)))) (q (q (q (w 0x3314359859b154e 0x30d42b385790bba 0x41c3188c411c36 0x53c61387c301ce) (w 0x12440d183ef0076 0x41e52c83f11e3e 0x159c52f8595167d 0x38dc2d28cc48257)) (q (w 0x1ccc522844f080a 0x296401d89ff1abe 0x119c0838aa300f2 0x3c7c1f88599090e) (w 0x113c5548834829f 0x15146b183ff026a 0x119c246814f0956 0x6a445685991c36))) (q (q (w 0x6b437e886500f2 0x29641f88f1f0922 0x38da0a7c1071546 0x1acc59f813d1566) (w 0x159c52f859513fe 0x22b403c814f0aa2 0x6a40d686fd10ca 0x12440838aa30076)) (q (w 0x22b20a7ca591e3e 0x53c3ba439d827a 0xfbe37e8864829f 0xffc09a8e0f089d) (w 0x1ef2201c5451ac6 0x145c0db82cf0e0a 0x4046df830f0d92 0x102435c81db09b2)))))) (q (q (q (q (q (w 0x2914073844f0bb6 0xebc09487130f6e 0x1ccc1d683b5076e 0x1c9455581af0e62) (w 0x2a9c09a817b031a 0x130424983ef029e 0x167c61386e9092e 0x196c5a78e37095e)) (q (w 0x123420184d50dca 0x1b840838aa308ce 0x3c7c52c84910b2a 0x167435c80e689cf) (w 0x2c3468382bd09b2 0x1e9c3cf847f16de 0x139c2a583ff089e 0x12bc5a78c271c6e))) (q (q (w 0x41c551840309aa 0x1234233814f154e 0x3c7c3708a590b2a 0x6a46b042bd8922) (w 0x63c6af80f5032a 0x166c7548c2689b3 0x2d3c6628c410d26 0x113c2028e370c62)) (q (w 0x1cbc3998b0d148a 0x1b8415e89ff09b2 0xec23384870b2a 0x3c7c24881071546) (w 0xaf60a78aa714b2 0x17742cd8c9b01cd 0x4ac61a8cc50b42 0x15e42ba803b0c62)))) (q (q (q (w 0x27fc26c87310fb2 0x2a9c15e85990ace 0xfc478f8491029e 0xee0838aa314b2) (w 0xec71b8beb1ac1 0x27fc26c872f153a 0x16642a885670afa 0xfc40838aa3057a)) (q (w 0xee0a78aa714b2 0x20fc03680591ba5 0x38dc4ff8c91016a 0x297c07a83fb0dc6) (w 0x199c7ba85510ace 0xacc2cc81950cd2 0xfbc24981ab035a 0x1bc042807906da))) (q (q (w 0x2a8c0a78aa70076 0x3c7c1f88a590922 0x2c4122403b820e 0x1b61ff845280b3) (w 0x1664058c467089d 0xee01d80da81cf 0x63206dc163046d 0x127c29b410780ee)) (q (w 0x65601d8a02829f 0x362122c49f09ed 0x65215ec53d1ca6 0xec3f343ef80de) (w 0x2f6c4f6894487e3 0x184c21b8c3a8923 0x195c3f387f889b3 0x145e153838e89cf))))) (q (q (q (q (w 0x13ca28cc2150bf5 0x19522d0c51101ea 0xec58d45f7854e 0x1afe01d88368c7f) (w 0x2c3435f46c7953a 0x1bf62ce867d0d93 0x13da392c03b13f9 0x341436c47338f76)) (q (w 0x1dd601d8b768ea3 0x2c7a3cfc7bb0e49 0x2d7440d47a78202 0x233441b849f161a) (w 0x113a3dac03b117e 0x362441b45858b0a 0x14ec2058f848f73 0xebc54e85570aa6))) (q (q (w 0x23f441b8bdf076e 0x16ac5bb43af880a 0x6e430543b78b62 0xe441d7440b836a) (w 0x102c24f88fd076e 0xebe202883716de 0x14ec0c8844b09ed 0xede2ea8b3c8323)) (q (w 0x20ea2a9c03b1065 0x121433347bd948a 0x1f1615388328f7f 0x1f5e45f8c1f0319) (w 0x1c923eecaf71075 0x1fa60c587df950a 0x1fb614c8c990de5 0x19a2404c37f1f4d)))) (q (q (q (w 0xbc1e8480b8be6 0x20363f5883a87a3 0x1d4630e86f70ea1 0x206e13482671d3d) (w 0xb9241fc03b14f9 0x3e044c348fd81ae 0x18dc20b8a98921f 0x27660fc8c54882f)) (q (w 0x154a4f0c61b1201 0x11642ed49ff86ba 0x1b9a50bc28d0cd2 0x2d1a52cc37d17de) (w 0xfa41e84a77847a 0x7c4405828d0bb6 0xc1c7b443d18be6 0x1f7620287dc860f))) (q (q (w 0x202e1d58ad71c35 0x6340c780fd0271 0xd5462983528273 0x2a7e677818c94fb) (w 0x292551c03b0de5 0xa2c6898c9302be 0x2a8655088ce954f 0x2aa61bf837b1b9d)) (q (w 0x2aae24f84050a75 0x2abe497892b126e 0x23044648aab1199 0x341436e4aab917a) (w 0x1a61cf80689567 0x32c2270c6b709c1 0x117255acc210872 0x10a42064ad78872))))))))) (q (q (q (q (q (q (q (q (w 0x5c1108b0495ef 0x2c7c0c68345009e 0x20dc52989fd150a 0x108c21d8cc0967f) (w 0x159c578854b0956 0x24163de890496bb 0x11a623684690f21 0x11b601d8a53106d)) (q (w 0x176a5c1cbab170d 0x38ba5cfc6b10b3e 0x2f0e2ed86611c86 0x2f6e0a183631055) (w 0x154a3e2c03b0f89 0x302c4fe4c2786c6 0x19b435e4c0b876a 0x30d670682888d7b))) (q (q (w 0x20e2620c2a711e1 0xd945594c538076 0x318e34a8b989567 0x285254cc6311531) (w 0x28561c7829f0546 0x152208ec51d0239 0x374a647c5451c32 0x2b8c33c86930f66)) (q (w 0xec4df88390b3a 0x271c59e80650c32 0xd4c76a87cd0582 0x23d40fb89b71ab6) (w 0x16745bb47b383ea 0x271c4ca849f1923 0x1a4c01d8169130a 0x381c3e686bb0d6a)))) (q (q (q (w 0x8f4118823b137e 0x23d40fb89b70f66 0xe047d547b383ea 0x7b43d98c9b86fa) (w 0x36424b8b768f67 0x8ec4df87cd0b3a 0x32a64db835b122a 0x284458f84ef16ed)) (q (w 0xd3474289bf0b3a 0x40244658ca9026a 0x26144e489c71d6e 0x1aec01d86b516a6) (w 0x269c7598fab05fa 0x1ecc0fa81ed03b6 0x2652277c1f7136e 0x2d94777806f17f6))) (q (q (w 0x22a401d825d04c6 0x7d42c888cb06fe 0xc4c1ad4ca989de 0x13bc12e8ca9195f) (w 0x13bc0fa88f489df 0x5540ac87cc9953 0x8c418983529963 0x18c1a94cbf89de)) (q (w 0x1fbc6c889c69993 0x156c35d86b5130a 0x33243e68169132a 0x7b44d38cbf1d66) (w 0x4d427787b31396 0x7d46548cb11152 0xa444ff88f489df 0x13bc147828900ba))))) (q (q (q (q (w 0x3c3a3d9c23b000a 0x20e469687ef95c6 0xb0454982890692 0x3b9c3f788389527) (w 0x232c78989728fdf 0x26c04f813507fe 0x8f4698861900de 0x2cf44db87ef0e6e)) (q (w 0x73454982911a7e 0x18543f74a938582 0x8c4144826304ce 0x1aec4c28a931f56) (w 0x13bc35a86b9167a 0xb7c3e682d90582 0x13bc18c803b0f66 0x1f342c88aec89df))) (q (q (w 0x16462778113022e 0x232a3d9c6bb1309 0x16441ad81350fd2 0x232a2c8c4ef01da) (w 0xa4404a803b147a 0xa3c1448bf300de 0x3b41ae85910622 0xc541a9459189de)) (q (w 0xa322c8c4ef0b22 0xec1ae83171a4e 0x232c07683ef09de 0x1644277823b1c42) (w 0x43c19888868fdf 0xc541aa80cd0f9a 0x1fbc277823b1392 0x1b2433c44ef8b22)))) (q (q (q (w 0x27142ad88a68b23 0x2036406860a8fdf 0x28f64ca814d129d 0x33da549c4350c55) (w 0x1cd2576caeb0482 0x1abc2a446878d0e 0x1abe341868106aa 0x1cd613486e30c89)) (q (w 0x2dea5f9c03b1019 0x18f45694b7b8076 0xb3458d4ca9839a 0xf1e1e385da9637) (w 0x27f2658ca551cc9 0xac46ac4cbf8dee 0x33de19888649993 0x12a2689c03b177d))) (q (q (w 0x345627a84f70986 0x2acc36c84cd0d3d 0x1a7e3f3882706ca 0x394269cc35f0389) (w 0x3db40c64cef99de 0x3f418d831d06c2 0x1bcc501883308fe 0xc844e64d4b8076)) (q (w 0xd0c1af87089aab 0x2f226b0c1851eb2 0x17b46b08b1f1e7a 0x358601d86f30e32) (w 0x362620e823f0c31 0xc7403f80831ac1 0x1df41c78d4b06c2 0x2d3a6a5c03b0fce)))))) (q (q (q (q (q (w 0x11f459a8a81196a 0x358620c8f8288fb 0x2bc26cac0ab1399 0x37de0058169121a) (w 0x28da01fc03f0265 0x2772706cf75042a 0x83439b4e0f8832 0x3d3a70cc23d0516)) (q (w 0x1846ab4e3781a6 0x39461488f5a9aaf 0x114a6e8c2411ba1 0x1efc61d4e57810a) (w 0x122e3188f750916 0x1efe0808c0f1a0d 0x27ae15389eb1069 0xa24730c2ad180d))) (q (q (w 0x2112738c2d92056 0x259a739c8cb1b76 0x25d44b8896f1f12 0xec6054e8b92d2) (w 0x2c0e01d8b029817 0x232c468891f0ca5 0x3a5e1da82449d1b 0x97e05a825f048d)) (q (w 0x3a7e2b385790849 0xda62bc838106d1 0x264a756c23b1ce1 0x27a26d8c9971b62) (w 0x127c6d84ebf8532 0x2e4c419467b8cf6 0x12f2768c03b1b63 0x3d341c744bd89aa)))) (q (q (q (w 0x3c3604288c69dff 0x23344638acd0b21 0x2b3611e86148b23 0x2342787c9f31071) (w 0x3c4e4aa88af0302 0x123c241896d0755 0x3c7e2388450891f 0x1942673c3e319cd)) (q (w 0x30ba328c3db07be 0x2b9a617ca6716f2 0xfac2cc4f21806a 0xf541d08dc69e4b) (w 0x8fc55d4f2d9b5e 0x28408c8e7f1a3e 0x3cbe0fd8c1c9a3f 0x40da79bc6bb07a9))) (q (q (w 0x2aec81b4f3b800a 0x3e346e74f4b80c6 0x119421b84629e9b 0x32c66588adc886f) (w 0x3d3e03b8fe9183d 0x233a7a9c09308c5 0x1ffc46848499092 0x3d9e1a68eee9ec7)) (q (w 0x37d26f6c1d31bd9 0x2eac70d4c4f989e 0x37b43214f798ace 0xf2c5994f819b92) (w 0xb7c8114b33813e 0x3e160468b729f07 0x3d027c6cea70335 0x316c5584f418b6e))))) (q (q (q (q (w 0x27c61d289f09563 0x3712393c10f0e4d 0x12242474c5b8472 0x123e1d286a28913) (w 0x3c522b7c56f1a51 0xfcc03446a38dfe 0x23e622188f880d3 0x35da37fc6ff1a89)) (q (w 0x2c38d4d298016 0x206e40d8acc8e37 0x2ea25f6c12317d9 0x2a2c6534ba98246) (w 0x2fde5fb8c3e9517 0x1f420c4c4810311 0x1747a547d1836a 0x329e0c18f4e987f))) (q (q (w 0x2ac2320cf810c81 0x2845724ab1800a 0x1bde37b8bcc95cb 0x38a50cc6fb1431) (w 0xe5464640e3890a 0x32360b18d84979b 0x2bb21e8c2b107a1 0xec77f4aed8016)) (q (w 0x14ae37a852a9a8b 0x100a1d8c5b90761 0x24423044039502 0xec1c74d778906) (w 0x63c4f2877d1b0b 0x1bd637a8c629b8b 0x30fa37cc6f91565 0x5ac7f34ab3800a)))) (q (q (q (w 0x318e04a8c8c987f 0xdb231ac23d0c69 0x9a457e4c8d810a 0x1abe35786909dff) (w 0x166278ac09f03dd 0x118222acb8708aa 0x3de2695c9dd1a56 0x2c5c2e34f4b8956)) (q (w 0x15642aa878a9e9f 0x11447f8897a8aab 0x1e46ec45598b0a 0x3bc42e345859e06) (w 0x22fc46788cb118e 0x23043c188ce8b8f 0x20be41788d09e07 0x2af2036c3b500d9))) (q (q (w 0x19ee3dc8b0d0cf6 0x301a55ecb451c31 0x2af46a64f7985f6 0x14dc3e0818c957b) (w 0x199c7d886628a6f 0x18ce6d9863309b2 0x6323e0c38313ed 0x2924fbcba31fb2)) (q (w 0x22525d1c0070016 0x38ec4cd4f81827a 0xb5e17582d69c77 0x24e47c7c3211391) (w 0x3e9e77e882a9f2f 0x2112319c6331989 0x25ca7d4c8cb054e 0x3627d7c8cb010a))))))) (q (q (q (q (q (q (w 0xde44aa41098212 0x398255fcabf112e 0xed42784e618562 0x35966b2828e9f63) (w 0x3d063098f410c31 0x1662663c481198d 0x2c6a28ecba90a3a 0x19b476b4b1b8076)) (q (w 0x184413f8bc29daf 0x2f0e75c89ce8c23 0x231a75ccfc112e5 0x36fc70189350202) (w 0x13c477884f309e2 0x2ec412b87089c07 0x2ec61c782050dba 0x14c7e0c24d0fa1))) (q (q (w 0x233a7e3c3430682 0x292a7e9c86b0662 0x1baa7ebc88f06c6 0x16062c083ab0c76) (w 0x20a27eccfa91065 0x23342a888cf06f2 0x223c3588a5f11a2 0x36a27eec8c51856)) (q (w 0x30ac44788d10aa2 0x3f745d4861b1542 0x34142ca88c514be 0x2a864628a5f1542) (w 0x127c092812d09ed 0x21346328936825b 0x24da615c939112a 0x39744e14c659626)))) (q (q (q (w 0x178c2f0890312ca 0x195c32a85ad0bbe 0x36a601d8bde9a0b 0x364272ec6c70a69) (w 0xec41d4fdd8076 0x113a7f4ca0f1fcf 0x16746164fed880a 0xd4a7f9c3b51fe3)) (q (w 0xafa71bc3571c6e 0x3fee0e881d50246 0x3ffe09e8efd112d 0x400e2be88a314bd) (w 0x2e865d08fff1289 0x226a2d0ca750b41 0x20d44264a7586c6 0x27f40808a851256))) (q (q (w 0x8944154fff963e 0x403e18f887ca013 0x24ba809c7bd0ab1 0x3fcc3ca4f9d9f3a) (w 0x271c48b88628f2b 0x23347788244a033 0xac47ad42459182 0xec5ca8c98a03b)) (q (w 0x407e47d89a512c2 0x2654454808517f5 0x3122811c03b1196 0x1ab61cf83a10d5a) (w 0x21f27ecc03b1fb1 0x3e5a818c9990662 0x284c45250378d46 0x28b281cc8a9115a))))) (q (q (q (q (w 0x28b646588cf1de2 0x17da52ec03b14b9 0x195479345f788e2 0x20ec5428ad9031a) (w 0xdb45c9859113fa 0x2f8435c84831dde 0x1a4c1b4803b02ce 0x18f4133861b181a)) (q (w 0x208c1ab81350582 0xe04375826106a6 0x101c5ac859908ce 0x3e244db482383a6) (w 0x26144e38995137e 0x410e14d86549e4f 0x20ec5718ad91e4e 0x375435c86591072))) (q (q (w 0x99c30d83690076 0x1ab413083530582 0xe04375863d181a 0x101c5ac859908ce) (w 0xda635d882303a6 0x31fc32a84670a8d 0x2b640b78f271aee 0x20e441d8f3b15c6)) (q (w 0xb04729803b0d76 0xe046ad835706a6 0x159c35c861b04c2 0x74c6ee83690afa) (w 0x3772203cddb0702 0x21022a3c38103a6 0x2b642fb865999ee 0x69451a803b1076)))) (q (q (q (w 0x36444ca46ad8346 0x1aec3568985138e 0x356c2a8803b02de 0x229a356c357026a) (w 0x1ed42c380851abe 0x27f454286bf153a 0x408c14d8f1d0076 0x2d8c41d836d15b2)) (q (w 0xb042a8803b0d76 0xd5c02e813506a6 0x186c13086ad01b6 0x159c6ed84070a8e) (w 0x7541c083690afa 0x3fcc4c840db839a 0x1ab64cc899312f6 0x25d46c886bb12cd))) (q (q (w 0xd5c09a80db12d2 0xe0401d854704c2 0x101c1b485670aa2 0x364466587b881b7) (w 0x1ae406d4369893e 0x36e35a8381192a 0x21aa2a3c21b177d 0x2eaa3dac8cf0a22)) (q (w 0xbbc640482393e2 0x5dc1c782510172 0x2e6395878502f2 0x18120bbc33110d1) (w 0x1712177c4290866 0x3dca395c20b0402 0x16744a5457f8afe 0x381449b49f1929a)))))) (q (q (q (q (q (w 0x3036144836c96c7 0xeaa640c56f1a2d 0x1862652cca51aba 0x2e6c53d4ccb8b4a) (w 0x35763f185ee99ef 0xae26c8c03b0f79 0x8ba6eacf751c1a 0x11fc0c04e058e9a)) (q (w 0x289c48a4f738de6 0x18c46668cc4a047 0x14c1dc8788998b 0xf6c252849b1d32) (w 0x16742c3845305de 0x29142028fed17be 0x27f43e3883b0fd6 0x184c50e861885df))) (q (q (w 0x85e10b8cfc943b 0xa32666c1a91081 0x17744ef4cfd9cda 0x411608b87d493bf) (w 0x3a0a4f1c09f13c5 0xb6415f83190902 0xa3462a8231039e 0xc62824c1f5013e)) (q (w 0x5cc232834f0066 0x7d462a809f0d6a 0x414630e89bca097 0x3bca829c609177a) (w 0x27140558dff0652 0x257c47b89c3136a 0x3b9c1d584c120a6 0xc6401b8349078a)))) (q (q (q (w 0x1ae4148821b0076 0x415619888829bff 0x3a245de90579376 0x43c74184670cae) (w 0x1fe440c87eb1bfe 0x84c27787e71076 0x412400681ff0562 0x3154118821b0076)) (q (w 0x1ae404f828d0522 0x37fe0fa86b513c6 0x39847738cd909dd 0x1824087831905b2) (w 0xcc41ae87eb1112 0x27044e688331076 0x412c1ff84131bfe 0xa4462a821b0076))) (q (q (w 0x278c04f81f5051a 0xffc8254cd98d6a 0x267c4d18dff977a 0x315410d803b1356) (w 0x1ad44f186b903ea 0x260c6ff89869d13 0x1ae47448cd91302 0x7d462a89e30436)) (q (w 0x103266cc6b50076 0x16bc21682591ad6 0x325c1ba88a49ad7 0x35ac30385ab0b3a) (w 0x2efc02881b30402 0x1fac379875704f2 0x2ba100c2f11076 0x2bdc206885d085e))))) (q (q (q (q (w 0x2c1c3cd872b0412 0x19f42d884a30e1e 0x89c1a982c10cf2 0x8040da821b0c06) (w 0x20dc586883b141e 0xe4c419835d05e2 0x80603b8c98815f 0x23fc104c8cd10c6)) (q (w 0x1bcc1c980af1352 0x8264b18208815f 0x2c1c1a984a31a41 0x16745de872b0436) (w 0x20dc586883b141e 0xe4c10088c68727 0x20cc1ae82f10de6 0x10be41d87eb0816))) (q (q (w 0x10be21781071175 0x10bc428839310b9 0xbc43eb86f30412 0x1fac205883306ba) (w 0x1f5c0578a6f1076 0x14a409a815d02ce 0x822057c83b0fd6 0x16bc1cb8c970726)) (q (w 0x1824406824b183e 0xd5c10d824704f2 0xc1441982f106ba 0x102c379875706da) (w 0xffc01d883b0fd6 0xc140578173208a 0x2a1438f80130076 0x33641b686b90e4a)))) (q (q (q (w 0x1712057c4490d6a 0x1814137861b1886 0x167460e83ff177a 0x2e5414c886310ba) (w 0x1fac50780af0522 0x33641b686b91076 0x802057c6b50076 0x59c82242018532)) (q (w 0x217c10088c88727 0x2bc4af89a111ee 0xdb41c9803b0de6 0x77c79440af99b2) (w 0xdd43a6885d06e2 0x1c341e68db1172a 0x21444238c1d1086 0x1dc03e8b4310b2))) (q (q (w 0x1f5c0c680fb00de 0x1bcc58f8a850eae 0x4c19b803b0e4a 0x57409a860106da) (w 0xbfa1b8c41902e6 0x28740378d2b196a 0x27a4468847d1196 0xdc4422888f0532)) (q (w 0x2cf45fb86130b6e 0x30640ae84670d72 0xdb4057841902e6 0xe4c35a803b19b2) (w 0x2a0465a86e8815f 0x293c2db8d2b069a 0x2cf424286130c32 0x1ae47138e0f02e6)))))))) (q (q (q (q (q (q (w 0xbfe04686b50832 0x170a023c08d008d 0x167468286050c96 0x26045ec888286e3) (w 0x87c1b8440b918e 0x283c3f387f920a6 0x22121b8c83b0fd6 0x10be4c188c917b2)) (q (w 0x23344c38bd91111 0x1304205842f06e2 0x36f409a85990a4e 0xec4fe8a8506ae) (w 0x97a1b8c29b07fe 0x28841b8425f9fca 0xbc435a86b91832 0x63a1b8cbc706ba))) (q (q (w 0x221c5de80f504e2 0x232c4db8985137e 0xffc1b88d45138e 0x27f4542808d1832) (w 0x1ad435c86f30f0a 0xdb412f8b790076 0x11e0468047035a 0xb642bd83311d21)) (q (w 0x37ec74182af0632 0x6b402381f5051a 0x3e147974047811a 0xdc40d5804686e3) (w 0x120c17f86b90726 0x2ff45e34047815e 0x118212fc36d04be 0xde445241fb83f6)))) (q (q (q (w 0x1c0234371937a 0x3b9c02d4047800a 0x192412f834b1bba 0xcbc1948b0684bf) (w 0x26fc4e4884b177a 0x271c46589b7130a 0x16a205c961134a 0xad60918ba9056a)) (q (w 0x1eec136825f0815 0xd24773425f93fa 0x97c1b68c55051a 0xb640238687056a) (w 0xd401480330632 0x4c01d83ad078a 0x2b7c17f86b50726 0x1c057808d0906))) (q (q (w 0x29cc7bc4047800a 0xffc023846284bf 0x2bc04684831832 0x3692023c005000e) (w 0x2be33e8679093e 0x186c329901f1195 0x1fe413c821b0c2a 0x1f9c037809d0eae)) (q (w 0x2e4c2318c6d0de6 0xe7c1e283f306da 0x17ec2fc85191e2a 0x177435a8b3d0076) (w 0x23cc4ce8200856b 0x25f217fc85d12ba 0x16ac4c689a91d52 0x8545ff43938b62))))) (q (q (q (q (w 0x1ae415a8e450bfa 0x409a205c047000a 0xad4205802f0902 0x22fa205c0470d72) (w 0x25f44ab88e50fda 0x1e0c433442f90aa 0x218c28cc85710ca 0x17ee78188d08bf3)) (q (w 0x27544eb82010412 0x231a325c5f90532 0x2c341c9864b05fe 0x1bcc41d8837141e) (w 0xc64160842f0c97 0x1bc04e802b005a 0xec2408dd508c6 0x11c15a8c5b0bba))) (q (q (w 0xdb435a86b9167a 0x10ba343c40b13c6 0x3afc4c5442f983e 0x227a38fc855113a) (w 0x1e0e6cd899b13d2 0x1e0c4cb8bc30a71 0x1f1c58685f90532 0xffc38f89fd106e)) (q (w 0x54c1a78b470c32 0x11c01d9045026a 0xdb435a86b9167a 0x2b2a3f6c2c113c6) (w 0x21460028b47188e 0x1fb4428864b085d 0xd401983190582 0x278c1b68687078a)))) (q (q (q (w 0x11c01d82b50816 0x177435a86b9167a 0x102e33d8836856b 0x27344e78ff51381) (w 0x4b419a442f9372 0xbc434a83771332 0x266c36281248c97 0x20cc205864b13a2)) (q (w 0xec4fe87bb060a 0x26247f889828c97 0x3b9c217864b1302 0x283c18c82c10692) (w 0xcc0e781ff0ff2 0xafc3f3883b075a 0xa341188ae70522 0x7d462a89e309de))) (q (q (w 0x1ad4002803b013e 0x1b9a325c6b9008e 0x129438f8b071ace 0x19f482281530d26) (w 0xd7417888bf0cf2 0x2f1c100859d0e56 0x255c472897b1306 0xdb400988551302)) (q (w 0x20ec3f58a0f0de6 0x20dc5868f270726 0x11c35c803b0c96 0x101c703467b8d6a) (w 0x101e35a8bc706ba 0x109482184671831 0x1ba437384430c36 0x1a8a221c0050076)))))) (q (q (q (q (q (w 0x1bcc3c2844306ba 0x110e01d87e70ff2 0x1a1e42e8f8910bd 0x231c4608f891191) (w 0x257c47b8c988d8b 0xbfc3438f8900ee 0x2564100885685ff 0xec36282ff11d2)) (q (w 0x286436989d085ff 0xffc60c84670caa 0x4d45e3878306e2 0x110c17f904502a6) (w 0xdb433d840b0d26 0x27f43e386f31726 0x3c9c1c987e70ff2 0xec3258837161a))) (q (q (w 0xbfe35a80470d72 0x284c76f861f11dd 0x101c34989cd0666 0x54c45586ff139e) (w 0x261c4e08209208a 0xbfc47f89631372 0x1e145c9836d1e4e 0xe4c3f387f90de6)) (q (w 0x1ae43258837161a 0xbfe02386b50076 0xc640ed854706a5 0xcc57344078076) (w 0x3c82221c0050056 0xb042218319005a 0xbfe023800505fe 0x2e4c1b68d3f080d)))) (q (q (q (w 0x2e4c4ff44078076 0xffc09a8d9a8887 0x8622a3c61906ae 0x19ee7a084650052) (w 0x37742fc80770bf5 0x307c104867b0c1e 0x2efc13c81b300de 0xe4c37987570436)) (q (w 0x82233dc837161a 0x1f5c78e854711fe 0x18541ab861b026a 0x2e4c1b682b50cf6) (w 0x1f1c54286f30576 0xe4c3f387f913fa 0xb0401d8837161a 0xbfc221831305b2))) (q (q (w 0x1ad435c8b3d0c96 0xccc4e642bb808e 0x262233dc9b9138e 0x151c4c089850666) (w 0x185430d8f1d0cf6 0x110c15d9045069e 0x1f1c5c9836d167a 0x192c3f387f913fa)) (q (w 0x11c35a803b0d72 0x110c1a942bb85fe 0x1dc46544438c1e 0x2124463454790c2) (w 0x329c80388568cf7 0x151c273867b18a2 0x185410d8279183e 0x118c23284670886))))) (q (q (q (q (w 0xac08b810f0066 0xbfc15d840701da 0x2a143dd87570ff2 0x2e4c4fe86f30fce) (w 0x11c01d864b06da 0xaee35a86b9167a 0xcc17fc48108c5 0xaea203c2bb0056)) (q (w 0x17ec46644438902 0x4d43eb85f9020e 0x2a14586835d06ae 0xec4fe88371066) (w 0xc6416087ed0d6a 0x10941068e0d0c1e 0xa44133843b0572 0x110c60c86690cc6))) (q (q (w 0x11c002836d080e 0x3cba15ac2bb056a 0x27c5b986b90902 0x101e15d82b513c6) (w 0x12047fd902904b5 0x31545b986b9080e 0x27c02381f5051a 0xad615d82b513c6)) (q (w 0xad215dc68710ad 0x3b1446744078906 0x26244e689991116 0x10cc34b87a88887) (w 0x286419989fb0766 0x222444381250536 0xcc443e887b10ee 0x1c943dd80a90886)))) (q (q (q (w 0xe4c3f388190ff2 0xad40d28837161a 0x112401d804720ae 0xccc21987a88767) (w 0x1434285829b1432 0xcc443d8877110e 0x24942e0867c8887 0x4b402681471e22)) (q (w 0x2f6464c82f1065a 0x233c24f829b178e 0x2664481888b1392 0x110c4c48965139a) (w 0x4c18290570766 0x1eec54280a9066e 0x1fe437987570e4a 0x20dc58683930fce))) (w 0x694023803b0892 0x2a635a836d056a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,8412526041763293757582),(7,1026919682631073939),(8,657604719695413264),(10,576510784042164246),(28,932325396946477086),(29,129),(31,7969898747490334834823),(33,1049465170840576134),(35,8080637788417045225607),(43,247610677356250354299502420008),(44,73148646149317538956542123),(45,586846450401634976841080094856),(52,1053970420540760265),(54,12323339328593024638990),(58,12322888955985366491143),(84,4868347821979641320376717817348231),(85,13577348635934797389872),(86,14315231909132372639788),(87,916151799441142539984130727986),(88,1504317179809054734),(92,589390329467440288004186489017489974075418),(101,8117553784115227156620),(109,139100771770541),(110,10183021592041931055122),(113,1085497266461548689),(114,7969952806079227412616),(115,12323415951908559994894),(116,9003105611336935686322),(129,118477903405421912725274630),(131,1288055334031802385),(132,64987511238522682488291475),(133,8928940288138948984946),(136,8929210537655454359691),(142,9335110968170442858711),(144,963870386419859607),(145,16175112400),(146,12618090910408166268998),(149,76473487400253688838332622),(151,819735405792379001),(152,8670996654669971448011),(156,1012721392766761445256419581966),(167,12765664863547799822362),(168,1825580289944514897476308764278790),(184,8043618170890005594247),(185,8929210537655118545042),(187,85772108505116),(192,1288061931101593614),(195,14362820694),(196,8892389114799527223503),(197,157232243359766),(198,157232243359758),(199,157232243326990),(200,57496048109911269118111202800784588822),(202,2080555022),(204,85222285762590),(216,80273610948643),(221,91819019944070),(222,94018043199622),(223,98416089710726),(224,124804368777350),(225,911232676960712175905661231149),(226,14905419600110310195234),(227,92918531571846),(228,95117554827398),(229,99515601338502),(236,194620672491619),(239,2089335797133173826439968242941962),(240,13208413748962376736809),(244,10846928735012546469894),(245,10847144912192706764806),(247,792729753027199111),(253,623994626214575608730402488462),(254,1035927981128999046),(256,1072094763337013064354354159633),(257,7302553858654636807934968194465862),(260,71949374006215233791727394096865992738),(267,128102769434758),(270,70729798237272470224715911),(273,86871620132894),(277,10994520702001000833034),(278,10994736874783114616842),(279,10994736881380184383498),(283,76472970648196653763477643),(289,76473487400253688703828142),(290,6937183316949163745128716521685014),(291,1053937981860438154),(292,1053944578930204810),(301,70730204164734479723012267),(303,1139531664017686696),(306,963870386419859479),(309,932341339932188702),(321,990912328974688403),(334,11142342353119804121105),(346,7896138811487173083271),(349,7505070978810781671668024774901776),(350,579422739617679909790434885779),(353,11585118260682304167978),(361,11289668611578937106450),(362,2312442299146564760276648040136722),(363,34456821090471478885957638),(369,9003105586046356021395),(370,1089971177462849682),(371,1089973376486105234),(375,174243681686432774924282416076835116040206),(381,139102986346675),(383,132505044304014),(387,7302553858654636807933865796984872),(405,4766930814040091064588401508540555),(409,13577348635934797389871),(410,4427461800660425834520),(415,7505387856700126030729720984199195),(419,544759813427198308464242081834),(436,465521976776258930930501771351),(438,1425454),(440,1135033560404377661),(457,1666464917665529957),(462,702627518674624539),(471,316950433232153379682829066271),(472,9335156015712393953488),(475,16242204839),(478,12027664488512367419398),(479,12027736552154121953286),(483,8560329705973458714759),(488,72846304045474638944657577),(491,76171219020333936612573384),(499,8892141388778314014750),(503,9596821526),(504,413),(506,8892123369431062618246),(510,1491103),(512,2028466290842674116885172300431366),(513,5132014196578223907839825143914510),(515,7896147829681812856967),(517,4908922549543367785345734207529010),(518,12175256455500821782538),(519,12175328513094859710474),(520,12175328519691929477130),(523,9335110967619747274927),(528,995415378242396298),(533,1630361895557636173),(535,911200040169953704403478126640),(539,113813212414094),(543,132505983885488),(546,626470808524551736640463814860),(547,131956898398262),(550,1504246261309063238),(551,1504246261309063182),(552,1504246261309030414),(553,1504245711217672206),(554,76473524262212790038233295),(559,936862535235256395),(564,123314603015258981840576578),(566,315),(570,9335147004664647131343),(572,1026937277300465809),(574,76473450479740094760231119),(575,3547423),(580,116562259484750),(581,76473450479738995181224081),(583,1139544312495554773),(584,10552519497145680912406),(595,12470404365078758055954),(596,12470512453668838203410),(606,1103514964244193426),(615,7600743172038122463310),(619,139104463233229),(620,8707921672962785812686),(624,72846414689911934054695119),(626,842273747041992855),(629,8855504630003004965036),(630,1302583),(631,1080966727188471920),(632,1540279456911474758),(633,1540279456911474710),(634,1540279456911376406),(635,1540278906820018198),(636,14564384950),(650,168229171781655),(651,1441222257086529553),(652,916151799441246122774821748752),(653,1026940026482163865),(654,8892393619498666221776),(656,9298240006262598221958),(657,1058448727910498350),(661,7707939644315490162489976549113916),(664,109411771653780155100643355),(666,1558296054712647754),(667,3394610782210705539086),(668,1558296054712582170),(669,1558295504352788506),(671,9003105606939358675099),(675,8855148803294063091727),(678,986403777450582091),(681,491568),(682,122407429003680743806222365),(684,827014676889565655717609332750),(693,1139531116543705242),(694,1026942225773822109),(695,1139543762806726861),(696,9298240006267967611082),(699,6604650535400697315462),(701,810742502202212376),(703,1139544310683238557),(704,76473450448206100000374941),(705,1135028616763613340),(706,54408008319311277428695055),(707,12765628834750780792858),(708,1876150),(709,111230030769542853118722102),(710,13356005721448724906026),(711,8412701705241391390923),(712,73148646198826344638726174),(713,69520134529876093897367686),(719,16242262243),(720,10588976081698453446681),(721,15705358563),(722,1859799),(723,15637995687),(739,886437612163975312065207517214),(743,8892380109248801398926),(744,128106460790951),(747,124807925784691),(757,2535600816102142132265419658395682),(758,2028404386284037923462673126735878),(759,13282196226605859799080),(763,13577380161132188786705),(766,128108541313192),(767,131957033337000),(776,4766938248330156740082952647827598),(785,100066162319390),(789,277331515939561726010775109666),(790,2515288693821595256373964144181282),(791,13429788193594314162220),(793,626470506330030860124707995828),(794,76170997623352613364146330),(796,1139539913509036205),(799,32438948806682),(800,73148867591322213893497014),(801,1080994218401956012),(802,1135037413930541228),(803,711652312128872478),(808,13577380161132188737607),(812,10201726992),(831,70730646913613845308473515),(834,1053957225595887754),(847,921066079466777105720622407732),(848,13724936103172250435636),(849,175929444237359),(852,138554908754132),(853,1103514965451964596),(854,7261682063566961941832633420562511),(855,73450582456313818746601626),(862,126458199982195),(863,416),(866,7505070978810781734718419558088734),(867,347),(868,371),(875,138550679928953),(880,132506453704913),(888,70730646913613844503167147),(889,3539072),(890,563016481593196636),(891,563013732679901276),(892,68726725247035),(894,517972787932577842),(895,1441220607818981405),(896,14351864145614343323654),(897,8486466158039661658246),(898,14499438098204019736582),(899,14647012050793696149510),(900,14315123789751604543522),(901,2312442300355490579888528234397714),(902,14942159955973048975366),(903,15089733908562725388294),(904,15089887040847405711394),(905,3449143),(906,11142189231282564972561),(907,131953610137712),(908,3547451),(909,76473192009125538680750227),(910,1135039612953878729),(912,131951596798007),(914,428),(915,824242854582894622),(917,196819494387753),(918,131953610391664),(921,1932092074401251350),(922,130307833176253),(923,1058448728514674830),(924,14499591230488700059682),(925,132506990280849),(926,14794739135668052885538),(927,3186983),(928,3186987),(929,990912328437547147),(930,14647165200672710262850),(932,3318087),(935,4722636725238720970766),(936,563013732679901244),(937,4722830383870988599310),(938,963869287847886934),(939,3547439),(940,2271877479334687806636249575604240),(942,3186995),(945,3383607),(947,1053941280395296874),(949,3547447),(950,1139543212648267957),(951,12215091228),(952,576493741612089370),(953,846779546028318867),(954,63779392733266),(955,5132029055486136968685132136964300),(956,14020088512500852293692),(957,80273610948675),(960,109415461452963107158966287),(962,3547457),(963,3318099),(964,2028448957264014187361744988487686),(965,14942313105852063088706),(966,80273610948709),(967,711649014735487006),(968,15052993570294320398402),(970,487322567697236210098364656279447784841295),(971,15052930516600733884422),(974,3023183),(975,343),(976,1761439),(977,4722848418062922276878),(978,3514703),(979,576508584750473242),(982,3187027),(983,1089951383434608754),(985,131953677172822),(986,711652309981650974),(987,3449175),(988,576524531696025650),(989,3514711),(990,2744448),(991,3210102802481504575502),(992,9335146978822566682758),(993,1892511),(994,7583793169),(995,3514715),(996,131953610432624),(998,1080944184179867760),(999,1058466323049701515),(1000,262473513392659557448776220682),(1002,932332544376094855),(1004,3449191),(1005,111611974123661),(1006,4722852930459380867114),(1007,287),(1010,1058470171273437386),(1011,3383424),(1012,2080587798),(1013,3481963),(1015,9298212941231439978587),(1019,80273610948728),(1021,16107184253),(1022,16175112399),(1023,563012083009585200),(1024,563012083009781840),(1025,83572682735750),(1026,125359158419656),(1027,8053899350),(1028,7896057746692873887830),(1029,8892357585203552157872),(1030,576519582752784426),(1035,1053922586415644778),(1037,1058470169796796589),(1038,93469629595694),(1039,1040449725315760270),(1040,12765561280206010277919),(1041,8892389116999087366359),(1042,1288077325875011610),(1044,563016481593065532),(1045,576493741612023834),(1047,9297870661063897899023),(1049,8590426160),(1050,1288072926217846801),(1051,3408000),(1052,3440768),(1053,3473536),(1054,38689869442725882091987023),(1055,463901001410535438),(1061,12618090908207934595091),(1079,684627416971264121),(1080,1026919682631098536),(1113,4722762847470307696671),(1114,8486322025807343861928),(1129,1085496717980852429),(1130,927821796849270862),(1132,819735405792378934),(1134,837749804301860922),(1135,70729798241776068778418319),(1137,8633787858466026315806),(1139,14315123807345938333762),(1141,981883686357368922),(1143,122408203798455938494070850),(1144,8389091376),(1146,6936818045462168944774),(1148,1090001416650145997),(1150,1089987120515678387),(1152,13577348635934797389885),(1154,38689574294820702671994959),(1156,1135006073687965820),(1157,8670811988390934077609),(1158,1053958323832209555),(1159,14362230870),(1160,1491096),(1161,10551929466763845296145),(1162,1058448728716075162),(1163,1657386792259280913),(1164,1135007165749575709),(1165,842273747645841542),(1166,4612167953620597465117),(1167,8855491084563197567006),(1169,109412398870107956041179215),(1170,1338782651207984607975840436797446),(1174,963870386016215063),(1185,76171219020333934464827560),(1241,68723436568618),(1257,95667176218673),(1258,196819561537603),(1259,196819561537571),(1260,1040445325121503367),(1261,113813010628689),(1262,113813011112078),(1263,1612416773058781282),(1264,13577871057889954422845),(1266,3383583),(1267,4722632221638019751950),(1268,8389001245),(1269,38689795547646149940953105),(1270,10552375365460568563734),(1271,1058459725644046478),(1272,8634112156672665083962),(1273,3449209),(1274,3088705),(1275,10552519497145680912398),(1276,8929215044004330766538),(1277,13872496542763753201752),(1278,3506304),(1279,1548336),(1280,1085463728604979342),(1281,70370824732686),(1282,1085494517279613073),(1283,599233709255209296722970951818),(1284,1139543212648112304),(1285,113259899199566),(1286,594245071879327059109264850984),(1287,3481959),(1288,4722884455657577693222),(1289,544999334170386520),(1290,960738189273935737059862134801),(1291,596757225156504630374375481510),(1292,544997684231667760),(1293,11142297321521979711530),(1295,1080949679992578107),(1297,9298001285247925452954),(1298,11142315338119512449038),(1299,1094477525801844870),(1300,113812742217870),(1301,7932924206644854997131),(1302,886437612163939256875883356190),(1303,72846340956976084891861126),(1304,2028404384168196360188290884845583),(1305,932341891634348167),(1306,13825671246),(1307,1139543212648366288),(1308,125358889861273),(1309,1139543212648317130),(1310,8855419042361449373723),(1311,1139513522008596634),(1312,963850593868234838),(1313,927840490828922958),(1314,3481935),(1315,24181431311148993462222862),(1316,4612231017210325631005),(1317,94906506713487256108621874),(1318,707150362641645626),(1320,27808651491857247890653213),(1321,3416379),(1322,2580767),(1323,284383374490713567236697926273087931102226819888513058),(1324,1139540460647653546),(1325,1026942225773895887),(1326,594280738806936846278479700010),(1327,139103523545288),(1328,96768767647759),(1329,3481903),(1330,73450656103665879947215002),(1331,125358554357967),(1332,9298244509318174343337),(1333,1022419930287661190),(1334,297135835857880420980431011864),(1336,1292563332980850710),(1337,16980418780),(1338,927827290380279867),(1339,9335137998015013806255),(1340,599233709292125307270466224332),(1341,932332544376094859),(1342,8633923006042299809964),(1343,14362787926),(1344,1139536064883155144),(1345,3416445),(1346,3514655),(1347,932341340804694166),(1348,932341891634380959),(1349,139104060244156),(1350,6899875013319594303622),(1351,986391133402873998),(1352,842260551895662682),(1353,277331515939638287204440408098),(1354,842269348257251467),(1355,7708172398800220013494626989596701),(1356,9335137998013403193519),(1357,5866762749257175728218),(1358,3416411),(1359,70370824765454),(1360,1085489019654225950),(1361,432),(1362,968388282987126926),(1363,510087819961685794521800114310),(1364,68915745429563624255717533),(1365,7018312956572696246439134701535258),(1366,121508719665298),(1367,7018293144695921571928420030791706),(1368,7674777888649368551563),(1369,7896138809287613046923),(1370,579425459774628592790428836040),(1371,1085463728806281351),(1372,842269349062525062),(1373,1040432130981970062),(1374,71032730812578761746538665),(1375,138550948626493),(1376,1035930179346415677),(1377,1089973374874959933),(1378,1089991520709894349),(1379,576511335945879578),(1380,8634058098081557733406),(1381,1139543212648104124),(1382,1062978719843836079),(1383,842269899086766219),(1384,932347939015483531),(1385,1085497268004847784),(1386,8486340030308973068315),(1387,995409880751382726),(1388,3481969),(1389,1135040160829710414),(1390,1288061931101593622),(1391,1040445877024571527),(1392,596758434119240261596547211430),(1393,3449203),(1394,4746653365566915461932288912212102),(1395,8634058125027579117706),(1396,7637740263871517638790),(1397,1058448728715944075),(1398,73148682898672905106964619),(1399,968388282986643591),(1400,8634062630277010899082),(1401,8486484158686758821927),(1402,8486430115490425069607),(1404,1085481323207401670),(1405,8486466127797655748697),(1406,1135037413930401964),(1407,4612231017761558331496),(1408,8633918497494601515146),(1409,43433863667734),(1410,2028404384168011861222355525255174),(1411,2170465435547780508135207559380998),(1412,6862832853051513225232),(1413,1134993975368638494),(1414,3416435),(1415,70730241089747271422206090),(1416,11142315338119445266446),(1417,15704342583),(1418,8053997654),(1419,3288653839),(1420,7651115062),(1421,517946396431958042),(1422,100616455241779),(1423,70370824765462),(1424,936862532081139847),(1425,13651153631026661179442),(1426,8633913992245169733770),(1427,657603620183785518),(1428,1245239),(1429,1053944579064004651),(1430,139104597270589),(1431,990912328639144095),(1432,70730204196259672953536647),(1433,8080642292017880490119),(1434,1085492868750647503),(1435,76170997632377407489564826),(1436,13825917006),(1437,13208332681418425950255),(1438,16242229475),(1439,1427393350175690777636576004053539818154704914),(1440,129207784136843),(1441,1058466322848465038),(1442,129207784038539),(1443,1139543212648317098),(1444,932356185352691847),(1445,1058448728581857422),(1446,139104597278781),(1447,1139544862318485724),(1448,9335110971469111836861),(1449,1859767),(1450,9335079442422691348680),(1451,986406529451647123),(1452,134706416525492),(1453,68916704763853643288092819),(1454,626470808524551737189816549514),(1455,990912328639144083),(1456,139104060407989),(1457,8634112154473641828406),(1458,103915594293390),(1459,1504253408134668358),(1460,96218677321870),(1461,788221204657979531),(1462,11585073225236054728730),(1463,3416427),(1464,1103514963975757970),(1465,1085481323139809415),(1466,788222854663643278),(1467,576524531696156754),(1468,936862535436583047),(1469,481918149437308975),(1470,1085497268072218825),(1471,986391134678106271),(1472,932341341543014539),(1473,8892357585203753509068),(1474,1288059732078313497),(1475,132505916866767),(1476,1139543211574493391),(1477,12618090910408166268950),(1478,1058466323049865370),(1479,175930249535536),(1480,905332938320978086),(1482,131951059410991),(1483,14020088508102268911676),(1484,576529479565672540),(1485,114363102093451),(1486,1026942225773961431),(1487,1053969871657287846),(1488,8043618172539943247899),(1489,927828394523099279),(1490,968388282987135177),(1491,1080963428250878096),(1492,1085497268005109960),(1493,125358889951436),(1494,851282596235452572),(1495,28455182449),(1496,7870515857365493512158595632300066),(1497,68727060521007),(1498,1914056233065988110),(1499,596756620066319953411897024646),(1500,132505044336838),(1501,576522881958805552),(1502,4722884455657577725994),(1503,576487143736950822),(1504,1094477526070542490),(1506,576504185093275665),(1507,7583793199),(1508,14315123791400871985186),(1509,4722884429816101527578),(1510,2028471242300489109506482273075206),(1511,846820508149126327687409426454),(1512,1058466322915647686),(1513,139104597270716),(1514,6715263390866586460175),(1515,120410617782426),(1516,1288077324264357913),(1517,576510784042254365),(1518,708171223601909578370112487526),(1519,4722848418613416312911),(1520,8634067138824709456076),(1521,10551929455767118389273),(1522,986391685037965471),(1523,13356005721448725102666),(1524,132505110650929),(1525,104576031414278396255133725),(1526,9298244509318241820880),(1527,134702725243050),(1528,846824135369716858559388114966),(1529,58830449360938),(1530,14315123789751940145186),(1532,4722776353871411855374),(1533,576510782163099662),(1536,8194979881215310306588647251050566),(1537,3247018808627060531226),(1538,96768432914478),(1539,1026919683100868776),(1540,792726998207307791),(1541,463919145969901590),(1542,96768433111086),(1543,1292580927314640918),(1544,1139545411805708496),(1545,12483493946),(1546,8929070911221921120426),(1547,8597218666330316988586),(1548,114363102478471),(1549,11584825526706189361181),(1550,132505044336775),(1552,8486466158589753508040),(1553,564566551271195428713596698780),(1554,15906570445),(1555,3959816221),(1556,122407096840658888262115334),(1557,4868357715826667284900997350473759),(1558,13208413754460270772294),(1559,581901340111435754874072055943),(1560,13429788193594314203180),(1561,8670811983992216232071),(1562,1022415533516382378),(1563,14905419600110645796898),(1564,534850549461060152197859377286),(1565,8707921672962785788108),(1566,1058466323251216591),(1567,8929210537654111821963),(1568,68727060520977),(1570,1288072926217814033),(1572,9335151511563212128460),(1573,175933739761724),(1574,581900130816564151434351984796),(1575,8892357580804968546473),(1576,1288055334031769617),(1577,420),(1578,932341341542989959),(1579,2332724719933924086383570313297926),(1580,1288108114348269599),(1581,1085496717980688557),(1582,5756032695184325312527),(1583,8486488679886492393677),(1584,10551947485560401289245),(1585,8412557569709665673355),(1586,15704965226),(1587,2434178864865653283477311055216692),(1588,986403780672577695),(1589,8486484121854260568154),(1590,8634058125577939419334),(1591,9298244509318241714380),(1592,120960977616923),(1593,130306826453197),(1594,990912328102273183),(1595,15089999657227509891106),(1596,1089950282312196145),(1597,104576695564619044209549341),(1598,68916852234211894783967389),(1599,8855369493972610318385),(1600,76473487400253688838316249),(1601,12507189738243388162054),(1602,963857191877664907),(1603,76171182131347190535807180),(1604,981886983818403975),(1605,145657470096019569166547312004427082432546),(1606,95662813470735),(1607,66499000698567076326113426),(1608,4722888963655520280658),(1609,792729753094414482),(1610,1139543762806472877),(1611,50180425894264476946820393908281098274),(1612,8782600301256811027701615930105870),(1613,9335133469124001595504),(1614,851283146058317978),(1615,12765709898993713274909),(1616,309521584070549423607439925273),(1617,102816485294234),(1618,8670996655769617293516),(1619,64683139808148346313629711),(1620,1139543212312363181),(1621,1139543210836074669),(1622,132505111232621),(1623,842273747042099354),(1624,4611951758295274070038),(1625,819754099772031030),(1627,87421510402063),(1628,1139544860908806301),(1629,8412701696994047139994),(1630,9298240006267967471818),(1631,28723617905),(1632,1139543762471190740),(1633,1049465718582927530),(1634,76473450479738995382894798),(1635,132505044082827),(1636,1085494515534741673),(1637,129207046324394),(1638,86321326653456),(1639,109412029912708484048838735),(1640,626470506366937860168507170961),(1641,307042983687456028022492430370),(1642,1139543762471190745),(1643,1040445877025063113),(1645,1139540462862295197),(1646,132506990485703),(1647,132506990485680),(1648,122106119917489475364913186),(1649,14351810109017361276934),(1650,64383048328715367900954771),(1651,36271648864106049949761570),(1652,130305953980587),(1653,96768768688143),(1654,1288114707659669518),(1655,576510784042164238),(1656,13318999609771288756258),(1657,76473192009122789901680778),(1658,1089975025887764626),(1659,936862532618076299),(1660,8929066404872709161106),(1661,1139543212648243401),(1662,72846488521905530851418254),(1663,15089945614031377539106),(1664,1090000317138518221),(1665,792729753027223687),(1667,1288077325875011598),(1668,6368958896100940945218756199923752),(1669,104576695600647841765384221),(1670,1085481323140030609),(1671,1094495119531794579),(1672,9298244509318241714379),(1673,26391433527334),(1674,846853145309220564801958363154),(1675,9335137998015148269772),(1676,10551947485560669921311),(1677,1094477525197996179),(1678,8117553796212002873523),(1679,8670902060383414247575),(1681,13208332681419164295238),(1682,770185909051547674),(1683,11879317564),(1684,8634062628076712550547),(1685,8744783628215493673102),(1686,76473487395749536770457772),(1687,1441220604195102737),(1688,1058449279075868826),(1689,4722848400468722704410),(1690,932356186829086859),(1691,72846451628415734097707150),(1692,122105197404644304371384354),(1693,981904030141407378),(1694,8486322025257252274310),(1695,12684623920),(1696,896312544523829383),(1697,120960977551507),(1698,11807051246232075632688),(1699,936862535235526815),(1700,542281213413427157804422217866),(1701,247611886577249404253492232223),(1702,71032730812578761746538634),(1703,1094478076094660755),(1704,932341891634348177),(1705,15637995688),(1706,16241279031),(1707,119860794843279),(1708,1040428282691272873),(1709,103366643761299),(1710,15053083657681976754216),(1711,1288079523287638030),(1712,8670996659618042208395),(1713,9335079442422691332250),(1714,7637758287067730985106),(1716,1103514961828012178),(1718,1139543212312354989),(1719,596757829582484924594895847593),(1720,1135011021960085660),(1721,98416425255046),(1722,579425458483194356600140841094),(1723,113813010768017),(1724,8929066404873044705419),(1725,788210208669253766),(1726,71032878246906568029356166),(1727,1135039063399309484),(1728,8412701699742960402574),(1729,1058470171944542378),(1730,21475328048),(1731,11031603344631304355874),(1732,1058470171138973835),(1733,68915671624570731549229210),(1734,29922832695026112912244742),(1735,8855139785649448001595),(1736,335),(1737,9335137998015148032176),(1738,111230104142150046671757360),(1739,986404327542382734),(1740,824246153117778006),(1741,12765664862997775466522),(1742,1053908291220725859),(1743,117657945710678),(1744,9298244509316563935374),(1745,16175112368),(1747,12766061192959392145434),(1748,481935743771099215),(1749,8671005660219421343883),(1750,1049465171377447046),(1751,1035947225669755014),(1753,129207784546474),(1754,927828394320977935),(1755,12322888959833724805134),(1756,4665484109443757495728421985124487),(1757,111225898279992691517685777),(1759,12617969311018801094687),(1760,708163969013848120577982390350),(1761,8855274911783164182555),(1762,270242368001851406),(1763,76170370389031857075880091),(1764,1080994218401956011),(1765,163425616307353245215308726278),(1766,1089970077414260850),(1767,8412526042313250930856),(1768,1058449279075737739),(1769,846779546095444138),(1770,76473450479729096623751312),(1771,133055739748507),(1772,810742502202261534),(1773,1139543762403811501),(1774,1139543762470928564),(1775,9298244509318241452204),(1776,851276548451590279),(1777,842260551761551502),(1778,1002758937318736161087940681743),(1779,986399381686542483),(1780,963886882651299986),(1781,71032804599555056316268682),(1782,9335142475223409205418),(1783,995415378779332754),(1784,6862977020473640075402),(1785,842269349196808334),(1786,1085495068847669424),(1787,8634062628076712738963),(1788,12322906976431257542726),(1790,12483739706),(1792,1360182748199043086),(1793,846820507706706249576388157522),(1794,14905446625006609326090),(1795,9335151511563211866284),(1796,1139513522210095274),(1797,1058470170803527855),(1798,1139543212648169641),(1800,623994626140594960057253593254),(1801,96768768532615),(1802,8892141388779454971934),(1803,1085496717980590253),(1804,1058448728514699406),(1805,1085492869287575764),(1806,1139544862318485692),(1807,131953610063897),(1808,824252750724522122),(1809,990912328639144093),(1810,13355929156955920621615),(1811,1058466322915647630),(1812,113813010899089),(1813,837753099548024890),(1814,83568655515672),(1815,131957033410728),(1816,5608467799828595417175),(1817,76171219020333935337275560),(1818,7305734908138730094727),(1819,65893393987035604224016527),(1820,7600878300365559554063),(1821,9298212975317508284491),(1822,1085468127255666827),(1823,1085482419764977679),(1824,127004197142558),(1825,128104850071694),(1826,8634058125027780444298),(1827,842273747377578131),(1828,842269899086880907),(1829,6936818041062713122950),(1830,539769060099315557196938428422),(1831,9335156008563756302517),(1832,9335137998015349202993),(1833,128657693171867),(1834,837756402579759239),(1835,12322780866295170981919),(1836,13208386729564038815782),(1837,8670996655768945770638),(1838,50583642456138),(1839,10551929466763308425241),(1840,8892357563211104788655),(1841,130305752514731),(1842,11585118260681968443421),(1843,96768767614991),(1844,9298194954321929101383),(1845,6973693518111499796614),(1846,72846488521905530851418279),(1847,4746653365566915461945481910894726),(1848,596756014607177867081553363110),(1849,7464520993120554812133553014702110),(1850,1135033558256984169),(1851,1080981022718935184),(1852,14462490573459618586630),(1853,297137347494716228791800496162),(1854,1085481323139948679),(1855,6752296548333794738314),(1856,222109200908327),(1858,9298240006267967209642),(1859,1089997561312190569),(1861,7505090787060779112545627602010162),(1862,7464550728467797512414501032820766),(1863,824256600089026695),(1864,98967590600824),(1865,824246153319178382),(1866,9298122849998177460310),(1867,103367400792108542871592982),(1868,13355924648408021327914),(1869,1035945026109628550),(1870,64381867629007709475594376),(1871,1139539363417907338),(1872,8043492070650799120522),(1873,1058442681200779430),(1874,7600770212331275804806),(1875,103366643605651),(1877,139104060399804),(1878,596756014607177867081553330315),(1879,9298248983227028275317),(1880,124806650757288),(1881,8412557571359201657000),(1882,1026919682631073959),(1883,9298249016208954138736),(1884,8855473096552094556231),(1885,247606446115881703097323814922),(1886,819723859510845494),(1888,1135007722015465502),(1889,65893947393870761792094364),(1891,1035947225669820618),(1892,500184299868763656465291255862),(1893,990912328102273181),(1894,14020088508102268911645),(1895,1085463728873414798),(1896,131953073455164),(1897,1139539912234213546),(1898,1094478076094898346),(1899,15235211379),(1900,100949106358957323512569887),(1901,103367622207080622914215958),(1902,8117531279314652823704),(1904,846779546565165203),(1905,8670987630975357599883),(1906,846779546565255338),(1908,8855148803289835233310),(1909,2028374673607142817089751238328326),(1910,120410617364555),(1911,8080516174183870578843),(1912,8486430102296889712670),(1913,4192710258614144095408718211193115768867061794),(1914,1139513522210095258),(1915,963853886832238615),(1916,8633913996085943459883),(1917,70729023428980979902242951),(1918,711654509138894875),(1919,1135037413930401981),(1920,7896044219949998620695),(1921,916141521358084541188770512926),(1922,1035926881885814886),(1923,1035927977906790439),(1924,1085495067438088337),(1925,1094476967924981783),(1926,8486213898727913283599),(1927,3088512),(1928,3367548648892260790728930442054176270729756678),(1929,86447494099215538185011214),(1930,932341891634372743),(1931,71031291808897980798419078),(1932,968367938397724810),(1933,138554908754137),(1934,111230030877649032968880176),(1935,12322933991431280402446),(1936,70730204160208885702017159),(1937,564566551012904980684949651611),(1938,120960239345863),(1940,747805852612901954708832616486),(1941,1058470171944280203),(1942,5111736738432645534082884665827462),(1944,1914089222441812010),(1945,932341891634380939),(1946,1058466873409659027),(1947,1035937878814154886),(1948,1058466322915647623),(1949,1035945575932190859),(1950,117570471193471488694116358),(1951,1085496717511090311),(1952,1058470170803470504),(1953,12214992912),(1954,11806735941479722090543),(1955,1085496716705767594),(1956,1085496717511073962),(1957,76473450448209949297893580),(1958,579424854020289055635369484460),(1959,108203325476538536287412239),(1960,8855419025868774957083),(1961,936862535235526801),(1962,1035948325181448397),(1963,767576023550124882096065527823),(1964,117570471175457090184601610),(1965,9335137998015349260457),(1966,76473450448211049077776560),(1967,1026941675816779983),(1968,921139219441970303187357696050),(1969,76168156315814517358854174),(1970,960671695881713977011655163933),(1971,8080525187430506422427),(1972,891425031574052344718489354278),(1973,6288294709540321106910483858055195),(1974,16616688732437931716369072554770653190),(1975,10603651102),(1976,122406174417886809864421391),(1977,576493189977055246),(1978,1139543212648169648),(1979,12215107614),(1981,14765654105),(1982,132506722099376),(1983,8043744286519219970071),(1984,6715317454403549782043),(1985,842273746773549203),(1987,11585037196439035723823),(1988,111829881547431942942285874),(1989,8633913992795529773222),(1990,6936818032266620067982),(1991,16107044919),(1992,13429788193594314154028),(1993,33067857343278268256500813882572209388418291269666),(1994,1010267275345448851108805279782),(1995,16107618416),(1996,981871590655615111),(1997,6899847980176555196550),(1998,8043618185727237677083),(1999,13208332681419566997542),(2000,16616688715104353277841031299877453839),(2001,6973711525362110013470),(2002,9298240005716868702286),(2003,47758325835439633890500650),(2004,1080950781651591198),(2005,1080962878159519856),(2006,9298244509318241558704),(2007,8855364983772758269967),(2008,12618036865563303231567),(2009,108203104088588605979025455),(2010,1053944575439527979),(2011,8855491099955487432747),(2012,86447494243346119557873678),(2013,7600896314764337471503),(2014,8670956114573656211590),(2015,684613119896707095),(2016,262473513392673069347169959946),(2017,6862837345655286128655),(2018,940910601112712702931940065340),(2019,52174349017582079009859655311515041832),(2020,71032730817082911062605962),(2021,9298140900131283918875),(2022,9298212957725321977899),(2023,12281905238),(2024,1058470170803527819),(2025,10604445726),(2026,1103514962096447634),(2027,94906506713487256041439262),(2028,1080950781651681310),(2029,76473487400244890865991861),(2030,517964540790104090),(2031,8670987639219748421766),(2032,100617260548135),(2033,827013467077969007503118884911),(2035,424),(2036,359),(2037,626470808745984725866184605840),(2038,12322906976431257542670),(2039,8043618171438351753274),(2041,886401642377635721902182555727),(2043,100949475365900790123339790),(2044,76171182140359338062487722),(2046,1414224295265525810),(2047,62266394973584953698410522),(2048,981871590654828571),(2049,139103053611036),(2050,1360149213027319846),(2052,4722848401019082498074),(2053,12483747926),(2054,6936818045460759527558),(2055,119856968712247),(2056,1139531116342124698),(2057,579425459663930066662071066638),(2058,1139532216457429020),(2059,7637776301465502171283),(2060,111230104709620642553331791),(2061,842260551895662712),(2062,9335137998015349252265),(2063,130875075059018910893596686),(2064,1085463728873414795),(2065,73450914353572713774268550),(2066,747786511497275891038583717902),(2067,72846414743955678869184710),(2069,1085468127255675049),(2070,626468388938715869480406302854),(2071,9335137990317962666160),(2072,14630977626),(2073,905332936777318548),(2074,8892357580805170086086),(2075,1441283834368196655),(2076,8855473069064572305436),(2077,856725236946700783730016108570),(2078,109412029908202684592807978),(2079,1085481321395208337),(2080,1085481322938507406),(2081,13577380161132188794927),(2083,128653061988458),(2086,138548666663033),(2087,16912679036),(2088,9298194903193631940710),(2090,126454038732902)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568015 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x316c30782b71b15 0x6ac2128f9900b6 0x48c5d480290876 0x30740d28b7308c6) (w 0xad40468047000a 0x1ad459e84070152 0x16e35c82b5035a 0x96c55a83a51db9)) (q (w 0x31540028e450906 0x7d461986b9051a 0x11c15a808d00b6 0x1bca023c2b5035a) (w 0x3f2c5ec405b8402 0x2c82046c88d11a2 0x1ad417340a98056 0x4b659a90268247))) (q (q (w 0x872091c1230631 0x2642c9421d800a 0x45c72a42b5800a 0x24546b88d3085cf) (w 0x101e0e78ba68767 0x110e1d6806f0f7d 0xca419786cb14ad 0x1f9c3fc882709cf)) (q (w 0x1bec44c88911142 0x1adc44e45938d2a 0x1f4c0ec8b770932 0xbc431485eb0e22) (w 0x224445088290dea 0x1a5437b86fb1132 0x284c37d86cd0416 0x192481c8f0f0d2a)))) (q (q (q (w 0x76645686950df6 0x17a41f0838d0cad 0x2b3444943e18df6 0x223c4218201157e) (w 0x2ddc2cd81a3035a 0x164c28984c310d2 0x1bd43fc861b07c2 0x7643f386f31052)) (q (w 0x224445086f7114e 0x1a5436786fb1132 0x1ae445241d9915a 0xc8436a88951202) (w 0x6b442182a71066 0x76437d87e70ff2 0x7664568177115a 0x3a121f0cff90c29))) (q (q (w 0x50c6cd45139036 0x8ec64e4593880a 0x2d2a2f4ce4b18c6 0x1e746dd45eb80de) (w 0x6e474c88f68bf3 0x205434f45fb836a 0x26cc67f86710c97 0x1fac30e82c30c0e)) (q (w 0x1d443798719175e 0x33fc325467b86ca 0x39940a685608c97 0x192c3e582cd16da) (w 0xd94379871919fe 0x158618d86f90862 0x19ec3388c670ca5 0x2b6416186071366))))) (q (q (q (q (w 0x1bcc38c8baf0fd6 0x10c41b28751099a 0x322a161c61d0df2 0xc7421882c307c6) (w 0x2ebc56c87ff0ca6 0x1be41b28751099a 0x1adc0c342c38c3a 0x1eec33784f107c7)) (q (w 0x114400b84f48863 0x30c20684a70e1a 0x10c433e8be70a5a 0xf7c1f285e11376) (w 0x26b44b289030f22 0x1fac4fe87bb0f4a 0x1fec41b8b0d175e 0xd943a884cd0c92))) (q (q (w 0x254c114861d0df2 0x39ea114c7b10f36 0x8a41cc842b0b3a 0x1be45d787eb0c9e) (w 0x1fec30e864b19fe 0xa840e289530c92 0x8a64d682a51206 0x11a44678a8912ed)) (q (w 0x2db411488010ac2 0x192c1b6821b059a 0xa4414d867b19fe 0x26b44b289030586) (w 0x19243fd86f30e32 0x1be41b28751099a 0xc6c4a989c30c3a 0x28441da81868453)))) (q (q (q (w 0x26ec35a89cd0d76 0xec14481db03ee 0xa4454489771386 0xb0e59588cf0436) (w 0xe66613819f1159 0x233c1cc82c307f9 0x1cc79e42c392a6 0x1fda039c18f0316)) (q (w 0x6ac63c43e58132 0x11461938f6c8863 0x11a644483311399 0x3f22289c23d0a25) (w 0x1fac3c0452d9ac2 0x3b2a2b0c83b1406 0xe34684464b8ae6 0xa640d688628c9f))) (q (q (w 0x82233dc4691242 0x26a447f81ad0346 0x19ec234803b1242 0x14ea104c03b0de6) (w 0x1f1c0a38b1f017e 0x32ac64a467b93fa 0x1ae449d46879baa 0xcc4444469f9aaa)) (q (w 0x10ce219862c8dab 0x17a2316cce90dd5 0x371237bc2091356 0x3864485806f0522) (w 0x245467c835d0656 0x2c07689ab1a62 0x285a195c2090476 0x17ce2f981f10562)))))) (q (q (q (q (q (w 0x1be6018802b0e6d 0x1ebc6b980cd1229 0x233237dc2090df2 0x1be44d585e90656) (w 0x1cda195c6fb0412 0xcac02e8b41076e 0x1fa2195c2090df6 0x58c466813501da)) (q (w 0x25d462288cc876f 0x2b3c7998e4910c6 0x24ea2f4c2090476 0x3b41608311061e) (w 0x34fc1a846fb83b6 0x280c037828f0df6 0x17a414886f7119a 0x27f43798a850ed6))) (q (q (w 0xec104823b01da 0xc7c49d43b7876e 0x42c08985e99112 0x1ebc0668f9a8def) (w 0x7fc15446fb876e 0x373430e86251066 0x22ac1c1837b139e 0x20c614813d0eb6)) (q (w 0x23fc5018bc50316 0xd74104826d12c6 0x2332154c9fd150a 0x265c3ee82a90dee) (w 0x270407689751a52 0x1bec118821b0656 0x33401d82091c96 0x2e5a154c3b70f5e)))) (q (q (q (w 0x3df44e3861d0a62 0x37344198e430522 0x22ac1c1837b139e 0x209c104835d027a) (w 0xec41d87eb0fce 0xfb463789c68a63 0x20144e78463172e 0x2f5c2a8856714b6)) (q (w 0x1bc29889970a92 0x1bdc4668a030316 0x27f43f38a85104e 0xcac4e080ed1356) (w 0x1bec118821b01a2 0x33401d8e4b06ba 0x82415483b70f5e 0x42c71a85e88553))) (q (q (w 0x9401980050412 0xc546aa893a804b 0xa44419835d06aa 0x2c7c09a82091c26) (w 0x9446680ed0076 0xa4447840258552 0xaa62b385488217 0x60218ac5d51c2d)) (q (w 0xa2a195ce6514aa 0x4ec1b782091a4a 0x273c01d88ab119a 0x42c4e743b792a2) (w 0x3dca085c951076e 0xec466810b00de 0x11a2085c9511156 0x42e08583b78346))))) (q (q (q (q (w 0x11fc14885eb0319 0x2d3a298c6f31066 0x337c54545e99eba 0x1bde0ed8f8a8bd7) (w 0x20aa37dce870cad 0x36c6f6471f8076 0x3ec0c8475b8462 0x19c57341918942)) (q (w 0x19c72244a188ca 0x1d423c0c3d50e06 0x1e0e67f8c7705e6 0x174614685d108c5) (w 0x10641e5809f08c9 0x17462e886688f3b 0x30ca3d4c3c315f1 0x10c447847af83f2))) (q (q (w 0x349c6ac410b8216 0x1f2e0d188888f7f 0x273c36e8c4b1959 0x144c08589508fa7) (w 0x1a7c59e8209139e 0x118c095410b938e 0x33ec14083ed1c36 0xe847ba8b47146e)) (q (w 0x197632e8c168257 0x2cf4318812b1751 0x2ea42b380688257 0x3734240866316c2) (w 0x4ac33382b1055a 0x1a7c4d582090902 0x26ac51c86d480d3 0x37347728ac28dab)))) (q (q (q (w 0x37d41588c4b04b6 0x1b8c2be8c6d07da 0x16645c48a5f0aea 0x18ec31e89cd0daa) (w 0x4ac3f3877d00d2 0xec34f89ab0902 0x1a66aa893b0412 0x38a4145860f1b91)) (q (w 0xa4415388630126 0x8242bc89cd0156 0x1a44e387e70ff2 0x186c01d869f1372) (w 0x26ac51c846884b7 0x218c1538d948faf 0x16643eb843b1c52 0x1fe4104861b04b6))) (q (q (w 0x26e403489c70fce 0x330412dc03b0d3e 0x1f5e2cc87d7074a 0x50c5ed80b90685) (w 0x1c644d489511586 0x22ac6aa803b0de6 0x1fb63c0828e8173 0x1bc0508d5f1199)) (q (w 0x394c65747fb8412 0x118423187810fda 0x2e43fd8acd008e 0x159c45589970d76) (w 0x96c3eb85510afa 0x1bcc23f8209167a 0x355449d803b0d3e 0x218c15386fa84b7))))))) (q (q (q (q (q (q (w 0x1fe412d84670906 0x1a7c03489c70fce 0xcc43e540698076 0x1e946db8079119a) (w 0x1a44ba803b13fa 0x2c64233869f1372 0x124c4318d55139a 0x1bec7a78db684b7)) (q (w 0x20e43fc87a50fb2 0x96c4e387e713fa 0x119c58c83b5139a 0x1a44ba8d550076) (w 0x222212dc69f1372 0xcc480c86fb835a 0x25d434f89b90bbe 0x1e064e6864900d2))) (q (q (w 0x1f2e01d87e70ff2 0x1f5e1cf863b1751 0x114c09a8cb71199 0x10142c38beb076a) (w 0x2cf466289c11632 0x26e403489751aaa 0x15443e387a50d3e 0x159c4cb857d1156)) (q (w 0x1e044e34025804a 0x159c4cb80b9004a 0x96c2cc85510afa 0xec3f387f913fa) (w 0x27343eb86d4804b 0x271c012869f04b6 0x1bec43140258f96 0x273421782a70662)))) (q (q (q (w 0x271c3f387f9004a 0x94085803b0d3e 0xde447c852a80d3 0x147c0d4861b1156) (w 0xcc41cf88891752 0x273c34f88270daa 0x1f9c4e68069004a 0x2332034c5970076)) (q (w 0x261c6db8079076e 0x1e9434f89b90d76 0x355449d803b13fa 0x218c240897508ce) (w 0x943e940b98926 0xec3f388270efa 0x1a405c85990aa2 0x22ac0d484688173))) (q (q (w 0x944e780b906f2 0x2544289842e8173 0x273c59e820911e2 0x271c3f387f9004a) (w 0x42e01d869f0172 0x15440d58ecd1155 0x3a1c40084670b32 0x2cf410485131382)) (q (w 0x209c0348025139e 0x218c01d869f0fce 0x2e44e3810b054e 0x60421888aa80d3) (w 0xa2c037808f119a 0x1a44a8864f0436 0xa9c15082a510c6 0x8244d4810b0522))))) (q (q (q (q (w 0x944e78cbf150a 0x2e44e386f30e32 0x3c7a012cd550076 0xffc19f40698bf2) (w 0x40442b984970a96 0x127433e408f826a 0x1fcc38087450592 0x19343178cd30fe2)) (q (w 0x14400d8257040e 0x396413e8bbf07be 0x20ec50786f30eae 0x20342168837161a) (w 0xdbc41440b98b3a 0x82634a87508217 0x210212dc6b30049 0xc8471642c98532))) (q (q (w 0x120426c43b789c6 0x10c63de8df8885f 0x248a1dbc3b71115 0x1b1c2c344698b3a) (w 0x14ae3588024893b 0x161e42680791255 0x165e432807912ed 0x17e644380f71271)) (q (w 0x2662317c5670eed 0x13dc24f887d0a22 0x1a0c6b444f589ea 0x4ec7e140d381a6) (w 0x280c62e8b1f1406 0x1a0e07983b68c9f 0x4cc81980290089 0x120423040298a0e)))) (q (q (q (w 0x1ac62ce80248d3f 0x17f41d083ed0259 0xd9c1638342825b 0x1a0e3418ef68bfb) (w 0x2ee236ac0791fed 0x1ac440646fb8876 0x86c11e89c30d66 0x27c23283ff1376)) (q (w 0x2442358c03b0796 0x2b9c2a185070a36 0xf2c2328437000a 0x272228dc09f135e) (w 0x2b3430d865f1776 0xc414885a50a36 0x1c3588c551926 0xf2c04f846308ce))) (q (q (w 0x1bb44e8451b8076 0x19e430d86d30d26 0x20ec57187eb0c0a 0x2f2c01d835d1072) (w 0x24f401282cd0b3a 0x270c729821d0d66 0x11941ff81351376 0xec4a983cb013e)) (q (w 0x1ac45a181708d63 0xf2c04f8007000a 0x5c435d851a82e3 0xec1858b1e82e3) (w 0x1bc57383ad1422 0x270c359802517f6 0x233c4dd8135047a 0x554456893d2036)))))) (q (q (q (q (q (w 0xad43fb81691332 0x14c228dc03b0d6e 0xec4678d5b06ba 0x2b9c7228f368a63) (w 0x2a140c6806f1a7a 0x1c09a853113fa 0x57c46781690016 0x24f2298c03b0b76)) (q (w 0x1ae44c486b18f4e 0x233c29889bb0d6e 0x14c601d813502be 0x127c06283750e15) (w 0x13dc1c7831d0636 0x1c4c3db877d061e 0x404412873113ca 0x119449e81db075a))) (q (q (w 0x26244cc88ad051e 0x56404c80651566 0x1fdc35b88cf02d6 0x240c4d689d92036) (w 0x324c1488337026a 0x11c35843758076 0x4d42718f3b0fee 0x270a1c7c03b06ea)) (q (w 0x9459e8a111c16 0x34d435a81db075a 0x26403282b5051e 0x2622032c03b1376) (w 0x1943fb8171071e 0x349c145406586ea 0x2840c788ce86eb 0x280c467438f80de)))) (q (q (q (w 0xdd401d806f0142 0x34c21bac03b06ba 0xffc69a46b19682 0xeb43958ebb0c16) (w 0x1ac44e18a110b3a 0x1fac77087f70096 0x20cc41d82f1141e 0x76c0fa89bb167a)) (q (w 0xa2c1478abb0522 0x941368337135a 0x1ac601d83751daa 0x1fdc29882df06a1) (w 0xdd43588099013e 0x1ac61ba835686a3 0xb04187876b1545 0xd4449e837506a6))) (q (q (w 0xf94147435183b6 0x1ac4298835118aa 0xa4469f8d5a86a3 0x2e0404f87f70512) (w 0x4ca1bac03b16d2 0x3cc4c4888b0a3e 0xe3a1f2c0c90202 0xf941878769150a)) (q (w 0x233c1ad82c11ae6 0x14c410781db0142 0x2e045b4809f0fee 0xdd61ba81ed127a) (w 0x1adc1a881011311 0x2a1c13188cf116a 0xb7c6b98e91127a 0x14c46ad835b1946))))) (q (q (q (q (w 0xe3e1ba80070016 0x2d94799809f0391 0x328c1ab8e9104c6 0x1921bac38f06ea) (w 0x222a032c375071e 0x24f41a880f70346 0x27640b881f51312 0x233c135901b051e)) (q (w 0x1961c7837500ca 0xd7407bcd270511 0x2f220b8c03b06ae 0x25947ac8833053e) (w 0x7fc0258903135a 0x29c462243518076 0xd6c160897706a2 0x318c467835706ba))) (q (q (w 0x76c49e89af1946 0x7f41068acf10ca 0x1940b88bc1000a 0x270c3d1899882e3) (w 0x3d5c501420d8076 0xd4601d86f30ed6 0xd441bac1011629 0xec33688330522)) (q (w 0xb0449e88cf06ba 0xd465e0835706b6 0x26c6f08b691d21 0xd5c0b88a2706a2) (w 0x3da0b8c35b1946 0x5c41ae8cf503ea 0x3de1ab803b000e 0xd4607b8d5b0fed)))) (q (q (q (w 0x27241778e6119d5 0x26b44b284690da2 0x2b8c33c89af1206 0x101430282c11072) (w 0xec41d87eb0b3a 0x1bc6f18910871f 0x15445f582ef119e 0x27441c186e5115a)) (q (w 0x1014302861b071e 0x25dc48189ad12ca 0x3dc3fb82db05be 0x1fac4fe87c706a2) (w 0x167433c86931076 0x2b8c0b880251376 0xec16080651072 0xf94578899887cb))) (q (q (w 0x3dc3fb80d71386 0x1b744e843e580ca 0x262414185510dc6 0x38640378453076a) (w 0xffc30d82691d22 0xf947058d4d159a 0x27f43f387a5104e 0x2cf403289bb12ee)) (q (w 0x3dc3fb82db02e2 0x3de01d835106ba 0x2d1455e8d370a25 0x26bc4e8838f1386) (w 0xd464cc806512ee 0x372c467808317f5 0x262412984a51456 0x3e2474c867d0c0a)))))))) (q (q (q (q (q (q (q (w 0x3b8c4e1859d080a 0xe0c11b88ad03da 0x20ec57187eb06a2 0x26bc4b289991072) (w 0x2cf44bb826d066e 0x35e41ab8ca30096 0x26ec03280250582 0x8de01d80f702e2)) (q (w 0xd465cb854d17cd 0x7c05f82071609 0x284472c824b1066 0x76c6e788cf178a) (w 0x398471e8c6310ca 0xd444e490211d5a 0x125c15489d10d3a 0x209c3f5867d0cf2))) (q (q (w 0x1f9c41d87d915c6 0x3cac4e1859d1072 0xd5c6bc835d046e 0xb0407b804b1946) (w 0x26bc48189ad12ca 0x9403289bb12ee 0x3de01d8171167a 0x18145ef86d116ed)) (q (w 0xec202883b0fd6 0x1d14691843082e3 0x8ac6e5874b0772 0x20e43ec8405101a) (w 0x3dc1ad422b8076 0xd5c1c08e9081ef 0x1efc07b42379946 0x8f4125c35706ba)))) (q (q (q (w 0x98c61a43518076 0x328c1ad83571d22 0x3a4431a8351047a 0x92c11e8ca3046e) (w 0x406a11bc03b047a 0x1bc54f424b8136 0x8dc12588cf026a 0x391c3fb424b8076)) (q (w 0xd461fe80950136 0x2a1468383191279 0x26241ad89fd050a 0x2bc469484b501ae) (w 0x233c037800b02d2 0xe3e01d824b06a2 0x21e04580870fed 0x1c042a883791761))) (q (q (w 0x10244e8854b02a2 0x20345ae801307fe 0x167410d823b037a 0x2ec35b89bb01ee) (w 0x209c5428835026a 0x1f9c4fe8bc50efa 0x259419b86b3004a 0x233c4e18903135a)) (q (w 0x2194294824b12ee 0xec1a8838f010e 0x4d461f8a0682a3 0x233c4fe8a85106a) (w 0x21c432824b12ee 0xec0a88351071e 0x40435a893c87cb 0x5444c483e5178a))))) (q (q (q (q (w 0x233c1c7808710ca 0x21e01d897706a2 0x32420a8c1a90d05 0x1ae45ef89bb099a) (w 0x24f435a80250936 0x52c38088e702a2 0x357c41a801f115a 0x11ac5228a8508a6)) (q (w 0x27f45e2867b08de 0x26b44b2820d1076 0x270c4cc84051206 0xd44467806f0076) (w 0x546043824b12ee 0x22b21c7cd1b0049 0x2a146af83e58356 0xec432899913fa))) (q (q (w 0x233c037808702a2 0x4040ca408786a2 0x233c35a893d02a3 0xd4403786b31312) (w 0x24f416f83188863 0x22b2298c0ed0202 0x178406f87910272 0x125c26389c901b2)) (q (w 0x177433e86790cd6 0x11642e485c3061a 0x26b44b2806f075a 0x26404f87f71206) (w 0x4e6079888b01da 0xec1aa835d0a2d 0x11dc2568b5a861b 0x117418689c9206a)))) (q (q (q (w 0x219414089af0272 0x3cc445851b0126 0x2b8c3ec86bb127a 0x2a143f3877d1072) (w 0x10b430d83ff13fa 0x203441d87eb0c0e 0x1adc4dd80250b3a 0x27c3fb85311312)) (q (w 0xa141a888cf0132 0x86c12589c30862 0x4e601d808700ca 0x153c4cc85330319) (w 0x4e416080d70cfa 0x20345718a8507fe 0x26ec2ce883913fa 0x262435d851b0d6e))) (q (q (w 0x233c4e1806f0a62 0x194142821b06a2 0x21c04c809f0fee 0xec1258431004a) (w 0x1bc1a888cf1406 0x15e431740878076 0x253c50f88328273 0x21454f424b8076)) (q (w 0x95c315430d8076 0x10c601d8bc486a3 0xec24f869516ed 0x155c3138b9888b3) (w 0x51c0c844778076 0x253c616894a8323 0xb3418d8fc6898f 0xab47514517840a)))))) (q (q (q (q (q (w 0x12ce25980248a37 0x92298c6b50049 0x1a9401242dd85ba 0x155e34880248a9b) (w 0x922bcc66d0d51 0x19b42cf462f944e 0x1a3e34780248b3f 0x92344c6890049)) (q (w 0x19b4172468b8d16 0x1a4601d86cc85cb 0x12ea257c4af0049 0x19b425f44bb8cda) (w 0x12de25b8024897f 0x1952346c68d0049 0xec32946558076 0x1a9601d86d88ca7))) (q (q (w 0x92354c03b0db5 0xb8401246818d02 0x195e01d865685c3 0x2cf2358c66d16e1) (w 0x19b45ac46b38cda 0x1b3601d88b28d6b 0x3302247c48f0049 0xec54b46d18cda)) (q (w 0x1b6e3368a788db3 0x9236ec66d13f1 0x19b468046ed9a1e 0x1c2e01d883c8de7) (w 0x1d3a3a2c66d19a9 0x19b46bc474f8076 0x1aae33686aa8ed3 0x923bbc66d1bad)))) (q (q (q (w 0xec3d1453f8a7e 0x1e8e01d8a108f03 0x376a3d3cd4f0049 0xb8c01247bd8cda) (w 0x1efe3368c9485c7 0x3aba3e5c66d1d6d 0x19b46ee47d38cda 0x1fb63368d2c8fcf)) (q (w 0x1dc23f8cf0b0049 0xec5fc47718076 0x1fee3368ac48fe7 0x2ef20e1c03b0385) (w 0xec7e247ff8076 0xec5e548018cda 0x206e3368fea901b 0x30fa415c66d1fb5))) (q (q (w 0x19b45f848338cda 0x90e3368242906f 0x23e200ac03b0029 0x19b42b748398cda) (w 0x44633681108adf 0x923a9c03b0ea5 0x19b467a483b94ca 0x212601d8ac6907b)) (q (w 0x135a428c66d15b5 0xec64c44d78cda 0x21de5e0802490c7 0x281a02cc66d00b1) (w 0x19b4222487b8cda 0x22263368c14888b 0x35a2074c0e90049 0xec4f348938cda))))) (q (q (q (q (w 0x227601d8b3e9133 0x2852455c03b1e89 0xec1d748b38076 0x233601d8bfa875f) (w 0x2aaa3eec03b0fb9 0x19b457648e78cda 0x23fe01d890491f3 0x3c6a320c66d0c81)) (q (w 0x115401249018cda 0x24163368e8a88ab 0x39ca328c03b0ca1 0xec746490b8076) (w 0x248e3368cf89243 0x1ee22c8c66d0b21 0x1abc01247b98076 0x24ee01d89ea8d5f))) (q (q (w 0x37b225ec66d0979 0x19b40b949518cda 0x256601d901282e7 0x924afc03b1ffd) (w 0xec5ed47c18f82 0x17de01d85f692c3 0x33ba4b1c03b1a65 0x19b412249758076)) (q (w 0xda601d8368848b 0x924c3c03b1f4d 0xec02d457f8afe 0x263601d900880b7) (w 0x1a1a177c03b05dd 0xec20546878cda 0x19b41c9440b8cda 0x265e81180248727)))) (q (q (q (w 0x410a100c03b0401 0x19b47ea49a98076 0x23f633688fc9357 0x3202012c4750049) (w 0xec2b044758cda 0x19ee01d867a8ac3 0x4aa3adc66d0eb5 0xec034412b8cda)) (q (w 0x2e601d80b880d3 0x380201dc03b0c9d 0x309c456464f93a6 0x2ca4190819d0cdb) (w 0x26e650f894e833b 0x1e9e3d38ab906ad 0x393a24ec55b0939 0x75c37586e90c76))) (q (q (w 0x271e3ee892a9383 0x27367f3859d1e61 0x181a4e7c96f12e2 0x3f9c3f587dd18d6) (w 0x278e3ab8aa293a7 0x1ee24e3c9c7126d 0x1c641638f8705ea 0x177c72c42f59546)) (q (w 0x1954673865293cf 0x252c7d9892693d7 0x20447b049f9929a 0x258e166896293fb) (w 0x16865ec849f0b41 0x10ec2fb845d1255 0x1d1449c861b0882 0x6b452f884d09ae))))))) (q (q (q (q (q (q (w 0x1fe449985251472 0x1eec09283ad07e2 0x24bc53f85090e4a 0x1b72092c91109f2) (w 0x21ca220c54509a2 0x1d1419888391472 0x159c27c8933127a 0x121c3354125824a)) (q (w 0xa44326861b1272 0x17741bc89e90d4a 0x3af434889111472 0xfc440c8827127a) (w 0x24cc44a8125127e 0x49648881a90a12 0x52243cceb06d9 0x99227cc8b704ca))) (q (q (w 0xff445b45258d6e 0x280e0d489108bef 0x1bac131852b1951 0x2caa503c63d0ace) (w 0x37f416683410642 0x35b41218aa30e32 0xe041ae83050d66 0xb0a508ca070f7e)) (q (w 0xd04190876f0276 0xc14551880d0e32 0x1efc1c3838106ba 0xc146fe8a07059a) (w 0xb0e50387bf0702 0x199416185cb0c29 0x1efc131825d1422 0x4ca12ec63d140e)))) (q (q (q (w 0x4043f44217842e 0x8ce1198f328587 0x3d822e5c3631019 0x1c4440887e3060e) (w 0xc1e18d831d0e7a 0x18f60e682311169 0x50e45681431331 0xc32408c2910aa5)) (q (w 0xc844dd4a07827a 0x126426687749423 0x285635b8a7e8933 0x366c40b840511a9) (w 0x1cce3998724942f 0x266250ec7851b09 0x2a0c35f4a1f880a 0x23fc4d14a21972e))) (q (q (w 0xe9c2d9896d1876 0x29ca47fc98f0b6e 0xde44514a278ace 0x15444d788290ad2) (w 0x2c8c19d89489457 0x263c24f8fdd06d2 0x314c1ae8ae31456 0x24244d787d31052)) (q (w 0x15440eb81d503a2 0x28ae19089ae86d3 0xda42c4c5310b11 0x1aec190893286d3) (w 0xda64d7836912fe 0x376464f81a91145 0x127c19288810f86 0x26bc0ea81d103ae))))) (q (q (q (q (w 0x220618284e30d7a 0x2b64285850d09cd 0x1afc7f38a131506 0x1aec3e98f050eaa) (w 0x28ac49985310d72 0x26bc4ad88ed0b52 0x75c0ea81d11212 0x1b741ff844c89cf)) (q (w 0x3f9c47f83b5148a 0x75c29886b91e0a 0xda41d481d503a2 0x16dc2da866308ce) (w 0x139c4d387fd12da 0x6744a445a989c6 0x11342c283ff18ea 0x75c47f83b51b6e))) (q (q (w 0x198c23381d503a2 0x368c14885b70b6a 0x6767f38a4512da 0x1ec1d6861106d9) (w 0x1854227844d00de 0x16cc36e86db07fe 0x119c2db83a9074e 0x263a226c52b12da)) (q (w 0x267c295844d1102 0x3f9c54e8a45033a 0x7540e889090d7e 0x216c6d1836903ae) (w 0x16dc2da86630926 0x138c27389a70ffa 0x16120cec5a91266 0xffc227844d8f42)))) (q (q (q (w 0x7544b685b31e82 0x3f9c52281d703a2 0x263c2268fec889f 0x16743ba849717c2) (w 0x3f9c522844f1346 0x1adc12d8f050fa6 0x119c4b6819d12fe 0x269c33184930ffa)) (q (w 0x7440eb836909ce 0x16dc2da83a703aa 0x2fac3d088c4833b 0x1afc24f8a9d12fe) (w 0x15441d190031b52 0x674513898f14e6 0xa9c42d43699346 0x31b423384890cae))) (q (q (w 0x16742ef8c2d075a 0x7440eb86b71e0a 0x26bc1d483a703aa 0x3f9c56c8c530fb2) (w 0xda44b687fd134e 0xea60ce8a271346 0x35dc42d82a71b09 0x14d409e83ff118a)) (q (w 0xea43aa849f1fba 0x2a8c35f8785153a 0xda44b687fd134e 0x400c0ea81d103ae) (w 0x16e4373835d0746 0x263c53985510b6e 0xdb20eac19d144e 0x269c4a48acd178e)))))) (q (q (q (q (q (w 0xffc10d87fd14a2 0x7547a086151876 0xe9c0e885b303ae 0x1b9c1ae83a32006) (w 0x29cc2a885b70b72 0x16240ce8a27131e 0x74630e89cc833b 0x388a0eac253045d)) (q (w 0x142434841d78ad2 0xe8e16089b286d3 0x1bc0768ced0331 0xe9e0d4888e8333) (w 0x21141b68299184e 0xac01c826b023e 0x1c9c3da43a981a2 0x11340d48c84889b))) (q (q (w 0x309c3db888f09e6 0x3b41b6829918a6 0x211445c88bf092e 0x232c7d48f62889f) (w 0x299c24084bf091e 0x34d4231841b08ce 0x12fa244c19d1192 0x113a273c5310222)) (q (w 0x1edc27b83ad0912 0x125c45f8dab18a6 0x6b406884e701da 0x139c45c83a90e4e) (w 0x13ca1d4c0d10e4e 0xea4642844d0f3e 0x1ae445f849701da 0x119c32a43a98a06)))) (q (q (q (w 0x113e80f8aa2889b 0x1edc2798483194d 0x8741b6819518a6 0xac05481871686) (w 0x125c076811f008e 0x47e28183a901a2 0x16c0378a290021 0x1dec0d8878d032a)) (q (w 0x12261f78d7a8363 0x43c24481b106d9 0xea406880ed023e 0x6c625f8530823f) (w 0x47e281811f01a2 0x122606885030361 0xea407683ef08c9 0x47e08f84890836))) (q (q (w 0x61c1d684970e65 0x140406880ed09ce 0x1ccc52043a9823e 0xcc1d483ad092e) (w 0x3b4068811f0a02 0x299c35e84ae823f 0x47c06881270152 0x288c01d43a9833a)) (q (w 0x31247bb82e506da 0x1ac40d481cf1c86 0x120c24085430bfe 0x2e7c295847b14b6) (w 0xea456f8465086e 0x2d0c018812101da 0x344093802b0066 0x29b2018c19d023e))))) (q (q (q (q (w 0x14d421a85df0bc2 0x1f1c32a865709e6 0xfc439287f90f76 0x231c46588c11f52) (w 0xee24b88c31176 0x3b437c81a90921 0xfbe6288f428753 0x1c9454283a906da)) (q (w 0x14ac05484670076 0x11941ff83a5084a 0x49c019802b000a 0x34425f84b90982) (w 0x29fc09081290062 0x34ec5c380ed023e 0x6b406880311bde 0xc6281811f0242))) (q (q (w 0xe41b68ee9107d 0xa3a01cc06f0132 0x3f3414e403b8942 0x299c23140a99396) (w 0xc208fc19d0956 0x134c6f4412187fa 0x48408c80d10b32 0x13446f441278062)) (q (w 0x48408c80d1024e 0x139c55f41278062 0xd74279856b1c62 0x125c3928ed10f76) (w 0x36620d8c19f0362 0x464068818709ce 0x396c25f429d8062 0x6c21d4c19d0a62)))) (q (q (q (w 0x67453384810906 0x8cc0fb867e8363 0x7de1488c7f051a 0x123c119cabf0aa5) (w 0x67c381841b097e 0x1ae46bd84e70752 0x6c46bd84e703ee 0x65c0c9829d0752)) (q (w 0x49c2418a670902 0x48408681170232 0x67401880d101da 0x4360ce83aa8063) (w 0x2cda08cc19d14bd 0x6745404121833a 0x64e0ce8b5a824f 0x2eaa0cbc19d14cd))) (q (q (w 0x67437041b1833a 0xa760ce8a3883ef 0x22007c19d001d 0x67468b4009833a) (w 0xeae0ce856c8753 0x301a21bc19d1b01 0x6745aa4489833a 0x12fe0ce8d628973)) (q (w 0x296a260c19d1c35 0x67459a44d3833a 0x14060ce8dea89cf 0x373a2b6c19d1be9) (w 0x6747594585833a 0x16a60ce8e6c8b13 0x3c8a2d9c19d19a1 0x67443845b5833a))))))))) (q (q (q (q (q (q (q (q (w 0x16e60ce8cba8b6f 0x6222c7c19d0b1d 0x6740984189833a 0x18460ce883a8263) (w 0x3230ac19d1009 0x674611400d833a 0x1b860ce8d928dbb 0x31f2201c19d0805)) (q (w 0x6745544727833a 0x11e60ce84788eab 0x358223ec19d08f9 0x674627477b833a) (w 0x1f4e0ce8f4c8f1b 0x11523fec19d1d69 0x6747384455833a 0x20ee0ce8c2e900b))) (q (q (w 0x34aa42dc19d1e95 0x6742c04871833a 0x208e0ce88228b03 0x396a440c19d1cc1) (w 0x67431948a3833a 0x22ee0ce8f5e8c67 0x92462c19d19f9 0x6742964025833a)) (q (w 0x17a60ce85e88a5b 0x11d2476c19d1949 0x6740954475833a 0x202e0ce880a8257) (w 0x4e2096c19d0259 0x6745c14139833a 0x6760ce8b9c91ff 0x2dec38083671ec9)))) (q (q (q (w 0x258c1668141027e 0x12a209fc1dd03c6 0x1ccc26180c31906 0x13404183b51816) (w 0x36120a0c1950fd2 0x364422944a99f52 0x24ce19089648987 0x15224a4ccdd1751)) (q (w 0x24a24adc5670d1a 0x13024b6c9330a62 0x25fe1d0856719f6 0x24a24c7c1390b31) (w 0x24a24cfc9330d76 0x306a494c9330d72 0x4d45c6493386c6 0x268e07680310316))) (q (q (w 0x27524d3c615170d 0x1eec3ec84f10d82 0x2594392877518a6 0x24a44ae899f12ae) (w 0x25b41ca83970722 0x1fc0a5818c8723 0xe5e037818c872b 0x3ce2278c4ef129d)) (q (w 0x1b0664384190fca 0x5b62a58d4302d9 0x23543c78d7b1919 0x3c3457a47e580de) (w 0xbee17d82e49253 0x38646f98ca30019 0x15043754957847a 0x25962568ce492bb))))) (q (q (q (q (w 0x341c187804d05ad 0xe4423f876b104a 0xf243668a7e85af 0xa5466943c9875a) (w 0x40da366c2570536 0x218a4b6c3f10efa 0x9ec0d9830b1262 0x298c5518b03010a)) (q (w 0x162a4cfc3911fce 0xc8449a85df035a 0x298c56c827b1e0e 0x162e488829b1fce) (w 0x3d0c4d7c1ad1221 0x3e5c59c858b00f6 0x63c6f2818a8b17 0xf7434849d58722))) (q (q (w 0x1db22f2c5e50b86 0x9045a34a27998a 0x28ae67486d09453 0x14ec0268b670f11) (w 0x142c20087f30a6a 0x10061c8849f0a1a 0x19a2285ca270c65 0xe14065450d8562)) (q (w 0x68c2fc40cb8ae6 0x242c48e088a6b 0xdfc11c88888bf3 0x1e2613881808c67) (w 0x1c94125871f150a 0x26e4454894f1196 0x8147d081808fe7 0x92c54282c7049a)))) (q (q (q (w 0x1c943f487710e3e 0x253c46589a511f6 0x92e1c889b91152 0x58409a80b70a62) (w 0x272251cc15702d2 0x13c38087090646 0xd9c3f4818101fa 0x1dc458d8a8506d6)) (q (w 0x23ec05b82cd0e4a 0x5844658135134a 0x55c4548169129e 0x55e1c88a391272) (w 0x4d412d82c31309 0x28e449c81611196 0xc243b8415782ae 0x13bc58043098fd2))) (q (q (w 0xd9480889ca8647 0x14c47cb43679372 0x272c08589c886d7 0x15442b482a91152) (w 0x55c51cc94f0a92 0x92a527c36b01ae 0x294605b824b9b86 0x295652782df1f2d)) (q (w 0x5464658faf02a1 0x13dc1d6819708b9 0x55c2a784970962 0x295e46581010f76) (w 0x14f46df85091175 0x296e4c284970962 0x232c2698c5908c5 0xf0c30a4a5f950a)))))) (q (q (q (q (q (w 0x295c52d8b5f14be 0x24e44c287c31196 0x65c5e84a578f76 0x1c647fe4a5b8786) (w 0x272c407861706de 0x49c33e88a91072 0x296c2cd85b9021a 0xdac4a7800b1f92)) (q (w 0x55c29e84b1092e 0x182436989ca8b73 0x363445480550ae6 0x9540ee81e3027e) (w 0x2c345128b110cfa 0x1ee417a8a630fd6 0x258c5bd8fe70d7e 0x1bc2dc89bf1f6e))) (q (q (w 0x2dc24b853d086e 0xb340ab89a511f6 0xe441b6836b129e 0x4fc2b488a883c7) (w 0x24e452b894f1622 0x26fc1b689a511f6 0x2e347f38a630d6e 0xe440ab806f06d6)) (q (w 0xbd616f8322827f 0xbd209fc6b9027d 0x15a412542f58016 0x2fcc7db836d202e) (w 0x26fc05b89b70b3a 0x1ae41b58157171a 0x153c1ff854905ea 0x272a52bc157171a)))) (q (q (q (w 0xeae25f83ab1b1e 0x296e1e1819708c5 0x152409f83ab0742 0x4fe392894f02ae) (w 0x186c36986ef1395 0x152c34983ff0c12 0x4fc24b81e30f72 0x1adc7f3835d0fd6)) (q (w 0x55c4df8fb716f6 0xdb41b5894f059a 0x2e3435b85b8827f 0xb340ab813f1e6a) (w 0x26da09fc36b129e 0x14f421b41e38bb6 0x76c1f981e28757 0x19f418784630b3a))) (q (q (w 0x1ccc5868713075a 0x125c08086bf18a6 0x2a1c46584b5130a 0x228c2cf89bf01a2) (w 0x26da0f1c36b02ae 0x78c49c86b90dfa 0x55c45189bf092e 0x12c4209810d06d6)) (q (w 0xce4408828a83c7 0x13c44db87ff0436 0x55c45189bf0d72 0x1bc0f183ff06d6) (w 0x1ffc52d89b68a7b 0xb344a7835b0436 0x4340f1853d1272 0x35c25883ff0826))))) (q (q (q (q (w 0x55c03788a3137e 0x1bc1d5854b06d6 0x1f2c4e441e382ae 0x1fac586818d011e) (w 0x1afc3ba824b150a 0x232c2ce87251fce 0x159c2b8408f936e 0x23c4df8f350832)) (q (w 0x1ae427784f10d66 0x2a1c24b836b016e 0x23e0f180d102ae 0x24e408081e30329) (w 0x55c54388cb011e 0x23e25a898501a2 0xdb44658547089d 0x23c76841e3811e))) (q (q (w 0x35c0f18be506ba 0x228c2218bd083c7 0x2a3a1d5c497121a 0x2d442b844438122) (w 0x403420c8f3516a6 0x55c00580070646 0xeac465432381ae 0x3440ab84790886)) (q (w 0x23c25a89850962 0x78e0f183231272 0xdb409f883f136d 0x151a09fc1e3011e) (w 0x23c1b6806f1b2e 0x26fc4f18a248647 0x111c35943ab86da 0x2e541d58fc9027e)))) (q (q (q (w 0x253c047836d0016 0x23e191836b03c6 0x344a09fc0911b2d 0x3f9c5318b111462) (w 0x6ac12543238722 0x78c04780b7027e 0x4fe52b808f86d6 0x23c80889b31395)) (q (w 0xb345bd89b902ae 0xdb47db813f1272 0x23c5c689bf06d6 0x361209fc94f02ae) (w 0xd0410d828b0522 0x1d8c529877d06ce 0x2c940ed830f0eca 0x2c54380a101da))) (q (q (w 0x4fc0ab808f171a 0x4fe1b5894f059a 0x1c4c18780190329 0xc6c3848f3d18a6) (w 0x232c4d288fb063a 0x8841668391129e 0xd044a78b8d137e 0xb34076846d0686)) (q (w 0x272c1b2813f06d6 0x253c0ab808f2022 0x36406f872083c7 0x55c0478a4f03c6) (w 0xdac05b813f0496 0x4fc52b8938827f 0xbd47cb413f811e 0x4fc0ab808f171a))))))) (q (q (q (q (q (q (w 0x55c52a8354811f 0xd6c10d8a5c827f 0x25cc0ab86b70d76 0x159c5af41e3811e) (w 0x397c44380df1446 0x36417e81e3130a 0x4fc4658b0301da 0x23c4b98725150a)) (q (w 0x68407541e382ae 0xbf426e817f014e 0x2c00380d9151e 0x41439640eb965e) (w 0x78c5bf80eb1c42 0x55c047813f0016 0x35241b640eb84da 0x55c047800b01d6))) (q (q (w 0x5fe683893881d7 0x221c55181ad203d 0xdb44658faf1cbe 0x3ac25a8985122a) (w 0x23c4b98725150a 0x39ac0bf41a182ae 0x2614068813f000e 0x1c9454280eb096a)) (q (w 0x23c1b68faf1196 0x74c1bf8a2282ff 0x1894126860883c7 0x311410287590896) (w 0x5fc6a2826d032a 0x78c7d582e906f6 0x269447d8c9b1396 0x2a141f8877d027e)))) (q (q (q (w 0x13dc4df8fe70fd6 0x68417a89390202 0x12d44c284971196 0x25cc39287bb01d6) (w 0x2dd209fc157011e 0xdb4037886103e2 0x25cc0a88195188a 0x232c0808725150a)) (q (w 0x40427b8eb9027e 0x232c0d082f51272 0x3ac25a8985092e 0x55c04787250f76) (w 0x3ae429a8732827f 0x1c05384ef0f86 0x12d44c284970016 0x4fc0758d97011e))) (q (q (w 0x3ae52a813f034a 0x28e209fc59d137d 0x30020a8c7b9092e 0x20c33a817f8e1a) (w 0x143c2888a0f0292 0x3f9c3f481950e66 0x23ec4db8eb91816 0xe4407a8973134a)) (q (w 0x20c337817e8343 0x143c2888a0f0292 0x1fa40ca873302a2 0x3ae40d08c0b1fce) (w 0x269447d80b7136e 0x253c047897302ae 0x261407a836b01d6 0x1ae41c888cb110e))))) (q (q (q (q (w 0x2dc0d4824a811f 0x23e04780eb06d6 0x2b743978a531265 0x253c0d488cb1152) (w 0xb34080872101d6 0x3ac4a7808f1272 0x23e4c288cb06d6 0x37c12541518d76)) (q (w 0x2dc0a8872d0212 0x29541b580eb02ae 0x23e0d1808f096a 0x37e44383311391) (w 0x68c06f408f811e 0x221c2988e1e81bf 0x6a444341098352 0x261408489c90b42))) (q (q (w 0x37c4658a3d0d76 0x2182084c08f132a 0x269447d805b0356 0x424277836d0722) (w 0xdb2084c0df1196 0x1f220a8c39100b6 0x6b434141098212 0x37c0848a5082af)) (q (w 0x5fc277815082ff 0x3d444381ad10c2 0x24e446589a511f6 0x3d443f480df1f1e) (w 0x37c084808f1196 0x4267c789390f66 0x2c1a0bfcf970a62 0xe4447741a18722)))) (q (q (q (w 0xa2e1c8870683c7 0x1c32001c3910005 0xe4438742f58722 0xd9e1c8878a8683) (w 0x1c021b5c3910f21 0xe4438243ab8722 0x111e1c88c288887 0x77a225c3911b95)) (q (w 0xe4477941df8722 0x11b61c88f10889f 0x3d6226ec3911ee1 0xe442f6450f8722) (w 0x14d61c88f3c8a23 0x227229ec39110c5 0xe446a545478722 0x15561c885548b73))) (q (q (w 0xbba02dc39100b5 0xe4410042ef8722 0x11461c884508403 0x1ca2f6c3911249) (w 0xe4405c40738722 0x8ae1c8822a8173 0x1df20a0c3910281 0x20240c3439187e2)) (q (w 0x19d60c18ba08cdf 0x18ca08ec19d0239 0x3bec7c5419d83a6 0x18d631c86348c67) (w 0x9e218ac3150a35 0x1d5c0c68d85067a 0x1c945518a850f0a 0x18e61e18ab0867b)))))) (q (q (q (q (q (w 0x2c2718f3b02e5 0x1ae480585310836 0x138c35d811089c7 0x4ec38f41118a62) (w 0x1b4e20d843689c7 0x1bf62a982a71e85 0x169421b877b1ae9 0x106c002881f056a)) (q (w 0x10da380c0990222 0x1c0c69a85d916d6 0x106c00280990e02 0x40460788248bb3) (w 0x24c40a8884c8e03 0x20a44e1415191ae 0x185426986388e0b 0x4040a846398bb2))) (q (q (w 0x231a0a8ca7f032a 0x2ee40a888b70072 0x1764088841b0016 0x1d0c31c808900de) (w 0x231a01cc6d3012e 0x54445b8ee9107e 0x1bc04b86390112 0x4442ec836d0da6)) (q (w 0x1a243bd40898e86 0xe41f6808918de 0x158c26986150976 0x2c3a185670aca) (w 0x134c5d2841b0a9e 0xe620d87430c2a 0x18c20d8ccb1b55 0x1a7a044c03900ba)))) (q (q (q (w 0x54601c805d0836 0x159601c825b1e75 0x2fcc3cd861f0819 0x3be449383411c4a) (w 0x235c5b189371272 0x1afc5b7810101f6 0x249c1b183448c73 0x56c09a8ef9112a)) (q (w 0xe40b58aa30e32 0x17641b680890222 0x17843cb87a2868b 0x236c4fc81e50682) (w 0x1b4e4b1894f1296 0x1b4c4a685cb114d 0x5c31c834501f2 0x1fa454287d9031a))) (q (q (w 0x11242b2872518a6 0x56c09a804b0a52 0x2240a885d906da 0xd16088803902d6) (w 0x1eb41dd80171a29 0xa5c53f87090a22 0xbb416582550f76 0x1c943a98d1304b6)) (q (w 0x7944b1863f131a 0x231c45c88cb044a 0x22dc46188b11192 0xb3c18742558a52) (w 0x5441a28254852f 0xdb4088804b0112 0x5940b581350bb2 0x125c61e404b8072))))) (q (q (q (q (w 0x166c43886c90cfa 0xb34464877b0c2e 0x4d42ec836d12c6 0x106c08888b700c6) (w 0x5ac0b288b900ba 0x12c0b28e410072 0x14ac02540638072 0x249c5a6871e8113)) (q (w 0x125c35887011df2 0xdb400584b9024e 0xeb44ee81350bb2 0x207c53f806308ca) (w 0x44402e841b0096 0x22601c816b0112 0x249c49f836f0e3d 0xb0c1b68ef9112a))) (q (q (w 0x56c09a85d90112 0x207c53f806302d6 0xe402e841b0096 0x174c3bd40638222) (w 0x174025846500c6 0x3f7a01cc41b0072 0xe40e080391e6a 0x151c4e2404b9a86)) (q (w 0x112a031c9071362 0x101474c860504a6 0x44614c87148113 0x2a8a0a8cfe91cb1) (w 0xcbc384415b8a7a 0x956194855306ee 0x2802122c245117d 0x2d4c6a642cb8116)))) (q (q (q (w 0x23021a2c09f000a 0x15f44fb88b91fae 0x1c6423f82c104be 0x13c21b7c3191546) (w 0x3c0c4a0894b0daa 0x2a8c23f8fb91366 0x2b8c28c87250f4a 0xdbc18c82c118a6)) (q (w 0x61c04d808b00de 0x140411a821b0d76 0x7d404f86b9000a 0x48a1b7c3450056) (w 0x7d41b783bb839e 0xdbe1a280070056 0xe8e60983a30631 0x2afc4fb8ec10d49))) (q (q (w 0x209c7dc83a30352 0x186c551847f07e2 0xdbc28583bb15a6 0x1acc280821b0502) (w 0x1bc0fa8007000a 0xd1435c809f0136 0x12ea1a2c5310056 0x1b40b9436f9cee)) (q (w 0x3d409a888310f2 0x2a8c23f8195031a 0x6a47e987250f4a 0x2b540c6406d800e) (w 0xeee2298ef1076a 0x250445e81811135 0x39540b983ff0776 0x1c9423f87a500da)))))))) (q (q (q (q (q (q (w 0x1b60c380071546 0xd121a1cb1d0685 0x14c435c86bb00da 0x1b6037809b013e) (w 0xeee0fa88050631 0xdbc2b38d1d1035 0xc6435986bb0a26 0xa241dd84070d72)) (q (w 0xd14036823d0a62 0x1c015808b013e 0x26cc446406d83ea 0x254a144cc130662) (w 0x2f4c14489d111e2 0xb044d582f7035a 0xa3c10d83190a62 0x1cdc09184070522))) (q (q (w 0x7d4036828d000e 0xa440d582328513 0xa340038123080e 0xd160fa806d0e6e) (w 0x1c2c78088210f69 0x2f746e084f5093e 0x1eec3e383ad1e3a 0x1c9401b87f908fe)) (q (w 0x277401e83f11546 0x4642be861b1cc6 0x6b412f86e70aa2 0x26ac17b8187068a) (w 0xa3c18c86bb0a62 0x101c0d281cf0522 0x1c0028df10246 0x1cdc14486b9051a)))) (q (q (q (w 0x136201ec1f500da 0xda144c4810cbe 0x23217bc3f907d6 0x66c55183a308fe) (w 0xe8417b81871b8e 0xa24147821b073e 0x1aec14686b90d66 0x1b401e87370a62)) (q (w 0x1246dc408d83ea 0xb2c09181cf011a 0x1c01e86bb0d72 0x2360fa806d0e6e) (w 0x1a7c5b9860f1751 0xd160d4823285ef 0xa2417b8291011a 0x14c435c828d0d66))) (q (q (w 0x7d4147803d0e6e 0xa2417b8a2700da 0x1acc091828d051e 0x1c01e85310d72) (w 0x2360fa806d0e6e 0x198a144c5670ed9 0x11043078ba907ee 0xd1402442f78b32)) (q (w 0xbdc24683cf006e 0x73c1468291051e 0x3cfc35d86b90596 0x1c091808d0512) (w 0x14c40fa806d0e6e 0x15a41194049807a 0xf404682890092 0xa4439b80070246))))) (q (q (q (q (w 0xf60fa806d051a 0x241c0c5832d08a1 0xd84468888d1362 0x11fc2a98c1311e2) (w 0xa3414880131546 0xf4087811701da 0x1260fa806d0e6e 0x398c818833b068d)) (q (w 0x1bac00a87e90d26 0xd746098fd30dd2 0x23610d857d0aa6 0x11fc3dd84910489) (w 0x1524091caa30e4a 0x1c4ff86e90d62 0x12404682e70d72 0x3b408b811b021e))) (q (q (w 0xf4147828d0522 0x8ce0fa806d0e6e 0x1ae411985670245 0x46c0878049011a) (w 0xa4401e80ed022e 0x1b439b828f051a 0xd74545408d83ea 0x11942a9847b0c1e)) (q (w 0xa44147808d08c6 0xf40248033051a 0xce298806d03ea 0x1f4201ecdc30fe5) (w 0xeac3844049809e 0x3ce420c804a80db 0x2e605c89cc811b 0x632087c1db0f45)))) (q (q (q (w 0xed4261411b826a 0x8ce29987328247 0x1a82122c32705a5 0x110c081428f864e) (w 0x20a42ad81d88207 0xbde221879285cf 0x76645781d91151 0x1182196cb2506d9)) (q (w 0x199c5ca434788f2 0x400440643a38522 0x8a611489d08777 0xdb21e7d03f06d9) (w 0xacc1b643f78126 0x106e14d815a87f3 0x104614587990821 0x1e8a0a3c1470fd1))) (q (q (w 0x2fca00cc0190036 0xdb200dc05300aa 0x8c41b64441855a 0x110e6f9836c8463) (w 0x264223dce1906d9 0x242a248c8e90282 0x2e2c4cc44b98bba 0x130e4ab836c8977)) (q (w 0x233c4e883af12ed 0x1fa2278c9991386 0x1446501892f1f02 0x231c45e870b1181) (w 0x382c1b64565917e 0x145e1c685168b97 0x12ee3db83210975 0x18f22e9c08f0f99)))))) (q (q (q (q (w 0xd9c74042ad855a 0x18e65fa82548bb3 0x2a8c1b68b950a79 0x232424f81708c7b) (w 0x22fc47188c111a2 0x24fc68c895482e3 0xebc49746a19336 0x342c44a46c9926e)) (q (w 0x9f2369ca03125e 0x225236ac1b50366 0x209455747019406 0x1aac0e782b88e0f) (w 0x1efc3708e1d0b66 0x394474842b98c62 0xd741c283871b0a 0x1c1c1f142b98572))) (q (q (w 0x10c40d5884e870f 0x213a1f1c1a90d06 0x20d43418431835a 0x249c1f1867513da) (w 0xf8e3928a850d72 0x55e49e81570b2d 0x18c42c382b30e75 0x53422483870642)) (q (w 0x1ae40ab836d0d72 0x1c941868a9d150a 0x112400a89750d7e 0x2db2159c3e3029a) (w 0xe1e49e89d106ca 0xb1c10289311f81 0x292c2a983bb130e 0x16ce35f8a53157e)))) (q (q (q (w 0x24fc36483310205 0xeec0db82d10c02 0x280c55f8a4b0b66 0x1fc0a6830d002a) (w 0x1afc52989750106 0x294c35c83870306 0xf8c0a682b30d7e 0x26bc2c3407f8a56)) (q (w 0xe1e190892e8567 0x1fc1ddc9990d72 0x2df408c859880ff 0x2ce426b84810752) (w 0xf8e35c807f0c62 0x4941e484d718d9 0x2ce4240898f0a12 0x1fe03f86b907c6))) (q (q (w 0x346444b81a91c55 0x1a843698c9f1b7e 0x1eec35b8187093e 0x1afc3928a9d150a) (w 0x34e203fc07f0d72 0xbd4459832f06c2 0x2b5c63643c98756 0x1fe03f852a87c7)) (q (w 0x17745c789f50d21 0x1a5433386630522 0x2e3c5f486908b67 0x20c4416878513e6) (w 0xd942d9861b0d4a 0xc844cc45b38d2a 0xeea355c92f0d43 0x7f80fe))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(4,98967590600839),(6,810744151738220686),(7,98967590600851),(8,657604719695413264),(10,50031738740758),(12,517972787932028935),(13,58830448975883),(18,1139539362612633714),(20,534855084482477764892679110800),(24,14161666199),(25,129204898619527),(28,14698537099),(29,70730204160225930347069582),(30,8855274911783164182575),(31,7969898747490334834823),(33,1049465170840576134),(35,963884132261617799),(36,262473513392659557448776220687),(37,8670960626971927199878),(43,247610677356250354299502420008),(44,70730241085226080816947315),(45,450385803542257681),(49,41875428258099370294367663538898681874),(50,932347938948333688),(52,34155991682703462462791694),(54,247603725516224686323537100806),(57,117578587760863920896786449),(58,12322888955985366491143),(63,1085494518420553759),(67,102816082419832),(68,60149737269758787654810196241998233606),(70,1058466873409667279),(71,131956093378672),(84,6125911694626787390532569165717521),(85,13577348635934797389872),(86,14315231909132372639788),(87,916151799441142539984130727986),(88,1504317179809054734),(92,20605366676720917908702815054700265506),(101,9335038889131766866060),(105,134702389682331),(109,139100771770541),(110,10183021592041931055122),(111,16107430000),(113,1085497266461548689),(114,7969952806079227412616),(115,12323415951908559994894),(116,9003065067944904376434),(117,1080984319642722416),(123,8486344543255389225080),(129,212942008510136900825406062598),(131,1288055334031802385),(132,131951261278320),(133,4612231017210392829981),(134,14228750536),(135,752164366870962246),(136,1360130521329647633),(140,16980353224),(141,157240564899854),(142,1139539913039618263),(143,8080642294217038151822),(144,9298217479472999424154),(145,463918595677175822),(146,119309226369078),(147,139103053766856),(149,76473450479741193533382771),(150,72846414757473075492151464),(151,819735405792379001),(152,1058465223873781963),(156,9335106470618263584975),(159,8855491060922825105507),(160,282281462117727569246540783638),(161,981870488727281691),(163,50029859618835),(167,12765664863547799822362),(168,517972787999858726),(171,7600878279473294925839),(173,3689565013364829315086),(182,66499000662538279307149450),(184,5111746641952959591896167779786782),(185,8080637785666051260531),(187,85772108505116),(191,16107331696),(192,1288061931101593614),(195,14362820694),(196,1085496717578264783),(197,157232243359766),(198,157232243359758),(199,157232243326990),(200,856757880895007686586643243027),(201,7933045819780329840787),(202,2080555022),(203,14228791503),(204,157240565883023),(206,8670811987840976789619),(208,264949393471234821048244518918),(216,14564384972),(221,91819019944070),(222,94018043199622),(223,98416089710726),(224,124804368777350),(225,111234457600773039487164461),(226,14905419600110310195234),(227,92918531571846),(228,95117554827398),(229,99515601338502),(232,4612203994514123972650),(234,10994750418568285085706),(235,120410617634973),(236,1135039057962623004),(239,255045873156951779398740230154),(240,13208413748962376736809),(241,14942407690241203429452),(244,10846928735012546469894),(245,10847144912192706764806),(247,792729753027199111),(251,16174973137),(253,623994626214575608730402488462),(254,1035927981128999046),(256,15975330753636013957137),(257,7302553858654636807934968194465862),(260,4612231017211802509372),(262,8634058077190903947278),(267,70427898675125208245993606),(270,8634008573885799587975),(273,86871620132894),(276,9298212957725054083127),(277,9774940824157369249809953751065154881345405730826),(278,10994736874783114616842),(279,10994736881380184383498),(280,102815948431406),(281,3357699275819103510550),(283,1058448728514576504),(289,76473450479738993033724019),(290,11289668611578869784594),(291,1053937981860438154),(292,1053944578930204810),(293,72542412077327681185513490),(298,14315236417679198126114),(301,1761394),(302,1139543211574140983),(303,1139531664017686696),(306,963870386419859479),(309,932341339932188702),(321,990912328974688403),(324,1139543212648259765),(325,1787947744971800582),(327,13724936103172250435609),(331,11437499269896189689875),(334,14564294809),(340,139102919475354),(342,8892366574258851537069),(345,927841582420582415),(346,8486434621845811880075),(348,6490997543674864580005452604964979),(349,7505070978810781671668024774901776),(350,579422739617679909790434885779),(353,47832447049754),(356,684626311486234648),(357,1085463728604979335),(361,11289668611578937106450),(362,2312442299146564760276648040136722),(363,8782565635006407006921443971874822),(366,102816485367922),(368,102816619585650),(369,9002857887516289294450),(370,819754100241612915),(371,47152719195987749615919164),(375,2332742054721878788405404268511246),(378,1823976541990764550),(379,1472695771055865862),(381,9335043393282626437235),(383,132505044304014),(387,4126125166683064173642484422404038145540980770),(388,270248416926490650),(390,43433863667738),(394,1085496718316134573),(401,17780452830676257372643791779796344850),(405,4611951758295274070030),(406,8633913987295756763182),(409,13577348635934797389871),(410,4427461800660425834520),(414,265738769448296462),(415,7505387856700126030729720984199195),(416,1841990940500246534),(417,94907429095759373452927002),(418,138550948601904),(419,954876934013198478),(424,277331515939561726011110653986),(435,1824012830304206920),(436,1693472765024043112),(437,1837523629186318408),(438,1425454),(439,72543445333714079042371699),(440,1135033560404377661),(442,540494631138484247),(451,119858982232154),(455,842266599142613106),(456,321),(457,1666451723256750181),(458,1288079526508879883),(459,157239759593498),(460,87419227955248),(462,702627518674624539),(465,1062963870932803631),(467,86871686496284),(468,1139543212648243404),(469,1751918947952836614),(471,37783175096029308653264927),(472,9335156015712393953488),(473,76170997447705630625464474),(475,14429650968),(477,15503933530),(478,12027664488512367419398),(479,12027736552154121953286),(483,8560329705973458714759),(484,6490670684883363956988357170511878),(487,1085481321059459118),(488,72846304045474638944657577),(491,76171219020333936612573384),(496,9298240006267967348906),(497,8634071641874446803142),(498,9731768348),(499,8892141388778314014750),(503,10552357344462036525078),(504,413),(506,8892123369431062618246),(507,113809185431598),(508,132503030603822),(510,1491103),(512,31608697296444705490859237808514012121835503763462),(513,626463856315559594915524763662),(515,131953543487632),(517,70730646931578211273465906),(518,12175256455500821782538),(519,12175328513094859710474),(520,262470491963684835303855570950),(523,9335110967619747274927),(525,4169414546461900922894),(528,995415378242396298),(533,1630361895557636173),(535,8892393622247847968977),(536,102264849514512),(537,2515288693821595278891962281033762),(539,986402131404865678),(543,132505983885488),(544,132503030833198),(545,842268248410013742),(546,626468390119487666072776704115),(547,14942272545964605792262),(549,17531121683048928624328710),(550,1657439569421631536),(551,511805451490984386646572047264783700131874),(552,2028387050589462625693412484128774),(553,1504245711217672206),(554,9335106464570614079602),(556,4612231017210795745367),(559,936862535235256395),(564,896306371617738378730550288463),(566,411077715827796721407849408258558233034758),(570,9335137998014544289907),(571,563013732679770189),(572,116562259992721),(573,1058448728111824942),(574,9335137998014544224463),(575,3547423),(579,96768432128015),(580,98968060395688),(581,76473450479738995181224081),(583,1139542662825287794),(584,569518308734706944349917405206),(588,517967839459205205),(590,4612167953620597448730),(592,8634058125027579355278),(595,12470404365078758055954),(596,11806997157955764715550),(599,120410819158130),(601,120410953375858),(603,120410684416114),(604,911196413060111146336152584222),(605,127247485812818199500480534),(606,1103501769634365555),(607,1139531116342476954),(608,132505916866772),(609,1058448727105191982),(611,886437612163849164542370693178),(615,7600743172038122463310),(617,121510733422799),(619,139104395829363),(620,8707921672962785812686),(622,14942074387581001416719),(624,72846414689911934054695119),(625,270248416054075421),(626,842273747041992855),(627,132505379938511),(629,8855504630003004965036),(630,1302583),(631,1080966727188471920),(632,623992510003987358885954347095),(633,1540279456911474710),(634,103371201042077302919839766),(635,1540278906820018198),(636,64684246675877801239207990),(640,8670951612624236003466),(645,9335137998015014060238),(646,1085495067505189033),(647,14351814606019314769930),(648,981884777949028374),(649,9298240006267967332527),(650,168229171781655),(651,777461105199692869253869215790),(652,916151799441246122774821748752),(653,1085496714558021798),(654,8892393619498666221776),(656,9298240006262598221958),(657,1058448727910498350),(658,1040431580085157911),(661,1892466),(662,8670987648569691291822),(664,1499250),(666,14351832620417824284678),(667,3394610782210705539086),(668,1558296054712582170),(669,1558295504352788506),(670,130869909538296972991258638),(671,9003029042994028437618),(675,17780452833154253255857309269266481170),(678,134704470073458),(681,491568),(682,14942313110800872046621),(683,1099002567986659442),(684,827014676889565655717609332750),(688,62871780058454819286016022),(690,569518312424578215683681878046),(693,1139531116543705242),(694,132506722140336),(695,1139543211574403187),(696,9298240006267967611082),(699,6604650535400697315462),(700,138554908508275),(701,810742502202212376),(703,1139527816330846322),(704,9335137985368885264541),(705,1135028616763613340),(706,810744701695393960),(707,7600878292668978028559),(708,842273747646120104),(709,1080990368232030255),(710,13356005721448724906026),(711,986407629835854027),(712,70730646661362233630933022),(713,856689267750810177992959418397),(715,927820696128839695),(719,15705333875),(720,36574249204354882658844697),(721,15705358563),(722,1859799),(723,15637995687),(724,8892393593657189851303),(729,72845455040332552542552123),(730,65893098771575330949005467),(731,98967590625448),(732,30226060341671993282936863),(739,886437612163975312065207517214),(741,1058470170803527726),(743,8892380109248801398926),(744,72845455409661261185933454),(745,1080984316354281584),(747,124807925784691),(748,35364769950886800243654695),(754,113652235457531251960594505),(756,76473561187229983072297136),(757,1139543212715114672),(758,143617366974359995321851920390),(759,13282196226605859799080),(761,8892371099300633370793),(763,12214255646),(764,76471457997162163891142791),(765,1630431714076123171),(766,11585073224685896048666),(767,131957033337000),(776,6936818041063652671602),(778,14832853192),(785,100066162319390),(789,277331515939561726010775109666),(790,9335043406478376927403),(791,842271545871089778),(793,8633913992795529773191),(794,8670987630975357657242),(796,117270416733627991317667874),(798,72541969292388725611028494),(799,32438948806682),(800,72544293987523164351414387),(801,1080994218401956012),(802,1135037413930541228),(803,711652312128872478),(805,1139531115805499549),(807,11142617126028152455182),(808,1657386792527667271),(809,1657386792527921200),(810,1657386792527724592),(811,1657386792259289136),(812,10201726992),(814,72846525437937515333279914),(822,85769960513584),(823,963874235381686358),(826,981886983817388059),(829,50032745373715),(831,70730646913613845308473515),(832,16443400306),(833,83566574952471),(834,1053957225595887754),(835,76473450479729096623521907),(836,15235440754),(837,15235178610),(838,14161436786),(839,124808731189362),(840,1693419988130267224),(847,132505044336782),(848,14630469687),(849,175929444237359),(850,1711436585663037500),(852,1711436585662906428),(853,14631223386),(854,7261682063566961941832633420562511),(855,68312389427989571186147442),(856,1103499570611110003),(857,15436898419),(858,134704738500723),(862,126458199982195),(863,416),(864,76171182131347190535807111),(866,7505070978810781734718419558088734),(867,347),(868,4746623644122356301449358861582367),(870,37480722140563735369343010),(872,1139540462862499955),(873,856720400357830003531671060511),(874,166029410197518),(875,138550679928953),(876,940939013525403965817992208413),(877,579422437386274564424498511987),(878,65893357062023359596052636),(880,1139543212648005808),(886,986399381619105906),(888,70730646913613844503167147),(889,1058466323318284403),(890,563016481593196636),(891,8633913992795529773095),(892,1058448728514551943),(893,1085497816217395398),(894,100065222729788),(895,1441220607818981405),(896,12214255644),(897,8486466158039661658246),(898,8633639239678524358716),(899,57494912166266088324436146942078345242),(900,14315123789751604543522),(901,4243215057748501389391),(904,15089887040847405711394),(905,3449143),(907,131953610137712),(908,3547451),(909,76473192009125538680750227),(910,1135039612953878729),(911,32989308600346),(914,428),(915,8080516178031825715357),(917,196819494387753),(921,47834259308566),(922,130307833176253),(924,14499591230488700059682),(926,14794739135668052885538),(927,3186983),(928,3186987),(930,1139540462862540915),(932,3318087),(935,270242369075757070),(936,563013732679901244),(937,463901001343385614),(938,6973711529761297465501),(939,3547439),(940,2271877479334687806636249575604240),(941,1139513521807401075),(942,3186995),(947,1053941280395296874),(948,6899902034917157068915),(949,3547447),(950,1139543212648267957),(951,12215091228),(952,32989308665882),(953,846779546028318867),(954,63779392733266),(955,121510196109427),(956,14020088512500852293692),(960,481935193277063182),(961,1012672735236750122826550542370),(962,3547457),(963,3318099),(964,86440373038948906868924445),(966,1085484072120484009),(967,711649014735487006),(970,487322567697236210098364656279447784841295),(974,8670956121173276352647),(975,343),(976,1761439),(977,517972787932479526),(978,3514703),(979,6936818041062712983666),(980,1085494517682487497),(983,8671010148973494280327),(986,711652309981650974),(988,63779392602162),(989,3514711),(990,1139539910891774067),(991,1139543209493766259),(992,9334894770645156020338),(993,1892511),(994,7583793169),(995,3514715),(998,1080944184179867760),(999,1058466323049701515),(1001,70729023460508926341406892),(1002,932332544376094855),(1003,1139543212312625357),(1004,3449191),(1005,111611974123661),(1006,486447589735653418),(1007,287),(1010,7600770207383070752783),(1011,1139540460714754163),(1012,2080587798),(1013,3481963),(1014,76473413581726354863652979),(1015,9298212941231439978587),(1016,837732206746263575),(1019,80273610948728),(1021,986405980031524979),(1022,98967590600871),(1023,517972787932512298),(1024,114857250986236469561704508),(1025,83572682735750),(1026,72844680538322124993282214),(1027,8053899350),(1029,1085488470704095408),(1032,1450044),(1035,1053922586415644778),(1038,93469629595694),(1040,12765561280206010277919),(1041,1085496718383587543),(1042,1288077325875011610),(1044,563016481593065532),(1045,76473450407667105478910067),(1047,9297870661063897899023),(1049,8080637777418975797363),(1050,1288072926217846801),(1051,846820507706404471567714803734),(1052,1067473522573025395),(1053,71032878368520252790259847),(1054,851280397144834163),(1055,463901001410535438),(1060,50583642456090),(1061,12618090908207934595091),(1064,1135020363647705166),(1069,9335137989218182783180),(1079,684627416971264121),(1083,842273747041992818),(1085,579422134970316159343226077299),(1088,1085466478256726191),(1092,6936818044912748806259),(1097,1103481976277581939),(1100,265738768374538254),(1105,1058466322848104590),(1109,1441251945980854319),(1113,117277610963816738579562513),(1114,8486322025807343861928),(1117,120960776306895),(1122,8892393593657189851278),(1126,50029859676174),(1129,1085496717980852429),(1130,927821796849270862),(1132,819735405792378934),(1134,837749804301860922),(1135,70729798241776068778418319),(1137,8633787858466026315806),(1139,7018293144695921463842028973703194),(1141,981883686357368922),(1142,1058466323519627468),(1144,8389091376),(1146,6936818045462168944774),(1148,71031291804385585078034547),(1150,950359589014364275),(1151,1085488470905446604),(1152,138554908549235),(1154,7505070978810781986970028349177906),(1156,1135006073687965820),(1157,911196410293036462894704099358),(1159,14362230870),(1160,1491096),(1161,10551929466763845296145),(1162,1058448728716075162),(1163,1657386792259280913),(1164,1135007165749575709),(1165,842273747645841542),(1166,4612167953620597465117),(1167,8855491084563197567006),(1168,911200040096166688525549699102),(1169,6899902032168378056819),(1172,569514684466311547505743290383),(1174,963870386016215063),(1177,1414162721943052317),(1181,4169319978016350355473),(1185,76171219020333934464827560),(1188,1085497268005109959),(1192,9334894774494520754291),(1196,70730646931632084994351118),(1197,1139531114261725298),(1198,9335115471219240435867),(1199,7600878292671192621082),(1200,50031738830877),(1202,64987621918987124745617555),(1206,131953609637935),(1210,50031738740750),(1215,1139543212648259785),(1222,481918149437284378),(1223,9335106470617928040655),(1227,71031291772857637833588850),(1231,819698566112337951),(1233,10552596076484711604255),(1235,1085487921216741576),(1236,1657386792527724591),(1239,1491089),(1244,1080966175620202557),(1248,9335137989766931775669),(1251,70729761325728686972256298),(1254,517973337956999210),(1255,70730646877534465519370282),(1257,69521277926230652866912298),(1258,122414291183444772698447894),(1259,196819561537571),(1260,1040445325121503367),(1261,113813010628689),(1263,1612416773058781282),(1264,13577871057889954422845),(1266,3383583),(1267,108203325485551235583762470),(1268,8389001245),(1269,7464223873909382567507512227364898),(1271,1058459725644046478),(1272,8634112156672665083962),(1273,3449209),(1275,10552519497145680912398),(1277,13872496542763753201752),(1278,990463861641951598581708652594),(1279,1548336),(1281,1491101),(1282,1085494517279613073),(1283,409870999954382877),(1284,1139543212648112304),(1285,113259899199566),(1286,594245071879327059109264850984),(1287,3481959),(1288,15435874359),(1289,544999334170386520),(1290,15503638614),(1291,57493857411620293063866376159171895322),(1292,544997684231667760),(1293,11142297321521979711530),(1294,29058629680),(1295,981850696645730379),(1296,563012083009683516),(1297,9298001285247925452954),(1300,9335137998015013806219),(1301,76472675612894111827583091),(1302,886437612163939256875883356190),(1303,72846340956976084891861126),(1305,932341891634348167),(1306,13825671246),(1307,1139543212648366288),(1309,1139543212648317130),(1311,1139513522008596634),(1312,963850593868234838),(1313,927840490828922958),(1314,3481935),(1315,24181431311148993462222862),(1316,4612231017210325631005),(1318,707150362641645626),(1324,1139540460647653546),(1328,96768767647759),(1329,3481903),(1332,9298244509318174343337),(1333,1022419930287661190),(1338,927827290380279867),(1339,9335137998015013806255),(1341,932332544376094859),(1342,8633923006042299809964),(1343,14362787926),(1345,3416445),(1346,3514655),(1347,932341340804694166),(1350,6899875013319594303622),(1352,842260551895662682),(1353,277331515939638287204440408098),(1354,842269348257251467),(1356,9335137998013403193519),(1357,5866762749257175728218),(1360,1085489019654225950),(1361,432),(1362,968388282987126926),(1363,510087819961685794521800114310),(1366,121508719665298),(1371,1085463728806281351),(1372,842269349062525062),(1374,71032730812578761746538665),(1375,138550948626493),(1376,1035930179346415677),(1380,8634058098081557733406),(1381,1139543212648104124),(1382,1062978719843836079),(1383,842269899086766219),(1384,932347939015483531),(1388,3481969),(1390,1288061931101593622),(1391,1040445877024571527),(1392,596758434119240261596547211430),(1393,3449203),(1394,4746653365566915461932288912212102),(1395,8634058125027579117706),(1396,7637740263871517638790),(1397,1058448728715944075),(1399,968388282986643591),(1400,8634062630277010899082),(1401,8486484158686758821927),(1405,8486466127797655748697),(1406,1135037413930401964),(1407,4612231017761558331496),(1408,8633918497494601515146),(1409,43433863667734),(1412,6862832853051513225232),(1413,1134993975368638494),(1414,3416435),(1415,70730241089747271422206090),(1417,15704342583),(1419,3288653839),(1425,13651153631026661179442),(1427,657603620183785518),(1428,1245239),(1429,1053944579064004651),(1430,139104597270589),(1431,990912328639144095),(1432,70730204196259672953536647),(1433,8080642292017880490119),(1436,13825917006),(1437,13208332681418425950255),(1440,129207784136843),(1442,129207784038539),(1443,1139543212648317098),(1444,932356185352691847),(1445,1058448728581857422),(1447,1139544862318485724),(1449,1859767),(1451,986406529451647123),(1456,139104060407989),(1457,8634112154473641828406),(1458,103915594293390),(1460,96218677321870),(1463,3416427),(1465,1085481323139809415),(1468,936862535436583047),(1469,481918149437308975),(1472,932341341543014539),(1474,1288059732078313497),(1475,132505916866767),(1476,1139543211574493391),(1478,1058466323049865370),(1480,905332938320978086),(1482,131951059410991),(1485,114363102093451),(1487,1053969871657287846),(1489,927828394523099279),(1492,1085497268005109960),(1494,851282596235452572),(1495,28455182449),(1497,68727060521007),(1498,1914056233065988110),(1499,596756620066319953411897024646),(1507,7583793199),(1510,2028471242300489109506482273075206),(1511,846820508149126327687409426454),(1512,1058466322915647686),(1513,139104597270716),(1514,6715263390866586460175),(1520,8634067138824709456076),(1521,10551929455767118389273),(1526,9298244509318241820880),(1527,134702725243050),(1529,58830449360938),(1530,14315123789751940145186),(1537,3247018808627060531226),(1538,96768432914478),(1540,792726998207307791),(1541,463919145969901590),(1542,96768433111086),(1544,1139545411805708496),(1545,12483493946),(1547,8597218666330316988586),(1548,114363102478471),(1552,8486466158589753508040),(1554,15906570445),(1555,3959816221),(1557,4868357715826667284900997350473759),(1558,13208413754460270772294),(1560,13429788193594314203180),(1563,14905419600110645796898),(1564,534850549461060152197859377286),(1568,68727060520977),(1572,9335151511563212128460),(1574,581900130816564151434351984796),(1577,420),(1579,2332724719933924086383570313297926),(1581,1085496717980688557),(1583,8486488679886492393677),(1584,10551947485560401289245),(1586,15704965226),(1588,986403780672577695),(1590,8634058125577939419334),(1591,9298244509318241714380),(1592,120960977616923),(1593,130306826453197),(1597,104576695564619044209549341),(1604,981886983818403975),(1607,66499000698567076326113426),(1609,792729753094414482),(1611,50180425894264476946820393908281098274),(1615,12765709898993713274909),(1616,309521584070549423607439925273),(1617,102816485294234),(1620,1139543212312363181),(1624,4611951758295274070038),(1625,819754099772031030),(1628,1139544860908806301),(1630,9298240006267967471818),(1633,1049465718582927530),(1635,132505044082827),(1636,1085494515534741673),(1638,86321326653456),(1639,109412029912708484048838735),(1643,1040445877025063113),(1645,1139540462862295197),(1646,132506990485703),(1647,132506990485680),(1648,122106119917489475364913186),(1649,14351810109017361276934),(1652,130305953980587),(1656,13318999609771288756258),(1657,76473192009122789901680778),(1659,936862532618076299),(1663,15089945614031377539106),(1665,792729753027223687),(1667,1288077325875011598),(1670,1085481323140030609),(1672,9298244509318241714379),(1673,26391433527334),(1674,846853145309220564801958363154),(1676,10551947485560669921311),(1679,8670902060383414247575),(1684,8634062628076712550547),(1687,1441220604195102737),(1688,1058449279075868826),(1693,981904030141407378),(1694,8486322025257252274310),(1696,896312544523829383),(1697,120960977551507),(1699,936862535235526815),(1702,71032730812578761746538634),(1704,932341891634348177),(1705,15637995688),(1707,119860794843279),(1708,1040428282691272873),(1709,103366643761299),(1710,15053083657681976754216),(1711,1288079523287638030),(1714,7637758287067730985106),(1718,1139543212312354989),(1719,596757829582484924594895847593),(1720,1135011021960085660),(1721,98416425255046),(1726,71032878246906568029356166),(1727,1135039063399309484),(1729,1058470171944542378),(1730,21475328048),(1731,11031603344631304355874),(1732,1058470171138973835),(1734,29922832695026112912244742),(1739,986404327542382734),(1741,12765664862997775466522),(1742,1053908291220725859),(1743,117657945710678),(1744,9298244509316563935374),(1747,12766061192959392145434),(1750,1049465171377447046),(1751,1035947225669755014),(1753,129207784546474),(1754,927828394320977935),(1755,12322888959833724805134),(1759,12617969311018801094687),(1762,270242368001851406),(1764,1080994218401956011),(1768,1058449279075737739),(1769,846779546095444138),(1772,810742502202261534),(1775,9298244509318241452204),(1779,986399381686542483),(1787,8634062628076712738963),(1790,12483739706),(1793,846820507706706249576388157522),(1794,14905446625006609326090),(1795,9335151511563211866284),(1798,1139543212648169641),(1800,623994626140594960057253593254),(1801,96768768532615),(1802,8892141388779454971934),(1806,1139544862318485692),(1808,824252750724522122),(1811,1058466322915647630),(1815,131957033410728),(1817,76171219020333935337275560),(1819,65893393987035604224016527),(1820,7600878300365559554063),(1821,9298212975317508284491),(1823,1085482419764977679),(1825,128104850071694),(1826,8634058125027780444298),(1827,842273747377578131),(1830,539769060099315557196938428422),(1833,128657693171867),(1834,837756402579759239),(1835,12322780866295170981919),(1836,13208386729564038815782),(1838,50583642456138),(1839,10551929466763308425241),(1843,96768767614991),(1844,9298194954321929101383),(1845,6973693518111499796614),(1847,4746653365566915461945481910894726),(1850,1135033558256984169),(1852,14462490573459618586630),(1854,1085481323139948679),(1855,6752296548333794738314),(1856,222109200908327),(1863,824256600089026695),(1864,98967590600824),(1865,824246153319178382),(1866,9298122849998177460310),(1867,103367400792108542871592982),(1869,1035945026109628550),(1870,64381867629007709475594376),(1871,1139539363417907338),(1872,8043492070650799120522),(1874,7600770212331275804806),(1875,103366643605651),(1877,139104060399804),(1880,124806650757288),(1884,8855473096552094556231),(1886,819723859510845494),(1889,65893947393870761792094364),(1891,1035947225669820618),(1892,500184299868763656465291255862),(1894,14020088508102268911645),(1895,1085463728873414798),(1896,131953073455164),(1897,1139539912234213546),(1899,15235211379),(1900,100949106358957323512569887),(1901,103367622207080622914215958),(1909,2028374673607142817089751238328326),(1910,120410617364555),(1911,8080516174183870578843),(1912,8486430102296889712670),(1914,1139513522210095258),(1918,711654509138894875),(1919,1135037413930401981),(1922,1035926881885814886),(1923,1035927977906790439),(1924,1085495067438088337),(1929,86447494099215538185011214),(1930,932341891634372743),(1931,71031291808897980798419078),(1932,968367938397724810),(1935,12322933991431280402446),(1936,70730204160208885702017159),(1938,120960239345863),(1940,747805852612901954708832616486),(1941,1058470171944280203),(1942,5111736738432645534082884665827462),(1949,1035945575932190859),(1951,1085496717511090311),(1953,12214992912),(1955,1085496716705767594),(1956,1085496717511073962),(1960,8855419025868774957083),(1961,936862535235526801),(1962,1035948325181448397),(1965,9335137998015349260457),(1968,921139219441970303187357696050),(1971,8080525187430506422427),(1972,891425031574052344718489354278),(1973,6288294709540321106910483858055195),(1975,10603651102),(1978,1139543212648169648),(1979,12215107614),(1981,14765654105),(1982,132506722099376),(1983,8043744286519219970071),(1985,842273746773549203),(1989,8633913992795529773222),(1990,6936818032266620067982),(1991,16107044919),(1992,13429788193594314154028),(1993,33067857343278268256500813882572209388418291269666),(1994,1010267275345448851108805279782),(1995,16107618416),(1996,981871590655615111),(1998,8043618185727237677083),(1999,13208332681419566997542),(2001,6973711525362110013470),(2002,9298240005716868702286),(2004,1080950781651591198),(2005,1080962878159519856),(2006,9298244509318241558704),(2007,8855364983772758269967),(2008,12618036865563303231567),(2009,108203104088588605979025455),(2010,1053944575439527979),(2013,7600896314764337471503),(2014,8670956114573656211590),(2015,684613119896707095),(2016,262473513392673069347169959946),(2019,52174349017582079009859655311515041832),(2023,12281905238),(2024,1058470170803527819),(2025,10604445726),(2028,1080950781651681310),(2030,517964540790104090),(2032,100617260548135),(2033,827013467077969007503118884911),(2035,424),(2039,8043618171438351753274),(2041,886401642377635721902182555727),(2048,981871590654828571),(2050,1360149213027319846),(2053,12483747926),(2054,6936818045460759527558),(2055,119856968712247),(2058,1139532216457429020),(2061,842260551895662712),(2062,9335137998015349252265),(2066,747786511497275891038583717902),(2067,72846414743955678869184710),(2069,1085468127255675049),(2070,626468388938715869480406302854),(2071,9335137990317962666160),(2072,14630977626),(2077,856725236946700783730016108570),(2078,109412029908202684592807978),(2080,1085481322938507406),(2083,128653061988458),(2086,138548666663033),(2087,16912679036),(2088,9298194903193631940710),(2090,126454038732902)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568015 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c22207c40f0cf5 0xd7c02782a50a1e 0x16e44ba801506c2 0x272416687710c7e) (w 0x5344d68903127a 0x1fc35c8f968a1f 0x1c3619085868c7f 0x1c340d686830565)) (q (w 0x37f42878975002a 0x1ae459c807f0d72 0x1fe0d68856802b 0x37f200ac0150775) (w 0x346438042b38d72 0x11fc1b186b7030e 0x61a1ddcaa30dfa 0x1bc35b84611b4e))) (q (q (w 0x53439289750f8e 0x18fc15983bb0906 0x1ae435586b9002a 0x16bc32940158a56) (w 0x89464b43bb8b5a 0x17a426a84be8a1f 0x15bc3708a09021a 0x1aa41948a92897f)) (q (w 0x17a63978a830d4a 0xcf231fc291133d 0xbd43a646a99b6a 0x16c432422d845a) (w 0x3a42355c9ad1206 0x1c6428b470da03a 0x27242dc8aa30536 0x16e64d68903127a)))) (q (q (q (w 0x1c3e0f5805304f9 0x276a38ac0850835 0x49c046472180de 0x18c4368412788fa) (w 0x2c0c0d68fbe8e5b 0x1aae0c389770d56 0x22b44e885970655 0x18542b48567140a)) (q (w 0x2a0c3bc86d68657 0x15b41488d850efe 0x15a42b385f1157e 0x15a62a886150ac6) (w 0x97612e876d0e19 0x32c444581a91159 0xcac12e89d1063e 0x1aac08082cd06da))) (q (q (w 0x9760c38953127a 0x395433280cd042d 0x5ec5d681af191e 0x135426f84930a92) (w 0x2d3c3b686eb0b32 0x5ee31884750e5a 0x226414f82a30bd1 0x124c2c3884d031a)) (q (w 0x49449f85990d2a 0x1dbc09d832111ae 0x5ec5018649157e 0x1adc12e85690566) (w 0x1ae40c180150c02 0x25dc2dc895282f7 0x9764d786fc842f 0xb3644a893906c6))))) (q (q (q (q (w 0xb32195c1ad1085 0x37f419082cd9406 0x180435c817b042e 0x1ea44d3417b8a56) (w 0x18542698cd6842f 0x5b435c8a0288eb 0x5ec20c803908ea 0x36fa0bdc183002a)) (q (w 0xd8c18444758f3e 0x3f40c744d58276 0x6cc80288fa8ad3 0x38fc462836c8b73) (w 0x3eec20d45e980de 0x60c4a388db129e 0x6b426a85868d57 0x37f4488876f0302))) (q (q (w 0x280c35c8725150a 0x82449f46d78d72 0xc84114470d8642 0xbac05e85468453) (w 0x24cc56e893111ae 0x1dbc102813b09aa 0x1c945428abf0aa6 0x2442396caa30e32)) (q (w 0x1b5c2b78b89053a 0x1bf2397c6b9002a 0x24e44c783630906 0x120e5018125112a) (w 0x1cde48881a90edd 0x1cbc159848309aa 0x120e0bd86b90dae 0x5b40d784130539)))) (q (q (q (w 0x120c295416d8072 0xeb409d8c028907 0x104c0c3845d0ede 0x1204488829d0a3e) (w 0x2e1c09282b30a12 0x120c0bd871d0c2a 0x280c35c86d7002a 0x1cb449b40158d72)) (q (w 0x5ec24189271406 0x8a47cb42b38d72 0x120c35c80150566 0x273a00ac52b02f6) (w 0xd8c271417b93a6 0xace1ae88108453 0x4d409d90150a95 0xee01d836c88bb))) (q (q (w 0x26d44ce88f30a1d 0x76c7cf81868907 0x1a9226ac3190d76 0x138e7e3867106a2) (w 0xc8a227c44f2015 0x5240a282c703be 0xdb4595898d16f6 0x5164e18903135a)) (q (w 0x25da191c59d0bc9 0x2e1c2cc85970162 0x1e94456857d0356 0xea41ff87250452) (w 0x2d1c26b86130436 0x2fca058c6b30c62 0x3d8419c86071f22 0xd8438887f5102a)))))) (q (q (q (q (q (w 0xea66298ae306be 0x4d40a682a91331 0x125c16882c70a8e 0x240c4d687750cf2) (w 0x181a163cc5315c6 0x3da2110c22104ae 0x5143f18d6d0dee 0xb1c17982210e22)) (q (w 0x1cac1d485530522 0x16743248903135a 0x314c3ec89bb1386 0x2dbc4a989d10162) (w 0x1ca058c0150d7e 0x222c432818701ea 0x6a438481ab0362 0x194c23385e30b32))) (q (q (w 0x1bac30d86370caa 0xd841c688ad0afa 0x26b41ae836306be 0xf9207ac9531206) (w 0x6b47e7888b17c6 0xa9c28b8865127a 0x26b407a8553178e 0x2a141f887f912a6)) (q (w 0x180455187190e4a 0x5c02882f481eb 0xce43f4818d17e6 0x20547b082d10676) (w 0xd7c1b08711038a 0x314c5718725150a 0xffc22e899880a3 0x13342a3833f1042)))) (q (q (q (w 0x3d8414782d10ce6 0x33fc0d688151116 0xb1c15382f310ca 0x26b439580510aa6) (w 0x1c943e389d11206 0x16746298ae30fb2 0x1afc5b780f51386 0x254c4e880b11392)) (q (w 0x100a028c0151376 0x250442784b100f2 0x7dc24684d911ba 0xcc23384810926) (w 0x18c419089270256 0x2c63598b47047e 0x3d645281a91105 0x123466e84630841))) (q (q (w 0x2b2c375828112fe 0x8fe11f86310dc2 0x4d47ba84bf085d 0x18c42a9871f0522) (w 0xd74147cb470436 0x2d1c51d80b1047e 0x2c600a86b30486 0x114417a80710319)) (q (w 0x1d6403980f101de 0x4132077c1c50e12 0x3f02078cabf0352 0x3c4c1148271009e) (w 0xcbc44681a9115e 0x3c42a983290662 0x25540c18725150a 0xa74099423f9362))))) (q (q (q (q (w 0x1804058823e8267 0xa7426040b180a2 0x4d42b785670ad6 0x6a403c883513ee) (w 0x53c1e08186847f 0x4641f189450cea 0xa745c38b890aa2 0x8fc4a084810fae)) (q (w 0x2a140d481ad109e 0x1812121c7250f8e 0x186c2f389cd00ae 0x3e2c0ed85a91cb2) (w 0xba4136894d128e 0x216c5f040578fa6 0xbce2b78567058f 0x90e1ae82431825))) (q (q (w 0xa7c1b68d6d00ad 0xa440d6884f00b6 0x90c2a98dfd1826 0x251c46d894b13e2) (w 0x314c3ec80b100a2 0x15e00a86bf16de 0x7a4365801d1815 0x16741da87a30b86)) (q (w 0x32c01c81ca8487 0x36bc3ed857b204e 0x2e1c0d58ec72056 0x21e4240821d0cfe) (w 0x15f40c387470486 0x21a41db88730e72 0x1f64442887f10da 0x35b413680f518a6)))) (q (q (q (w 0xf047ee81868677 0x4641f1889f0cea 0xa745c38b890aa2 0x8fc44d84810fae) (w 0x6a411fc1ad1086 0x543928a850676 0x21a40d588408677 0xcfc0d4832a867f)) (q (w 0xcec1b6833d00ee 0xc84198832f071a 0xd841af836306ba 0x202c1d089c08677) (w 0xcf62d4863b0afa 0x22842ce82251f25 0x89645388a51122 0x15c058833b00a1))) (q (q (w 0x24cc16885468677 0x221443f886d0276 0xca4551871902ee 0x4ca19fc32f0662) (w 0x16a41fa80ed0c76 0x73c17e870900e6 0x88442186331f16 0x8fc2ce81ad0fa6)) (q (w 0x229c44888a10ede 0xa443928a8501ea 0x29840c040739ada 0x1c9454280730452) (w 0x1e2411440738522 0x1cc1b68293044a 0x1c945428649067e 0xcbc19883290aa6))))))) (q (q (q (q (q (q (w 0x3e2c1c2833c80e7 0xa4400a8d6d0fa6 0xa6466642259406 0x1cc0d5822506da) (w 0x15c19d85530662 0x14400a86bf16de 0xb4403140578162 0x6a4457813b1266)) (q (w 0xca4198832f111a 0x2554551871901e2 0x15e02880b100ae 0x2ac32b82590865) (w 0x177c194832f071a 0x1ce1f887f900c7 0x15c4a788db128e 0x180400a894b00a2))) (q (q (w 0x304c15384308163 0x16c77540f18aa6 0x6b4055884f0c42 0xc84194832f071a) (w 0x251c1f887f91826 0x131c01080f111b6 0x2c44a689f113ce 0x1444a5894f01e2)) (q (w 0x5462987d900ae 0x21b403188828163 0x896198888710fe 0x18a11fc1a91149) (w 0xcee4dc88911142 0x1804112823f0352 0xfc43fc8363047f 0x8a40248180867b)))) (q (q (q (w 0x5da024c725150a 0xa8442080490356 0x221c43f82a70536 0xcfe19783310652) (w 0xcae45482a70655 0x13c00b82d10459 0x24cc0da8271049a 0x2a141148add0302)) (q (w 0x8b655187190e4a 0xcfc11681a90655 0x144300833d0aa6 0xcf6058801500ae) (w 0x1bbc0f186931425 0x7142be861b0c3e 0x220c0bb80ab030e 0x221c1db887f10da))) (q (q (w 0x16c0f4433f910a 0x30b401088430e8e 0x16744f381ad0e72 0x2b0445388911142) (w 0xc8462987d91372 0xcc4197838d067e 0x6a41f887f906ba 0xcc4197838d067e)) (q (w 0xd8c1ae83f10ff2 0x39e219fc36106be 0xa6c39c8c2d0042 0x220c2ce89e70442) (w 0x2214443887f10da 0x76c4f3899c870b 0xdb4143824b0a8e 0x6d410d806f05a2))))) (q (q (q (q (w 0x604499822d131a 0x60c195813b0452 0x314c3ec8725150a 0xcbc1948aa30e32) (w 0xe140d485530522 0xc841948331065e 0x2c419e833f0aa6 0x314c3ec805700a2)) (q (w 0x2c600a86bf16de 0x7a418680a908e5 0x1d1c29a861f07b6 0x1c2405586570f56) (w 0xcbc1c687110e72 0x1d5c1f887f90642 0x272c48389b11546 0xd841af8021138a))) (q (q (w 0x167461689e712aa 0x314c3ec89bd138a 0xa8477540a99396 0xc845e38329065e) (w 0x30b401080a90aa6 0xcf44e2859d13ce 0x26c448389cb1cea 0x314c3ec80b1137a)) (q (w 0x8602b8051002a 0x2b2c5d68ca90711 0x3ba028c97f0512 0x6ac432805b053e) (w 0x22b40d4888b064e 0x254c4788205045a 0x2a1432489ad1206 0x157c1a840578e4a)))) (q (q (q (w 0x154c41486a5065e 0x304c0d48abf112e 0x209c32486cf11b6 0x180402b83290d2a) (w 0x275a054c02107e2 0x3d4332862b0bba 0xcc430d8257086a 0x1a941488205045a)) (q (w 0x2a41b288f11052 0x1f6402b86950652 0x541f88c53104e 0x15e30086490042) (w 0x28bc2d38b911aa5 0x186414085630c2a 0x1064713808d17a2 0x3dec2d9408d8902))) (q (q (w 0x81419380ee8153 0x4ec2fe83348157 0x6a439688ad060a 0x51413680ab1116) (w 0x2a1438c8b6f0442 0x167455186bf040a 0x270c1b288f10e4a 0x26b448189bb12a6)) (q (w 0x192401086cf002a 0x189439e40ab80ae 0xb4c55f875f0d4a 0x304c190832f0352) (w 0x31446d89470d9e 0x209c57183290cf2 0x27c41f88c530eea 0xdaa058c695129a)))))) (q (q (q (q (q (w 0x1c440c385e50932 0x21b444183b70b3a 0x1f641f88819110a 0x23dc31540ef98a6) (w 0x16642ee8368828b 0x1d408141e98cd6 0x226c42181491b6e 0x63405d80f51122)) (q (w 0x1cb42f481950302 0x1e9454280150306 0x124c24084670e4a 0x3bc0a281e90352) (w 0x186c2d7843504ae 0xca419885510d4a 0x209c14882050642 0xfc447888291032))) (q (q (w 0xd9434a86490d9e 0x5402b80ab0162 0x6ac0ec40578042 0x21943678601045a) (w 0x27244a988f11882 0x178432885c280eb 0x1e0c215869b06d6 0x18742ce8a210ea2)) (q (w 0x1fac10280751386 0x2ebc4788ad9141e 0x26ec4a989c906ca 0x402a03ac9ad1206) (w 0x18a40e280ab83c6 0xca46fe832f0c4e 0x253c50985df15fe 0x1a544a388db1296)))) (q (q (q (w 0x71405586908163 0x16bc4db88f30c9a 0x23ec31540ab84ae 0x275c264844e81df) (w 0x2ac07785df13f6 0x1b3c11681d91406 0x81462987d91032 0x95c41484350652)) (q (w 0xd941f888270d4a 0x2ae47880750d2a 0x1dd42f284c51419 0x2ac30e89b70b3a) (w 0xca4352843504ae 0x206441387d9040a 0xfc462988f11052 0x1d405883650d2a))) (q (q (w 0x86010801500ae 0x304a02bc28d06d9 0x278437540758352 0x1d433a40ab86ba) (w 0xc842988f9c8163 0x84058814d1332 0x6b40b689408163 0xcc428488751f62)) (q (w 0x12cc25781870982 0x1d41548567092e 0x252c4a980210306 0x1d600a87250f76) (w 0x253c2b380ab01e1 0x252c1f887f900ea 0x5600a895312aa 0x14c203ac4e708c5))))) (q (q (q (q (w 0x4ec39b80ef8042 0x560588135002a 0x5401087f10fd1 0x11e4552810c8163) (w 0x24f41ba87e881e3 0x3d600a80210a62 0x51644181ad10b9 0xf220a4c3ed1751)) (q (w 0x52451b407180e2 0x6b442641498c62 0x3ec49888d700e2 0x96c0c38265104a) (w 0x1df4542818d002e 0x3bc1f887250fd2 0x2c400a80210306 0x46445d401581ea))) (q (q (w 0x2c610e836c80e3 0xdb207ac3091279 0xddc2a9408b8116 0x12046d081fa829b) (w 0xeac61b82548303 0x60e194807d09ba 0x114c21480550821 0x7ee07f81e99b6e)) (q (w 0x8762d885af0d49 0x1cda110c0ef1bf9 0x8b607782210276 0x1fa419480bd05a9) (w 0x3d418487710e3e 0x814413821d045a 0x8841b288f107e2 0x56010801501de)))) (q (q (q (w 0x64474b80ff0801 0x1e94542870b076a 0x8639287c70f76 0x3be4dd8e971331) (w 0x3d63ab86d50a79 0x7a20c8c0830ad1 0x133c4bb41e98f4a 0x11946a08d3c843b)) (q (w 0x8b61ff87fe8443 0x24e24280930ba1 0x1c4c0ca8e67061d 0xbdc1de424b98a6) (w 0x95608080fd01f2 0x20416782c50341 0x314c3898195061e 0x93417a8e0484af))) (q (q (w 0x6143a9883f00a6 0x24aa143c0f901fa 0x33745e842899856 0x49e23e81270c62) (w 0x2c0b2841f02e5 0x1e740b081bc82cb 0xe4090852d1b06 0x21a436c887c8243)) (q (w 0xb460bb88ac851b 0x19f424b8eed17e5 0x266216acc5315c6 0xbde4a989d10db2) (w 0xdb20f6c1ed06d9 0x8f41b64235846a 0x7d60fa836c847b 0xdb204fc09f06d9)))))))) (q (q (q (q (q (q (q (w 0x26c1b641f983f2 0x29e13680a68137 0xdb2051c26d0145 0x9b412342b18562) (w 0x8ee11d836c848f 0xdb204ac09506d9 0x2641b64285850a 0x286050836c8133)) (q (w 0xdb2140c28106d9 0xabc1b641f183e2 0xaae155836c855f 0xdb213fc27f06d9) (w 0x2d941b6430995a2 0xcf65b4836c8657 0xdb219fccc306d9 0x34f41b643518b9e))) (q (q (w 0xda66a8836c86bf 0x33ca1bac76906d9 0x35641b6438584da 0xea66b6836c8713) (w 0xdb21decdd306d9 0x38541b643c99c22 0xfb6649836c87b7 0xdb21facd4d06d9)) (q (w 0x16141b642e385c6 0x9ae135836c8803 0xdb2201ca8706d9 0x3b3c1b644119cfe) (w 0x10a6764836c883f 0xdb2215ce8f06d9 0x2d241b6442f9c26 0x10ce6a3836c8863)))) (q (q (q (w 0xdb2227cbb706d9 0x2b941b644519c86 0x7be0f7836c88a7 0xdb222ec77306d9) (w 0x2e041b644739dde 0x1236136852c88fb 0xdb224cd02b06d9 0x9b481644b391ea)) (q (w 0x13261368e6a898f 0xdb2266cf2b06d9 0x2a541b644cf9e2e 0x143e723836c89b3) (w 0xdb228bca8d06d9 0x9b4580452d8c22 0x151e60b836c8a6b 0x1622b4c26d0de1))) (q (q (w 0x341b6405984da 0x15ae626836c801b 0xdb22c2cd3106d9 0x18d41b645a7922a) (w 0x16be136871a8b53 0x29f22d9c75506d9 0x2a9c1b645cf84da 0x13be277836c8ba3)) (q (w 0xdb22f4cacd06d9 0xf441b6461194ee 0x18ce6c4836c87a3 0xdb231ac8b506d9) (w 0x9b46fb46379532 0x193655b836c8c77 0xdb2328ccc906d9 0x105c1b6465393b2))))) (q (q (q (q (w 0x19567b3836c882f 0xdb232bcb4b06d9 0x2ccc1b64665900a 0x19c668f836c8cd7) (w 0xdb2339cf1506d9 0x2af41b64675959e 0x1a6e6b2836c8cff 0xdb236bc26d1da1)) (q (w 0x340c1b646d99102 0x17ce2f9836c8ddf 0x1a1a18ac31506d9 0x265c1b6468784da) (w 0xad615a836c8de3 0xdb2289c51306d9 0x28cc1b643b38766 0x1be637c836c8def))) (q (q (w 0xdb2385c75b06d9 0x19741b6412b8256 0x1c6e3d7836c8cbb 0xdb211bc23706d9) (w 0x21c1b640f781ee 0x196032836c810f 0xdb238fc7c106d9 0x9b4327451b8a36)) (q (w 0x1cb655c836c8c9f 0xdb2156c2ad06d9 0x2ba41b6472f8f4e 0x1ce67c5836c8e6f) (w 0xdb239dcd7d06d9 0x9b431e450d8a1a 0xb2e165836c8c7b 0xae2019c03306d9)))) (q (q (q (w 0x24c1b6426d84da 0x92e125836c8127 0xdb215ccf5306d9 0x8841b6408d811a) (w 0xa36146888c8443 0x52624081490865 0xc8400a84ed119d 0xa9c0d2886486db)) (q (w 0x16c42d5867889db 0x1b042b8804a8b63 0x2ecc468404b8832 0x197c21845719196) (w 0x484713844f0c26 0x24a090c0a10832 0x127c72e409387f2 0x5844514431928a))) (q (q (w 0x10644768216889f 0x1a1a10bc6b70de6 0x100a360c481034a 0x4fc4db416182c2) (w 0x1d0e00a8b0a827f 0x68439e82cf13f9 0x1d1e48b88408e7b 0x27aa2dcc1b50b71)) (q (w 0xfc418d83770ff2 0x1d46190829b178e 0x17ba3aac1ad1651 0xc844e845ef99e2) (w 0x1d6e25785488eb3 0x2c9a3b1c53107f9 0x28401c841102c2 0xa94175804882c3)))))) (q (q (q (q (q (w 0x8a42a98771049a 0x249c300813b06c6 0x280c44a89391262 0x1261b685f706da) (w 0x3bf4114c1a91fa5 0xffc20c88c11b36 0xcc35d81870e06 0x5439287c71172)) (q (w 0x309c11f42a58092 0xfdc7d484a911e2 0xfc43c287f9054a 0x5446788b91546) (w 0x40c2152c0490a62 0x61c38183ff1b36 0x58439287c70d76 0x68c20181350066))) (q (q (w 0x12415280a10ce2 0x17da024c0490a62 0xea152c36d002a 0x3f4a01dc32d0072) (w 0x3f641b1832d874e 0x76c1d6803b07ee 0x16743ec8e590b86 0x231c4658c530bbe)) (q (w 0x5446788b91192 0x1aec152403b8092 0x104618b881c874f 0x114c79d80670806) (w 0x2c40b083a70e06 0x124152803b0142 0x1267378ae68077 0xee152803b0a61)))) (q (q (q (w 0xee01d86b90549 0x160a095c4810255 0x2a847e9808d0352 0xcc09588d10152) (w 0x5446788b90902 0x23635982a50076 0xffc302861b1291 0x4ae240869f08c6)) (q (w 0x2e242b380cb02d9 0xce436185908197 0xa4430d8d85139a 0xeb47be86630b86) (w 0x37640659027025a 0x1f5c03582490932 0x1df424088cf0752 0x314c3ec88b907e2))) (q (q (w 0x4ac135809907ee 0x231c2ce86bf16de 0xec152808d1192 0x1544054406b802a) (w 0x1ac46883651052 0x5446788b90902 0xec0a4806b8076 0x331c2088cf6811b)) (q (w 0x120434f87d7084a 0xec04680b102c2 0x23603580a1054a 0x3cb204cc1210075) (w 0x1a7c21984150d76 0x100c04c84810066 0x1acc152803b0ce2 0x604046806b0142))))) (q (q (q (q (w 0x1ac050803b011a 0xa9435c82a50a62 0x1ae039896c8077 0x123401c844f0381) (w 0x309c19640738076 0x5446588b90536 0x309c0bb408d8076 0x68c0d28c13172a)) (q (w 0x266046803b033e 0x254c4e4829b0731 0x236046803b0132 0x8a204ccfe12009) (w 0x6b442240a1802a 0x361443580a98532 0x28444783630662 0x1df445c88cf0076))) (q (q (w 0xff4058c01507e2 0x61c7f784308197 0x1a7c35d819f07fe 0xa641a28c128243) (w 0x255424681211612 0x112429886c10d66 0x32c04680150076 0x160c26041218162)) (q (w 0x1aec1ea8daf0742 0x14c4231819f0d82 0x23401d80730902 0xa32039c0b10196) (w 0x1f1c0cf81a30662 0x1b0438c88270e4a 0x48429886b3091a 0x32c0468aa307e2)))) (q (q (q (w 0x27420a4c03b0162 0x1b040a488651a5e 0x48403980910a62 0x23401d83f10efa) (w 0x14c2039c0b10196 0x2534065812b13e2 0x68c6094121811a 0x33da0b0c0b10293)) (q (w 0x2e2474f84f501da 0x1aec0c38daf170e 0x118c29881a3075a 0x23424081810d3e) (w 0x32c03987250f76 0xa6413c416d8162 0x4092114cfb510ca 0x24411483310346))) (q (q (w 0x1d5c0b0816d00de 0xec03980b11546 0x67c79f8c888077 0xec06581170faa) (w 0x482039c08d0162 0x1afc5b780b1013a 0x232048c03b00e6 0x1ad460841218902)) (q (w 0xd7437489c102c3 0x2ea472980350686 0x14c40908c1908c6 0x45c3ea81351cfa) (w 0xec04680b1013a 0x32c0398aa30e32 0x27403981810122 0xee01d808d0162))))))) (q (q (q (q (q (q (w 0xee01d86b90195 0x280c44a8363178d 0x23601c85d280e7 0x1182048c35d0e9d) (w 0x1cc49c409d9a22 0x249a039c36d124e 0x350a058c36d059a 0x8d41ff861309d6)) (q (w 0xa4458b8c0d0246 0x18c2a940cb83b6 0x171c37980cb11e2 0x13343c786bb030e) (w 0x233c35986010066 0x232c45e88c31162 0x22e446383f10ff2 0x2c47f38a0f002a))) (q (q (w 0x3fcc80540cb8076 0x233c45e80cb1192 0x283c00a88cb118e 0x32e01d80b11fce) (w 0x61c2b281ad0f69 0x211405880cb0d76 0x22f446785df122e 0xec46383f10ff2)) (q (w 0x1d1a058c0151196 0x19b2065c5df0662 0x32c51a412189da 0x4840d190550346) (w 0x5241f887f9033e 0x2c40d2803b0162 0x25a410e88368197 0x3bc57d8bce8243)))) (q (q (q (w 0x3be27a8121076a 0x2c606580df0161 0xa9c2a9819f14e9 0x24b2065c03b10a6) (w 0x4ec0a0895f035a 0x24ac12d8895030e 0x249c46b88b71406 0x14c4294803b06da)) (q (w 0x14c449a40df8162 0x37e058836d01be 0x213412d81ad09f1 0x3e7444a83631276) (w 0x24e4501892b125e 0xec1b68927116e 0x14c206fc0df0162 0x2c43b180df0162))) (q (q (w 0x2aa039c0730163 0x3f9c2b38bc715b2 0x231c45c88cb0ae2 0x2ae0588015119e) (w 0x37e01d86ab1171 0x37c01d8b950d51 0x29d45e341218162 0x6ac800803d061a)) (q (w 0x2ac01d80df0242 0x16fc78f403d8162 0x36d4422890b0c9e 0x2f1c1b1888f0356) (w 0x231c45e88cb0536 0x298c52280df007a 0x2c401d8fe715b2 0x1ca055c1a5007b))))) (q (q (q (q (w 0x32c0a440df8d76 0x3fcc19d40cb807a 0x120a090c19f115a 0x32c09089bb047e) (w 0xfc43fc88f106da 0xbc47f38a0f14c6 0xd8c06f818706c2 0x5240588b950dae)) (q (w 0x67c4dc40cb807a 0xf405586d70196 0xf603985310162 0x541b688b70d72) (w 0xd8c0d286fc80e7 0x249c49c8a03112a 0xf403986b906da 0x36d40348844807b))) (q (q (w 0x90c8054069917a 0x22f445c828f1192 0xcbc7f38a0f118e 0x6b442288b30e7e) (w 0x233c01e836d116e 0x22c41f8877d1186 0x1acc00a803b1fa6 0x18ac191836a80e7)) (q (w 0x42c352855f0aba 0x192403988d10e86 0x283c35f8a83118e 0x1c4462989f31fce) (w 0x3f4c0d68845053e 0x22c41948553007a 0x22e41b1832f1186 0x22dc2988015119e)))) (q (q (q (w 0x223c35c801506da 0xdb400a88b70142 0xd8c054855280e7 0x223c7e980151172) (w 0x5600a80730142 0x52039c3290d99 0x67c00a40a1834a 0x1442b78be08153)) (q (w 0x170a055c03d0076 0xed42ce8fb10d96 0x125c1988a351106 0x1440558187208e) (w 0xec2b386b90d76 0xf40d18911033e 0x1eec7f38a0f002a 0x90c31540ab8e4a))) (q (q (w 0x42c39f86a50abe 0x61c459829f0d2a 0x21b443c8841111a 0x5dc35d887f1106) (w 0xca419783311826 0x2ac55f85530d72 0x3f9c3be8827141e 0x192401d836d07e2)) (q (w 0x68c488819f0142 0xb22058c015007a 0x2ac55f85530662 0x68c05880a90142) (w 0x43c39c40ab802a 0xf402883a91386 0x11ac6db40519376 0x66c26a806f09c6)))))) (q (q (q (q (q (w 0x1fdc54d82c10226 0x180401981651f8e 0x26b4294803d0c92 0x209c01d89771206) (w 0x2a8c38c895307e2 0x61c7f38a0f148a 0x2c5c2378db68163 0x270c2ce87a30406)) (q (w 0x1f8c02889d10162 0x26ec3888187076a 0xa8c14f83270d76 0x1ae45228a0f0522) (w 0x26b43248fe7184e 0x219401d89771206 0x22b41b1888b0142 0xf40d18911033e))) (q (q (w 0x1460558953002a 0x14405482990cd9 0x284055895310ca 0x68c1468c1280a3) (w 0x1c6401d850b0662 0x1f1c05486b31546 0x1441f888270e4a 0x52055c015007a)) (q (w 0xec50540b18346 0x5dc2c9887c8197 0x304c35d81870662 0x2c406580ab208e) (w 0xff405487250f8e 0xff435c8051002a 0x11bc2aa40ab802a 0x7144e1820d05de)))) (q (q (q (w 0xa44102850b1812 0x309c17b821b049a 0x1c643e385fd12c2 0x1c940a188ad104e) (w 0x26ec05483f11546 0x26b44a9803d0d66 0x266401d89771206 0x284055886500a2)) (q (w 0x5600a83fd0d72 0x26f44e28e690f45 0xa9400a85308077 0x1e3a01ec337002b) (w 0x14600a89230236 0x1bb42e5809f0381 0x8f415a84190442 0x172c3598531002a))) (q (q (w 0x1b42050c0150832 0x19ac23286410a82 0x6f435383cb013e 0xd340b48e070fda) (w 0x2a600a823b0462 0x2ae4dd81d113a1 0x23f457840b19392 0x54651835b06ea)) (q (w 0x26dc11681728197 0x234206fc01501d6 0x16744de40eb83a2 0x43e16c80148217) (w 0x5208dc2db0029 0xdf400a412185ba 0x5061bd80148277 0x520a1c2390029))))) (q (q (q (q (w 0x8f400a41498482 0x5de317801482db 0x520b5c16b0029 0x57400a416982d2) (w 0x59e0b3801482bb 0x520b1c1630029 0xd2c00a4187869e 0x5660ac80148407)) (q (w 0x520a9c1530029 0x55400a415f82be 0x8361a9801482ab 0x5210ec3570029) (w 0xd5400a422986b2 0x8d61c18014845b 0x8ba11cc35b0029 0xf4169422f807a))) (q (q (w 0x8fe1708014847b 0x52118c2310029 0xb7c00a423b8476 0x90e1a480148483) (w 0x52124c3810029 0xd3400a424d86fe 0xa3e01e8a4c851b 0x5214fca910029)) (q (w 0x237c00a42a38612 0xb265f78014854b 0x52166c38f0029 0x356c00a42d399b6) (w 0xb6e1ba801485b3 0x112a16ec3850029 0xef400a42df807a 0xbde1e4801485c3)))) (q (q (q (w 0x52184c3f50029 0xb8c00a43238f7a 0xc9e01e851485c7 0x5219bc5230029) (w 0x162400a43398886 0xd0e3e780148677 0x521a2c4290029 0x379c00a43499d86)) (q (w 0xd3601e8f288697 0x521a7cef50029 0x11cc00a435388ba 0xd5e01e8e4c86ab) (w 0x521accfa30029 0x12cc00a435b9066 0xd8e263801486c3 0x521b2c4cf0029))) (q (q (w 0x403400a436b89b2 0xdd6287801486db 0x521bdd01b0029 0x145c00a437d94d6) (w 0xe06296801486ff 0x521c1ca230029 0x3f4400a43858a6a 0xe6643b8014871f)) (q (w 0x521d3c6dd0029 0x15ac00a43a99112 0xf262c28014877b 0x521facaeb0029) (w 0x2cbc00a44038b4e 0x10a62d480148823 0x52218cd290029 0x1c9c00a443389ca))))))))) (q (q (q (q (q (q (q (q (w 0x112e2d780148887 0x52227ca590029 0x173c00a445d8b66 0x120e2e8801488e7) (w 0x52246c4ef0029 0x184400a44a98bd2 0x131e31b80148967 0x5223dc47b0029)) (q (w 0x3a9c00a44cf8c76 0x136647c801489ab 0x5220bc4170029 0x374400a44e38c82) (w 0xa0e141801489cb 0x52275cc690029 0x195c00a44ed8caa 0x13e6332801489df))) (q (q (w 0x52287cf8d0029 0x172c00a45159246 0x148e62d80148a2f 0x52296c6af0029) (w 0x254400a45359f06 0x157633a80148aab 0x5206dc0db0029 0x38dc00a455f8cfe)) (q (w 0x15ae65c80148acb 0x522b8c6f10029 0xf42f642b5856a 0x144e28980148b0b) (w 0x521d9c3b30029 0x1be400a4047808e 0x164e38580148b13 0x522d3c71b0029)))) (q (q (q (w 0x3dc00a4237846e 0x16a6651801481ef 0x8aa043c0870029 0x19400a422b807a) (w 0x16be38f801480cb 0x7522d9c72d0029 0xab400a41d5807a 0x16fe3978014855b)) (q (w 0x520ebc1d70029 0x2d5c00a45c79236 0x173e39d80148b97 0x522e8c64b0029) (w 0xf416b44c38986 0x174e514801485af 0x522f4c5f90029 0xf4044419d833a))) (q (q (w 0x5651f80148113 0xa1a122c03d0489 0x15cc316403d807a 0x32143c2350ba2) (w 0x1f144264573867a 0x2d8c33e45d19272 0x17b607c80bd017e 0x16a419cc3390ae5)) (q (w 0x5dc25b852c8bef 0x16344e844b78b66 0xabc377452d9386 0x17e635d80468b1b) (w 0x19ca2fec6bb117d 0x40bc2a546118562 0x15bc2db84230562 0x108e11d816d0276))))) (q (q (q (q (w 0x2d8c49f8ebd0ced 0x3ddc2cb818c8c27 0x432316c3f90642 0x27c2738b7318be) (w 0x12bc2a685568c5f 0x96c308862f0012 0x18be6ce89ba8c23 0x8e41ae881109d9)) (q (w 0x115c28644ed841a 0x3c2b9854f0a8e 0x16a411c80d70db2 0x115e15685150196) (w 0x143615883211965 0xc62159c2b306a9 0x18ee4a1863783da 0x2d2320c35d0419))) (q (q (w 0xd1c0788479087a 0xfdc78c80411d3a 0x3e5c1d386fd1222 0x8b400a834f06ba) (w 0x1fb2020c23105b6 0x3c612180b58236 0xd1e04f8f210ded 0x1c5a21ec8931c0d)) (q (w 0x74449f44798e1a 0xd7410e464b926a 0x6fc04f83388c9f 0xce616685a90472) (w 0x14b44bb8a1f1385 0x96c412890e8cab 0x24aa32bc8cb1272 0x199649a892f207a)))) (q (q (q (w 0x26dc4ca903d12e5 0x19b65a083088cd7 0x19c616c843d0419 0x19d64b486ad1329) (w 0x17422d2c5a50a25 0x3dfa2e8c1950202 0x1c943f487c71b36 0xb6c184467f94fe)) (q (w 0x16241be43098cda 0x19ec044437d9d42 0x1a7e7d289ce8113 0x63c09a806f0985) (w 0x12444b4418b8316 0x15cc6ab8e0c8923 0x18c4263844f1d62 0xc22263c16d168e))) (q (q (w 0x2dcc2c043098d66 0x8d42d7857f013e 0xab42a38dde8aff 0x38ec2ce80888b03) (w 0x3f9c3f589bd138a 0x226551847f072a 0x167404e89df08c5 0x3c12483528b5f)) (q (w 0x45c04d819a86a7 0x50412685b68d53 0x65446844438886 0x3b426a835d1052) (w 0x118c283806f010e 0x154426986150782 0x172c14182a90b1e 0x163e2d986bd096a)))))) (q (q (q (q (q (w 0xd742e5c3f70df9 0x16a41d4835f011e 0x2842c784570a2a 0x1af41e5811e811f) (w 0x152222bc09f0552 0xf2c231811f09a6 0x1ffc82880de89a7 0x1fac2698c650c12)) (q (w 0xffc22b81811fce 0x27c28a84370436 0x23e050808f000e 0x37e0b68b0f0b65) (w 0x158c6bf82af0f19 0xa0c00780a50552 0x36cc2548429096a 0x32c28a85a90986))) (q (q (w 0x1acc35e82db01be 0x28ac2a540cb811e 0x2c8c08540df8ace 0xd7411682c105aa) (w 0x86c63280b108f2 0x2b8c24b84ab01be 0x5b443d8af118a6 0x1c04782db0a2a)) (q (w 0x9fc01b410b8196 0x2fb466f83fb0502 0x7dc26086150c8a 0x140c27d84ff0216) (w 0x2bc425580df0462 0x145416d816d10f6 0xde04780cb000e 0x23e0cb8b790219)))) (q (q (q (w 0x23a065c5630eb5 0x96c25b8f55013e 0xe405083390b46 0x1a2426640cb8196) (w 0x1a3c0eb40df8686 0x98c36c83b30a26 0x37c2b8802d181a 0x100c1e485a912b6)) (q (w 0x12da016c16d0986 0x17447bb40df8476 0x37c34682388217 0x7de01b802d0b46) (w 0x153c141c0610bed 0xb3411c81bf03ee 0xdc01685a301be 0x152c342859883ef))) (q (q (w 0x10bc01f8910859b 0x1c943dd8e030a12 0x1854556881114fe 0x1eec7018509059a) (w 0x1c116835d0e4a 0xb40028af1092e 0x7dc065825b14fe 0x14578868d006e)) (q (w 0xdc065802d03ee 0x166409886bc805b 0x151c7be40378dc6 0xdc28986d9007f) (w 0x186425485a91aae 0xc2426184030792 0x362065c6b302da 0x312437584df0486))))) (q (q (q (q (w 0x13f445d83a509c6 0x128408c84ff0a0a 0x1020fbc23b1c8a 0x32c35e81f70502) (w 0x90c3f64041805a 0x32c078804083ef 0x462020c231005a 0x135c47f8c6d0782)) (q (w 0xf2c25042d58902 0xb5402085b3013e 0x10601680cb0d7a 0x8b41a1c35d04b9) (w 0x3c60bf80f1074b 0x12b448883d30325 0x16dc158878d0742 0x3c435e84d7069e))) (q (q (w 0xfee06582310b66 0x10a62838e9b0f19 0x35c6b985b70db2 0x1af40d883fb0236) (w 0x32c2d980f109ae 0x3e5a078c23b0462 0x20f421e43a5874a 0x357c1c343a5874a)) (q (w 0x3ddc03780870ede 0xd3c00a85b70c9a 0x563928a850462 0x1b9c30d817b18c9) (w 0xe9400a883d1126 0x32c02080f1000e 0x56118821b005a 0x10646380eb1191)))) (q (q (q (w 0x26444cd81d11325 0x192c19080b081d7 0xe1e10d80f198ca 0x5fa1d2c06f1199) (w 0x5410d85b301e2 0x13d2078c02d0196 0x24fa1fdca7f04ca 0x3ddc05883210da6)) (q (w 0x12841e58a7f18ca 0x1c943e380f1013e 0x5410d802d0196 0x2bf42708c24885f) (w 0xa0417b86671b5a 0x604813809f050a 0xb4065842f0902 0x414217bc0150462))) (q (q (w 0x84402b442fa07a 0x15e2108cddf1286 0xd7408d830312ca 0x154c2db8f1901c2) (w 0x8c414882b11222 0x26bc5d140e18476 0x244c33244578422 0x29fc7bb8b391e86)) (q (w 0x115c1fc80e118ca 0x8c410d85b301e2 0x1fac3928a85002a 0xb406582f71fce) (w 0x3ae075899481c3 0x31940bd842f0cd5 0x1fac10d869f01d6 0x2302078c0cb1fce))))))) (q (q (q (q (q (q (w 0x231c46488bd207a 0x27a481e899a885f 0x6a459c876f06e2 0x1fac488855318ca) (w 0x280c1c144579fce 0xa444a181cf05ca 0x38400380f108ae 0x86c118801505ee)) (q (w 0x5fa00ac02d0196 0x145410e80e18686 0xb5421440f1802a 0x35c06783530db2) (w 0x8e435e81b1000e 0x32c26b85150b52 0x2e1c19081248363 0xbde240812d17da))) (q (q (w 0x280c44a85871199 0xbdc3118321125e 0x6c42c083f90562 0x32c00a80f701e2) (w 0x191c45b4015805a 0x9940378087032a 0x5b412d83470092 0xd144e340cb8476)) (q (w 0xd74037810a81e3 0x32c2df8049035a 0x5b411d802d068e 0x32e00a825b14fe) (w 0x10ec375835d1439 0x124230808f0232 0x32c14882811c8a 0x123c11d802d1546)))) (q (q (q (w 0x5412d816d004a 0x16fc07085b28197 0xbde090834e8363 0x341c7bf8a030511) (w 0x29fc0378289832a 0x2a1412d81ef0b1a 0x2a1414441ef8e4a 0x7ba144ca7f0e4a)) (q (w 0xb40b681b10196 0x8c400a82f70b6e 0x7be19085968363 0xabc12d82890b0e) (w 0x5b40168f770362 0x5417b85b70196 0xfdc08540cb8462 0x29fc02481b180de))) (q (q (w 0x542df835d04b6 0xa26016816d0476 0x345429983210a59 0x6cc06183410f62) (w 0x341c16b8733009a 0x2a145518101104a 0x3f9c3f587250f76 0x24fc1bc8d84809b)) (q (w 0x3e5a1a1ca03112a 0xd0c7bb804d809a 0xa441d683cb14fe 0x4c04f83470942) (w 0x8ec10d80150512 0xb406583f10efa 0x64459c428982da 0x15a0c8c10105ae))))) (q (q (q (q (w 0x341c0c8806f03b6 0x24bc078893e85af 0xd1600a825a81e3 0x2a8c3928a8505ad) (w 0xd147cb80f114fe 0x109c065821b002a 0x8ec0b6802d0512 0x230448f87dc81e3)) (q (w 0xd1646488d1117a 0x33821a3c9ff0b7d 0x111c18e8d850636 0xeec24881b31cd2) (w 0x4044128191009a 0x4c12d8a7f1f2e 0x3c41488343068e 0x1fe45428289068a))) (q (q (w 0xfc43928aa30efa 0x86c00a802d0196 0x6b42c3404d82da 0x22542888d5f04ca) (w 0x2a1416b892f1406 0x32e53f87251546 0x35bc7bb82b104b6 0xb417b85b70562)) (q (w 0x13412d823102da 0x4f438040f1802a 0x6540c68d071efe 0x6463928a8514fe) (w 0x231c45e8ac90245 0x8446b7806f0322 0xe02144ca7f1286 0xa2414882b113fe)))) (q (q (q (w 0x8c4026825b01e2 0x13600a802d02da 0x1a2c2af8b450671 0x8e42d482490912) (w 0x144a078c4c3043a 0x8e401680f10d16 0xce2078c015009a 0x3d4432b42d7856a)) (q (w 0xd7411a8f7704ba 0x24aa17bc725150a 0x24dc44a893f18f6 0xc8419cc92f1406) (w 0x1c943e382d7068f 0xb407882f71eee 0x54026821d01ee 0x32c4ac88bc81e3))) (q (q (w 0x1bc2af866908ce 0x18d412d868b0a8e 0xb5c07886d90bee 0x5402685a90472) (w 0x20e42714015805a 0x5b42b386eb0152 0x192c49c402d851a 0x47c283404d926e)) (q (w 0x1a0c53f851f0796 0x2a143f480ed104a 0x10446540a98e4a 0xb402680a90083) (w 0x4d40b485b3013e 0xb60b6821b002a 0x2b9c72284fd00e1 0x3dda038c23b02da)))))) (q (q (q (q (q (w 0x3c603780cb831a 0x1fb435386bd00e2 0xa3411881351c0e 0x5b43928a85002a) (w 0xe1c7c7402d805a 0xb410d816d009a 0x1c604f8aee805b 0x2e1c140843f07ad)) (q (w 0x409c27081810782 0x1c42d9816905aa 0x5b401684810d7a 0xc94317402d802a) (w 0x49428f8677076e 0x20e46398c25092e 0x381c375869309c6 0x3de6298ae30ace))) (q (q (w 0x218442f81d110b9 0x1a0c08fc1ad105e 0x2a140c687e9106a 0x13434f80410e4a) (w 0x18b41a140f781ee 0x63403782110522 0x1c9454283f10efa 0xb14204806c83a3)) (q (w 0x2fcc0f08625018a 0x238c4e687750cf2 0x23244688b0b117a 0x230c46388b7119e) (w 0x1af417981d11162 0x5a42d9801301ee 0xa34118821b026a 0x2b8c7f38a0f002a)))) (q (q (q (w 0x1b60b6802d18a6 0x24da0f0c0d50979 0x73c01442c58cca 0x1fb40d6830103c2) (w 0x47a014c51f1c0e 0x634014869f106a 0x1f1c542870714fe 0xb1434180ed0e4a)) (q (w 0x1fac21781350fd2 0x18b42b640299fce 0x64c02183d30742 0x3e640b784d701aa) (w 0x1a0c01481a903a2 0x1c1c3f48a7f058a 0x1f1c3f5806d085e 0xb43928fe7150a))) (q (q (w 0x5b4118823b051a 0xa600a81350436 0x11ec7de802b0a0d 0x2cc24a82bf07d2) (w 0x12cc35e811d0b32 0x99c6d986190142 0x1662015c6b30952 0x197432f86bd1046)) (q (w 0x15042a1802b0a26 0x1acc30c84a906aa 0x634135402b82d2 0x24e2016c57300de) (w 0xc840ab404384ba 0x1c94542818d0fd2 0x2a1401680431eee 0x540b481350e4a))))) (q (q (q (q (w 0x1af447f82c6805b 0xd7409d802d09ae 0x164c2b382fb041a 0x54014802b02d2) (w 0x24dc4f38938805b 0x207405481db126a 0x2a140c6806f06be 0x1b67f38a0f0e4a)) (q (w 0x231c46585df1241 0x1b61f887f900da 0x604286809f0395 0xd54148806d055a) (w 0x5a40b5813500ca 0xb400a80290056 0x1a0c0d681ee80db 0x82449c40b3831a))) (q (q (w 0x47649e8937127e 0x37208fc35d0166 0x4740bc8175170a 0xb7c391824f04a2) (w 0x3dc0da804f0756 0x47c1d481d305d2 0x6343f485ed002e 0x2a141f88729026a)) (q (w 0x1b46298ae30e4a 0xb40ec80290056 0x3767bb801502ba 0x37415681d11eed) (w 0x4d4015802d00da 0xafa015c029002a 0xcf42778f990356 0x15f41de402d8b9e)))) (q (q (q (w 0xb46ab80370b32 0x144c2c986bd0262 0xb635984a90c32 0x5f422d8ea10a0d) (w 0x208c0c4835f0eee 0x120432e86bd00e2 0x1acc30c84a9005a 0x2cc41af402d856a)) (q (w 0x2a1435e80f1056a 0xd440e40378e4a 0xd615a835f15ce 0x5409a802d006d) (w 0x10a016c02b0052 0x6340ab835d0642 0x3ddc3928a850fd2 0x5409a85930ce2))) (q (q (w 0xac01683090052 0xce405987e8806f 0x1f1c5428015026a 0xac01683090e4a) (w 0x3e6201bcf77006e 0xac434181fd0352 0x107c40e8c050b0e 0x4d43f4818d00de)) (q (w 0x120a036c725150a 0x2d847cc849307b6 0x154435e82d30a3a 0x1c943e388c12076) (w 0x2b24302861b026a 0x1fac46388e3117a 0x1c618488c91fce 0x5c428e84670f01)))))))) (q (q (q (q (q (q (w 0x94c115804f00e2 0x10d424d84a50c36 0x238c29d86050aa2 0x2304564842f2076) (w 0x230c46388c9117a 0x1f1c3f5803700da 0xb418487251fce 0x5409a80290056)) (q (w 0x84c1078c0c8053 0x9242e585728057 0xb60b6835d0276 0x5bc069857d0ad5) (w 0x3e5c01682d9041a 0x5b405082b5002a 0x105414e80e4805b 0x994013883b001a))) (q (q (w 0xcf411083370656 0x63403785a50b9e 0xdf40b681350316 0xad400a802d0a26) (w 0x101c1c5400d8142 0x363ef800c806f 0xa4006868b0419 0x188c016851302da)) (q (w 0x112006c16d00ca 0xa740998b870b06 0xbf47cc8ea1035e 0xac4090820d0282) (w 0x3d1c049803f0a1a 0x19400682ad098e 0xa400a816d0142 0x3724375400d856a)))) (q (q (q (w 0x122016c5671eaa 0x6340378a031f32 0x3ddc022c2b5026a 0x2a14146825b005a) (w 0x20941a1402d8e4a 0x16dc3398f770522 0x23c25785570a9a 0x3d542d98a7f013e)) (q (w 0x168c09a816904b6 0x1e143928a850462 0x3401681871546 0x112016c0150052) (w 0x3ddc3928a8504b6 0x3400a8029005a 0x5a430885b2805b 0x3372022c1870462))) (q (q (w 0xa741ea82e31822 0x1f5c0d78f9902de 0x13e12d84810afe 0x13c0c082810511) (w 0x120412d8045204e 0x8c4146802d0126 0x168c15a8029002a 0xae40d7402d801a)) (q (w 0x43422a829d07d6 0x9624780250ace 0x2a8c05487850685 0x8340bb809f1eee) (w 0x3d54148802513fe 0x4d40ae825b06aa 0xb415a8029002a 0x2a140654025801a))))) (q (q (q (q (w 0x9401a872500de 0xb40068015026a 0x35469d8b86804b 0xb2427680e90a7e) (w 0xfc12d850d0242 0xb40328025055a 0xa400a800d0b46 0x960d68264801b)) (q (w 0xb653f895f0fd2 0xd60c688250b0d 0xd0a01fc2c314fd 0x9c19b40458722) (w 0x4cc48840278046 0x1b60168f76809f 0x34014813504b6 0x4d4016400d802a))) (q (q (w 0x16cc2c685b6802b 0x5c445e40298462 0x1e5446a4071918e 0xff4006408f902e) (w 0x24e18f8878801b 0x3eac52184691211 0x2a64758f050ece 0x3f746cd84050fdd)) (q (w 0x1c943e38093201e 0x3a8431b83a68127 0x5b410682350276 0x31c2c18c388167) (w 0x6b4750816f0b32 0x32e24081a9053a 0xd6433785a10af5 0x6bc09a8141051e)))) (q (q (q (w 0x126435d80cb079e 0x83413480b30a26 0x18cc03285c706ca 0x14c435984a91b66) (w 0x5b400680330142 0x171c3598b448143 0xcc26184030732 0x21ba059c16d001a)) (q (w 0x2c9c0528e91035a 0x5ac0e481cb038e 0x284006803302d2 0x2d4c33640d38166) (w 0x2cc050800d01a6 0x7b401883188143 0x171c1b0844303ae 0xc600685f90072))) (q (q (w 0x159c15484b10da1 0x118c15e8f248167 0xa140cb810d086e 0x3d5406c83190962) (w 0x171c11c85b30d76 0x17e41b082fd0072 0x1bc02b40d3801a 0x3b418b8057831e)) (q (w 0x154c148800d01a6 0xd7405980410706 0x3d546e4821b06c2 0x16cc35d8725150a) (w 0x17e401c85c70472 0x284018800d0a62 0x14d41b486588063 0x100415181ed038e)))))) (q (q (q (q (q (w 0x9342a98291054e 0x12342fc835d0282 0x34e00685f906c2 0x63c06ac0ed0631) (w 0x12403783f71fb2 0x2a142fc823b0486 0x171a06cc35d0e4a 0x7b406c823908fa)) (q (w 0x36c09d83a70d76 0xd8406980310142 0x12206cc00d0bf2 0x1aec0758041074a) (w 0xa8c2e382390436 0x3640ec85530522 0x2842fc836106ba 0x34c00685310062))) (q (q (w 0x117412682be8063 0x12c4158878c81a7 0x366154813b06a6 0x60477f82810ccd) (w 0x8e47aa85b301b2 0xe41b085c70d76 0x366240800d0bf2 0x19a206ec6bb0019)) (q (w 0x3740248dad0502 0x409c00685f90476 0xcec11c40e58902 0x4b4334844101d3) (w 0x3406c80e50932 0xc605080310902 0x33a437287450d01 0x2bc42b3854b059a)))) (q (q (q (w 0x82442f40d98476 0x4a40d6833510ce 0x185429382cc81e3 0xec766870481ef) (w 0xe7c36d85511002 0x76417480f101ee 0x76c0f684430b6e 0x81415082a70632)) (q (w 0x209c24683050aa6 0x171c11880dd07e2 0x2bc42d984b10862 0x341b0835d0476) (w 0xc42d180df01b2 0x21ec29840df8142 0x3411d80df000e 0x37e050803101ba))) (q (q (w 0x9040b9828310f5 0x37406f83990472 0x37e00680a10062 0x3c608781f7047d) (w 0xa4418c80ed00ad 0x15e3928a850aa6 0x14c47f387eb085e 0xd3c1ae85b703da)) (q (w 0xc400680f1045a 0x8c410d80df0142 0x233404182f481e3 0x117417481d9038a) (w 0x9fc10282a10152 0xe5402b855303da 0x1c945428231091a 0x1a7c7f387eb0bf6))))) (w 0xe4c1ae821b01d6 0x20e2988c5315c6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1805962143481282566),(4,98967590600839),(6,15436529710),(7,98967590600851),(8,657604719695413264),(10,7896134305137089011743),(12,517972787932028935),(13,58830448975883),(16,2454456319384417372527687511588895),(18,963870386419802135),(19,129201811284014),(20,810741950969946158),(21,93469830881326),(22,7896134305137087995930),(24,1035941724353151022),(25,129204898291758),(26,86445796980738657184112666),(27,76171181924154666487349392),(28,14698537099),(29,623992510446709197962950139942),(30,262474420197709230964178378775),(31,963870379506655258),(32,623994323983120677579142807582),(33,131953609637942),(34,138550679355440),(35,117661637206151),(36,579425459663930110096941596806),(37,9298240006267967594703),(38,623994323983120690773282439210),(39,918834389609250952),(40,5801219808203854782019430184280078),(43,6752310062974859853855),(44,70730241085224981237751855),(45,450385803542257681),(49,7464233779847732975262146411077666),(50,113810862964782),(52,4178567610930157226200157911375902),(53,39880531579141044709390619766082101282),(54,963883582170054682),(56,5111746645579884876944255583412254),(57,37481165011053486241341474),(58,1085484072321990798),(63,119857035821072),(65,188590712389042665893539288957505464075074716425248786),(67,9597550638),(68,343043510440676668138320233016916871208966),(69,79724190687278),(70,1080984320984793200),(71,487323234015124872735788969227118466441303),(72,851206721006551054),(73,41875428490876227051553840682645250074),(74,87420772114478),(76,91280651690958685013925930),(77,87420772081710),(78,76171219020335036124225678),(79,113809051148334),(80,129208052596782),(81,5829819724262903169071),(83,7600707155339020124207),(85,76170812678490729187467306),(86,14315231909132372639788),(87,916151799441142539984130727986),(88,76171182108770911302541354),(89,9335115471215951765619),(90,626470204061502298493289652339),(92,20605366676720917908702815054700265506),(101,343044673271756854195496749342040184144006),(105,8855288428079671803950),(106,100617260679191),(108,76473192153253370938998830),(109,16980041901),(110,15436800046),(111,8855473103702007693358),(112,131954080399507),(113,1085497266461548689),(114,72846414743955678801780782),(115,12323415951908559994894),(116,824253301218672794),(117,623994323983120710564492034090),(119,6937153602761295863202345086803990),(120,76473413563702609028792366),(122,15975330754186642186254),(129,212942008510136900825406062598),(131,1288055334031802385),(132,131951261278320),(133,72542264503368492559859726),(134,14228750536),(135,12282405043),(136,1360130521329647633),(140,16980353224),(141,12148170899),(142,76171182126819394672099382),(145,463918595677175822),(146,119309226369078),(147,1139543212648259791),(149,109416679041709191593812066),(151,819735405792379001),(153,918818446690648200),(156,9335106470618263584975),(157,16980091061),(159,8855491124144945102947),(160,12685058205),(161,15772000427),(162,126450682494992),(163,50029859618835),(164,15771984011),(166,8389001261),(167,12765664863547799822362),(168,517972787999858726),(169,10671595675),(170,10537361555),(172,10537361547),(173,3689565013364829315086),(174,14698127515),(175,10671579283),(176,9335156013511826899059),(177,10671579275),(178,8670956120620299018355),(179,14698143899),(180,14698111123),(181,14698111115),(182,15771983918),(185,8080637785666051260531),(189,579425459663894030720105799722),(191,16107331696),(192,9298244509318107488398),(193,2535600812170845502468021033230342),(195,12013887643),(198,157232243359758),(200,981902378725007374),(202,2080555022),(203,14228791503),(204,157240565883023),(206,1058445979601313907),(208,264949393471234821048244518918),(216,594273787483474079203692347438),(221,91819019944070),(222,94018043199622),(223,98416089710726),(224,124804368777350),(225,111234457600773039487164461),(226,14905419600110310195234),(227,92918531571846),(228,95117554827398),(229,99515601338502),(234,1342132619454013450),(236,1135039057962623004),(239,255045873156951779398740230154),(241,14942407690241203429452),(244,4783654141924029219788486257582160076410568710),(245,10847144912192706764806),(246,100616656707630),(247,927820691766763535),(248,127004935774254),(250,100616522227758),(251,626470204061466269696270884979),(252,127004801294382),(253,30510028758989411291672900727860142936095195283470),(256,15975330753636013957137),(257,12685041819),(262,12617924778),(264,623994626214575591135867158574),(267,8892389116448727490675),(270,12617859226),(273,86871620132894),(274,911196412949403649303833821245),(276,103366039781530),(278,12617924762),(279,1342130966025822218),(280,11611234350),(281,3357699275819103510550),(282,16980091037),(283,129202952011822),(284,11946770586),(285,11476754478),(286,1378131176279400466),(288,12282388627),(289,12685041835),(290,1378131176212078610),(291,1053936882281431087),(293,6493501639416145502230),(298,193140409412957761349448032266),(299,19109822904840388723010964683852341270),(301,1761394),(303,1139531664017686696),(310,6490997543674864579996104273059887),(319,97318256042030),(320,97318255845422),(322,94019452526638),(323,1139531116073803933),(325,1787947744971800582),(326,12684976283),(331,11437499269896189689875),(335,87421577379930),(338,8634008572234921304207),(340,139102919475354),(341,97318390079534),(343,97318121644078),(344,132503030800430),(345,986392233652740142),(349,7505070978810781671668024774901776),(353,47832447049754),(357,1085458779393286190),(360,10470227996),(364,12617859219),(365,819739803905843246),(366,9335106441476708581423),(368,103365905563694),(370,819754100241612915),(371,47152719195987749615919164),(375,2332742054721878788405404268511246),(377,76473450475231547062075507),(378,1823976541990764550),(383,132505044304014),(387,4126125166683064173642484422404038145540980770),(390,43433863667738),(394,1085496718316118062),(401,139103992914035),(403,20535730199),(406,10603446300),(409,13577348635934797389871),(411,129203757498414),(412,856730678146176996344949293087),(413,100617327837352),(415,1049465718582886446),(416,1841990940500246534),(417,1441290431437914160),(418,623994323983066660774779109406),(419,856730678146176996344949841951),(420,8043694750227223527580),(421,120410080772243),(422,91284894117780385517895718),(423,139100369076378),(424,8892380109248801128494),(425,1139509673046728750),(426,986385086827159598),(427,65889777709046191922167814),(429,986405975736017011),(433,76473191860486407596326959),(435,1824012830304206920),(437,87421241876526),(438,846777345595490438),(439,72543445333714079042371699),(440,1135033560404377661),(442,100615985455150),(445,87421577379960),(447,792719856482959406),(449,1135006074090520730),(450,1053940179675463727),(452,1040428282355720238),(455,129207784521867),(457,1666451723256750181),(458,1288079526508879883),(459,157239759593498),(460,100616723710066),(462,702627518674624539),(465,1062963870932803631),(467,8043591158639566766236),(468,846776797584769139),(469,1751918947952836614),(471,37783175096029308653264927),(472,9335156015712393953488),(473,9298217453630516314158),(477,202317723639856),(478,71032730812568864195575854),(479,12027736552154121953286),(483,8560329705973458714759),(484,129205233991726),(487,1085481321059459118),(488,72846304045474638944608302),(496,9298240006267967348906),(497,8634071641874446803142),(498,9731768348),(499,8892141388778314014750),(502,792727003308638254),(503,10552357344462036525078),(504,413),(506,129204562944139),(507,113809185431598),(508,132503030603822),(509,846816881224395310872512061510),(512,810744701494034478),(513,129204562903086),(515,131953543487632),(517,70730646931578211273465906),(518,12175256455500821782538),(519,817072465820229513076147380234),(520,120960977617055),(523,1139539913039519790),(525,4169414546461900922894),(528,995415378242396298),(529,42041723969692448393505756393937723438),(533,824256599015088174),(535,7342811701981568587523265040564254),(537,100616723710103),(539,986402131404865678),(542,5132043911671826842771677682745459),(544,132503030833198),(546,626468390119487666072776704115),(547,14942272545964605792262),(549,9335106444225487724591),(550,1657439569421631536),(551,139104060088490),(552,128104447197230),(553,4746653365566915461923491409870894),(556,4612231017210795745367),(559,936862535235256395),(566,411077715827796721407849408258558233034758),(569,1053945678844493871),(570,396364601467789343),(571,563013732679770189),(575,3547423),(579,96768432128015),(580,98968060395688),(581,76473450479738995181224081),(582,131953677172782),(588,1085468126920122414),(590,4612167953620597448730),(592,8634058125027579355278),(595,12470404365078758055954),(604,911196413060111146336152584222),(605,127247485812818199500480534),(607,76473450479735144071774323),(608,132505916866772),(609,129202952192046),(611,9335137998014476812334),(612,6973693518109889052719),(615,1053962723153567791),(618,12617703571),(619,139104395829363),(620,8670789457197181001843),(622,14942074387581001416719),(625,8855504637148823732339),(626,129205234032779),(627,132505379938511),(629,120410617757855),(632,623992510003987358885954347095),(633,1540279456911474710),(634,103371201042077302919839766),(635,1540278906820018198),(636,8892154900677513232430),(640,8670951612624236003466),(645,9335137998015014060238),(646,72844496057369489302298670),(647,846764151456030862),(649,1135039063265132590),(650,819748601005752435),(651,129207784521774),(652,916151799441246122774821748752),(653,1085496714423746606),(656,9298240006262598221958),(657,132506923581613),(658,1040431580085157911),(661,1892466),(662,109417084888045381011193898),(664,1499250),(667,3394610782210705539086),(668,1558296054712582170),(670,130869909538296972991258638),(681,491568),(682,1139510772894089331),(684,827014676889565655717609332750),(686,96766755168302),(688,62871780058454819286016022),(690,8043627186336402997391),(692,70730646913613844368941103),(695,1139543211574403187),(697,810742502336348206),(699,6604650535400697315462),(706,16322417255883433553510406),(708,129202750808110),(709,1080990368232030255),(710,92918464438318),(712,70730646661362233630933022),(715,927820696128839695),(719,15705333875),(723,1058472915756965934),(724,12148097178),(727,59488064575352934304170806822050816103),(728,203417369485362),(729,94018043166766),(730,65893098771575330949005467),(731,98967590625448),(732,166042362306595),(739,100617327558790),(745,1139543212648317067),(747,124807925784691),(748,35364769950886800243654695),(754,113652235457531251960594505),(756,9334876754598251790471),(757,1139543212715114672),(758,916146359717950851494646571027),(759,2434166482744992814041768730624034),(761,8892371099300633321518),(763,93468824289326),(764,13893034119),(766,100615917846558),(767,131957033337000),(777,916151800031929279537000103990),(778,14832853192),(785,100066162319390),(789,277331515939561726010775109666),(791,1053968764695896163),(796,117270416733627991317667874),(797,41875570507364788421537971996661563438),(798,72540862289556782375493646),(799,819752444262473759),(800,11946770493),(801,1080994218401956012),(806,1085460428459401262),(807,11409768509),(808,1085494515199189038),(809,1040445324785672238),(810,896344759403309165137561002026),(812,10201726992),(822,8670987648019868114990),(826,7261696920056801925937160990384218),(829,50032745373715),(831,65894353195179196775915546),(835,76473450479729094610018351),(840,1693419988130267224),(845,7637758284318683316270),(847,623994323983120703967422169130),(848,14630469687),(849,175929444237359),(850,1711436585663037500),(852,824246153319079982),(856,1103499570611110003),(857,15436898419),(863,416),(864,76473450479728545860837423),(866,7505070978810781734718419558088734),(867,347),(868,4746623644122356301449358861582367),(872,1139540462862499955),(873,856720400357830003531671060511),(874,166029410197518),(875,131951059501103),(876,1085466478256726062),(880,1139543212648005808),(890,563016481593196636),(893,1085497816217395398),(894,100065222729788),(895,1441220607818981405),(897,8486466158039661658246),(899,57494912166266088324436146942078345242),(900,14315123789751604543522),(903,50184320121860138040179832348880232454),(904,15089887040847405711394),(905,3449143),(906,4169414564054959407135),(910,1135039612953878729),(912,113813010128911),(914,428),(917,196819494387753),(922,130307833176253),(923,7637668199130117226542),(926,2268186199260011093222982293004695722995455806136694095878),(927,3186983),(928,3186987),(932,3318087),(935,270242369075757070),(936,37783101313562658608635938),(937,463901001343385614),(938,1187895),(939,3547439),(940,16912449591),(942,3186995),(949,3547447),(951,12215091228),(954,63779392733266),(962,3547457),(963,3318099),(966,1085484072120484009),(967,711649014735487006),(976,1761439),(977,517972787932479526),(978,3514703),(980,1085494517682487497),(988,63779392602162),(989,3514711),(991,1139543209493766259),(993,1892511),(995,3514715),(998,1080944184179867760),(1002,932332544376094855),(1003,1139543212312625357),(1004,3449191),(1010,7600770207383070752783),(1011,1139540460714754163),(1012,2080587798),(1013,3481963),(1014,76473413581726354863652979),(1019,80273610948728),(1021,986405980031524979),(1022,98967590600871),(1025,83572682735750),(1027,8053899350),(1029,1085488470704095408),(1038,93469629595694),(1042,1288077325875011610),(1044,563016481593065532),(1045,76473450407667105478910067),(1052,1067473522573025395),(1055,463901001410535438),(1060,50583642456090),(1061,12618090908207934595091),(1064,1135020363647705166),(1085,579422134970316159343226077299),(1105,1058466322848104590),(1109,1441251945980854319),(1113,117277610963816738579562513),(1129,1085496717980852429),(1132,819735405792378934),(1137,8633787858466026315806),(1139,7018293144695921463842028973703194),(1150,950359589014364275),(1151,1085488470905446604),(1152,138554908549235),(1154,7505070978810781986970028349177906),(1160,1491096),(1164,1135007165749575709),(1166,4612167953620597465117),(1172,569514684466311547505743290383),(1174,963870386016215063),(1185,76171219020333934464827560),(1196,70730646931632084994351118),(1198,9335115471219240435867),(1199,7600878292671192621082),(1206,131953609637935),(1223,9335106470617928040655),(1231,819698566112337951),(1233,10552596076484711604255),(1236,1657386792527724591),(1239,1491089),(1248,9335137989766931775669),(1254,517973337956999210),(1258,122414291183444772698447894),(1266,3383583),(1267,108203325485551235583762470),(1268,8389001245),(1271,1058459725644046478),(1277,13872496542763753201752),(1279,1548336),(1281,1491101),(1283,409870999954382877),(1287,3481959),(1288,15435874359),(1289,544999334170386520),(1290,15503638614),(1291,57493857411620293063866376159171895322),(1292,544997684231667760),(1293,11142297321521979711530),(1302,886437612163939256875883356190),(1309,1139543212648317130),(1312,963850593868234838),(1313,927840490828922958),(1315,24181431311148993462222862),(1316,4612231017210325631005),(1329,3481903),(1332,9298244509318174343337),(1341,932332544376094859),(1343,14362787926),(1346,3514655),(1361,432),(1380,8634058098081557733406),(1381,1139543212648104124),(1391,1040445877024571527),(1392,596758434119240261596547211430),(1393,3449203),(1400,8634062630277010899082),(1401,8486484158686758821927),(1409,43433863667734),(1413,1134993975368638494),(1414,3416435),(1417,15704342583),(1425,13651153631026661179442),(1427,657603620183785518),(1428,1245239),(1430,139104597270589),(1436,13825917006),(1437,13208332681418425950255),(1443,1139543212648317098),(1447,1139544862318485724),(1449,1859767),(1457,8634112154473641828406),(1463,3416427),(1475,132505916866767),(1478,1058466323049865370),(1482,131951059410991),(1485,114363102093451),(1487,1053969871657287846),(1489,927828394523099279),(1492,1085497268005109960),(1498,1914056233065988110),(1507,7583793199),(1510,2028471242300489109506482273075206),(1513,139104597270716),(1514,6715263390866586460175),(1520,8634067138824709456076),(1526,9298244509318241820880),(1529,58830449360938),(1530,14315123789751940145186),(1537,3247018808627060531226),(1538,96768432914478),(1542,96768433111086),(1552,8486466158589753508040),(1554,15906570445),(1558,13208413754460270772294),(1560,13429788193594314203180),(1563,14905419600110645796898),(1577,420),(1579,2332724719933924086383570313297926),(1584,10551947485560401289245),(1586,15704965226),(1591,9298244509318241714380),(1592,120960977616923),(1615,12765709898993713274909),(1616,309521584070549423607439925273),(1625,819754099772031030),(1630,9298240006267967471818),(1639,109412029912708484048838735),(1646,132506990485703),(1649,14351810109017361276934),(1670,1085481323140030609),(1673,26391433527334),(1710,15053083657681976754216),(1720,1135011021960085660),(1729,1058470171944542378),(1730,21475328048),(1731,11031603344631304355874),(1734,29922832695026112912244742),(1739,986404327542382734),(1743,117657945710678),(1750,1049465171377447046),(1751,1035947225669755014),(1754,927828394320977935),(1759,12617969311018801094687),(1762,270242368001851406),(1772,810742502202261534),(1795,9335151511563211866284),(1798,1139543212648169641),(1806,1139544862318485692),(1808,824252750724522122),(1811,1058466322915647630),(1815,131957033410728),(1817,76171219020333935337275560),(1820,7600878300365559554063),(1823,1085482419764977679),(1835,12322780866295170981919),(1836,13208386729564038815782),(1839,10551929466763308425241),(1856,222109200908327),(1864,98967590600824),(1865,824246153319178382),(1866,9298122849998177460310),(1872,8043492070650799120522),(1874,7600770212331275804806),(1877,139104060399804),(1880,124806650757288),(1884,8855473096552094556231),(1886,819723859510845494),(1897,1139539912234213546),(1899,15235211379),(1900,100949106358957323512569887),(1901,103367622207080622914215958),(1912,8486430102296889712670),(1919,1135037413930401981),(1923,1035927977906790439),(1924,1085495067438088337),(1949,1035945575932190859),(1953,12214992912),(1955,1085496716705767594),(1956,1085496717511073962),(1965,9335137998015349260457),(1968,921139219441970303187357696050),(1973,6288294709540321106910483858055195),(1975,10603651102),(1979,12215107614),(1982,132506722099376),(1994,1010267275345448851108805279782),(1995,16107618416),(1996,981871590655615111),(2006,9298244509318241558704),(2007,8855364983772758269967),(2009,108203104088588605979025455),(2023,12281905238),(2028,1080950781651681310),(2030,517964540790104090),(2033,827013467077969007503118884911),(2035,424),(2050,1360149213027319846),(2067,72846414743955678869184710),(2072,14630977626),(2080,1085481322938507406),(2087,16912679036)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568015 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dc2d981f500ad 0x34116835d0106 0x2a628c88548107 0x1e603c847112b1) (w 0x1c205bc1f50375 0x3c406e85310106 0x284006803101be 0x171c2c680a88107)) (q (w 0x1e404182c10676 0x1c434f8c5315c6 0x8ec07880dd0a62 0x284018821b0462) (w 0x20e06f800d091a 0x7b42a982911819 0x87411c835d0676 0x3c6006808301b6))) (q (q (w 0x3de15782ab0675 0x157460681f50b8d 0x241403c80a901ee 0x1aec03882390582) (w 0xe646298ae301e2 0x28401880df0106 0x3a203cc00d091a 0x7b402b408381b6)) (q (w 0xd3c11685b706ba 0x196c0b040a98462 0x8c2ba82190dd2 0xc4c2f5878d0c9a) (w 0x1b64121833b0b8e 0x36421780a9021e 0x14c47f387eb09ae 0x284018800d00f2)))) (q (q (q (w 0x8e11d82310436 0x90431d827f0631 0x374578887b01a2 0x8ec118800d0a62) (w 0x7b413f89428153 0xd7411640d18462 0x844c140d980ae 0x5ec47b89b51326)) (q (w 0x256423386670c36 0x1aec0378087120a 0x43c36c85b10422 0x10bc06880d90582) (w 0x86c11880230152 0x314c5718fe70fd6 0xc400680790a62 0xa4471940238142))) (q (q (w 0x874018c35d0aa6 0x28401184990106 0x14c2011c00d00f2 0x3aac32186bb1072) (w 0xa3411880a1001a 0xa1418c40798046 0x16cc35d80cd0092 0x8ec050800d0bf2)) (q (w 0x20e03c8023030e 0xf644b388e518ad 0x4640a785391092 0x2a639287c70aa2) (w 0x270c4da85091425 0x186c321817b184a 0x63400b87e8819b 0x2a400bc725150a))))) (q (q (q (q (w 0x19d41c980cd0dd6 0x2b8c041842f0d76 0x3f9c6298a0f0fd6 0x34246821b026a) (w 0x8c40508e070d26 0x14c403c8023051a 0x3543f44079801a 0x5a42d981f50107)) (q (w 0x1040118187026a 0x284006821b00f2 0x2ae05589c2819b 0x342fc83970091) (w 0x8ec01181350142 0x7641bc82e68093 0x16cc0fa831881b3 0x3b404480d902aa))) (q (q (w 0x12434f87e9002e 0x33407580ab01ba 0x4d40208725150a 0x123401181870436) (w 0x14c403c80a1001a 0x17e45f04041801a 0x159c5e985b30d62 0xa34050800d02d2)) (q (w 0x1b7c40540498046 0x17ac06383030d4e 0x7d413f87fd0b66 0x1fa4076831903da) (w 0x3947f387eb085e 0x4d405084d70092 0xa340c382310436 0x8c02086bb0a62)))) (q (q (q (w 0x338c4594049801a 0x21141bc87a3065e 0x22fc4688ef11192 0x230c46388cf111e) (w 0x2a8c3c280831162 0x16cc00985f90596 0x4d4182815d02d2 0x8c35d8531030e)) (q (w 0x284020804901a2 0x20c0384079801a 0x124068807901ca 0x61c02085310d76) (w 0x8c09a800d0142 0x104159820c8083 0x80c3f640498046 0x36c0248079821e))) (q (q (w 0x20e00680a10046 0x7b42b981990631 0x4ec11a80830b6a 0x1c945428079041a) (w 0x36c05080410046 0x1e60068531001a 0x1bc1fb818d1fb1 0x2a142a98291180a)) (q (w 0x8c09a86410e4a 0x1aec03840838082 0x1c4243818c80e3 0x1c9454285530522) (w 0x10401181350c82 0x28403c80490106 0x1bc40e4049801a 0x1c63928a85031a)))))) (q (q (q (q (q (w 0x1c2041cb0b0b21 0x8c02081350626 0x1e402482c10106 0x34298800d0142) (w 0x37643fe80568093 0x36c106835d0276 0x83424c803080af 0x104024849900ae)) (q (w 0xfb2018c00d0142 0xc408782410db2 0x8c00680410092 0x1aa41ba85b28047) (w 0x8e4018c023001a 0x254188881c8083 0xc402085c706d6 0xc6011800d0d52))) (q (q (w 0x57c0c3842b0b65 0x10600680230062 0x59c01987370cd9 0x114a019c15f02c6) (w 0x58c0b387a10bf2 0xdec0478a408093 0x207202bc15f02c6 0x283c02480570136)) (q (w 0x1e8435980331fce 0x2dc0208531091a 0x34018816302be 0x285c52040578046) (w 0x10427c842b053e 0x2dc02487250f8e 0x4d40b1815f0066 0x15c29886b30062)))) (q (q (q (w 0x3601187a1001a 0x10dc19083ff0a59 0x29fc7f381b10fd6 0xd7408e800d0d6e) (w 0x138c0598403045a 0x100c00686b70ff6 0x6b437e402382fe 0x6c425083ad07f6)) (q (w 0x3435b8a7f06ba 0x1a82018c7250f76 0x266a019c11d18c2 0xcc1bc893f18c2) (w 0x8b2019c1d91eee 0x8c0bf84030062 0x11442ff40238436 0x27c23185db07e6))) (q (q (w 0x16cc018c1f9079a 0x100c006859f0046 0x42a011c00d0a56 0x10c0148f7703de) (w 0x165a020c023069e 0xc840c881410052 0x10408e83450066 0x29fc3928a850436)) (q (w 0x1adc11d802310f6 0x34201822d06ba 0xa620482f48047 0x14ac11680e10045) (w 0x2e7a011c239001a 0x27c56f81cf1c5e 0x16cc17281f9079a 0x7da020c16d001a))))) (q (q (q (q (w 0x8c020811b02da 0x17d45cf40438462 0x18542a440498786 0x15c501803280af) (w 0x2a1435b8a7f0092 0x10c06b816d0e4a 0x8c408d85b703e2 0x10600680230082)) (q (w 0x5b412182310879 0x5b41218231016a 0x24440d384068087 0xcc19c81010496) (w 0x1adc53f887b068a 0x1c943e38a8505ca 0x5b411d80410086 0x3401182c10436))) (q (q (w 0x19541a383448067 0xcc06b817f15e2 0x3f9c3e387eb0086 0x8ec10d80410e4a) (w 0x34295816d0046 0x10609981ae8067 0xac1578ba31da6 0x3411a83530712)) (q (w 0x3242d483c90986 0x8c0198515019e 0x12625d87308087 0x24bc42682a71491) (w 0x34c0ec8321127e 0x73450183b280af 0xfdc5c6817f00ae 0x23f41e484c3046e)))) (q (q (q (w 0x303202bc5150b52 0x3c13180798baa 0x144c28a85a90792 0x22600680330086) (w 0x29404482af0711 0x1454003804300ae 0x8c00684c305b6 0xd740d840438066)) (q (w 0x1adc53f821d0bee 0x122202bc033001a 0x472044c5550b52 0x17dc1ae80870642) (w 0xcc0118089043a 0xabc5d140438086 0x7c41c482e5103a 0x3402b8043039e))) (q (q (w 0x3429580330046 0x176c1a884628047 0xce0fc83cd013e 0x2b8433085cd08c5) (w 0x9fc21b84131dfe 0x10e0b6800d0502 0x12043fd8eff0ccd 0x5b42cf86b70086)) (q (w 0x3bfa021c00d0046 0x3df433385cd0df6 0x173404e40578902 0x120402b82810942) (w 0x16dc1a7822d0086 0x5b42cf800d0be6 0x16cc08d82310046 0x342f985b70066))))))) (q (q (q (q (q (q (w 0x5b42cf82310046 0x15e1588a688087 0x8ec00686b710f5 0x11d4092408f82da) (w 0x1c7430a84c10a12 0x23c25884b514fe 0x345788423092e 0x3ddc11d82310046)) (q (w 0x16da04ac16d0086 0x8c41a786b707a2 0x24fc364892a8137 0x25dc1d78998813b) (w 0x27419089d11386 0x3ddc04a86b714fe 0x167c021809b045a 0x256006802302da))) (q (q (w 0x24ac497891d1129 0x26e45b8937127e 0x7e408c85f1078d 0x16dc12f811b0b66) (w 0x8c00686b707a2 0x10c0b6859f0462 0xc8404d409f812a 0x1adc53f84f11406)) (q (w 0x15c2db811b011e 0x340218095013e 0x10e0b682310046 0x122202bc0890471) (w 0x194420185a9062a 0x226021800d0046 0x3eb2047c0430471 0x8742d486d9067e)))) (q (q (q (w 0x8c047865100ae 0x14ac0448043001a 0x1244124023801a 0x10e28481250202) (w 0x381c3538197131e 0x3ddc024c6b714fe 0x5a41468231026a 0x5b42cf80310b66)) (q (w 0x3f7202bc00d0046 0x22646088d10ab6 0x22416189190239 0x5a402b808f83b2) (w 0x29fc01885b302aa 0x5b42cf800d0d6e 0x23a02bc023026a 0x5a40aa80570fda))) (q (q (w 0x1adc53f80310b66 0xa341188135001a 0xc60b6859f0046 0x4d400686b700d9) (w 0x32018c0230062 0x257c7bb40578d6e 0xcc165806d94fe 0x5a42d981f90d6e)) (q (w 0x167c0118135001a 0x2702047c03102da 0x120421281390f52 0x16dc146823b09ae) (w 0x167c04782310be6 0x8c006803102da 0xf8c2e68bec812b 0x2e1c4808302813f))))) (q (q (q (q (w 0x31c04a8481013e 0x17cc01985b70b66 0x61c1468231001a 0xc40b6859f0046) (w 0x1adc00a4031811e 0x56011800d0062 0x29fc00a86c711cd 0x8c09a800d0d6e)) (q (w 0x14ac018808f02da 0x70428b4015801a 0xc620c816902d6 0x72c29082350751) (w 0x1192019c15502b2 0x15941a4869b0bae 0x23e1de820d05b2 0x71c75080c70081))) (q (q (w 0xe9c02e83f70056 0x1554769813b0ae6 0x194c0188033011e 0xae00a8023001a) (w 0xfdc01bc263006d 0xf842ea881d181a 0xc4019808f0056 0x54011800d0ca6)) (q (w 0x5a409787f68057 0x4ca019c02302d6 0x6bc37286d109be 0x159c1b785450c1a) (w 0xafc10a85db0d6e 0x5a40ae8555082e 0x16242d3802306aa 0x7e440e802f004e)))) (q (q (q (w 0xac019800d002a 0xdc20383a88083 0xd5401985a70082 0x54011800d02ba) (w 0xde2ea83368067 0x4d47bb85d500e1 0x5401580330cda 0x1e3a015c00d0046)) (q (w 0x194c35b88d9007e 0xfe3f280508067 0xb45cf84b91179 0x1adc40e802f0116) (w 0x2a143fc803f03f2 0xa44019872507e2 0x340b4816b06aa 0xac00a8023026a))) (q (q (w 0x4ec0d88572805b 0xd7435b8a7f0aaa 0x5540ac8032805f 0xb0c0444033826a) (w 0xd74017811d03b2 0x188a017c6b714fe 0x1942aa87ed0092 0xac0168033005e)) (q (w 0x340118135002a 0x18742ad86f4805f 0x24e449b893f125e 0xbc0ec80890586) (w 0x19435b8a7f0066 0x540118135001a 0x2852017c02d0056 0x1f1c54281350e0e)))))) (q (q (q (q (q (w 0x8c7bb800d0e4a 0xae015802f005a 0x1432016c555098d 0x5540ac837f0396) (w 0xbe0068653033a 0x12045cd80cb035d 0xc47a383cf0ca2 0x8c00a800d0ca6)) (q (w 0x194018802d005e 0x5401580230ca6 0x113c758402d801a 0x2c9a017cb470c62) (w 0xd746c24031814a 0x13a019c9e50efa 0xd4019820d05f2 0x2435b8a7f1eee))) (q (q (w 0x11040188589004e 0x3d241aa829107f2 0x8c09a816902d6 0x3400a802b0ca2) (w 0x15540174009805a 0x2403c866c804f 0x340118015005a 0xfe47528036805f)) (q (w 0xb4004866d005e 0xbe015800d0046 0x203c23f80350c45 0x50410682c1015e) (w 0x21c35b8eb114fe 0x7e47cc881d0a36 0x166c013802f0b4e 0x4d401680090cda)))) (q (q (q (w 0x5401586510046 0x7242864009801a 0x5a40b583550396 0x1002013c00d0ca6) (w 0x6fa016c2e10276 0x83416c865f1736 0xb4286813b089e 0x3432986510aaa)) (q (w 0x27c0218598805f 0x29fc09a8f770902 0x194013802f0d6e 0x3400a802b0046) (w 0x1adc03640278012 0x4d41aa802f87f2 0x3400a802b0046 0xbc0164033804e))) (q (q (w 0x194401181350aaa 0x9c00680150056 0x29fc0d68092805b 0x5545d1809b00ae) (w 0x8c09a8c0507da 0xcc0138009002a 0x1274456402f805a 0x27444e1899912ee)) (q (w 0x27201ac09b0642 0x207453f80870642 0x56401881f90d6e 0xfe47bb803502aa) (w 0x9c019802d005e 0x4d4006802b0012 0x3429580150046 0x72a004c00d0d72))))) (q (q (q (q (w 0x3200ac16902d6 0x25b4004c0090f86 0x162c004400d86ba 0x26a439080f48047) (w 0x186c307829b0b16 0xfc43fc8aa30fce 0x2c3411682c10b62 0x9e0048f770d7e)) (q (w 0x3c1c190806b1269 0xa6c80285b90776 0x3f9c53183f10ff2 0x3e5c00680268057) (w 0x1f9c13087ec804f 0x24a2006c027001a 0xa6c80282791436 0x1acc0258022804f))) (q (q (w 0x137423b840e8047 0x71403e86950f36 0x9e47838af30e22 0x40141bb83730776) (w 0x25b42dc802b0536 0x3f9c53183f10ff2 0x3ddc2c584491f2e 0x50c2db81ff0046)) (q (w 0x8e10d80090c02 0x319405883210099 0x36006821b0046 0x3e5a011c03d0319) (w 0x8c0ca402b8056 0x24327896c8047 0x361c1a6400d801a 0x752017c24f005b)))) (q (q (q (w 0x712018c2531b0e 0x1fa41bb8991088e 0x9c18589bd0096 0xc745e38d131436) (w 0xeec20d80810636 0x16e41f887f90536 0xd0a013cfe714c6 0x1d0411740338536)) (q (w 0x154c1bb834c806b 0xa2c26e874b186e 0x265465e83ff0cf6 0x20403e804b13de) (w 0x1804011806f1f5e 0x23ec02d88611396 0x3f9c53189a51196 0x22ac25f848a806f))) (q (q (w 0xfc42a9877d0522 0x1f9c1ae86b30012 0x3c1a01ec00d0c62 0x238201fc0090642) (w 0x16b41ff80b908ca 0x1e8c0a88bf3075a 0x1bc0428b130b3a 0x16b40d040418ea6)) (q (w 0x17b407e829502a2 0x2a140ca883f0046 0x314c18d8ae30e4a 0x18bc1834043836a) (w 0x154c190824f135a 0x1040da804304e2 0x2b8c7f38a0f0c92 0xfc508804198a6)))))))) (q (q (q (q (q (q (q (w 0x154a01fc0090d9e 0x10b43f3835d00e6 0x1b3c4e68bf30c36 0x9d413780f48093) (w 0x1d7c12286788097 0x68400181030d32 0x17b400f83b50007 0x9c478481951256)) (q (w 0x21346298ae30522 0x24dc11388d70402 0x17142f385dd0b92 0x2d8c55189310096) (w 0x13e49a8fe7141e 0x14f4495806f2081 0x17241d6804f133e 0x80442680490096))) (q (q (w 0x24d45b1893d126e 0x2a8c01f88d71262 0xfe0048fe7141e 0xf6006803d1eee) (w 0x79c21683ab0159 0x298c13e89cd17e6 0x1b54011404f9fce 0x3f9c5318725150a)) (q (w 0x1460428b388047 0x13746c68c370299 0xffc1d6867b0b92 0x12144cc846108c6) (w 0x219418d81ff1146 0x26b44818e9112ee 0x21403e80770642 0x1d64011806f0102)))) (q (q (q (w 0x180401e800903ca 0x283c00686b30a46 0x15e7bb8a111fce 0x24bc72b8b8d1671) (w 0x77c2e0844700aa 0x15649888d703ce 0x15413e8053045d 0x8f43dc8679092e)) (q (w 0x30dc5fa87410eba 0x63407a80bb0526 0x24c446b8601032a 0x1c943d28a851546) (w 0x314c5718fe714c6 0x11841ff867a80ab 0x1764518485125e 0x1bc0408e390306))) (q (q (w 0x16c426832900aa 0x22dc49f893d1d7a 0x15c46b8931126a 0x15e01e800d0012) (w 0x81c11383411f29 0x20fc3a985ed01fa 0x17146298ae3032a 0x1967f38a0f03ca)) (q (w 0x1bc042904112ed 0x2cec0328865075a 0x240c31789c300b6 0x283c3248321135a) (w 0x2450880659fce 0x10d45e6406b9eee 0x161417688290d4a 0x7c3d1406d818a))))) (q (q (q (q (w 0x63400d806d03ce 0x209c3928a85032a 0x17946298ae30cf2 0xfc440c8fe7141e) (w 0x1bc0c08e3880db 0x24f475e893700da 0x22dc309893f16c6 0x1ac46b8931126a)) (q (w 0x2402b8c5315c6 0x118a006c03d001a 0xf603780091c7e 0x1d4c103821f0bdd) (w 0xc9c33c4057907e 0x81c1a08d5c80e3 0x54413d801f07be 0x12142d740738f46))) (q (q (w 0x1bc71c8bd500f3 0x24138802a810f 0x16a2015c6cf0c02 0x340158d130436) (w 0x24300802303ca 0x16e44d6846c8057 0xae0158a108113 0xda045c6b3004d)) (q (w 0x26dc3928a8503ca 0xac2d4821b0116 0x2400682e90d66 0xd601a87088057) (w 0x2f1c18e802f2009 0x232c0f2802f8536 0xac45888c3118e 0x3f9c531800d05d2)))) (q (q (q (w 0x24f2015c6010012 0x235c367803780c6 0x19ec0ef408b9262 0xddc10d83ff200a) (w 0x22c49f85a9197a 0x2f5445189ef125e 0x106c037807d1c72 0x24d445b8939178e)) (q (w 0x180401588d71262 0x1fe400682e90d66 0x247f38a6307e2 0x22e1ef82548057) (w 0x95c7d987a3044e 0x40141c684490776 0x3e5c2dc831d18ca 0xfc43fc896d0b16))) (q (q (w 0x7947f38a0f14c6 0x1c5412a8256811f 0x16b411381b50bc6 0x3f9c5078fb307be) (w 0xd2049c1e50f46 0xeec127809300fa 0x16e418e90050086 0xfc43fc829b178e)) (q (w 0xd60f28fe714c6 0x19f2021c08f1421 0x684167830f017e 0xa6c802883f0032) (w 0x238c0f28fb30bc6 0x230c46388cb1192 0x283c53182e90086 0x314c57187131fce)))))) (q (q (q (q (q (w 0x119c22f8bf28087 0x30b450c8275075a 0x1bc7f38a0f13ce 0xa6c71c893d011f) (w 0x24e45b189370836 0x235c4988935116e 0x34004802b0086 0x10e0f28d128057)) (q (w 0xb2049cbb51fcd 0xc8418e8377135a 0x79402181b50aa6 0x18043ac8fe714c6) (w 0x3e414b40958012 0xeb401e80508137 0xa4c04d8d8d0b92 0x20403e8095052a))) (q (q (w 0xac00682e90046 0x3f9c50781e50c02 0x245088c530e26 0xa4402140959eee) (w 0x4ec5a386e10436 0x1acc0048a11012a 0xd32021c02b001a 0x17426e40958e9a)) (q (w 0x30dc0378e3917aa 0x24fc75e804500aa 0x235c015800d05d2 0x10c49a88b71262) (w 0x337403a40458012 0x9e4565806f1c72 0x387410d82910d4e 0x4ec5a386310dc2)))) (q (q (q (w 0x10c7f38a63008a 0xac00686b30012 0x10c035802a8087 0x87c2f681de808b) (w 0x24c13d8195044e 0x314c5718fe714c6 0x3f9c507808680ab 0x1b202ec937116e)) (q (w 0x17449e86131d7a 0x235c6298ae3127e 0x2d8c45b89351262 0x12c3d1405d926e) (w 0x118c1ff83ad0c16 0x38e45ea848508c2 0x2a8c174805500de 0x24d44988fe70fd6))) (q (q (w 0x15649b8b63116e 0xbd40ef801f0b91 0x6540c685ed0036 0x3f9c5078725150a) (w 0x1722035cc5315c6 0x1ac13982710172 0x1b3c02a8293186e 0x22dc5b1893700ba)) (q (w 0x11446b8931126a 0xac0218fe7141e 0x3600682e90012 0x211c42c818310c9) (w 0x6b4445402b80ee 0x2cec0dc85ab0306 0xac2428463075a 0x8c03780170eb2))))) (q (q (q (q (w 0x3cc7f38a0f0c02 0x10e00487e901f2 0x25ac470818312ed 0x5c07c804312f2) (w 0xc3450880230fd2 0x180400681350012 0x10e2a888fe8047 0x19fa011c0231eed)) (q (w 0x24bc1ff85390086 0x6340378e2708c2 0x2a143e388d3090a 0x16c392892b109a) (w 0x235c49888b7061a 0x4d435980090046 0xdcc0184023801a 0x2f1c3a88027063a))) (q (q (w 0x23cc4ce89bd136e 0xa6c04a40278c02 0x25b47cb84dd06ee 0x298c30087590b72) (w 0x6343f480f91fce 0x79409a8725150a 0x63403e80270012 0x2a1400681350d66)) (q (w 0x9e00480230e4a 0xa6c18e83770059 0x232c0f2831b0d46 0x22c446188c711a2) (w 0xfc43be8601004e 0x240118fe714c6 0x9c0198938804f 0x2401183f10efa)))) (q (q (q (w 0x9e03780928047 0x4342738cdd08c6 0x10e421084db0522 0x1bac37386e10a82) (w 0x174c51d821b051a 0x1acc0048b470c62 0xc6c185846c805b 0x26dc351829b063a)) (q (w 0x222018c8f3133a 0xc6c190829b063a 0xc40f28f9712da 0x298c1f8877d002e) (w 0xb43f480f91fce 0x3409a80090046 0x28ec146895c8063 0xce2858b470c62))) (q (q (w 0x2f1a018c0311edd 0x18041f887f9006e 0x24d449888d70d9e 0x8c01689390012) (w 0x952011c031001a 0xb67d987a30bc2 0x4fc59d808b0b89 0x7947f38a0f11f6)) (q (w 0x26f40c188068063 0x2400b88f3133a 0x1c945428825031a 0x17b40328037826a) (w 0x314c57181350fd2 0x10e00680090046 0x10c018831b0069 0x6342f6807d006e))))))) (q (q (q (q (q (q (w 0x3409a830d0fd2 0x314c5718725150a 0xd67bb80090046 0x10201bc0b90f45) (w 0xb2020c1e50d9e 0xc6c017402d83ca 0xc42dc802d1342 0x1f40a281e50082)) (q (w 0x41c186818d01e6 0x11fc3ab81350fd2 0x2462987d91546 0xc84105873c805b) (w 0x1f647d98ae30032 0xc6c01b821f18a6 0xc8402b401983ca 0xc6c00c827b0536))) (q (q (w 0x3ecc1ef8aa30eae 0x7943d18c530fb2 0x22c446188c911c6 0xd4367802d118e) (w 0x660118009001a 0xc9c178808f1ec1 0x314c5718bc70536 0x20ac1e28014805b)) (q (w 0x118c230813b084a 0x121401f8b9b0fae 0x24d45b1802d1272 0x24ac083884d126e) (w 0x204c3b0806f061a 0x2b8c3f485ed09ba 0x3409a818d18a6 0x8c0048aa308fe)))) (q (q (q (w 0x1b3c00c88b711ae 0x1cac178846c802b 0x1345e3829b04ea 0x1f6455187571272) (w 0x24c446b8b6318a6 0x314c3ec8079126a 0x540378937126a 0x6342f6884d1256)) (q (w 0x1fa4083830d002e 0x11fc5718019116e 0x8c09a8aa318a6 0x2852006c009001a) (w 0x56551847f104a 0xc7414d83bb08d9 0x1d5c1f887f9178e 0x26c18782eb1546))) (q (q (w 0x1d5c2dc876b0102 0xeb411940179546 0xffc2168465081a 0x1afc5b78bf30c0e) (w 0x1fe422685608033 0xc6c6c6402387e2 0x1bc14587990032 0x614042808100fa)) (q (w 0x6600481dd04ea 0x1ee426583dd0bb1 0x304061884b09e6 0x8c310861f0032) (w 0x5c13982750776 0x1c943dd83f10ff2 0x2455187570b72 0x1adc53f8f97030a))))) (q (q (q (q (w 0x71200bc00d002a 0x226a011c7e10386 0x4dc4b4821d050e 0xd7401184dd13aa) (w 0xc845e3831d0636 0x1fe4042896b12e6 0x1d5c2dc847f07e2 0xb60c281351546)) (q (w 0x54016801718c9 0x5e004800d0b76 0x26b40d08c3704ed 0xb618d8321063a) (w 0x6424282590ac1 0xc842a98a7f10ca 0xb413982750d6e 0x1d5c03b808109ba))) (q (q (w 0x660c280091546 0x1dbc59481a71e85 0x2403b8019026e 0x6dc0d98f6a8033) (w 0x2400a8019036a 0x3194551876b0eae 0x34004801700a2 0x6540808a14802f)) (q (w 0x3ddc00680170033 0x213435b8024802f 0x22dc006819500b6 0x2400b893111ae) (w 0x24c446b841a804b 0x2f52016c9390012 0x22dc012802f935e 0x3200bc009002e)))) (q (q (q (w 0xc67bb80258032 0xc201ac6b70019 0xfe0048f7700a2 0x128c42583bf1b7d) (w 0xeec011874909ba 0x1eec3ab87f90b72 0x2a8c1f8831d0636 0x20414d8bc70e4a)) (q (w 0x12040d686868047 0x8e19080228083 0x16ec00480311f2e 0xfc2248f77001a) (w 0xe72018c03514fe 0x1e14190899904da 0xc40938aa30fd2 0xfc01a8a7f0202))) (q (q (w 0x3400b80091eee 0x1b8409d8cb28063 0xc8c31f80439eb6 0x244958e39005a) (w 0xc40068017116e 0x22dc20d8008805b 0x116018893111ae 0xd7470e84810761)) (q (w 0x104292404d9b8a 0xc8c0218291009a 0x5c00480451272 0x494006802d116e) (w 0xc445b802f0062 0xc6c5fa40178012 0xbe0d0827c805b 0x3e5c00484490045)))))) (q (q (q (q (q (w 0x16ec00c86b714fe 0x27a200cc00d007e 0x266c1ab83ab005a 0x212c27b849f11d2) (w 0xd41d6839314fe 0x4d40c2803d1146 0x314c00a87bb15c6 0x5c01f80190e4a)) (q (w 0x20403e806f001a 0x219a00ac009004a 0x3b6c44640238eaa 0x300a012c99b13a2) (w 0x2e1c28484d118e2 0x118c30a810d075a 0x1bc240871d0ff6 0x1adc53f8101032a))) (q (q (w 0x215c0a3802a805b 0xb40118b29035a 0x640ca808100ee 0x1adc53f8101002e) (w 0x24006803f002a 0x16c42640159eee 0x2c0c35b892d035a 0x24495893111ae)) (q (w 0x6600a88b7001a 0x1e1450186ff1129 0x24fc00489391546 0x2f52011c015002e) (w 0x127c4398537035a 0x24bc2a88ca1027a 0x85c5c3893d112a 0x29fc49f80091406)))) (q (q (q (w 0x1b4a016c1250d6e 0x1f1c38e8b870c2a 0x29fc011802d0e4a 0x22dc49f80190d6e) (w 0x3400b8015024a 0x25da00ac6b9001b 0x3200bc96f00c6 0x1c5400b40198d76)) (q (w 0x1fe45e3829b0776 0x3ec0fd401787e2 0x6540c680211d72 0x25cc4e48985136e) (w 0x16e400b89a51f5e 0x2a8c54287a50eae 0x180400486cf0e4a 0x1c5200bc0150032))) (q (q (w 0xfc43fc829b0776 0x8475c81fa8047 0x26944e48985136e 0x2c0c18680bb0046) (w 0xb639287a5010a 0x18a419781e30389 0xccc19489fb0c4e 0x25cc4bb896710a2)) (q (w 0xb44b7896b12f2 0x1d5c3fc88190b72 0x6400b8aa307e2 0x5e00a86010012) (w 0x3bc443581ad00d1 0x1aec2ef88bf0662 0xa6c00a88c7119e 0x5c004800d1196))))) (q (q (q (q (w 0x214c0d68878802f 0xeec4bb805b0662 0x1fe42dc829b0046 0x2455183f10eae) (w 0x1aec72f89848047 0xb600481ad110e 0xb2018c06d0ee9 0x25cc392863d150a)) (q (w 0x8c4d288fb1f5e 0x17f2011c009001a 0x167462987d9145a 0x8c4648015118e) (w 0x1ca00bc00d002e 0x167400d804f04de 0x2a8c3ab86d50176 0x1cfc0f5802e8047))) (q (q (w 0x1c3a016c29517ea 0x30dc5fa82f50e7e 0x19e2017c6d5052a 0x8f472b827d0c06) (w 0xb43ae801f003a 0x8bc13e402d97ea 0x1d04000801d006b 0xa4c05d8bf5005e)) (q (w 0x1c943d2802c8003 0x1d5c36a8c5315c6 0x2c8a00ec0851546 0x2040c180c30182) (w 0x314c57187e9032a 0x2f405f87b8805b 0xfe0408182807b 0x28ec7e783ff0245)))) (q (q (q (w 0x21435989d11376 0xcec11640418012 0x1d3c233835d1c1a 0xffc10d8291148e) (w 0x28ec5a38033097e 0x10e28585230012 0x8407f80fb03d1 0xed4581830d0e4a)) (q (w 0x26c448386bb1316 0x2140208043137a 0x10630080090d66 0x290c022c33b069d) (w 0x1f9c6da8090809b 0xa4402681cf056e 0x18c428584bf0436 0x1044bc8b470066))) (q (q (w 0x1acc00b800d0a46 0x8a020c009002a 0x270c4dd853d0526 0x1b541868b03135a) (w 0x8e5518757010a 0x5cc26883ff01cd 0xbcc1548567088a 0x6ac452404d89ae)) (q (w 0x264402d8a0710ba 0x1d5c04286d5133a 0x14bc3ba40519546 0x260c4bd859d05de) (w 0x8403f903080ab 0x2404286d500aa 0x25ea02acaa30eae 0x264a02bc983199e))))))))) (q (q (q (q (q (q (q (w 0x8476c80ff0052 0x1c443fa8c3100ae 0xa5402a8699186e 0x1e9402d853d0526) (w 0x1b5435f8b6f0e4a 0x2ec5518757010a 0xe4c0048b03061a 0x13402886bb0ab2)) (q (w 0x2b8c39287a50896 0xc3409a808518a6 0x8600486490046 0x1e8c01d83b90005) (w 0xa5400d804f04de 0x271429e859d0526 0x8c01089bd1362 0x2c0c18686d50176))) (q (q (w 0x1d5c3248305010a 0x246298ae31546 0x19e434c81a08007 0x8e43d182c1003e) (w 0xa54027821b04de 0x4d405d801b0526 0x2a8c0ca818d0a7a 0x314c5718725150a)) (q (w 0x9cc01b401f8b3a 0x12c72c402184e2 0x43c33c80490d86 0xd743df84730582) (w 0x167400f80210aa6 0x23844bb897912e2 0x2b8c001896f12d6 0x1045518c530fb2)))) (q (q (q (w 0x2400b8649001a 0xca40004003802a 0x1b544ce89bb0a7a 0xed40fd40018eae) (w 0x14a47e780238176 0xa600480850c02 0xa44cc8a0707c9 0x1e944d6805b10ca)) (q (w 0x43ab86d50e4a 0x18040428b03061a 0xa600483051546 0xe6c262862b0de9) (w 0x1d7411e8b23094e 0xa5461b8bf50f0e 0x1d5c36a853d0526 0x1aec4be40378652))) (q (q (w 0x1e941828023006e 0x1b546298ae30e4a 0x2ec5518757010a 0xd2011cb03061a) (w 0xa4c5fa81df0e82 0xd63ab86d50a7a 0x16c42e183b90b09 0xe5401a85ad0b56)) (q (w 0x401483290046 0x2c0c18686d50176 0x2a143248305010a 0x1f6455187570e4a) (w 0x18040048c5315c6 0x13a42de86908003 0x9f411e8b230cf2 0x52c029875d006e))))) (q (q (q (q (w 0x63429e803517ea 0x20643ab8725150a 0xca46298ae307e2 0x8e016803d1546) (w 0x2144016803d007e 0x25bc4b588e112ee 0x192418286010002 0x1c2000c6cf0012)) (q (w 0x77c17a869d0ec2 0x6c149807303ce 0x270c4dd862f0a7a 0x1b546298ae3135a) (w 0x2ec5518757010a 0x14f2014cb03061a 0x1b544ce89b5003a 0x2ec5518757010a))) (q (q (w 0xc200ecb03061a 0x1d5c36a80230b3a 0x1612011c6951546 0x16c472c801b03ce) (w 0x8c2d685ab1342 0xa434a8329003a 0x2c0c18686d50176 0x1f645518757010a)) (q (w 0xfa00dcc5315c6 0x2144011802d007a 0x25bc4b588e112ee 0xc36780010036) (w 0x341828009002a 0xf9a000c0170c92 0x12fc6da82b7008a 0x34019850b0086)))) (q (q (q (w 0x148c0048001117a 0xe00b80150d66 0xa6442281ad0445 0x6c4f4832c8037) (w 0x233c004800311a2 0x159c5f040038002 0x231c4718775092e 0x400d88ce803b)) (q (w 0x2cb42a9401b8012 0x15bc00e86930036 0x5c0018001002a 0x2b2409185fc8037) (w 0x22f4001800d0036 0x6e0008015118e 0x12436182751cb1 0x11cc160810f0b22))) (q (q (w 0x842a9835d0f7e 0x22c400b88d10036 0x2324467800d1186 0xc62987d911c6) (w 0x400a88c70012 0x8f43ae8638802f 0xca40418775018a 0x238c00b86cf0d2a)) (q (w 0x5446388cf0006 0x2400088b11186 0x51a000c00d060a 0x171c1c2400381f6) (w 0x60a00bc0090072 0x262c74a802d007a 0xe3a00dc0811312 0x4243e6401d883a)))))) (q (q (q (q (q (w 0x6f426a80988053 0x2f1c1ae820d0436 0xa4018c5c70012 0x1acc00e8aa30eae) (w 0xc404640298bf2 0x43c3f640338072 0xdc201ac0db08e6 0x23a01bc85d0356)) (q (w 0xee4e889c50b3a 0x26fc4e48021003d 0xd746c28bc7136e 0x16e43c286cf006a) (w 0x215a00fcaa30eae 0x6ac040802b0006 0xdc01d86ff03b2 0x106c5e3829b0036))) (q (q (w 0x16e400f805b0f0a 0x314c57186bb0726 0xa455187570066 0x11644e540038012) (w 0x27244c28995027e 0x1aec1c9801f0006 0x1d5c6298ae30066 0x5401480091546)) (q (w 0x42fc800d0002 0xbc0ad4003801a 0x3ec07f8183031a 0x1d5c3928a85005a) (w 0x239200fcaa30652 0x860db81b9015e 0x219c19881ad1119 0x3084686800e8053)))) (q (q (q (w 0x28c1a584850992 0x268c6c18703037a 0x11c29180090832 0x38c5d4400f803a) (w 0x2431884810d0e 0x3fc0c180228057 0x219464f83e4805f 0x27444cc805b093e)) (q (w 0x2b8c1c989031312 0x3c3e3802b18a6 0x1acc35d8725150a 0x240068001002a) (w 0x6c01140338006 0xbc00f401b9302 0x1a54016803d0036 0xcc010805b0052))) (q (q (w 0x1aec00783930056 0xc32483050012 0x2b8c3928a850d66 0x34000801518a6) (w 0x1fa40dd80d4801f 0x5c2e3813502d2 0x3cec0b7401b8072 0x15f42b482d9043a)) (q (w 0x2e1c1338c6f0e6a 0x36bc7be8663073e 0x12048138dad07aa 0x3c00c80470036) (w 0x340048003002a 0x17e401840038002 0xa644f488d0801f 0x6a44228687111e))))) (q (q (q (q (w 0x1204198886b035a 0x1d5c00788cb119e 0x54359801d1546 0x3400180010012) (w 0x5c0b4878e801f 0xd458540198072 0x64460849f0cee 0xd7435d88bf008e)) (q (w 0x2b8c47188cb178e 0x3c00a88c718a6 0x3400080090006 0x6b479d80a28037) (w 0xcc42b4886b0472 0x233c585812b01b6 0x1b1424f82c10cee 0x22fc02380191182))) (q (q (w 0x2b8c5b7801b0d76 0x231c4718c530d7e 0xc00788c9002a 0x6004800d0002) (w 0x15da001c1bd0a29 0x9a006c009014e 0x3e10e850f0436 0x66a00ac0310f99)) (q (w 0x240538003022a 0x8a200cc00109b2 0xa00dc1bd037e 0x142a001c00109b2) (w 0x414488401f96a6 0x3e4ff800e8043 0x4400d829913fd 0xa6415d40118012)))) (q (q (q (w 0x1c0c03384328037 0x21ea011c0970d72 0x62013c4cf06b6 0x6635d8001034a) (w 0x365c014c1a5014d 0xb60d280008057 0x165430783a3001d 0x1044016800d0472)) (q (w 0x24001802b09d6 0x36000801902ca 0x3884007c0290335 0x59400685c70472) (w 0x3600080090032 0x29c0cd80210001 0x2400184d9005a 0x27fc27240038002))) (q (q (w 0x2e545518757002a 0x560008009003e 0x662e381bd0471 0x184010c4330335) (w 0x13946b882690c2e 0x5400c814907ea 0x66a00ac02d0002 0x540058113014e)) (q (w 0x240068003005a 0xe000819f0002 0x24a006ced70039 0x13241c186c1172a) (w 0x67c089821b00de 0xdb400c82391d26 0x694488800d0b8e 0xe00080090006))))))) (q (q (q (q (q (w 0x36c01380590041 0x566cf8988801b 0xb0400cc01b0aa5 0x17c10e823906ba) (w 0x5407780ed0336 0x1eec57186b9001a 0x694004872518a6 0xa6432c400d8002)) (q (w 0x6e82782d113d2 0x200c0d2800d033e 0x400189110d76 0x44c007400d8012) (w 0x24488800d0016 0x8c53d400b8002 0x4004844b06c6 0xc00589110d76))) (q (q (w 0x27a40128014801b 0x1c943dd8b9503b2 0x3c1d682fe801f 0x25c076819f09ea) (w 0x1eec00b801114f6 0x1aec00a800d0e4a 0x400581a51222 0x3a4a006c0090006)) (q (w 0x2c488800d054a 0xdba001c0010006 0xaa42b386b1169e 0x24c10d85008017) (w 0x1bc005801f172a 0x1435d801b0336 0x67c3ea81a5000e 0x40018911022e)))) (q (q (q (w 0xd7400c40078012 0x91c16086b9043a 0x314c57180db05ba 0x1aec01380150036) (w 0x1f540cd819f000e 0x140d28911022e 0xe00080090006 0xe00181a30001)) (q (w 0x89400a8fe31391 0x1e943fc86d70d76 0x1ae400f872507e2 0x59c00486cf1222) (w 0xb400080030c02 0x54c004802d0036 0x200a002c0010006 0x4001815f02c6))) (q (q (w 0xd9c34b8998800f 0x3a04237846b0152 0x9ec2ac824f0dd2 0x102c03d81110d26) (w 0xd7418c82c1120a 0xe4c32c82991b0a 0x1d5c57186bb002a 0x2a8c62987a50f0a)) (q (w 0x17a40f986b90e4a 0x91c0038013022e 0x58c09a891101b6 0xb4004800502ce) (w 0x6a002c0010006 0x24016800502a6 0x40d180010006 0x24442fc80068007))))) (q (q (w 0x600081a30006 0x412d40038a62 0xe0018910800b 0xfba003c2011099) (w 0x243928a850202 0x235c49880068017 0x2a8c0048a7f0016 0x3ddc00181ad000a)) (q (w 0xa000c0010a62 0x10346 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h28 h31 h32 h55 h59 h61 h80 h95 h96 h97 h112 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568015 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u28 (R u18 Z972 18) 28),Z1854,Z2700⟩,⟨⟨Z317,Z3933,Z317,Z317⟩,Z1158,(R u112 Z2045 112),(R u123 Z2941 123)⟩,⟨⟨Z531,Z4012,Z531,Z531⟩,(R u82 Z1334 82),Z2211,Z3317⟩,⟨⟨Z722,Z4118,Z722,Z722⟩,Z1535,Z2375,Z3616⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3862,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1032,(R Z1900 u97 97),Z2757⟩,⟨⟨Z346,Z3953,Z346,Z346⟩,(R u32 Z1197 32),Z2077,Z2991⟩,⟨⟨Z561,Z4031,Z561,Z561⟩,(R u32 (R u28 Z1401 28) 32),Z2258,Z3399⟩,⟨⟨(R u80 Z808 80),Z4143,(R u80 Z808 80),(R u80 Z808 80)⟩,(R u98 Z1736 98),Z2525,Z3683⟩⟩,⟨⟨⟨Z184,Z3895,Z184,Z184⟩,Z1069,(R u98 Z1943 98),Z2800⟩,⟨⟨(R u1 Z423 1),Z3971,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1235,Z2117,Z3085⟩,⟨⟨Z626,Z4053,Z626,Z626⟩,(R (R Z1469 u31 31) u61 61),Z2311,Z3495⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4159,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,Z1777,Z2610,Z3735⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3914,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1109 82),(R (R Z2008 u111 111) u119 119),Z2904⟩,⟨⟨Z488,Z3993,Z488,Z488⟩,Z1274,Z2166,Z3222⟩,⟨⟨Z657,Z4095,Z657,Z657⟩,(R u32 Z1502 32),(R Z2351 u48 48),Z3560⟩,⟨Z926,(R u34 Z1810 34),Z2653,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3837,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u28 (R u18 Z984 18) 28),Z1868,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z330,Z3937,Z330,Z330⟩,(R (R Z1177 u95 95) u119 119),(R u112 Z2052 112),(R u123 Z2952 123)⟩,⟨⟨Z542,Z4016,Z542,Z542⟩,(R u28 Z1344 28),Z2223,Z3323⟩,⟨⟨(R (R Z745 u16 16) u31 31),(R Z4122 u124 124),(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,(R Z1547 u96 96),(R u63 Z2398 63),Z3632⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1043,(R u34 Z1906 34),Z2768⟩,⟨⟨Z353,Z3957,Z353,Z353⟩,Z1205,Z2089,(R Z3012 u124 124)⟩,⟨⟨Z565,Z4036,Z565,Z565⟩,(R u32 (R u28 Z1407 28) 32),Z2276,Z3451⟩,⟨⟨(R u112 (R u80 Z816 80) 112),Z4147,(R u112 (R u80 Z816 80) 112),(R u112 (R u80 Z816 80) 112)⟩,(R u98 Z1742 98),Z2541,Z3691⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3899,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1074,Z1958,Z2859⟩,⟨⟨(R u65 Z440 65),Z3976,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1245,(R u34 Z2128 34),(R u28 Z3090 28)⟩,⟨⟨Z632,Z4058,Z632,Z632⟩,Z1478,(R (R Z2325 u111 111) u125 125),Z3517⟩,⟨⟨(R u82 Z902 82),(R Z4163 u124 124),(R u82 Z902 82),(R u82 Z902 82)⟩,Z1789,(R (R Z2620 u55 55) u59 59),Z3741⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3918,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1120 82),Z2014,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R Z510 u66 66),Z3997,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1288,Z2174,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z663,Z4104,Z663,Z663⟩,Z1507,(R u112 Z2359 112),Z3578⟩,⟨Z938,(R u98 Z1826 98),Z2664,Z3805⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3847,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1000 82),Z1877,Z2745⟩,⟨⟨Z335,Z3941,Z335,Z335⟩,Z1182,Z2056,(R Z2963 u125 125)⟩,⟨⟨Z547,Z4022,Z547,Z547⟩,Z1381,Z2233,Z3328⟩,⟨⟨(R Z750 u31 31),Z4127,(R Z750 u31 31),(R Z750 u31 31)⟩,(R u34 (R u1 Z1663 1) 34),(R u112 Z2472 112),Z3641⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1051,(R u34 Z1916 34),Z2781⟩,⟨⟨(R u80 Z387 80),Z3961,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1215,Z2097,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R u80 Z592 80),Z4042,(R u80 Z592 80),(R u80 Z592 80)⟩,(R u32 (R u28 Z1413 28) 32),Z2285,Z3463⟩,⟨⟨Z830,Z4151,Z830,Z830⟩,Z1752,(R u34 (R u18 Z2561 18) 34),Z3706⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3904,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1082 18),(R Z1983 u55 55),(R Z2880 u55 55)⟩,⟨⟨(R u65 Z447 65),Z3980,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1254,(R u98 Z2145 98),Z3194⟩,⟨⟨Z643,Z4062,Z643,Z643⟩,(R Z1494 u95 95),Z2329,Z3538⟩,⟨⟨(R u82 Z909 82),(R Z4167 u124 124),(R u82 Z909 82),(R u82 Z909 82)⟩,(R Z1794 u97 97),Z2630,Z3773⟩⟩,⟨⟨⟨Z302,Z3922,Z302,Z302⟩,Z1132,Z2021,Z2921⟩,⟨⟨Z517,Z4004,Z517,Z517⟩,(R u28 (R u18 Z1299 18) 28),(R Z2191 u59 59),(R u63 Z3235 63)⟩,⟨⟨Z669,Z4109,Z669,Z669⟩,(R u32 Z1512 32),Z2364,Z3591⟩,⟨Z950,(R u98 Z1836 98),Z2679,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3858,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1021 u92 92),Z1892,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z342,Z3947,Z342,Z342⟩,(R u32 Z1190 32),Z2067,Z2969⟩,⟨⟨Z557,Z4027,Z557,Z557⟩,(R (R Z1388 u92 92) u95 95),(R u112 Z2250 112),Z3339⟩,⟨⟨Z761,(R Z4131 u124 124),Z761,Z761⟩,(R u34 Z1719 34),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3665⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3883,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1058,(R u98 Z1936 98),Z2788⟩,⟨⟨(R u1 Z414 1),Z3965,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1229 u96 96),(R Z2112 u97 97),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z620,Z4046,Z620,Z620⟩,Z1452,(R Z2300 u61 61),Z3488⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4155,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,Z1765,(R u98 (R u82 Z2587 82) 98),Z3721⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3910,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1094 18),Z1991,Z2885⟩,⟨⟨Z455,Z3984,Z455,Z455⟩,Z1262,(R u98 Z2157 98),(R Z3199 u61 61)⟩,⟨⟨Z652,Z4083,Z652,Z652⟩,(R Z1498 u125 125),Z2338,Z3546⟩,⟨(R u82 (R Z916 u66 66) 82),Z1799,(R u123 Z2640 123),Z3787⟩⟩,⟨⟨⟨Z309,Z3928,Z309,Z309⟩,(R (R Z1153 u31 31) u55 55),Z2041,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z524,Z4008,Z524,Z524⟩,(R u82 Z1322 82),Z2198,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R Z695 u16 16),Z4113,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u32 Z1516 32),(R u112 Z2369 112),Z3596⟩,⟨Z962,(R u98 Z1840 98),(R Z2694 u124 124),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3832,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z974 18),Z1855,Z2719⟩,⟨⟨Z318,Z3934,Z318,Z318⟩,Z1161,(R u112 Z2046 112),(R u123 Z2942 123)⟩,⟨⟨Z536,(R Z4013 u124 124),Z536,Z536⟩,(R Z1337 u92 92),(R u123 Z2212 123),Z3318⟩,⟨⟨Z724,Z4119,Z724,Z724⟩,Z1536,Z2380,Z3617⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1037,(R Z1901 u97 97),Z2761⟩,⟨⟨Z347,Z3954,Z347,Z347⟩,(R u32 Z1199 32),Z2080,Z2997⟩,⟨⟨Z562,(R Z4032 u124 124),Z562,Z562⟩,(R u28 Z1403 28),(R u112 Z2262 112),Z3412⟩,⟨⟨(R u112 (R u80 Z810 80) 112),Z4144,(R u112 (R u80 Z810 80) 112),(R u112 (R u80 Z810 80) 112)⟩,(R u98 Z1737 98),(R Z2537 u97 97),Z3684⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3896,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1070,(R u98 Z1948 98),Z2802⟩,⟨⟨(R u1 Z424 1),Z3973,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1236,(R u34 Z2119 34),(R u28 Z3086 28)⟩,⟨⟨Z628,Z4054,Z628,Z628⟩,(R (R Z1470 u31 31) u61 61),Z2320,Z3496⟩,⟨⟨(R u18 Z890 18),(R Z4160 u124 124),(R u18 Z890 18),(R u18 Z890 18)⟩,Z1778,(R (R Z2615 u55 55) u59 59),Z3737⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3915,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1113 82),(R (R Z2009 u111 111) u119 119),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z489,Z3994,Z489,Z489⟩,Z1280,Z2170,Z3223⟩,⟨⟨Z658,Z4097,Z658,Z658⟩,(R u32 Z1503 32),(R u112 Z2356 112),Z3572⟩,⟨Z934,(R u34 Z1811 34),Z2654,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3839,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u28 (R u18 Z985 18) 28),Z1872,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z332,(R Z3938 u124 124),Z332,Z332⟩,(R (R Z1179 u95 95) u119 119),Z2053,(R u123 Z2953 123)⟩,⟨⟨Z543,Z4017,Z543,Z543⟩,(R u28 Z1349 28),Z2226,Z3324⟩,⟨⟨(R (R Z747 u16 16) u31 31),Z4123,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,(R Z1552 u96 96),(R u63 Z2399 63),Z3633⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1044,(R u34 Z1910 34),Z2776⟩,⟨⟨(R Z377 u16 16),Z3958,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1211,Z2091,(R Z3013 u124 124)⟩,⟨⟨(R u28 Z568 28),Z4038,(R u28 Z568 28),(R u28 Z568 28)⟩,(R u28 Z1410 28),Z2277,Z3458⟩,⟨⟨(R u112 (R u80 Z818 80) 112),Z4148,(R u112 (R u80 Z818 80) 112),(R u112 (R u80 Z818 80) 112)⟩,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u34 (R u18 Z2551 18) 34),Z3696⟩⟩,⟨⟨⟨Z194,Z3900,Z194,Z194⟩,Z1076,Z1971,Z2871⟩,⟨⟨(R u65 Z441 65),Z3977,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1247,(R u34 Z2131 34),(R u28 Z3091 28)⟩,⟨⟨Z633,Z4059,Z633,Z633⟩,Z1479,(R (R Z2326 u111 111) u125 125),Z3521⟩,⟨⟨(R u82 Z903 82),Z4164,(R u82 Z903 82),(R u82 Z903 82)⟩,Z1790,(R u123 Z2622 123),Z3749⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3919,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1121 82),Z2015,(R Z2911 u128 128)⟩,⟨⟨(R Z511 u66 66),Z3998,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u28 (R u18 Z1290 18) 28),Z2175,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z664,Z4106,Z664,Z664⟩,Z1508,Z2361,Z3579⟩,⟨Z941,(R u98 Z1827 98),Z2665,Z3806⟩⟩⟩,⟨⟨⟨⟨Z88,Z3848,Z88,Z88⟩,(R u82 Z1008 82),Z1880,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z336,Z3943,Z336,Z336⟩,(R u32 Z1184 32),(R u112 Z2057 112),Z2965⟩,⟨⟨Z550,Z4023,Z550,Z550⟩,(R u123 Z1382 123),Z2239,Z3333⟩,⟨⟨(R u80 Z751 80),Z4128,(R u80 Z751 80),(R u80 Z751 80)⟩,(R u34 (R u1 Z1666 1) 34),(R u112 (R u80 Z2474 80) 112),Z3644⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1052,(R u34 Z1917 34),Z2782⟩,⟨⟨(R u80 Z399 80),Z3962,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1218,Z2102,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R Z615 u92 92),Z4043,(R Z615 u92 92),(R Z615 u92 92)⟩,(R u28 Z1414 28),Z2294,Z3464⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4152,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,Z1754,(R u98 (R u82 Z2577 82) 98),Z3716⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3906,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1083 18),(R Z1984 u55 55),(R Z2881 u55 55)⟩,⟨⟨(R u65 Z449 65),Z3981,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1256,(R u98 Z2148 98),Z3195⟩,⟨⟨Z647,(R Z4063 u124 124),Z647,Z647⟩,(R (R Z1495 u95 95) u125 125),Z2335,Z3540⟩,⟨(R u82 Z910 82),(R Z1795 u97 97),(R u123 Z2634 123),Z3774⟩⟩,⟨⟨⟨Z305,Z3923,Z305,Z305⟩,Z1135,(R Z2033 u48 48),Z2922⟩,⟨⟨Z518,Z4005,Z518,Z518⟩,(R u28 (R u18 Z1303 18) 28),(R Z2193 u59 59),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z670,Z4110,Z670,Z670⟩,(R u32 Z1513 32),Z2365,Z3593⟩,⟨Z951,(R u98 Z1837 98),Z2680,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3859,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1023,Z1893,Z2753⟩,⟨⟨Z343,Z3949,Z343,Z343⟩,(R u32 Z1191 32),Z2070,Z2971⟩,⟨⟨Z558,Z4028,Z558,Z558⟩,(R u32 (R u28 Z1395 28) 32),Z2253,Z3341⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z4132,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,(R u34 Z1723 34),Z2488,Z3670⟩⟩,⟨⟨⟨Z173,Z3884,Z173,Z173⟩,Z1063,(R u98 Z1937 98),Z2793⟩,⟨⟨(R u1 Z417 1),Z3967,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1232 u96 96),(R Z2114 u97 97),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z621,Z4047,Z621,Z621⟩,Z1453,(R Z2302 u61 61),Z3489⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z4156 u124 124),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,Z1766,Z2594,Z3722⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3911,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1103 82),Z1997,Z2897⟩,⟨⟨Z459,Z3985,Z459,Z459⟩,Z1267,(R u98 Z2160 98),(R Z3200 u61 61)⟩,⟨⟨Z653,Z4088,Z653,Z653⟩,(R (R Z1499 u95 95) u125 125),Z2339,Z3550⟩,⟨Z917,(R u34 Z1800 34),(R Z2643 u119 119),Z3789⟩⟩,⟨⟨⟨Z310,Z3929,Z310,Z310⟩,(R (R Z1154 u31 31) u55 55),(R u112 Z2042 112),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z525,Z4009,Z525,Z525⟩,(R u82 Z1323 82),(R u123 Z2199 123),(R u63 Z3269 63)⟩,⟨⟨(R u80 Z700 80),Z4114,(R u80 Z700 80),(R u80 Z700 80)⟩,Z1532,(R u112 Z2370 112),Z3613⟩,⟨Z966,(R u98 Z1841 98),(R Z2695 u124 124),Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3833,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u28 (R u18 Z981 18) 28),Z1866,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z320,Z3935,Z320,Z320⟩,Z1167,Z2047,Z2946⟩,⟨⟨Z539,(R Z4014 u124 124),Z539,Z539⟩,Z1341,(R u123 Z2216 123),Z3319⟩,⟨⟨Z735,Z4120,Z735,Z735⟩,Z1545,(R u63 Z2394 63),Z3619⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1038,(R Z1903 u97 97),Z2762⟩,⟨⟨Z348,Z3955,Z348,Z348⟩,(R u32 Z1200 32),Z2083,Z3001⟩,⟨⟨Z563,Z4033,Z563,Z563⟩,(R u28 Z1404 28),(R u112 Z2267 112),Z3424⟩,⟨⟨(R u112 (R u80 Z812 80) 112),Z4145,(R u112 (R u80 Z812 80) 112),(R u112 (R u80 Z812 80) 112)⟩,(R u98 Z1739 98),(R Z2538 u97 97),Z3686⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3897,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1071,(R u98 Z1950 98),Z2804⟩,⟨⟨(R u1 Z426 1),Z3974,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1239,(R u34 Z2122 34),(R u28 Z3087 28)⟩,⟨⟨Z630,Z4055,Z630,Z630⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2323 u111 111) u125 125),Z3498⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4161,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,Z1779,(R (R Z2616 u55 55) u59 59),Z3738⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3916 u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1114 82),(R (R Z2010 u111 111) u119 119),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z501,Z3995,Z501,Z501⟩,Z1285,Z2171,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z659,(R Z4099 u124 124),Z659,Z659⟩,(R u32 Z1504 32),(R u112 Z2357 112),Z3574⟩,⟨Z935,(R u34 Z1813 34),Z2655,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3840,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z997 82),Z1874,Z2732⟩,⟨⟨Z333,Z3939,Z333,Z333⟩,(R (R Z1180 u95 95) u119 119),(R u112 Z2054 112),(R u123 Z2954 123)⟩,⟨⟨Z544,Z4018,Z544,Z544⟩,Z1355,Z2231,Z3325⟩,⟨⟨(R (R Z748 u16 16) u31 31),Z4125,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,(R u32 (R u28 Z1617 28) 32),(R u63 Z2401 63),Z3635⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1046,(R u34 Z1911 34),Z2778⟩,⟨⟨(R Z378 u16 16),(R Z3959 u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1212,Z2094,(R Z3015 u124 124)⟩,⟨⟨(R u28 Z575 28),Z4039,(R u28 Z575 28),(R u28 Z575 28)⟩,(R u32 (R u28 Z1411 28) 32),Z2281,Z3460⟩,⟨⟨(R u112 (R u80 Z821 80) 112),(R Z4149 u124 124),(R u112 (R u80 Z821 80) 112),(R u112 (R u80 Z821 80) 112)⟩,Z1746,(R u34 (R u18 Z2557 18) 34),Z3697⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3901,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1077 18),(R Z1979 u55 55),Z2872⟩,⟨⟨(R u65 Z443 65),Z3978,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1248,(R u34 Z2134 34),(R Z3092 u59 59)⟩,⟨⟨Z634,Z4060,Z634,Z634⟩,Z1481,(R Z2327 u125 125),Z3524⟩,⟨⟨(R u82 Z906 82),(R Z4165 u124 124),(R u82 Z906 82),(R u82 Z906 82)⟩,Z1791,(R u123 Z2628 123),Z3756⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3920,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1129,Z2017,Z2912⟩,⟨⟨Z512,Z4002,Z512,Z512⟩,(R u18 Z1293 18),Z2181,(R Z3228 u125 125)⟩,⟨⟨Z665,Z4107,Z665,Z665⟩,Z1509,Z2362,Z3582⟩,⟨Z948,(R u98 Z1828 98),Z2671,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3849,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1009 82),Z1881,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z340,Z3944,Z340,Z340⟩,(R u32 Z1187 32),Z2060,Z2966⟩,⟨⟨Z551,Z4024,Z551,Z551⟩,(R u123 Z1383 123),Z2243,Z3335⟩,⟨⟨(R u80 Z752 80),Z4129,(R u80 Z752 80),(R u80 Z752 80)⟩,(R u34 (R u1 Z1668 1) 34),(R u112 (R u80 Z2476 80) 112),Z3649⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1053,(R u34 Z1922 34),Z2783⟩,⟨⟨Z402,Z3963,Z402,Z402⟩,Z1224,Z2103,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z618,Z4044,Z618,Z618⟩,(R u28 Z1418 28),(R Z2297 u61 61),Z3465⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4153,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,Z1763,(R u98 (R u82 Z2583 82) 98),Z3718⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3907,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1087 18),Z1985,(R Z2883 u55 55)⟩,⟨⟨(R u65 Z450 65),Z3982,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1259,(R u98 Z2151 98),Z3197⟩,⟨⟨Z650,Z4064,Z650,Z650⟩,(R (R Z1496 u95 95) u125 125),Z2336,Z3542⟩,⟨(R u82 Z912 82),(R Z1796 u97 97),(R u123 Z2635 123),Z3784⟩⟩,⟨⟨⟨Z307,Z3924,Z307,Z307⟩,Z1141,(R u112 Z2039 112),Z2932⟩,⟨⟨Z519,Z4006,Z519,Z519⟩,(R u18 Z1306 18),(R Z2195 u59 59),(R u63 Z3265 63)⟩,⟨⟨(R Z692 u16 16),Z4111,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u32 Z1514 32),(R u112 Z2367 112),Z3594⟩,⟨Z960,(R u98 Z1838 98),Z2683,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3860,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1025,Z1894,Z2755⟩,⟨⟨Z344,Z3950,Z344,Z344⟩,Z1192,Z2074,Z2972⟩,⟨⟨Z559,Z4029,Z559,Z559⟩,(R u32 (R u28 Z1399 28) 32),(R u112 Z2254 112),Z3357⟩,⟨⟨(R u80 Z804 80),Z4141,(R u80 Z804 80),(R u80 Z804 80)⟩,(R u34 (R Z1729 u2 2) 34),Z2499,Z3680⟩⟩,⟨⟨⟨Z174,Z3885,Z174,Z174⟩,Z1064,(R u98 Z1938 98),Z2794⟩,⟨⟨(R u1 Z420 1),Z3969,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1233 u96 96),(R Z2115 u97 97),(R (R u123 Z3068 123) u124 124)⟩,⟨⟨Z622,(R Z4048 u124 124),Z622,Z622⟩,Z1455,Z2307,Z3491⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4157,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,Z1768,Z2598,Z3726⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3912,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1107 82),(R (R Z2005 u111 111) u119 119),Z2898⟩,⟨⟨(R Z483 u2 2),Z3986,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1268,(R u98 Z2161 98),(R Z3201 u61 61)⟩,⟨⟨Z654,Z4091,Z654,Z654⟩,Z1500,Z2348,Z3553⟩,⟨Z922,(R u34 Z1801 34),Z2647,Z3791⟩⟩,⟨⟨⟨Z314,Z3930,Z314,Z314⟩,(R (R Z1155 u31 31) u55 55),Z2043,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z529,Z4010,Z529,Z529⟩,(R u82 Z1331 82),(R u123 Z2204 123),(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R u80 Z701 80),Z4116,(R u80 Z701 80),(R u80 Z701 80)⟩,Z1533,(R u112 Z2371 112),Z3614⟩,⟨Z967,Z1850,(R Z2697 u124 124),Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z983 18),Z1867,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z329,Z3936,Z329,Z329⟩,(R Z1176 u95 95),(R u112 Z2051 112),Z2948⟩,⟨⟨Z541,Z4015,Z541,Z541⟩,(R u28 Z1343 28),(R Z2218 u111 111),Z3321⟩,⟨⟨Z739,Z4121,Z739,Z739⟩,Z1546,(R u63 Z2396 63),Z3620⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1039,(R Z1904 u97 97),Z2767⟩,⟨⟨Z349,Z3956,Z349,Z349⟩,(R u32 Z1202 32),Z2086,Z3010⟩,⟨⟨Z564,Z4034,Z564,Z564⟩,(R u32 (R u28 Z1406 28) 32),(R Z2273 u124 124),Z3445⟩,⟨⟨(R u80 Z814 80),Z4146,(R u80 Z814 80),(R u80 Z814 80)⟩,(R u98 Z1740 98),(R Z2539 u97 97),Z3688⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3898,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1072,Z1955,Z2805⟩,⟨⟨(R u65 Z437 65),Z3975,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1242,(R u34 Z2125 34),Z3088⟩,⟨⟨Z631,Z4057,Z631,Z631⟩,(R (R Z1473 u31 31) u61 61),(R Z2324 u111 111),Z3500⟩,⟨⟨(R u82 Z901 82),Z4162,(R u82 Z901 82),(R u82 Z901 82)⟩,Z1782,(R (R Z2619 u55 55) u59 59),Z3739⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3917,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1115 82),Z2011,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R Z509 u66 66),Z3996,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1286,Z2172,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z660,Z4103,Z660,Z660⟩,Z1506,(R u112 Z2358 112),Z3575⟩,⟨Z936,(R u34 Z1814 34),Z2656,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3841,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z999 82),Z1875,Z2736⟩,⟨⟨Z334,Z3940,Z334,Z334⟩,(R (R Z1181 u95 95) u119 119),(R u112 Z2055 112),Z2958⟩,⟨⟨Z546,Z4020,Z546,Z546⟩,(R (R Z1367 u31 31) u59 59),Z2232,Z3327⟩,⟨⟨(R (R Z749 u16 16) u31 31),Z4126,(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,(R u32 (R (R Z1630 u16 16) u31 31) 32),(R u63 Z2402 63),Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3877,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1048,(R u34 Z1912 34),Z2779⟩,⟨⟨(R Z379 u16 16),Z3960,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1214,Z2096,(R Z3017 u124 124)⟩,⟨⟨(R u28 Z585 28),Z4040,(R u28 Z585 28),(R u28 Z585 28)⟩,(R u32 (R u28 Z1412 28) 32),Z2283,Z3462⟩,⟨⟨(R (R u80 Z824 80) u96 96),(R Z4150 u124 124),(R (R u80 Z824 80) u96 96),(R (R u80 Z824 80) u96 96)⟩,Z1751,(R u34 (R u18 Z2560 18) 34),Z3704⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3902,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1081 18),(R Z1982 u55 55),Z2878⟩,⟨⟨(R u65 Z446 65),(R Z3979 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1251,(R u34 Z2135 34),Z3177⟩,⟨⟨Z639,Z4061,Z639,Z639⟩,Z1490,(R (R Z2328 u111 111) u125 125),Z3536⟩,⟨⟨(R u82 Z907 82),Z4166,(R u82 Z907 82),(R u82 Z907 82)⟩,(R Z1793 u97 97),(R u123 Z2629 123),Z3763⟩⟩,⟨⟨⟨Z300,Z3921,Z300,Z300⟩,Z1130,Z2018,Z2920⟩,⟨⟨Z513,Z4003,Z513,Z513⟩,(R u18 Z1296 18),Z2185,(R Z3229 u128 128)⟩,⟨⟨Z666,Z4108,Z666,Z666⟩,Z1510,Z2363,Z3589⟩,⟨Z949,(R u98 Z1829 98),Z2673,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3854,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1012 82),Z1886,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z341,Z3945,Z341,Z341⟩,Z1189,Z2064,Z2968⟩,⟨⟨Z555,Z4026,Z555,Z555⟩,(R u123 Z1387 123),(R Z2249 u48 48),Z3337⟩,⟨⟨(R u80 Z755 80),Z4130,(R u80 Z755 80),(R u80 Z755 80)⟩,(R u34 (R u1 Z1669 1) 34),(R u112 (R u80 Z2479 80) 112),Z3651⟩⟩,⟨⟨⟨Z139,Z3882,Z139,Z139⟩,Z1057,(R u98 Z1932 98),Z2787⟩,⟨⟨Z406,Z3964,Z406,Z406⟩,Z1227,Z2109,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z619,Z4045,Z619,Z619⟩,Z1447,(R Z2299 u61 61),Z3467⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4154,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,Z1764,(R u98 (R u82 Z2586 82) 98),Z3719⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3908,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1089 18),Z1988,(R Z2884 u55 55)⟩,⟨⟨(R u65 Z452 65),Z3983,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1260,(R u98 Z2154 98),(R Z3198 u61 61)⟩,⟨⟨Z651,Z4081,Z651,Z651⟩,(R (R Z1497 u95 95) u125 125),Z2337,Z3543⟩,⟨(R u82 Z914 82),(R Z1798 u97 97),Z2636,Z3786⟩⟩,⟨⟨⟨Z308,Z3926,Z308,Z308⟩,(R (R Z1151 u31 31) u55 55),Z2040,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z522,Z4007,Z522,Z522⟩,(R u82 Z1319 82),(R Z2196 u59 59),(R u63 Z3266 63)⟩,⟨⟨(R Z694 u16 16),(R Z4112 u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,(R u32 Z1515 32),(R u112 Z2368 112),Z3595⟩,⟨Z961,(R u98 Z1839 98),Z2692,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3861,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1027,Z1898,Z2756⟩,⟨⟨Z345,Z3951,Z345,Z345⟩,(R u32 Z1196 32),Z2076,Z2989⟩,⟨⟨Z560,Z4030,Z560,Z560⟩,(R u32 (R u28 Z1400 28) 32),(R u112 Z2256 112),Z3397⟩,⟨⟨(R u112 (R u80 Z807 80) 112),Z4142,(R u112 (R u80 Z807 80) 112),(R u112 (R u80 Z807 80) 112)⟩,(R u98 Z1735 98),Z2511,Z3682⟩⟩,⟨⟨⟨Z176,Z3886,Z176,Z176⟩,Z1065,(R u98 Z1942 98),Z2799⟩,⟨⟨(R u1 Z421 1),Z3970,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1234 u96 96),(R Z2116 u97 97),Z3083⟩,⟨⟨Z624,Z4049,Z624,Z624⟩,Z1464,Z2309,Z3493⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4158,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,Z1769,Z2604,Z3733⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3913,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1108 82),(R Z2006 u111 111),Z2901⟩,⟨⟨Z486,Z3991,Z486,Z486⟩,Z1273,(R u98 Z2163 98),Z3220⟩,⟨⟨Z656,Z4093,Z656,Z656⟩,(R u32 Z1501 32),Z2349,Z3559⟩,⟨Z924,(R u34 Z1802 34),Z2652,Z3794⟩⟩,⟨⟨⟨Z315,Z3932,Z315,Z315⟩,Z1156,Z2044,(R u123 Z2940 123)⟩,⟨⟨Z530,Z4011,Z530,Z530⟩,(R u82 Z1332 82),(R u123 Z2210 123),(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z716,Z4117,Z716,Z716⟩,Z1534,Z2374,Z3615⟩,⟨Z970,Z1852,(R Z2699 u124 124),Z3829⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
