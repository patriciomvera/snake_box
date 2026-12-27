import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2574522 : Store4 := (node (node (node (node (node (lf 90119) (lf 15906218125) (lf 133605361361107) (lf 576529479565672540)) (node (lf 113810124955787) (lf 35737953443865) (lf 423388398255423514) (lf 3309941)) (node (lf 119307280490633) (lf 4228341791) (lf 1908841) (lf 131951999451166)) (node (lf 35736342700049) (lf 119860593516682) (lf 65428794531891) (lf 13825065027))) (node (node (lf 11208351879) (lf 106114751766673) (lf 16443416787) (lf 1056863)) (node (lf 936845489248256140) (lf 106115288604825) (lf 14832853197) (lf 126453501706256)) (node (lf 120407194837147) (lf 811075) (lf 1117024664621465768) (lf 15435874339)) (node (lf 98967590600866) (lf 44535523106831) (lf 1099011914909499570) (lf 126458199326806))) (node (node (lf 5033517067) (lf 12550824083) (lf 119311441748167) (lf 3187075)) (node (lf 15944596496403) (lf 1548349) (lf 6375989279) (lf 126454038577176)) (node (lf 8043618171440365453450) (lf 127008023109831) (lf 110016382146554406048989228) (lf 14362001454)) (node (lf 12416524455) (lf 62127843434569) (lf 1135043461982617780) (lf 16241279077))) (node (node (lf 112710479126669) (lf 12416622741) (lf 14564384969) (lf 3350935)) (node (lf 10268893319) (lf 103916399665309) (lf 1892455) (lf 10469851164)) (node (lf 18144022454287) (lf 15638077641) (lf 7449731119) (lf 12483117114)) (node (lf 94569476931722) (lf 132505178579089) (lf 136905641238745) (lf 138554706460786)))) (node (node (node (lf 1138823) (lf 4058562945784431853582) (lf 133605092909203) (lf 563013732344234044)) (node (lf 927828394254614662) (lf 11511308765289616048152) (lf 14832853195) (lf 3219847)) (node (lf 972878684850667668) (lf 4722659250934311747616) (lf 66528037642313) (lf 376867)) (node (lf 811043) (lf 7315496973) (lf 531488535422451762) (lf 868419))) (node (node (lf 13356032135) (lf 132504104607913) (lf 14564368533) (lf 974911)) (node (lf 3422724115) (lf 9150449853405299277976) (lf 121510733389981) (lf 136349106503696)) (node (lf 120407060603019) (lf 1745097) (lf 61030211084363) (lf 16107044899)) (node (lf 10847144904496058220550) (lf 4058707078016750108686) (lf 68727597867093) (lf 136353804124246))) (node (node (lf 10403045515) (lf 1482805) (lf 118761685926086) (lf 3227941)) (node (lf 99516339626131) (lf 68723839311931) (lf 1802448) (lf 136349643374616)) (node (lf 3394471143134332141580) (lf 963883583378350214) (lf 138554573168844) (lf 868398)) (node (lf 11879653513) (lf 62127843385361) (lf 7986896999) (lf 131956831289446))) (node (node (lf 918828892453707914) (lf 12416606375) (lf 16711885013) (lf 3342661)) (node (lf 118208171532435) (lf 106115557073053) (lf 4353927054535982596166) (lf 138548935098396)) (node (lf 10671571086) (lf 15638012041) (lf 4722875450107926020144) (lf 138550948364346)) (node (lf 4094009387) (lf 16174948497) (lf 136905574121688) (lf 4094009387)))) (node (node (node (lf 1335435) (lf 35737416622125) (lf 1089990970819895442) (lf 16980484317)) (node (lf 97316511015049) (lf 12953526441) (lf 14698504347) (lf 10939924496)) (node (lf 32437673631771) (lf 106115490054320) (lf 136905372803303) (lf 12885426211)) (node (lf 1859747) (lf 13758980237) (lf 16443662547) (lf 119860592590926))) (node (node (lf 40133852274697) (lf 1080969475564863656) (lf 1761367) (lf 576525630872207422)) (node (lf 12013707411) (lf 279255615845777434) (lf 14832738461) (lf 10939990040)) (node (lf 102815008776331) (lf 47834058006599) (lf 495455339820105770) (lf 16643981347)) (node (lf 1035920284480454790) (lf 113813078204559) (lf 136905641320661) (lf 14630600794))) (node (node (lf 13624500363) (lf 4094107701) (lf 118761685827734) (lf 3211559)) (node (lf 1237015) (lf 68723839311925) (lf 63229100089443) (lf 10469359644)) (node (lf 121508719730837) (lf 7047028807) (lf 7584211047) (lf 16912449582)) (node (lf 15637749897) (lf 14027448521) (lf 66528440393833) (lf 16107044970))) (node (node (lf 43432789811215) (lf 12349489318) (lf 14564270233) (lf 3244381)) (node (lf 14429708439) (lf 9298023808194401697948) (lf 128108608413863) (lf 105563719991326)) (node (lf 18144022470673) (lf 50033081278475) (lf 132507057660081) (lf 119859653066816)) (node (lf 7315365933) (lf 63228026216531) (lf 2072819) (lf 7315365933)))) (node (node (node (lf 9597689991) (lf 62125695688721) (lf 5704933397) (lf 139104127525053)) (node (lf 114910844559501) (lf 16711622825) (lf 68725718605901) (lf 9664225296)) (node (lf 50031738740763) (lf 12953518256) (lf 136904835915945) (lf 14362001443)) (node (lf 1482915) (lf 15906611405) (lf 16309313747) (lf 133054732320846))) (node (node (lf 110512261243017) (lf 1466419) (lf 3468384250458863616022) (lf 8658034801)) (node (lf 12013756563) (lf 12685107355) (lf 6376087631) (lf 10201096216)) (node (lf 120409073868939) (lf 127007486189767) (lf 68727060930667) (lf 12482723886)) (node (lf 3825606697) (lf 114363102445710) (lf 139104933028021) (lf 138553095848026))) (node (node (lf 112709673787531) (lf 12685058227) (lf 48934106505241) (lf 3277107)) (node (lf 10268893331) (lf 106115557187765) (lf 827491) (lf 113260167282716)) (node (lf 990895282651873420) (lf 14564270279) (lf 7449960527) (lf 117660227125306)) (node (lf 32438747488267) (lf 14027448465) (lf 4722911483303528562776) (lf 133057014022256))) (node (node (lf 113809185431691) (lf 11946737814) (lf 1794139) (lf 3342697)) (node (lf 3246879176145877778452) (lf 4362592315) (lf 1044962122311188646) (lf 119857371365406)) (node (lf 35736342749201) (lf 113813212455051) (lf 132506990543024) (lf 131954281152576)) (node (lf 11879686285) (lf 102158438002440724053245970) (lf 1990843) (lf 11879686285))))) (node (node (node (node (lf 155655) (lf 8707709976289488486540) (lf 120410819158163) (lf 576529479565672508)) (node (lf 113810124955783) (lf 66524816023593) (lf 121510733439179) (lf 3342709)) (node (lf 119309428007049) (lf 4228243487) (lf 66528037642343) (lf 133051511095326)) (node (lf 319523) (lf 1679437) (lf 64329148424243) (lf 14362001475))) (node (node (lf 13355835527) (lf 132504104607917) (lf 14295916693) (lf 1056831)) (node (lf 936845489248256136) (lf 136902151184553) (lf 16980353243) (lf 9664544784)) (node (lf 102814874558611) (lf 598083) (lf 1080992019110232232) (lf 15436374118)) (node (lf 1368103) (lf 4058707078566841499718) (lf 2007157) (lf 14362165334))) (node (node (lf 9597722763) (lf 16308986035) (lf 119311441748119) (lf 3350935)) (node (lf 29139004497941) (lf 35738222026805) (lf 14832836817) (lf 10201415704)) (node (lf 8043618172539877081226) (lf 118211393151111) (lf 139104396091597) (lf 14630469678)) (node (lf 11342766217) (lf 44535523123217) (lf 8121147507) (lf 16643981413))) (node (node (lf 112711552868493) (lf 16443187381) (lf 16711885015) (lf 3178821)) (node (lf 118207768879239) (lf 103916399599773) (lf 65427989127267) (lf 131951865233436)) (node (lf 34636696870935) (lf 14027399305) (lf 1974385) (lf 131953878499386)) (node (lf 102266058326154) (lf 16174948553) (lf 136905641238713) (lf 138555109113976)))) (node (node (node (lf 1204359) (lf 4058562945784431820814) (lf 1089990970954121427) (lf 16980549869)) (node (lf 1187857) (lf 12953526453) (lf 14698569931) (lf 83572547584016)) (node (lf 972878684850667656) (lf 4722659250934311682080) (lf 66528037642281) (lf 1335342)) (node (lf 1368227) (lf 14027432139) (lf 531488535422320690) (lf 16241279043))) (node (node (lf 7305658333200028598407) (lf 132503030800529) (lf 16443482325) (lf 909407)) (node (lf 5570453523) (lf 1531963) (lf 16980353237) (lf 138548129792016)) (node (lf 120409073885339) (lf 1745101) (lf 59930564976683) (lf 16107462768)) (node (lf 11342766215) (lf 114912858300615) (lf 68727597867061) (lf 138552827412566))) (node (node (lf 11476787339) (lf 3825639475) (lf 972895731106496662) (lf 3260709)) (node (lf 117108525703317) (lf 68723570860085) (lf 1769680) (lf 138548666662936)) (node (lf 103914386186389) (lf 1035941177416278150) (lf 131957301805228) (lf 16107044910)) (node (lf 15637815465) (lf 14027448525) (lf 7986896983) (lf 133056342933606))) (node (node (lf 1171471) (lf 12416606359) (lf 14564368537) (lf 3342667)) (node (lf 14429642899) (lf 139101174472877) (lf 4353927054535982596134) (lf 10940039198)) (node (lf 10671538318) (lf 1663051) (lf 4722875450107657584688) (lf 12885450816)) (node (lf 7315234859) (lf 8855378520966094717072) (lf 136905574121656) (lf 7315234859)))) (node (node (node (lf 1335443) (lf 62125695688745) (lf 1089990970954113170) (lf 16980484285)) (node (lf 114908697059465) (lf 12953526425) (lf 990912328639266970) (lf 9664053264)) (node (lf 50029859676187) (lf 106115490054320) (lf 132506789404873) (lf 12886237248)) (node (lf 10773348927599370633250) (lf 14832771277) (lf 16443662515) (lf 126457662455886))) (node (node (lf 40134926082057) (lf 1080961228892078224) (lf 48934106587207) (lf 8658067577)) (node (lf 10403111059) (lf 103916399648923) (lf 16980353181) (lf 10200924184)) (node (lf 120407194820747) (lf 56630687948871) (lf 495455339819909162) (lf 16644333688)) (node (lf 1384489) (lf 114363102478534) (lf 136905641320629) (lf 131956025983066))) (node (node (lf 7453250302387237781643) (lf 7852204085) (lf 118211594469526) (lf 3162411)) (node (lf 47830433718291) (lf 68723839311917) (lf 106994141352965631956762658) (lf 102265050841116)) (node (lf 846763051944411276) (lf 4899528713) (lf 7584211023) (lf 105565599039546)) (node (lf 1400875) (lf 132505178595529) (lf 66528440393785) (lf 16241279082))) (node (node (lf 43433863553039) (lf 12349489302) (lf 16711884953) (lf 3318163)) (node (lf 14429642887) (lf 9298023808194401632412) (lf 127008828350631) (lf 10603749406)) (node (lf 35736342749213) (lf 99740291179273090748661770) (lf 132506789224625) (lf 12885729344)) (node (lf 7315234829) (lf 50033618214931) (lf 2072795) (lf 7315234829)))) (node (node (node (lf 11208302727) (lf 62125695672337) (lf 7852433429) (lf 1139544861982818492)) (node (lf 792713258540826760) (lf 16711622809) (lf 68725718605853) (lf 113259361976336)) (node (lf 87421711769747) (lf 581699) (lf 136905372803273) (lf 14362632278)) (node (lf 1417385) (lf 14832738445) (lf 16309313715) (lf 136353267253326))) (node (node (lf 900812294115631238) (lf 11289920812058490978322) (lf 4353854988144777773078) (lf 8658034753)) (node (lf 14161240211) (lf 12550824107) (lf 6376087583) (lf 113259898847256)) (node (lf 6862900449933387776138) (lf 113812943986823) (lf 68727060930637) (lf 12885426222)) (node (lf 7046832169) (lf 113813011087502) (lf 136905641074869) (lf 15435874405))) (node (node (lf 95118293049483) (lf 12148170901) (lf 66526426882073) (lf 3326259)) (node (lf 87421443301511) (lf 106115557187757) (lf 860261) (lf 117658213859356)) (node (lf 8117414155484147122316) (lf 15638012103) (lf 7449960495) (lf 119859250413626)) (node (lf 58827831894059) (lf 132505178595473) (lf 4722911483303528562744) (lf 136355548954736))) (node (node (lf 87420906365063) (lf 1515577) (lf 423388948615282762) (lf 3260781)) (node (lf 3246879176145877778440) (lf 4362592303) (lf 1044962122311188646) (lf 10604027934)) (node (lf 18143888220177) (lf 120410282221707) (lf 132506722107568) (lf 133053792796736)) (node (lf 15906250925) (lf 120410953392339) (lf 1794235) (lf 15906250925))))) (node (node (node (node (lf 155659) (lf 61026184060971) (lf 133605361377491) (lf 576529479565541436)) (node (lf 711647915559436422) (lf 66524816023577) (lf 14832853203) (lf 3252619)) (node (lf 828746454143238280) (lf 1581121) (lf 66527500755017) (lf 136350046027806)) (node (lf 352291) (lf 6241755211) (lf 63228563054643) (lf 14630469699))) (node (node (lf 11208417415) (lf 132503030833297) (lf 14832836821) (lf 974959)) (node (lf 936845489248239752) (lf 136902151184537) (lf 14832853149) (lf 131951059927056)) (node (lf 120407060603027) (lf 11953940565911115726914) (lf 1117020816129196200) (lf 868387)) (node (lf 56628003282983) (lf 4058707078566841499662) (lf 68727597867123) (lf 131955757547606))) (node (node (lf 10403029131) (lf 16308920467) (lf 119311441649815) (lf 3178789)) (node (lf 46731190542357) (lf 35738222026797) (lf 14765719760) (lf 131951596797976)) (node (lf 1286173) (lf 127007486173319) (lf 139104396091565) (lf 827438)) (node (lf 15637749927) (lf 62127843434513) (lf 8121147495) (lf 16912449637))) (node (node (lf 918820095555379338) (lf 12685058197) (lf 14564384921) (lf 3227973)) (node (lf 14429659287) (lf 106115557138589) (lf 65427989127207) (lf 133051376877596)) (node (lf 87421577519247) (lf 15638143177) (lf 4722875450107926216784) (lf 133053390143546)) (node (lf 1417261) (lf 14027399313) (lf 136905641107641) (lf 1417261)))) (node (node (node (lf 1335431) (lf 4058562945234340462606) (lf 981902380739747986) (lf 16980549853)) (node (lf 2951695242168969052172) (lf 12416622745) (lf 120410684874907) (lf 85771570872336)) (node (lf 972878684850651272) (lf 4722659250934043246624) (lf 108807456308923179341512744) (lf 12482723875)) (node (lf 1400995) (lf 14832738507) (lf 531487984525656114) (lf 16643981379))) (node (node (lf 13745036271623) (lf 132504104607889) (lf 14832803989) (lf 909375)) (node (lf 10134659219) (lf 279256166205636634) (lf 14832803997) (lf 85772107743256)) (node (lf 102815008776339) (lf 14228750536) (lf 61030076604459) (lf 16241279011)) (node (lf 15503532199) (lf 114912858300559) (lf 112434528969722038816768052) (lf 14630559834))) (node (node (lf 13624270987) (lf 4094074931) (lf 118761685926038) (lf 3326245)) (node (lf 954862087250813074) (lf 68723570860077) (lf 14765719760) (lf 86871887822876)) (node (lf 121506572230805) (lf 1035945575462789254) (lf 138554371571884) (lf 16241279022)) (node (lf 12416524425) (lf 132505178595533) (lf 7986798679) (lf 136354877866086))) (node (node (lf 43431850270727) (lf 12416508055) (lf 136903762026649) (lf 3162451)) (node (lf 10671546503) (lf 139101174472861) (lf 4353927053985891008550) (lf 10603577374)) (node (lf 87421510402190) (lf 50033081294923) (lf 132507057856721) (lf 113262583201856)) (node (lf 4094042157) (lf 1728595) (lf 136905573990584) (lf 4094042157)))) (node (node (node (lf 89070240874630) (lf 35737416622097) (lf 1744981) (lf 16980353213)) (node (lf 114910844559503) (lf 16711688377) (lf 1810525) (lf 102264245534736)) (node (lf 50029725442067) (lf 12953551032) (lf 132506789404841) (lf 548899)) (node (lf 1384611) (lf 15906513101) (lf 134706483716275) (lf 13825294414))) (node (node (lf 84122371432583) (lf 1080969475564863632) (lf 52232775721031) (lf 8658067569)) (node (lf 12013723795) (lf 12685107379) (lf 9298154428528259072156) (lf 102264782405656)) (node (lf 120409073901723) (lf 47834057990151) (lf 495454789460115498) (lf 16912449571)) (node (lf 3288670247) (lf 936862535504150670) (lf 134706483601589) (lf 133055537627226))) (node (node (lf 86321394720907) (lf 7852171285) (lf 1777753) (lf 3244331)) (node (lf 47830836387863) (lf 68723839311901) (lf 15436898466) (lf 105563585773596)) (node (lf 990878240020267148) (lf 7047094345) (lf 7584210991) (lf 12482797626)) (node (lf 32438747504683) (lf 114912858284177) (lf 66528440295481) (lf 16643981418))) (node (node (lf 43433863667727) (lf 101167016493206) (lf 136903761928345) (lf 3342691)) (node (lf 7895918115861830975622) (lf 9298010295745849426076) (lf 127558852821190) (lf 113260301500446)) (node (lf 18144022437905) (lf 99740291233316286277107722) (lf 132506990739664) (lf 126456722931776)) (node (lf 11879686315) (lf 63227757748243) (lf 2072763) (lf 11879686315)))) (node (node (node (lf 13355786375) (lf 62126769446953) (lf 14564368595) (lf 1056887)) (node (lf 936828446616682632) (lf 106115288703129) (lf 12839492372788570325020) (lf 117657408552976)) (node (lf 87421711769739) (lf 614467) (lf 136905372803241) (lf 14630469667)) (node (lf 1482921) (lf 1695823) (lf 16309182643) (lf 138552290541646))) (node (node (lf 900812294652502150) (lf 12550840499) (lf 4353854988144777674774) (lf 8657969217)) (node (lf 14161436819) (lf 12550824091) (lf 6376054863) (lf 117657945423896)) (node (lf 8043618172539944263826) (lf 127008023060679) (lf 68727060930605) (lf 548910)) (node (lf 7046897705) (lf 1712209) (lf 1117027414004367540) (lf 868453))) (node (node (lf 112710479093899) (lf 16443154611) (lf 14564384981) (lf 3211577)) (node (lf 10671562903) (lf 106115557187741) (lf 893029) (lf 119857237147676)) (node (lf 990895282651824268) (lf 13490512009) (lf 7449927759) (lf 12483076154)) (node (lf 90068884478223274941366282) (lf 16174948557) (lf 4722911483303528431672) (lf 138554572243056))) (node (node (lf 113809185431687) (lf 35737953542169) (lf 423388948615282714) (lf 3285391)) (node (lf 119307280507029) (lf 4362592287) (lf 127558852591782) (lf 126454441230366)) (node (lf 35736342732825) (lf 120410416439435) (lf 1085497268139327664) (lf 136352327729216)) (node (lf 12684992653) (lf 133605092925651) (lf 138554707230906) (lf 12684992653))))) (node (node (node (node (lf 9518817198302440800262) (lf 4058562945784431853606) (lf 120410953375891) (lf 576529479028670524)) (node (lf 927820697673220230) (lf 66524279021593) (lf 121510733439131) (lf 3187075)) (node (lf 972861642219094152) (lf 4722659250934311747632) (lf 66527500754985) (lf 138549069316126)) (node (lf 417827) (lf 7315628109) (lf 531488535422451794) (lf 15435874371))) (node (node (lf 13355901063) (lf 106114751733905) (lf 16443449557) (lf 974943)) (node (lf 1204243) (lf 136901614182553) (lf 121510733455517) (lf 133050571571216)) (node (lf 102814874558603) (lf 1679561) (lf 1117024664621220008) (lf 1335402)) (node (lf 56628003266567) (lf 4058707078566841466894) (lf 68727329415221) (lf 133055269191766))) (node (node (lf 13624254603) (lf 8929061900174174208146) (lf 118211661586583) (lf 3195173)) (node (lf 86321931657363) (lf 35738222026781) (lf 1802456) (lf 133051108442136)) (node (lf 3394471143134332141588) (lf 127008023044231) (lf 132507057627309) (lf 15435874350)) (node (lf 12416589993) (lf 62127843418129) (lf 8121147479) (lf 15435907174))) (node (node (lf 918828891648401546) (lf 16443220149) (lf 136903762043081) (lf 3293509)) (node (lf 10671546515) (lf 139101174472885) (lf 57731273252903) (lf 136349911810076)) (node (lf 10671571094) (lf 14564270217) (lf 4722875450107926216752) (lf 136351925076026)) (node (lf 3288703019) (lf 132505178546321) (lf 136904835801273) (lf 3288703019)))) (node (node (node (lf 1204363) (lf 1450033) (lf 1089988771796639890) (lf 16980549821)) (node (lf 2951695242168969052168) (lf 16711622837) (lf 14698569883) (lf 86871082516496)) (node (lf 1269787) (lf 106115557171377) (lf 108807751456828358694338600) (lf 12483584058)) (node (lf 1466531) (lf 15906480331) (lf 16443662563) (lf 117661569302606))) (node (node (lf 22541666230281) (lf 864788446778294416) (lf 16443416725) (lf 778303)) (node (lf 10403094675) (lf 279256166205571098) (lf 16980353229) (lf 86871619387416)) (node (lf 120407194820755) (lf 1630279) (lf 495455339820105802) (lf 16241680498)) (node (lf 15503515783) (lf 114912858267791) (lf 139104933028083) (lf 126458467762266))) (node (node (lf 13624369291) (lf 7852171315) (lf 972895731106496662) (lf 3162407)) (node (lf 954862087519248530) (lf 68723570860061) (lf 1859683) (lf 10940022812)) (node (lf 121506572230797) (lf 1646665) (lf 7584211051) (lf 16643981358)) (node (lf 15637881001) (lf 114912858316945) (lf 2039929) (lf 138553901154406))) (node (node (lf 25840603766799) (lf 12013854871) (lf 16711885001) (lf 3277139)) (node (lf 118208171532423) (lf 139100905971869) (lf 128108608643239) (lf 102265185058846)) (node (lf 18144022470681) (lf 58829979639883) (lf 132507057856689) (lf 117660629778496)) (node (lf 4094009357) (lf 50033618231379) (lf 136904768684216) (lf 4094009357)))) (node (node (node (lf 2617368583) (lf 62126769446959) (lf 7852433491) (lf 139104664527069)) (node (lf 114908697043081) (lf 12416524441) (lf 68725718605909) (lf 105562780467216)) (node (lf 50031738724379) (lf 12953551024) (lf 136904835915977) (lf 13825761358)) (node (lf 1417379) (lf 14027432077) (lf 134706483585203) (lf 131955220676686))) (node (node (lf 110511187435657) (lf 1080969475564830864) (lf 4353854988144777773126) (lf 8658067521)) (node (lf 14161207443) (lf 12685107371) (lf 6376087639) (lf 105563317338136)) (node (lf 120409073868947) (lf 118211393167559) (lf 1941613) (lf 16912769148)) (node (lf 3825541159) (lf 114363102478478) (lf 139104933028053) (lf 136354072559706))) (node (node (lf 95117487743115) (lf 12416622771) (lf 48934106603545) (lf 3162419)) (node (lf 87421443301523) (lf 95509714816837451367415836) (lf 16242204834) (lf 10469531676)) (node (lf 990895282651873428) (lf 14027399367) (lf 7449960551) (lf 113262180548666)) (node (lf 58827026571307) (lf 16174948559) (lf 66528306077753) (lf 16912449642))) (node (node (lf 87420906365067) (lf 12349390998) (lf 9150562459341049888920) (lf 3211625)) (node (lf 1253401) (lf 9298023808193998979228) (lf 127558852821158) (lf 117658348077086)) (node (lf 35736342749209) (lf 120410416455883) (lf 132506990739632) (lf 12885770304)) (node (lf 12685025453) (lf 63228026183699) (lf 1990875) (lf 12685025453)))) (node (node (node (lf 10134610055) (lf 62126769446929) (lf 14832804051) (lf 1056879)) (node (lf 7674638247921714299016) (lf 136902151184565) (lf 14832853205) (lf 119856431841296)) (node (lf 102815008792731) (lf 680003) (lf 136904835670185) (lf 14631067738)) (node (lf 1482925) (lf 44535523139599) (lf 133605898215603) (lf 119861129461846))) (node (node (lf 1138699) (lf 16308936883) (lf 4353854987594686316566) (lf 3162371)) (node (lf 7748434236364146507923) (lf 846779546229620890) (lf 6376054815) (lf 119856968712216)) (node (lf 8043618172539944263818) (lf 118210990497927) (lf 62129722466349) (lf 13825065006)) (node (lf 11879653543) (lf 62127843434573) (lf 1135041812513849524) (lf 16107044965))) (node (node (lf 95118293082253) (lf 12685090997) (lf 136903762043093) (lf 3277117)) (node (lf 118208171548823) (lf 139101174472891) (lf 958565) (lf 126454307012636)) (node (lf 1302559) (lf 14564335817) (lf 7449927727) (lf 126456320278586)) (node (lf 90068884532266470469812234) (lf 14027432081) (lf 4722911483302723125304) (lf 136355683172466))) (node (node (lf 113810124972175) (lf 66524279119897) (lf 423388948615217178) (lf 3277173)) (node (lf 119307280507017) (lf 4228341807) (lf 127008761233574) (lf 10604068894)) (node (lf 35736342732817) (lf 119860459298954) (lf 1990771) (lf 138551351017536)) (node (lf 15906349229) (lf 118211795902611) (lf 2072701) (lf 15906349229))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cea3f2c4050891 0x1a5a3f3c219043e 0x1f9e3f38693042e 0x1fa62a885530f25) (w 0xcb23f5c5550e8d 0xd5c1db47ed86be 0x171427447ef8776 0x1fce3f3856a8fe3)) (q (w 0x1d2a3f5c7eb0f91 0x1fd63f585510abe 0xc323fbc06f0411 0x87c18647f9842a) (w 0x140c2e285d88ff7 0x1ffe142830c8ffb 0x20063d781190ebd 0x9ca401c1a309d5))) (q (q (w 0x714293480584f6 0x202600f83b8900f 0xee4405c38b0fd9 0xcb41bc8014901b) (w 0xcb2407c3370686 0xcb21e7c3cf07aa 0x85c18643d586f2 0x204e16386e29023)) (q (w 0x9e240ac27b0bb9 0x1cea40bc4ed0346 0x171c3d0481985fe 0x17343d4481b8b8a) (w 0x1d0240dc81b0f9a 0x80a40ec74f0b8e 0x12c03c8043046e 0x203640683ba903f)))) (q (q (q (w 0x207e008881f0341 0x8223f9c5030fe5 0x1bb4377882183b6 0xbec17c87389047) (w 0x209e1ec83b8904b 0x8ec32286870cad 0x3c40b646578326 0xd6c27885249053)) (q (w 0x20b61bc83b29057 0x1702417c2c9060d 0x85c103483184c6 0x16ac16586029067) (w 0xe542bb42cb8c66 0x142c2b348358af6 0xd7c22842138426 0x140c2ef483786ae))) (q (q (w 0x20ee2e286331073 0xd5c1a583cd0659 0x20fe1648308907b 0x21063b884a30efd) (w 0x202a421c5110aed 0x1a143324845883a 0xc2a332c3250ce2 0x11c4265467185fa)) (q (w 0x21261eb84ca908f 0x59a425c0df02d5 0x3740b3484d81be 0x214638d8014909f) (w 0xc62429c2f90615 0xf8c26548558452 0x216625b86f890af 0x216e09281290029))))) (q (q (q (q (w 0x1eaa38fc71f0029 0x5242ec7b9096e 0x1c4c00a485f8e6e 0x1c3e387801490c3) (w 0xc5418c81f705e9 0xc94321866890c7 0xf4419648658c9a 0x132c25784ab10cf)) (q (w 0xd041d94869898e 0x219e250886690d7 0x12bc436c3cb0991 0x11c4235886f865a) (w 0x12ac196487190d2 0x12f43cf4873895e 0x21c43c748758972 0x1e4243bc4b70972))) (q (q (w 0x4f243cc71f0102 0xcb209ec13f001e 0x21ee3b6813f8796 0x21f638384bf0f55) (w 0x21fe37a84bf0f1d 0x220637884bf0edd 0x21fc26084bd0ded 0x4bc099801490ff)) (q (w 0x12f438d879f1107 0x171c3f148858972 0x37408248878f56 0x7140d048898526) (w 0x197434486469117 0x127c196465d8326 0x223e0408168911b 0x1c6c0d048918262)))) (q (q (q (w 0x1cde39b81a08e37 0x224e3ac85c70ecd 0x225637b85c70e09 0x190e0c986430c99) (w 0x4b4326c0d702cd 0x22662d785ec912f 0x226e3a9889710c1 0x17b42f785b31115)) (q (w 0x101c226488b8316 0x227e0408860913b 0x9e2450c0810e7d 0x1c7a451c18b031e) (w 0x229609a8131025a 0x5244fc89f0ed9 0x1dea453c131025a 0x1dea454c77d0b86))) (q (q (w 0x21ca455c76f0b96 0x18cc38348ad87c6 0x18dc319877c915f 0xcb41ee84c49163) (w 0x17bc2db851b10e6 0xd041dc48b38bda 0x22de1f8847c916b 0x1f7245cc63b0f51)) (q (w 0x17a245dc79d07ae 0x18f43be48bd8b5e 0x14443d048bf8c72 0x14443a548c18f4a) (w 0x72c0d048c38e8e 0x7dc2f685ef04ce 0x231e1118316918b 0x63c13848c985d6)))))) (q (q (q (q (q (w 0xc6423988c50316 0x33a462c293062a 0x546132842d02a2 0x232e37684bf0e81) (w 0xecc466c04d0109 0xe3419648cf8772 0xf2c468c4c90766 0x546056815091a7)) (q (w 0x2356086810b098e 0x235e37683010e71 0x235c18182ff0ddd 0x2bc0a580ce91af) (w 0x59c21482650297 0xc5406e888911aa 0x130437648898526 0x216437b48d58e7e))) (q (q (w 0x12fc25d879e90b3 0x153c37f485990b2 0x157437a48d98e02 0xfc43d748db8dfa) (w 0x156437f48dd8f96 0xb1c37448df8dea 0xb1c36f48e18592 0xb1c3b248e38ebe)) (q (w 0xfc43bd48e58dca 0x17ec2fc88e78ee2 0x23ae2b0876c91d3 0xbec37648ed8e76) (w 0xc0c39d48ef8de2 0x1eda477c8ef05fa 0x1e6a478c7050976 0x1ea2479c7050982)))) (q (q (q (w 0xc3247ac705097e 0x197414448f785fa 0x197638580148513 0x1dbc09784b70ee1) (w 0x52385c885113e 0x53406748859146 0x520a6c0af085a 0x134437f47178e2e)) (q (w 0x96c06748a38e06 0x23e6181820a84b7 0x113241ec83d0af5 0x62c0d848fb87fe) (w 0x15dc1b0852491fb 0x164c12348ff8af2 0x17243d3490184ba 0x44436f49038b9a))) (q (q (w 0x9ca482c75f0dfa 0x15ea483c0d90482 0x1d2a484c35f06ca 0x1d22485c7d10ab6) (w 0x242c486c5550a9e 0x243e2d285dc9217 0xc22488c3450771 0x76c157491385aa)) (q (w 0x116c2ee4915859e 0x246629c8530922f 0x15ec2bb83950a99 0x24760e3822e9237) (w 0x181248fc3430055 0x14e4300492185aa 0x249612f82f49247 0x249e07780e90029))))) (q (q (q (q (w 0x181a494c2cf055d 0x76c106492b859e 0x24be317862b125b 0x1914498c6870c7d) (w 0x1c12499c193000e 0x83c2bc49358b4a 0x24d649a8706926f 0x1a49cc2cf0c09)) (q (w 0xd3231fc6410c7e 0x1694302464186ae 0x24f629c86069277 0x15a249fc0270771) (w 0x16942c54941877a 0xeec32083b69287 0xc324a2c37d0c83 0x134429a4947841e))) (q (q (w 0x252e17a83129293 0x76c3a7494d8452 0xf4c196494f8ece 0x7c059801492a3) (w 0x2556041816a92a7 0x18844abc2c70611 0x1ac10449598c5e 0x257610c820892b7)) (q (w 0xee22dec4270b79 0x15c42a5495f87a6 0x198c343866c8ae3 0x25862d2879c8cdb) (w 0x131c265849f10cd 0x258e1eb84c490cf 0x177a4b2c0830cb9 0xd9c05249678a02)))) (q (q (q (w 0x1d2c10a86a492d3 0x25b622d85de92d7 0x25aa4b7c21712d5 0x188441c496b8fce) (w 0x14042f449718c4e 0x1fcc2b5877d12e7 0x127c20184928fe7 0x227c1e883cb065a)) (q (w 0xeec1d980830e16 0x1dc425e876d1102 0x15a2385c76f096e 0x5a444049758fce) (w 0x12f43b6870b075e 0x107426249778ede 0xa4441849312ee 0x1dc438988810e16))) (q (q (w 0x1de24bbc76f096e 0x24b439d49798aea 0x2dc496c16d00d6 0x18ac2498977081e) (w 0x220c3bb81a30c5e 0x1c4c440870b0052 0x1dc42fd87530bee 0x1cea385c76f096e)) (q (w 0xf441db806b125e 0x1c2c24f84a1065a 0x1db40d185fb0ea6 0x1dbc25b8771097a) (w 0x1f9c105470b8eee 0x940b6492f8ef2 0x39c49649778106 0x12443a98977002a))))))) (q (q (q (q (q (q (w 0x1ddc385837d0bf6 0x12f425b876d0ee2 0x18bc315876f1102 0xafa385c1a30e26) (w 0x67c12f85fd03c2 0x70415480bb0812 0xcb4139845306ee 0x118c22e846101d6)) (q (w 0x134262801508ca 0xcb2496c3ad0762 0x114c226833708ba 0xddc00a840712ef) (w 0x1bc425d877106fa 0x1dc24bdc71302da 0x1bc443084bb06fa 0x17f24bec0f101d6))) (q (q (w 0x12ec2d086f1114e 0x20c4248877109aa 0x11341a0846308ba 0x13c00a80bb08a6) (w 0x1c4c496827312f6 0xd2a453c70b12fa 0x114c226892d86b2 0x3c4441816692ff)) (q (w 0x130425c86f10ee2 0x1c2c389876d1303 0x25ec1d884529307 0x5405c8407130b) (w 0x26124c3c71306fa 0x25ea4c2c0b9017a 0x2614430889f009e 0x261c3b884bb0de2)))) (q (q (q (w 0x260c1ce897d114e 0xcdc22848a78e16 0xeac228497b88c2 0xcb420e841f098a) (w 0x186a4c3c97b12ee 0x704154825f04c6 0x1194231898504e6 0xde426288a7002a)) (q (w 0x261c1e5838d071e 0x1c2c4c1897d0e26 0x202c01083b8914f 0xa42288453083a) (w 0x25f645380250e16 0x1bc43b8848d02d9 0x1db24c1c4c10972 0xa4229898312fa))) (q (q (w 0x1c2c4538021004a 0xa401083bb114f 0x1dc4247816c92fb 0x1db426084b90de2) (w 0x94014845312fa 0x15a24bec70b0042 0x17ec3a949838a72 0x1c2c3898980930f)) (q (w 0x20d4497498192fa 0x1cec47e81bf038a 0x18ac0b6806b00fe 0x25dc4be81a30c5e) (w 0x26043b684530682 0x9ca41ac70b01e2 0x2e4497c8fd0382 0x20d41db80f1113e))))) (q (q (q (q (w 0x114c4bb83410796 0x26043b6897d114e 0x5aa41ac70b01e2 0x25f441a80bb113e) (w 0x262638580f11302 0x6c24c5c3410775 0x21ec13981c110d6 0x5b444f83ff017a)) (q (w 0x3c44bd88351312 0x25f4453870b0e26 0x21ea0d8c9810eda 0x131241ac76d07a2) (w 0xcdc220832d0942 0xfec41a83b307f6 0xcdc19649898eda 0x263e250832c931b))) (q (q (w 0xecc02483370926 0x127c2624991876e 0x1284264499388ba 0x540758977132b) (w 0x131a4c8c9931322 0x20d422e8993893e 0x12ec3b889891322 0x26043b681b10de2)) (q (w 0x1c2c38988a712fa 0x1c2e16786d48363 0x131a453c5030bb5 0xa4229497d88ba) (w 0x10941964981804a 0xe4c41b844d1313 0x265e19b83b29323 0x227a4ccc76d106a)))) (q (q (q (w 0x1df244fc76d0106 0x266e2d185a50bd2 0x25e2422c84508a1 0x25c62ef89710a02) (w 0x15d42bc81cb0a49 0x24a6317892892f3 0x131a4cec4270659 0x12441bf499f884e)) (q (w 0x2e413c49a1809e 0x13c0d883770282 0x268c24883809347 0xcb24d0c04f1342) (w 0x9da4d1c45d08c2 0xd0c22949a584f6 0x48442d8881134f 0x132242dc713091a))) (q (q (w 0x26a61bf838d0716 0x216c37884c10ed9 0x216e02789a90242 0xe0426081350de1) (w 0x21821c0c04f0eda 0x4d409b8881134e 0xee209bc04f091a 0x1dbc378812d101e)) (q (w 0x12dc25d832b0716 0xe0409b877106fe 0x13c389885b1342 0xe2c1ab832c826f) (w 0x1bc21c0c4c508a2 0x4dc260848d82da 0x11441b3891e90b7 0x101c407832d10c2)))))) (q (q (q (q (q (w 0xddc1be871307f6 0x1db41bb81b112ee 0x11bc196480f90b6 0x203c0b6888090b7) (w 0x12ec246480f826e 0x4de09b880f0ee2 0x1dbc0d8898504f1 0xe7444f8083096e)) (q (w 0x1dc409b84bb0de2 0x203e4d1844a891b 0x1dd249bc537126d 0x1dec26b84ff1292) (w 0x6c4389862b0bee 0x1ddc09b83b106d6 0x76c4c34949891a 0x12343bb873b1292))) (q (q (w 0x25260cd82a8891b 0x12e43b8848b08a5 0x12343b684bd0ede 0x2616487877e8917) (w 0x17dc2f989a50ef6 0x113422a84630efa 0x8c00a84071343 0x1c4c31386210916)) (q (w 0x1dc409b804d0362 0x1db425e876f0972 0x14dc3004137891a 0xe34241880e8917) (w 0x203e4d18450891b 0x18844d285f31309 0x26163bd81b10c4e 0x26124d4c1db0ea5)))) (q (q (q (w 0x1144231877d08aa 0xeea4c2c453080a 0x26ae24988830106 0xeec41a8403113d) (w 0x26ac201c76d0766 0x1dbc44084bd0eda 0x261609b8713130a 0xffc4d6c8350765)) (q (w 0x12dc3b783bb113e 0x1bc425c876d026e 0x114c4c287710976 0x26143b884b70ede) (w 0x26be20f832c930b 0xe4c22989b1906e 0x4dc3b683b3130a 0x1dc4250880e9367))) (q (q (w 0x26ce4c289b30972 0x1db43b8849f1359 0x26cc3b784bd096e 0x16fa4c2c137130a) (w 0x26b62f485ef04c6 0x266e3bd899b0c09 0x2682494c1db1251 0x26860d886270c42)) (q (w 0x266a4d9c49f131d 0xd6424a86210bee 0x1d4c167898506b6 0x127c250832d0bf6) (w 0x1dc442084a50daa 0x18844b8499b8992 0xe643be89a50c4e 0x132c22a89a308c6))))) (q (q (q (q (w 0x4dc43587750362 0x1dbc26484b90eda 0x59a4b8c99b096e 0x269613c899b8172) (w 0x8d24dac9290e75 0x1fca11ac2370336 0xef43f3862b0c42 0xf5c1ec87750ef2)) (q (w 0x11744bb842112e2 0xf2c4c288350682 0x1d4a11bc9710eda 0x17cc3bf8777136a) (w 0x4d409087f38daa 0x12dc3b8816d021e 0x1db41d782370ede 0x268211bc98512e2))) (q (q (w 0x1dbc25c8771091e 0x131a4d0c237097a 0x1dbc4d084930882 0x8dc25c84bd0ee2) (w 0x25da09bc985026e 0x1db441a83cb07f6 0x220425d84c10ee2 0x4de4b881370de2)) (q (w 0x1bc411bc3af02d5 0x1dc425c84bb0eda 0x4dc1c9832d093e 0x4de4c2897106ae) (w 0xcdc22484831331 0x268c24f832d073a 0x3c437849718942 0x1db44ccc4c1130b)))) (q (q (q (w 0xed24b8c13712e2 0x11744d1887b06ee 0x2184013844908c2 0x1db438989530166) (w 0x13141d5844890f7 0x21ec24983771346 0x249c37884c10eda 0x21ee4b881370e26)) (q (w 0xdec493c9a3098d 0x254e43d89710926 0x43c09c81290fe5 0x20d209cc87b12a6) (w 0x110c4b884c51332 0x4e609c83fb026e 0x1fce13d85010bdd 0x148a43dc5030acd))) (q (q (w 0x254e2f485ed039e 0x15aa4b8c1cb0bdd 0x12ec4c24999841e 0x4e609b81390ee2) (w 0x124426483ad02d1 0x1dc425e876d0912 0x4e4440876f096e 0x140429c8564930b)) (q (w 0xef41eb84f70ef2 0xca401383b7069a 0x2dc2078403113e 0x4dc0d8862b0c42) (w 0x261425e876d1102 0x1dfc38985f709ae 0x12dc3b887770be6 0x220a0d8c1390ede)))))))) (q (q (q (q (q (q (q (w 0x100e24989ab004e 0xcb41d983590995 0x100c24f84a1106a 0x1db43b889850362) (w 0x1dbc44084bd096e 0x4de38981370272 0xed209cc3d1027d 0xeca0d8c3d900fe)) (q (w 0x12dc428440387ae 0x24bc13c47138e3e 0x39c0b380b9106b 0x1ac635880149103) (w 0x220e18c825f062d 0x284113803d0139 0x24c4331498580ee 0xb4003c325000e))) (q (q (w 0x3ec06280c10062 0x131a018c17b01f2 0x198e22680c5883e 0x1c5a0cac1950029) (w 0xcb2498c71f0972 0x1dc0b449a187c6 0x26d612182789357 0x26de2658393098d)) (q (w 0x26e6193832b08ee 0x21d43c884b70f1d 0x26f610c820a9377 0x26fe0b480b302d5) (w 0x270638b84bd10a1 0x270e31386210bbd 0x270a4e2c2910629 0x64a4e1c50304f6)))) (q (q (q (w 0x7dc18a486590ca 0x131a4e4c319138f 0x1e8a4e5c4c906be 0x1a6a4e6c795097a) (w 0x1d024e7c69d097a 0x1e5a4e8c73f097a 0x1d6a4e9c7a5097a 0x1d0a4eac759096e)) (q (w 0x181a4ebc741096e 0x276e29c89d98936 0x27763d284b70f65 0x5aa4efc3590691) (w 0x101422649e18102 0x2796163885293c7 0x279e2f481cf0bd9 0x18c24f4c3df0991))) (q (q (w 0xa1c07d49eb8b86 0xdc4003402f805e 0xd5c27e436d86da 0x444157437186c2) (w 0x27be231844c93db 0xc22489c6371225 0xe642a649f18c76 0x27d631e863093e7)) (q (w 0x27de2a785390a5d 0x7600e835d0079 0x14442bd435d839a 0x27ee08c847e93f3) (w 0x27f6238846b0659 0x177c10785010af5 0x216a4ffc285061a 0xf744d0485b88d2))))) (q (q (q (q (w 0xdbc089847e9343 0x15d40fd89f29403 0xdbc29a4a038af6 0x15dc2a3832c940b) (w 0x5c43564a079212 0x6401e4a098d16 0x114a505c0a50142 0x844674a0d8682)) (q (w 0x1241db4a0f8772 0x15843184a11809e 0x285603f83b89427 0xe8a50bc12102d1) (w 0x145427b4a19877a 0x14042744a1b835a 0x287e46b8630943b 0xc52510c1bf11f9))) (q (q (w 0x19a41924a2385ba 0x1ff63fe874a8cd3 0x5b2512c5030fe1 0x15b42f44a278102) (w 0x1ff63fe87469453 0xab2515c3330745 0x1b44516c2cf022e 0xef42b24a2f895a)) (q (w 0x1124013844c9463 0xedc01183b29467 0x28de14d85ec946b 0x28d251cc1cf0631) (w 0xd2c2244a3b87ae 0x168c3004a3d9466 0xecc51a834c947f 0xa401382769483)))) (q (q (q (w 0x29162e686309487 0x254a523c5010ac9 0x118c2624a4988c6 0x9cc01288fc9497) (w 0x35421e4a4d84e2 0x294612188d6949f 0x254a529c11908f9 0xccc21b4a558842)) (q (w 0xcb442d8a5494af 0x296651484c494ab 0x9ca52dc29104e1 0x6b427b4a5d816e) (w 0xa41a44a5f8a32 0x13fa530c4f509ee 0x201c27f4a63868a 0x464157480789ea))) (q (q (w 0x299e28885e894cb 0xac2534ca310989 0x17c43a842b18232 0x18c2536c63514d7) (w 0x7142914a6f8fea 0xc92539c5ef14e3 0x18e42ec46678cce 0x28f253ac5030b8a)) (q (w 0x1c41d24a7788c6 0x29ee31b863094f3 0xe9a50eca1d0ae9 0x19b41924a7d80e2) (w 0x19b619984e8864b 0x28f253fc11708fd 0x2a0e4e88a8188ba 0x20924acc17d12b1)))))) (q (q (q (q (q (w 0x10942654a858486 0xd042244a878992 0x2a2e28885749513 0xe9a546c4550ff9) (w 0x1c43494a8f865e 0x2a4e14a85ec9523 0x1352058c0b104b5 0x63c123425b8322)) (q (w 0x13560c884d6848f 0x78a0f0c18d03c1 0x63c48041e3831a 0x2406182896a89af) (w 0x7724b2c08112c9 0x136c28641dd830a 0xdd618e83748a1b 0x77a1b9c31d06e5))) (q (q (w 0x136c28741df830a 0x16b626f85ac8a1f 0x150211dc1870475 0xc7c1fc454189ba) (w 0x6a60c181a887f3 0x84a269c18909a5 0xbe441742138c72 0x195e0c38656905f)) (q (w 0x208a4b5c4ad098d 0xc741b6482391ae 0xc0618089ec86db 0x234a4f6c4c114f9) (w 0x19140c948d3864e 0x191e32381928c8b 0x64a324c6490325 0x1a1c32741938c96)))) (q (q (q (w 0x193e34386528c97 0x1922323c6890c8d 0x19f433d46498d0a 0x64e33e81928ca7) (w 0x196a333c6730ccd 0x62c00a465b8cc2 0x6660cc80148317 0x520c8c1910029)) (q (w 0x63c00a418d831a 0x65e0cb8014831f 0x52330c6eb0029 0x1cbc00a46738e46) (w 0x19f639580148cf7 0x52342c6cf0029 0x1c9c00a46878e66 0x5634880148d13))) (q (q (w 0x682006c00d0341 0x4c0d040118022 0x136419084d28027 0x134e0e2882a8343) (w 0x84a2b8c3950ae1 0x18dc41742138aaa 0x1b3e17f89148d23 0x22da375c4bb13f5)) (q (w 0xdbc5154723896e 0x159429c8a6a8e4f 0x1cae3a485570a06 0x1d3a393c5570e4d) (w 0x1cbe3a58a550e56 0x1cce1eb87270e7d 0x20ae1de872b0e96 0x20be21284cb0e92))))) (q (q (q (q (w 0x20ae3a4882b0991 0x15ea399c3bd0e65 0x15340fd819b0a4a 0x20aa48ac979116f) (w 0x1d0c196874f105e 0x20ae3a3874113ae 0x20be54282950e75 0x20bc3998a2f0989)) (q (w 0x20ac23489530bda 0xcb43a3874113ae 0x1d4411c87490e86 0x3c4528482b8e72) (w 0x1cae395874a93f7 0x28bc2628963077a 0x28ae11c87470e9e 0x27ec515826b0bd9))) (q (q (w 0x20ac22e844d147a 0x1d442d08743065a 0x96c2fc87390be2 0x1cec2348a929057) (w 0x20ac31986370e9e 0x20ae19685f10ea2 0x109c515c42b098d 0x1cba415c32d1056)) (q (w 0xff43a087490e66 0x1cbe1de8747065a 0x2952517c63314d5 0x1cbc517874f0e66) (w 0x1d243a18747098a 0x275c3a0841d083e 0x17dc196882b07fa 0x72400d88fc8e5f)))) (q (q (q (w 0x37444482770632 0x8c1a5401b8526 0x27ec0b5845312ca 0x1cec122801b08ee) (w 0x16844db8a51150a 0x6e397832b04b6 0x2ec2fc816711ad 0x8413c482b816e)) (q (w 0x59c024865d13f7 0x17e42ce88d702d6 0x6c415840d0886 0x6e39789b70656) (w 0x2946008800d031d 0x8fc12281cb03ee 0x20bc18a83190bd6 0x20be2d08a850e76))) (q (q (w 0x118c417882b0819 0xcac12d89b70036 0xf74395401b8e5e 0x1b4425884c9077a) (w 0x1d4439c8239145a 0x96c2d085f10bf2 0x1d1c00d87430e5e 0x20ae2ab86308e57)) (q (w 0x29562e2882f8e92 0x12c423e81170da1 0x29543a74a7d892a 0x111c1c6838094ab) (w 0x25941dc83b70882 0x1cfc20486ed0796 0x295425c89d70976 0xcac3a3874f0e56))))))) (q (q (q (q (q (q (w 0xe0600d87430e5e 0x1cfc395c36f08f5 0x2a164db872e94ab 0x118c3a089d71489) (w 0x1d1c2ab8381150a 0x15e200dc01b0e92 0x96417a43818732 0x15e42f38223062a)) (q (w 0xf741cc84b11406 0x1cec1ee89b70992 0x18cc31b874b0e9e 0x17c42fc87510c6a) (w 0x29f42644a458b42 0x1ce431a874b07ba 0xfb42f885f90ea2 0x96c00d8621148a))) (q (q (w 0x1b4200dc7430e5e 0x291624a84b11272 0x219253ec3dd0ff9 0xb3424b85050a0e) (w 0x171430186010bb2 0x29f454689790a6e 0x1d442e087390492 0x2a1422a85f10bf2)) (q (w 0x1c2439e87450e9e 0x1cbc1c1832b0e8e 0x141600d85a30e86 0x28f425c87270e81) (w 0x13141de83cb0e7e 0x1d0c3978747148a 0x16bc3a885a30e92 0x17e439c801b0a0a)))) (q (q (q (w 0x9c40768a208a0f 0x235c39d831904e6 0x173431885c1904a 0x118c2f2874113ae) (w 0x14142fc85930a0e 0x6c3a487470aae 0x2c05b88348a0b 0x6c2c885048a0f)) (q (w 0x291616488528a0b 0x1822517ca2f0e9d 0xb3c157847f0a56 0x125425886d1022e) (w 0x188c31085a30e92 0x17e426487390ea2 0x1d4431a874b07ba 0x18263978a2f0b5e))) (q (q (w 0x1412397c36f0901 0x17dc3a1801b0c12 0xf74536874a8037 0x18261bb8a408a0b) (w 0x28be16e811f02ad 0x27da53ec54312f1 0x15643184a8586de 0x2a564858630951b)) (q (w 0xecc54bc04d06fd 0x2a2439f4a998772 0x2a7619783a29537 0x15d42bd81fb0a99) (w 0x2a861428308953f 0x2a8e3a489f70e95 0x2a9620083fd13ad 0x25d61de83d912e9))))) (q (q (q (q (w 0x12542568a7f0da1 0x2762553c36f0e72 0x9c0b549d9859e 0x133c40389df0046) (w 0x2aa63a588d713ee 0x2aa4555ca8d0e91 0x25ac22e885b103a 0x1d2c29c89d90da2)) (q (w 0x1d0c39f836f0e72 0x17e42f887510bee 0x2aa63a4801b065a 0x299a556c81d0c61) (w 0x126c53f4aaf8b62 0x46c0d7818a9563 0x5ac0b382790092 0x5a402181549567))) (q (q (w 0x39c0c84ab5823a 0x2ace2cd8ab301da 0x3455bc2e9062d 0x9140c785150ae6) (w 0x2acc2d08a61047e 0x1b4255cc4c9156a 0x235c39d8ab91562 0x17c43a8801b05f2)) (q (w 0x1cfc1b785f90e72 0x18c43a485f70e86 0x107442d8427103a 0x2aa4263845d0852) (w 0x1d2439f8559154e 0x17dc3a185f9065a 0xb3c49e874a954f 0x14a43034aa98e92)))) (q (q (q (w 0x12544248aa88a53 0x131c25686d10ea2 0xb0424c86069553 0x86c32183170cd2) (w 0x1a4c2858509041e 0xf644ba85650ad2 0x1cf43a284c9077a 0x14e4165821b8e12)) (q (w 0x1d443a4874b1216 0x1d0c2fc87390be2 0x13224bac74f0bee 0x216c4ba8ab187ae) (w 0x10545538aa9084a 0x17e439c85f1065a 0x12e422e8a9a92eb 0x1d0c4ba8aa513ae))) (q (q (w 0x25d6196801b0bee 0x280240ec81d1555 0x2a441d24aa58936 0xe344358aac9523) (w 0x2dc2064aa78796 0x29e61e28a789553 0x56405682650199 0x2a12556c16702aa)) (q (w 0x12c44f44ab9899e 0xdbc435873e9577 0x251c2bc4abd86d6 0x4c006865c928f) (w 0xf7c5484abf8022 0x70c01d4a91877a 0xa4c03f82770387 0xedc51a80dd1112)))))) (q (q (q (q (q (w 0xdbc55e873f1372 0xe4c1c6801b0e92 0x3c406e89b8957b 0x125455e847e9583) (w 0x59c08788250e76 0x17e446b89751582 0x5045598806957b 0xf2c043800b0046)) (q (w 0x2af426489e907ba 0x2b040b581670092 0x11e44ba801b11ae 0x14a45534ab38bf2) (w 0xb3c24a836f0e7e 0x125423f84b10da2 0x6c25886d1022e 0x17c43a8874912ea))) (q (q (w 0x14a655985f90e72 0x133c0438023100d 0x5ac55689f7023a 0x29e437649f781e2) (w 0x1b444db846513ee 0x14e41b789d9103a 0x1a4c3a5890b0e7e 0xf7c1cb83dd0796)) (q (w 0x1d244ba832b0036 0x17e439c85f10ea2 0x14a426485291566 0x91407382728a53) (w 0x2cc076865c93ef 0x1ac556816b023a 0x11cc54883a50dda 0xef4294832b136e)))) (q (q (q (w 0x1b4448583970726 0xf2c39f836f13b2 0x1d2c29c85f90e72 0x17c43a8897507ba) (w 0x14445014a918e92 0x1d2c29c89d8954f 0x132425886d1154e 0x2012559c7510e92)) (q (w 0xa0432b48058472 0x14a45488ab2957b 0x6c2f885f90e72 0x3cc32e452992ea) (w 0x6fc1384a9181d6 0x14a42fb87429567 0x2b0620484528a53 0xd041dc896501d2))) (q (q (w 0x12ec39f86ed0796 0x2b0e3a189d70972 0x2b0a562c34708a5 0x6c4ba85290bee) (w 0x25d62348aae8a53 0x18d4319874b0e9e 0x14a400d832d14d6 0x18cc553874e94d7)) (q (w 0x21cc53687510e96 0x14a453585050036 0x14a453585050992 0x14a626885868a0b) (w 0x1cca536c2c1062d 0x1cce1eb873f0972 0x1d22245c48b12f1 0x12e454d4aaf9246))))) (q (q (q (q (w 0x11f254dc74313ae 0xa8c55f45838b06 0x3c446b4ac3853e 0x1254557874a958f) (w 0x14143a6874f0b4a 0x2b2619684ab0ea2 0x170c1f885290e91 0x14143a6874f0b4a)) (q (w 0x66c29245298e8e 0x2b2e4bc8a9f13e6 0x1d0451e83d70915 0x107c21284950a52) (w 0x1d3c2d2849f0e86 0x12ac3a885050e9a 0x2952245cac9065a 0x12543a083f107ae))) (q (q (w 0x1d2426585050e9a 0xcb424f8743084a 0xdbc50c45299592 0xcbc3a484cb0ab2) (w 0x14a454484490e7e 0x1d0c20f84250916 0x2b2a245c32d093e 0x122c54d8a8307ae)) (q (w 0x107c25584251592 0x11f2245c32d093e 0x14e45184529822e 0x1d2c3a4890b0996) (w 0x155c3364a318ea2 0x241a683b88cdb 0x2a0e1bf8a55809a 0x1ccc336873f1482)))) (q (q (q (w 0x299c3a3874909a2 0x12ac3a085cb1462 0x14143a6849f0e86 0x10ac24585e90a02) (w 0x28b2399c32d084a 0x45c16786050b06 0x15962a985648b07 0x14e42b283bd0995)) (q (w 0x254c544873f0e92 0x15962f485010e96 0x1d24268855709d1 0x159453387470b92) (w 0x107c3998449065e 0x14143a684ab0ea2 0x10ac24585e90a02 0x2482245c32d084a))) (q (q (w 0x1cce2d285658936 0x28c607680e70cb9 0x1d3c2d285650e75 0x5a407389648acb) (w 0x23bc08f8a9b82ce 0x1d1a564c73b104a 0x16943fe4acb94c2 0x2b362e1890e8ffb)) (q (w 0x1432567c5530c61 0x295a286c6470cee 0x1ec0b5467787e2 0x2b462d28a7494af) (w 0xc32569c4d10a5d 0x14e43014ad584f6 0x149c0e58a3895af 0x2b6e076816a95b3))))))))) (q (q (q (q (q (q (q (q (w 0xe8e2ac836f0745 0x2a3256ec5f50ea1 0x122c2634adf8b86 0x24e624d893895c3) (w 0x1202571c0d102d5 0x1bb41b68167021e 0xcc406880d501a6 0x1d1421b843b066a)) (q (w 0x1d041f885c30e12 0x11543a784150e7e 0x2b8422e846b0d66 0x34e282874d065a) (w 0x14ee29e853b10c9 0x9fc14385090436 0x1cf43a285dd0bb2 0x13241eb874b0e12))) (q (q (w 0x1d3c2e184150b4a 0x2b8423586b308aa 0x34c282874d065a 0xc6210dc62d0916) (w 0x9fe13d85d71332 0xc6418a81f70465 0x6b40b5826d0a7b 0x1d1c40384f7075e)) (q (w 0x1d2c3a785010a06 0x176413f85de8baf 0x17d426a88d70bae 0x1d3c2e1821b0ea2) (w 0x1d3457083bd08aa 0xf5c3a583d90a0a 0x18b424584c901a6 0x17d42b287508437)))) (q (q (q (w 0x1cec56488250da2 0x34c282874d0436 0x1d344f5874e8437 0x34c1eb821b1216) (w 0x34e24584c90a0a 0x1d3c3fe8ad914c1 0x96400982468437 0xc542e081f70452)) (q (w 0x140413d8a610632 0x1d342e185d90bba 0x86c412873b0a0a 0x1d342d288250e76) (w 0x1564318874f0a0a 0x14143a685c30e7e 0x4bc32e421b8e9e 0x124c50f827f8266))) (q (q (w 0x1ff440383ab068a 0x1d4410d83d71216 0x17ec2f9874909aa 0x122c26480d30e86) (w 0x14143a6874f0b86 0x2b8422e841d08aa 0xb244f840d3865a 0x9fc249421b850a)) (q (w 0x1ff440383ab068a 0x17cc1eb84d50ea2 0x10744eb88cb13a2 0x131c264845508ba) (w 0x122c19685050e9a 0xc5a069c0d30e9e 0x18c213fc22305b6 0x144453043ab8b96))))) (q (q (q (q (w 0x1596136844c8917 0x2b822c1c49b0b05 0x34e19680d308d2 0x17ba2e0c469098d) (w 0x126c23e45d7852a 0x2f428347098226 0x1d1614983148a0f 0x3f60b380fd02a9)) (q (w 0x21960ac80af0199 0x8ca4ccc72b0e91 0xc5418c81f70392 0x114a50fc8890526) (w 0x170c5554ac98046 0x1a56cc74d0e9e 0xc941fc4007866a 0x2b4e1b78ad2864b))) (q (q (w 0x11ea570c0df0899 0xbb418b4ae587da 0x112405b841095cf 0x144c27a4ae988a2) (w 0x8b418b4aeb867a 0xd6c1ab857495db 0x2bc62f9875095df 0x19e2562c0f31589)) (q (w 0xcf42244af38c86 0x248e2d2892295eb 0x2bde27f835b09ed 0x114257cc27b0611) (w 0xcfc1964afb868e 0x2bfe05c827295fb 0x2a7a580c9a10991 0x8741834b0386ca)))) (q (q (q (w 0x16ac2d4853b0506 0x43210ec6070c0a 0x54618a810b02a2 0x34a141c97d1601) (w 0x25f626283e307ba 0x2c16194835715d1 0x2c1e194833d15d1 0x2c261938513153d)) (q (w 0xfb420289990e85 0x132c24a83570892 0x2b642828461098e 0xcd41b6481d903a) (w 0x2666121827086db 0x42c08680ad019d 0x2b661b783a4815b 0x1a0a585c9010619))) (q (q (w 0x129c1964b0d8c86 0x19540ee44a78952 0x172431841dd8c92 0x26b2587c7470953) (w 0xa541894b1186b6 0x9dc12b82469627 0x3b40d78b1584f2 0x11440358a8e962f)) (q (w 0x146c1964a8f82da 0x119c22f832c9633 0x2c760798afa9637 0x2c7e27a835914c1) (w 0x11b623a846d0659 0x299c23ac42b1359 0xe4c3f64b218a22 0x146c4d647ed884a)))))) (q (q (q (q (q (w 0x145c4d64b238652 0x114413684fa964b 0x16e414785ea964f 0xcf459385ee9653) (w 0xca41b089ac9657 0xcac52389ac965b 0x1d2429c8b2d01a6 0x13143a583bd0aa6)) (q (w 0x25f63a8881d12fa 0x1d1c2ae84a90e99 0x127c25080d3164a 0x17cc40e874312fa) (w 0x172c55544a98e86 0x12a44bec4630e82 0x9e2254c74d103a 0xa3c2f64a478482))) (q (q (w 0x2cc614c85ee965f 0x2cce194832b01a5 0x230e2ae85531185 0x2cd61c5838d1495) (w 0x2cde291819d0b7d 0x34a54ec3bd1539 0x2ccc40e8b25136e 0xccc57487409673)) (q (w 0x14bc29b8a1d065e 0x17242688aa31342 0x11e43a88b390e8e 0x1d241b785590e9a) (w 0x2ba2297cb330952 0x172c3a08a4b153a 0x1d3428b88731556 0x1d241b7855908f2)))) (q (q (q (w 0x20742978b330952 0xcbc50c8a4a943b 0x1d045838b2710e6 0x28742f78aab0b96) (w 0x156426a84790e9a 0x2074254874906de 0x1d242ac8b0f0a5e 0x9c4ef44a98e9a)) (q (w 0x28662e486768a5f 0x20743a6897d0951 0x25f62d98b2e8953 0x132a50ec35f1611) (w 0x12a4282846f06c2 0xb6c1894a9d903a 0x168c55787509547 0x14142378a9d0bd2))) (q (q (w 0x2a7a54ec81d0952 0x1d2c4d08aab8a36 0x14141938b33153a 0x131a54ec81d0952) (w 0x141424a881d08de 0x12a42f88a9d0952 0x207603f81688953 0x13d254ec1cb0a45)) (q (w 0xfc421b4aaf8682 0xecc1ac8a40961f 0x2cbe26884e8964f 0x11422ddc5bb0bd9) (w 0x254a404c3431012 0xeea59cc3290b6e 0x1e432e4b3b80f2 0x144447e4b3d80fa))))) (q (q (q (q (w 0x20ac3a34b3f8a3a 0xca419b8ae89057 0x2d0e0758a0c9683 0x2afa5a2c5c31529) (w 0x159a5a3c2eb05ce 0xa5418a4b49841e 0x199c34085ac9697 0x1a061c689888ccf)) (q (w 0x11324c4cb0d0b59 0x15d2586c40901d6 0x14444358b4d871e 0xf344a84b4f879a) (w 0xcb41e98aaa92a3 0x265e1e989969557 0xee25a8c1c70af5 0x2a5e1a0886b152e))) (q (q (w 0x22da5a9c3371531 0x7fc18b48b7871e 0x2a7a5aac2230af2 0x22dc4bc4b4d969a) (w 0x2a641ad8a9e916f 0x2d5e1e983270bee 0x2aba5acc38d135d 0xec42494b5b8a22)) (q (w 0x24401d4b5d88a6 0x298e0d78a6296bf 0x2d860d7834509f9 0x2a225b1c41d0821) (w 0x2d961a08451016e 0x2d9e05d80b31419 0x2da627a8365100d 0x2dae28c82990bd5)))) (q (q (q (w 0x10ea5b6c33b0771 0x17e43a64b6f87e2 0x172c06a8b6e96e3 0x2dd61ac8a9896e7) (w 0x4e42644b77864e 0x2de6254873f1666 0x2a625bdc0e702cd 0x34c2658359094a)) (q (w 0x2ccc09c8b790962 0x1d025bcc4a90e7e 0x2df62bf85cb1682 0xd043a789790ff9) (w 0x1cfc599813908c6 0x2c3a3fec4550952 0x1ff43a08b7f8b96 0xc9c4698399065e))) (q (q (w 0x132c2648455096a 0x12a439f8b330272 0x1ff65bc87510e86 0x2a563a085cb1529) (w 0x170c435882f0e8d 0x118c4d1874f06ee 0x12a439f8b330272 0x2d165a2874e905f)) (q (w 0x20be3fe882f1529 0x2ccc09c8b0301a5 0x2ccc09c882f132a 0x20be3fe84a90e7e) (w 0xcdc1d984830891 0x12a439f8b330272 0x29ba241c4a101a6 0x131424187410b96))))))) (q (q (q (q (q (q (w 0x12a439f8b330272 0x2d12241c7fd105e 0x34c2bf8483164a 0x4e441784c50942) (w 0x1ff4254873f1666 0x12341be8a908907 0x2ccc09c83370766 0x128406984a90e7e)) (q (w 0x29be2bf8b22891b 0x1fc42c384330bb1 0x1d1c280855709a2 0x16943a48b091406) (w 0x1d042e58a6f0e9e 0x12840698483091a 0x4e43fe882f098a 0x1d44254873f1666))) (q (q (w 0x4e425a84c88867 0x2de4254873f1666 0x10cc3a68505064e 0x10ce219874d0bee) (w 0x21ba241c8730991 0x12a439f84331666 0x1cfc599813916ee 0x185c2f4448d8952)) (q (w 0x2a6419c882a8fe3 0x21cc2578b7d0e92 0x4e43a6848d098a 0x10cc254873f1666) (w 0x10cc2f984330be2 0x12365a383148867 0x1d02254c42b0659 0x1d1c22a84631432)))) (q (q (q (w 0x146c288801b0e9a 0x18d43a586330e9e 0x1cfc3a184cb0866 0x135433b8aca8037) (w 0x118c2d987410e9a 0x17bc2f5845508de 0x88c1148ac3157e 0x1d0c30e801b0af6)) (q (w 0x1d3c31a874b0e7e 0x10cc31b873b0c66 0x45c391401b8ea2 0x29dc16d87410e72) (w 0x1b4418b83191586 0x131c24a84ad083e 0x1cec3a185730a22 0x1d3c4d084690c6e))) (q (q (w 0xf74535874d0c66 0x18d43a5801b07c6 0x17a233bc4330ea2 0x18cc3a784691456) (w 0x6c4d086770866 0x10cc3a886350e96 0x132423788728037 0x1d3c00d86778996)) (q (w 0xc623fec4330c72 0x178430d8b470396 0x28643a3482b8bce 0x1d0439f84d514c2) (w 0xe54415882f8e9a 0x216c23187ed0a0a 0x131a415c45506be 0x1cec415886f90e6))))) (q (q (q (q (w 0x1d2c31c874f0c7a 0x18342634a2b8866 0x18e43a785e914d7 0x20ac51583610866) (w 0x18f43a7873b0ffa 0x10cc3a1874b0c72 0xfc423d47fd8036 0x120e1b284829057)) (q (w 0x120c2ba86110991 0x120e3fe801b0996 0x15b430d8a39168d 0x18ec39d882f0ae6) (w 0x216c213845d0e9e 0x12ac1ee843308aa 0x131c1f185051342 0x1ff424189a10956))) (q (q (w 0x15d200dc7430036 0x2c9a241c32d0732 0xe343fec3991516 0x28ae23184c9105f) (w 0xf5c319874f10b6 0x6c21986350e96 0x18d43a583d70996 0x28e6219801b0ea2)) (q (w 0x11bc42d887310d9 0x2a4651c801b10db 0x1d2a54aca0f09fd 0x1d3c00d86391562) (w 0x2ddc43984331522 0x1d3c31c874b07ae 0x28e400d84331522 0x6e00d8a3910d2)))) (q (q (q (w 0x2c0251cc51109e9 0x1d3c42d84690942 0x2bc431a86330e96 0x216a548c01b0866) (w 0xf2c42d4995932a 0x2b2e2fb89ac9587 0x18cc3a5874f0a36 0x12843a8832d0c6a)) (q (w 0x10cc26284a3093e 0x2682578ca910036 0x2bc431a874b1326 0x10cc3a88a910036) (w 0x264e15185ee8867 0x6e00d85f30865 0x17ac219c4270b7d 0x2bc613385ea9523))) (q (q (w 0x24ea592c0dd02d5 0x2dc0c54b458c46 0xd0c2284b79804a 0x2e06232845096fb) (w 0x20325c1c2850d21 0x269c1a18451083a 0x1424285853a970b 0x260e2a789828a17)) (q (w 0x18125c3c2170615 0x94e168830904a6 0x2e2625884ad0659 0x9f41844b8b898a) (w 0x17dc54c4b8d8586 0x2e4610a8a44971f 0x10325c9c3d7076d 0x10944c74b95883a)))))) (q (q (q (q (q (w 0x2e5e1958b00931f 0x5a25ccc54310b5 0x10745544b9b823e 0x2e761c5837e9553) (w 0x13225cfc9cb08ed 0xa7418a4ba187b2 0x88455b4ba385ca 0x155417f8630956f)) (q (w 0x2e9e55d89fc974b 0xc525d4c12302ad 0x72400e4bab85ca 0x2ea200ec09d0142) (w 0x2bc0ae40c98192 0xda450540af82b2 0x15e25d4c0a503a2 0xe644bc4bad83ee))) (q (q (w 0x2dbe2e58b6e975f 0x5540ab81fd00cd 0x2ece08b86ce9763 0x109450e8aa708ed) (w 0x2ede1b7847e976b 0xee25dcc1db0a61 0x82a5ddc34300fa 0x1242494bbd8346)) (q (w 0xdf41d983bb0fda 0x11d623a85e8977f 0x2cde4d68b3712a5 0x11425e0c21f0ad5) (w 0x13fa5e1c44916f2 0x18bc1054bc589aa 0x2d8c2284bc78c56 0x2f2e1a189a71793)))) (q (q (q (w 0xee25e6c0b5031d 0x21141dc4b9d973a 0x2f3e10f8a44908b 0x2f1a4f2c17f13c9) (w 0x10742284bc780d6 0x14d25e8c343134e 0x20c56d4bd386d6 0x9dc145824695b7)) (q (w 0x3a40b34bd584f2 0x1af407486b097af 0x2f6e1a084fe97b3 0xcb25eec13302d1) (w 0x91c1394bdf867a 0x2c5447e819d0382 0x69c0d2893297c3 0x69e10c8694834b))) (q (q (w 0x159a499c337166d 0x2f962f78be38a02 0x2832327c64f0c89 0x21161a0898b108a) (w 0x2f9e20e84411019 0x13f25f4c379076d 0xd942284beb8682 0x24b25f6c57515de)) (q (w 0x2fbe229844d0046 0x2fc65f080211629 0x13fa0f1c04b03c5 0x8225f9c0210046) (w 0x9ec4084bf5842e 0xffc212844c97ef 0xc9c41b8b5297f3 0x2fee2df85ea96a7))))) (q (q (q (q (w 0x2ff607680e710a1 0x18844294bff82da 0x9c40768bcc9803 0xcec4af4bcd84ee) (w 0x2a7c1ad83b88677 0x144427b495f87a6 0x66c0df894a9807 0x9c407688fd033a)) (q (w 0x12b409c494b84e6 0x12c42644c058996 0x301e23589fd0272 0x2442604c06b0415) (w 0x1a0426449118106 0x303636787b09817 0x9ca607c2150615 0x21644cdc0e71336))) (q (q (w 0x20c012816a9823 0x21645e68c110e3e 0x14c2608c4b71376 0x4c389453189a2) (w 0x21b44344c13801a 0x3b4073871290db 0x7fc6094c1590b2 0x305e19c88729827)) (q (w 0x2e413c81a3178d 0x12dc43a887902ce 0x26ec60a816b0106 0x304c2bc4bc790b2) (w 0x2774145831707ae 0x83c10a82190ee2 0x304413c81c1178e 0x21d443c81670172)))) (q (q (q (w 0x5ac03f869f0106 0x12dc42c89bb182a 0x21e61bf83ba90eb 0x2f1e2638ac30991) (w 0x1912608c38d06fd 0x3042b4863f0a7e 0x3e41e3802d0186 0x18ac310803101f6)) (q (w 0x30e1ad834c8063 0x216a07cc2030021 0x10ac4b943c797d2 0x132c1de81390ad6) (w 0x115422d87b7178e 0x26ec25b862b0c42 0x1e1438e87ad0062 0x21d40408ae3007e))) (q (q (w 0x5ec42c84b71376 0x10ac2f640318432 0x132a29fc1391586 0x2045e3853f078e) (w 0x91a29fc9bb10b2 0x229417a82710be2 0x5a40fb819d037e 0x1dc418a83190a7a)) (q (w 0x9ec29f87b7050a 0x2425b85630062 0x216443a8081001e 0xc604581451376) (w 0xedc212835907a9 0xf5c1dc84cb0992 0x275431089e48a7f 0x8640048169114a)))))))) (q (q (q (q (q (q (q (w 0x2164040853f13ba 0x1e164dd84b710ea 0xa543db845b005d 0x1e143b8853d096e) (w 0x22c0bd80310366 0x204571853f13ba 0x216425b89bb10ea 0xc600e81b0805f)) (q (w 0x114017869f07b2 0x12dc07b8169009e 0x26ec42c88750102 0x229460689d4805f) (w 0x1ee40048169021e 0x26ec42c808110e2 0x21d425b802f0d7e 0x6ce08e8168805f))) (q (q (w 0x21d4040802f0dba 0x275c25b89bb10b2 0x18bc31087fe805f 0x45406081468a7f) (w 0x1e1626885888183 0x2f023d6c51b0ae9 0x1ffe2a9863d078a 0x1a3a43ac3c513d9)) (q (w 0x1a6a4b9c07300ea 0x25ce4b986f500de 0x21fa571c8d50035 0xf142b54bc188c6) (w 0x303608f816697d3 0x1d8c38081110dc5 0x30660e385ea9827 0x1db260dc63d0fb9)))) (q (q (q (w 0x1d43784c1d842e 0x3433d4c1f8eda 0x343874c218022 0x1042611c0130022) (w 0x1982243c487083e 0x260a612c00d0022 0x4c6124c27878a 0x276e16a89da984b)) (q (w 0x229a614c01310c1 0x30a2453c6290c46 0x309a614c00d0022 0xa4c4774c2b8c46) (w 0x1dec2d28784985b 0x30c606e8278985f 0xbfc3a989b5185d 0x30c411c86290e76))) (q (q (w 0x30b414d80dd0efa 0x1d4a617c2930eea 0x1dec2fc8c319032 0x30d614985a51867) (w 0x13b261bc5f90ea5 0x13b631686290666 0x2b8261cc6290b0d 0xfb42298981125a)) (q (w 0x1344276876f1872 0x30cc1ce81a30eea 0x30d46178c2d01ba 0x255447e44ed8526) (w 0x30ce01088fc925b 0x374276892d0ed9 0xa4c61781c1185a 0x13b414d877c89db))))) (q (q (q (q (w 0x4c443044ed8526 0xbfc3a9492d825a 0x30be0d7873b125a 0x13b46168293109e) (w 0xae1a2802a986b 0x59a1a4caf70691 0x13fc0118c39925a 0x13b461a89b509aa)) (q (w 0xa4c3a98293185a 0x30b406e82931032 0x30b2276cc2d164a 0xccc3b7481982ce) (w 0x13b43bb4c358eea 0x17d461844ed8526 0x13b614984ed0efe 0x229a61dc41f0819))) (q (q (w 0x37440c48a78b4a 0x2b3456e4819985a 0x2ccc067810708aa 0x2b763a6874f04f6) (w 0x2b7261ecac517dd 0x188c00c8021136a 0x197414d80dd051a 0x209408f812d0262)) (q (w 0x13b417d8819185a 0x13b661680dd02d6 0x5aa40cc4050281 0x28346194add81e2) (w 0xf7c03180a4985b 0xa2c00989a30442 0x21c276835d089a 0x9e456e81c1185a)))) (q (q (q (w 0x221405d84530172 0x2094617406381e2 0x2b746168bef00c6 0x2e405d82790382) (w 0x5aa031c0f1110a 0x18e07880630092 0x15ea0e0c8251861 0xf141d3435d9342)) (q (w 0x3c4031816697df 0x5ac2ce8c3c80c7 0x2c13c8bd512aa 0x2f5607880630382) (w 0x3c45ea802102d5 0x19d40d0406380c6 0x46c5eb41a18c86 0x13241cb815c8ceb))) (q (q (w 0x4b45eb4bd58962 0x30b6078888497af 0x30be5b285e7155d 0x22121ffc3ff0659) (w 0x30c6078807700f6 0x5b2619c5f90821 0x30ca61fc0ef0046 0x8c2298451083a)) (q (w 0x17ec5eb80ef02d6 0x25864b087989867 0x12d2619cc3300c5 0x59a620c4c7136e) (w 0x31160988c4381e2 0x18c5eb8c33185a 0x7860f082be80c7 0xc52619c4250969)))))) (q (q (q (q (q (w 0x31266128c4785b2 0x272c19383290969 0x313615183189897 0x313e29c86230c05) (w 0x248a628c5390dfd 0x314e31184c9092a 0x13da62ac455098d 0x31662fc8c5789aa)) (q (w 0x316e1ef83e50659 0x17ac2f6836514e1 0x109c1948a7298bb 0x15aa539cc5d0b7e) (w 0xa6c44a4c5f8aaa 0x1e403e866098c3 0x8941158c2498c7 0x319e16f831298cb))) (q (q (w 0x2c2619489a11611 0x1312634c4b913d5 0x14745984c6b9342 0x31be2dc85e898db) (w 0x29664398a590c35 0x31c628d85b904be 0x17b2639c3f10a51 0x30942dc8c6f18e2)) (q (w 0x21cc5804c6f98da 0xfc42c64c7188d2 0x31bc28d8c7098eb 0x1fb45cc857498e3) (w 0x306263bcc7118de 0x182e2ba857b0c16 0x71c2f585b71341 0x2e642bb460b8c16)))) (q (q (q (w 0x31c46378c250c16 0x186c12f85ea8c17 0x31dc3058b990b72 0xcb2305cc6f18e2) (w 0x10ac6204b9987ce 0x1c9c37f4c19898e 0x172427447278972 0x2ba4005834a89d3)) (q (w 0xd942934c6f8822 0x1812638c5e7039e 0x2d241894c77892a 0xbc40cf82f298f3) (w 0xbce14a8aa285e3 0x29041a6838d1531 0x31f614a827098f7 0x31fe3b3845b0d69))) (q (q (w 0x23fa640c3610a4d 0xa4418c4c8383fe 0x321e4db832c990b 0x12a24d2c0e71349) (w 0x132c4db84c706c2 0x32262f685ef0953 0x322e194832b07d5 0x323609781330315)) (q (w 0x1132647c36f0fad 0xdec2494c918176 0xd6c51e437b8942 0x2d41234c938892) (w 0x131264ac27704e2 0x152c30d4c97877a 0x20da2a5c32b0956 0x1d3c22d874101e2))))) (q (q (q (q (w 0x132c19683610bae 0x1acc22a8b33136e 0x188c15581c111ae 0xd8c2654c9985fe) (w 0x2ccc4db8889065a 0x188c15584550382 0xaac46b8c9905fe 0xba41728c249933)) (q (w 0xc9c4fe88569937 0x8a41118c24993b 0xf5c1f48972993f 0xa8c14f8c249943) (w 0x325415a82709947 0x257e193895e994b 0x1ff2653c21f0ad1 0x268c26547fd8d02))) (q (q (w 0x32ae08886ce9953 0x32b64d08c5b0465 0x32be16781110559 0x2082658c55b0c61) (w 0x10c401748218ab6 0x15c60fd8570805f 0x121a554c4431551 0x158446144878176)) (q (w 0x2ff60788bfc9187 0x2912631c07f18c5 0x18d44c14a458c6e 0x32617080c89307) (w 0x1eb2528c01314a1 0x18cc49d43d387a6 0x24f631a893c9277 0x295a5b7c4b716dd)))) (q (q (q (w 0x12e45004cb381b6 0x1c2625d87089403 0x2c12552c4b91549 0x12e450c4b0586be) (w 0x2dde1af8b769433 0x2ffa5c6c2f91719 0x154c5f44bff9052 0x234e19588d297d3)) (q (w 0xc92566c6331599 0x2c58b4325863e 0x199e26f8666962f 0x2fd25e7c63d179d) (w 0x7c61e4bf585f6 0x26160048984987b 0x182265ac63313d5 0x18cc3994609864e))) (q (q (w 0x29e62608a788e67 0x14ea65bc6370c09 0x12dc240453b89ba 0x32ee25b847a9973) (w 0x94a285c4db0a15 0x12ec5b942538c6e 0x32f617d820896e7 0x69265fc2f90c61)) (q (w 0x12fc52741838306 0x276e31e89da834b 0x2042527c55918d1 0x18ec4a34c6985f6) (w 0x27fe31d89fe928f 0x2dfa5f2c63517c9 0x119c5a04b7f896e 0x2ee62ad8bb89983))))))) (q (q (q (q (q (q (w 0x2b2a491c6391245 0x18dc5c84acb8be6 0x28162ac8a049723 0x29e2546c4b91519) (w 0x12dc5874a798aa6 0x32fe31b8cbe961f 0x31a225bc4b71055 0x7c564482b8c7a)) (q (w 0x24005813a9593 0x31a616a8cb68277 0x13d2512c5511449 0x126c49d4cb789aa) (w 0x15e40ff8abe9987 0xa542ef874e998b 0x331e314862304f6 0x332614582e70625))) (q (q (w 0x2a4a665c0c30765 0xc9c2a64ccd90b6 0x33462f98770999f 0x24ea669c85b0995) (w 0xaac0e04cd5859e 0x336612c827299af 0x336e148828b157d 0x3376123800b11f9)) (q (w 0xc6266fc259194a 0xccc3e74ce1852a 0xf8c0694ce38f3a 0xa4414a8cc51372) (w 0xc5c44184ed00c6 0x335c17f86230632 0x33961a58450998b 0x235a673c9670aed)))) (q (q (q (w 0x9da662ccc50556 0x333c2924ce9803e 0x33ae08d8b7a999f 0x9e25f7c33317dd) (w 0x335a676c0e7048a 0x440c54cef99c2 0x13dc57b852699e3 0x1f3c28187e295ef)) (q (w 0x107c1f584c499e7 0x24f267ac3290656 0x24f43a44cf78936 0x34c4e5849519f3) (w 0x13b403182c11372 0x335c3118319062e 0x33143a582ab11ae 0x336a662c2ff19de))) (q (q (w 0x1d4418c831705d6 0x331617f8cd7198a 0x143a036c06d011d 0x336c18a4af395e6) (w 0x3314107898299af 0xd645c7874c99df 0xf142658c530e7e 0x1d3c3a48cef077a)) (q (w 0x13b403189b901a6 0xbe439d8623052a 0x2e3e15588d705fe 0x1d34587832f196d) (w 0x1d4425187430be2 0x26e406989cb171e 0x13b414a80630e82 0x7dc11083150d26))))) (q (q (q (q (w 0x14046628c990c52 0xaac46b82f90e76 0x3252587c2ff0c46 0x314e0df8b8f8be2) (w 0xc546628b4705ce 0xbfc17c873b0556 0xc541608cf8968f 0x1cec66d8b470ea2)) (q (w 0x3292677c2ff05f2 0x6fc64a4cf9837e 0x1414656819d19f7 0x33bc24a84c91396) (w 0x188c5998b0f19b6 0xbe439d82ab198a 0x268454f4b0f85fe 0x9cc56380dd1372))) (q (q (w 0xc5413382590bd6 0x235c3118b33091a 0x2afc66d85010556 0x2c3c3a582230452) (w 0xbfc66282f90e76 0x2c045da84ca961f 0x9cc56380dd1342 0x2ccc246831504b2)) (q (w 0x1cec15588d70c46 0x2ed60ce82ff05f2 0x33ba67ec0451309 0x15ac1de84c9092a) (w 0x188c0cf8bb50e96 0xbfc662820f0c5a 0x2d1c17a4bb5961e 0xaac662831503ee)))) (q (q (q (w 0x2d1e17f82f90e76 0xbe439d8c99198d 0x2ed45a34c9985fe 0x28c25a3cb0f1932) (w 0x9dc0668495156a 0x7240df888919de 0x266c18a81f7157e 0x1cec5a38cc51756)) (q (w 0xaac46b874b05f2 0x326417f86231666 0x2eac55f4b0f961e 0x2c3c111822919b6) (w 0xbe439d8cc5168e 0x9644a54b0f85fe 0x2c3c4a5c48d062a 0x336c1148abf1756))) (q (q (w 0xbe439d8cc50446 0x2d1e17f82ab11ae 0x252a5dac0830675 0x252e0ce828b1756) (w 0xbe439d8b0f18a6 0xaac17f8cc511ae 0x6fc64a85051896 0xbe439d8b0f1296)) (q (w 0xbfc1558cc511ae 0x331c4e38abe998f 0xbe439d8b0f1296 0xaac17f8cc511ae) (w 0x1ac5f788a0938f 0x2b1c08e874102d2 0x6fc3498277179a 0xc540fb8abf044e)))))) (q (q (q (q (q (w 0x1d1c317862d138e 0x2c3c5a3894b0e96 0x331446b82f90e76 0x3262349c2ab05fe) (w 0x228614a874f0a06 0x1d1c17c873b0d26 0xbfc5a3874b161e 0x33a402180868d27)) (q (w 0x22245bd8aad12ca 0x6fc2528121142e 0x2afc17a82270392 0xc542f9894b03ee) (w 0x1d2c3498b331142 0x235c6628623168e 0x1d1c17c873b0556 0x2f3217cc2ff161e))) (q (q (w 0x32e217fc0ed0316 0x974139469387e2 0xb9c18a48a18bd6 0x1f2c28187de9297) (w 0x440098686938f 0xd2427f4ac7801a 0x2bfe0738afe8693 0x2c3e2f582670629)) (q (w 0x2d1e3d385a50f55 0x14ca2dac5b50b41 0xda401e4bef86de 0x326611182f286d3) (w 0x327e64f8303157d 0x78600780b303c1 0x32e61458c4711ad 0x327a662c0e504e5)))) (q (q (q (w 0x327e65c82230452 0xa4466d83031849 0x32e446b831904fe 0xc0c3a84c9f993e) (w 0x12c44d14cb98e0e 0x20dc1368c58998f 0x1d1c26589b701a6 0x116c28085030e82)) (q (w 0x188c2ee85db08aa 0x327c3a588d70c52 0x6fc4cc8ca498b3 0x33be0fb82d9157e) (w 0x235c67fc319062a 0x340e2818be89a03 0x33fa62ccc591a01 0x31643594cff89da))) (q (q (w 0x17aa62cc8d719fe 0x1d242df853917c6 0x1d2c316819f0bf2 0x83c14a86231666) (w 0x72c4cc8bfa97c7 0x2afa5fdc19d037e 0x2ccc5f18bfb188e 0x32925f1c2950c46)) (q (w 0x2ccc2df85eb038a 0x33fe16c82950c46 0x2664282846f1115 0xbcc16c8abf19fe) (w 0xbce14a8be31626 0x32e43a58c4f0e91 0x316413d83130582 0x235c65c82f30e9e))))) (q (q (q (q (w 0x33bc46b488b993e 0x33be1e2898297c7 0x14ea5f1cbe30629 0x14e42b343c98792) (w 0x9ec5f1888a8a77 0x235c179874f18b2 0x311a179ccb9193e 0x89c1108abf19b6)) (q (w 0xc5c16d8cda9117 0x222e4458be38632 0xa543a785a516e1 0x1d3c2d2874c96e3) (w 0x14f40df8bfb1332 0x2ccc4458be316e2 0x235c65c82f30c46 0x169461042f3993e))) (q (q (w 0x44009868710be 0x194101488b801a 0x4c0c840658a92 0x2942101c00d0022) (w 0x4c0c54549847a 0x16fa5f1c01116e3 0xf143cc4bfb8842 0x16943ec4c598d4e)) (q (w 0x2a943e84cb98fba 0x1f743d987970dc6 0x126c3db4cdb8e02 0x64c32f4cff8dce) (w 0x18bc314843e8cbf 0x34162158b369a03 0x24f2683c4051465 0x8f415f4d0985aa)))) (q (w 0x89c2a44d0b85c2 0x31443804d0d8442 0xb7409182be98a3 0x266401282729a1f) (w 0x15241394d118486 0x9c20d5c0250356 0x344e6128549051e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,136127403826747570550662301185919206703114),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(13,6308741166),(14,7674741834561635860620),(21,69823103782471361639809159),(23,14630510679),(24,515045625707084013109853143180),(49,118209916428351),(50,41875550150666088433361839619449159818),(54,24181431194046605044023303),(86,65289816507438526236926088),(87,990895282651816076),(88,116560246309013),(96,27808651428791457931272211),(97,1049465171377447046),(98,14497259731),(100,990894734506696851),(105,112163608854574),(124,584364524697841970863217410187),(126,66498926681891257304948876),(155,12885680192),(156,14228791503),(157,837756402579759239),(158,981886983952629915),(159,116562259992776),(165,954867036932235413),(166,121508115734677),(168,8154433764214355206280),(193,2089335797133173826439968242941962),(197,91819019944070),(198,94018043199622),(199,98416089710726),(200,124804368777350),(201,14794739135668052885538),(202,92918531571846),(203,95117554827398),(204,99515601338502),(208,282281160255261575416230772770),(210,4353827965996116467737),(211,6862837375892594237487),(212,1324114368224616454),(213,842274296932130951),(216,932356186828955793),(217,87421711663243),(224,12886425663),(225,900811744359817350),(238,2150183021712667094620374800023562),(239,10994736881380184383498),(240,6936818042713188524179),(241,12483649679),(257,124806650757288),(265,544997684566941737),(269,37783396267791064020287513),(270,1427417853996285946437898680736810225338122274),(282,131954281685136),(283,941366134929875094),(285,1378164161628233746),(291,1089973376486105234),(297,4612100385331395076128),(301,1884387),(319,132504104689837),(321,16175038679),(324,297135834677144667480610062360),(344,3357586677030984171551),(357,563016481123033141),(376,1135012671898730652),(377,1135013219573162030),(380,516155),(383,828749752745214090),(384,270248416054075421),(402,282280555275775397087943393298),(413,1085481323139809415),(420,8523413693231168536710),(430,132506722140336),(436,1049431082355728518),(438,16617195862012337906097615703833329682),(440,127007620407462),(441,12175328513094859710474),(442,12175328519691929477130),(445,986403780873633931),(448,1085489020191482032),(465,3948026620171965292614),(469,4722884457306241294398),(483,9187455944189598089355),(484,20771479616320842147974504603294384145),(487,116562259992721),(489,1121528814205788361),(490,954876934080757899),(508,12470512451469814947858),(511,968389932053233811),(513,132505044336838),(537,1135041812513890484),(566,136903761952921),(570,9298280542513307295960),(577,8892375600151817486536),(579,133055739748507),(581,75264524642109967228846280),(582,1139516820946223150),(595,121510733349021),(596,16443580632),(603,517964540790104138),(617,136355079839911),(618,1982691),(619,134702658117778),(628,4243246590093725286470),(630,12416393279),(642,16309092398),(643,15436767379),(645,2535600816102142132265419658395682),(646,2271889873848535090615370251567138),(647,13282196222757367775272),(660,3468402267056396263453),(663,977398780709626007),(664,4243246592293017018410),(669,38690238422653799192395824),(670,1080970025790406800),(671,4464539943539661078553),(672,13429734148749316948012),(676,102816351092904),(677,9335151511561802580140),(690,972895731106390183),(696,15906513073),(705,316950433232094832885995364381),(726,13724918087124272185396),(730,8966135550450710519986),(733,1121515068766748853),(734,1117027414004408500),(736,16711909589),(747,136904768684225),(772,8486488679886492393677),(773,9335174030106943537182),(799,14351864145614343323654),(800,8486466158039661658246),(801,15089887040847405711394),(802,14315123789751604543522),(803,14499591230488700059682),(804,14647165183078376472610),(805,3186983),(806,87421510426771),(807,11031603344631304355874),(809,3285357),(811,34458075442046894512341010),(813,3350835),(814,80273610948654),(815,11695686131284848214050),(816,711649014735487006),(817,118761685950614),(818,12876277769596593307714),(819,297140974714950986839901093940),(820,15052993570294320398402),(822,35667259750294327170621519),(824,4722659249833994616863),(825,1035908187906162790),(826,118208171581587),(827,16980582608),(829,1089951383434608754),(830,1080944184179867760),(832,121510599155912),(834,702641815480746012),(835,1116972981198831736),(836,80273610948714),(840,562985691509096496),(841,517963990765748250),(856,684627416971264024),(871,4612167936026263920666),(885,414381198463688735),(900,562999986703556637),(901,7084252354570109820987),(903,837749804301860922),(905,8043744266731232739423),(907,927821796849270862),(909,963869287847886934),(911,981864992377716826),(913,517964540790104090),(915,47756370313932436784406558),(917,3948026620722459328591),(919,3948026620172099510298),(921,4612231017210325770269),(923,1135006073687965820),(930,12953551001),(962,4353954082181329248306),(982,1121528814205796553),(1010,1094495120471548102),(1011,105562780868657),(1012,126457662546031),(1013,131956831281254),(1014,14832836817),(1015,113813011112078),(1016,9335174027911947329752),(1017,136903694032953),(1018,16108011631),(1019,33247747651866065744683025),(1020,38688024583651682209234961),(1021,38689795484596856347164689),(1022,5050916745209359873376302155800776),(1023,508963937799643153),(1024,8486484160886587252763),(1025,6161744005855139651682),(1026,10066796595),(1027,9150666051479267770566),(1028,972895730972352647),(1029,119311240405195),(1030,977397681265098894),(1031,118211191816342),(1032,38689795484596856347287584),(1033,8855139778499468304443),(1034,6825871834553210798168),(1035,53802733527558347222171718),(1036,601703846640862854327546560650),(1037,136354878636151),(1038,113810125045905),(1039,4868362675143939162794154221756555),(1040,3947882487389555646478),(1041,56220880278662334946459662),(1042,12482781247),(1043,113812742217870),(1044,118208171557006),(1045,508942495779250208),(1046,936862535705477259),(1047,616566985499189437668005634253),(1048,1135043461982617785),(1049,34156212980577554080808998),(1050,126455783800966),(1051,118211527385238),(1052,38690090871220856651710520),(1053,4612231016111619637304),(1054,72846340956976084891861126),(1055,38690238206454625577926688),(1056,995401079087382592),(1057,1121528814205984944),(1058,1040449725315334286),(1059,13960290457),(1060,16175005903),(1061,118208171548814),(1062,118208171557017),(1063,10671571097),(1064,963850593868234838),(1065,4722659249834732945440),(1066,132504104665257),(1067,16175005897),(1068,119861130018911),(1069,16711885004),(1070,1135026967227105375),(1071,1134987379708313724),(1072,864771402066083904),(1073,9298028310144627409052),(1074,544757697290793402271456731276),(1075,14698610895),(1076,16980312271),(1077,1040449725382910154),(1078,16980582607),(1079,16980312264),(1080,16980238489),(1081,16980353224),(1082,4169459600052776591377),(1083,1139528363737342043),(1084,8043712773423704948874),(1085,38690090848701209583083568),(1086,1135024764445753439),(1087,117661569892447),(1088,126454508707974),(1089,12953493680),(1090,82473171107974),(1091,1135043459901522039),(1092,106113543643272),(1093,76171477310752275358351477),(1094,121510733381832),(1095,113810125045899),(1096,113812004135051),(1097,1117010367815278650),(1098,1117010365936230430),(1099,102815008759955),(1100,1139547611231617208),(1101,58034306095244258306424890),(1102,986407080079573139),(1103,7084265876919165763648),(1104,1121523862913589398),(1105,1089957978155278366),(1106,842260551895662682),(1107,37783396492999085888364600),(1108,1117025761380720704),(1109,1089988770453708864),(1110,139104395960529),(1111,1134993976173994014),(1112,136352327803005),(1113,1139547611097399480),(1114,1040449725382910094),(1115,76171477306276165937881288),(1116,1117010363989803073),(1117,1135022013384884302),(1118,1139547611231748312),(1119,136352327802993),(1120,9187528005075795230806),(1121,136904834932815),(1122,16711688345),(1123,132504104698029),(1124,139104395731117),(1125,117658348150830),(1126,914317595439652998),(1127,7674777888648294695046),(1128,954877484105007302),(1129,13893214406),(1130,113260301639726),(1131,12483543103),(1132,131951999442974),(1133,1035941174596984862),(1134,8929260079443331440723),(1135,113260301770782),(1136,1134992872366907451),(1137,8486340029205837258813),(1138,8929061886975671803965),(1139,8929206021953145167936),(1140,864793938631483456),(1141,927847083804196911),(1142,113262583472192),(1143,12886196287),(1144,1117012564959494239),(1145,1117005967889727583),(1146,1117010365936238687),(1147,4722659247634971361311),(1148,4058499894839288782862),(1149,972895731307430035),(1150,126455112851590),(1151,9150670557827942449320),(1152,131951059542065),(1153,133055269232743),(1154,8486340030308973068315),(1155,102816686481555),(1156,132505715417264),(1157,1966191),(1158,925807),(1159,38690238458686994794610744),(1160,1040445877024710791),(1161,4611978786491785805853),(1162,76171477306276165937889480),(1163,38690090871222504845148185),(1164,4612194985665601749034),(1165,1135039612819210412),(1166,864792845160382608),(1167,64987400504012844940984455),(1168,4722929496600915484701),(1169,4612231017211802509404),(1170,9298010295746184970396),(1171,14765711564),(1172,37782879894063338901184538),(1173,4722929492202868924445),(1174,7084391984856363483200),(1175,1035925782038495366),(1176,8043708237934213775455),(1177,41875732786451682312181585703694098631),(1178,9298275992726473170974),(1179,132505110683697),(1180,4722929496600848326685),(1181,563016481593065532),(1182,563012083009683516),(1183,936862532081139847),(1184,7711315545692685828144),(1185,4612231018861203963954),(1186,69521315265629591570571398),(1187,596758433233301061579059953696),(1188,9150449853405299318936),(1189,139101174431925),(1190,5111763965556690314089785361506460),(1191,1116994970223206443),(1192,132505379938511),(1193,9187577558973267247304),(1194,113810125013127),(1195,38688024583653332080656413),(1196,3505174140419945242649),(1197,5276264235128024588330),(1198,34156212967058508525740046),(1199,1135039611141693582),(1200,9298248997517256466510),(1201,132505916866767),(1202,932332543839166510),(1203,8596759265629327523896),(1204,8006823787225169404044),(1205,14497259677),(1206,38690090871215907775381529),(1207,1080943079768596527),(1208,1121515066820534441),(1209,927828394320977935),(1210,1121529914053157077),(1211,968389382498779286),(1212,9150670557827942711496),(1213,118211393167510),(1214,136905506881717),(1215,8486470663288824971398),(1216,118211594215559),(1217,563012083009585200),(1218,515043509754858294182025461899),(1219,120409408667706),(1220,2434178864865468816020628893401122),(1221,1040449725315760270),(1222,968390482010407111),(1223,121510733488328),(1224,995413729243439254),(1225,1121523865061171369),(1226,136903896277200),(1227,1085485721589465289),(1228,133603213639846),(1229,12349333651),(1230,134704738697416),(1231,16443474133),(1232,16174973137),(1233,14564384972),(1234,11141374099),(1235,968389382498336903),(1236,7084387452663326171179),(1237,87421510361227),(1238,9298280542513307254996),(1239,121510196510920),(1240,8154429270512010625174),(1241,14832853192),(1242,133603213492374),(1243,1769677),(1244,136353804820632),(1245,119861130412127),(1246,34156212967058508257304590),(1247,10671513742),(1248,7896134285344537362527),(1249,6825840304956765888600),(1250,12953551017),(1251,9150675058121249792105),(1252,12953518253),(1253,1802441),(1254,117661569466463),(1255,963883579619401744),(1256,117661569376302),(1257,1080981572138434655),(1258,981902378993967162),(1259,119861129502766),(1260,4722929492202801815581),(1261,4612194984015260295197),(1262,1080983771698561119),(1263,977398780709625990),(1264,113810125013131),(1265,1094495120471548054),(1266,4722659249284238778385),(1267,136905573990569),(1268,14765629585),(1269,4722911481653858385982),(1270,4058644027621698166801),(1271,136903627784342),(1272,4464404833902378024992),(1273,138554371711148),(1274,4353940568632795340862),(1275,133603012108435),(1276,1121528813870252208),(1277,97866602373255),(1278,14564294809),(1279,4888575734110755161662079082168345),(1280,3948017612972643049501),(1281,1135039612819579088),(1282,481939042305957930),(1283,8892375597952793968813),(1284,5756068777307792465944),(1285,62871522110316104501043340),(1286,1040449725517127830),(1287,7674777888648898789520),(1288,114363102093451),(1289,4722897959308023545903),(1290,936862535235395729),(1291,120407194837134),(1292,4243215057748501389391),(1293,132506655146153),(1294,1135039612752437449),(1295,1080970024112562320),(1296,126455716831366),(1297,106115422945437),(1298,544997684231815238),(1299,932332544376094859),(1300,9187577559523492823249),(1301,9187564035528524947661),(1302,4612095880082298912797),(1303,8117436689975294009492),(1304,87421308977198),(1305,118761685926023),(1306,114363102478471),(1307,136905573990553),(1308,1121528813870399686),(1309,132505044336775),(1310,8486475169637500305608),(1311,1103452285839442012),(1312,8486466158589753508040),(1313,13356171399),(1314,562985691509030944),(1315,102815478497427),(1316,9187577558973267239112),(1317,136903963369680),(1318,126456186683560),(1319,38690090857706758429335614),(1320,98968060395688),(1321,3468402267056396263455),(1322,69521130771167260804972683),(1323,87421241925767),(1324,76473745668184817383571644),(1325,106114818842790),(1326,116010826219667),(1327,136904701657257),(1328,8560329705974331457736),(1329,127008761307271),(1330,3357586677581343965215),(1331,1121530463808970968),(1332,66498889648767329228390504),(1333,16980549848),(1334,12953452605),(1335,9298280541962477576307),(1336,1080992019110232231),(1337,623997044361407791257462669479),(1338,544999334170386520),(1339,9187514494833246453960),(1340,508950193568473105),(1341,4612217503662865915966),(1342,76473708761179823231574216),(1343,3468402267055859392541),(1344,8486470664938361307336),(1345,569518312424587249826945130696),(1346,4612194984015730270287),(1347,1745104),(1348,1040450275608510671),(1349,1121528814205984976),(1350,4722897966455654572094),(1351,4381532836666137127547448691654735),(1352,76171514204269013099806900),(1353,136905573990593),(1354,69823804947928686791999632),(1355,8523377664984039940300),(1356,981899081869263046),(1357,113810125045806),(1358,1080992019110232241),(1359,1135039612819472588),(1360,38690090632502035968426009),(1361,869297544769175725),(1362,4612167953620597465117),(1363,9298280541963484373200),(1364,119861331779735),(1365,9298280541962209190092),(1366,66498742214450520209424524),(1367,1044962122311327951),(1368,16175038671),(1369,101167016583337),(1370,990879339733221515),(1371,106114483200145),(1372,8375384821547146109007),(1373,13758603409),(1374,2312442302471295236162314572079122),(1375,98967590600750),(1376,1094492920239800467),(1377,136903761993935),(1378,127008023134343),(1379,1116991675178483832),(1380,118211594018951),(1381,1121523865262686420),(1382,563016481593032760),(1383,4722897969754390782014),(1384,4612231017211802476632),(1385,34760676084064395415216207),(1386,6825871803763126566944),(1387,4722929496602325114940),(1388,33249408066022474269712398),(1389,13892837511),(1390,14429708430),(1391,38690090857706758630662206),(1392,972895731106177177),(1393,113260301369390),(1394,950311204596441162),(1395,139101174366365),(1396,8929206035155875692742),(1397,1085494518957662409),(1398,132504104698001),(1399,132506990485703),(1400,1121523863249158325),(1401,2434149150677748454006948261855266),(1402,1040450275608510665),(1403,9150666051479267508390),(1404,6825871803763126665248),(1405,1040450275608019079),(1406,968390481809039495),(1407,101165741334675),(1408,16175038676),(1409,9298244499970782232777),(1410,1089990971021205705),(1411,8929264583050610270409),(1412,138554640228553),(1413,72540862415667469425770528),(1414,133605160050835),(1415,1121523863517593781),(1416,76171514204260216671379655),(1417,136902151209136),(1418,1089973375546343570),(1419,1089998115900219527),(1420,1121528814004502732),(1421,136903762043084),(1422,127008090284167),(1423,8560329705974532849870),(1424,76171514204273961841959128),(1425,9298280542513911234761),(1426,10671562894),(1427,8486479672687237652682),(1428,139104932921525),(1429,75264192600716640591208649),(1430,9298280542512233455817),(1431,35667554925223303713710150),(1432,136904768684201),(1433,14295236654),(1434,136903627743435),(1435,623997044361407791259610415304),(1436,9335174029561080512725),(1437,932356186828841099),(1438,932325396946477102),(1439,1121528814004134022),(1440,8929206035155875651785),(1441,1040449725517127827),(1442,4612231017210392862780),(1443,9298249001915302977622),(1444,6530723924975274524776),(1445,16711688380),(1446,1135039612819472587),(1447,9187564043225576104141),(1448,1085495067505270953),(1449,981902930159935638),(1450,132505111371949),(1451,1135040712935071945),(1452,121510196502728),(1453,9187564043226314367183),(1454,544759813907237043329574289551),(1455,7379494858986439647366),(1456,127558852665479),(1457,1089990971155439762),(1458,1040450275608486035),(1459,1040449725315375251),(1460,9150666051479267909830),(1461,136905574113449),(1462,936862535436583047),(1463,517963990832963606),(1464,6641602578041531351174),(1465,4243161012903637934105),(1466,8043757811619606397129),(1467,119861331747017),(1468,116009685147786),(1469,10671571091),(1470,972895730904776839),(1471,517963990832963654),(1472,118210788794518),(1473,4612230989720387452953),(1474,968387729405624455),(1475,38689795484596856615723040),(1476,14832697501),(1477,118761216082077),(1478,4722659249284574347289),(1479,1139512972655624358),(1480,4611978784841914384401),(1481,132505044336782),(1482,981904030141407378),(1483,16175038669),(1484,1085484072456257681),(1485,102815008792718),(1486,8043712772873949134986),(1487,9150575971789333758104),(1488,14765645969),(1489,106115020071065),(1490,4722897969754390618159),(1491,119307548958865),(1492,8597119583838369095820),(1493,106115221594269),(1494,1085497266528559277),(1495,74962293182699961126068424),(1496,66498447057536491931697290),(1497,4612167953619255418909),(1498,1085481323139948679),(1499,3948026620722459303962),(1500,486447590205251631),(1501,968388282986668167),(1502,6161707950666083065870),(1503,8080651300866537078923),(1504,1121515618052587615),(1505,972895730300936330),(1506,133056410730662),(1507,16711909583),(1508,73148055835491134084399250),(1509,73148055835488931839885447),(1510,101166211129482),(1511,4612194960923368357905),(1512,968391031765778567),(1513,914291204677189674),(1514,112712559599764),(1515,118210050646163),(1516,48060409819999336426815512),(1517,1040455773166624934),(1518,120407194714251),(1519,1040449725651321031),(1520,8929260061854367105158),(1521,810742502202335366),(1522,616559428347343398083524132912),(1523,977399330801049742),(1524,4722875446807444717585),(1525,1044962121573064870),(1526,8892393611251523592342),(1527,4058770143805837008938),(1528,8929260061854367105167),(1529,127008760782983),(1530,4169459592354651783182),(1531,55917542032601965157277728),(1532,995413729444282515),(1533,1135041812513841332),(1534,87421308977238),(1535,716157012677836886),(1536,3505174140969902538784),(1537,1121528813870399654),(1538,121510532079773),(1539,119310904434841),(1540,5276264235128024588326),(1541,119310971920584),(1542,102815008792726),(1543,38688024583653881232490513),(1544,121510666264714),(1545,8855274911783164182555),(1546,981902376645509215),(1547,1139537714150498503),(1548,1135041810903269532),(1549,1135039056150757441),(1550,7600923311624432263215),(1551,7600923336362504347663),(1552,8929034874177625145458),(1553,837768498281513018),(1554,810742502202261534),(1555,38690238422652148045447185),(1556,864790096045736000),(1557,37783101309046415134425105),(1558,968361340858089606),(1559,75264155684704447117074579),(1560,968361340858146959),(1561,9298154428528594616476),(1562,8486466149785069477952),(1563,133603548201018),(1564,7084391984856027938880),(1565,995415378779332754),(1566,968389382431170695),(1567,968383331963191431),(1568,1135026967362044060),(1569,14429708442),(1570,118210050646155),(1571,106115422945461),(1572,58337570707446325763620894),(1573,138553096478876),(1574,136902151110825),(1575,4612208498113751015484),(1576,1080950780377014302),(1577,9334890271994874831017),(1578,1802329),(1579,133056478109862),(1580,8929151952371149840465),(1581,14228791441),(1582,9187577558973266985127),(1583,4722875446807511826479),(1584,7896039716350438858782),(1585,932325396946477086),(1586,8892141388778314014750),(1587,1139516821147680944),(1588,563013731270271005),(1589,132505916866772),(1590,136905372663977),(1591,4908912642396202648349303235002568),(1592,131957033476281),(1593,34760085716187645504610333),(1594,4353949569234779168818),(1595,995365894782615612),(1596,477901681466657015689481388136),(1597,569519219266552935536223912070),(1598,136902151127206),(1599,9150422813659485626426),(1600,1117024664621293736),(1601,74962293182682366792278184),(1602,12953452713),(1603,14497251528),(1604,16711876792),(1605,1080981022584717456),(1606,986380138286637190),(1607,1134975281925840971),(1608,972895727415115923),(1609,8597218685024632193230),(1610,1089973376754548902),(1611,14765719633),(1612,1121528811319943341),(1613,7121294485151041167390),(1614,16174882969),(1615,132504104452159),(1616,1085482419764977679),(1617,9187347845151808798750),(1618,1089975026021990566),(1619,38689795687284129957158929),(1620,14430109900),(1621,4612167936026263937053),(1622,954878031847325864),(1623,4611965274043233591325),(1624,4722897966455855759407),(1625,87421443252359),(1626,4612231017211601076286),(1627,133056478109894),(1628,9298249016208954138736),(1629,414381199336292426),(1630,4058576456583313965070),(1631,4612217503662865915963),(1632,9187568539678377894089),(1633,4612231017210325729309),(1634,118209849475225),(1635,121510599254173),(1636,139101174407344),(1637,70428415458710739180142726),(1638,136905573892289),(1639,76171477288263418171981992),(1640,139101106552896),(1641,16711811276),(1642,4612231017210392829981),(1643,106115489955886),(1644,103916198338710),(1645,76171182054774997660172400),(1646,73148498426727470214742183),(1647,73148498440241567967371432),(1648,16711688368),(1649,9298194954321929101383),(1650,69521204589668203077222534),(1651,596758432052740996849124180024),(1652,101166210998407),(1653,10671595667),(1654,133601804148883),(1655,4612194984014454849553),(1656,6641602578041531416710),(1657,9298276032309361516649),(1658,8855410050012246818960),(1659,4612194984015260254237),(1660,8929075413172146806953),(1661,8929061902373264695465),(1662,515043509754858295831762706571),(1663,9150566931049000927325),(1664,391858252256108566),(1665,38690090848697359345778705),(1666,5111783788315420822729688700616904),(1667,1094495120471548039),(1668,4612194984015327404061),(1669,842272647530389658),(1670,869297544433639569),(1671,7121285483450149871763),(1672,133603213639815),(1673,75262532128005739523588126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574522,get4 s2574522 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574522 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x345617c8c490ddd 0x1bbc68a82db0629 0x34562f581c505f2 0x23ba68bcc9f11dd) (w 0x344c0fb8d19862a 0xc4c17c86ef0396 0x1bbc47782db052a 0x1243304d1385f2)) (q (w 0x34762fc86ee9a37 0xafc2268487098d 0x1bf457b826904da 0x115422d85030dee) (w 0x135449a85dd0bb6 0x188c2fc87030bea 0x13b4357827b0c52 0xa543828c9f0e02))) (q (q (w 0x1bbc1458c2505b6 0x7d418b426985f2 0x9a417c86ef05b6 0x33ba134c28b184a) (w 0x116c5b745db843e 0x9a613488ee9a3f 0x9a6134829111dd 0x17ba674c02119d1)) (q (w 0x3d2690c36106be 0x1bba691c46308e6 0x10ca692c2f90bea 0x3d413988a10486) (w 0x349e23184730bd6 0x16fe121823d0b7d 0x1bbc1348d251a4d 0x6ac1384d2785f2)))) (q (q (q (w 0x109c21985bf033e 0x1bbc6938d110bd6 0x349e692826905f2 0x345e0d78d1718b9) (w 0x30940e58ca50625 0x8f468888ef1a26 0x9a42f08d1704e2 0x344669382f90dde)) (q (w 0x34441348d2304ed 0x9a468a88ee9a23 0x34466938d110bc2 0x2c4a689c1271a15) (w 0x7140e58999194a 0x9a417c86ef033a 0x345668888ef0bae 0x18b43118b491545))) (q (q (w 0x1c0413482f90dde 0x23bc2eb8501193e 0xb6415f4aa39a22 0x1bbc5518c250a92) (w 0x2a8e68a88ef05f2 0x14e455182b918f1 0x1bbc31686230dfe 0x3494383826905f2)) (q (w 0x175c2808c9f0e02 0x309215ccd1111de 0xb6c16c8a73035a 0x9a417c86ef193e) (w 0x2cc2fc82bf11de 0xae4120827104e6 0x9a417c86ef1a4a 0x2a8e00f8d1a8573))))) (q (q (q (q (w 0x1c025a4c21917d1 0x16941608c9f189e 0x1bfc383870311de 0xbe437785f50bf2) (w 0x1a3a15cc2b90e0a 0x9a468c4c4f8432 0x333c48d42b98572 0x333e22d8acc98f3)) (q (w 0xeda688c0eb04e5 0x1522028c04b00a2 0x34561398277035a 0xc5268bc1ad0691) (w 0xae44778269056e 0x175a134c2f90dde 0xae628e82b79522 0x17ac548c4330bdd))) (q (q (w 0x346e15185191a33 0xc6426381c902a1 0x18d42d286029a4b 0xa641014d278a72) (w 0x12241d94d29851e 0x1284695c32d0672 0x118c2654d2d893e 0x34c64d184489a5f)) (q (w 0x2f62699c5a518d1 0x8725ecc43101de 0x4c358421d8c66 0x1a2269ac00d0022) (w 0x34de0098011001a 0x4c008800d0e2d 0x34ee17c82ae9a73 0x34f62af855b0f8d)))) (q (q (q (w 0x34fe00d82f90e71 0x19b26a0c1110db9 0x2082336c5c909a2 0x62c1384d4385f2) (w 0x2944009800d1a8b 0xc5417382eb0022 0x352603788f89a8f 0xc5428e860f0bd5)) (q (w 0x16bc2f54d479a8e 0x353630985769a97 0x21ba6a0c1191a81 0xc3c2bb851b0bce) (w 0x179c52c4d4f9a8e 0x15d22f1c5e30a36 0x29662f4861b0986 0x178c52c85e514d5))) (q (q (w 0x31aa2f1cd471a9e 0x216c2f485b70c2e 0x133230bc5e30a86 0x146c2b68a6b90e6) (w 0x178c2a1885b0c2e 0x178e1b786ea8adb 0x1e6230bc9af1465 0x16f426349af80e6)) (q (w 0x17c42b6861b04c6 0x55c02280669a8f 0x15c4264406782ba 0x45c08c86cc9a9f) (w 0x12e425d86f49aa3 0x13042ac83a69aa7 0x76c5f74d5580e2 0x353c18b4bef8ab6)))))) (q (q (q (q (q (w 0xc3c6a64d479a8e 0x355e17c82089a9f 0x15d26acc0110029 0x353c6a38611115a) (w 0xdbc03983a4915b 0x4c00686729a8f 0x35341894d4f8022 0x252c6114d4d915a)) (q (w 0x30860098c209ab7 0x35765268cdf0629 0x22b46a682290be2 0x1bc37f4d5f8bea) (w 0x82c10381db0d46 0x135427b81a31ab6 0x8b4111848d0be2 0x22b46a6820f0452))) (q (q (w 0x111458f4d618bea 0x15d4263827307ae 0xb9c3098615048e 0x22b42fa83151336) (w 0x184e2f884d509ea 0x2dca6afcd5f1ac2 0x1bfc36187a308b6 0x13d430988710682)) (q (w 0x34f43e987d50f2a 0x15b46af85610ab6 0x8a424685f109aa 0x356a6afc8ad1a9a) (w 0x337c5264d5b85f2 0x17d43098d5c99bf 0x353411488ad0be2 0x357603788208c27)))) (q (q (q (w 0x1d6c34f86130df2 0x12346ad8d5f0f62 0x83c45685f30bea 0x3534111822d0452) (w 0x76c0378d56891b 0xf6c2bd46138ab6 0xd6c1b287e4915b 0xd5c1af87e49a9b)) (q (w 0x357e26083a89ab7 0xc1a156c2f90559 0x109c4184d61842e 0x158403a88f89ac7) (w 0x359e10a88f69acb 0x9a26b4c2fd04d1 0x196c3414d6b8606 0x196e127823b0b5a))) (q (q (w 0xab2644c4731911 0x24c01d4d6d8222 0x10c07c409386c6 0x1f9c3bc40f98096) (w 0x306c1834d6f92de 0x183460c4d718d22 0x156c3ca4c19898e 0x18ec3ed4d738ac2)) (q (w 0x14e45dc4d758c7a 0x1b6c25889fc9aef 0x88418b4d7988ca 0xccc2ae83a69af7) (w 0x25260cf89489afb 0x2db609c808316d9 0x159a6bfc06f0ded 0x5c0d444e389c6))))) (q (q (q (q (w 0x180a00bc2070412 0x47c40e45d38ba6 0x360e08d864c9b03 0x5e322864b002d) (w 0x2de26c2c11d1355 0xdf41db4d8786fa 0x29926c5c0791b13 0x36361648a6585f2)) (q (w 0x18c26c7c20f1489 0x14442f54d9185f2 0x365623985ec9b27 0x18dc6cbc2f90611) (w 0x24dc4294d998592 0x153c48c49378c0e 0x1a741f485789233 0xf642654d9b8a6e))) (q (q (w 0x316a5d3cba71b3b 0x132c6cfc4c7095a 0x368e55d89fd1b43 0x5e40b9869d0db6) (w 0x127c5554da58d7a 0x36960bb8da49b4f 0x1b6a6d4c10f02d1 0x6040bf86bd1b06)) (q (w 0x11fa6c1c69d10a2 0x26826d5c6070a56 0xba438d4dad92ea 0x36c61e586089b5f) (w 0x17b26d7c2e51b5d 0x33da6d9c5b3053e 0x316c2654db5859e 0x36e61e589fc9b6f)))) (q (q (q (w 0x2162657c2f9195d 0x18f41864dbb8bee 0x36fe09c84c49b7b 0x1e9a6e0c51b06b9) (w 0x17045804dc38be2 0x18f43d487a50b83 0x2e7c2634dc58c76 0x371e214815c973f)) (q (w 0x131c2648c5b0132 0x13242358c5a8133 0x87c4294dc9898e 0x13242b8861a9b97) (w 0x373614f83148ae3 0x29126e7c2eb0e35 0xbe457c4dd1842e 0x281a57cc2c90c6e))) (q (q (w 0x364c48d85ef084e 0x374e03a8cbc940f 0x2ee26eac55b0f45 0x14e45f74dd7899e) (w 0x31de63b84c89bb3 0x24246edc3990659 0x377e2658ddd8af2 0xfa46f0ca871602)) (q (w 0xe6c5d4857c9bc7 0x132442d84730732 0x1e9434e83e90996 0x2ea61078217042a) (w 0x216a6f2c9830f45 0x2f1a6f3cd9d1576 0x37543184de9894a 0x32c26f5c2f91bab))))))) (q (q (q (q (q (q (w 0x216c42b4cb185f2 0x12c409c8cd29bdb 0x37c65e38def895a 0x132426584b110b5) (w 0x37d61de89829be7 0x46c42880831375 0x59c0b580490242 0x37e62db89509bef)) (q (w 0x13226e7c2e71b9d 0x2ac44dd4dfb87d2 0x37762128ddc9563 0x15ea6fec2230f49) (w 0x15846c84dff87ae 0x186c2dc80cc9c03 0x2f541cb8395015e 0x131c42d847308d2))) (q (q (w 0xb1c36d84b31be6 0xa6438d40af8582 0x151c58c4e03851e 0x2e622a3c5790af6) (w 0x151e2a383e187c2 0x2c6611582250e35 0x32c248cc4d11231 0x9745394b999206)) (q (w 0xbe44f5425d98ba 0x381e2e187a69c0b 0x2a72704c0d910a1 0x226644c8d4b06ca) (w 0x16e429183650bd9 0x20443d24a9d9652 0x17c44f587a69c17 0x13dc29b8dd69c1b)))) (q (q (q (w 0x375e28a81ad0aee 0xf9e28983e70af5 0x2e663ac85f11731 0x210c2a28dd70e35) (w 0x2ca43ac8853041e 0x9c26ebc7a30a22 0x159a707c25904be 0x26ac34e4e118ba2)) (q (w 0x59c65e8bfd042a 0x46437b8da900d6 0x1dbc3ac85f70f3e 0xb2469d4e13821e) (w 0x76c70981db1c2b 0x1dbc3ac87a30ab6 0x180a709c7ab0e82 0x291410782151b36))) (q (q (w 0x384c5a38dd10f4a 0x1d643d582c90c6e 0x366e3a087a90ede 0x29126efca871bbd) (w 0x103c1bd4ba99752 0x1d045d487aa9c27 0x2ea63b787591b36 0x370c2ad863b1c09)) (q (w 0x1ea43a087a30eb2 0x29626cdc76f1752 0x185630686150a36 0x1e945cc8dd70f41) (w 0x1d6417c830b042e 0x2ea43b780af0f46 0x2be6cd87590e82 0x22ca52ccdc50edd))))) (q (q (q (q (w 0x150c2a2885b1c06 0x296430a88729167 0x1dbc31e87a51166 0x2be6cd80af1752) (w 0x12cc5cf899f0c35 0x185616082c70db6 0x15e4459c20f1801 0x21dc30a89bb07ae)) (q (w 0x1dbc5d480af0f3e 0x85c600499f8eb2 0x21dc30a899f0f4a 0x2ea43b787590f3e) (w 0x2ea42f98741015e 0xb1c459883c8c2b 0x1b6c5da833906b6 0x2ac425988730956))) (q (q (w 0x26ec2a183d71532 0xa143a08e0b10b2 0xbe43cf88770d7a 0x18845d4876f0eb2) (w 0x17cc30a87a9015e 0x21b44dd46159752 0x17cc30a80af1752 0x216c26340af9752)) (q (w 0x20f626483df0c2b 0x19dc41e83e510e5 0x267e0398cbc9167 0xedc0bf807f0d39) (w 0x2d5c23b86811af2 0xb243d4893b0f4e 0x2a1c24a87590f56 0x1bdc1eb84c91092)))) (q (q (q (w 0x29663b780af1b4a 0x132452c882f10b5 0x1af2417c84907ae 0x1a742358a598302) (w 0x2ac66fd84c71602 0xdbc23f895b1b51 0x1d6417c87a303b6 0x1dbc6d286f70f3e)) (q (w 0x37ca4adc561015e 0x1d025ccc4ad1342 0x2bc558849512b6 0x20be417878f0ede) (w 0x2e7e0be88470d79 0x128436d89a1065a 0x2ea655884a5093e 0x85434e83e91bbd))) (q (q (w 0x20bc1078ab10e82 0x20be3b780af1752 0x21cc36d83e3173d 0x1dbc4178ab10966) (w 0x37943d5482f815e 0x2e7e26483bd1563 0x1e925d4cb830d79 0x1a725cfc82f173e)) (q (w 0x131c41e847314b2 0x1d0410b8b9e907b 0x296641787a50ede 0x256c26581390f1d) (w 0x1b6c3a08d79095a 0x1dbc0c0817f0d7a 0x1e3a5cfc495015e 0x5ac3a0807f12b6)))))) (q (q (q (q (q (w 0x1dbc6d286f701ba 0x2e7c34e8ba9015e 0x256e24a876f0eb2 0x37ca5cfc29b1911) (w 0x1a7436d84ad18b6 0x2e7c35e818102fa 0x1a7462d88469753 0xcb40be817f0d7a)) (q (w 0x129424f84a10db6 0x256c10b8740976b 0x29645d487a9176a 0x20bc3d280af0ede) (w 0x3fc04e495b8f56 0x1ea42aa8e0c81ff 0x1d6417c883d0e82 0x20bc3d2863d015e))) (q (q (w 0x211a417c95b0ede 0x1af434e8a5987ca 0x21cc36d817d02fe 0x1dbc4ad882f0966) (w 0x48436d482f815e 0x1a741e5817f1376 0x1bdc6e4884f13fa 0x256e26384c91b4a)) (q (w 0x2ff44dd812102cd 0x1a7436d8ab507b2 0x11dc0c0817d0852 0x131c41e895b0d7a) (w 0x369437b84c91396 0x12403f8d82907b 0x374427816b12aa 0x2ed44dd8da50dee)))) (q (q (q (w 0x74406495b907a 0x1fc256881d029e 0x1a7436d83d91b3a 0x256c35e818102fa) (w 0x1bdc41e8bb51376 0x2bc3b7882f1b4a 0x36bc6bd871a803b 0x2be00e828b0522)) (q (w 0xc5418c82271b5d 0x2932057c01d015e 0x35ea0a7c2950a22 0xa2c148871b1b9e) (w 0x89c6e7482f803a 0x7441783150632 0x171c2e587de905f 0xc6c18f843e907b))) (q (q (w 0x2ea610a8cbc92b7 0xb5a5dac2150ce1 0x156c37042d78cbe 0x7fc0fb88428cbf) (w 0x32262a787b29803 0x360e2ac854f0f2d 0x15846cdc55f0f25 0x370e21585be9b53)) (q (w 0x366e3188a131b35 0xf6c28e822b0af5 0x1adc17d86b29b8b 0x377e4ff87dc9baf) (w 0x1e5a4cfc215133d 0x1a5a6f2c5610aaa 0x19c2701c76d00e6 0x10bc0584e0b85aa))))) (q (q (q (q (w 0x1b8c16a87dc9c1b 0x1b8c08987b29c2f 0xabc10288529c33 0xab2157c119040b) (w 0x172c3724e1b8472 0x92e12582889c3b 0xaba70fc1ad1929 0x1762157c6310592)) (q (w 0x17ba710c4df09b6 0x6bc0154e238a22 0xae01a80e100fa 0x385a712c5491499) (w 0x3562713c3091022 0x4326acc00d0026 0x2c0a14e0d9c1a 0xec0864e298012))) (q (q (w 0x38ae10a8612821b 0x1f526a2c18f1a89 0x9ec1834e2d929e 0x38c62e187989c5f) (w 0xaba285c50b18bd 0x812157c2fd0c6e 0x16fc2f642058c3e 0x38d61b786e09c67)) (q (w 0x20f641e8e070f51 0x1e5a703c0d90cc1 0x1c6a71bc7950a72 0x4c34242e185c2) (w 0x1f2a71cc011001a 0x240e48187a10b96 0xc2a70ece1d0db5 0x171437e4e3b85f6)))) (q (q (q (w 0x4c33e4e3d8e0a 0x364a71fc011001a 0x16cc2f54e418b66 0xac60ed82b09c87) (w 0x2a2a63ac4d118e9 0x7fc2bb4e458a86 0x29e61b78a788aef 0x391e3b381db0fa9)) (q (w 0x2b1a724c1db0601 0x1c02725c2eb05ce 0x32c46114c4f989e 0x2ecc3db4e4d9a6e) (w 0x1d9c3ea87e30dce 0x1d5c41087949c9f 0x1d8c0ed87d09043 0x394e41e86309ca3))) (q (q (w 0x39560ce819f0465 0x395e3ab80750ddd 0x396638389830e01 0x1f1a0d3c1a70ec5) (w 0x86434d4e5b8b92 0x171c3cd4e5d8f2e 0x1a54088868c9cbf 0x1c1a730cc130432)) (q (w 0x1da43eb86e91c92 0x39962aa867c9cc7 0x196a733c2db1af5 0x160c30280a90832) (w 0x5c40a38a2d0e12 0xa2c56340a9859e 0xc5c18a8221044e 0x44006871e8833)))))))) (q (q (q (q (q (q (q (w 0xbac6bd45838026 0x8841168e3e9cd3 0x39b62e3871a9cd7 0x6fc0e58999056d) (w 0x21524ccc291033a 0x260c69b48558522 0x397e72f878e9cdf 0x39c63cf85cd0f5d)) (q (w 0x39ce3db85c70f3d 0x39d637385c70db5 0x39de36d8bb30f45 0x39da73cce370f39) (w 0x221c4498e4f0b8e 0x32d46104e779ce6 0x1e942e387da9cf7 0x39fe7078c949cfb))) (q (q (w 0x3a063ce8e370c0d 0x1eac3d48b470c09 0x56421680cc968f 0x6bc07a415382a6) (w 0x3a0e526827104e6 0x34da188c2210621 0xcbc54a4e859962 0x35ac31841a5834a)) (q (w 0x3a1e2ad87d6952b 0x3ac5df819116d1 0x2b1450683411512 0x3a2e17483109d13) (w 0x3a3611185770625 0x3a3e136844709fd 0x2a5c435838f0af1 0xc541728cf09d23)))) (q (q (q (w 0x2da42284cf19d16 0x2d4c2cc88069d17 0x1d9a5a9ca0d0682 0x27a749c75f0b8a) (w 0x3cc0c84e9580ae 0x39ec5634e9781d6 0x17143e54e7b8e6e 0x2adc73d4e998b86)) (q (w 0x3a762e487de9d37 0x1aa2094c1290925 0x3a863538e9f8b86 0x3a8e3ee8cb50fb1) (w 0x1f5a745c3411d15 0x21aa752c76903b6 0x32045448b071b0e 0xd045578b69100e))) (q (q (w 0x24643ed4d8795ee 0x1f7c3e687d51c5a 0x6bc44249198fc6 0x67470f4ea7962a) (w 0xa5464c8e249c3f 0x3a6474e87cc9c4b 0x3a7675187da9d33 0x3292751ce990c61)) (q (w 0x8a4189819d035a 0x67415c4ea98522 0x170c3ed42b98522 0x1e6a756c7d91d57) (w 0x17243e44e319c62 0x1e62758c7d91d5f 0x2ba2759c7930b92 0x3ad61a08a890842))))) (q (q (q (q (w 0x1f4a75bc34108a1 0x3441a4eb99cb6 0x206c6f54ebb94a2 0x345b84deb8eb2) (w 0x9b457b4b718022 0x8a428a891a9d7b 0x283c5ed4ebf8336 0x3a262028e889d83)) (q (w 0x1c02761c9eb0e05 0x35743524ec59072 0x35766b587630fa2 0x3b1e009818b18f9) (w 0x27aa2c9c5930bd5 0x3b2e6108ec98aaa 0x2a52766c9eb0fc1 0x27ac5634ecf907a))) (q (q (w 0x142c2b44ed19842 0x1edc08880a88a17 0x1f8c3b386a90dce 0x142e2aa850a8153) (w 0x113408484230161 0x2932058c0e5198a 0x337464a4cc584b2 0x14e443d4cdd949a)) (q (w 0x1a5465886a29da7 0x1d7c65887c69dab 0x1d9c65887d49daf 0x1f1c2d28ad69db3) (w 0x3b6e3e487cf0f96 0x1b0a76ec2271c71 0x72c27b4edf927a 0xb6c1884ee1835a)))) (q (q (q (w 0xb6416d8edc8623 0x1bda76ec3150632 0x66c4a64ee38b96 0x25366c88c228337) (w 0x296c770c59b1dc1 0x14f40d683191dcb 0x3ba649e87b29dcf 0x1e92775c11d111d)) (q (w 0x1b6a776c7c90b9a 0x3512777c6df0b9a 0x59c0b5811d19d2 0x2f7217fc9f705fe) (w 0x6bc5e649f780ee 0x3b452b4ef19a8a 0x3bd66188adc9de7 0x1b743708bef0db1))) (q (q (w 0x3bde040884497df 0x13ea77cc5c50fa9 0x167413c4efb8b3e 0x88c2bb83169dfb) (w 0x21c5b388848aef 0x23f44d24b678092 0x1240a04eff8016 0x3c0e0978b7a9e03)) (q (w 0x26c05083630079 0x9b40c88af68137 0xbe465a4f0581ce 0x1a1c387885f1e0f) (w 0xba44634f098cf6 0x59c5b3816a918f 0x16c0a94f0b81e2 0x3c1457b811d0406)))))) (q (q (q (q (q (w 0x39947844f0584da 0x3c265f8816a9ccb 0x1e6a786c0f11dfe 0x1a9a787c6a900e6) (w 0xaf40b649af935e 0x3c460d78bf304f2 0x24a1b4c1d106d1 0x17c45ab40938032)) (q (w 0x5960b28aa296af 0x39aa551c0df17b1 0xbe45164bd9844e 0x35f625e8d7c945b) (w 0x22821d1c4b90745 0x2d40f048a1851e 0x245e2e3891683c3 0x349268dc19d1a35))) (q (q (w 0x18f44084d258542 0x53e28e814e9023 0x1fe243dc63910f5 0x15b415c47f985f6) (w 0xbce6b582f28573 0x2bca66cc25f19b1 0x107467a4af389b6 0x35c617c8d7099eb)) (q (w 0x267a6e0c3291b81 0x5e45da4e6b8ac2 0x359e0bc8d66976b 0x822730ce61189d) (w 0xbec1834f138ac2 0x284e2608a129e2b 0xada78bc5c50bbd 0xca45b642b7852a)))) (q (q (q (w 0x2b3e2608ace96db 0x592285c6330a15 0x154443d41658166 0x12e625c8bb690f7) (w 0xac2596c35f1659 0x8942a342b185f2 0x284e1818a128a8f 0x2212102c62d0409)) (q (w 0x2f5c0b38f110262 0x2040c74bb781e2 0x1e9465c89169e23 0x33e278cc6c50fb6) (w 0xc5418c853d05b2 0xc5c0fc82329e37 0x47c16e8ceb02a6 0x3c76149828b0522))) (q (q (w 0x2f2656480231791 0xc541738cf90631 0x38fc5d28c2299f3 0x1a742e386a89e3f) (w 0x39b67368ac69e43 0x252a642c2271909 0x83c573494b8516 0x2fc4148899a95cf)) (q (w 0x3c36078816b1e1a 0x1244cd8ce91109 0x3c8e078816702d6 0x16ac2d482870791) (w 0x17642ef85670ad6 0xf264858ece850f 0x35cc36183d70349 0x1bfc2ad84d51a7a))))) (q (q (q (q (w 0x2a541e4883d0ab6 0x156c3e941a5907a 0x3c9649c86be8b57 0x116c318855b0d85) (w 0x375441e8d6b034a 0x1be20d2c83d1ad6 0x17dc3778dd59766 0x8646774f278bf2)) (q (w 0x39de2fb8e769e53 0x1a8a795c0731af9 0x34ec0ed8e510432 0x14e443d4f2d8582) (w 0x3cbe4cd8ef090f7 0x1b0a798c28b188d 0x243c22d86c110f6 0x2a1a487c83d1e32))) (q (q (w 0x1f5419685391282 0xc5c107890f0fb6 0x312c13d89b90fea 0x250678d85fb1e3a) (w 0x160c24d8b451969 0xb0416d8e39158e 0xa443fa85fb1282 0x250678d8f1d0516)) (q (w 0x1f744b6ccf312d9 0x177a5a2c7e30d96 0x1f7c3ec845b138e 0x2d144a086c71e67) (w 0x250641e8f1b04f6 0x8645a2c87b0f45 0x1ea434e87a10f4a 0x11da4a0c9410f56)))) (q (q (q (w 0x3cde2658f35950e 0x13dc27a826d046d 0x312c2938f3707d6 0x135478d82911e3a) (w 0x287c4dc85fb1282 0x10a455a8194846f 0x250626389cb08ee 0x347e3658d1f0f71)) (q (w 0x2d143d24f399276 0x33ea5a2c7ab0f42 0x8dc18c853d1caa 0x3cee6c8876299f7) (w 0x69a487c90f1231 0x243c5a24f079e0e 0x1fd467d827b1e0e 0x243e11b8919143e))) (q (q (w 0x243c3d5896d0d95 0x9ec78c883d1232 0x243e50f823719f6 0x1e9a48cc87b0ec1) (w 0x9ec48786c71e66 0x243e50f883d19f6 0x59a4b6ce1f0a79 0x39925a2c2911d7a)) (q (w 0x25b458b8b450266 0x2d1626a85fd1e06 0x116c63f8f250d59 0x17762d285dd19f7) (w 0x2e963ed8ba50ecd 0x2e9267dc5a519f5 0x347c3f145dd8bba 0x347e66186da974b))))))) (q (q (q (q (q (q (w 0x1eac3d4879f1b5e 0x243a792c2c11e33 0x160a11bc237168a 0x308439b8ac71986) (w 0xb7416c8edd121f 0xc4618883150582 0x222c56389170e35 0x9ec14589179a6a)) (q (w 0x17ec6428311168b 0xc62188c2371cce 0xa4c444816b0122 0x45c374409181ba) (w 0x3b766c887689987 0x3bcc47e8e0f19b9 0x24418a8311190a 0x36147974f33846e))) (q (q (w 0x126c3694f3d85ea 0x3d066c88f3f8eb6 0x31cc3b34f399e72 0x1b9c639c7b719fe) (w 0xb047928ba51e72 0x1f8428587d8974b 0x2e943c5872d0fbe 0xf646f2832d082a)) (q (w 0x9cc79b80d1077a 0x9245d582591896 0x321441e8f331e7a 0x8dc04883111372) (w 0xc5418c81f7041e 0x27dc7818e648493 0xc4477982490a17 0x2532124c2370122)))) (q (q (q (w 0x2f642aa8ba5907a 0xe926bdc3171af6 0x177c28483a706da 0x1f743dc879d08b6) (w 0x1cd43e287e30d96 0x29c19684150bba 0x1dc03f83bd1cca 0x312c04d8a0b00d6)) (q (w 0x20f45d28ab703fa 0x3c9418789b91de6 0x92413d828b1af6 0x8dc0488311190a) (w 0x1fc0fe809a86db 0x14262aa8de51c7e 0x1d92285cef30a15 0x1424285836d1b22))) (q (q (w 0x9241458d7b061e 0x3bcc64280910622 0x38e211bc83d046e 0xb0416e82d9121e) (w 0xea124cb45062a 0x22240b580190122 0xee42a80dd193a 0x215413f85fb0491)) (q (w 0x88c48b40918076 0xc5418b827b0516 0x92611b803b10aa 0x19ca188c049010d) (w 0xd64008818b09f2 0xf5c79b8b6d06ca 0x15842af8d391092 0x308c67582f913d6))))) (q (q (q (q (w 0x21541018ac705ea 0xdb618c81f70076 0x1c743c883f5000d 0x10f401f8351070e) (w 0x180c5b7895b0876 0x10540cc85d91c42 0x24ec24a84c708ee 0x33ec2d280d101ce)) (q (w 0x1c7028768800f 0x31cc3f140079896 0x1c66c43878dce 0x5aa003c3870582) (w 0x1b621fac0ed19d2 0x1d5c3c889611272 0x15843cd879d082b 0x1e7a003c83d000e))) (q (q (w 0x1c3d587a91a3e 0x2eac6258f3707ae 0xfd4160803b06da 0x1e11b80910492) (w 0x3cdc1eb8e010f31 0x30845d5836d9896 0xc640fb80070eca 0x24401d8855107a)) (q (w 0x24ea003c249046e 0x116c67344f99e82 0xe1c27c86cb0a13 0x20f45d288c703fe) (w 0x10543cd43878582 0x312c79b83d71176 0x242479a44158ac6 0x34e442483d709f3)))) (q (q (q (w 0xe1c2b08415118e 0xdb21c3c2c11e32 0xe1c3b28c21118e 0x20f413d828b061e) (w 0x8dc048803b10aa 0x21a003c0070492 0xf5c23b8429156a 0x129426484c71396)) (q (w 0xd945014249942e 0xdb626584c91e6e 0x1341c3c41d0925 0x4cc24f8169098e) (w 0x124a20ac70f1342 0x142e0998169009a 0x131c23b841d0332 0x1cd624f89a08bbb))) (q (q (w 0xbd41b683e30bba 0xfd40fb822d0492 0x3c0c01d83150632 0x2e942ad8d368493) (w 0x15f41b28f3686db 0x14243d549098996 0x131a284ccb50d96 0x4cc24f836b070e)) (q (w 0x1a1c1c3c9a1074a 0xbe42848f0f0f36 0x24241eb83bd082a 0x142658b8f08882b) (w 0xe1c3cc490f81da 0x20f420a867b135e 0xfa448483d7077a 0x24241eb890f1ae6)))))) (q (q (q (q (q (w 0xdb4111831703fe 0x3c0c124827b0516 0x215401d8091000e 0x9046874007846e) (w 0x177c65a8cf28123 0x12b46e384c6846f 0x1a7c0ba86be8493 0x5d4346436d8df2)) (q (w 0xf2600383c8870f 0x1aba20ac0071d9d 0x5bc37449099412 0x5bc371490f8e0e) (w 0xb6456349178e02 0xb64610495b85b6 0xb94563496185b6 0x285e3738a09956e))) (q (q (w 0x39ea5a2c9fd0995 0x5bc1c34b6d8516 0x1c0d243879212 0x131c2358b00800f) (w 0x8b427c84ca834b 0x1c3ea44f987d2 0x10542ad83c909f2 0x35cc1eb8c76800f)) (q (w 0xc541608e870b4a 0xf2420a80070526 0x1f5420a855b0fa6 0x3b1a003c4150ab6) (w 0xf26528800d0022 0x10560fb82d91332 0x13e60ce81cb056d 0x3254006801319e1)))) (q (q (q (w 0x1644c2499985ea 0x1c3c5d2cccd18b6 0xa542f68469118a 0x23145d28bfc98e7) (w 0xeac14a85ed08d2 0x6bc4cd8c7305f2 0x17ac707851704e6 0x266412c8a4d04ce)) (q (w 0x2d2c0fb84150a7a 0x1c14a831909f2 0x234c044809c8757 0x333462d89e90736) (w 0x17ac1b48e83001e 0xa542f68469118a 0x316c67e89aa8113 0x242c1d54ba58cf6))) (q (q (w 0x11a4044899b174a 0x17b40d784f10a2e 0x99c7078a4d0bd6 0x231429e899904b2) (w 0x13e45a5841503ee 0x22600382950632 0x964133814f0bd5 0x144466e414f852a)) (q (w 0x13e4044814f056e 0xa545a58319082a 0xccc3d74007800e 0x59a044c43d16de) (w 0x1a188c16b0622 0xb7c1758f1f19f2 0x20f4003894b062a 0x30847028c228757))))) (q (q (q (q (w 0x20e43b34999958e 0x305c2b8483985f2 0xc4443485bd16d2 0x1d7c57b8b1704da) (w 0x1d643b18c7f1072 0x9ec41e82f911ae 0x252c14885f50526 0x15c241cc31709aa)) (q (w 0x394a5d2c4c70b7a 0x17d44cc82211072 0x252c1d58291062e 0xbac4a64839800e) (w 0xa44485883905be 0x20f4003894b0756 0x17d42948c228757 0x12cc2c18e3907e2))) (q (q (w 0xc5c5d284950946 0x252c42a88c91842 0x20e416f8e4c9073 0xeac46488550e36) (w 0xeae003894b107a 0xbac64a81bf16e1 0xa545a5831905be 0x1e003894b0756)) (q (w 0x3cda1d5c28b1299 0x37d441cc4cb16ea 0x1d844dc8c2b0eae 0x33bc3ab494d85f2) (w 0x1d8c2fb894c9333 0x1d5a4a6c2f90d2a 0x1da25bac75f1a06 0x6824a6c2f9129a)))) (q (q (q (w 0x35dc10982cb09b2 0x2dd434a41a18a72 0x35f2109c7670ec6 0x253431842cb878a) (w 0x17e410783ab0442 0x271418b83150526 0x26e441c43ab800e 0x25362fb8df51073)) (q (w 0x397a5bac7a3110e 0x1e8c5ba8c2b99de 0x1f525bacf21110e 0x171c3ea8c2b129a) (w 0x39f4790888716ea 0x27141d58e6d0442 0xc5c10782930516 0xeae4858007062a))) (q (q (w 0xa2c1118e6d1c99 0xeac2fc8315062e 0x1da21d5c007138a 0x116c14349199232) (w 0x1f5c39287890d86 0x3b5c28189191962 0x3b5476c820f1bd6 0x3b8400385f9190a)) (q (w 0xa1e00381bf14b6 0x24663b18cb10fa1 0x24641438a1f1529 0xa1e00385f9190a) (w 0x17dc3b48f3f1279 0x308c3b082e51233 0xeac2fc81f70582 0x3cec1438d91000e))))))))) (q (q (q (q (q (q (q (q (w 0x3b92143c0070bf2 0x39da4a6c81b037e 0x25344e2ce6d05ca 0xeac2fc81f7050e) (w 0xb0448c4287800e 0x308c17487610ec6 0xc642fc88830522 0x364400383ab050e)) (q (w 0x39b41748e769233 0x17e414888831232 0x1c1d582870632 0x132c4b48a0a850f) (w 0xa1e48582869233 0xef41eb8d470ead 0xec54a494d9e6e 0x17dc584875b129a))) (q (q (w 0x308c34a823f149a 0xeac18c81f7045a 0x21542fc87611126 0x15da4a6c007050e) (w 0xa4c6118c7f12ce 0x1d9c4a6827b0516 0x21542fc87591126 0x36424a6c007050e)) (q (w 0xeac18c81f7138a 0x1c14388550bf2 0xa2c7424967929a 0x253414388551906) (w 0x25a61d58967061e 0x44009818b0691 0x1b0a008c203001a 0x32c44e2c7a308b6)))) (q (q (q (w 0x15dc72785010bbe 0x3cdc1eb8011118e 0x17e44b485f71612 0x2534003828710aa) (w 0x259c149828b04f6 0x39b44638e768023 0x17e44b3828b0022 0x46003828710aa)) (q (w 0x7dc2698e0f1a6d 0x2a1c6ee8a0311a2 0x2c2442483d70992 0x442ad8d3d1ae6) (w 0x461d5828710aa 0xa1e36f81170f5d 0x421d5c4a30991 0x14c2003c0070be2))) (q (q (w 0x1e943d187a10a72 0x463fa87ab0f4e 0x1e5a298c241031d 0x1fa63f487c90aba) (w 0x8de2ef8237138d 0x3b6a4a6c2f30c61 0x1d9a4b3c7cf059e 0x2b5c71f49699b22)) (q (w 0xb6c69b888b0e6e 0x2afa445c2c105b2 0x271e69f82d905b6 0x287e3e985570f95) (w 0x296e3eb85570f9d 0xc5247fcc7911fd 0x12544914abf8516 0x1d3c3a880d31396))))) (q (q (q (q (w 0x26e43a4874d0e96 0x321478d40d3800e 0xa4c18a8007138e 0xa4444540d381a6) (w 0x3a72445c3170632 0x34c69f4237846e 0x271c66b40d3800e 0x9fc69f4ad790aa)) (q (w 0x34e00380d315ae 0x34fa5bac59b04e1 0x34e06980070bf2 0x1d7a615cc9f0c61) (w 0x1d22639c7610aae 0x1d3c3a887471da6 0x245c36247478e96 0x243e48786ca922f))) (q (q (w 0x242c74c8f231529 0x185c2634c7781a6 0x11546258197136e 0x8dc11981350262) (w 0x3c40318ef502ce 0x9ec74c890b1dfe 0x34c4858e99129a 0x20c0cb42378522)) (q (w 0x59c67781310f36 0x253477f80f102d6 0x1f5456384190d52 0xc3c11b87e30fb6) (w 0x3a6463b828b0522 0x8de069890b041e 0x3c7477f8c311735 0x2c1419646178522)))) (q (q (q (w 0x132c26384ad094a 0x3345ea494d936e 0x39ec0fa832d0122 0xbcc4a6845d08c2) (w 0xc5414582910c2e 0x83c3a3823705ba 0x35aa11bc90b01a6 0x8dc445461780c6)) (q (w 0xbce03182f2846f 0xeda11bc5f9046d 0x119405847479bea 0x8dc1498a230163) (w 0x6fc66e423781a6 0x674662488b992a 0x222e18c83151116 0x25363af89670dbd))) (q (q (w 0x235a445c2371115 0x229c3af496780c6 0xbe43b487650ec6 0x9ec11b87f50c62) (w 0x3a644b48e991116 0x235a445c2370fea 0x17dc79f48a79e46 0x229a63bc2e90c0e)) (q (w 0x1fd431880d3046e 0x180c160831498f3 0x17dc3d745d18ba2 0x159a63fc92b0936) (w 0x1f1c10785390ba2 0x17143e783190b8a 0x3cea2e8c7f518f2 0x174463cc7c90b8a)))))) (q (q (q (q (q (w 0x18c22e8c2370fea 0x8dc3fa80d312ce 0xb340d04c838ba2 0x180a0d0c7210afe) (w 0x14e42e281a11c22 0x1f3c3af87c71a7e 0x1fd41078c830b8a 0x31da0d0c88b046e)) (q (w 0x68444583170582 0xa441458c230a72 0x1fd46c882370ba2 0xb346c88760859b) (w 0x1fd476e82370fea 0xba46a742cd846e 0x14e463f86df062e 0x17143e7875f0f8e))) (q (q (w 0x222c11b81a1059a 0x6862e882910516 0x31e2166c5c51b21 0x68611b87f50342) (w 0x1b9c49585f719fd 0x1f6c3ea85390ece 0x138c6bb45d18fc6 0x1d9c18c820f1a7e)) (q (w 0x138e3f187db0a72 0x1ac0378add0e09 0x83c69f8c779a86 0xba455b86a9062e) (w 0x138c1458291158e 0x1d9c3ea89690ba2 0x1fd444581a10f9a 0x132a0d0c23701a6)))) (q (q (q (w 0x356c265423787d6 0x2f52271c4611896 0x17464d184b110ca 0x2f6c74581c51b0d) (w 0x3ca43e941c5955e 0x18c42e18ea11c62 0x222e4f58c2090cb 0x2192179c2f30035)) (q (w 0x170c56748658aaa 0x1f843ce870712d3 0x219626a81c510ca 0x3962567c2911c3d) (w 0x313c34786f5078a 0x266434a4c798dfe 0x1bfc6ea86cc9333 0x38443004c7f8dde))) (q (q (w 0x1d840d38f3f0a72 0x2fbc73086ce8c03 0x320e4b985391a86 0xcf422289b7046d) (w 0x6b40e58d1509f6 0xc5418c81f70a7a 0x8dc642888a846f 0xc640fb8f231ad6)) (q (w 0x71418a82d91216 0x222e06981a109aa 0xc544e38227046d 0x13540e2888b0632) (w 0x38c2113c0d30342 0x1b9211bca951aca 0x3b0a445c6c702de 0x135448581c5046e))))) (q (q (q (q (w 0x229c73f81a31a7e 0xc5418c820f044e 0x89e0d080d31e46 0x2d9c61e8b6315f5) (w 0x59c0b58ef5026a 0x1c0211bc0f117ae 0x33bc3e948a798f2 0x18c42e18ea11c62)) (q (w 0xb6c73d4a95841e 0x1e7216dca95062e 0xb6c3eb87e115be 0x242c148828b1d3a) (w 0x71411382f30c2e 0xb6e06981a109aa 0x185c16d8e671cf5 0xa2c069890b05e6))) (q (q (w 0x17f216dc2270522 0x59c7858ef5025e 0x3a7254acb1701e2 0x1d46a1486590ca) (w 0x2b7e69b8d391846 0x198a5b3c20f0442 0x198e1ef8c5b1346 0x24940fe89191d7a)) (q (w 0xa4c1458b67062e 0x13540e28d3f0522 0x242c54a88651d86 0x34c11389670342) (w 0x30ca113c2db1a7e 0xd045d08d9d11a6 0x21966b2875685b7 0x4446b286cf0f29)))) (q (q (q (w 0x14e4371486590ca 0x219436986e117de 0x68c16d8e6318fe 0xbd47078e550bee) (w 0xc64160820f03ee 0xb6e69f8f23062a 0x12400588191591 0x13cc6b185a09033)) (q (w 0x2694586824508a6 0x12440c88850812 0x2066078816702d6 0x3a2427e826d16a5) (w 0xcbc43a48658682 0x320c41084fd0d46 0x31fc4b986310c02 0x20864cc87608c03))) (q (q (w 0x180663f86011ab9 0x69c7308f2d062d 0x2ef43004875841e 0x1ee2300c97310ea) (w 0x1c1c3ce86ab14f2 0x180630087dd0fae 0x125419783a71d01 0x268c1fe84c70892)) (q (w 0x3cc04d806b18b6 0x24641de83df0cc6 0xc5c160892503fa 0xa2c4858c7f16ce) (w 0x26e69f82910526 0x88418b82c11a75 0x3a9439b87070222 0x180404d87690dd2))))))) (q (q (q (q (q (q (w 0x138c29388650bee 0xa2c14889671032 0x17e44858d3f05b6 0x89e0d080d3044e) (w 0x1c5c3448cef0cf9 0x9242088ac5002a 0x1f844b4879c89c7 0x4ac09384e30fba)) (q (w 0x7e40fa809102a6 0xa2c3a28233114e 0x35ac18b820f0522 0xb7418a82f3046e) (w 0xa441798d6b1d36 0x71418a82370516 0x17e448582dd09aa 0x24611381a101a6))) (q (q (w 0x33ac0b3811d1109 0x1f4a095cb1701e2 0x35ac4108d431d92 0x86435341f592e6) (w 0x34fc48581f51e0e 0x242c0e28e9d1d9a 0x89c0958d6b09aa 0x6840488d3f01a6)) (q (w 0x326c55f8c2483eb 0xb947658bd8846f 0x2adc56783150632 0x30847648e3e85bb) (w 0x7d455b82dd0516 0x34c567812b1ad6 0x24469f82270342 0x31c477d82788257)))) (q (q (q (w 0x2b2457d81af068e 0x59c08e816b110a 0x7d60788f2319d6 0xb763b48ea51aad) (w 0x149c6408327152d 0x1d5a179ce8910ca 0x138e3b08695184e 0x149e1748d431a6d)) (q (w 0x2f544d18af50659 0x3ac57b80cd0b32 0x26dc5ef460184da 0x18042e8882188a2) (w 0xc5c11981f90492 0xa4c14584e30a4e 0x3b9c14882f312e6 0x34fc0d080d303ea))) (q (q (w 0x1a8c6ec869e89c7 0x138c0d38e5d0432 0x3b9c14882f30bee 0x69e69f81a101a6) (w 0x69c355821905b9 0xa4417989731216 0x68406981f51dce 0x83c30941a79a7e)) (q (w 0x38fc35282e9062e 0x229c0d387630fa2 0x3b9c145829105e6 0x34c0d081f51a7e) (w 0x33c45288270834f 0xc5407980eb05ca 0x321474482f316a6 0x83c56f42dd956e))))) (q (q (q (q (w 0x2adc18a831905ca 0x34e46ec858289c7 0x308c71f87371a6e 0xb74271828b0bee) (w 0x69c6428ab7046e 0x24469f812b03ea 0x24611381a101a6 0x1f6c3ea8f290d51)) (q (w 0x256a095c79b0e9e 0x7140958419190a 0x32ac50b412b89aa 0x1e6c79486a90832) (w 0x2a543ea81c50e0a 0x2b3c3a787db09aa 0x4ae3f1812b0ece 0x2c20d3cb171e15))) (q (q (w 0x4ac06940b18526 0x31da095c0910342 0x7d440c42278432 0x17dc04d41f59e46) (w 0x7d464282db05e6 0x1f543b382270d52 0x2443a787e30fb6 0x34c0d0812b0bf2)) (q (w 0x1aa420c8c851412 0x17e43ea8767044e 0x1f6c069874f0256 0x185c73d40918122) (w 0x294204dcf230516 0x2db418a8a4d05b2 0x2b5c69e809b193e 0x244069885504fe)))) (q (q (q (w 0x4ae74c8c2a8137 0x1f4a0d0c28b1755 0x89e37287651956 0x26c786812b0121) (w 0x26c69f8d3d01a6 0x256c55f8ac68137 0x25ca095c85504fe 0xa4e0358ca1116a)) (q (w 0xb6e1b583410805 0x89e3f082270e05 0x35cc1a083d71d81 0x13545db42dd89aa) (w 0x30aa20cca9505e7 0x3cc461084e38b86 0x34dc2ad8ea904fe 0x149e754827f1e62))) (q (q (w 0x327c29389eb044d 0x15e41008924844f 0xf9c1f483191416 0x89a100caed045a) (w 0x149c058820105ba 0x34c04d84191d52 0x8b46ee42278122 0x328414984cb0992)) (q (w 0xf5c22e88d085bb 0x34e4424834107cf 0x80c57584e30ac2 0x89c46381a11842) (w 0x24404d84191d52 0x2c24196422781a6 0x2a2271c49f0942 0x125409580b10402)))))) (q (q (q (q (q (w 0x244069828309c6 0x231c0d08ac68257 0x6c11387050256 0x26c7548419193e) (w 0x66a04dc09101a6 0x1b3a095c19d0522 0x1f1c3af86df120a 0x3c020cdc5c50f9e)) (q (w 0x59c0b58eff0bee 0x66c318422781e2 0x7fc492419b9a7a 0x8b41f483190af2) (w 0x66c69f441995da 0x17e442a8227193e 0x66e069809b0122 0x1c1467f84190151))) (q (q (w 0x327c2fb819b0fc6 0x26c2fc80d3044e 0x353a054c09110aa 0x66e6118ac7059a) (w 0x215405488c70342 0x26c2fc8d3f1a7a 0x3c9c37f40a98122 0x1d5a113c6cd0e0e)) (q (w 0x44c552847f05b6 0x1d6c79f86d30ec2 0xc0d442cd8ed2 0x61c32386570ca2) (w 0x136426e8bb88007 0x7b412681b50006 0x350c1588d3b041a 0x194c32c400383b6)))) (q (q (q (w 0xe2412a823b0a82 0x304303860503aa 0x126c69d8149028e 0x1b8436182cf195e) (w 0x156c00141878fae 0x1b720dac1870007 0x6d43dc87b10d9e 0x2fca0dac2cd1a82)) (q (w 0x12446388850406 0x5ac14588190236 0x3afc0788f2302ce 0x89c1c381b483ab) (w 0x158c05882010526 0x34fc75f84e10afe 0xa058cc9f0bee 0x160c16e80038232))) (q (q (w 0x68461182371a6e 0x75464f80b1118e 0x17e475f85f71a7e 0x26c2bf80a909c2) (w 0x1e4a048c09101a6 0x10245a1409b8ab2 0x2c62fa80908153 0x3a8a069c8230dfd)) (q (w 0x1c4858f0d11ae 0x29320dac0b11a7e 0x5ec34741ed9566 0x8061c389090d9a) (w 0x6d604885f10369 0x8366a88d410df1 0x66a11bc1170971 0x34f442a894b1192))))) (q (q (q (q (w 0x6d405880911a7e 0x66e0398d428163 0x1d40dac2f90005 0x29e42f9875a8477) (w 0x1d8437786950eae 0x2574750424d8ec6 0x235c0ed86311d5a 0x1bfa149cd3f12e6)) (q (w 0x1f543e9879512d2 0x4a149c2930fa2 0x252c0d38ef51cd2 0x2b3c0488d3f000e) (w 0x88412641a78162 0x88661182eb062e 0x12cc1768ba5062d 0x3b447348292849b))) (q (q (w 0x7140d388d70442 0x252c48584d5159e 0x2c42fa8d3f000e 0x1d400141a78122) (w 0x2442f881a68443 0x1c4398282834f 0x123428985f51a7e 0x1e05881a70122)) (q (w 0x3c8a058c2411a21 0xcbc512406380c6 0xa4e6468168834f 0x2272166c2451a21) (w 0xa1441542db81d6 0x106617182be870f 0x136612080eb1069 0x144e120892f148d)))) (q (q (q (w 0x149e139827b1e2d 0x1b322a0c0e51c11 0x381a2e8c131024e 0x47c342460181ba) (w 0x2ff44424617825a 0x17542b54653825e 0x3ac52345d5861a 0x1dc4397876c8cb3)) (q (w 0x37443f1472f8eee 0x16842f88d629047 0x4b4098868690cb 0x10be217815a90eb) (w 0x339244ec3330f31 0x22d62088329083a 0x24163ba85570eed 0x242633985570d11))) (q (q (w 0x2dbc21e889d0f95 0x22d645a897e913b 0x25e2492ca7d0659 0x2a641d98327071e) (w 0x257605e8a5c925f 0x34ea4b3c50717c1 0x30d43b64969858e 0x26e04d87c69333)) (q (w 0x1d4a504c9510765 0x1e52505c2f91ad2 0x26e04d85570aba 0x285e37e85570dfd) (w 0x190602780490c81 0x194e21881330ca5 0x362a512c8651a21 0x20141564a4787b6)))))))) (q (q (q (q (q (q (q (w 0x2c7252ec309100b 0xf2c1bf4a7988c6 0x20c48883450776 0x29e400488591376) (w 0x4ee6f4813a9567 0x17ec09d85f7162d 0x256435d4ab79566 0x7425e86d90eae)) (q (w 0x9ec14a829b026e 0x2adc43f8ef10242 0x2453c8ab30bf6 0x17cc38344bd8016) (w 0x124624883ba92b3 0x1242032c2f100c9 0x20c0058b150052 0x4ee09d85f701da))) (q (q (w 0x3b425e800b1e11 0x17ec2fb813b10fe 0x118c247844c8277 0xeea09dc13b01e6) (w 0x9e40148491973a 0x2552559c2bd097b 0x2442c89bb182a 0x38a256fc13b156f)) (q (w 0xaf413c4af582d6 0x1144014802315ea 0x4ec56f80f308c6 0x4ec07681668277) (w 0x1bfc25f87a295bf 0x2d4e1bb885a9687 0x36c443f885b10cd 0x13545318adf10fe)))) (q (q (q (w 0x2b7e56f887f0bee 0x128463585f3166d 0x11441fd833f065a 0x118c53c844d1a0e) (w 0x2ffa53ccadf01e6 0x2442c89bb0106 0x2b7e53c802f0276 0x354c37c84c10f21)) (q (w 0xd0c0118bff16cf 0x2b7c079846308a2 0x2409d8a79005e 0x2c2fb85088277) (w 0x33d4207450981da 0x142409a816694f3 0x35dc43e450981da 0xcec2f988b695bf))) (q (q (w 0x256219dca3b07ae 0x134419d87011aee 0x1c0c09d887f0dfa 0x298c2848b43097e) (w 0x12fc37785f709aa 0x1424465887f003a 0x21f41678d2692b3 0x1bbc5a186cd0be6)) (q (w 0x93456f4b6d8e06 0x1c0c2688b6d0342 0x23d437787010dfa 0x9362848b430276) (w 0x1d640ed85f30021 0x4ec19d824d097e 0x21fc4ac8b431196 0x135453185f70a12))))) (q (q (q (q (w 0x46284887f0bee 0x8400f85f71629 0x13a2008c00b0022 0x42126c62b086a) (w 0x2fc41da40118bf6 0x2c4d183cb06ee 0x3cc1a184510bee 0xfec57e433b8022)) (q (w 0xed64d18a3308a2 0x10d637e84c10f25 0x1e5c3ce8e5d10f5 0x27a445384c10f2a) (w 0x235421a813b11e6 0x14260bb86ba89d3 0xcec1da84a109d1 0xcee00880f30be6))) (q (q (w 0x13a631386211d89 0x21ee38084c10f2d 0x20a219dc5fb0675 0x2c545f88981091e) (w 0x17ec00880f30016 0x2e5a19dc5f70676 0x4407983b50942 0x10145e2433b8676)) (q (w 0xcec0d78ac5068e 0xba45ea40118022 0xcac0d08ebb019a 0xcee0088ab685d3) (w 0x28cc22883fd15f9 0x350449443b59346 0x1ec43ad86dd0f72 0x1bf2247c4e90976)))) (q (q (q (w 0x123a453c7af0976 0x9ec14882e90be2 0x4ec478800b04ee 0x11545c08011114e) (w 0xc9c282834308a2 0xba619d80f3076a 0x23563dc84bb0e0d 0xba4494c02117cd)) (q (w 0x3cc1a18451134e 0x394465e42e98676 0x1ecc1b6882a92b3 0x247c03e84e90976) (w 0x8fc13d82a9039a 0x44478827904ee 0x114422a8b810276 0xed419385050686))) (q (q (w 0x24a409b833b01e6 0x269c00888a705d2 0xcec079834308a2 0x2c4d384110bf2) (w 0x3cc0088b6717a2 0x3bf456442e98676 0x3cc0b585058042 0x2bd4414491f8676)) (q (w 0x24a619d80f30022 0x20ee3d9883b0f71 0x2f2a48fc91f05d1 0x3cc0b549818016) (w 0x2f22174c2e90676 0x247c17489a78016 0xba619d80f30022 0x24ba48fc5f91251)))))) (q (q (q (q (q (w 0x141448f43438686 0xed41ee834316ce 0xcec008813b01e6 0xdfc51d413b85d2) (w 0x269c0b58b6685d3 0x3cc008813b1302 0x31c413a413b8676 0xd0e5ed859f09fa)) (q (w 0x1174208859909fd 0x6bc5628b1d068e 0x2c008833b0276 0x4ee0998a268023) (w 0xcee38384c10f39 0xed6040864102d1 0x26ec42c8011182a 0x20444081408a0b))) (q (q (w 0x17e40b581671bee 0x4442c89bb0a0a 0x12ec38f4505805e 0x12ec38046418cc2) (w 0x12ec376471f8f66 0x4e41d946ed8e86 0x24a622e8445123f 0x1aba55bc04d0771)) (q (w 0x247a564c6bf0976 0x111c55b83fd088e 0x268a56fc3fd0272 0x19042658445105a) (w 0x3c45b3801101d6 0x16d611f85b495eb 0x14fa57ec5b11491 0x9ac43181370fce)))) (q (q (q (w 0x12b421582010b42 0x16d457e88f1098e 0xf441e581391346 0x96c56f8af507b2) (w 0x1c7c56485f90be2 0x3c40728b670c82 0x17dc282801101d6 0x123c13d88628a7f)) (q (w 0x123e37684c90962 0xf2c09c83fd12ed 0x118c22e88308b6b 0x102458682cd0b42) (w 0x167441a46ed848a 0x20ec25d84e88fcf 0x8fc2478137050a 0x11944788ac9106a))) (q (q (w 0x11344bb845508c6 0x16d42fc85f10fce 0x141429f8011114e 0x278444241378bee) (w 0x4dc2f8825b0dda 0x17dc282853f0022 0x4dc3f3897e826f 0x442fb85050a7e)) (q (w 0x1e8425f86fc826f 0x1e9425f8700891f 0x9361268a7489d3 0x140c38188a3126a) (w 0x25da29fc8f5097e 0x1bfa1ffc97b07fe 0x1e623f3c7b10976 0x13043ca48318982))))) (q (q (q (q (w 0x20c4381483b8dfe 0x24d61fd8a3c9063 0x11845a04977966e 0x1ed425d870294eb) (w 0x2ce409c8a6a8977 0x2b4622a8ad09593 0x23d429f87a710ce 0x21fc24784e910fa)) (q (w 0x149a247c5f3026e 0x124c02488850172 0xedc49483b30882 0x4431089a306ee) (w 0x117409c850308aa 0x1a1c05c88168a4f 0xcbc22084930092 0xddc1db89290766))) (q (q (w 0x1f7c09c89a309a2 0x189c31585270faa 0x11844c7845d0022 0x2e440a82728a4f) (w 0x11045ae8049110a 0xddc1db83b31252 0x4431386211346 0x32e44c7813908aa)) (q (w 0x11742f985270fb6 0x4944a6452788c2 0x11045ae8049110a 0xddc1db83b31252) (w 0x17ec00886211346 0x263c09c85f3026e 0x117423085270f9a 0x131c092c48f026e)))) (q (q (q (w 0x12144c6844886ef 0x4941bb84a1093e 0x2b445344125891e 0x140c4918539092a) (w 0x20ec418833b11e6 0x1884092843510f6 0x4962f981370c56 0x332c4d6433b978e)) (q (w 0x11221bbc13910b6 0x12241bb84631266 0xcec250849f090a 0x4942f981370022) (w 0xdde2f989768677 0x26b426284851925 0x2f041bb8329165a 0x17cc092833b10fe))) (q (q (w 0x270c1394125826e 0x11545548411017a 0x3ac32040bd88ba 0x2164008882d08a6) (w 0x268c09c81a716ce 0x134405e845d16ce 0x216445384bb0fce 0x49409b871f098e)) (q (w 0x235449187e6817b 0x1c7c05e849510e6 0x21645b38a750976 0x2f1a05ec125026e) (w 0x29245648b370856 0x29d405e88f108c6 0x4dc092885916ce 0x9e406e82a8817b))))))) (q (q (q (q (q (w 0x6540c5818f1a8a 0x134412641258332 0x19cc33d85a50a06 0x19f442886870d12) (w 0x3c0c05e41a790be 0xcee0408944849b 0x2f4008824d034e 0x59a0d3c1370be6)) (q (w 0x10d607883778ca6 0x69e05e8011034e 0x9344e08bdd0179 0x2732220c1a70022) (w 0x274410c82131a86 0x273c220806b0bf6 0x9344e081331356 0x2f4008862113a6))) (q (q (w 0x2f40088435034e 0x1c3a109cbc7034f 0x1a1429c85fb1256 0x188442f867d0d12) (w 0x84c19d84a5092a 0x3c0c2f980bd0022 0xb6c4424213817a 0x84c07884630276)) (q (w 0x4ee0d380bd0022 0x132c109cb2d07d5 0x26ac53c837b10b6 0x4478189c10266) (w 0x69c2f980bd026e 0x2c441a5424d8276 0x118c4bf845107f6 0x69c09d824d01e2)))) (q (q (q (w 0x2f409b80110be6 0x2f400883b48277 0x9360088880834f 0xbc0d3801110a2) (w 0x22120d3c0bd0276 0x69c0788011049a 0x69c07889e1017a 0x2ec5bd41a7817a)) (q (w 0x26ec078897f116a 0x4dc05e813b034e 0x2c0c4c740bd8022 0xf5c30488490992) (w 0x2f442c85f310b2 0x11742308924826f 0x132209dc3d708c6 0xf5c23089790732))) (q (q (w 0x4dc05e89a308c6 0x69e1128e94826f 0x4de05e81371091 0x2c9c45b83651699) (w 0xecc244896310b6 0x36c42f98a9f0186 0x93605e83d70022 0x17d400e856d1071)) (q (w 0x1e7c05e83d710ee 0x2a7a19dc24d005e 0x24bc061834d064e 0x11061428acc876b) (w 0x2f41eb80110769 0x144a1dac33b049a 0x2c9c1bc8713182a 0x2f41eb801110b6))))) (q (w 0x31ea244c3b5049a 0x17f424489631646 0x141405e83d70022 0x9361da833b049a) (w 0xcee078801106ed 0x29aa1bbc137049a 0x1dac3d70276 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2312459644815663486558889796952078),(3,136352394903646),(6,98967590600839),(8,1106015),(9,98967590600851),(10,657604719695413264),(11,149741191130553662249109534473439156699170),(13,6308741166),(14,117660630597718),(21,1040445323644903559),(23,14630510679),(24,515045625707084013109853143180),(29,132504104460441),(40,114363102224523),(49,14429708351),(50,343044506834266502988839716224238173159562),(51,66498447197157976588845200),(54,24181431194046605044023303),(68,4665493986364567476462986988216342),(72,1135043458492268638),(73,114910240563337),(76,990895283994075281),(77,15436726383),(84,1094501717474140307),(86,65289816507438526236926088),(87,963872585375948886),(88,118210050850963),(94,16108011615),(96,27808651428791457931272211),(97,1049465171377447046),(98,14497259731),(100,990894734506696851),(105,6862900424637438738446),(124,71333560143779537324466315),(126,66498926681891257304948876),(127,65591900248762061748813964),(134,534850550051423518200243028102),(146,9150449839109366169734),(148,8117553796212875042955),(149,9298244486775166017692),(155,126457730023519),(156,14228791503),(157,9335137995265630986447),(158,981886983952629915),(159,116562259992776),(165,954867036932235413),(166,121508115734677),(167,1121528811319959733),(168,8154433764214355206280),(169,56826155056903920744022156),(178,85222285762590),(193,2089335797133173826439968242941962),(195,23020390453000155398648245765987092822128966492186),(197,91819019944070),(198,94018043199622),(199,98416089710726),(200,124804368777350),(201,14794739135668052885538),(202,92918531571846),(203,95117554827398),(204,99515601338502),(205,3947959048583220944913),(208,12953493661),(210,16175038617),(211,72845455256518530608226440),(212,1324114368224616454),(213,842274296932130951),(216,932356186828955793),(217,87421711663243),(218,282282671486287045049010348046),(224,12886425663),(225,900811744359817350),(226,74962330121229603585056975),(234,5111781311830842408133032033075359),(238,2150183021712667094620374800023562),(239,10994736881380184383498),(240,846779545826812051),(241,12483649679),(246,126456186683569),(250,623996742166846376299424333983),(256,711654513233231905),(257,124806650757288),(258,33550089841283958229434394),(262,981871590654828571),(265,623997044361407779714067169424),(269,37783396267791064020287513),(270,170161290326065379612711287315088955375650),(272,2312459644815663563121733535129631),(275,9298253474730953007134),(282,131954281685136),(283,3948017612972643278877),(285,282282671486287056044932063263),(291,1089973376486105234),(292,117110606110860),(293,297135834677140163880982691864),(294,126458200186975),(297,4612100385331395076128),(301,1884387),(302,623997044361407791257462661287),(308,10603716638),(319,132504104689837),(321,16175038679),(323,8486484144393913065499),(324,297135834677144667480610062360),(329,986380138286530694),(342,32989308665882),(343,2535593382718844513869897874538527),(344,3948013091778883608607),(347,9298280542513307066548),(348,1121529364297031849),(357,4169428079254035374094),(358,133605092688019),(363,2515266397298923014271456770277404),(365,120411020517523),(366,72846303995923494949216271),(368,64684505060910222651138134),(372,8892312542059915460743),(376,1135012671898730652),(377,1089998117846605983),(380,516155),(383,1094475875192381578),(384,270248416054075421),(392,927828944480239750),(402,282280555275775397087943393298),(413,120410952949855),(417,40380168722265586348964992461672071318),(420,8523413693231168536710),(430,132506722140336),(436,128103306305670),(438,8043492068451037167649),(440,127007620407462),(441,12175328513094859710474),(442,12175328519691929477130),(443,126458535731295),(445,986403780873633931),(448,1085489020191482032),(451,4464621008332886638617),(465,481935193277063238),(469,16980336848),(474,9335137995265496703176),(483,9187455944189598089355),(484,1121502422168338600),(487,116562259992721),(489,1121528814205788361),(490,954876934080757899),(496,132505379938449),(499,8892308042858536435910),(506,12349333639),(508,12470512451469814947858),(511,968387733029568659),(513,132505044336838),(522,9298280515572386455729),(524,6899884019420209848474),(535,74054823978158554413744268),(537,1135041812513890484),(538,120410952949894),(544,4612231017210124443673),(566,136903761952921),(570,9298280542513307295960),(577,8892375600151817486536),(579,133055739748507),(581,75264524642109967228846280),(582,139104396050625),(584,981898531508961418),(595,121510733349021),(596,16443580632),(603,517964540790104138),(604,481935743771074586),(606,65894094922767012350476423),(617,136355079839911),(618,1982691),(619,134702658117778),(620,1035946124345761926),(625,1135039612752470235),(628,1080981568917209183),(630,12416393279),(636,9298280542510689689769),(643,15436767379),(644,7600743148397011410975),(645,990912328638914699),(646,2271889873848535090615370251567138),(647,13282196222757367775272),(649,1035930728699945094),(660,3468402267056396263453),(663,977398780709626007),(664,102816350814342),(669,38690238422653799192395824),(670,1080970025790406800),(672,689133765377704022),(675,1121528812594897041),(676,102816351092904),(677,9335151511561802580140),(690,972895731106390183),(694,139104932995265),(696,1139544860908814513),(699,132506721984685),(705,981883686357368922),(713,1121529913448792243),(725,133048558280751),(726,13724918087124272185396),(730,1094492920978464918),(733,1121515068766748853),(734,1117027414004408500),(735,1135041810500378803),(736,16712081628),(744,842258351797813276),(745,38690238458687544080433209),(746,21270102398784581381550849206648176672),(747,136904768684225),(749,4612194984014454988817),(750,41210530541727617545370098768387653766),(753,3948017612972643278879),(768,689133765377703966),(773,9335174030106943537182),(777,3947868970543292342289),(778,16711909580),(779,6899798441129537486876),(799,14351864145614343323654),(801,15089887040847405711394),(802,14315123789751604543522),(803,14499591230488700059682),(804,14647165183078376472610),(805,3186983),(806,87421510426771),(807,11031603344631304355874),(811,34458075442046894512341010),(812,118210050703507),(813,4427745561524495081490),(814,80273610948654),(815,85769356435484),(816,711649014735487006),(817,118211526967441),(818,12876277769596593307714),(819,297140974714950986839901093940),(820,15052993570294320398402),(822,4243233079294843084879),(824,4722659249833994616863),(825,1035908187906162790),(826,118208171581587),(827,16980582608),(829,1089951383434608754),(830,1080944184179867760),(832,121510599155912),(834,702641815480746012),(836,80273610948714),(840,562985691509096496),(841,517963990765748250),(856,684627416971264024),(871,4612167936026263920666),(885,414381198463688735),(886,1135040711928504467),(900,562999986703556637),(901,7084252354570109820987),(903,837749804301860922),(905,8043744266731232739423),(907,927821796849270862),(909,963869287847886934),(913,517964540790104090),(915,47756370313932436784406558),(917,3948026620722459328591),(919,65894058092298469361844250),(921,4612231017210325770269),(922,132505984000209),(923,1135006073687965820),(930,12953551001),(931,62569364289242712597422128),(962,4353954082181329248306),(982,1121528814205796553),(1010,1094495120471548102),(1012,131956832059503),(1013,131956831281254),(1014,14832836817),(1015,113813011112078),(1016,9335174027911947329752),(1017,136903694032953),(1018,16108011631),(1019,33247747651866065744683025),(1020,4722659247634904252433),(1021,38689795484596856347164689),(1022,5050916745209359873376302155800776),(1023,508963937799643153),(1024,8486484160886587252763),(1025,6161744005855139651682),(1026,675572933414297626),(1027,9150666051479267770566),(1028,972895730972352647),(1029,119311240405195),(1030,977397681265098894),(1031,118211191816342),(1032,4169256928722756689952),(1033,8855139778499468304443),(1036,5111781311830473401178020348420252),(1037,136354878636151),(1038,113810125045905),(1039,4868362675143939162794154221756555),(1040,1040450275608526998),(1041,623996737628375285744263356448),(1042,12482781247),(1043,113812742217870),(1044,118208171557006),(1045,508942495779250208),(1047,1139528365952344150),(1049,34156212980577554080808998),(1050,126455783800966),(1051,118211527385238),(1052,9150566962940408881304),(1053,113260301729887),(1054,136355683942519),(1055,38690238206454625577926688),(1056,995401079087382592),(1057,1121528814205984944),(1058,1040449725315334286),(1059,13960290457),(1060,16175005903),(1061,118208171548814),(1062,118208171557017),(1063,10671571097),(1064,963850593868234838),(1065,4722659249834732945440),(1066,16174817449),(1067,16175005897),(1068,119861130018911),(1069,16711885004),(1070,1135026967227105375),(1071,1134987379708313724),(1072,864771402066083904),(1073,9298028310144627409052),(1074,74962366951659658565591218),(1076,16980312271),(1077,1040449725382910154),(1078,16980582607),(1079,16980312264),(1080,16980238489),(1081,16980353224),(1082,9150427321111833264248),(1083,1139528363737342043),(1084,8043712773423704948874),(1085,1080977170870698079),(1086,1135024764445753439),(1087,117661569892447),(1088,126454508707974),(1089,12953493680),(1090,82473171107974),(1091,1135043459901522039),(1092,106113543643272),(1093,8928926776787827171359),(1094,121510733381832),(1095,113810125045899),(1096,113812004135051),(1097,1117010367815278650),(1098,1117010365936230430),(1099,102815008759955),(1100,76473745663680668939780273),(1101,58034306095244258306424890),(1102,4908912638765809082664885018091542),(1103,7084265876919165763648),(1104,136904768397462),(1105,1089957978155278366),(1106,842260551895662682),(1108,1117025761380720704),(1109,1089988770453708864),(1110,1085495067438088337),(1111,1134993976173994014),(1112,136352327803005),(1113,16980582545),(1115,76171477306276165937881288),(1116,1117010363989803073),(1117,1135022013384884302),(1118,1139547611231748312),(1119,136352327802993),(1120,9187528005075795230806),(1121,136904834932815),(1122,16711688345),(1123,132504104575133),(1124,139104395731117),(1125,117658348150830),(1126,914317595439652998),(1127,7674777888648294695046),(1128,954877484105007302),(1129,13893214406),(1131,12483543103),(1132,131951999442974),(1133,1035941174596984862),(1134,8929260079443331440723),(1135,113260301770782),(1136,1134992872366907451),(1137,8486340029205837258813),(1138,8929061886975671803965),(1139,8929206021953145167936),(1140,864793938631483456),(1141,927847083804196911),(1142,113262583472192),(1143,12886196287),(1147,4722659247634971361311),(1148,4058499894839288782862),(1149,972895731307430035),(1150,126455112851590),(1151,76171477306276163790143656),(1152,131951059542065),(1153,133056343752823),(1154,126456723005504),(1155,102816686481555),(1156,1035908187906162799),(1157,1966191),(1158,925807),(1159,9297870667662847082529),(1160,1040445877024710791),(1161,4611978786491785805853),(1162,76171477306276165937889480),(1163,8855148809893817745441),(1164,7674638260566769148044),(1165,1135039612819210412),(1166,864792845160382608),(1167,116562125734086),(1168,4722929496600915484701),(1170,76473708761179823500034248),(1171,14765711564),(1174,7084391984856363483200),(1175,74962293182698311858643142),(1176,8043708237934213775455),(1178,69521315274641193637101768),(1179,4888575736226633618419110447112224),(1180,4722929496600848326685),(1181,563016481593065532),(1182,563012083009683516),(1183,936862532081139847),(1184,5030582340006666897498111225249926),(1185,4612231018861203963954),(1187,596758433233301061579059953696),(1188,1116998273120706712),(1189,16980123829),(1191,1116994970223206443),(1192,132505379938511),(1193,9187577558973267247304),(1194,113810125013127),(1195,38688024583653332080656413),(1196,594267438040160716415503294478),(1197,9150454359204419666040),(1198,14161477779),(1199,1135039611141693582),(1200,8929093430319905046642),(1201,132505916866767),(1202,932332543839166510),(1203,8929260075600678404230),(1204,292766414190911514),(1205,14497259677),(1206,73148867564278074932920464),(1207,1080943079768596527),(1208,1121515066820534441),(1209,927828394320977935),(1210,1121529914053157077),(1212,9150670557827942711496),(1213,118211393167510),(1214,136905506881717),(1215,8486470663288824971398),(1216,8929206034605582499975),(1217,563012083009585200),(1218,515043509754858294182025461899),(1219,120409408667706),(1220,2434178864865468816020628893401122),(1221,1040449725315760270),(1222,968390482010407111),(1223,121510733488328),(1224,995413729243439254),(1225,1121523865061171369),(1226,136903896277200),(1227,1085485721589465289),(1228,8486466157489234174016),(1229,12349333651),(1230,134704738697416),(1231,4058639516323945988113),(1232,16174973137),(1233,14564384972),(1234,11141374099),(1235,8929206034601757237383),(1236,7084387452663326171179),(1237,87421510361227),(1239,8929151952371149299727),(1240,8154429270512010625174),(1241,14832853192),(1242,133603213492374),(1243,1769677),(1244,136353804820632),(1245,119861130412127),(1246,34156212967058508257304590),(1247,10671513742),(1248,7896134285344537362527),(1250,963853891262038105),(1251,869298643206389806),(1252,12953518253),(1253,1802441),(1258,981902378993967162),(1259,119861129502766),(1260,4722929492202801815581),(1261,4612194984015260295197),(1262,1080983771698561119),(1263,977398780709625990),(1265,1094495120471548054),(1266,4722659249284238778385),(1267,136905573990569),(1268,14765629585),(1269,4722911481653858385982),(1270,4058644027621698166801),(1271,136903627784342),(1272,4464404833902378024992),(1273,138554371711148),(1274,4353940568632795340862),(1275,120407194738827),(1276,1121528813870252208),(1277,97866602373255),(1278,14564294809),(1279,4888575734110755161662079082168345),(1280,3948017612972643049501),(1281,1135039612819579088),(1282,481939042305957930),(1283,76171514199765414411960496),(1284,1085484072322023622),(1285,105565599809599),(1286,1040449725517127830),(1287,7674777888648898789520),(1288,114363102093451),(1289,576525628791447583),(1290,936862535235395729),(1291,126454441304094),(1292,4243215057748501389391),(1293,132506655146153),(1294,1135039612752437449),(1295,133056342933615),(1296,126455716831366),(1297,106115422945437),(1298,614091710067995925719780049043),(1299,932332544376094859),(1300,9187577559523492823249),(1301,9187564035528524947661),(1302,562999985160208413),(1303,8117436689975294009492),(1304,87421308977198),(1305,118761685926023),(1306,114363102478471),(1307,136905573990553),(1308,1121528813870399686),(1309,132505044336775),(1310,8486475169637500305608),(1311,1103452285839442012),(1312,8486466158589753508040),(1313,13356171399),(1314,562985691509030944),(1315,1085487920612253835),(1316,9187577558973267239112),(1317,136903963369680),(1318,126456186683560),(1319,38690090857706758429335614),(1320,98968060395688),(1321,3468402267056396263455),(1322,69521130771167260804972683),(1323,87421241925767),(1324,13490135185),(1325,138553901154415),(1326,371420699810197736351775064090),(1327,136904701657257),(1328,8560329705974331457736),(1329,127008761307271),(1330,409860555399315487),(1331,1121530463808970968),(1333,139102718132424),(1334,12953452605),(1335,9298280541962477576307),(1336,1080992019110232231),(1337,623997044361407791257462669479),(1338,1089990971021189321),(1339,9187514494833246453960),(1341,4612217503662865915966),(1342,76473708761179823231574216),(1343,3468402267055859392541),(1344,8486470664938361307336),(1345,569518312424587249826945130696),(1346,4612194984015730270287),(1347,1745104),(1348,1040450275608510671),(1349,1121528814205984976),(1350,4722897966455654572094),(1351,4381532836666137127547448691654735),(1352,76171514217785310546690228),(1353,136905573990593),(1354,9298249011267460612255),(1355,8523377664984039940300),(1356,981899081869263046),(1357,113810125045806),(1358,76473745650164369412497576),(1360,38690090632502035968426009),(1361,968361341193633816),(1362,4612167953620597465117),(1363,9298280541963484373200),(1364,119861331779735),(1365,9298280541962209190092),(1366,66498742214450520209424524),(1367,1044962122311327951),(1368,9298122845598050287664),(1369,539804425939371280898326610055),(1370,990879339733221515),(1371,936862535571259531),(1372,8375384821547146109007),(1373,13758603409),(1374,2312442302471295236162314572079122),(1375,12953551029),(1376,1094492920239800467),(1377,136903761993935),(1378,127008023134343),(1379,1116991675178483832),(1381,1121523865262686420),(1383,1089998116370202793),(1385,34760676084064395415216207),(1386,6825871803763126566944),(1387,1085473624611864622),(1388,33249408066022474269712398),(1389,13892837511),(1390,14429708430),(1392,972895731106177177),(1393,113260301369390),(1394,950311204596441162),(1395,139101174210609),(1396,8929206035155875692742),(1397,1085494518957662409),(1398,132504104698001),(1399,132506990485703),(1400,1121523863249158325),(1401,297137347494716228791800496162),(1403,9150666051479267508390),(1404,833234654902837280),(1405,1040450275608019079),(1406,75264598469620857803808968),(1407,101165741334675),(1408,16175038676),(1409,9298244499970782232777),(1410,1089990971021205705),(1411,8929264583050610270409),(1412,138554640228553),(1413,72540862415667469425770528),(1414,133605160050835),(1415,1121523863517593781),(1417,136902151209136),(1418,1089973375546343570),(1419,1089998115900219527),(1420,8892294512816187121750),(1421,136903762043084),(1422,127008090284167),(1423,8560329705974532849870),(1424,76171514204273961841959128),(1425,9298280542513911234761),(1426,10671562894),(1427,8486479672687237652682),(1428,139104932921525),(1429,75264192600716640591208649),(1430,1135044011537080521),(1431,35667554925223303713710150),(1432,136904768684201),(1433,14295236654),(1434,136903627743435),(1435,623997044361407791259610415304),(1436,9335174029561080512725),(1437,932356186828841099),(1438,932325396946477102),(1439,1121528814004134022),(1441,117658348240991),(1442,13960315033),(1443,623996742129835737928589557820),(1444,4722875446807444709393),(1445,16711688380),(1446,1135039612819472587),(1447,9187564043225576104141),(1448,1085495067505270953),(1449,1121516718302814411),(1450,132505111371949),(1451,133606837706953),(1452,121510196502728),(1453,9187564043226314367183),(1455,7379494858986439647366),(1456,127558852665479),(1457,1089990971155439762),(1458,1040450275608486035),(1459,119860593147999),(1460,9150666051479267909830),(1461,136905574113449),(1463,517963990832963606),(1464,98967590600871),(1465,4243161012903637934105),(1466,133605897994406),(1467,119861331747017),(1468,116009685147786),(1469,10671571091),(1470,972895730904776839),(1471,517963990832963654),(1472,118210788794518),(1473,4612230989720387452953),(1474,968387729405624455),(1475,38689795484596856615723040),(1476,14832697501),(1477,118761216082077),(1478,4722659249284574347289),(1479,1139512972655624358),(1480,4611978784841914384401),(1481,132505044336782),(1482,981904030141407378),(1484,136905372704925),(1485,102815008792718),(1487,2039961),(1488,14765645969),(1489,106115020071065),(1491,113809990819985),(1492,4058576456033222402062),(1494,1085497266528559277),(1495,74962293182699961126068424),(1496,66498447057536491931697290),(1497,4612167953619255418909),(1498,4722659249833927499793),(1501,968388282986668167),(1502,6161707950666083065870),(1503,8080651300866537078923),(1505,972895730300936330),(1506,133056410730662),(1507,16711909583),(1510,101166211129482),(1511,4612194960923368357905),(1513,914291204677189674),(1515,118210050646163),(1517,1040455773166624934),(1519,1040449725651321031),(1521,810742502202335366),(1522,616559428347343398083524132912),(1524,4722875446807444717585),(1525,1044962121573064870),(1526,8892393611251523592342),(1528,8929260061854367105167),(1529,127008760782983),(1530,4169459592354651783182),(1531,55917542032601965157277728),(1532,995413729444282515),(1533,1135041812513841332),(1534,87421308977238),(1536,1121528813870096557),(1537,1121528813870399654),(1538,121510532079773),(1539,119310904434841),(1540,5276264235128024588326),(1541,119310971920584),(1542,102815008792726),(1543,38688024583653881232490513),(1544,121510666264714),(1545,8855274911783164182555),(1547,1139537714150498503),(1548,134704805904540),(1549,1135039056150757441),(1550,7600923311624432263215),(1551,7600923336362504347663),(1552,1089970077414260850),(1553,837768498281513018),(1554,810742502202261534),(1556,864790096045736000),(1558,968361340858089606),(1559,75264155684704447117074579),(1560,968361340858146959),(1563,133603548201018),(1564,7084391984856027938880),(1565,995415378779332754),(1567,968383331963191431),(1568,1135026967362044060),(1569,14429708442),(1570,118210050646155),(1571,106115422945461),(1572,58337570707446325763620894),(1573,138553096478876),(1574,136902151110825),(1575,8855148803289835233310),(1576,1080950780377014302),(1577,9334890271994874831017),(1578,1802329),(1579,133056478109862),(1580,8929151952371149840465),(1581,14228791441),(1582,9187577558973266985127),(1583,4722875446807511826479),(1584,7896039716350438858782),(1585,932325396946477086),(1586,8892141388778314014750),(1587,1139516821147680944),(1588,563013731270271005),(1589,132505916866772),(1590,136905372663977),(1591,4908912642396202648349303235002568),(1592,131957033476281),(1593,126456320352314),(1594,35667554911710304935796786),(1596,623994322949778742581521670174),(1597,569519219266552935536223912070),(1598,136902151127206),(1600,1117024664621293736),(1602,12953395345),(1603,14497251528),(1604,1080983764786307162),(1605,1080981022584717456),(1607,1134975281925840971),(1608,972895727415115923),(1609,8597218685024632193230),(1610,1089973376754548902),(1611,14765719633),(1612,1121528811319943341),(1614,16174882969),(1616,1085482419764977679),(1617,9187347845151808798750),(1618,1089975026021990566),(1619,38689795687284129957158929),(1620,14430109900),(1622,954878031847325864),(1623,562982392370028573),(1624,4722897966455855734831),(1625,87421443252359),(1626,4612231017211601076286),(1627,133056478109894),(1629,414381199336292426),(1630,4058576456583313965070),(1631,4612217503662865915963),(1632,9187568539678377894089),(1633,9297861642867312123931),(1634,1035931830493552808),(1635,121510599254173),(1636,139101174407344),(1638,136905573892289),(1639,4612231017210057261081),(1640,139101106552896),(1641,16711811276),(1642,4612231017210392829981),(1645,76171182054774997660172400),(1646,8929260061856649085096),(1647,8929260063506050777256),(1648,16711688368),(1649,9298194954321929101383),(1652,12349202567),(1653,10671595667),(1654,133601804148883),(1655,4612194984014454849553),(1658,1080981022718935184),(1659,4612194984015260254237),(1662,515043509754858295831762706571),(1663,9150566931049000927325),(1664,391858252256108566),(1666,5111783788315420822729688700616904),(1668,4612194984015327404061),(1669,842272647530389658),(1670,869297544433639569),(1673,842272647530389643),(1675,8523413693231168561286),(1676,9298280542513306992820),(1677,9298280542513239957673),(1678,133601266450462),(1680,136903225057464),(1681,9187455916698049331334),(1682,118760209195161),(1683,4612231017211802509372),(1684,136904432885932),(1685,69823620530030295048118476),(1686,1040453024655999183),(1687,16711868624),(1688,118211594518726),(1689,4612231017210392879133),(1690,810742502202212376),(1691,98967590600810),(1692,927840490828922958),(1693,32989308600346),(1694,15435948079),(1695,12483018798),(1696,981870484633411611),(1697,481917598943272974),(1698,101164868780166),(1700,4058499894839288782865),(1701,1139547611231748280),(1702,1094502817254269129),(1703,1035926881885814886),(1704,711654509138894875),(1706,3947963563179440857105),(1707,4058549434985549742094),(1708,810742502202146832),(1711,4058639521273291726862),(1712,38689795484596856615796783),(1714,355810761995763743),(1715,4722659247634904244241),(1716,10603733055),(1717,10603716655),(1718,270248416590946333),(1719,1080969473349263407),(1720,76171181365643983679062064),(1721,13825335343),(1722,136355549028417),(1724,995414824928854044),(1727,7895918079570966880271),(1728,932347937874485393),(1729,131955220668523),(1730,87421711687819),(1732,986402681496125579),(1734,4612095881731566288927),(1735,797205857883873312),(1736,576525630872207419),(1737,1121530463808970936),(1738,136905573728409),(1739,4722659249834733010976),(1740,562985691509096480),(1741,69520835262925175679074351),(1742,14497210513),(1743,118761282838673),(1744,14496800913),(1745,10537345169),(1746,963817603619627039),(1747,76171514199759366292889804),(1748,126457662529583),(1749,2596457946619469236292358288793626),(1750,1121529914053157073),(1751,7896075762190894997590),(1752,1035948325181448397),(1753,1121529912375124149),(1754,4612194984015260246045),(1755,14497251473),(1756,119311039062169),(1757,133605025366111),(1758,4169256928722756698144),(1759,120960776306895),(1760,136905372541104),(1761,1135041811104358579),(1762,1121528812259319953),(1764,14765203601),(1765,38689795484595757036863505),(1766,136902151209141),(1767,9335016377732847435862),(1768,4612194960923368480800),(1769,33248374917726315626184735),(1771,105563317329944),(1773,130306960687304),(1774,1085489020795486384),(1775,343039188299514786993535443527351484547097),(1776,16174940336),(1777,16174678161),(1778,131955220668463),(1779,136903090479249),(1782,136905372565705),(1783,136904030412957),(1784,16711803037),(1785,16711811229),(1787,7895922622210169888854),(1788,9335174032310597722319),(1789,16175038609),(1790,7896075755594160406614),(1791,132506722099376),(1793,7600923328665922953231),(1797,38690238206446927184388125),(1798,74054676273596627674144904),(1799,12685058214),(1801,599229175598909293377459732619),(1802,562985691508981786),(1803,9298239962829606625341),(1804,8855419025868774957083),(1805,98410317701146),(1806,1089988768037789724),(1809,1121528813870317752),(1810,9187564042674343731368),(1811,5111761478491907553588130760482848),(1813,3947895998188370518033),(1814,136351925076011),(1815,6825871803763126665264),(1816,1117025762320244814),(1817,76171514087164425658630323),(1818,702611574951075868),(1819,1080977168656080974),(1820,810742502202245148),(1821,4722659249833994739744),(1822,1117019162029252638),(1823,1080962878159519856),(1824,9187573055923462537397),(1825,1121529913448792245),(1826,9335174030110903369933),(1827,1116994970222714923),(1828,3947873480190233665565),(1829,9335169500120178032760),(1831,76171477202669181762207791),(1832,1080966172666880043),(1834,131953543487632),(1835,7600896314764337471503),(1837,126451824091242),(1838,8855364976073895190575),(1839,1117010369157455950),(1843,106115422855313),(1844,139101174341777),(1845,355820107844632593),(1847,54408008319293133406470192),(1848,1035947775424913498),(1849,1117012568717582426),(1850,1117010365802012700),(1852,1135039061318017102),(1854,1117024663345487984),(1855,1089975026156241062),(1862,1085495066498629805),(1863,8523413693781260050583),(1864,72846304009446391815987376),(1865,1117019163908300858),(1867,124808999395466),(1868,136355684073591),(1871,1116971880411979792),(1874,1135009369000632363),(1875,8929264565453994475658),(1877,1117024656970113136),(1879,1080990362393010288),(1880,1090003066655006832),(1881,1089997567486255182),(1882,74055635715979087561023695),(1883,1040450275608486038),(1884,133056342974570),(1887,1135039612752240809),(1903,5608373210489706479640),(1905,963857189662777374),(1908,72543592520302671315025980),(1909,113810125070475),(1910,1080990368768385136),(1911,1035945572509343772),(1912,1040432679663845514),(1913,10671497351),(1914,118208171491473),(1915,8523364149783822516363),(1916,136347428667495),(1921,14698143891),(1922,22655951782504966552473670826919442248702750769286),(1925,1040449722094059654),(1927,9150512881256066572303),(1928,7637758278270027161734),(1929,2914864813214439653390),(1930,4722659249834531618863),(1936,1117010364996706320),(1937,14429913247),(1940,4612194984014454841361),(1941,3800421136337515962385),(1943,127005942341770),(1944,12953542837),(1947,1117010369292337304),(1951,8043618171438351753274)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574522 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x63c26c86ed0bf9 0x96c1db88350102 0x118c4d18979071e 0xed41eb83770022) (w 0x93409b80f112f6 0x141c7884377817a 0x11345ac83b7106a 0x3c44bd837712c6)) (q (w 0x441eb8137049a 0x17cc4dd4137817a 0xd9448a424d826e 0x26ec26484a11406) (w 0x4bc043816c86ef 0x37ec00889c101ce 0x2f409b887f1376 0x3c0998e12825f))) (q (q (w 0x11a4237832d025e 0x21fc4dd85f706ee 0x263c05e8137049a 0x2f4126837708de) (w 0x4be26581371376 0x1074781850b1381 0x26ec24f887f0022 0x268424f84c7049b)) (q (w 0x4dc05e89bb025e 0x1b644ec8756825f 0x18445f643778f22 0x2ebc4d143b590e6) (w 0x1324265846308c2 0x24d2244c12f017a 0x4dc5b389a11346 0x12241ee83e3025e)))) (q (q (q (w 0x3c4407448f817a 0xf8c1ee834b091e 0x2f409b812f0912 0x34b426440bd8022) (w 0x4be05e887f10b2 0x2f209bc4a309c5 0x132424f84a11a56 0x275c5d989d48913)) (q (w 0x21740248885025a 0x213c06e816b1af2 0x443d1883910ee 0x4bc26484cb0f3e) (w 0x72247c489005e 0x3cbc5bd812d052a 0x1a041db80810e26 0x132c264848f08de))) (q (q (w 0x4bc244802f0022 0x277c5b4412f817a 0x2f42fb84d50996 0x1226008812f1376) (w 0x122423785171595 0x1324250849f065a 0x122609789bb017a 0x17cc247c4e30991)) (q (w 0x2f409789bb0912 0x2f0c0c88bda825f 0x2b02244c34116ca 0x12ee26a81911d2e) (w 0x1a0425d8283100d 0x134244846308c2 0x4443583410772 0x1d5a25dc12f017a))))) (q (q (q (q (w 0x31e42608e5d1a86 0x13064b9883b10f6 0x1122281c2170acd 0x1416196833d090a) (w 0x1324250849f1346 0xdda285c12f017a 0x2f5c54a43779c6e 0x11840248873110a)) (q (w 0x44265816702d6 0x12ec2858b6701e2 0x149e26480bd025e 0x21cc4428bd703e9) (w 0x5ac23184610092 0x4429384cb02ce 0x12ec2858b6701e2 0x7d626480bd025e))) (q (q (w 0x5ac05d80491261 0xa0c097450b82ce 0xbcc2fe452783ea 0x149c07883b509c6) (w 0xbce05e812f03ea 0x11442ce84f104f1 0x12c440c453f889a 0x2a9c29f89a31e46)) (q (w 0xed417985f91406 0x2f409780f10a4e 0x4dc293412f83ea 0x12ec0fa812f16ce) (w 0x249c43f412f817a 0xf741f1832d093e 0x7d609783d716ce 0x117462d84c115c5)))) (q (q (q (w 0x4bc31785fb098e 0x17cc5b3887f03ea 0x127c28242f396ce 0x2d9c17984c30942) (w 0xbce09780bd10fe 0x118c54483fb0271 0x7d409784d5038a 0x17b21dac2f3017a)) (q (w 0x135454481c51d1e 0xed44d18eb508a2 0xf2c05e81f50682 0x1a721dac12f05e6) (w 0x13a410c8c4f097e 0xf641de88cb1306 0x7d4274812f05e6 0x7d61da887d1686))) (q (q (w 0x7d41da85f310b1 0xed61fe8a8883eb 0xf2c05e81391346 0x36ec0fa812f05e6) (w 0xbce19d81f583ea 0x4422e8c5b1e15 0xcee05e81f5025e 0x12ee0fa80110a15)) (q (w 0x7d4078833b089a 0xd0440742f385e6 0x2f407882f30796 0x124a179c1f5025e) (w 0x202c20789c10266 0x4bc008824d1e06 0x131c17989bb03ea 0xd841ab8cb6849b)))))) (q (q (q (q (q (w 0x934250849f065a 0xbcc09780bd1376 0x9c463884f6849b 0x17741d782470526) (w 0xcb42358469100e 0x2f41eb82f30022 0x17ec12683cb07a2 0x7d40978f0309aa)) (q (w 0xf2c1e8888d098e 0x315a123c12f049a 0x2b3c4b68c8104da 0x5ac0b48131003a) (w 0x2f45e383d90102 0x9340fa812f07ae 0xa4e1798247005e 0x68c03589bd13ad))) (q (q (w 0x21445fe89a502d6 0x44315862f0526 0x277401783d90d3a 0x9341eb82f3048e) (w 0x2d1a149c1f5025e 0x275400e82cf1526 0x2040b48131075f 0x130c24a81f50c42)) (q (w 0x1b6c439885d0856 0xf441968293095a 0xbcc097824d0796 0xeba249c247005e) (w 0x124c4288b7b025a 0x12b4215885d0db6 0xa4c24a84c310e6 0xf2c123802f065a)))) (q (q (q (w 0x1884179824d07a2 0x91e0fa812f0022 0x91a126cef51e15 0xcec26342938bee) (w 0x16d2179c2931376 0x684782433b81e2 0x2ad44a082ff1b5e 0x2ecc36d8ceb1bee)) (q (w 0x2f1c4fe842913ae 0x275442e8139098e 0xcec00e879f0f46 0x17c417983d70796) (w 0x91c09780110bf2 0x2f40fa8293005e 0x3c425d89908023 0x4414981f51376))) (q (q (w 0x2ecc4eb40bd825e 0x217409c84ad0db6 0xcec3cf87a313aa 0x17e42f88011017a) (w 0x7d41238293005e 0xb5471d4011825e 0x21ac1c68a96805f 0x4be6828952817b)) (q (w 0x254a0fac539147d 0x91e20f842b1512 0x295a149c17f0d15 0x1ac6a142f381de) (w 0xebe4d984c88677 0x124e0be81810d19 0x1b12149c2930d59 0x255225dc6a50302))))) (q (q (q (q (w 0x65457b44bf81b6 0xcfc22544c18316 0x28c0fc8068867f 0x60400a4069813a) (w 0x112e5ef87e483f3 0x2ba41ad860d0bd1 0x14162888b1e89d3 0x1d843b18d090ed1)) (q (w 0x1194263450b8da6 0x107c21585a08a4f 0x4b4098867c8a7f 0x16d65c484c68b3b) (w 0xa0a123c463048d 0xd5c22445dd9366 0x188609889aa8c13 0x2fe2313c08302d9))) (q (q (w 0x18ae620814101d2 0xa4a317c8370659 0x5f436942938926 0x12456e46418d6a) (w 0x2b740b2862e8ca7 0xe4c0af862b095a 0x18be00886308c57 0x18c631c86330fb9)) (q (w 0x1f5c3ce84b90f71 0x17c4329862a8d0f 0x1122315c4cb0bf2 0xd841ab85e90b22) (w 0x194e66187b88b23 0x1bb66c185530fa1 0x310a389cee90f61 0x76c789462b8c56)))) (q (q (q (w 0x1a1c23e87128e3f 0x2a9436947138022 0x1d5c3b087690fcf 0x64a405c6ef0eb6) (w 0x79c26f866f0372 0x105c1fc8a4504a6 0x11421fcc3090c0a 0x1a1a20bc023003e)) (q (w 0x36d43bf466f8ca6 0x1de436a87710eee 0x1b7425c86e08d0f 0x350469d82cf0db2) (w 0x1b346da8700901f 0xfe240ac6f90dfe 0x1c4c15681850156 0x350447086371a76))) (q (q (w 0x280436940ab902a 0x1bbc3ad87570ec2 0x1c4e31b893687f3 0x2ac343481791c2) (w 0x1e742f187b88157 0x12e2416c7070fae 0x61c3d848319aa2 0x2b8c71681db0c66)) (q (w 0x1f6a0c3cd4105f2 0x1c41dc6330c6a 0xe9c3ca48598022 0x35cc113880f03b6) (w 0x441de85f11942 0x5e40b9868c901f 0x1e746aa86aa90bb 0x1d469f48678fae))))))) (q (q (q (q (q (q (w 0x21de00886ed074e 0xdde1bb86350f2d 0x2056416881510ee 0x17e41fc880f1a7d) (w 0x219c383480f8022 0xef42f883e9101e 0x112419783f9102a 0x132c62083bd083e)) (q (w 0x18ac2fc85f1092a 0x12b44d084ca87f3 0x1a3c5e786f0901f 0x4452948158e02) (w 0x1e6c2e2879290cf 0x1aec10f8b8290ef 0x1e5c34d879b0eda 0x1f44164821c90f7))) (q (q (w 0x1c943de87770faa 0x219c375831f06de 0x2f3c3b8421d85f2 0x21ec10e869f0f66) (w 0x1bc40c086ae843b 0x1a3c00380e5102a 0x316c31a88370b22 0x4425687011712)) (q (w 0x874433836c8f7b 0x1124072885907da 0xd3c1ab88370b22 0x132c3de8c5b07d6) (w 0x203c25884ad092a 0x1254416862b07f2 0x3a4a10ec62b0be2 0x16645058a8d09ea)))) (q (q (q (w 0xd5c2c8844910b2 0x1d8c31a84cb06c2 0x1d843b48b89101e 0xfe410e875b0eae) (w 0x8762fc85f10c56 0xd2a1b6c0110e55 0x3c44148451082e 0x11ee008847a87f3)) (q (w 0x37322c8c2f9107d 0xa142c8459985ca 0x119431b879b0d76 0x18ae3ce876d08c6) (w 0x15bc4bc88191e45 0x11845018ddd1712 0x17e42f884c308c6 0x1dc2395c21d0adf))) (q (q (w 0x1dda3dec7b9102e 0x1ef441887d7102e 0x125426184611712 0x17c410e862b0e56) (w 0x1ef64808a448c57 0x246405281cd1e45 0xe6c522820f0f7a 0x10945c484b50d0e)) (q (w 0x73623084650986 0x2e2445f88e11541 0x1f743bf87e30d96 0x118c17c81cd0f7b) (w 0x8742f8846108ca 0xbe405541cd8c56 0xbe43de84951712 0x10c4231846508c2))))) (q (q (q (q (w 0x73410e85f10afe 0x5f436c40ab8c56 0x11942308b890d76 0x5f437041cd8eda) (w 0x1ef610b8d428c57 0x5a43718d3f00d6 0x12e4008810f022e 0x1afc0be86dc902b)) (q (w 0xcb240ac815102f 0x109424a88150962 0x1a1a40ac46108ca 0x2e2431548199712) (w 0x118440c88150d86 0x17e42f8872b08ca 0x18ae10e80ab039a 0x1cae37c81730db9))) (q (q (w 0x5bc37848159062 0x1b8240cc6d50d6e 0x206440a86ff02e6 0x125423284611712) (w 0x5dc35641cd839a 0x2ac31581cc902b 0x4453f40ab843a 0x1ee432984b8839b)) (q (w 0x8a40ea85248c57 0x118c2308a031bba 0x7562fc85f10986 0x1e72329c0ab043a) (w 0x2164315437786ee 0x20b642c87d68c57 0x11845c483770c56 0x17c4329849508c6)))) (q (q (q (w 0x18ae055821d0bf2 0x89c10481871d49 0x149457182dd1ae6 0x37745c4820f0452) (w 0x118c23284611406 0x17e42f8857f0986 0x18ac05582f9043a 0x178c38341878ac6)) (q (w 0xddc41688590f72 0x125423184611712 0x8742fc85f1030e 0x8020c3c62b0156) (w 0x11846ee8b89045a 0x243a100c4c308ca 0x11942308b8910b2 0x18ac0c3820108c6))) (q (q (w 0x2ae10e85f10156 0x11845c4856f0a15 0x8742fc85f1092a 0x61e2fc80ab0ea6) (w 0x280c1b28b890fcd 0x1d843ad821d0fda 0x1bbc2f887690eae 0x61e2fc81870156)) (q (w 0x1d4c0c38cc70a15 0x2ac2f8821d092a 0x118c42c41878bf2 0x17e42f881d50ed2) (w 0x11845c4880a83ab 0x874055818703aa 0x3642055c5f90be2 0x2e4435141878022)))))) (q (q (q (q (q (w 0x8062d98a6683ab 0x313210ecd8f0af1 0x76c6e942278452 0xdde1c9838085bb) (w 0x1dd21c0cae50899 0x1e522b7c77d0b8a 0x132a2f1cd830dda 0x18dc3bc462b87ca)) (q (w 0x25c462646538c6a 0x18c43f146ed8546 0x202e0b988148fcf 0x1b9a40ac5c50f91) (w 0x20b647182c70b8a 0x1f1a23ec01108f9 0x18ec3cd48319df2 0x18ec3b8483f8eda))) (q (q (w 0x35d43bc48598f6e 0x20543ed487b917e 0x20b6155882c902b 0x27b243ec2c71b2d) (w 0x18e43cb487f865e 0x18e43e8488d8f36 0x118443948a78faa 0x204e4098778916b)) (q (w 0x22c43f1863b0efd 0x142e28587529163 0x35bc45fccef0d2d 0x1f5c50087069197) (w 0x1a2a46ac79d0dd2 0x5f40bf86b10c42 0x17444d5849291e3 0x57c47886ad0d0a)))) (q (q (q (w 0x1abc0be86cc91e3 0x5ac03d829291e7 0x23c65eb88f101de 0x202e40c880b11e5) (w 0x2a0240ccd090e01 0x35bc10448f3883e 0x5cc3bf48f592e6 0xbec5c3490f8dd2)) (q (w 0x1f9e41d87e6922b 0x20ee3dc86370ee1 0x132a1c0c0110701 0x9ec415492388ca) (w 0x194c60d877e924f 0x24a60088d9a8ca7 0x1dda495c42b12a5 0x23da498c6d51402))) (q (q (w 0x5fc3474933843e 0xdbc1c049358d9a 0x25060e38898926f 0x24d24a2caa904e5) (w 0x132c1f4885d90ba 0x28f44798c6e926b 0x331c583494d8156 0x4421b49719712)) (q (w 0x11fe008847e886f 0x10fa21ec0110879 0x4421d443f8022 0x120600884808877) (w 0xe9221cc0110871 0x441d343a58022 0xea600883a8874f 0x32d24bbc01114f5))))) (q (q (q (q (w 0x444f549918022 0x26ee0088a8e935b 0x32fa00dc0110035 0x4429449bd8022) (w 0x27060088d3e8a53 0x32c24e1c0111b55 0x4415749cd8022 0x273e00889f4855f)) (q (w 0x2224e8c01115b1 0x4456b40898022 0x271e00889c693a7 0x242003c011000d) (w 0x4439740918022 0x46008889c8e5f 0x364c28885451521 0x155c317489d9086))) (q (q (w 0x29041c78a8293ab 0x216a4ebc3d70af2 0xf5c42484630ffa 0x258a3fec3d70992) (w 0x1eb428d8b230fe2 0x1ff61eb87fd08de 0x131428d846f0fe1 0x9ca3f8c46f0f5a)) (q (w 0x308412c801101a2 0x17842f3861b03ee 0x15e454587b50a3a 0x216c2a185f30aea) (w 0x292c3d38a6b08aa 0x1ff430e87f110e6 0x25364d9894c8fe3 0x179c18a82d90bf9)))) (q (q (q (w 0x8a411185751842 0x11bc6ee898f0732 0x1dec26584c910b6 0x1fc63f887e10c6e) (w 0x89c46385991841 0x2776039801a8b33 0x17cc3da836f074a 0x1e64311861f0fa6)) (q (w 0xfa435383bd0ffa 0x33843bd47fd8fe2 0x277e3fe87e10c6e 0x16ea4c9c51d1325) (w 0x88c4ef45bb853e 0x11a44c985bb1842 0x18dc3bd87f11342 0x1dba2ddc7fd0fc2))) (q (q (w 0x2c9a3f8c7ab0c6e 0x1ff623183d716a6 0x277e35b86370d95 0x27863e786370ee9) (w 0x27ae14a82230631 0x16824fac23f14a1 0x27ac4fa8945928a 0x17dc14a85eb0a3a)) (q (w 0x280624d81cc93d7 0x2802505ca430771 0x1cc3554a3f86de 0x290e70186370f3a) (w 0x294e3ce86370ed9 0x295e38386370de1 0x24c2534c1750d2d 0x295c52988d50c6e)))))))) (q (q (q (q (q (q (q (w 0xdac520876c91ab 0x304211bca01046e 0x24c663d8a410012 0x1ddc36a82370ea5) (w 0x19bc3b442378efe 0x2a9c49882370c6e 0x12542dd8b890bf2 0x280a11bc83b0b82)) (q (w 0x18dc3eb466f8a36 0x1704337823694d7 0x29e608b8d3a846f 0x50211bcd2f046d) (w 0x5ac0b380f90172 0x95c178826b11aa 0x15cc12d853f0bf2 0x17a44f385ed1452))) (q (q (w 0x26845c485b112ea 0x8dc1f183d70986 0x170424a85bb1076 0x30a431b873681f3) (w 0x37043d681c703f6 0x17a42f785b307c6 0x3e44d9846f0a36 0x19ba07cc5c10b76)) (q (w 0x16ec2e085f107c6 0x3e460c8a92838f 0x3e446385bb0be2 0x310211bc5bb0be2) (w 0x80c528853f1712 0x36cc0e38993046e 0x16ec2e085f101f2 0x27aa0e3c5bb0bee)))) (q (q (q (w 0x2a9c501825b0bc2 0x130c2dd85f101f2 0x337a0e3c5c1038e 0x26cc30a42379c4a) (w 0x131212bc3e307ba 0x265459182f19366 0x71c2bf82570ada 0xf8e4d984c684af)) (q (w 0x17f229fcd411a75 0x71c2bf82570ada 0x15b624d836c84af 0x3d400982d903c1) (w 0x15241398c7d0356 0x4e14a8c990572 0x32ea0d5cd7f0d39 0x1f820f0c3f106de))) (q (q (w 0x7c457945498bea 0x269a3d6c56b0ad2 0x24cc35348d5803e 0x26560d188f89327) (w 0x1a9a4f3cda30dc9 0x1ffc35349eb9692 0x29ee30e89209453 0x2086263841f1041)) (q (w 0x299c711826317f5 0x29fe2518b0484c7 0x2a0626384cb10e6 0x19ea541c32f0745) (w 0x5ac0b380bb0092 0x17b413d8d70951f 0x12944b84a91842e 0x1ed254ac4c712e3))))) (q (q (q (q (w 0x3a433d4a978be6 0x2a7e0d9816b01de 0x2982550c463082d 0x258c26a84f70aca) (w 0x17bc1318b231642 0x68c60445658a22 0x13dc107874d076e 0x13541ae8b4d0a0a)) (q (w 0x118c42d846907ba 0x144431286290aca 0x2aa61ee8e448acb 0x30844d085451515) (w 0x216c5338c6d0b6e 0x14442b28b291552 0x240c2318a808acb 0x23cc1414ac18aca))) (q (q (w 0x2b0459183d71342 0x132c2b2890308c6 0x15962b2890308c6 0x4e2097c873025d) (w 0x131c26583d1048e 0x1fea560c56508c6 0x17b40b8877b04f6 0x12b421586e51526)) (q (w 0xf6409c84c70d4e 0x1f64314861d1586 0x245400d4ac98aca 0x32ba566c2d51597) (w 0x258430287650cb6 0x1dec5a58d1b0582 0x1c241f783f3159a 0x1b944c7888b0f6a)))) (q (q (q (w 0x1f8424a846f08e6 0x19dc26484cb1be6 0x173c314861d1592 0x6a32dc5650fb2) (w 0x152447249618432 0x2b2637282d50a93 0x2b043d3865b1205 0xd4c1d3465b8e06)) (q (w 0x94414087ad011e 0x189430e8933176a 0x1ffa047c21700ea 0xa6c23985ef0a02) (w 0x1a9c62c808f0d8e 0x15943ec85cf0e5a 0x23e381865b0f32 0x14ac21c83ef06e9))) (q (q (w 0x143c334856708ae 0xe9c1d483c1077e 0x192c0d48001066a 0x190c322866b0cf2) (w 0x6dc128820903d2 0x3546b2867111ee 0xa220f4c21700ea 0xc340f881b704a2)) (q (w 0x85c2b3820b0616 0xa6c23985ef0a02 0x1e2c3e081e90d8e 0x1894314861d0e5a) (w 0x1d42b287d90b9e 0x1e9c381865b0f32 0x279c363428989c2 0x1c0c144817702e6)))))) (q (q (q (q (q (w 0x1a9c0bc808e8513 0x23e27087030512 0x5cc26389710dc9 0x25c470586e48513) (w 0x187454084c70fc2 0xa242b287d9042e 0x6c381808f08c6 0x68c6b2408f8c52)) (q (w 0x2d2c18c8e0f041e 0x23c3bd874d052a 0xa26381865b0f32 0x2d2c18c81f71841) (w 0x105219ac295190a 0xa544b6835385be 0x1f4c4e88a9686eb 0x2fa428082b700ea))) (q (q (w 0xcd43538c5912c2 0x196c3cc874d0512 0x18a431285650fb2 0x1c0c047877b0c3a) (w 0x99c19a89ea811f 0x2a4c280874d1696 0x15943ec861d0bae 0x240c231865b0f32)) (q (w 0x17d464a4289811e 0x348459b8a710b72 0x1b9215bc5ef0bda 0x128c25287e11242) (w 0x1254097835b15d2 0x324c21082b71496 0x18742f685ef0b46 0x240c231865b0aca)))) (q (q (q (w 0xade144877b011e 0x12943f089130dc9 0x18a41ad8ae90be6 0xa6c363817704f6) (w 0xa243bd8703056e 0x240c231812f0652 0x11d2097c565011e 0x118c09785e90c1a)) (q (w 0x264a097c08f1206 0x1a9a1dfc61d07ca 0x29242108c5b0ff6 0x4bc52583bf14ee) (w 0x9ec14d86c702ee 0x240c144877b056e 0x1874381865b011e 0x23e2b287d90c52))) (q (q (w 0xa420881351629 0x4e41fc834b0176 0x159441b8a490842 0x23c078844d08a2) (w 0x118c265890308c6 0x2084226412f9206 0x23c23180f10513 0x6043fc42b7825e)) (q (w 0x11d21dfc61d0697 0x1a9c31584c710e6 0xa6c363874d077e 0x175c2f7877b04f6) (w 0xb545488764877f 0x1f84372877b025a 0x21cc5c48a930cf6 0x59c254874d00ee))))) (q (q (q (q (w 0x1f64779816b098e 0x4bc28b808f0aca 0xc340c086c68783 0x18a430e827b0536) (w 0x26bc10543ef843e 0xfbc13b81a30e9a 0x1a9c3128629043e 0x1dec2548a9287df)) (q (w 0x1f641df83c107de 0x6bc18843bf8aca 0x23c2b28c7104ee 0x3cba1e0c3bf025e) (w 0x59c0b583ef8092 0x135458f44a9852a 0xefc09783c1056e 0x1f840be802e8783))) (q (q (w 0x1d3433b86e5042e 0x1dec1e083df1576 0x11cc42d86c70952 0x15943ec861d077e) (w 0x1d32017c12f011e 0x4c40be88e5122a 0x18746c289ab0dca 0x39c33d85650fb2)) (q (w 0x23c06e86c701da 0x10c6858152877f 0x1b942e88b9b0096 0x57c52282d50eca) (w 0x3b4073867b01ba 0x178453041538582 0x21cc4db83950c36 0x19dc6458d21065a)))) (q (q (q (w 0xb040a987e109aa 0x1874186891504f6 0x87c15b812f0c52 0x1a9c0c085650fb2) (w 0xbc06e86c7077e 0x54e314801b011e 0x312c66683df1309 0x11413382e7056f)) (q (w 0x36144d5833513ee 0xa545a5831906ea 0x37433d81530ef6 0x159401780ed01ce) (w 0x2842017c12f011e 0x2041ba816907b2 0xa545a583191e5e 0x1fc1df816a82a7))) (q (q (w 0x4bc01781530ef6 0x1d32173c565011e 0x1d9460c88691522 0x4cc0988ac91586) (w 0x39c33d81b31422 0x1f640b5816901da 0x4bc01781530ef6 0x38ea1bac565011e)) (q (w 0x33ac36384931592 0x1d34797867b0536 0x18741ba80810106 0x1dec17386a7043e) (w 0x23c097802f02a6 0x2f12017c5650fb2 0x3bd2047c1af068a 0x38bc791412f934a))))))) (q (q (q (q (q (q (w 0x1874003877b0c52 0x6a0a9c02f107a 0x1c3bd8629042a 0x1f62173c02f0c3a) (w 0x85c22e84d306ba 0x2a3c3a6844d08a6 0xb9c3538ef3025e 0x1874003877b041e)) (q (w 0x4be017883d01e2 0x3bd46758bd711c9 0xd760058f0a85cf 0x19ec7538135134d) (w 0x5ac0b3804906ba 0x54c17380f11d32 0x1874003877b025e 0xa22097c02f107a))) (q (q (w 0x3a640a9c0e508ca 0xee2144c02f107a 0x244c2a442e780f2 0x1b94314861d0612) (w 0xa14097870302ee 0x1f7c30e80070ef6 0x25c4141435d805e 0xbc41e8e9906ba)) (q (w 0x6a1aec2890d8e 0x18a41ae87d91056 0xa14097870302ee 0x1c3bd82890d8e) (w 0xbe01787df0c3a 0xe9a097c0f316f9 0x187456a428980ea 0x11142f7435d8c52)))) (q (q (q (w 0x2400780f486eb 0x81e0db8206877f 0x2eb21e0c4071419 0x146c2bd44078a8a) (w 0x124e1978288888b 0x27e2254c5b714cd 0x25fa0fdca8b03f6 0x2bca283c00b0a0e)) (q (w 0x81c00b41bd837a 0x1ec03b867a802f 0x143e2aa862e840f 0x152606d80d70cf5) (w 0xa76150829d1841 0x18ba150c6350c5d 0x377426445658c72 0x1a2dbc22d07d2))) (q (q (w 0x16dc3ec85b98c72 0x2aec6d0885b0fbe 0x17460c387648b6f 0x12cc2b18631000d) (w 0x18362648df30fbe 0x154c3cc8ac3000d 0x19ea318c60d0c3e 0x4740908165134e)) (q (w 0x11741cb8aad0236 0x5d43818a9f1346 0x1a9c30687ed0d8e 0x15943ef41658b6e) (w 0x18c6318802f0acb 0x47c3b28d430fa5 0x2b0c1cb89af155a 0x5d4381885b08d2))))) (q (q (q (q (w 0x86430687ed0d8e 0x192e2db86a70e9a 0x10a417c8a2f0ec9 0x59432584770c62) (w 0x1c0c30687ed06be 0x1b1c2db86a702ea 0xb9442a8c2082cb 0x2c044dc842900ce)) (q (w 0x1f642cc88c70506 0x3772033c5b702ca 0x158431742e58452 0x183601787990b6f) (w 0x18c63f08633000d 0x16643ef80670966 0x1f2a033c1650fb2 0xe9c0d184e709fa))) (q (q (w 0x8644d7820b17d2 0x5963cc85530d4e 0x1f6431a85d7000d 0x2e2440787e106c2) (w 0x19c26384cb0966 0xc5416c85d080cf 0xcd42a9802f053e 0x1b940bd86a7000e)) (q (w 0xcd63cc80670d8e 0x18d43ef88b30fc1 0xe6c01843618c72 0x2e84003885b071a) (w 0xcd403f83d91b3a 0x1a9c445870306c2 0x1b1c03386e502f6 0x30840fe89188063)))) (q (q (q (w 0x2bb444184cb05ca 0x1f6411683e91bf6 0x1b940bd86a70062 0x1f7a018c6c700ce) (w 0x132423988730c62 0x19e0188c9d0996 0x1b940b8803b0e05 0x1a9c23584c71712)) (q (w 0x327403383e91342 0xa942b240678062 0x13b401780670fb2 0x155400d42a58062) (w 0x19c3ec82a5066b 0x41a152c03109da 0x27220a6c4c7029a 0x37401844e7854a))) (q (q (w 0x349404981508acb 0x2d7a0a8c4c70996 0x308413281050032 0x7240a5810484cb) (w 0x11c42358265033a 0x15940b5816702a2 0x139c14e8319062a 0xf2c306414b8062)) (q (w 0xc0c28741518992 0x5c435383610e9a 0x19c3ec802f0dca 0x5420a5c14b0e06) (w 0x18d44fe874d0962 0x30843f082f91a4a 0x288c5d182ed0eca 0xc6418a81f70296)))))) (q (q (q (q (q (w 0x19c3ec8031054a 0x5fc31586a68063 0x12cc43986e508e2 0x213a033c0310ef6) (w 0xbc4de8765023e 0x19c0bc87030fc2 0xc43bd817f0dca 0x211c1e887990aa6)) (q (w 0x1b945c48c9d0fb2 0x1a9c018877b02fe 0x52c03b8b248297 0x4b4412862e82a3) (w 0x5442a4867b02ce 0x32cc31b802f0aa6 0x1dec03387e10296 0x3fc6ce41518062))) (q (q (w 0x5a40b58549008a 0x5443cc807f07b2 0x5cc4f340ff8296 0xc43bd80ff0e06) (w 0x3cbc4bc40ff8296 0x213c06e816b0092 0x27f41cc8c9d04f6 0x1c0c1f484cb08e6)) (q (w 0x1f646d186e502e6 0x52c018877b01fe 0x83c78a874c82a3 0xb541cc81510af2) (w 0x368c26586e513fa 0x52c07f87d907d2 0x1dec03387e10c6e 0x3fe6e480678062)))) (q (q (q (w 0x5e4381839701f9 0x3fc353817f0dca 0x1dec03384c713fa 0x3f603384c90062) (w 0xe9c280832f02c9 0x37943cc89af0ffe 0xf741e5863b0fb2 0xef423989fd0fbe)) (q (w 0xbe403384c9098e 0x3f43a6811f0eca 0x5e4381817f0dca 0xc43bd80ff0d4e) (w 0x3f617d874c80cf 0xfa46fd8ddd101d 0x83c3a682170fb2 0x5f437281810d4e))) (q (q (w 0xc43bd80670d8e 0x8240e982be81ff 0x30340358207016a 0xb043b2811f1736) (w 0x1b9407e83070d22 0x1c0c0c086a702fa 0x18dc03386c702ee 0x1e620a5c0310ef6)) (q (w 0xa140a58561142a 0x18ac6f983590fbe 0x1c0c2568b8918b6 0x1b940c086a702ee) (w 0x1dec03386c702fa 0xa140a541518062 0x1f6442d85550fbe 0x2aec0a88dfb098e))))) (q (q (q (q (w 0x5f437281810d4e 0xc43bd80670d8e 0xb0429b861a8297 0x1f7c14283070ad2) (w 0x109c42d863d0aaa 0x131c3ec83bd18b6 0x1f842598dfb0992 0x1a9c55d80fd0296)) (q (w 0x1b1c0be86e50302 0x19e018877b00ce 0x26625982ef0131 0x3f407f80670035) (w 0x273a018c0310ef6 0xd9c01e406785f6 0x3fe03a8d5e81fb 0x24520a5c9fd0999))) (q (q (w 0x2314048415185aa 0x19e2aa806682cb 0x10fc1ce81630e5d 0xccc68041638c52) (w 0x5b4087872e840f 0x99637880d108f2 0x18b4132806b0751 0xdbc23c8163073a)) (q (w 0x20d20b1c2070666 0x5d435b420793f6 0x1dc417c898684cb 0x49c20c8c28853b) (w 0xa9617c87531a26 0x23a43b881630eed 0x58e17c87530bf6 0x1d4c31488e90875)))) (q (q (q (w 0x23ba183c0d105f2 0x30642f6436181ce 0x9b4137877d054a 0x345c1a4845508b6) (w 0x17ec0b18775060e 0x20444f804b09aa 0x24b421881690bf2 0x3b443082f90ea6)) (q (w 0x23bc06e86b706c2 0x380c1e283a48097 0x12f43b642a58d2e 0xa7423c8163057a) (w 0x12c0b6892d0262 0x1dd447782f90ea6 0x9040b1889e860f 0x1d4c3ba8307040e))) (q (q (w 0x58e477804b05f2 0x30e2103c3d703f5 0x58c26a804b17e6 0x15fc47782f90ea6) (w 0x24b4047872e860f 0x58c183816d021e 0xbe43a9857f07e2 0xa7423c804b11de)) (q (w 0x12c2fc877a8097 0x1dda025c2f90ea6 0x18c3b7416386da 0x28aa025c8ef0096) (w 0x194c458885b07ba 0x2a2c6718b7e853b 0x3e44c783991076 0x118c3f8846f08aa))))))))) (q (q (q (q (q (q (q (q (w 0x194c458885b07ba 0x216c1ee84c9053a 0x2f3214ec6531162 0xde404185e7167e) (w 0xf7420183b9169a 0xc1c2828998860f 0x115430e8437065e 0x135414e863710b6)) (q (w 0x118c3f883f10afe 0xa76458865301f2 0x3e414e8b7314ad 0x277c23187f108aa) (w 0xa7632988b108e6 0xf7414e83af1075 0x22c4329885b08de 0x15fc23a8962853b))) (q (q (w 0x194c14e88b101f2 0xdb61b584b686c3 0x146c4d98a411076 0x258c24a8b2106c2) (w 0x194c07c857f07ae 0xd863f8829d1162 0x14043368a6b0eed 0xd8452987f11406)) (q (w 0x15fc2628b2113c2 0x22c4329829d01f2 0xccc51c89e08833 0x1fc44588653065e) (w 0x13541d3836114a6 0x187c45880f90afe 0x194c1f48a4314a6 0x6c20c83bd06c2)))) (q (q (q (w 0x2c8447943618c46 0x2c8c1eb89a10506 0xa7407c857f06c2 0xa7426586531162) (w 0x1f7a14ec86901f3 0x1dea1b0c77b0c76 0x2a621d3c7d90c7a 0x14745a84419982e)) (q (w 0x1164332849c884f 0x109e21385ee886f 0x1dda24ec46f10f5 0x3e2256c7d50c76) (w 0xa745bb84bd8be6 0x143e2f880f889cf 0x2a1a2a4c5f51ca1 0xa74234887b07ae))) (q (q (w 0x1dc431e87b28acb 0x1594273813e8b33 0x1dbc31e87a4827f 0x159645c876e89cf) (w 0x2ddc439813f0991 0x4fe07c85f3053a 0x20fa14ec85b0959 0xd82256c13f10b6)) (q (w 0x216c3e643618b76 0x15922ddc7750c76 0x3c3c1d245659432 0xe922e8c61f0c76) (w 0x21641b785d11c06 0x11a4256829d0be6 0xef409f80f90c3e 0x188c00d83e907ba))))) (q (q (q (q (w 0xf76543829d9342 0x7c60f881eb1a75 0xcb44d18365163d 0x174625784c8895b) (w 0xa741ee813f095a 0x15942dd44ad81f2 0x12b4492832708c2 0x3e42f984d510b2)) (q (w 0xd841ee829d08aa 0x216c1eec13f107e 0xbbc1438480895b 0x1f1c3af88dd06de) (w 0x3e43c98d4f0f5e 0x2cbc3d84287827e 0x187c30e83331432 0x13444018e0e85df))) (q (q (w 0x187c30e82ef0f2a 0x28642c142ef827e 0x101c14382ef1a72 0x14040e585e10c36) (w 0x12bc2a185790aea 0x7426a84ad0a0a 0xf7423185f50be6 0x115409f80f906c2)) (q (w 0xa1e07c85f1053a 0x1de214ecc5b0991 0xdbc09f861f054a 0x12bc14e86230036) (w 0x11a424e832d01f2 0x3c4a152c28710f6 0x12bc14e8d6f0c46 0x11a424e832d01f2)))) (q (q (q (w 0x1524039828710f6 0xa74152863d0d4a 0x1274234832d095e 0x21ec311801b01f2) (w 0x17cc2cc42a5850e 0xa9607c8287054a 0x4fc3b6863d0f2d 0xa9431e87d085df)) (q (w 0x1dda199c28705de 0xccc14382ef054a 0xa9625984c6850f 0x12ac199c0ab09d1) (w 0xa1c09f80f910e6 0xf7614384c686c3 0xf7443d84bd06c1 0xfc424a816286c3))) (q (q (w 0xa1c26384bd0ee2 0x58e1d3836109ce 0x58a1b0c6110989 0x21ba0b1c0f90be2) (w 0x1cc1d244078c56 0x12b60678106893b 0x143c1d381e10fa1 0x139c2518599092a)) (q (w 0x58c31e80f907ba 0x21cc25184ab0666 0x4fc07c887b07ba 0x215c437413f850e) (w 0x786637840a82c7 0x4fa199c9a11515 0x4fe07c828702c6 0x3e6143816301f1)))))) (q (q (q (q (q (w 0xa1e26283bd0749 0xcca1d3c1190901 0x125414343338952 0xbba143c36f0972) (w 0x18ba07cc13f01f2 0x2046c4413f9a7a 0xf7607c862e85df 0x2cfc014800910f1)) (q (w 0x29841ab84f48053 0x12f631a879c86af 0x11f2273c1730db1 0x23bc317447d892a) (w 0x17d455844e981f2 0x17ba287c01d078a 0x242297c2770a5e 0xc6414a87a90c66))) (q (q (w 0x74417822d0f56 0x37ec17284ca8123 0x399c441871b07d2 0x1bda172c091045a) (w 0x188442845439b4a 0x152637b88971966 0xb943b7809102e6 0x2645818f368123)) (q (w 0x368c2658df31576 0x2666f18b1907d2 0x1b6c0be80910d79 0x246172876f0132) (w 0x1b6c0b781650d79 0x2663d287ab0c6a 0x26ac02289f7056d 0x266c431885104ce)))) (q (q (q (w 0x5947798b4b052a 0x18d404c86f7000e 0x1e94057882f0f56 0x3cc438d40918122) (w 0x2460488e67190a 0x5f40b985490d79 0x266048876f003a 0x744d58bfd1819)) (q (w 0x150c04c86db0122 0x150a057c0910ede 0x1dbc00e80af023e 0x24604c86db0122) (w 0x6408f88890039 0x26606d816b02ce 0x1ea458085b90f49 0x514239846b1af2))) (q (q (w 0x34946d78744815f 0x1bdc0bc876f015e 0x266048869d0132 0x36c0b580191111) (w 0x5fc0b8876f0dee 0x24434e80990db6 0x1c6c31c8dfc8133 0xa440b7c7a9000e)) (q (w 0x68418b83151696 0x5ec36d81810ede 0x24434e80990d7a 0x36bc1488ce8856f) (w 0x1bdc5fe816b056e 0x5ec0ba876f0db6 0x2404c86bd0302 0x2ab204cc0910d3a))))) (q (q (q (q (w 0x17bc26182b79916 0x10c04080071be6 0x214431a81b30092 0x1b6c1768ceb0f56) (w 0x1a7444486bd02f6 0x21543d280990122 0xa4418c81cb0392 0x1af40578d2485cb)) (q (w 0x1bdc0b881750db6 0x2be048869d05ca 0xec46287e702c9 0x5c40bd86f70d7a) (w 0x2bc6d78dcf0db6 0x5ba01dc0910d3a 0xc545a582910516 0x69201dc03b062e))) (q (q (w 0x1e92057cc9d1712 0x1e3c10a80af0a1e 0x2e6c42880810e82 0x1af436d86f7112e) (w 0x1dbc0c0817f02f2 0x1a7404c803b003a 0x1c00e403b8122 0x26617182e08123)) (q (w 0x33a0b2c5150af5 0xd7c25640cf885a 0x97c578416f8652 0xb8652c887284bf) (w 0x154431742e59b92 0xa862a782a086bf 0x388a0ddc1bb0a19 0x18ba216cd930866)))) (q (q (q (w 0x22bc38244ad8ab6 0x143e473872e8a1b 0x18ba28ac38d0765 0x87c4f245438c66) (w 0x159618283dc8a93 0xe922aec55d0c5d 0x1a022bdc36f0ab2 0xedc1dc859986b2)) (q (w 0x26cc23f87b28b73 0x10f43d245bb892a 0xe841cf85bb08c2 0x43c22a85b90f2e) (w 0x5a426484cb01a2 0x1ac30e83bd02d6 0xe8603a874a873f 0xee426485990995))) (q (q (w 0xe843cb843d876e 0xef41cf870100d6 0x12cc6f987e6873f 0x11bc3f343a18992) (w 0x1f9a2ccc4a31366 0x13242658463116a 0xc5420a88628b77 0x175e07c82a3189a)) (q (w 0x1f422f0c9c901f1 0xa542f0460d9a86 0xe8407c85d71c7e 0x18343a543a18cee) (w 0xb643b18883041e 0xe8407c829f062a 0x13d426887c88743 0x394426a8797140a))))))) (q (q (q (q (q (q (w 0x1d2c3e888390bea 0xd941ac84af13fa 0x1f6426584c910e6 0xe843f387b30be2) (w 0x16ec26484cb0b32 0x25321cfc39f077a 0x132a1d0ca4b08c6 0x5cc4ab44d188de)) (q (w 0x1de227ac15f1ad2 0x17d43f3459992ee 0xa5c71f45bb800e 0x3cc33e428d851a) (w 0x1cac3b8429781d6 0x18862dc8d9c8baf 0x8c60cb81950461 0x367423886811741))) (q (q (w 0x372452c898e8c63 0x1ccc3e946379b3a 0x1ddc3eb87d50dc2 0x3e441e84ad0f62) (w 0x5cc373463b91de 0x38b465e464b8efa 0x11cc2e3877d0bf2 0x3e427485f90122)) (q (w 0x23bc00d847308ca 0xabc2fc87608123 0x1ddc3eb86ff02e6 0x189432f855b0f62) (w 0x83c438863b0122 0x11cc2328ba70c6e 0x23bc00d806b1b3a 0x18c41ec83b700fe)))) (q (q (q (w 0x11cc3f380068123 0x21c4048822d1b3a 0x1ecc08c87628123 0x7fc30c89f28c63) (w 0x2d2c20a83188c33 0x18d41af4415852a 0x18de2e4802e86bf 0x18cc3ec81c70fbd)) (q (w 0x12cc264463b8c6a 0x150607085408ca7 0x251232dc7ed1bb9 0x365407a465f8bee) (w 0xad4189466588c6 0x18ba33bc4f90ce3 0xd9471946798c6e 0x90c68c85230652))) (q (q (w 0xacc18a4523847a 0xae4712467b82d2 0x240c2ae86fc8573 0x23d2348c8ef01f2) (w 0x172c3d246a791de 0x1af63178567005e 0x3e44818a130d21 0x1e4c63a878e8d23)) (q (w 0x240c3c887990f2a 0x103c20e85ec8d8f 0x85c4c1471b97f6 0x1cb62e5802e8e57) (w 0x13fc34884910d8d 0x9ac338469189aa 0x13e45e285228ce3 0x90c00986710bea))))) (q (q (q (q (w 0x3cc07080ed04de 0x4e1358531004e 0x18565c48abb0c29 0x6a338c72d0c5d) (w 0x9bc11c85fb0d22 0x9ac01380f319d2 0x14c4076801311de 0x2b0c59c40138486)) (q (w 0xfdc0c146918272 0x16242c684eb0b4e 0x1bcc2fd88a30df2 0x157c31b87030df6) (w 0x1bf452881e50036 0x10b438385010a3a 0xfc11e82391a32 0x90c134826b0026))) (q (q (w 0x11b407a41838bea 0xb545da43f79636 0x1dd43e786df0d42 0x13ae33c846d81f2) (w 0x162647780f9044a 0x169e3da87850f61 0xf403c83db013d 0x11b40728c9300ae)) (q (w 0x162427486371206 0x60c00485ed17f6 0x14745288d3d0a36 0xae4477801b1a32) (w 0x90c11e85f5085a 0x13aa04fc01304d6 0x27c1fb832b0a8e 0x3e40c180090482)))) (q (q (q (w 0x346428e8a511a7a 0x10b415c88ef0036 0x9ac12180130bea 0x10bc2df409f847a) (w 0x19942f641839b86 0x27c02d8183085f 0x147452882bd194a 0x90412185f51a32)) (q (w 0x4c1358009047a 0x2dbc3a1405b84de 0x12a04fc74d0e82 0x237421d418385f6) (w 0x25dc3b744e98aba 0x60c36384e90f56 0xdec183809b013e 0x115407c8903065a))) (q (q (w 0x4c4068823908d2 0xae428d82410e36 0x16c07880090186 0x8f42168d190026) (w 0x18ba183c24304d6 0x2ccc04d837b8306 0x17b46e185bf12c6 0xae448180f9060e)) (q (w 0x9ac11e8243085a 0x16e2fa805b01e2 0x19ec15cc0f906f5 0x16c3fa808104d6) (w 0x4c078809f1206 0x19ea04fc24301a2 0xc1e009808104d6 0x1f721bdc0810771)))))) (q (q (q (q (q (w 0xef43488c5f0b32 0x35bc28080c306f6 0x3e40c189ab0bde 0x4c4004826b060e) (w 0x240c02d87f50026 0x27c22a824301e2 0x4e4061837a860f 0x6c3118b330bde)) (q (w 0x9ac04f8455060e 0x27e00980f10012 0x1e7a061c72d0571 0x1dbc3d586db13b6) (w 0x2ccc06188c10f46 0x90c13585ed0b7e 0x30e07c805b1216 0x19ec0618ac3078d))) (q (q (w 0x204078826b1736 0x135427b85f509c2 0x4c137809f0486 0x17d41a48522813f) (w 0x16c004826f04d6 0x19da061c01301e2 0x90c26a80c304d6 0x2dbc3d740c38bea)) (q (w 0x2dbc3c843078f96 0x443da40898112 0x1a72044c0890023 0xdee3b7878f0ffe) (w 0x1e9c3d187850f41 0xfc42d343c79206 0xc1c008842d8b16 0x168c27e8903078e)))) (q (q (q (w 0x17bc2f5852f08aa 0x1e4c3ff86a08023 0x10b2183c7750f92 0x90c39682390b46) (w 0x17b422a8088878f 0x1404183872d078e 0x30c13780f10022 0x27c00981311356)) (q (w 0x90c068826b00b6 0x28a43bd40898472 0x26ac04487990fb2 0x30c00885010262) (w 0x4c02d80f1013e 0x90c068826b04de 0x135400483490472 0x9bc00980f1013e))) (q (q (w 0xdec3d240898486 0x30c00885010112 0x90c11c809f1356 0x16c137826b01a2) (w 0x17ec009813101e2 0x22621084108023 0x6c3118b330b7d 0x27c23185ec813f)) (q (w 0x90407a85f504d6 0x231400880130012 0x27c477801a813f 0x84c266409f8022) (w 0x56402e805507ee 0x15600481271712 0x202c6ca84731c19 0x30e28f81d100aa))))) (q (q (q (q (w 0x36542398dc3098d 0x148c28b80551016 0x90c2fa8d190186 0x44009823d0482) (w 0x156135831500b6 0xc2a061c4330cc9 0x317a093c7791c2e 0x7466b58127192e)) (q (w 0x292c22483bd0925 0xc1c6e480f4860f 0x1e5a183cd6f1bca 0x14040e88307183a) (w 0x30c2f68bfb1a32 0x84c52541d18012 0x23141898d0d01ea 0x16fc1958dc300b6))) (q (q (w 0x2400880c30bda 0x90c120823d0026 0x31445f2430784d6 0x1c043788707042e) (w 0x16c04f8de503a2 0x30c2f68dc300aa 0x8f400980090022 0x3e413582430482)) (q (w 0x17b42df896b060e 0x8f412082430186 0x44009800904d6 0x2242f640558bea) (w 0xad402a409f96c6 0x30e2fa841480ab 0x3d20e8c4d517b5 0x72c29181d1118a)))) (q (q (q (w 0x90c68c82b50626 0x4402a805b0012 0x8f4135826f0026 0x1af2183c5f50482) (w 0x14645ed881f0a6e 0x35bc28088ef01f2 0x2e240ac437b80f2 0x1bf43d0846d14ea)) (q (w 0x18bc31b872d06f6 0x10c03c82b50bf6 0x3e4009826f0092 0x6c11e826b1a32) (w 0x1354008830711de 0x17d402a890b0486 0x85c29d415980b6 0x3ac475c87750f9e))) (q (q (w 0x3e431780f90c6e 0x8f41358d190a02 0x4418388ef0036 0x16c2fa890b0486) (w 0x1e8c29c86bc856b 0xae439687ab0f4a 0xdee47780f91ade 0xcb42f6842b1b91)) (q (w 0x15c029837907ee 0x3d415d82bd06f6 0x146428b81d114a2 0x9044858159056a) (w 0x16c009800904de 0x90c68c850100aa 0x17d400d823d04d6 0x46008830711de)))))))) (q (q (q (q (q (q (w 0xae2009c4b90f5d 0x26c31740559ae6 0x6fc4a08c9480af 0x1c042888a0680b7) (w 0x566185820f1596 0x19fc0c98acb0e51 0x137c2d185ad1b26 0x94c30381f30836)) (q (w 0x44c0a4814714f6 0x17fc2e385cb02b2 0xc2c0dc827b0936 0x26220acc91305aa) (w 0x94c10882438836 0x44c00d814714f6 0x56438287c30e62 0x6e424d85c70b96))) (q (q (w 0x56648982d50616 0x94c30381f30485 0x44c0a4814714f6 0x56439086fd0f76) (w 0xb54489830b0372 0x126c2e385cd0b96 0x35401980fa82b3 0x9ec14d84550d6e)) (q (w 0x14e43bc8d9314ce 0x199c33f81930eee 0x106c12a85a30b5a 0x181c30281f30712) (w 0x126c07c8149028e 0x1dcc3b587110efa 0xb3c61b40338226 0x56437887750066)))) (q (q (q (w 0x172c39688ef01f2 0x2a2a019c5c70b9a 0x14dc29c87791b5a 0x171c3be872d0eee) (w 0x14ca07dc5cd0eea 0x185434b41478c4a 0xc035806f0fde 0x76c3b6814706d6)) (q (w 0x17342e3877d0476 0x30dc3bb873b0b96 0x23bc36a86f101f6 0x7ea001c0330e5a) (w 0x4e46f940fb9b5a 0x5261aa81bc828f 0x77c29c872b0ace 0x194432a81a90002))) (q (q (w 0xb440db86470c92 0x20ac48a820911f2 0x17e43964001842e 0x13bc721820282b3) (w 0x34a45ba8d29035a 0x1404281801a8327 0x364c3b185eb0c4a 0x17343af85c70ece)) (q (w 0x16546c987630a72 0x1d842e3876704e2 0x6a62e6875f0e5a 0x1d8c30a87fb0d29) (w 0x7ce13d85170a22 0xce430a89330d29 0x1d8c542875709fa 0x6a413d81f301f6))))) (q (q (q (q (w 0x1bbc00188ef01f2 0x1d9c0c98761099e 0x1d7c01986d30b8e 0x6a639681590b9a) (w 0x1ac1dc83bd0e55 0x1c342e686250002 0x7ce00d875d0b8e 0x1bbc0f98a850ead)) (q (w 0x1d8a0f9c761099e 0x6a427981f301f6 0x23bc07c819303ca 0x17343af80030e5a) (w 0x64e0ac85c70ece 0x308a0d4c28f1c81 0x7ce50d81a901f6 0x379c34a806f0001))) (q (q (w 0x1d7438686ef0c4a 0x171c3b381f30ec6 0x17343af801b0e5a 0x16cc4a2897c8003) (w 0x17ba121c28f047e 0x7a435a829b08e6 0x1d9c38686ef0eae 0x308a0f4c75d0eaa)) (q (w 0x7a40008a5f03ca 0x7cc3b186250036 0x1d9c12185cd0ebe 0x639684790b8e) (w 0x1d8c10b86250acd 0x94e29c876083d3 0x1d8c12981e90035 0x1d7c000850103e6)))) (q (q (q (w 0x1cb42e387670b9a 0x3e40ac86d30326 0x6001803311de 0xc641608e1b03d9) (w 0x206c08c8295062a 0xcc41b940038862 0x180c22c852b0872 0x125c24c85ad0cd2)) (q (w 0x141f988670902 0x190c32b866b0d06 0x29145c681b903ce 0x172c30e80d50b22) (w 0x1616481190b8e 0x29140f881b90495 0x171c30e86030b22 0xb242e687bb0e42))) (q (q (w 0x1b0414d8d950b46 0x10c440d8d3b000a 0x4643dd87870e42 0x173400187750592) (w 0x1dd41648119055a 0x173437e85cd0006 0x19744b28ab28007 0x4d4098812d1462)) (q (w 0x2a6c13482f90e72 0x1c3a002c2690e7e 0x33a40248b4b0566 0x5ac14a8aff05f2) (w 0x188c003829504e6 0x395427881b08327 0x383c0a7825f11fa 0x4740278863033a)))))) (q (q (q (w 0xd4c3ab870f10da 0x64c0768b4b0632 0x1c14a82f915fe 0x223c38741938c46) (w 0x3b407380c30eae 0x64c311800705f2 0x140c1819302ce 0x188c003400584d2)) (q (w 0x30c002815f11de 0x235c002815f11de 0x18bc002c00502be 0x1f3a0d8c6370327) (w 0xe2e68e710006 0x6e61dd838b0771 0x6fc5f181f71695 0xa5418c8025000e))) (q (q (w 0xa5429e41e9800e 0x7ce0ce800703e3 0x7cc1ec86211741 0x288418c41e983d2) (w 0x14f20f9c025052a 0x7ce0f98295035a 0x220c04a8c0b0765 0x97c549836509e2)) (q (w 0x940ce88fd04ce 0x1c0f481f31696 0xc640fb8be2812b 0x2d2c04a81e9990a) (w 0x1c14a802503e6 0x39fc0fb89f4812b 0xa546428b4b0632 0x92e00381f398fa)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,475416732267682800230327599136),(1,5111736738432645308856166536142880),(2,639039),(3,16644579456),(6,98967590600839),(8,136901748482199),(9,69521277890198556306432026),(10,657604719695413264),(11,149741191130553663760414387449564330541090),(13,507950),(14,117660630597718),(20,616566985941915795188102783118),(21,1040445323644903559),(23,16241320050),(24,16241279009),(25,475416732267682800230327386141),(29,14362001441),(37,12885426239),(40,114363102224523),(42,113262583529519),(43,1035941172583776318),(45,5132066196407472253557909057052841),(49,14429708351),(50,343044506834266502988839716224238173159562),(51,64878769872943),(52,62871669594184056575180936),(54,24181431194046605044023303),(68,1103514964244193426),(71,133056410804359),(72,113811332997265),(73,114910240563337),(74,8855369506617530966144),(76,7896057746692873887830),(77,15436726383),(79,9187568539678109270162),(84,1094501717474140307),(85,1094496220117393614),(86,65289816507438526236926088),(87,16174522521),(88,118210050850963),(94,8523391177432659263695),(96,27808651428791457931272211),(97,16711688379),(98,14497259731),(100,990894734506696851),(103,995394484165582994),(105,6862900424637438738446),(124,1572993),(125,1121529914053157037),(126,977373488317800582),(127,4058639521273291857951),(134,534850550051423518200243028102),(146,9150449839109366169734),(147,5111761489373273231542185785425952),(148,8117553796212875042955),(149,9298244486775166017692),(151,118761685901447),(155,132506655105243),(156,14228791503),(157,9335137995265630986447),(158,981886983952629915),(159,1035898290958745647),(163,136903426433181),(164,297137347494756763937762803746),(165,120960239370393),(166,7969804172997873025160),(167,1121528811319959733),(168,38690238422629056153649181),(169,15503909017),(172,12550332503),(177,16980517080),(178,1085494517749383337),(183,517519691585255102223878340744),(193,12885418031),(195,70376663924795),(197,91819019944070),(198,94018043199622),(199,98416089710726),(200,124804368777350),(201,70376663924814),(202,92918531571846),(203,95117554827398),(204,99515601338502),(205,3947959048583220944913),(208,12953493661),(210,16175038617),(211,72845455256518530608226440),(212,1121529914053157045),(213,7895918111459421577231),(216,1089941485950656590),(217,87421711663243),(218,282282671486287045049010348046),(220,113813212414094),(221,2271889873848535090615370587144226),(222,297137347494716231541116469282),(224,12886425663),(225,900811744359817350),(226,74962330121229603585056975),(227,136905371951218),(230,414381198463688733),(232,1089998117846769830),(234,43525941669562376266309664),(238,2150183021712667094620374800023562),(239,10994736881380184383498),(240,599232500292505204447992463560),(241,12483649679),(244,58337644494427018581123206),(246,126456186683569),(248,1121528261563973776),(249,1121502422570942609),(250,9039481125597044629596),(252,44131105699797613446176793),(253,1121528813870252205),(256,9187573055923462799541),(257,124806650757288),(258,33550089841283958229434394),(259,1121528813870244013),(262,981871590654828571),(265,623997044361407779714067169424),(269,37783396267791064020287513),(270,72846488431801645016768544),(272,2312459644815663563121733535129631),(275,136905372475561),(280,8855301943825617993862),(282,131954281685136),(283,616567288468572639522689843368),(285,282282671486287056044932063263),(289,1121529913046417589),(291,75264487703579776154984648),(292,117110606110860),(293,869296993805148288),(294,1040449722094076038),(299,1121528811319935105),(301,1884387),(302,623997044361407791257462661287),(303,136904768463029),(305,76171514204273961841918163),(306,7084234306634415071249),(308,10603716638),(319,132504104689837),(321,16175038679),(323,65286053024821384745009166),(324,4058644027621698297887),(326,1080965626938466416),(329,702645114417717281),(331,1080982118203474032),(334,14765686929),(336,563014832191529022),(338,16980312221),(342,32989308665882),(343,309520676490623888115099762719),(344,3948013091778883608607),(347,39881302521181481522378353767756202124),(348,105561036013615),(357,4169428079254035374094),(358,133605092688019),(363,2515266397298923014271456770277404),(365,120411020517523),(366,272379150323336681868933586975),(368,139103053226129),(370,16979796113),(371,936862535235281035),(372,8892312542059915460743),(375,986402681496264843),(376,120411020460232),(377,118208171483271),(380,516155),(383,1094475875192381578),(384,270248416054075421),(392,927828944480239750),(402,282280555275775397087943393298),(409,9335174030111239102680),(410,7584211006),(413,644073574545883183),(415,7969961829224621981831),(417,40380168722265586348964992461672071318),(420,8523413693231168536710),(421,4722659247634904195089),(427,8560329705974331482318),(430,833231356367863840),(431,563014832191496254),(432,139104127484112),(436,128103306305670),(438,914293952449568855),(440,127007620407462),(442,9187523502031762817175),(443,132505983885488),(448,7969961796231957798986),(451,4464621008332886638617),(463,131950053294161),(464,9187514494833112236232),(465,481935193277063238),(466,495439944778072078),(467,409872651033993247),(468,495439394686681102),(469,16980336848),(471,14698545352),(474,8966158070098450620623),(479,963857191877664907),(480,8523382168583599734931),(484,1121502422168338600),(487,116562259992721),(489,1121528814205788361),(490,954876934080757899),(494,105561036013630),(496,132505379938449),(497,14698610888),(499,8892308042858536435910),(503,1040432679663919247),(506,12349333639),(508,69521204589668203077296282),(511,968387733029568659),(513,132505044336838),(515,16980312209),(523,118761685377159),(524,76473081481802727489659084),(531,9187564043775399035049),(535,75264635110867839376048262),(538,120410952949894),(539,20605062405910310313730373769880633369),(541,531473140380483606),(542,13960339598),(543,531472590289027094),(544,4612231017210124443673),(546,1121528812326690992),(549,73450766923757856256327884),(570,9298280542513307295960),(573,50583642456138),(574,121502142447642),(575,50583642390554),(576,50033282596890),(577,8892375600151817486536),(579,133055739748507),(580,8523368657784717525126),(581,75264524642109967228846280),(582,139104396050625),(583,1135039612752453840),(584,981898531508961418),(590,4058644027621966733329),(595,121510733349021),(596,9335174030110903435477),(598,576525630670618671),(603,517964540790104138),(604,481935743771074586),(605,8855121781696299016225),(606,1135020364452995150),(607,113810125037703),(608,74962256293718157952106630),(616,16711811273),(617,136355079839911),(618,1982691),(619,134702658117778),(620,1035946124345761926),(625,1135039612752470235),(627,7600761162795520892959),(630,12416393279),(634,4722659249284775665693),(636,9298280542510689689769),(642,75264524642109967430238414),(643,1035946125620854931),(644,7600743148397011410975),(645,76171181937670412097519674),(646,1135043456143466526),(647,73148055794948284627812378),(649,1035930728699945094),(650,995409880751382726),(659,14765711513),(660,414381199000559645),(664,102816350814342),(670,1080970025790406800),(671,8043483010668542902303),(672,84122774093910),(673,563016481794539582),(676,4722875425365625643025),(677,9335151511561802580140),(686,576525630402322494),(690,64878568546366),(694,4612167953620799184925),(695,1117019164310954048),(696,1139544860908814513),(699,132506721984685),(701,481935193277063182),(705,981883686357368922),(713,1121529913448792243),(718,8855279415932480438384),(725,133048558280751),(730,14497153181),(731,576525628791570479),(732,995414828620832910),(733,136355549552827),(734,1117027414004408500),(736,16712081628),(744,16980246733),(745,38690238458687544080433209),(746,21270102398784581381550849206648176672),(747,8043645194137707954209),(749,4612194984014454988817),(750,132505849749704),(752,12349448321),(753,16107815023),(768,689133765377703966),(772,972895731106586825),(773,9335174030106943537182),(774,8854941590977664901134),(777,3947868970543292342289),(778,136902620717201),(779,6899798441129537486876),(780,15906611389),(787,932332544376094855),(789,14497161361),(791,70376663924798),(792,8855419042361449373723),(795,16241320039),(797,133049565028466),(799,14351864145614343323654),(800,6862891440529069260833),(802,14315123789751604543522),(805,9150449837458353037343),(806,87421510426771),(807,11031603344631304355874),(809,16980246685),(812,118210050703507),(813,132505983983792),(815,9003105606939090288818),(816,711649014735487006),(817,118211526967441),(822,4243233079294843084879),(823,9298280541962813178057),(824,1089941485950525502),(825,1035908187906162790),(826,118208171581587),(830,1080944184179867760),(832,121510599155912),(834,702641815480746012),(835,76171182054767300943806523),(836,80273610948714),(841,517963990765748250),(851,594273485620954057571888914474),(856,684627416971264024),(871,4612167936026263920666),(885,414381198463688735),(886,136903694753961),(900,562999986703556637),(901,7084252354570109820987),(903,837749804301860922),(905,596749967690273638549723504672),(907,927821796849270862),(911,32341680539510592244146190),(913,517964540790104090),(915,47756370313932436784406558),(917,4612194984014522097711),(918,16241320023),(921,4612231017210325770269),(922,132505984000209),(923,1135006073687965820),(931,62569364289242712597422128),(990,4169446081556575019022),(1010,1094495120471548102),(1011,138555110064257),(1012,131956832059503),(1013,131956831281254),(1014,14832836817),(1017,136903694032953),(1018,16108011631),(1019,33247747651866065744683025),(1020,4722659247634904252433),(1022,9187564042676088807631),(1023,508963937799643153),(1024,8486484160886587252763),(1026,675572933414297626),(1027,9150666051479267770566),(1028,972895730972352647),(1029,864778000343957537),(1030,977397681265098894),(1031,132505983975581),(1032,4169256928722756689952),(1033,8855301932278463569979),(1034,1117024664419229808),(1035,8043483061248158343201),(1036,594258976039025263973394268189),(1037,136354878636151),(1038,113810125045905),(1041,623996737628375285744263356448),(1043,113812742217870),(1044,118208171557006),(1045,508942495779250208),(1046,74961887021007882399752251),(1048,136354877857898),(1049,34156212980577554080808998),(1050,126455783800966),(1052,9150566962940408881304),(1054,136355683942519),(1056,995401079087382592),(1057,1121528814205984944),(1058,1040449725315334286),(1059,13960290457),(1060,16175005903),(1061,118208171548814),(1062,118208171557017),(1063,10671571097),(1064,963850593868234838),(1065,4722659249834732945440),(1066,16174817449),(1067,16175005897),(1069,16711885004),(1070,711654512695713825),(1071,1134987379708313724),(1072,864771402066083904),(1073,9298028310144627409052),(1074,74962366951659658565591218),(1075,414381199000559647),(1076,16980312271),(1077,1040449725382910154),(1078,16980582607),(1080,16980238489),(1081,16980353224),(1082,9150427321111833264248),(1083,1117019165250478158),(1084,8043712773423704948874),(1086,4722659249284775673885),(1087,7342299581281179262993),(1088,126454508707974),(1089,12953493680),(1090,82473171107974),(1091,1135043459901522039),(1094,1117024662808698958),(1096,113812004135051),(1097,1117010367815278650),(1098,1117010365936230430),(1099,102815008759955),(1100,76473745663680668939780273),(1101,58034306095244258306424890),(1102,616567288468577138173910843565),(1103,7084265876919165763648),(1104,136904768397462),(1106,842260551895662682),(1107,136355549028458),(1108,1117025761380720704),(1109,1089988770453708864),(1110,1085495067438088337),(1113,16980582545),(1114,139103053750487),(1115,76171477306276165937881288),(1117,1135022013384884302),(1118,1139547611231748312),(1119,475412501027287136226008105008),(1121,136904834932815),(1122,16711688345),(1123,132504104575133),(1124,139104395731117),(1125,4868253717377428188883566316748847),(1126,914317595439652998),(1127,7674777888648294695046),(1128,954877484105007302),(1129,13893214406),(1130,1089990971020664967),(1131,12483543103),(1132,131951999442974),(1133,1035941174596984862),(1135,113260301770782),(1136,1134992872366907451),(1137,8486340029205837258813),(1141,927847083804196911),(1142,113262583472192),(1143,12886196287),(1144,64986662602727998372716577),(1147,4722659247634971361311),(1148,4058499894839288782862),(1149,972895731307430035),(1150,126455112851590),(1151,76171477306276163790143656),(1152,131951059542065),(1153,133056343752823),(1154,126456723005504),(1155,102816686481555),(1156,1035908187906162799),(1157,1966191),(1158,925807),(1159,9298023790048297885727),(1160,1040445877024710791),(1162,4722875425365692899360),(1163,8855148809893817745441),(1165,1135039612819210412),(1166,864792845160382608),(1167,116562125734086),(1169,14430109849),(1171,833228057832972320),(1172,8486430085806295597103),(1173,75264487744115471537578184),(1174,7084391984856363483200),(1175,74962293182698311858643142),(1176,69521389070624137638699208),(1178,8892303507919404015649),(1179,65289927034740444693749839),(1180,4722929496600848326685),(1181,563016481593065532),(1182,563012083009683516),(1183,936862532081139847),(1185,4612231018861203963954),(1187,596758433233301061579059953696),(1188,1116998273120706712),(1189,16980123829),(1190,8486497688185728516296),(1191,1116994970223206443),(1192,132505379938511),(1193,9187577558973267247304),(1194,113810125013127),(1196,594267438040160716415503294478),(1197,9150454359204419666040),(1198,14161477779),(1199,1135039611141693582),(1201,132505916866767),(1203,8929260075600678404230),(1204,292766414190911514),(1205,14497259677),(1207,1080943079768596527),(1208,1089998118249488541),(1209,927828394320977935),(1210,1121529914053157077),(1212,9150670557827942711496),(1213,118211393167510),(1214,136905506881717),(1216,8929206034605582499975),(1217,563012083009585200),(1218,515043509754858294182025461899),(1221,1040449725315760270),(1222,968390482010407111),(1224,563016481593212990),(1226,6161707942969434431502),(1227,1085485721589465289),(1229,12349333651),(1230,134704738697416),(1231,4058639516323945988113),(1232,16174973137),(1233,14564384972),(1234,11141374099),(1236,7084387452663326171179),(1237,87421510361227),(1238,576527280475324478),(1239,8929151952371149299727),(1240,8154429270512010625174),(1241,14832853192),(1242,133603213492374),(1243,1769677),(1244,136353804820632),(1245,534855082600846817327569305679),(1247,10671513742),(1248,1523758),(1249,316950432936937920507253448730),(1250,963853891262038105),(1251,106115557031982),(1253,1802441),(1254,576525630670594095),(1256,4058765631409378418702),(1257,132504104566830),(1258,576525630670954558),(1259,72846267115957694573904048),(1260,4722929492202801815581),(1261,4612194984015260295197),(1262,43434870185999),(1265,1094495120471548054),(1266,4722659249284238778385),(1268,14765629585),(1270,4058644027621698166801),(1271,136903627784342),(1272,4464404833902378024992),(1273,138554371711148),(1275,120407194738827),(1276,1121528813870252208),(1278,14564294809),(1279,4888575734110755161662079082168345),(1280,562999986166915101),(1281,1135039612819579088),(1282,481939042305957930),(1284,1085484072322023622),(1285,936862534295732359),(1286,1040449725517127830),(1287,7674777888648898789520),(1288,114363102093451),(1290,936862535235395729),(1291,126454441304094),(1293,132506655146153),(1294,1135039612752437449),(1295,133056342933615),(1296,126455716831366),(1298,614091710067995925719780049043),(1299,932332544376094859),(1302,562999985160208413),(1304,87421308977198),(1305,118761685926023),(1306,114363102478471),(1307,136905573990553),(1308,1121528813870399686),(1309,132505044336775),(1310,8486475169637500305608),(1311,4612167953620597694493),(1312,8486466158589753508040),(1314,562985691509030944),(1315,1085487920612253835),(1316,9187577558973267239112),(1317,136903963369680),(1318,126456186683560),(1319,38690090857706758429335614),(1320,98968060395688),(1322,69521130771167260804972683),(1324,13490135185),(1325,138553901154415),(1326,371420699810197736351775064090),(1327,136904701657257),(1328,8560329705974331457736),(1329,127008761307271),(1330,409860555399315487),(1331,1121530463808970968),(1332,7084198277837396107289),(1334,12953452605),(1335,9298280541962477576307),(1337,623997044361407791257462669479),(1340,409860555399315485),(1342,76473708761179823231574216),(1343,9335142493917321765065),(1345,896275155826376783),(1347,1745104),(1348,1040450275608510671),(1349,1121528814205984976),(1350,4722897966455654572094),(1353,136905573990593),(1354,1089998117913944221),(1356,981899081869263046),(1358,76473745650164369412497576),(1360,136903627235463),(1361,968361341193633816),(1362,4612167953620597465117),(1363,9298280541963484373200),(1364,1139547611097522381),(1365,9298280541962209190092),(1366,66498742214450520209424524),(1367,1044962122311327951),(1370,990879339733221515),(1371,936862535571259531),(1372,8375384821547146109007),(1373,13758603409),(1374,2312442302471295236162314572079122),(1375,12953551029),(1377,136903761993935),(1378,127008023134343),(1379,1116991675178483832),(1381,4722875425365827223584),(1383,1089998116370202793),(1385,34760676084064395415216207),(1389,13892837511),(1392,972895731106177177),(1395,139101174210609),(1396,8929206035155875692742),(1397,1085494518957662409),(1398,132504104698001),(1399,132506990485703),(1404,833234654902837280),(1405,1040450275608019079),(1406,75264598469620857803808968),(1408,16175038676),(1410,1089990971021205705),(1412,138554640228553),(1413,72540862415667469425770528),(1414,133605160050835),(1415,1121523863517593781),(1417,136902151209136),(1419,1089998115900219527),(1421,136903762043084),(1422,127008090284167),(1424,76171514204273961841959128),(1425,9298280542513911234761),(1426,10671562894),(1427,8486479672687237652682),(1428,139104932921525),(1429,75264192600716640591208649),(1430,1135044011537080521),(1432,136904768684201),(1433,14295236654),(1434,136903627743435),(1436,9335174029561080512725),(1437,932356186828841099),(1438,932325396946477102),(1439,1121528814004134022),(1442,13960315033),(1444,4722875446807444709393),(1445,16711688380),(1446,1135039612819472587),(1447,9187564043225576104141),(1450,132505111371949),(1451,133606837706953),(1452,121510196502728),(1453,9187564043226314367183),(1456,127558852665479),(1457,1089990971155439762),(1458,1040450275608486035),(1460,9150666051479267909830),(1461,136905574113449),(1463,517963990832963606),(1464,98967590600871),(1465,4243161012903637934105),(1467,119861331747017),(1468,116009685147786),(1469,10671571091),(1471,517963990832963654),(1472,118210788794518),(1474,968387729405624455),(1476,14832697501),(1477,118761216082077),(1478,4722659249284574347289),(1479,1139512972655624358),(1480,4611978784841914384401),(1481,132505044336782),(1482,981904030141407378),(1484,136905372704925),(1485,102815008792718),(1487,2039961),(1488,14765645969),(1492,4058576456033222402062),(1496,66498447057536491931697290),(1497,4612167953619255418909),(1498,4722659249833927499793),(1501,968388282986668167),(1502,6161707950666083065870),(1503,8080651300866537078923),(1510,101166211129482),(1513,914291204677189674),(1515,118210050646163),(1517,1040455773166624934),(1521,810742502202335366),(1525,1044962121573064870),(1528,8929260061854367105167),(1530,4169459592354651783182),(1531,55917542032601965157277728),(1533,1135041812513841332),(1536,1121528813870096557),(1537,1121528813870399654),(1538,121510532079773),(1539,119310904434841),(1541,119310971920584),(1542,102815008792726),(1543,38688024583653881232490513),(1545,8855274911783164182555),(1548,134704805904540),(1551,7600923336362504347663),(1552,1089970077414260850),(1553,837768498281513018),(1554,810742502202261534),(1556,864790096045736000),(1558,968361340858089606),(1559,75264155684704447117074579),(1560,968361340858146959),(1563,133603548201018),(1565,995415378779332754),(1567,968383331963191431),(1569,14429708442),(1570,118210050646155),(1571,106115422945461),(1572,58337570707446325763620894),(1573,138553096478876),(1577,9334890271994874831017),(1578,1802329),(1581,14228791441),(1582,9187577558973266985127),(1583,4722875446807511826479),(1584,7896039716350438858782),(1585,932325396946477086),(1586,8892141388778314014750),(1587,1139516821147680944),(1588,563013731270271005),(1589,132505916866772),(1590,136905372663977),(1592,131957033476281),(1593,126456320352314),(1597,569519219266552935536223912070),(1598,136902151127206),(1602,12953395345),(1603,14497251528),(1604,1080983764786307162),(1605,1080981022584717456),(1607,1134975281925840971),(1608,972895727415115923),(1609,8597218685024632193230),(1610,1089973376754548902),(1614,16174882969),(1617,9187347845151808798750),(1619,38689795687284129957158929),(1620,14430109900),(1622,954878031847325864),(1625,87421443252359),(1630,4058576456583313965070),(1632,9187568539678377894089),(1634,1035931830493552808),(1635,121510599254173),(1636,139101174407344),(1638,136905573892289),(1639,4612231017210057261081),(1640,139101106552896),(1641,16711811276),(1642,4612231017210392829981),(1645,76171182054774997660172400),(1646,8929260061856649085096),(1648,16711688368),(1652,12349202567),(1653,10671595667),(1654,133601804148883),(1655,4612194984014454849553),(1658,1080981022718935184),(1659,4612194984015260254237),(1662,515043509754858295831762706571),(1663,9150566931049000927325),(1668,4612194984015327404061),(1676,9298280542513306992820),(1678,133601266450462),(1680,136903225057464),(1681,9187455916698049331334),(1683,4612231017211802509372),(1687,16711868624),(1688,118211594518726),(1689,4612231017210392879133),(1690,810742502202212376),(1691,98967590600810),(1692,927840490828922958),(1693,32989308600346),(1694,15435948079),(1696,981870484633411611),(1697,481917598943272974),(1698,101164868780166),(1700,4058499894839288782865),(1701,1139547611231748280),(1702,1094502817254269129),(1703,1035926881885814886),(1704,711654509138894875),(1707,4058549434985549742094),(1708,810742502202146832),(1712,38689795484596856615796783),(1714,355810761995763743),(1715,4722659247634904244241),(1718,270248416590946333),(1719,1080969473349263407),(1721,13825335343),(1728,932347937874485393),(1730,87421711687819),(1734,4612095881731566288927),(1737,1121530463808970936),(1738,136905573728409),(1740,562985691509096480),(1742,14497210513),(1743,118761282838673),(1745,10537345169),(1747,76171514199759366292889804),(1748,126457662529583),(1752,1035948325181448397),(1755,14497251473),(1756,119311039062169),(1758,4169256928722756698144),(1759,120960776306895),(1762,1121528812259319953),(1764,14765203601),(1765,38689795484595757036863505),(1768,4612194960923368480800),(1771,105563317329944),(1773,130306960687304),(1774,1085489020795486384),(1775,343039188299514786993535443527351484547097),(1776,16174940336),(1778,131955220668463),(1779,136903090479249),(1782,136905372565705),(1783,136904030412957),(1784,16711803037),(1785,16711811229),(1788,9335174032310597722319),(1789,16175038609),(1791,132506722099376),(1793,7600923328665922953231),(1799,12685058214),(1802,562985691508981786),(1804,8855419025868774957083),(1806,1089988768037789724),(1809,1121528813870317752),(1811,5111761478491907553588130760482848),(1813,3947895998188370518033),(1814,136351925076011),(1816,1117025762320244814),(1818,702611574951075868),(1820,810742502202245148),(1821,4722659249833994739744),(1822,1117019162029252638),(1823,1080962878159519856),(1827,1116994970222714923),(1828,3947873480190233665565),(1829,9335169500120178032760),(1831,76171477202669181762207791),(1832,1080966172666880043),(1834,131953543487632),(1835,7600896314764337471503),(1837,126451824091242),(1839,1117010369157455950),(1844,139101174341777),(1845,355820107844632593),(1847,54408008319293133406470192),(1849,1117012568717582426),(1850,1117010365802012700),(1852,1135039061318017102),(1854,1117024663345487984),(1855,1089975026156241062),(1862,1085495066498629805),(1864,72846304009446391815987376),(1865,1117019163908300858),(1867,124808999395466),(1868,136355684073591),(1871,1116971880411979792),(1874,1135009369000632363),(1877,1117024656970113136),(1879,1080990362393010288),(1881,1089997567486255182),(1883,1040450275608486038),(1887,1135039612752240809),(1903,5608373210489706479640),(1905,963857189662777374),(1909,113810125070475),(1910,1080990368768385136),(1911,1035945572509343772),(1912,1040432679663845514),(1913,10671497351),(1914,118208171491473),(1915,8523364149783822516363),(1921,14698143891),(1930,4722659249834531618863),(1936,1117010364996706320),(1937,14429913247),(1940,4612194984014454841361),(1941,3800421136337515962385),(1943,127005942341770),(1947,1117010369292337304),(1951,8043618171438351753274)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574522 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14f473f81cb0b25 0x31f41258b4b0632 0x2560038295012a 0x6fc125c1f714a1) (w 0x9dc5a582590632 0x254003829504e6 0x39a44a58a50812b 0x6fc29e4253990a)) (q (w 0x2a1c46842558632 0x964125426f87b2 0xa545a58319190a 0xace0ed87948497) (w 0xe5c156810f02a9 0x33417a8b891be6 0x352c234846f10b6 0x7dc0e586ed048a))) (q (q (w 0x14f412a82c11cfe 0x23143ab82951696 0x395411c8007012a 0x31f2156c00719c2) (w 0x1c14a82ad04aa 0x118c338878e855b 0x97c54984ef0cbe 0x7dc0f68d3904ce)) (q (w 0xc640f98c850496 0x2546f282ad1696 0x1400382950036 0x252c0f48b4a812b) (w 0x1e5c31a879d055b 0x13c413742b5852a 0x7a40f6846f04be 0x945a583191b3a)))) (q (q (q (w 0x7a663e829504e6 0x3172137c2950559 0x7a415a42ad8c1e 0xa5463e8273004a) (w 0x18e456341e9812a 0x252c73482b59c7e 0x7a215dc7e7190a 0x7a604a82bb0496)) (q (w 0x6fc0d682ad0625 0xa440ce8b8f0522 0x51c25e87968497 0x92c376886308d2) (w 0x51e148819d012a 0xa440ce8c530631 0x9545c7424b8fce 0x67414881470fce))) (q (q (w 0x20e20a3c1e9012a 0x16f42b884c3116a 0x21c44a585f30be2 0xbac12ac31710d2) (w 0xa463f3894b1c7e 0xa4431c8e4b04a9 0x51c04a888d0fce 0x51c0f481f0812b)) (q (w 0x51e12b8095812a 0x7a61458e0f0629 0x2b1c0f8c6330e6d 0x377411181e904ab) (w 0x51c1eb88490992 0x88c5284147812a 0xa5463e81e90632 0x51e04a8147000e))))) (q (q (q (q (w 0x2f8a12bcb4d076d 0x9cc52680251802 0x17dc1e680288523 0x2cfc11b857919d2) (w 0x29447468c0103fe 0xa614a8b130522 0xa6014822316e1 0xa6014814f1695)) (q (w 0x23441cc84f10ae9 0x138c0d08c4b096a 0x16e40108a2117c6 0xf5c4248a870992) (w 0x123c54c41ff8446 0xecc010838f11fa 0x37fc2bc84d30772 0x51c01483d703fe))) (q (q (w 0x18ec3f04029812a 0x25442a8028828f 0x13245bb88728053 0x7fe1eb88690756) (w 0x1bdc34e86130f45 0x2540ff8028846f 0x23244a58d388053 0xa46014809510aa)) (q (w 0xab600386330f35 0xc640a782231a71 0xab414a88551696 0xa404a82910f3a) (w 0x25606185ba8053 0x4413b42918052 0xab614a8c7d0023 0x256a15ec0c30051)))) (q (q (q (w 0x2afc0f8c2d903e2 0x7fc69c42d984aa 0x215413f82d91296 0xaf41488029000e) (w 0xa4628486f48053 0x233a008c01104e1 0x34421d42bd85ce 0x1bc40b8869685b3)) (q (w 0x1802173c85d0daa 0x4c430b42f581c2 0xc4e1e884d0860f 0x136215dc2bb01f1) (w 0x18f448a43318016 0xa262b082888673 0x144a1a9c56101fd 0x170c4a143558016))) (q (q (w 0x91e194824686e7 0x20ca0a8c63d02a1 0x30c0f9437b85f6 0x7c616f81f083e7) (w 0x82216fca551481 0xca457e42098606 0xe2e00588808713 0x18ba1d5c2f90e3d)) (q (w 0xc0c3fb43c78b96 0x7760c281dc8607 0x6ea1f9c2f90ac9 0x17342ae41bb89b6) (w 0x5be1b1816e87ef 0xaf220acde50d4d 0x18f456542bd8012 0x8fe11f865e8837)))))) (q (q (q (q (q (w 0x389a093c0f9024d 0xd0c50642fb85f6 0x10b631485d48687 0xa1a219c2f914b9) (w 0x1fc1db42878ab2 0x3e4185443987b2 0xbf617e830b860a 0x3e21bdc55506f5)) (q (w 0x67c44e41f183e2 0x9be13781f288b3 0x141a236c28f1539 0x16cc11f447981d6) (w 0xd0e1a08342847f 0xc0a216c6250859 0x8440dd4493842a 0x8461e78bba8377))) (q (q (w 0x15f21e7ccc510c5 0x132c1b283cf061e 0x1f9c0958b090c32 0x88c12a4497800e) (w 0x1f9c18a83170516 0x129409584970447 0x128424f832d0e6a 0x17ec00384a30fce)) (q (w 0xc3c0d083ce8257 0x256c2bb88ff158e 0x4ac4e585250446 0xc3e00387e710aa) (w 0x2c5c1a4826d0621 0x38b418087050623 0x220c12a88c70dce 0x135453085730632)))) (q (q (q (w 0x256c3b3830f0bee 0x272c11183e90582 0xe7414184c910aa 0x1c3f3812b0052) (w 0xc041888706861f 0x231c374801b1d4a 0x15cc18c888304aa 0x88c53083e90582)) (q (w 0xa41ce82830992 0x17ec3b4812b0c46 0x3afc584830f0c66 0x1c3f385f709aa) (w 0xa2c12c81ec8603 0x88c2bb873711fe 0x272c292830f0c66 0x1f9c42a83010256))) (q (q (w 0x18e4352412b800e 0x17cc09541ed8d52 0x12042c28a048257 0x1edc31987b88447) (w 0x1aac31986a88517 0xa403a801a8603 0x1140a0430f8c46 0x30941768169137e)) (q (w 0x220c0fe825503e2 0xfa41168aed0142 0x7c609582bb190a 0x1cc180894b1ab1) (w 0xc3c0f8802913a6 0xc020fec85500d6 0xa40fe88c913ba 0x1ac18781f10c46))))) (q (q (q (q (w 0x7f44ee81ec83fb 0xa4311830f03e2 0x1f520f6c00700d6 0xe9401441f1947e) (w 0x187c5aa83bd03da 0x18cc3ea41fd800e 0x1c14581fd06de 0x1f5c014812b1192)) (q (w 0x1c14581fd06de 0x7f609588c90052 0x15840f68bbd03d1 0x274c441820f0052) (w 0x7f442a82550c46 0x83c1d5428b800e 0x29e416083170577 0x17d46118d3703b6))) (q (q (w 0xa2c4a585831c72 0x274c42a81ed0256 0x952095c02903fa 0xa400383ab15ce) (w 0x4ac0d089d303da 0x1a145c1fd10aa 0xa2c69b425584aa 0x215409581a11846)) (q (w 0x17d412a428b83fa 0x7f409581a10516 0x7f62dd812b90aa 0x1e943ac8219046d) (w 0x18e43b342378d3a 0xeac45342558ec6 0x4ac0fe824a8517 0x83c145424b800e)))) (q (q (q (w 0xad417583171382 0x1f9c4a582550496 0x7b409581fd000e 0xa5402d40078052) (w 0x2b3a02dc19d000e 0x1c14a85191a96 0x7b61e480068257 0x7b402dc12b00b5)) (q (w 0x1c14a83191296 0x2741cd829c83fb 0x95603986a48497 0xa2e311861f0415) (w 0x32b4145806b0495 0x11a407e801b0a7a 0x9cc5498ccd004a 0x7a412c82670346))) (q (q (w 0x7f443188c5033a 0x2d2c18c85e1041e 0x1c14a81450186 0x18d437140258c46) (w 0x7b40d080fd8dd2 0xc642f081bf03fa 0x9400382950186 0xa540cf8b8e8497)) (q (w 0x7f412cc007055a 0x7f6003824b055a 0x1f3c145c0730595 0xad631a86ab0f56) (w 0xe7c3d28f2b0f91 0x165452f82b50d4a 0x1bb42f5801b08c6 0x31f431180290396))))))) (q (q (q (q (q (q (w 0x68464a81f30632 0xab401281fd01fa 0x7ce00382950496 0x6840f985e103d9) (w 0xa5401281fd01fa 0x32b467e4025800e 0x19c437b81691e5e 0x2314012806b00ea)) (q (w 0x118c1b280291186 0x8fc29e89c708d2 0x97c0f48c5d09de 0x7dc0f682671526) (w 0x1c5a582950632 0x97c46189c70416 0x7dc0f681e90346 0xa5418c820f1696))) (q (q (w 0x261207ec029000e 0x3cbc656885b0736 0x30c46288d7053a 0x2a4c234825f06ca) (w 0xc640fb81ed04ce 0x3f40038b4b052a 0x7a41338c5d0a7a 0xa5418c81f703da)) (q (w 0xfda07ec0071696 0x1d8c3d287c905f2 0xa5455a82fe8343 0x3ca43e341e9800e) (w 0xa41fb87cf0d42 0x2e240f4823683e7 0x27044318c8503e6 0x67405a80cd08de)))) (q (q (q (w 0x297c0d088c508d2 0x31f40e585eb0b2a 0xc640df827709f2 0x3f43768463052a) (w 0xa401280070186 0x1d7c1458758816b 0xbe405a41e98d2a 0x165452f81a103d2)) (q (w 0x27042318c7d0bd6 0x1bb40df84f90396 0x30c18c80fd190a 0x9400382950052) (w 0xa66708006804b 0x226402d846d19b9 0xa42fa8007052a 0x9bc29e4029804a))) (q (q (w 0xa40038295035e 0x2d6012809500b6 0x31f412c82530465 0x25402d8007016a) (w 0x4ac0f6405b804a 0x2c4c6648c6705d6 0xa54012802900b6 0x53c0f64025800e)) (q (w 0x2d2c113831903ee 0x1e0128007052a 0x9637e85cd0ded 0xa62e680030ebd) (w 0x57202dc00711dd 0x2560a1813d008a 0x1f5c3dc82210ed1 0x1d9a05ac79d0e0e))))) (q (q (q (q (w 0x822061c6b5050a 0x1ee207ecd6f12e6 0x5841d2412b991e 0x53e10b82dc8287) (w 0x1bc4380821f0d1d 0x1c0403a879682bb 0x1b4c16a876882c3 0x2540ab41a191c2)) (q (w 0x72e6ef86ca812b 0xf6421c8c0b1b39 0x12c1ee41e99896 0x10943f6848283db) (w 0x76003801c83e7 0x1c120fbc4251255 0x265a0fec6af050a 0x88619b8951156e))) (q (q (w 0x185211bcd090d99 0xf8a11fcdf307ca 0x29641d7424b87ca 0x316c235824a84a7) (w 0x12546e4424b84a6 0xa944e5899c84a7 0x268c6cf42598966 0xae212fcabb1952)) (q (w 0x1ff417842678abe 0x1324231893084df 0x2aaa13bc26f1092 0xca41e9846f06c2) (w 0x27cc264428b864e 0xa5654581fb0c16 0x15a13bc28b04ee 0x94280866d038e)))) (q (q (q (w 0x11bc23181f30dee 0x1bf437a86ff04d2 0x9dc14a84c90996 0xb342f285a084ef) (w 0x2ea2145cb0d048a 0x318c00d868f03b6 0xa56378806b04d2 0x2a412d828b1449)) (q (w 0xa2e58682450812 0x9a400d855b0529 0xe344c64295860a 0xab609c83b70772) (w 0x1bba0e3c1c70a19 0x17e414586f1052a 0xab214ac6ff000e 0x2d645444247848e))) (q (q (w 0x262c1dc83d10fda 0xa541238e3d0682 0x1c63486f0848f 0x1b3471e85e90b46) (w 0x1c1c2308d4d0896 0x26cc250849f094a 0x125412380ab0946 0x17a40fa8706848f)) (q (w 0x187424a8517117a 0x8dc38341f58dfe 0x1bc424a88731712 0x11bc0fa4237800e) (w 0x9444a86ff046e 0x20620fac701048e 0x1b344398707092a 0x309211bc6f11712)))))) (q (q (q (q (q (w 0x144407d81f31662 0x1c37f82370352 0x14440f98b20846f 0x11cc405841a848f) (w 0x1c37882d504d2 0x1c043838b890d9a 0xa564398237048e 0x106c2d18a371015)) (q (w 0xb5407c82690c0a 0xa5436680070de2 0x125411b82470e02 0x8de43987071712) (w 0xa560038d330de1 0xab638287070d9a 0x9a400d8bb31a39 0x1bfc38386cd0df2))) (q (q (w 0x2e2411b82ad0e06 0x8de24a89b310e6 0x202c156c4731b39 0xa5438242b590ba) (w 0x1b344398707092a 0x365214ac7031712 0xd7c38042cb8536 0x18dc439870704d2)) (q (w 0x18ba166c2370dfa 0x21244a642dd942e 0x328c62442eb88c6 0x14a4377822704fe) (w 0x125417586f707e2 0x2e2436689b30df2 0xb3414a8703046e 0x9fc07c82dc84ff)))) (q (q (q (w 0x8dc37e82690c6e 0xf5c39386f484ff 0xbac37b8277077a 0x8dc37e89b30df2) (w 0x9a446d862e84ef 0x9fc2bf8873038e 0x71e11b82771c7a 0xf5c5438ddb12f1)) (q (w 0x71e13b8237038e 0x1c0411b835f0df9 0x7d413488730e0e 0x2bba11bc27f038e) (w 0x9a63fa88730c22 0x12bc04d83d71531 0x9a63fa82690946 0x1bfa13bc00705cd))) (q (q (w 0x153c3b0427f8756 0x98408342958ec6 0x3544369410b8216 0x9866a0875b0226) (w 0xb3636c82c70ed9 0x106a16ec4731c45 0x35cc00d42eb858e 0xc0622d89fe85e3)) (q (w 0x372a187c00707b9 0x5e434f431182f2 0x5cc37143498ee2 0xf1465343618e02) (w 0x1c1422d86ae873f 0xee40268488875f 0x1db2026c80910d6 0x232c3bc42918522))))) (q (q (q (q (w 0x1b2417286a88793 0x2aa1e7c17d02fe 0xa7c62343d38bee 0xb242f886aa87bb) (w 0x1a521f2c0070d2e 0x27e21f2c3e50bf2 0x11121cac843072a 0x6f21fbc32d12a2)) (q (w 0x5e4607442589ca 0x1322222c6290c3a 0x2844513444b9712 0x3e4476862e88b7) (w 0x126c49b446d8096 0x125e2b781ec8907 0x12661ec83d71add 0x1df402580f91359))) (q (q (w 0x29640fb8c5a893f 0x5f40bf86c10d42 0x1f3c66981510ac6 0x128425286df0946) (w 0x54442b87c882a3 0x54625089b310b6 0x1de435281790e01 0x1a5c057826483ef)) (q (w 0x5e4057868a84cb 0x9e2132c26502ee 0xd140d784ff0b36 0x6e42fb837e896b) (w 0xd1425a801f0776 0x22ac00385cd0eea 0x12d600388610ede 0x209a25ec39d0325)))) (q (q (q (w 0x130e003886100fa 0x18bc3ba855f0035 0xe7400284c3068a 0x1c43084b501f2) (w 0x3e44e68776896b 0x1b0c2ab86c08987 0x17e4047890289a3 0x23e2fc808e89b3)) (q (w 0x148429283651091 0xd261a486f886cb 0x1c07c8005027d 0x4fe1ce80050036) (w 0x1c12047c08f09b2 0x28d226cc6c902ee 0x1f3a1c6c393071a 0x173426fc75f1ba2))) (q (q (w 0xae2271c01d1dda 0x14445b044e9800e 0x298c2fb84d489d7 0x2bec1a1898089df) (w 0x298c0d780091d2e 0xd14469885a89e3 0x13141c68a9889ef 0x8d44b58064871b)) (q (w 0x17c41bf83bb03c6 0xe341ec81390796 0x1c27b897d001a 0x245b08519068a) (w 0x13ac27784f1011e 0x135a006ca6309aa 0x4e450540658016 0x7c010827483c7)))))))) (q (q (q (q (q (q (q (w 0x1962d8806503c6 0x4e403285e50995 0x24c426440658b62 0x132c09c800d08de) (w 0xba44a941e38272 0x78c194832b08d2 0x196032800d0012 0x1fd20f1c00d143d)) (q (w 0x78c349836b1476 0x1c07c862f003a 0xe74002800d1206 0x240c27441e38232) (w 0x14032801b001a 0x78c3d74235873a 0x78e032800d0dfa 0x6c0f1855f0469))) (q (q (w 0x1d7a0f1c39d000a 0x240c00381e304ce 0x14032801b001a 0x118c0974065873a) (w 0x78c56d806483c7 0x742fb872c80cb 0x3403287f50c5e 0xe74002800701f2)) (q (w 0x369a11ac1e3011e 0x1ff44b188691b62 0x78c0478065046a 0x7c49f400d801a) (w 0x78e15787ae80cb 0x1bf2014c0290039 0xe740d841e383c6 0x132a0d8c00701f2)))) (q (q (q (w 0x119417382358cc6 0x1c40580e51016 0xb9c52c880a84cf 0x8e41b942e9800e) (w 0x29408182728473 0x91426589fd0736 0xb9c04880d907b2 0x4f21a2c0071016)) (q (w 0x40c11c80bf120e 0x175c05283f10202 0x26cc1cd840b0c96 0xba44fe846b08e6) (w 0xf64133803b0996 0xb94487809101b2 0xc400382e71016 0xb9c4058dc9068a))) (q (q (w 0x5cc3424031800e 0x14402940a5896a 0x1e4508837900b2 0xd404880a280a3) (w 0x2d12029c3d900fa 0x1e404880a100b2 0xf640188053014a 0x99c00382e71016)) (q (w 0x1b642b082b88063 0x16652c83e280a7 0x1b3471a814308fd 0xef43718553092a) (w 0x36746e484cb0db2 0x24d42eb885d1016 0x24ec374407d860a 0x2fe2a786e0814b))))) (q (q (q (q (w 0x4062648db9098d 0x292a081c4b90fa9 0x80c601413d877a 0x6e4196414396e2) (w 0x8e605e80aa8407 0x8e44a887ed0769 0x147421342e98156 0xd163048a3c860b)) (q (w 0xff4101c3410405 0x28fc34643739512 0x11043a7438d8d3e 0x15b4368439b8d66) (w 0x17e40e043b58e92 0x102e0c1874d07c7 0x1d041f883b50009 0xe6a1dac40b0306))) (q (q (w 0xe0422a846308ca 0x126c025800506de 0x3c43a481830da2 0x102c0c1805b076a) (w 0x60c25b87408737 0x1d34031800506de 0x16c0c1874907c6 0x2ab40218a3080c7)) (q (w 0x2ccc5cd884f02ce 0x60c31181c1023e 0x16c1cd8063092a 0xb4036405b800e) (w 0x6245028724805b 0x253c69d4063830a 0x152a036c2ab0faa 0x316c12c824900be)))) (q (q (q (w 0x17e25984c91576 0x1f820c4c05b1519 0x17ec2fa87b500b6 0x18ba124c2f90eca) (w 0xbe124802f0b56 0x18d43ef886d0fc1 0xbc3a642498c72 0x9642fa814684b3)) (q (w 0xed60ff81468737 0xc6461081cf0919 0x26bc1d541cf9106 0x73c3cc820f045a) (w 0x1d940a383b51192 0x73e1cd874d0fa6 0xb041768a790dc9 0x1d943da87d303b6))) (q (q (w 0x8b60a3839b0e9a 0x39a43cc89af0575 0xa7c6108249062e 0x1f4c11683150546) (w 0x73c3ec86390fbe 0xe6c3b2874d028e 0x6920e7c74d005e 0x26ca0d2cc9d1366)) (q (w 0x8b62e084a11bda 0x1d3401785f3028d 0x3e412c402f839e 0x24432d402f805e) (w 0x36620a3cdc91b3a 0x16e426541cf850a 0x96614d82728493 0xd5a151c2c90835)))))) (q (q (q (q (q (w 0xaee28889f91bfe 0x310a176c32714f9 0x1dba18ac007125a 0x1c39d43178ce2) (w 0x12c07c83168633 0xc6218bc00711da 0x156c00d439b8aaa 0x64a1f1c6c3076b)) (q (w 0x18e42e286c30aae 0x1b2435d813b0d8a 0x1b2a09dc6c108c6 0x1409d81938a86) (w 0x1b042e286c30aae 0x1b2a09dc4630d92 0xf8c187440b9322 0x1423186c90b86))) (q (q (w 0x1abc715868a87c7 0x1ac448882110036 0x17e405486b70d6a 0x1aec3618005000e) (w 0x84614186c48153 0xde41f180a9005d 0x4e44d1813b10d6 0x1afa054c45d0d76)) (q (w 0x17d42fd86cb00b6 0x127209dc2f90d6a 0x26b40174379878a 0x17d4205802e87c7) (w 0x156423186c90bf2 0x102e09d80a90d86 0x1564213c13b0c5d 0x11ae05486c30883)))) (q (q (q (w 0x170c23fc5f7005d 0x11ae23186c908d6 0x11ac31985f30d95 0x201a235c4630d92) (w 0x12362b183c51506 0x1a2c2f884d50422 0x1b0c23189a313d2 0x21cc23586bf0152)) (q (w 0x97c345421188c2 0x1ab466a802e893b 0xa0c24a8b890472 0x1b2422e84611342) (w 0x11ac20586b508c6 0x1232250c2110d96 0x1ab412f868b1572 0x1284362853913b2))) (q (q (w 0x1afc10886cb0c66 0x118420586b508d6 0x2a436184630d92 0x171422080a88423) (w 0x118c36486c50c72 0x102e36182110d82 0x1b2436085c50325 0x156410886b505f2)) (q (w 0xbb423186c30152 0x268423182111346 0x2b4a0c9c45d0816 0x25e401786bf0a6e) (w 0x1b042ac85f90bf6 0x84405484610d86 0x64c22e840b1342 0x275436140a988c6))))) (q (q (q (q (w 0x1b2431986c10b8a 0xd120c9c13b0d96 0x258c2628c6b07fa 0x886194822085f3) (w 0x2c8a205c0a9098d 0x2a4205894d07a6 0x64e05488490326 0xf5c026c3410099)) (q (w 0xba63f282e887a7 0x107c174813715d1 0x1aca174c4c50892 0x170c319805b0b6e) (w 0x8e40178b210d92 0xba419e89b30d7e 0xf4c35d86cb098a 0x1b0a11cc0a90326))) (q (q (w 0x64c1e986bb149e 0x1b2c319805b0152 0x1b0a174c02f0d92 0x98c224832f0746) (w 0x64c1e986bb05d2 0xba611c83bd0152 0x1134711826d1805 0x1b0c2ac83e2867b)) (q (w 0xf4c19e86c90d76 0xba435f83fb09aa 0x2a40c982391342 0x135419e86c90c66) (w 0xba435f83fb0d96 0x64c05482391342 0xe8c35f42e98276 0xcbc35d86c30bee)))) (q (q (q (w 0x268417483fd0892 0x64c1e98239077a 0x64e05481630152 0x64c3628bf71e45) (w 0x23c435980f90276 0xcc211cc6b7023e 0x105c442808716ca 0x2a8c045823902da)) (q (w 0x2f5c358408b8152 0x3114045868b05e6 0x1a2c2a486ac8117 0xba62a786c28473) (w 0x20a477a811d0471 0x22c35a86b701f2 0x22e0c986c5001e 0x1aec1e280f11375))) (q (q (w 0x1dc04080490d16 0x1b1405482e90116 0x2a8c0b3408b8326 0x324435842398116) (w 0x22c551816a867b 0xe8c20b833c8747 0x2a40458aa30472 0x8e607c84268117)) (q (w 0x22c0548a951015 0x1b141748238867b 0xa8c36542398326 0x1abc30986b28547) (w 0x64c362821f0116 0x97c34586c30d6e 0xba417586ac85d3 0x8e42e486c1067a))))))) (q (q (q (q (q (q (w 0x1adc09d81930d8a 0x127211cc6b5005e 0x1abc35b880b02f2 0x17c411c408b8116) (w 0x22c35a86b70546 0x22e0c986c50276 0x12540c98edf0d89 0xa8e2fc808a8473)) (q (w 0xd7a11cc2390d95 0xa8c4b886c10c6e 0x1b2c11c82d50d5a 0x1adc09d81930d8a) (w 0x2a4263808b0bea 0xfaa09dc0070117 0x64e1c9821314fe 0x5ba109c5f1005d))) (q (q (w 0x128c20c40db81b6 0x3e600380f88473 0x58e0b188b50505 0x17f2151c52b0749) (w 0x17e401742e98afe 0x2ac6a689b285d7 0x1f342ab87d4867b 0xe4e07c84bc86bf)) (q (w 0x8e20c4c0f90311 0x16460c4239895e 0x171c32584730596 0x1bc41558267003a) (w 0x37221d1c80b05ce 0x11946ce80590156 0xcd6477833487c7 0x61a205c7790c5e)))) (q (q (q (w 0x11cc02c418781f2 0x1de40a388ec80b3 0x202c1738187066a 0x99c44a43358746) (w 0x316c2d885ec8747 0x11cc1f184cd18c2 0x1f21d1c1f50746 0x39d4239805902e6)) (q (w 0xb9c1d1817307c6 0x8040a1407d9016 0x11cc265420183f6 0xe8e17383e91016) (w 0x225401d85c70c95 0x202c17383a307c6 0xf8e19a8c368747 0x1bfa03ec3a300fa))) (q (q (w 0xb9438382531a12 0x202c36686f10e02 0x139c3b6425385ce 0x106611b8dc88747) (w 0x5cc1b080bf0c5d 0x23bc129840b01f2 0x106205fc0f900fa 0x2fc40582e7193a)) (q (w 0x244029801a84a7 0x24d44fe83990af2 0x23bc12981731b92 0x2fc1f4807d1016) (w 0x16da029c3e305ce 0xcd43a9407d81f2 0x94e3438752817f 0x1d8a19ac0f91ac1))))) (q (q (q (q (w 0x5dc34543999b32 0x5e435743e38d1e 0x4a21f1c3e30302 0x38e2094c37d094e) (w 0x9543cb440b99ee 0x109e07c892884ab 0xba202c405005d 0x15fc26a44418b42)) (q (w 0x12362cf802e88d7 0xc3224ec58f005d 0x15fc208430d81f2 0x12862d7802e8823) (w 0x1762251c0f90bbd 0xff401744a781f2 0x1006200802e87fb 0x104a207c57f081d))) (q (q (w 0x102401744138afe 0x12d62cb802e8813 0x181a25bc0f90ad1 0x3e42b344b981f2) (w 0x135607c8602897b 0xba26bc5b1005d 0x3e41844245848a 0x139e07c856a8613)) (q (w 0x22aa275c0f910a5 0x15fc45444ef8afe 0x13de07c88f689e3 0x2ba227cc9b5005d) (w 0x25d401745038afe 0x142607c89388a0f 0x26b2286c0f91519 0x15fc590451381f2)))) (q (q (q (w 0x146e2bf8b168a33 0x2c1228ec57f1659 0x2c34017451f8afe 0x148e4be802e8a43) (w 0x2e32292c57f1981 0x2d5c017452981f2 0x14be07c89e48a57 0x11d2299c57f17e1)) (q (w 0x15fc24344758afe 0x14ee07c8a4e890f 0x29ca29ec0f918bd 0x3e478a45438afe) (w 0x152607c89c28a8f 0x9722a5c0f91399 0x3e43fc425d8afe 0x157607c8bb48aaf))) (q (q (w 0x20f22b2c0f91acd 0x3e471d45678afe 0x15ae2bf89028ad3 0x3a622b6c57f1c39) (w 0x15fc0e245718afe 0x15ce2bf8eb2838b 0x2d222bac57f1c61 0xbfc017457d81f2)) (q (w 0xe261c4802e85ff 0x10b22c2c865005d 0x3e4219442d81f2 0x16262bf89668867) (w 0x26022c5c57f11a9 0xd0c017458f8afe 0x2ae055802e8687 0x1162131c57f04c5)))))) (q (q (q (q (q (w 0x3e41e344598afe 0x7862bf81e0878f 0x2fea1a5c0f90695 0x3e427a45918afe) (w 0x164e07c887c89eb 0x34620d4c1a9005d 0x15fc04f45958afe 0x3ee07d802e813f)) (q (w 0x15a2cbc57f16c5 0x15fc0e8405781f2 0xc4607c831083a3 0xbea2ccc0f9181d) (w 0x15fc04442fb81f2 0x90e121802e8113 0x143a0fac1f5005d 0xf94017450f8afe))) (q (q (w 0xe7e07c839e87cb 0x91a145c28b005d 0x3e458542478afe 0xdce1b9802e8b37) (w 0x6c22cfc9e3005d 0x33b401741b18afe 0x168e2bf89708b43 0x12b218bc57f062d)) (q (w 0x3e42e944ad81f2 0xbe617c802e81f3 0xba0c9c57f0325 0x804017433d867a) (w 0xbe029802e8403 0x1d8a029c1e70615 0x33d420841e79026 0x88e1b782228aff)))) (q (q (q (w 0x34ea2d3c7e9061d 0x45c24d82cf0a92 0x16ae0f08a3c859f 0x1d0a1dac62d0769) (w 0x16e3a8801b00b6 0x1ddc3b68a3f0da9 0x6a412d82428b5b 0x16be64487b08487)) (q (w 0x52625b81490979 0xc3a25bc5c9061d 0x14dc26a45b19216 0xcb41cb8aac89ab) (w 0x18404b814a8a6f 0x16d201bc0371712 0x155418740618a3a 0x12c41e88ca8812f))) (q (q (w 0x3014263414b9712 0x16ce25280aa8a3b 0x1b9a2dbcd3d061d 0xcb21e7c77d079e) (w 0x5fc00a45b9895e 0x16f62af830e8b77 0x1eda2d5c51f0b55 0x1dda2dfc6e7022e)) (q (w 0x1db2025c04b0a1a 0x268c2b3804b142a 0x18ac62d885b06b2 0x21cc420817b0d2e) (w 0x202c2ff86d50d6e 0x12e25984af0956 0x1b442b08183078d 0x5a2286c07f0db2))))) (q (q (q (q (w 0x1a6034809d008a 0x375c3598561078d 0x1fc286817d0d76 0xd9c62d803b00d2) (w 0x268c149880b080e 0x12c1498873080e 0x12e25984ab095e 0x5fc71c4069800e)) (q (w 0xc3a1b3cc291ab2 0xbc428944af9bca 0x35c0a6816685e3 0x13b417883ce8a1b) (w 0xe40568869054e 0x1a41b385b908e2 0x42a01cc0070956 0x11c4423836301ba))) (q (q (w 0x1a401c84ab0b72 0x67c28681968073 0x36e00580da815b 0x2b400780dd02dd) (w 0x11c4423836301b6 0x1a401c819f0b72 0x1a201cc2770956 0x1b9a01cc03905c2)) (q (w 0x7b2034c6a902fe 0x162a056c73b0ac2 0x13e42778c43026a 0x227c056801f0042) (w 0xc5418b82ea815b 0x2b644f80ad073a 0x29ba06dc54f061d 0x16a0b7c48b0a0a)))) (q (q (q (w 0x1dfa02dc5f50bf6 0x77a0cfc1a10e16 0x119457041df83d6 0x9de22a84a683db) (w 0x12da153c0f30b1d 0x157c1f942e18abe 0x1bc41ce80050036 0xbc601286fd000e)) (q (w 0x198417a800d075d 0xbc617886ee862f 0xd9e17585fb0825 0x10ea178c0b705e2) (w 0x3d418b800d112a 0x1bdc1f680d1077e 0x85c25e4317816e 0x126429e8700875f))) (q (q (w 0x6c15e83bd07ae 0xf3e003839d000a 0x108c0d6826d0219 0xf4409c83d909fa) (w 0xcbc1e782bd0a02 0x38421d843f08aa 0x1bdc178831705ea 0x36fa086c0d107da)) (q (w 0x348c16581f509ae 0x3b8c44a8c6105ba 0xbc418b80e1021a 0x8840fa410d816e) (w 0x7d671e8a4b046e 0x31aa15ec8d9061d 0xaf20e3c221038e 0x1341ce800503ea))))))))) (q (q (q (q (q (q (q (q (w 0x4bc33081c70272 0x12dc0868443016e 0x1bf40e387010aa2 0xe740028139009a) (w 0x434221812f0cc2 0x10bc0fe404d816e 0x1418641c784f6 0x71c00386f1073a)) (q (w 0x13141ec83e302ba 0x134210841f12c6 0x4bc07280070de2 0x13605b810d0886) (w 0x43611083d51411 0x84c14b8dd110bd 0xbac1fe870f1412 0x5dc2af830f0b92))) (q (q (w 0x218424486b10ce6 0x141dd8079167a 0x4bc00380b7073a 0x139a0aec0e50886) (w 0x396a0e3cbeb0a02 0x7d62e4875f03b6 0x9ec142842f0fb5 0x4ec201877909ee)) (q (w 0x6c07280070aaa 0x1f8a110c39d000a 0x1b9c3db88690e12 0xb0413d815b085e) (w 0x2dc1f682fd09ee 0x56e0268443025e 0x56c3bc81c70ee9 0x23e40d180070806)))) (q (q (q (w 0xc3c2e185c90036 0x107c02480430442 0x4bc1fd84230842 0xe7400280b70886) (w 0x247c1fe806b009a 0xb9a0adc3b3077a 0x100c6b741c782aa 0x10c00d81c702b6)) (q (w 0x1c1ce80050092 0x107c211804d02ba 0x110c0978085123e 0xbaa0adc04d02ba) (w 0xeea0aec7530b92 0x12dc175415b82b6 0x1a7c1d38694838f 0xdf42af81c70443))) (q (q (w 0xe7400280150d42 0x442b841c786d6 0x350c3af42bd85d6 0x109216ece5b0b92) (w 0xd3c72884e7085a 0xb741fe832d12a2 0x68c15e8185077a 0x142498d49061e)) (q (w 0x1594128827b073a 0xef4037808d03de 0xfb40e3855d042a 0xe9c0ae408d9a7a) (w 0x1dd41be8771061e 0xe74002808d10c2 0x34f41b5800707da 0xf8c534813a811b))))) (q (q (q (q (w 0x13c4136842e82bb 0x1d4c175808903a2 0x1ddc1d383b5061e 0xfb41ce80050ee2) (w 0x234244837d06d6 0xee40dc800702ba 0x4bc05b804d01ca 0xdca044c15b0886)) (q (w 0x242a0c2c1d106e2 0x85403788f907ae 0x27c74f830e838f 0x88435182eb076a) (w 0x6140d181c704da 0x234244837d0112 0xdac1f6839d000a 0x6e41dc800702ba))) (q (q (w 0x110c09780e502b6 0x1400d80b7009a 0x110c09788cd073a 0xe3c1fb408982b6) (w 0x19f42e4857907fa 0x34f41078217061e 0x141d68b3d09ee 0xa5a046c673073a)) (q (w 0xee41ed801b1022 0x218413d839d000a 0x2dc221812f000e 0x1ac41548177011a) (w 0x65443084890332 0x4bc0268007016e 0x2240ad80e50886 0x1e4413408d84f6)))) (q (q (q (w 0x23604680898112 0x4bc04680891a89 0x6a044c0b70886 0x3d4006881b0b6e) (w 0x22405b839d000a 0xe7400285bc811b 0x14484830e813f 0x150433985cd073a)) (q (w 0x23605b808d01c2 0x386206832b10f1 0x11ac1b884010659 0x7c27f80650372) (w 0x13fc0c8801f01c2 0x2de404480b7011a 0xc42528100811b 0x11c027815481c3))) (q (q (w 0x2e5461d84c6808f 0x76c4b4404f81c2 0x1dc43d8875b0dba 0x6c02382610902) (w 0xfb41ce800506d6 0x108c61d804d000e 0x2240468367081a 0x416b4047816e)) (q (w 0xc3c12881b703ae 0x8542b28d490926 0xed459d86950aba 0x1d7438687530ec2) (w 0x1400d801d0eb6 0x6d43b840e1873a 0x76c18784930b9a 0x40600d806f076a)))))) (q (q (q (q (q (w 0x1ddc5c882130fad 0xe74002801b0202 0x4641f28d3a8203 0x404351869f03b6) (w 0x1400d801d000e 0x51400380e1073a 0xb2c72740e19676 0x1400d85c70426)) (q (w 0x103421080e1073a 0x104c1b3801d008e 0x2dc04483bf009e 0x812080c04d011a) (w 0x1ddc3b086e1058e 0x404187412f876a 0x6c0708261025e 0x142098367008e))) (q (q (w 0xefc0278007073a 0x2dc0268089011a 0x258c485404788fe 0x172c20e841f0726) (w 0xd9c00e8047081e 0x10fa023c089016e 0xd9c00e847f0b96 0x2dc19783ed01a2)) (q (w 0x3722027c047088e 0xa8435140899876 0x6d2046c6ab1e42 0xc643bb875300de) (w 0x7dc438808d02f2 0x1c1ce80050692 0x171c187408d89c2 0x1c3bc877d0736)))) (q (q (q (w 0xb1c04a8e7481c3 0x7421f841b0582 0x38421f8e7d1126 0xb2c1b3801d011a) (w 0xfb41ce800512c6 0x108c2098c3b172a 0xd34044840d0842 0x344027840d0652)) (q (w 0x9c07a832f009a 0x160238447016e 0x11e0cf81a10ea5 0x312026c2130e0d) (w 0x30ea027c139083a 0x3c405b84c5090a 0x103c23f4089800a 0x2dc0448b95083a))) (q (q (w 0x221a002c00501e2 0x13c0024089948a 0x17342718774800b 0x23613d8270809f) (w 0x110204ac0050891 0x104405540b784b6 0x2a240028eb6818b 0x2d3c070cb1b01a3)) (q (w 0x40623180d081eb 0x1312097c2c709d5 0xc7429a41558472 0xed40ed87890642) (w 0xbac3aa87890e7a 0xc7418d83a882b7 0xc7c190858c82bb 0xb1c6b6418582b6))))) (q (q (q (q (w 0x6861e3815a833f 0x1bcc0b580f10f06 0x60c0ae806b00ea 0x1174406415d800e) (w 0x6820dcc34101a2 0x6ea0d0c0070306 0xc3440884a3049e 0x170c14281850b0e)) (q (w 0x118c232878d0d72 0x6843c180d108aa 0x1c54190815d0f02 0x56c3b58323063e) (w 0x57627080070306 0x5fc07882350d31 0x131c2d186d704ce 0x56c003876b08c6))) (q (q (w 0x1e342e184e8830b 0x5760ae815b030a 0x5743c185cb09d1 0x1e220aec15b0e7a) (w 0x57639e815d0ab6 0x60c0ae82e10f0d 0x56e0ad80070e7a 0x292a0aec2130efd)) (q (w 0x3614430418598b6 0x5720d0cceb1de6 0x1dba0aec39d0b5a 0x97c1f141bb8a1e) (w 0x5d437841c79016 0x5d61f186b70d2e 0x268a075c0eb0781 0x5f42c941d193d2)))) (q (q (q (w 0x3bcc6c2885e83af 0x84c3ee41ef99d6 0x34422f82028443 0x16c00381c08407) (w 0xc3c02dc0070306 0x7061a08b688307 0x60a11ccda303ed 0x157c0c14205840a)) (q (w 0x5c412586a4849f 0x5c63718701122e 0x3aac3d2846305b5 0xf1a12dc47f0b96) (w 0x16c2d3427180b6 0xaf602d84ae8543 0x96e02d825b0b61 0x274216bc7f50305))) (q (q (w 0xb6e3cb87d10bc6 0x79c3bc84330ec5 0x2c2ce811b000e 0x178c0c342dd821e) (w 0xb740bf86a500fe 0x1b8c3b181ed1cfa 0x9640b580070ef2 0x2ec2ce811b0172)) (q (w 0x2e606b800b0c9a 0x60a06bc5e30305 0x20140eb411b9d5e 0xaac37181e7022e) (w 0x16c208bc0070ef2 0xb3c3e8417f80b6 0x39aa12cc2130fba 0x39c08b42dd9ca2))))))) (q (q (q (q (q (q (w 0x1ecc67580b90d8a 0x5643d240b984b6 0x1d8c5eb80b90ec6 0x28205cc17f0172) (w 0xf6404880a3006e 0x268c73e85b0806f 0x16c26483cb1586 0x1f7410d87da8147)) (q (w 0x5dc05184b31bde 0xbac3b180070ef2 0x147402d80b90e02 0x8fc73e81868147) (w 0xef416d40e784be 0x1ecc73e8df3022f 0x16cc08b84c882b3 0x1a94038830f02b2))) (q (q (w 0x178c175876301ce 0x96c3d980a30f2e 0x1b1402d80b90e02 0x39e603851c8147) (w 0x1c3bc82eb0731 0x11c40e141178fba 0x42408282751b46 0x36406382450016)) (q (w 0x42605c8238820b 0x1c0848213022d 0x28e051810504f6 0x1a94082c5990035) (w 0x28c2e587a504be 0x42602d80070ef2 0x1de400782970865 0x2e43808631000e)))) (q (q (q (w 0x10ca08bc76304b6 0x96c05c87010c62 0x1c3bc87630592 0x9f402981dc82b3) (w 0x1b14020852d0502 0xc3c5328309074e 0x1e941f8815901b2 0xabc05187bf022e)) (q (w 0x2e438082c90212 0x1ecc00387790ec6 0x9c2020c05b04b6 0x36605180539216) (w 0x31c14682e302ad 0x1846f940c78246 0x31c06482a908c6 0x20d405881ad0b46))) (q (q (w 0x3643d282970cb2 0x2c2ff80410482 0x10600380a3001e 0xb2030c05b0b35) (w 0x1f6c0ec863f027a 0x1e5c6f280fd0c8a 0x9441408285058a 0x21403085990372)) (q (w 0x29c005801b1202 0x1c3bc87bf0e52 0x1b1405c87010ec6 0x16c0ad800f0d4a) (w 0x3abc3fa8186805b 0x1d8c25980a3005a 0xb602087dd0bea 0xe1421d8457086d))))) (q (q (q (q (w 0xfc406a8867074e 0x1c043d987bf0b96 0x1860ad86c50ec6 0x1843d2825f0059) (w 0x28c0a280b904b6 0xb602087dd0bea 0x11cc3e8853b0fb5 0xb443884c70f2e)) (q (w 0x1ecc02087dd0966 0xb602d80a304b6 0x1060bb82390d89 0x1de405c8701005a) (w 0x30bc0e2402d800e 0x2c4198846b19b6 0xba2030c0b904b6 0x186016806104b6))) (q (q (w 0x126c03087230f49 0x386437187b30fba 0x2e4016825b0e02 0xd840f3810480c3) (w 0x1a9401680070ef2 0x1c0406a86c505ca 0x17d402d80610172 0x31545b7406180c2)) (q (w 0x1ecc391849500c2 0xb412d87011c32 0x174465440618172 0x178c0e087f4810b) (w 0x118c755846b0306 0x1eca051c0610f4a 0x1c040168e1908fa 0x11341f6825b0172)))) (q (q (q (w 0x1843d2800f052e 0x1d8a030c0a3098e 0x1b8c3d982eb04b2 0xb612d802d00c2) (w 0xc32030c05b0415 0x16c18540a380b6 0x31e02d89f0814f 0x144a064c05b128d)) (q (w 0x16c4ff40d580b6 0x6e02d801a81b3 0x5a082c05b1b79 0x16c20d401780b6) (w 0x15e02d80568213 0x49a08bc05b0b31 0x16c0e5412380b6 0x2d602d80b4824f))) (q (q (w 0x1f20a2c05b0959 0x16c19a407d80b6 0x56602d830082af 0x109a04bc05b012d) (w 0x16c06d415b80b6 0x36e155801c80b7 0x98204cc0990039 0x57c13341c382be)) (q (w 0x7662a9839e8397 0x30ea018c15f0061 0x1c0d040c5818a 0x7765cc85c08343) (w 0x36a092c0070249 0x156415c40038006 0x5662e3815881b7 0x283207ec15f01f9)))))) (q (q (q (q (q (w 0x14ba105c0d10b2e 0x86e37086a3042a 0x1bc43a98e490da9 0x940c142398eee) (w 0x1a8c08b87768483 0x745ad876684b3 0x60a12dc5cb0b86 0x1d8412d8261876a)) (q (w 0x1bfa12dc47f08d6 0xb245c980810aba 0x1c13087d70eee 0x9d612d837d0036) (w 0x291c13a854b0d45 0x2efa12dc25b0036 0xd04068810d083a 0x96c2e5801c821b))) (q (q (w 0x43623f810d0bf6 0x4fa12dc26505cd 0x111400d4265821a 0xb241eb82ef0dfa) (w 0x1d7c3ba86a10f9e 0x11fc00382650b92 0x4362fd810d148e 0x3aba132c1db0eed)) (q (w 0x172400e898b09be 0x9d6024837d0b96 0x9d403382050ec5 0x6c087810d08fe) (w 0x61a102c007008e 0x262c3ba42758736 0x1d4c13a85c909de 0x11fc1be82050ef2)))) (q (q (q (w 0x8160248007021a 0x202c1ec80910141 0x114099820505ce 0x1c12048c0070092) (w 0x1c1c37f80591a4e 0x5a40b882e71016 0xb9a02cc031000e 0x1c02c80790102)) (q (w 0x1bf202cc10d08fe 0x172477187050202 0x1bc438080670b86 0x7d4080801c8267) (w 0x11fc0338cbd0b96 0x99418141718aaa 0x1c0b887530d2e 0x14bc37341718aaa))) (q (q (w 0x19c2e18e9f0ece 0x1c2aa8171093e 0x14bc352417188fe 0x5c43bc87630dc6) (w 0x20400d8d6f0266 0x43423f806b00f2 0x1d1c3bb4133800e 0x45c35041718efe)) (q (w 0x172c2e4801d1316 0x11c6b7817100ce 0xa3c1ba4171800e 0x5c409141f59142) (w 0x11fc1be801b1ade 0x1c0238059021a 0x7202cc0910266 0xf641db409184e2))))) (q (q (q (q (w 0x16602c813306fa 0x4a419383371a61 0x48c00285888247 0x60a002c47f0012) (w 0x1fd400280098ad6 0x14c00e400588fe 0x4e2029c10d08fe 0x3444358123083a)) (q (w 0xdf402c800500a6 0x60a002c5fb021a 0x17cc00240538ae2 0x1662e48182800b) (w 0x14f4086c4e500c1 0x4a62e281828247 0x4ce1ce88bb0879 0x2af20b8ca5b0305))) (q (q (w 0x67c27a80c103ca 0x11c24a85230e6e 0x118c2948dc50dd2 0xc3f1825f1496) (w 0x1da43e281870b8a 0x5dc1f482eb0f72 0x1dfc38381470d96 0x30652d87cf000e)) (q (w 0x6c099806b0369 0x1da406084e10fae 0x1c1c17587b90ac6 0x4ce40d81828183) (w 0xa0c3d585cd01b5 0x1e7409586eb092a 0x1f3c3dc8769000e 0xbac383801b0fae)))) (q (q (q (w 0x30471586aa81b7 0x1c3bf870701b6 0x6c3eb82eb0ed2 0x1da429786e88183) (w 0xd2a06dc77f042a 0x77436587e3050a 0x36e3bf80db015e 0x7a40e6836f0f39)) (q (w 0x37ec0f784950dd2 0x6c06080db0d56 0xbac3b480070fae 0xa40c140c18f72) (w 0x67e2e3818281b7 0x28a0e6cd730305 0x3cc5c241e584f6 0x1c04020836081e7))) (q (q (w 0x26a43bb40418ef2 0x8162e3818683df 0x299a132c27110a1 0x246a13ec3951636) (w 0x60a140c51108b2 0x15cc0c1428d8aea 0x5961158164852f 0x74620388b503a1)) (q (w 0x8ae22e8cc71559 0x1a04114886b06c9 0x3784230846303e6 0x8a61eb88490506) (w 0x53205dc0bb03d9 0x3bc0b3801908ca 0xaa4232810a8553 0x60a00cc01901de)))))))) (q (q (q (q (q (q (q (w 0x165c22942a99d26 0x640b542db88a2 0x17ec28d401981de 0xd1c077800b05b6) (w 0x47c47880ac85c3 0x2c003816b02ce 0x1dda056c01901de 0x1ac44f87530756)) (q (w 0xeac35142e39ade 0xb8c0c086950d36 0x4ec141801b1ade 0x25540b580ab00d6) (w 0x3bc005800705e6 0x101400cc0ad0032 0xb84077834708a6 0x131c2438166815b))) (q (q (w 0x56a170c0ef089e 0x118c2b8801b0106 0x2b6056802305c2 0xa4c34b817b0da9) (w 0x3bc056816a82b7 0x2b423f8019015b 0x2b612f81748033 0x1c491817b9016)) (q (w 0x11942da42e18032 0x64003817505ce 0x202a171c2e106c6 0xb8c01a82ef84be) (w 0x5ea01ac019000e 0xcfa00cc019000e 0x131c2528b89018a 0xb8400580cb0272)))) (q (q (q (w 0x6423280e3020e 0x33c26340c5806a 0x11940858107018a 0xd4005801901c6) (w 0x2b425285268033 0x92c1734035800e 0xd601a80071016 0xd601a80190869)) (q (w 0x26944cd84f30b09 0x2840e4803c815b 0x147c5c440c5813a 0x32e28e84c70156) (w 0x26c40f640cf9346 0x56c09d40e381be 0x1c06780e3020f 0x1d4a071c9a3098e))) (q (q (w 0x8aa085c6950302 0x176232811d00ba 0x2a402e81f910c1 0x12c433a84cd08ca) (w 0x2a202ec019000e 0x2a6003846502b6 0x132a083c007020d 0x17465440a98152)) (q (w 0x24c0a6405d8152 0x2a8c232884d1096 0x6640ca81810116 0x640038861002a) (w 0xa0c15b40938cea 0x12c407140a9909a 0x3bac0d980430152 0x10e02e8093023a))))) (q (q (q (q (w 0x59c02480bb0281 0x10c08380df1096 0x119411a4043806a 0x2ac264405d81be) (w 0x1df466a877e8127 0x1b9a054c7530daa 0x11c054817d014a 0x2142648495198e)) (q (w 0x132c0498463000e 0x312042c05d0276 0x6423089a30722 0x21403f84390996) (w 0x3a447d408580ba 0x19f410b8e6e8127 0x6640cb819510be 0x101c00d809310c2))) (q (q (w 0xef400c800718b6 0x2141ef89a307d2 0x3bd2042c043006a 0x3e0218085001e) (w 0x10e007825f04cd 0xb9c23280350195 0x1c007804302ea 0x10e2a980d4806b)) (q (w 0x2da042c5510305 0x252049c3fd09ae 0x5d204ac97b066e 0x132a052c0071246) (w 0x2941778465006a 0x3e01a800f000e 0x35201ac4d90ef9 0x3dc0bd40a58ac2)))) (q (q (q (w 0x72c37840a9800e 0x33a05bc00704be 0x132c4db80bb8bf6 0x22c05b82e708ca) (w 0x2a6003800f0152 0x132c4db80bb04cd 0x3c00381c708ca 0x311400740a98152)) (q (w 0x212c69a40b78152 0x6640ca81970302 0x2f5c4308015010e 0x64003800f0152) (w 0x17602e80a88177 0x218402e825f11e1 0x1c00780a917ae 0x2de05b80bb0032))) (q (q (w 0x30346c081f91545 0x2f5c05b889110c2 0x64003800f0152 0x1a1402e85ba8177) (w 0x224443080bb11e2 0x2f5c00c8007016e 0x60a007c00f0152 0x159c0c140018002)) (q (w 0x1760fe8cce8033 0x55a054c8df0305 0x3b8c0c140b784f6 0x1bf404287008177) (w 0x32e2d78182810b 0x422067c2950305 0x153c3eb40df858e 0xa140eb40e38fba)))))) (q (q (q (q (q (w 0x38b411182b081d3 0x6c3b381190faa 0x41e12f801c81ef 0x3da0a0c0d50ecd) (w 0x3de0a081870b86 0x1a520a6c00f0031 0x97c35a80c30696 0x6c55286d3015e)) (q (w 0x1d8444982130ed2 0x4ea0bdc0f70ea6 0x2d46cc828502a6 0x1f542e3801d0426) (w 0x5ec00d823b0eee 0x3dc1ce84e102be 0x28745c440b58306 0xfa426484cb0966))) (q (q (w 0x3dc05a825b005e 0x2bc35f40b582be 0x1dc40af85d702ee 0x39ac12f869e81ef) (w 0xb2400d81db0a7e 0x1d6c73982130f72 0x1edc06a87b10ee2 0x6a05ac183016a)) (q (w 0xa3405ac0b50ac2 0x2f4580417b83fe 0x2f61eb83d308ba 0x6a0bdc17b05d1) (w 0x7fc0bd81b39ae6 0xabc00d417b85d2 0x7263bb87d7038f 0x84a0e5c5151531)))) (q (q (q (w 0xa1427a417b82f6 0x97c0a986d90116 0x397c00d81170d36 0x1e74164879b038e) (w 0x5ec05a87570eda 0x224c1304117817a 0x7220a9c761022e 0x152a0e4c7d50b8e)) (q (w 0x75e0ed8d8d110e 0xed40eb82050ef9 0x45c00e801b0392 0x32208bc17b02a6) (w 0xf5c2018a99071e 0x8742d284d48193 0x5ee1eb81538592 0xed405e8e730305))) (q (q (w 0x45c05a87910f62 0xa4405783a2817b 0x5143bb411782be 0xf6c0a388388393) (w 0x2f4007825b022e 0x1d8a05ac15f016a 0x2d43ab87670086 0x1ffc1a881bc8087)) (q (w 0xc4405182c50586 0x1aa410f83c513da 0x1b9a05ec5530e62 0x159c05e825f01be) (w 0x13843ed85530306 0x37e2e180d6817b 0x37c3cd40bd817a 0x10e05a8043017a))))) (q (q (q (q (w 0x2f605a82950281 0x37e755890b030d 0x5062b3846b0389 0x243405a80430306) (w 0x10e05a80bd01be 0x10c05a815f0081 0x24340a680428083 0x1e433e40418082)) (q (w 0x1b1401b802b0087 0x1d4a015c1f7005a 0x104278877904ea 0x8ec00d4041816a) (w 0x1d8c3d987d109c2 0x2f602080b50f2e 0x42416482130f39 0x30c0728b8081bf))) (q (q (w 0x85c07f84f7065e 0x2d42f180bd0036 0x3fe449876106de 0x3a941de86530dc1) (w 0x29146ab842d058e 0x85c03a83390faa 0x2f4270801b0476 0x3fc05a80410bc6)) (q (w 0x3fc06f875681ff 0x178c0c18041017a 0x53c00d40df816a 0x37c3c8875b0f62) (w 0x2f605a85e3017a 0x20aa06fc1c101a1 0x6d400d4017802e 0x1f440dc80ff80d6)))) (q (q (q (w 0x53627087631cfa 0x119400d80c31055 0x1f8a0a7c89301a2 0x42416481bd8426) (w 0x6c1c3808a8383 0x171c00e80d108ca 0x2d40a6814f0382 0x21aa045c0bd0082)) (q (w 0x76c22e813917a6 0x2da426787b10036 0x1d6c73980d10682 0x2f405a86250116) (w 0x60c10980e28117 0x10405a80cf038e 0x137425e40bd8116 0x22c06540cf89b6))) (q (q (w 0x1dda045c0b5017a 0x1dc427083190476 0x22c020876d0ea6 0x6d403581b8817b) (w 0x32e18c84e10eee 0xe6c06582050039 0x1df43a987710082 0x2f405a808b0ef2)) (q (w 0x3c846d180348117 0xbc007803b0b8e 0x178c0c1817902be 0x2f60458041016a) (w 0xdc03587bd0035 0x3c8444980350faa 0x5e4007803b0b8e 0x5dc020802f0056))))))) (q (q (q (q (w 0x57c05a808b017a 0x1dda015c0b502fe 0x1df43bc85c700b6 0x22c007803b0056) (w 0xb242b4402b816a 0xde04b8762806b 0xaa020c5670571 0x13c4236405b8be6)) (q (w 0x2f6c075818a8117 0x4ba04bca63000a 0x2bac2ee40b5841e 0x2fd205ec56708d6) (w 0x1f6c00d8e2d00ea 0x60c2e18575017a 0x11fc04581b30056 0xf5c247408b8056))) (q (q (w 0x16e02d808b0056 0x22c02d814102fd 0x5d2015c02b08fe 0x15a02dc0e71742) (w 0x31cc06a408b8ae2 0xd7c0c140bd8ece 0x14a065c02b0ae2 0x15c416b40e38056)) (q (w 0x1b7c05786c081d7 0x11541eb80d8825f 0x1344134809b12c6 0xf5c4b182ed13fa) (w 0x15c4071809b04d2 0x15c40b880cb0056 0x1fd407140d98056 0x36601580d9029b)))) (q (q (q (w 0x26a0a7c50104ed 0x32c05e80e302f6 0xac0a680d90056 0x32e668877e817b) (w 0xac05e890501c5 0x36601582a8817b 0x4643db81290f5d 0x46605e81bc81c7)) (q (w 0x61a094c0bd0425 0x46409487cf0b8a 0x11fa08cc0d90056 0x22dc5c9414d817a) (w 0x1b6164806c82e3 0xbe423281cf0275 0xb2407c8d988277 0x2ac09d88150a72))) (q (w 0x3fc0b840f9873a 0x1ebc1eb892f066e 0x3fc084881481ff 0x1b42e280f910ee) (w 0x38c16485ff1062 0x46401580d90306 0x6d817a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,475416732267642267833681264672),(1,623991301078203773053731037216),(2,14698537099),(3,193),(4,126458199433326),(6,16711803015),(7,1761313),(8,136901748523174),(9,69521277890198556306432026),(10,657604719695413264),(11,1260141844908110768586657427651387513639288864),(12,136353804083310),(13,46),(14,14362820694),(18,1035945572643561502),(20,623991301078203788449511563296),(21,1117019714067316767),(22,16107331696),(23,864778000343646241),(24,113809922727967),(25,475416732267682800230327386141),(26,4611978784841981616160),(27,1080966173069623343),(28,1139532212229529633),(29,14362001441),(32,9150548936441029574703),(33,72543186786529536023511152),(35,1135012671697158205),(37,9335047902377999753249),(38,86869741027358),(39,41875550215046829084383438115522863136),(40,936862535705043083),(41,136354877825134),(42,113262583529519),(43,15436726390),(44,7718420583),(45,8117499743118789156897),(46,41209272866421324363193590893414432793),(47,1139542659737821329),(48,495422350444249102),(49,6107553827),(50,114363102060679),(51,64878769872943),(52,9150287701274698194977),(54,5030577388549589882679405138149407),(62,7919493167),(66,1080990365010280478),(68,623996741096390193199423291424),(69,136354878570611),(70,11946737721),(71,117661637238919),(72,117660227362926),(73,9187514494833447551090),(74,118761685901513),(75,1040455773435125967),(76,963874235381686358),(77,15436726383),(79,113807373164591),(81,35737886392352),(82,66528171647023),(83,35738154827808),(84,113260301828126),(85,995415378846400626),(86,5030609575595738353744705506926706),(87,16174522521),(88,118210050850963),(90,797172872132165661),(91,833228057833078831),(92,131952066846832),(93,963857189394300958),(94,9150449853950691901471),(95,7084387480707046834209),(96,9298244507118278246514),(97,9150422813657874776121),(98,62871522002217068389302406),(99,544971293066723360),(100,596752993030566115558189105184),(101,105561438502976),(103,62129789771824),(104,127008090284239),(105,6862900424637438738446),(106,8121114734),(107,16107815030),(109,623991301078203788449511489568),(111,9150666051479267893455),(112,1121523315238363340),(115,13892821145),(116,544971292999393305),(117,136355549855859),(121,118211392684167),(122,1121528813870309583),(123,8892312533805926981663),(125,1121528813869965426),(126,594273485620890988481180155935),(128,136904701567183),(129,9150125543098864492570),(130,508942495779258400),(131,102265118662742),(132,62126769537056),(133,7084387473003888517145),(134,35969601890166022993207310),(139,8892258490609593229343),(141,1080990362124550254),(145,294663885563072229661584252942),(146,1116980128561315974),(147,41874900984793662651725312673146478624),(148,9335169499570219778079),(149,1135026961186938955),(151,1085493960878817304),(153,136354878636142),(155,132506655105243),(156,14228791503),(158,136903963369553),(159,15436734582),(160,9150666051477992038515),(161,9187564043223227007144),(162,7919722543),(163,132505043935377),(164,19940712121438404135620792215157440546),(165,121510464970909),(166,9150571454443930517535),(167,1049458018310078580),(168,75264118768700493536960559),(169,596749967690404270427043487776),(170,1139537713814962383),(171,508942496047759407),(172,72845455022299458979495961),(173,7084252369418885275673),(174,58034195239113588367425595),(176,8855364983772758269967),(177,16980517079),(178,1085494517749325969),(183,623997044324473768516387455091),(184,623996742093014351363391946894),(186,864778000075456545),(191,1966198),(193,966766),(194,1121517267924451473),(195,7919747131),(196,563014831788744783),(197,91819019944070),(198,94018043199622),(199,98416089710726),(200,124804368777350),(201,616566683267725524062543413363),(202,92918531571846),(203,95117554827398),(204,99515601338502),(205,3947959048583220944913),(207,8121073751),(208,87421711687744),(210,16175030425),(211,72845455256518530608226440),(212,1121528813870030962),(213,7895918111459421577231),(216,113807171895399),(217,1687663),(218,282282671486287045049010348046),(220,127008023109774),(221,65894353303307921782210586),(225,981886983817388059),(226,74962256293718162583183475),(228,105561035636783),(229,995415378376646854),(230,13825392687),(232,16980304017),(234,43525941669562376266309664),(236,508966136822898705),(238,16712081565),(239,10994750418568285085706),(240,569518312498392242719450267763),(241,38219726835336763110071001809206763552),(242,101709188038688),(243,8855301948774091194429),(244,9298140911678505844881),(247,864793387331870763),(248,74958013042607424585293853),(249,1085495068377948360),(250,1121523864994111669),(253,1121528813870252205),(254,9150296712868308394014),(255,16980517071),(256,75264524642104469267742834),(257,9187518998432672448654),(259,1121528813870244013),(260,4058499894839557218318),(261,69823509831548701609443443),(262,981871590654828571),(264,1040450825363849240),(265,2072690),(269,5756032727622200287279),(272,131949717766256),(275,136905372475561),(276,132505581248705),(278,16712081627),(280,8855301943825617993862),(282,118761685434513),(283,121509457936414),(284,58035302241952127666061359),(287,16711393425),(288,1035945572643487774),(289,1121528812997615730),(290,12013690994),(291,76171514199764863985188979),(292,121509995208846),(294,1040449722094076038),(295,7919689775),(297,76171182054767302957826112),(298,8855364976076176875535),(299,9298244508217119465614),(300,7084198300928952360992),(301,8892195421527541555231),(302,623997044287575753677247668339),(303,14429692049),(305,76171514199764863649734771),(306,7895864064968580030574),(311,75264524637602518908133576),(312,7718420567),(318,9187577559523090161840),(319,47755484726080267958337550),(320,76171514199764861501964403),(321,16175038679),(323,7969475375035735818254),(324,360331405596942367),(325,118211392725106),(329,702645114417717281),(330,131953878491194),(331,1035941171711295566),(334,14765686929),(336,131956832059510),(337,33249481911539516882378766),(338,16980312221),(339,981902930159394931),(342,136903090446481),(345,927784408151613483),(346,75263270087835182223073313),(349,9187564043226314358960),(350,131955220725807),(357,16712106137),(358,7600923335263932358715),(359,563008783400787997),(363,16108011638),(364,680108420825276498),(365,8043748798918967836787),(366,72542411870119763772825617),(367,8486466158589753491595),(370,16979796113),(371,864778000343892001),(372,138553096355955),(373,1532018),(380,8892366592403075424370),(381,76171181775474298347446304),(382,292766964349403167),(383,828749753147801714),(385,4058499894839557218321),(386,1121528812863619241),(387,842260551895662620),(392,4169256927623446257681),(393,16711803081),(394,968376734893260864),(402,282280555275775397087943393298),(408,126458267132051),(409,9335174030111239102680),(412,508942496047685664),(413,644073574545883183),(414,1049460223642288242),(417,594281042329920592506843742322),(418,8486475169637500330190),(421,292764765258981393),(425,355825057190502431),(426,126456387780755),(427,8560329705974331482318),(430,833231356367863840),(436,128103306305670),(438,914293952449568855),(443,132505983885488),(444,4169459600053045157905),(445,508942495175229478),(448,7969961796231957798986),(452,9187559539076192968818),(453,15436341395),(454,539789010548616072404778049552),(457,13892501614),(458,1121528813870227632),(464,9187514494833112236232),(466,495439944778072078),(469,3947959048583220944910),(471,4169459615997977174063),(484,594269252609549336162911911983),(494,136902151200949),(496,132505379938449),(499,8892308042858536435910),(503,1040432679663919247),(506,12349333639),(508,69521204589668203077296282),(510,118211795902578),(511,968387733029568659),(513,132505044336838),(516,118211661160562),(517,3651259630811455218102576257654844),(522,72543150100214118355427370),(523,118761685377159),(524,900806797161537566),(537,5534315989077953085466),(540,113813010768017),(542,13960339598),(546,4390617856507155570705),(549,13960282269),(557,936862532618076299),(565,1859699),(570,9298280537015010918515),(572,126458267287699),(573,50583642456138),(575,1794162),(577,534855082268674795970828558365),(582,124808731189362),(584,981898531508961418),(587,1117019164310880320),(590,16443531378),(591,1116998268422570048),(592,139104933027954),(593,545000433077911608),(595,545000433883349080),(596,9335174030110903435477),(602,134704335839346),(604,68726725247036),(605,8855121781696299016225),(607,113810125037703),(608,74962256293718157952106630),(609,864756003936624687),(617,136355079839911),(619,136905641074802),(628,7919747119),(629,292766965087731744),(631,963875881360449600),(632,1116998268691046464),(635,292764765326147615),(641,8043753311868605218931),(643,1121528813870293106),(644,563013731203112989),(645,76171181937670412097519674),(652,76171514199764863985320051),(653,1040433779175383155),(654,14497210525),(655,981902930294153331),(656,118761685409906),(658,9187460451637516640371),(661,132505044328562),(663,292766414593564689),(664,102816350814342),(665,8486340025910255804531),(667,544757698065646726459652522136),(670,508963937866612783),(673,623997044287575753677314777203),(675,292766964886405167),(676,37782879880570133077647386),(683,292764765259038737),(690,292764765259030545),(691,136353804116083),(692,292766964349526048),(693,126458199466099),(694,963856090151149596),(695,1117019164310954048),(696,136354877857907),(697,1035941171979771982),(698,1117005965272440910),(699,132506721984685),(701,481935193277063182),(702,508963937799495697),(703,72543592907666668718784627),(705,981883686357368922),(708,8486452635692417728627),(712,1135041810433212531),(714,9298280537012527595635),(718,8855279415932480438384),(719,986407080079573106),(720,91270136619122),(721,1040453024387145843),(725,569518312498405754068289568883),(735,9150566931048664883227),(736,16712081628),(749,4612194984014454988817),(773,9335174030106943537182),(774,8854941590977664901134),(787,932332544376094855),(789,14497161361),(792,8855419042361449373723),(800,6862891440529069260833),(807,11031603344631304355874),(823,9298280541962813178057),(825,1035908187906162790),(830,1080944184179867760),(836,80273610948714),(856,684627416971264024),(871,4612167936026263920666),(900,562999986703556637),(903,837749804301860922),(905,596749967690273638549723504672),(907,927821796849270862),(917,4612194984014522097711),(921,4612231017210325770269),(923,1135006073687965820),(1012,131956832059503),(1013,131956831281254),(1014,14832836817),(1017,136903694032953),(1018,16108011631),(1022,9187564042676088807631),(1024,8486484160886587252763),(1029,864778000343957537),(1031,132505983975581),(1034,1117024664419229808),(1035,8043483061248158343201),(1037,136354878636151),(1038,113810125045905),(1041,623996737628375285744263356448),(1044,118208171557006),(1045,508942495779250208),(1046,74961887021007882399752251),(1050,126455783800966),(1052,9150566962940408881304),(1058,1040449725315334286),(1060,16175005903),(1063,10671571097),(1064,963850593868234838),(1069,16711885004),(1071,1134987379708313724),(1076,16980312271),(1080,16980238489),(1081,16980353224),(1082,9150427321111833264248),(1087,7342299581281179262993),(1090,82473171107974),(1091,1135043459901522039),(1096,113812004135051),(1097,1117010367815278650),(1098,1117010365936230430),(1099,102815008759955),(1101,58034306095244258306424890),(1104,136904768397462),(1106,842260551895662682),(1110,1085495067438088337),(1113,16980582545),(1119,475412501027287136226008105008),(1127,7674777888648294695046),(1128,954877484105007302),(1133,1035941174596984862),(1137,8486340029205837258813),(1141,927847083804196911),(1148,4058499894839288782862),(1150,126455112851590),(1154,126456723005504),(1157,1966191),(1160,1040445877024710791),(1166,864792845160382608),(1171,833228057832972320),(1174,7084391984856363483200),(1182,563012083009683516),(1188,1116998273120706712),(1194,113810125013127),(1196,594267438040160716415503294478),(1198,14161477779),(1199,1135039611141693582),(1201,132505916866767),(1207,1080943079768596527),(1209,927828394320977935),(1217,563012083009585200),(1226,6161707942969434431502),(1229,12349333651),(1231,4058639516323945988113),(1232,16174973137),(1233,14564384972),(1237,87421510361227),(1241,14832853192),(1244,136353804820632),(1250,963853891262038105),(1253,1802441),(1259,72846267115957694573904048),(1261,4612194984015260295197),(1271,136903627784342),(1275,120407194738827),(1276,1121528813870252208),(1280,562999986166915101),(1281,1135039612819579088),(1286,1040449725517127830),(1287,7674777888648898789520),(1288,114363102093451),(1293,132506655146153),(1296,126455716831366),(1299,932332544376094859),(1302,562999985160208413),(1305,118761685926023),(1308,1121528813870399686),(1311,4612167953620597694493),(1312,8486466158589753508040),(1314,562985691509030944),(1316,9187577558973267239112),(1317,136903963369680),(1324,13490135185),(1325,138553901154415),(1327,136904701657257),(1334,12953452605),(1335,9298280541962477576307),(1347,1745104),(1349,1121528814205984976),(1356,981899081869263046),(1360,136903627235463),(1362,4612167953620597465117),(1363,9298280541963484373200),(1364,1139547611097522381),(1365,9298280541962209190092),(1366,66498742214450520209424524),(1367,1044962122311327951),(1370,990879339733221515),(1373,13758603409),(1378,127008023134343),(1389,13892837511),(1397,1085494518957662409),(1404,833234654902837280),(1408,16175038676),(1412,138554640228553),(1415,1121523863517593781),(1421,136903762043084),(1422,127008090284167),(1426,10671562894),(1427,8486479672687237652682),(1428,139104932921525),(1429,75264192600716640591208649),(1434,136903627743435),(1436,9335174029561080512725),(1439,1121528814004134022),(1446,1135039612819472587),(1461,136905574113449),(1464,98967590600871),(1465,4243161012903637934105),(1467,119861331747017),(1469,10671571091),(1471,517963990832963654),(1476,14832697501),(1477,118761216082077),(1480,4611978784841914384401),(1481,132505044336782),(1487,2039961),(1496,66498447057536491931697290),(1510,101166211129482),(1515,118210050646163),(1517,1040455773166624934),(1536,1121528813870096557),(1537,1121528813870399654),(1542,102815008792726),(1545,8855274911783164182555),(1551,7600923336362504347663),(1558,968361340858089606),(1559,75264155684704447117074579),(1560,968361340858146959),(1567,968383331963191431),(1573,138553096478876),(1581,14228791441),(1585,932325396946477086),(1586,8892141388778314014750),(1588,563013731270271005),(1590,136905372663977),(1592,131957033476281),(1593,126456320352314),(1597,569519219266552935536223912070),(1603,14497251528),(1605,1080981022584717456),(1609,8597218685024632193230),(1625,87421443252359),(1630,4058576456583313965070),(1635,121510599254173),(1653,10671595667),(1655,4612194984014454849553),(1663,9150566931049000927325),(1668,4612194984015327404061),(1680,136903225057464),(1687,16711868624),(1689,4612231017210392879133),(1691,98967590600810),(1693,32989308600346),(1694,15435948079),(1698,101164868780166),(1700,4058499894839288782865),(1703,1035926881885814886),(1714,355810761995763743),(1719,1080969473349263407),(1721,13825335343),(1730,87421711687819),(1737,1121530463808970936),(1740,562985691509096480),(1748,126457662529583),(1755,14497251473),(1759,120960776306895),(1764,14765203601),(1768,4612194960923368480800),(1778,131955220668463),(1779,136903090479249),(1783,136904030412957),(1784,16711803037),(1785,16711811229),(1788,9335174032310597722319),(1789,16175038609),(1793,7600923328665922953231),(1802,562985691508981786),(1809,1121528813870317752),(1813,3947895998188370518033),(1822,1117019162029252638),(1827,1116994970222714923),(1832,1080966172666880043),(1835,7600896314764337471503),(1837,126451824091242),(1839,1117010369157455950),(1845,355820107844632593),(1849,1117012568717582426),(1850,1117010365802012700),(1852,1135039061318017102),(1854,1117024663345487984),(1864,72846304009446391815987376),(1865,1117019163908300858),(1871,1116971880411979792),(1877,1117024656970113136),(1879,1080990362393010288),(1905,963857189662777374),(1909,113810125070475),(1910,1080990368768385136),(1911,1035945572509343772),(1912,1040432679663845514),(1913,10671497351),(1914,118208171491473),(1915,8523364149783822516363),(1921,14698143891),(1936,1117010364996706320),(1937,14429913247),(1940,4612194984014454841361),(1947,1117010369292337304),(1951,8043618171438351753274)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574522 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3661eb895f02e1 0x534015806d0265 0x1b40158c7280db 0x1b40948a5a81c7) (w 0x157c0f140f98056 0x38c07c801b0c4a 0x11fc0af802b00da 0x24140c3406d817a)) (q (w 0xac036856f0ea6 0x2f6007813280db 0x1faa071c06d0056 0x3e60bb8173025e) (w 0x3fe0af814704b5 0x3e408cc55f0035 0x1b6036802b01c6 0x1b43ba811901c5))) (q (q (w 0x25cc030402b8056 0x594594814280c3 0x12a2036c51103f6 0x1b41f0835708be) (w 0xc14100406d8a22 0x85c091803681c7 0xde3b1815f1cae 0x3e612384670a31)) (q (w 0x9f458d85910899 0x9ec1404119872a 0x4a65228d99041e 0x29ba097c4671655) (w 0x11ac036413388ce 0x131c31589b280db 0x14242c08a2c8277 0x57e05584c6829b)))) (q (q (q (w 0x1e743ca82cf0db1 0x2ac14141658f22 0xfaa0b9c01d02e3 0x1d820bbc4c91396) (w 0xec45934179828a 0x212426481cb0492 0x60a0bdc3d70452 0xa7c587418791b6)) (q (w 0x89c28885770286 0x5960b28756837b 0x15f410c80730219 0xa0c663880e821b) (w 0x8b462582368383 0x13120e3c1dd0b82 0xf5c3fe826f0cde 0x73e0c884c08397))) (q (q (w 0x48a01dc00f0075 0xe401741d780e6 0x202a01cc2a5098e 0x11cc42d81751576) (w 0x9c401d40398072 0x16e6f7805a83c7 0x2fa0f6c4731091 0x52205fc00700b6)) (q (w 0xa8a0fbc53905a6 0x267c0ec8073078a 0x7e63eb86ab03b3 0x80635581810d95) (w 0x816362817d0dc5 0xac10cc1450dfd 0x5143ea421d800e 0x42e08586b4828b))))) (q (q (q (q (w 0x87e35181810d85 0x6460c8818b1805 0x38607083270405 0xa543b480010eb5) (w 0x38f40424001800e 0x12e2042c0070056 0x2a9c58042038936 0x10f2111c5070426)) (q (w 0x1c0f7422787ae 0x1fd4003849683df 0x47441684ea8453 0xa2c0788c2d144e) (w 0x2054749881b042e 0x8a4075808505ae 0x2160428adb0036 0x21604287f50179))) (q (q (w 0x155c0ac81070d1d 0x1c1405781fd0d5e 0x2f6003802b0de2 0x1abc10a81470d1d) (w 0x1b3416380e9014e 0x1c1400d83d7017a 0x1c01586f10dde 0x38f404f86fc814f)) (q (w 0x27e003802b0036 0x33ac00e81590d61 0x36205ec0af0382 0x84c1458c2d0102) (w 0x21409f85711036 0x206c09f4085813e 0x27c042808301e6 0x233c0328342810b)))) (q (q (q (w 0x268c63183cb141e 0xd04068828b0372 0x1c140c185c3112a 0x6c05386ff0ab6) (w 0x196003802b010a 0x3c44a82190035 0x196003802b00ca 0x3bdc42280831109)) (q (w 0x31a04fc0f10516 0x11c00387530186 0x140d285f3017a 0xf5c03280850a36) (w 0xba2053c0070ea6 0x29e0bf80a703fe 0x2f600d80070391 0x258c0a98455024d))) (q (q (w 0x158c0d285f3026e 0x29c05e808507ae 0xa1406440a782fe 0x1ec2061c3410422) (w 0xcbc0c1855b16fe 0x7423b832b1532 0x55422a8b770186 0x2f405382e910e2)) (q (w 0x21400d817f07ae 0xdac21c81d4814f 0x1ec437087d71402 0x5e426181830ab6) (w 0xf5c23f8b090896 0x1c053821302fe 0x51403280850036 0x27c00e40a78036)))))) (q (q (q (q (q (w 0x19404285c30b8e 0x27c04440bd814e 0x1f6c0a082170426 0x3a4405a86e68113) (w 0x159c57580970896 0x1c4a05ac3d708d6 0x221c22582c919fe 0x84c04f847f0a56)) (q (w 0x1df404483d7016a 0x1c05380bd0ece 0x22603280850036 0x2b6c6758eeb039d) (w 0x242c0cf803a814f 0x2c9436440b58112 0x1b9c034817d00fe 0x1c05380b50efa))) (q (q (w 0x1a6042808900ca 0x49426982e90b41 0x20446881f31366 0x89c58484c9150e) (w 0x1a41eb884903fe 0x196042806515b6 0x1a634b8de70da9 0x1fd400381b10ee9)) (q (w 0x1a603780688103 0x2fc037c05b0569 0x1d7c2e48066810b 0x5a044c01b0ec6) (w 0x1eec27582c3058a 0x172410b81db0e42 0x242c0bf8eaf1cb6 0x5e04080890036)))) (q (q (q (w 0x1f7202cc0590df9 0x374402640819c2a 0x9440fb404d8e02 0x5c08080908113) (w 0x11fc00bc90b00ca 0x52c02384b88123 0x118c1c48dbf092a 0x1dfc0bf85390052)) (q (w 0x84c00387790eee 0x29e0488065002e 0x52c05ac0470671 0x1c23183891b7e) (w 0x242c06d801b00ca 0x29c04880170426 0x39443188080817b 0x24405380bd0ec6))) (q (q (w 0x20600b82130036 0x40400e82130001 0x5c040847f00ca 0x6d401980688003) (w 0x1ddc3bf817f0ee2 0x1384109801b000e 0x11fc0328101003a 0x1a600080170102)) (q (w 0x38ac0238de70d55 0x6c00387d709d6 0x5c1098a4500ca 0x6c03482170002) (w 0x25bc6f386e28123 0x1ecc3ee8a450066 0x403480910306 0x204080801d08fe))))) (q (q (q (q (w 0x19400380170426 0x132000c01b1216 0x437786f1002e 0x78a000c01b000e) (w 0x16c01840339216 0xc60008065000e 0x4018806f0de1 0xeda000c065000e)) (q (w 0x2e44350403180d6 0x37e430d404d8f9e 0x2dc42a281fb1802 0x7cc2358c0314be) (w 0x21a459485f316ee 0x5e400d40698a22 0xff4135844c80df 0x2c6c26b85ed0126))) (q (q (w 0x14412c40819556 0xf6c12b40918d12 0x2d340188cbc8127 0x14441ca83cd041e) (w 0x29e09487068063 0x4cc0a68b8b0dbd 0x172403740bd88c6 0x2f43e740bf8ebe)) (q (w 0x4fc2e4856b0f5e 0x8b41eb81ff017e 0x170205ec0650002 0x1a628880691406) (w 0x41eb8065017a 0x1442228694817b 0x2545c5870f008e 0xa4231828b0102)))) (q (q (q (w 0x34003875300de 0x84c03281cb07ae 0x146000801b017a 0x2e4c107833b0121) (w 0x2e2c59a8377008e 0xa2c5258081012a 0x1440c1800308c6 0x1c1098d3d0396)) (q (w 0xf5c032801b001a 0x2daa028c0bd0002 0x1be0a18a1b093a 0x2f402882070352) (w 0x8da028c00100ca 0x2462318a4b012a 0x6c37e8025049d 0x41eb80510122))) (q (q (w 0x76c018409180ca 0x182c37f854d0ab6 0x1bc404882071516 0x1c1eb80510dde) (w 0x214000801b00ca 0x2832000c065000e 0x30bc4ae403181e2 0xc604f803108d6)) (q (w 0x30b404083cd08b5 0x14600680f10516 0x118c07885890899 0x3416b80818ad6) (w 0x2922042c00100ca 0x2544f78835096a 0x246006846301e2 0x24400e804f0305))))))) (q (q (q (q (q (q (w 0x1c3fa80850426 0x13e00080650036 0x1940068081027d 0x179c5e640818002) (w 0x275c5a689631442 0x14452082df18f6 0x34109847f0a56 0x402783d70102)) (q (w 0x11c101404f80ca 0x1dc46f885390daa 0x1c3bc877f0eee 0x3cfc285405180ca) (w 0x84c00387691be2 0x206032801708fe 0x11c23f810900a1 0x19400b82131be2))) (q (q (w 0x10e44b74085800e 0x1b8c5008a4506d6 0x37c404287dd0f66 0x84c23f80510036) (w 0x20403280170002 0x13c1eb8068802f 0x300a034c01700ca 0x8bc6c981bf093a)) (q (w 0x38c0f98dfb123a 0x144410389f900d2 0x13c189801707ae 0xa4a00bc065000e) (w 0x13e6f881e9173e 0x142019c033002d 0x146019821308fe 0x84c028847f009d)))) (q (q (q (w 0x5c03280010066 0x11bc5538c7a8067 0x7fc11688490b82 0x3c56d803307ae) (w 0x60328001002e 0x17ba00bc517025d 0x1fcc29e403395f2 0xacc3ab404f9056)) (q (w 0xb3427540518002 0x19600080070eae 0x1f72034ceab0305 0x43c2194035806a) (w 0x21600082a08103 0x6846b78e030755 0x43b6875302ba 0x97c3504091800e))) (q (q (w 0x53416486df0622 0x213c1958536812b 0x4840bb89cb0992 0x2ac0c2409f894a) (w 0x296420c40bd8712 0x1bc40338700817f 0x6c003802b0ae2 0x13e1de804e8187)) (q (w 0x5442318a4b042e 0x1724757856b0eea 0x6c00380c3010a 0x1c0158e3c8187) (w 0x1a541e28036818f 0x1d8c37787570ebe 0xde00d80010fd2 0x1a5a061c0c308fd))))) (q (q (q (q (w 0x173400e80bd021a 0x1de43b687750b92 0x6c00087e9000e 0x32604280c70186) (w 0x140c649835b03c1 0x1f3c13d8b390bde 0x85c23180950146 0x3abc2b5875f0f5e)) (q (w 0x25600d80010b92 0xdc2e680bd0039 0x31c06180010ebe 0xbf201bc0c9010a) (w 0x3bb47778217058e 0x6c00080bd047e 0x31c0648095006e 0x132051c0c3010a))) (q (q (w 0x2ac09e82130246 0x32404a80370fd2 0x35bc0618085018e 0x6c0518973000e) (w 0x84c001404d8002 0x13410980348007 0x31c0648095006e 0x28c6b780c3010a)) (q (w 0xdc00180070036 0x21406380c3012a 0x25cc09140038192 0x85c05580bd027a) (w 0x1bf438080250b92 0x21406380c90006 0x6c00087e90186 0x27dc77981248007)))) (q (q (q (w 0x79479140259e06 0x205410b80031036 0x214003856f0036 0x1dd44718338806b) (w 0x3bd400e8eed0b9a 0x6c003823f0716 0xde01a80850006 0x1d7c34a83c503ad)) (q (w 0x57a026c0010eae 0x7423180f10b3e 0x25600085c90b9a 0x13403983ab0f8d) (w 0x1fa400d80071ade 0x2543c980370d42 0x40018085006a 0x21401a80950f92))) (q (q (w 0x406b40038006 0x940ae8770806b 0xfbc59240378342 0xde434a404d909e) (w 0x1d82051c0010eae 0x151a05ec69503b2 0x97c0fe86cd058e 0x25cc1d540c3817e)) (q (w 0x1bd410b86ff0186 0x225438086ef0de2 0x1c01580350002 0x2443bb40c38036) (w 0x13c423f80918ee2 0xd400d80c3000e 0x170c4118766818f 0x391c7358e9e8193)))))) (q (q (q (q (q (w 0x15d42b380c903a2 0x114a064c0010b86 0x9142908409015a 0xdbc05180ad9dea) (w 0x11fc078875b0ec2 0x189400087571126 0x2b607880ac8147 0xb04163805f1ce9)) (q (w 0x2b46e88339110e 0x30c06380c90146 0x17e00180350036 0x35e370852f0d45) (w 0xce4163819b0d19 0x35e10b806501ae 0x31c413c848d09f5 0x105c0118021158a))) (q (q (w 0x33ac0b5824d1e46 0x8600180f101ae 0x171c03983ab0fa9 0x7472f8f2101af) (w 0x324051805f0042 0xc00080c7042e 0xe061801b006a 0x3bd46b7825512b1)) (q (w 0xc3bc802d1cfa 0x4003801b0186 0x32a001c0350c4a 0x4443bb82870d9e) (w 0x1bc43b68c1f0daa 0x118c00080070ea6 0x8611f85cb003a 0x8fc00385f30169)))) (q (q (q (w 0xa1a02fc01b0006 0x395c3ad87610386 0xa1a051c0010dde 0x1b3437086dd00ea) (w 0x28c1068339058e 0x8410b805f00ca 0x74231801b047e 0x8600180350b96)) (q (w 0x118c6978193098d 0x172c00e802100bf 0x8600180350002 0x11c19c80070471) (w 0x6c01080070426 0x1c109804680cb 0xc11f80648147 0x1bc40f780fc80cb))) (q (q (w 0x1a6a063c001000e 0x14600080510606 0x84c0fc40bd817a 0x189402880bd148a) (w 0x35bc4b980c701a6 0x1894000800700ca 0x8600d8021006a 0x8fc60981e71a75)) (q (w 0x39443b18003000e 0x394420a801b0042 0x4010801b000e 0x8407882348043) (w 0xd42e5801d08c6 0x172c00e805f0006 0x14600180350002 0x11a423789b30539))))) (q (q (q (q (w 0x9ec082405f8276 0x94c26b82170bda 0x6c00382131b6e 0x144001805f047e) (w 0x21cc19c825280cb 0x11a4237829d0146 0x8fc00d805f00ca 0x1960288003000e)) (q (w 0x1a5c3bb8f290efd 0x28e00080070eda 0x37ca05ec05108fd 0x28c0038d6f009e) (w 0xc028801b0426 0x84c05180b500ca 0x194028801b000e 0x1960038090809f))) (q (q (w 0x14dc08e892705fd 0x84c05a8b890896 0x11a4237847300ca 0x14405e801b009e) (w 0x13e0108003000e 0x172c3e88a3f0441 0x3bd437187b3003a 0xc01a823f00be)) (q (w 0x43cb802d0ec6 0x1de2001c021009e 0x43cb800705ba 0x6c02780030d4a) (w 0x3c40d80848007 0x361409240218006 0x37940f1402d99d6 0xd600180010036)))) (q (q (q (w 0x9ec129804702ad 0xb4003804d05ca 0x8400d80251de6 0xdc3b6404d8186) (w 0xde00080070ea6 0x221c2df8cff0205 0x84c0c185c71cbe 0x13401b8641102e)) (q (w 0x9400d8de5006a 0x3c0008ef3005a 0xde00180c30076 0x397c4438cef0fa9) (w 0x84c0c185c71e42 0x2c9402480870a36 0x379401d800f109e 0x8400d8d6f0002))) (q (q (w 0x1c01b80030186 0x56c04f80648043 0xc00080070d6e 0x3c840c086c8809b) (w 0xd402681830b8e 0xdc00d8de50042 0xec00780010186 0x5f436240218006)) (q (w 0xb403b86e3164a 0xde05c8ef30cfa 0x6c12a8d6f0c19 0x1de43b18701006e) (w 0x4003802b0042 0x10ac6db40218006 0x202c23982cb1b92 0x34846434037847e)))))))) (q (q (q (q (q (q (q (w 0x37cc239829b1916 0x400382e702ea 0x1c01b80030042 0x351201bc0030042) (w 0x213c592899b0092 0x8143bc40498536 0x11a462d809c809f 0x1462f585ed06d2)) (q (w 0x128462d8c4b0189 0x26ac022805109ae 0x17c4cd8d4500ee 0x1167798049047e) (w 0x78c02280b704a5 0x6c6f288b3008e 0x17c11f8049009e 0xdc00080071de6))) (q (q (w 0x3512022c0030042 0xe5c556811d07ea 0x2e7c69083eb1712 0x1266f98c8b19d6) (w 0x42a027c4bb0ef1 0x260c39b4051800e 0x80202fc1970426 0x19655a84b31306)) (q (w 0x17c076833b02d5 0x35bc026821f00ca 0xa3c06680350036 0xef464580490532) (w 0x13c0008ceb1be6 0xdc5cf8051000e 0xd600180450042 0xde149815b0d6d)))) (q (q (q (w 0x840228b9f006a 0x61a001c003000e 0x70444a40218002 0x1bd400d85610306) (w 0x1c01580030002 0x34ec23f820c806b 0x8742e186ff03b6 0x1bc436682c70e0a)) (q (w 0x6c003802b0dde 0x2ac17c402b806a 0x11fc014403588fe 0xac11680028053) (w 0x1260008056808b 0x1a8403882870f8d 0x1f3a026c463047e 0x13436f814d02c6))) (q (q (w 0x1d7c02287af1002 0xac00085730b92 0x118c01a80030092 0xd601580030002) (w 0xd42b582130051 0x172401040298092 0xcf401940218dfa 0x8410982f90e0e)) (q (w 0x1bbc001800108c6 0xac01480070de2 0x446d82408043 0x50a010c0290042) (w 0x216c63683330a8a 0xa62888b291552 0xfa4224887f0d2d 0x118c5258263077a))))) (q (q (q (q (w 0x1db4001802901f2 0x6c003800111d6 0x13a2019c02b0042 0x1c475803309de) (w 0x1a6a019c01b0002 0x112419785650512 0x98c1de83e904f6 0x3e42318a4b1c46)) (q (w 0x84014801b0002 0xce01980030056 0xcc01ac46b02dd 0x8401580010052) (w 0x268411140338006 0xcc01580030a0e 0x85413f40338042 0xc036868f12e6))) (q (q (w 0x1bd400386f10dde 0xc00d80a70002 0x1bc4377802b0042 0x27e2022c033000e) (w 0x39ac3478c6507d2 0x1bfc0d4801b03b6 0x1bbc37886f5008a 0x400380210066)) (q (w 0x78c010c02b0006 0xce000801b1b52 0xd201cc039038d 0x84007800100da) (w 0xce00180330056 0xc003825b0071 0xcc0ee802e806b 0x1c0158021006a)))) (q (q (q (w 0x9601280218006 0x1b9c0e8814d0fc5 0x159c01687670f6e 0x7340108ef30b86) (w 0x96000801b004a 0x39aa015c007093d 0x1e6c354801b1c8e 0x94000802b01aa)) (q (w 0xa012c0010366 0x20a2017c02503ba 0x1d7c47185330102 0x172407884790eea) (w 0x400380490ad6 0x22017c021005e 0x46d4802f001e 0x40e6402f8036))) (q (q (w 0x118c13140338036 0x74078802913de 0x9401080330b96 0x84c012c02f0006) (w 0xbe012847e8053 0xb60108ef30059 0x12440d802f02e1 0xd601280030002)) (q (w 0x5ca01cc1cd0035 0x4003877d0b8e 0xcc001802508fe 0x224c10a80d6808b) (w 0x5c4790801d1cbe 0x11fc000801b005a 0x1140198003004a 0xe0c1e18324805b)))))) (q (q (q (q (q (w 0x268c2bd847b022a 0x39ac2d483810a92 0x1a54634836f00e6 0x1b4c3b087691e7e) (w 0x1d743b387570eb6 0x84c0168047008a 0x2b4218801b000e 0x9423f800101e2)) (q (w 0x592023c021006a 0xe3435540498002 0x12410d81db1cd6 0x11423f80ad008e) (w 0xd40128213005a 0x7c201ac01b0042 0x39cc4498e750b8e 0xd400e8e5f110e))) (q (q (w 0x84c23f8033005a 0x60a00ec0250002 0x26c3af802d812a 0xce000801d0042) (w 0x1ebc3e38a3f0dbd 0x304019802d0f26 0x9400d80011ae6 0x840ee802f0052)) (q (w 0x1ba000c003003a 0xbc121800101f6 0x60018025003a 0x17d400040038556) (w 0x862fd8000803b 0x2012c23d0001 0x4c40004029826a 0xbe08f8000805b)))) (q (q (q (w 0x2019c12d0001 0xbac0004035857e 0x11e001889a808b 0x2024c8a50001) (w 0x24b4000404d912e 0x1465eb8000809f 0x202bc3310001 0xd54000405f8162)) (q (w 0x1b643a800080cb 0x2037c3070001 0x4400040718b3a 0x1ce04780008023) (w 0x203bc3150001 0xc0ef408187ba 0x21644880008007 0x2047cc0d0001))) (q (q (w 0x62438b40018a62 0x246019802d0092 0xd142d584211491 0x140a04ac4630a3e) (w 0x292c194847506b6 0x25623180950742 0x1db43b881890efd 0x974008409b8eee)) (q (w 0x1db445f877e813b 0x160a04fc7770ef2 0x28e69b87370816 0x5240f5864f0005) (w 0xa640d680108007 0x2ae1ae805e814f 0xb4416981b70005 0xbf46b2820909ee))))) (q (q (q (q (w 0xaf2001c075042e 0x843b840ad8ad6 0x15a4044882a8163 0x2a940584089842e) (w 0xf243bb823f0daa 0x1ddc00d801d0efe 0x13bc0c140b1800e 0x44c5c586e8816b)) (q (w 0x1ee41d28287077a 0x1d43eb80210256 0xfc00140b78036 0x292a001c5cf0d12) (w 0xebc1de850108ea 0xc29c803f8e56 0xe00d8463016e 0x8400180630e39))) (q (q (w 0x118c00b80ab163a 0x33c0c184e108d6 0x222001c01b042e 0x5e3d187ab0e32) (w 0x2c40c185cb0006 0x7427085cf1bca 0x118c01f40038036 0x19c2e5878f007f)) (q (w 0x1e743b687951cf2 0x3794003801d0006 0x25405640038036 0x6c001801d0042) (w 0x6c6f2802b0007 0x7404487e28057 0x60c2e187d50e62 0x6c270802b1bca)))) (q (q (q (w 0x379400180530006 0x4f42bd40038036 0x1ecc55286e30b46 0x60c2e587a50042) (w 0x6c6f2801d0fba 0x379403487d10f2e 0xc0b0811b0036 0x3b8a001c01b1bca)) (q (w 0x1c1c0338539007e 0x1bc437f8de5003a 0x6c0018701000e 0xac06a87048057) (w 0xe00d80031bca 0x464107822500c1 0x7d40a1859504da 0x29c51c816f0346))) (q (q (w 0x11ac00e85111806 0xae00d80031ae6 0xef4010857b0f5d 0x396c2e481330742) (w 0x6c03a80390ad6 0x35cc015801d052e 0x6a001c0030036 0x13c404d403f80fa)) (q (w 0x8400e8003000e 0x13fc0d18d4880c3 0x1aa410a8353065e 0xdbc55286e704be) (w 0x159c3f187d50f6e 0x11ac030803f0b86 0xc00d85610042 0x35cc06a403f803a))))))) (q (q (q (q (q (q (w 0xfc001879b0036 0x1c12001c0030116 0xc37a802b014a 0x1724054402b8036) (w 0xe001802b0dfa 0x4043ba402b8726 0xfe2e4800709de 0x18600d899517b5)) (q (w 0x173c00d8217002e 0x11ac01f85c90b96 0x17c0214017803a 0x2abc0308c711ade) (w 0x5c3d280d101c2 0x172c00680070036 0x126c2b6401788d6 0x172c1608099127a))) (q (q (w 0x1860e9837a8087 0x9cc0d180b3006a 0x442889270022 0x843cf8043001a) (w 0x1e9400e87ab0f46 0x5c03580e10b96 0x600d803f014e 0x28442ca80250069)) (q (w 0x1cac1d783bd0a02 0x1eac00d8539003a 0x68c03085cb003a 0x10c00089270022) (w 0x1eac3d180210f3e 0x5c03580e10f4a 0xac01f85cb0036 0x6001801d014e)))) (q (q (q (w 0x83c10a88ad0d39 0x1ac04981aa802f 0x3d40d1801711f2 0x7400085111806) (w 0xac01f85cb0036 0x23f2000c00308d6 0x9ec0088543033a 0xfc00e87c91056)) (q (w 0xc00685c90036 0x69a00bc02b0002 0x1594350402587b6 0x15c33980250087) (w 0x1e40214025801a 0xa6c6a7803d004a 0x19cc13d8299051e 0x96006801b00ae))) (q (q (w 0x2cfc47e819d0b29 0x5c00e80250022 0x15c33980050a4a 0x172401f80010ad6) (w 0x6001800d0056 0x81c0a140059216 0x2282008c0a7051e 0x388c2ca845505b2)) (q (w 0x1e8c1f885110022 0x1401087b101ea 0x6c2ad86250006 0x469e8001003a) (w 0x50401540018036 0x402980010006 0x1b2c072820a800b 0x169413d828500be))))) (q (q (q (q (w 0x34422a84a70946 0x34457583e68023 0x11ac1c985670682 0x14c00180050002) (w 0x5e48580058002 0x2abc06885a5029d 0x11ac69e87d50fae 0x18940008003003a)) (q (w 0x9600d80050ab6 0x2bc36189c516e5 0x1ec41f887090dc2 0x1e8c00e87d70042) (w 0x156c00b80250faa 0x600d8001000a 0x11ac068846301bd 0x1bfc2ad80bb0006))) (q (q (w 0x42002c01b0002 0x2abc38285010b86 0x1bc400180f5012e 0x74000846b000e) (w 0x1bfc2ad80bb000a 0x156c02c801b0002 0x600d80010dfe 0x6c6f2800383c6)) (q (w 0x1403e8116800b 0x401d85cb0036 0xab41734005800e 0xa008c05b1016) (w 0xdb420140039216 0x1254252835901ee 0x44264880b1e6e 0x96c1ed80ff1092)))) (q (q (q (w 0xc000803b001e 0xb9a002c007000a 0x1aba008c80b017e 0x12c383870500ba) (w 0x77405781751bf6 0xec37880030022 0x600380050002 0xd2001c34705b5)) (q (w 0x1242002c18d031e 0xc402b40118042 0x340788a27185a 0x961538072802f) (w 0x2c0778c3f05b5 0x5bc004400b8042 0x4601380108057 0xb407880031859))) (q (q (w 0x396a001c0330052 0x4e2e485730026 0x15fa013c07b02d1 0x4cc1fc40318042) (w 0x118c4f7803104c6 0xc64148c3101e2 0x1b9c10a82d50ad1 0x60c2e18e9f0fc6)) (q (w 0x23c618801d0062 0x3c4414807700a2 0x35cc13240319ae6 0xd600d80010062) (w 0x1e8c3d585db0d39 0x60c2e5878f0f4a 0xac6b98d6f013e 0x6c015cd7308d6)))))) (q (q (q (q (q (w 0xd44d5801d0032 0x6c00080311ae6 0x3a42018c00116f6 0xf2c0e28949123a) (w 0x22141ff806500be 0x11ac0788017144e 0x5e0108001103a 0x1e7c3d289db0f55)) (q (w 0x60c2e5856d0f46 0x286c1174035816a 0x2401ec2bb040e 0x7440e846b006a) (w 0x260008df10042 0x24485803d1a79 0x440e846b0036 0xc400b80190013))) (q (q (w 0x1f541eb81588033 0x242c3bb86c30f46 0x5c00480190ab6 0xaa004c01b0062) (w 0x189c0138aa1003a 0x73200bc0ed02da 0x189c00b800b0ace 0x400d800901da)) (q (w 0x152004c001109e 0xec2e5801b00fe 0x4003800902d2 0xec2e580388017) (w 0x4e200bc0070012 0x20e43f68bb10852 0xdc6f8851d1372 0x214010800b001e)))) (q (q (q (w 0x40038009002e 0x66417b80048013 0x2402680e7032e 0x7c00b8085003a) (w 0x4003816702d2 0x2604e8272800b 0x217c42885cb0121 0x22cc7798c2d0d12)) (q (w 0x40028033005a 0x6ec2318a328017 0x54046834a801f 0x1c200bc18b0d62) (w 0x13c344885f13b6 0xcc016804900de 0xb477880088033 0x2600080050066))) (q (q (w 0x3c004827b05f5 0x43c2bf801901da 0x140148033005e 0x4a004c01b0002) (w 0x217c0c880910936 0x43c024806f0d12 0x240148033005a 0x140178037003a)) (q (w 0x300a007c00b0002 0x118c2414013835e 0x396c3d786df0f9e 0x1542e4856b0ae6) (w 0x2400780ed0026 0xbc0058037003a 0x11ac00080050052 0x2342ab40098036))))) (q (q (q (q (w 0x13c0c7818b002a 0xdc019802d0036 0x2e0008005005e 0x7342b380030ae1) (w 0x4002801b0012 0x217a004cb9f0007 0xcc01686890122 0xcc6598ef50ace)) (q (w 0x8c16d8040801f 0x374592800f010e 0xc6b9801d0012 0xa4019802d0036) (w 0xe0038001000a 0x5a004c0250015 0x6c006804f031e 0x740f48033005a))) (q (q (w 0x14014802f0006 0x8cc536400b8002 0x65c0ca80710146 0xa4019802f005a) (w 0x2552006c001000a 0xb400680830022 0xa4017800303d2 0x3600080050102)) (q (w 0x2c00681bd02f5 0xc00080050052 0xe44050400b803a 0x10e41ec823106fe) (w 0xa4016807f1de6 0xc00080050066 0x400280290012 0x244406c40098006)))) (q (q (w 0x1b2007c3d70106 0x1bc027885f0e66 0xb4004800f0092 0xc00080050066) (w 0x26003800b003a 0x1c40238d090d11 0x217c24d81ed001a 0x1bc01688710066)) (q (w 0xc00484bf0092 0x11a005c0050002 0xcc42f849b1a66 0x124037802d10e2) (w 0x2425f800b00da 0x1c00080050006 0x8a 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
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
  intro h80 h87 h91 h95 h97 h112 h114 h117 h125 h128 h143
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574522 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1121 82),Z2096,(R (R Z3198 u61 61) u190 190)⟩,⟨Z341,Z1411,(R (R Z2302 u61 61) u173 173),Z3848⟩,⟨Z606,(R u63 Z1569 63),Z2647,Z3977⟩,⟨Z794,(R (R Z1904 u97 97) u117 117),Z2916,Z4079⟩⟩,⟨⟨(R u65 Z126 65),Z1222,(R u98 Z2151 98),(R u63 Z3235 63)⟩,⟨(R Z403 u80 80),Z1437,(R u112 Z2357 112),Z3912⟩,⟨Z648,(R u34 (R u1 Z1669 1) 34),(R Z2695 u114 114),Z4005⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1965,(R Z2962 u123 123),Z4118⟩⟩,⟨⟨(R u1 Z213 1),(R u91 Z1273 91),Z2198,Z3318⟩,⟨Z460,Z1500,(R u63 Z2402 63),Z3934⟩,⟨Z669,Z1789,Z2776,(R Z4023 u87 87)⟩,⟨(R u82 Z998 82),Z2017,(R Z3017 u114 114),Z4147⟩⟩,⟨⟨Z288,(R u82 Z1328 82),(R u112 Z2254 112),Z3613⟩,⟨(R u91 Z546 91),Z1532,Z2594,(R Z3956 u117 117)⟩,⟨Z726,(R u98 Z1837 98),(R u63 Z2826 63),(R Z4060 u117 117)⟩,⟨(R (R Z1072 u87 87) u117 117),Z2053,Z3111,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z1153 u151 151),Z2106,(R (R Z3202 u61 61) u190 190)⟩,⟨(R Z352 u87 87),(R Z1418 u27 27),(R u125 Z2310 125),Z3868⟩,⟨(R Z614 u80 80),(R Z1629 u160 160),Z2664,(R Z3981 u87 87)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1924 34),(R (R Z2934 u61 61) u185 185),(R Z4093 u117 117)⟩⟩,⟨⟨(R u65 Z130 65),Z1226,(R u98 Z2158 98),(R u63 Z3243 63)⟩,⟨(R u1 Z414 1),Z1446,Z2364,Z3916⟩,⟨Z653,(R u98 Z1736 98),Z2703,Z4009⟩,⟨(R Z941 u27 27),(R Z1984 u167 167),Z2977,Z4122⟩⟩,⟨⟨(R u65 Z231 65),Z1288,(R (R Z2217 u111 111) u123 123),Z3491⟩,⟨Z491,Z1504,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3938⟩,⟨(R Z695 u142 142),(R Z1794 u97 97),(R (R Z2800 u114 114) u117 117),(R (R Z4029 u87 87) u117 117)⟩,⟨(R u82 Z1008 82),Z2030,(R u63 Z3029 63),Z4154⟩⟩,⟨⟨(R Z298 u66 66),(R u91 Z1369 91),(R u112 Z2261 112),Z3641⟩,⟨Z551,Z1540,(R Z2615 u179 179),Z3960⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1841 98),(R Z2883 u184 184),Z4064⟩,⟨(R u18 Z1081 18),(R u112 Z2057 112),(R (R Z3118 u123 123) u128 128),(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1184,(R Z2115 u97 97),(R u125 Z3211 125)⟩,⟨Z385,(R u91 Z1425 91),(R u125 Z2322 125),Z3899⟩,⟨Z621,(R (R Z1653 u80 80) u95 95),Z2678,Z3987⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1938 98),(R u125 Z2944 125),Z4104⟩⟩,⟨⟨Z159,(R Z1230 u87 87),Z2170,(R (R u63 (R Z3247 u61 61) 63) u191 191)⟩,⟨(R u65 Z440 65),(R (R Z1473 u61 61) u157 157),(R u112 Z2370 112),Z3921⟩,⟨Z658,Z1751,(R (R Z2722 u61 61) u181 181),Z4013⟩,⟨(R Z966 u87 87),Z1997,Z2994,(R Z4128 u117 117)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1299 18),(R (R Z2221 u111 111) u123 123),Z3500⟩,⟨Z512,Z1513,Z2499,(R Z3943 u87 87)⟩,⟨Z716,(R u34 Z1802 34),(R u63 Z2811 63),(R Z4033 u87 87)⟩,⟨(R u82 Z1012 82),(R u112 Z2042 112),Z3073,(R Z4158 u117 117)⟩⟩,⟨⟨Z309,(R (R (R u91 Z1389 91) u95 95) u123 123),(R u112 Z2267 112),Z3745⟩,⟨(R u91 Z557 91),Z1549,Z2630,Z3966⟩,⟨Z779,Z1867,Z2901,Z4069⟩,⟨(R u18 Z1094 18),Z2076,(R u127 (R u125 Z3151 125) 127),(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1192,(R u34 Z2126 34),Z3223⟩,⟨Z395,(R u91 Z1429 91),Z2337,Z3904⟩,⟨Z634,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2682,Z3995⟩,⟨(R u82 Z903 82),(R u98 Z1948 98),(R u125 Z2955 125),Z4111⟩⟩,⟨⟨Z187,Z1235,(R Z2192 u171 171),(R u63 Z3269 63)⟩,⟨(R u65 Z449 65),(R u125 Z1483 125),(R u63 Z2396 63),Z3926⟩,⟨Z664,Z1778,Z2755,(R Z4018 u87 87)⟩,⟨(R u18 Z981 18),(R (R Z2009 u111 111) u119 119),Z3004,Z4132⟩⟩,⟨⟨Z277,(R u82 Z1319 82),Z2232,Z3559⟩,⟨(R u91 Z541 91),Z1527,(R u34 (R u18 Z2551 18) 34),Z3949⟩,⟨(R Z721 u80 80),(R u98 Z1827 98),(R u63 Z2820 63),Z4054⟩,⟨Z1037,(R u112 Z2046 112),(R Z3092 u188 188),Z4162⟩⟩,⟨⟨Z330,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2276,Z3800⟩,⟨(R Z588 u140 140),(R u63 Z1557 63),(R Z2643 u119 119),Z3971⟩,⟨Z785,Z1882,(R (R Z2909 u119 119) u128 128),Z4075⟩,⟨(R u82 Z1114 82),Z2088,(R u127 (R u125 Z3163 125) 127),(R u82 Z1114 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1126,Z2097,(R (R Z3199 u61 61) u190 190)⟩,⟨Z344,Z1412,Z2307,Z3849⟩,⟨Z611,(R u63 Z1573 63),Z2652,Z3978⟩,⟨(R u18 (R u1 Z833 1) 18),Z1905,Z2922,Z4081⟩⟩,⟨⟨(R u65 Z127 65),Z1223,(R u98 Z2152 98),(R u63 Z3236 63)⟩,⟨(R Z404 u80 80),Z1438,(R u112 Z2358 112),(R Z3913 u117 117)⟩,⟨Z650,(R u34 Z1714 34),(R Z2696 u114 114),Z4006⟩,⟨Z917,(R Z1979 u167 167),Z2965,(R Z4119 u117 117)⟩⟩,⟨⟨(R u65 Z221 65),(R u91 Z1274 91),Z2200,Z3328⟩,⟨Z471,Z1501,(R u112 Z2472 112),(R Z3935 u117 117)⟩,⟨Z670,Z1790,Z2793,(R Z4024 u87 87)⟩,⟨(R u82 Z999 82),Z2018,(R u63 Z3019 63),Z4149⟩⟩,⟨⟨Z289,(R u82 Z1329 82),(R u112 Z2255 112),Z3632⟩,⟨Z547,Z1534,Z2596,Z3957⟩,⟨Z736,(R u98 Z1838 98),Z2859,Z4061⟩,⟨(R (R Z1075 u87 87) u117 117),(R u112 Z2054 112),Z3112,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1154 u151 151),(R Z2111 u97 97),(R u125 Z3208 125)⟩,⟨Z353,(R u91 Z1421 91),(R u125 Z2319 125),Z3895⟩,⟨(R Z616 u80 80),(R Z1630 u160 160),Z2665,(R Z3982 u87 87)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1932 98),(R (R Z2935 u61 61) u185 185),Z4097⟩⟩,⟨⟨Z139,Z1227,(R u98 Z2160 98),(R u63 Z3244 63)⟩,⟨(R u1 Z426 1),Z1447,(R u112 Z2367 112),Z3917⟩,⟨Z654,(R u98 Z1739 98),Z2710,Z4010⟩,⟨(R u91 Z951 91),Z1985,Z2978,Z4123⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1290 18),(R Z2218 u111 111),Z3493⟩,⟨Z498,Z1507,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3939⟩,⟨Z703,(R Z1795 u97 97),(R (R Z2802 u114 114) u117 117),(R Z4030 u87 87)⟩,⟨(R u82 Z1009 82),(R u112 Z2039 112),(R u63 Z3030 63),Z4155⟩⟩,⟨⟨Z300,(R u91 Z1370 91),(R u112 Z2262 112),Z3670⟩,⟨(R u91 Z554 91),Z1541,(R Z2616 u179 179),Z3962⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1852,(R Z2884 u184 184),Z4065⟩,⟨(R u18 Z1083 18),Z2060,(R (R Z3119 u123 123) u128 128),(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1189,(R Z2116 u97 97),(R u125 Z3212 125)⟩,⟨Z386,(R u91 Z1426 91),(R Z2324 u111 111),(R Z3900 u87 87)⟩,⟨Z622,(R (R Z1654 u95 95) u128 128),Z2679,Z3988⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1942 98),(R u125 Z2945 125),Z4108⟩⟩,⟨⟨Z161,(R Z1231 u87 87),Z2172,(R u63 Z3265 63)⟩,⟨(R u65 Z443 65),Z1479,(R u112 Z2371 112),(R Z3922 u87 87)⟩,⟨Z659,Z1763,(R (R Z2724 u61 61) u181 181),Z4014⟩,⟨Z970,(R (R Z2005 u111 111) u119 119),Z2995,Z4129⟩⟩,⟨⟨Z244,(R u18 Z1303 18),(R (R Z2222 u111 111) u123 123),Z3517⟩,⟨Z516,Z1515,Z2512,Z3945⟩,⟨(R Z718 u80 80),(R u34 Z1803 34),(R u63 Z2814 63),Z4050⟩,⟨Z1023,Z2043,Z3075,(R Z4159 u117 117)⟩⟩,⟨⟨Z310,(R (R (R u91 Z1390 91) u95 95) u123 123),(R u112 Z2268 112),Z3756⟩,⟨(R u91 Z558 91),Z1550,Z2636,Z3967⟩,⟨Z780,Z1875,Z2904,Z4071⟩,⟨(R u18 Z1095 18),Z2077,(R u127 (R u125 Z3153 125) 127),(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1198,(R u34 Z2137 34),(R Z3229 u128 128)⟩,⟨(R Z400 u80 80),(R u91 Z1430 91),Z2339,Z3906⟩,⟨Z645,(R u34 (R u1 Z1663 1) 34),Z2690,Z3996⟩,⟨(R u82 Z906 82),(R u98 Z1949 98),(R u125 Z2956 125),Z4112⟩⟩,⟨⟨(R Z190 u66 66),(R Z1259 u27 27),(R Z2193 u171 171),(R u63 Z3271 63)⟩,⟨(R u65 Z450 65),(R u125 Z1491 125),(R u63 Z2398 63),Z3928⟩,⟨Z665,Z1779,Z2767,(R Z4019 u87 87)⟩,⟨(R u18 Z983 18),(R (R Z2010 u111 111) u119 119),Z3007,Z4141⟩⟩,⟨⟨Z281,(R u82 Z1322 82),Z2233,Z3561⟩,⟨Z543,Z1528,(R u34 (R u18 Z2557 18) 34),Z3950⟩,⟨Z722,(R u98 Z1828 98),(R u63 Z2821 63),Z4055⟩,⟨Z1038,Z2047,(R Z3093 u188 188),Z4163⟩⟩,⟨⟨Z331,Z1394,(R (R Z2297 u61 61) u173 173),Z3814⟩,⟨(R Z590 u140 140),(R u63 Z1562 63),(R Z2644 u123 123),Z3973⟩,⟨Z788,Z1887,(R (R Z2910 u119 119) u128 128),Z4076⟩,⟨(R u82 Z1115 82),Z2091,(R u127 (R u125 Z3166 125) 127),(R u82 Z1115 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1133,Z2102,(R (R Z3200 u61 61) u190 190)⟩,⟨(R Z347 u87 87),Z1413,(R u125 Z2308 125),Z3854⟩,⟨(R Z612 u80 80),Z1606,Z2655,Z3979⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1910 34),Z2932,Z4083⟩⟩,⟨⟨(R u65 Z128 65),Z1224,(R u98 Z2154 98),(R u63 Z3241 63)⟩,⟨(R Z405 u80 80),Z1439,(R u112 Z2359 112),Z3914⟩,⟨Z651,(R u34 (R Z1729 u2 2) 34),(R Z2697 u114 114),(R Z4007 u117 117)⟩,⟨Z924,(R Z1982 u167 167),Z2966,Z4120⟩⟩,⟨⟨(R u65 Z225 65),(R u91 Z1277 91),Z2205,Z3488⟩,⟨Z472,Z1502,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3936⟩,⟨Z671,Z1791,Z2794,(R Z4026 u87 87)⟩,⟨(R u82 Z1000 82),Z2021,(R u63 Z3023 63),Z4151⟩⟩,⟨⟨(R Z295 u66 66),(R u82 Z1331 82),(R u112 Z2256 112),Z3635⟩,⟨(R u91 Z548 91),Z1538,Z2603,Z3958⟩,⟨Z761,(R u98 Z1839 98),(R Z2880 u184 184),Z4062⟩,⟨Z1076,(R u112 Z2055 112),Z3113,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1155 u151 151),(R Z2112 u97 97),(R u125 Z3209 125)⟩,⟨(R Z377 u136 136),(R u91 Z1423 91),Z2320,Z3896⟩,⟨(R Z617 u80 80),(R Z1631 u160 160),Z2670,Z3985⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1936 98),(R (R Z2938 u61 61) u185 185),Z4099⟩⟩,⟨⟨Z146,Z1228,(R u98 Z2161 98),(R u63 Z3245 63)⟩,⟨(R u65 Z434 65),(R (R Z1470 u61 61) u157 157),(R u112 Z2368 112),Z3918⟩,⟨Z656,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2716,Z4011⟩,⟨(R u91 Z952 91),Z1988,Z2989,Z4125⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1293 18),(R (R Z2219 u111 111) u123 123),Z3496⟩,⟨(R Z509 u66 66),Z1509,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3940⟩,⟨Z704,(R Z1796 u97 97),(R (R Z2804 u114 114) u117 117),(R Z4031 u87 87)⟩,⟨(R u82 Z1010 82),Z2040,(R u63 Z3035 63),Z4156⟩⟩,⟨⟨Z307,(R u91 Z1375 91),Z2265,Z3697⟩,⟨(R u91 Z555 91),Z1542,(R Z2620 u179 179),(R Z3963 u87 87)⟩,⟨(R (R Z776 u95 95) u111 111),Z1854,Z2897,Z4067⟩,⟨(R u18 Z1087 18),Z2064,(R (R Z3120 u123 123) u128 128),(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1190,Z2117,(R u125 Z3213 125)⟩,⟨Z389,(R u91 Z1427 91),Z2329,Z3902⟩,⟨Z625,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2680,Z3989⟩,⟨(R u82 Z901 82),(R u98 Z1943 98),Z2947,(R Z4109 u117 117)⟩⟩,⟨⟨Z172,(R Z1232 u87 87),Z2175,(R u63 Z3266 63)⟩,⟨(R u65 Z446 65),(R u125 Z1480 125),Z2380,Z3924⟩,⟨Z660,Z1764,(R (R Z2726 u61 61) u181 181),Z4015⟩,⟨(R u18 Z971 18),(R Z2006 u111 111),Z3001,Z4130⟩⟩,⟨⟨Z275,(R u18 Z1308 18),Z2223,Z3521⟩,⟨Z519,Z1516,(R (R (R Z2537 u97 97) u114 114) u117 117),Z3946⟩,⟨(R Z719 u80 80),(R u34 Z1811 34),(R u63 Z2815 63),Z4051⟩,⟨Z1025,Z2044,Z3080,(R Z4160 u117 117)⟩⟩,⟨⟨Z320,(R (R u91 Z1391 91) u123 123),Z2269,Z3774⟩,⟨Z560,Z1551,(R (R Z2641 u119 119) u123 123),Z3969⟩,⟨Z782,Z1877,(R (R Z2906 u119 119) u128 128),Z4073⟩,⟨(R u82 Z1103 82),Z2080,(R u127 (R u125 Z3154 125) 127),(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1200,(R u98 Z2145 98),(R u63 Z3233 63)⟩,⟨(R Z401 u80 80),Z1432,(R Z2355 u48 48),Z3907⟩,⟨Z646,(R u34 (R u1 Z1666 1) 34),Z2691,Z3997⟩,⟨(R u82 Z907 82),Z1958,(R u125 Z2957 125),Z4113⟩⟩,⟨⟨(R Z191 u66 66),(R u91 Z1262 91),(R Z2195 u171 171),(R u63 Z3273 63)⟩,⟨(R u65 Z452 65),(R u125 Z1492 125),(R u63 Z2399 63),Z3929⟩,⟨Z667,Z1780,Z2768,(R Z4020 u87 87)⟩,⟨(R u18 Z985 18),Z2011,(R Z3015 u114 114),(R Z4143 u117 117)⟩⟩,⟨⟨Z282,(R u82 Z1323 82),(R u112 Z2250 112),Z3582⟩,⟨(R u91 Z544 91),Z1529,(R u34 (R u18 Z2560 18) 34),Z3951⟩,⟨(R Z723 u80 80),(R u98 Z1829 98),(R u63 Z2823 63),Z4057⟩,⟨Z1046,(R u112 Z2051 112),(R Z3094 u188 188),Z4164⟩⟩,⟨⟨Z333,Z1406,(R (R Z2299 u61 61) u173 173),Z3823⟩,⟨Z595,(R u63 Z1563 63),(R (R Z2645 u119 119) u123 123),Z3975⟩,⟨Z789,Z1893,(R Z2911 u128 128),Z4077⟩,⟨(R u82 Z1119 82),Z2093,(R u125 (R Z3175 u117 117) 125),(R u82 Z1119 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1151 u151 151),Z2103,(R (R Z3201 u61 61) u190 190)⟩,⟨(R Z349 u87 87),Z1414,Z2309,Z3866⟩,⟨(R Z613 u80 80),(R Z1628 u160 160),Z2656,Z3980⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1922 34),(R (R Z2933 u61 61) u185 185),Z4091⟩⟩,⟨⟨(R u65 Z129 65),Z1225,(R u98 Z2157 98),(R u63 Z3242 63)⟩,⟨Z406,Z1440,Z2362,Z3915⟩,⟨Z652,(R u98 Z1735 98),(R Z2699 u114 114),(R Z4008 u117 117)⟩,⟨Z936,(R Z1983 u167 167),Z2972,Z4121⟩⟩,⟨⟨(R u65 Z227 65),Z1286,Z2211,Z3489⟩,⟨Z486,Z1503,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3937⟩,⟨(R Z694 u142 142),Z1792,Z2795,(R Z4028 u87 87)⟩,⟨(R u82 Z1007 82),Z2027,(R u63 Z3024 63),(R Z4153 u117 117)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1332 82),Z2257,Z3639⟩,⟨(R u91 Z550 91),Z1539,Z2604,Z3959⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1840 98),(R Z2881 u184 184),Z4063⟩,⟨(R u18 Z1077 18),Z2056,Z3117,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1182,(R Z2114 u97 97),(R u125 Z3210 125)⟩,⟨(R Z378 u136 136),(R u91 Z1424 91),(R u125 Z2321 125),Z3897⟩,⟨Z618,Z1643,Z2671,Z3986⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1937 98),(R u125 Z2943 125),Z4103⟩⟩,⟨⟨Z158,(R Z1229 u87 87),(R u98 Z2163 98),(R u63 Z3246 63)⟩,⟨(R u65 Z437 65),(R (R Z1471 u61 61) u157 157),(R u112 Z2369 112),Z3919⟩,⟨Z657,Z1746,(R (R Z2721 u61 61) u181 181),Z4012⟩,⟨(R u91 Z963 91),Z1991,Z2992,Z4127⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1297 18),(R Z2220 u123 123),Z3498⟩,⟨(R Z510 u66 66),Z1510,Z2488,Z3942⟩,⟨Z706,Z1799,(R u63 Z2808 63),(R Z4032 u87 87)⟩,⟨(R u82 Z1011 82),Z2041,Z3071,Z4157⟩⟩,⟨⟨Z308,(R u91 Z1381 91),(R u112 Z2266 112),Z3703⟩,⟨Z556,Z1545,Z2624,Z3965⟩,⟨Z778,Z1866,Z2898,Z4068⟩,⟨(R u18 Z1093 18),Z2065,(R (R Z3122 u123 123) u128 128),(R u18 Z1093 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1191,(R u34 Z2125 34),Z3220⟩,⟨Z392,(R u91 Z1428 91),Z2335,Z3903⟩,⟨Z628,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2681,Z3994⟩,⟨(R u82 Z902 82),(R u98 Z1944 98),Z2948,Z4110⟩⟩,⟨⟨Z185,(R Z1233 u87 87),(R Z2191 u171 171),(R u63 Z3268 63)⟩,⟨(R u65 Z447 65),(R u125 Z1482 125),(R u63 Z2394 63),Z3925⟩,⟨Z663,Z1777,Z2753,Z4016⟩,⟨(R u18 Z972 18),(R (R Z2008 u111 111) u119 119),Z3003,Z4131⟩⟩,⟨⟨Z276,(R u82 Z1316 82),Z2227,Z3553⟩,⟨Z539,Z1525,(R (R (R Z2539 u97 97) u114 114) u117 117),Z3947⟩,⟨(R Z720 u80 80),(R u98 Z1826 98),(R u63 Z2817 63),Z4053⟩,⟨Z1027,(R u112 Z2045 112),Z3086,(R Z4161 u117 117)⟩⟩,⟨⟨Z328,(R (R (R u91 Z1392 91) u95 95) u123 123),Z2273,Z3794⟩,⟨Z565,Z1552,(R (R Z2642 u119 119) u123 123),Z3970⟩,⟨Z783,Z1880,(R (R Z2907 u119 119) u128 128),(R Z4074 u117 117)⟩,⟨(R u82 Z1113 82),Z2083,(R u127 (R u125 Z3162 125) 127),(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1202,(R u98 Z2148 98),(R u63 Z3234 63)⟩,⟨Z402,Z1433,(R u112 Z2356 112),Z3908⟩,⟨Z647,(R u34 (R u1 Z1668 1) 34),Z2693,Z3998⟩,⟨(R u82 Z910 82),Z1962,Z2958,Z4114⟩⟩,⟨⟨Z194,(R u91 Z1265 91),(R Z2196 u171 171),Z3317⟩,⟨Z455,(R Z1494 u95 95),(R u63 Z2401 63),Z3930⟩,⟨Z668,Z1781,Z2769,(R Z4022 u87 87)⟩,⟨(R u82 Z997 82),Z2014,(R Z3016 u114 114),Z4145⟩⟩,⟨⟨Z287,(R u82 Z1325 82),Z2252,Z3602⟩,⟨Z545,Z1530,(R u34 (R u18 Z2561 18) 34),Z3955⟩,⟨Z724,(R u98 Z1836 98),(R u63 Z2824 63),Z4059⟩,⟨Z1048,(R u112 Z2052 112),(R Z3096 u188 188),Z4165⟩⟩,⟨⟨Z335,Z1410,(R (R Z2300 u61 61) u173 173),Z3847⟩,⟨Z600,(R u63 Z1568 63),(R (R Z2646 u119 119) u123 123),(R Z3976 u117 117)⟩,⟨Z791,(R (R Z1903 u97 97) u117 117),Z2912,Z4078⟩,⟨(R u82 Z1120 82),Z2094,Z3177,(R u82 Z1120 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
