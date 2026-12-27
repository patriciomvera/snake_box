import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2577461 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1745101) (lf 139104597410012) (lf 9518817198302440800262)) (node (lf 12282159239) (lf 63228026183699) (lf 16241279000) (lf 12282159239)) (node (lf 837765199679471754) (lf 1908965) (lf 113262180548666) (lf 837765199679471754)) (node (lf 101167352135846) (lf 4501537041969656250418) (lf 133056342933606) (lf 101167352135846))) (node (node (lf 13355835527) (lf 8486466154191170060422) (lf 8658067577) (lf 13355835527)) (node (lf 1368227) (lf 1761367) (lf 16241279004) (lf 1368227)) (node (lf 279249018239107086) (lf 1044962122311188646) (lf 868416) (lf 279249018239107086)) (node (lf 1531963) (lf 136905641074869) (lf 1531963) (lf 1531963))) (node (node (lf 13624369291) (lf 113263389532354) (lf 3187075) (lf 13624369291)) (node (lf 56628003282983) (lf 136903762043093) (lf 16644333688) (lf 56628003282983)) (node (lf 131953275027624) (lf 549498535348355114) (lf 13825163342) (lf 131953275027624)) (node (lf 68723570860061) (lf 66528440393785) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 360314359609671692) (lf 423381800648753166) (lf 16643981328) (lf 360314359609671692)) (node (lf 11879653543) (lf 138553297895628) (lf 138550143057966) (lf 11879653543)) (node (lf 12685058227) (lf 1695919) (lf 138552827412566) (lf 12685058227)) (node (lf 4722659250934311747632) (lf 8389615707) (lf 4722659250934311747632) (lf 4722659250934311747632)))) (node (node (node (lf 1597575) (lf 1630279) (lf 1139544861982818492) (lf 1597575)) (node (lf 963870385950048390) (lf 1089988771796639938) (lf 11677319196) (lf 963870385950048390)) (node (lf 12684992683) (lf 65427854647335) (lf 126456320278586) (lf 12684992683)) (node (lf 1515577) (lf 134156727894194) (lf 16241279082) (lf 1515577))) (node (node (lf 7305658333200028598407) (lf 14027399367) (lf 8658034753) (lf 7305658333200028598407)) (node (lf 10773348927599370633250) (lf 4353854987594686316566) (lf 12215148598) (lf 10773348927599370633250)) (node (lf 11745452175) (lf 136905372803303) (lf 16912449600) (lf 11745452175)) (node (lf 103916399648939) (lf 9298276040562678857908) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 112711552835723) (lf 7315529805) (lf 11677319184) (lf 112711552835723)) (node (lf 96218610196615) (lf 16711885013) (lf 11677466670) (lf 96218610196615)) (node (lf 102816619602099) (lf 110016824881924623227781164) (lf 131955220676686) (lf 102816619602099)) (node (lf 139100906021037) (lf 4464643554372395663416) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 14161207443) (lf 13893165199) (lf 11677319192) (lf 14161207443)) (node (lf 15637815465) (lf 14832836817) (lf 113261912113206) (lf 15637815465)) (node (lf 16443187381) (lf 62129722695729) (lf 16107044954) (lf 16443187381)) (node (lf 576496490458316848) (lf 8255332411) (lf 576496490458316848) (lf 576496490458316848)))) (node (node (node (lf 1335443) (lf 127008023060679) (lf 1056831) (lf 1335443)) (node (lf 12550627467) (lf 14564368595) (lf 1597468) (lf 12550627467)) (node (lf 12684992653) (lf 531481387455791142) (lf 136351925076026) (lf 12684992653)) (node (lf 35737953542169) (lf 68727597867123) (lf 136355548954736) (lf 35737953542169))) (node (node (lf 9597722763) (lf 15638077641) (lf 3162383) (lf 9597722763)) (node (lf 1417385) (lf 118211661586583) (lf 13825064995) (lf 1417385)) (node (lf 35737416622121) (lf 136905372803241) (lf 1876163) (lf 35737416622121)) (node (lf 846779546229620890) (lf 8121147447) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 43433863553039) (lf 15906513101) (lf 1597456) (lf 43433863553039)) (node (lf 127005875364007) (lf 4501428942933745877066) (lf 11677679662) (lf 127005875364007)) (node (lf 102816619585683) (lf 139104127393965) (lf 14362034262) (lf 102816619585683)) (node (lf 138551150149804) (lf 136905641107641) (lf 138551150149804) (lf 138551150149804))) (node (node (lf 7748434236364146507923) (lf 14027448525) (lf 1597464) (lf 7748434236364146507923)) (node (lf 58827026571307) (lf 14765719760) (lf 126456051843126) (lf 58827026571307)) (node (lf 4353710855362368127014) (lf 16174948529) (lf 15436914790) (lf 4353710855362368127014)) (node (lf 1728707) (lf 2072701) (lf 1728707) (lf 1728707)))) (node (node (node (lf 9597689991) (lf 118211393151111) (lf 974943) (lf 9597689991)) (node (lf 1237135) (lf 16443449557) (lf 1875996) (lf 1237135)) (node (lf 34637770743847) (lf 128108608413863) (lf 14362001472) (lf 34637770743847)) (node (lf 101717040857256) (lf 139104664576213) (lf 138555109113976) (lf 101717040857256))) (node (node (lf 10403045515) (lf 8560262142083443769480) (lf 3228009) (lf 10403045515)) (node (lf 1876141) (lf 118211594469526) (lf 15436374118) (lf 1876141)) (node (lf 62126769446929) (lf 9150666052578913616040) (lf 16241942642) (lf 62126769446929)) (node (lf 102816283967642) (lf 7986798679) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 11745222791) (lf 1695823) (lf 15435874320) (lf 11745222791)) (node (lf 8486285992611741450374) (lf 1810525) (lf 11677810734) (lf 8486285992611741450374)) (node (lf 6863008549520194945170) (lf 1974479) (lf 14362165334) (lf 6863008549520194945170)) (node (lf 4228341815) (lf 136905573990584) (lf 4228341815) (lf 4228341815))) (node (node (lf 47832447000599) (lf 16174948553) (lf 1875992) (lf 47832447000599)) (node (lf 96218878664843) (lf 1089996469384528034) (lf 136351656640566) (lf 96218878664843)) (node (lf 101717107957927) (lf 63228563054643) (lf 16644874360) (lf 101717107957927)) (node (lf 1745091) (lf 4722929499900524331068) (lf 1745091) (lf 1745091))))) (node (node (node (node (lf 1138823) (lf 1876173) (lf 139104597409980) (lf 1138823)) (node (lf 14429642887) (lf 133605092925651) (lf 16643981336) (lf 14429642887)) (node (lf 1417261) (lf 1941733) (lf 117660227125306) (lf 1417261)) (node (lf 101167352135830) (lf 134706483585203) (lf 136354877866086) (lf 101167352135830))) (node (node (lf 11208417415) (lf 8486466157489704943750) (lf 8658067569) (lf 11208417415)) (node (lf 1400995) (lf 4353854988144777773126) (lf 16643981340) (lf 1400995)) (node (lf 11879702695) (lf 1908841) (lf 16107044928) (lf 11879702695)) (node (lf 4501284810151336230938) (lf 9298276040563618513076) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 13624500363) (lf 112163810721930) (lf 196624) (lf 13624500363)) (node (lf 56628540203047) (lf 14564384969) (lf 16912769148) (lf 56628540203047)) (node (lf 131953275011240) (lf 549497984988561450) (lf 15369617486) (lf 131953275011240)) (node (lf 35738221977629) (lf 4722911483303528562776) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 12013707411) (lf 14027448519) (lf 16912449552) (lf 12013707411)) (node (lf 12416524455) (lf 6376087639) (lf 102266795671606) (lf 12416524455)) (node (lf 16443154611) (lf 131956832059566) (lf 1876058) (lf 16443154611)) (node (lf 576496490592567352) (lf 8389615675) (lf 576496490592567352) (lf 576496490592567352)))) (node (node (node (lf 1204363) (lf 56630687948871) (lf 1056891) (lf 1204363)) (node (lf 1269787) (lf 963886882651390098) (lf 12214255644) (lf 1269787)) (node (lf 15906218155) (lf 531481937547378758) (lf 12483117114) (lf 15906218155)) (node (lf 35737953558553) (lf 134156727763122) (lf 16643981418) (lf 35737953558553))) (node (node (lf 11275411590) (lf 14564270279) (lf 8657969217) (lf 11275411590)) (node (lf 1384611) (lf 119311441748167) (lf 12483584058) (lf 1384611)) (node (lf 11745419407) (lf 136904835915977) (lf 13826023502) (lf 11745419407)) (node (lf 103916399648923) (lf 8121147507) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 11543879818) (lf 14027432139) (lf 12214255632) (lf 11543879818)) (node (lf 100616656707719) (lf 16711885001) (lf 13087653934) (lf 100616656707719)) (node (lf 100617462112403) (lf 139104396091597) (lf 133054732320846) (lf 100617462112403)) (node (lf 103916332548268) (lf 4722911483302723125304) (lf 103916332548268) (lf 103916332548268))) (node (node (lf 12013756563) (lf 936862535504150670) (lf 12214255640) (lf 12013756563)) (node (lf 12416524425) (lf 1810649) (lf 117659958689846) (lf 12416524425)) (node (lf 12685058197) (lf 62129722499121) (lf 16241279066) (lf 12685058197)) (node (lf 680003) (lf 8255266907) (lf 680003) (lf 680003)))) (node (node (node (lf 1597587) (lf 118210990497927) (lf 1007735) (lf 1597587)) (node (lf 102264984453258) (lf 14832804051) (lf 13825064988) (lf 102264984453258)) (node (lf 15906349229) (lf 15638257891) (lf 138550948364346) (lf 15906349229)) (node (lf 66524816023577) (lf 139104933028083) (lf 138554572243056) (lf 66524816023577))) (node (node (lf 10403029131) (lf 14027399305) (lf 3178789) (lf 10403029131)) (node (lf 1482921) (lf 118761685926086) (lf 13825761358) (lf 1482921)) (node (lf 35737416622097) (lf 136904835670185) (lf 15436636262) (lf 35737416622097)) (node (lf 103366643826858) (lf 7986896999) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 9961593089371192508422) (lf 15906611405) (lf 13825064976) (lf 9961593089371192508422)) (node (lf 127005338427527) (lf 4501428942933745877018) (lf 11677769774) (lf 127005338427527)) (node (lf 133603213631667) (lf 1135039063399366828) (lf 14362124374) (lf 133603213631667)) (node (lf 4362592315) (lf 136904835801273) (lf 4362592315) (lf 4362592315))) (node (node (lf 12080816274) (lf 14027448521) (lf 13825064984) (lf 12080816274)) (node (lf 58827831894059) (lf 1859683) (lf 12214681654) (lf 58827831894059)) (node (lf 4353710855362368126998) (lf 132507057856721) (lf 1876074) (lf 4353710855362368126998)) (node (lf 1859779) (lf 4722929499901061333084) (lf 1859779) (lf 1859779)))) (node (node (node (lf 11208302727) (lf 127008023044231) (lf 974911) (lf 11208302727)) (node (lf 10403111055) (lf 14564368533) (lf 15435874332) (lf 10403111055)) (node (lf 279249568330498086) (lf 15504007367) (lf 737344) (lf 279249568330498086)) (node (lf 136351858475188) (lf 139104664576181) (lf 136351858475188) (lf 136351858475188))) (node (node (lf 11476787339) (lf 1663051) (lf 3244397) (lf 11476787339)) (node (lf 1876149) (lf 1777753) (lf 1335402) (lf 1876149)) (node (lf 132503030849709) (lf 59930565173323) (lf 16644595832) (lf 132503030849709)) (node (lf 1548349) (lf 7986798647) (lf 1548349) (lf 1548349))) (node (node (lf 13892706439) (lf 423382350740144198) (lf 868368) (lf 13892706439)) (node (lf 8486322021408760414342) (lf 68725718605853) (lf 131953073193006) (lf 8486322021408760414342)) (node (lf 8929043885775664726162) (lf 1974447) (lf 131955757547606) (lf 8929043885775664726162)) (node (lf 4228341807) (lf 136904768684216) (lf 4228341807) (lf 4228341807))) (node (node (lf 12282159251) (lf 1080978823360118984) (lf 15435874328) (lf 12282159251)) (node (lf 102815948431499) (lf 860261) (lf 138550679928886) (lf 102815948431499)) (node (lf 101717107957911) (lf 4501537042520553046098) (lf 16913309820) (lf 101717107957911)) (node (lf 1679561) (lf 139104664527069) (lf 1679561) (lf 1679561))))) (node (node (node (node (lf 1204359) (lf 1876181) (lf 139104597278908) (lf 1204359)) (node (lf 14429905047) (lf 118211795902611) (lf 16912449560) (lf 14429905047)) (node (lf 7315234859) (lf 2007269) (lf 12482986042) (lf 7315234859)) (node (lf 101167352037526) (lf 133605898215603) (lf 138553901154406) (lf 101167352037526))) (node (node (lf 13355901063) (lf 7047028807) (lf 8658067521) (lf 13355901063)) (node (lf 1466531) (lf 4353854988144777773078) (lf 16912449564) (lf 1466531)) (node (lf 96218744414351) (lf 66528037642343) (lf 16241279040) (lf 96218744414351)) (node (lf 4501284810151336165402) (lf 9150688575524852891828) (lf 4501284810151336165402) (lf 4501284810151336165402))) (node (node (lf 7453250302387237781643) (lf 113263322349706) (lf 229392) (lf 7453250302387237781643)) (node (lf 56628003266567) (lf 16711885015) (lf 100067235512366) (lf 56628003266567)) (node (lf 1466419) (lf 1941613) (lf 126457662455886) (lf 1466419)) (node (lf 68723839311901) (lf 4722911483303528562744) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 10403111059) (lf 13893198023) (lf 229400) (lf 10403111059)) (node (lf 15637749927) (lf 6376087631) (lf 12214337590) (lf 15637749927)) (node (lf 12685090997) (lf 1974385) (lf 15435874394) (lf 12685090997)) (node (lf 576496490592567344) (lf 8255332459) (lf 576496490592567344) (lf 576496490592567344)))) (node (node (node (lf 1335435) (lf 118211393167559) (lf 1056887) (lf 1335435)) (node (lf 50031738724379) (lf 1089987672217763986) (lf 12482723868) (lf 50031738724379)) (node (lf 12685025453) (lf 531481937547378726) (lf 131953878499386) (lf 12685025453)) (node (lf 66524816023607) (lf 133605831098546) (lf 16912449642) (lf 66524816023607))) (node (node (lf 13423149193) (lf 15638012103) (lf 3162371) (lf 13423149193)) (node (lf 1417379) (lf 119311441748119) (lf 1335360) (lf 1417379)) (node (lf 792729753094504590) (lf 136904835915945) (lf 14362894422) (lf 792729753094504590)) (node (lf 103916399583387) (lf 8121147495) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 13691363466) (lf 14832738507) (lf 12482723856) (lf 13691363466)) (node (lf 127005875314855) (lf 1117012018962530504) (lf 113261375242286) (lf 127005875314855)) (node (lf 133602945179827) (lf 139104396091565) (lf 136353267253326) (lf 133602945179827)) (node (lf 138551150198964) (lf 136905641238745) (lf 138551150198964) (lf 138551150198964))) (node (node (lf 14161240211) (lf 1712209) (lf 12482723864) (lf 14161240211)) (node (lf 15637881001) (lf 1810641) (lf 12214550582) (lf 15637881001)) (node (lf 16443220149) (lf 16175177937) (lf 16643981402) (lf 16443220149)) (node (lf 1630403) (lf 8255266875) (lf 1630403) (lf 1630403)))) (node (node (node (lf 873787397950750854) (lf 127007083520135) (lf 1007711) (lf 873787397950750854)) (node (lf 1269911) (lf 16443416787) (lf 14362001436) (lf 1269911)) (node (lf 8707709976289488486540) (lf 128108608643271) (lf 1597504) (lf 8707709976289488486540)) (node (lf 136901614297269) (lf 136905641320661) (lf 136355683172466) (lf 136901614297269))) (node (node (lf 11476770955) (lf 15638143177) (lf 3326245) (lf 11476770955)) (node (lf 1876137) (lf 118761685926038) (lf 14362632278) (lf 1876137)) (node (lf 62126769446959) (lf 8855486620552901755048) (lf 1597546) (lf 62126769446959)) (node (lf 103366643826842) (lf 7986896983) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 11745222795) (lf 14832738445) (lf 14362001424) (lf 11745222795)) (node (lf 127005875298439) (lf 4501428942933745811482) (lf 15369355310) (lf 127005875298439)) (node (lf 133602945163411) (lf 1080994217999302828) (lf 15369683030) (lf 133602945163411)) (node (lf 4362592311) (lf 136905574121688) (lf 4362592311) (lf 4362592311))) (node (node (lf 14228553877) (lf 16174948559) (lf 14362001432) (lf 14228553877)) (node (lf 58827026554891) (lf 63229100089443) (lf 131953610063926) (lf 58827026554891)) (node (lf 4353710855362368028694) (lf 1085497268139327664) (lf 16108003440) (lf 4353710855362368028694)) (node (lf 1646787) (lf 4722929499901061333052) (lf 1646787) (lf 1646787)))) (node (node (node (lf 10134610055) (lf 7896134315035445444742) (lf 778303) (lf 10134610055)) (node (lf 10335993998) (lf 16443482325) (lf 868380) (lf 10335993998)) (node (lf 279249568330498062) (lf 15504007335) (lf 1876032) (lf 279249568330498062)) (node (lf 136351858475176) (lf 139104933028053) (lf 136351858475176) (lf 136351858475176))) (node (node (lf 13624270987) (lf 58829979639883) (lf 3342701) (lf 13624270987)) (node (lf 1026919682631073954) (lf 66526426882073) (lf 16107462768) (lf 1026919682631073954)) (node (lf 97318457409704) (lf 549498535348551754) (lf 16913031292) (lf 97318457409704)) (node (lf 35738222026781) (lf 7986667575) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 13892968591) (lf 423382350740144142) (lf 16107044880) (lf 13892968591)) (node (lf 8486322024707295297670) (lf 16980353237) (lf 133052584837166) (lf 8486322024707295297670)) (node (lf 8929061900174174208146) (lf 1892559) (lf 133055269191766) (lf 8929061900174174208146)) (node (lf 4228309039) (lf 8389615731) (lf 4228309039) (lf 4228309039))) (node (node (lf 14429642899) (lf 1728595) (lf 868376) (lf 14429642899)) (node (lf 102816082649227) (lf 893029) (lf 12482773050) (lf 102816082649227)) (node (lf 101717107859607) (lf 4501537042520553046066) (lf 15435907174) (lf 101717107859607)) (node (lf 1745097) (lf 139104664527037) (lf 1745097) (lf 1745097))))) (node (node (node (node (lf 1335431) (lf 1026937276964864194) (lf 139104060407996) (lf 1335431)) (node (lf 118209782145159) (lf 133605092909203) (lf 1335324) (lf 118209782145159)) (node (lf 11879686315) (lf 1892455) (lf 15369453626) (lf 11879686315)) (node (lf 100617260679318) (lf 134156727894226) (lf 16107044970) (lf 100617260679318))) (node (node (lf 13356032135) (lf 7047094345) (lf 8658034801) (lf 13356032135)) (node (lf 1859747) (lf 4353854988144777674774) (lf 11678277678) (lf 1859747)) (node (lf 11745452199) (lf 108807751488355205353373736) (lf 16643981376) (lf 11745452199)) (node (lf 4501275802401721630746) (lf 9298262528114529304756) (lf 4501275802401721630746) (lf 4501275802401721630746))) (node (node (lf 1155085) (lf 7315497035) (lf 1335312) (lf 1155085)) (node (lf 100617059377319) (lf 136903762043081) (lf 102266258800686) (lf 100617059377319)) (node (lf 63225878470707) (lf 68727060930667) (lf 13825294414) (lf 63225878470707)) (node (lf 139100906021045) (lf 4722911483303528431672) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 12013723795) (lf 13893197967) (lf 1335320) (lf 12013723795)) (node (lf 12416589993) (lf 6376054863) (lf 13087719478) (lf 12416589993)) (node (lf 12416622741) (lf 62129722695761) (lf 868442) (lf 12416622741)) (node (lf 576496490592534576) (lf 8255332443) (lf 576496490592534576) (lf 576496490592534576)))) (node (node (node (lf 1597579) (lf 113812943986823) (lf 1056863) (lf 1597579)) (node (lf 12550627475) (lf 1089988771729391762) (lf 524316) (lf 12550627475)) (node (lf 15906250925) (lf 531481937547149350) (lf 133053390143546) (lf 15906250925)) (node (lf 66524279136281) (lf 2007157) (lf 133057014022256) (lf 66524279136281))) (node (node (lf 5033287691) (lf 14564335817) (lf 3350935) (lf 5033287691)) (node (lf 1482915) (lf 119311441649815) (lf 1597603) (lf 1482915)) (node (lf 1450033) (lf 136905372803273) (lf 1597530) (lf 1450033)) (node (lf 102816351084699) (lf 8121147479) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 1171471) (lf 15906480331) (lf 524304) (lf 1171471)) (node (lf 100617059360903) (lf 51133398278219) (lf 117659421818926) (lf 100617059360903)) (node (lf 133603213615283) (lf 132507057627309) (lf 138552290541646) (lf 133603213615283)) (node (lf 138551150198956) (lf 136905641238713) (lf 138551150198956) (lf 138551150198956))) (node (node (lf 14161436819) (lf 62127843434513) (lf 524312) (lf 14161436819)) (node (lf 1400875) (lf 1777873) (lf 15369420854) (lf 1400875)) (node (lf 1499191) (lf 16175145169) (lf 16912449626) (lf 1499191)) (node (lf 1663171) (lf 8255135803) (lf 1663171) (lf 1663171)))) (node (node (node (lf 1105927) (lf 127008023109831) (lf 1007679) (lf 1105927)) (node (lf 1269903) (lf 14832836821) (lf 737308) (lf 1269903)) (node (lf 1433647) (lf 15638257863) (lf 13825065024) (lf 1433647)) (node (lf 136901614297257) (lf 136905641320629) (lf 138554706460786) (lf 136901614297257))) (node (node (lf 13624254603) (lf 14564270217) (lf 3178857) (lf 13624254603)) (node (lf 1482925) (lf 118761685827734) (lf 1335386) (lf 1482925)) (node (lf 62125695688721) (lf 9150634525732254580904) (lf 16107724912) (lf 62125695688721)) (node (lf 103366643761306) (lf 7986896951) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 13892706443) (lf 8707854109071898132620) (lf 737296) (lf 13892706443)) (node (lf 6715398561535624495238) (lf 4501428942383386017818) (lf 126455514972206) (lf 6715398561535624495238)) (node (lf 133603213598867) (lf 1974503) (lf 126458199326806) (lf 133603213598867)) (node (lf 4362592303) (lf 136905574121656) (lf 4362592303) (lf 4362592303))) (node (node (lf 1237015) (lf 16174948557) (lf 737304) (lf 1237015)) (node (lf 102816082665643) (lf 1035953273856082082) (lf 133053121708086) (lf 102816082665643)) (node (lf 4353710854812276670486) (lf 1990771) (lf 16242221170) (lf 4353710854812276670486)) (node (lf 1679555) (lf 4722929499901061201980) (lf 1679555) (lf 1679555)))) (node (node (node (lf 11208351879) (lf 8486430125394151096454) (lf 576527830432333886) (lf 11208351879)) (node (lf 319523) (lf 9003002018649834406036) (lf 16107044892) (lf 319523)) (node (lf 279249568330465294) (lf 15503777959) (lf 15435874368) (lf 279249568330465294)) (node (lf 136351858458792) (lf 139104933028021) (lf 136351858458792) (lf 136351858458792))) (node (node (lf 11476885643) (lf 113813212455051) (lf 3252619) (lf 11476885643)) (node (lf 1368103) (lf 14564384981) (lf 16241680498) (lf 1368103)) (node (lf 131953275027628) (lf 549498535348551722) (lf 117661569302606) (lf 131953275027628)) (node (lf 68723839311931) (lf 2039929) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 927837190347636870) (lf 423382350740111374) (lf 16241278992) (lf 927837190347636870)) (node (lf 7046766631) (lf 16980353229) (lf 136351119769646) (lf 7046766631)) (node (lf 12416622771) (lf 1892527) (lf 136353804124246) (lf 12416622771)) (node (lf 292768064666533936) (lf 8389615723) (lf 292768064666533936) (lf 292768064666533936))) (node (node (lf 118209782145171) (lf 63228026216531) (lf 16107044888) (lf 118209782145171)) (node (lf 783720904639398026) (lf 1876195) (lf 13087752250) (lf 783720904639398026)) (node (lf 100617327796375) (lf 4501537042520552914994) (lf 131956831289446) (lf 100617327796375)) (node (lf 1876169) (lf 139104664395965) (lf 1876169) (lf 1876169))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x166e09b81390991 0x166c2248135089d 0x166e1d6830a8893 0xc422cec13303cd) (w 0x4e40f3459f8186 0xc941d683c28b43 0x75c0ea84c48b47 0x169e0c981e68b4b)) (q (w 0x107a2d4c0e30305 0x6340b845ab875a 0x2fc18645ad83aa 0x16c6061811a8b5f) (w 0x127a2d9c13503cd 0x76c26445b5837a 0xfac1f685048b6f 0x74c0ea84e28b73))) (q (q (w 0xeb41d785568b77 0x160c1dc855e8b7b 0xebc26745bd8b7a 0xef427c45bf89be) (w 0xec427545c1875e 0x13c22e0c5c10abe 0x160a2e1c3ad0762 0x170e2e184f90776)) (q (w 0x17162bf80cd09e9 0x131a2e3c0f30239 0x522e4c1d703a6 0x2722e5c0a502ae) (w 0x6fc0f045cd810a 0x17460b483a88b9f 0xada2e9c1350235 0xc3a2eac229045e)))) (q (q (q (w 0x17661d685d7864a 0x10842edc3250795 0xc7c15b45dd875a 0x17860af81588bbf) (w 0x178e084810b0805 0x522f2c3930715 0x522f3c52d096a 0x131427384a900aa)) (q (w 0x17ae0e981e48bd3 0x17b628283e10a25 0x12de29784b70029 0x17be2b782e30ac1) (w 0x17c6261853d0029 0x17ce28a84ad0029 0x12ae27f84ab0029 0x17d616f82dd040d))) (q (q (w 0x17de17282e70aa1 0xc0c18281cb0805 0x13222fcc0b90176 0x81a2fdc51706c2) (w 0x147428b85fd84e2 0x13ac17184ec8bff 0x155417185628c03 0xc0c18284008c07)) (q (w 0x15841d785988c0b 0x15341d884e88c0f 0x14641de84e48c13 0x139c25480148c17) (w 0x18361de84fa8953 0x2f2307c3dd07ed 0x100a25ac555096a 0x2f2308c303060a))))) (q (q (q (q (w 0x1442261c57b0986 0x10d2309c503075e 0xf62217c0a9085e 0xc141c444358726) (w 0x6ca30bc2ff0c2b 0x6e230cc1b5007e 0x15c2f9461b8076 0x15c02a84cc8c3b)) (q (w 0x28405281868c3f 0x24404784b68c43 0x189602a809c8c47 0x187428b46278122) (w 0x7b40f882b88c3b 0x18ae0ee84c88c53 0x18b6048808f0029 0x149a317c05d0139))) (q (q (w 0x1492318c4e50762 0xe22319c519076a 0x108429346358726 0x9dc1784637884a) (w 0xe7419785f5040e 0xb4a31cc3d907b6 0x10a42af463b84fe 0x18fe1c983d48c7b)) (q (w 0x1906213842b0a4d 0x190e2ad83290aad 0x159a110c1ed0441 0x19162dc850b07de) (w 0x191e2c0827f0ac9 0x19260df81bd0949 0x126a325c3dd083d 0x143a326c509037a)))) (q (q (q (w 0x1492327c4a1037a 0x1382328c51b04fe 0x52329c489038a 0x146a32ac4a70996) (w 0x5232bc51905c6 0x52310c6290c42 0xe1a259c52b0966 0x36232cc2ff060a)) (q (w 0xecc2ae465b8142 0xc141eb465d8772 0x5440c1465f8602 0x198e1c883c68cc3) (w 0x692332c1c503c5 0x66a333c1c101e6 0x16720cdc19d0166 0x24a0cec41d081e))) (q (q (w 0x67422b4669800a 0x19b61a383f28cd7 0x52337c14506f9 0x176a338c08300fa) (w 0x7040d24673881e 0x57c0b281b48ceb 0x10cc220842c8cef 0xc42000c0a90002)) (q (w 0x4cc08f40a9817e 0x10ce0e281e4885b 0x5d233cc34707f1 0x62c0ba467b831e) (w 0x19fe0dd81e28cfb 0x1a060c5818d0905 0x137a341c2f50685 0x5d2342c51101e6)))))) (q (q (q (q (q (w 0x7041fb46878186 0x1a2e061811e8d13 0x5c2346c18d03cd 0x6f40f1468f8186) (w 0x1a4e20e840f0d23 0xe9234ac14702e1 0x1dc0ba46978532 0x101c0b684008d33)) (q (w 0x1a7617a859e8d37 0x101a34fc1bb03c9 0xe442a746a1853a 0x1a9613a82f08d47) (w 0x1a9e02d805d0ca9 0x1aa620e840f0b41 0x1aae26d813308b9 0x1aaa356c117026a))) (q (q (w 0x106433946ab8892 0x1124079811a8ce7 0x1ac60c785268d5f 0x1ace1b0835d01b9) (w 0x1ad602d80230139 0x1c40b3829b00e9 0x1b413282b882cf 0x99c04e8041002a)) (q (w 0x195c04284ad0a2a 0x1ae6172851a8d6f 0x1ade35b86bb8a2e 0x1af6161820d056d) (w 0x60c1c48169033d 0xbdc35a809302a6 0x1400184ad051a 0xa4416280cb01aa)))) (q (q (q (w 0x195c01382b70572 0x147428a86b70046 0x17fa35bc6b90a2e 0x145412c826b0baa) (w 0xae4148801f0d6e 0x8c32b8027056e 0x9a404e46b78d76 0x21435c85170572)) (q (w 0x16a432d46bf8cae 0x148c35785208b53 0xd641b085fb0d5f 0x107435f862d09fa) (w 0x1adc05f84ad0a2a 0x1aba35fc6b90a2e 0x2fc20e84c906b2 0x12b431684fd0a2e))) (q (q (w 0xd8435c86b70a2a 0x362357c6b90a2e 0x1bc0c180e306ba 0x1abc04e861d00ba) (w 0x195c25680850d7e 0x36635c85170d6e 0x145c28a82730bfd 0x1abe0e0848e8bff)) (q (w 0xae21e2c3250789 0x81a35bc023004e 0xd8406e46bf852e 0x7c013826a8d83) (w 0x145c02d861c8d87 0x1b1601382b68c3b 0xb9428b86b30046 0x195c25682bf0a36))))) (q (q (q (q (w 0x1b0c36046c781b2 0x12b428b85ff06ba 0x149a360c6c701b2 0x1ae436046c78cf6) (w 0xe441ea85268d83 0x176429346c9871e 0xd6c071852307b6 0x37406d822b045a)) (q (w 0xc7c132851f043e 0x36405f84ad0a2a 0x37601382090d82 0x145a0a1c0b70285) (w 0x36425686b90d66 0x149c0c7867284cb 0xaec16285d988de 0xd6415b851f0a46))) (q (q (w 0x364272865706ba 0x1aec132802301ba 0x107420a867481b3 0xafc161820681bb) (w 0x19d608681ca84cb 0x6240c7818509c9 0x10428a82448d67 0x1b2e10c82b88d83)) (q (w 0x147c366c6730a45 0x149c359835d06b2 0xbc415d82c508de 0xb8c126824b0a32) (w 0x1454360851b0486 0x19ea125c04101b2 0x81a33dc41d0832 0x92c04e46c18596)))) (q (q (q (w 0x1b3e1c8837a8497 0x67a125c2670495 0x198c29442678162 0x92e12586ba8da3) (w 0x9ac1388265056d 0xb142ec84e48d77 0xbc40c385230576 0x17fc1ae851f06b2)) (q (w 0x187406c806f050a 0x92c17185190d76 0xb9428b85150a3a 0xb8c28c82b90a36) (w 0x1acc2ee424b8a36 0xb7c23785270a52 0x148c15d8265058a 0xd7428f8359056e))) (q (q (w 0x36428e85150a2e 0x92e32b86b90496 0xf541ed8169074d 0x37607980dc850b) (w 0x149c35983590d99 0xbc415d82c508de 0x145c1ae851f01b2 0x146c171851905ca)) (q (w 0xb94134851681b3 0x123a2ecc24b0a36 0x18b429084fd01ba 0x14a42ec809d0116) (w 0x86426480d90bea 0x145c28c83610d7a 0x145428d82e505c6 0x36612584ad0a3a))))))) (q (q (q (q (q (q (w 0x3760a080b1027d 0x145c06c82630495 0x30c18640d98d72 0x5060738198827f) (w 0xc3c0c4832307b5 0x1b1c20e841902ea 0x85c28f85fb0186 0x1dc20e84190412)) (q (w 0x364237808509ca 0x92e28d82e50a2e 0x6622ecc0c30cf5 0xe24199867b82be) (w 0x149c1c983d507b2 0x81c17b851f0bb2 0x17ec1ae828d05c2 0xacc1358293049a))) (q (q (w 0x1dc28e82f10496 0x187425685150a2e 0x214272807d05ca 0x92e06c851b08de) (w 0xabc132823f04d5 0x19c428b851d0496 0xb9430e84ad0a2a 0x92e06c851b00fa)) (q (w 0xf541ec80ed0669 0x147c2ec8527095b 0xacc14a85fb06ba 0x21427280770a3a) (w 0xafc13980d908de 0x145c12582750bfe 0x92c131851b05ca 0x36628d82e50a2e)))) (q (q (q (w 0x195a125c2f30679 0x9cc2fe40d981b2 0x11c42ec853a8bfb 0x1dc04282c509ce) (w 0xd7431482b30a66 0x14b41b0865503da 0x3c009852f05c6 0xb8c2f345d98012)) (q (w 0x16a40c34657896e 0x11c423380148ce3 0x17660f885d888cf 0x1ae62a182e50ac5) (w 0xe2c35dc38f078d 0x1b361af82f68d8f 0x1b4e1ff816d0751 0x1b562a682e50ad9))) (q (q (w 0x12ca055c0ab0029 0x81a36bc4b705ca 0xc1414246d984f2 0xb9427446db87aa) (w 0xb9423b46dd89da 0x54c0c346df88e6 0x1504171853e8dc3 0x6240c045f78bee)) (q (w 0x1b960a981b88dc7 0x101a373c38f07ed 0xa6420046e98376 0x1bae13b836d040e) (w 0x1bb628182e30a09 0x1bbe20e840f03cd 0xd6422981330999 0xb8c2b246f18d56))))) (q (q (q (q (w 0xb8c26846f38aae 0xb8c23b46f5899e 0xb6c1fc46f788ea 0x105420783470df3) (w 0x1bf619983d48df7 0x1bfe2ad82e30ad1 0x87217bc2ff05ed 0xa741c3421d8456)) (q (w 0x1c0e0de85ea8e03 0x132c31684c70912 0x102c0f144a7894e 0xfac26c462d882e) (w 0xf5407683d88e0b 0x1c261f585688e0f 0x107a385c1530719 0xb1415a470d8756))) (q (q (w 0x199621286648e1f 0x1c460b183830749 0xcf2389c42b083d 0x1b0238ac3df068e) (w 0x9dc36c46c18592 0x1c5e11e83428db3 0x1c660b1816d0365 0xf2a38dc2170571)) (q (w 0x54c1c4471d8326 0x1c861f084d08e3f 0x196a391c077054d 0x82c153472581c2) (w 0x168e2d184da8e4f 0x2722cdc3250b35 0xdcc1ea472980ae 0x1cb61f0841e8e57)))) (q (q (q (w 0xbc2397c2e5083d 0xb6c244473184f6 0x1cd61dc841e8e67 0x96a2d1c5a309ad) (w 0x9415a47378416 0xaf423447398566 0x1ce410f82b28e77 0x1cfe16284ac8e7b)) (q (w 0x13223a0c2c505e1 0x8c32d47438b92 0x1d1e0c081830e8b 0x6040c180b30e89) (w 0x1d2614a84ac8e8b 0xbc23a5c20b0545 0x81c3a6c25304a2 0x1d223a7c283058a))) (q (q (w 0x13223a4c2070d82 0x1a40c1471d8e3a 0xe5c0a683888ea3 0x1d5619483d48ea7) (w 0xb4a3abc29507a9 0xe4c20047598116 0x1d761e881828eb7 0x13223afc6530991)) (q (w 0x39419a47618b4a 0xea23b2c3db0ec7 0x1d9e1c3838d02c6 0xc941d684270785) (w 0x1da622481e48787 0xc2c18880df064d 0x1dae162873c81bf 0xb523b6c20b0615)))))) (q (q (q (q (q (w 0x1cf23b7c3ef011a 0x54c2d24771857e 0x2142d247738b92 0x1dde16e84008eeb) (w 0x108427087798732 0x1df62fa84008ef7 0x107a3bfc2170565 0xaec2d147818846)) (q (w 0x1e1602f809c8f07 0x107c3c3c7730991 0x1e2e2d184de8f13 0x1e261d682e50f11) (w 0x79a3c6c20904bd 0x1da4264478f8316 0x1e4606581868ed3 0x57217bc0a705ed))) (q (q (w 0x28406b415d814a 0xa2e0f8828a81af 0xe9a1d2c3050749 0x29c17c43a7860a) (w 0x88e0f6822285f3 0xa320adc0a502b5 0x28c07f428d83e2 0xa260f8828881ff)) (q (w 0x36a147c1f1051d 0x7b410f40db8142 0xe8e18283a2843f 0x17420acc0a502b1) (w 0xc141d445d1860a 0x40605181008753 0xd52121c1ef0485 0x7bc12043558606)))) (q (q (q (w 0x7be0f782448483 0xce2122c3010669 0xc0c1a943358602 0xcde18083368673) (w 0x1a9a1a9c0a50bc1 0xc1434b45e180ae 0x1a9e05386cc8d2f 0x1c4210ec1ed0439)) (q (w 0xa7436946cd860a 0xbee17d83268da7 0x173a193c2fd0691 0x64c359434983a6) (w 0x199e1f186668b9f 0xb42359c2e90dd5 0x197c31c46eb87c2 0x192e212864a8c73))) (q (q (w 0x10c2388c3bd083d 0x10fc21c44318882 0x28605080148873 0x52057c0af0029) (w 0x28c00a40a7814e 0x29605280148147 0x52056c0ad0029 0x12fc00a443f8972)) (q (w 0x12e625e80148883 0x52243c4870029 0x12ec00a44bd8982 0x5622380148977) (w 0x2f2003c0070179 0x4405e400d801a 0x2f625780bc8023 0xbe2223c1f305ed))))) (q (q (q (q (w 0xbfc35342f985fe 0x12fe14a86cc895f 0x29a260c3050da5 0x14c405e40a783e6) (w 0x10fe299843e817b 0x12e2220c5390881 0x124424344b98a6e 0x12f629d84bc890f)) (q (w 0x5225dc5350975 0x10941a4401588a2 0x11461d885ac8693 0x1aca298c1db0ccd) (w 0x93417845ad84f2 0x1a9e2d584de8ccf 0x107a359c23d0e6d 0x136426883eb0dea))) (q (q (w 0x1b3621084d7075a 0x1b3415982630e79 0xbc427084df0f0e 0xa641cc8395053a) (w 0x132c17b838d070e 0x1b4e1f5841e8d9b 0x133c1dc873789b2 0x132c26a82070506)) (q (w 0xdb426d479389ae 0xf523bdc77b084e 0x137c3a4879586de 0xe243c387930ef6) (w 0xa4414a86f505e2 0xbdc36682930506 0x134426584d5040e 0x9d435984cc8d9b)))) (q (q (q (w 0x1e1c1c4477b84da 0x61a3c9c4cb05ee 0x1c0524797803e 0xeb439b4799801a) (w 0x132c17b83868f37 0x1bc4253809c8f3b 0xac410c84cd0bc2 0xbc4264824d04d6)) (q (w 0xb9426682710bc2 0x1382253c06f0f36 0x1df40c984db0bba 0x9ac12784c906b2) (w 0x1b4c17284cd0bc2 0xaec15582ef08d2 0xe24037828b094e 0x136426582f709aa))) (q (q (w 0x1e4c26886cd0402 0x137c3ce84d7075a 0x177611e82d0894f 0xb641f58359099a) (w 0x13323c9c27705e2 0x1e7e172879b86b2 0x1354256827d0f26 0x13123c9c4d90d9a)) (q (w 0x1bc15280790ce2 0x11a41dc800500d2 0xb1426786f50516 0x1e7413e87930576) (w 0x1b3410084d7094e 0xd2c3be44a789a2 0x108421384e109b6 0x13223c9c4d50996)))))))) (q (q (q (q (q (q (q (w 0x1e86270879d884a 0x1bc145874f0efa 0x137c10084d50996 0xbdc1c383890f26) (w 0x129e36684a70996 0x1d3e145806f0711 0xbc413887890999 0x13541c6876705be)) (q (w 0x12223c4c4df0402 0x13641f582d90d12 0xbdc3c4468989c2 0xfac36684d70996) (w 0x9c41b1478989b2 0x1cbc266479384ee 0x1e1c3c183590e5f 0xfac26582f7071a))) (q (q (w 0x137c1d6838f09b2 0x1344253878909ae 0xfdc0e284c88f13 0x13441f582d90912) (w 0xe4c270838f09b2 0x133a3d1c4a70f12 0x133439e82e50d66 0x1e8c178826d04e2)) (q (w 0x132c26c84d109ae 0x1bd439a47a38d9a 0x1e1c3d182c5099e 0x135c26582f7071a) (w 0x1e2426c84d107d6 0x60404087248e6b 0xfc07f47258306 0x6d40d980b70f13)))) (q (q (q (w 0x1e8e2fa84c10752 0x1e9600280690ce1 0x6d43d3c10903a1 0xe5c169808b0dca) (w 0xbc416c85f50f46 0x135426587430ec2 0x9f426c84d107d6 0x8043c9841d0706)) (q (w 0x1ea636684a70e6a 0x61c0b480e3033d 0x1d8416682ad0306 0x6d408480fe8f57) (w 0x2c03687ad8372 0xb1414587430f5f 0x1b3410087a90f56 0x1ea625387350706))) (q (q (w 0x1e8e26584d50f45 0x17d43d18689098d 0x134410084d50996 0x1cba344c383071e) (w 0xeb434482f104e2 0x13441f584d709be 0x1ea4253873509b2 0x1d7c1fb46898d9a)) (q (w 0x136426883eb0e5f 0x7923d1c2d909c2 0xeec20f47ab8de2 0x17aa3d9c4c50f63) (w 0x1e4c17847b5837e 0x1b3434483930f46 0x1b4a344c4a7071e 0x137c1d687830f3e))))) (q (q (q (q (w 0xe3c26c84d109ae 0x1e0e34487a9094e 0xa9403c87a50989 0x1bd414584690772) (w 0xaec3c182c5099e 0x1cd413e83830d12 0x129c366820109ae 0x137c21484c88d13)) (q (w 0x1b341c987a08d9b 0x1e0e11e82d68e6b 0x129e25387350d11 0xe32344c2930e01) (w 0xa2a380c389052a 0x8f438a47358f5e 0xd741ab84cd09b6 0x16fc18983d48f27))) (q (q (w 0xd7426643138542 0x1e8618d82b28f3f 0x1384268879309b1 0x1dfc266479385e6) (w 0xb743c986888f47 0xe2c14c87308f27 0x1e4c12c83570f0e 0x132c25384d5040e)) (q (w 0x133c189841e8f53 0x107a189c3eb0f42 0xafc36087a18b7e 0xfac26a84cb0626) (w 0x1ede1d7841e8627 0xacc3dcc20904b5 0x9b43dbc7b7099e 0xa641ca82f109be)))) (q (q (q (w 0xfac11e87a90626 0x81c3c984d909a2 0xc4e25384cb09aa 0x1c5626c871509b5) (w 0xc4e25383130f3d 0x1334268823d0f6d 0xbc4136839509be 0x1c043c982990f0e)) (q (w 0xe1c1cc84e107be 0x135410384a70626 0x1e823cfc4d90996 0x1e1c1ef879f0efe) (w 0xa641cc839509c2 0x13641898701070e 0x129c26584d5040e 0x1e7e1ab827a8627))) (q (q (w 0xc4c14882f1094e 0x132c26a82070f26 0x44c1aa4313894e 0x1ddc3d4c4050f27) (w 0x129c1ae83128f6f 0x133417284d08627 0xc4c3dec35d0f77 0x70437c4313894e)) (q (w 0x20403d80a68df3 0xfc43af83f88f7f 0xd1c1f582d907f3 0xd1c39983f88ebf) (w 0xfe61f5835709b6 0x169a3e0c35709b5 0x129a3e1c4690892 0xa2a1fcc4d907f2)))))) (q (q (q (q (q (w 0x1c32a47c580d2 0xe2a3e3c00d0022 0xd1412547c984fa 0x13240c983c68f97) (w 0x11a43be82bd071e 0x135426582f104a2 0xb3420d831305be 0xc4c267820109be)) (q (w 0x1e1c39a838a859b 0x80416683930e86 0x16fc39b42cd8626 0x1cd61fc84e1059a) (w 0xd2c0dd876909b5 0x1cd41c9875b080a 0xfe427082df059a 0xd443c442cd8626))) (q (q (w 0xb7c20381b50366 0x60c066819e8e6b 0x1cd40e380850dc2 0x129c3b087430f0e) (w 0x1da61d8841e8e6f 0x131a39ac1530e69 0x1da426287350d22 0x64c1f584890cfe)) (q (w 0x137c26c87370992 0xfe4270831308d2 0x9443a04691859a 0xb7c16686910eb6) (w 0xb3618983f909c2 0xc4e0aa807b0305 0x13421fcc3ed083d 0x86c15c42cd859a)))) (q (q (q (w 0x129c3de82cc8d23 0x1cd621584c8859b 0xb3625387c1059a 0x1362253c2f506f5) (w 0x132c39e84cf0ef6 0x9d426682e509ae 0xf9c16c872e8e6f 0xb3426e839109a2)) (q (w 0x135410382dd09c2 0x1362397c4df0996 0xb943d147698cda 0x12b23bdc4d10dea) (w 0x1354103829d052e 0x1baa3bec72f0996 0x13642668787847a 0xaca3c4c27f06ba))) (q (q (w 0x138218bc4cf062e 0x1df41ea83170f12 0xa4c16e829705b2 0x135410384d1053a) (w 0x1cbc16684dd0996 0x1bd43bd873e862f 0xa741498297062e 0x1cbc26584d5040e)) (q (w 0x1dee17a876c862f 0xecc1ac84d9099a 0x133c1ac876a8efb 0x13741ea83230efa) (w 0x1d5426b8293059a 0x81c14e8297062e 0xa5e39784cb09aa 0xb441bd833b07e5))))) (q (q (q (q (w 0xcee04682d2862f 0xdfa1f9c3e7083d 0x7141fb472f828a 0xe441f382db0efb) (w 0x20403d86548f13 0x1ef614b87308f47 0x1c723e0c7c30991 0x9ec1ae84d7064a)) (q (w 0xb3426e83ab057a 0xada38ec46909b6 0x1ef413187c3810a 0xa5c178871d099e) (w 0x137c1d5841f0ec2 0x1c7616684dd07ce 0x7a2331c3ab0cc5 0x198c27084050376))) (q (q (w 0x136c26481930892 0x1c7415d829908d2 0xa5c26584d5040e 0x1c7616684dd09be) (w 0x135a3b0c38f06f5 0x1cec151820b06ae 0x1a9426683ab04fe 0x100436784e08e77)) (q (w 0x1cf417a827d052a 0xd5c1b684d909ae 0x13741f383ab0996 0x1ef617886a5059a) (w 0x133a3e6c3570e79 0x1354103873b0f7a 0xb3426e82970996 0x1d2e13f874a8e77)))) (q (q (q (w 0xeac1ab84d70f36 0x133c15d82cd09ba 0x1354103873b057e 0x1c7626f871d0996) (w 0x107a39dc27d0545 0x6240f3479b87ca 0x1f3e1f4841e8f7b 0x1f0238ec71d09a1)) (q (w 0x133435284db083a 0x1aa23e0c4d105ca 0xd1c1fa47d18326 0x1f0415f86f48fa7) (w 0x132c26a82070e3a 0x96a38ec4df052e 0xa5439b47c1847a 0x9ec1ab836f07aa))) (q (q (w 0x135410382c905e2 0x9fc1bd47378996 0xacc17a838f099e 0x98c26b8749095a) (w 0x1cdc35282f106ba 0xb2414b82cd09ba 0x105c26584d5040e 0x1364268871d0836)) (q (w 0x1f561b787568e93 0x134438e82970e6d 0x1f5e3de83d88e6f 0x135c3ecc3b3083d) (w 0x1f6e26e83e706ba 0x1cdc166874909a2 0x1d263d484008e6f 0x1f7627087a9873a))))))) (q (q (q (q (q (q (w 0x1f7437dc1c50df5 0x1344264848909b2 0x1f7616486a509b6 0x1eea3efc1bd03c9) (w 0xa5c38e87370fba 0xa5e26584d5040e 0xa3438ec06f0f49 0x1e960b683a48e6f)) (q (w 0xae23eec3e705a1 0x1e9420347e18042 0x13543e347a58802 0x1f8e13e85dc8f8f) (w 0xb42167c2cf06f5 0x10bc21e47e584fa 0xacc034828c885f 0x1f9e108843d856e))) (q (q (w 0x1fa61cc8283070d 0x1a423f5c39b0711 0x10e421d4691810e 0x10ee10882b28873) (w 0xf0a3f6c3910cd9 0x72407f47ef871e 0x17443a247f18372 0x1c1426847458752)) (q (w 0x1fce10d82b68e0b 0x6dc3fac16102b5 0x84c10347f78372 0x1ebe03787ae8ff3) (w 0xbc413c8277052d 0x7f4114843c8ff7 0x1f9e0fe87e68ffb 0x134426f83e70e19)))) (q (q (q (w 0x54c0c0470d89ba 0x200610887c28fff 0x1e82401c1c90f8d 0x8f412e47a18586) (w 0x135c40084c4900b 0x107c1d683b10b7e 0x1e8438682cd09be 0x16fe382870d059a)) (q (w 0x1fca382c18903c5 0x20c15b470d8106 0x200610982b68f43 0x572403c34b0801) (w 0x20260c3818502be 0x27415b804f0f19 0xb1c16082068f1b 0x202e04387f28583))) (q (q (w 0x1d54406c29d0509 0xcbc142480f8652 0x5f406b481183fa 0xadc190802301c6) (w 0xe7c0ca83d681af 0x6dc035815a9027 0x1f6426e48158366 0x205e0a881868fb3)) (q (w 0xe9a40cc19507b1 0x65c1ed481b82da 0x4f240fc32d103b 0x80414b413d820e) (w 0x2cc1d3482183fa 0xfcc2684823848a 0x9b43dc43f389ba 0x20961a884068f73))))) (q (q (q (q (w 0x10f43dcc7b90e81 0xed4267875f104f 0xa1419484db07e6 0x136411e84dd09aa) (w 0x138441085bf09a2 0x82c21e84ce8ebf 0xc8c36d48298412 0xecc17a88290616)) (q (w 0x136426e875f09ae 0x133a36dc8210b7e 0x17d41f983b5104e 0x137426a84cb0656) (w 0x208426884d9047a 0x1ee23afc5bf0db6 0x133c3f380d70bea 0x1d7c1ed83f3076a))) (q (q (w 0x132c17c84dd09aa 0x16fc26884d9047a 0x10e419340d78db6 0x9241b3810501be) (w 0xc2c19e8343044e 0xecc17a882904b6 0x1b6c1f880d709ae 0x134c26c823d1042)) (q (w 0x13441f385bf077e 0x9410e40d789ba 0x4161d9874a81bf 0xb1426783b5083d) (w 0x137426883e701ae 0x1d741c440d78b7e 0x9261cb8818844f 0x6d21b3c1130809)))) (q (q (q (w 0x1cec1c343f382a6 0x134e1a684028873 0xbc236dc1651005 0x1f0c262473b85c2) (w 0x1d2e1dc83bb099e 0x107a3a7c74f070d 0xcac26b822d0e96 0x16fc06b82cd0596)) (q (w 0x1d760a987468e97 0x1d2e27087210e95 0xf541c7876909c1 0x35c16682cb0e96) (w 0x1c8627087210b7e 0x1fea3a5c17b0f65 0x208439084db05c2 0x35c16682cb03f6))) (q (q (w 0x1ccc26847218b7e 0xd8a390c72109c2 0xf54195832f04b2 0xb3416587210726) (w 0xa8a06bc5bf01ae 0x93c20045bf84fe 0x1cce17a830a8e43 0x1d7e0fe839d0959)) (q (w 0x1da606b87db0999 0x1ece19883290cb5 0x13423d4c7a9040d 0x19c0da47698ed2) (w 0x1f0e0b681b48f73 0x1f6e0fe820d0879 0xad23fdc38f0e9d 0xad2401c28700fe)))))) (q (q (q (q (q (w 0x5840ac4819850e 0x20a60ab81b8904f 0xa32415c1450701 0x1a43bf482d8522) (w 0xdfa417c217056e 0xd2c3d24831871e 0x9443c947a58402 0xf5a3c9c4050802)) (q (w 0x1e2a419c32d032e 0xd523c5c38f0726 0x9fc15248358402 0x20e62de841e906f) (w 0xf7c1ae87d909ad 0x138406b84cd09b2 0x7ec165873a8fb3 0x20842fe87d9059a))) (q (q (w 0x35c26684cb09aa 0x1fb416787148fb3 0xd6426d82f50722 0x1f6426f83ad09a2) (w 0x13641ef835d09ae 0xb3e27080d7099a 0xaec16187fb0b45 0xd7417b83591042)) (q (w 0x137c06b84cd0996 0xb3c26e82cd0fb2 0x137416681fb0e76 0x135441085fd059e) (w 0xb3e06b84cd0996 0x1d3a2d1c3fb07a9 0xb0c1ae82f70f16 0x35c26684cb0576)))) (q (q (q (w 0x1da416682cf1042 0xe243a586bc8e2b 0x20841c983d90e9e 0x1c543b482cd059e) (w 0x132c1ae82f709ae 0x35c26684d907d6 0x135c1f586a709a2 0x35c266835d09b2)) (q (w 0x35c266835909a2 0xb3e1cf83d881af 0x35a17bc79d01ad 0x41426b46a78e6a) (w 0x1cee36680d68e2b 0xe7416e83730801 0xf5426a84cb0db2 0x135426586d9073a))) (q (q (w 0x136c1ab87148e97 0x133c26e84c90856 0x35c16582c5059a 0x1344266873b0576) (w 0xad404281988e2b 0x1f7413e827f099e 0xfec26e837501ce 0xf5411e8393073e)) (q (w 0x136c31c832f09b2 0x13542fa82d90d4e 0x138438a82f10996 0x1b3426884cd05ee) (w 0x1cd426d46a781ae 0x135426585ad0e2b 0x16b617b84e101ae 0x13842d6874b0e29))))) (q (q (q (q (w 0x1b3406b86a705ee 0xd6426d42f781ae 0xbdc06b84c90856 0xbde13886c081af) (w 0x5722d6c299074d 0x1a9e0c0818500f6 0x1b3620b841107e9 0x1c5601180690141)) (q (w 0x13ca39ac219056d 0x3f40db473b87d6 0x1da60c984f88e97 0xd223c5c03f0145) (w 0x71427d43498326 0x19e61ef86788f3b 0x1f3a3ecc13503c9 0x5840dc47cf8766))) (q (q (w 0x3425447fb836e 0x122a41dc4ef0022 0x20ea3cec2df0f3a 0xa441c3483b800e) (w 0xa44145483d8532 0x21060b08404907f 0x12a23e2c2910f89 0x20ea421c091011e)) (q (w 0x55c0da483b89de 0x53c1cb8388908b 0x6cc04880fe908f 0x6dc03581b29093) (w 0x20de1da88369097 0xb2426c23d05a9 0x3cc19f402d81d6 0x203640683d4909f)))) (q (q (q (w 0xa1614288230959 0x208e1598715056d 0x67233ec0c30cf9 0x62c0f148518316) (w 0x21560b081d090a7 0x5fc0dc4857821a 0x216e41682b690b3 0x292365c2190d96)) (q (w 0x58c0ac485d80ce 0xc4242fc38d070e 0x8ac10f486185ea 0x219615c82b510c7) (w 0x1ed2433c0fd0fed 0x3440c248698272 0x19ce0c9867290d7 0x21b623a807d08cd))) (q (q (w 0x2cc071815d0305 0x2437c8090cb6 0x1e3a000c0c50182 0x30c18740c5826a) (w 0x21c617a830c8f1f 0x21ce11a822d056d 0x1f7e20e840f0fbd 0xf6438381650331)) (q (w 0x206e1ff881a90eb 0xae415a802110c5 0x21bc00f880890c7 0x21e61e6840090ef) (w 0x21ee040807b0bcd 0x2723f8c7f10369 0x103c2f5487d90f6 0x604040885c90ff))))))))) (q (q (q (q (q (q (q (q (w 0x214437b4881830a 0x214617180d908ae 0x6f4441c13303c9 0x1bb422b849701b2) (w 0x103c03d818302a2 0x20941d346ed883a 0xf5c17582c90d82 0xc8c192856d07b6)) (q (w 0x1bfc17a830d0a5e 0x15ac00383590ace 0x24c3ae81ab0292 0x1ad406586f30306) (w 0x1bb425b80d50046 0x21442768881017e 0x14bc2fb86030832 0x15b2376c11705c6))) (q (q (w 0x167422b46f38b4e 0x20403d865690a3 0x15ac1c8856e8caf 0x62442880d88723) (w 0xb8c20e840f0dda 0x8fc110826a8ddb 0x180c36082cb10a3 0x22162fb80570006)) (q (w 0x1dde1c987770e9d 0x4cc20e840f0f79 0x221e06c82e308ae 0x222606c82e30cd5) (w 0x32110c22d0441 0xfec1ff839f022a 0xdc10382e10666 0xa74135823f0086)))) (q (q (q (w 0x180c44282f107b2 0xc11085f700ae 0xe3c0e287d2847f 0xbbc3af84ad0ade) (w 0x37411f85fd04e6 0x103c2b383590dfe 0x17dc2978603082a 0x15b41ae80d9092e)) (q (w 0x1bb408b88890326 0x36417186f70bee 0xd74442423f910e 0xb8c29783db05de) (w 0x8fc44385f70dda 0x115c37b81330de6 0xb8c20e840f01b2 0x1bb620e8664847f))) (q (q (w 0x17dc11f83610de9 0x1bce3de83da847f 0x1c7a1bec2f506f9 0x82c12f47d38726) (w 0x169431584e4910b 0x18ae34780d68b4b 0x1a3e27683bd0aa1 0x1102443c42b0b25)) (q (w 0x22262bb800d000e 0x141c00680070955 0x4b41af80da9117 0x2236008888a81b7) (w 0x223e18282050e9d 0xa32448c27f06fd 0xb6c33c48938526 0x104433c4895838a))))) (q (q (q (q (w 0x3400885f2912f 0x174244cc51d000e 0x17ca2e8c3890e02 0x8f428d489b80b2) (w 0x226e02a889a913b 0x105c370837f0a49 0x105c1bd489f8836 0x2442f948a18836)) (q (w 0x76c27e48a3811e 0x34406a84c91146 0x76445184fc914b 0x22942d284e501a6) (w 0x16de2db84fc81a7 0x1462452c35d0a2d 0x1462453c51b04fe 0x6ca454c51f0416))) (q (q (w 0x8f413048ab82ca 0x1492457c41d115b 0x22ba458c27d071a 0x72440a48af8416) (w 0x22d6149828a9167 0x1a841d248b78716 0x22e6359851a8d43 0xec04e48bb8a32)) (q (w 0x22fe02c809c917b 0x4b2455c15f1155 0xe8a460c0e701c6 0xb140cf43a38d42) (w 0x3441b0821e8d43 0xad4115806b030e 0x214310806d0572 0x230c18f86709187)))) (q (q (q (w 0x1b415c806b030e 0x17a18fc0850c42 0x231643188c381a2 0x2142e480d30ce1) (w 0x23262578388918f 0x233635088cb82d2 0x233e3a0863f05c1 0xa3446788cb033d)) (q (w 0x7ec0fe822910e6 0x2c31482b7043e 0x231c068886501c6 0x232e18f808502f2) (w 0x232c14888cd0519 0xc7c005862910ca 0x231c06880e3010a 0x5e4463836102f2))) (q (q (w 0x232e13787c0918f 0x16da466c36110c9 0x21cc1ea45b78b92 0x67c28e86a10e7e) (w 0x100c44a851291a3 0x142c286810d021e 0x74c24685051116 0xd84432838311a2)) (q (w 0x2304096835f06b6 0x61c404815f0b6e 0x2c01c803f118e 0xe60428411063e) (w 0x218c037812b030d 0x21402a862100ba 0x16dc1af80390b9a 0x164049809c8073)))))) (q (q (q (q (q (w 0xe400180050b6e 0x7642724039810a 0xc7e01c85bb09fa 0x21922ddc35f1199) (w 0x15400a488b850e 0x5940d848c780b2 0x2336460819902be 0x234635b802710b5)) (q (w 0x234e22781d50895 0x22fa0b3c1670569 0x4a404e48bf8106 0x3f445f80a300fa) (w 0x75427948d5863e 0x232c29148d78a42 0x1882465c41d0a36 0x75427388d9810a))) (q (q (w 0x22fc46a80130be6 0x210a46ac31f01fa 0x23c31085f303aa 0x237613e878291b7) (w 0xb141b082b509d2 0x105c0cd88d709da 0x33c0c348df883a 0x146c46e85fa91c3)) (q (w 0x237c16281d5056a 0x236c470819b11ae 0x3f408b841d082e 0x23540d780950116) (w 0x8dc01648d5863e 0x17a2016c2b70052 0x45c02c889b03aa 0x1542e688cc846f)))) (q (q (q (w 0x22ac0cc45e98122 0xc7c46a82371182 0x9143ab828c919b 0xd7c1ad8213056a) (w 0x54c01686a1033e 0x238406788ab1182 0x2334042862100b2 0x1d5e18f88d50bd2)) (q (w 0x205a466c097036d 0x66a462c005118a 0x17a415a88c5058a 0x23c04e805d11aa) (w 0x66e3ab807d063e 0x66c2f4c06f0371 0xc7c46a8757011e 0x22640eb87c68337))) (q (q (w 0x24446886208eaf 0x9c16282b6918b 0x67c048808f0c42 0x38c0bc88ab0372) (w 0x66c2d28085063e 0x87c3cf82f09157 0xadc010862100ae 0x7f410082910526)) (q (w 0x27440b86e1051a 0x2140c3831f0356 0x7a23cfc19b0b4a 0x1872468c4110d56) (w 0x234428d8521115a 0x188402b821f06ae 0xae4104822b0042 0x274027879f056a))))) (q (q (q (q (w 0x62420e81bb0356 0x2140c3831f102e 0x23343cfc19b0b4a 0x1b22456c31f1156) (w 0x14a413d889f06de 0x75c292840505e2 0xaac10082951042 0x104413e8893051a)) (q (w 0x84c10c8187028a 0x1b8440b80910c42 0x149a1b7c5a5010a 0x106c20885250da2) (w 0x138433184dc8d93 0x1b2420881d709be 0xaec1758697080a 0x86c1b782b50ed6))) (q (q (w 0x188401682190426 0x62445685cd0122 0xc7c40b86e10c52 0x1694042818702be) (w 0xb6455879f0336 0xdbe01d80210c41 0x6bc31086b7030d 0xae41b785cd0122)) (q (w 0x5440b346c9810a 0x59e04286c9011e 0x66c2d2802d0f5e 0x1b8414646c9863e) (w 0x188415b801f0522 0x21404e803b06de 0x66c2d2802d02ce 0x3fa1b7c6c9063e)))) (q (q (q (w 0x89a368c19f016e 0xa4414686d1088e 0x3540718027056e 0x2440d78621030e) (w 0xb40b386c906de 0x66c18f85a5010a 0x59e010809c805b 0x1e120cdc15b0369)) (q (w 0x20c0b3422790ba 0x66e33b819a82cf 0x152a18fc0d5088d 0xd5c223436f8d46) (w 0x1b261c984028d47 0x1014201825306a9 0x1e160e381b28da3 0x1e7e28f81d509e1))) (q (q (w 0x20ee44c81d51075 0x227e24581d5091d 0x146a3e4c38f0f91 0x13ea455c4ed03aa) (w 0x22ea456c52903aa 0x4a40dc48bb883a 0x7ec0fe82e0919b 0x2114036838a91a3)) (q (w 0xf6411a876291ab 0x7f43b248dd87ae 0xa6646e83a70532 0x20123b2c32f06e9) (w 0xfbc19d480585ca 0xdd41ab83368677 0x238e36c82f091bf 0x87a472c27f0701))))))) (q (q (q (q (q (q (w 0x239e146843d000a 0xf4c07682350669 0xf4e16c83f6866b 0x7360e680b7039d) (w 0x73e1ac835d0489 0x23a628882bd08d9 0x7660ec81d309c9 0x23ae23382bd0979)) (q (w 0x1482476c0a11101 0x1bc0ae48bb9176 0x23c60b1838311df 0xb6c0e088970a41) (w 0xd6c28d85290a46 0x225e0d0815d0726 0xc3a479c16303a6 0x27402e85170416))) (q (q (w 0x34428f88f300d6 0x106c0c18185017e 0x704366430f83a6 0x148c2908529068e) (w 0x225a366c35b0726 0x1d8a44bc1d300f6 0x1d8e17888e30462 0xe5429481c107a6)) (q (w 0x147420b84110726 0x74c1c7848f0a2a 0x17ec13788ba87a7 0xa741d386390a46) (w 0x91245dc3d90a2a 0xbc247ac23106b6 0x147c1e988f51176 0x76c44b818101a2)))) (q (q (q (w 0xf6c191830f089e 0x74c28c848f07b2 0x1d8c16c860e861f 0x14a40c081c101a2) (w 0xe7c0b183a10a4a 0x1474208830f0492 0xe3c0e9848f0a2a 0x232a187c3db07b2)) (q (w 0x147c29085fb0416 0xf6c187881f0662 0x74c227851903b6 0x82c3998524861f) (w 0x5ec29085fb1192 0xe861e783230a2a 0x7f41458447070d 0x1ac1ad8809048a))) (q (q (w 0x14641d08187013a 0xe8628f83cf032e 0x149429083230e65 0x145c0c3820b02aa) (w 0xe8444d805d0132 0x76c20d81a10a3e 0xd7c18781d30a32 0x14941c788a0861f)) (q (w 0x9fc28d43a183a6 0x149429082f50742 0x74c1ea835f0a3e 0x7f4100827a8743) (w 0x74c1d0851887a7 0xc3c1ea838f0d9a 0x22e2187c1d3091e 0x17ec290852304de))))) (q (q (q (q (w 0xc3c068851f06b6 0x146415e8527089e 0x7640ed841d0576 0x1482187c1d308de) (w 0x22c28d85fb0f06 0x9f4037889b0b9a 0x21401c82b50306 0x105c0d082bb061e)) (q (w 0x7640ed81d3083a 0xc3e11e858c8073 0x19b21d0c6210bcd 0x8b439e460f85b2) (w 0x111c1c6466d8566 0x68401c85b68d9b 0x24404783a08073 0xf6a399c0850b9a))) (q (q (w 0x19823b1c2b3045a 0x82c430466180f6 0x22860ea84e8912f 0x22e620e84170f05) (w 0x1c2c29c827f0a6a 0x7c41b0852b1086 0x28405385e703aa 0x188c04788a311b6)) (q (w 0x27445dc08b0122 0x17ec1b088a09197 0x3f442e48a1822e 0x146246dc1b5036e) (w 0xbe247ac4eb03aa 0x7cc25742f983e6 0x8fe150823e895f 0x1f1238ac1f10e29)))) (q (q (q (w 0xa7440d47c5855a 0x224e03688929037 0x1ed243dc08510f5 0x443cc47b5884a) (w 0x19e621186788f33 0x169241bc2e3106d 0x21c4704237846e 0x1ace17286b291c3)) (q (w 0x4123fec22f0ff9 0x7fc408410585ca 0x16fe1da85be9023 0x213a43ec5cd10f9) (w 0xb1c3b1484f87da 0x1d9e32c87668ec7 0x1be2331c4210cc5 0xf943f646f987c6))) (q (q (w 0x1d7e102875e8fdb 0x312434c42b10d1 0x197c46e40c583aa 0x1e26210878891bb) (w 0xb5a47bc42507ed 0xb8c16848f985c6 0x23f61f5834291f7 0x247fc1d70239)) (q (w 0x10ac44a4001813e 0x22560eb85b2813f 0x16fa3ccc0bd0f31 0xb1c3ed45bf85c6) (w 0x23560ab88d4858f 0x219a3f6c4270fd9 0x10ac06248678016 0x240617286d2818b)))))) (q (q (q (q (q (w 0x22523c0c3df0f01 0xb1446748958856 0x1e6e1da879a919f 0x90a481c10b06a9) (w 0x141c44649058082 0x1c041d48388911b 0x1f8600e87e08753 0x23da483c0cf1011)) (q (w 0xc3344909838a 0x146a485c09d0cd3 0x27402e8517020a 0x24361ad85b680bb) (w 0x5840c1490f8342 0x153c10585849223 0x245610f82b69227 0x237248bc01d0309))) (q (q (w 0x1b41c6491981a2 0x1ec0aa81869237 0xe4c0828524923b 0xd7c28f81cd0a36) (w 0x1ac02e8524839b 0x4b402ec89b02aa 0x23c406785ba9137 0x14640168183030a)) (q (w 0x16dc0ec8039039a 0x74c0ed85fb0342 0x247e48c8184839b 0x149428d827f1171) (w 0x5e404e83890116 0x148425781d90256 0x6842db802d0a32 0x24860e981db0bf6)))) (q (q (q (w 0x424490889b030d 0x6540cb85191132 0xe40e6891f005a 0xd7c28f81d9121e) (w 0x7360e981a10b6e 0x274035843902b9 0x14640c3820b00ba 0x247c01681951242)) (q (w 0x76401c841d0836 0x12bc0ed85fb121e 0x6842db835f0a3e 0x105c0d3443983a6) (w 0x57436485290d5e 0x22c03580ef0216 0x226402e809d025a 0x6540cb81450a32))) (q (q (w 0xe40c28187005a 0x16dc1af851f03b2 0x5760e681d30342 0x16dc03588f3091d) (w 0x23e20d3c1d30342 0xb428c81051162 0x146c11e81a70306 0x574095809d0116)) (q (w 0x76401c84170872 0x147c25781db0bf6 0x6842db852106be 0x9bc227415d83a6) (w 0x69e105841d04b6 0x1dc04287270a31 0x17ec1af851f02ba 0x68420e841b0b6e))))) (q (q (q (q (w 0x7640e9803903b6 0x76c44e85fa82bb 0xe1a0e6c1d30a42 0x23e4292827d0fde) (w 0x105c045851b020a 0x147c25785270072 0x17ec0d085b706be 0x7360e681d303b6)) (q (w 0xe420e841b0e45 0x16dc1af851f0416 0x74c0ed85fb0342 0x4ac02e81868873) (w 0xe40e68439013a 0x16dc1af851f03b2 0x146a02ec1d30342 0x16ec045827d0f06))) (q (q (w 0x61409580cf013a 0x17428c802d010a 0x107420b85fb0a42 0x6842db81d903b6) (w 0x74c291805d83a6 0x28a0aec15d121e 0x10442ed41cd80f6 0x106c39344398836)) (q (w 0x106c2eb45db883a 0x80414987308baf 0xc741c4472383fa 0x1cc619483d68e4f) (w 0x226e0ed81d30991 0x227644080cf0141 0x76c227826f0bf5 0x9fc47c48b183a6)))) (q (q (q (w 0x3400884bc91e7 0x1482487c579000e 0x146c0e082db0cf2 0x4142fd4921891e) (w 0x146c29486c90a4a 0x43401c81db1242 0x226c1af851f021e 0x39c0ec81951132)) (q (w 0x74c016851902ba 0x148445886b28073 0x74c01c852682bb 0x74c0ed85fa8073) (w 0x2194478891883b7 0x2140c18185019e 0xd9444d81d90342 0x7640ae851883b3))) (q (q (w 0x146c18381db04b2 0xd7c28f415d83a6 0x149c44d81d302ba 0x18a201cc03903a6) (w 0x57600485e710f6 0xe601c83bf00b9 0x148a02ec02d0305 0x226c1ad803903a6)) (q (w 0x74e14a82b48073 0x17420ecc24304d5 0xe8c26941db82a6 0xaf42ed489b869a) (w 0x1d7407087fe9163 0x248602681148ebb 0x248e09681790365 0x1c0068011014d)))))))) (q (q (q (q (q (q (q (w 0x5243cc492585fe 0x24a600880a0924f 0x24ae22f826f0a95 0x20da1c0c2f50701) (w 0x106c154492d80f2 0xa74142492f883a 0x24c616d8678850b 0x6ca499c1c50cf1)) (q (w 0x8c0c1493582a6 0x60a49bc1530ffe 0x8e01180cb124e 0x10121d1c3a30805) (w 0x1afa49cc4bf1126 0xad415c86290456 0xd1c20b833e8457 0x24ee33781b28d7f))) (q (q (w 0xe9249ec2bd106d 0x20d636883a3106a 0x7c48b493f82d2 0x8c411783da922f) (w 0x83e107826a845f 0x8c60a98149074d 0x250641a810f0745 0x6024a1c07f0305)) (q (w 0x334493494581a2 0xfda4a3c183030a 0xf6a1fbc2d30f92 0x1ce23e4c3d70b5a) (w 0xe9e2d683a7052a 0x1c7a4a4c1c70369 0x103c44147c38f86 0x220e23781c5083a)))) (q (q (q (w 0x1194441836108d1 0x10d434048838886 0x21423586ef0312 0xd8437887db0d7a) (w 0x1bdc161846f04b2 0x11e444184850bea 0x21b23edc6df08e2 0x119a436c2a10106)) (q (w 0xe2a441c07b0102 0x1c25d47af8f5e 0x252e2b98011001a 0x253600880070145) (w 0x60c0b280e3017a 0x1c259494f830e 0x25462a18011001a 0x254e2a280c309d1))) (q (q (w 0x35a4aac0390349 0xecc3bd47438e86 0x171e01c85c692af 0x14224acc2f5109d) (w 0xe4c1eb495b820a 0xfb4079834092bb 0x6961f681a48683 0xf541ce83fb11c5)) (q (w 0xeec061869492bf 0x404490469583ba 0x2486028854a8203 0xfa61f483e50a15) (w 0x5ca4b0c3bb0b01 0x13ca0a3c147076e 0x10fa4b1c4e301e6 0x15c40068011000e))))) (q (q (q (q (w 0x2226008888892cb 0x259e27c80c30b05 0x1faa0d1c0390345 0x1ec44e4969829e) (w 0x25b601c841e92d7 0x25be1db83bd0ab9 0x25c6182830107a9 0x974105823d0af9)) (q (w 0x1124291497384be 0x10a42c846ad8d5a 0x7e43b349758856 0xe2a0fcc1f303e2) (w 0x12bc07f497782a6 0x99e05b826692f3 0xfd24bdc3ef05a9 0xe40f143c18782))) (q (q (w 0xe34380828a87eb 0x25fe1ad855a92fb 0x260602780bf0259 0x107a0e0c1c11261) (w 0x17f417849838852 0x261e1a586c0930b 0x262617a835f0aad 0x10124c5c18b03bd)) (q (w 0x10ac4bf498d8726 0x263e2fb841e92ff 0x17dc2ac83bb07f1 0xe41af83610aae) (w 0x14644bf84eb0a06 0x25fe09a87b487f3 0xbea1a0c23d0681 0x8961868311044a)))) (q (q (q (w 0x17da17dc13308a9 0x62c23a431186b2 0x264e223874e9323 0x7f410086890f51) (w 0x5660378158932b 0x77a4cbc1bd0929 0x265c26782fb0072 0x13ac28185191322)) (q (w 0xbe419043f987f2 0x266611e897a9323 0x266e0ca81970969 0xa623e7c0390f9d) (w 0x107a4cec8dd02c6 0xeac2ae499f8cba 0x268e1f6896c9343 0xc9a4d2c14d0fd5))) (q (q (w 0x8ec1354327885e 0x26564ca874e885f 0x6024d3c23d0aa1 0x1ed24d4c16102ca) (w 0x18e24d5c4cf05f6 0xd2c1a686c11336 0x1dda4cdc52d0aaa 0x16f44c747778d46)) (q (w 0x14b42aa8994931f 0x31c35349958726 0x16cc0c984748d4f 0xd5c4c749ad8072) (w 0x26ae1ad89aa935f 0x15641a386f90929 0x15444d5855b084a 0x26ae28c85030ac2)))))) (q (q (q (q (q (w 0xfbc01c8359135d 0x157c21485030aa2 0xd7c1b0898e935f 0x263e2a883ef0072) (w 0x26b24d8c55f0852 0xd024d6c55f0852 0x26b42674341868a 0x14644d7855b1362)) (q (w 0x10ac4cf49ad8a06 0xd7c2ad89950aae 0xfbc01c835b095e 0x1a0c2ae499f8aa2) (w 0x15643bb823d01e6 0xd5c4cd853f0aae 0xfbc4d583f906b2 0x17aa1fcc5030aa2))) (q (q (w 0xfe42ad89970856 0x140c4d6899f099e 0x140a1fcc9ab0a32 0x14642af8429131e) (w 0x156c1ab88388eef 0x10a43bb84cf026a 0xfbc28c80390abe 0x1dde1fc85030aa2)) (q (w 0xda412e89810619 0x1a0c077833d06d6 0x157432e823d1312 0x26542ab853f0ab2) (w 0x12bc1af83610ab6 0xcf6097855106b6 0x1ddc19e82fb099d 0x140c2a883ef07f2)))) (q (q (q (w 0x23fa17dc9ab0a32 0x265c43f433d80a2 0xda617d85190a06 0x4d426783610bed) (w 0xbec1b483110ab6 0x75420f42fb8a32 0xda60c681e28623 0xdae1ef83e10acd)) (q (w 0x15aa1fcc10d03a1 0xed42ca477787ba 0x4cc3464839875e 0x260603b88368d1b) (w 0x1e9e0da87a70371 0x1dda1fbc3e107ed 0x714249477787c2 0x167e105859e9313))) (q (q (w 0xf624c7c33307b5 0x15ba418c2bb1062 0x1dde3bb859707ce 0xf624cac29d0461) (w 0xee427849979036 0x62c316499b877a 0x112c0c584428c5b 0x1a043b4846a933f)) (q (w 0x1a04358846e8ed3 0x11bc0eb84688d03 0x2f4006894c8d63 0x26ae1c9874e929b) (w 0x26b61f383eb0b11 0x9ac4d7c2090b7d 0x26ce0c685b29363 0x26d62a383e50a95))))) (q (q (q (q (w 0x151a444c5771111 0xcf24dbc54107d6 0xb6437449b98266 0x145c028844e8dd3) (w 0x19540eb85f29377 0x127c0e28592937b 0x27060c68664937f 0x12823c7c20b0f1d)) (q (w 0x23424949c3876a 0xf8c2b749c58a82 0x21e61a5887887c7 0x79c05f81890309) (w 0xca41ed49c7823e 0x272e07788fe9393 0x25f24e6c0cd0ffd 0xf942b549cf814e))) (q (q (w 0x26fa4d6c9ad0ace 0x25222d9c1e30b66 0x16624e8c00d124e 0xf624e9c4a3038a) (w 0xfbc1f149d5873a 0x1a16342858a87c7 0x26ca4ebc1bd0889 0x8c41ec49b38852)) (q (w 0x20e44d0855e93b3 0x111c06a80a69073 0x164c1ef85869343 0x15bc1f5858c93b7) (w 0x1c242c3436b86d6 0x1cee39d84ec8e13 0x10fa2cfc3bd0b3d 0x15224eec00f0026)))) (q (q (q (w 0x15824efc547068e 0xeec275460d8c1a 0x16024cdc99b0aae 0x197632e8557076a) (w 0x2824e1c9c30929 0x4425c49e18122 0xd4a008c00d000e 0xd4e1c3838900de)) (q (w 0xe024f1c3970e61 0xfac28d49e5876a 0x27a6318841e93cf 0x26ba472c2f511c9) (w 0x41c4a649af8576 0xedc1d984f093d7 0x27b44b084f693db 0x14341e2851092c3))) (q (q (w 0xec427649ef8a12 0xfac2b649f18ada 0xfac2b249f38b16 0x5b41c449f58afa) (w 0x138c1f684f293ef 0x1434079858687db 0xf8e1f185ec93f3 0x17b627a83b10b21)) (q (w 0x27ee23583bb08f5 0x2132008c5750021 0x654167484d87d6 0x27fe1d784b493fb) (w 0x28062b083b90b09 0x280e2ad83af0b21 0x1b82502c7990c69 0x9c4324a07803a))))))) (q (q (q (q (q (q (w 0x1442504c1850572 0x111a505c509075a 0x14c42494a0d863a 0xeac1d685808a63) (w 0x28461d98594941f 0x284e28980f30b19 0x283e5078a110b05 0x163c508c3ab0b21)) (q (w 0x285e1d9857e942b 0x85c15b4a198b1e 0x1e6400386709437 0x25560798954943b) (w 0x3405e80071251 0x10d43e28386817b 0xe4c46e49298726 0x1a5c0e983a4943f))) (q (q (w 0x94157821c83a7 0x28861d68570855f 0x288e2be83b90ab1 0x15a2512c0030125) (w 0xee42ad4a278cf2 0x45c1b14a298afe 0x23b406a88809457 0x15941d6856c945b)) (q (w 0x28c61d6858a945f 0x15321c2c3850641 0x117a519c46100a2 0x93448249219242) (w 0x176042805c920b 0x1ab2450c8a10b49 0x3c0ae46ad822e 0x1cce150873282bb)))) (q (q (q (w 0x22120d2c0390349 0xb943e0488585ce 0x28d61f587168f83 0x16723e1c1490f85) (w 0xb743db459d83ae 0x24460b289108f6f 0x1c8a44dc0b71135 0x4244a747238522)) (q (w 0x1ebe0ab87ae929f 0x1a2a346c1d70d19 0x7744d94a3783ba 0xbf617e832683bb) (w 0x782193c3b90ed9 0xb8c4b941e183ae 0x25ce1f289e485c7 0xa62315c3bb0c55))) (q (q (w 0xb9413042998cbe 0x267632f899c9367 0x51a0aec01302b9 0xb9442641478072) (w 0x1ede1cc87b6909b 0x1e3a346c4290d19 0xf94341478f8772 0x1b9e37384ac8d07)) (q (w 0x23120e6c0810399 0x8442d48c5810a 0x27fc48747e18fc2 0x4de09b85c690b7) (w 0x23be0c188ef1411 0xc3218bc3dd062d 0x46617a833f0232 0x107a186c1f1070d))))) (q (q (q (q (w 0xc941ee83470232 0xcfe47485028233 0x1232281c08d0949 0x1592474c50505b6) (w 0xa9c41b89e58416 0x156415e847c93ff 0x28ee0a880a49473 0x1cca51ec7230519)) (q (w 0x61444e80cf00aa 0x21402e802d02a2 0x60a51fc2a102ba 0x2cc3534a41810a) (w 0xcd41c281868d4f 0xe1621d8206866b 0x95a21dc26305e1 0x23442640498092))) (q (q (w 0x291602885c69487 0x250a523c0510239 0x64c44a494382a2 0x292e03d88169493) (w 0xea43ff81270e31 0x54c25788c903b6 0x16a4370412783f2 0x1fc3384a4d82a6)) (q (w 0x189c25c4a4f82a2 0x75c26d4a518cc2 0x76c4764a538a46 0x202252ac1f9014e) (w 0x205a52bc18700de 0x25f22d4c1510b52 0x7244e84a59888e 0x54c52c4a5b836e)))) (q (q (q (w 0x279e4f3852094bb 0x274652d80fb13a1 0x28a4e5c9cb0371 0x296e0db81b502a2) (w 0x121a52fc15312f9 0x12e2530c091011e 0x12da531c091011e 0xe2a532c4ab07de)) (q (w 0x1fc40b4a678506 0x14841f2852494d3 0x29b62ea821e94d7 0x148428d87830a2d) (w 0x29be02a85cc8f07 0x12f2538c07b0c5d 0x152a539c08f0122 0xa4448a4a758416))) (q (q (w 0x160248ac28d03fa 0x29d641b82a714ea 0x173248ac91510c9 0x1c741c64a778c3a) (w 0x1d2c52d4a7982aa 0x29ee05287f08e97 0x21023a8c06f0ea1 0x22a428b484182c6)) (q (w 0x29f61ad86709153 0x147c27e89590a49 0x1ac48d49598a42 0x29fe162880a9237) (w 0x29fe53f835d0bed 0x17d4107c905041d 0x243af85fd05e2 0xf4439086c29503)))))) (q (q (q (q (q (w 0x2202361c183030e 0x101c1e883510046 0x1b0436181ab080a 0x158454082ef05d6) (w 0x241ac86ff0df6 0x3642a8860314fe 0x16c17d8559092a 0x8fc2fb80030cae)) (q (w 0xa543ca873e8caf 0x1b84449828d0e82 0x25c401382130cd2 0x21c16282b5056e) (w 0x195e0028a7f0cae 0xc2fb805b10f9 0x21f2361c23f0cae 0x21c16282b70042))) (q (q (w 0xc32b823f0d86 0x1b0e324887e8caf 0x1c8620787030945 0x24da3f7c7ef0809) (w 0xd6437f487f83b6 0x115432b855f0fa2 0x8fc2fb80d90dee 0xadc14187f88fa3)) (q (w 0x1fe600482650e72 0x287247fc9f911fd 0x1b8413387eb0196 0x19a449b815310fe) (w 0x195c02d83610b9a 0x173250ec7d1010e 0x2a063e88a7f8cd2 0x2a0e2b282e50a89)))) (q (q (q (w 0x33c02c86e114fd 0x1f440438a1d06c6 0x143654a1d888e 0x1443b8a808d97) (w 0x79a43bc7d1010e 0x173446286df0b9e 0x1b54002841d081e 0x1f4404386cb0cae)) (q (w 0x173e43b80d90d56 0x1a3f0c0050fc1 0x99c0a481af1182 0x2a042e7889d11c2) (w 0xc50e87e10b9a 0x21c32b8009000a 0x1c7c54045cf8fa2 0xc1435c805b0d96))) (q (q (w 0x1f4404384470b9e 0x15a417285488b9f 0x32c1cd800690ef 0x1b8438f887f04ce) (w 0x21c32b8a81126e 0xb9422b439b8fa2 0x287609986f110ff 0x3640fd82cd0dde)) (q (w 0x111c1cd89170312 0x1643e880870ff2 0x1ae21cdc4470736 0xb941c847f986b2) (w 0x1e24249436f86de 0x19ac172854b0a9e 0x99414b87391272 0xe4636a8009081e))))) (q (q (q (q (w 0xd2c15d836f078d 0x9dc14683750e72 0xa410983910402 0x3b407580e706b6) (w 0x6240a481ab0f32 0x364440818704ce 0x1b542e68a81118a 0x1fe41cd86cb0fc2)) (q (w 0x140018419081e 0x1f4404386570012 0xcd4516436f8b9e 0x35404380090006) (w 0x202c15f828d0436 0x1f441b78691000a 0x6e219ac36f06ae 0x297c17d436f81fa))) (q (q (w 0xe4611f844700f6 0xcd41b08a4d05f5 0xe4611f85f70722 0x299a1cdc3331039) (w 0xe5439f43c78732 0x173e04283908833 0xe3232bc5f505e1 0x1b42335c155050e)) (q (w 0x1a462fa80b90396 0x123428586fb0a25 0x1a44361850d0a0a 0xaac0a6838305e2) (w 0xd8413586710d56 0x1ccc06c86bd0c52 0xe8402b85cd0082 0xcd411f83910cd6)))) (q (q (q (w 0x10ec15b414d8b9e 0x1442155c2ed05de 0x64c0f0443b8e42 0x127a314c47b0c9a) (w 0x18a41e1850d0fbe 0xe3c15d82c50876 0xb343558387056a 0x1ccc1558361029a)) (q (w 0x103c33583a100ae 0x173c35e823f066a 0x53622380d90722 0x78c35489d70899) (w 0x107420783630c4e 0x1b5433986de8557 0x21dc54182bb058a 0x10ee0a680d90722))) (q (q (w 0x233c36a81930555 0xa0c43b82f10fb6 0x8fc43282870742 0x87c43981fb01b2) (w 0xcd40a6843b056e 0xada155c5cf0722 0xaac2ea821f0876 0x53419a85cf0722)) (q (w 0xaae0a887f0829b 0xada1c8c3610e39 0xac11c443b94da 0x19ce16289708b9f) (w 0x1a463af85fd0cad 0xaca390c2f50b35 0x6920f6c1f103da 0x67c476478981e6)))))))))) (q (q (q (w 0x1bd2055c0af0156 0x1bfc1b080d91492 0x2be11f86f70abe 0x1b0416582ef10a1) (w 0x1bd41cd86908deb 0x125437d856113a2 0xcd406c82fb0122 0x14b437f85510c06)) (q (w 0x2bc11f80570ab2 0x23c53885a8815f 0x21ec19a85e705f6 0x1732057c23f015e) (w 0xae4338826900d6 0x21419a839106c2 0x2bc04283350c42 0x1ccc1b0886e84d3))) (w 0x214134800b00ae 0x2be0a68335015e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2089335797133173826439968242941962),(3,1026919682631073927),(6,1026919682631073931),(8,1080962878159519856),(10,80273610948624),(17,68915671629080378624761991),(22,14429921343),(28,516155),(36,71334740861516989502693515),(46,118209782366271),(79,4612194984015260295197),(80,873790146729820294),(81,873792345753075846),(82,873796743799586950),(83,124804368777350),(84,752166015869927494),(85,9150458859502760444038),(86,873793445264703622),(87,1080990368299147359),(94,1026919682631073959),(98,508942495712141337),(105,1040423333545902143),(107,95663820357678),(108,778304),(109,55012618834602977764950150),(110,16107577518),(111,977398780709626007),(127,95669055742090),(128,584369360696313373854480572554),(130,4243215057748501389391),(140,21270183533376267487264666999012966447),(147,9298276039460415529135),(155,4169446078257234583566),(158,97318457401512),(159,4353900032388126662703),(160,101717040857265),(161,131953543487656),(163,517946396499173398),(166,1094506666282901599),(172,950361788171845811),(173,1089971177462849682),(174,13087727702),(179,118210855911559),(205,73146948904731627220058258),(206,427877702486581265),(209,549472143847866394),(210,481918149437243418),(211,34155954825249061610192959),(224,4612194984015260246045),(230,873798944500670602),(231,128106997809320),(233,9150688575523980214422),(236,7674777891949513916554),(237,76171477315281164759933111),(238,544997681681326127),(240,4722659249834531618863),(246,14497276099),(247,13826089098),(252,138555110088899),(263,66800826311598559263309959),(270,977398780709625990),(271,1035941177416278150),(272,1049465171377447046),(273,1035945575865442438),(274,891353100413998297987756130342),(275,62266837853094002950226054),(277,8412710711340798935190),(279,136903225057464),(280,9298262511619103187123),(283,100065357193279),(287,778327),(288,13826097355),(289,13691871370),(290,1080992019110232232),(292,1121529912375042229),(293,1022384192871030858),(306,1026940026482163906),(307,16644513965),(322,41875732793879927379801613684080050376),(324,133055269994707),(325,117661972979858),(326,133055135768722),(327,133055269986450),(331,918844286824349742),(332,623997044361407791257462669479),(341,76471457997163262328856714),(343,119310837670039),(352,9187505488733838868674),(355,1121529362552316105),(358,133604085973038),(359,1139547609419415733),(369,8485912149306609623054),(379,9187505488733436240066),(380,1982691),(381,14362820694),(382,307042983687456028022492430370),(390,134156727894211),(391,1134975281925840971),(392,4722915986901679218743),(393,133603012305043),(395,21270183525948022788615549289702842450),(399,124806852042887),(403,468430992672743503),(410,12282028127),(411,1117020816129196200),(412,138554573168812),(413,3468402267056396263453),(414,2914878324013321764881),(415,1117010367815032890),(416,8744238626131537256495),(420,4612230989720387452953),(425,9003105606937009922230),(426,131957301805228),(435,1139544862049927341),(436,4722911454162846187575),(437,2064507),(439,842270998598467723),(446,36876591452328371157786674),(448,36876591447820373215297586),(450,571997214891525551191091675330),(464,6752183951195412414550),(465,9335169527061367193780),(466,1117027414004367540),(467,9298262528113656627335),(468,9298276039463032750258),(480,316950433490470862504117895225),(481,544999334170386520),(482,38690090871222506590363704),(483,1139544310817661106),(489,131955691233486),(497,16912957563),(500,12483256435),(502,102266796204086),(505,1094478076094898330),(506,576496490458341432),(507,4929066279031579845472555744329754),(508,138551150149809),(524,616567590663134074275762970824),(534,2398355978600212209678),(535,936862535235256395),(536,3186959),(537,4722929468561355571229),(538,1139547611231617208),(540,4464621029226359283768),(541,69521204589669852747317382),(542,1089989871509602502),(543,1035908187906162790),(544,1089951383434608754),(547,1884387),(548,11677868081),(552,544971292731129894),(563,80273610948632),(579,80273610948636),(595,36876591452328371157786706),(596,819735405792378934),(597,837749804301860922),(598,75264635363109006095352008),(599,1859759),(601,927821796849270862),(602,963869287847886934),(603,80273610948698),(604,1080944184179867760),(605,80273610948714),(606,1116972981198831736),(607,136355885244595),(608,136355885326525),(609,1135006073687965820),(617,1139544862318100653),(641,1134975281925677083),(664,62264291878099874927206426),(717,544997684231815238),(718,576496490189807633),(719,3800470679781707800623),(720,4722875425365827190801),(721,9335174027911947329752),(722,12215238719),(723,4722911454162846089241),(724,69520134534379144305860742),(725,4722915988551550877758),(726,1135041812513890484),(727,752166015937077346),(728,3800308532600855978026),(729,76171181649373509183799343),(730,1080925487582650427),(731,12483674175),(732,12483256427),(733,968389380350853254),(734,136354878636151),(735,517963990832963654),(736,136353804632183),(737,136354878374007),(738,8855198355534348337206),(739,481917598943272974),(740,102266258858047),(741,8965991420966902775942),(742,118209782169742),(743,70125667467947571359842438),(744,9298276039463032791218),(745,4169256928722152669222),(746,118211527385238),(747,4464621029225151324198),(748,13893132383),(749,3800425643785434161174),(750,36876185524866912287866959),(751,1040450275608158358),(752,113809252540462),(753,139104596893867),(754,1139547611231568050),(755,963850593868234838),(756,950362337122140307),(757,576496490458341424),(758,1117024661198004336),(759,138552827412575),(760,1134987379708313724),(761,80273610948672),(762,1139536064882999490),(763,14362984543),(764,16980418746),(765,5235015726),(766,1026937277300465858),(767,116562258935872),(768,117659958763574),(769,15369683039),(770,16980418780),(771,1135043459901522039),(772,1117005969500332110),(773,117659958960192),(774,1135024766056366199),(775,66797874463208162963890283),(776,16980418748),(777,1117010367815278650),(778,133606032556210),(779,16309330098),(780,103366643826827),(781,842270997189091467),(782,80273946034240),(783,78624410157102),(785,102814740168794),(786,96217603424395),(787,102816082477195),(788,569508637844798481214233509935),(789,52592073605888006859186226),(790,553978492321456153),(791,113811198787734),(792,136351656632384),(793,133055269232704),(794,1139547611231699122),(795,16644055165),(796,9335174030109896622264),(797,36876480672772091640733722),(798,1117010363989803073),(799,1139547611231748312),(800,16644055153),(801,9187528005075795230806),(802,1523835),(803,1089997560506671187),(804,138542827675707),(805,4612217506411644985406),(806,1035930175722233917),(807,1089973372055986237),(808,133046746112064),(809,1135002767971557422),(810,783706608773414958),(811,9335079440773289672898),(812,16309330130),(813,1035923583082487942),(814,133056343752823),(815,16711983288),(816,102816686727315),(817,563016481593032760),(818,562985691710423069),(819,118761216123083),(820,12483518599),(821,1094498968694874259),(822,70428415467721786926940354),(823,6604483882421530288226),(824,8486326530506415587462),(825,16711983319),(826,103916332548273),(827,102816753819802),(828,563012083009683516),(829,101717040849064),(830,292184981509560804576304766998),(831,851250702679785528),(832,16643465271),(833,517972787932512298),(834,1116994973847191595),(835,35667111987164711735386134),(836,133605831188693),(837,3800308532600855977998),(838,544971292731105297),(839,117659958960218),(841,427877702687981597),(842,4243215040154167599151),(843,1117027414004408500),(844,5571448169104933314598),(845,139104060407989),(846,35667554911710303526248495),(847,851250702679785520),(848,977399329055998120),(849,1974499),(850,132505916866767),(851,8929061902373466005673),(852,508958989057720337),(853,131953072807985),(854,16106528815),(855,68723772203067),(856,11677458456),(857,3948067152569081397327),(858,113810661916807),(859,118211594215559),(860,15369617503),(861,9039481123398356762680),(862,118211393167510),(863,4612194984015730040874),(864,1121521666105114818),(865,1134959337262243888),(866,972895728220422279),(867,601702334265841999153923293240),(868,1139547611231781052),(869,1089989321216409735),(870,133606099534002),(871,37783433413511580656353362),(872,1139544862250991788),(873,4722897966455855996990),(874,136353267253343),(875,927821796849270879),(876,1085492868750647490),(877,76471531802160004332847150),(878,113261912252470),(879,13825204248),(880,1094477526070509718),(881,100617260679225),(882,1094477526070542490),(883,338961118958647031872880087476010568351804),(884,139104059367485),(885,4612109407376003186762),(886,563002184586166301),(887,52231164854320),(888,95662746640433),(889,75264192533108759976198192),(891,14362075160),(892,4722929492202801815581),(893,37783101309055213106634781),(894,1121530462131003561),(895,131955757547615),(896,133605831123122),(897,576496490391142429),(898,833236304170303548),(899,136905573990569),(900,16107135088),(901,1094498968359362743),(902,127008090284167),(903,136903627784342),(904,4722915973707069898807),(905,4501537040869876047934),(906,116009685147786),(907,4501487493027436552234),(908,134702725243050),(909,1040449725517127830),(910,1035943925054292115),(911,1099011914909311159),(912,4464630041924447559750),(913,131955691249870),(914,8486331036855090684078),(915,1099011915244781735),(916,113809789468811),(917,9187577559523492823249),(918,4722929497700561543230),(919,6604483882421530288210),(920,1121530463808970936),(921,968376736503939206),(922,972895730904776839),(923,8929260076152112210094),(924,118761685926023),(925,12214820918),(926,69521204589670402503540930),(927,75264635363109006095343816),(928,136903963369680),(929,102266259095598),(930,623996742240588306150480822446),(931,8486331036855090659496),(932,1139544862251253964),(933,58639839069354977142194310),(934,15906570445),(935,1099011914909532372),(936,116010826260627),(937,1121529913046130869),(938,1121530463808970968),(939,810743601982406719),(940,5719040153687721467986),(941,1139547611231781084),(942,73450729886136926427553966),(943,9335174029561080512725),(944,9039454100151123853394),(945,1121514518809747640),(946,9187564045973885362352),(947,9298276039463033012434),(948,136351656190009),(949,75264118741673954950840514),(950,4353900032388126924879),(951,3468402267055859392541),(952,69521167687175055829696706),(953,1094473127419191359),(954,968369587530244159),(955,16913416315),(956,139104530301141),(957,35667554911710855496917071),(958,38690238463189493366661149),(959,1040450275608510671),(960,4612217505313006010430),(961,7600608049205424422938),(962,1139513522210095274),(963,37782879889577884168896591),(964,481918149437284378),(965,873792346357121158),(966,65289927052778482837356623),(967,3837386685927263756335),(968,824256599686299783),(969,1139544862251253969),(970,1121530463808848081),(971,824256598411174023),(972,1026919683100868776),(973,4722884455656973852734),(974,8154384218563153469494),(975,126456051843135),(976,118761685827719),(977,824254399454986286),(978,9335169527061703000269),(979,1135009922515615898),(980,626472924366137526820678467778),(981,6420043441288543453244),(982,842270998531358858),(983,1099011912291958931),(984,4722915978655341985847),(985,9187564044322335940742),(986,68723839295536),(987,1139544312495382732),(988,846779544618852499),(989,113261375381550),(990,833236304170303536),(991,124806851911818),(992,481935193277063238),(993,8966135536155247419546),(994,14564352151),(995,810743601982406702),(996,9298280542513306992820),(997,1067477914444718154),(998,72845750593610632733982914),(999,576523981135003707),(1001,9335174031210079281335),(1002,9187564034979104710865),(1003,75264635254966529005436976),(1004,4722875425365827223599),(1005,14831837208),(1006,4243174525901812154442),(1008,1089989317391147143),(1009,63775338472162517446254671),(1010,7785075489943191248970),(1011,1089998117913944265),(1012,1139544311555875029),(1013,1139544311555596466),(1014,4612231017211802509404),(1015,76472675504760985486155864),(1017,1040450275608019079),(1018,1089975025887764626),(1019,8929066404872709161106),(1021,102816485294234),(1022,133055337078985),(1023,1094477526137757862),(1024,972895730502123655),(1025,1094493471136735379),(1026,481935193277063182),(1027,1139544862318362829),(1028,8929061901822569136274),(1029,1040450275608289415),(1030,76171514204269013838307544),(1031,623997044361412295409798979800),(1032,9298280542513911234761),(1033,1139547610493149365),(1034,8929070911221921120426),(1035,842273746773524627),(1036,1094493471136465043),(1037,134706416558269),(1038,1121523865061089449),(1039,1121523315305275561),(1040,117109666349102),(1041,7969961822627082592394),(1042,1139531665762648237),(1043,851282596369686674),(1044,1094477525197996179),(1045,6604483882421463040082),(1046,133055471313042),(1047,1040450275608486035),(1048,616549754653358691810852618290),(1049,1121530463137489065),(1050,76473708765688919074701484),(1051,517963990832963606),(1052,136355683942519),(1053,819754099772031039),(1054,133605831155925),(1055,119311374639250),(1056,139102986346675),(1057,842273196279382070),(1058,1094478076094660755),(1059,1121529913046163637),(1060,6936818042713322913947),(1061,103366643761299),(1062,481935743771074586),(1063,486447590205251631),(1065,4722659250934311739417),(1066,138551150141612),(1067,138551150141617),(1068,6899906535768877908119),(1069,9150548929847785488503),(1070,873796744135131270),(1071,8966135548799832473746),(1072,4353949574183386660902),(1073,8486470663288824971407),(1074,8486470663288824971398),(1075,8929066404873044705419),(1076,563012080190840849),(1077,1040432681274695830),(1078,118207634554904),(1079,599232499111764944048062873734),(1080,4353949574183454040102),(1081,128107534688406),(1082,1121530462130905270),(1083,131955220676703),(1084,76473745654669620723523789),(1085,100615448510550),(1086,824243403734728790),(1087,6375989264),(1088,873799495061913738),(1089,100615448510488),(1090,463918595744325646),(1091,1135039056150757441),(1092,1089970077414260850),(1093,73450730012249808406995078),(1094,837768498281513018),(1095,133606032556246),(1096,36876591452328370083913778),(1097,133055739748507),(1098,62126769504303),(1099,35667554911710304667295782),(1100,98967590600768),(1101,9335169527061702738093),(1102,7158165463547801387146),(1103,12214329372),(1104,12214452287),(1105,102814740168768),(1106,15502786624),(1107,117655462371392),(1108,1035945575864393792),(1109,12214550591),(1110,138550679928895),(1111,32342566113845914739662862),(1112,36573806464478319221088278),(1113,76473487157030168680571050),(1114,121510397894802),(1115,9003105604190109843602),(1116,3948013104425213616154),(1117,56523739179596072250032191),(1118,94018580168843),(1119,118209245298823),(1120,833262149740863630),(1121,69823066965553753801965702),(1122,73147945028910507017592978),(1123,96217066496016),(1124,1099011912761753775),(1125,56523739179593322934091839),(1126,842270998598467727),(1128,16913244361),(1129,12214329360),(1130,1099011912359174291),(1131,12214681663),(1132,968374534997622918),(1133,58639839069350577686372486),(1134,9187577558973266985127),(1135,74962293209714411527602344),(1136,968374537145409671),(1137,8892357585203820658882),(1138,302093037140544497380322107442),(1139,599232500218713724553526886600),(1140,102262970753082),(1141,9150242661980829327447),(1143,4908912641489139218137072927146134),(1144,134704335896755),(1145,4501523517975896342554),(1146,117659958689855),(1147,4612235521359776063548),(1148,4501415429385480650778),(1149,4501419935184466886730),(1150,481939042305916970),(1151,72542411870112066050580494),(1152,4722897966455654572094),(1153,131957301805227),(1154,14832722075),(1155,73146875099735434166681735),(1156,4612235521359776063517),(1157,102264648876167),(1158,16174759999),(1159,1116991675178483832),(1160,103916131229846),(1161,9298194954321929101383),(1162,73148498557346151113310342),(1163,101167351849095),(1164,75264635363083714307678375),(1165,133605830647955),(1166,133602945056915),(1167,75264635363083714307678358),(1168,1089984367172116495),(1169,465521978879489530049099808910),(1170,124806650757288),(1171,8412557571359201657000),(1172,9335174031210079256727),(1173,1089984367172657233),(1174,4243161012903638130713),(1175,391858252256108566),(1176,4612194984015260254237),(1177,4612194984015327404061),(1178,1094478076094898346),(1179,1094477526137757831),(1181,465521978325812456370746581090),(1182,4464630029828476837910),(1183,626472622319213125289305907372),(1184,76473708765688919074701489),(1185,968376736571383955),(1186,1040432681274720431),(1187,69823878640316744065187990),(1188,1139513522210095258),(1189,98967590600810),(1190,1026919682631098536),(1191,68915745411550324989280394),(1192,927840490828922958),(1193,8486430115490425069607),(1194,4501487472134567878682),(1195,4243233079294843084879),(1196,8929260061851547861039),(1197,569508637365048019613859307578),(1198,1139547611231748280),(1199,626472924403071553963424415938),(1200,133056343490679),(1201,837769589873303595),(1202,1035926881885814886),(1203,9150620988537844391975),(1204,1139544311555645621),(1205,7158165463547801428106),(1206,576527830432333883),(1207,133055269232695),(1208,16711983320),(1209,4243233078744013488178),(1210,136355549028417),(1211,1099011913835569335),(1212,124806113878154),(1213,3468402267055859392538),(1214,1094498968627724434),(1215,563012080190840879),(1216,680106771759169623),(1217,4501550554417537228862),(1218,8412706208291061620930),(1219,76473745654671820283650242),(1220,927810247950082109),(1221,2398355985748178894873),(1222,1139547611231649980),(1223,1121515067961442473),(1224,1089998668676251814),(1225,1099011915177967828),(1226,9298262516566905512115),(1227,9187568541327712297144),(1228,32342234076958386618327066),(1229,126458199982199),(1230,623997044361407791257462661287),(1231,100059920670736),(1232,1022417731935420554),(1233,576525630670880827),(1234,1139544311555612853),(1235,963829149901381707),(1236,103916131229862),(1237,9335174031210079502548),(1238,1982587),(1239,977390528264626263),(1240,515045625707007431571598409815),(1241,409871001766641678),(1242,133054732394574),(1243,13825433678),(1244,355820107844632593),(1245,113253993013263),(1246,783706608773414975),(1247,1135039055009423421),(1248,4612230989720588836893),(1249,133055269232668),(1250,113254932635675),(1251,453131393819343980140637315086),(1252,1121528813870317752),(1253,56523849801464234482458638),(1254,8966158054153451397289),(1255,8966081488009433268358),(1256,76472970648196653763477643),(1257,1135043453592805437),(1258,1139547609419653304),(1260,623997043402050974995499638963),(1261,138554572234864),(1262,126456924520550),(1263,1080977168656080974),(1264,7158178965549248299142),(1265,9187573055923462537397),(1266,1035877398157582407),(1267,1007680),(1268,74960116007477667930046526),(1269,1026919682966642856),(1270,126456051982451),(1271,5030631862444568640833098671931448),(1272,136351656632410),(1273,16644006008),(1274,15436046438),(1275,1094498966950027442),(1276,1080966172666880043),(1277,126456051982360),(1278,1139547609419407541),(1279,569488085626128081716771414038),(1280,1135033564296872055),(1281,1117024663345487984),(1282,626472924476817994559859818664),(1283,8965959893569615552647),(1284,69521167673662056447795350),(1285,1117019163908300858),(1286,1859751),(1287,136355684073591),(1288,1117024656970113136),(1289,1135009369000632363),(1290,1117025764601946224),(1291,1080990362393010288),(1292,1090003066655006832),(1293,1040450275608486038),(1294,783678566327263279),(1295,76473745663680668939780263),(1296,126459206115447),(1297,126458199466090),(1298,102264984453255),(1299,8855000164164052926524),(1300,1080990368768385136),(1301,131956832059439),(1302,8523269561548874596490),(1303,136354877857882),(1304,136347428667495),(1305,1117005965338992655),(1306,481939042305957930),(1307,463901001410535438),(1308,117655865213017),(1309,7158178974346951868550),(1310,1090003065380651154),(1311,968376736504209471),(1312,118209849516210),(1313,3948017612972643278877),(1314,3947959048583220944913),(1315,2914864813214439653393),(1316,544997681681260569),(1317,102816619479187),(1318,73450729886136376067539078),(1319,69521167570066619963170950),(1320,594267742928275589939755794544),(1321,131953073193023),(1322,623996742166607659126263726214),(1323,8929174493463661822102),(1324,1094501167650979986),(1325,58639839069354975732777094),(1326,8966153565397432328338),(1327,8966135550998922846354),(1328,102814740168732),(1329,1080966725309087856),(1330,837749804301860987),(1332,968376736504135827),(1333,16241352768),(1335,968374536943911051),(1337,1116995522328051832),(1338,4908912638765809082664885018091542),(1339,7932924195099109867584),(1340,8966153571994233585811),(1341,626456299680519723188659241094),(1342,8892366572059559641222)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577461,get4 s2577461 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577461 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b40c3812b0b99 0x219448a806f0e3a 0x53405785f7010a 0x64c33140af866a) (w 0x9a61ac80ae829b 0xb9428243918bee 0x201c50e86c30a02 0x12fc48a871f059a)) (q (w 0xd6c3518a7d0e3a 0xb0c19a808510ca 0xa840ae86b904ca 0x9a41c8874105e2) (w 0x153a1cdc0af01b2 0x140225fc56f05ca 0x18862a084930df2 0x198e24986930a01))) (q (q (w 0x115c0798a1d0679 0xb942b3850509a2 0xf5436a81930cc6 0x1b7c15b821f045a) (w 0x2454526838305d6 0xd6c53e871d01b2 0xcd40428865015e 0xcf61cd82690722)) (q (w 0x57415b86b904c9 0x9e413b821f010a 0x9a41c882a1067a 0xd74057c335015e) (w 0x114a13bc5f704d3 0x277c310433d90fe 0xb9443485048723 0x1aa419e43918722)))) (q (q (q (w 0x21dc36f80d90326 0x9a413b87410daa 0x188646181868737 0x24430d46638b9a) (w 0xe4230dc73302a6 0x18821c8c877081e 0xa342e6800b00de 0xbac15a88930526)) (q (w 0x9a404280af066a 0xe42310c39b04ee 0x1b5c06c833d0c36 0x12fc19a86211006) (w 0xbac15b82110bea 0x9dc150815d010a 0x9a41cd86b9015e 0x124c172849684d3))) (q (q (w 0x1112172c66504ef 0xd5c05743358cca 0x9a617782690723 0x4e41cdc7bd0309) (w 0x21dc042833d0bbe 0x107420785f704d2 0xd7405780d90722 0x92c41e40af815e)) (q (w 0x9c43db85fc8497 0x15e429d820684d3 0x79a1c8c2c50586 0xb140f645df8de2) (w 0x199610685f48c43 0x138a142c2850959 0x1a4627d844b10d2 0x14409b469389ea))))) (q (q (q (q (w 0x3c00986d6826f 0x1aa443b46c38012 0x36405787688dab 0x1bd603e88188daf) (w 0xb920cec19d0f75 0x27140d242e5883a 0x1be60de80f31372 0x67636a835b0339)) (q (w 0x1b5e36b80d9067a 0x177a354c6a90dfd 0xd8412c841d081e 0x3643b486d70bbf) (w 0x71442947bb815e 0x9dc36f84bf0dba 0x364057841d081e 0x13ac17384e884ef))) (q (q (w 0xb9c23a47d1815e 0x1bbc06c42e788e6 0x122c37d84f48ddf 0x1bbc0c584ed09e6) (w 0x1bbe3ed80d9015e 0x16723d0c2190f41 0x1bbc27d84630316 0xd641b086f1059a)) (q (w 0x96406c80af081e 0x1bbe3ed88d104ee 0x15641ac809f0dfd 0x1d042a885ef092a) (w 0x1eec06c823f0dde 0x19ec1c4427784ee 0x197a2f7c3d90e0e 0x1bbe05d80b50332)))) (q (q (q (w 0x17d405b832f06a9 0x21d436181990806 0xb7c21a870707aa 0xe4c05786ef05d6) (w 0x1bc60dd885286ab 0x1d044c687d105ce 0x36420e840f06aa 0x111a173c2770f76)) (q (w 0xbac2f7835586ba 0x9dc3dd8393015e 0xd543a7441d85ce 0x10743a082f10592) (w 0x1eec13b839305ce 0x1b740c5819c84ef 0x1f6c06c80af067a 0x6743a085f6833b))) (q (q (w 0x1bb406c419d8f76 0x11142ce848885cf 0x1674270441d881e 0x103c20e82e708c6) (w 0xe3c3be42e781b2 0x62c1ec84fb0916 0x103c1b082e70312 0x1f6c16c80d9082a)) (q (w 0x176413b82c70cae 0x2bc3dd86ef033a 0xd640ce427785d6 0x180422a818b0d52) (w 0x1f6c06c80af04ee 0x24cc2894277847e 0xb9e246850b0a1a 0x2bc300818b0bbd)))))) (q (q (q (q (q (w 0x1d040ce80d90dee 0xbb40cec7bb04ee 0x3640c582e484ef 0xb9605786dd0dbe) (w 0x103e1c988751319 0xe7443a872b0811 0x1b540ce80af0db2 0x3640c582e5097e)) (q (w 0x1b5c16286df067a 0x1b7436186b90bee 0xaca057c277015e 0xd74057426384c6) (w 0x12b414a826284ef 0x17f413a827304ee 0x1eec16285d912e2 0x362131c19d015e))) (q (q (w 0x9d437f84950df6 0x15442ac819d015e 0x1ea206cc23f04c6 0x14b406c85610bea) (w 0x9cc3dd82630c06 0x8fc057827104ea 0x8a415940af833a 0x15d429b820681b3)) (q (w 0x7c4009885e833b 0x16c04e423f83e6 0x9de1d884f284c7 0x1392172c0af083d) (w 0x10842c9433d8d02 0x21342b74415884e 0x15ba20ec58d0a9e 0x934120441f8a06)))) (q (q (q (w 0x123404f850c8483 0x12fe282850b0a26 0xada281ca270acd 0x10722ecc021003a) (w 0x70429445df883e 0x148c247851b0a42 0x17de3b481e28383 0x108621084230b21)) (q (w 0x1512300c3b11201 0xd22301c54d075a 0x153428b84730272 0x147a1a4c54908a6) (w 0x177232bc4e50776 0x176410f46a9815e 0x1ae604285cd056e 0x1b0e27687b10ac9))) (q (q (w 0x213236ac0af13d1 0x2bc3b746d78116 0x146c0df85028dbb 0x9de13b858a8dbf) (w 0x1d0a376c08310b9 0x6841f1835b12aa 0x27142a781bf0a8e 0xe439646f7815e)) (q (w 0x1bdc28b46fb815e 0x1b744dc84448def 0x127237fc23d01e6 0x2bc37f872b8676) (w 0x1484521848e8dff 0x3cc4dc472d8dfe 0x159c28d84570edf 0xd5c39e827d0e5a))))) (q (q (q (q (w 0xd6c3a186f705b2 0x1bde05788d10342 0x13b2396c7e50569 0xcc440e477d8776) (w 0x108621086fa8f63 0x21a423047bb8dee 0x18c42f686930762 0x1bfc3a146938342)) (q (w 0xad413e81c106be 0x68416c8693010a 0x19641c24693815e 0x19660578786870b) (w 0x1bdc3dd86930691 0x1ae4512821e8693 0x1a4e04282b711a2 0x1bfe29383ad0a3d))) (q (q (w 0xa1c21086930b85 0xd2422386890ece 0xb6436f86f70342 0x1f941c243498dee) (w 0x1e1e057896c8843 0x127a298c5310a8d 0x14c44bf85871486 0x127433c849e8a63)) (q (w 0x7040df8531011a 0x6841af874305b2 0x13a2298c0af0dee 0x13ca3ddc5450776) (w 0x1b9a3e8c57d0776 0x6841f182d911a2 0xd244b885310dee 0xd240df86568693)))) (q (q (q (w 0x1bec0d086f50d26 0x25c425643498a62 0x108c2128522895b 0xd2637b83490847) (w 0xc561ea8315070d 0x14c62bf83bb09e9 0xa7418ac3150565 0xb6436f429d8526)) (q (w 0x177a1a4c3490dee 0xd26175834905b2 0x28da2efc3ad0afd 0x1df42b2465780a2) (w 0x151c0de87888d27 0x1b7e28b89c50926 0x2bc01c89010e55 0xad4042885e8dcf))) (q (q (w 0x4cc31446f78dea 0x1182314c58308b2 0x18a41d686851372 0x1bfc05781a10e86) (w 0x159c37c84568c53 0x1a16373851b092e 0x1d0c1af86031345 0x2bc0d085470dbe)) (q (w 0x27c435482768dbf 0x1d0c15b80850d0a 0xe141af821104fa 0x9de05781a10c8a) (w 0x2bc0d0864512d9 0x6f41d684a28d0b 0x2bc16946e78c9a 0x18940458a2f0df3))))))) (q (q (q (q (q (q (w 0x21415b82130156 0x9f434285c30c52 0x1b7c13b84470dee 0xb6437a81a10c8a) (w 0x17e42fa82dd05be 0x15f213bc3490342 0x10a42a646259462 0x2344cc46298a2e)) (q (w 0x2bc21484a30b16 0x1a1419d848e8d0b 0x10a428d46df815e 0x9f437b46fb8ada) (w 0xb641ab84470dbe 0x25d429146df8342 0x1bec36f86418c82 0xe3213bc2770c52))) (q (q (w 0x1b7e15a885f00ce 0x164237bc70510d5 0x68437345df8bbe 0x1c1651085788dcf) (w 0x17ba395c0871001 0x21cc223838902f6 0x25c421a85f50656 0x9dc3bec39307aa)) (q (w 0xe1422342778692 0x7f40fd83870fb7 0x1b7e3ed86de8fbf 0x17e43edc2c30be9) (w 0xd2413b81a10fe3 0x150c480857284ef 0x16d62da85228693 0x8fa0fcc62103f1)))) (q (q (q (w 0xa840d0827702ba 0x9de3d58516847f 0x116c290868d09e5 0x35c13b89010b16) (w 0x9de2e180af0b4a 0x18dc2cc84290a51 0xd6c2db89008b33 0x140428583571416)) (q (w 0x1d1231bc5990c43 0x9dc3a2c71f02a6 0x16641ab844706b6 0x15f213bc23f0c6e) (w 0x5c44a980c31202 0x5c62e187690f3a 0x145c3d5c9010a41 0x22c0da814502e2))) (q (q (w 0xb642d285c305a6 0xb343a280af0376 0x1cf4223827d06b6 0x8fc31b827706ae) (w 0xb841b5859911a2 0x5c414987cc82e3 0x13f20b8c2eb11a2 0x17dc4f4427785ce)) (q (w 0x274a169c0af0b32 0xb9e4df879d03ba 0x18c429187810a41 0x169416982e70a52) (w 0x186c52a42d3815e 0xdac16988031016 0x9dc1af82cd05c2 0xbac46882d9047e))))) (q (q (q (q (w 0x196445642d382e2 0x16642fb88a111ae 0x4e419a846285cf 0x1e744df81d503ce) (w 0x166416c876905ce 0x145c2ee852085cf 0xb641b1812705ce 0x49c3a242e7815e)) (q (w 0x1d9c13e82e6824f 0xb841b582d3088e 0xb6411f817104ee 0xb4e4c4854e82e3) (w 0xafc159831b0e79 0x23440b882930d12 0xb9e149877082e3 0xcd637086c51499))) (q (q (w 0x49c27688ab1381 0x23441ab844705ce 0x15b411f85050ade 0x49e0b8851b092e) (w 0x140a318c1d70fb1 0x125c0e282d9024e 0x49e0b8851b0ade 0x141428085dd0a15)) (q (w 0x1e9a0b8c0af06d6 0x17bc1c185038eb2 0x18de423827d058a 0x1dac1b580af088e) (w 0xd6c1b585a50d86 0x25419a46c3815e 0x211c36181530f4e 0x1dac13e817106b6)))) (q (q (q (w 0x8fc1628357088e 0xcd6468812705b2 0x113c11e805104c1 0x1b0e05785170a42) (w 0x146a31bc0af0c6d 0x140a362c56f084a 0xcd4362863702a6 0x8fc16c8171108e)) (q (w 0x1dac13e844706d6 0x2bc09388d106ae 0x145c16988f682e3 0x1ab4523844e85a7) (w 0x24245238444866b 0x11407782d3066a 0x26404a838d044e 0xacc15a838f0636))) (q (q (w 0x89e356870d062a 0x124c2a3809f0a91 0x196429042d38a2e 0x119218ac6ad0866) (w 0x123c245849f018a 0xb4c13e8423062a 0x3142424227844e 0x89c294859309f6)) (q (w 0x21430d83a0844f 0x169411342d38542 0x1bd4386827705a6 0xd7c166835f058a) (w 0xdac468823f05b2 0xb8412a81710482 0x89e09382c5053a 0x146c2b389330ad1)))))) (q (q (q (q (q (w 0x89c120c56f092e 0x9da113c17105b2 0x9f41b580af0a06 0x12b41c183970ed6) (w 0x89c120876b058a 0x49c468823f05b2 0x172c3d6412782e2 0x89e057872c82e3)) (q (w 0x90606a80870dc1 0x172a12ac0af05a1 0x13a213bc38d0e72 0x221c294429d8622) (w 0x3f405142d18846 0x30c27a43118372 0x19143f143158afe 0x141416c86df0a16))) (q (q (w 0x141c3ed82dd05be 0x8fc2808127015e 0x18a4304829c8637 0xa7605789b70a2e) (w 0x15e428e84290691 0x167422c43358ac6 0x12ec26086188693 0xe2415b82131202)) (q (w 0x11440ba814500ee 0x1bd422383490186 0x84c36985208427 0x1a3422b4213815e) (w 0x1182109c2130a36 0x1a0410985270b3a 0x49c19a87db0bea 0xd5c2e180d7053a)))) (q (q (q (w 0x2bc18d835b0b4a 0x30c34c82268427 0xd26290851f047a 0x259c2308a330859) (w 0x170c34083490852 0x84c37d83498816 0xcd43ed80d7053a 0xd6c2d283570b86)) (q (w 0x84e057812705b2 0x13cc27283eb1305 0x170c10984ed09f2 0x2bc1ad85a506ae) (w 0x15e41d883348427 0x11f40628586866b 0x31423b44238a42 0x108c480851b0ad2))) (q (q (w 0xec4057835f01ae 0x108e1af85a50c82 0x15b42c589f30bb9 0x1f6c1c2827d0846) (w 0xb7416f82d9066a 0xd7c2d28213053a 0x108219ac0af024e 0x13cc1f5823d0fb6)) (q (w 0xb6419a84ed09de 0xa7409382dd05be 0x24446d4335815e 0xe1c39c82770982) (w 0x168422d42778456 0x168422b43858b0e 0xe161c289010ad2 0x1a041c287ab0a35))))) (q (q (q (q (w 0x170c14e82130c82 0x1b4c2794385866a 0x84c320838509da 0x84e05783350b86) (w 0x147413bc7e504ed 0x105c16f82d903aa 0x9da1c2c0af047a 0x8f4175838509de)) (q (w 0x105c46b88ab0b4a 0xa7419a84470426 0xc6c09382d905be 0x2bc3694213815e) (w 0x11f41f5847684ef 0xc6e162877c853b 0x84a19ac9251409 0x18821c2c1270636))) (q (q (w 0x108628884fd0852 0x142c11e87e50fbd 0x1d0a211c0af0a02 0x10b6057835f112a) (w 0xe3c2168a0b13dd 0x10a423681930846 0x1084286851109fa 0x141c16c87f10bea)) (q (w 0x8fc2828645024e 0x24d4395878a8843 0x13042fa87db07e6 0x108e335871f060a) (w 0x10b605783eb0bb9 0x1f6c120880305a5 0x49c21182ff088e 0x24d21c2c421070a)))) (q (q (q (w 0xe12210c3f3007e 0x14d218dc1270636 0x14540ea84290c02 0x3c009870b0952) (w 0x14ec0f981f10012 0x13fc0fc83870726 0x7cc0f8852f0a56 0x239a0fcc23f0636)) (q (w 0x8fe0fc873d05ce 0xb9e1d883b70b29 0xb9c27b83ab09f1 0xa8e05782a285cf) (w 0xa9a16ac0af05a9 0x2bc15442a7815e 0xa9605782a48553 0x97216bc0af05ad))) (q (q (w 0x2bc12f425d815e 0x96e057825a84bf 0x192a130c0af04c1 0x2bc375431b815e) (w 0x108e0578710870b 0x1e32219c0af0fb9 0x2bc3e744c1815e 0x35e05780d68a07)) (q (w 0xcea2d0c0af0c55 0x2bc3c0433b815e 0x1806057879a8bbb 0x1d0a304c0af1345) (w 0x2bc4bd4619815e 0xfde05783f68c43 0x16aa315c0af0e25 0x2bc08c45ab815e)))))))) (q (q (q (q (q (q (q (w 0x18de057863a8233 0xc5a31dc0af13fd 0x2bc3c14317815e 0x2be0578a748c97) (w 0xf6420281651111 0xd34103839d0e0e 0x1a0629c85770696 0x1d04408880f047d)) (q (w 0x14e42bb855d058a 0xe7434084008d1b 0x1a662e3850e8d03 0x1a64369c6d7036d) (w 0x39c44481071242 0x206c1fd8375025e 0x15ac31c83d502d2 0x17d417582ed065e))) (q (q (w 0x16241ac854b05b2 0x10942cb835b09ba 0x1a662bb85390a4a 0x15ac105823d04c1) (w 0xdc43a0855d1242 0x16042c483590a96 0x1a641ad84dd06ae 0x238c4c3837486e3)) (q (w 0xb2434046d78db2 0x21e4360468183fa 0xdc434088e30dae 0x149421285970d32) (w 0xc321b8c5770a72 0xd2c103830d83e6 0x1a66302875b0726 0x1b7e2b084250a31)))) (q (q (q (w 0x1bae27280790549 0x1c4627d842509c9 0x1c4e23784250909 0x1cae2c284250a3d) (w 0x1cb62bd84250a39 0x1d0e29e84250a29 0xa9a3a2c2db0db9 0x1d9e206875980f2)) (q (w 0x13f43a2c23d0e89 0x9f4272870b0d8a 0x103415382a300f2 0x123c21285170a42) (w 0x1b7c22384251152 0x1044509811c8ee3 0x1e0441f870a8f03 0x4cc3b384fb14f2))) (q (q (w 0x1dc4294891308c6 0x1dc636f84470576 0x10942a7805108c5 0xb3438987711376) (w 0xb141ab835906b6 0x1d0a166c2cb0d32 0x25c413c86d90d32 0xb3616682f1059a)) (q (w 0x1a662a784250a2d 0x1e5416682c905e1 0xdc416682c9072a 0x5060a08374859b) (w 0x1c443c7832307b6 0x107c28947118d32 0x1b143618425083a 0x1c4453c828b0e16))))) (q (q (q (q (w 0x82c20880d705b2 0xe5c36f872b0d32 0xdc416686890e9e 0xd6c34482070e9a) (w 0xdc41ac86a306ae 0xe5e16687430e5a 0xe5a20ec4250b19 0xb3417582cd11a2)) (q (w 0xe5c1ac8126872f 0xbb43a182cd06e2 0x88c2e74127859a 0xe5e04280810447) (w 0x6601080190471 0xe4c16e86a30e9d 0xf5419785f4883f 0xc3420f82c512e2))) (q (q (w 0xb34093841f8726 0x82c3b342cd86e2 0x1c4610582a68b9f 0xb8e11e82e30ab1) (w 0xcea389c99705e1 0xb6c216477185b6 0x9fc11e88fa8f03 0x1e2e208811c8f07)) (q (w 0x35a00ec01d0fc1 0x1e3e062878d86be 0x14940b789610836 0xd5c2c747958902) (w 0x5bc4b087950f37 0x8f41cb82268f2b 0xcbc2b5854b0b12 0x1d0416c85f506b2)))) (q (q (q (w 0x1ec429c84130aee 0x13dc1ab865d058a 0xbb4340479d8f2a 0x14e42bb879d0db2) (w 0x1b643ea876a8d03 0x204429c857704ea 0xd5c32e82c50d02 0xa4c1b087368ed7)) (q (w 0x1a343a08085056a 0xee416286810ed6 0x13dc1ab85810cba 0x17d414246818f2a) (w 0xa32142c5390aee 0x1b4146468d852a 0x1cfc14a85fd0d72 0x1a0429c85770baa))) (q (q (w 0x1e5427b8085056a 0x152a35cc65d058a 0x224c35e892b0982 0xad435c8741050a) (w 0x163c32e82c5010a 0xa163ca84f70d02 0x4e437983190735 0x21415b852508be)) (q (w 0x163c20d840d058a 0xa143ca84f70d02 0x106c20687bc8633 0x248408f439b8272) (w 0x61443580bf09ba 0x13dc20d81390736 0x163c292845f0f2a 0x12821cdc2850d02)))))) (q (q (q (q (q (w 0x87419046b9838a 0x5fc10ec32d103e 0x25432789cb13a2 0x18c435c859705f2) (w 0xa1420685771242 0x20403d84410632 0x117c340858f0272 0x1e343ca84f70736)) (q (w 0xd7429282850836 0x4e43cd4285850a 0x117c1428525141e 0xc642d384808633) (w 0xa1429285950836 0x22543c64285881a 0xc8604387348633 0x612024c34f0091))) (q (q (w 0xd6c2c7434f810a 0x117e43982448737 0x1d522d3c35f141d 0x1c74432464f873a) (w 0xa141724681800a 0x18ae0eb862a8d73 0x18c2379c9ad05c9 0x82c497471d838a)) (q (w 0x274045864a8e6b 0x98239bc077082e 0x96439b8261809e 0x1cd639a820b047a) (w 0x19c212dc26d04b5 0x24dc46247378f2e 0x54403281b88ed7 0x1e5613f82a88f1b)))) (q (q (q (w 0xfda3cbc2bd054d 0x9fc39a43f785b6 0x33c0a880a08f37 0x14823cec1850306) (w 0x145c13f87358e6a 0x1ef642b812c8f57 0x169428f83610f55 0xb6c24747cd8a36)) (q (w 0x16941af87cc8f9f 0x12bc1c647cd8a4a 0x169403480670f9a 0x1f3c18b406780f6) (w 0xbcc51a4317871e 0xd6c0d385228f9b 0x16941af851f047a 0xd8428b851b0a42))) (q (q (w 0x1e6c28d41a78b4a 0x9723ecc5250a42 0xd5c29187dd84de 0x146c28f87df847a) (w 0x13c30e87d9089e 0x228c372852100ce 0xe427e81a70102 0x87449e85268fc3)) (q (w 0x11bc03b835d0fc7 0x6e40bf82f90a4a 0x228c15086e50a36 0xe427e81a70102) (w 0x1d7c2ff87128fcb 0xaec15e83590a4e 0x147c3cd88370a2e 0x1dc28d81d10fca))))) (q (q (q (q (w 0x14940db852108de 0x6e40a4817b0dca 0x13f40d380811146 0x1f723f2c0b10072) (w 0x145c3eec44f1376 0x1f3c1c247f18a46 0x11411d851b04fe 0x274449385290222)) (q (w 0x6dc29287e10fca 0x228c28e86e50372 0x69c03380810be6 0x1c1a088c03909fa) (w 0xdec29382bb071e 0x106c20b893d106e 0x14a44e8846f00ee 0xbd428d827f0d7e))) (q (q (w 0xd7452e85250a3e 0x3bc1ac85230542 0x19c2f985210222 0x69c04088a30a3a) (w 0x1f8a1c2c03909fa 0xbe42378077019a 0x1f6428f82a10a36 0x145c0d3808106ee)) (q (w 0x1f3c32c46bf870a 0x9fc35f89d10a52 0x17cc290851d0a36 0x69c04088a300ce) (w 0xe1428b803909fa 0x25f417987168cb3 0x145c0778521082e 0x19642928153070a)))) (q (q (q (w 0xa8403381a70222 0x19e28d803909fa 0x33448881090ead 0x1b8437283f301a2) (w 0xe160cb81828223 0xaec08283570a3d 0x9b4137852305e2 0x148232cc51b04ba)) (q (w 0x196632c851b047a 0x1afe28d87ab0a3d 0x26ec264835f04b2 0x196612c844f0cb2) (w 0x71c0d587910ead 0x46429487ef0392 0x1044451846f057a 0x148426480670836))) (q (q (w 0xd7428f803909fa 0xd6429183610b4a 0x1cda08cc6590a2e 0x46404e861d02a2) (w 0x19c01c84fd06ba 0x196428b83610b4a 0x196611d82d68233 0x1afe1af83610d7d)) (q (w 0xaec4d884170cb1 0x146c13f827105e2 0x1966033809d0116 0x1d7c25683170a51) (w 0x1b0417885fd04e6 0x14741ac85210cb2 0x9fc20d84110a2a 0x46608c85270a36))))))) (q (q (q (q (q (q (w 0x9fc08c87350a2d 0x187208cc51f0a36 0x1cdc0a883178e6a 0xe427e851f0232) (w 0x169428d827f00ce 0xd5c3f841198d7e 0x13242908259047a 0x1d403846598a36)) (q (w 0x196445242898512 0x296208cc6bf0232 0x274047865981a6 0x13f40a986e10542) (w 0x44235fc0670072 0x1b840a9873701a6 0x34e01c84fd0b4a 0x44603385a50d7e))) (q (q (w 0x148c35fc26f0d65 0xd6c227851f0a42 0x149428d811106be 0x1c5e45081118232) (w 0x19660a986590dc1 0x13f4150808f0e2e 0x19c08c85250072 0x18bc069809c8e2f)) (q (w 0x149408885170e2e 0x2262069c0670232 0x60c084816501c6 0x1b8437283f30223) (w 0x46601c84fd02a6 0x13f40dc81110369 0x1e6c28b41118072 0x28b42f9851f0d6a)))) (q (q (q (w 0x13f428a80fb0a42 0x464292851b0072 0x22f452d46b580ce 0x14740d486b50046) (w 0xe427e81510a2a 0x1ad6033811102f2 0x33428f83170139 0x19c08c852504fe)) (q (w 0x1fb429043178a36 0x1c4c46f85270a46 0x14a446882eb05da 0x249c08981c9021a) (w 0x5e435a81b7062e 0x13f428e811102a2 0x149406982d90072 0x1482088c0670232))) (q (q (w 0x9fc06982d9085a 0x187418bc51b0a4a 0x13f440b8119013a 0x44603381110072) (w 0x169431783170a2d 0x20a218bc0670222 0x4442d282370252 0x27401c84fd062e)) (q (w 0xa8432c411180ce 0x13f4088808f00ce 0x9aa033c1a70072 0x18dc29241a7920a) (w 0xb64088808b00ce 0x19e20b851b01a6 0x1694069c76b0309 0x20c047802d06c2))))) (q (q (q (q (w 0x13f445185170223 0xc5e03385190072 0x105c15c827d0c95 0x20c18b82590116) (w 0x13f403385191146 0x23c06946598072 0x9bc3e040d38106 0x113c28d835b0a46)) (q (w 0x16942908209062e 0x228c32c802d01a6 0x19c28c803909fa 0x9941778048862f) (w 0x8f43f8822705d6 0xf426484170a2a 0x274429487cf128e 0x61408c8915019a))) (q (q (w 0x28fc48b805f010a 0xb44a18a7704b2 0x146c18b851d0b9a 0xe427e80670a32) (w 0x1f42f9403d8a42 0x12603385190106 0x13f42d283171199 0xc5c04e803d0072)) (q (w 0x4641b780488233 0x13f401e85a5062e 0xd7c43140498072 0x146418b809d0c5e) (w 0x46601e85a500ce 0x215442b80b101b5 0x149c19e83c481b7 0xe1c1c780db0726)))) (q (q (q (w 0x148c1af84af0a3e 0x3f41ad88db10ce 0x46404180990dda 0xc5c20d84110a2a) (w 0xe427e80670a32 0x466024803d0b4a 0xd84109879305e1 0x219c06d8383086a)) (q (w 0xab407e835b11b6 0x8dc04e80830dda 0x1694024811900de 0xb428a8317007a) (w 0xe427e80670a32 0x1261f382e4807b 0x18da033c4a70a3d 0x8f4479411985b6))) (q (q (w 0x1034205837a8427 0xc5e4ab8534846f 0xb4232cc23d05ad 0x41436246b586b2) (w 0xb4409383570b0a 0x166416286df0576 0x22a2376c6b50d32 0x1034151835906ae)) (q (w 0x9fc37684250576 0xb4409382c50dbe 0x1482212c6c50b32 0x9b43e0441d883a) (w 0x1cb440682f10d8a 0x1a64105842506ee 0xd5c39586df0d6a 0x16641688127083a)))))) (q (q (q (q (q (w 0x1b1419183268d8b 0xd5c395841d05ea 0x49c36f86b50d32 0xbc2193c59905a2) (w 0x1cf411f88e30faa 0xddc408835906ae 0xc9c3968743024e 0x49e16884250b32)) (q (w 0x17f4178877d0879 0x49c0f6864112e2 0x25c42fe82f10cca 0x7b409383590c82) (w 0x49c1ae875e847f 0x8fc1ac82d18c82 0xd64320423f858a 0x13f211fc23f064f))) (q (q (w 0x165220ec5110852 0x672212c5250852 0xf522ccc5ff0856 0x4244a645ff873a) (w 0x1a661ec81650e0e 0xe7416e89030812 0x9cc1388599040a 0xc9c1ac8259024e)) (q (w 0x163c21585248d6b 0x156c13f85688d8b 0x253236fc8a70856 0x178c36883d902ca) (w 0xbd41bd838f0dfa 0x1454290851f0bea 0xbc4093840d0816 0x594008437b92e2)))) (q (q (q (w 0x1bf42f186d107b2 0x161c2bf82f50ec2 0x1b7c1bd842b033a 0xb7c16e840d0816) (w 0x1b121bdc12705e2 0x111c1bd86ed9356 0x1ad41ac82f105ba 0xd74093823f064e)) (q (w 0xdc110826a86f7 0x4041ae80030062 0x1c4c1ed83fb022a 0x10d417882df07b2) (w 0x454019804c8063 0x7240db83d907f6 0xdec11f80dd0062 0xc9c1ac82f105be))) (q (q (w 0x2262018c361024e 0x67201bc0110856 0x17d2080c42b131e 0x2d40808515131e) (w 0xb7c16e8031006e 0xd641788127064e 0xc60938327059e 0x15fc1b0868701ad)) (q (w 0x13d403c83d50656 0x10341cf819508fe 0xc40c483270822 0xb7c0ce823f0ab6) (w 0x49c178842b05ba 0x1b7c154410186b2 0x18fc03c82090d8a 0x13d423f82cf8472))))) (q (q (q (q (w 0x440cb80eb01da 0x10ac2ad819d0202 0xb74193823f081a 0x49c1ac82f105be) (w 0xb3c23741018062 0xc9c20680eb01da 0x17d411f85190062 0xbc428e81270a2a)) (q (w 0x59436842cf86b2 0x13941678037073e 0x4040938031064e 0x65c44c42cf86b2) (w 0xc9c08082cf032a 0x18740d341018062 0xd144ac884b036e 0xd8406b84030e9e))) (q (q (w 0xf54195822d088e 0xbc416e82590822 0x1b7c03342cf824e 0xe3c1c986c506ba) (w 0x8fc206840b059e 0x2e428a85f506f6 0xd6417885210202 0x10ba033c327024e)) (q (w 0x2342e38621009e 0x13f411685fb0892 0xffc0e483d506c2 0xc9c12c852100ce) (w 0x123c28d852305b2 0x2e409385150bea 0x19e1ac82f10202 0x1434167c1c9036d)))) (q (q (q (w 0x1b7c37c833b0116 0x8fc205874f0d8a 0x127c2b482dd05b2 0xcac223842b024e) (w 0x4041bd832707aa 0xb7c033842b033a 0xd6409382f105ba 0x274419d850c885f)) (q (w 0x37408a804d0066 0x1b1436f819906c2 0x10bc1c983fb07fe 0x19c2158569093e) (w 0x40405b80b10172 0xbc416c82df0062 0xdec193823f024e 0xb442cc403186b2))) (q (q (w 0x964018827304e2 0xb2c320403186b2 0x162c214852080cf 0x243c214889881bb) (w 0xc41ac80668203 0x12f421485f28333 0x964138859885a3 0x147428a820684e3)) (q (w 0x1baa0cec19d0856 0x10340b28037032e 0x103409f43278c82 0x13944c08184827f) (w 0x23741eb8323027e 0x10142008351064e 0x147c09382df0c82 0x9fc17a876104fe))))))))) (q (q (q (q (q (q (q (q (w 0x148422389ab0d8a 0x1034205851f0bf6 0x67409382bb04b2 0x8fc28c81990592) (w 0xc4215846f0a36 0x4fe1ae83590c82 0x127c04681bd0349 0x6962c3850d13f2)) (q (w 0x13d2193c9af0ab5 0x15c53d82ab125a 0xc9c135805b012e 0x35c4d586c5034a) (w 0x11fc1ae8361088e 0x4fc291855b0ad2 0xb24138819d03ee 0x49c20883590c82))) (q (q (w 0x66401882bb047e 0x69617a8236827f 0x15fc2c3823784fe 0x9c6215855b0ad2) (w 0x146c28f82370a41 0x10041c782710a32 0x674362824f049a 0x190422382c91356)) (q (w 0xc411f812706b2 0x123a018c13f0332 0x4fe04684a30852 0x666286842b09f9) (w 0x8de28d842b0ad1 0x11ba018c35d0061 0x156a11fc47f0856 0x1462127c5190856)))) (q (q (q (w 0x19bc39242718c7a 0x14d436080dc864f 0x14ac360862886a3 0xdc4212437b8062) (w 0x160c29986c086e3 0xb42217c51f0852 0xb46004800f0026 0x92a224c9bb04b9)) (q (w 0xdec37d823d0816 0x8043bc834506a2 0x92e1648127040a 0xd16237807909c9) (w 0x10a4241807909f1 0xd5c2174351868a 0x9c41bd8105093f 0x92c1b882bb057e))) (q (q (w 0x80410282c90df6 0xcf63b4833c8497 0x10bc13881050df5 0xc431482bb04ca) (w 0x2e4080442f85a2 0x1e92251c0bb016a 0x10a4272459985be 0xd5c21745fb89f2)) (q (w 0xdc409384a30b32 0x14bc08289dc885f 0x1b04004852d06ae 0xb141b882bb06f6) (w 0xb643c1437b885e 0x18142aa85730ac6 0x49c205837b0a86 0x10bc16283710062))))) (q (q (q (q (w 0x1e40c284e886f7 0x1dc4a8847301c2 0x1e40c284f08b33 0x4144b2847b01c2) (w 0x103405780770b32 0x10444c545998062 0x188419384ea8c43 0x155c28c855905ea)) (q (w 0x1034205859908ea 0x1542193c12f06b6 0x61403b85410c76 0x80c392879901c2) (w 0x1d9c2764599821a 0x434193859908ee 0x7dc1e686d70376 0x201c1c783d10406))) (q (q (w 0xb7c34d840706b6 0xdec09383570696 0x92c1b8842f058a 0x82c20680310576) (w 0x166401885408b33 0x6ec08683270aa2 0xdc41ab838f07a2 0x201c1e686d70576)) (q (w 0x7dc1a5869b080e 0x49c1bd82df0406 0x1594125842f058a 0x6ec36b810d064e) (w 0x101c1c783cd07a2 0xb7c1a588070d36 0xdec10181f706ae 0xdc412582bb024e)))) (q (q (q (w 0x1e22193c42f058a 0xdc60dd841d027e 0xaec1e485a109f1 0x49c200838f081a) (w 0xddc166833d0822 0x10c12b437b864e 0x22c3d681b9006a 0x5141c6827d05ae)) (q (w 0x81c191840b06f6 0xc4314823d088e 0xdc407280ed0ffe 0xb44125835b01ae) (w 0xc1c19b84110946 0xddc16680dd046a 0x49c193840705de 0xc9c1bb82cd0df6))) (q (q (w 0x160c214851e806b 0xd419bc3570497 0xd61938377059a 0x26ec125868b0bf5) (w 0x10441ad80d70062 0xd41ab8375025e 0xc9c1bb82cd05de 0x40407380e1069e)) (q (w 0xddc1668407021a 0xdd409383270d36 0x72a1a7c2ef006a 0x22a43b384e50eba) (w 0xc4237834f04e2 0x39c1ad83570576 0xb34203810d0202 0x49c193869b06ee)))))) (q (q (q (q (q (w 0xd3e177803506ea 0x1d741b8c5c70839 0xdee20880d7025e 0x28cc1bd8967023d) (w 0x404073834f0852 0xd6c097810d01ae 0x101c01a837506ae 0x49c01884110d36)) (q (w 0xddc16680dd05de 0x173c24f4035864e 0x17ec01886290576 0xb44251826504e2) (w 0x4061938377059a 0x120a1a7c0311465 0xc9c1bb82cd0202 0x149c09984608203))) (q (q (w 0xdee1938377059a 0xa8c13e870b06e1 0xd5c351824b0416 0x10341a7810106f6) (w 0x37401886290576 0xd41a5826504e2 0xb3416884a3024e 0x104406b832706ee)) (q (w 0xc436186fa8203 0xd5c454841101ae 0x99401881010852 0x128c09380350696) (w 0xc9c1bb82cd05a2 0x26aa01ac2eb06b6 0x102c080c75b0f96 0xb240ce82df058a)))) (q (q (q (w 0x49c01a80670c82 0xc9e215857e8547 0x147a1a7c27f0549 0x4141af8327864e) (w 0x93c15d82a30d8a 0x8f401a8641058a 0xc43ee85228547 0x104415180d7047a)) (q (w 0x65c4a34371806a 0x6dc0dc81c9124e 0xdec04588f886f7 0xdee13f80ef13f2) (w 0x14401a86ad0f15 0x10ac27a845d06f6 0x102c03b807906e2 0xb240ce8203047e))) (q (q (w 0x35c11e812700ce 0xb1412784110546 0x9fc15280350c82 0xb1412782bb081a) (w 0x1b1211fc0350c82 0xb14205823f0202 0x1904164819d05be 0x8f4093803500ce)) (q (w 0xc9c08286ec80cf 0x93c15d8067088e 0xd432082c9058a 0x19e01a8237024e) (w 0xc428b842b0a91 0x19c21585868203 0x148211fc0350202 0x8fc01a810100ce))))) (q (q (q (q (w 0x19e22480d6806b 0x146c11fc7c10a41 0xf4c21e820904da 0x103c01a82f10062) (w 0xa8e3208035024e 0x113c104826f047d 0x49c16e81f9087a 0x146c29180350062)) (q (w 0x1b4331821e847f 0xa34002800b00de 0xad40ce874d0eb6 0x2141e982b70baa) (w 0x49c11f82f10546 0x67632080350062 0x9bc19386b30a41 0x6741278523089e))) (q (q (w 0xd7c033419d8a36 0x113c13780310822 0x146c290823d0a46 0x8f42c34067833a) (w 0x8dc033842b033b 0x8fe028825c843f 0x104410f835f01ae 0x82c19382f104da)) (q (w 0xd4033842b08ba 0xa8e3e08586843f 0x9b4033842b043e 0x87e11b803505e2) (w 0xd4178826d0545 0xdc6033842b046e 0x9240cb8113006d 0x10d43ad898d081e)))) (q (q (q (w 0xf4c1b88209087a 0xc4093821f0ab6 0xbc4033842b0c82 0xa8c11b4037806a) (w 0x161a10fc0670856 0x18fc36286df085a 0x87c10583270656 0x8dc2fa82d90c82)) (q (w 0x15d429b824f006e 0x19c2158127006a 0xbcc1858326843f 0x18fc4d583230656) (w 0xb742fa8641081a 0x10ac01a85750a6e 0x926093803700ce 0x161c151c23d0865))) (q (q (w 0x19c215823705b2 0xdc12486c50dbe 0x3ac00d802a8493 0x18fc1ed82391322) (w 0x82410583270656 0xd410f826d0492 0x49c01b85f50c82 0x19c21585750a6e)) (q (w 0x67412a401b849e 0xdc11b82d90816 0x662015c0670856 0x25427a819b028e) (w 0x8ac03b808500fa 0xffc0c4802b04fa 0x10f411683d507b6 0xb7c00d81f90d8a))))))) (q (q (q (q (q (q (w 0x15d401b85f505ba 0x1904033842b0a6e 0x6e01a8031024e 0xe7c015c3fb0281) (w 0xb64342863907aa 0xbc400d8035024e 0xc439e87fd0cda 0x19f42844037806a)) (q (w 0xd5c01b84e308da 0x104406b801b081a 0xde01a82b500ee 0xd417d82b5010a) (w 0x19e00d835b06ee 0x1d8c1ea83ff0335 0x3ac1a485fa81d7 0x7fc471809505b2))) (q (q (w 0x19b4042807d03fa 0xd401882b50e7a 0x10441ad80d706ee 0x3ae00d8357024e) (w 0x3c400081c303bd 0x14408e811f01ea 0x18e422a81890266 0x9c42a985590aae)) (q (w 0x49c033835701d6 0x9fc0f5827d006a 0x6c1ad80d70502 0xd6c01b40018822) (w 0xd415a80850036 0x9f4000849501d6 0x14b2000c27f06ee 0x1a7428f403783da)))) (q (q (q (w 0x35c206852106ae 0xd415982090822 0x146415a808509ca 0xd41ad80370002) (w 0x613f827d0036 0x19e3aa866d07a9 0x1b6447183cf0055 0xe7c01a89710c72)) (q (w 0x19c015c127073a 0xad404281ed0062 0x4fc16a40eb806a 0x3c606e823d0816) (w 0x17ec19e835102e5 0x514078841d0e16 0x10442068447071a 0x7e4138835705b2))) (q (q (w 0xd4093877911c6 0xc416884a30036 0x9f400082cd084a 0x210403940f18036) (w 0xe6414f838b00c6 0xc1c4c9406385ba 0x238c1fd83370542 0x3c401a842500c6)) (q (w 0xb3416884a3024e 0x18e00d827d0002 0x7e4039c36d05e1 0x1094078806304e2) (w 0xd40188001059a 0x1dec2b340018036 0x19c2b283230aa2 0x238c1ce864f07aa))))) (q (q (q (q (w 0x24ec334406392e2 0xe5c00c82f5013a 0xdd4111813d0aca 0x1ec41ad80eb06ae) (w 0xe3c01583ff07f6 0xbb419783d50ace 0x102c4b880630bea 0x49c01a8031081a)) (q (w 0x9f400086fb059a 0x6000852f0036 0x14ba015c3570035 0xb642fa85350d52) (w 0xc0c197837305e2 0x95416c807280c7 0xd400d8001047a 0x168c47140678816))) (q (q (w 0x14bc205800100c6 0x49c01a801b0606 0x403185ff00ce 0x102c09380350036) (w 0x19c29a895e80cf 0x6c00080630606 0x18e2058127006a 0xdc29786b30a69)) (q (w 0xf5418288e30a66 0x19e2ff82f104da 0x1ce29782a30a69 0x6c16680010349) (w 0x1aa42b240f1871e 0xb64000840b01e2 0x102c39781b281e3 0xcec28540f5881a)))) (q (q (q (w 0x3c424e856701ea 0x1b641ba80e7027a 0x41ed835b00e6 0xe3c16c85ff059a) (w 0x18c03383ff060a 0xf5409380350036 0x19e00d8357006a 0x1ce2998317006d)) (q (w 0xca419183cf0c72 0x100403985f481e3 0xc04197832901e2 0xb3403180670646) (w 0x18e00d8035024e 0x102c16c86a901b9 0x19e03186fb0002 0x19c178836d0801))) (q (q (w 0x19e09380350036 0xd5c12584a701b9 0x10342058067071e 0x19e03180010036) (w 0x1fa437d86b304e1 0xb4417888e304da 0x49c01a801b0946 0x3741258067084a)) (q (w 0x6e015844700c6 0x7e411e88fb04e1 0x37400d82d90df6 0x109400080310816) (w 0xdd2000c06300ce 0x1ac04e401b8b46 0x2c002805f0ce2 0xe74200402b80f6)))))) (q (q (q (q (q (w 0x49c2a1852b11c6 0x4040188629006a 0x404178836d0002 0x402031c0350002) (w 0x22ca033c00106b6 0x1a544a88501020e 0xf540c480e7073e 0x13a403380d70c72)) (q (w 0xcbc176801b0822 0xb341bb80630bea 0x150c01a852b0c52 0x42a281270202) (w 0x3d448540678062 0x14fc111827f0032 0xe5c015828d01d6 0xe3c1ff81070276))) (q (q (w 0x1ec440983d512a2 0xb74166837700ce 0xcbc176801b0a82 0x18c2a1852b0bea) (w 0x408080310c52 0x4041ab8127006a 0x2444e840018002 0x6e00082e48033)) (q (w 0x35a015c3e505c9 0x20440440318b4a 0xfd42804035800a 0x62426981bb0392) (w 0x1ec44fe895107b2 0x4c4060811a80c7 0x213c1a1824705fa 0x114a033c03901e6)))) (q (q (q (w 0x1ce1ad84cd0b3a 0x25441a685f5080d 0x150c29587b113fa 0x1cc0c483db065e) (w 0x3061ac80010a2e 0x1404033835b0999 0x151c17a80c10392 0xfc40398191136a)) (q (w 0x40c2a284b106ca 0x145c03183930a96 0x1ec44fe89510002 0xd64239835706b2) (w 0x18c1c985ee80c7 0x145c0ea82e480cf 0xd6403184e90f76 0x26d2031c00106ae))) (q (q (w 0xd64031844700ce 0xee4172406386ae 0x1ce0e4882480cf 0x972060c0010c01) (w 0xed444840dd85c6 0xf6a075c52d0a72 0x13ca06fc18501be 0x1a7a078c559077a)) (q (w 0x1f5a079c41b081a 0x26341c982df0d82 0x183207ac5550a5a 0x156c07880f5013e) (w 0x266c20d840d06ae 0x1254275896f0b82 0x972078c0f30d1e 0x1154028826f134e))))) (q (q (q (q (w 0x3c6078851881e7 0xd5c2ad81350a31 0x266c078841b01ae 0xb92078c99b06be) (w 0x225426740f587be 0x40e13b85508203 0xbc4202839d0bf9 0x2dc1cf86d0823b)) (q (w 0x40788102824f 0x2722078c55911ea 0xb52081c7310b5a 0x53c45b413b8116) (w 0x21240da413d91aa 0x2dc35189f7027f 0x19443254141829e 0x4e43814147935a))) (q (q (w 0x64616d884c82e7 0x33c29b8a630e95 0x71c0e480108333 0x66606381990337) (w 0x249c00881650305 0x298a0cec0c70aea 0xc6c2c941a5819e 0x15a20e1ca190b1e)) (q (w 0x156c0278549115e 0x70c51f809d0c5e 0x148c0d286e50b0e 0x3442bf819d0212) (w 0x5e452841998332 0x66406780f70362 0x6c4092809c833b 0x31c2ba819d124e)))) (q (q (q (w 0x6660678a630332 0xd7c50c802b0b0d 0xe042c3419d8b1e 0x105c0a2835f0afe) (w 0x156c2b4827f0836 0x664370858f147e 0x6720d2c199030e 0x66437081a50002)) (q (w 0x12e4531836e8333 0x6760cc807b0102 0x15a20d2c19902f6 0x11fc2ad82bd069e) (w 0x6642c88077010a 0x6740a98a150b1e 0x1c54223870a833b 0x70e07e87ff01a2))) (q (q (w 0x25aa0efc0fd0399 0x7ae0d281990a6e 0x274414c816d1231 0x15d40bf80c70362) (w 0x1b940ce81a50332 0x3f41af800314c6 0x20dc2b4421f83d6 0x4407483db0576)) (q (w 0x4b40a481b7021a 0x1b942c7821f0302 0x21453180550ab6 0x6740d2819900ee) (w 0x460f580fd0006 0xa120ccc2bd0eb1 0x1943dc419d8766 0x20540208880834b)))))))) (q (q (q (q (q (q (w 0x19741724041836e 0x87e0ce82e483d7 0x9140fe823513b1 0xd7c0a481530f92) (w 0x20da111c17b06b6 0xed425b827f1062 0x11040bd8077028a 0x26b443d815302a2)) (q (w 0x224429f423582a6 0x14fa11bc5410a96 0x152c2a3854511ca 0x8e632e89ad0a82) (w 0x1e52123c3b50509 0xbdc3af42498416 0x1cc3d4424b8bfa 0xcb419580070bea))) (q (q (w 0x1ca127c0091322 0x20411a407385be 0x15ac1be8566846b 0x133c41b84d084e3) (w 0x75c01e427789ba 0x1c4432382a48503 0x158418d85188533 0xa0411c82990aba)) (q (w 0xaec32e835904ee 0x2141ad8077028a 0x54c0bd81490206 0xa7e323837e8533) (w 0x2214154827f1241 0x1602151c20b04e2 0x156214fc2a3053e 0xa7c321855d06fa)))) (q (q (q (w 0x1a94410826d0472 0xe3c4ca823105e2 0x43bb829907b2 0x5143e481030cba) (w 0xd9403b814902a6 0x40e042817b06b6 0x9dc118c28105c9 0xa6632e8001135a)) (q (w 0x1dc1ac82af1322 0xcc43d882bb010a 0x197c1ad81030032 0x8d40bf817b02a6) (w 0xa7e00082308207 0x2140a9865d135a 0x10c38980408547 0xd8414c404184d6))) (q (q (w 0xa66042815300ee 0x88402b800f0081 0x104441083db0bfa 0xaec15180d709aa) (w 0x5ec0a481530532 0xd84042800f0006 0x1342020c17f046a 0xd7402042218b7e)) (q (w 0x160441b85648083 0x18ec41b85408533 0xa8c057856a8547 0x15641be8556815f) (w 0x19744d680af0aba 0xdfc13f8270815f 0x26440574271935a 0xf5c06f82bb071e))))) (q (q (q (q (w 0x20c414c40af87b6 0x91c4d685810c8e 0x3a400c822281bf 0x8d40bf80fd025a) (w 0x9c2074c17b0cbe 0x54c1238145071e 0xaec38882388447 0x37c123822307b2)) (q (w 0x1dc0bd8041010a 0x1aca111c14502a6 0x152c2b5858f1256 0x10406f82230b12) (w 0x54c03b817b0206 0x18ac26e40df828a 0x1222111c58f0a4a 0x136426884e11262))) (q (q (w 0x136a14cc0010462 0x6ec14c80010462 0x643cc80fb036e 0x91c06f821d06be) (w 0x24417c89ad0006 0x40c04280410cbe 0x5240bd817f046a 0x3a426740df82a6)) (q (w 0x9bc12e804f00a2 0x14fc2a88455047a 0x2bc06f85590ab6 0x1dc0a981450082) (w 0x214081817f02f6 0x2be123853e8083 0x275206fc0fb0229 0x69c4e840e98592)))) (q (q (q (w 0x197c1178333045a 0x69e0e284448207 0x25ca10ec2471201 0x9762af823584fe) (w 0x253214cc1971399 0x278a157c0e30cee 0x75401e42cd832a 0x6ac3c887c685a3)) (q (w 0xe426381c70392 0x101c107829685ab 0x6cc09f810b00e6 0x20842fe8039098e) (w 0x20ac26a84cb0822 0x9fc16a84d905ea 0x178432a8111099e 0x24404784d10f46))) (q (q (w 0x135c26e841b082e 0x44601c84c706ba 0x133c26f82bd04ed 0x2742e680770082) (w 0x6d4107c1510bc2 0x44401c84c708d2 0xe410784c684ef 0x13441048794841f)) (q (w 0x1dc3d1804304d6 0x133c26e841b013a 0x17843d182888087 0x1740dc80430c3e) (w 0x44413b81c7041e 0x104441084690bfa 0x131c26584d5099a 0x29e452e40438072)))))) (q (q (w 0x54c02e835d088e 0x10c2668039098e 0x17418f897c8087 0x133a088c1530dc2) (w 0xb6c20b86cb0c6e 0x122408884dd09c2 0x134404887a30caa 0x131c262808b011e)) (q (w 0x5b434c41118072 0x1040da81b90f4e 0x260415d82bd09be 0x135401c84c709a2) (w 0x131404284cf08d2 0x41f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,129),(3,1026919682631073927),(6,1026919682631073931),(8,1080966727188471920),(10,80273610948624),(12,9335079424828693086347),(13,8188248126),(14,133055336538247),(17,68915671629080378624761991),(21,576525631207858238),(22,14429921343),(24,12215238702),(26,1089973376687325319),(27,14497112150),(28,516155),(30,524351),(32,1121499123834839191),(33,9334876755691588542510),(36,576525631207727166),(46,118209782366271),(49,1139547611097399374),(51,576527829425643582),(57,139101979762861),(79,4612194984015260295197),(80,873790146729820294),(81,873792345753075846),(82,873796743799586950),(83,124804368777350),(84,752166015869927494),(85,9150458859502760444038),(86,873793445264703622),(87,1089988771393232974),(94,1026919682631073959),(96,63229099958334),(98,508942495712141337),(105,7932942225992777425031),(107,11677450286),(108,972895731106586825),(109,623978908260229533159916683398),(110,8486466094259799449614),(111,71333560175304735051579531),(116,139104932765880),(117,73147908171417618089730098),(120,14362787926),(121,7895715429135225053231),(122,576529479699882046),(127,95669055742090),(128,7895990152011029422136),(129,344407132271707200249010179025904319185035),(130,4243215057748501389391),(136,76169964371479705302777902),(140,37783433386475137605541914),(142,626472923923379638055808286908),(147,1139547611030061237),(155,4169446089253156413457),(157,698125018626482250),(158,73753441109525380510212277),(159,846779546229653676),(160,1094507213153018030),(161,131953543487656),(163,1089984365360316442),(166,4612231017210124443673),(172,950361788171845811),(173,1089971177462849682),(174,13087727702),(179,118210855911559),(184,73449401720558119835222150),(185,4722875425365625643025),(200,4612167953620597448730),(204,4464643538427195088921),(205,9335133469124001595504),(206,16241320039),(209,549472143847866394),(210,103366643605651),(211,68723839311888),(224,138554571751483),(225,73449143452635238231269527),(230,873798944500670602),(231,128106997809320),(233,9150688575523980214422),(236,7674777891949513916554),(237,76171477315281164759933111),(238,544997681681326127),(239,7158178974346683703447),(240,4722659249834531618863),(245,8929260077246053302334),(246,14497276099),(247,13826089098),(252,133605495595214),(263,623974373755262176390680068142),(265,36876480731318336772235290),(270,73144734935103128461762622),(271,1089941486755962942),(272,6419984899992422236206),(273,8929305091251691765874),(274,891353100413998297987756130342),(275,65289927034748691030958154),(277,8412710711340798935190),(279,136903225057464),(280,70376932425775),(282,4243233078744281964594),(283,599227664146081498113868677170),(284,8929260077251287433266),(287,360331405865377809),(288,8966158069546815512711),(289,13691871370),(290,1080992019110232232),(291,16241320023),(292,35667554893689309088047126),(293,626472924366146538418315321538),(295,344407132454295935657919148700876078891143),(298,549489738181656650),(301,114904267309126),(302,614082941444634549489037434930),(303,43985767284750),(304,78620383592518),(305,113809789468807),(306,1026940026482163906),(307,16644513965),(308,76473524289234387064185026),(312,73144366040767246130405426),(320,516143),(322,16241320050),(325,117661972979858),(326,133055135768722),(327,133055269986450),(331,918844286824349742),(332,9187573050422951600297),(334,1007640),(335,8188248111),(337,69520835217887529735479318),(338,531473140380483606),(339,531473140380385302),(340,531472590289027094),(341,76471457997163262328856714),(343,68915671633577930871070874),(352,9187505488733838868674),(355,1121529362552316105),(358,9187573055923462529205),(359,1139513521673158810),(360,516151),(361,8966085996559346057350),(363,549489187821797402),(370,70376932425790),(371,136355683680375),(381,14362820694),(390,16376553667),(391,1134975281925840971),(392,58639802135330033620893830),(393,133603012305043),(394,8855473083357954695207),(396,1040393640692138040),(400,972895730905047175),(410,76473745663674068514472104),(412,138554573168812),(414,16644489273),(415,1117010367815032890),(416,8744238626131537256495),(418,100061397123095),(425,9003105606937009922230),(426,1859791),(435,1139544862049927341),(436,4722911454162846187575),(437,2064507),(446,36876591452328371157786674),(450,1121496924475957398),(456,977399330868134008),(461,133052651946096),(464,6752183951195412414550),(465,9335169527061367193780),(466,1117027414004367540),(467,9298262528113656627335),(468,9298276039463032750258),(480,316950433490470862504117895225),(481,544999334170386520),(482,38690090871222506590363704),(483,1139544310817661106),(489,131955691233486),(497,16912957563),(500,12483256435),(502,102266796204086),(505,1094478076094898330),(507,601692661014597147454121156634),(508,138551150149809),(519,9335174031209676865718),(522,138554572284025),(524,616567590663134074275762970824),(527,1139547611231822045),(528,1094478076094898315),(529,576527828351696951),(536,3186959),(538,1139547611231617208),(540,4464621029226359283768),(541,69521204589669852747317382),(542,1089989871509602502),(543,1035908187906162790),(544,1089951383434608754),(547,1884387),(548,7600418889774200782895),(552,544971292731129894),(559,8855486620552029077654),(563,80273610948632),(579,80273610948636),(595,36876591452328371157786706),(596,819735405792378934),(597,837749804301860922),(598,9187577558973267247304),(599,1859759),(601,927821796849270862),(602,963869287847886934),(603,80273610948698),(604,1080944184179867760),(605,80273610948714),(606,1116972981198831736),(607,1135039059975479354),(608,7969961798434873278543),(609,1135006073687965820),(617,1139544862318100653),(641,70376462540859),(664,1080990366620901488),(717,544997684231815238),(718,576496490189807633),(719,3800470679781707800623),(722,12215238719),(723,136355683623031),(724,69520134534379144305860742),(725,576527830633734206),(727,752166015937077346),(728,3800308532600855978026),(729,76171181649373509183799343),(730,131948912025659),(731,12483674175),(732,12483256427),(733,968389380350853254),(734,136354878636151),(735,517963990832963654),(736,136353804632183),(737,136354878374007),(738,8855198355534348337206),(739,481917598943272974),(740,102266258858047),(741,8965991420966902775942),(742,118209782169742),(744,9298276039463032791218),(745,4169256928722152669222),(747,4464621029225151324198),(748,118761685377159),(749,3800425643785434161174),(750,563014832191529022),(751,1117024664419229808),(752,113809252540462),(753,139104596893867),(754,1139547611231568050),(755,963850593868234838),(756,950362337122140307),(757,576496490458341424),(758,1117024661198004336),(760,1134987379708313724),(761,80273610948672),(762,1139536064882999490),(763,9150404786065225793596),(764,16980418746),(766,1026937277300465858),(769,1117019165250478158),(770,16980418780),(771,1135043459901522039),(772,70376663900219),(773,117659958960192),(775,66797874463208162963890283),(776,16980418748),(777,1117010367815278650),(778,133606032556210),(779,16309330098),(780,12483674158),(781,8966085996559346000006),(782,80273946034240),(785,102814740168794),(786,136354877857898),(787,102816082477195),(789,549504033309073455),(790,553978492321456153),(792,576522879072960559),(793,133055269232704),(794,1139547611231699122),(795,4501523518525920698394),(796,9335174030109896622264),(799,1139547611231748312),(802,1523835),(803,1089997560506671187),(804,138542827675707),(806,1035930175722233917),(809,1135002767971557422),(810,783706608773414958),(811,3800385093794521276433),(812,4501487489178541875226),(813,1035923583082487942),(814,133056343752823),(815,16711983288),(816,102816686727315),(818,76472970801336635897733314),(819,118761216123083),(820,12483518599),(821,1094498968694874259),(824,8486326530506415587462),(825,16711983319),(826,103916332548273),(827,102816753819802),(828,563012083009683516),(829,101717040849064),(831,851250702679785528),(832,69521167655635012883234963),(833,517972787932512298),(836,133605831188693),(838,134706416476306),(840,9297996782743446888502),(841,126456051982426),(843,1117027414004408500),(848,977399329055998120),(849,1974499),(850,132505916866767),(851,8929061902373466005673),(852,4501487489728901693519),(853,131953072807985),(854,16106528815),(855,68723772203067),(856,11677458456),(857,3948067152569081397327),(859,118211594215559),(860,1089941486756053054),(861,9039481123398356762680),(862,118211393167510),(863,34156102471265843266838545),(864,1121521666105114818),(867,601702334265841999153923293240),(868,1139547611231781052),(869,1089989321216409735),(870,133606099534002),(871,37783433413511580656353362),(872,1139544862250991788),(873,56826413369841905283326031),(874,9150404786069051015230),(876,1085492868750647490),(877,76471531802160004332847150),(878,414381198463688733),(880,1094477526070509718),(881,100617260679225),(882,1094477526070542490),(883,9150620953899537244219),(884,139104059367485),(887,16711983286),(888,6973445756352803037209),(889,133049497862206),(890,133605160050835),(891,571983612963129092403693600828),(892,549489738181656602),(895,136354877857856),(896,133605831123122),(897,576496490391142429),(898,136354878759031),(899,136905573990569),(900,16107135088),(901,1094498968359362743),(902,127008090284167),(903,136903627784342),(904,4353895520541424082966),(906,116009685147786),(908,134702725243050),(909,1040449725517127830),(910,4722929494949835956253),(911,1099011914909311159),(912,4464630041924447559750),(913,131955691249870),(914,8486331036855090684078),(915,1099011915244781735),(916,113809789468811),(919,6604483882421530288210),(921,968376736503939206),(924,118761685926023),(925,12214820918),(926,69521204589670402503540930),(927,75264635363109006095343816),(928,136903963369680),(930,4612167953620597694493),(931,8486331036855090659496),(932,1139544862251253964),(933,58639839069354977142194310),(934,15906570445),(935,1099011914909532372),(936,116010826260627),(937,1121529913046130869),(939,810743601982406719),(941,1139547611231781084),(946,9187564045973885362352),(950,4353900032388126924879),(951,3947959051882494025745),(952,562999986703786013),(953,1094473127419191359),(954,968369587530244159),(959,1040450275608510671),(960,4612167953620799184925),(962,1139513522210095274),(963,70376932425787),(966,842273747041968275),(967,8522904704549994815513),(971,4464643538427194843158),(974,58639802162356030840946826),(975,126456051843135),(976,118761685901447),(977,824254399454986286),(979,1135009922515615898),(982,842270998531358858),(983,1099011912291958931),(985,9187564044322335940742),(986,68723839295536),(987,1139544312495382732),(989,1035941176207663182),(990,76169300311222052193616014),(991,124806851911818),(992,481935193277063238),(993,8966135536155247419546),(994,14564352151),(995,810743601982406702),(996,9298280542513306992820),(998,1022375945392742442),(999,68725718605888),(1000,126456051982442),(1001,9335174031210079281335),(1005,9335079443522672844994),(1007,69819414095847609778446350),(1011,1089998117913944265),(1013,1139544311555596466),(1017,1040450275608019079),(1018,1089975025887764626),(1019,8929066404872709161106),(1021,102816485294234),(1023,1094477526137757862),(1025,1094493471136735379),(1026,481935193277063182),(1027,1139544862318362829),(1028,8929061901822569136274),(1029,1040450275608289415),(1034,8929070911221921120426),(1035,842273746773524627),(1041,7969961822627082592394),(1043,851282596369686674),(1046,133055471313042),(1047,1040450275608486035),(1049,1121530463137489065),(1050,76473708765688919074701484),(1051,517963990832963606),(1052,136355683942519),(1053,819754099772031039),(1055,119311374639250),(1057,842273196279382070),(1058,1094478076094660755),(1061,103366643761299),(1062,481935743771074586),(1065,4722659250934311739417),(1068,6899906535768877908119),(1069,9150548929847785488503),(1070,873796744135131270),(1072,4353949574183386660902),(1074,8486470663288824971398),(1075,8929066404873044705419),(1076,563012080190840849),(1078,118207634554904),(1079,599232499111764944048062873734),(1080,4353949574183454040102),(1085,100615448510550),(1086,824243403734728790),(1089,100615448510488),(1092,1089970077414260850),(1093,73450730012249808406995078),(1094,837768498281513018),(1095,133606032556246),(1096,36876591452328370083913778),(1098,62126769504303),(1099,35667554911710304667295782),(1100,98967590600768),(1101,9335169527061702738093),(1102,7158165463547801387146),(1103,12214329372),(1104,12214452287),(1105,102814740168768),(1108,1035945575864393792),(1109,12214550591),(1110,138550679928895),(1112,36573806464478319221088278),(1114,121510397894802),(1116,3948013104425213616154),(1117,56523739179596072250032191),(1119,118209245298823),(1120,833262149740863630),(1122,73147945028910507017592978),(1123,96217066496016),(1124,1099011912761753775),(1125,56523739179593322934091839),(1126,842270998598467727),(1128,16913244361),(1129,12214329360),(1130,1099011912359174291),(1131,12214681663),(1132,968374534997622918),(1133,58639839069350577686372486),(1135,74962293209714411527602344),(1136,968374537145409671),(1137,8892357585203820658882),(1140,102262970753082),(1141,9150242661980829327447),(1143,4908912641489139218137072927146134),(1144,134704335896755),(1145,4501523517975896342554),(1149,4501419935184466886730),(1150,481939042305916970),(1151,72542411870112066050580494),(1152,4722897966455654572094),(1155,73146875099735434166681735),(1158,16174759999),(1160,103916131229846),(1161,9298194954321929101383),(1162,73148498557346151113310342),(1163,101167351849095),(1165,133605830647955),(1166,133602945056915),(1167,75264635363083714307678358),(1169,465521978879489530049099808910),(1170,124806650757288),(1171,8412557571359201657000),(1172,9335174031210079256727),(1177,4612194984015327404061),(1178,1094478076094898346),(1179,1094477526137757831),(1183,626472622319213125289305907372),(1184,76473708765688919074701489),(1185,968376736571383955),(1186,1040432681274720431),(1187,69823878640316744065187990),(1188,1139513522210095258),(1189,98967590600810),(1190,1026919682631098536),(1191,68915745411550324989280394),(1192,927840490828922958),(1194,4501487472134567878682),(1195,4243233079294843084879),(1197,569508637365048019613859307578),(1198,1139547611231748280),(1201,837769589873303595),(1204,1139544311555645621),(1208,16711983320),(1209,4243233078744013488178),(1211,1099011913835569335),(1212,124806113878154),(1214,1094498968627724434),(1215,563012080190840879),(1218,8412706208291061620930),(1222,1139547611231649980),(1224,1089998668676251814),(1229,126458199982199),(1230,623997044361407791257462661287),(1231,100059920670736),(1232,1022417731935420554),(1234,1139544311555612853),(1236,103916131229862),(1237,9335174031210079502548),(1238,1982587),(1241,409871001766641678),(1243,13825433678),(1244,355820107844632593),(1245,113253993013263),(1246,783706608773414975),(1249,133055269232668),(1251,453131393819343980140637315086),(1255,8966081488009433268358),(1256,76472970648196653763477643),(1261,138554572234864),(1264,7158178965549248299142),(1266,1035877398157582407),(1267,1007680),(1269,1026919682966642856),(1270,126456051982451),(1273,16644006008),(1274,15436046438),(1276,1080966172666880043),(1277,126456051982360),(1278,1139547609419407541),(1280,1135033564296872055),(1281,1117024663345487984),(1283,8965959893569615552647),(1284,69521167673662056447795350),(1285,1117019163908300858),(1286,1859751),(1287,136355684073591),(1288,1117024656970113136),(1291,1080990362393010288),(1293,1040450275608486038),(1295,76473745663680668939780263),(1297,126458199466090),(1300,1080990368768385136),(1301,131956832059439),(1302,8523269561548874596490),(1306,481939042305957930),(1307,463901001410535438),(1308,117655865213017),(1309,7158178974346951868550),(1310,1090003065380651154),(1311,968376736504209471),(1312,118209849516210),(1314,3947959048583220944913),(1315,2914864813214439653393),(1316,544997681681260569),(1317,102816619479187),(1318,73450729886136376067539078),(1319,69521167570066619963170950),(1321,131953073193023),(1323,8929174493463661822102),(1325,58639839069354975732777094),(1326,8966153565397432328338),(1327,8966135550998922846354),(1328,102814740168732),(1329,1080966725309087856),(1330,837749804301860987),(1332,968376736504135827),(1333,16241352768),(1335,968374536943911051),(1337,1116995522328051832),(1341,626456299680519723188659241094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577461 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83c26e835d14b9 0xe4263807b010a 0x24443d3420f898a 0x16c2f08a5b02a2) (w 0x131c1078729013a 0x44426284cb0072 0xb4426284cd0086 0x4461b080438502)) (q (w 0x16409588170965 0x61c0a28238841f 0x23c25980cf0dc2 0x28fc1af820f013a) (w 0x228402180390a02 0x140402186270222 0xa8a11cc0390222 0x6e4020854d057a))) (q (q (w 0x1dc51f853f0836 0x244372854b08e6 0xe428080fd06be 0x8e4040807b0966) (w 0x10e08880431142 0x99a088c0410309 0x42c4f58375079e 0x2c43a38389126a)) (q (w 0xf3c1d4423982a6 0x44c0e4810d06ea 0xe2405887470472 0xff41ba423982a6) (w 0x39c0cb80ed0752 0xff40e840e78712 0x1ffc39280e506ea 0x8e409f895101ce)))) (q (q (q (w 0xe241ad83570282 0x54c35187010db2 0x3961ac852b0a86 0x4073c04305c9) (w 0xa1c03f82b88283 0x9437041d1842e 0x7c5034217804e 0x9de44a80d68473)) (q (w 0xa263c681090349 0x42415789250c29 0x59407181530dca 0x29c0f8870a8547) (w 0x24d40d282af8146 0xa244bc870a834b 0xb56005878d00d2 0x60c0c382a307e5))) (q (q (w 0xc7452642a382a6 0x61c151891b095e 0xb560a9800505aa 0xb8e0a98a0d030d) (w 0x297c19083d1033d 0x38c16a80d506c6 0x60c1c48169030e 0xb5407289e102a6)) (q (w 0x1c2c0f881870546 0x2782176c15305c6 0x1c2c0f882ed019e 0x54c0c382a305c6) (w 0x2144e742e385aa 0x7243d380910102 0xbb616a8153016e 0xc3446487270cb5))))) (q (q (q (q (w 0xbde059816d1352 0x11cc14c8a490a99 0x35c2a4851712a2 0xbb4021835f06ba) (w 0xb8c04082f701ca 0xb540428a5d02a6 0x2040d240e585c6 0x39617180e50842)) (q (w 0x10da14cc52b0399 0xbc11280530862 0x4c4099868305ea 0x174c08d81210a8a) (w 0xa640c380bf01aa 0x152c07783bf002e 0x10c29f82470a2e 0x5c04780ac802f))) (q (q (w 0x6d401f852b0a8e 0xac25d40178366 0x433880650882 0x1ab408d402b8cba) (w 0xac0408187017e 0xfc00b835906ba 0x3940da81b301de 0xdf200bc04301ae)) (q (w 0x148428f852514d6 0xbe08881808057 0xda201fc13308b5 0xba029c4170816) (w 0x4460658065832e 0x9041b5813d0809 0x1c7c46a8447014e 0x4c64d6842102d2)))) (q (q (q (w 0x4fc09881c30305 0x4c605b89ad126a 0x4c609881c706d5 0x102c290803f03c9) (w 0xfe20b80d70376 0x31c4a581c906d5 0xfc09889ad0ffe 0x4b4086894a827b)) (q (w 0x12ec11c80cf1182 0x6b409e8091011e 0x4f601f8131135a 0x4f415181df0dc9) (w 0xfe29a89ad007e 0x252c06381cd0dc1 0x1084098853501ee 0x4f64d6803f126a))) (q (q (w 0x4c41b586c9033d 0x4f409f810b0162 0x4c64d6803f126a 0x4c449b81a50305) (w 0xfe4d6803f0842 0x3fa098c4210349 0x29c068878d0512 0x26b438a870b088e)) (q (w 0xbfc4e8836a827b 0x4f44d68131035a 0xc144a64169819a 0x3340b483890f86) (w 0x4c408481ad0ffe 0x5a64d689370306 0x5a422385cd12f9 0x2c09881ad0076)))))) (q (q (q (q (q (w 0x24dc3ff8183027a 0x188c372413d935a 0xfac4d68937027a 0x78c28d413d807e) (w 0xfc1f584170816 0x20409881bb0312 0x67a01fc13d135a 0x23c4d089690c6a)) (q (w 0xa8c071836b0122 0x26b409e803f0dc2 0x4f615d82a4807f 0xe4201fc03f0c89) (w 0xe4c1c34169857e 0x70e10087b6834b 0x293a0efc6db0c31 0x10ac3184201800a))) (q (q (w 0x8e60f68822844b 0x16a214cc2ff111d 0xc30d42e3800a 0xbde215871c85db) (w 0x1cf2155c00b0555 0x176c02142f983da 0xc06458804285fb 0x122185c1fd0831)) (q (w 0x22e40214049876a 0xc5e21383ca861b 0x16ca18dc4270b55 0xd84107431f83ae) (w 0xc9e00086d4841f 0x1bda194c41505c9 0x75c4e3432f8072 0x79600081e483af)))) (q (q (q (w 0x2312102c2050615 0x1fc340430b811e 0x83e02a820e8667 0x25f2193c03d064d) (w 0x214c4f34337895e 0x6d40dd873b053a 0xcee01f84170816 0x26b4150808f066d)) (q (w 0xd0e1f584ba866f 0x6cc1a4c6f113cd 0xcde19b833a869f 0x63c152827d0d8d) (w 0x42c36489f3057a 0x104c20581ad01fe 0x1cec03c8337135a 0xdac048829d007e))) (q (q (w 0x1cec20b840b069e 0x6d203cc29d007e 0xa7439d80790692 0x1e601f84170816) (w 0x6b604783430c45 0x1912152c32d088d 0xfac29a407980f2 0x71c49243378a5e)) (q (w 0x94c36441c78392 0xcac0e38207080a 0xbc2129c393065a 0x1cea134c6a504d2) (w 0xc620c6c03f031a 0x111c1ab8709082e 0xf12196c18d0633 0x4fa19dc4130816))))) (q (q (q (q (w 0x19fc1b58407069a 0x1c241ad835903f2 0x26b420b840b0676 0xfc03c80f1031a) (w 0x1c2219dc9f50c8a 0xcec1ab835f04ee 0x105c1968389071e 0x6364f3818d135a)) (q (w 0x111c12982c50c7d 0x19144f9863503e6 0x185c1b583c7031a 0x26b401f807901e2) (w 0x15dc0fc840080f3 0x15420c6c3050606 0x37606e825f13ca 0xfe01f81530c89))) (q (q (w 0x7aa13bc05108b9 0x64c28841eb8002 0xec4172432d88da 0xd0e1b384008677) (w 0x1422187c30f0add 0x1d6a1a4c4e30776 0x144a089c98d0226 0xd3e324848d038a)) (q (w 0x1814471880704c9 0x6ec16285f686a3 0x100420289e70e9a 0xdac20b840b0e92) (w 0xd8444a87c686cf 0x2d405c851d031e 0x7c41328169053a 0xdac16f87090e76)))) (q (q (q (w 0x30c1ae89f486d3 0x6241ec89f286db 0x5144f3889508a2 0xe0c1b4836d00f2) (w 0x191403c814f03f2 0x53e384803f0e76 0xa8401b86650565 0xe0c1a8836686d3)) (q (w 0x1e41b58153066e 0xe1a1a8c9ad0c8a 0x279c18c83510d76 0xafc15d84130816) (w 0x54c39d829d031e 0x27cc32289ad00f2 0xcdc1b587db058a 0x158c1f58572831f))) (q (q (w 0x35c1ac814e857f 0x105c0fc836106d2 0xafc0c7836b135a 0x27cc0dd8052829f) (w 0x1cec3ad840713ce 0x191403c814f02a6 0x70a029c36b135a 0x8a410382f906ae)) (q (w 0xc6613482f10566 0x94418c828306a1 0x63c0a782f100a6 0xafc4d6836b066e) (w 0x158c1f7850680a7 0x63e09a80d6829f 0x2902128c325062d 0x3fc49a43178312))))))) (q (q (q (q (q (q (w 0x24dc52643198842 0xa1c0e886cc864b 0x43c203415582aa 0x1aa429541d1821a) (w 0x14d429782d906ba 0x14bc4d6803704fe 0x81c08686c90a72 0xb7416f810f0172)) (q (w 0x18a103c32b03a2 0xdc299824512ae 0xc8c0fa85390a6a 0x4021804880c7) (w 0x74416c89ad0d52 0x9fc086810f0d92 0x2340db850a848b 0x127437c82df8116))) (q (q (w 0x26b4083827f048a 0xb64086810f0d92 0x3042b3424583a2 0x1db402140c1848a) (w 0x159c2b282f50182 0x91c1038323048a 0x306086810f0d92 0xe402186d30a1d)) (q (w 0x26b400d42458d92 0x43408786c9048e 0x3042b58589048a 0x43408786c9020e) (w 0x1572060c1d105b2 0x16bc0174245887a 0x3c420182f5079e 0xbec2ab85590cba)))) (q (q (q (w 0x91421e83230d92 0x18c2fa822d0182 0xb7405c80b1040e 0x744086810f0d92) (w 0x30611e858880c7 0x91c00086090b11 0x81e086810f0d92 0x10c060813b036d)) (q (w 0x143c123800105ca 0x26b416c8107040e 0x43408786c90ad6 0x91c37940c183a2) (w 0xe4086810f0d92 0x9c42b2413b8002 0x115c2ce84d106be 0x141428d81b3028a))) (q (q (w 0x91c1ea838f020e 0x4086810f0d92 0x81e03183db0312 0x1be412a823d05bd) (w 0x9fc00082e50086 0x26b416c8107040e 0x43c364824703a2 0x9fc3974207821a)) (q (w 0x81c24684970366 0xf541c789ad020e 0x43c364824700c6 0x306060813b021a) (w 0x146409dc00103cd 0x10c4268558840f 0xf6c0458189040e 0x30417d8551036e))))) (q (q (q (q (w 0x18c16c8107025e 0x147a060c1d1021a 0x400d819d03ce 0x624108802d135a) (w 0xdc21e83db0bea 0x1b2403180c10542 0x43408780b9025e 0x1c82031c1d105ba)) (q (w 0x12442fa40c18416 0xa642bb41078932 0x74619585f4821b 0xa720f3c3930e0d) (w 0x279c19342078c5a 0x124c0de85168423 0x7f41d28748848b 0x26b411b41fb83f6))) (q (q (w 0x14b44488538846f 0x2be057823684e3 0x14ba08ec6c10239 0xd7408e865d04e2) (w 0x5e401440af815e 0x8bc1148233015a 0xbc404b827b03ea 0x1b04075852e8053)) (q (w 0x6405782590052 0x2e4058868d0e1e 0x26b41a1838f00e6 0x6dc0a2884b069a) (w 0x101c08581b30082 0x8d42bf40298392 0x156c2c785690b0e 0x2b61188296812f)))) (q (q (q (w 0x4056836107a5 0x7ec0398839135a 0xe940e48407069a 0xd0c014869705e2) (w 0x2540e940ad816e 0xd0c05b8029015a 0x724203810b036e 0xd744d681ea8053)) (q (w 0x8aa056c2590086 0x1cc05c80ad010a 0x72442582dd051a 0x129a056c0290216) (w 0x14e4299827f0cba 0x14bc0f680370a6a 0x2be4d682e90bfa 0x73c116810303b1))) (q (q (w 0x75c0c4804f07b6 0x35c09a8001112a 0x3ae12c804306c2 0xf44004865b005d) (w 0x40e05c80b10d82 0x51401580eb012d 0x1a341b4865d002e 0x2bc12c80b105c6)) (q (w 0x2e401482dd071e 0xe8c20183610206 0xd740e480b7015a 0xda400b402b80e6) (w 0xac14480410d1a 0xe8c20183610206 0x1cc05c80b7015a 0xd7412c80290392)))))) (q (q (q (q (q (w 0x1b0403180de802f 0x1cc05c800f0066 0xf44017402b8392 0x13408a80630246) (w 0xd8c07b81b70056 0x1cc05b83a30806 0x12da015c0170392 0x16413784bb100a)) (q (w 0x248c027820f118e 0x1041b18011123e 0x372019c84b0366 0x13c10788c704de) (w 0x240429a404d9246 0x4ac465852f0a56 0x1340c2889d019e 0x283c00080b90456))) (q (q (w 0x5fc04d812c809b 0x1361b18011009a 0x13204bc10509a1 0x6dc0d9884b0066) (w 0x42c425828d0032 0x2c401583fb021e 0xb740e480730172 0x1f9a015c0170052)) (q (w 0x12429f403384ca 0x152c29585f50066 0x1cc05c80430a82 0xa0435484d8809b) (w 0x26b416c827f0092 0x400b804d06be 0x156a04dc0290056 0x62404d85190202)))) (q (q (q (w 0xe94360832b07b6 0xd7c16e8073016e 0xa405c85f50056 0x85412782668137) (w 0x6451680a502f2 0x26c2f181b31096 0xac0e480b1016e 0x26e01480b90bea)) (q (w 0x26b404d82850445 0x8c204dc02b06be 0x26c2a884d1048e 0x4015835f135a) (w 0x14b44de821c8137 0x3c009852f0a6a 0x1341af809b0012 0x401480170056))) (q (q (w 0x136150815c802f 0x5c02680330be9 0xa403980b90056 0x17d436c8764802f) (w 0x26f4024402b85ba 0x14bc0f685390a5a 0xac004800f0026 0xd5c1ad810300c6)) (q (w 0x5c44d834d09a6 0x1cc00080b90052 0x99c49b40178392 0xb5408582af0d92) (w 0x72400b89350842 0x283c44585bc802f 0xae002888a8053 0x79c4b881650669))))) (q (q (q (q (w 0xf62019c98d086a 0x1f4c0e5404d86a6 0x26e4d28113131a 0x2b628582f50a11) (w 0xedc1f3803d0035 0x48406b40af89ca 0x28c53480bf024a 0x145401e80ef0076)) (q (w 0xddc057801d009e 0x5440dc40af813a 0xae410489b281bb 0x8f43e78227105a) (w 0x37e4d685210a36 0x37c06689d10a51 0x17cc30e8729122a 0xa8c28e801f01ba))) (q (q (w 0x3762e6804f010a 0x146c00e87df1229 0x964290804f010a 0x37440b844f0c3a) (w 0x37604282a30b9a 0x149406e80af0a35 0x147a057c0850546 0x146401e800100ce)) (q (w 0x437f82e480cf 0x44c01940dd807a 0x37e4f380668067 0x2332075c2750d59) (w 0x135c047809d02a2 0xe4284879f0502 0xa0426b8627087e 0x1962080c0390a12)))) (q (q (q (w 0x1594323857d0116 0x33c02c86e1013a 0x155c02184170202 0x142414084d7147e) (w 0x98a080c79f0072 0xd7432e41038102 0x502085c25901ca 0x42c12c80e5135a)) (q (w 0xfe01f89ac8217 0xee4284897f0b09 0x241a087c2fb1452 0xb141904115800a) (w 0xc0498102823b 0x40e08e810b000a 0x72a08ec9ad043d 0xa8a090c4050686))) (q (q (w 0x1c2c4be806d00d2 0x2cc0a1412382a6 0x1ec04084868283 0x5bc1ab85c28287) (w 0x149c3c7848282cb 0x16440b785c30836 0x1d020b2c3b102ca 0xd640fc41cf84da)) (q (w 0xa141de80f103a7 0x3c20ecc16f076e 0x170c0ec83bd0e82 0xbe20ecc35702de) (w 0xb1436c82790506 0x36606c82f883d7 0x15c429981eb03b1 0xd5c2e183590776)))))))) (q (q (q (q (q (q (q (w 0xef407883b7050a 0x1dc424d41d982de 0x1a4c3a080d904fa 0x3c40fc80330b0a) (w 0x170c1db8285077a 0x3c416283bb02de 0x7ae0b785c3077a 0x6941c48287104d)) (q (w 0x111c02641ed8726 0xef40788393058a 0x170c0d083b7050a 0x23444c2404d82de) (w 0x3c416282050e7e 0x7641db8285077a 0x5bc29985710b86 0x7ee1dd804d03d6))) (q (q (w 0x10343e8860f1309 0x15c40ec85310826 0x1342c281eb0a66 0x7ec1ca838f0776) (w 0xedc142816f0b86 0xef407885c3058a 0x7b44c6404d82de 0x7ae1af804c83b3)) (q (w 0x5bc1de82c501e1 0x1d1422241ed82ca 0x53426f41fb88ae 0xb6c12a414d88d2) (w 0xf8426c8489047a 0x83e1af85a4840b 0x4c404889a90f4d 0xa0437080810f46)))) (q (q (q (w 0x23f210ac5b702a6 0x8f404886e501de 0x23c0b8421d8086 0x85406a821d0caa) (w 0xd7c2db84dd09b2 0xa041f881f305e6 0x1740914171841e 0xa042db84dd02a6)) (q (w 0x83c0b8835f042b 0x9fc102804282e3 0x5c41af8281099e 0xaec162814c840b) (w 0x10c1f0823d044e 0xa0424482db007a 0xd7c102808509b2 0x53610781710502))) (q (q (w 0x2720b8c0810139 0x1e04021420584c2 0x8f41058204841f 0x33c45d42058086) (w 0x9fc107421d830e 0x21ec09184bb0882 0x20403d8a3f0f7e 0x6e40bf87bc841f)) (q (w 0x15407e80910e96 0x50a0bfc081001e 0x50e1f8817f041e 0x179c22082350975) (w 0x5fe0a28151087e 0x1e9c0da80bb129d 0x28fc151817f0372 0x1b840bf821c841f))))) (q (q (q (q (w 0x28fc0a6820f1176 0x7a20bfc14307e2 0x4b409781850312 0x714208821d035e) (w 0x5fc02c80cf007a 0x5fc02c809d0286 0x81424e417f8286 0x83e24d8a3f092a)) (q (w 0x1b8425082130939 0x83c0458a61019e 0x50c313817f092a 0x53402183e1147e) (w 0x5fe499803c8287 0x13cc0bf835b09e9 0x7540a1889f05b6 0x19e42864143807a))) (q (q (w 0xd3c01c88e906b6 0x142c01e83f10286 0x133a0a1c0390286 0x96413e827f1412) (w 0x25cc26c417f8086 0x245c0a28915099e 0x2740bf818305c6 0x135c018804304b2)) (q (w 0x5fe1bb85b70502 0x1dc3ba8249099d 0xf426b80430836 0x83e0a681430502) (w 0xb4267820509b1 0x53426b820f02fe 0x8520bfc1430502 0x8161408031088e)))) (q (q (q (w 0x5360a1814d02fe 0x104426e877307ed 0x22c01e86530912 0xa040a183f1029a) (w 0x133c01680d282ff 0x24432a817f0c6e 0xb6c0a6808b011e 0xa0401883e10912)) (q (w 0x17320a1c1430b6e 0x2141008915003a 0xc40218259099e 0x8141bb85b70502) (w 0x5c429c874a803b 0x53629281d509ee 0x189c46588170881 0x165c0a1856a82ff))) (q (q (w 0x31c0e68186841f 0x75426e84f701fa 0x25244a685250502 0x6d40dc8109041e) (w 0xe428785390aee 0x1d2c02c814c8213 0xa040ea84dd09ee 0xe428785390a4a)) (q (w 0x42401c850f0352 0x16402a8440829b 0x165418084808353 0x23040bf802f00ee) (w 0xd7c2c081a902e2 0x28fc0a880c70aba 0x22240ea84dd09ee 0x5840e485250502)))))) (q (q (q (q (q (w 0xe4287814d036e 0x1a084c20f0212 0x4b44a08111002e 0x5240a180cf0b2e) (w 0x13dc2b584410352 0xa040ea809109ba 0x1ac0d781ab0a4a 0xd9401c850f0aee)) (q (w 0x20410e414d8212 0x23c26e84f70882 0x149414081d50122 0x53408480390a1e) (w 0xa0426e41098736 0x192084c6b90212 0x1c644938835018e 0x205a032c6d10366))) (q (q (w 0x26b4084414d81a2 0x228c05741098002 0x5fe046848e815f 0x11fc21383ad01cd) (w 0xb14241847306b2 0x11cc1ae805308f6 0x6a6137823e81cf 0x11f423b823d0886)) (q (w 0xd7c1ab847f08d2 0xeac2ee41b381ce 0x83e02982e4839b 0x120c23f8427075a) (w 0x84e0d9847b058a 0x11aa10ac1d508dd 0x11b41b18215147e 0x39c12c82130072)))) (q (q (q (w 0x43c340e78366 0x435882e48427 0xeb41ad8053043f 0xb1424181b308f6) (w 0xa0c06c40e781ce 0x36635282f111c6 0x11c423c835703a6 0xd6c10f41b381ce)) (q (w 0x6cc4d6847b033a 0x28fc35841b386ae 0xe410a846d08d6 0x534405846683a7) (w 0xd8410b8a3c829b 0xad415b81b308ce 0x11ac042862701ce 0x854401811c842b))) (q (q (w 0x53423d800103a6 0x39c23580850c4e 0x27ec000820e823b 0x74c08e816f06be) (w 0x86432b8472823b 0x11ac15b846f026a 0x1c3423d81b308fe 0x85c379414d81ce)) (q (w 0x74c073814d056e 0x53608e84690002 0x6744fd8217056d 0x119c386847b029a) (w 0x53643680e7011e 0xe8402f882f0401 0x11ea0cec2a10bb2 0x17c4178215946e))))) (q (q (q (q (w 0x11bc2348135000a 0x11ac02781b308fe 0x21b40a6809d033a 0x119a10cc0e7023a) (w 0x53404e82190bb2 0x536221886d01ce 0x130210ac21508d5 0x15c239821984de)) (q (w 0x18202bc0910132 0x8541ae847304de 0x83a030c46f026a 0x144239835d13f6) (w 0x74c022804700c2 0x1160d9847f0002 0x14c00d835d13f5 0x6a4239404783a6))) (q (q (w 0x11fc022823b008e 0x74c52340458366 0xd742d8847a808f 0x114077804708e6) (w 0x110c02b873308d6 0x4d40a680030122 0x11fc073811d08d2 0x11623781d30366)) (q (w 0x11fc221817308c9 0x11b423780010366 0x74431f4045808a 0x24fc36840478066) (w 0x20d40b186d080af 0xaf42b64061827e 0xa9c154827f08ee 0x257415281a481cf)))) (q (q (q (w 0xde41c68108823b 0xbe209fc27d05e6 0x1794084414d858a 0x5ce2e1801a82c7) (w 0x13e20d4c6e50b4d 0x1fc01441b382ca 0x16f40a988e1097a 0x2441af85c3141e)) (q (w 0xa60d981a906c2 0x401489f305c9 0x6a637284f905a2 0x1fd40b8c05902e1) (w 0x6ce0db80050352 0x162c432825d0ad9 0x6a408483610b06 0x1bc29d885d028a))) (q (q (w 0x39a037c1b3097a 0x189c2af80770416 0xd842a6886714de 0x1bc08485830052) (w 0x26b2014c1b90352 0x2c00280790b96 0x1e6000890080df 0x144a015c02b0211)) (q (w 0x70427e40e78286 0x6ce13f86ce8353 0xcea0e8c2770a91 0xe1c08441d38002) (w 0x8562e58108841f 0x56a0f4c00103d1 0xddc146415b86ee 0x88e1c98108843f))))))) (q (q (q (q (q (q (w 0xa3a113c2830211 0xa1c084422986ee 0x8b61c181088457 0x4220a9c1530211) (w 0x40f1415782ae 0x8be00085ea83c7 0x422118c3770c65 0x1b8408442338e16)) (q (w 0x8ee0008422846f 0x4220e1c1c30211 0x1a24084423f8626 0x93e3a78108848f) (w 0x140a12ac8030211 0xddc163425d8002 0x9c61bb886e84c3 0x42213bc3771011))) (q (q (w 0xddc43342798fa6 0xa0e000870284f7 0x422142c8450211 0x18d408442878ba2) (w 0x78600081e08513 0x4220edc1db0211 0x1c7c084428d926e 0xa5e3ff8108851f)) (q (w 0xe9a14cc7eb0211 0xddc41a42a586ee 0xb6e4bb8108858f 0x42216ec9690211) (w 0x263408442df8f5e 0xb964d2810885c7 0x1672174c3771339 0xddc41c42f38002)))) (q (q (q (w 0xc4e1bb865c85f3 0x283a190c3771385 0xddc477432786ee 0xcee49481088657) (w 0x1a9a1a1ca1f0211 0xddc185434d86ee 0xd4633581088617 0x295a1a9c3c70211)) (q (w 0xddc365436386ee 0xd9e1bb891486cb 0xcba176c2ed0211 0xddc173432f8002) (w 0x7e60fc810885cf 0x422120c2410211 0xb4c08443698842 0xdb6207810885a7))) (q (q (w 0xd21b7c6f50211 0x4024403586ee 0xdc61bb89908093 0x20521b9c6e50211) (w 0x40eb437986ee 0xdee4d5810883af 0x4220d2c1a50211 0x407a437d883e)) (q (w 0x396072810881eb 0x26b2166c2cd0211 0x9a4084437f86ee 0xe061bb87c884d3) (w 0x422129c2530211 0xa8c08442af855e 0x4c609881088547 0x20b21c1c3770fed))))) (q (q (q (q (w 0xb54084438786ee 0xc7e000831e85ab 0x4221c4c7530211 0x44c0844217842e) (w 0x51e1bb81468227 0x42219ac3350211 0x79c08443198632 0x5560aa810883cf)) (q (w 0x422192c3250211 0xddc08a41d983b2 0xce0198108822b 0x42204dc09b0211) (w 0x247408441238246 0x1961bb80648717 0x422000c0010781 0x11c08440d981b2))) (q (q (w 0x15e1bb8056808f 0x422030c37700c1 0x16d42864109823a 0xdde1d5801a823b) (w 0x19121c6c1550055 0xecc00d406f80de 0x22ac0a188ac8723 0x9921cac01b0727)) (q (w 0xb740c680bd00e6 0xe1c16285c3072a 0x9c06482390d6e 0x240028003019e) (w 0x14c1b0835f095e 0x235c32c88aa80e7 0xb142e1801b0086 0x9f4029835f0116)))) (q (q (q (w 0x235c3e088aa8193 0x170c136801b0086 0xadc1b682f10412 0x1c8c10f81f90192) (w 0xd841af835b000a 0x32604188bf00a6 0x75427c83c309e9 0xe3c00d879f007a)) (q (w 0x13d2107c5c3041e 0xbd40ea84f90b36 0x6c46b879f007a 0x82415d85c3041e) (w 0x32415c87390e1e 0x14c1af835b095e 0x184403240c98106 0x19600b81ab035e))) (q (q (w 0x22fc064823711c2 0x326039835b0106 0x117c35083d5033d 0x57c0d782a51182) (w 0x22fc0c2823711c2 0x20c039835f06b6 0xde20d7c0c900b2 0x506096814107f2)) (q (w 0x5a2107c723043d 0xbac177832904ae 0x12c19c820f0e72 0x144f6814101ee) (w 0x7bc029835f06b6 0xe4c039800306c2 0x12e0648059035e 0x1661c9805302e5)))))) (q (q (q (q (q (w 0x1a4c3e887c10f75 0x73c15b82090036 0x12c0fc8059058a 0x20c06481af0726) (w 0x12e029836106be 0x6a02cc2d10035 0x326173807386fe 0x3de2b381430b19)) (q (w 0x6a0a0c18b03c5 0xb441af843f0776 0x23c46c81ad1086 0x6a0d6c0910096) (w 0x5ac03a41af876e 0x1c615a80710536 0x1d609485e90b75 0x55c142822b00e1))) (q (q (w 0xd7c21f407180fa 0xeec1db80710253 0x1660d6804b00b2 0x1d20abc8d90951) (w 0x6b403e809d0096 0x14c025805902ae 0x6e402a80da80b3 0x16453780fd036e)) (q (w 0x7a2025c04b035a 0x75427a88d30272 0xcec19e821103c6 0x634257800d1182) (w 0x6ec3fd827b06c2 0x29bc313805506b6 0x3f40db804b0392 0x1e2025c1ad00b2)))) (q (q (q (w 0x50c2684059876a 0x141203ac4e101ae 0x123a03cc03901ce 0x36e29085170e8a) (w 0x39e16684470711 0x5ae01c895b0085 0x170a0d6c1af09e9 0x191400d41cf86ba)) (q (w 0x41e083840883ab 0x75a0bfc17f0a35 0x62c17941ef80a2 0x4ee0c4813a84af) (w 0xdc415e82090441 0x65c06680ed09be 0x35c3588031099e 0x61c06a89bc81db))) (q (q (w 0x6433b87a3011e 0x35c07687c7124e 0x7a2076c03109aa 0x64c35580610376) (w 0x64066802f09be 0x3b44a387a30d62 0x35c26484d506ae 0x12ca018c35f0062)) (q (w 0x188c47984bb047a 0x1861bf808b011e 0xc6018835f00e9 0x3b61a786af0a51) (w 0x23ea110c0490969 0x8f42bd860505b2 0x15cc2b1814304fe 0x141c1478a3f096a))))) (q (q (q (q (w 0x105c021883b0eae 0x2d418282ff0072 0xdda13dc0b90176 0x9ec17f828f06fe) (w 0x5a44b84285860a 0x88410182850af2 0x2d418282ff051e 0x158c13d80b90176)) (q (w 0x2d40f188988407 0x62413d80b90176 0x41c2bd42218cbe 0x7fc0dd81bf037a) (w 0x884083c303060a 0x2e444c82030a0e 0x15c20ffc0b50176 0x6cc2ba82f506ae))) (q (q (w 0x9ec2fc84c3039a 0x216c08684b50ac6 0x15e405d80b50172 0x436101814f03fe) (w 0x15ca0d9c27b0035 0xd5c382410d821a 0x53c08681b30ce6 0x40f041cd8406)) (q (w 0x6342618573068e 0x41c33985790756 0x2ec05a88990a0e 0x80c0a781b30172) (w 0x4341ae81cd0aea 0x63c13d835f01ae 0x15d4339870506be 0x53c08681b3039a)))) (q (q (q (w 0x2ec05a88990406 0x6ca000c27b0172 0x13bc37785790762 0x452000c2bf0002) (w 0x21c1b240b5810e 0x96411480e4810f 0x3b41a784fc8173 0x3b61b5801a8177)) (q (w 0x5ca083c04d0691 0x199c121410d895a 0x4134414f84d6 0x10c1ae899b01da) (w 0x89c148829304b2 0x3b600081f10bfa 0x964021835d0219 0xa5413a827306fe))) (q (q (w 0x3b40f885fd0522 0x1a404440ed8002 0x10c0e7801a8113 0x19ec19d410d84b2) (w 0xb84086828903ce 0x111c10f824d00a6 0x2641ae829304d6 0x1a415682b105e2)) (q (w 0x4f40a7410d81da 0xd7402d80251336 0x43407880890006 0x96076827d00ee) (w 0x21403488b505e1 0x214034883f004a 0x1ed4303405b804a 0x8a40e1801b0c26))))))))) (q (q (q (q (q (q (q (q (w 0x964021822901ca 0x4ec1ec4089807e 0x10c14882950112 0x1f3c33c408984b2) (w 0x146c0e180bb0a52 0x2e429185210452 0x10c06b80eb0112 0x7c42fe827504b2)) (q (w 0x21402d83610002 0x147a012c069004a 0x12b202dc3b9021e 0x1f1414581fd052a) (w 0x87c0fc406980d2 0x2e600085f48113 0x1b62075c00104c9 0x439f40ed8002))) (q (q (w 0x43e00086c0821b 0x1a006c0010019 0x416040078002 0x4f600089268277) (w 0x251a011c0010045 0x44e8414f8002 0x66000801882e7 0x92a05ec0010179)) (q (w 0x4129418d8002 0x6ce0008334831f 0x362023c001008d 0x8c01740018002) (w 0x286a011c0b7032a 0x6a06cc77f004a 0x96c3a041cd87de 0xcc403813a839f)))) (q (q (q (w 0xc7411b413b8446 0x4ee0fc813a83cf 0xfbc36e86e912a9 0x14a411e817f091e) (w 0x36e1a0825901b6 0x14620bfc111000d 0x442864147828e 0xbf2008c03914a6)) (q (w 0xd7c2e441fd867e 0x9fc18641ff807a 0x87e03b82a68407 0x942054c41b0151) (w 0x106c01c8511065a 0x5ac2824221807a 0x52c1b3416b8072 0x17401681150656))) (q (q (w 0x138c0218259010a 0xf42e482d10072 0x45601c833e80bb 0x26425580f90259) (w 0xb4401c84e300f6 0x8d204cc03d0b92 0xd404c8187028a 0x2a4168803909c6)) (q (w 0x10c15d820b00c6 0x27f4446850b015a 0xaec08a850500f2 0x138c02e82fb02d6) (w 0xd601c850905a2 0xd41ad834300f1 0xa2202ec03d0b92 0x1740bc8079088e))))) (q (q (q (q (w 0x61c105821e80bb 0x67c0af82fb022a 0x1424021841b005a 0x18e168803909c6) (w 0x1dc042830105f5 0x138c2848063030a 0xe4288846d05a2 0xadc10485d680c7)) (q (w 0x88415d8115010a 0x14242888063017e 0xe4271890d0022 0xd402e806385a2) (w 0x176168803909c6 0x1e404cc1c306f5 0x18c223890d010a 0xb4401c84e3006a))) (q (q (w 0x26405d81e88153 0x2a40c28189005a 0x4e4031844700ba 0xd4226890d0022) (w 0xf4168803909c6 0x42403c403583fe 0x138c01a8197069a 0xe401e85c905a2)) (q (w 0x2140fe82fa80bb 0xd4063818500ee 0xf42e482d109c6 0x88428440638072) (w 0xcfc01e85c906be 0xd416884e3032e 0x138c008802d0072 0x18a03cc2d10072)))) (q (q (q (w 0x1e40ff850900ba 0xf42e4835b0072 0x243403c806280bb 0x614042806880c7) (w 0xd4063850900c6 0xe4271803d0b92 0x174486807905a2 0xd601e85c906be)) (q (w 0x33401cc01900e9 0xa040a98297128a 0xd40f88751145a 0x28b202ec7510452) (w 0xc405881510072 0x18e14084cb006a 0x18c0c180390f45 0xd414080310162))) (q (q (w 0x3ec05e406386be 0x4c4048816d10b2 0x60c4a280cd0caa 0x54c14b823f051a) (w 0xa0402e806305b6 0x2c401c405d806a 0x250c0ae814f145a 0x17415080850096)) (q (w 0x7201cc0350502 0x12c0c283250616 0xe401a82a1010a 0x106c43084d8803b) (w 0x135c00e84cf0416 0x2fc02180390502 0x1dc3cb86b080bb 0x174017818509be)))))) (q (q (q (q (q (w 0x133c10580350836 0xe414084d7003a 0xe4102405d8086 0x9fc297405d80ba) (w 0x5140a984bb12e6 0x60c004852d0a66 0x7401c86270f3a 0x18e01a805d0cc2)) (q (w 0x10fc25d88970465 0x10c20d871510f6 0x111c05f80810cc2 0x1a601c8063006a) (w 0x158448988610b09 0x10c12c841b0286 0x159444b855080f3 0x641b980f700f2))) (q (q (w 0x10c20d806901fa 0x2fc00e8039006a 0x14d2034c05d018e 0x2274119827f061a) (w 0x188c3df871510f6 0x1984034808b0122 0x18c040803500ba 0x220c180843e80d3)) (q (w 0xe40488a7310f6 0x18c04080770cc2 0x1e60348035005e 0x21ec47588370a5d) (w 0x20403b866110ba 0xd414b802f00c6 0x11f2054c0690302 0x2b602183010182)))) (q (q (q (w 0x11ec05ec19303d1 0x6ec097803d015a 0x2b405e8474815b 0x4bc00888db0376) (w 0x154096835b0052 0x1e4054800f01fa 0xf4034802f052e 0x17400e8039006a)) (q (w 0x76031808100ee 0x1efc31182490245 0x10c20d80770102 0xd4048801d005a) (w 0x24412c80608053 0x5fa01cc043006a 0x28e400b858b13fa 0x74016803501ee))) (q (q (w 0x22c10185bf0576 0x17602180390416 0xf409c835b0021 0xd409e818680c3) (w 0x4441ad805680c7 0x7142b7801700c6 0x115c03081e90376 0x33c00e8189007a)) (q (w 0xe402e8497006a 0x54c10e40398052 0xa601a80290072 0xc1c01684470245) (w 0x5fa01cc035003a 0x5c26f803d8046 0x1ac401a8281057a 0x134401c8057820a))))) (q (q (q (q (w 0x10c01489bd00ea 0xd404780910502 0x1d400b80308053 0x74016828109ae) (w 0x40201cc029006a 0x4a202ec08106be 0x17401a808f0122 0x135a01cc0290072)) (q (w 0x1efc11b821d01aa 0xe40a98123014e 0x7401682810052 0xa601a808f0122) (w 0x15841ad80650439 0x15440678143046e 0xa426785e710f6 0xd41408091011e))) (q (q (w 0x5c4014c01d005a 0x17640b85e68073 0xe401a86271196 0x740168281099e) (w 0x1ec0bd831080c3 0x14b4014803500c2 0xb414084cf0072 0xe402e4061803a)) (q (w 0x133c030805510f6 0x7401a802d0502 0x28ec01481b880bb 0xd4296806100aa) (w 0xb414084cf0072 0x49402e4055803a 0xa04267806100aa 0xaba02ac01d005a)))) (q (q (q (w 0xd407e80390716 0xbd451a84b680bb 0x3bc02184bb087e 0x18e51a804280c3) (w 0xe41af8a4b00c1 0x17602e803501fa 0x10c20d871109ad 0xa04014809d00ee)) (q (w 0x18602a86b1057a 0x10c09187cd09a1 0xa0426c801d005a 0x137c0308031006a) (w 0x1e8c07d800d032e 0xd4140809d0cee 0x740778029005a 0x62421c400d80ba))) (q (q (w 0x18602a82bd003a 0x136417a806309a1 0xec3d182a301de 0xd402e8281001a) (w 0x17414084d70052 0x178c1e7837080c7 0x99c05180750042 0x740168031102e)) (q (w 0xec3d182a30996 0xd402e8281001a 0x29ea006c0630052 0x1d4268817300ae) (w 0x15401480350086 0xdcc05882810996 0x25a01dc029006a 0x1d5c0cb84df057a))))))) (q (q (q (q (q (q (w 0x205c0c381490076 0x341b980550086 0x7435880350052 0xd201dc28109ae) (w 0xb3c03a40558372 0x1540bd803b0062 0x341b9802d0502 0xb601a801d0052)) (q (w 0x72429d81970279 0x50c21f85f100c2 0x28ec23384b706be 0x5ec1ad86270022) (w 0x740dc81b702a2 0xe40148035001a 0x4ac465400d805a 0x74006817d0072))) (q (q (w 0x77c0da4011806a 0x38c01480350502 0x4400e800d02f2 0x36140801100ea) (w 0x13b402186bf11a5 0x1e7c27a88d701e2 0x12c168835b06be 0x3601a800d0b4a)) (q (w 0x3400d401180b2 0x1c09e8784803b 0xb142f6801a800f 0x20c3f982410e12) (w 0x45c3384029801a 0x7b41b7855a805b 0x8ec2ad4031877a 0xe60068140806b)))) (q (q (q (w 0x6a01dc00d0475 0x3441c5404393b6 0x15a41f781ac80ab 0x1aac0eb4057801a) (w 0x19c403585cd009e 0x3406b8523000a 0x15e02b836106ba 0x1c6c0aa85310035)) (q (w 0x15a41f780570456 0x340e6401b801a 0x6c2b48a2900af 0x16602781d68037) (w 0x6a02ec0570ad1 0xd427a401b86ba 0xfbc00d807b00fa 0xc200dc00d0ad2))) (q (q (w 0x67a018c05d076e 0x173201ac2890532 0x285c036832f00be 0x2c0028255056a) (w 0x148c0d0811d0036 0x17603d856900ae 0x15406b86ab03c1 0x16442ef8a110326)) (q (w 0x68408e805d058a 0x15a423f80570a46 0x27e44dc405d801a 0x28a41da805501ae) (w 0x152422e805d0ab6 0x15c29181a10036 0x1c3a00dc00d0ad2 0x13d41db85ed0456))))) (q (q (q (q (w 0x6c01884f480ab 0x1ec1c285908037 0xe40f184f50326 0x11fc0da81bb0336) (w 0x3400d850d011e 0xc6291800d0086 0x1401880730429 0x6c286800b0026)) (q (w 0xb5427a4031801a 0x14342ad83bd076a 0xb140ce40398036 0x1c402a809d1422) (w 0x2c01c807d0096 0xc400d850d011e 0xc6006811e8037 0x79201cc00d0235))) (q (q (w 0x340ba4043801a 0x15e00681e280ab 0x35a02ec00d02ed 0x342ee4061801a) (w 0x196006831a80c7 0x3d2024c00d0091 0x340e94069801a 0x1d6006839080e3)) (q (w 0x6ba039c00d00e5 0x340644079801a 0x3600681d4812f 0x72053c7090039) (w 0xc5402a40a98a62 0x15629884f500c2 0x2b612a880b05a5 0x67a05ec5df014d)))) (q (q (q (w 0xda40c185c51222 0x17b41d88153030e 0xa425c801d0b22 0x6c38480bd060e) (w 0x85c0544029858a 0xb4c05440bd8e12 0xadc00d80bd0e12 0x73c2f640a98052)) (q (w 0x15240fc823d003a 0x2a406c80ad0b0e 0xadc10487090ad2 0xd8403040298052) (w 0x2b62f680a68153 0xd8402a818b08fd 0x13d401480770a46 0x1561ae825901ca))) (q (q (w 0x1de053835f0a61 0x1c2416285ed0039 0x11fc0c5831e814f 0x2b40fc803309ea) (w 0x148c03b8061014e 0xa6014808500aa 0x22d202ac16f020d 0xebc0cc40778112)) (q (w 0x29e1d988708113 0x72056c2750319 0xc9c00e40bd876a 0x13d434884e48183) (w 0x33e1f1801c8193 0xc6018830904bd 0xc6406ac1bb00ad 0xd7c13381890a52)))))) (q (q (q (q (q (w 0x35e28981db088e 0x60a06cc18900ad 0x3d60a9828d0262 0xa3c09183d1056d) (w 0x23c2f889a1042e 0x35c11b82a30122 0x2443d340f78342 0x54c03d80810be2)) (q (w 0x68406b819501ee 0x1844dc846281af 0x2440dc80ef01fa 0x35c11f828d0be2) (w 0x35e294815301ca 0x9bc2dd86b30ac1 0xc3c16b846304fa 0xd6c2a78593012a))) (q (q (w 0x22c001858d06c2 0x161404883e30ade 0x16f400e409586be 0x144c14184a481ef) (w 0x18423185290266 0xe3206bc0d706b6 0xc4c00e40f980f6 0x3f601f801c81f7)) (q (w 0x4062558a650425 0xeb42f3814d0a75 0x10fc0f881f50772 0xeec0ae84e6820b) (w 0x59400e41078772 0xa840b480368213 0x14c00e411183ee 0xadc1c382b8822b)))) (q (q (q (w 0x15602a801c8237 0x1ca08ec0050235 0x94159411f93da 0x442092c6bd041a) (w 0xbe400e407180e2 0x1740a2813e8253 0x7202ec0c30b3e 0xd6c03040c3875e)) (q (w 0x2f605e80f08257 0x13d2096c36b0039 0x10a097c4f300c6 0x506202813f8376) (w 0x4e40a1c2830915 0xd7c03041398896 0xae03f802a8297 0x1fe32289ed0039))) (q (q (w 0xaa20a6c4470349 0x7b401b405d80ba 0x82c0444037877a 0xa240ac81a48113) (w 0x1563228054829f 0x17a063c0c700c1 0x45c07f405f822e 0x346068806081ff)) (q (w 0x9c20a8c1170cb5 0x22740304155822e 0x57e08b87b282b3 0x8020b4c11705bd) (w 0x29bc030416b822e 0x5c608b8a7a82db 0xcca0b9c1170f59 0x45c1554175822e))))) (q (q (q (q (w 0x5de0f58060822f 0x1820bcc8bf00c1 0x254030404b8096 0x18605a8060812b) (w 0x1e205ac03b01e1 0x2e417840798c8a 0x5f60c5847a82f7 0x18e29180630a41)) (q (w 0xa240a78161024d 0x53e03c816f024f 0x58600e85b90a15 0x111c02382c50169) (w 0x52c1a4417f829e 0x14420b0c16f02c2 0x5bc32281dd02fe 0x143427e84ff00f2))) (q (q (w 0x2ec021417f82c2 0x13f40b0813502fe 0x191408441618a1a 0x4241aa814e8213) (w 0x3c40fc8032829f 0x740b783bd03da 0x42403c8645029e 0x33e0b08177019e)) (q (w 0x1ab405d80430381 0x5940f68037008e 0x1e4067800d009a 0xd5c02a403782c2) (w 0xfa40604037806e 0x1563228074809b 0xb1413080ad02f5 0xa7a03ac3bf0222)))) (q (q (q (w 0x2a401b85c307da 0xb4035815480f3 0x372035c0850b9a 0x1e2056c079007e) (w 0x1b9c117407981fa 0x33e2ef8a0b026a 0xd6405480ad00f2 0x1a6034852880f3)) (q (w 0xb8a03cc35d00f1 0x22d401940ad827e 0x1af408640dd907e 0x111c0d2824f004a) (w 0xd74012c2230386 0x4fe05d82248213 0x4d4042805900d5 0xecc50b83130a3e))) (q (q (w 0x1fc08180a9001a 0x49c27d405980f2 0x139427184f512fe 0x16403c80a9006e) (w 0x8b4086406b888e 0x214092870f005a 0x32016c103058a 0x42401682fb00b6)) (q (w 0x1e4054805900d6 0x4d4141402d86b2 0x138c27a80598916 0xb202dc03709ca) (w 0x3441b3402d86ba 0xb4030808504ee 0x1404122822e80c3 0x1ab40eb406b805a)))))))) (q (q (q (q (q (q (w 0x15fa027c085009e 0x76203cc50d04ba 0x42601681f9088e 0x145c29080db0a35) (w 0x86206dc02d09fa 0x214387845900da 0x3418982c500c2 0xdc02a84f10a8a)) (q (w 0x13603c804d005a 0xdc1f685c30039 0x2ac049817880ab 0xd2030c2a102ba) (w 0x23c40c38183018e 0x7ea03cc2e50242 0x1e404a409390d2 0xc0b688650126))) (q (q (w 0x3e4223862500c2 0x177c50581f9010a 0x3430185bd0dfe 0x186026802d00aa) (w 0x68c27d81450511 0x122c0de8645025e 0x1e601b84e309ca 0x1e44cd81090191)) (q (w 0x13b42458447011a 0x184026803709c6 0x2641a8807680f3 0x111c0a681c30136) (w 0x2ec06c815880ef 0x1e401680770352 0x6a2046c061009a 0x10ec3a04095897e)))) (q (q (q (w 0x26616281f9010a 0xee42a280931451 0x26417d8a231402 0x1dc04a81a90006) (w 0x18403c800d005a 0x24c2a2409b809a 0xbec5118a010772 0x26c046802b0036)) (q (w 0xb403b81a9012a 0x34030804d00f2 0x3c00981048037 0xb4006801b0012) (w 0x9da015c05b0037 0x5d408d8367004e 0x1bfa013c02d010a 0x136006801b019e))) (q (q (w 0xc202dc64d0449 0x147c22789bb04de 0x1ab401685230a2e 0x26433481668063) (w 0xbec1628085056e 0x18601683b30772 0xc2013c0270625 0x34026806100b6)) (q (w 0x1842bf801b0056 0x6e015800d009a 0xb428081ef0899 0x52c00d402b826a) (w 0x139402c84e28063 0x36c018404d806e 0x184c042802a80b3 0xa0c24e402b809a))))) (q (q (q (q (w 0x6f45228444809b 0x4d4035804d044a 0xc400680590056 0x1ab40e888fe8057) (w 0xb4018802b0a46 0x139409c84e28057 0xd8c387404d806e 0x6c026808501a2)) (q (w 0xac00683b505f6 0x13940a184e2809b 0x17c43e4059806e 0x1c3c107800b00da) (w 0x1343568059010a 0xed417d82c50e1a 0xac006801b005a 0x113c09b8520809b))) (q (q (w 0x16601684fd0a2e 0x13a422589631371 0x16e016803709ca 0x52c023813f00b1) (w 0x16600d804d0056 0xc7441989a90365 0x88c05c811305c6 0xb2c06d813f06f6)) (q (w 0x16c02c82c50592 0xac00d804d0296 0x7442e38586809b 0x13428680310d5a) (w 0x6fc29e4031805a 0x18ac1da8225034a 0xefc322811105f6 0x13fc29b814b0056)))) (q (q (q (w 0xc40f981f10a2a 0x7e4000401b8036 0xc61ab801a8057 0x32026c12b0035) (w 0xc403f804d004e 0x9e07e8054801b 0x72c33a80b111bd 0x6c172834b080e)) (q (w 0x7ec3b7804c8063 0x3ac161803101ae 0x16f40fc800105de 0x189430186ff1416) (w 0xb402a8447004e 0x6c1ab800d0036 0x9e02d804c8003 0xdea018c0dd0349))) (q (q (w 0x88c09086a3048e 0x34073802d0276 0x136013801b0002 0x142402ac0610039) (w 0x16600080270c8a 0x15942be87450935 0x35c02c80550a8a 0x34013802d0c8a)) (q (w 0xd5c00d8001009a 0xee408040018036 0x4c46c82fb0a66 0x42738009001e) (w 0x600d8357006e 0x244000400d8292 0x9e0d580008037 0x2016c08f0001)))))) (q (q (q (q (q (w 0x6c400040378372 0x1560a98000809b 0x202cc6230001 0x8dc000405b8466) (w 0x1ae421800080c3 0x2036c2790001 0x4f400040779146 0x1fe147800080f3)) (q (w 0x2046c2970001 0x5ac000408f82d2 0x24e0b880008123 0x204aca610001) (w 0x5cc000409994c6 0x2ae06980008137 0x2058c1170001 0x39400040198032))) (q (q (w 0x31e0e380008177 0x2017c02f0001 0x63c00040418082 0x33e09880008193) (w 0x2068c3830001 0x5c00040d3842e 0x35e0918000802f 0x206dc10b0001)) (q (w 0x2bc00040e585da 0x12e0258000815f 0x2011c0230001 0x28ec00040e783ce) (w 0xf601e800081d7 0x2003c0070001 0x3d400040298052 0x14c03780308003)))) (q (q (q (w 0x12c07b403186fe 0x1640c884b280a7 0xb400d808b012a 0x74018836a80df) (w 0x3ec06b4031888e 0x3d601f804b088e 0x122c27d81c50085 0x22414e404389ca)) (q (w 0x27cc4fa89b70e76 0x12c07880530113 0x266c01840538152 0x14a2018c04b00a6) (w 0x145c28d848f0322 0xba4017404b8a42 0x3401382c680a7 0x9e07a8030801b))) (q (q (w 0xc629481190a35 0xba013c14b004d 0xdd2054c197019a 0x2cc1c040f58696) (w 0x2ce017815f02a2 0x3fa07bc21b0235 0x26c068815b016e 0x11fc17b8464816f)) (q (w 0x3e618f818b090a 0x1ca446c835d0121 0x19a048c027010a 0x36a033c52907ba) (w 0x2141b34087810e 0x3f61ae811e81f7 0x20e041802d01ed 0x6c04280f702ad))))) (q (q (q (q (w 0x27207bc16f005a 0x26e4225405f80be 0x1cc1db84e509d2 0x34606880ef004e) (w 0xbcc02b81a708c5 0x10a080c18900af 0x5f207cc6ad01f2 0x267c0998043146e)) (q (w 0x17a082c0df00ae 0x2f403ec00b00fa 0x2f6013837f01a2 0x2bc07d8357009d) (w 0x132027c5cd00fa 0x2842f986e301aa 0x13605e80eb0146 0x38407680f5021d))) (q (q (w 0xbc07486390662 0x9c05481971456 0x28e1bf812880fb 0x1562054c01900fa) (w 0xed429f855b01e6 0x19a068c37f003a 0xd5c059818900ae 0x4a2033c02701a2)) (q (w 0x2a4033837f009e 0x9c05e804f009a 0x2c03d805e809b 0x2e01380bd009a) (w 0x3bc01c404d81fa 0xbc3568037017e 0x1ca40cb83590082 0x9c05880930032)))) (q (q (q (w 0x14a411880628033 0x156c04f8560806f 0xed419085590aa2 0xd641bf8037003a) (w 0x13404880a30032 0xb142ec400b8016 0xc05b80268033 0x37a001c00b000a)) (q (w 0x624068835700ae 0xf40178019002e 0x20404e801f04c6 0x274010811c8033) (w 0xc00c80a30102 0x60a001c0270016 0xc4247400b80a6 0x20c035401986fe))) (q (q (w 0xed44f683b701e2 0x12ec03785f0803f 0x51c16287388043 0xdfc00f801c8063) (w 0x1b8c179401f8006 0x1dc01bc0a1002a 0x1f400b8079007a 0x9c001802d0036)) (q (w 0x27c04c4039803e 0x25403b84bb0be2 0xb400d803d80b2 0x6c516800a8083) (w 0xc40808003005a 0x22c10780410102 0x2e0138003005a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,103366442541170),(1,13020381299),(3,9334876754598251790471),(5,76171514195247518650392691),(6,626472622134479938638016897139),(8,517972787127312463),(10,80273610948624),(11,16980041901),(12,1134970333854957594),(13,1269899),(14,999542),(15,13020610675),(16,9298086839894802514054),(17,136901480063111),(18,9335174029561080438898),(19,1589294),(20,131955824672880),(21,72846267106951045007818866),(22,1269907),(23,136901547188390),(25,1139547609688113266),(26,9335070416529591173234),(27,480376050166673407607094911023),(28,1139547608748408947),(29,8187994167),(30,9298239962282133110918),(31,1499259),(33,138550679355440),(34,1761304),(35,9335174024612338483314),(36,7718264919),(37,138552290050074),(42,12282388594),(43,138542827634735),(45,124258908299378),(46,292184982321294113260064595990),(48,100616455241842),(50,67078330392679),(52,138546384822336),(54,1139547610090496114),(56,118210587213879),(57,966771),(58,9335174024062515667059),(59,10402971712),(63,134155586691186),(67,113811735502963),(68,9150621001736145297495),(70,101167352037490),(71,134150284525615),(75,16644489331),(77,97866870767663),(79,4612194984015260295197),(80,873790146729820294),(82,873796743799586950),(83,517972787999858726),(85,968375087236604039),(86,9335174018558178369584),(87,118209782005824),(90,117659958984759),(92,139103053611202),(93,12281856078),(96,136354877882483),(97,8188272727),(98,508942495712141337),(99,139103456174248),(100,626472924107896624436454375538),(103,846777345394131058),(105,109413688991858),(107,124259176734834),(108,12415672380),(109,14362992823),(110,9335174015266153709682),(114,118209782046834),(115,1040456320774488178),(120,14362787926),(123,1040449723704762483),(124,1135039059707043887),(127,94569476735023),(129,136903090692231),(130,9298194958723867598862),(131,13087203431),(135,136903761952962),(138,1761398),(150,2064502),(160,1139544860907806768),(171,968354193495605302),(177,1139547609016713330),(252,121510464962674),(259,67624327675959),(264,16644489280),(273,139104933027954),(284,972895730300936330),(299,292764215503167505),(323,9298276030114432434290),(334,1007640),(369,1139547609687883890),(380,136353804116083),(395,118209782366265),(399,1135039051855233071),(403,136354877857907),(411,1597563),(414,16644489273),(418,100061397123095),(425,1139528917520367730),(437,2064507),(446,1139547611097440370),(447,1007731),(448,9298280537012527595635),(547,1884387),(548,7600418889774200782895),(563,80273610948632),(596,819735405792378934),(664,1080990366620901488),(736,136353804632183),(737,136354878374007),(773,117659958960192),(849,1974499),(900,16107135088),(925,12214820918),(928,136903963369680),(976,118761685901447),(1026,481935193277063182),(1027,1139544862318362829),(1098,62126769504303),(1108,1035945575864393792),(1231,100059920670736),(1232,1022417731935420554),(1245,113253993013263),(1267,1007680),(1277,126456051982360),(1281,1117024663345487984),(1301,131956832059439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577461 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xe4016801b0041 0x29c2ab40218006 0x29c2b240318ab2 0xc8c01880490ace) (w 0xbc0558381017e 0x12c01180570312 0x2c01083570116 0x9c001801f0072)) (q (w 0xda010c0970017 0x6c0138077014a 0x61a011c003005a 0x302006c017001a) (w 0x1c065800d06ae 0x5c07f80230102 0x9c1bf801b0042 0x12a003c0030016))) (q (q (w 0xc9a006c33d00ae 0x3403982f901ee 0x22c013800b000e 0x6428c40078006) (w 0x12a412b80148017 0xb400d807708ce 0x1d406d801e801b 0x5604b800706ba)) (q (w 0x5400bc0870045 0xb143d04015800e 0x22c00680f90016 0x2c081803c8017) (w 0x54016801b004e 0x1c1ac8003000e 0x1c00b80968007 0x62c27440038006)))) (q (q (q (w 0x2254014400788e6 0x3606280288017 0x56001800b004d 0x39c06482ad07a9) (w 0x1b40b18223088e 0x5e001805506a6 0x112200cc6a301ad 0x146c3a0823d04da)) (q (w 0x148428b802703f2 0x201428d401b8006 0x145c22789bb04de 0x7e01385230a42) (w 0xdf4403810f0065 0x172010c0030446 0x7c1ab851f1152 0x6c078860b068a))) (q (q (w 0x84427280270a2e 0x58c04780dc8047 0xc02a80270446 0xc622380d6805f) (w 0x32c4d08035050d 0x2bc0308183000a 0x1602a80e5010a 0xc00d8019003d)) (q (w 0x1406185188037 0xfc00d85270006 0x7e40a040058046 0xc01481350446) (w 0x170c08a401b804e 0x8e39d801c803f 0x72006c00d0089 0x2e417181bb040e))))) (q (q (q (q (w 0x11c07882cb077a 0xc0138a2b0036 0xc00680268037 0x6c1b580b5000a) (w 0x2e4056400d800a 0x4d400180470596 0x13ea00dc02709ea 0x13d4276801b013e)) (q (w 0x28ac00684f30916 0xaa006c027000a 0x267a00dc003058a 0x41402b800700a2) (w 0x341ab80210036 0xa72003c005004e 0x3600e8709018a 0x9c00a85c10046))) (q (q (w 0x56003833d000a 0x541ab8007003d 0x3c4044801c8037 0x541ab85c30036) (w 0x22545014007800e 0x6e06c808c802b 0x15401383170015 0x5c017400b8006)) (q (w 0x26840718034802f 0x26c0308183005a 0x15401380e5010a 0x7200fc003000e) (w 0x3340634015802a 0x540c4808d0002 0x5c00f80d7088e 0x1c0028027007e)))) (q (q (q (w 0x62418f40018006 0xc02a80270306 0x600280070002 0x6ec223831d0035) (w 0x35c0008081019e 0xc00380050016 0xd5c00f80308003 0x8e2002c003000e)) (q (w 0x34c03f828707a2 0x60c01680a11342 0x394042809b00c2 0x640018055004e) (w 0xc0038001000a 0x1606280268003 0x92003c35d0001 0x1a4005c00306b2))) (q (q (w 0x139428f83bb0a42 0x1c00182590176 0x2c09640158002 0x5200bc001000e) (w 0xd6429889fb000a 0x96405d8007002e 0x4d402180030002 0x5400580170a62)) (q (w 0x96405d802706b2 0x1600380030002 0x149c29189e700c9 0xd64003851f000a) (w 0x34013400b8002 0x2ec00380050b86 0x2c001800104b2 0x2c1ac80008017)))))) (q (q (q (w 0x96405d873a8017 0x170c005801d0006 0x96405d8007000a 0x7cc000c0030002) (w 0x1600480008007 0x2003c1f10001 0x4c0004009801e 0x3619b80008017)) (q (w 0x400680710a59 0x16a007c00d0076 0x55c273852d0022 0x14bc2958535001e) (w 0x1c00180050002 0x2001c0090016 0xd74299801d020e 0x8003001a))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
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
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h79 h80 h95 h109 h111 h112 h117 h119 h123 h128 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2577461 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1739 98),(R (R Z3224 u125 125) u128 128),(R (R u1 Z18 1) u2 2)⟩,⟨(R u79 Z555 79),Z2083,(R Z3937 u76 76),(R u79 Z555 79)⟩,⟨(R Z1075 u117 117),(R u98 (R u82 Z2583 82) 98),Z4053,(R Z1075 u117 117)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2938 u185 185),Z4155,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z127 65),Z1796,(R u63 Z3265 63),(R u65 Z127 65)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2170,(R Z3958 u78 78),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1155 u55 55) u151 151),(R Z2644 u123 123),(R (R Z4074 u96 96) u117 117),(R (R Z1155 u55 55) u151 151)⟩,⟨Z1447,Z3007,Z1447,Z1447⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1899 u109 109) u117 117),Z3866,(R u65 Z238 65)⟩,⟨Z924,Z2252,Z4014,Z924⟩,⟨(R (R Z1233 u72 72) u96 96),(R (R Z2724 u55 55) u181 181),(R Z4104 u109 109),(R (R Z1233 u72 72) u96 96)⟩,⟨Z1510,Z3075,Z1510,Z1510⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),(R (R Z1984 u55 55) u167 167),(R Z3916 u72 72),(R (R Z377 u16 16) u136 136)⟩,⟨(R u82 Z997 82),(R (R Z2380 u78 78) u109 109),Z4033,(R u82 Z997 82)⟩,⟨(R u82 Z1319 82),(R u127 (R u119 Z2852 119) 127),Z4123,(R u82 Z1319 82)⟩,⟨(R Z1628 u160 160),(R u63 Z3127 63),(R Z1628 u160 160),(R Z1628 u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1746,(R Z3229 u128 128),(R u65 Z27 65)⟩,⟨(R Z562 u76 76),(R Z2111 u109 109),(R Z3943 u78 78),(R Z562 u76 76)⟩,⟨(R u82 Z1107 82),Z2614,Z4059,(R u82 Z1107 82)⟩,⟨Z1394,(R (R Z2960 u123 123) u125 125),(R Z4159 u117 117),Z1394⟩⟩,⟨⟨Z139,(R u98 Z1826 98),(R u63 Z3271 63),Z139⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2196 u171 171),Z3984,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u119 Z1171 119),Z2678,(R Z4078 u96 96),(R u119 Z1171 119)⟩,⟨Z1478,Z3017,Z1478,Z1478⟩⟩,⟨⟨Z283,(R u34 Z1917 34),(R Z3900 u72 72),Z283⟩,⟨Z949,(R u112 Z2261 112),(R Z4019 u96 96),Z949⟩,⟨Z1262,Z2779,Z4110,Z1262⟩,⟨Z1535,(R Z3095 u188 188),Z1535,Z1535⟩⟩,⟨⟨(R u65 Z447 65),(R u119 Z2003 119),(R Z3922 u76 76),(R u65 Z447 65)⟩,⟨(R u82 Z1009 82),(R u112 Z2472 112),Z4038,(R u82 Z1009 82)⟩,⟨(R u82 Z1329 82),Z2872,(R Z4129 u109 109),(R u82 Z1329 82)⟩,⟨(R (R Z1632 u16 16) u160 160),(R u63 Z3137 63),(R (R Z1632 u16 16) u160 160),(R (R Z1632 u16 16) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1780,(R u63 Z3236 63),(R u65 Z31 65)⟩,⟨(R u79 Z658 79),(R u98 Z2145 98),(R Z3948 u78 78),(R u79 Z658 79)⟩,⟨(R u82 Z1119 82),(R (R Z2620 u55 55) u179 179),Z4063,(R u82 Z1119 82)⟩,⟨Z1406,Z2966,Z4163,Z1406⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1837 98),Z3382,(R u65 Z221 65)⟩,⟨(R u82 Z906 82),Z2211,Z3993,(R u82 Z906 82)⟩,⟨Z1187,Z2691,Z4090,Z1187⟩,⟨(R Z1494 u95 95),(R u63 Z3025 63),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨Z310,(R u98 Z1943 98),(R Z3905 u72 72),Z310⟩,⟨Z961,(R Z2297 u173 173),(R Z4024 u109 109),Z961⟩,⟨Z1273,Z2799,(R Z4114 u109 109),Z1273⟩,⟨(R (R Z1552 u78 78) u96 96),Z3113,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩⟩,⟨⟨Z455,(R u112 Z2039 112),(R Z3927 u76 76),Z455⟩,⟨Z1027,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z4044,Z1027⟩,⟨(R Z1363 u155 155),(R u119 Z2895 119),Z4142,(R Z1363 u155 155)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3177,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1790,(R u63 Z3242 63),(R u65 Z115 65)⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z2157 98),(R Z3954 u78 78),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1140,Z2630,(R Z4068 u96 96),Z1140⟩,⟨(R (R Z1441 u76 76) u96 96),Z2997,Z4167,(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z231 65),Z1850,Z3795,(R u65 Z231 65)⟩,⟨(R u82 Z912 82),(R (R Z2222 u111 111) u123 123),Z4006,(R u82 Z912 82)⟩,⟨Z1202,Z2699,Z4098,Z1202⟩,⟨(R (R Z1499 u95 95) u125 125),(R u63 Z3035 63),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z343 79),Z1958,(R Z3912 u72 72),(R u79 Z343 79)⟩,⟨Z966,Z2329,(R Z4029 u117 117),Z966⟩,⟨Z1282,(R u127 (R u119 Z2840 119) 127),(R Z4119 u117 117),Z1282⟩,⟨(R u63 Z1566 63),(R (R Z3120 u123 123) u128 128),(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨Z522,(R u112 Z2054 112),(R Z3933 u76 76),Z522⟩,⟨Z1052,(R Z2539 u117 117),Z4048,Z1052⟩,⟨Z1369,Z2932,Z4150,Z1369⟩,⟨(R u98 Z1732 98),(R Z3201 u190 190),(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1740 98),(R (R Z3225 u125 125) u128 128),(R u65 Z24 65)⟩,⟨(R u79 Z556 79),Z2093,(R Z3938 u76 76),(R u79 Z556 79)⟩,⟨Z1076,(R u98 (R u82 Z2586 82) 98),Z4054,Z1076⟩,⟨(R (R Z1390 u95 95) u123 123),Z2948,Z4156,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z128 65),Z1798,(R u63 Z3266 63),(R u65 Z128 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2191 u171 171),(R Z3959 u78 78),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u119 Z1162 119),Z2647,(R Z4075 u96 96),(R u119 Z1162 119)⟩,⟨(R Z1470 u157 157),Z3013,(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1903 u109 109) u117 117),(R (R Z3895 u72 72) u76 76),(R u65 Z239 65)⟩,⟨Z935,(R u112 Z2254 112),Z4016,Z935⟩,⟨(R (R Z1234 u72 72) u96 96),(R (R Z2726 u55 55) u181 181),Z4107,(R (R Z1234 u72 72) u96 96)⟩,⟨Z1512,(R Z3092 u188 188),Z1512,Z1512⟩⟩,⟨⟨(R u65 Z440 65),(R u119 Z1990 119),(R Z3917 u72 72),(R u65 Z440 65)⟩,⟨(R u82 Z998 82),(R u63 Z2394 63),Z4034,(R u82 Z998 82)⟩,⟨(R u82 Z1323 82),(R u119 (R Z2855 u117 117) 119),(R Z4126 u109 109),(R u82 Z1323 82)⟩,⟨(R (R Z1629 u16 16) u160 160),(R u63 Z3128 63),(R (R Z1629 u16 16) u160 160),(R (R Z1629 u16 16) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1763,(R u63 Z3232 63),(R u65 Z28 65)⟩,⟨Z618,(R Z2112 u109 109),(R Z3944 u78 78),Z618⟩,⟨(R u82 Z1109 82),(R (R Z2615 u55 55) u179 179),(R Z4060 u117 117),(R u82 Z1109 82)⟩,⟨Z1400,(R (R Z2961 u123 123) u125 125),(R Z4160 u117 117),Z1400⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R u98 Z1827 98),(R u63 Z3273 63),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨(R u82 Z901 82),Z2198,Z3986,(R u82 Z901 82)⟩,⟨(R u119 Z1174 119),Z2681,Z4080,(R u119 Z1174 119)⟩,⟨Z1479,(R u63 Z3019 63),Z1479,Z1479⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R u98 Z1932 98),(R Z3901 u72 72),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨Z951,(R u112 Z2266 112),Z4021,Z951⟩,⟨Z1264,Z2793,Z4111,Z1264⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z3096 u188 188),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩⟩,⟨⟨(R u65 Z449 65),(R Z2006 u111 111),(R Z3923 u76 76),(R u65 Z449 65)⟩,⟨(R u82 Z1010 82),(R u112 (R u80 Z2474 80) 112),Z4039,(R u82 Z1010 82)⟩,⟨(R u82 Z1331 82),Z2875,(R Z4130 u109 109),(R u82 Z1331 82)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R u63 Z3138 63),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1781,(R u63 Z3237 63),(R u65 Z32 65)⟩,⟨(R (R Z669 u78 78) u109 109),(R u98 Z2148 98),(R Z3949 u78 78),(R (R Z669 u78 78) u109 109)⟩,⟨(R u82 Z1120 82),(R u119 Z2621 119),Z4064,(R u82 Z1120 82)⟩,⟨Z1413,Z2992,Z4164,Z1413⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1838 98),Z3488,(R u65 Z225 65)⟩,⟨(R u82 Z907 82),(R (R Z2217 u111 111) u123 123),Z3994,(R u82 Z907 82)⟩,⟨Z1190,Z2693,Z4092,Z1190⟩,⟨(R (R Z1495 u95 95) u125 125),(R u63 Z3029 63),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R Z322 u15 15),(R u98 Z1948 98),(R Z3906 u72 72),(R Z322 u15 15)⟩,⟨Z962,(R Z2299 u173 173),Z4026,Z962⟩,⟨Z1274,(R Z2801 u117 117),Z4116,Z1274⟩,⟨(R u63 Z1557 63),Z3117,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u78 78),(R u112 Z2042 112),(R Z3928 u76 76),(R (R (R Z506 u66 66) u76 76) u78 78)⟩,⟨Z1038,Z2488,(R Z4045 u117 117),Z1038⟩,⟨(R Z1364 u155 155),Z2897,(R Z4144 u117 117),(R Z1364 u155 155)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z3198 u190 190),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1792,(R u63 Z3243 63),(R u65 Z117 65)⟩,⟨(R u79 Z761 79),(R u98 Z2158 98),(R Z3955 u78 78),(R u79 Z761 79)⟩,⟨(R (R Z1151 u55 55) u151 151),(R u119 Z2632 119),(R (R Z4069 u96 96) u109 109),(R (R Z1151 u55 55) u151 151)⟩,⟨(R (R Z1443 u76 76) u96 96),Z2998,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z232 65),Z1852,Z3813,(R u65 Z232 65)⟩,⟨(R u82 Z914 82),Z2223,(R Z4008 u117 117),(R u82 Z914 82)⟩,⟨Z1212,Z2706,Z4100,Z1212⟩,⟨Z1500,(R u63 Z3036 63),Z1500,Z1500⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z1979 u55 55) u167 167),(R (R Z3913 u72 72) u117 117),(R u79 Z344 79)⟩,⟨Z967,Z2339,Z4030,Z967⟩,⟨Z1285,(R u127 (R u119 Z2841 119) 127),Z4120,Z1285⟩,⟨(R u63 Z1568 63),(R (R Z3122 u123 123) u128 128),(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z2060 u72 72),(R Z3934 u76 76),(R u79 Z550 79)⟩,⟨Z1057,(R u34 (R u18 Z2557 18) 34),Z4049,Z1057⟩,⟨Z1370,(R Z2933 u185 185),Z4152,Z1370⟩,⟨(R u98 Z1735 98),Z3220,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1742 98),(R (R Z3226 u125 125) u128 128),(R u65 Z25 65)⟩,⟨(R u79 Z557 79),Z2094,(R Z3939 u76 76),(R u79 Z557 79)⟩,⟨(R u18 Z1083 18),(R u98 (R u82 Z2587 82) 98),(R Z4055 u109 109),(R u18 Z1083 18)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2958,Z4157,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z129 65),(R u34 Z1802 34),(R u63 Z3268 63),(R u65 Z129 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2193 u171 171),(R Z3960 u78 78),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1167,Z2652,(R Z4076 u96 96),Z1167⟩,⟨(R Z1471 u157 157),Z3015,(R Z1471 u157 157),(R Z1471 u157 157)⟩⟩,⟨⟨Z244,(R (R Z1904 u109 109) u117 117),(R (R Z3896 u72 72) u78 78),Z244⟩,⟨Z936,(R u112 Z2255 112),Z4017,Z936⟩,⟨Z1235,Z2753,Z4108,Z1235⟩,⟨Z1516,(R Z3093 u188 188),Z1516,Z1516⟩⟩,⟨⟨(R u65 Z443 65),(R u119 Z1996 119),(R (R Z3918 u76 76) u78 78),(R u65 Z443 65)⟩,⟨(R u82 Z1000 82),(R u63 Z2396 63),(R Z4035 u96 96),(R u82 Z1000 82)⟩,⟨(R u82 Z1325 82),Z2859,(R Z4127 u109 109),(R u82 Z1325 82)⟩,⟨(R (R Z1630 u16 16) u160 160),(R u63 Z3135 63),(R (R Z1630 u16 16) u160 160),(R (R Z1630 u16 16) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1777,(R u63 Z3233 63),(R u65 Z29 65)⟩,⟨Z628,(R Z2115 u109 109),(R Z3945 u78 78),Z628⟩,⟨(R u82 Z1113 82),(R (R Z2616 u55 55) u179 179),Z4061,(R u82 Z1113 82)⟩,⟨Z1401,(R (R Z2964 u123 123) u125 125),(R Z4161 u117 117),Z1401⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),(R u98 Z1828 98),Z3317,(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨(R u82 Z902 82),Z2200,(R Z3988 u96 96),(R u82 Z902 82)⟩,⟨(R Z1176 u95 95),Z2682,Z4082,(R Z1176 u95 95)⟩,⟨Z1481,(R u63 Z3023 63),Z1481,Z1481⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),(R u98 Z1936 98),(R Z3902 u72 72),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨Z952,(R Z2273 u76 76),Z4022,Z952⟩,⟨Z1265,Z2794,Z4112,Z1265⟩,⟨(R (R Z1549 u78 78) u96 96),Z3111,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩⟩,⟨⟨(R u65 Z450 65),Z2011,(R Z3924 u76 76),(R u65 Z450 65)⟩,⟨(R u82 Z1011 82),(R u112 (R u80 Z2476 80) 112),(R Z4040 u109 109),(R u82 Z1011 82)⟩,⟨(R u82 Z1332 82),(R u119 Z2888 119),(R Z4131 u109 109),(R u82 Z1332 82)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R u63 Z3139 63),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1782,(R u63 Z3239 63),(R (R u65 Z34 65) u66 66)⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z2151 98),(R Z3950 u78 78),(R u80 (R u79 Z751 79) 80)⟩,⟨Z1126,Z2623,(R Z4066 u96 96),Z1126⟩,⟨Z1424,Z2994,Z4165,Z1424⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1839 98),Z3496,(R u65 Z226 65)⟩,⟨(R u82 Z909 82),(R (R Z2219 u111 111) u123 123),Z3996,(R u82 Z909 82)⟩,⟨Z1191,Z2696,(R Z4094 u117 117),Z1191⟩,⟨(R (R Z1496 u95 95) u125 125),(R u63 Z3030 63),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z340 79),(R u98 Z1949 98),(R Z3907 u72 72),(R u79 Z340 79)⟩,⟨Z963,(R Z2300 u173 173),Z4027,Z963⟩,⟨Z1277,(R Z2802 u117 117),Z4117,Z1277⟩,⟨(R u63 Z1560 63),(R (R Z3118 u123 123) u128 128),(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R u112 Z2045 112),(R Z3929 u76 76),(R (R (R Z511 u66 66) u76 76) u78 78)⟩,⟨Z1039,Z2499,Z4046,Z1039⟩,⟨(R Z1366 u155 155),(R Z2911 u128 128),Z4146,(R Z1366 u155 155)⟩,⟨(R u98 Z1730 98),(R Z3199 u190 190),(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1794,(R u63 Z3246 63),(R u65 Z125 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z2160 98),(R (R Z3956 u78 78) u117 117),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R (R Z1153 u55 55) u151 151),(R u119 Z2633 119),(R Z4072 u96 96),(R (R Z1153 u55 55) u151 151)⟩,⟨(R (R Z1445 u76 76) u96 96),Z3003,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z233 65),Z1866,Z3817,(R u65 Z233 65)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2233,Z4010,(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1229 u72 72) u96 96),(R (R Z2721 u55 55) u181 181),Z4102,(R (R Z1229 u72 72) u96 96)⟩,⟨Z1503,(R u63 Z3037 63),Z1503,Z1503⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z1982 u55 55) u167 167),(R Z3914 u72 72),(R u79 Z346 79)⟩,⟨Z969,(R u112 Z2367 112),Z4031,Z969⟩,⟨Z1286,(R u127 (R u119 Z2849 119) 127),Z4121,Z1286⟩,⟨(R u63 Z1571 63),(R u63 Z3125 63),(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨(R u79 Z551 79),Z2064,(R (R Z3935 u76 76) u117 117),(R u79 Z551 79)⟩,⟨Z1063,(R u34 (R u18 Z2560 18) 34),(R Z4050 u96 96),Z1063⟩,⟨Z1375,(R Z2934 u185 185),(R Z4153 u117 117),Z1375⟩,⟨(R u98 Z1736 98),Z3221,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 (R Z1745 u66 66) 98),(R (R Z3227 u125 125) u128 128),(R u65 Z26 65)⟩,⟨Z558,Z2106,(R Z3942 u78 78),Z558⟩,⟨(R u82 Z1103 82),Z2594,Z4058,(R u82 Z1103 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2959 u123 123) u125 125),(R Z4158 u117 117),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z130 65),(R u34 Z1811 34),(R u63 Z3269 63),(R u65 Z130 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2195 u171 171),Z3982,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u119 Z1168 119),Z2673,(R Z4077 u96 96),(R u119 Z1168 119)⟩,⟨(R Z1472 u157 157),Z3016,(R Z1472 u157 157),(R Z1472 u157 157)⟩⟩,⟨⟨Z247,(R u34 Z1911 34),(R Z3899 u72 72),Z247⟩,⟨Z948,Z2257,Z4018,Z948⟩,⟨Z1248,Z2755,(R Z4109 u117 117),Z1248⟩,⟨Z1533,(R Z3094 u188 188),Z1533,Z1533⟩⟩,⟨⟨(R u65 Z446 65),(R u119 Z2000 119),(R Z3921 u76 76),(R u65 Z446 65)⟩,⟨(R u82 Z1007 82),(R u63 Z2399 63),Z4037,(R u82 Z1007 82)⟩,⟨(R u82 Z1328 82),Z2871,(R (R Z4128 u109 109) u117 117),(R u82 Z1328 82)⟩,⟨(R (R Z1631 u16 16) u160 160),(R u63 Z3136 63),(R (R Z1631 u16 16) u160 160),(R (R Z1631 u16 16) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1779,(R u63 Z3235 63),(R u65 Z30 65)⟩,⟨(R u79 Z656 79),(R Z2116 u109 109),(R (R Z3946 u78 78) u96 96),(R u79 Z656 79)⟩,⟨(R u82 Z1115 82),(R (R Z2619 u55 55) u179 179),Z4062,(R u82 Z1115 82)⟩,⟨Z1404,Z2965,Z4162,Z1404⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1836 98),Z3328,(R u1 Z207 1)⟩,⟨(R u82 Z903 82),Z2205,Z3992,(R u82 Z903 82)⟩,⟨Z1182,Z2690,(R Z4084 u109 109),Z1182⟩,⟨Z1490,(R u63 Z3024 63),Z1490,Z1490⟩⟩,⟨⟨Z300,(R u98 Z1937 98),(R (R Z3903 u72 72) u96 96),Z300⟩,⟨Z960,Z2281,Z4023,Z960⟩,⟨Z1268,Z2795,Z4113,Z1268⟩,⟨(R (R Z1550 u78 78) u96 96),Z3112,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩⟩,⟨⟨(R u65 Z452 65),Z2021,(R (R Z3925 u76 76) u96 96),(R u65 Z452 65)⟩,⟨Z1023,(R u112 (R u80 Z2479 80) 112),Z4043,Z1023⟩,⟨Z1341,(R u119 Z2891 119),(R Z4132 u109 109),Z1341⟩,⟨(R u98 (R u65 Z1692 65) 98),(R u63 Z3140 63),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩⟩,⟨⟨⟨Z88,Z1789,(R u63 Z3240 63),Z88⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z2154 98),(R (R Z3951 u78 78) u109 109),(R u80 (R u79 Z752 79) 80)⟩,⟨Z1129,(R u119 Z2626 119),(R Z4067 u96 96),Z1129⟩,⟨Z1429,Z2995,Z4166,Z1429⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1840 98),Z3793,(R u65 Z227 65)⟩,⟨(R u82 Z910 82),(R (R Z2221 u111 111) u123 123),(R Z3998 u109 109),(R u82 Z910 82)⟩,⟨Z1192,Z2697,Z4096,Z1192⟩,⟨(R (R Z1497 u95 95) u125 125),(R u63 Z3031 63),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z341 79),Z1955,(R (R Z3908 u72 72) u109 109),(R u79 Z341 79)⟩,⟨Z964,(R Z2302 u173 173),Z4028,Z964⟩,⟨Z1280,(R u127 (R u119 Z2837 119) 127),Z4118,Z1280⟩,⟨(R u63 Z1562 63),(R (R Z3119 u123 123) u128 128),(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨Z512,(R u112 Z2051 112),(R (R Z3930 u76 76) u109 109),Z512⟩,⟨Z1051,(R Z2537 u117 117),Z4047,Z1051⟩,⟨(R Z1367 u155 155),Z2912,Z4148,(R Z1367 u155 155)⟩,⟨(R u98 Z1731 98),(R Z3200 u190 190),(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1795,(R (R u63 (R Z3247 u55 55) 63) u191 191),(R u65 Z126 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2166,(R Z3957 u78 78),(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1154 u55 55) u151 151),(R u119 Z2639 119),(R Z4073 u96 96),(R (R Z1154 u55 55) u151 151)⟩,⟨(R (R Z1446 u76 76) u96 96),Z3004,(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z237 65),Z1882,Z3854,(R u65 Z237 65)⟩,⟨Z917,(R u112 Z2250 112),Z4012,Z917⟩,⟨(R (R Z1232 u72 72) u96 96),(R (R Z2722 u55 55) u181 181),Z4103,(R (R Z1232 u72 72) u96 96)⟩,⟨Z1504,Z3071,Z1504,Z1504⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z1983 u55 55) u167 167),(R Z3915 u72 72),(R Z349 u72 72)⟩,⟨(R u18 Z974 18),(R u112 Z2369 112),Z4032,(R u18 Z974 18)⟩,⟨(R u82 Z1316 82),(R u127 (R u119 Z2850 119) 127),Z4122,(R u82 Z1316 82)⟩,⟨(R (R Z1627 u16 16) u160 160),(R u63 Z3126 63),(R (R Z1627 u16 16) u160 160),(R (R Z1627 u16 16) u160 160)⟩⟩,⟨⟨Z554,Z2076,(R Z3936 u76 76),Z554⟩,⟨(R Z1072 u117 117),(R u98 (R u82 Z2577 82) 98),Z4052,(R Z1072 u117 117)⟩,⟨Z1381,(R Z2935 u185 185),Z4154,Z1381⟩,⟨(R u98 Z1737 98),Z3222,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
