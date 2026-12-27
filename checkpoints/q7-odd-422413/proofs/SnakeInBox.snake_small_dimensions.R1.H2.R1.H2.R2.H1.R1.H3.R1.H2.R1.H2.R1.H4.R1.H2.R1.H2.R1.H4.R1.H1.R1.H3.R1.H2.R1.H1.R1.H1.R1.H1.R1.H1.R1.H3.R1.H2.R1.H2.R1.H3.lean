import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2570229 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131955757547606) (lf 90119) (lf 90119)) (lf 12550791339) (lf 7852433491) (lf 3244315)) (node (lf 25840603766799) (lf 102816619602099) (lf 6241869901) (lf 3424599)) (node (lf 118207768879251) (lf 12953542829) (lf 8855486620552901755048) (lf 9664225296)) (node (lf 352291) (lf 14564270217) (lf 9298276040562678857908) (lf 16107462768))) (node (node (node (lf 4764852231) (lf 16242221170) (lf 4764852231) (lf 4764852231)) (lf 15906218125) (lf 48934106587159) (lf 3309863)) (node (lf 10035389090457605750796) (lf 1515701) (lf 995415378645057692) (lf 3260771)) (node (lf 7969822186296669536392) (lf 1135012671294636188) (lf 16980484269) (lf 126454038577176)) (node (lf 1876141) (lf 5436448781) (lf 66527500640313) (lf 131953073193006))) (node (node (lf 110510650499207) (lf 62125695688745) (lf 5973401625) (lf 3473719)) (node (lf 5570224147) (lf 35737953558569) (lf 1908965) (lf 3441009)) (node (lf 120407060603019) (lf 11953940565911115726914) (lf 1990771) (lf 136349911810076)) (node (lf 127005875364007) (lf 925777) (lf 2072701) (lf 105565599039546))) (node (node (lf 5033517067) (lf 132504104607917) (lf 1794139) (lf 3293509)) (node (lf 117108525703317) (lf 106115288703129) (lf 66527500755017) (lf 3187075)) (node (lf 14832378013) (lf 126457260597382) (lf 68727597867123) (lf 16643981342)) (node (lf 15637749927) (lf 50033618214931) (lf 3326211) (lf 126456722931776)))) (node (node (node (node (lf 1204359) (lf 14630559834) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 6241820693) (lf 3408159)) (node (lf 2080497675) (lf 133603213631667) (lf 6241820701) (lf 3211609)) (node (lf 118209782145171) (lf 16980074677) (lf 15235375275) (lf 131951059927056)) (node (lf 1400995) (lf 6107537483) (lf 2039991) (lf 16644333688))) (node (node (node (lf 10134560903) (lf 16913309820) (lf 10134560903) (lf 10134560903)) (lf 1360113478899384334) (lf 1540278906820018198) (lf 3408175)) (node (lf 97317584773257) (lf 1499191) (lf 23623073872) (lf 3424615)) (node (lf 17044376608787) (lf 21475369016) (lf 9298240007367613317292) (lf 138548666662936)) (node (lf 30239724216359) (lf 15906480331) (lf 1693419987324829752) (lf 102266795671606))) (node (node (lf 92919001391241) (lf 62126769446957) (lf 5973385241) (lf 3522875)) (node (lf 10134659219) (lf 66524279136297) (lf 1612345848116297798) (lf 3539313)) (node (lf 837755303000948874) (lf 1745101) (lf 7718330451) (lf 11677319198)) (node (lf 8486322021408760414342) (lf 7583965257) (lf 1711436585663037532) (lf 12483076154))) (node (node (lf 11476885643) (lf 132503030800529) (lf 6107586635) (lf 3244363)) (node (lf 30238247673875) (lf 136902151184537) (lf 108807751456828358694338600) (lf 3309947)) (node (lf 17044242358287) (lf 5973286983) (lf 68727597867061) (lf 12214255651)) (node (lf 15637881001) (lf 120410953392339) (lf 3514795) (lf 138551351017536)))) (node (node (node (node (lf 1335443) (lf 133055537627226) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 16443416787) (lf 3522847)) (node (lf 3154370575) (lf 1482805) (lf 105181121517887267174711324) (lf 3408225)) (node (lf 10330573028832560988180) (lf 12953493661) (lf 15168258218) (lf 85772107743256)) (node (lf 10773348927599370633250) (lf 14698504331) (lf 1892567) (lf 102266258800686))) (node (node (node (lf 13355835527) (lf 138553901154406) (lf 13355835527) (lf 13355835527)) (lf 96768768688270) (lf 14430134471) (lf 3522863)) (node (lf 7674638256168252850316) (lf 1396146674501730326) (lf 13060808269526108487714) (lf 3178857)) (node (lf 32437673615379) (lf 12953526433) (lf 1657386792527724592) (lf 102265050841116)) (node (lf 56628003266567) (lf 15906480269) (lf 1121530463204868280) (lf 119858981978166))) (node (node (lf 900812294115631238) (lf 97318524526737) (lf 103972048106303450790821912) (lf 3440961)) (node (lf 12013723795) (lf 66524816023593) (lf 15638257891) (lf 3342709)) (node (lf 51129237069837) (lf 1630279) (lf 16443662563) (lf 548894)) (node (lf 2751782921) (lf 131955422757064) (lf 16980484317) (lf 133053390143546))) (node (node (lf 42333143965709) (lf 8855301943827363070096) (lf 121510733373595) (lf 3408207)) (node (lf 47832447000599) (lf 3959840795) (lf 132506789404841) (lf 3383707)) (node (lf 1288046537603203086) (lf 5973286921) (lf 136905641320661) (lf 12885426211)) (node (lf 32438747504683) (lf 120410953375891) (lf 3326217) (lf 16107044931)))) (node (node (node (node (lf 2617319431) (lf 15436914790) (lf 2617319431) (lf 2617319431)) (lf 1450157) (lf 16443482325) (lf 3309861)) (node (lf 95667109314694) (lf 7852204085) (lf 121510733389981) (lf 3514795)) (node (lf 119309428007061) (lf 16980123805) (lf 16980517101) (lf 102264782405656)) (node (lf 1417385) (lf 6241755211) (lf 2039929) (lf 119858445107246))) (node (node (node (lf 7305658333200028598407) (lf 136355683172466) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416622125) (lf 1777753) (lf 3326259)) (node (lf 1812111379) (lf 1515577) (lf 860261) (lf 3244397)) (node (lf 85232590957988797898440714) (lf 614467) (lf 132506990739664) (lf 119857237147676)) (node (lf 96218610196615) (lf 183623408467982) (lf 942171) (lf 131953610063926))) (node (node (lf 2885804043) (lf 132503030849705) (lf 119311441666201) (lf 3547567)) (node (lf 14161436819) (lf 106115288719529) (lf 1044962122311188646) (lf 3449251)) (node (lf 10537361557) (lf 5839052807) (lf 16309313715) (lf 1875998)) (node (lf 7046766601) (lf 1728595) (lf 3195139) (lf 117660629778496))) (node (node (lf 918828891648401546) (lf 32439284424723) (lf 120960977551514) (lf 3539279)) (node (lf 47830836371463) (lf 12550758555) (lf 132506789159081) (lf 95667175669776)) (node (lf 106113677861009) (lf 13490512009) (lf 139104933028021) (lf 14630469667)) (node (lf 102816082665643) (lf 1089988771796639890) (lf 3293463) (lf 119861129461846))))) (node (node (node (node (node (lf 155659) (lf 133055269191766) (lf 155659) (lf 155659)) (lf 11745452171) (lf 6241853525) (lf 3391773)) (node (lf 2080514063) (lf 102816485367955) (lf 8389369947) (lf 3473751)) (node (lf 100615582834823) (lf 12953542813) (lf 9150634525732254580904) (lf 117657408552976)) (node (lf 417827) (lf 15638012041) (lf 2040051) (lf 16241279011))) (node (node (node (lf 2617434119) (lf 16643981413) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 1540279456911474758) (lf 3162411)) (node (lf 10035389090457605750792) (lf 12416622741) (lf 1135028616360984732) (lf 3309923)) (node (lf 7969822190145161576584) (lf 1581121) (lf 139104396091597) (lf 131951596797976)) (node (lf 1876149) (lf 7315628109) (lf 1693419988130267224) (lf 133052584837166))) (node (node (lf 92919001325703) (lf 35737416622097) (lf 66526426882121) (lf 3506487)) (node (lf 3422773267) (lf 35737953558553) (lf 1941733) (lf 3457393)) (node (lf 120409073885339) (lf 1679561) (lf 7852679267) (lf 138548935098396)) (node (lf 127005338427527) (lf 663569) (lf 8389566573) (lf 12482797626))) (node (node (lf 10403045515) (lf 132503030833297) (lf 6241869907) (lf 3342661)) (node (lf 954862087519248530) (lf 136901614280857) (lf 66527500754985) (lf 3219847)) (node (lf 14832345237) (lf 126458200121478) (lf 66528306159701) (lf 16912449566)) (node (lf 12416589993) (lf 63227757748243) (lf 3350935) (lf 131954281152576)))) (node (node (node (node (lf 1335431) (lf 15369715802) (lf 1335431) (lf 1335431)) (lf 3288703019) (lf 7852433429) (lf 3440927)) (node (lf 3154239499) (lf 133603213598867) (lf 8389369933) (lf 3244381)) (node (lf 118209782145159) (lf 12550774941) (lf 15839543498) (lf 133050571571216)) (node (lf 1466531) (lf 6107521035) (lf 1990887) (lf 16912449571))) (node (node (node (lf 11208302727) (lf 131956831289446) (lf 11208302727) (lf 11208302727)) (lf 1360112928808026126) (lf 14564384979) (lf 3440943)) (node (lf 6493974569610265067656) (lf 31339772796951) (lf 23623041104) (lf 3457383)) (node (lf 17044376608779) (lf 21475369008) (lf 1974385) (lf 10469228572)) (node (lf 56628540153895) (lf 14832771277) (lf 16712114393) (lf 105565330604086))) (node (node (lf 110511187435657) (lf 62126769446953) (lf 8120901705) (lf 3350935)) (node (lf 12013707411) (lf 66524279136281) (lf 1612345848116297766) (lf 3178869)) (node (lf 981870491076804746) (lf 1876173) (lf 7718330419) (lf 12214255646)) (node (lf 8486322024707295297670) (lf 7583965201) (lf 139104664527069) (lf 15369453626))) (node (node (lf 13624369291) (lf 132504104607889) (lf 6107586587) (lf 3293515)) (node (lf 30238650343447) (lf 136901614182553) (lf 108807751488355205353373736) (lf 3342715)) (node (lf 157232243359766) (lf 5973352521) (lf 112434528969722038816768052) (lf 12215148598)) (node (lf 15637749897) (lf 133605361361107) (lf 3547567) (lf 14362001475)))) (node (node (node (node (lf 89070240874630) (lf 136354072559706) (lf 89070240874630) (lf 89070240874630)) (lf 11879686315) (lf 14295916693) (lf 3178789)) (node (lf 96216999387275) (lf 3825639475) (lf 139103053766869) (lf 3440993)) (node (lf 10330573028832560988168) (lf 16980123829) (lf 1941613) (lf 10200793112)) (node (lf 1384611) (lf 119860459298954) (lf 1892535) (lf 105564793733166))) (node (node (node (lf 11208417415) (lf 133057014022256) (lf 11208417415) (lf 11208417415)) (lf 96768768655502) (lf 14430134423) (lf 3162419)) (node (lf 7674638256168252850312) (lf 1396146124410372118) (lf 16309346531) (lf 3211625)) (node (lf 32437673615371) (lf 12953460897) (lf 1657386792259289136) (lf 105563585773596)) (node (lf 88858040197222780681601030) (lf 183623811153990) (lf 1024115) (lf 12214640694))) (node (node (lf 1138699) (lf 132503030849709) (lf 136903762043093) (lf 3473729)) (node (lf 14161207443) (lf 66524816023577) (lf 128108608643239) (lf 3252619)) (node (lf 1279072873654468628) (lf 5839069255) (lf 16443662547) (lf 14362001438)) (node (lf 3825606697) (lf 114912656949392) (lf 139104597410012) (lf 136351925076026))) (node (node (lf 86321394720907) (lf 1466419) (lf 120410684874907) (lf 3440975)) (node (lf 30238650327059) (lf 3959775259) (lf 136904835915977) (lf 85771570872336)) (node (lf 88521223381137) (lf 7047028745) (lf 139104664576213) (lf 12886237248)) (node (lf 25841543503883) (lf 133605361344659) (lf 3457297) (lf 16241279043)))) (node (node (node (node (lf 4764803079) (lf 16107044965) (lf 4764803079) (lf 4764803079)) (lf 11879686285) (lf 16443416725) (lf 3326245)) (node (lf 1187857) (lf 7852171285) (lf 139103053766813) (lf 3539297)) (node (lf 6789122479188201341064) (lf 16980025501) (lf 16175177933) (lf 105563317338136)) (node (lf 1482921) (lf 7315497035) (lf 66528306077785) (lf 11677769774))) (node (node (node (lf 9740205152083657170950) (lf 138554706460786) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 26941189365777) (lf 5973401685) (lf 3359031)) (node (lf 3422724115) (lf 35737953558581) (lf 893029) (lf 3342701)) (node (lf 102814874558611) (lf 680003) (lf 132506990739632) (lf 126454307012636)) (node (lf 127005338443943) (lf 1712209) (lf 942139) (lf 133053121708086))) (node (node (lf 5033287691) (lf 106114751783057) (lf 136903762026649) (lf 3178821)) (node (lf 7748434236364146507923) (lf 106115288719513) (lf 1908841) (lf 3473785)) (node (lf 10537361549) (lf 6912794631) (lf 133605898215603) (lf 15435874334)) (node (lf 11879653543) (lf 50033618231379) (lf 3227907) (lf 119859653066816))) (node (node (lf 918828892453707914) (lf 63225878470707) (lf 120410617757850) (lf 3293523)) (node (lf 47832447049751) (lf 102816351084699) (lf 136904835670185) (lf 100065222246416)) (node (lf 105563922071704) (lf 14564335817) (lf 139104664330421) (lf 14631067738)) (node (lf 11745468587) (lf 1744981) (lf 3424537) (lf 14362124374))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136353804124246) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12550758539) (lf 5973385237) (lf 3522845)) (node (lf 3154255887) (lf 133603213615283) (lf 6241869853) (lf 3490135)) (node (lf 118207768879239) (lf 16980123835) (lf 15906660555) (lf 119856431841296)) (node (lf 811043) (lf 8560262142083443769480) (lf 2040039) (lf 16241680498))) (node (node (node (lf 4764917767) (lf 16644874360) (lf 4764917767) (lf 4764917767)) (lf 1360113478899417126) (lf 1540279456911474710) (lf 3309867)) (node (lf 114908697059469) (lf 1482901) (lf 193520221225040) (lf 3342691)) (node (lf 7969822190145161560200) (lf 175926222979120) (lf 139104396091565) (lf 133051108442136)) (node (lf 1026919682631073954) (lf 14027432139) (lf 1693419988130267192) (lf 136351119769646))) (node (node (lf 110511187370119) (lf 62126769446959) (lf 66526426882073) (lf 3522871)) (node (lf 5570453523) (lf 66524816023607) (lf 2007269) (lf 3482023)) (node (lf 120409073868947) (lf 1745097) (lf 7852679251) (lf 286750)) (node (lf 8486322024707362447522) (lf 7583965201) (lf 8389566557) (lf 117660227125306))) (node (node (lf 11476787339) (lf 106114751733905) (lf 6241869899) (lf 3162439)) (node (lf 1237015) (lf 106115288604825) (lf 66528037642281) (lf 3244411)) (node (lf 14832345229) (lf 1646665) (lf 66528306159669) (lf 11677319203)) (node (lf 11879653513) (lf 102158438020456222141603906) (lf 3449251) (lf 133053792796736)))) (node (node (node (node (lf 1204363) (lf 126458467762266) (lf 1204363) (lf 1204363)) (lf 7315234859) (lf 14564368595) (lf 3473695)) (node (lf 25840603750407) (lf 8929043885775664726162) (lf 6241755165) (lf 3318163)) (node (lf 963870385950048390) (lf 16980074669) (lf 15839543466) (lf 136349106503696)) (node (lf 1859747) (lf 12175256454401242972170) (lf 1990871) (lf 16912769148))) (node (node (node (lf 10134610055) (lf 133056342933606) (lf 10134610055) (lf 10134610055)) (lf 792729753094504590) (lf 14564384967) (lf 3457327)) (node (lf 7674566190327676371080) (lf 1396146674501828646) (lf 193520221225040) (lf 3506535)) (node (lf 32437673631771) (lf 175926222979120) (lf 1657386792527921232) (lf 95667980976156)) (node (lf 30239724199943) (lf 14027432077) (lf 16712114361) (lf 12214362166))) (node (node (lf 110512261177481) (lf 62126769446929) (lf 5973286937) (lf 3375425)) (node (lf 14161191059) (lf 35737953542169) (lf 1612345848116068390) (lf 3277173)) (node (lf 1286173) (lf 1876181) (lf 7718199347) (lf 12482723870)) (node (lf 1384489) (lf 132505178579089) (lf 16980549869) (lf 126456320278586))) (node (node (lf 13624500363) (lf 7084346957107568115856) (lf 6107521051) (lf 3342667)) (node (lf 47830836387863) (lf 1531963) (lf 136905372803303) (lf 3391869)) (node (lf 157232243359758) (lf 5436416009) (lf 112434676543674628493180980) (lf 12482723875)) (node (lf 8560118009301034123400) (lf 120410819158163) (lf 3383707) (lf 14630469699)))) (node (node (node (node (lf 1105927) (lf 138553095848026) (lf 1105927) (lf 1105927)) (lf 1417387) (lf 14832836821) (lf 3195173)) (node (lf 96216999387271) (lf 7852171315) (lf 121510733455517) (lf 3473761)) (node (lf 101715094462613) (lf 12953428125) (lf 68727060930605) (lf 95667712540696)) (node (lf 1417379) (lf 1679437) (lf 1761463) (lf 11677491246))) (node (node (node (lf 13355901063) (lf 136355548954736) (lf 13355901063) (lf 13355901063)) (lf 96218677297294) (lf 14430036119) (lf 3277107)) (node (lf 7674638256168252833928) (lf 100617327796375) (lf 1089997568963535010) (lf 3309929)) (node (lf 50029859659787) (lf 106115221553312) (lf 132507057856689) (lf 10469531676)) (node (lf 88859811084653856798556166) (lf 183623811153934) (lf 1024091) (lf 15369420854))) (node (node (lf 1006739467) (lf 106114751783081) (lf 119311441764505) (lf 3506497)) (node (lf 12013756563) (lf 106115288719541) (lf 15504007335) (lf 3375481)) (node (lf 1279072873654468620) (lf 6912811079) (lf 134706483716307) (lf 14630469662)) (node (lf 7046832169) (lf 131955422757008) (lf 3162371) (lf 138550948364346))) (node (node (lf 95118293082253) (lf 32439284441139) (lf 120960977617098) (lf 3457359)) (node (lf 47830836371475) (lf 1414162721943142426) (lf 136905372803273) (lf 9663922192)) (node (lf 106113677893785) (lf 14027399367) (lf 139104664576181) (lf 14362001443)) (node (lf 32438747488267) (lf 1089990970954121427) (lf 3490065) (lf 16643981379)))) (node (node (node (node (lf 1543626759) (lf 16108003440) (lf 1543626759) (lf 1543626759)) (lf 1417357) (lf 9003002018649834406036) (lf 3162407)) (node (lf 26939175854093) (lf 1482931) (lf 139103053717661) (lf 3162467)) (node (lf 7969714099905612644488) (lf 16979959965) (lf 16175177901) (lf 117657945423896)) (node (lf 1876137) (lf 6241787981) (lf 66528306077753) (lf 15369355310))) (node (node (node (lf 84122371432583) (lf 138555109113976) (lf 84122371432583) (lf 84122371432583)) (lf 62125695688749) (lf 5973401673) (lf 3408183)) (node (lf 1812127763) (lf 31339772813337) (lf 958565) (lf 3285391)) (node (lf 120407060603027) (lf 811075) (lf 132506990543024) (lf 131951865233436)) (node (lf 100616656707719) (lf 663629) (lf 745531) (lf 136351656640566))) (node (node (lf 2885902347) (lf 132504104607919) (lf 136903761928345) (lf 3195205)) (node (lf 86321931657363) (lf 101717107875993) (lf 66528037642343) (lf 3506553)) (node (lf 10805813397) (lf 98531217821732469624815622) (lf 1099011914909499570) (lf 16107044894)) (node (lf 12416524455) (lf 63227757764691) (lf 3285391) (lf 12885729344))) (node (node (lf 1171471) (lf 63225610002451) (lf 1810525) (lf 3342675)) (node (lf 84023517438318590189256710) (lf 102816283967642) (lf 9150666052579048063176) (lf 102264245534736)) (node (lf 105563922071696) (lf 15638077641) (lf 9150688575524852891828) (lf 15436374118)) (node (lf 12550774955) (lf 5973385299) (lf 3490073) (lf 15369683030))))) (node (node (node (node (node (lf 1138823) (lf 138552827412566) (lf 1138823) (lf 1138823)) (lf 6862972516324592599178) (lf 7852499029) (lf 3359007)) (node (lf 25840603750411) (lf 102816619585683) (lf 8389369941) (lf 3539287)) (node (lf 118209782161559) (lf 12550840477) (lf 15906463915) (lf 15369109520)) (node (lf 1368227) (lf 1663051) (lf 2040023) (lf 16643981347))) (node (node (node (lf 9597689991) (lf 16912449637) (lf 9597689991) (lf 9597689991)) (lf 1360113478899417102) (lf 1540279456911376406) (lf 3359023)) (node (lf 114909770817679) (lf 2007221) (lf 23623073880) (lf 3359079)) (node (lf 1269787) (lf 175926222979120) (lf 132507057627309) (lf 136349643374616)) (node (lf 1368103) (lf 14832738507) (lf 1693419988130136120) (lf 138550143057966))) (node (node (lf 110512261111943) (lf 62125695688721) (lf 8120901717) (lf 3391803)) (node (lf 82814444134824463330082835) (lf 31339772715033) (lf 1892455) (lf 3506545)) (node (lf 120409073868939) (lf 1876169) (lf 7852679219) (lf 1335326)) (node (lf 8486285992611741450374) (lf 7583965261) (lf 8389501021) (lf 119859250413626))) (node (node (lf 13624270987) (lf 132504104607913) (lf 6241869851) (lf 3162443)) (node (lf 17044108140563) (lf 136902151184553) (lf 108807456308923179341512744) (lf 3277179)) (node (lf 8117288054694580748428) (lf 5436416071) (lf 68727597867093) (lf 11678277678)) (node (lf 15637815465) (lf 102158438020455122562727954) (lf 3482023) (lf 136352327729216)))) (node (node (node (node (lf 1335435) (lf 131956025983066) (lf 1335435) (lf 1335435)) (lf 3288702989) (lf 14832804051) (lf 3490079)) (node (lf 2080497671) (lf 8929061900174174208146) (lf 8389369885) (lf 3375457)) (node (lf 1253401) (lf 16980074653) (lf 15839346858) (lf 138548129792016)) (node (lf 434221) (lf 14698520779) (lf 1990839) (lf 100067235512366))) (node (node (node (lf 11208351879) (lf 136354877866086) (lf 11208351879) (lf 11208351879)) (lf 96768768688294) (lf 14564384919) (lf 3506479)) (node (lf 7674638247921714299016) (lf 1396146674501828630) (lf 1859683) (lf 3539303)) (node (lf 50029859676187) (lf 12953526449) (lf 1657386792527921200) (lf 100066027552796)) (node (lf 56628540203047) (lf 15906611405) (lf 16711884985) (lf 117659958689846))) (node (node (lf 110512261243017) (lf 106114751783085) (lf 8120901657) (lf 3408193)) (node (lf 10403111059) (lf 66524816023605) (lf 1612345298024710182) (lf 3309941)) (node (lf 51129237069845) (lf 125358554317000) (lf 63228563054643) (lf 12885426206)) (node (lf 3825541159) (lf 132505178546321) (lf 16980549853) (lf 131953878499386))) (node (node (lf 24740957921293) (lf 8855301943827497320616) (lf 121510733439179) (lf 3359055)) (node (lf 30238247673863) (lf 3959840811) (lf 132506789404873) (lf 3416479)) (node (lf 157232243326990) (lf 7047159881) (lf 139104933028083) (lf 12483584058)) (node (lf 1400875) (lf 133605361377491) (lf 3178761) (lf 15435874371)))) (node (node (node (node (lf 1006706695) (lf 15435874405) (lf 1006706695) (lf 1006706695)) (lf 15906218155) (lf 16443449557) (lf 3260709)) (node (lf 79174434898054) (lf 3825639445) (lf 139103053766861) (lf 3490145)) (node (lf 119307280490633) (lf 16980123821) (lf 13429788191944442740780) (lf 100065759117336)) (node (lf 1482915) (lf 5436448843) (lf 1117025763931635894) (lf 117659421818926))) (node (node (node (lf 13356032135) (lf 138554572243056) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 972895731106496662) (lf 3309875)) (node (lf 1204243) (lf 828762948696850582) (lf 827491) (lf 3342697)) (node (lf 50031738740763) (lf 581699) (lf 132506789224625) (lf 117658213859356)) (node (lf 100617059377319) (lf 183623811121166) (lf 1024059) (lf 126456051843126))) (node (node (lf 1812062219) (lf 97318524493969) (lf 136903762043081) (lf 3522881)) (node (lf 14161240211) (lf 101717107974297) (lf 15503777959) (lf 3424633)) (node (lf 10805813403) (lf 6912925767) (lf 16309313747) (lf 827422)) (node (lf 7046897705) (lf 131955422724240) (lf 3187075) (lf 12885450816))) (node (node (lf 112710479126669) (lf 63225610018867) (lf 120960977617050) (lf 3490127)) (node (lf 30238650327047) (lf 12550824107) (lf 136905372803241) (lf 10939924496)) (node (lf 106113677893777) (lf 15638012103) (lf 139104933028053) (lf 14362632278)) (node (lf 10994520700901422022666) (lf 981902380739747986) (lf 3391763) (lf 16912449603)))) (node (node (node (node (lf 2617368583) (lf 16241279077) (lf 2617368583) (lf 2617368583)) (lf 1941677) (lf 1761367) (lf 3211559)) (node (lf 44531361898509) (lf 12148170901) (lf 139103053652125) (lf 3228003)) (node (lf 7969822190145161576596) (lf 864793395117523100) (lf 16980484301) (lf 119856968712216)) (node (lf 1482925) (lf 7315529805) (lf 66528305946681) (lf 126455514972206))) (node (node (lf 92918464454791) (lf 35737416622121) (lf 8120901719) (lf 3424567)) (node (lf 3422740499) (lf 66524279136309) (lf 1876195) (lf 3375473)) (node (lf 102814874558603) (lf 696397) (lf 132506722107568) (lf 133051376877596)) (node (lf 100617059360903) (lf 663625) (lf 1702428836518117434) (lf 138550679928886))) (node (node (lf 5033385995) (lf 132503030849681) (lf 1117012018962530504) (lf 3227973)) (node (lf 99516339658901) (lf 136901614297257) (lf 62129454243913) (lf 3539321)) (node (lf 10805813389) (lf 118210990497927) (lf 2007157) (lf 16241279006)) (node (lf 11342766217) (lf 47834460741651) (lf 3293443) (lf 15369502784))) (node (node (lf 17043571204107) (lf 92487031319405306755432466) (lf 6241869909) (lf 3359063)) (node (lf 100615582834835) (lf 12953542837) (lf 9150666052579048063144) (lf 105562780467216)) (node (lf 319523) (lf 15638143177) (lf 9298262528114529304756) (lf 16107044899)) (node (lf 102816082649227) (lf 6241820755) (lf 3522841) (lf 126458199326806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xeca41fc4bb0a2d 0xcf426448418782 0x6142654843866e 0xdec1a7484582fe) (w 0x21260408226908f 0x1934425c6f10d4d 0x1bc4303484d899e 0x5ac427c64d0c0f)) (q (w 0x214e36c862a90a3 0x113c39048558d52 0x2166378864c90af 0x195a42dc13702d5) (w 0x1b6430546578bd6 0x215c417485d8d52 0xcb42f4865490af 0x1b6436b485f8c1e))) (q (q (w 0x1694431c65110c3 0x1b643604865865a 0x11641a748678dae 0x21a6378862688b3) (w 0x1b5c435c6d90d25 0x169c437c4ab10db 0x21ce26e85a290e3 0x5bc43ac6070d1d)) (q (w 0x179436b85a690ef 0x21ee378868e90f3 0x21cc264884b0da9 0xf2c37a487d89ba) (w 0x1b64328487f8eba 0x220e2f386aa9103 0x211a42cc8590c4d 0x1bc435f4885874a)))) (q (q (q (w 0x18462f58610910f 0x145c32f86d30d71 0x1a642fa45178682 0x8d235cc6c70beb) (w 0x6bc11248898402 0x22362aa850a9117 0xcb2447c8690d7d 0x121439e4891848a)) (q (w 0x1b143064893901e 0x168429948958c5a 0x1a3c35f832d0956 0xa2c00948978c9a) (w 0x1b8431948998316 0x226e16282ac8c67 0x14ba44ec8870d4d 0xd8244fc5a910ce))) (q (q (w 0x19c28748a186ea 0x22540b648a38462 0x229e3268328914b 0x5ba2f6c6270bda) (w 0x146429c462781d6 0x22ae28c850a9153 0x22b6195884f02dd 0x22be3f483030fa9)) (q (w 0x22bc18c830f0f81 0x22c63bb8012915f 0x1a5a459c2dd0235 0x22de32a88b58d32) (w 0x1b1433a48b98952 0x22ee13383348ceb 0x18bc33bc6990ced 0x17962f2863e917b))))) (q (q (q (q (w 0x4a45fc8750951 0x1f52460c13d0282 0x191a461c7c70b6a 0x23043e346478dde) (w 0x1dec00948c18ede 0x50c09d813f0ef7 0x22e4195413f9182 0x23063c680129173)) (q (w 0x4a3b9c7730025 0x178c331476f8ede 0x1162462c61b0682 0x22dc195445588aa) (w 0x18b62f3862c88b3 0x18ea463c6530452 0x218c2d348c98de2 0x2336464864c9197))) (q (q (w 0x17a432148cf8562 0x234e30782b111a3 0x235626184c50ba5 0x182c46bc6d90d01) (w 0x19fa46dc42711b3 0x237e36a88dd8de2 0x1b22470c5e50c15 0xaca471c5330bd6)) (q (w 0x4a468c60f11a2 0x17ac318476b8ed6 0x19ca473c22911cb 0xb1440248e991ae) (w 0xd3a475c7d90f5e 0x10fc3de48ed892e 0x237434748ef8f5e 0x1bb637786ec91e3)))) (q (q (q (w 0x12a2307c5e90c1d 0x6922f4c5e90d2e 0x1ddc3cb82ff04aa 0x23ce10c87c50ffa) (w 0x185c13f85dd0c69 0x1ff43bb81a48bbb 0x23d632d83408eef 0x1e36414878d0349)) (q (w 0x178e0c885e30c35 0xa5e1a082970cc6 0x186e11488690d1d 0x143a414c201045d) (w 0x12cc28648f78402 0x23ee463832a91f3 0x1a3c47ec6f10cdd 0x240633a860c91ff))) (q (q (w 0x13b43ff4903876e 0x214c31f49059002 0x1d24481816e90a7 0x241e46d816e9207) (w 0x5ba484c6d90ce5 0x1d9c009490b90be 0xa7e14f80e2921b 0x5ba487c1ff0461)) (q (w 0x71a488c229112a 0xdf428141c7830e 0x8ca489c53d0a76 0x1cea48ac1b704aa) (w 0x245e3e6875b025a 0x24661bd837f0a7d 0x1e9248dc5e70d85 0x143a48ec797087e)))))) (q (q (q (q (q (w 0x16a248fc215043e 0xcb2433c52d10ce 0x7740e249218486 0x1ec40d7880c9247) (w 0x249e22a8436924b 0x20b2256c86d0959 0x200a494c5910b1a 0x24a649487ff0b16)) (q (w 0x1752495c8530455 0x14309892d8dc2 0x136c2d2492f8322 0x158e2b185a69263) (w 0x1ffa499c44f0b4d 0x200a49ac5850b0e 0x201249bc5830b0e 0x24dc41c89398b1a))) (q (q (w 0x1ebc2c788029277 0x16542c687ba927b 0x2164195493d927a 0x1754002493f844e) (w 0x103c25145d58bae 0xb0c16287268baf 0x7160c381c49283 0x1e3c4a1c2c50f25)) (q (w 0x17ae2f58648928b 0x24ca324c2cb0b4d 0x113c25689338596 0x251e0d784ce895b) (w 0x25260c684bf0969 0x14424a5c5e70c81 0x253e034894d80d6 0x7bc4a8c5130a19)))) (q (q (q (w 0x14f41be83d292a7 0x19c28849558a76 0x1464286495780ca 0x221e443866e92b3) (w 0x8c22f3c5e70ca5 0x179c361495b8402 0x174a4aec32d0bcf 0xb143a7495f8a32)) (q (w 0x16242c387ae92c3 0x16142c184b492c7 0x163c2c984b492cb 0x23b624988ec92cf) (w 0xfc423d496988ea 0x2334157496b828a 0x40421b496d8652 0x51423b496f88aa))) (q (q (w 0x25ce15385d292e3 0x25d610a82190461 0xfe2355c94b0d55 0x6ec26c494b8822) (w 0x25de277853889b3 0xca2447c88f044d 0x199a31fc63f1102 0x90c38446678dc2)) (q (w 0x220611182450f42 0x1f9a4bcc8dd0d7d 0x1b64354497b8596 0x67e0cf827092fb) (w 0x14e429e81e70a05 0x133435582b092ff 0x26061c8847a8d57 0x18c2447c88f0a61))))) (q (q (q (q (w 0xa8419a463191c6 0x14496865a91c7 0x9e4497465b8682 0xa9c2c0492d84ea) (w 0x64c009492f8b9e 0x260e1be834e8327 0x6424c2c28905f9 0x105c2e948c5918a)) (q (w 0x674026834e930f 0x262e22c84a69313 0x1b1a4c6c3cb0955 0xe3c23c498f8d32) (w 0x26043cc4991892e 0x110425349818b72 0x17762ee81909327 0x10924cac2950a8e))) (q (q (w 0x26660b5899791b2 0x266e23d83a708ed 0x12d24cec0ed02d5 0x196a25ac58d0b22) (w 0x5ba1c4c3890716 0xca24cfc2af11c2 0x99c29d48cb9196 0xed447f84a49343)) (q (w 0x23c425549a38782 0x196a4d3c427134b 0x12aa4d4c3e107b6 0x26b60b689ab90ea) (w 0x5aa4d7c0830786 0x21bc2d449b1825a 0x236a437c4dd089e 0x26ce4ce80ed0882)))) (q (q (q (w 0x26d61a783e90725 0x1a5a4dbc51f0a15 0x23fc1d9498f931e 0x238415749b98956) (w 0x1e8428c87a691c3 0x1a0443584a69377 0x26f64d5816a90d7 0x5aa4dfc3c10a59)) (q (w 0x1d2246dc0fb11b6 0x8144c249c181f6 0x27161df84aa9387 0x71a4e3c2650669) (w 0x12c426449c983b6 0xc3c39649cb8d46 0x273624184850f4e 0x26ea331c6630681))) (q (q (w 0x129c25584830782 0x273e093816a9377 0x1c524e8c47d094d 0x21ec31d49d3820e) (w 0x21ee1dd84a88c77 0x219e26e83c110cd 0x13224eac0f1134d 0xf0444ec52d113a)) (q (w 0x1a6434249d789ba 0x21cc2e0856c8d0b 0x1b8436d85290d96 0x144434e86c5042e) (w 0xafc25784b10d86 0xf0443389d70a5a 0x1d943ca87a109ba 0xd24289879d0f36))))))) (q (q (q (q (q (q (w 0x16d43d346c387f6 0x1e3c36186db8a32 0xd5c2a0891d0b1e 0x16342c187a50f2e) (w 0x5aa361c79f0f32 0x247407d89d110ea 0x1e5c2c785830f1e 0x11d409387490b1a)) (q (w 0x219a361c6c308f6 0x1e62433c305128a 0x219c3c849d98b6a 0x1e9c28c87a10b7a) (w 0x163c3cf851313b2 0x219e3cc85830f4a 0x219a322c6590c89 0x219e2c1858d123a))) (q (q (w 0x5144ecc5b70f21 0x157444c89d893b7 0x276c23b49d98832 0x27663b3801313b2) (w 0x15cc23b80d50ab9 0x4c4ec87a70926 0x1b0c28288670722 0xd5c4eb46c38ece)) (q (w 0x263c25248678f42 0x27344ecc3c10a5a 0x12bc2888217040e 0x1d9c3d0886709ba) (w 0x1b6c003879f0a26 0x1e5c2c187a5123a 0x1b6e3cc86c30b1a 0x99c29f81e90669)))) (q (q (q (w 0xd241c986da8ecf 0x14b2361c6c3000e 0xf0436dc841110e 0x27444e7847690cf) (w 0x1bc436c868f0c16 0x3ec213867f0d02 0x1e5c48e878f0e92 0x1e5c361868186ae)) (q (w 0x1e7c2c7858d0b06 0xf0429846c38b16 0x49c07d89bc93b7 0x120c48e89d893bb) (w 0x11d43d2879909ba 0x144c3cf858d0b06 0x146c3d083af0752 0x1b0c1a7851f0f4e))) (q (q (w 0x108a361c58b0f3a 0xf041ab852d12f2 0x1a3c4dd4979923a 0xd5c211867f0de2) (w 0x276607d816a9377 0x15b4330868d0d9d 0x137426449df8682 0x1a4c46b842493c3)) (q (w 0x27961c3851093c7 0x25e232fc65f0681 0x1e8426e87970a26 0x1b0c1ec879f0f4a) (w 0x25e62c1858d0b16 0x1e5c3cf891d1375 0x146c1a783eb0f32 0x162c2c6858312f2))))) (q (q (q (q (w 0x1b0e3ce86c307b2 0x272a4bcc56f0ba5 0x26a42ef84df0d1a 0xe2c1f0801d000a) (w 0x21041db8423084e 0x1bc4356866f0cfe 0x129434b868f0d32 0x12921c5c3c106ae)) (q (w 0xd0226fc42711e2 0x119442046618cc2 0x1b643478673094a 0xf0435386a90de2) (w 0x23c61c789688d4f 0x168a4d4c2110a2d 0x23fc25449bb90da 0x20c4f3c3b51397))) (q (q (w 0xf841ed838893d3 0xecc21184e10046 0x19bc33f84c9099e 0x1a3c34c86f10d5a) (w 0xd5c25284df0d2e 0xf8619587928713 0xaba337c14708f5 0x170c43e467f81f6)) (q (w 0x1e8426e83c1113a 0x124c2e946978f3e 0x142c03683928de3 0x27843d0487d8a1a) (w 0xb4c4e949eb8f3e 0x1aa24e9c793128a 0x242642086a99212 0x120c4f6c5d30f4d)))) (q (q (q (w 0x1e541c489ef88fa 0x142a4f8c79b0eca 0x12bc4f849f3870e 0x118443e83c113eb) (w 0x1e5c3cf86c30f42 0x160c48e83490f4a 0x27d443e49f78b1a 0x27dc4bf83bb08c2)) (q (w 0x1e5c3cf86c30f3a 0x160c48e83490f4a 0x160c34049f58b1a 0x163c3cf858d0f2e) (w 0xe2a340c9f50f32 0x1e6c3b2879513de 0x1e7c3d083950f2e 0x12bc1ab86968717))) (q (q (w 0xe3c478850b0f4e 0x1e7c3ce838b0f32 0x27c43cc438b8f2e 0xeac2858475095e) (w 0xe2c4bf83bb074a 0x1e74340834f123a 0x1e5c3cf86c30a82 0xe2e2c187a50b1a)) (q (w 0x19cc1cac3571081 0x157c43986d70db2 0x27743a44681870e 0xd3c20c839308ee) (w 0x1e844bf83bb074a 0x142c036891d0d02 0x1e741c585510a1a 0x163c3c7879f0d86)))))) (q (q (q (q (q (w 0x16342c187a50f2e 0xbdc10a82068717 0xe2e2c5838a8d03 0x5b234bc8df0845) (w 0x32c14f46d78106 0xa3e0c5828e853f 0x15f20e5c1870395 0x13142bf457d898a)) (q (w 0xa360c5828c8aff 0x722103c189040d 0x13142c041c9830e 0x13fe26084fe8b03) (w 0x140227ec4c109f9 0x130c29445018982 0x140e26085028a53 0x2592478c1871245))) (q (q (w 0x6344b34923831a 0x24be20c892e92cb 0x1a0225ac18d0969 0x12e427346818316) (w 0x15b625e856c89cf 0xe321aec33706b9 0x6040fb438d8672 0x13a625c84e883ef)) (q (w 0x15aa275c4b909d5 0x60c13f456b897a 0x6ce0bf81b284ff 0xf921f3c33b07cd) (w 0x5fc0da43e58676 0x6160c284b0836b 0x2752258c4bd1329 0x10fc1c449678882)))) (q (q (q (w 0x177e2ef80048713 0x122f0c5e10009 0x176c00245d98bb2 0x31e2fb80c6800b) (w 0x6422edc6130321 0x185c0c845f78c2a 0x64630c81908c27 0x16fa1a0c65d0681)) (q (w 0x1b9c2df46158dca 0x186637485be8c2f 0x180a2dfc6eb0b7d 0x1bbc06346038dde) (w 0x17ee36c85fa818f 0x17f22f9c6c50be5 0x19642ff45fd8d32 0x181632c86048bff))) (q (q (w 0x199232cc6e10d39 0x1b8430e465d8dc2 0x188e37086228c3b 0x17da2ecc6e30bb1) (w 0x1b8c1a045f78dc6 0x1996369869e8683 0x197a002c6d30009 0x1af4350465f8da6)) (q (w 0x184e35e86128d33 0x19aa2fcc68d0bf1 0x1a3433d466b8d1a 0x177e34685de8cf7) (w 0x17c2330c68d0cc1 0x192c31c45f18c96 0x178632585e08c73 0x4a0c3c1870025))))) (q (q (q (q (w 0x6340094197832e 0x6260c48012831b 0x4a0c5c18b0025 0x1d1c0094195832a) (w 0x1a363be80128c97 0x4a34ec7850025 0x1e24009469f8f02 0x4e37b80128d43)) (q (w 0x692005c00b0349 0x440d2400f801e 0x12dc19e81848023 0x696262892e830b) (w 0x21ca258c1830961 0x2c0c544c58d2e 0x138c4624697801e 0x179c29844e189c2))) (q (q (w 0x1b162ef86368d7b 0x1b4e2d388df0849 0xee436cc90102d9 0x1b8e2f086a48dc3) (w 0x16a2372c6bd0655 0x1ba619686e790c6 0x14f429c823709b6 0x44005890c8dd7)) (q (w 0x1b641da46ef801e 0x1bde04183c50db3 0x26623a3c3d908ed 0x195c194477d81da) (w 0x1b4e07886d28f03 0x14a23c2c5130a15 0x3c42124789842e 0x174c289852c90c7)))) (q (q (q (w 0x158434187a71236 0x13741ab84c50846 0x24be017818691bf 0x1ad2369c2cb0da5) (w 0x146443e49958cc2 0x17dc35984e693bb 0x1ace075878e8bef 0x25be4b781051219)) (q (w 0x167419a82370a65 0x1afc36a85a90572 0x11da2cec6d50b46 0x49c23c49ef824e) (w 0x27de2bb85d293eb 0x27e61ec838708e9 0x14ea4fdc2f9040d 0x179c29949fd8a3a))) (q (q (w 0x15844f649ff865a 0xa9c2be49ed8abe 0xe9c2854a018ba6 0x25fc1dd89f09407) (w 0x12bc25985550f3e 0xe2c36187a50f3a 0x281645a84aa93e3 0x1e743774a078caa)) (q (w 0x1bba504c2190ddf 0x14e44af84f10aea 0xe941d381fd12fe 0x1e7443e850b0a1a) (w 0x841ae46c38d86 0x2836047865a9417 0x1bba507c1d709cd 0x25142d44a119342)))))))) (q (q (q (q (q (q (q (w 0xd3a509c26b09b6 0x12a224ec49d093e 0x16343d1449f8782 0x261e20a8986942b) (w 0x74c2d24a179402 0x25fa272c4e50a66 0xdd429c4a198b22 0xdf429d4a1b86ee)) (q (w 0x282c1d94a1d8a7a 0x9ac29f4a0b876a 0x109c00e83b8943f 0x12cc2854a2186b2) (w 0x16a414c856c9447 0x162c3cf4a258b46 0xe741cc83b2944f 0x16c00e85e09453))) (q (q (w 0xf9a515c3b70766 0x28b621184270182 0x19f2517c58b0f45 0x109c06083e71456) (w 0xfac1c540c18846 0x169a518c79d069e 0x1242507c5a3141e 0x142a248c65f0d16)) (q (w 0xcd2345c51b071e 0x16c1c64a3384d6 0x12aa51ac3b70766 0xe8c4d44a378782) (w 0x26a626e852d0a66 0x8541c889fb08ed 0x2804285850d0822 0x26a43d0851912be)))) (q (q (q (w 0x11f43d287950f36 0x27ee26389490f4e 0x262c3c983131421 0x1ada508c2370432) (w 0x157c4af46b78bc6 0x22a427788ec9473 0x22dc2534a3b92be 0xef42544a3d8652)) (q (w 0xbe410a8206947f 0x25bc21b4a4188ee 0x29044768a1b12df 0x11bc5004a438f3a) (w 0xe3c1c88a4307d2 0x16444a4850b0a1a 0x2242f04a438a32 0xd4c308866302da))) (q (q (w 0x26f44dc869b01ea 0x122424680150956 0x5143968749121a 0xe1c1c881270286) (w 0x1e6c23e847508ee 0x2602522c7650f2a 0x26062dd8791028e 0x51c523c39108f1)) (q (w 0x108c2a288729493 0x1a3c34988dd10c2 0x1bbc2bd8a009497 0x13bc278826311da) (w 0x146451d88a90a7a 0xf041e187a10df2 0x232a51dc79d0776 0x27b41828793128a))))) (q (q (q (q (w 0x13bc5088a1c93db 0x14644f6847d11da 0x273c3a444ef8f3a 0x270421283d908ee) (w 0x1a6c347861111ba 0x18840da49c18956 0xd642ef84e50566 0x4ac09485450a9a)) (q (w 0x3ec4ec8425084e 0x21843a487650f2a 0x184432288dd1236 0x1a6c34786950d26) (w 0x11f424d84a50e5a 0x28ec27787a11382 0x1e9426385930f1e 0x16cc3d3891d0f2e))) (q (q (w 0x13963d185bb0f22 0x9a413183090ddd 0x1e8437c85190a7a 0x13be1dd83c10786) (w 0x143450084111481 0x13124e0c51912be 0x29141ec88df0abe 0x27043d08a4b094a)) (q (w 0x252448e87a51492 0x13bc3cb879f06ae 0x1e9c2dd879109ca 0x27ca262c7a30b66) (w 0x23f43d083b30a32 0x11f4252868f1496 0x25241ab84ef098a 0x1e9c3c884e50f3e)))) (q (q (q (w 0x1e943d185b30b76 0x162c262c91d0f2e 0x13be4f184a689cb 0x282246fc5510a19) (w 0x22a450e857509f2 0xf043d0851912be 0x236c3c749e38776 0x11dc09387490b1e)) (q (w 0x1314272879f06ae 0x21ca4f6c797123a 0x218406084230802 0x1a3c34988fd11ba) (w 0x27ce1ab83c1094a 0x1d2407d886b084d 0x11f42c7878f06ae 0x1e5c48e84e50f3e))) (q (q (w 0x129a4f6c9ed098a 0x50c3968a09891e 0x1e4c4a283289423 0x1ea4a2c6870cae) (w 0x2cc057851d02ee 0x1044a2826b143a 0x1f41dd83c30df2 0xee41d98a310f42)) (q (w 0x163c1c3838f072a 0x1e94524890d08f2 0x1a0c33a84c507e6 0x1e9c2db87911422) (w 0xf6421188d70d26 0x13943cf835713da 0xeca4a2c91d0f2e 0x26441c38a3113c6)))))) (q (q (q (q (q (w 0x257a508c35708f2 0x28d2446c519111a 0x61451486a30cd6 0x1e844f583c113e6) (w 0x1e545088473111a 0x19d42a084610eca 0xf6421186831106 0x196a446c79f06ae)) (q (w 0x13e429c49f38112 0x22344a2497f92fe 0x24744f684c50f4a 0x1a4c4e8879709ca) (w 0x27b41ec842311ae 0x1e5c272879f06ae 0xe243cf44c5923a 0x278c43e858b095e))) (q (q (w 0x1e543cd8519139a 0xe261a187990eca 0xf6c252886d1449 0xf6e2da85b908c6) (w 0x235c34989cd0949 0x196436583db0846 0x137435384c9030a 0xf042c5879f06ae)) (q (w 0x1e441c583890f42 0x1e9c2dc87a30b7a 0x1b0a1edc7990b6a 0x1e5c3d2838913e2) (w 0x1e8c2de8791123a 0x1e642da87a70b72 0x11942524389898a 0x235c33a86930766)))) (q (q (q (w 0x28ba272c4230d06 0x1a9e26287990b72 0x139435383570f3d 0xf641c487a10782) (w 0x24743cb87a507b6 0x12821c4c4c50f32 0xe2c1a18345061e 0x16e43d185bd0f22)) (q (w 0x13143cc85b50f4e 0xe9c43e438b8712 0x284a1edc4b31446 0x22a429e86f90daa) (w 0x108c1dd83c311ba 0xf6c3cf835709ca 0x16e43d185190b1e 0xf6e3cc85b50f4e))) (q (q (w 0xf042728357144d 0xe2c1ec83db0f42 0x1e8c48e87970f4a 0xe2426287990b72) (w 0x1e7425a89c08713 0x165435987148717 0xd44072843708aa 0xe3c3a489b9137a)) (q (w 0x11dc23a8127070e 0x281436343db8f3a 0x144c272c52d098b 0x1e7c26e83c11402) (w 0xfa42c887a50f42 0xe2c3d083c107b6 0x1e9c2dd87911492 0xf6e1c487a30b66))))) (q (q (q (q (w 0x1a5435f89fb0951 0xd441d9867511fa 0x1e7c4868105086e 0x11d42c88145070e) (w 0xe2c3d083c108ee 0xa32353c7a71492 0x1b0e17e86b3853a 0x223623c86cb8a0e)) (q (w 0x5b4044848d0cb5 0x273c39680f30952 0x1d2444681270286 0x184445a85950f1e) (w 0x144c29686c90d8e 0xf043b287950f36 0x1e44524890d002a 0x137450087a30b76))) (q (q (w 0xfc41f485910f3e 0x111c22787150d4e 0x1e841ed84390896 0x1e9c3c88a490716) (w 0x1e943d185b30b76 0xe2e1c4858d0712 0x28521edc8bf02d5 0x274c37546a78b76)) (q (w 0xdfc13584370f26 0xeec1e188a90df2 0x1cb628c8a1b143a 0x1e4e1bd837f1151) (w 0x12b41658547055d 0x16543c7843701ca 0x1cb4252869b0c8a 0x1e9c3c985191436)))) (q (q (q (w 0x2522396c7a30b66 0x1cb4237850b0b22 0x1c5428c87a508fa 0xe2c47687931486) (w 0x1e8c2d987a70f3a 0x290c38a844f0712 0x23b41c487a50f26 0xe2c3d185b30f4e)) (q (w 0x250c0d9472d8f3a 0xd6c2ed861d060a 0x27ac265821103a6 0x1594299852d0b52) (w 0x1e7c43984dd0a86 0x1e9c3b2879b0b22 0x21843d083c10b66 0x1a54349884b1236))) (q (q (w 0x1e841e084a50d1e 0x18763ce896e8acb 0x11ec1c389cb1081 0xd441af890d028a) (w 0x10e422787150c3a 0x1e841e089810aca 0x18763c2852c8acb 0x16443cf894909ba)) (q (w 0x11f425486951236 0x1e841e0856508de 0x1e9c47684970e5a 0x11f43ce87a30b66) (w 0xe241c586a70f22 0xe2e1c4858d0f4a 0xe2c3cc85b91429 0x35c1fc43898712))))))) (q (q (q (q (q (q (w 0xd5c211438b88f2 0x1a9e1c384788acb 0x48c09280c901c5 0x126424a834e8193) (w 0x14441d787888933 0x8dc1f0472d8a16 0x1bbc27a8a1d1342 0x15e41c78215069e)) (q (w 0x257c285850d0aee 0x23d21f0c79d0a32 0x22a23c4ca350cce 0xf043d0888d89ea) (w 0x3d4214490d8776 0x13d41a743e387c6 0xefc1de89f2923b 0x108c1d983b907ba))) (q (q (w 0x250e1ab8a2107c6 0x114e22b8453069d 0xd3a4a2c5850711 0x25be22e845b88b6) (w 0x26061ec89ef13b1 0x1e5a174c2e90669 0x22450649c18b0e 0xf8c4a183b90876)) (q (w 0x250e1de83bf06ae 0x211a4e5c66d0719 0x11d21d5c4150756 0x250c1d9438b8716) (w 0x211e1ab86850cee 0x211a4a1c38f136d 0xf842858655070e 0x1d943ca879b0a32)))) (q (q (q (w 0x259c3c743e18712 0xb7e17582df0e2a 0xf44187807b015d 0x10a23cdc4fb03ce) (w 0x184446b89cf0e8e 0xe1c1ca86790ce6 0x1e6c2d885770716 0x110437c87150092)) (q (w 0x240c4d3807d0106 0x29244a1878f01f6 0x1e841e082df0b12 0xd5c3d1894907c2) (w 0x1bbc3cb89450f3e 0x1e441c4830d0612 0x16ec1c485870f4e 0x1e8237cc7a30b66))) (q (q (w 0x1d1e26d84f50a5a 0x16c416f82a10ddd 0x1d1c28585cb0a42 0x17843368a350736) (w 0xf8c1c38089011e 0x1e541ab83b3076e 0x23f44a2879f0eca 0x1a5448d868f11ba)) (q (w 0x1e74476890d0952 0x270423e83890f32 0x1e644a289490df2 0x1e8c2d987a70e92) (w 0x3b44d342df8712 0x11744a1845a87c7 0x1e841e083e30e2a 0x1e7c4a4835707c2))))) (q (q (q (q (w 0x1e8c3ce8797128a 0xe242c384390712 0xd5c2c2879e87c3 0x115c38a879707c6) (w 0xf84476890d08ba 0x16cc3d382df0872 0x1e8c1c4879d0e92 0x178433642df8f32)) (q (w 0x1e8c2dc82de87c3 0x115e1c3878485bf 0xa9c2bf445b8a5a 0x15fe257850c88bb) (w 0x5aa37cc3bb0a7d 0x11f44fa471581d6 0xf7c1f0838c8e8f 0x108c02d801d067e))) (q (q (w 0x237442083b70182 0x129426f868f11fa 0x160c16f43e18782 0x19642ed42df8712) (w 0x218a252c1850713 0x27dc1a747658882 0x126423c478591da 0x1e6643684a68f23)) (q (w 0x1bbe18b83130ddd 0x1e6e124824b0bc5 0x6ae27181ab0995 0x22a2271c0fb02dd) (w 0x1b3c2b5479d8776 0x11ac0b5456b8cc2 0x261c1a7479f884a 0x26823c9c5190f26)))) (q (q (q (w 0xa2c17e47a789e2 0x218e21f84aa908f 0x2802436c9bb0955 0x1752291c3490a46) (w 0x263c299407f80fe 0x24361e5898d1207 0x12aa4a2c0eb133d 0x34c0c349b79206)) (q (w 0x188c0fb49bb8066 0x150c0c249c18bb6 0xe842028296939b 0x5540a981d3041e) (w 0x83e16987bc82a7 0x1ea214bc20105f9 0x80c11843a18b6e 0xb4c51e44058126))) (q (q (w 0x216411349cf889e 0x4c409985e093a3 0x278e167832893a7 0x27ae11c823f0bb5) (w 0x64611c823f0321 0x1daa4f6c29d05f9 0x2c3da8011001e 0x27c604a823293df)) (q (w 0x11d24f9c2530461 0x241a06bc47901ae 0x103423b490781da 0xea41c949f5882a) (w 0xed24fbc5110a1a 0x1ed44f749fb91fe 0x994172833493df 0x91426e86e8940b)))))) (q (q (q (q (q (w 0x135e26b81c88dd3 0x8ba506c1e10391 0x86429e41bb8376 0x59c10e80789423) (w 0xb8417289ee80f3 0x284e097816c843b 0x28562a984110af9 0x1b3c13f85b70ad9)) (q (w 0x11da367c2950c6e 0x94c4894a2191da 0x18c41144a238332 0x28961d283d28c63) (w 0x864513c29d0641 0x233e467832c945f 0x1b0a518c0d10315 0x61c11a4a3b83fe))) (q (q (w 0xb0c4674a418312 0x290e13480b2919f 0x176a522c2470df9 0x21641124a4b8c46) (w 0x193446482ac90b3 0x11762e7845c949b 0x11e22e7c21f0a51 0x293e33783f9081e)) (q (w 0x2882528c40f07f1 0x892529c34f07d6 0xa741474a55834e 0x14341d48510851f) (w 0x21404886f494af 0x296e1ab83b694b3 0x12aa272c3c109c9 0x29761e089fb93f6)))) (q (q (q (w 0x109252fc0fb1221 0x2443a94a6181f6 0x1d74096873c94c7 0x14742864a658f9e) (w 0x29a607d899e94cf 0xee2535c3c10769 0x1432536c82b06ae 0x1d3a2e7ca570b9e)) (q (w 0x15242644a6f8122 0x237442584230a93 0x96c3f24a7186ae 0x2c34e4a738e16) (w 0x2a53ac821001e 0x1a5a53bc255049e 0x1dba53cc255049e 0x29ee3e5800f0016))) (q (q (w 0x2c0c48187045d 0x1d640074a7d801e 0x2a063ac800a94ff 0x29fe5408a7f0c95) (w 0x8c41178063125d 0x29ee0088a7a925f 0x29fa53ec01114f9 0x1dca53fc7590022)) (q (w 0x1f7c005800f0022 0x2a0e1e184a89503 0x1f623ccc7990b4d 0xd5c3ec4a85887e) (w 0x7741174a878fc2 0x23fc2554a8983c6 0xfde20783f69517 0x1432546c5251445))))) (q (q (q (q (w 0x2a460fd8a8f8a42 0x2a4e24184850e85 0x14ea54ac8fd0769 0x23f41dc4a978a32) (w 0x1ce424788149533 0xeb403d4a939526 0x27da1d6c0ab0166 0x80428849f78402)) (q (w 0xbfc5448a7c9537 0x110426f4a9d8602 0x2a7e28988f689bf 0x27c2550c2e70669) (w 0x25411649f18372 0x2a8e12b822d8372 0x2a9601680330465 0x2a9e12c825314fd))) (q (q (w 0x11e2554c1fb14cd 0xea0a0c3910282 0xf5a555c3710032 0xf4a1eac3d50686) (w 0x137429743d78692 0x29fa556c2450a5f 0x472557c26304d2 0x23a41d94ab18096)) (q (w 0x16e43aa4ab38846 0x6c01d4ab58ebe 0x28c25583b706e2 0xa9c4af4ab78786) (w 0x13b6276853a9573 0x14fc2e581e30b61 0x22a255dc4f70a72 0x1d6627b87590756)))) (q (q (q (w 0x12a434d8a5911cd 0x2abc5538749035e 0x2a5c1dd874b046e 0x16143ad87591576) (w 0x1d2627b847d0b12 0x1c4a3acc4f7152d 0x5f4064835712ce 0x15dc45483bb061e)) (q (w 0x99c0f181e50b62 0x1d2c27b8759155e 0x1d6c2c387530b12 0x16ac4af40c98b0a) (w 0xc2453f87490192 0x1d262dd875e8193 0x326064874d0b06 0x11da473c3cf069d))) (q (q (w 0x22f41144abb8286 0x1b4e22286d2957b 0x2afe3a685b70ec5 0x2b0638b85950e39) (w 0x2b0e21f84410e4d 0x1c4a562c44f0e39 0xb6419a4ac7889e 0x2b144024ac984aa)) (q (w 0x16544584ac39586 0x2b3622087249597 0x1f9a567c065045d 0x2a162c48595150a) (w 0x16543b0843f0ea5 0x80c4514ad18b12 0x2b3e56782329147 0x8ca569c58b0ebd))))))))) (q (q (q (q (q (q (q (q (w 0x2a4a56ac1e703c2 0x1ee256bc47d08ee 0x37c0924ad98782 0x248a06fc96f05c6) (w 0x12fc4b24923897e 0x12d625f84b492cb 0x87222ec41908b9 0x5e4502421d85b6)) (q (w 0x135e01b84d6940b 0x2aaa562c43f1589 0x15cc37841d183a2 0x1a5e00886968de3) (w 0x2a32367c5470d9d 0x161c50c4a8d8342 0x12f625e856a9433 0x37a1f1c44107c5))) (q (q (w 0x12e427040df8346 0x15ae0d08a2289c3 0xeda511c00d1475 0x28ee1ab83c3010a) (w 0x52253dc7cb14f5 0x11da555c0070012 0xf0c3874adb88fa 0x1bce1e186f295bb)) (q (w 0x8ca56fc3570999 0x1a940c24ae1834e 0xd2c261887c95c7 0x130c29d4ae5897e) (w 0xd5c4184ae78982 0x66c2c981c695d3 0x7040db891295d7 0x2b3c04b823295db)))) (q (q (q (w 0xadc2c7828e95df 0xa3e5778009005a 0x8ba577c069125d 0x137441e4af183f6) (w 0x1b41034af39062 0x13a2036c50d0a16 0x295c29444e98d6e 0x137441c45298a1a)) (q (w 0x4452046b7905a 0x95453b800f15eb 0x443504af7849e 0x2be6412800b001e) (w 0x2bee4018561100d 0x256a57ec1b71051 0xec403d4aff805e 0xc0417f8a7c8763))) (q (q (w 0x2c0e28e856a9603 0x63235cc6b90145 0x12fc005800f0022 0x2c1e1408696960b) (w 0x1782584c3c50e15 0x11e2094c12b0252 0x6f415b4b0b8286 0x19be1c8866e961b)) (q (w 0x2c1a587c25f0461 0x8d2588c2fd0616 0x33c17e4b13812a 0x2c5e2c98948962b) (w 0x198258cc1bf0469 0x255c4444b1b8732 0x2b6e1ec8ada963b 0x1d7a58fc4dd0995))))) (q (q (q (q (w 0x2c863b1858f0b66 0x9540dd4b23860a 0x10fc2c68752964b 0x2ca60a2892e964f) (w 0x2c9c060c3570181 0x1d4c2c187610ace 0x1d7c2c5875b0b1a 0x144c2e485b30b6a)) (q (w 0x99c3a287510a76 0x23f418082ff14fe 0x1a44376868f11ba 0x1d8c24783bb0952) (w 0x2c9e181872b060a 0x10fc2d185670181 0x16d43af858d0ea6 0x13c43b0875b0b66))) (q (q (w 0x218459384db09ee 0x1a3c34988fd11ba 0x1d143a883bb0952 0x123c18082ff14fe) (w 0xc0c39583050ec6 0x1bd41e180c0964f 0x159c165871302f2 0x1bb443085c90b52)) (q (w 0x1a4434988fd11ba 0x1d4c21f84a70d1e 0x1d143a884610b1a 0x2cae2d9875f0eb6) (w 0x1d8459585b50ea9 0x13dc2788513066a 0x14fc29e84db03d2 0x123c591874b164e)))) (q (q (q (w 0xc0c39583050ec6 0xc0417f8a7f04ce 0x10fc2c187609647 0x16343a9835707c2) (w 0x1d442d985b50ebe 0xc143b1848f0e8a 0x2c8c3ae83030e56 0x16cc56943e18eb6)) (q (w 0xc143b183e11647 0x2c961008b2487c3 0xc9a13dc27b055d 0x2c0c44327918e) (w 0x6e41174b278022 0x1d6613387589657 0x1ce242ac8550451 0x6244ac4b2d825a))) (q (q (w 0x2cbe1898317160a 0x2cc6064808114bd 0x2b9c29c826b07a5 0xd1c1a584c10986) (w 0xc5c189800b068f 0x2cbc1a3800e9667 0xd1e59983170626 0x1c1c37781af1661)) (q (w 0x206411b826b04ba 0x27bc1a3801115ce 0x161c2c485850eee 0xd1e3ac8313062e) (w 0xd3a275c99509d5 0x4dc59646ef879a 0x26561338a968eb3 0x1c72596cae714f9)))))) (q (q (q (q (q (w 0x1aaa597c0fb01d6 0x3b43e246ab835e 0x1eba598c7190e9a 0x2cbe597871701da) (w 0x1a32009c00f0025 0x206400780110016 0x29d60088a749033 0xed2599c1af1221)) (q (w 0x20ba59ac227117a 0x1ea259bc7bd035e 0x16342c787c501f6 0x127c04888769673) (w 0x2cee04883b890ef 0x3ec1584b3d86ae 0x2d0607d88d0967f 0x2ab6122895d1559))) (q (q (w 0x16942a1c5430995 0x15fe289857e9687 0xcaa547c1fd151d 0xe3c2874b45848a) (w 0x2d261618328968f 0x2d2e05e82790565 0x2d3608081050311 0x242a5a7c0911221)) (q (w 0x1b425a8c2430102 0x78c13746398c72 0x1464135853c84df 0x2d560dc823296a7) (w 0x1d4a5abc08102d9 0x7bc2884b598102 0x12962b484a496b7 0xca25aec4870cc1)))) (q (q (q (w 0xf042994b5f85a6 0x26a42544b619236 0x2d9602c81f696c7 0x2d9e12882570eed) (w 0x121e24584870cc5 0x8a25b4c3910a21 0x27125b2c22516ca 0x122c5ae49c58896)) (q (w 0xb2415f85e296bb 0x2db6531822896d7 0xd3a5b7c38714d5 0x6bc5b64b7187d6) (w 0x145e1d1851696db 0x5b2487c093121d 0x94c3bb4b738122 0x146c5a34b7584b2))) (q (q (w 0x2de62db87c496ef 0x1dda5bdc1a70565 0x1a3c24f4b7d85ca 0x160c4754b7f8c0e) (w 0x2e0e1ba853e9703 0x1dda5c2c0f70ba9 0xca25c3c31b063a 0x2a5a5c4c7d91702)) (q (w 0x16f42484b8b89e2 0x100c22583a3171b 0x2014254898d0a62 0x160c48d88b50796) (w 0x96432986551002 0x1fec3f58b870656 0x2e3e11b814d100e 0x2e463ec8b790f8a))))) (q (q (q (q (w 0x2014475855f1261 0x14644bc85d30a76 0x2e325c9cb79100e 0x12a41d1836f0806) (w 0xf2c4c685310a66 0x22d45c98801049a 0x194c32a88611236 0x1fac0b08b890ca2)) (q (w 0x5345bc87c50ff6 0x146450e4b8d8fb2 0x1c0c5c88b8c972b 0x13744944b8d82e6) (w 0x12aa5cbc5a51723 0x2e5c1e585330b36 0x1954430891b116a 0x23ac5c486510ca6))) (q (q (w 0x20042c18703100a 0x15045c3825904ae 0x16f43fc459b846e 0x166c4034b898936) (w 0x2a9404b459b96f2 0xd3c22f83cd0246 0x2b540f58573159e 0x174c4bc81e903c2)) (q (w 0x1ff429e853b143a 0x7ae5bc88070a32 0x7ac24e85d11439 0x2de44038b870ffa) (w 0x19444308b9683d7 0x157c40288eb0652 0x2de440385d312f2 0x14b24bcc7d90a82)))) (q (q (q (w 0x194c48d83c11722 0x150440288eb0652 0x2b3e28985830fb2 0x7ac4bcc80112f2) (w 0x1f145c48b8d0b36 0x4320f5cb79100e 0x1504494459b81ba 0xbc2c581c89713)) (q (w 0x97c0be4b8d845e 0x2e4621c8a3682fb 0x22d44d880e50242 0xcac32686550c0e) (w 0x5f440082710152 0xc7c0cd82a1054a 0x1d4c39b87d90432 0x2a60f582370f8a))) (q (q (w 0x180c0aa809f1171 0x2ae204fc32b0c9e 0x181c0b6809f08fa 0x1f14096832b0c9a) (w 0x1d4c12f8703046e 0x3945c8811e813f 0x22d432686071362 0x27c400832b0caa)) (q (w 0x86418f82a1054a 0x7ac39b80a9046e 0x2de440387d90ea6 0x2b3c2e9409f8f8a) (w 0x2a64008b79100e 0x23e41e08b630ffd 0x194c32a891b116a 0xca410a844b088e))))))) (q (q (q (q (q (q (w 0x2014475831f1196 0x157c2b785750b9a 0x2de440387fb0fd6 0xf0445c417d8fb2) (w 0x5b402a81548aeb 0x3dc30886050baa 0x12a41ed869b01e6 0x92c12485db0782)) (q (w 0x1dd43fd87eb0aea 0x1563d78291025a 0x2832567ca1d11d9 0x2b3c55c4a0d805e) (w 0x25d43fc831f0a32 0x181c0b6807d0b7a 0x1ff45c083290c9a 0x1cdc0968b79100e))) (q (q (w 0x25d25b1c7d90f8a 0xc7c0cc8215171a 0x5f4054847d00aa 0x1cdc3ec8b631002) (w 0x27c3a981eb0f8a 0x95c5c7870280ab 0x1c5204fc807170e 0x4b4192864d0c0e)) (q (w 0x1d4c11b809f0e6e 0x25e204fc7af0586 0x216c3fc849b1726 0x1934328860710c2) (w 0x2de440387c50652 0x1c741618b2f0fb2 0x1d4c04f87af0fb2 0x2de43ec80550e3a)))) (q (q (q (w 0x19345a4409f8f8a 0x5f638a80a98c0e 0x1c7404f8737025a 0x1f643d787c500aa) (w 0x257c40040558ea6 0x7ae2dd8802813f 0xc9617584f70b61 0x15442dc1eb0f89)) (q (w 0x25e62c181ea80ab 0x93c12a83130eed 0x2d8e02a8b79100e 0x201a5c3c1e9152d) (w 0x2e3602a8b790632 0x1f1243dc87b0a79 0x29c4aa4b8f8b7a 0x11d456a8b91874a))) (q (q (w 0x173450a89a10a7a 0xcd45c787f912be 0x268618b8777170e 0x281447a807f0e05) (w 0x3dc24684890896 0x12a425580f3165e 0x184445a816b02da 0x1fec3f586c90d8e)) (q (w 0x1c0a03fc7af0eea 0x2b0c1c38a050dee 0x157c50a886d08ea 0x1fc29685130ba6) (w 0x16ec49483c109ba 0xc5c3bb85bd0ff2 0x2004402812d0626 0x2e3439b83131342))))) (q (q (q (q (w 0x2de4403805516c6 0x1fe24d0c7530f8a 0x1ff450e8b8f11da 0x55404e8702971b) (w 0x18443028a0502da 0xf6c299869b165e 0xf0426e807f0952 0x201409685bb1252)) (q (w 0x1ddc39b8b8d1002 0xc4c18b83190ba2 0x2d8c5bc88070f8a 0x1d4c02a89a108fa) (w 0x1542dd893680ab 0xc5c3bb40558f8a 0x27607b816e80ff 0xf6e3e285b7100d))) (q (q (w 0xd3a302c3cd10f9 0xebe29e8919075e 0x132a48cc8611261 0x1a942ed818503aa) (w 0x21c04685e10baa 0x24c60d782250456 0x8924d0c0f31709 0x9e417789310472)) (q (w 0x2324425889b04ea 0xca42dd864d10d2 0x20144758753035e 0x1f643ba87fb0fd6) (w 0x1e5c3e289790f5e 0x16ec494493180aa 0x1d4a498c9310f8a 0xc4c03f4b6382d2)))) (q (q (q (w 0x2de64d0875280ff 0x14f450e86f10ddd 0x8ec40087030a32 0x1bbe11b87fd047a) (w 0x90440085191225 0x1bbc045892d039a 0x8ac112801d046e 0x1dd43fe87fb0fd6)) (q (w 0x20025c2c1af098e 0x265626d84dd132a 0x13340c280250dc5 0x265403f46e38996) (w 0x1a64366856c80ff 0x16942d48185088e 0x21844be86cd8996 0x6bc5c282b0932b))) (q (q (w 0x220c36a86cc970b 0x18ac5c286411192 0x200c40285c1132a 0x1d4a13ac275035e) (w 0x22c377892d011a 0x1fec3f5822b044a 0x24b640282c90eea 0x177c04581710ea5)) (q (w 0x13340c286a306b6 0x18bc4be860f0996 0x1dd43f5892d0c56 0xaac1788279035e) (w 0x200c03f82ef04ea 0x24c42dd85bd0ff2 0x1f1402a879707b6 0x1d4a13ac7af100a)))))) (q (q (q (q (q (w 0xbd4115802113a6 0x1d4a010c7750fd6 0x1dd43f586e301e6 0x1543cb87af035e) (w 0xd6c06385de84f3 0x840fa82f304f2 0x1a8c352867b07ca 0x1b340c284470536)) (q (w 0x132c26685a50b52 0x18b444186470daa 0xab4320863d1192 0x16f42e087750fd6) (w 0x1543cb87af035e 0x20143e285bb00fe 0x8613a83db1262 0x17ac1598b6305e9))) (q (q (w 0x61426586af0c8a 0x8943778b6b0d4a 0x200c3ba87fb0456 0x17e407e40c7835e) (w 0x61437186a30266 0x132c2668b4b004a 0x17944be82f50566 0x31c314862b0c8e)) (q (w 0xb2c0d787750fd6 0x19145bc82b2818f 0x1a940c284cb0d5e 0x7d40f88b6b0bb6) (w 0x8415f82c9018e 0x1fac0d7807f04ea 0x1e5c3d787750ff6 0x201449883db00aa)))) (q (q (q (w 0x1f142dd85bd0ff2 0x863e285bb1252 0x15604680870bbd 0x863e289790041) (w 0x1d4a03fc5190a79 0x10541d740c7965e 0x7c644a822681fb 0x7d61a0868908a1)) (q (w 0x14f429f85271239 0x9e61e688e684eb 0xa6e13482630eed 0x8ba17ac259170d) (w 0x16ec49e434195da 0xd6e01082a90f8a 0x1e121d7c2370df1 0x3fc45843db8d16))) (q (q (w 0x157c23e895e87cb 0xf3c4bb44158952 0x149e162872e88a3 0x9fa2f5c5b31021) (w 0x120c40945f98d8a 0x69c4444629907a 0x1430081388c7b 0x180644a822a8273)) (q (w 0xeec057464782de 0xcdc19d84288d13 0x60c06185f88d8b 0x3ec47089d88bf3) (w 0x1b8e23189988d9b 0x251a2f5c5b50bd5 0x198430c46ef86ae 0x225612b8b548df3))))) (q (q (q (q (w 0x239e044808f0271 0x24761008a2705f9 0x13b2496c2011625 0x269a276c21f0432) (w 0xd4e1a9843d077e 0x2dea498c127052d 0x18940fb49798bca 0x25e430549958bbe)) (q (w 0x129c21f870c92f3 0x1bcc43149d39506 0x2b7443146f38e82 0x274c379848f107a) (w 0xf0c1e087088de7 0x20542dc883a93a7 0x16cc34e45eb8bd6 0x18ee31d82ae944f))) (q (q (w 0x2a0e16180f112d9 0x1d2a576c077069d 0x83c38b4b138122 0x25ec38d420f9282) (w 0x3c438949419282 0x299a4bdc41f165e 0x2440b74b4b83fa 0x8ca5b1c0ed16ab)) (q (w 0x2c9a5b5c257036e 0xffc2484b27801e 0x2de6175812087ff 0x3c0a54b7b8092) (w 0x268447a4b858022 0x9a434b4b87810e 0x208453a4b8d84c6 0x90c042893e94eb)))) (q (q (q (w 0x2e4e1dd807e971f 0x143a5cbc24513b5 0x6342884b998722 0x127c4c789be9737) (w 0x2e761228a6e931f 0x240e1e08903093d 0x2e7e24f88b71121 0xbf25d0c5b31005)) (q (w 0xe325c2cb27170a 0x2e5c535849f0746 0x123424486629747 0x8ac429889a974b) (w 0x6bc55e8a5a90a7 0x2e9e47e8a3a957b 0x1ec25d4c5b71029 0x8aa5d5c7f901f6))) (q (q (w 0x233459f4bad83de 0x1b8e23386e2919b 0x1e7a5d7c5c51195 0x1a6c347861111ba) (w 0x1e7c37184a68f3f 0x1c004814a8dc7 0x1fe42dc88028297 0x2ec6184800e8f3f)) (q (w 0x4e25c2c6971709 0x2b9c40e4bb380ba 0x2c0088012976b 0x2ede247873e8027) (w 0x20dc5dcc5b70f9d 0x2ef609b87a89777 0x2ea25dfc07d0155 0x14643024ba98b7a)))))))) (q (q (q (q (q (q (q (w 0x24ac159460580fe 0x2f06024811a9257 0x3025e1c5b50ec5 0x2b7a060c8fd11ba) (w 0x16d44074adf835e 0xeac0b34bc5906e 0x2f261838776978f 0x2be2293c5270e81)) (q (w 0x29ea5e5c9ef058a 0x1a7a5e6c31d0636 0x2f3e007800b0022 0x1cca5e8c08b0bbd) (w 0x8145b44bd3915e 0x2f5e242873297ab 0x1f025ecc5bb0f81 0x84c5934bdb8b6e))) (q (q (w 0x1d6a5efc1e717bb 0x4b40b64be194b6 0xc5c1898b0497c7 0x121445f8a1297cb) (w 0x5b45f0875297cf 0x1a6c347861111fa 0x2fa60bc8a3297c3 0x1f3a5f5c0910e99)) (q (w 0x2ea44614a45948a 0x2e942f88ab69187 0x1d342de87548be3 0x2ea6261806c956f) (w 0x2fb653d85b70f19 0x2fbe2dd85b71075 0x2fbc3ea85b30fa1 0x2f407b89948fab)))) (q (q (q (w 0x16d4406499580c2 0x2fce042870297e3 0x223e0f78513111d 0x1f425fac3910325) (w 0x20425fbc5b90b7a 0x2fe65fb87c70b76 0x1c7e38f85b90e49 0x2fee3d885bd0f51)) (q (w 0x1b8e07684410dc5 0x44007800b0ef5 0x2f3e40e8bce97fb 0x2d8c5ffc3c11355) (w 0xf0409689ac9803 0x1c4439187190122 0x1f3c2dd88329807 0x300c600cc01180b))) (q (q (w 0x301e1ab882a9807 0x2441e08be10955 0x202e4058bfc9813 0x4a5fec44f0fa5) (w 0x13743f040138e0e 0x1ca4227883c8e0f 0x2ff65fe87189817 0x30363948b630ec5)) (q (w 0x16dc3a68b630e31 0x303e34d8611181a 0x30463948441100d 0x304e3818b570ea5) (w 0x201a60ac1770669 0xb6445d4c0d981a 0x305e2db86fc85b3 0x2ee260cc5b70e61))))) (q (q (q (q (w 0x305c60c81771466 0x12ac24783c30782 0x306418a8bec9467 0xb562478a3305aa) (w 0xb54519c10f181d 0xb5451984a685ab 0x241c2c98ae885ab 0xb543b18a338122)) (q (w 0xd5c48342d58882 0x1b628c806c9773 0x2fb62c983171292 0x88c5f683191805) (w 0xb542c78441021e 0xb560488bb8821f 0x28cc2c985b3105a 0xc14519c58f0882))) (q (q (w 0x1cb2087c10f1807 0x156e23c847b0ab6 0x1104111806d1801 0x664519858f12ca) (w 0x7b2087cc03021e 0xf0c3854a3389ee 0x20dc2d988329803 0x303e0488a5c9807)) (q (w 0x305e2ca85891009 0x16cc4034c19889e 0x165460ec93d1837 0x2a5260fc10f0552) (w 0x144254ac68f0786 0xc140364c21840a 0x307c1118965062e 0x303c22b84e4983f)))) (q (q (q (w 0x305c3ff880109ba 0x30642c989490b2a 0x43e2c78c1f021e 0x30663a6858f0e91) (w 0x43c5904c1f821e 0x12ac538868e821f 0xc140874a718782 0x4bc3e3410f983e)) (q (w 0x16dc3944b218e62 0x163c3ea4c1f8e32 0x16cc2c787249847 0xc646114c258e52) (w 0x30a61e08a5a984f 0x30ae419882d0122 0x1f3c3e68beb1851 0x20e2615cc2b0b76))) (q (q (w 0x1624616c7d30b76 0x10fc6044c2f8b1e 0x20cc39f8803025a 0x2a2c6154c098b76) (w 0x1f3c3e283c1087e 0x88c5f685951812 0x164c6178c271846 0x203a5f6cc190b1e)) (q (w 0x20e2604c8330b72 0x1624611c83d0b66 0x16cc3924c278b1e 0x43e0878c249857) (w 0x17ac5248a510cdd 0x271e0bc89c6984b 0x29d4617c5b30f19 0x229645282269863)))))) (q (q (q (q (q (w 0xc042c782ff1861 0x2e9c3474c3397da 0x1c2c24784a7174f 0x30d62d9873f105a) (w 0x20c43878ba70de5 0x30742cc843f186a 0x2fb41818c270552 0x28142ca85930b1e)) (q (w 0xe2a087c10f1866 0x2e9e1a4838f0e5a 0x307602e80bd0271 0x2fb2613c43f1001) (w 0x2002087c10f060a 0x1f125f6c7230882 0xec2619c7190882 0xaa44bd42218442))) (q (q (w 0x25ee1878bcc8763 0x244a5e6c00d1849 0x12e4274491395ce 0x145e25d851689d3) (w 0x1f5213ac1a104e9 0x2b9c07e4bcd979a 0x2e9e3458ba681fb 0x296a612c3c30769)) (q (w 0x19c5274c358786 0xf5e1a283d6986f 0x243210bc217164d 0x3461b4c3989ba) (w 0x14cc4438a5a986f 0x30f61ab875a9877 0x1bf261fc3570f99 0x310e3858c418b76)))) (q (q (q (w 0x1c94622c5bb0e31 0x1bf42de8704988f 0x312e33a8a5a9893 0x2bae14e8aeb056d) (w 0x313618082ff15f1 0x313e18082ff14e9 0xb7a628c6c50fd5 0x40c15b4c5384aa)) (q (w 0x1f1621f87c498ab 0x1f5418082010a51 0x43c16f85931292 0x2b9c57e8b0098af) (w 0xccc62b810f05be 0x6dc147891498b3 0x316662c87d4851f 0xb7c12e88e31659))) (q (q (w 0x8541a042d985b2 0x68413082df043e 0x43c62c8c5705b2 0xd0621f880684c3) (w 0x20da130c58f04c1 0x16cc41e48e38b66 0x43e08782de965b 0x203262bc30504c1)) (q (w 0x1f3262cc7cd0b7a 0x30e63e987cf1872 0x16ec41986b71219 0x10fc57c4c399872) (w 0x1d243a64c5b8eee 0x245403e8bb88e93 0x16ec53a4bb9988e 0x16ec3e64c5d94f6))))) (q (q (q (q (w 0x2ee4630c82d18bf 0x2b0c3a48c5d10b6 0x315c08783170626 0xa3c62e4bb984c2) (w 0xc5c61c82370626 0x16ec3e7428f9886 0xb6c147810e9873 0x98462b8bb902f2)) (q (w 0xb6e6138834851f 0x1f125dcc5bb0fa5 0x7ae616843f03d6 0x1f4a147cc57051e) (w 0x163c14747c58f8a 0x309e12a8334851f 0xc5c5648c5718b9 0x9841478313021e))) (q (q (w 0x142a147c5950b1e 0x245428c807f1722 0x163c53e82d91292 0x9745468ae70626) (w 0x984147810f0446 0x7e4593410f8b26 0xa3e28988a284c3 0x1ba216cc1890a51)) (q (w 0x2f34513491585a6 0x71e0ef81c6944f 0x57e059815f015d 0x2b261128b9d0455) (w 0x16a25c8c8b5146d 0x195c43088910e0e 0x2e76255869b0d26 0x293a62bc2010b9d)))) (q (q (q (w 0x16cc3f24a4f8722 0x16cc4604c638fd2 0x2e4432a4c658d3a 0x914634c32b18cf) (w 0xb7c0878c6318d7 0x252462b4c639806 0x16cc1a04c6398c6 0x10fc1548595127a)) (q (w 0x17144c54c6398c6 0x318e2c78c6298db 0x10fc637c59506b5 0x163c63187d498e3) (w 0x2ec61868bb098c7 0x1f62639c5d10a1d 0x163c3f2859514e2 0x142a63ac7e109ba))) (q (q (w 0x31d263bc0d70ba2 0x1c7263ac10f150a 0x1ba416984dd14e2 0x1ba416987250b2a) (w 0xb4c1e08b9c94e3 0x43c2c78a710e42 0x20b2538cc7505be 0x2b025cec80d0b72)) (q (w 0xaa4538843f089e 0xbf40f7893e94e3 0x16540068a4e9583 0xb7c6358c7498f3) (w 0x1a44a4894c98d7 0x13745b040698b1e 0x163c1958b9d0ca6 0x253616f8c75048a))))))) (q (q (q (q (q (q (w 0x25345b0c58f18f1 0x41e08383e4929b 0x193415b886914a9 0x7bc593832b05ba) (w 0xbf418487fd061a 0x41c56582870b2a 0x31d41228c63129a 0x31ac21f8a7105be)) (q (w 0x163c2ca879e820f 0x5143cf43e5828e 0xf942c78acb0b2a 0x41e635843f020e) (w 0x41c2c78b611811 0x11e428385d287cb 0x11f4449855f0f3f 0x224e16989cf1196))) (q (q (w 0x26e242cc8590655 0xe1c04c83570d12 0x1ec42c888118ee 0x27240e38c091322) (w 0xadc2c78965034e 0x224c39182dd01fe 0xc3c18681ef164e 0xbf4184880105b6)) (q (w 0xf9434f82870b2a 0x43c3f18c6305be 0x71e083882b103a 0x51c1f2c58f1811) (w 0x1a7c0a283e48d13 0x41e08381c70d12 0x11e41ec847d09dd 0xf961c881c788f6)))) (q (q (q (w 0x13be3e085bd0fb5 0x137412283c1136d 0x3164440cc710d13 0x41c16f810f09de) (w 0xf040968be09127 0x126c53784a70e66 0xe442c6847908fa 0x2a143a785bb0fca)) (q (w 0x220416f494d8f82 0x26de23e898a9103 0x26dc23c8387181d 0x22043ad8c71048a) (w 0x318c0878893129a 0x1f92449c10705be 0xe1c2dd847b07e6 0x1f6c5428a6f14ba))) (q (q (w 0x1dcc3e082df0b7a 0x25364498107021e 0x6540cb858f18b9 0x31c44db4a558326) (w 0x203441683f308ee 0x1f3434685bd0b76 0x91444981071102 0x1f92440c2df129a)) (q (w 0x224e3e085bb0b1e 0x43c16f81070d12 0x19343038b728d13 0x1a243ad894d8656) (w 0x41c4498245024e 0x31c4440810f05be 0x23742b24689820e 0x163c41948818d1e))))) (q (q (q (q (w 0x1a244dbc7cf0b76 0x6dc58e4107820e 0x127c3cd8ba48d13 0x6dc2618bb094e3) (w 0x25240ff8b1d0a1a 0x7fe0ff82fd0512 0x14cc2968237051d 0xf0425586951236)) (q (w 0x132a144cc5909ba 0x187c35281b3139a 0x16a42ec85e105a2 0x2184421884510e6) (w 0x137434786931096 0x129c23e8a468367 0x3e407a81b2851f 0x31bc147805307ca))) (q (q (w 0x20b20d9c2230552 0xa3e3e685bb0b1e 0x224c1448c190366 0xa261018b688367) (w 0x43c0ff8c710365 0x6ce034810718c6 0xf96100828705f9 0x17660c5818905f9)) (q (w 0x115c4dc461f94aa 0x115e1e0835709ca 0x10fc2c786959292 0x210e26e83e506b6) (w 0x165442183e5051d 0x187e0d981070c3e 0x115a421cbd70fb5 0x13742ca88b1087e)))) (q (q (q (w 0xada22bc18d0d1a 0x130c00881b71512 0x8042868309061a 0x33c06a858f1292) (w 0x165434a835a8d1b 0xa3c63884dd0b1e 0x6cc30f84570d1a 0x11da0d9c10718c6)) (q (w 0x16f4407428f8936 0x7fc4db44578f9e 0x26dc1f2869e83ff 0x6cc0838c6303fe) (w 0x1a4346869e83ff 0x41c63181ff136e 0x270c41c40698366 0x41e2de85b90fa6))) (q (q (w 0x91438684050f49 0xf0445c8237049a 0x204c1c8847908fa 0x20e2083c7e7020e) (w 0x6ce40985b90b1e 0xe542f08a291395 0x22d40458357093e 0x6c4326865511fa)) (q (w 0x91456088590656 0x20bc3fa87870f4a 0x118435080b7100a 0xa1c1f282fd03de) (w 0x1f9c08381b30d42 0x6c60348835021e 0xe1c24f88ff0729 0x11dc23d847d03ff)))))) (q (q (q (q (q (w 0x6cc0d88c2d07e6 0x20d440281070d42 0x16540878069105e 0x6c603481b2820f) (w 0x6c40a281470d41 0x30b2083c10700d2 0x1a603481070b1e 0x2baa083c4810cc5)) (q (w 0x62c17e41b18542 0x20b20c5c3e50402 0x8544ac41b386ae 0x148c1c9461f80da) (w 0xe4a346c5190a16 0x142c34683a7874e 0x9640db822e8d1b 0x2a5c0f082b68d2b))) (q (q (w 0x1c7c11b80ff05ba 0x12143d2c9cf1316 0xa1c184873f14ea 0x8140c4843f061e) (w 0x1f941868959127a 0xaa44a48bf70bd6 0x1a4087858f0b72 0xa1c3d285ea908b)) (q (w 0x3fc38f47a597f2 0x106c46580db05a6 0x257c500855f142a 0x202c21f87a508fa) (w 0x165414383090ff2 0xc3428c82050ef6 0x25245fc85eb12b2 0x43c422858f0fb6)))) (q (q (q (w 0x293c0c5477b80d2 0x8045b447a587ca 0x174456748458316 0x262c11b8ae71397) (w 0x2ae450a498b88fa 0x291e23b89cd92be 0x28744e481e3056d 0x141c618819d069e)) (q (w 0xfb417e81b1042a 0x29242ec828701a6 0x1a2c3ea847708f2 0x273c39249c99292) (w 0x109c6068a870b66 0xc82527c0e501fe 0x85406d81b102c6 0x303206dc28705fa))) (q (q (w 0x184446e8a4f1742 0x3fc253869b0d1e 0x176406d80ff1586 0xb7c3ea866f0b2a) (w 0x1a43bd89c908fa 0x16cc0d940db821e 0x201a07fc42315d2 0x21ac07f41639742)) (q (w 0xf642ca8163087e 0x1a44e4847d01b6 0x1dec3ea88450ef6 0x2a1c54c40db9292) (w 0x129c4c5868f14de 0x8dc56040ff88fa 0x2b443fe80911396 0x1a0407f843f150a))))) (q (q (q (q (w 0xe1c4ac85950cde 0x1dec087847708f6 0xb7c03480db1292 0x36c4e6806881ff) (w 0x11bc45541b181fe 0x1dec03480ff0362 0x1a430f80db1292 0x291a07fc0db1292)) (q (w 0x1e940f588931316 0x43c06d80ff0b2a 0xe1206dc77b00d2 0x30fa07fc4f91312) (w 0x36a0d8cae90b6e 0x123c39940db8b1e 0x51463241b38fd2 0x252406d894f0bd6))) (q (q (w 0xbe44ac45d98faa 0x176406d80691292 0x14644a7868c8d03 0x1a42ec894901b6) (w 0x2ae409e831e8d1b 0x142c2b584710312 0x14644ac861f129e 0x25242ec86810d1a)) (q (w 0x36e06d8069021e 0x36a2b5c091157d 0x245438940db8b1e 0x78c13045d98eba) (w 0x2ea2130c233046a 0x14e2340c4bf0342 0xd82260c4c10986 0x914463468d86ee)))) (q (q (q (w 0xfc44b8477b9122 0x2116472822a8f4b 0x31a435c39108e9 0x13fc1c240c78762) (w 0x224e0d7889a8763 0x20aa465c55f1195 0xb62449c7b91126 0x1ea0c6c18d032a)) (q (w 0x65605680b30436 0x38a10dc8930f41 0xb6608e81230546 0x23123d0c2f90a19) (w 0x1be0aa806f00e2 0x1eaa038c9410f55 0x1d3c53787e11666 0x224e041870e82ab))) (q (q (w 0x214462ca950951 0x22fc36b49418786 0x3ac43b498b8786 0x27361728c269393) (w 0x8ca523c23715cd 0x234c0b54a4f84be 0x2a561e0875c94ab 0x20fa54cc19b063d)) (q (w 0x27843ad46bb8d76 0x2b2e0d788fa907f 0x29ea4f4c3c313d1 0x492567c26304d2) (w 0x6bc3dc4ad185d6 0x11b44c54aeb9056 0x234c5aa4b1d93d2 0x2d8627b853891a7)))))))))) (w 0x2c625b4c84f1689 0xb19805a 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,810742502202146832),(16,117660227911766),(42,122406174417886809864421391),(52,1117024664419754118),(54,9335137993064527020204),(55,3166841946425942713700011475028380114854559761),(56,9150449851754151936057),(60,544755278406032920444406988938),(63,139104395854000),(78,1288059732078215175),(79,9335151500566752788566),(84,157784281112601),(96,68623707732133950399835851584589807650),(99,963870386016411671),(100,1139547611097038878),(107,120960977551507),(109,1117019163707097209),(111,75263159357832243644145800),(126,1085489020795486384),(127,4888595568657767060404891605606545),(131,123314123368391716492607554),(135,16644579511),(148,123615100178952994481725446),(156,1825580289944514897476308764278790),(159,707150362641645626),(160,120960977182859),(165,119857237680263),(169,3166841946426044148032764345832170247262806042),(170,69520318997255801788555286),(175,7674638254518985408648),(177,138554707198038),(190,292764214429433881),(194,23757471843),(195,91819019944070),(196,94018043199622),(197,6899906538516784431238),(198,1135039057291722886),(200,122105197422654854925770786),(201,92918531571846),(202,515044717463179285298995609736),(203,99515601338502),(207,8855301946026721869968),(210,16645005533),(213,13208413748962376736809),(216,1135033562417520711),(217,1135012669683376192),(218,10847144907794660253702),(221,1040428282691272873),(226,1035927981531660455),(227,8080583716077814079510),(228,1035927981128999046),(229,1035927981531652230),(232,1188999232510689289),(245,1117025762857664601),(248,1292559484488859662),(250,2434136767347830231678982132613144),(251,1342104577746755594),(255,914292853676146775),(259,837765199746654346),(263,1116992773347090489),(267,1067478468093370536),(269,6288141257870824840332470433357874),(270,869296444452053046),(272,130302598029450),(278,6494042137350382952583),(304,68915671633582329186009230),(311,8855301948225745174700),(314,9187564032779745624237),(316,1085492868750647441),(317,11437499272096421175318),(319,11289920815357093109778),(324,124259512213643),(326,1089971177462849682),(327,1139531116342124698),(331,102816284008602),(333,8892294512816187121750),(335,116560246309013),(362,3800425643783286415385),(364,534854175943384603354314457224),(365,1117024663345430617),(367,1425454),(372,1121502421899804825),(378,1139543209292456105),(402,9187577559522083152025),(403,2398328957552807952398),(416,1135024762164027481),(419,139104932995265),(425,5839069206),(429,14362820694),(430,12027736550504451858438),(452,13097638680886774136866),(453,8929215044004330766538),(454,1486237360156401674),(458,1504264404861640778),(464,102266796220470),(467,121510666264714),(469,125359158403281),(470,435806883542358030672054009992),(471,132506721067057),(472,5030631862445675805811126671048840),(490,16107839632),(491,14295900304),(493,626472924403067048164639596744),(496,12953542686),(497,391857152744218649),(498,842273747377537171),(499,12470512453668838203410),(507,995415378779332754),(511,2515266406971510302438390361505820),(514,96768768483467),(522,1585406173229523024),(552,1085497268072161425),(553,1121521666105204940),(554,1026940026482163865),(555,131956026589296),(556,23689961520),(557,13577821513895402668107),(558,16443654365),(579,15053106169082238533698),(584,2515266406971510306941989988876316),(588,1026942225773822109),(590,1139536064882999453),(591,23623245916),(594,2535600817311252396811032652480546),(598,4464634533977390506009),(600,4316799350066922192914),(602,1859799),(606,297140974714950986839901093940),(608,16175112400),(610,24763891792),(619,109413622153383),(620,8560329705973257461929),(623,3394592766715301666838),(624,2454431560583041301546289728946210),(625,1288077325875011598),(626,62129655578712),(627,13282160193960348811304),(628,297137347494716228791800496162),(629,2434166482744992868098160277864488),(630,136905372786861),(631,119859653853248),(638,1117024664621465800),(639,1117024664621465768),(640,1080992019110232232),(641,1117020816129196200),(651,37480722217142522764345388),(657,9335169527061703000269),(659,9150404801458388541468),(660,1135039062660710570),(663,13577348635934797389872),(673,13208395741161340067878),(676,13208386727914704101446),(685,76171292834325781498192026),(689,13872496542212319518776),(690,1540287703315832914),(693,138550947733519),(694,13724936101522781667380),(698,62128581517360),(702,1117027414004367540),(703,11409399907),(704,1135043461982617780),(717,64684246671374755394920582),(718,1020120928945452853645913292880),(735,1837536825339232314),(743,138554573078698),(746,14351864145614343323654),(747,1135028616293875868),(748,594257162502703872842423197726),(749,14315123789751604543522),(750,2312442300355490579888528234397714),(751,14942159955973048975366),(752,15089733908562725388294),(753,15089887040847405711394),(754,3449143),(755,3023169),(756,28790456400),(757,16913416410),(758,20334518328),(760,32156760615971851260916438935582164601886300315662),(761,3481873),(762,3514641),(763,2271889873848535090615370251567138),(764,282270278373146871828672757766),(765,3449113),(766,3514649),(767,3547417),(768,1292558934397468686),(769,3416349),(770,9335137993066674520209),(771,3383583),(775,3514655),(776,3547423),(777,14794739135668052885538),(778,1783493629810786362),(779,1801508028320268346),(780,1819522426829750330),(781,1589797059895279630),(782,13577821562824274280528),(783,1139543212044009646),(785,3186987),(787,1288059732078305294),(788,1135043460169924701),(790,3481903),(792,34155991687194967395319822),(793,3186995),(796,3055923),(797,1589801458478759958),(798,102816082411559),(799,20871389240),(802,3547447),(803,1734183115005848895502),(804,13872496542762075086873),(805,80273610948638),(811,3547457),(812,3187043),(813,2028448957264014187361744988487686),(814,3187015),(815,14647165200672710262850),(816,14942313105852063088706),(817,15052993570294320398402),(818,3252579),(819,3187019),(821,3318091),(823,120410617634955),(826,3481935),(827,3514703),(829,3318099),(831,11437373169657520209951),(832,15369453742),(834,3514711),(836,8338770595064094990475),(837,132506319544525),(838,128108541304966),(842,1085468127255675049),(843,1026919683100868776),(844,3285347),(846,1089951383434608754),(847,1080944184179867760),(848,1116972981198831736),(851,120960977158219),(852,2941263),(853,31435871654542306642878486),(857,133053122240658),(859,9150675058121249792105),(860,13614057440757258764296),(861,1837536825003573292),(862,1445717610041311280),(865,8929066404872709161106),(866,188022327369750),(869,73148756757709544305672338),(870,3209985700644520189978),(871,1819518576525467666),(873,4464634531228745654297),(875,157232243359761),(876,360328654200455182),(877,4169450606598088638534),(880,333304857412976654),(881,50033617788953),(882,508966136890007600),(883,1445722007819452472),(884,36574175471422335386845231),(885,72846488431799447537066040),(886,3416445),(887,13208332681419566800943),(888,1139544312226996437),(889,12987642871347533709399),(891,508947441903681553),(892,2515301071408230481915288220090426),(899,8486367031562886520896),(906,1288059732078313497),(911,133055537938456),(918,1135039062661112010),(931,120410079993883),(932,16241868830),(940,981870484633411611),(946,1540278906819895321),(947,1085481872358973600),(949,819735405792378934),(951,837749804301860922),(953,864771402066083904),(955,963869287847886934),(957,4169256925423617753102),(958,3247018815222519644185),(960,29058670648),(962,76473745632148873740386504),(964,6774572422831445352316657853841474),(966,1135006073687965820),(968,8412701696994047139994),(969,1139543212178481356),(972,544999332760977464),(973,123616834470152191827386402),(974,139104396050513),(975,9335151500567088816282),(976,129757540212891),(978,990912328974688403),(979,1085497268072095913),(994,1117010367815032890),(1002,16913416378),(1029,981883686357368922),(1036,1035926881885814886),(1044,102816149790886),(1055,108207346902780901425987614),(1056,183626025746502),(1057,981890282352779328),(1058,1950084479993561102),(1059,1094477525197996179),(1060,11142049619144025038865),(1061,3383655),(1062,1445712111812001830),(1063,2629919),(1064,176473696845846),(1065,299601136580997818180438376462),(1066,1616818657659502606),(1067,1117019161626460249),(1068,292760367212609574),(1069,133055269781590),(1070,2941215),(1071,157784281120816),(1072,3449209),(1073,193522167373904),(1074,4464634540573453647920),(1075,508966138500694086),(1076,3383599),(1077,120960977617035),(1078,544999333566283856),(1079,4464621029225822355481),(1080,544999332492476472),(1081,13872496542763753201752),(1082,2892063),(1083,508957338582114326),(1084,1896081971361808440),(1085,1585399575824695388),(1086,129757540466892),(1087,131951059673118),(1088,1589827299216908370),(1089,3481959),(1090,1026940026280878283),(1091,3023183),(1092,102816082608270),(1093,11142297321521979711530),(1094,1139547611097333961),(1095,71635164107590728847581198),(1096,1441214007528063023),(1097,1134986279256317967),(1098,788222853254332551),(1099,15200662114419358572592),(1100,1094477525801844870),(1101,11437526296992653131814),(1102,34156139369264188121284678),(1103,36574175493949131160223792),(1104,126457864577158),(1105,129754184671371),(1106,1771099123350428139534),(1107,27649384504),(1108,139104396050640),(1109,139104396001482),(1110,292760366138703886),(1111,86319984803898),(1112,963850593868234838),(1113,55314591967526261657600136),(1114,3514721),(1115,2892097),(1116,50582904119344),(1117,1085473625417785504),(1118,2744623),(1119,19260997712),(1120,1134987379708313724),(1121,16913219770),(1122,414375151149391886),(1123,1445681871819423758),(1124,3383607),(1125,1103448435065364536),(1126,11843201539279130247199),(1127,2398324453952576495638),(1128,1292563332980850710),(1129,2066283060076048801814),(1130,16980418780),(1131,3449175),(1132,2810143),(1133,3247018808627060531226),(1134,3383639),(1135,134706483789994),(1136,1292563883072307222),(1137,138554572169328),(1138,3547439),(1139,1825580289944514910987658006249487),(1140,2810191),(1141,9150548936445525671993),(1142,1139536064883155144),(1143,1117010367546597430),(1144,1035929631336022183),(1145,7896075755588321493038),(1146,14315123807345938333762),(1147,129755929600175),(1148,133606502359210),(1149,292760367212576782),(1150,3383631),(1151,2892111),(1152,2744607),(1153,62129387044912),(1154,9187528005075795230806),(1155,3247018808625449869326),(1156,197369921093702),(1157,2398328957551734079502),(1158,508963938403483665),(1159,842269899086766219),(1160,1771099121151404851214),(1161,9150670557827942449320),(1162,36574175471422335386771481),(1163,1035930179346415643),(1164,1896143544348737592),(1165,3481969),(1166,76169411027715291604025498),(1167,1654957),(1168,1441187618644942865),(1169,2040035),(1170,8486484158686758821927),(1171,68916704763853643288092822),(1172,7651246166),(1173,16624574905800796888285198),(1174,842269348726972551),(1175,792729753094414482),(1176,102816284008475),(1177,1693419988129865753),(1178,16710942806),(1179,16711041110),(1180,136355750281302),(1181,8053997654),(1182,7651115062),(1183,292760367212609550),(1184,50582501318673),(1185,139103389311181),(1186,2066283061724846432270),(1187,13208332681418425950255),(1188,16242229475),(1189,1103514963975757970),(1190,292760367212519450),(1191,15167873163),(1192,15167996013),(1193,15167496235),(1194,1085497266260017296),(1195,15167774859),(1196,139104396001450),(1197,102816149790862),(1198,202864257859632),(1199,139104597450972),(1200,864757652734271518),(1201,16710811702),(1202,1859767),(1203,391857152744415257),(1204,9335079442422691348680),(1205,986406529451647123),(1206,292764765796057110),(1207,1121521666105114777),(1208,990912328639144083),(1209,139104060407989),(1210,11745468558),(1211,1085497268072218825),(1212,1292624905967648790),(1213,139099496489018),(1214,3449191),(1215,74962293209726508034818217),(1216,86446313656174570914635807),(1217,1049464071731683532),(1218,1094477526070542490),(1219,139104060383445),(1220,954875282531164297),(1221,50579615465489),(1222,193521630511121),(1223,62129655578716),(1224,139102919434394),(1225,193520221216793),(1226,12462851243135096229352136712359469079),(1227,1292581477406097430),(1228,3247018815222519644182),(1229,120410617782426),(1230,1288077324264357913),(1231,2066283061724846407694),(1232,117570471175457090184601610),(1233,508957341333929998),(1234,23019061328),(1235,396364601333694486),(1236,500916249596007452038377671161135122415682),(1237,19260964944),(1238,396360749754302478),(1239,48380592209937),(1240,1288061931101593622),(1241,391851652568793113),(1242,68916704768357243251392650),(1243,131953879081072),(1244,48383880937542),(1245,116009685147786),(1246,396360749754302486),(1247,202317723697256),(1248,247605539200120032794440384522),(1249,1094477526070411403),(1250,23623311433),(1251,869295894494912657),(1252,4169378522063800885273),(1253,9335137994166387826864),(1254,869290946692645017),(1255,66526628028441),(1256,1445681871819456526),(1257,16107307089),(1258,3247018814125625499673),(1259,4464621031976145272902),(1260,1288077325875011610),(1261,202317723697200),(1262,1139543212044271820),(1263,2515308503280075497729613917339700),(1264,13208413754460270772294),(1265,175929981149237),(1266,15167995979),(1267,50582904193038),(1268,50582501187601),(1269,117269494144196338226946082),(1270,102816485294234),(1271,819754099772031030),(1272,792729753027223687),(1273,1085463729074946190),(1274,120411087610010),(1275,1017933375103950986),(1276,120960976576587),(1277,48383880937486),(1278,132506721845421),(1279,4169432579004432842800),(1280,9335169527061367455956),(1281,129757540491469),(1282,106114214731921),(1283,21542666320),(1284,193522435817501),(1285,100957333674372041076719688),(1286,1049465169229701263),(1287,931039717331005828323848421448),(1288,132506990543021),(1289,1288079523287638030),(1290,136355885244596),(1291,9335169527061367455961),(1292,8892393618398818992328),(1293,132506990485703),(1294,132506990485680),(1295,1085495067505336465),(1296,9335079442422691332250),(1297,8929066404873044705419),(1298,114912589840528),(1299,9298249001916980838525),(1300,183624683593798),(1301,1012735900393173226457181380626),(1302,846853145309220565352855535686),(1303,1135012671227568284),(1304,98416425255046),(1305,75264524430413293931511944),(1306,12323911278598405324870),(1307,23623245912),(1308,139104395952245),(1309,1504258906229432337),(1310,50583440990264),(1311,23623073869),(1312,788210208669253766),(1313,72845455238512378637303944),(1314,8855274904080005603375),(1315,16175112241),(1316,120960977428619),(1317,11031603344631304355874),(1318,1445686270402904102),(1319,1085463728604979342),(1320,1089992620221554834),(1321,76473524235186243397812378),(1322,2066283055127776673814),(1323,15168282794),(1324,9664061455),(1325,1504258906229702670),(1326,62128313155598),(1327,26296165934664915787964430),(1328,12617969311018801094687),(1329,117653515919375),(1330,1080966175620202523),(1331,132506319167658),(1332,3209985700644520189966),(1333,183626025746446),(1334,100954161410866409458188302),(1335,105557411618831),(1336,58488323974431282003617515292730867741),(1337,8929021365024385925136),(1338,1089970077414260850),(1339,8412584591307564245127),(1340,68915892971992665942253714),(1341,837768498281513018),(1342,8412526042313250930856),(1343,98967590600734),(1344,864790096045736000),(1345,391848905400533017),(1346,105565397917760),(1347,1035945574924869696),(1348,101716571013289),(1349,22482190416),(1350,9335169526511208620205),(1351,139103389049005),(1352,139103388950701),(1353,138553096110173),(1354,16106790942),(1355,139104396050608),(1356,864793394580627612),(1357,124258371461295),(1358,68915893003521161801621674),(1359,111063225196653),(1360,1121502421899878560),(1361,788223404620783751),(1362,96768768532615),(1363,1085466478122491934),(1364,132506319184045),(1365,102265051635847),(1366,36574175493948579860906031),(1367,1085466478122246174),(1368,65289410570967669760229521),(1369,3247018815225808371782),(1370,16242130974),(1371,14631256094),(1372,139104395952309),(1373,990912328639144093),(1374,31133049948863736691679246),(1375,16912957470),(1376,56523849801464234482458638),(1377,136353804386393),(1378,117657945710681),(1379,83571004612638),(1380,11142698173774585741350),(1381,3800322043399738089486),(1382,1089954680358510679),(1383,8892168412026620747834),(1384,75263602025646816876462216),(1385,15503081502),(1386,128104850071694),(1387,1135022565288525917),(1388,131953609809974),(1389,120406858768467),(1390,138548129792081),(1391,13208337187767973240879),(1392,96768768458791),(1393,27381350499),(1394,1876186),(1395,16175112368),(1396,1135033558256771143),(1397,8855473083357954695207),(1398,8412670170694258139277),(1399,792729752087707787),(1400,96768768712870),(1401,9298276032309361516649),(1402,564555066033151200969620537478),(1403,8412584591307564245134),(1404,1116991675178483832),(1405,9298249001915302977622),(1406,842273747444818089),(1407,842269899086946439),(1408,8412584595155787833512),(1409,1117025214175502509),(1410,124806650757288),(1411,8412557571359201657000),(1412,1089950282312196177),(1413,990912328102273181),(1414,6789226075724801294471),(1415,1085463728873414798),(1416,68915671624569631903293594),(1417,100059182391311),(1418,842270998262898835),(1419,16242204855),(1420,824254950485975175),(1421,122407429003676895716900930),(1422,50583642038289),(1423,13208413754460270772262),(1424,8043618171433854951451),(1425,15503171614),(1426,1040437629345456297),(1427,1026919682631098536),(1428,8080516174183870578843),(1429,792729753094529159),(1430,138555109081203),(1431,963870386016215063),(1432,963872585039691799),(1433,31131869213123432016953358),(1434,2951812344557387202574),(1435,9150620988537844391975),(1436,1094476967924981783),(1437,1504242962169978911),(1438,12322888959833321889823),(1439,11437373169657520111647),(1440,10588822941716789379103),(1441,931039112868091513011654033446),(1442,175929444278319),(1443,129757070598314),(1444,175926222970905),(1445,132506319282349),(1446,968367938397724810),(1447,216198623187427350),(1448,2398328957001978265617),(1449,1139543210836107409),(1450,157233317142550),(1451,1288055334031802385),(1452,963817602411536399),(1453,15168258091),(1454,14942425704639981224002),(1455,175929981149209),(1456,1121528814205796521),(1457,1288077325338140697),(1458,91284893901607603404111910),(1459,7896017208799139078230),(1460,157787502420015),(1461,824254950418817166),(1462,91281795051286094688944175),(1463,183632065863694),(1464,8966144560948567441608),(1466,8892294512816187367510),(1467,132505849667754),(1468,75263602025642968384438408),(1469,75263602025642968384438417),(1470,64684652625860011387723862),(1471,19261169756),(1472,8966081495708430155833),(1473,1085495067035623600),(1474,68916815340722098231640220),(1475,136126905203972540194504757103782497804303),(1476,16308289622),(1477,1139543212379472041),(1478,8892357563211104788625),(1479,35737282363409),(1480,28790628440),(1481,139104395591761),(1482,139104395796656),(1483,1657386792527601711),(1484,129757070311563),(1485,909820593016225926),(1487,508957339790278703),(1488,133055269281878),(1489,61151628041330302333686105106980913162),(1490,15052993575241854238749),(1491,9298249008518950207693),(1493,8043744286519219970071),(1494,1360181098864492558),(1495,4612231005115496538168),(1496,1139536062601035915),(1497,1825580289944846965891783660290054),(1498,15369371760),(1499,1089956880120168541),(1500,136351925076083),(1501,138554572750960),(1502,6863008500583537827867),(1503,6493974569610130817039),(1504,55616823422429918951276689),(1505,16912179230),(1506,138554573013104),(1507,564566249851307184059699069068),(1508,7896048731247281938518),(1509,74960116241692341310070841),(1510,138554707198091),(1511,1080962878159519856),(1512,122406174417886808991981574),(1513,864759302471499804),(1514,124259512311947),(1516,105565599457344),(1517,105565599539264),(1518,1026919682966642856),(1519,1049464069583937707),(1521,1288061931101593614),(1522,139103456207016),(1523,409871548636438542),(1524,1085473625417654417),(1525,102258474082319),(1526,1080981568514555993),(1527,16913416251),(1528,126458467950694),(1529,963849490866233359),(1530,986399930166952070),(1531,16241868891),(1532,16242131130),(1533,119859251167286),(1534,1116994972370542650),(1535,19261169752),(1536,133050571571281),(1537,138554707411056),(1538,133057014612080),(1539,1080990361923018823),(1541,1135043455740772441),(1543,508955141370929183),(1544,1135024764043100249),(1545,10552501459652729757722),(1546,869295894964707473),(1547,12281905238),(1549,138552827338838),(1550,1825580289944846965891783660331014),(1551,138550948593688),(1552,124258371461259),(1553,138555110080632),(1554,183623408033806),(1556,1504264404861640718),(1557,133051108532248),(1558,136355683713144),(1559,1135006073687965811),(1561,963872585039945786),(1562,1504258906229186574),(1563,73148092724462484783751307),(1564,131953878524016),(1565,34155991790799201516257294),(1566,126449676247070),(1568,102264246001680),(1569,133053390389264),(1570,102264782872600),(1571,133053390454808),(1572,119859250855952),(1573,1914086472320417806),(1574,1116998823010697336),(1575,1089977225246474354),(1576,188030850195478),(1577,106114751733806),(1578,6789226075724599992455),(1579,1135039062660833455),(1580,126458468450406),(1581,9150548929847785488473),(1582,1089973376486047912),(1583,126456320385126),(1584,133056343523430),(1587,21542871128),(1588,62128313081904),(1590,563014280757649456),(1593,139103053627562)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570229,get4 s2570229 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570229 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2a5b9c1e314e9 0x24aa063cb2f018e 0x23642144b2f835e 0x2ea61ab8428973b) (w 0x2f5e01880270709 0x8c25f0c02f0391 0x1ffa506c22f141a 0x2cce3a987af1666)) (q (w 0x22b2604c08302dd 0x198a606c083049a 0x5b2224c449089a 0x4b4226c32b109e) (w 0x309e0bd80aa9833 0xeda618c0910ebd 0x12042544c3f8122 0xf2c0514c63877a))) (q (q (w 0x31961e088328147 0x12aa635c90114d5 0x50c5884c6f9802 0x31c6247849e9623) (w 0x5ba5b9c21316e5 0x2ffc5aa41f183e2 0x102405c865a97ff 0x8c02e85e08813)) (q (w 0x5b41148227017a 0x244303886916aa 0x28462928a108cb7 0xcaa274c1d709d1) (w 0x2e40b54c758cae 0x20b205cc0e70222 0xb8453a40e78b0a 0x2f0453a4c7785ca)))) (q (q (q (w 0x31e609a85f89783 0x31ee3ea8abb0bd5 0x2bba63ec2c50f75 0x45c05a4aef801a) (w 0x24f208bc07702ce 0x31fe4ce816781d6 0xe41ca81c31059 0x1c9422a803d1006)) (q (w 0xd4430888fd18fe 0x26e434d868f01ca 0x1f416f84ab137a 0x1c2c52e8c0f0782) (w 0x1d7c4af88330dee 0x4f41c381270d3a 0x10e44108969051e 0x31ec20b8349068a))) (q (q (w 0xc3c5fc4417881a 0x103463d841718ff 0x1eec4c08a60882f 0x184446e882d0b26) (w 0x26e434d868f06ae 0x1e4c41983c10956 0x10e44108bf9071e 0x200c3af830f070e)) (q (w 0x1e8c60788329303 0xe1c17e82010a72 0x320428382fc9903 0xe3c06c834f06fe) (w 0x1f542f583f908e6 0x1d7c21c898118f6 0x221620b8821110a 0x229a4c0c61102dd))))) (q (q (q (q (w 0x320e1698c818c0e 0x49c1c9842b08ed 0x32040b383a902d6 0x20e420f875f05a6) (w 0x285c1d484550e4a 0x1f921c9c8851042 0xe4e1c983a98632 0x114c187838f17f1)) (q (w 0xe4e44288210726 0x22141c9842b18f5 0x1f5458585ea8727 0x2216326832a88a7) (w 0x114a4a6c2451299 0xe2a229c393061e 0x114c5fc84750856 0x17aa1c9c4170726))) (q (q (w 0x5060a08bf9061e 0x2aac1b043938726 0xfa43ea8a210b22 0x105e5fc8821069e) (w 0x141c53a857b0ba5 0x1e8c119823504ae 0xdc04180910e16 0x1d7c34e86e10062)) (q (w 0x11d41a8831d027a 0x23b44358a21024e 0x20841a783e90faa 0x244370445397f2) (w 0x11d43d1875f070e 0x49c2f5886b9112 0x49c4354c858faa 0x21ac187814a90d7)))) (q (q (q (w 0x114c20b414b990a 0x52c5fc8475070e 0xd8401b803106a2 0x11b423c88108297) (w 0x143c0f788a5024e 0x16fa20bc513070e 0x89c0b6846d05e6 0x1afc47286110cb6)) (q (w 0x1fcc20b85310d92 0xeda20bc3b50f06 0x114e1e084ab11fe 0x16fe2b6863904fd) (w 0x21f453a8b8b1291 0x1fc1e68309061a 0x91438588330a32 0x2fe42f582370486))) (q (q (w 0x21ae187873e8c73 0xeec47fc4a9090a 0x182c2f28b3e990b 0x21261238848990f) (w 0x123c3ea83070e7d 0x12f2644c83b0b92 0x178c1088c890b3e 0x207c33187830522)) (q (w 0x11da25ec1d30fe6 0x6dc644c6b301b2 0xc2c17e822f14ea 0x2c52645c1430402) (w 0x1f44444b15850e 0x323e4b2850c991b 0x2222648c94913ed 0x36c3f34c93805a)))))) (q (q (q (q (q (w 0x221e44383b4992b 0x5c2462c3c31189 0x4bc5e94c97973a 0x3243b0412f826e) (w 0x2f4e1848776826f 0x24044ec4c9986b6 0x11dc1c381270766 0x2c57a4c9b88ea)) (q (w 0x7ec4f94af5801e 0xb8c59349f395ea 0x83c03842e385d6 0x327644482de80e3) (w 0x327e1da89010dad 0x1b62650c41112bd 0x11d45108387024e 0x10a44fc83b89947))) (q (q (w 0x182c30688d70cea 0xf6a652c4e301f6 0xcc2cd43db8a32 0x161c0f681250246) (w 0x162413482eb0092 0xfb420e459b89ee 0x21f2653c2a5032e 0x12a243ec50b074a)) (q (w 0x26840b54ca988fa 0x2fc44184cab810e 0x32b6018888897e3 0x13fa035c06b074d) (w 0x2d9c11743a783ce 0xa74004800d012e 0x5b4093835b05fa 0xcac32686070ea6)))) (q (q (q (w 0xcd227fc07d0fb2 0x2a76100825d153a 0x23aa5b3c58f1701 0x8ba657c5930b0a) (w 0x1dda29bc53709a6 0x8bc0dd84d313fa 0x22ca269c20116ea 0x201a459c0430206)) (q (w 0xc3c3fc89fd8b6a 0x120c2534cb18286 0x32c6658835a9967 0x2f2242fc85f02d9) (w 0x2945e34bc98616 0x394640816e814b 0x1f64092811d0572 0x1f43a980210606))) (q (q (w 0x5b423387f8978f 0x225c23e86071616 0x9e44008245173e 0x2d43cb88050776) (w 0x19c15c82eb03c6 0x64c09180730126 0xc0c3ec87fd021a 0x38403e87530042)) (q (w 0x5cc0248bc701ba 0x2d41c28aec9617 0x3cc2338bb295db 0x89c3038b5502da) (w 0x91444b8869173e 0x2bb41dd82791002 0xbac0f181e9100a 0xc43cb81230572))))) (q (q (q (q (w 0x2c2c00a8095005a 0x1fac3ba8bc701c2 0x53417687af0ffa 0xc0c3ec804902e6) (w 0x225e03e87530042 0x1934203865b0cc5 0x2014475832d0b4e 0x200414d811712de)) (q (w 0xefc1e083bd08fa 0x1b7c25584a70776 0x1dd43fd8c750d36 0x66c0b987fd0fd6) (w 0x32c401083030fb2 0x38422f41178872 0x117e0f4837f0236 0x7b408c80a50a7d))) (q (q (w 0x466024817308be 0x200408c82eb1465 0x1e5c08b8237048a 0x1ff404a802d005e) (w 0x8418187d90092 0xf3405a41199962 0x38413c43cd80ee 0x1b7a32dc173014a)) (q (w 0x117c2d480e51302 0x23ac32d853f09b6 0x1ff41e6896f100a 0x84181804902e6) (w 0x225c21c807d1962 0x8040dd445f8ea6 0x31b418788068cb7 0x1ffc32d8797048a)))) (q (q (q (w 0x196e2d385a909ba 0x196c331c7810dbd 0x1dc4b7880511d6 0x8418187d90ffa) (w 0x117c40088970872 0x24c5a287968cb7 0x37434d81930cae 0x2d41dd80a50956)) (q (w 0x1ff422f88010cb6 0xc0c3ec804902e6 0x46421c8cb10042 0x1e5a052c753112e) (w 0x29411b8257022e 0x1f62052c753112e 0x8dc010830318d2 0x4665a287d8822f))) (q (q (w 0x6e401c811503d9 0xd3c0c9837d06ea 0xca21bec0e101ba 0xb7c1be81250572) (w 0x1a6c32b87fd0232 0xc0c3ec83bb0956 0x23ac194437d8042 0x195c1be845f92de)) (q (w 0x1cc03b84ab0d36 0x45c05980ab0776 0x1f6402481730ffa 0x45e05280210606) (w 0xdf63ec87fd08bd 0x3945aa826105bd 0xdf4092811d03ba 0x38434d86570c22))))))) (q (q (q (q (q (q (w 0x2cc1dd82790956 0x45c400829b079a 0x1240cd81730ffa 0x2943a980210606) (w 0x4e42f08106822f 0x12a400f80570186 0x5bc0b582af0562 0x195430388c9116a)) (q (w 0x111c1dd83290c9a 0x39440280b30896 0x47415c82eb03c6 0x1fac3ba87fb024a) (w 0x5cc0a682ed0f5e 0x8418187d90092 0x45c21c80a50ea6 0xd3c1ba80388187))) (q (q (w 0x2ac03980770326 0x5cc08a81e303ba 0x41e06e80e10092 0x2ac0f680771305) (w 0x19343038b54822b 0x95c3cb811903bb 0x3940868033022a 0x9e440081070246)) (q (w 0x8418181730ffa 0x10e405287530092 0x30c06e80e1022e 0xd3c01a8384820f) (w 0x1cc03b81230326 0x2cc05681e303ce 0x30c07080dd020e 0x1ff405281170872)))) (q (q (q (w 0x242a01ac04902e6 0xd45e440498122 0x80458740358042 0xbfc180877680e7) (w 0x8c45f0822e80ef 0x2b601781ca814b 0x1da061ca630f2d 0x63c13f40dd84ca)) (q (w 0x21a44648b65055a 0x38612288910c9a 0x38206ec0dd0669 0x3862ef86250c6e) (w 0x2ccc0b6812b1341 0x1ebc3f587750ea6 0x43612288fa820f 0x1e5c3d781af0fb2))) (q (q (w 0x201c24789c8822b 0x1d4c39b871d060a 0x45406e817702f2 0x30c3cb87af0042) (w 0x7641b9803a81bb 0x17d41e580a30c62 0x17bc12382290c5e 0x8a4317860f020e)) (q (w 0x2ccc07580f7035e 0x37438182470186 0x1d4c3d784c70f2e 0xc0c47d87d88077) (w 0x91c010803b0e6e 0x1ebc0d780dd0e06 0x2e8201dc0c30f2e 0xec061c7ff0b16))))) (q (q (q (q (w 0x374182880681bb 0x11f424f40dd8042 0x45606c828c820f 0x5b40938c891581) (w 0x23ac448864d0c0e 0x1d4c2dc85850ff2 0x1e5c06e87d9048a 0x1ffc2c588030042)) (q (w 0x1d4c3cb80910076 0x31d434d81068077 0x3743ec82450076 0xf2c254403b8f2e) (w 0x26340e880a281bb 0x17407589a10bde 0x304c5a888490ef6 0x1fac3ba875317e6))) (q (q (w 0x21a430382450f5e 0x22d432985f30c9a 0xec15c88910caa 0x2e8a051c7030f2e) (w 0x3dc02e81290cda 0x242c0b682271426 0x181c12287eb0eea 0x246c32688fd10d2)) (q (w 0x224432a88b50ca6 0xae43d787370122 0xd43a987970076 0x31c5aa40a38146) (w 0x193430387530146 0xec15c87971122 0x45e06388d28147 0x8405183050fb1)))) (q (q (q (w 0x4661708b7c8147 0x45e3d781170ea5 0x28c3ff858b02c5 0x5de3cb87af035e) (w 0x16920c7c0c70561 0x220c36a84cb094a 0x13740c786411192 0x58c2d9858b0ffe)) (q (w 0xae43d787750ff6 0xc0408c80a3100e 0xcc45508805039a 0xec197802100ee) (w 0x1374562889e831f 0x162c11e85150ffe 0xae43cb8163031e 0xc0408c80a3100e))) (q (q (w 0x1dc1988aa1100a 0x63e01d832f0042 0x1ebc0c781af0185 0x30e05188070f2e) (w 0x16405f801d01c1 0x1dec11282ad0562 0x16cc43488c902ee 0x1f6412288910c9a)) (q (w 0xae405188070186 0x1fac3ba87970076 0x7601082ed0f5e 0x12c401dc6630b49) (w 0x14ba02cc24b0492 0x246c02c84cb0afe 0x193432984dd1096 0x2fc10083291276)))))) (q (q (q (q (q (w 0xbb43ff82ad0562 0x200c2c58b670c7e 0x1f64010801d0f5e 0x28e491850c80b3) (w 0x222411881db1931 0x29aa061c0210402 0x14441c380c300fa 0x80405185211246)) (q (w 0x8447e88eb003a 0x14a2061c54102c6 0x32bc05240e19246 0x80407081990432) (w 0x23ac010801d0a56 0x8443cd86ba81c3 0x7d41b789bf0a66 0x122424683c10956))) (q (q (w 0xb143f587750ff6 0x3842e086bf0576 0xb0c02c80c30d1e 0x1a3c24f87d90f5e) (w 0x38639b80590186 0xd4381824d0655 0x1c74061864d01c2 0x1643ec87af0586)) (q (w 0x3863ec88a70187 0x1d4c0ed8c8d02d9 0x49c2dc87f91652 0xc241398777052e) (w 0x23241568201061a 0x743d780e10c0e 0x58c06180590042 0x1d4a02cc0590a82)))) (q (q (q (w 0x184403e87f91426 0x1abc1188b290e6e 0xa5c26588f30606 0x24ec2ac84af09ba) (w 0x162c18287ff0a52 0x88c29582ed0a82 0x16400e83010402 0x2c944a440c38042)) (q (w 0x80418280770a52 0x5b43a940e18602 0x16406180e082ef 0x166010801d0a56) (w 0xbb410088f3045d 0x69c010801d0446 0x1acc49840c380b2 0x181c3a984ff02da))) (q (q (w 0x1f642c1832b0c9a 0x8dc444807d0186 0x69c0108201045e 0x1432070c01d00b2) (w 0x22d4083418f8ba2 0x38447583290caa 0x5da083c0c30fb2 0x13fc3594177824e)) (q (w 0x8bc11b88890186 0x1640d380210402 0x5de0bb8297003a 0x1640d3888900fa) (w 0x23ac194864d0c0e 0x7406187d901c2 0x174c40341d18042 0x14bc2d285130b86))))) (q (q (q (q (w 0x162c3ff855109ba 0x8bc11b810703a2 0x201402c81a70402 0x194c48d865110c2) (w 0x1f6407088eb0652 0x41e010801d0186 0x14bc3ff858b02ed 0x246c083850d0a26)) (q (w 0xca432686530c0e 0x8dc070880511d6 0x804444822f00fa 0x1640d380c30fb2) (w 0x256200ec021003a 0x7542fb40598402 0x200402c80208187 0x23ac01d40e1803a))) (q (q (w 0x58a083c5990fb2 0xc240b140e181c2 0x84070894909a6 0x282a070c01d1002) (w 0xdbc27386b10cba 0x10541c385a70b4a 0x218445a880511d6 0x194432a858511fa)) (q (w 0x1f641dd832b0c9a 0x2e2c3d388a9046e 0xc343bb81cd09e2 0x143c4a484c70612) (w 0x7440085190042 0x8dc26d886482ef 0x1c0a0e8c53d0a72 0x7563ec8269171e)))) (q (q (q (w 0x2e2a0eccbd30041 0x3843cb81d903aa 0x7bc4a4801d1002 0xc14010817703fa) (w 0x49c60941778042 0x5de0bb816283ab 0x1c720fac9190ca1 0x123c39b80351692)) (q (w 0xc0c39b424b8f5e 0xf3c2088a2084c3 0xbe45c7870304f2 0x844af83050fb2) (w 0x7440087970ffa 0x2504381429b83de 0xa6c23e849304f2 0x256428c850b070e))) (q (q (w 0x1ff42dc81630ff2 0x1e5c401801d1002 0x762070c17701c2 0x1fc45481fd03ce) (w 0x74400816312b2 0x386070802102ee 0x4a20b1c3050041 0x3de0b6816f01ee)) (q (w 0x21ea04fc01d013d 0x22d404f847d0ba2 0x160c47583290caa 0x2dd40b187d901c2) (w 0x7440080210612 0x14ec0fa8328813f 0x15bc2e6880511d6 0xc245ba809f0abe)))))))) (q (q (q (q (q (q (q (w 0x38400e88010042 0x17c204fc1630fb2 0x271412184a91266 0x17cc45a8703010a) (w 0xeec13c88fd10c2 0x193432886530caa 0x1734194873703a2 0x1ff43f587fb061e)) (q (w 0x15cc40288eb0abe 0x7440087af0ade 0x58c3ec802101c2 0x27e0e6809f0f2e) (w 0x12a42c583bb12fd 0x16643fe847d0ba2 0xca432a88b512be 0x1f6400e880101c2))) (q (q (w 0x3842a0893b02c6 0x3843bb809f1702 0x66c0ec409f82c6 0x27e010830d013e) (w 0x12bc3458b710ab9 0xab426587f904e6 0x1934464884b0b6a 0x23ac3ff8329035e)) (q (w 0x1ebc27b84f109f2 0x27c40380e10ffa 0x1f6426d801d1002 0x61434c863482c7) (w 0xac426580bf04fe 0x299a05fc1af055a 0x12bc3bb8177842a 0x6bc05f84cb0522)))) (q (q (q (w 0x136c2a0858b0ffe 0xca4326884b1192 0x58c5b387d905da 0x7440080e10f5e) (w 0x49c23d41638042 0xfac4a0898b070e 0x1c0c3fe8b77069e 0x76604f89fc83a3)) (q (w 0x183c26580f715c5 0x8ac315862f12fa 0x7643fc81d103de 0x1d4c5f48bf3091e) (w 0x1fac3ba82cb0e3a 0x27c40380e10a82 0x13dc40284f909b6 0x13c43ff81af03d2))) (q (q (w 0x7663d7801d1002 0x123c4728bad03a1 0x1a940c284cb0d5e 0x15043f5877501ee) (w 0x136c04f880701c2 0x13c43ff81af09f2 0x1d4c3d7801d1002 0x15a405f41d197e6)) (q (w 0x21842f2897d0b4a 0x5e45618a08817f 0x16d40e887f883eb 0x2fc305869303ea) (w 0x150417687af03b2 0x136c04f880701c2 0x7a419a84f7100a 0x13c43ff82670042))))) (q (q (q (q (w 0xc0c39b801d1002 0x840b1807703a3 0x7661008a0c82c7 0xbb4479807709e2) (w 0x58c16f801d1002 0x171403741e98042 0x41c1b281ab0ace 0x180c2c1893b0a06)) (q (w 0x193c25781271096 0xa4428682970c9a 0x14d4517832b0e06 0x29411b825f16ea) (w 0x1fac3ba87fb0ffe 0x201c07085410f5e 0x136c00e8801013e 0xb7c10081e90fb2))) (q (q (w 0x845e4873702c6 0x8ba037c0e10b16 0x804037825903c2 0x2004010816305be) (w 0x1dc083406f803a 0x1ffc48284f1100a 0x136c00e88010042 0x1942083c06f0abe)) (q (w 0x1f644758329017e 0x3842a082ed0f5e 0x2014010809f100e 0x16041a2850303a2) (w 0xa9c26d809f0042 0x58e08384c700de 0x86448f83a504e9 0x13d42b88777069e)))) (q (q (q (w 0x20043fe816309ee 0x1bc15380e1003a 0xb7c5ba81d882c7 0x8400e880102c6) (w 0x41c263806f054e 0x49c36b875280df 0xcac3268607052e 0x845ba8285046e)) (q (w 0x1f6412f870301c2 0x41e00e880104ba 0x74400826700ed 0x2e2407040778042) (w 0xcac326886916da 0x41c3cb82370f5e 0x23ea03bc0770fb2 0x226c49d410797e6))) (q (q (w 0x6bc114862b0bca 0x1ebc070854114c6 0x92c254416384e6 0x27c403864d0d1e) (w 0x8ac4ca83b48357 0x21a447e816d02de 0xeec3a981ab0c0e 0x90c3818a630a7e)) (q (w 0x1fac3ba81630472 0x74400802105da 0x1ebc0d7807700de 0x6ae5f480c682c7) (w 0x1ebc15682b30572 0x9820e8c01d1002 0xeec0ecc4a9091e 0x74432188b50a7e)))))) (q (q (q (q (q (w 0x74400809f100e 0x7a603b806f0042 0x8ac030823b1381 0xa640428c250452) (w 0x1a4447e86ed0b92 0x1cdc24784a90d1e 0x239432282ad0606 0x1c0c17687750ff6)) (q (w 0x7620fac1af0776 0x1ddc0e681f50d36 0xeec29d85130a3a 0x58c3ec81e90a7e) (w 0x200404f880704e6 0x1dc0378021003a 0x41a0b1c7af035e 0x41e0d7809b0486))) (q (q (w 0xd438e82c3022d 0xc0c3ec81070e06 0xeec254848f0e6e 0x27c403869b0a7e) (w 0x1bc010801d1002 0xd63d781af00ee 0x3843ec8b670651 0x1d4a083c0350cae)) (q (w 0x20020e6c2ab16aa 0x4620d5c01d0356 0xac40d581170602 0x1ebc0d781d1039a) (w 0x2d6411541178042 0x1c0c0ea82fd03de 0x18443228107022e 0x6bc010803511ca)))) (q (q (q (w 0xe1c1da40358f5e 0x45e0b18034820f 0x38408b82850069 0xd60708b890042) (w 0x2a7417e813b0641 0x29c0cd88991162 0x162c20280a50372 0x14ec28e853f0ffa)) (q (w 0x1bc1008231045e 0x200403b80e1013e 0x8401a8797003a 0x8c45778096803b) (w 0x22642ac895680df 0xbc00e806f052e 0x384100822f0462 0x8401a879700ee))) (q (q (w 0x1f942dc87da803b 0xd60418c9e8043 0x151451685b50ad9 0x1b4433e84230802) (w 0x27e28c8a0080ef 0xf7c51a8a2b0cd9 0x23740608423067e 0x12ac34785bd11fa)) (q (w 0x146447b40c186ae 0xc241868bce81c3 0xbe42944117836e 0x20745838965052e) (w 0x323a08bc117036e 0x45e08b8215043e 0x8bc5448219179d 0x162408741198542))))) (q (q (q (q (w 0x23f44f28a6c821f 0x8d403e832b0c9a 0x2524414823705ee 0x163c2c985951002) (w 0x4ee08787e3022e 0x45c09d8119056d 0x18c34f41178402 0x46608b82351632)) (q (w 0xbfc3f188510655 0x25d44978af5046e 0x18c093875d103a 0x4640db81bf0d3e) (w 0x45c58a80e505fa 0x1f8c456875c8233 0x8bc03e823714f2 0x46414082b5046a))) (q (q (w 0x45c58a80e5103a 0xb143e041178402 0x138c3af41198fa6 0x69423b413b8f76) (w 0x244a0b1c5830aa6 0x8920d2c1990a4a 0x9640dd41ab848a 0x10a41fe83e6839b)) (q (w 0x126c04f41d1884e 0x7562f38b96813f 0x113206fc0df14e9 0x766048893f05e6) (w 0x7a633380530719 0x14c20fac24503b1 0x56408e421f910e 0x59a112c105008a)))) (q (q (q (w 0x113c49d4167883e 0x1c940b383c1137a 0x107c1f4834f044a 0x1464419851f1042) (w 0xffa0b3c393024e 0x31ec4c985c1073a 0xd9c30383d90d1e 0x1fcc4d9899d0efa)) (q (w 0x1b8c220814d103e 0x20844c8834e8477 0xfec1a984908497 0x207c3f985c10496) (w 0xe744088803029a 0x20cc03987a284c3 0x1f5460083c116aa 0x5bc4c9807d04c2))) (q (q (w 0x1a1c46e86110d1e 0x49c23b83d9084a 0x3b440884990476 0x200c22088210dc6) (w 0xb45218a7480e7 0x5cc01e811d060e 0x1d7c18580730e4a 0xeec60083c11066)) (q (w 0xfb451384130726 0x2aec3c8838f069e 0x20842f584990faa 0x7743d140739076) (w 0xae43f2892d0652 0x49418180e51376 0x7760b9803d023a 0x10f43d184bd1915))))))) (q (q (q (q (q (q (w 0xcac25582370486 0x195c376868f0652 0x1f9433c867111fa 0x27a40ba83b50916) (w 0x77438580790106 0x7763ea85eb1076 0x2b3407689a50849 0xf640ee823b8e4a)) (q (w 0x2f3440180730ebe 0x104c1fd83870726 0xe3c1a783ed144e 0x12643ea8abb0f22) (w 0x1ce41d88210bd6 0x776039824b07e9 0x1c2c1268083043d 0x31740fa87a31546))) (q (q (w 0xc6418d87d10fca 0xc3c18e85130a0e 0x257c41983870ba6 0x257c41983c103eb) (w 0x1e441f6869d0822 0x1e441c88821093a 0x208403981dd18fe 0x127423b8c7e80e7)) (q (w 0x7545a241dd9042 0x774039875e83ab 0x7ac07d899880e7 0x16142c987bb1006) (w 0x59c288894903bb 0x49c3af850f02ae 0xf6406b869d08f2 0x92e5fc849b08ea)))) (q (q (q (w 0x1c920eec12703b9 0x165c0f588b30efa 0x10c568424d9006 0x16243dd817d0e4a) (w 0x55c10b87e5049a 0x20842e983190636 0x104c12581270726 0xf644a581dd07f2)) (q (w 0x35c3af869d08ea 0x10e5fc849b08f2 0x59a0eec0450241 0x1d7c4a4850b02ae) (w 0x10c06b869d08f2 0x16445fc849b08ea 0x5f41d440438086 0x10dc1af814a82cf))) (q (q (w 0x24f40b38725020a 0x49c239875f0b22 0x52e20f849b0726 0x8c411b86e514e5) (w 0x1d7c04180910f46 0x1afc47e83b500fa 0x20cc1e086b70a5a 0x280404f85130a0e)) (q (w 0xe1c24d85910b0e 0x52c5fc828f07d2 0x52e5fc8043071e 0x1a7409e83f1051d) (w 0x7aa0a5cbf90296 0x1a3c09d84ab0b12 0xed433c88fd0c22 0x5cc55841679006))))) (q (q (q (q (w 0x20c0b3423b8476 0x126c1c9823b0e16 0x33406983d91006 0xa3c039834507f2) (w 0x10c1c3814b0ebe 0x223404f416797f2 0x27e1dd83c11066 0x2fe4039834502ce)) (q (w 0xd1404f40738296 0x1eec1ab8c9a813f 0x59e2c28589105a 0x8d441681c10f75) (w 0x26f4283835701f6 0x59c0f58a011372 0x1b6403e80910f46 0x2fe41c3849b013e))) (q (q (w 0x317204fc3451006 0x15ec38587a3112a 0x7d401a807d0122 0xd3c18e83871946) (w 0x2fe41c7849b1042 0x30041348c5c806b 0xf044198ab900fe 0x27c18e80350776)) (q (w 0x4f4239875f0d3a 0x10c0a58073024e 0x1fa01acbf90936 0xf043e78ab9159e) (w 0x10e1dd8bf90936 0x10e02183c31885 0xe3c4a184b50715 0x257c1e840738692)))) (q (q (q (w 0x27e5fc849b00e6 0x2b3c01f8bbf1945 0x55c0ad83d107a6 0x1d245fb813f0086) (w 0xd3c04f841108ee 0x2fe424d87cb00e6 0x27c2bd8c5d0336 0x1f2c039834f063a)) (q (w 0x22a204fcbf90936 0x21c20a5c07f03ce 0x4946238bfd05a6 0x106c23b8c2d02ae) (w 0x126c2af84110aee 0x78c2e088af17f2 0x1b920b3c97b03ca 0x126c0b385d30a26))) (q (q (w 0x1f3c2e088af17f2 0x59e4bd82370296 0x261c28984c50a61 0x1f3c11b81670872) (w 0xb7a0b3c97b0296 0x1d24283892f129a 0x1034093813d12d2 0x1704457898713ea)) (q (w 0x59c4bd814b0f9e 0x1cc1a78043013e 0x78e5fc849b0f96 0x4746218c33135d) (w 0x2a941198027012a 0xfa44a682df0372 0x4fc0ac8749083a 0x22bc5fc8bf7024e)))))) (q (q (q (q (q (w 0x1f4122821e804f 0xfc55180b305be 0xe1c28380790ede 0xa3c23c841307da) (w 0x126c28985cd004e 0x1f3c2e088af17f2 0xd42dd897b0296 0x1f40588c42804f)) (q (w 0xe1c3a48ca30dee 0x11dc4b4812702b6 0x1f3c01385d30822 0x10c0b3897b0296) (w 0x78c3e58073069e 0x126c01a85bb013e 0x2cac16f402797f2 0x1dbc289850703aa))) (q (q (w 0x11e420883ed0ba6 0x59c0138157051e 0x22bc4bd814b0f9e 0x1f2c039834f0b82) (w 0x27c5fc80430936 0xb7a013c0350b76 0x1e743e74043846a 0x27e5f5894d0db2)) (q (w 0x311a058c11d188d 0x162409287a902fa 0x174c50085ad0b56 0x5640ab80470e92) (w 0xd145fb8127027e 0x22bc5fc849b004e 0xd42dd897b0b82 0x4960be87a8808f)))) (q (q (q (w 0xd14004858707f1 0xdec0be80b082b7 0x1f45b5815f0f52 0x2e543e783c10db2) (w 0x33403c898904ae 0xb7c0ad819301a6 0xd0c50084fb013e 0xe1c147897b068a)) (q (w 0x126c013804708f2 0x16ec2e088af17f2 0x2dac0924079806a 0x2c62c487a8813f) (w 0x25bc5bc412582fa 0x34c0928c47009e 0x574500815b0326 0xd141a187cb00f2))) (q (q (w 0x25ec2e088af004e 0x2fe424d8047051e 0x48203cc0350b76 0x161c1fc80d3019a) (w 0xd0c027896f05d6 0x239c0b740cd868a 0x19344b6860704fa 0x16ec5a480eb0586)) (q (w 0x33462380b101a7 0x1f0c3e58bf71402 0x4961a285bb0eda 0x311c5fe8a0716bd) (w 0x49403c415b985a 0x17044578027029a 0x126c023828f12f6 0x1d2401a85bb17f2))))) (q (q (q (q (w 0xd0c22a8224808f 0xb1415d84e880f3 0x26fc19583290492 0x246c33a864d072a) (w 0x27641c3860d0c0e 0x1ea403c885b0716 0x4fc0ac81571166 0x1db43e58bf7024e)) (q (w 0x126c4bd8365068a 0x1e62e088af17f2 0x13741a884d90f99 0xf0427289b909b6) (w 0xe9c1ea8bd6824b 0x164411780391546 0x1dbc0dc810506be 0x49421c81eb07e2))) (q (q (w 0x141461681d505be 0x11e406683870a0e 0x25ec0278079051e 0x2fe424d85c1115e) (w 0x1f3c28980270f96 0xd42dd80470a32 0x158c1ce8490809f 0x2fdc5fe89cf02b6)) (q (w 0x21842dd87c30f92 0x30b416983290ca2 0xd940a68587188e 0x267406987a880f3) (w 0x193416f860716d6 0x22b4195807d17d6 0x34e2dd876d0f86 0x1f0c03e88e7013d)))) (q (q (q (w 0x2d24058409f8eda 0x181c641864d185a 0x64c05b809f02de 0x8dc12282df045a) (w 0x141c6068c4301a6 0x1e442d838b1662 0x17040a688af12f6 0xd145fc849b17ee)) (q (w 0x11c28c87cf004e 0x13c62380350b76 0x16e440540278e92 0x11941da403594ea) (w 0x11e2dc8c010952 0x29d2027c2450ae9 0x52c03f82630612 0x1a6c0238c8500f3))) (q (q (w 0x2fe431c8c750cf2 0x11e2f580910b72 0x11c04fc3050041 0x29aa023c5eb17f2) (w 0x184447e816d08da 0x20cc24f869b0d1e 0x11e04885b9008e 0x2c62988387153d)) (q (w 0x105a069c4451229 0x4960488c750cf2 0x80411881db1111 0x78454b8c64827f) (w 0xc3439f8b8517ce 0x20842f5822f061e 0x5365fc82011022 0x1c2c1e58be710d5))))))))) (q (q (q (q (q (q (q (q (w 0x29d412c82571066 0xc345fc88110bd6 0xc245fc85eb029a 0x17aa0a6cbf90bd6) (w 0x2bd20abcbf90612 0x1f409f8157061a 0x2fe441085eb029a 0x121445c414d8ebe)) (q (w 0xc3c0a5873f0776 0x17ac5fc830d14ea 0x53416f86391022 0x55e63285eb1572) (w 0x17ac5fc869b11fd 0x18e463a81571022 0x2fe404f814d05be 0x11c408409f8bd6))) (q (q (w 0x1d7c04f82df08fa 0xc2401a4047829a 0x2fe42f5825904a6 0x24c0dd8c90813f) (w 0x53609f820104ae 0x6ec4a4895713ed 0xc3401a813f0402 0x55e5fc85eb0612)) (q (w 0x246c1e280b10769 0x203c326865311fa 0x55c11b809f0656 0x4fc03e814d0e0a) (w 0x84184830d006a 0x17ac02385b9060a 0xc3401a409f97f2 0xd62f58bf90612)))) (q (q (q (w 0x203a058c5911019 0x34c407414d952e 0x256440987f9101a 0x25942c485950b26) (w 0x49c5b4816c81a7 0x202a0abc2451582 0x1b4a0acc2dd05ae 0x21ba0adc5470a9a)) (q (w 0xc145fc415d8782 0x6bc058415f8bd6 0x2445aa88fb1756 0x1ec455a809f05be) (w 0x16e4195864d0c0e 0x57c0108237008e 0x24442a86ee8163 0xacc2a58167835e))) (q (q (w 0x9142c387f91756 0x8455a8a97101e 0xb7c0d780b102be 0x11c2dc87b1013e) (w 0x2604357417d8bd6 0x6bc159854b0996 0x78e2c38baa8327 0x5f426d80910326)) (q (w 0x1ec404f82df156a 0x2ad20bec0470b72 0x64e02385b903c6 0x27c0f1cb5505bd) (w 0x79e321860f156a 0xac20bec19302fa 0x27c16f81af03ce 0x1ec40af8021058a))))) (q (q (q (q (w 0x24820c9c0470b72 0x79e1218081118e 0x53626d84dd0299 0x112c223839f170d) (w 0x1ba4556877b13fe 0x2024302880f048a 0x79c38287790fda 0x64c0a681af058a)) (q (w 0x131c4a4817d1026 0x2ad404f82df0bd6 0x16e43d8815f0042 0x32aa0bec0b1008e) (w 0x123404688f50252 0x181c39c8ba501ee 0x27fc326830f06de 0x1de43f688091122))) (q (q (w 0x204a0c9c403048a 0x2fe40c982c50b0a 0x2ad404f82df0bd6 0x11c2dc815f0042) (w 0x1a6c32b8b448327 0x8440681930952 0x16e40af809f05be 0x11642554193808e)) (q (w 0x8412283c10326 0x5f404f82df02be 0x64e02385b90f62 0x64c4078b8b0069) (w 0x16e42f5817d101a 0x1624058c0b1008e 0x31d4364853282fb 0x2c20f3c3c10327)))) (q (q (q (w 0x164c05841f5962e 0xd417b8b0c844b 0x36c0818bf90162 0x5f418681591026) (w 0x256402385b90162 0x8945fc85eb03ea 0x137412281e6806b 0x5f44098593101a)) (q (w 0x16e401a880f0162 0xb7c0af8021008e 0x8dc0a64035813e 0x7c416984450b52) (w 0x164c0f78813101a 0x182c43080d30b12 0x11c2dc85eb02de 0x1c7c058809f05be))) (q (q (w 0x57c0108ab5006a 0x34e04882de8043 0x2c204fcab5013e 0x3b401040b18b2a) (w 0x1c7c04f80b10ff2 0x2ad402385b9006a 0x1abc36f8b428043 0x3ec5ce84e2806b)) (q (w 0x11e42eb847a808f 0x2c61d580fc813f 0x8bc07ec2530d2d 0x1ca20a6c2810d2a) (w 0x240459d41599856 0x2443ad415f96aa 0x79e100850c82fb 0x20c20fac25d15cd)))))) (q (q (q (q (q (w 0x109a112c7cd0b6e 0x2ca2116c44101e2 0x10fc439423b85f2 0x92e04881568493) (w 0x2242126c30d14e9 0x10fc2534261949a 0x9d612f853e84c7 0xa661a283e91441)) (q (w 0xa6e12180811595 0xada155c3571949 0x6f608181bd05ba 0xad643984dd0a85) (w 0x148a10bc4c3042d 0x2b9c05842dd892e 0xa661a682988163 0x30a175c943174d))) (q (q (w 0x67406640c38972 0x3fe1a280fe819b 0x329a17bc1730b35 0x23b465142a7854e) (w 0x36e2cc80da8617 0x3fa197c147186d 0x90c22640ff879e 0xb8400543438102)) (q (w 0x15c271437385ca 0x58c2ae437b8272 0x102c05d85be82c7 0x192408882af052a) (w 0x17fc22280f10596 0x237436a86870c8a 0xe4e33086ce86fb 0xd9c1ce840713bd)))) (q (q (q (w 0x108c2d384a70956 0x195446e8861116a 0xe7e21f864d0ca2 0x2c1205dc0bb0725) (w 0x5ba1c9c30d0612 0x25843a543a598d6 0x30e11c80c2874f 0xca41d4c8b704c5)) (q (w 0x3ec5d443d18e9e 0xf4e05383d287bf 0x4e009808314fd 0x1d8a1f5c8930ec5) (w 0xd5c0af43f58122 0x27dc4ab813e82bf 0x14f45ef853887f3 0xffe52b851b10fa))) (q (q (w 0x292202c5b50f7d 0x3404b41fb83f6 0xa4c2fc440b8012 0x8461088516881b) (w 0x1ea2209c3a70ec1 0xb1441a41198232 0x277220ac7b90fc6 0x17643b043ff87fe)) (q (w 0x2f0c3aa44178eb6 0x107607588d28837 0x572222c0910eb9 0x96407e415d8596) (w 0x11e4528847a81fb 0x142c10b851088b3 0x117e34784a8842f 0x12163db80fb0eb5))))) (q (q (q (q (w 0x25bc21380f1188d 0xb9c18f44a58872 0x1eea173c2a118ba 0x3012258c7a90b76) (w 0x1e4c34186751082 0x248c17587d5094a 0x841ab83870962 0x31842c48587003a)) (q (w 0x68462e44a58b0a 0x275225ec1a3033a 0x13164b78c470782 0x8417584390f9e) (w 0x129428585190962 0xd5c3ea8923097a 0x31842c48587003a 0x131441944d38b0a))) (q (q (w 0x14641ab84d30b76 0x3184258801d0a16 0x248c2c384a505d6 0x1f5401085850b12) (w 0x9a175c439097a 0x1f54010849b0282 0x1f5424b8072804f 0x73c0da40738042)) (q (w 0x177c33f82b30c42 0x4c41ab83590c8a 0x269c34d813305e2 0x1fcc07d84ab137a) (w 0xf6a098c5bb0f06 0xe6c372414189ea 0x19ac1ca879b146a 0x13240c286a30d4a)))) (q (q (q (w 0xf041ab88fd1096 0x1a3c538832a836b 0x1cfc0da81cf8c9a 0x1fcc3c1881f0fca) (w 0x212c2a48428836b 0x48407281cf11ba 0x1cc43e08967188e 0x16ec3b687c30f92)) (q (w 0xf041b28383036a 0xd5c0a08c050a02 0xa9415085b109b6 0x12f45fb80210626) (w 0x15e4148819b004e 0xbac3ea85890962 0x216c2c28c611246 0x23f43c441418b0e))) (q (q (w 0x1afc1cc8339096e 0x263c36d889d087a 0xd5c1e084e5137e 0x16142c38c6110b6) (w 0xd3c3c283fb0a26 0x12f43ea8bf70042 0x6d626d8c0500e6 0x317429082150a19)) (q (w 0x6d427984fb1292 0x137a0dac1410faa 0x85462e41cf81e2 0xe1c1ca43598282) (w 0x1f042dd87e48707 0x14841ac80a28737 0xd660a087d518ba 0xd64013819905cd))))))) (q (q (q (q (q (q (w 0x172c0ff850a85cf 0x1d220ffc7d508fa 0x33423b812713b2 0xe2c1c186790c22) (w 0x12f4039834f03fe 0xd642c484b11246 0x318401085b10aee 0xb9c2c3885b0b0a)) (q (w 0x1f541758c05036a 0xd641168c4686b3 0xe0c339835711ae 0x318442d81ff0716) (w 0x161449185870aee 0x162425882e70b62 0x1f540108c05036a 0x96403641b585d6))) (q (q (w 0x248c0518bdd0426 0x6d428c8785143a 0x1f5425e80730282 0xe843df41418042) (w 0x209c2db87c8836b 0x84e1e087e283ff 0x1f3a173c87502d9 0x16dc3a142eb8782)) (q (w 0xce43c443598e62 0x5021c1c3b30732 0xe7c19441418b06 0x108c1ab8484873f) (w 0x220451b43a1884a 0x1f4c2de881287b7 0xefc24344a58282 0x54a243c4a70956)))) (q (q (q (w 0x137461d415386d6 0xd5c07d86aa86d7 0x2141238abc896f 0x48c151811c810b) (w 0xa8e3ac8b20823b 0x2e2a25ecbbd0f61 0x11a402344c584b2 0x30f441f44d38772)) (q (w 0x5c226cc75d0ec2 0x184446b842908d6 0x14c226fc6790ce6 0x54c25344e7848a) (w 0x1a3c19583290952 0x182430386030c9a 0xdc435c853289d3 0x544050437186de))) (q (q (w 0xf2c2fa88b501ba 0x546625860c8143 0x13ce60483c30106 0x1f0227ac2dd0f25) (w 0x1f8a27cc07d0c7a 0x15c09c44ff9152 0x2e4158827b003e 0x17fc322862702d6)) (q (w 0x28242d386df0c22 0xeec45487e90ac2 0x113c3b887d70956 0x9ec27c450181d6) (w 0x184432286270562 0x1404109427b81d6 0x1b7c25585a909b6 0x113c2dc827b0d36))))) (q (q (q (q (w 0x1c6c03887ab0fce 0x1fa4454821284f7 0x24cc2d4856109b6 0x13e61dd844f0dbe) (w 0x21c1b6c36d0811 0x44c08882b1003e 0x17fc322862702d6 0x129c1ce84f90c22)) (q (w 0x1dc43eb87dd0956 0x1b3a00fc0eb089e 0xabc499856300aa 0x191443086270172) (w 0x1a6c34986110bfe 0x3ac13d82df003e 0x1c6c22787710fae 0x7e03887ab0fce))) (q (q (w 0x9b202ac4b50a21 0x1142043c07f0296 0xee43f18a870a32 0x160c3f3426d94d6) (w 0x23f4347827b84c6 0x107c46286ff04da 0x10260f7884484db 0x7da097c5b5025d)) (q (w 0x176c2ee86230006 0xa4c0e9820b09f3 0x18b415982b10452 0x5c4305860d0bca) (w 0x1f742a0807d025e 0x1d3c07d85bd0ee2 0x163c3d581af0fb2 0x31e2097c58b0fc2)))) (q (q (q (w 0x183c15881710526 0x2cbc315862f0bca 0x3ec09781af0456 0x1f42de858f0f56) (w 0x1d3c00a87d70a82 0x162c3f087d90fb6 0x14062c787aa825f 0x4bc16f450381f6)) (q (w 0x1bfc28184f2825f 0x1f843ec812f012a 0x4be2c6874f0b16 0x296c281c58d0fb1) (w 0x14160b6860d0cea 0x9ee23a847d04f5 0xf64280c0470a01 0xb7c59e838704f6))) (q (q (w 0x14141e186ff012a 0x183430386750d1e 0x1f643a7807d02da 0x4bc2c68a870fc2) (w 0x1084253427b8b16 0x23f4308868f02de 0xe1c23e83b90cf2 0x10861ec847b08ee)) (q (w 0x1f413d81270a02 0x163454387d90e9e 0x1dca097c58b025e 0xa5a09ec063027a) (w 0x2645ed827b9132 0xa3c3f48099825e 0x4bc09e847b00ce 0x141603e80468a03)))))) (q (q (q (q (q (w 0x1eac64a89c30281 0x1d3c0978a870a0a 0xfcc3b984c7083e 0x4bc09e850107b2) (w 0x19d41cb8a5a827b 0x2f8c370860d071a 0x3e42f0866d025a 0x1f5c0968c9701ea)) (q (w 0x1ccc3a784610ee2 0x141602387aa8a03 0x2a1c28087c1130a 0x194033847b07b2) (w 0x107c3a7807d00a6 0x23b2029c13d098e 0xe1c04c87e904da 0xfcc23b847b08fa))) (q (q (w 0x1f7c03e80530ee6 0x98c3f34053825e 0x1a3c06b814108fa 0x2f8c3708607070e) (w 0x1d3c03e8a870f82 0x1dcc39984c7083e 0x49c0318773028a 0x14e097813d00a6)) (q (w 0x140c029858b0fc1 0x136c26e84fe80a7 0x146450189dc80cb 0x52c1848b268133) (w 0x168a097ca8f12b2 0x4f6430897d0a86 0x1b045648953137d 0x4bc3f1813d0c56)))) (q (q (q (w 0x16cc1cd87e900ca 0x161c3f384b50fbe 0x1f840d7858d0fca 0x1962ca87ab0b22) (w 0x144c28681ef1591 0x1f840d784b50a5a 0x4be2ca87ab0b22 0x25640f78a6f0455)) (q (w 0x18ac360812f0fc6 0x161c3f384b5027a 0x1eac2c887e1035e 0x1fa403283bb0b2a) (w 0x4be2c687e50b66 0x8dc1c38a6f1669 0x146454b81ef0a16 0x136c26e87e312b2))) (q (q (w 0x12d42d987e9025e 0x16443f085870fce 0x1941dd858d0fca 0x1afc47e8a6a80cb) (w 0x144c3f184dd137e 0x1f9c25a850d12b2 0x1fa42c887e10b0e 0x2c9c2378972825f)) (q (w 0x84c5a6814b086e 0xed41a883bb003e 0x8ac31786770772 0xe4409781ef0a0e) (w 0x840d787df070e 0x1fa418680650872 0x1d3c1cd87e50b66 0x16443f08a6f0b0e))))) (q (q (q (q (w 0x7e2c685950f56 0x21a426e86bf137d 0x144c28c822b0fc6 0x7c288850b03de) (w 0x12d453785b30fd2 0x16343f285870fce 0x1eac2c887e1035e 0x116c1da401f8b2a)) (q (w 0x142c447851080cb 0x4f61218c74825f 0x20ba136c43f0845 0x1d7a1cdc7ff10c6) (w 0xb5c15b445b937a 0x108e46e842285af 0x67a27fc29705bd 0x319c448419f8336))) (q (q (w 0x256c17f8af68a03 0x14562c3801c8a07 0x314367867b07cd 0x19140788765055e) (w 0x31634788dd0d36 0x8aa157c30118ed 0x3a407786cf17a2 0x15415882ad03de)) (q (w 0x1e0c54d87a3035e 0x3a632288e50fe6 0x2a74077cc310f45 0xe1c1da83311042) (w 0x252435b8c0301d2 0x31457d8591105a 0x43c3dd82af02b2 0xae42d483290fca)))) (q (q (q (w 0x159c2cc85b50faa 0x1a3c47e869b0cae 0x1714253869310c2 0x140c07740e99076) (w 0x3be3ea882100fa 0x27a156c2cb0839 0x25044c58387024e 0x31dc1818be90e16)) (q (w 0x843ea82ad0e4a 0x6bc3af810f0f76 0xf4a15cc10f0f76 0x14fc058843706ea) (w 0x28341f887a501a2 0x97459486c305fa 0xae416f82010a06 0x107c494810f1042))) (q (q (w 0x12d43458b4b0b22 0x15215cc0210faa 0x12a41c3869b0812 0xcc63858c01118a) (w 0x102624783030e7d 0x113c07443318662 0x123c1dd8159095a 0xcd439f876705ca)) (q (w 0xcc41358303189e 0x1f5408787bb1076 0x102415c40e981de 0x1f5441d841f1276) (w 0x244c0538ad481df 0x9744aa807f152e 0x142c1c88305040e 0x3bc18b851912b2)))))))) (q (q (q (q (q (w 0x12d434585910b0e 0xbd448940ef8042 0xc14103825d066a 0x14644ac850b0722) (w 0x3a2103c021062e 0x1f5454e87a3035e 0x43c3dd8821040e 0x24ec49485910b0e)) (q (w 0x3a607784b5083e 0x22d40b6874701b9 0x14b436486c70c22 0x3be1e5850b0a26) (w 0x112c22386bf1351 0x29ac52e89e911fa 0x1fcc1e580ef070e 0x29d2077c021103e))) (q (q (w 0x31dc502811f054a 0x189c0b7872501ca 0x112c2238210840f 0x167429685330952) (w 0x181c347860d1236 0x81c22a87248423 0x20843f982110c4e 0xf040108943127a)) (q (w 0x164435b80ef0e16 0x107c49484b51276 0xc5c07488330b82 0xb2c43742078b0e) (w 0xf0410381790e4a 0x20cc35b80ef0e16 0x24a449e858701d2 0x12d420f893b0b22)))) (q (q (q (w 0x2c9462742078b82 0x82108cc571292 0xa9643b847d12e2 0x11ec23e838713d1) (w 0x1cfc5f3881108ee 0xa94075872502ea 0x2c24040810f0f76 0x36406a875f0f46)) (q (w 0xc0c56b42a58e16 0x181c34783050952 0x200a15ccc0116aa 0xae407d833181d2) (w 0x3543af810f0f76 0x1e8c152883301b2 0xa960d780e681ab 0x20e430585e50566))) (q (q (w 0x251415cc2cb16aa 0x102608787bb01d6 0xe0402881e50669 0x1c94157811b023e) (w 0x1c2c04080d50812 0x243af82730f46 0x2f02028c0cb01a2 0x3560bc82af0602)) (q (w 0x251208dc0910c4d 0x1c9407582b90122 0xa0c065805101aa 0x43c3dd87a301a2) (w 0x2822028c75f04e6 0x28431740d5887e 0x2041238849114a 0x1c5416588e08143))))) (q (q (q (w 0x144359411f81d6 0x31c441d4051821e 0x796303868f060a 0xc1441d80d50661) (w 0x1a3c41c81e51066 0x796181873f0c0e 0xc0463b89c7189d 0x1e8c5ab870b055f)) (q (w 0x25f458f42b983ca 0x3a43158833030a 0x200c49481af0456 0x20e408787bb0276) (w 0x7bc352870b0102 0x1cfc0f282fd01ee 0xabc38580810606 0x1eec3d187f30f06))) (q (w 0x14415c8127021e 0x297c40140518ebe 0x16144168587035e 0x43c3dd82e9046e) (w 0xabc385875f0102 0xf2c7a300a2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,810742502202146831),(14,14362787926),(15,118210385412143),(16,1982682),(19,16241868957),(26,130568453148416927244681254),(29,544999333566095416),(33,93469629595694),(35,3210102802481504575502),(36,2398328957552807895062),(39,62128581517359),(40,74962329909536228352663666),(41,1094495118860345408),(42,14430060714),(44,1139543212044017839),(50,111233498847462767226126350),(52,1117024664419754118),(53,121510666264731),(54,9335137993064527020204),(55,6494042137349443420294),(56,1116998272919207993),(57,16242024634),(59,123323051700608133906350132),(60,76473487400238842679271538),(63,139104395854000),(66,34155954825249610090799121),(67,76473450358123110591725712),(76,1139543212044296410),(78,1288059732078215175),(79,9298145413631751454874),(80,4169175852932669874193),(81,16712040618),(82,8486322025807343861928),(84,157784281112601),(86,1035927981531652239),(88,132505983983792),(92,86448526675474818955157523),(93,289708195437664667597495754773),(95,69953158878997602000673553393532723247),(96,2312449737063961341981541204770839),(97,2271889873847502041422045460684834),(98,7159980302515939103447256125595673),(99,117659959230487),(100,1139547611097038878),(102,9187568535829147361433),(105,11677196303),(106,1585335796432035869),(107,120960977551507),(109,126456119214201),(110,193521630543889),(111,41377130217061116285878842228112162930),(112,1139543210433405103),(115,136905438937190),(116,1090003615404793970),(119,329430884385667763306825638747967309619214),(123,1012721392766761445256419581966),(126,8892357563211104788655),(127,72845750544066088493457553),(131,183632065593358),(134,508942495175196686),(135,1581239),(138,1089987120515678387),(139,1080966727188471920),(140,9150449853955188408377),(141,1288059733152096281),(142,7969808679346279465096),(143,4464359791307088150553),(146,40213609309650096820791241441123098655),(148,123615100178952994481725446),(151,68311761801783068609339406),(152,599189578592249364127955664927),(155,1139543208419590174),(156,1825580289944514897476308764278790),(157,10552627581334896435214),(158,238048629874705),(159,102816082632846),(160,2039994),(165,139104395853993),(166,596756014607177867081553363110),(168,1292589723743289358),(169,386577386038335467288934402468910880497690),(170,69520318997255801788555286),(171,56523849616816649693028366),(172,138554706690072),(173,4464630027627306311705),(174,544997684231462937),(175,3800421133036833464342),(177,8966135553749245378714),(179,31133455808758555693408287),(187,16175087789),(190,126450682683407),(194,23757471843),(195,91819019944070),(196,94018043199622),(197,6899906538516784431238),(198,1135039057291722886),(199,139103389327530),(200,122105197422654854925770786),(201,508963937866752048),(202,515044717463179285298995609736),(203,99515601338502),(207,1080969475833340048),(210,9335169526511208628397),(213,11142342363015744405542),(216,1135033562417520711),(217,1135012669683376192),(218,138550948839478),(221,1040428282691272873),(222,824256599686324359),(226,1035927981531660455),(227,8080583716077814079510),(228,1035927981128999046),(229,1035927981531652230),(230,1085494515534741673),(231,3394592766715301912601),(232,846853145309220564801958363154),(234,62129655259183),(236,292766414593712159),(238,65289410679054060817121415),(241,157241839968278),(242,73147133372166315525218418),(243,129757540212911),(244,1751976677145673803),(245,1117025762857664601),(248,1771099123350428106766),(250,132506520658095),(251,1342104577746755594),(253,8486322025807343886504),(255,16912957541),(259,76473487283137001130549262),(263,1116992773347090489),(264,76171255940823339421261938),(265,131954280898624),(267,124258371403944),(269,6288141257870824840332470433357874),(270,869296444452053046),(271,4169450593403546238990),(272,130302598029450),(274,138553901662310),(278,1540278906014588953),(285,986391134543929499),(292,13872496542763753201751),(293,6899883986427813683231),(294,9335142475223274946674),(304,34154552733074675485499430),(305,193522167414871),(310,1540297598853333062),(311,8855301948225745174700),(314,1085495067505189009),(316,1085492868750647441),(317,8965959889170763694214),(319,11289920815357093109778),(324,124259512213643),(326,1089971177462849682),(327,1139531116342124698),(331,102816284008602),(332,1139531116678127770),(333,3800322043399670849553),(335,116560246309013),(337,981886983817388059),(338,9187568482493034520615),(339,66499000725603519040667782),(341,66499000216627483458658318),(342,4464359789658290511897),(343,8929093429218111529074),(346,931039112868091517959456620582),(362,3800425643783286415385),(363,6752323580377926148246),(364,534854175943384603354314457224),(365,1117024663345430617),(366,9335169527061702992077),(367,1425454),(369,9187505471138766872729),(371,194065882890254),(373,131953878245434),(378,1139543209292456105),(379,75264524574524632911257745),(389,626466576730740223124978262030),(402,9187577559522083152025),(403,2398328957552807952398),(407,8929210537654111821963),(408,1090003613927751766),(416,1135024762164027481),(417,292759816382922769),(419,139104932995265),(425,5839069206),(428,138550948626460),(429,14362820694),(430,12027736550504451858438),(437,36574175471421786637598734),(438,136128400686889749762659555718424179056646),(440,34155438284886500071055374),(441,8412584594056007590023),(445,3189129079498663883898924197566310466168438790),(446,849264348114804446113095409689),(449,826974172819624157223280246854),(452,13097638680886774136866),(453,8929215044004330766538),(454,1486237360156401674),(457,139103456157864),(458,1504264404861640778),(461,12987624847057311547472),(463,20605488388508793194790175741271539764),(464,12618608874393092939858),(466,508947441903648782),(467,864791192133902366),(468,176479737184343),(469,125359158403281),(470,435806883542358030672054009992),(471,132506721067057),(472,5030631862445675805811126671048840),(486,72845344589573134576918664),(488,7084094710442753458206),(489,941364485729558671),(490,16107839632),(491,14295900304),(493,508963388647989330),(495,12618036865013211652127),(496,12953542686),(497,391857152744218649),(498,842273747377537171),(499,12470512453668838203410),(501,138548129792015),(506,138546786983951),(507,995415378779332754),(508,1017933375103951017),(511,9335137994166723362996),(514,138550679658550),(517,9866182799),(518,282270278373169389826809610246),(521,1116998272918429726),(522,9150666030035837517881),(523,614090803520912363533076127774),(525,16913219614),(526,2066283060076048801817),(528,66194370612934451868721166),(529,1860035030454779974),(546,131948911910927),(548,15052993573043099418649),(550,292760366138736654),(552,1085497268072161425),(553,62128313122830),(554,1026940026482163865),(555,131956026589296),(556,8929210537655118545042),(557,8928737590416823762966),(558,16443654365),(559,27649605712),(578,1035927976699158551),(579,15054128499942016876610),(584,2515266406971510306941989988876316),(588,1026942225773822109),(590,1139536064882999453),(591,23623245916),(594,14631256184),(600,133053390700598),(602,1859799),(603,31435871731103500308176927),(606,8043618185727237677083),(608,16175112400),(610,1139543212379463849),(617,100948663637094605405806606),(619,109413622153383),(620,108208011521560232057298974),(623,101250895091998261088796686),(624,2454431560583041301546289728946210),(625,1288077325875011598),(626,62129655578712),(627,13577312604387119996975),(628,710607809089796826395838750746),(629,2434166482744992868098160277864488),(630,136905372786861),(631,119859653853248),(633,463918592455524369),(634,76473708765689471515189465),(636,2312442300355490579888528435773474),(638,1117024664621465800),(639,102816283836462),(640,508955140767023151),(641,1026926830463344782),(642,475423984420481293670821388302),(650,16711598166),(651,37480722217142522764345388),(659,9150404801458388541468),(663,13577348635934797389872),(667,72846377854976078946623658),(685,76171292834325781498192026),(690,1540287703315832914),(693,138550947733519),(702,1117027414004367540),(743,138554573078698),(746,14351864145614343323654),(749,14315123789751604543522),(751,14942159955973048975366),(752,15089733908562725388294),(753,15089887040847405711394),(754,3449143),(756,28790456400),(758,20334518328),(764,282270278373146871828672757766),(765,3449113),(766,3514649),(767,3547417),(768,1292558934397468686),(769,3416349),(771,3383583),(775,3514655),(776,3547423),(777,14794739135668052885538),(778,1783493629810786362),(779,1801508028320268346),(780,1819522426829750330),(781,1589797059895279630),(782,13577821562824274280528),(783,1139543212044009646),(785,3186987),(787,1288059732078305294),(788,1135043460169924701),(790,3481903),(792,34155991687194967395319822),(793,3186995),(797,1589801458478759958),(799,20871389240),(802,3547447),(803,1734183115005848895502),(804,13872496542762075086873),(805,80273610948638),(811,3547457),(812,3187043),(814,3187015),(815,14647165200672710262850),(816,14942313105852063088706),(818,3252579),(819,3187019),(823,120410617634955),(826,3481935),(827,3514703),(831,11437373169657520209951),(832,15369453742),(834,3514711),(836,8338770595064094990475),(837,132506319544525),(838,128108541304966),(842,1085468127255675049),(843,1026919683100868776),(846,1089951383434608754),(847,1080944184179867760),(848,1116972981198831736),(851,120960977158219),(852,2941263),(857,133053122240658),(862,1445717610041311280),(865,8929066404872709161106),(866,188022327369750),(869,73148756757709544305672338),(870,3209985700644520189978),(876,360328654200455182),(880,333304857412976654),(882,508966136890007600),(883,1445722007819452472),(884,36574175471422335386845231),(885,72846488431799447537066040),(886,3416445),(887,13208332681419566800943),(888,1139544312226996437),(889,12987642871347533709399),(892,2515301071408230481915288220090426),(899,8486367031562886520896),(906,1288059732078313497),(918,1135039062661112010),(932,16241868830),(946,1540278906819895321),(949,819735405792378934),(951,837749804301860922),(953,864771402066083904),(955,963869287847886934),(957,4169256925423617753102),(962,76473745632148873740386504),(964,6774572422831445352316657853841474),(966,1135006073687965820),(972,544999332760977464),(975,9335151500567088816282),(976,129757540212891),(978,990912328974688403),(994,1117010367815032890),(1002,16913416378),(1036,1035926881885814886),(1044,102816149790886),(1056,183626025746502),(1057,981890282352779328),(1059,1094477525197996179),(1061,3383655),(1062,1445712111812001830),(1063,2629919),(1065,299601136580997818180438376462),(1067,1117019161626460249),(1068,292760367212609574),(1070,2941215),(1071,2398328957551734112270),(1072,3449209),(1073,193522167373904),(1075,508966138500694086),(1076,3383599),(1078,544999333566283856),(1080,544999332492476472),(1082,2892063),(1083,508957338582114326),(1084,1896081971361808440),(1087,131951059673118),(1088,1589827299216908370),(1089,3481959),(1090,27649384496),(1092,102816082608270),(1093,11142297321521979711530),(1096,1441214007528063023),(1100,1094477525801844870),(1101,11437526296992653131814),(1104,126457864577158),(1105,129754184671371),(1106,1771099123350428139534),(1108,139104396050640),(1109,139104396001482),(1110,292760366138703886),(1114,3514721),(1115,2892097),(1117,1085473625417785504),(1118,2744623),(1119,19260997712),(1120,1134987379708313724),(1121,16913219770),(1124,3383607),(1125,1103448435065364536),(1126,11843201539279130247199),(1127,2398324453952576495638),(1128,1292563332980850710),(1129,2066283060076048801814),(1130,16980418780),(1131,3449175),(1132,2810143),(1133,3247018808627060531226),(1134,3383639),(1135,134706483789994),(1137,138554572169328),(1140,2810191),(1142,1139536064883155144),(1143,1117010367546597430),(1144,1035929631336022183),(1146,14315123807345938333762),(1147,129755929600175),(1148,133606502359210),(1149,292760367212576782),(1150,3383631),(1152,2744607),(1153,62129387044912),(1155,3247018808625449869326),(1156,197369921093702),(1157,2398328957551734079502),(1158,508963938403483665),(1159,842269899086766219),(1160,1771099121151404851214),(1161,9150670557827942449320),(1163,1035930179346415643),(1165,3481969),(1166,76169411027715291604025498),(1167,1654957),(1169,2040035),(1170,8486484158686758821927),(1171,68916704763853643288092822),(1172,7651246166),(1173,16624574905800796888285198),(1174,842269348726972551),(1175,792729753094414482),(1177,1693419988129865753),(1178,16710942806),(1179,16711041110),(1180,136355750281302),(1181,8053997654),(1182,7651115062),(1183,292760367212609550),(1184,50582501318673),(1185,139103389311181),(1186,2066283061724846432270),(1187,13208332681418425950255),(1188,16242229475),(1191,15167873163),(1192,15167996013),(1194,1085497266260017296),(1195,15167774859),(1196,139104396001450),(1197,102816149790862),(1198,202864257859632),(1199,139104597450972),(1201,16710811702),(1204,9335079442422691348680),(1205,986406529451647123),(1206,292764765796057110),(1207,1121521666105114777),(1208,990912328639144083),(1209,139104060407989),(1210,11745468558),(1211,1085497268072218825),(1212,1292624905967648790),(1214,3449191),(1218,1094477526070542490),(1222,193521630511121),(1223,62129655578716),(1224,139102919434394),(1227,1292581477406097430),(1229,120410617782426),(1231,2066283061724846407694),(1232,117570471175457090184601610),(1233,508957341333929998),(1235,396364601333694486),(1236,500916249596007452038377671161135122415682),(1237,19260964944),(1238,396360749754302478),(1240,1288061931101593622),(1242,68916704768357243251392650),(1243,131953879081072),(1244,48383880937542),(1246,396360749754302486),(1247,202317723697256),(1250,23623311433),(1251,869295894494912657),(1253,9335137994166387826864),(1254,869290946692645017),(1255,66526628028441),(1256,1445681871819456526),(1257,16107307089),(1259,4464621031976145272902),(1260,1288077325875011610),(1261,202317723697200),(1263,2515308503280075497729613917339700),(1264,13208413754460270772294),(1265,175929981149237),(1267,50582904193038),(1269,117269494144196338226946082),(1270,102816485294234),(1271,819754099772031030),(1272,792729753027223687),(1273,8892357563210836279438),(1275,1017933375103950986),(1276,120960976576587),(1277,48383880937486),(1280,9335169527061367455956),(1282,106114214731921),(1285,100957333674372041076719688),(1286,8597218666330316988586),(1287,931039717331005828323848421448),(1288,139104395853997),(1290,136355885244596),(1291,9335169527061367455961),(1292,8892393618398818992328),(1293,132506990485703),(1295,1085495067505336465),(1296,9335079442422691332250),(1297,8929066404873044705419),(1298,114912589840528),(1300,183624683593798),(1301,1012735900393173226457181380626),(1304,98416425255046),(1307,23623245912),(1308,139104395952245),(1309,1504258906229432337),(1310,50583440990264),(1311,23623073869),(1312,788210208669253766),(1314,8855274904080005603375),(1315,16175112241),(1316,120960977428619),(1317,11031603344631304355874),(1319,1085463728604979342),(1321,76473524235186243397812378),(1322,2066283055127776673814),(1324,9664061455),(1325,1504258906229702670),(1326,62128313155598),(1328,12617969311018801094687),(1330,1080966175620202523),(1332,3209985700644520189966),(1333,183626025746446),(1335,105557411618831),(1337,8929021365024385925136),(1338,1089970077414260850),(1339,8412584591307564245127),(1340,68915892971992665942253714),(1341,837768498281513018),(1342,8412526042313250930856),(1343,98967590600734),(1344,864790096045736000),(1345,391848905400533017),(1346,105565397917760),(1347,1035945574924869696),(1349,22482190416),(1350,9335169526511208620205),(1351,139103389049005),(1352,139103388950701),(1353,138553096110173),(1354,16106790942),(1355,139104396050608),(1356,864793394580627612),(1357,124258371461295),(1358,8892357570358467223712),(1359,111063225196653),(1361,788223404620783751),(1363,1085466478122491934),(1364,132506319184045),(1365,102265051635847),(1367,1085466478122246174),(1369,3247018815225808371782),(1371,14631256094),(1372,139104395952309),(1373,990912328639144093),(1375,16912957470),(1377,136353804386393),(1379,83571004612638),(1382,1089954680358510679),(1383,8892168412026620747834),(1385,15503081502),(1386,128104850071694),(1388,131953609809974),(1389,120406858768467),(1390,138548129792081),(1391,13208337187767973240879),(1392,96768768458791),(1394,1876186),(1396,1135033558256771143),(1397,8855473083357954695207),(1400,96768768712870),(1401,9298276032309361516649),(1402,8412526041763293757582),(1404,1116991675178483832),(1406,842273747444818089),(1407,842269899086946439),(1408,8412584595155787833512),(1409,1117025214175502509),(1410,124806650757288),(1411,8412557571359201657000),(1416,68916852234211894783967389),(1417,100059182391311),(1421,122407429003676895716900930),(1422,50583642038289),(1425,15503171614),(1427,1026919682631098536),(1428,8080516174183870578843),(1429,792729753094529159),(1430,138555109081203),(1431,31131869222130632009891854),(1434,2951812344557387202574),(1435,9150620988537844391975),(1436,1094476967924981783),(1437,1504242962169978911),(1438,12322888959833321889823),(1439,11437373169657520111647),(1440,10588822941716789379103),(1442,175929444278319),(1443,129757070598314),(1445,132506319282349),(1447,216198623187427350),(1449,1139543210836107409),(1450,157233317142550),(1453,15168258091),(1454,14942425704639981224002),(1455,175929981149209),(1456,1121528814205796521),(1457,1288077325338140697),(1463,183632065863694),(1465,8929057396574412693618),(1469,75263602025642968384438417),(1471,19261169756),(1473,1085495067035623600),(1474,68916815340722098231640220),(1477,1139543212379472041),(1478,8892357563211104788625),(1480,28790628440),(1481,139104395591761),(1482,139104395796656),(1484,129757070311563),(1485,909820593016225926),(1486,1292580927314640918),(1487,508957339790278703),(1490,15052993575241854238749),(1493,8043744286519219970071),(1495,4612231005115496538168),(1496,1139536062601035915),(1498,15369371760),(1499,1089956880120168541),(1500,136351925076083),(1501,138554572750960),(1506,138554573013104),(1509,74960116241692341310070841),(1511,1080962878159519856),(1514,124259512311947),(1516,105565599457344),(1518,1026919682966642856),(1521,1288061931101593614),(1522,139103456207016),(1524,1085473625417654417),(1525,102258474082319),(1526,1080981568514555993),(1527,16913416251),(1528,138553901924454),(1530,986399930166952070),(1533,119859251167286),(1534,1116994972370542650),(1535,508955139558858774),(1536,133050571571281),(1539,1080990361923018823),(1540,157232243326993),(1541,1135043455740772441),(1543,508955141370929183),(1544,1135024764043100249),(1546,869295894964707473),(1547,12281905238),(1548,2398342468350616248334),(1549,138552827338838),(1550,1825580289944846965891783660331014),(1551,138550948593688),(1552,124258371461259),(1553,138555110080632),(1554,183623408033806),(1555,475422173577717847109814812808),(1556,1504264404861640718),(1559,1135006073687965811),(1560,133048557756431),(1562,1504258906229186574),(1564,131953878524016),(1566,126449676247070),(1567,1504246260704862239),(1568,102264246001680),(1570,102264782872600),(1572,119859250855952),(1574,1116998823010697336),(1575,1089977225246474354),(1576,188030850195478),(1577,106114751733806),(1578,6789226075724599992455),(1579,1135039062660833455),(1580,126458468450406),(1581,9150548929847785488473),(1582,1089973376486047912),(1583,126456320385126),(1585,23623065677),(1587,21542871128),(1591,1585400119405985880),(1593,139103053627562),(1594,29058670640),(1595,8929093428119875035250),(1598,8929043853335708835897),(1600,19260776504),(1603,10588822942266880737311),(1609,842269348727021703),(1611,26297162157915291007500302),(1614,102815478431790),(1616,1139543211641577683),(1620,23624130640),(1622,896319141929336967),(1625,193522435842136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570229 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91e123861b01b9 0x14fc09d83bb117d 0x91c41984f7126e 0x1614247882d035e) (w 0xc1462783331076 0x1d7c040810f0f76 0xabc39f870b03ca 0x1463d180510606)) (q (w 0x8f4120829309f1 0x244432382b30562 0x182c2f2881f0f06 0xf1c05d413b82de) (w 0x12ac08884070792 0xb2c2278933094e 0x161441c82cb128a 0x1a3c09d81af105a))) (q (q (w 0x182c30388610bf6 0x207c3f980eb02de 0x1c94176810f0f76 0x1e8c41980510ebe) (w 0xcc205dc7a31862 0x2d8c3af413b959a 0x3a434d88030c22 0xc1441d41e5894e)) (q (w 0x1c9409d81e5091e 0x1cfc3d180510176 0xa4453a40518606 0x1d9420080c48177) (w 0x1a3c2c888dd1006 0x57451b8871105a 0x316165844f0782 0x20cc1dd8b531801)))) (q (q (q (w 0x20e42278bff0956 0x181c3ea81410d1e 0x43c3dd80eb0c4e 0x7ac637413b8122) (w 0xc5c63b80e917d2 0x20b2074c7d50282 0x7ac22389a90b22 0x20cc1e08a37093e)) (q (w 0x246c34789c501d2 0x1cfc5f1860d0c0e 0x16dc0a080271072 0x1c943e8881f0fe6) (w 0x1443af80910276 0x31dc19a40518f46 0xb4c28087a281d3 0x4ee22780510fca))) (q (q (w 0x2ebc41d88cb12bd 0x4ec41989cf08fa 0x1f9439282d3089e 0x10743af413b80a2) (w 0x1f9416187a3054a 0x16243dd883900a2 0x4ee392813b1072 0x13c23e848f0249)) (q (w 0x1443f282450782 0x1a9c53541258f46 0x31d4027867908fa 0x1cfc01381430122) (w 0x1f941228021024a 0x29d2092c7a300a2 0xd3c018807501fe 0xf41e680b3016a))))) (q (q (q (q (w 0x191a018c1731042 0xfc40d7880301f6 0x51406d847b0f76 0x20b401087a30012) (w 0x1d64a4851103de 0x48c08e8b730061 0x1164207817308aa 0x208423d809f08f2)) (q (w 0x129a018c13b007a 0x1a3c2e483290b3e 0x181c24786ed0c9a 0x50c0b6873f0c12) (w 0x1d434e8031024e 0x3084288850b0a26 0x1e8c04880510fca 0x20cc01089490d16))) (q (q (w 0xc63ea883b024a 0xd441ab89271005 0x208409384730dc2 0x20b43d180910276) (w 0x20cc01089490d16 0x18aa03ac387024a 0x7bc26d822b017e 0xb140d786c3070a)) (q (w 0x10dc49e8595136a 0x107c02887e50f46 0x27e09d882108aa 0xd7c2ca86cb1431) (w 0x1a744168821013e 0x2cf44748564813f 0x2441ab843f0842 0xef427084c88167)))) (q (q (q (w 0x121c2548185088e 0x27142f18b5d0cb2 0x8e411f819113d6 0x195c63a868f13c6) (w 0x1e0c1dc867911fa 0x1443f2881f0fe6 0x27a05fc7a30122 0x20844da83f10096)) (q (w 0x1aa405f409f8276 0x27c21b83510772 0x1d4059880308aa 0x2fbc01883870722) (w 0x4ec410883b0faa 0x1a2c41687a30122 0x49441980211292 0x25641848bdc8063))) (q (q (w 0xc403f814b0c3e 0x49441989491042 0x8dc0f781f08063 0x109a03ac07f12b2) (w 0x1a7204fc357087e 0x200c082810117aa 0x235c03a87d5013e 0xc40728b550c16)) (q (w 0x8409d882d1292 0x1e8c04881251066 0x1d616283288063 0x2d5405fc6070c9a) (w 0x47602887e50f46 0x4740f2c5930f75 0x3ec494411d8062 0x131c08e85930f76)))))) (q (q (q (q (q (w 0x124c65040318062 0x41c22c411d8616 0x26b4347812711fa 0xfb4401843f0956) (w 0x9e41dd802107d2 0x20cc01880911042 0x279a083c7a3024a 0x11ec23b838708fa)) (q (w 0x181c247845e83e3 0x49c0a1816d0e7e 0x20ec3ea810703e2 0x9e41e78091023a) (w 0x1e8c41080310776 0xc601081251066 0xe1c3478ca908e9 0x49c0b686d90c0e))) (q (q (w 0x122437c410783e2 0x118440f87f3091e 0x54c195411d8042 0x1a3c08e84a70652) (w 0x182430386030c9a 0x49c0a1816d0e7e 0x1f9440f87f30f06 0x504176802100a2)) (q (w 0x64208ec0311072 0x23ec33083250176 0x1e0c25183fb0832 0x1f943d1881f0fe6) (w 0x208409d896f00a2 0xbdc02580de8177 0x2d2c05d81730932 0x16144168949035e)))) (q (q (q (w 0x47423b899b12de 0xeec1de83bf00f2 0x1e8c4108091020e 0x5042c487bb0042) (w 0x20cc01888390276 0xd5c0734079824a 0x16243dd893b008e 0x1e41ec80311072)) (q (w 0x2c6a018c7a30122 0x12a430c83690806 0x1a6c61283b70956 0x1fcc2e0813d0cf2) (w 0x20402887e5103e 0x11843d180310e16 0x8c60e40798776 0x23ec4568343127e))) (q (q (w 0x4f434d84a9091e 0x20ec011c0810486 0x1fcc3c182ed00f2 0x1c2c02887e50f46) (w 0x1e61dd84610062 0x1f4460c80270e7d 0x1443f2824300f2 0x1e8c018870b0102)) (q (w 0x124410680a080f3 0x100c2e383a30a2e 0x263406e84e706e2 0x20604082430796) (w 0x21e03f8219010d 0x21c41d8bef0045 0x1b24040883300f2 0x11843c1813d0d36))))) (q (q (q (q (w 0x1443f280310e16 0x30043f9881f0f46 0x13aa011c0210062 0xc60eb836f0b42) (w 0x20e2011c0230ebd 0x29ca028c141018a 0x1f9203cc2070106 0x97c41940818656)) (q (w 0xce0198c928143 0x20205dc2cb0561 0x932040c23704ba 0x272c4af40c58612) (w 0x206040802281bb 0xbd456a83d30669 0x2ae454b831714ea 0x2e54011807f11da))) (q (q (w 0x1b643af40df9042 0x1f44a4850b070e 0x39e0118ad509e2 0x29d454882150a6d) (w 0x23b455c80e71226 0x2a5c03f8b950776 0x8428c80231042 0x25e40b740e78282)) (q (w 0xa5c03e822f04e6 0x3ec08ec95b0402 0x4ee07d81e4824b 0x8c128825714e9) (w 0x4ee09d845a82a7 0x36a0b9c1751399 0x70406d41758b26 0xc1410841d7837e)))) (q (q (q (w 0x4c43af41e58046 0xf043e8814103d6 0x8c111883303ca 0x4c6401810f0f76) (w 0x843ea807301bd 0x14fc1dd81f081bf 0x1f417e81e1022a 0x2c044148b2905fe)) (q (w 0x208406f895b0402 0x37e08780230042 0x1c2c3af808301dd 0x137439280e902f2) (w 0x20e44948051096a 0x50420f85b7062e 0x79409887d10faa 0x43c3dd80df1066))) (q (q (w 0xe32028c02108c2 0x199c1ae8a0b0002 0x26a447a87890cba 0x12a44e28447091a) (w 0x23f448d88b50956 0xf0432686530caa 0xca4162893c8003 0x1cfc41c8001083e)) (q (w 0x1f4401381410b6e 0x84230881f0fe6 0x37e20f80510fca 0xf040f885950229) (w 0x2ca403e8297053a 0x8406f895b0402 0xb1431f40df8046 0x75c13987bb1136))))))) (q (q (q (q (q (q (w 0x2ca41178297034e 0x3a601180210402 0x3be4b98a151441 0x2e5406e89cb024e) (w 0x3a43ea80e70a32 0x37c41989371072 0x1f940108821083e 0x272c07740df80a2)) (q (w 0x3a628c8b9501ba 0x247c03e838714b9 0x20b2077c02312ea 0xb143dd859307b6) (w 0x4c640f87f3073e 0x8cc19481c118f9 0xd5c03e8657105a 0x28dc4dc89a30d36))) (q (q (w 0x11ec23e83870782 0xa4409883d908ee 0x3a441980ef063e 0x200c01180211042) (w 0x16dc3ea80510fca 0x7ac41c80270fa2 0x5d2074c0df0282 0x1c943dd81d718aa)) (q (w 0x8c1948b5f058a 0xc7c14e82a118ce 0x49c073883301de 0x1f5402887e501d2) (w 0x5040f58839004e 0x4943af405181be 0xbc34e83e50f76 0x8041978b29045e)))) (q (q (q (w 0x37c401805112b6 0x282028c0230042 0x2860118c010782 0x20ec32a85c70bd1) (w 0x20cc184832b0dca 0x26c12f815314e6 0x37e02882370046 0x8640cd82ff04e1)) (q (w 0x23f45b788f681cf 0x1f437288850a26 0x29d412a813f0fca 0x8dc011852b01ce) (w 0x14405080df0432 0x20ec5db84a881bf 0x29d406288b5060e 0x20cc04082590caa))) (q (q (w 0x86401180a101be 0x1e43f2408180a2 0x2043ea80510046 0x4ec060882c80f3) (w 0x1fcc3c1812d137a 0x284013873f0fa2 0x50441c843f00a2 0x2ae453a40c58102)) (q (w 0x4419825904a6 0x12ac254843f08fa 0x207c3f98655116a 0x1f5401084610046) (w 0x9c39f87d10b6e 0x28404081411072 0xcac03c402380a2 0x8c3af80c51006))))) (q (q (q (q (w 0x24b2011c051046e 0x19f40e840518386 0x20629a8a0c80f3 0x8a050c37b02d5) (w 0x120447a40c58b16 0x160c01140df88fe 0x3be2c6802281d3 0x1c32092c0830df5)) (q (w 0x23f461f41318106 0x1c8c07887b88277 0x2cfc0e9822882a7 0x18b430585e50352) (w 0x153c07441a98c1a 0x74e1ab83b283a3 0x174a0f0c5510045 0xf1404241e591be))) (q (q (w 0xf1454f86e4810b 0x3f438687e7106a 0x24c033823714f2 0xbf44238235045e) (w 0x3022033c82513da 0x3ec49c409391a2 0x1d8417e82730126 0x243c38681a70f7a)) (q (w 0x261400381c903b6 0x2cac626406780ce 0x8dc117409394ee 0x81e57f822e83e3) (w 0x181c09884e31271 0xcac57c864d1546 0x1d8410382370432 0x1f9c4c289ed0f7a)))) (q (q (q (w 0x22644f688250126 0x2222033c2fd00ce 0x25443724093837e 0x24c04a870d078a) (w 0x1f9c0a681f1106a 0x2094359810f037e 0x24e00480671292 0x201407d82570239)) (q (w 0x1e9409f8761012e 0x143418685d115f2 0x19c4a480211846 0x1a8414387bd0506) (w 0x27cc62b40938126 0x476412895707f2 0x209408e86891761 0x19c51189ed1292))) (q (q (w 0x252404982890126 0x2132033c29700ce 0x24b41958357034e 0x16343508237100a) (w 0x204c41781451652 0x20f461185b50966 0x134a049c4af0402 0x1834402867506ae)) (q (w 0x204c3de816d0b1a 0x2bf403e882f1292 0x95c09f81bb0476 0x49c10080930726) (w 0x20f2049c7610fce 0x204c182811d8b6a 0x804049825b1652 0x4fc4ba8af88127)))))) (q (q (q (q (q (w 0x138a0f8c20113da 0x1d842c888051682 0x8bc0d381c10f7a 0x27b40338af90432) (w 0x1f410082fd04e6 0x164c35941c183e2 0x162c0f882fd0816 0x70403381bb04ae)) (q (w 0x11343f341c18402 0x8dc0738a7703e3 0x1d8404b840b125e 0x18c093882500fa) (w 0x27da073c2010382 0x1a840a280938126 0x70403180e7012a 0x97c594809281cf))) (q (q (w 0x39c0e0820100c6 0x8dc12e81f080c7 0x39c031840b125e 0x1d84100812700fa) (w 0xd4c5d240638382 0x24e04781690252 0x24aa073c85d099d 0x60e0c0818302fe)) (q (w 0x2bc20e0c05f0bbd 0x23e401141f184a6 0x84607d8514840f 0x2fac18285b30ec5) (w 0x1d8211ac0910b76 0xfbc011423d958e 0x91e2c780228483 0x8a126c2850045)))) (q (q (q (w 0x15042be42518966 0x9c644c802284ab 0x8a142c5570045 0x1554011429d8ab2) (w 0xa362a0828c854b 0x8a157c5730045 0x15042cb42b987e6 0xa2e145802285a7)) (q (w 0x2802174c5411291 0x1bc401142f58a82 0xc1e2a0838a85ef 0x8a185c541142d) (w 0x1504511432594a6 0xcc62a0845c865f 0x1f52199cb390045 0x156c01143358a82))) (q (q (w 0xd762a08c5c8687 0x1d2216ec54105b9 0x15040f543698a82 0xdbe2a086b283d7) (w 0x3321b8c9850045 0x150436140cd8a82 0x862a0802086f7 0x8a0acc54102b1)) (q (w 0x150422c416382c6 0x1ce2a080728717 0x9a1cfc5410961 0x14c01140278a82) (w 0x9ee13d802280a7 0x13d208ac5410229 0x79401143a38a82 0x2fec16284a48047))))) (q (q (q (q (w 0xd843468b8283cb 0x23440b843bf886e 0xf1e1e089b8878b 0xc1a1e4c5b30f7d) (w 0xc1e1a4838f092e 0x4b44778b131359 0xe7c24d872f01de 0x1d2c1dd87a9036a)) (q (w 0xc1402787aa8693 0xc143d5404f88fa 0x1ed413c86fb027a 0x4f402787b8827b) (w 0x13e24984a90d36 0x4f61a4847d0776 0x31c4f7821d138d 0x2d54077830105fe))) (q (q (w 0x4f43df85b30e96 0x11f4254869b0c22 0x1eda1a4c3490776 0x7451d83cb818a) (w 0x16cc1a486fb01de 0x1a3c47e813d0f7e 0x4f61dd847d0952 0x64405e80250381)) (q (w 0x31d45aa8c3f076a 0x195c30888fd13c6 0x4f434d868f0f56 0x1eb43b487b30952) (w 0x2443de847d0776 0xeec25482e70e96 0x963a5809108fa 0x23f40b6846d0769)))) (q (q (q (w 0x1a6c3478b130c22 0xeec01287b10952 0x3a4012c47d0e96 0x16cc074413d8042) (w 0x50402780250f7e 0x4f423e83bb004a 0x81c10c81a4804b 0x13e0748525042a)) (q (w 0x13c1748b4b0281 0x2a3430f413d8b0a 0x4f609e830d05d2 0x134428641c1809e) (w 0x86410a81c10a76 0x7e405241c18a4a 0x32a42e941f98332 0x218445a85a50abe))) (q (q (w 0x1f0419486510caa 0x14ec26d87d30232 0x86450883bb0b76 0xc5c09e84ed061a) (w 0xea09ec2a90a4a 0x854103403b858a 0x3a409e8525034a 0x25c209ec219027a)) (q (w 0x265c0b741a58ba2 0x1a3c4778422840f 0xe641f3849f01d2 0x19b433e838d067e) (w 0x21041db8a2b00b6 0x7423087ad0ed2 0x23ba02dc3c101de 0x23f43478a370282)))))))) (q (q (q (q (q (q (q (w 0x1e3a02dc0ef00b6 0x9ac12f87ab03b2 0xf0c03f86fb046e 0x3a447780c10776) (w 0x1ee406287b7036a 0x1ea43d6876900b6 0x16e077801d01ea 0x7402d83570795)) (q (w 0x2b5457a405b81de 0xfe40d281e683b3 0x7d60fa881c842b 0x7d2173ca471039) (w 0x85c3408387072a 0x1ddc253868f11fa 0x3a4077881918b6 0x67425f81a3018a))) (q (q (w 0x235423e85bb0342 0x9145da41f58f96 0x126c572433f846e 0x6840d181f5063e) (w 0xea403a41f591aa 0xea63bb87b50693 0x16543bb80b314fd 0x79c16f8471070e)) (q (w 0xc3c25084bf042e 0x7d4261834b069a 0x6740d0881911aa 0xb9c42c40b38346) (w 0x1ed45e581af173e 0x2a0423e88190166 0x14340f781a1060a 0x6740d181e705be)))) (q (q (q (w 0x235426181f5097e 0x16441d440b3904a 0x11f441280b30b26 0x7d41828a8111aa) (w 0x2ce0d081a3033a 0x1ed40d7833f10b1 0x2cc2c285891032 0x14340f381ef05be)) (q (w 0x68c0fa83051502 0x130c0d0819d097e 0x2cc61780e88167 0x7d60d1819d0342) (w 0x6740d180b3185d 0xf0440e42e78342 0x31219fc3bb0982 0x6840ce81a3185e))) (q (q (w 0xe1c0e940b38166 0x12ac34788fd042e 0xb9c077877718b6 0x12fc19f80b31032) (w 0x7d40d181a1033a 0x67610681f68167 0x20f20d0c6bf0a65 0x6245cd41a38682)) (q (w 0x7d623783f683a7 0x29f210bc2e51175 0x1d6a172c0b3062a 0x82173c857137a) (w 0x2cc1a743158d16 0xd2e0598454867f 0x26d21a6c0b311d9 0x2cc008434f8166))))) (q (q (q (q (w 0x3e059800e8023 0x2862005c0b30015 0x2cc3c243a98166 0xeae05983aa8797) (w 0x12721e6c0b312dd 0x2cc34b43d38166 0xc96059832487cb 0x28821f3c0b312d1)) (q (w 0x2cc53b43ef8166 0xfde0598a7c87e7 0x2c9a1fdc0b3160d 0x2cc5c644018166) (w 0xb8e05982e2880f 0x2bd213cc0b304f1 0x2cc5c244098166 0x10660598b10881f))) (q (q (w 0x53220ec0b31539 0x2cc1b9414d8166 0x3f605980fc86e7 0x140a1ffc0b307fd) (w 0x2cc06e44218166 0xe8e05983a281bb 0x2ea059c0b303b1 0xdb408940bb81e2)) (q (w 0x1fa078c39d0222 0x21fc23e8ab9154e 0x12ac25387630776 0x31420ecc43f01aa) (w 0xb921b6c7eb01f6 0x1f0a0b9c1730622 0x184412f89b112b6 0x1f404186870e02)))) (q (q (q (w 0xcdc07d80470d8a 0x16443f542e58676 0xea172c73505ca 0x2e5426d83d31472) (w 0x31201dc5190a76 0x1c0412f895b004e 0x1fac023807d0106 0xcec19b82e50b22)) (q (w 0xc4633a8b3a85cb 0x1fac07d8c510d06 0xb943ca8591073b 0xb963a88339066e) (w 0xeec26d82750e01 0xee41d984c90106 0x314434186751106 0xcf419c833701f6))) (q (q (w 0x1d4417287ef0fd6 0xf4e2dd827581de 0x1f0c02c85b30fed 0xb9413a82e907a6) (w 0xf4e59d875084eb 0x1ab433b8339066e 0x6bc19b833d099e 0xb943f782750f2a)) (q (w 0xce419b831084eb 0x1fc4122832d0ca6 0x1fd4162875104ea 0xcdc2c3839c85cb) (w 0xb943a887950672 0x1fd2172c7950fae 0x2acc21f85b301d2 0xcec19c83370782)))))) (q (q (q (q (q (w 0x1fac17283050fee 0x3ba188c2750fe2 0xc4418287f70b66 0x16ec07742e585ca) (w 0xb9617287c30623 0xf4a1cec36d0ea1 0xb941ce86830cea 0xb963ca8339066e)) (q (w 0x9b619d833704d9 0x210219dc6751081 0x24244f043d38cee 0xce419b81410fea) (w 0x9d43f887ef067a 0x27842c387f48847 0xcdc420867312fa 0x1fc43f7833d0672))) (q (q (w 0xcdc1e9444d84ea 0xf4e13a87f10672 0xee433988d70739 0xb9419c888900fa) (w 0x133c0d3844d0846 0xcdc19e83d30d5a 0xcec34142e58fde 0xce419b875106da)) (q (w 0xb942c882750fe2 0xb962c487f484eb 0xcee13a82470f59 0x16243f5826d0fe9) (w 0x9b613a87ad0b2a 0x144c3f889d705c9 0xcf419b81e700b2 0x16ec3e182750f5a)))) (q (q (q (w 0xb9619d85b30fee 0x2cec33988d704d9 0xce419b82e50f2a 0xcec3f782e90ea2) (w 0x9b613a87ad0b26 0xa240c58145030d 0x28ac03b418b837e 0x7ac1e08249013e)) (q (w 0x212c33b86850daa 0xd5c26682910d5a 0x2a441ad84dd06ba 0xcd405b85951772) (w 0x62c3b6876f0282 0x16ec0d381bf036e 0x8426382e90512 0x1514436407784da))) (q (q (w 0x6de1e084dd07b6 0xd6c0a08bb903d6 0xf0410f41eb8b2a 0x9261c3807d046e) (w 0x2a6c444822f0a26 0x1dc0f5820103ce 0x1e203bc4c705d2 0x4d40b640798bc2)) (q (w 0x9e429e41358112 0x50c010824683d7 0xa46640816a84eb 0x16ec03b81170f9d) (w 0x16543df407798be 0xf0403242e5858a 0x18bc43486770d7e 0x173c57981ef0456))))) (q (q (q (q (w 0xb7c0d788e30b0e 0x20c419a82e918ae 0xb7c3b180910b66 0x164419a82e918ae) (w 0x1b82032c5b30f7e 0xe1c239843706a2 0xab42c38b2c866f 0xb7c0ac81af0673)) (q (w 0x16444188033020a 0xcee2d983350ec6 0x8ac0f783370a21 0x2440b6860d0c5a) (w 0x32b219bc127035e 0x11cc12c843709ae 0xcf61008a9b125e 0xcec19e833705bd))) (q (q (w 0x20c421c83350ec6 0xba401085b30f7e 0x28fc47a433b8b22 0x4ac2ea8447174a) (w 0x209c3c5874301ee 0x17b21aec26d0122 0xd7418187e905ca 0x540b68647017a)) (q (w 0x18bc45a860f06ca 0x2cb40f780910456 0xfa42c3833f06f6 0xba43458335086e) (w 0x6bc01084390676 0x16cc3df85911062 0xea41dd810685cb 0xfa423d837b0a0e)))) (q (q (q (w 0x244172835f067e 0x1644174868b066a 0x16cc3b180210676 0xd76100837a85cb) (w 0x302a1b6c2c311a5 0xb7c17281050b0e 0xcd4460833b06ba 0x1d8a172c0650b66)) (q (w 0x16cc08081590672 0x1fa414d87628673 0xa6e20382670e1e 0x141c17e89ed185e) (w 0x1a341ba8a1b0a7e 0x6bc19c843706c2 0x2d2c2d988310872 0x11ec004859105d2))) (q (q (w 0x8419a814507e2 0xd841e780968673 0x3f421b813f0a7e 0x27b40688081185e) (w 0xb7c100829703ce 0x240a283f10672 0x840328b4b05ca 0x16441748439066a)) (q (w 0xdea032c5b30f7e 0x1940068205028e 0x1962ca83350042 0x2c429f88a1086d) (w 0x143462b808101fa 0x1e941f8859105d2 0xd744f680d10012 0x842ca8335052e))))))) (q (q (q (q (q (q (w 0xa6c05883be85cb 0xba44188b4b0f1a 0x45400487a50b22 0xbf44f6837b01a2) (w 0x16cc2ca87bf066a 0x2c617282df0042 0x303a054c0a90235 0xb9416f838700ca)) (q (w 0x16cc3b180b111c6 0xd2c08283368163 0x6bc15680d18e52 0x83c42f411b871e) (w 0x1c3c3f4834b0106 0x97c11b825d067a 0x46c16f8b290066 0x161c41885cf165a))) (q (q (w 0x23043b18591096a 0xcd40588127028a 0xe441c785950f7e 0x1922058c5b30042) (w 0x47c305854710c2 0x16cc09387630e2a 0x2c605880548237 0x1efc032811b01a1)) (q (w 0x62410082df0b2a 0x2c4102802112d6 0x12d42d985911062 0x3462c38b2d066a) (w 0x8ac31788b5094d 0x34423c847d0122 0x6bc0f780650042 0x80416f85911062)))) (q (q (q (w 0x16543df83350162 0x3462d987630b66 0x1e6425385470c75 0x238a08dc2cb01d6) (w 0x131c1748315056a 0x20c20c4c97d10c2 0x1940c4829b8b22 0x161c59680d10b66)) (q (w 0x6bc14d40d18c56 0x16543df80d10313 0x2c42d9820105be 0x6243df40d1866a) (w 0x16cc10082df0b2a 0x8aa14dc3350162 0x7bc068829b07ea 0xcd42d9820105be))) (q (q (w 0x151c43c40d18162 0xb1411588530c56 0x309456e8a8a8537 0x2441c380650e1e) (w 0xcd4058820105be 0x1fa2156c5b301a2 0x14f4596826b0536 0x27ec1dd81890b0e)) (q (w 0x1efc0328c0f11c6 0x141c1c381ef0b2a 0x2c410082df0122 0xab42d980d1066a) (w 0x244a032c5b30ec6 0x1bf412f8a9715aa 0x16ec28c85910106 0x2c60a0807d00ca))))) (q (q (q (q (w 0xc2c1a28361086d 0xdd421b40d185ea 0x2bc068834d0756 0x8cc3b781df07e2) (w 0x5042dd825713e2 0x9c548807b0b22 0x8403284b500e6 0x8cc26b843681a3)) (q (w 0x240c38c82370696 0x25cc23e846f02ba 0x20c37e80d10812 0x1cc03e80210a16) (w 0x12d45488595073e 0x164462f84dd00ca 0x2c461c81411772 0x263a068c5bb0e9a))) (q (q (w 0x2aac23c818988fa 0x8c411985070392 0x317c26e80270042 0x8ce28981411772) (w 0x14bc5ec811912b9 0x2ee4119823704b6 0x144c62f85bb0282 0x141c0c480d68467)) (q (w 0x95c4f882310ede 0x144c04186fd0466 0x164462f84dd01a2 0x2ee403e80210b2a) (w 0x1d340588c390282 0x35c0a440b18b76 0x2fac16f40d188f2 0x2c605880d78b76)))) (q (q (q (w 0x34a0a4c0910c95 0x62603e864b1482 0x10dc283847306f5 0x1941a2835f05ea) (w 0x219a119c0210f4a 0x1d6c3ae876109ba 0x1e8428985190122 0xd4401b888905be)) (q (w 0x8cc1a783ef086e 0x16541c7838700fa 0x1942c882e90b0e 0x8405887a50312) (w 0x76c1828c268467 0x2a0edc039038a 0x29640ed803f0612 0x102201fc07d05be))) (q (q (w 0x1ec01f813f0612 0xd2c216842b1576 0x1f43d281890466 0x2a3c2ca8021071e) (w 0x194058859105d2 0xb7c0ed8a588467 0x9ae03e800906ba 0x29640ca823502f5)) (q (w 0x4fc0e4423580fa 0x8d416f81c99112 0xd2c1d5838104d6 0x11c42ca807d086e) (w 0x126c03d846f069a 0x16441748a8f0466 0x841c780650162 0x21640d7817c84d7)))))) (q (q (q (q (q (w 0x48414f82fd03de 0x5e411b826f003e 0x2c4c11a8195015e 0x22a40e482df14b2) (w 0xd7c1bc837506ee 0x124c03d826b085a 0x8cc238849b069a 0x16441748595151e)) (q (w 0xe3c058807d00ca 0x24420b41958042 0x2a6c0e182e88393 0xfa119c8891482) (w 0x76a01fc5950696 0x10dc1f480e30242 0x66c1878221007e 0x2a3c2ca88f1038a))) (q (q (w 0x19417489430a16 0x25ac11982df14b2 0x1f405881950042 0xae2c8802b006e) (w 0xde218835f07cd 0x10419f83e907cd 0xba44a180370072 0x2964032802b0b22)) (q (w 0x844b5823305be 0x52403e80b1032a 0x6544b5823305be 0xae03e80210162) (w 0x34a01bc96b03a5 0x1f432581871112 0x724048823c8073 0x161c217843501fe)))) (q (q (q (w 0xc2453784010b22 0xfe52c834d060a 0x1e940808a8f031e 0x51414b82df096a) (w 0x28c401b838f0072 0xde01580650042 0x11f4020c44f0235 0x11dc1cf874d188a)) (q (w 0xfc406781090202 0x840a08bb90ede 0xde01580370b76 0x1c40e48a550479) (w 0xb9c0d78b1314de 0x39458985910b0e 0xcc16f81270216 0xeec0158037020a))) (q (q (w 0x2ae4134800a8163 0xc140bd80ab0162 0x1f401982df14b2 0xdc0158029020a) (w 0x840a1807b00ca 0x50c11a8065061a 0xa4082803305be 0xa601080370056)) (q (w 0x2ae010851f168d 0x2ac014847100a9 0xa617c802100ca 0x84014843308ed) (w 0x7f401f40ab8056 0x414085800906f6 0xa44c8803305be 0xdc03280210156))))) (q (q (q (q (w 0x9f408f40298056 0xfe13681290bc2 0xfc1368ba50081 0x2644044833f06ca) (w 0x1d3462287310532 0x1f240138aab073e 0xa40a08bb90eda 0xdc00a810b020a)) (q (w 0x1942dd80210056 0x35c10180548053 0xae01080290722 0xac1028c731491) (w 0x19401080290722 0x25d44f684088053 0xcb2015c201027e 0x17b4115403793a2))) (q (q (w 0x7c01b824515d6 0xde2ca8591060a 0x103201fc19903f5 0x138c1598b3f00ae) (w 0x9b4308864513b2 0x120423f89de80ab 0x11b464b40ab84da 0x24426f83b908d2)) (q (w 0xffc04c8ab88163 0x1f4093802a8133 0x71a067c4e313b2 0x34e20f815317da) (w 0x86a06bc47d04c5 0xdb207fc5e50b22 0x5144db410181d6 0x4260a28c38820b)))) (q (q (q (w 0x301c044808f00f1 0x3ec4ec860b11ae 0x1dfc05b80ef1002 0x1ee43ae812708c2) (w 0x1e61368109020a 0x2002044c0fb013d 0x50441a808901de 0x1e40b6860b11ae)) (q (w 0x20ac3ae8145024e 0x31408481050f72 0x24fa03cc1451872 0xa3c5dd4089846e) (w 0x98a05bc2b900f2 0x2dc39e89b110ea 0xae403c847708fa 0x1d7407d88350f9e))) (q (q (w 0x1ee40a080ef1002 0x142417e40b7848e 0x2dc004827102c6 0x3403c82b908f6) (w 0x1d2082cc39016f 0x2f3c10a80ff0ca2 0xba43dc88e3061a 0x161c41a80b70b22)) (q (w 0x1f8c182806481ff 0xa0c13980b701fe 0x3fe08280d9050e 0xd2428689231069) (w 0x42623e82010ba2 0x1c8c41a83cd16f5 0xc345e78a830692 0x266c13988e30f72))))))))) (q (q (q (q (q (q (q (q (w 0x250438487e308fa 0xc143f1810905be 0xe1c07f880111c6 0xa0c23d847d0f72) (w 0x3640828971050e 0x3400480cb1462 0x73a006c0b700f2 0xb8c1c287230776)) (q (w 0x216411b81ed0b5e 0xd8c60381cb15d6 0x16242c284fb0f72 0x32e0f7880105be) (w 0x3fe1a481750f71 0x2f3c02680cb106a 0x200417e830903fa 0x1c243f183ef0012))) (q (q (w 0x25c423e88e31282 0x11ec1c3829705be 0xda026c0b700f2 0x161c20a82fd03de) (w 0xc1402685950052 0xa5c16f80b711c6 0x34a01bc079001a 0x3fc41a80cd0b12)) (q (w 0x2dc004879f08de 0xfb419f83f11002 0x1e7a026c0791322 0x7f45e7804d08fa) (w 0x1f8c00682fd0612 0x238c03c8037060a 0x164c415404d816e 0x3b4054815f0f72)))) (q (q (q (w 0xcfc1c380cd0e46 0xb7c400830708f2 0x1f8c5e7875d052e 0xc34184833104aa) (w 0x1e4471804d060a 0xdc1f683f1016e 0xde082800d801a 0x138a026c1af0175)) (q (w 0x2aa03cc075109e 0x169c2538cb3052a 0x181c1b388610d1e 0x236c4de86cd0c16) (w 0x1054054c0fb13b2 0x2ae41a87b91036 0x177a002c26d0009 0x9b42f040b784da))) (q (q (w 0x32e13689a88177 0x1982066c26d0cbd 0x9b447a40d384da 0x3fe136878881db) (w 0x2d72082c26d09c1 0x9b44d0410984da 0x46e1368ba48217 0x17e2090c26d0271)) (q (w 0x9b4224412984da 0x3de13680f68273 0x121a060c26d0181 0x9b4274414984da) (w 0xc6136803082a7 0x282000c26d0001 0x9b406f40a184da 0x24e136809281bf))))) (q (q (q (q (w 0x2a12078c26d01e1 0x12e4018415f821e 0x58e22082d48063 0x5d607d8b9d13b1) (w 0x5ee20983d10ec1 0x3c20c3c24108ed 0x3ec27940f18596 0x68a0c7c8070ec6)) (q (w 0x23f434784ab0b12 0xf0c04d83eb14b6 0x26e0c787bf100e 0x293a069c0d30d69) (w 0x2b6c2534095812a 0x195446e88b5084a 0x6c050418f8c9a 0x1a1408980b9084e))) (q (q (w 0x19fc32185fd0c1e 0x5c090401b81d6 0x5e02b81130172 0x41a050c25d02e5) (w 0x110448340b98782 0x10fc4d5417386ae 0x6661018b98832b 0x37a0e2c20105bd)) (q (w 0x22d409a89c50216 0x120c3c588270c1e 0x72655c89ee81bf 0x7a0e5c44701d9) (w 0x97c16f41cf848a 0x14334838c83a7 0x32e065849e800b 0xb7a0edc25305bd)))) (q (q (q (w 0x744159413f827e 0x267a0e8c1af0dde 0xb2c00d811f0126 0x1db43e4815b0082) (w 0x6e2dd839f06d2 0x269a020c3bb0dd5 0x94404c40938182 0x129c00c80f0823f)) (q (w 0x191434781130562 0x1a1c46e81330bfe 0x6611688db07c6 0x33a078c0cf05bd) (w 0xb7a089c329109e 0x53c253402b8056 0x17fc3478111002e 0x6434388dd0c22))) (q (q (w 0xb2c11688db120e 0x6606781e2802f 0x1a3c06a83030e21 0x1c9c60f80190c0e) (w 0x1c4c394810f0e2e 0x43c127803e8033 0x33e01b869e807f 0x8aa088c25303f1)) (q (w 0x7aa099c18102fe 0x3ec02d414f84be 0xf0c0ca8c0880b7 0x5fe64384e282b7) (w 0xd6a0cac23105bd 0x3bc1ad41e38b22 0x3120fdc0fb03f3 0x122c25442018042)))))) (q (q (q (q (q (w 0x4e40a44203877a 0x80c16685e30273 0x37420883ee842b 0x86e16e8b95067e) (w 0xf5c254847d05e9 0x146462080870786 0x32a455c4087866a 0x70432a8a7b116a)) (q (w 0x21a110c075098a 0x1d41108655116a 0x1ea437e83c3066a 0x21e2dd85930fa6) (w 0x2ae45678b8b14f5 0x14640e08451069a 0x21c10083350383 0x22d443140878b76))) (q (q (w 0x61e086550002 0x9c398822180ea 0x11842e085930f52 0x1f3c3e987c90402) (w 0x3142dd8335010e 0xe1c33c8a6a810f 0x2fac122812f18ea 0x21c5ec42318782)) (q (w 0x127c41a4087818a 0x12ec4df423384c6 0xf0c4fd42358972 0x165437e87c50106) (w 0x1ea406d81d7012a 0x142c1c385bb0fa6 0x21c17485190c3e 0x2aac153831e812b)))) (q (q (q (w 0x86c4aa827908e2 0x8f61d1851900fe 0x97c37e80831849 0x193447e8027047a) (w 0x4f44a187d300ea 0x26430f8199012a 0xba428c850b070e 0xb7a04ac5bb010e)) (q (w 0x1f3c17480770462 0x1dc03a87a880ef 0x170401387310002 0x1f240108bb908c2) (w 0x16ec04380950f9e 0x26c3874077866a 0x26e12c8a80812b 0x98a03bc07717b1))) (q (q (w 0x3bc1ad87c51102 0x21c62c84a500ee 0x8c603b80ee8333 0x1f1c233846b0331) (w 0x8f663a86788333 0x12f45d581e512d9 0x16f41788231048e 0x98a0ccc0770332)) (q (w 0x1dc12342418d1e 0x114c0b489a6849f 0x1d20b4c43f0782 0x1f4c07d843f031e) (w 0x3bc12787a906b6 0x63e093819900ee 0x9464c88b950649 0x94e4af82a50c3d))))) (q (q (q (q (w 0x245c39e835702d1 0x9a6373832884ab 0x1cbc135c1fb12d9 0x4c456426d8a4e) (w 0x16c11b825904be 0xc741ad825104a6 0x126c147831b030e 0x6d4162826a8027)) (q (w 0x19d41ca426b907a 0x3ec1ab84290d06 0xe1c41788350f7a 0x9c656c886284df) (w 0x237432b868f00ea 0x9bc21f83a10d0e 0x11e40c383d906b6 0x9ac24d828f0026))) (q (q (w 0x4b4178824f04da 0x21c0938199031e 0x22d4065401380ee 0x1954223844b1236) (w 0x137403a82690ca6 0x1f1405440cb8782 0x1f1c3e480ef06b6 0x4643e982470f52)) (q (w 0x2a603b8013048e 0x2fe25280bf02d9 0x97c489803b1531 0x32a0c3c13d0a32) (w 0x61c22b85bd1012 0x24404182df1892 0x79405f84a51186 0x21c62c824717f6)))) (q (q (q (w 0x20e03b80130152 0xd34512825308e9 0xbdc5ca807f03d6 0x54c3a040a98a32) (w 0xd6c155847d0936 0x20c009816d01de 0x20bc3c3882300ee 0x2fe12787bd010e)) (q (w 0x244098814f05bd 0x20c28c82f7017e 0x27c3db40bf80ee 0x182c46b807500b6) (w 0x181c32680ef06b6 0x7e2098c08700ee 0x5ac03b815380b6 0x20c00980bf0262))) (q (q (w 0xf041c140bf849e 0x236c1fe823306a6 0x20d43de835702ea 0x11840438823105e) (w 0x19d405f824f0106 0x5ac303868f0c1a 0x28dc41541318026 0x4c40bac43f013e)) (q (w 0x182c30388d70d1e 0x3bc1ad805b02d6 0x20c1278013010e 0xa42041c0bf00ee) (w 0x20f43df82c503f6 0x1dc009824f0106 0xe5c02f80048027 0x3e4002ca5b0772))))))) (q (q (q (q (q (q (w 0x1f145d7834880bf 0x464118835b0fa6 0x16dc12780130f52 0x20e27780138026) (w 0x126c129831d0135 0x1ccc18d8251051e 0x26e3e08127025a 0x182c46b809f03f1)) (q (w 0x26c127815302d6 0x1f9c3e085b70fd2 0x20c03b80870fc2 0x2a1c0b440838026) (w 0x26f204dc0ef06b6 0x7e405fc43f0182 0x20c3f182130136 0x1f9c3e0877100ee))) (q (q (w 0x4e00980870fc2 0x1de3e985b71079 0x332041c08f0139 0x19d433483b706aa) (w 0x5bc1d2860d071a 0x26e0a08012811f 0x255204ec72d08f1 0xfda060c5191286)) (q (w 0x273418b825b0626 0x3ec0f140cd82f2 0x31140668c408233 0xd6c3e2815b0036) (w 0xcd43e9810f0b22 0xf0c0e08c408037 0x342066c33505d6 0x12241c380ed03d2)))) (q (q (q (w 0x12a41da847d091a 0x19d434789c5019a 0x2d545f5860d0c0e 0x9c398801b05be) (w 0x4642dd87c90fa6 0x1614062820108c2 0x6c087839e8037 0x284397401b818a)) (q (w 0xbbc30040cd818e 0x1d02068c3c502e2 0x2ba41e340ed8632 0x5040d181c7070e) (w 0xc6412a411986b6 0x50400d811901da 0x20da076c35b024e 0x3ec0768a650632))) (q (q (w 0xa8a076c0ef06b6 0x3b408cc8c30632 0x3b609685b70b76 0x3b40da83190e5d) (w 0x1da076c10f025a 0x4c60a08225013e 0x28dc514840301fd 0x8cc1e0835706a6)) (q (w 0xd6c00d882f1046 0x6c1ad814102ea 0x20ac04f883481ff 0x235c33a868f01fe) (w 0x2764305860d0c0e 0x6c077835b01f6 0x2b6405f40ff8282 0x1da407787bd06b6))))) (q (q (q (q (w 0x16f407680ff0f6e 0x6c08785bb0282 0x34604880d0817f 0x3b6087834705a5) (w 0x33608780fb0199 0xd0405080170031 0x1dc0d883590f16 0x50400d825103fe)) (q (w 0x49c12e85b70b7a 0x3bc1ad812d019a 0x6d200bc0bf0b76 0x49c08c801704a2) (w 0x16ec05f825d021e 0x43c02d8baa802f 0xe6a00cc0ef06b6 0x16e0a082251726))) (q (q (w 0x53c1288aab012d 0xc4c17b88a30166 0x4c428c8319152e 0x50400d8b0304ba) (w 0x129203bc0ef06b6 0x3bc1ad8077013e 0x235c347805b00ef 0x640b5860b0c0e)) (q (w 0x6c12e80ef002e 0x5e05f85bd0b76 0x31645fd8091165d 0x6d42b58b2e80b7) (w 0x59c39740a1844a 0xc642578237122e 0xd6c050861f0152 0x6c087805b01de)))) (q (q (q (w 0xbc4179801905be 0x16e2de85bb025a 0x662de85bb0031 0x16f45fd892501a1) (w 0x2a41338be48143 0xd6c098861f0153 0x6c08780a10622 0x5ac30588d70b76)) (q (w 0x5c02d82df0032 0x7840604017817e 0xbdc12e814f01ba 0xa4c09440198a32) (w 0x6bc04682b30562 0xf541d8405780ae 0xb6407181790336 0x1dbc022837303ba))) (q (q (w 0xfc41f48431067e 0xa2405c89430856 0x8401383350052 0x57438c803f05d2) (w 0x1f340a087d30f9e 0x3ec1ad80e50036 0xccc08780170f52 0x246c30e403f802e)) (q (w 0x5bc1d2860d070e 0x43c17482d30052 0x1f4c00d87cd09ba 0x269a022c0170282) (w 0x3bc1ad87c506ae 0x1f3c175803f008a 0x5c0a0801b0f9a 0x5e402582d8807f)))))) (q (q (q (q (q (w 0xfc41f48a45067e 0x1cc05c86310696 0x84013802905d6 0x5043e987cf09ba) (w 0x1f3401f82df035e 0x3ec1ad80e50036 0x43c3d480eb0e32 0x9e00b8333002e)) (q (w 0x19140b5805702dd 0x119404740458c22 0xe94201839900c2 0x2fac43b8bff0c8e) (w 0x1f3c3e4802705d6 0x1ea401f82df035e 0x6c00b87cd021e 0x3045028912804f))) (q (q (w 0xcd428c861f04ba 0xfe0a082e90042 0x6c07587190666 0x5c013810f0f52) (w 0x1fc1dd89fa8097 0x2ff412e8029070e 0xfc30f80ed1156 0xfe0a082e9066a)) (q (w 0x20c03e8ae100a9 0x3bc308835b02de 0x1f3412e80770d0e 0xfc025810f0f52) (w 0x15600d8017004e 0xacc0fb800304fd 0x176c2f286230c66 0x82c15f82c90c16)))) (q (q (q (w 0x2d3c4698b550c8e 0x15416f81af17d6 0x1db43e4804b007e 0x43c3d4801b0f9a) (w 0x9c00b81410fa6 0xe0a00bc3690007 0xf0424f8357046a 0x24a00dc43d0876)) (q (w 0x3bc1ad8c3d087e 0x2b4c3ad874d0e8a 0x1d82013c003152a 0xc00b802701d2) (w 0x64054806c804f 0x9c55b8abf009e 0x132001c0170006 0xb7a00bc6870c8a))) (q (q (w 0x70c16f4019837e 0xfe0dc82de804f 0xb7a025c22f05bd 0x97416f404d84b2) (w 0x15612b82de809f 0xb7a02dc8f705bd 0xfcc16f4061865e 0x1ce0dd82de80db)) (q (w 0xb7a03bcaa705bd 0x27dc16f4083925e 0x23e55482de811b 0xb7a049cb2905bd) (w 0x1a5416f40a1925a 0x2ce111861e8153 0xb7a05fc28905bd 0x102416f40c1941a))))) (q (q (q (q (w 0x34655182de819b 0xb7a06ec41d05bd 0x45c16f406f80de 0x3b60f382de81c7) (w 0xb7a07fca9105bd 0x29416f405980b2 0x2b611180ac814b 0xb7a070c0e105bd)) (q (w 0x8ec16f4117839a 0x4a60a682de8233 0xb7a096c3f905bd 0x9ec16f40fd81fa) (w 0x53662b82de8263 0xb7a0a7c42105bd 0xcc16f4153923a 0x20604082de8067))) (q (q (w 0xb7a028c05105bd 0x18c16f406780ce 0x56e0f882de80c7 0xb7a0aec1d705bd) (w 0x76416f41118222 0x5a60c582de82cf 0xb7a089c11305bd 0x13c0254171830e)) (q (w 0x16a45c886dc82eb 0x3bc3a9418789ba 0x1d741b48187087e 0x4c209875b0ec2) (w 0xda20c5c2a90006 0xea0c7c0030026 0xc9a03bc31b00ee 0x8dc55781af14b2)))) (q (q (q (w 0xee18d803b00ee 0x5c407781670039 0x1cac03a8655116a 0x104c0c5818f0076) (w 0x1d843ad874f0552 0x7201dc0030026 0x2cc07784af0dde 0x1d4326884b0076)) (q (w 0x62c0c7874f0552 0xc00987610eb6 0x4e0018013157e 0xee21f804110c5) (w 0xd2020c0ef0039 0xd626e88910cae 0x1f6a009c1410025 0xc203bc7e90b6a))) (q (q (w 0xc04340318876 0x22dc01d40878026 0x2ae454040b380ea 0x21a0b3c13d0296) (w 0x72009c0130b0a 0x26c3a540878466 0x63a001c0130006 0x91c00140138282)) (q (w 0x80c09c40038026 0x25604a88308027 0xa04dc2ed0005 0xa407b4139860a) (w 0x1b24543811b0c22 0x26fc433898f0896 0x1c1c3ee877109ca 0x1d3c3f387ab0e66)))))))) (q (q (q (q (q (q (w 0xc3c1c381390fc6 0x3b40a685110a26 0x3de00181c505d2 0x4c427f83910685) (w 0x314c0258093007e 0x71418082ff160a 0x68208dc003029a 0x8dc265884b0426)) (q (w 0x10c0ca8185034e 0x1f84029866509ba 0x4e430a87e30fce 0xc0e284610b82) (w 0x6cc48141418136 0xac0ca8143046e 0x1f9c3f0805309ba 0x3dc0a0811b0fc6))) (q (q (w 0x2432029c003038a 0x12c37f823702be 0x1374034815d0142 0x43c07187e70fc2) (w 0x14e00181c500a6 0x23f400e802914d5 0x26fc43386bf06ae 0xa442f406989ba)) (q (w 0x49c049801d046e 0x1d7420a837b0226 0xc8c0e287b9001a 0x1844078400d8006) (w 0x14c401486c9100a 0x11cc1e082370172 0x1ef403387610126 0x14441c3800d00d2)))) (q (q (q (w 0x71417480ed0a26 0x1cea033c00300a6 0x1edc41788170442 0xc3c006806700d3) (w 0x1184174814d0b82 0x102006c00300a6 0x2002033c9d706ae 0x3bc3ae84150226)) (q (w 0x28600183230f72 0x7421f83571371 0x144c02d838701de 0x16e00180670782) (w 0x741ab80e701e1 0x18c02180ef034e 0x71402d87bd0ec2 0x28403480030142))) (q (q (w 0xc3c30a8665030a 0x3402984610b82 0x1efa02dc09b0006 0x276c24f80f10b8e) (w 0x212c48d88b509b2 0x193432986550c0e 0x46411b832b0142 0x3bc14e801d05fa)) (q (w 0x3402d814d095e 0x360018053038a 0x144c64e82490095 0xba407681690a22) (w 0xc00680e3038a 0xe52006c00d048e 0x1d3c3f080f11202 0x14e00187ab0fc6))))) (q (q (q (q (w 0xc1b780d90349 0xe406880cc80b7 0xecc1dc89d300fa 0x5aa01cc003038a) (w 0xe41ab8c3d090a 0xcac326860711fa 0x4640938145046e 0x14c02d82fd0612)) (q (w 0xe1c09c8587003a 0x53405f851101fe 0x340e282e901da 0x162400680e90006) (w 0xc3c001400d801a 0x14e18180028073 0xa02dc2810005 0xbfc0014067849a))) (q (q (w 0x2fe184800280d3 0xa066c1fd0005 0x71400140d1840a 0x39e0a3800281c7) (w 0xa076c1450005 0xbec00140f78286 0x46e17e800281ff 0xa0a0c28b0005)) (q (w 0xc340014143850e 0x51e17c8002828b 0x185a0aeca490005 0xc04001415f8136) (w 0x62e4b8800282e3 0xa030c0610005 0xfec001408d811a 0x6563378002831f)))) (q (q (q (w 0xa0ccc3e10005 0x26c09040938126 0x66e62680028243 0xa0d0cc210005) (w 0x103c00141a586e2 0x6c627f8002834f 0xa0d9c4190005 0x16400140dd81ba)) (q (w 0x386070800280b3 0xa09fc13f0005 0x46400141b58726 0x4a609480028233) (w 0xa0dcc37b0005 0x26c1be415782ae 0x6fe12580028377 0xa096c12d0005))) (q (q (w 0x53400141318262 0x53e0a78002829b 0xa0a9c1530005 0x14400140338066) (w 0x7064f6800280a3 0x672031c0630005 0x444001419d8136 0x5a60b480028223)) (q (w 0xa0e1c2750005 0x3c4001402b8056 0xe089800281e3 0x11202bc09b00ad) (w 0x35439740458136 0x61a04dc7bd0f7e 0x1d6c3b08413087e 0xf7c41740d58eba)))))) (q (q (q (w 0xe84477843f0ec2 0x1941694113803a 0x2d20c3c2e900b2 0x287c190816502c2) (w 0x125406e8152816b 0x77c05a8279014e 0x3f4008818b0096 0x6e40e0840b01b2)) (q (w 0x61c00640b58056 0x54e0da895881b3 0xcac3d589d90e9d 0x1bca0b0c6570c22) (w 0x3bc00e81610d36 0x13c0e9804d02a6 0x49c07b8119046e 0xa140d0404d8236))) (q (q (w 0xfc0988bf5032a 0x3f41f2804b0106 0x36402680670282 0xfe071800d0222) (w 0x6c2026c0bf1501 0x252033c0e3016a 0x19c04981d30b66 0x38c05180590102)) (w 0x3a449185870222 0x5a201fc03f001a 0x6c40d2812905d2 0x5981c6))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,97020872361601955269394461),(1,3210026233591258005535),(2,55497358135064917606429986551261937670),(5,98967590600839),(6,131956832165934),(7,98967590600843),(8,98967590600851),(9,1837662170403078169),(11,103669853607938883508887577),(12,100616522227758),(13,911230266709099974319892275287),(14,14362787926),(15,118210385412143),(16,1785971),(17,1139540462862155890),(18,995410428828237871),(19,127004801294382),(20,14429347855),(21,10335928366),(24,4132543599405919993913),(25,10134544430),(26,299616250293804014272225075238),(27,131956093378672),(28,2072733),(29,106394364519646933729943608),(31,126458535526446),(32,12214747222),(33,93469629595694),(34,130870426294833415283007510),(35,3210102802481504575502),(36,2398328957552807895062),(37,96768433111086),(38,1139516270385102912),(39,132504104607790),(40,127003324899374),(41,1581213),(42,97318121644078),(43,6287829258592844106737360927113231),(44,8892366591851104518190),(45,12282405043),(47,454634357842451805031874467847284709277710),(48,819739803905843246),(49,136349039394862),(50,16913195123),(52,1581237),(53,121510666264731),(54,869293696008380462),(55,6494019611104231079982),(56,1116998272919207993),(57,1040428282355720238),(58,175929981149239),(59,138553096405056),(60,4464503914743111868430),(63,139104395854000),(66,4169428079252425007121),(67,12987624852554870341724),(68,797172871326941198),(70,124259444801582),(71,132506319167534),(73,986385086827159598),(74,1135033564297035900),(76,139104396001498),(77,106394770402093290603864118),(78,9298240001319695368346),(79,1540297599927115798),(80,74962256072980201277497390),(82,8486322025807008301102),(84,1085468126920122414),(85,337599988720117791765793664167450863984666),(86,1035927981061693487),(88,3357699273068780970006),(89,72846488039967586714583095),(91,1823976541990764550),(92,986403774698610702),(93,1841990940500246534),(95,2072757),(96,8597218666330316947502),(97,2271889873847502041422045460684834),(98,1892466),(99,117659959230487),(100,1139547611097038878),(101,307045703918245737107439419447),(102,1417387),(103,1080984316354281584),(104,1400971),(105,1625854446699905096),(106,74962256289195869042565150),(107,193528878538839),(109,126456119214201),(110,132504104468526),(111,1062228720498022948135982325783),(112,139104395804718),(113,1400878),(115,14698111115),(116,2039922),(118,14698111123),(119,1761394),(120,1288077325875134495),(123,14698127515),(127,12013887643),(128,2398324453402820730905),(130,299613227610234533879222730786),(131,986403772484018190),(132,1824026575273435208),(133,14351814606019314769930),(134,508942495175196686),(135,1581239),(137,12618689965583121170514),(138,950359589014364275),(139,1085494515199189038),(141,11946770586),(142,138555109081179),(143,1139543212379816050),(144,27202085446041802861789190),(146,819734300642762767),(150,124259445055534),(151,68311761801783068609339406),(153,166029410197518),(154,157236269932555),(155,1139543208419590174),(156,2072769),(157,1860030631267131423),(158,139104395567159),(159,11342561326),(161,12282388627),(162,2072749),(163,1400987),(164,1837662170403078232),(165,139104395853993),(166,138554573078574),(167,12953174062),(168,1292589723743289358),(169,139104395542696),(170,69520318997255801788555286),(171,6567549832735775514638),(172,138548666589208),(173,132502762340398),(174,14765744267),(175,219910647988314),(176,15975745159022323826714),(177,463918593529339929),(179,76473450412175103420268599),(184,1581229),(185,463918592455548942),(186,1085473624478236718),(187,16175087789),(189,9150449851750125592606),(190,126450682683407),(191,3209985700643714883598),(193,247723820377620494),(194,23757471843),(196,80273610948623),(198,1135039057291722886),(199,100617327837352),(200,122105197422654854925770786),(201,508963937866752048),(203,99515601338502),(204,1581086),(205,136352395231352),(206,163834547757066),(207,1080969475833340048),(209,1135043459901522009),(211,981883686357368988),(212,86743637538542289527496718),(213,11142342363015744405542),(216,11946639406),(217,986388935117963421),(218,16980402344),(219,4464630041924179001431),(220,819748601005752435),(221,103669964369482964613390361),(222,824256599686324359),(223,801702860441378847),(224,12148097178),(225,12282208411),(228,76473450412160808427782198),(229,14315218391735078584392),(231,968379480584626223),(232,7261870236191087639692204715663382),(233,132503030603822),(234,62129655259183),(237,132503030833198),(245,1085497266796888209),(250,995413179554685074),(259,3247018815222519611406),(263,1116992773347090489),(264,1121496366464622615),(265,131954280898624),(266,7139717695720753158122839543660569),(267,1085473624411078809),(269,76473708761173773769719923),(270,869296444452053046),(271,4169450593403546238990),(278,1540278906014588953),(286,22482001968),(288,226507516248151),(291,1499250),(304,34154552733074675485499430),(305,193522167414871),(312,12987588791865772269622),(326,819754100241612915),(334,15235178610),(343,139104664330354),(361,1117019165787865203),(362,3800425643783286415385),(363,6752323580377926148246),(365,1117024663345430617),(372,15436898419),(379,1139540462795399282),(394,132506319429747),(416,1135024762164027481),(421,119311441690777),(422,139103053766856),(425,5839069206),(437,36574175471421786637598734),(441,869296444452053127),(452,13097638680886774136866),(453,8080637785666051260531),(467,864791192133902366),(470,435806883542358030672054009992),(471,132506721067057),(482,16624574865262352122691598),(484,138550679855158),(485,9335174027361318961352),(498,98968060395688),(512,98967590625448),(514,138550679658550),(517,9866182799),(521,1116998272918429726),(522,9150666030035837517881),(525,16913219614),(546,131948911910927),(591,23623245916),(603,31435871731103500308176927),(625,1288077325875011598),(638,1117024664621465800),(642,475423984420481293670821388302),(650,16711598166),(690,1540287703315832914),(743,138554573078698),(753,15089887040847405711394),(754,3449143),(771,3383583),(776,3547423),(777,14794739135668052885538),(787,1288059732078305294),(788,1135043460169924701),(790,3481903),(803,1734183115005848895502),(805,80273610948638),(811,3547457),(826,3481935),(827,3514703),(848,1116972981198831736),(862,1445717610041311280),(876,360328654200455182),(884,36574175471422335386845231),(885,72846488431799447537066040),(889,12987642871347533709399),(949,819735405792378934),(953,864771402066083904),(957,4169256925423617753102),(966,1135006073687965820),(1036,1035926881885814886),(1057,981890282352779328),(1061,3383655),(1070,2941215),(1071,2398328957551734112270),(1072,3449209),(1073,193522167373904),(1076,3383599),(1093,11142297321521979711530),(1096,1441214007528063023),(1106,1771099123350428139534),(1109,139104396001482),(1110,292760366138703886),(1114,3514721),(1118,2744623),(1124,3383607),(1126,11843201539279130247199),(1127,2398324453952576495638),(1129,2066283060076048801814),(1131,3449175),(1132,2810143),(1137,138554572169328),(1143,1117010367546597430),(1149,292760367212576782),(1150,3383631),(1157,2398328957551734079502),(1160,1771099121151404851214),(1169,2040035),(1177,1693419988129865753),(1178,16710942806),(1183,292760367212609550),(1185,139103389311181),(1187,13208332681418425950255),(1191,15167873163),(1195,15167774859),(1196,139104396001450),(1199,139104597450972),(1201,16710811702),(1211,1085497268072218825),(1214,3449191),(1238,396360749754302478),(1244,48383880937542),(1250,23623311433),(1257,16107307089),(1260,1288077325875011610),(1265,175929981149237),(1271,819754099772031030),(1276,120960976576587),(1282,106114214731921),(1287,931039717331005828323848421448),(1290,136355885244596),(1307,23623245912),(1310,50583440990264),(1317,11031603344631304355874),(1322,2066283055127776673814),(1324,9664061455),(1328,12617969311018801094687),(1332,3209985700644520189966),(1335,105557411618831),(1347,1035945574924869696),(1353,138553096110173),(1354,16106790942),(1367,1085466478122246174),(1377,136353804386393),(1388,131953609809974),(1391,13208337187767973240879),(1396,1135033558256771143),(1397,8855473083357954695207),(1401,9298276032309361516649),(1404,1116991675178483832),(1410,124806650757288),(1417,100059182391311),(1422,50583642038289),(1425,15503171614),(1430,138555109081203),(1434,2951812344557387202574),(1435,9150620988537844391975),(1437,1504242962169978911),(1438,12322888959833321889823),(1442,175929444278319),(1447,216198623187427350),(1450,157233317142550),(1453,15168258091),(1456,1121528814205796521),(1457,1288077325338140697),(1471,19261169756),(1477,1139543212379472041),(1482,139104395796656),(1495,4612231005115496538168),(1506,138554573013104),(1524,1085473625417654417),(1528,138553901924454),(1539,1080990361923018823),(1543,508955141370929183),(1544,1135024764043100249),(1546,869295894964707473),(1547,12281905238),(1549,138552827338838),(1556,1504264404861640718),(1562,1504258906229186574),(1566,126449676247070),(1585,23623065677),(1594,29058670640),(1600,19260776504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570229 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x65c0198019056d 0x63c0a983210542 0x39c076809303b6 0x38c05481b300b2) (w 0x36006803f021e 0x3400cc0610119 0xa74096403385d2 0x16605087e2807f)) (q (w 0xe40d3803f0235 0x38c0a281c1001a 0x10143d8403f8066 0xfc14e814c80cf) (w 0xce01980e30236 0x127a01fc94f0119 0xba401f40818c52 0x102041c033001a))) (q (q (w 0x210c24f40a181e2 0x1934347803900ea 0x28609c80a10c0e 0x1f4051c13f0369) (w 0x5b42328b7e8153 0x2b643d880a90db2 0x28601f81270142 0x1d6c20980cb0e9d)) (q (w 0x1704050874b0eae 0x28a02cc13900b2 0x16601f805900c6 0x3bc549868f010d) (w 0x1f40b680530c0e 0x202043c127029e 0xc30382c50d1e 0x1dc077801d13b2)))) (q (q (q (w 0x2f1420d8067010e 0xcc093800d00b2 0xfc00c40338106 0x3407489230033) (w 0x6c51b40338066 0x49c03e802a8037 0x6c202cc16b02de 0xba414e802300d6)) (q (w 0x38c4ac851901c2 0x6617480188047 0x29c14e806f0361 0x29429f802f025a) (w 0x5d40a780dd0182 0x13e00c80e3009e 0x37c08581cb094d 0x16409a89c518c6))) (q (q (w 0x193432a8607116a 0x20f43f482c50652 0x1efc3c58815104e 0xb14001804080b3) (w 0x16d43d888130fb6 0x64011841b00b2 0x3a40068033009e 0xaa001c00d0032)) (q (w 0xba4046803f12ae 0xe0018247001a 0x204a006c1450021 0x67c1904019823a) (w 0x5b44ec81248047 0x1f8c03a88348067 0x154205403f8f72 0xac001800d00e6))))) (q (q (q (q (w 0x3607181b90382 0x4410c84d50095 0x340a681b90382 0x1ca006c00301c6) (w 0x2404b800d00aa 0xc01580610372 0x3600180c501c6 0x23a015c8cd0651)) (q (w 0x7041f2815b09aa 0xc00681170362 0xb140bf400d81c6 0x7403c87728097) (w 0x192c0c685910272 0xc35081890ed6 0x13e00680e701da 0x58434d89d310c5))) (q (q (w 0x49c09c8591003a 0x1440068093046e 0x38c013804300c6 0x1b2013c04f0006) (w 0x8e10c802300d2 0xcc303868f0de5 0x14401380228067 0xc07b8093009e)) (q (w 0x8e01080e3001a 0x9e4ac80bf1609 0xcc021cb230ec5 0x76c0138591003a) (w 0x49c07b809303a6 0x38c0118117001a 0xc06280210006 0xc2c280030b26)))) (q (q (q (w 0x238c21f8c0e8007 0xe1c0328b2d1836 0x3404e8020801b 0x4e400182e90332) (w 0x20c4042870e801b 0x306c2d988e30f7e 0x3044607402380ca 0x2741c385b311c6)) (q (w 0x281417485870042 0x33420080230332 0x3600681390006 0x3409c82e90b9d) (w 0xa4122893e801b 0xc0f782d3003e 0x74014822a8047 0x1054326802b10d2))) (q (q (w 0x1ee4575803f0fc6 0x7bc00180230eba 0x14143a74023801a 0x9e00e8a6f150e) (w 0x1fa457982c5096d 0x238c3df87631062 0x1945968c1b0b66 0x89c445817c8057)) (q (w 0x7c00e4033848a 0x29bc0d7864701f6 0xc3a787e10f56 0x1463268b44809f) (w 0x24fa019c03310d2 0x13c12280331626 0xfa019c003001a 0x111411588690c9a)))))) (q (q (q (q (q (w 0xc006803315d6 0x2e408a811a8067 0x34010874f14de 0x201fc0230006) (w 0x3cc02e8121102e 0x242c42f81af035a 0x170416288910ef6 0x600182450302)) (q (w 0x9140008b3711f5 0xcc2dc80910006 0x14ca000c003007e 0x31d426e86c915b2) (w 0x91400087b70f7a 0xd2000c003007e 0x1d2c3b083a7035e 0x3401f80010eb6))) (q (q (w 0xdc0dc40018006 0xac01180210002 0x191a000c003001a 0x8443d540238422) (w 0x15342c380268057 0x2d5430585e50566 0x1f843d581af0056 0x400680030e9e)) (q (w 0x24447d8002801b 0x22b2015c003048a 0x6bc048893501f6 0x3412280010056) (w 0x30a44b1402b8006 0x1edc5898c750cf2 0x3412280010056 0x434001402b8006)))) (q (q (q (w 0x22d435f801a8067 0x6e31788690cee 0xd600182451116 0x19342a5884b128d) (w 0xfe0d7889104c2 0x13e1068a4b0339 0xfc15d82c103aa 0x22c00e8c3d006a)) (q (w 0x1d2c0d780330052 0xac3a287570eb6 0x3600185b9001a 0x40f784450045) (w 0xc57587b90eba 0x8401b81b9001a 0x2440014001801a 0x8e0a884e2801b))) (q (q (w 0x13dc29f83bb0122 0x306c3c682d304ce 0x5dc2d9813900ca 0x22400f402b85d2) (w 0x256410d81ef05a6 0x2cb200fc2e90006 0x19460d87e90096 0xce2d98021003e)) (q (w 0xcc01ac02905a5 0xeec11b8b348067 0x10045b08387172a 0x146445583cb03de) (w 0xde0bb800312b2 0x8c27b83af1221 0x19460d878d01f6 0x16cc18a8021006e))))) (q (q (q (q (w 0x24400181af02ee 0xc0d7802b0066 0xdc00f402385d2 0x1efc09c8b130057) (w 0xba418a80210006 0xaa019c0010b66 0x8c41881390122 0xba418a80210006)) (q (w 0xd400f40238b66 0x8c3b181390192 0x5dc2d980210066 0x702000c2e90002) (w 0x2fc418401f83de 0xae05f87628047 0x3ec001801f0c8d 0x2fc04880651836))) (q (q (w 0x42d98023035e 0x16cc000802b0006 0x16cc05f87be803f 0xf12000c001003e) (w 0x3ec04880470a9a 0x7e3df8ae9035e 0x1d8a011c1d10851 0x19460d8831003e)) (q (w 0x409380030b66 0xae0a38958803f 0x2d143f0403385d2 0x181c32680031056) (w 0x10a41228c06806b 0xf14114854d004e 0x4e40018035035e 0x3ec174801f0056)))) (q (q (q (w 0x1834316860b11ae 0x4093801d13b2 0x10da01bc0030122 0x295439180e50696) (w 0xc3f184150202 0x161c59d8351039e 0x7bc288838708e6 0xd40d782290456)) (q (w 0x5b4306862d0cea 0xc4a180370052 0x840158139024e 0xd61748001003e) (w 0x145201bc139003d 0x18bc20986771852 0x9140d782290ef6 0x1af2023c0030e9e))) (q (q (w 0x9140d58b45009e 0xb0415d8a950036 0x22c00e8c3d007e 0xac3ae80470052) (w 0x6bc01b874f0b72 0xd43a287570eb6 0x7c00082e90006 0x2fc14681568037)) (q (w 0x1eac58980030f72 0xcc01080ed0272 0xc00f801b0e96 0xec3a940018002) (w 0x195445a85190b22 0x1d3c09e813700ea 0x4f406484130272 0x218a00dc0010272))))))) (q (q (q (q (q (q (w 0x22d42c88753152a 0x104c3b088910caa 0x4e43a7801b0eba 0x42c280030002) (w 0x2e2c05f8af88037 0x7c11b88ac803f 0x138c303864d00ea 0x4f42c8801d01f6)) (q (w 0xe44068850e803f 0x4e45c5804c8053 0x59c4bb834c8067 0x143c1c383b50776) (w 0xcc11b822703de 0x138c306862d0cea 0x8400f8591003a 0x6c00081390006))) (q (q (w 0xc0488519027a 0x7e00085850036 0x30a019c5910001 0x20d42d385a50886) (w 0x242c448854704ee 0x182c43080fb14d2 0xd627186070c9a 0x193401a8b450829)) (q (w 0x3ec27181830c0e 0x4e42638033003a 0xc00f801b0002 0x1a3c1098862806b) (w 0xcc00e84e30c0e 0x6c09c80350fce 0xc00d8091003e 0x7e2c280008037)))) (q (q (q (w 0x9c400e401b8036 0x91463a869b0b22 0x1ef409c87ab0f72 0x2fc4f740338006) (w 0x52c0e440359716 0x218c13183bb08fa 0x1ef40a2801d006f 0xd411b8c750d36)) (q (w 0x1eac01981450b22 0x6c00f80010272 0x1a3c0d18a368037 0x138c30385b311c6) (w 0x6c2c28591003a 0x400d80430002 0x283c1de80d2803f 0xd4c43183dd0a8a))) (q (q (w 0x1a3c41381a3040e 0x181c2d98b2d10c2 0x7407d84e30c16 0x161429584c70b22) (w 0x10c000801b003e 0x10c006801b0002 0x6c1e4801b0002 0xa2006c5930003)) (q (w 0x200dc15d0ba2 0x1624000401f8b2a 0xce21f81b68053 0x1f843f187e70fb2) (w 0x174c289821e806b 0x4bc50a838703ea 0x50c04883c10172 0x8417481bf00b6))))) (q (q (q (q (w 0x43c01a8003048a 0x159406b89f8807f 0x19e4343869b167a 0x278c0c88c748087) (w 0x5b407a812b016e 0x10c32b861116aa 0x20ac39e80cf002a 0x111441a880105b6)) (q (w 0xd401f881b0efe 0xc01080390036 0x7c0068001021e 0x68c0db401b8052) (w 0x238c5968c1b1062 0x7c014801b0b66 0xcc3b0401b801a 0x42ca87530b12))) (q (q (w 0x6c3ae800d0eb6 0x8fc10a83288037 0x1934347801f8472 0x2cf445e82268067) (w 0x7bc10d87d9046e 0xac04c8595070e 0x43c00188ab12b2 0x43c3f082e90fd2)) (q (w 0x40878a6f0b66 0xa400680030036 0x2cf411b823c806b 0x26460b83870436) (w 0x20f441788ab0056 0x22201cc00305d2 0x2564015821b03de 0x236404f403f8006)))) (q (q (q (w 0xf74082404396aa 0x169c2d18565059e 0x19cc1de886111ae 0x11e1ab8b3d1372) (w 0x2bc200802f05ad 0x26b403d81bd0776 0x144409381c301fe 0x8400480070716)) (q (w 0x1592004c03d0206 0x11c339854511ae 0x8e40048387167a 0x2292004c091046e) (w 0x2cec002838716b6 0x3d40048c750cf2 0xd5c0b981590086 0x19460d8341012a))) (q (q (w 0xc5401f88310f16 0xba40bb85b90042 0x36c00a80030122 0xfc04c40058072) (w 0x6c00280008013 0x1601a800d0052 0x5605e835700bd 0x2aba002c5b30009)) (q (w 0x2410d8a59017e 0x16cc01087630056 0x14000810f0e9e 0x3417480290006) (w 0xd5c01140018036 0x2600080e8800b 0x3ba006c001048d 0x4062401b8002)))))) (q (q (q (q (q (w 0x1c6c0b187e08043 0x32045aa40238e9e 0x1d840dd822c8053 0x1704389874b187a) (w 0x31c01080230052 0x4001801b003a 0x234a011c00900e2 0x1eac3f080eb035e)) (q (w 0x8a014c71b0e9e 0x1d2a011c001048e 0x4a015c7130586 0x191c347820b0bc6) (w 0x3ac0d7860702aa 0xa431382c7057a 0x1c6c3f48a6f0fc2 0x1d3c3b887dd0f56))) (q (q (w 0x205c00f88308027 0x242c46981af0e42 0x181c347864d0122 0x7c3df402996aa) (w 0x4cc01487b30e2e 0x181c316864d0d1e 0x2444858b550c1a 0xac44648032803f)) (q (w 0x7c0014029919e 0x1d8c0d78028803f 0x1d5c389874b0eb6 0x7e001801f0e8a) (w 0xc16180050e41 0x164be88d70bca 0xa638b81630f6d 0xc5aa860b000a)))) (q (q (q (w 0x31c00f802b041e 0xc009801b003a 0x1600680210046 0x14643a580b30ec1) (w 0x7e09c80048027 0x1a3c13185c51265 0x181c418882f10c2 0xc5b182d50c16)) (q (w 0x1c9c02187208047 0x8b2011c0030046 0x30f43ad8761002e 0x7c00180230e26) (w 0x5c014874a802f 0x7406380091586 0x1408780030036 0x21744a340058042))) (q (q (w 0x1114603882b09c6 0xf6405c40178eba 0x7e0018a6f004e 0x61410582bb0711) (w 0x6a43238b4f11a6 0x206c00b80fb09c6 0x1f8c222877f15d6 0x5e00180010eba)) (q (w 0x1241628b37169d 0xc07d801f048a 0x7400b80d5003a 0x5e00480210036) (w 0x91456c836b0039 0x1ef43dc87b71626 0xc00b87ab01de 0x5e00480210002))))) (q (q (q (q (w 0x1d743b0843f0dd1 0x7e3a784130eb6 0x8e3f380430fc1 0x9e0488079105d) (w 0x2b7c4698031084d 0xef401381af06ae 0x25f408983d9020e 0x2445aa860b11ae)) (q (w 0x8c00e80fb0006 0x7407d852b0006 0x8400480170036 0x1d8c5d7817a8047) (w 0x104c3b08013087e 0x6c00e80230e9e 0x4ea011c009002e 0xec375868f0776))) (q (q (w 0x90c0f586fa804f 0xda014c003046e 0x57c34d86130412 0xb44167802918ea) (w 0x170428c82f7004e 0x1da423080010006 0x2ebc51e40278f66 0x23f400a816c8057)) (q (w 0x5634d868f0c22 0x178c0c881f3127d 0x98c0a481090176 0xb441678015138a) (w 0x3e401387bf0056 0x2c4c021835701ea 0x1eac3de88ef0f6e 0x8c3a587690f66)))) (q (q (q (w 0x1184001801b003a 0x91c00b80090042 0x15c4ec40178002 0x400186071192) (w 0x118c131402381f6 0x114343869b14c2 0x6c00e80fb087e 0x1eac3f387e10fb6)) (q (w 0x8400180170002 0x8c02840278012 0x9144178b371222 0x98a015c0fb0006) (w 0x22d44ec880d08ce 0x193432a86070046 0xac16288911216 0x5c00d801d01f6))) (q (q (w 0x9c12280090042 0x2b640c9402b8006 0x1edc3de84dd048a 0x8400180270056) (w 0x7c02040278012 0x840048001004e 0x8c120401f8006 0x74055817f08ce)) (q (w 0x203c20a882b15d6 0x3bc3dc883505b6 0x7c00180010eba 0x3400b80090042) (w 0x8e000811e803f 0x7454380fb0161 0x8c3ed87ab0036 0x9e0018017003e)))))))) (q (q (q (q (w 0x204c07d83570161 0x7400187bd105e 0xae01180090036 0xbe28c82c50165) (w 0x1fc157802512bd 0x400182370052 0x11a408940258a32 0x31d433c8687167a)) (q (w 0x2400d801d004a 0xbc3d880030f6e 0x8c00d801d0056 0x8e00f8017004e) (w 0x104c009801b0039 0x7c00480230e9e 0x640218bf08027 0x19c00d801d01f6))) (q (q (w 0x8400980170006 0x5c009841b0012 0x4e09c800d801a 0x3e0068069001d) (w 0x7b4091837f09f9 0x1400180ad005a 0xeb200bc00d021e 0x2c1328017182a)) (q (w 0x5e4003803d06e6 0x632003c005001a 0x1c5028011001e 0x34002817100d2) (w 0x2e07d8042800f 0x4c0108009000d 0x66c0058818800f 0x5c4170821d0332)))) (q (q (q (w 0xc0038be9042e 0x2400281790042 0x34087801b003a 0x1bd461a875a800b) (w 0x1a3c30888fd09c6 0x14c00640078d36 0x1e00386f28017 0xc0028a590026)) (q (w 0x24010801b003a 0x3e006800b021e 0x1edc04d80150085 0x3c3a587690f7a) (w 0x1452c84610026 0x8400d801d0006 0x34005810f0012 0x1bec58e87b08013))) (q (w 0x1452c80070e96 0x7400180e9018a 0x34087800101de 0x24009800b1526) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h39 h48 h55 h59 h61 h64 h79 h94 h95 h97 h103 h112 h117 h123 h125
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2570229 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4120,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u117 Z1064 117),(R u34 Z2125 34),Z3445⟩,⟨Z308,Z1262,(R u48 Z2331 48),Z3719⟩,⟨Z542,(R u94 Z1528 94),Z2696,Z3904⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1840 98),Z3017,Z4010⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4148,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1121 82),Z2174,Z3505⟩,⟨(R Z377 u16 16),(R u94 (R u82 Z1325 82) 94),(R Z2377 u112 112),Z3771⟩,⟨Z615,(R u94 Z1552 94),(R u117 Z2788 117),Z3934⟩,⟨(R u82 Z912 82),(R u34 Z1918 34),Z3091,Z4030⟩⟩,⟨⟨Z174,Z1189,(R u48 Z2230 48),Z3577⟩,⟨(R u1 Z421 1),Z1399,(R u98 (R u82 Z2583 82) 98),Z3828⟩,⟨Z653,(R u34 (R Z1729 u2 2) 34),Z2912,Z3959⟩,⟨Z961,(R u48 (R u39 Z2019 39) 48),Z3177,Z4050⟩⟩,⟨⟨(R u1 Z213 1),Z1223,Z2276,Z3639⟩,⟨Z498,Z1432,Z2655,Z3866⟩,⟨(R u94 Z713 94),(R (R Z1795 u97 97) u103 103),Z2966,(R Z3979 u79 79)⟩,⟨(R u82 Z1000 82),Z2077,Z3327,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4125,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,(R u34 Z2135 34),Z3462⟩,⟨(R u39 Z315 39),Z1274,(R u48 Z2342 48),Z3726⟩,⟨Z554,(R u94 Z1533 94),(R u117 Z2745 117),Z3914⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z1854 39),(R u127 (R u123 Z3051 123) 127),Z4014⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4152,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2196 u47 47) u59 59),Z3538⟩,⟨Z396,Z1341,(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z3787⟩,⟨Z619,(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),Z2805,Z3939⟩,⟨Z922,(R u98 Z1937 98),(R (R Z3096 u59 59) u64 64),Z4034⟩⟩,⟨⟨Z184,Z1197,(R u48 Z2236 48),Z3596⟩,⟨(R u65 Z434 65),Z1403,(R (R Z2615 u55 55) u59 59),Z3832⟩,⟨(R Z665 u79 79),(R u98 Z1739 98),(R u61 Z2929 61),(R Z3963 u79 79)⟩,⟨Z967,(R u48 Z2028 48),(R (R Z3203 u30 30) u64 64),Z4057⟩⟩,⟨⟨(R u65 Z237 65),Z1227,(R u61 Z2293 61),Z3665⟩,⟨Z515,Z1439,Z2671,Z3871⟩,⟨Z735,(R u34 Z1801 34),Z2978,Z3983⟩,⟨(R u82 Z1011 82),Z2091,Z3337,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4130,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1089 18),(R u98 Z2151 98),Z3467⟩,⟨(R u39 Z320 39),Z1288,Z2354,Z3759⟩,⟨(R Z588 u16 16),(R u94 Z1538 94),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3918⟩,⟨(R u18 (R Z900 u2 2) 18),(R u117 Z1898 117),(R u127 (R u123 Z3061 123) 127),Z4018⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4157,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1179 u95 95) u119 119),(R u123 Z2210 123),Z3543⟩,⟨Z403,(R (R Z1366 u31 31) u59 59),(R Z2513 u53 53),Z3793⟩,⟨Z630,(R u94 Z1644 94),(R (R Z2883 u55 55) u64 64),Z3945⟩,⟨Z936,(R u98 Z1950 98),(R Z3123 u128 128),Z4040⟩⟩,⟨⟨(R Z190 u66 66),Z1211,Z2247,Z3616⟩,⟨(R u65 Z446 65),Z1412,(R u123 Z2622 123),Z3849⟩,⟨Z680,Z1746,(R u123 Z2940 123),(R Z3967 u79 79)⟩,⟨(R u18 Z973 18),(R (R Z2058 u103 103) u112 112),(R u94 Z3223 94),Z4062⟩⟩,⟨⟨Z262,Z1234,Z2311,Z3682⟩,⟨Z522,(R u61 Z1466 61),Z2680,Z3881⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1814 34),Z2994,Z3987⟩,⟨Z1025,Z2103,Z3359,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4142,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u94 (R u82 Z1113 82) 94),(R u98 Z2160 98),Z3495⟩,⟨(R (R Z352 u79 79) u103 103),(R u18 Z1303 18),Z2364,Z3763⟩,⟨Z607,(R u94 Z1542 94),(R u117 Z2781 117),Z3924⟩,⟨(R u82 Z906 82),(R u34 Z1910 34),Z3071,Z4024⟩⟩,⟨⟨⟨Z139,Z4165,Z139,Z139⟩,Z1184,Z2223,Z3561⟩,⟨(R u1 Z411 1),Z1394,(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨Z643,(R u34 (R u1 Z1666 1) 34),(R (R Z2906 u119 119) u128 128),Z3951⟩,⟨Z949,(R (R (R u39 Z1984 39) u47 47) u55 55),(R u63 (R u61 Z3136 61) 63),Z4046⟩⟩,⟨⟨(R u1 Z206 1),Z1215,Z2258,Z3620⟩,⟨(R u65 Z452 65),Z1425,(R Z2643 u119 119),Z3861⟩,⟨(R u94 Z703 94),(R u39 Z1764 39),(R u123 Z2953 123),(R Z3974 u79 79)⟩,⟨(R u18 Z986 18),Z2064,Z3319,Z4068⟩⟩,⟨⟨(R Z296 u66 66),Z1247,(R (R Z2326 u111 111) u125 125),Z3688⟩,⟨Z530,(R u94 Z1481 94),Z2692,Z3900⟩,⟨Z820,(R u98 Z1829 98),Z3004,Z3997⟩,⟨Z1051,(R Z2114 u97 97),Z3428,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4121,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u117 Z1065 117),(R u34 Z2128 34),Z3452⟩,⟨(R u39 Z309 39),Z1267,(R u48 Z2332 48),Z3721⟩,⟨Z546,(R u94 Z1529 94),Z2697,Z3907⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1841 98),(R u127 (R u123 Z3045 123) 127),Z4011⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4149,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,(R (R Z2191 u47 47) u59 59),Z3517⟩,⟨(R Z378 u16 16),(R u82 Z1328 82),(R Z2381 u112 112),Z3773⟩,⟨Z616,Z1606,Z2793,Z3936⟩,⟨(R u82 Z914 82),(R u34 Z1922 34),(R (R Z3092 u59 59) u64 64),Z4031⟩⟩,⟨⟨Z175,Z1190,Z2231,Z3578⟩,⟨(R u1 Z423 1),Z1400,(R u98 (R u82 Z2586 82) 98),Z3829⟩,⟨Z654,(R u98 Z1735 98),(R u61 Z2917 61),Z3960⟩,⟨Z962,(R u48 (R u39 Z2020 39) 48),(R u61 Z3182 61),Z4051⟩⟩,⟨⟨(R u65 Z231 65),Z1224,(R u61 Z2282 61),Z3641⟩,⟨(R Z510 u66 66),Z1436,Z2656,Z3868⟩,⟨(R u94 Z716 94),(R (R Z1798 u97 97) u103 103),Z2968,(R Z3980 u79 79)⟩,⟨(R u82 Z1007 82),Z2080,Z3328,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4126,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1077 18),(R u34 Z2137 34),Z3463⟩,⟨(R u39 Z316 39),Z1280,(R u48 Z2343 48),Z3745⟩,⟨Z558,(R u94 Z1534 94),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3915⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1867 39),(R u127 (R u123 Z3055 123) 127),Z4015⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4154,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1155 u31 31) u55 55),(R u123 Z2199 123),Z3539⟩,⟨Z400,Z1344,(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),Z3789⟩,⟨Z620,(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64),Z2859,(R Z3940 u79 79)⟩,⟨Z926,(R u98 Z1942 98),(R u123 Z3100 123),Z4035⟩⟩,⟨⟨Z185,Z1200,(R u48 Z2240 48),Z3613⟩,⟨(R u65 Z440 65),Z1404,(R (R Z2616 u55 55) u59 59),Z3842⟩,⟨(R Z666 u79 79),(R u98 Z1740 98),(R u61 Z2930 61),(R Z3964 u79 79)⟩,⟨Z969,(R u48 Z2031 48),Z3220,Z4058⟩⟩,⟨⟨(R u65 Z238 65),Z1228,(R u61 Z2295 61),Z3668⟩,⟨Z518,Z1440,Z2673,Z3872⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 Z1810 34),Z2989,Z3984⟩,⟨(R u82 Z1012 82),Z2096,Z3339,Z4081⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4131,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1103 82),(R u98 Z2152 98),Z3488⟩,⟨Z329,(R u18 Z1290 18),Z2361,Z3760⟩,⟨(R Z590 u16 16),(R u94 Z1539 94),Z2753,(R Z3919 u79 79)⟩,⟨(R u82 Z901 82),(R (R Z1900 u97 97) u103 103),(R u127 (R u123 Z3062 123) 127),Z4019⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4162,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1180 u95 95) u119 119),(R u123 Z2212 123),Z3553⟩,⟨Z404,(R (R Z1367 u31 31) u59 59),(R u117 Z2525 117),Z3794⟩,⟨Z632,(R u94 Z1646 94),(R (R Z2884 u55 55) u64 64),Z3946⟩,⟨Z938,(R (R (R u39 Z1979 39) u47 47) u55 55),(R u63 (R u61 Z3125 61) 63),Z4042⟩⟩,⟨⟨Z194,Z1212,Z2252,Z3617⟩,⟨(R u65 Z447 65),Z1413,Z2624,Z3854⟩,⟨(R (R Z694 u16 16) u30 30),(R u39 Z1751 39),(R u123 Z2941 123),(R Z3970 u79 79)⟩,⟨(R u18 Z981 18),(R (R Z2059 u103 103) u112 112),(R (R Z3224 u125 125) u128 128),Z4063⟩⟩,⟨⟨Z275,Z1235,Z2320,Z3683⟩,⟨Z524,(R u61 Z1467 61),Z2681,Z3896⟩,⟨Z814,(R u34 Z1815 34),Z2997,Z3988⟩,⟨Z1026,Z2109,Z3395,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4145,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1114 82),(R u98 Z2163 98),Z3496⟩,⟨Z353,(R u18 Z1308 18),Z2365,Z3764⟩,⟨Z612,(R u94 Z1545 94),(R u117 Z2782 117),Z3925⟩,⟨(R u82 Z907 82),(R u34 Z1911 34),Z3085,Z4026⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4166,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1185,(R u48 Z2224 48),Z3572⟩,⟨(R u1 Z414 1),Z1395,(R u34 (R u18 Z2560 18) 34),Z3817⟩,⟨Z650,(R u34 (R u1 Z1668 1) 34),(R (R Z2907 u119 119) u128 128),Z3955⟩,⟨Z950,Z2011,(R u63 (R u61 Z3137 61) 63),Z4047⟩⟩,⟨⟨(R u1 Z207 1),Z1216,Z2265,Z3632⟩,⟨Z455,Z1426,Z2647,Z3862⟩,⟨(R u94 Z705 94),(R u39 Z1765 39),Z2958,(R Z3975 u79 79)⟩,⟨(R u82 Z997 82),Z2065,Z3321,Z4069⟩⟩,⟨⟨(R Z298 u66 66),Z1248,(R (R Z2328 u111 111) u125 125),Z3704⟩,⟨Z531,Z1490,Z2693,Z3901⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1836 98),Z3010,Z3998⟩,⟨(R u117 Z1053 117),Z2117,Z3434,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4122,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u117 Z1069 117),(R u34 Z2132 34),Z3458⟩,⟨(R u39 Z310 39),Z1268,(R u48 Z2333 48),Z3722⟩,⟨Z547,(R u94 Z1530 94),(R u117 Z2732 117),Z3908⟩,⟨(R u18 (R u1 Z840 1) 18),Z1850,(R u127 (R u123 Z3049 123) 127),Z4012⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4150,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2193 u47 47) u59 59),Z3524⟩,⟨Z383,(R u94 (R u82 Z1331 82) 94),(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3774⟩,⟨Z617,(R (R (R Z1627 u16 16) u30 30) u31 31),Z2794,Z3937⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1932 98),(R (R Z3093 u59 59) u64 64),Z4032⟩⟩,⟨⟨Z176,Z1191,Z2233,Z3579⟩,⟨(R u1 Z426 1),Z1401,(R u98 (R u82 Z2587 82) 98),Z3830⟩,⟨Z663,(R u98 Z1736 98),(R u61 Z2918 61),(R Z3961 u79 79)⟩,⟨Z965,(R u39 Z2021 39),(R u61 Z3183 61),Z4054⟩⟩,⟨⟨(R u65 Z232 65),Z1225,(R u61 Z2284 61),Z3642⟩,⟨Z512,Z1437,Z2665,Z3869⟩,⟨(R u94 Z717 94),Z1799,Z2969,Z3981⟩,⟨(R u82 Z1008 82),Z2085,Z3333,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4127,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1083 18),(R u98 Z2145 98),Z3464⟩,⟨Z317,Z1285,(R u48 Z2344 48),Z3756⟩,⟨(R Z564 u79 79),(R u94 Z1535 94),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3916⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1877 u53 53),(R u127 (R u123 Z3056 123) 127),Z4016⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4155,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1176 u95 95),(R u123 Z2204 123),Z3540⟩,⟨Z401,(R (R Z1363 u31 31) u59 59),(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3791⟩,⟨Z621,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z2880 u55 55) u64 64),Z3943⟩,⟨Z934,(R u98 Z1944 98),(R u123 Z3101 123),Z4036⟩⟩,⟨⟨Z186,Z1202,(R u48 Z2241 48),Z3614⟩,⟨(R u65 Z441 65),Z1406,(R (R Z2619 u55 55) u59 59),Z3847⟩,⟨Z671,(R u98 Z1742 98),(R u61 Z2931 61),(R Z3965 u79 79)⟩,⟨Z970,Z2053,(R u94 Z3221 94),Z4059⟩⟩,⟨⟨(R u65 Z239 65),Z1229,(R u61 Z2296 61),Z3670⟩,⟨Z519,Z1447,Z2678,Z3874⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u34 Z1812 34),Z2990,Z3985⟩,⟨Z1021,Z2097,Z3341,Z4083⟩⟩⟩,⟨⟨⟨⟨Z88,Z4132,Z88,Z88⟩,(R u94 (R u82 Z1107 82) 94),(R u98 Z2154 98),Z3489⟩,⟨Z332,(R u18 Z1297 18),Z2362,Z3761⟩,⟨Z594,(R u94 Z1540 94),Z2768,Z3922⟩,⟨(R u82 Z902 82),Z1905,(R u127 (R u123 Z3063 123) 127),Z4020⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4163,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1181 u95 95) u119 119),(R u123 Z2216 123),Z3559⟩,⟨Z405,Z1381,(R Z2538 u97 97),Z3799⟩,⟨Z633,(R (R Z1657 u95 95) u128 128),Z2898,Z3947⟩,⟨Z940,(R (R (R u39 Z1982 39) u47 47) u55 55),(R u63 (R u61 Z3127 61) 63),Z4043⟩⟩,⟨⟨(R u1 Z195 1),Z1213,Z2253,Z3618⟩,⟨(R u65 Z449 65),Z1421,(R u123 Z2635 123),Z3858⟩,⟨(R (R Z695 u16 16) u30 30),(R u39 Z1752 39),Z2946,(R Z3971 u79 79)⟩,⟨(R u18 Z983 18),(R (R Z2061 u103 103) u112 112),Z3317,Z4064⟩⟩,⟨⟨Z287,Z1236,(R (R Z2323 u111 111) u125 125),Z3684⟩,⟨Z525,(R (R Z1468 u30 30) u31 31),Z2690,(R Z3897 u79 79)⟩,⟨Z815,(R u98 Z1826 98),Z2998,Z3995⟩,⟨Z1037,(R Z2111 u97 97),Z3397,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4146,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u94 (R u82 Z1119 82) 94),Z2166,Z3498⟩,⟨Z356,(R u94 (R u82 Z1319 82) 94),Z2374,Z3765⟩,⟨Z613,(R u94 Z1546 94),(R u117 Z2783 117),Z3929⟩,⟨(R u82 Z909 82),(R u34 Z1916 34),Z3086,Z4027⟩⟩,⟨⟨⟨Z172,Z4167,Z172,Z172⟩,Z1186,(R u48 Z2228 48),Z3574⟩,⟨(R u1 Z417 1),Z1397,(R u34 (R u18 Z2561 18) 34),Z3823⟩,⟨Z651,(R u34 (R u1 Z1669 1) 34),(R (R Z2909 u119 119) u128 128),Z3957⟩,⟨Z951,(R u48 (R u39 Z2013 39) 48),(R u63 (R u61 Z3140 61) 63),Z4048⟩⟩,⟨⟨(R u1 Z211 1),Z1217,Z2269,Z3633⟩,⟨Z486,Z1428,Z2652,Z3863⟩,⟨(R u94 Z709 94),Z1770,(R Z2963 u125 125),(R Z3977 u79 79)⟩,⟨(R u82 Z998 82),Z2067,Z3324,Z4071⟩⟩,⟨⟨Z300,Z1251,Z2329,Z3706⟩,⟨Z534,(R (R Z1499 u95 95) u125 125),Z2694,Z3902⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1837 98),Z3015,Z4006⟩,⟨(R u117 Z1058 117),(R u34 Z2119 34),Z3437,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4123,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1070,(R u34 Z2134 34),Z3460⟩,⟨Z314,Z1273,(R u48 Z2341 48),Z3724⟩,⟨Z548,(R u94 Z1532 94),(R u117 Z2736 117),Z3911⟩,⟨(R u82 (R u65 Z859 65) 82),Z1852,(R u127 (R u123 Z3050 123) 127),Z4013⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4151,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2195 u47 47) u59 59),Z3536⟩,⟨Z388,(R u94 (R u82 Z1332 82) 94),(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z3784⟩,⟨Z618,(R (R (R Z1628 u30 30) u31 31) u64 64),Z2795,Z3938⟩,⟨Z917,(R u98 Z1936 98),(R (R Z3094 u59 59) u64 64),Z4033⟩⟩,⟨⟨Z177,Z1192,(R u48 Z2235 48),Z3591⟩,⟨Z429,Z1402,Z2594,Z3831⟩,⟨Z664,(R u98 Z1737 98),(R u61 Z2919 61),(R Z3962 u79 79)⟩,⟨Z966,(R u48 Z2025 48),(R u61 Z3185 61),Z4055⟩⟩,⟨⟨(R u65 Z233 65),Z1226,(R u61 Z2286 61),Z3661⟩,⟨Z513,Z1438,Z2670,Z3870⟩,⟨Z719,(R u34 Z1800 34),Z2977,Z3982⟩,⟨(R u82 Z1009 82),Z2089,Z3335,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4129,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1088 18),(R u98 Z2148 98),Z3465⟩,⟨(R u39 Z318 39),Z1286,(R u48 Z2345 48),Z3758⟩,⟨Z565,(R u94 Z1536 94),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3917⟩,⟨(R u18 Z894 18),(R u117 Z1886 117),(R u127 (R u123 Z3057 123) 127),Z4017⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4156,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1177 u95 95) u119 119),(R u123 Z2206 123),Z3542⟩,⟨Z402,(R (R Z1364 u31 31) u59 59),Z2488,Z3792⟩,⟨Z622,(R u94 Z1643 94),(R (R Z2881 u55 55) u64 64),Z3944⟩,⟨Z935,(R u98 Z1948 98),(R u123 Z3107 123),Z4039⟩⟩,⟨⟨Z187,Z1210,(R u48 Z2242 48),Z3615⟩,⟨(R u65 Z443 65),Z1407,(R (R Z2620 u55 55) u59 59),Z3848⟩,⟨Z678,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2932,(R Z3966 u79 79)⟩,⟨(R u18 Z972 18),Z2056,(R u94 Z3222 94),Z4061⟩⟩,⟨⟨Z261,Z1230,Z2307,Z3680⟩,⟨Z520,(R u61 Z1465 61),Z2679,Z3875⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u34 Z1813 34),Z2992,Z3986⟩,⟨Z1023,Z2102,Z3351,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4141,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1109 82),(R u98 Z2157 98),Z3493⟩,⟨(R (R Z348 u79 79) u103 103),(R u18 Z1302 18),Z2363,Z3762⟩,⟨Z606,(R u94 Z1541 94),(R Z2778 u53 53),Z3923⟩,⟨(R u82 Z903 82),(R u34 Z1906 34),(R u123 Z3068 123),Z4023⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4164,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,(R Z2218 u111 111),Z3560⟩,⟨Z406,(R Z1388 u95 95),(R u34 (R u18 Z2551 18) 34),Z3800⟩,⟨Z634,(R u34 (R u1 Z1663 1) 34),Z2904,Z3950⟩,⟨Z948,(R (R (R u39 Z1983 39) u47 47) u55 55),(R u63 (R u61 Z3128 61) 63),Z4044⟩⟩,⟨⟨(R u1 Z205 1),Z1214,Z2257,Z3619⟩,⟨(R u65 Z450 65),Z1423,(R u123 Z2640 123),Z3860⟩,⟨(R u94 Z700 94),(R u39 Z1763 39),(R u123 Z2952 123),(R Z3973 u79 79)⟩,⟨(R u18 Z985 18),(R (R Z2062 u103 103) u112 112),Z3318,Z4065⟩⟩,⟨⟨Z288,Z1239,(R (R Z2325 u111 111) u125 125),Z3686⟩,⟨Z529,(R u94 Z1478 94),Z2691,Z3899⟩,⟨Z817,(R u98 Z1828 98),Z3003,Z3996⟩,⟨(R Z1048 u53 53),(R Z2112 u97 97),Z3403,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4147,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u94 (R u82 Z1120 82) 94),Z2170,Z3500⟩,⟨Z357,(R u82 Z1322 82),Z2375,Z3769⟩,⟨Z614,(R u94 Z1547 94),(R u117 Z2787 117),Z3930⟩,⟨(R u82 Z910 82),(R u34 Z1917 34),Z3087,Z4028⟩⟩,⟨⟨Z173,Z1187,(R u48 Z2229 48),Z3575⟩,⟨(R u1 Z420 1),Z1398,(R u98 (R u82 Z2577 82) 98),Z3826⟩,⟨Z652,(R u34 Z1723 34),(R (R Z2910 u119 119) u128 128),Z3958⟩,⟨Z960,(R u48 (R u39 Z2016 39) 48),(R u61 (R Z3149 u53 53) 61),Z4049⟩⟩,⟨⟨(R u1 Z212 1),Z1218,(R Z2270 u112 112),Z3635⟩,⟨Z497,Z1429,Z2653,Z3864⟩,⟨(R u94 Z711 94),Z1781,Z2965,(R Z3978 u79 79)⟩,⟨(R u82 Z999 82),Z2068,Z3325,Z4072⟩⟩,⟨⟨Z302,Z1260,(R u48 Z2330 48),Z3716⟩,⟨Z541,(R u94 Z1527 94),Z2695,Z3903⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1839 98),Z3016,Z4009⟩,⟨Z1063,(R u34 Z2122 34),Z3439,Z4118⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
