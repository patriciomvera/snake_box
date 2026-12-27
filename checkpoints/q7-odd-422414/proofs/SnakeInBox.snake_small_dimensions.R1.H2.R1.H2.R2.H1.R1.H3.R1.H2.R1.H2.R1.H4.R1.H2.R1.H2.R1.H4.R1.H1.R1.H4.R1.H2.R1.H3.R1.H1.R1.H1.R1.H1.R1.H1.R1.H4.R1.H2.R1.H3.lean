import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2076594 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 102816283967642) (lf 139104597278908) (lf 9518817198302440800262)) (node (lf 14161240211) (lf 5436448781) (lf 3359067) (lf 14161240211)) (node (lf 1237135) (lf 1810525) (lf 10201251864) (lf 1237135)) (node (lf 131954281685136) (lf 131957302051020) (lf 136351925076026) (lf 131954281685136))) (node (node (lf 13356032135) (lf 1581121) (lf 3293461) (lf 13356032135)) (node (lf 10268893331) (lf 5436465225) (lf 3244397) (lf 10268893331)) (node (lf 12953329809) (lf 193519952724000) (lf 10469720092) (lf 12953329809)) (node (lf 1089973376620322962) (lf 132506789224625) (lf 16241279043) (lf 1089973376620322962))) (node (node (lf 11476885643) (lf 11953940565911115726914) (lf 3162419) (lf 11476885643)) (node (lf 7969714099905612644488) (lf 5973385299) (lf 3506553) (lf 7969714099905612644488)) (node (lf 127005875298439) (lf 128108608643239) (lf 12215238710) (lf 127005875298439)) (node (lf 1396146124410372118) (lf 1099011914909499570) (lf 16241279062) (lf 1396146124410372118))) (node (node (lf 82209907429036952849072140) (lf 15638012103) (lf 3506497) (lf 82209907429036952849072140)) (node (lf 837755303000948874) (lf 5973401673) (lf 105562780467216) (lf 837755303000948874)) (node (lf 3288702989) (lf 1925227) (lf 126456051843126) (lf 3288702989)) (node (lf 136901614297241) (lf 1693419987324829752) (lf 131956831289446) (lf 136901614297241)))) (node (node (node (lf 9799024774) (lf 68723839311931) (lf 3187075) (lf 9799024774)) (node (lf 86321931657363) (lf 13758980237) (lf 3539291) (lf 86321931657363)) (node (lf 2214830105) (lf 6241869853) (lf 131951596797976) (lf 2214830105)) (node (lf 63225610002451) (lf 925799) (lf 12885639232) (lf 63225610002451))) (node (node (lf 109960827576454) (lf 1441187618913386528) (lf 3522845) (lf 109960827576454)) (node (lf 100615582834823) (lf 132505178579089) (lf 3391859) (lf 100615582834823)) (node (lf 864779649611399312) (lf 133606435250403) (lf 131951865233436) (lf 864779649611399312)) (node (lf 2007219) (lf 132506722107568) (lf 737358) (lf 2007219))) (node (node (lf 42333143965709) (lf 14228750536) (lf 3424567) (lf 42333143965709)) (node (lf 7969822190145161560200) (lf 14832804051) (lf 3375485) (lf 7969822190145161560200)) (node (lf 7046832169) (lf 127558852821158) (lf 1425498) (lf 7046832169)) (node (lf 101167352037526) (lf 13724936101522781798484) (lf 15435874394) (lf 101167352037526))) (node (node (lf 7674638256168252850316) (lf 14027399305) (lf 3260741) (lf 7674638256168252850316)) (node (lf 121506840682651) (lf 8120901705) (lf 126453501706256) (lf 121506840682651)) (node (lf 97318524477583) (lf 130307900334251) (lf 136351656640566) (lf 97318524477583)) (node (lf 136902151184537) (lf 136905574121656) (lf 131957099724906) (lf 136902151184537)))) (node (node (node (lf 4764917767) (lf 139101174472891) (lf 3350935) (lf 4764917767)) (node (lf 117108525703317) (lf 15906611405) (lf 3440993) (lf 117108525703317)) (node (lf 2214797329) (lf 68725718491165) (lf 10469269532) (lf 2214797329)) (node (lf 12282388627) (lf 843855) (lf 133053792796736) (lf 12282388627))) (node (node (lf 2885902347) (lf 106115490054304) (lf 3260709) (lf 2885902347)) (node (lf 1253401) (lf 1728595) (lf 3277173) (lf 1253401)) (node (lf 811043) (lf 827491) (lf 12482723875) (lf 811043)) (node (lf 1548437) (lf 1666395641519816754) (lf 16241279054) (lf 1548437))) (node (node (lf 112160656171146) (lf 13423403142) (lf 3391803) (lf 112160656171146)) (node (lf 50031738707987) (lf 16443482325) (lf 3506557) (lf 50031738707987)) (node (lf 102816082649227) (lf 108807456308923179341512744) (lf 16241770610) (lf 102816082649227)) (node (lf 35737953558553) (lf 16980549875) (lf 16643981402) (lf 35737953558553))) (node (node (lf 1812127763) (lf 1663051) (lf 3162443) (lf 1812127763)) (node (lf 8117414157133615939732) (lf 136354006204616) (lf 136349106503696) (lf 8117414157133615939732)) (node (lf 96768768655502) (lf 129207784521898) (lf 12482887738) (lf 96768768655502)) (node (lf 1414163272303001642) (lf 1711436585663037532) (lf 133057014022256) (lf 1414163272303001642)))) (node (node (node (lf 11208351879) (lf 12953559197) (lf 3383707) (lf 11208351879)) (node (lf 47830433718279) (lf 5302214727) (lf 3162467) (lf 47830433718279)) (node (lf 10805813393) (lf 121510263619740) (lf 105563585773596) (lf 10805813393)) (node (lf 16308920467) (lf 7583965233) (lf 704579) (lf 16308920467))) (node (node (lf 13624254603) (lf 614467) (lf 3309863) (lf 13624254603)) (node (lf 119307280507029) (lf 102158438002440724053245970) (lf 3375481) (lf 119307280507029)) (node (lf 10847144904496058220550) (lf 1892455) (lf 15435874339) (lf 10847144904496058220550)) (node (lf 1499191) (lf 133605898215603) (lf 827478) (lf 1499191))) (node (node (lf 96216999387271) (lf 5436416009) (lf 3350935) (lf 96216999387271)) (node (lf 12550643867) (lf 1540279456911376406) (lf 85771570872336) (lf 12550643867)) (node (lf 128655344099466) (lf 136905372803273) (lf 105565330604086) (lf 128655344099466)) (node (lf 66524816023577) (lf 2039929) (lf 16241279077) (lf 66524816023577))) (node (node (lf 10403111059) (lf 99740291179273090748661770) (lf 3408215) (lf 10403111059)) (node (lf 1319063) (lf 1558296054712647754) (lf 100065759117336) (lf 1319063)) (node (lf 35737416572945) (lf 139104396091627) (lf 126456320278586) (lf 35737416572945)) (node (lf 102816351084699) (lf 139104664527069) (lf 138554706460786) (lf 102816351084699))))) (node (node (node (node (lf 1138823) (lf 1548349) (lf 139104060407996) (lf 1138823)) (node (lf 14161436819) (lf 14027432139) (lf 3391835) (lf 14161436819)) (node (lf 87971266216078) (lf 6241869909) (lf 10201284632) (lf 87971266216078)) (node (lf 1466419) (lf 138554371817676) (lf 138550948364346) (lf 1466419))) (node (node (lf 84122371432583) (lf 35738222010417) (lf 3522841) (lf 84122371432583)) (node (lf 100615582834835) (lf 7583965263) (lf 3342701) (lf 100615582834835)) (node (lf 88521223381137) (lf 1585317652275527712) (lf 10469810204) (lf 88521223381137)) (node (lf 1515699) (lf 132506990739664) (lf 16643981379) (lf 1515699))) (node (node (lf 13624369291) (lf 1679561) (lf 3277107) (lf 13624369291)) (node (lf 7969822190145161576596) (lf 7852433491) (lf 3539321) (lf 7969822190145161576596)) (node (lf 100067236438150) (lf 128108608413863) (lf 12886327360) (lf 100067236438150)) (node (lf 100617327796375) (lf 133605831098546) (lf 16643981398) (lf 100617327796375))) (node (node (lf 97316510998665) (lf 13490512009) (lf 3522881) (lf 97316510998665)) (node (lf 33537051025421) (lf 8120901719) (lf 9664315408) (lf 33537051025421)) (node (lf 7315267629) (lf 7315742795) (lf 128655075131446) (lf 7315267629)) (node (lf 12953526425) (lf 136905641238745) (lf 133056342933606) (lf 12953526425)))) (node (node (node (lf 1105927) (lf 68723570860061) (lf 3260675) (lf 1105927)) (node (lf 10268876947) (lf 14832771277) (lf 3318163) (lf 10268876947)) (node (lf 35736342732817) (lf 68725718605853) (lf 133051108442136) (lf 35736342732817)) (node (lf 11289668611578869858322) (lf 925775) (lf 126456722931776) (lf 11289668611578869858322))) (node (node (lf 109961364447366) (lf 1441187618644951072) (lf 3178789) (lf 109961364447366)) (node (lf 12282159251) (lf 132505178546321) (lf 3424627) (lf 12282159251)) (node (lf 319523) (lf 15705358563) (lf 133051376877596) (lf 319523)) (node (lf 1548473) (lf 1990771) (lf 15435874382) (lf 1548473))) (node (node (lf 86321394720907) (lf 1630279) (lf 3506487) (lf 86321394720907)) (node (lf 1269787) (lf 16443416787) (lf 3391869) (lf 1269787)) (node (lf 7046766601) (lf 127558852591782) (lf 15436464230) (lf 7046766601)) (node (lf 100617260679318) (lf 13724936103172250566740) (lf 15704342618) (lf 100617260679318))) (node (node (lf 7674638256168252850312) (lf 15638143177) (lf 3293509) (lf 7674638256168252850312)) (node (lf 121506572230797) (lf 8120901657) (lf 128652524994576) (lf 121506572230797)) (node (lf 96218744414351) (lf 129758144512202) (lf 138550679928886) (lf 96218744414351)) (node (lf 1116998273120780440) (lf 136905573990584) (lf 133056611369066) (lf 1116998273120780440)))) (node (node (node (lf 11208302727) (lf 12685107357) (lf 3449251) (lf 11208302727)) (node (lf 14295441557) (lf 15906480269) (lf 3490145) (lf 14295441557)) (node (lf 4362346521) (lf 139103053717661) (lf 11678220316) (lf 4362346521)) (node (lf 16308953267) (lf 1974385) (lf 136352327729216) (lf 16308953267))) (node (node (lf 5033385995) (lf 106115489988768) (lf 3309861) (lf 5033385995)) (node (lf 48932092846103) (lf 63228026200147) (lf 3309941) (lf 48932092846103)) (node (lf 368681) (lf 860261) (lf 639011) (lf 368681)) (node (lf 2007229) (lf 1666395641519685682) (lf 16643981390) (lf 2007229))) (node (node (lf 9731956875) (lf 1646665) (lf 3440955) (lf 9731956875)) (node (lf 50031738707979) (lf 14832803989) (lf 3539325) (lf 50031738707979)) (node (lf 129205167055019) (lf 136905372803303) (lf 16644423800) (lf 129205167055019)) (node (lf 66524816023607) (lf 16980582645) (lf 16912449626) (lf 66524816023607))) (node (node (lf 3422773267) (lf 50033081294923) (lf 3342667) (lf 3422773267)) (node (lf 8117414157133615890572) (lf 119311240331416) (lf 138548129792016) (lf 8117414157133615890572)) (node (lf 96218677297294) (lf 1941613) (lf 12482953274) (lf 96218677297294)) (node (lf 1414163272303001626) (lf 1711436585663037500) (lf 136355548954736) (lf 1414163272303001626)))) (node (node (node (lf 13355835527) (lf 16980123837) (lf 3522833) (lf 13355835527)) (node (lf 47832447000599) (lf 5302214671) (lf 3309923) (lf 47832447000599)) (node (lf 12953329821) (lf 193520221225040) (lf 10469531676) (lf 12953329821)) (node (lf 133603213631667) (lf 132507057856721) (lf 737347) (lf 133603213631667))) (node (node (lf 10403045515) (lf 680003) (lf 3244331) (lf 10403045515)) (node (lf 101715094462601) (lf 133604958691475) (lf 3408249) (lf 101715094462601)) (node (lf 100617059360903) (lf 7047274567) (lf 15704342563) (lf 100617059360903)) (node (lf 1396146674501828646) (lf 134156727894226) (lf 15435874390) (lf 1396146674501828646))) (node (node (lf 11745239183) (lf 7047159881) (lf 3375425) (lf 11745239183)) (node (lf 102814874558611) (lf 1540278906820018198) (lf 11678122000) (lf 102814874558611)) (node (lf 3288703019) (lf 131957033582792) (lf 12214452278) (lf 3288703019)) (node (lf 12953526455) (lf 1693419988130267224) (lf 16643981413) (lf 12953526455))) (node (node (lf 12013723795) (lf 13691871370) (lf 3424599) (lf 12013723795)) (node (lf 1319055) (lf 1558296054712647706) (lf 102264782405656) (lf 1319055)) (node (lf 106114751783057) (lf 132507057873101) (lf 128655343566906) (lf 106114751783057)) (node (lf 103366643826858) (lf 139104127525053) (lf 138555109113976) (lf 103366643826858))))) (node (node (node (node (lf 1204359) (lf 35738222026797) (lf 1139544861982818492) (lf 1204359)) (node (lf 7748434236364146507923) (lf 14832738507) (lf 3440987) (lf 7748434236364146507923)) (node (lf 1318945) (lf 6241869901) (lf 126454038577176) (lf 1318945)) (node (lf 32439284424723) (lf 138554573168844) (lf 12885540928) (lf 32439284424723))) (node (node (lf 110510650499207) (lf 1441187618913452080) (lf 3375389) (lf 110510650499207)) (node (lf 10268893319) (lf 5436465169) (lf 3285391) (lf 10268893319)) (node (lf 106113677893785) (lf 1859683) (lf 126454307012636) (lf 106113677893785)) (node (lf 1548467) (lf 132506990739632) (lf 16912449603) (lf 1548467))) (node (node (lf 13624500363) (lf 1745097) (lf 3359031) (lf 13624500363)) (node (lf 7969822186296669536392) (lf 5973385237) (lf 3187075) (lf 7969822186296669536392)) (node (lf 126456052375686) (lf 127008828350631) (lf 1425486) (lf 126456052375686)) (node (lf 101167352135846) (lf 2007157) (lf 16912449622) (lf 101167352135846))) (node (node (lf 6493974569610265067656) (lf 14564335817) (lf 3547567) (lf 6493974569610265067656)) (node (lf 85837127663781805736280084) (lf 5973401625) (lf 9664380944) (lf 85837127663781805736280084)) (node (lf 97318524510375) (lf 7315742763) (lf 131953610063926) (lf 97318524510375)) (node (lf 16711688377) (lf 136905641107641) (lf 136354877866086) (lf 16711688377)))) (node (node (node (lf 2617319431) (lf 68723839311901) (lf 3293443) (lf 2617319431)) (node (lf 117108257235091) (lf 15906513101) (lf 3375457) (lf 117108257235091)) (node (lf 2214830097) (lf 8389369885) (lf 136349643374616) (lf 2214830097)) (node (lf 11289920813158002606098) (lf 876647) (lf 128655746220096) (lf 11289920813158002606098))) (node (node (lf 2885787659) (lf 106115288670369) (lf 3195173) (lf 2885787659)) (node (lf 12282159239) (lf 131955422757064) (lf 3506547) (lf 12282159239)) (node (lf 352291) (lf 16242229475) (lf 136349911810076) (lf 352291)) (node (lf 1515669) (lf 64329148424243) (lf 15704342606) (lf 1515669))) (node (node (lf 112710479126669) (lf 47834058006599) (lf 3522871) (lf 112710479126669)) (node (lf 50029725442059) (lf 14832836821) (lf 3416479) (lf 50029725442059)) (node (lf 1400875) (lf 127008761233574) (lf 15704899690) (lf 1400875)) (node (lf 1515577) (lf 139104933028083) (lf 16107044954) (lf 1515577))) (node (node (lf 1204243) (lf 14564270217) (lf 3342661) (lf 1204243)) (node (lf 6936696433977169445004) (lf 136903762026649) (lf 131951059927056) (lf 6936696433977169445004)) (node (lf 96768768688294) (lf 129758144512170) (lf 105565599039546) (lf 96768768688294)) (node (lf 1531963) (lf 136904768684216) (lf 136355146301546) (lf 1531963)))) (node (node (node (lf 13355786375) (lf 16980091067) (lf 3514795) (lf 13355786375)) (node (lf 1237015) (lf 5436465227) (lf 3514795) (lf 1237015)) (node (lf 4362346513) (lf 139103053652125) (lf 100066027552796) (lf 4362346513)) (node (lf 12550824083) (lf 7584161873) (lf 138551351017536) (lf 12550824083))) (node (node (lf 10403029131) (lf 106115221553312) (lf 3326245) (lf 10403029131)) (node (lf 48932092846101) (lf 63228026216531) (lf 3342709) (lf 48932092846101)) (node (lf 1315106069726691362) (lf 893029) (lf 704547) (lf 1315106069726691362)) (node (lf 2007189) (lf 1666395090623021106) (lf 16912449614) (lf 2007189))) (node (node (lf 96216999387275) (lf 5973352521) (lf 3506491) (lf 96216999387275)) (node (lf 10537361555) (lf 1540279456911474758) (lf 3383707) (lf 10537361555)) (node (lf 129204361715851) (lf 132506789404873) (lf 16912859260) (lf 129204361715851)) (node (lf 66524279136281) (lf 16712114389) (lf 15435874405) (lf 66524279136281))) (node (node (lf 10134659219) (lf 58829979639883) (lf 3162451) (lf 10134659219)) (node (lf 10805797007) (lf 136354006204568) (lf 85772107743256) (lf 10805797007)) (node (lf 1450033) (lf 68727060930667) (lf 12482986042) (lf 1450033)) (node (lf 1414163272302936090) (lf 1711436585662906428) (lf 138554572243056) (lf 1414163272302936090)))) (node (node (node (lf 11208417415) (lf 139101174472861) (lf 3178773) (lf 11208417415)) (node (lf 47832446984211) (lf 1712209) (lf 3342691) (lf 47832446984211)) (node (lf 10805780625) (lf 193520221224992) (lf 10469621788) (lf 10805780625)) (node (lf 133602945163411) (lf 132507057856689) (lf 15435874371) (lf 133602945163411))) (node (node (lf 11476787339) (lf 811075) (lf 3309867) (lf 11476787339)) (node (lf 119309428072601) (lf 16242082003) (lf 3424633) (lf 119309428072601)) (node (lf 127005875364007) (lf 7047274535) (lf 16241279011) (lf 127005875364007)) (node (lf 1396146674501828630) (lf 134156727894194) (lf 15704342614) (lf 1396146674501828630))) (node (node (lf 11745222795) (lf 14027399367) (lf 3408193) (lf 11745222795)) (node (lf 12550627475) (lf 1777753) (lf 100065222246416) (lf 12550627475)) (node (lf 3020251149) (lf 136355080093896) (lf 12214517814) (lf 3020251149)) (node (lf 12416639129) (lf 1693419988130267192) (lf 16912449637) (lf 12416639129))) (node (node (lf 14161207443) (lf 1679437) (lf 3490135) (lf 14161207443)) (node (lf 1269911) (lf 1558296054712582170) (lf 105563317338136) (lf 1269911)) (node (lf 132504104607919) (lf 139104127639757) (lf 131953878499386) (lf 132504104607919)) (node (lf 103366643826842) (lf 139104597410012) (lf 103366643826842) (lf 103366643826842))))) (node (node (node (node (lf 1204363) (lf 35738222026781) (lf 3162371) (lf 1204363)) (node (lf 1243039678253408274) (lf 15906480331) (lf 3490139) (lf 1243039678253408274)) (node (lf 18143888220177) (lf 8389369947) (lf 128653061865496) (lf 18143888220177)) (node (lf 63225878470707) (lf 925803) (lf 12885606464) (lf 63225878470707))) (node (node (lf 110511187435657) (lf 1441187618913452064) (lf 3490077) (lf 110511187435657)) (node (lf 12282175639) (lf 7583965201) (lf 3359091) (lf 12282175639)) (node (lf 106113677893777) (lf 106993846205060452603936802) (lf 128653330300956) (lf 106113677893777)) (node (lf 1466517) (lf 132506990543024) (lf 704590) (lf 1466517))) (node (node (lf 7453250302387237781643) (lf 1745101) (lf 3408183) (lf 7453250302387237781643)) (node (lf 7969822190145161576584) (lf 14564368595) (lf 3219847) (lf 7969822190145161576584)) (node (lf 3825606697) (lf 127558852821190) (lf 1425494) (lf 3825606697)) (node (lf 101167352135830) (lf 68727597867123) (lf 827482) (lf 101167352135830))) (node (node (lf 7674566190327676371080) (lf 15638077641) (lf 3178821) (lf 7674566190327676371080)) (node (lf 85837127663781805736280076) (lf 66526426882073) (lf 9664413712) (lf 85837127663781805736280076)) (node (lf 97318524510351) (lf 7181459531) (lf 133053121708086) (lf 97318524510351)) (node (lf 16711622809) (lf 136905574121688) (lf 138553901154406) (lf 16711622809)))) (node (node (node (lf 2617434119) (lf 12953559227) (lf 3326211) (lf 2617434119)) (node (lf 10537345173) (lf 14027432077) (lf 3408225) (lf 10537345173)) (node (lf 4362346525) (lf 68725718556701) (lf 138548666662936) (lf 4362346525)) (node (lf 12550856883) (lf 876623) (lf 131954281152576) (lf 12550856883))) (node (node (lf 5033271307) (lf 106115490054320) (lf 3227941) (lf 5033271307)) (node (lf 819738705199775878) (lf 114912656949392) (lf 3539315) (lf 819738705199775878)) (node (lf 417827) (lf 16242262243) (lf 138548935098396) (lf 417827)) (node (lf 2007225) (lf 1666395641519816786) (lf 16107044942) (lf 2007225))) (node (node (lf 112159850864778) (lf 98531217785703672605851654) (lf 3359035) (lf 112159850864778)) (node (lf 50031738724379) (lf 16443449557) (lf 3441021) (lf 50031738724379)) (node (lf 10994736873683535806474) (lf 1908841) (lf 16107552880) (lf 10994736873683535806474)) (node (lf 35737953558569) (lf 16712114419) (lf 16241279066) (lf 35737953558569))) (node (node (lf 5570207763) (lf 15638012041) (lf 3342663) (lf 5570207763)) (node (lf 8117288054694580748428) (lf 136903761928345) (lf 133050571571216) (lf 8117288054694580748428)) (node (lf 96768768688270) (lf 129758144315562) (lf 12482797626) (lf 96768768688270)) (node (lf 33539064487963) (lf 2072701) (lf 138554169589866) (lf 33539064487963)))) (node (node (node (lf 10134610055) (lf 139100906021021) (lf 3547567) (lf 10134610055)) (node (lf 47830433718291) (lf 5436465223) (lf 3539297) (lf 47830433718291)) (node (lf 10805813401) (lf 138553297895628) (lf 102265050841116) (lf 10805813401)) (node (lf 16308986035) (lf 7584161841) (lf 639043) (lf 16308986035))) (node (node (lf 11476770955) (lf 581699) (lf 3162407) (lf 11476770955)) (node (lf 84628054252200188107210760) (lf 102157552558725185994768402) (lf 3252619) (lf 84628054252200188107210760)) (node (lf 1368103) (lf 958565) (lf 737315) (lf 1368103)) (node (lf 1098981675520901268) (lf 134706483585203) (lf 737366) (lf 1098981675520901268))) (node (node (lf 9731956871) (lf 7047094345) (lf 3522875) (lf 9731956871)) (node (lf 10537361547) (lf 1540279456911474710) (lf 83572547584016) (lf 10537361547)) (node (lf 129205167022219) (lf 136904835915977) (lf 102266795671606) (lf 129205167022219)) (node (lf 66524816023593) (lf 16980549845) (lf 16107044965) (lf 66524816023593))) (node (node (lf 10403094675) (lf 50033081278475) (lf 3359063) (lf 10403094675)) (node (lf 1319067) (lf 136354006106264) (lf 11678187544) (lf 1319067)) (node (lf 35737416605713) (lf 110016382146554406048989228) (lf 12483076154) (lf 35737416605713)) (node (lf 1414162721943142426) (lf 1711436585126035516) (lf 136355683172466) (lf 1414162721943142426)))) (node (node (node (lf 13355901063) (lf 16980091037) (lf 3277077) (lf 13355901063)) (node (lf 47832446984199) (lf 5436465229) (lf 3211625) (lf 47832446984199)) (node (lf 12953329817) (lf 193520221159456) (lf 10469687324) (lf 12953329817)) (node (lf 133603213598867) (lf 132507057660081) (lf 15704342595) (lf 133603213598867))) (node (node (lf 13624270987) (lf 630857) (lf 3326251) (lf 13624270987)) (node (lf 6789122479188201341064) (lf 14228807826) (lf 3449251) (lf 6789122479188201341064)) (node (lf 127005338427527) (lf 6913024071) (lf 16643981347) (lf 127005338427527)) (node (lf 1396146674501730326) (lf 134156727763122) (lf 16107044950) (lf 1396146674501730326))) (node (node (lf 11745222791) (lf 14564270279) (lf 3440961) (lf 11745222791)) (node (lf 12550627467) (lf 5973401685) (lf 102264245534736) (lf 12550627467)) (node (lf 4094042157) (lf 136355549880520) (lf 12214550582) (lf 4094042157)) (node (lf 16711622839) (lf 1693419988130136120) (lf 128658296356966) (lf 16711622839))) (node (node (lf 12013756563) (lf 5167996941) (lf 3539287) (lf 12013756563)) (node (lf 1269903) (lf 1558295504352788506) (lf 10201186328) (lf 1269903)) (node (lf 132503030849681) (lf 139104396091597) (lf 133053390143546) (lf 132503030849681)) (node (lf 103366643761306) (lf 139104597409980) (lf 103366643761306) (lf 103366643761306))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17f61c4838b0b55 0x116a2ffc2650491 0x105c231460189aa 0x180e25f84bc88c7) (w 0xca41a3460588be 0x182625f84908c0f 0xf7c190860b897a 0x183e26a84b88c1b)) (q (w 0x113a308c4d50919 0x184e246844f89aa 0x4d4235848b0865 0x45419044338482) (w 0x183e30784448c2b 0x5ca260c4150981 0xc24294461782a6 0x81c29446198b9a))) (q (q (w 0xa9c08883208c37 0xe1c1c685e08c3b 0xc2408b851e8c3f 0xb8c17585b70a02) (w 0x18860828321063e 0x1102311c19f0011 0x4d40c6842b098a 0x11060e981ba831b)) (q (w 0xaa312c2090449 0x113c22d46278026 0x18ae1bc83a28c53 0x123a316c3530749) (w 0x1322317c4cb099a 0x125424946318832 0xc7c319c4610927 0x112620984488c6b)))) (q (q (q (w 0x18de26584cd08b9 0x1234240c4d50901 0x18ee20a84548c73 0x121a228c4cd08a1) (w 0x1204264463b8c76 0x18fe31a82288c7b 0x354320c0d70011 0x107c25284308c87)) (q (w 0x111220fc087026a 0x13041ef443189aa 0x191630283de8983 0x6fc323c43108b5) (w 0x105620a844a8c93 0x11da325c4bf08f5 0x193e25c864d89aa 0x170a260c4c108f9))) (q (q (w 0x19462c3855d03a6 0x15a2329c13d0395 0x123232ac55d05c6 0x133426546578c9a) (w 0x11de30084768997 0x902300c20f0ae5 0xe2c2c2465988ce 0x104421a465b8b1e)) (q (w 0xf3c1f54411826a 0x7f402081fa886b 0x197e31982288cbb 0x22330c1510011) (w 0xdba331c0df01ba 0x5f4117466582a6 0x19a622884468ccf 0xdb2335c1c103e6))))) (q (q (q (q (w 0x1334241466d8652 0x17d2337c4790907 0x16ea338c5e706a6 0x153a339c5bf06a6) (w 0xd2a33ac54b06a6 0x4f40b94677827a 0x824103852e8cf3 0x14ac103857e8cf7)) (q (w 0x149c10685ee8cfb 0x169c1c885ba8cff 0x1a0e0a8816e8d03 0xe9c1d2826706b9) (w 0xe341c485e88d0b 0x99413583a88d0f 0x151c17185528d13 0x1a2e14683848aa7))) (q (q (w 0x192255c4bf0955 0x129a25fc037007a 0x1a3622d84d589aa 0x1a3e1fa8637044d) (w 0xc8a318c631094d 0x104c26743238c16 0x7f2209c4bd07ea 0x12ea25ec1a30356)) (q (w 0x131420344bb8996 0x1a4617583de899f 0xec2254c4cd0951 0x116c0c18419094e) (w 0x1a4e1368028899b 0x163234ac0bf0186 0x234bc5ed03a6 0x22203c409080e)))) (q (q (q (w 0x702204c0ad0156 0xf82334c1f10cd2 0x5ca307c1bf0c1e 0x74c286469982b2) (w 0x18a40fa469b83a2 0x1a7e08d82308d3b 0xfd220bc41708ad 0x7543484457878e)) (q (w 0xc8e17583230d23 0x10e020804306e1 0xe941d38267055d 0xf401f83708d43) (w 0x1a9630583e08d47 0x5ba353c37906d9 0x80c20046a982a6 0xde41fe46ab878a))) (q (q (w 0x1abe32381bc8d5b 0x1ac620181b307f9 0x1ace34c804102e5 0x140235ac18703e5) (w 0x6e432881d5023e 0x1ade1aa83a28373 0x11d623384c508e9 0x11c215bc241056e)) (q (w 0xf1c2da4471898a 0x1aee10884008d73 0x146235ec1d50b25 0xd741d146bf8416) (w 0x106425383ae8d83 0xf9c0d783ec8833 0x1b0e17383de894f 0x8ca362c15502e5)))))) (q (q (q (q (q (w 0x119a363c2350356 0x119e1208001099e 0xff2267c19b0395 0x33c28f46c9859e) (w 0x97c12846cb8b6e 0x197e32f831c8d9b 0xf0a367c2d10775 0x6440e346d18336)) (q (w 0x9cc13b84668323 0x99c12e834a88cf 0x1b5610682268da7 0xe0a322c645044d) (w 0xad42ae46d78522 0x98c01546d98abe 0xd4c1d446db802a 0xb6432b83208dbb))) (q (q (w 0x5d41a783a88dbf 0x1b860ec822b07c2 0x1b8e0d481b303f5 0xc72372c30705f9) (w 0x11ca373c2fb0c72 0x413c840f08b2 0xeec0d483c288e7 0x1bae0c983bc8dd3)) (q (w 0x14c376c11d0205 0x105620a847c80a7 0xe442a546ef837a 0x1bce0c181bc8de3) (w 0x11ee23d86090639 0xc82023c04b008d 0x11b412046098542 0x1bd60c983be88db)))) (q (q (q (w 0xfda222c6110889 0x18bc1f846118c6e 0x125423e46f78636 0x1136232844c88fb) (w 0x1a237cc20b03e5 0x46c11946fb80a2 0x1bfe22681c08dfb 0x1c06010801f0391)) (q (w 0x12ca381c3290dd1 0x9041e4846b0916 0x11ae0f283ea8793 0x1baa382c07d038d) (w 0x68c1de46eb879e 0x841284707886a 0x1c2e1a387098692 0xf9a386c35f068d))) (q (q (w 0x45426d470f86a6 0x1c4e1e283f48e23 0xc6a37ac3cf0de9 0xe9a38ac2d90cae) (w 0x11d412047178552 0x121e24a848688eb 0xdb41b5804504f5 0xc1c1fe8554808b)) (q (w 0x9c41b547198602 0x1c76101822e8e37 0xe8a38fc34f0749 0x4b40a7472186a6) (w 0xd461998350829f 0xf2a13cc23904f1 0x4bc0c543cb866e 0xdde19a83768317))))) (q (q (q (q (w 0x4e215cc23b0571 0x8dc127412b8256 0x4c609883268273 0x170a127c05d0d89) (w 0x4bc0c641b98372 0xc9e11c8472831b 0x2233c23908cd 0x103c000440d881a)) (q (w 0x62058000881f 0x4d2205c42b0269 0x10bc09a442b885a 0x9062348240826b) (w 0x106a213c495084d 0x1194211441b88ca 0x10a623284288847 0x10da216c4c50931))) (q (q (w 0x131c215442f898a 0x4d625b81348857 0x902000c4a50001 0x122c2104241894a) (w 0x1036245840c8843 0x103a21bc459087d 0x8f4098440f88b2 0x20c15f41318662)) (q (w 0x10fe06786f8847b 0xe9a22cc207044d 0x95421944658522 0xf7c32782d684ab) (w 0x11ce16486ce88d3 0xb2e1de82cb0785 0xbf2245c0d903f9 0x33c24ac3f70c7a)))) (q (q (q (w 0x8a224cc20b0616 0x1f415f44a58c22 0x1276207849c896f 0x1316115860507c1) (w 0xe9c1d18175069e 0x181615883be898f 0x71a327c00501c1 0x712362c19d0156)) (q (w 0x1292367c3e90682 0xe8c1d4837302ea 0x73438e44a586a6 0x18f631e82fa8df3) (w 0xfd2234c09b08d1 0x26c16b463d8c7a 0x1c8e00c80088e3b 0xf7a234c1d508d1))) (q (q (w 0xde402244138826 0x89c35583de8e4b 0x11fc32684630972 0x10ac24f83508d57) (w 0x10ae24e813086a3 0xfaa24ec3530e15 0x127e1fa81cd078a 0x8a2393c28506d5)) (q (w 0xe8c0ba82a90e22 0x124c30a4711874a 0x1c44154846109b6 0xf4438c44db8746) (w 0x11d415c461586fe 0x11d614b831a8573 0x120c325848f05aa 0x195c16a4711890a))))))) (q (q (q (q (q (q (w 0xbe414a82990636 0x1c6615a87118e22 0x1ca618983150491 0x1b22395c24705e1) (w 0x1cb617886c9859a 0xdda397c113044d 0x6a40fe44a18942 0x1cce38c85468e63)) (q (w 0xde435847358aa6 0x15541c7854d0e6f 0x153c39a8301060e 0x99c1d247358716) (w 0x1c0c3784739874e 0x1c4415887350aa2 0x15322a9c5530a8e 0x154e2a9873b871e))) (q (q (w 0xe3c2a683290e49 0x153c2a8854b0c2a 0xc1c2aa87350716 0xef22a6c3910aa6) (w 0x49c119455387a2 0x185610c869e824f 0x152234fc21d0d3d 0x18bc18e454d8a9a)) (q (w 0x18cc18e462f87ea 0xda41a34735844e 0xd3413083488e7b 0x8040d281fe84c3) (w 0x994135862a8e7f 0x1141aa832c8e83 0x7123a1c3790c56 0xf141f447458336)))) (q (q (q (w 0x132c11383f5039a 0xc7c24b848f08c6 0x53a252c4a5053a 0x129221dc1350876) (w 0xdfc1fe44a586a6 0x72c0d181c887fb 0x1d2605681410e8f 0x1c2a3a5c1cd07d1)) (q (w 0x9223a6c34704be 0x17fa3a7c2ef05da 0x129a2ffc2cd0516 0x824113475186b2) (w 0x1d5610482288ea7 0xf4c3abc2150801 0x1d6e1a984a68eb3 0xe441c5854b0a9e))) (q (q (w 0x77c1f5475d8a9a 0x1d861c5854e8ebf 0x19d61c8838b0ce9 0x1d7416e87330aa1) (w 0x197a399c549060e 0x19d42a647638412 0xa8c315854e8ecb 0x7c366454f853a)) (q (w 0x1da6197874c8ecf 0x87412484db0a85 0xde420186c90406 0x144c18082dd0e82) (w 0x151c38c87610612 0xb742a885490a9e 0x1d9439985550eba 0x1bc43ae87650ed2))))) (q (q (q (q (w 0x1526194874c89b7 0x12922a7c3cf0ebd 0x66c0fe45558412 0xf3c0cb83be8de3) (w 0x19d42a4854a8e67 0x1cec26d854d0722 0x136c1e7854c8a93 0x15241f3854c89b7)) (q (w 0x1c3a26dc76509b6 0x6ac1ff4549879e 0x15360d584008a97 0x8f61dd823d0779) (w 0x4e233ac37b0491 0x103c193846f047e 0xbec008803300e2 0x4616b82d505f2))) (q (q (w 0x1c7209cc3cb075d 0xad4008423f85ca 0xde43a0872c8023 0x10661928418864f) (w 0xe5e1f083970455 0xc62237c60b0639 0xeb40de460b848a 0x1d043648248875b)) (q (w 0x90c39546c986f2 0x1cae08f82348e3b 0x8241fb836503e1 0x1cee0cf82008e5b) (w 0x123432684810021 0x110c0c54011863a 0x110e0c183b48317 0x12b23a0c2e30641)))) (q (q (q (w 0xad416b475d88fa 0x1d8615a82d48ebf 0x1512322c3c70c89 0xf4c1f544db89b6) (w 0x1d961e984008a8b 0x10023b4c3d307d1 0xa441d1476b87a2 0x9ac1af43a38492)) (q (w 0x1dbe0d983e88edb 0x1c323b8c0cf05f5 0xe3c2ad47738652 0xc1c3b147758ac6) (w 0xb14037841e8ec7 0xbec0a38161016a 0x89c11480e701ca 0x123423184290902))) (q (q (w 0x15a205ac207092e 0x54c100441f83b2 0xc1c31a87548eef 0x184630887548ef3) (w 0x1cd20abc1570401 0x1d5239ac2eb03b2 0x8023bdc2090d3a 0xc1c2b5477d834a)) (q (w 0x158c1c585650c56 0x1c641358265071e 0x1584303856705ba 0xe3c2b1825f0722) (w 0x156c2ae855f04d6 0x1c6618486e684cb 0x1b642ad87110ab9 0x157c2b382dd060e)))))) (q (q (q (q (q (w 0xcb439386ac8e23 0x1b24193835307c6 0x1c442b5862b06f2 0xe442ad43e38eea) (w 0xb3c16383ba8e23 0x1c4638885608777 0xe9c33681650a81 0xd341dd824906f6)) (q (w 0x9941f187110652 0xe2c2ad43e38eea 0xf8e1f1877f8aca 0xe923c0c05902e1) (w 0xbc23c1c34b02ca 0xa0c1b7878306a6 0xf8c1328247051a 0xe2c2b283910ac2))) (q (q (w 0x16c0b847838a82 0x15841b583a50682 0x15942a0817f0722 0xe6c39e47858716) (w 0x15941c885610f0a 0xc1c2af473d8716 0xca42b383c70dee 0x1cf41b7837106e6)) (q (w 0x1bde1c88561053a 0xe941b4805b02dd 0x1bdc2b48353068e 0x1ab4157856b02fe) (w 0x15841f185ff05ba 0x15041c585650722 0x9943c18249059e 0x1bde0bf816e8ad3)))) (q (q (q (w 0x9ec0aa803f055e 0x15942a087830ad2 0xfe1f182650716 0x156a1f1c15303fd) (w 0xe840b8403f807e 0xfc3ba43a18682 0x15a616382be807f 0x1cf60aa814502e5)) (q (w 0xc6a3c1c1a50801 0x100c2b54785860e 0x118c11487550406 0x155c08a8321092e) (w 0x5f433284dd0ab2 0x17fc14182a902ea 0xdec39083a5053a 0x15841a9854105ba))) (q (q (w 0x158c1c585650722 0x5c23c3c55b071e 0x1e2e157878982fe 0x1e2c390836902e5) (w 0x944385801b0042 0xfc13283530f0e 0xe442b0838f0ac6 0x156c2a0838b0aca)) (q (w 0x54c06c81fe8f0f 0x8342ab85150f17 0x118c11487550406 0xa9408a8321092e) (w 0x5f40bf855909ba 0x15ac1d4878d82ea 0xe3c2b182dd0c56 0x156c2a0838b0aca))))) (q (q (q (q (w 0x5c41a2870a8f1f 0x1e3c157817f00b6 0xe442b0803f04ca 0x156c2a0838b0aca) (w 0x5c400d86cc868b 0x15ac1a2878d0686 0x92416682cf0d5a 0x158c01f826505ba)) (q (w 0x15941c88561071e 0x1c742ad85410716 0xb1c25b403f8f0e 0xc7431c82f884cb) (w 0xbfc33782d4868b 0x1ab60cb81fa8cdf 0xdc41b6828704f5 0xbd412282f68e3b))) (q (q (w 0xbde0f1823085eb 0x5ec2a042198432 0x1e360cf81fc8f0f 0xef236dc6db00cd) (w 0x8d23c7c197079e 0x1fc0fd47918242 0xa44360479383fe 0x1e561ad84a68d83)) (q (w 0xd341a781370c1d 0xa0c1574797868e 0x1926324822a855f 0x4a23ccc07b0011) (w 0x54439f422d845a 0x1e7609e81c88f37 0x4a205ec0bd0459 0x744324412982fa)))) (q (q (q (w 0x19260898502845b 0x1e7e103810b0451 0x60c0c382010ae1 0x1e8e135834a8f43) (w 0x10041ff82910631 0x1e9e0c383b28f4b 0xd323d4c1870375 0xf723d5c0190036)) (q (w 0x1c05747ad878e 0x2b43cc47af8006 0xfca056c1c9038a 0xbac20944bb8976) (w 0x2940044413878e 0x19d23d9c0a10f63 0xa1c1b846758d12 0xeec11e428786da))) (q (q (w 0x1ede186831c8f6b 0x5ba383c7b50e0d 0x12b23dac15100ba 0xec39147b98926) (w 0x5ba01dc16f02da 0x1e4c01d472381fe 0x12ec1ee47bb83fe 0x1ef60d783bc8977)) (q (w 0xe0a3dfc05f0011 0xe941d487c1851a 0x1efe02e87be8f87 0x942237c46f07bd) (w 0xd3400d87c584c2 0x1f1e19483488037 0x1f260d181ab03f5 0xd323e5c081077d)))))))) (q (q (q (q (q (q (q (w 0x3dc0fe47cd8496 0xafa3e7c1a30356 0x1f4e1df87d18592 0x1f5615282a70b5d) (w 0x1f5e18383090a5d 0x144e289810909ed 0x72a24cc2750931 0xc2428b47d98346)) (q (w 0x5b402f81448fb7 0xc3419147dd82de 0xc342e947df854a 0x13c23ebc7d70a42) (w 0x16c23f0c5b3054a 0x11ec3af46b98d72 0x1ac147805088f7 0x83c11847e380ca))) (q (q (w 0xa441c047e583c6 0x10041ff81530703 0x1fa60d787c90fcf 0x40a3cdc0df0f35) (w 0x1c723f5c0dd0142 0x54c1b847ed82a6 0x1fc602f81728fdf 0x1e323f9c3c50c09)) (q (w 0xe04200478d8f96 0x1fa4118438187fe 0x4fc0b847cb841e 0xe6c15647ab8f56) (w 0x5c2133c28d04ce 0x5e3cc8017003a 0xc62156c1c9038a 0xb4616887290516)))) (q (q (q (w 0xfa41f5826b06b5 0x1b8c02081fc8737 0xc7a3f4c1a90366 0xb4420147f58546) (w 0xde41ff42d187fe 0x1fe615582488fef 0x922234c2e708d1 0x14323fdc37b06aa)) (q (w 0x14023fec2e305ca 0x1ffe3fe85c305d6 0x200627f82e50b4d 0x141a401c1a90389) (w 0xb94285480585ca 0x20260d481c6900f 0xf60b8803d02d9 0x1f0c1f482cf0ce9))) (q (q (w 0x1d741da467587da 0x7f23aec2b50ebe 0x1e62405c0dd032a 0x7fe0fe81ff02a2) (w 0x1423ccc1530dc5 0x23c06440398072 0x203e1eb8248901b 0x18fe103810f0c7d)) (q (w 0x2046121824705e5 0xae2092c1250431 0x41c3ef42198476 0x67e0cf878c820f) (w 0x1cd215cc2430e85 0x33c05a47358226 0x1d0e09d8746816b 0x13063b083c70981))))) (q (q (q (q (w 0x1c2630383290e11 0x512327c0030c9d 0x13ca010c0210686 0x14721a1c5b5054a) (w 0x5623a3c4d9054a 0x8ba3c6c16d007a 0x90c1c147df83b6 0x205605581909027)) (q (w 0xd7240bc15902dd 0x4f41cd435d9026 0x206607c81c89027 0x72a40dc0810785) (w 0x1462055c0ab033a 0x10401d419d8212 0xd24130835e903b 0xab601e82ac903f))) (q (q (w 0x1740b780410205 0x11ce239823c9043 0x208e10d81db0461 0x22412c35307d1) (w 0xfa2413c0ad0276 0x204c0e248099012 0xe12409c193079e 0xd32414c36d050e)) (q (w 0xf1c2e247c58f8a 0xb1c062482b8b82 0x7f2046c08d010a 0xda41d2407980f2) (w 0x20be0cd87bc905b 0x8ba418c2b5075d 0x1640b9483382ca 0x20de0cd81fa906b)))) (q (q (q (w 0x66c3a2801d038d 0x20ee0c781c69073 0xfcc0c1820303f5 0xa9e153860c907b) (w 0x7121aec35d0f85 0x18c422b483f827a 0xbec3f983f488af 0xb9c04d860e8c63)) (q (w 0x61c0de460f83aa 0x210610a81fc8fe7 0xfa2421c38b09fd 0xf4c11783ff073a) (w 0xf341f448458436 0x21160f28844908f 0x212609b814d02d9 0x212e086810909ad))) (q (q (w 0x3cc0788035009d 0xc00c8816809f 0x213e0908232909b 0x7c40f98031029d) (w 0x214e149838490a3 0x6cc3f480790011 0x6bc0e281c7003a 0xdcc33647e98352)) (q (w 0x3b4026831690ab 0xad43d3485781e2 0x21660bd82328f4f 0x1bda42dc19b077d) (w 0x5ec2a3485d80b6 0xba6174860890bf 0x3c42881330255 0x10c43f981870f52)))))) (q (q (q (q (q (w 0x18dc1124133889e 0x4ae217812a8c13 0x1a8c217c15502dd 0x1a0e02a86828c6f) (w 0x1f0a09ac1350941 0x128619c85bf0ce6 0x19cc25081650691 0x5d431244a18b76)) (q (w 0x134c12e84630752 0x9243fd83f30c0e 0xdec1de82cb078a 0x824336832906e6) (w 0x10e421e813287e7 0x40a099c031081a 0x1a3c1f9810502d6 0xe2c18387c50b7e))) (q (q (w 0x2042d3800500fa 0xf0c2db83c5057e 0x1a0419483bd0596 0x1d341f643f38412) (w 0xe441c583290ce6 0x73432885a70d02 0x4ca1f9c58707e6 0x7cc0f88071001e)) (q (w 0x10c422787f30f52 0x3e0c3822708b6 0xe2c18384a50b7d 0x3c32885a70b6e) (w 0x8242ae85350b32 0x1ea2038c3390b0e 0x7c409b84530892 0x16c0bf814d02e2)))) (q (q (q (w 0x4542df84e510ba 0x61c10485a70716 0xdec31641338b82 0x13941f6817f0e9e) (w 0xe2c08a85bf0ce6 0x19440e885010b4e 0xce40388133039a 0x16f41f985c10d02)) (q (w 0x169a038c5870aba 0x1c603883f3871e 0x10e605080d50205 0x10f61e182cb057d) (w 0x3a038c0710ae5 0x169a007c38f0722 0x19ce2df84d38716 0x16dc1838681094a))) (q (q (w 0xf1431e47fb8412 0x18f61e183bd0562 0x18c626584830c61 0x5c40a681370cd1) (w 0xf3c235466982de 0xa9e3ff82a688d7 0x1c4428c17d0ce5 0x218e0f2861490c3)) (q (w 0x1b1a432c30b0b6d 0x1b2c31e4867823e 0xe3c2de83290b6e 0xc3410585a70d02) (w 0x15cc363811b0a3e 0x2cc3d4463d80e2 0x114c2498449063a 0x53409b81f108aa))))) (q (q (q (q (w 0x3ec0b781710cd2 0x147c280830d0416 0x1b1c0c3811b023e 0x15742b9863d0b82) (w 0x1b1a059c86100e2 0x1c4059810510c2 0x2ce412818080e3 0xfdc0a688550b79)) (q (w 0x113c26581f10e5a 0x1944113845b08ba 0x161c10487fb0d02 0x18f60c185b7060e) (w 0x2fc06b80130011 0x68c04a81a70206 0x5fc21c866902e2 0x147c28084e500b6))) (q (q (w 0x15740878113022a 0x16fc2c382090306 0x1c431e810509a6 0x4cc007463d8ae6) (w 0xe2c2df88250ca2 0x6a40d185a70d02 0x14d42cc863d0b82 0x161c10480710aba)) (q (w 0x5ec093400f8ae6 0x6940d18666824f 0x1c426985bf0267 0x18d4115400f801e) (w 0x9bc13483a880e3 0x2fc00986928c6b 0x4e0d581b10186 0x1daa302c3cd0c09)))) (q (q (q (w 0xc243b8463d843e 0xb0e16183ca8cd3 0xe3c2df87370b79 0xe342dd43cb8716) (w 0x1cb604781b68d27 0xc7a3fdc3f30b79 0x1d3c1f64855860a 0x212642481f090c3)) (q (w 0x3c2e283cb0b4d 0xa7e14f88548797 0x1ea210cc2730431 0x10c422788499092) (w 0xb0410c4855830e 0xbf418e82e9030a 0x215424981f30cd2 0x116c230844f0902))) (q (q (w 0x16e42e18651044e 0x43c18482070aba 0x113c35a41858b0e 0xa94038421988b6) (w 0xe2c2df42c1822a 0xb04272817f05d3 0xe3c2de485582ea 0x2154174873906f2)) (q (w 0x139242ac3010e52 0x6140ba817f0582 0x147c365838b0b7e 0x3c2e2865110aa) (w 0x169c1e583010b0e 0xb020c2c5730b6e 0x5fc27283d30e96 0x1ca4174817506b2))))))) (q (q (q (q (q (q (w 0x5fc27242c18602 0x18fc1c582a50b7e 0xc040ba82c10a3e 0x1ce41fc83e68583) (w 0x1ca417483590d12 0x17040c1860485d3 0x120435a81f30cd2 0x58412a43e7889e)) (q (w 0xc740e782c50502 0x8a407280e7063e 0x116c212848d044e 0x1b2c103810f07ce) (w 0x61416082e90a3e 0xf2c18085a70b6e 0x14d42dc85990b0e 0x3c2e2855d0ae6))) (q (q (w 0x13c14980f282c3 0x46c0d781ad080a 0xa9a027c21b0d3e 0x6bc118811f0372) (w 0x147c0868401078a 0x139410d85c3009e 0x6160d78400809f 0x13a0dcc21b045e)) (q (w 0x15740be85bf02f6 0x3c2e281610372 0x6e61e287f6809f 0xe3c19185bf0b7a) (w 0x139428082a50716 0x8cc4278105023e 0x170c2ae85a70436 0x58402788510602)))) (q (q (q (w 0x19ca027c00f0b8a 0x17140b0804f108a 0xa44124400f801e 0x151a027c3a70d12) (w 0xb0c1da400f801e 0x12d409881618762 0x9562058411085a 0xe9a140c6d30d6d)) (q (w 0xb34027429386f2 0x4f43ec879c809f 0x1cd428080a70d02 0xc1c00785730412) (w 0x22153c5c30b6e 0xb06081805300ae 0xa9e2e282a70a8d 0x71a161c3290f89))) (q (q (w 0xba605382c58326 0xe9a191c3070b6d 0xa941b984e502fe 0xc7c1fb85bf053a) (w 0x124c22e84cb0fea 0xaa43fc43cb88c2 0x209c02e842e8553 0x1d540e681750d8a)) (q (w 0x8242d383cb044e 0x3c2db83070ae6 0x77c00743e78b8a 0xb742a74405854e) (w 0x3c2b981750ec6 0x70c13283c0884b 0xab421a83cf058a 0xf9c1958405084a))))) (q (q (q (q (w 0x3c2db83070aaa 0x151c2b982a70b8a 0x7c4039818c8387 0x784174407383ea) (w 0xa9c0e181130a02 0xf2c2d341c3801e 0x89c0e68812858b 0x70c2b98209058a)) (q (w 0x3c15385b7060e 0x209a174c5470b8a 0x1c4c1cd43c181ae 0x2422781410992) (w 0x60c06580d703e6 0x1b140e381c90582 0x13940f080a70646 0x44c08a851f0a02))) (q (q (w 0x70c1748105021e 0xa9c2b985c50412 0x4f43404141801e 0x77c40a8827049e) (w 0x19e20e1c00f054e 0x1efc1c685bb0942 0x3c15381df102a 0x50419785bd0726)) (q (w 0x8a20a0c5470386 0xc1c2b98209058a 0x16ea0e1c5c50b6e 0x5d4156813d0712) (w 0x151c00784050386 0x5a0a0c1410b7e 0x4f43ce81c5007a 0x5060a08586802f)))) (q (q (q (w 0x16c21c83c10205 0x13940f08547014e 0x44c08a851f0a02 0xa9c0a08105021e) (w 0x152a0a0c587001e 0xa9e1bc81c3835e 0xefc0e382c9096d 0x1fea156c19307a2)) (q (w 0xcb435342c1854e 0xab41278155027a 0x1fec40a8737104e 0x16fc0a082c1001e) (w 0x9420a0c54709a6 0xab6130834d003e 0xb0619481930aa5 0xb161aa82ab0751))) (q (q (w 0xba60d281ab0389 0x177a191c6750749 0x16c21aac61f0d0e 0xeca1c4c5eb071e) (w 0x92c1a5439b856a 0xb8c15285b28783 0x8aa1e5c31d063e 0x73e0e783e782f2)) (q (w 0x1472202c30707e9 0x2042b44425841a 0x179c19485ee8943 0x20d225ac391071e) (w 0xee438344b782a6 0xa8436f43b9876e 0x13c2150c24d05c2 0xf2e1e5831d05c6)))))) (q (q (q (q (q (w 0x14d61c783870b5d 0x152e29687470e81 0xc342fd83430e81 0xa21e5c3cb0a96) (w 0xa8c276426f84de 0x16a22a5c7d509c6 0x9ac1794553854a 0x169e1f583e9059a)) (q (w 0x107e34d841f09f1 0x17ae34d86bd09f9 0xfaa1e0c1370781 0x17b2302c3d303ce) (w 0x71a30fc5f306f2 0xa74149467583ba 0x13cc18384e68d0f 0x1af610987308d37))) (q (q (w 0x1b2e2d480cf0a39 0x1c4e19b833307b5 0xdbc1498739055d 0xd4c1f642af86f2) (w 0x1bfe37f847e8e63 0x2fa3a0c8390011 0x87c078474b811e 0xc943e64763811e)) (q (w 0x43c08a84d88fab 0x10d60f384348fb3 0x16ca38bc37b0e2d 0x30a3fac55b03a6) (w 0x1472048c2ed0122 0xad41da47f9821e 0x34c2064813830e 0xb7406140d181a2)))) (q (q (q (w 0x10361e783e881a7 0x1f323b9c2430ee5 0x86c1c047cd826e 0x7600e80c0904f) (w 0x20d60d281b30779 0x1f9217bc21b05ed 0x169c200484f823e 0x1424089858e90a3)) (q (w 0x13fc17585b290ab 0x13c417584d690d3 0xc7418f8869054a 0x140408884e490d3) (w 0x13d408884d890d7 0xbac2fd484b9096 0xc1c1a1486d8a1e 0x21b2437c321063a))) (q (q (w 0x21a64378869060e 0x1472437c2e50a09 0x14a2438c4ff0212 0xfd2439c5090212) (w 0x21d62e285c31056 0x21de2d882a509dd 0x6423edc7db0ae9 0xb942df40a38146)) (q (w 0x20142de41918a12 0x13d4172851e900b 0x1a4134802a90f3 0x45c21c406580ca) (w 0x10e60ef880884d3 0x4d203cc07b00f1 0x1d842cc4135866a 0x1c6219ac2370b42))))) (q (q (q (q (w 0x44427d45a1819e 0x33c2e4480989be 0xb8c2b945258a4a 0x17841c885ae8ae7) (w 0x40c545e18bfa 0x62e34985bc8003 0x16d21aec35d0d09 0x18d401445fd8722)) (q (w 0x1a4e0be86c68c6b 0xc1c2e4487b89b6 0x21fe1c785aa90fb 0x16fa2f3c5fd0bcd) (w 0x16022fec5f305c6 0x15421745738ae6 0x220e08884e09103 0x13f2442c30908f5))) (q (q (w 0x48c07648879106 0x118c30183969113 0x13121cbc4970922 0xe5c1908399072a) (w 0xe5e0138066872b 0x89a1ccc2050821 0x75c1f3415f82be 0xf9e0ec86c283af)) (q (w 0x10462bc83910ae1 0x1e0a041c0830e09 0x21fc2ef44c58352 0xe341c885ac8e0b) (w 0x154c273438d8e0a 0x1fe03f881a8aa7 0x135e08a811309ad 0x1f6428c810d09c1)))) (q (q (q (w 0x1a7634e879e8e0b 0x1a3a314c62903e1 0x15623c1c20d078e 0xe2c2f445eb8bd6) (w 0xdd424c45e98a6a 0x16242c685850b2a 0x138a1bac58f0a32 0x162224cc585022a)) (q (w 0x13aa3ecc4e7022a 0x19242c4481b822a 0x163408985068c93 0x222e0ea879690ff) (w 0xc5e1218245062d 0x22362c2838f0b19 0x223e2e5838f0b51 0x162a232c28b08c9))) (q (q (w 0x1b02448c5850722 0x17a42d6428b8516 0xa8c2e645e98a6a 0x5fc16246c18b52) (w 0x1ce61bc8738858b 0x221a305c2430c15 0x1fe42c2488789ae 0x224e08785288ff3)) (q (w 0x16d230dc61b0b1d 0x65c0fe4425884a 0x1e0609f8780912b 0x1bc402080db0011) (w 0x80c3dd40db906e 0x199244bc22702ea 0x2202148c291050a 0x225c115489982fe))))))))) (q (q (q (q (q (q (q (q (w 0x226e0f18666912f 0x20de3788041106d 0x17b235cc6b90b65 0x17ba44ec5b3071e) (w 0x136a44fc5b5071e 0x18ec3b848a182fa 0x229602580ee9147 0x7340ba801709b5)) (q (w 0x22a6184863e914f 0x22ae0ef88031049 0xe5a252c4a50bed 0xe5e18987290552) (w 0x19a11ac1e30469 0x37c0ab40eb81d6 0xdbe146836e82af 0x2072456c1d30acd))) (q (q (w 0x35c077481d800e 0xa9418f48af8096 0x22ce3af85889163 0xd3207ac0f50c2d) (w 0x1f3416d48b5827a 0x1f36224864b0382 0xfaa45bc47d0ec1 0x30a45cc3d30386)) (q (w 0xd4c3a641a7834e 0xa16142827a9177 0x22f627e809b0ab1 0xbea2f5c41f0bd5) (w 0xde416848bf856a 0xdac141804485a3 0x230e3e483ea9183 0xd1a44bc153112d)))) (q (q (q (w 0x1612462c70b04ba 0xca42f047f58fea 0x6941df48c78bd2 0x182443a48c98366) (w 0x4f41a083e90ca2 0x1252304c587065a 0xdb41b8837304e2 0x1714065830b0c12)) (q (w 0x1b8c0d282150402 0x5d40a982030f92 0x1df2100c1ed0c02 0x93c02f800901ba) (w 0x8060a9820102e6 0xada185c89709b5 0xc3c188825b0312 0x19141ee83b1075e))) (q (q (w 0x1704415820110ea 0x17142e185990b72 0x1174265845b09aa 0x80c112845f0c06) (w 0xca4340418982ea 0x85428f810b0312 0xc940a981fb0426 0x5fc272817d0b0e)) (q (w 0x164011806a8217 0x626087858680b3 0x806082885f0d8d 0x84c0ff41898312) (w 0x36402d8103014a 0x44c28081ff89b6 0x5042c381890a3e 0x147a0c4c1050402))))) (q (q (q (q (w 0x4344358587024a 0x6260c484e5022a 0x40a100c3070639 0x6ac3b742258f62) (w 0xade0f2840c84b7 0xf0c1658081057d 0xc3e0cb883503fa 0xa8c19043118652)) (q (w 0xdc618482fc8547 0x1fea1d8c3d30701 0x1b8c1ff43c382a6 0x1a9c3fd43dd842a) (w 0x3c26985bf0786 0x5260a48350892b 0x1c3a1a8c80b0011 0x13962e183530e9a))) (q (q (w 0x170c1f287510939 0xf943a6873087cb 0x16fc2e1835309ca 0x20f40dd43e589a6) (w 0x116c22e84310996 0x5f42c386510456 0xd241d4813702ea 0xdb41b9855d0312)) (q (w 0x134c2df800f02a6 0x83c32884ba8377 0xd3c1ce87bb0406 0xf6426985bf001e) (w 0x23140dd445d86e6 0x3c0a9836d08ba 0x37401d41bb87b2 0x20ac0dd87fa8077)))) (q (q (q (w 0x6ee24a85c507ca 0x1a020c5c1530315 0x83c11741bb8376 0x42a1f2c17d03ca) (w 0x161c328822b099a 0x15740c4817502fa 0x3c19284d30b7e 0x147c432868e88bb)) (q (w 0x83c10985870ca2 0x20ac22e87bb0406 0x170c2e081890b8a 0xcb43e486e3104a) (w 0xcbc0a984d30b7e 0xf7222ec00f0376 0xcbc0a9845d06f2 0x134c2df800f0376))) (q (q (w 0x67c3e841bb8a8e 0x1f4a1eec6bb077e 0x10040cfc19f032e 0x85400781bb07a2) (w 0x83c007445d801e 0xfac16e87b6892b 0x11742e281890ca2 0xac417f85b68977)) (q (w 0x32c13881bb077e 0x116c240800f0eee 0xe740d282290cca 0x16fc0c487dd02ea) (w 0x12542c3820309a6 0x136c1f985bd02a6 0xca441a4495801e 0xfcc2de81bb092a)))))) (q (q (q (q (q (w 0x3dc44a44958366 0x65c1e181fa899b 0x3c0dd849509b6 0x6ec19487fa8787) (w 0x125600781bb061e 0x157441a825b0215 0xfcc2de81970786 0x118424984bb0376)) (q (w 0x161c0ba82030452 0x84c28f81b30312 0x16fc0be81ab001e 0x62c0fd410b89a6) (w 0x6ec0cb84950216 0x188a085c547001e 0x6401d87770f6a 0x1f0c0a9816d02de))) (q (q (w 0x16fc0dd845d0786 0x3c2a3810b09a6 0xb7c170846c801f 0x116c25c86e08033) (w 0xc8432b875e8077 0x1a720c5c2e50217 0x33c1b841bb840e 0xf0e194871c86e3)) (q (w 0x15b20a8c1510811 0x1b5a1f9c58103a6 0x10543f943fb87f6 0x191c3a9445d85b2) (w 0x26c0c5446d8fe6 0x15d427d857f092b 0x134e3b485f88977 0x142c2fb874f0e61)))) (q (q (q (w 0x13960e681d103a6 0x8fa10bc2170915 0x3a4075448b8c9a 0x13e2ff804e81d3) (w 0x62075c68b1181 0xa2401c440f881e 0xa2645985868073 0x22141c28306dd)) (q (w 0x11ec2e6436f80f2 0x76c40c88228a3f 0x199c09e85e08a8f 0x151e10d81db0a8e) (w 0x5ec42c81ab0f21 0x161e0c986748abb 0x20fc07c887b0bc1 0x20a41aa45bd838e))) (q (q (w 0x1f7c196854702ca 0x1e7409981a50326 0x3e40ed81c9038e 0x8c40d285bc8393) (w 0x69626d81db0392 0x7260ef83410819 0x1cc4167868905e5 0x26c16c41db904a)) (q (w 0x3ba16cc2e5059f 0x6ac37843558196 0x982206c19b038e 0xb8c18e4547827e) (w 0xea60bf83a88b7b 0x22ba051c1dd0145 0x20dc1b745bf8232 0xa2e121828a86df))))) (q (q (q (q (w 0x522096c12d0875 0x48c1cb41498666 0xe5e1a983228667 0x10ee31687c10db9) (w 0xf722e1c6ab05ad 0xb8c23743dd8422 0x180610d876a8b8b 0x802304c38b0a51)) (q (w 0xac417d46238d4a 0xe161c280448c8f 0x17ec28786910ad5 0x199624082f88ca3) (w 0x17ca1f9c3f30aad 0x173233ac5b30716 0xc1c2da468b8716 0xf3c1e885fa8d1f))) (q (q (w 0x191e06586468d23 0x19ec28b820d0b05 0x1a3e34785a88cf7 0x1a762d983910bc9) (w 0x7da308c2090c21 0xad40c382ff0c76 0x70420a82da85ff 0xb342ff83a2882b)) (q (w 0x5040d2800e859b 0xe8e1e787068283 0x1a96011811d0181 0x51c1fb81630815) (w 0x4b2205c229044e 0x7cc0f8803102b6 0x9241bf84028063 0x1ec0d0412d8e52)))) (q (q (q (w 0x68631d86b482b7 0x18ee06381ad0181 0x13f2355c38f0a4d 0x1aac28e46d78616) (w 0x147410385848dc3 0xee173803a8e0f 0x1da628181d10b11 0x16242e883e70a05)) (q (w 0x6bc2a643e78b6e 0x16de08a84f08a9b 0x1dae082810300b6 0x193421883ad05ad) (w 0x18b414686dc875b 0x1fe194807e851b 0x1c923b7c7dd09b5 0x1ab2392c3790e4e))) (q (q (w 0xf1c3d346ad841e 0x1df620b81f08e4f 0x16e200ec0230039 0xcc42e385d91062) (w 0x118c1854331866e 0x20403e840c8b73 0x1b460cd86d1087a 0x4aa3c8c13f103d)) (q (w 0x2a43a1412b867a 0xcf631987528153 0x1f1400f81930ca5 0x194a3a1c8b5027a) (w 0x1c0400f87b58346 0x7e09e88b50f8a 0x129a380c18f02ad 0x7a3b3c3470ece))))))) (q (q (q (q (q (q (w 0xca43a1401f865e 0x1f0624382f88e87 0x41408e88b109bd 0x29432781028fa7) (w 0x484363464f80be 0x1f7e0be87c28fbb 0x8ca29dc38f0a75 0x188a40cc11f041e)) (q (w 0x1eb41c4462385d6 0x21a42488603113a 0x199c0e684cd07de 0x1f0c1a78105041e) (w 0x4841f2881907de 0x4fc3f8420f8d8e 0x1336249820087cb 0x75416c83c1037d))) (q (q (w 0x88c03943c18136 0x5c43c4812880e7 0x88e11485908253 0x6fa107c17d041d) (w 0x116c0af47ad83aa 0x8b430784310292 0x4dc09e8567037e 0x7642f185510a7a)) (q (w 0x1c840b2828282bf 0x2182116c37b051a 0x1334225428383ce 0x44c36481bf0bf2) (w 0x142c40384a70136 0x159c11684e50506 0x16442a88353027a 0x10e42b34283826e)))) (q (q (q (w 0xfa221cc0950136 0x13360a987c90dc6 0x53c1bb84370945 0x574016804906ca) (w 0x88a016c0e707ee 0x1642024c17502fa 0x1c8409085f70e6a 0x1c7a0a7c29d10ee)) (q (w 0xbac2c883e102fa 0x5762a881d50e6a 0x2094387817f0179 0x180c0ae85f70c5a) (w 0xdcc0a7831f0922 0x15441fa83f7078a 0x2f6295830d020a 0xbac0bf86dd0bed))) (q (q (w 0xc7c3db829d10ee 0x159c05e84d10926 0x4a41c885e3027a 0x16c408285510be2) (w 0x53e285852b061a 0x1b52039c1d300e5 0x17dc227807308c2 0x5bc2f1814d0aaa)) (q (w 0x5e41c8848d0926 0x18fc18f817502ee 0x4742c884ef10ee 0xe2c2f8814f023e) (w 0x4142a885d9061a 0x1ce2d8852b0416 0x142a0a7c2e7059d 0x69408f8567017a))))) (q (q (q (q (w 0x2f62d8838b0be2 0x75c0e9818d0061 0x89c25281770bb2 0x132c05e85910c7e) (w 0x123c2f18463082e 0x1b418f8391092e 0x1efc2f884ef10ee 0x1cc186838b00b6)) (q (w 0x82c2d8838906c2 0x4142bf85510a56 0x1dec2c840738bf2 0x2f62a8817502fa) (w 0x13940e9828d0bed 0x89c0e680170ace 0xe4422d85f10bc6 0x5d40fa844f0716))) (q (q (w 0x5762a8877b0412 0x2f4363811b00e5 0xfbc0f6838b0be2 0x1ce2d8815d0b22) (w 0x1b1a05ec38b0be1 0x22b42fb415d8236 0xde42f1862d002e 0x15442d883890722)) (q (w 0x17020bbc227039a 0xa4c14e832105c6 0x164442285f70712 0x15420bbc49302ee) (w 0x113c22d81770092 0x1cc2fc81f508aa 0x5de14983888093 0xe240bcc73905a1)))) (q (q (q (w 0x1c20bbc20302ee 0xc0441f856709ca 0x178c0e181a90486 0xe443fb82d10e6e) (w 0xa741cf85b10712 0x15440be859102ea 0x1adc1eb812c80e3 0xe441bc87f70bc6)) (q (w 0x19f403885b10712 0x80c0bb817d0b22 0x17e40f685510092 0x7840e3404980e6) (w 0x17dc0f3873080e3 0x1ce16e880705c6 0x1cc096c3910bc5 0x1642039c5b10b82))) (q (q (w 0x199c2bf81750ef2 0x79c12d84cd0646 0xd4c1c485cf0aa2 0x16c415283910bc6) (w 0xd4c0f384d307de 0x5de2d883910bc6 0x6fc43184e50b21 0x4dc11685670a56)) (q (w 0xa641a5867706e2 0x142c21c86df0496 0xd4c266857f02ee 0x125c22685c10b9e) (w 0x178c190848d0902 0xa9403983890722 0x1ed20bbc5510b62 0x4f412780ad0812)))))) (q (q (q (q (q (w 0x15441e08567031b 0x6942c841bf8b82 0xf840ea81d90ace 0x1e720dfc1bf069e) (w 0x5f439541d7814e 0x1fdc10485f88447 0x89c44b82030afe 0x5f443342cf8aa2)) (q (w 0xb3a173c55105a3 0x118c1c4860d078a 0x159a167c321092e 0xb3c0e681d303ae) (w 0x6fc28582e70b22 0x193430181770bee 0x123424885e3089a 0xc841c48391092e))) (q (q (w 0x16c4152855100e6 0x142c0be823480e7 0x41408a81110b22 0x16c405e855100e6) (w 0x5de1c585b080e7 0x1cc277817f0fb9 0xa840af41bf8aa2 0xa0c2b385f70136)) (q (w 0xe241c885e3027a 0x1e240df85910226 0x16c428581770be2 0x13bc02d85c10b9e) (w 0x1220afc55100e6 0x1ecc2bf81030196 0x16c1c488810d52 0x5340bf815f023a)))) (q (q (q (w 0x1cc277855110ba 0x2409f812c8093 0x14ac13483891102 0x6fc2c88049021e) (w 0x16c2d8817f0f12 0x1cc277815f0aa2 0xa4a024c5b1017a 0x84c3c5407382f2)) (q (w 0x4b61018072817b 0x20fa0afc13f096d 0x10c00441778f92 0x6940c6854282f3) (w 0x8d60c9883e837f 0xa0e0d281bf1119 0x1d4a149c0cf0a31 0x1fca150c209093e))) (q (q (w 0x105c42442cf8892 0x112173c187089a 0x1c2a133c2670742 0x1ac133c267105a) (w 0x1e2438b806b8c4e 0x16c162885d02fe 0x141c26d85050a12 0x13fc1c783910716)) (q (w 0xc3610f831685d7 0x1ff203cc21300f1 0x40a191c2dd094e 0xbac26b43658c86) (w 0xc1432c4371820a 0x216427b43778606 0x7e41e883dc8713 0x84411787bb097a))))) (q (q (q (q (w 0x1ab41e887e683f3 0x7e610881f902fa 0xf8c02182850fdd 0xf8a142c6bb0422) (w 0x3d206fc21101be 0xcb406f8009027e 0xf8c0a98793050a 0x1f2c0fc82110702)) (q (w 0x3dc3e540df82fa 0x5f410881a903fa 0x1f3c11940df81be 0x136c10880df045e) (w 0x142404d856481bf 0x3d430c851e81eb 0x846348804883f3 0x12ba142c3d1104d))) (q (q (w 0x1cec024439f8efa 0x91c1ce80448743 0x1f1c1dc82bf0f22 0x1eac09f843d0dd2) (w 0x5ba002c329000a 0x1a8c3868045073a 0x24122824702aa 0xca40d48199047a)) (q (w 0xe12010c2c30042 0x13f2022c3290ee6 0xd4c3ef424786e2 0x12621dcc38d0bd2) (w 0x886110881b071e 0x136c11083b91119 0xe3421d85e88443 0x8840bf85e88773)))) (q (q (q (w 0x15b2110c3b909b6 0xa0c448437586ea 0x11e02a80468773 0xe8a02ac66d0091) (w 0x1a3c23743c18652 0x64c02443dd8d72 0x65e0cb80488327 0x1220ccc1990091)) (q (w 0xf4402443cf879e 0xef61de804887a3 0x1221dfc3bf0091 0xeac19743298652) (w 0xf361e68048865f 0xaf215dc2bb0091 0xedc02442bd8756 0x66e0cd8048876f))) (q (q (w 0x122196c3ab0659 0x1bd402443ef899e 0x10de381804887eb 0x12221cc6070091) (w 0xb2c024449f8d8a 0x8f611e80488597 0xae2251c54f0091 0xeec02442b98756)) (q (w 0x12963c780488777 0x12225bc7bd0091 0x1c2402444cf905e 0x135e41c804889a7) (w 0x122272c7450091 0x211c02444ef90b6 0x142e399804889ef 0x122160c2c10091)))))))) (q (q (q (q (q (q (q (w 0x10f4024451f8dd6 0x14ae3188048887b 0x12229ec7410091 0x20d402444b5896a) (w 0xcd61d583348a9f 0x12206dc0db0091 0x15240244551912a 0x159e1d586b88a93)) (q (w 0x122235c46b0091 0xf0c024430f861e 0x12ee1d584ba8787 0x1222bfc7c70091) (w 0x67c02442b7856e 0x16463788048833f 0x1222d8c8c90091 0x11cc02441c98392))) (q (q (w 0x1036206804888e7 0x56a1b7c36f0091 0x1804024415b8756 0x173e31e80488b83) (w 0x1221d1c3a30091 0x1fc02445d98e86 0x7e1d5801e80ff 0x122198c3ab0661)) (q (w 0x2ac02445e38da2 0x8d611a80488157 0x122161c2c30091 0x10d40244285850a) (w 0x161e2c38048886b 0x122002c0050091 0x11402440218042 0xc461888048808b)))) (q (q (q (w 0x1222f8c8c70091 0xeac1ee40498782 0xf060d788028757 0x220a1eec61b0af9) (w 0x5f41cb45f78226 0x83c44f4397908a 0x74c3c145f9911e 0x17a41a9838c8c03)) (q (w 0x164c2f584128c0f 0x228c21f441389fa 0xc02e873c887f 0x15c41c7857a8c1b) (w 0xcbc1a0824e8c1f 0x186619787c4849f 0x19e409e861b82aa 0x1dd2318c05d0006))) (q (q (w 0x80c0dc463d82aa 0x105c25581f5075e 0x33c3348489090a 0xcb414087290a2a) (w 0x1cdc2ab8725064a 0x6e60a6815306f2 0x100c200837f101d 0xebe309831e86ff)) (q (w 0xc7a201c39d0691 0x14b418485a1016a 0x16042ed853f0b26 0x18fe32b8760816b) (w 0x195e18482e30b7a 0x81c18483af03e9 0x19a429643af819e 0x158c1c385648cb3))))) (q (q (q (q (w 0x19de08983708cdb 0x19e62be838b0ae1 0x15aa33ec38b0ac9 0x42428a469181be) (w 0x87409385408d47 0x4242ac84dd0a2a 0x49e27c81130222 0x1564093810505ed)) (q (w 0x4942ac4541821e 0x150428a8127022a 0x40c02587b28d5b 0x19f2033c0e900ce) (w 0x156c02d80670556 0x1374394802709b6 0x49c2a085150d5a 0x190c3b14067820a))) (q (q (w 0x15343a541278046 0x414093876301fa 0xbdc2ac412780ce 0x4140938515021e) (w 0x49c35184f8824f 0x8740c2869e8557 0x6140898558830b 0xaac09384f900ce)) (q (w 0x19c35684dc80cf 0x49e2ae84da80cf 0x1454082810d09ba 0x6140878558830b) (w 0xaae09281858a2a 0x158c440817f0cf9 0x9a42ad8009071e 0x156408a84dd00b6)))) (q (q (q (w 0x15060c284db0556 0x8c052803f0181 0x1374082808f0a82 0x6141558559022a) (w 0xaae19484728183 0x614089815d0ab1 0x13720c2c0c109f2 0x44c2ac81110f0e)) (q (w 0x3060c280c109f2 0x1b820c2c3290ac1 0x164a2a0c88f0612 0x43c28b45b78b6e) (w 0xad4373467d8ada 0x130c1f0889c8d47 0x196632c85d08d5b 0x33c22c82070431))) (q (q (w 0x172c293858d0af6 0xa4e14985888433 0x16f22e5c493063d 0x17b42c68527021e) (w 0x9e41b381608d6f 0x107421084710966 0xacc0e981d1010e 0x116413f802f00de)) (q (w 0x39c072877105fa 0x109c24384ab08b6 0x7cc22a8453089e 0xbe0c380cf040e) (w 0x1e8a037c17d00e5 0x210c284408784be 0x8cc073c8a101cb 0x5860828247043a)))))) (q (q (q (q (q (w 0x7ce10e88a10df9 0x61c3af81cd0ddd 0x15f42e681910d3e 0x1874273425f81be) (w 0x9e623e84930ebe 0x112c13c81e50ffd 0x8c40e688090fe6 0x41412f84db10b2)) (q (w 0x19c04d80df043a 0x5840f98189034a 0x163415482b880cf 0x16141c5838f10aa) (w 0x19c33b82490bee 0x19e18a831302c2 0x58612381130339 0x2164289418980ce))) (q (q (w 0x62403381050436 0x10ba033c0671096 0x50e00481430f7e 0x134a0c4c1b50185) (w 0x18ac18b419d848a 0xa320f9c5ff059a 0x12c004424582fe 0x1660bf805900d2)) (q (w 0x1a6c18381150b29 0xe2c2be427f8fb2 0x30c07e8856851b 0x23c2a283d50366) (w 0x69c03842b387d6 0x4740c44071814e 0x69e07586068313 0xdc429836b02b1)))) (q (q (q (w 0x5940d380690072 0x20a4303403980b6 0x51439883410072 0x93c004403987da) (w 0xe43c487950f8a 0x6a42a281b303fa 0x6d40648027079e 0x62405080fd014a)) (q (w 0x16c1f683eb00e2 0x2201cc11d09b6 0x165c00840698fd6 0x7e41c585a90a66) (w 0xe2c40040718a6a 0x3c03880c98322 0x4140d283390313 0x69e08d87d7023e))) (q (q (w 0x7940d3839709b5 0xf4c10d8850834f 0x47c0f281a7049f 0x1ea422285bc834f) (w 0x4dc44e860f0a82 0x199c094806f039a 0xad42d042b9820a 0x19e41c5851d0b52)) (q (w 0xae43ba41f983f2 0x69400781f900de 0x37c08d80fb020a 0x86c26d811f0ffe) (w 0xf1c08342b9834e 0x145c2b884df09f6 0xf2a083c5810b06 0x1be40f842fd8926))))) (q (q (q (q (w 0xbf422584550f52 0x6940078107030e 0x1b642d08514820f 0x41c2ab82fd8abe) (w 0x4a40b78137029a 0x69400781f902fa 0x47c090811b020a 0x1aa42fc410781f6)) (q (w 0x1f5c0d2807102fa 0x6940078339020e 0x3ec08f811b020a 0x1ffa083c1a70572) (w 0x41e08f8107034e 0x136a08dc7d70311 0x1a4c0384107820e 0x3c19c87ff09b6))) (q (q (w 0x1c63eb8107034a 0xd4c0be825b0465 0x136c0d283390236 0x11a2038c10700e2) (w 0x21ec4394121878e 0x1c408388710716 0xd0c086831e80e3 0xe2c016412989e6)) (q (w 0x7d4060855b09ba 0x1324094820b0d6a 0x12042148417091a 0xad43b880cf0912) (w 0x4a616884da805b 0xb40d3c6090a39 0xe2c2d4420b834a 0x19e410582338b9a)))) (q (q (q (w 0x1c43f281270252 0x694083800f0fae 0x48443185ec80e3 0xad41c785630a0e) (w 0x694007888f034a 0x218c090889c8253 0x16a427f855b056a 0x227c0d2800f0252)) (q (w 0x1732090c071024a 0x112c23e82790ebe 0x1dfc072809b0fe6 0x5f43ff81cd0cf2) (w 0x218c30a80bd02f6 0x1c409281210d8e 0x136c0d2800f020e 0x1bf409280e680e3))) (q (q (w 0x1ffc37340e5843a 0xc24067884b056a 0x140c27d838903ca 0x86c17b823109ea) (w 0x41c0d2800f01ca 0x112a072c07101be 0x26c12f87f304f2 0x5f433c877f03f2)) (q (w 0x1ffc03384db02f6 0x8c40e681e50a9a 0x69400786c70436 0x1c407280b101be) (w 0x1fdc2be4067820e 0x6bc1c7838b0af6 0x12e2038c5710356 0x13041ef82990cca))))))) (q (q (q (q (q (q (w 0xad42c08573078e 0x79c072c3070282 0x15c427d80710b06 0x1d82038c1cd0aea) (w 0x1204325848d08ea 0x18fc3c240e7890a 0x39c17c82950532 0x9a40044107856a)) (q (w 0x16c3c088810243 0x1d4c31285b702ea 0x27404f84668253 0x10c424087f305f2) (w 0x4a42ed845b056a 0x61c21f852d0bda 0xb8416f86550a7e 0x136c033810705c6))) (q (q (w 0x41a094c2b5071e 0x19c094859305c6 0x5040e681dd03ce 0xa6431f831a8253) (w 0xb8c07382f9052a 0x7e615a81e70bf6 0x15ac094c3070251 0xa6445b420b83ba)) (q (w 0x5340fb82ff08aa 0x3fc004813f02e6 0xb8c01a80cb01aa 0x6b42fd80f301e2) (w 0xc040c381e70356 0x136c0fc87d7022e 0xd60a0820b0252 0x1f64261817f05cd)))) (q (q (q (w 0xb8c1e3864507be 0xe2c2e681e70ba2 0x157c2c485d30412 0x5040e68067006a) (w 0x1c9a01ac1dd09b6 0x79c2d940f388ae 0x16d4347820901e6 0xd42d485850ab6)) (q (w 0xd60a0806703ba 0xe2c3ff85550a11 0x13fc2818307020e 0xd412384fd0a1e) (w 0xd6038814100ce 0xe2c28382a70a11 0xd40f380f3871e 0x158c171845c8253))) (q (q (w 0x18ec04a838f113a 0x92c3058263022e 0xcbc1a3870b0e9a 0x6bc0e187f7073a) (w 0x7340ee81ab0a9a 0x40c04a871483f3 0xbe406582950532 0x17f415a80e705f6)) (q (w 0x16c105c38b0b9a 0x15340c08301023a 0x7e603381f909b6 0x8760b68369103d) (w 0x1c2a12fc2c90579 0x5bc305836906be 0x28404280ff01aa 0xe0410e813f0286))))) (q (q (q (q (w 0x564391421d89b6 0x136c00380a1010a 0x3fc40e881684c7 0x18f41c7821884f3) (w 0x5ac0818105022e 0xa5626d806702b2 0x9e414a87bf02dd 0x8643ba42a789b6)) (q (w 0xdc0768705071e 0x2ec0b78159097e 0x9e4153810101f2 0x874039878d04c6) (w 0x68c0e181ad04be 0x7740d5854d035e 0x73403384db03f2 0x1c409480f30282))) (q (q (w 0x7bc1da40bb806a 0xd9c23184d5044e 0x441a28497091a 0xb8c15a85bd0dce) (w 0x1bb402587b081e7 0x136c02d82691112 0x3a42ff863a8253 0x6ac0d6812901fa)) (q (w 0x1ca401384db00b6 0x3cc08284990ff2 0x16a40e683390602 0x19c2c285970a66) (w 0x79c0a085b30a9a 0x1c401a80bb09fe 0xc042a687d6804f 0xb7438286a2806b)))) (q (q (q (w 0xd3444780150c76 0x198c09f87910f12 0x3fc0a9832f006a 0x32c07b80d901fa) (w 0x79c25e87c9001e 0x1c626d806703ba 0x1ffc0ef870f0311 0x36401a86e705ba)) (q (w 0xce40d784bd0196 0x91c2818501056a 0x9e033802700e2 0x1ffa01ac307020d) (w 0x142401a82dd0e62 0x1404281850f0716 0x2ee1e9885080e3 0x85c065871909e9))) (q (q (w 0x17ac36b412983fa 0x9d441d84630a0e 0xc741a28095092e 0x13120d6c2b508f6) (w 0x1ffc09481ad0602 0x140428182b50176 0x19c12384ff00e2 0x13fc0388215004e)) (q (w 0xa643b04071804e 0xc741a2848d0c9a 0xe3c09840bb856a 0x90421684b10272) (w 0xcd4198824d06ee 0xce432684d50ec2 0xc1c00782b507b2 0x17d2094c3050606)))))) (q (q (q (q (q (w 0xa741a186710752 0x123415183210eb2 0x2ec18083070252 0x136c0eb800f0672) (w 0x22ec266832e8253 0x173209cc73106a6 0xe2c26d81390252 0x47415980388253)) (q (w 0x54c20c88288073 0xc1c18f85e9091a 0xe2c1e283d30ce2 0x3c2a5868b056a) (w 0xb741f583ed0072 0x4e40eb83390252 0x1e642f4412989b6 0x443ab868e835b))) (q (q (w 0x1d3c2f485350522 0x16a40d683eb05ba 0x4e409485970a66 0x136c0eb800f0672) (w 0x210426a84428023 0xd14065848d06ce 0xc042d686e7063a 0x4a610a84010fee)) (q (w 0x1e6423782170a81 0x16bc09483c50352 0xad417183ab072a 0x16a42c287f50b66) (w 0xbc2094c00f00ce 0x3f405f80c304da 0x6d41eb884101ee 0xb4c3d241398352)))) (q (q (q (w 0x8542008217036e 0x31c04982f0835b 0x18042f64093817e 0x17bc293858d0ac6) (w 0x24c08b87d7071e 0x4fc2a3834d002a 0x75c033832f014a 0x18d4046409389b6)) (q (w 0x5940b582bd0dda 0x22c0ca873f010a 0x1f1400480dd0142 0x44094879b0126) (w 0x23619784db03ae 0x2409f84030f55 0x4e41ff81ad032a 0x443cd808d042a))) (q (q (w 0x185a046c32f09b6 0x3fc06e8009027e 0x1e6c04681530e7e 0x185c197408d89b6) (w 0x24e02f8791027e 0x54c00480dd0e7d 0x24c2f4813989b6 0x136c3cd8011011a)) (q (w 0x136c3cd80688023 0x84c3c94069820a 0x16c0b587bf0e0a 0x136c033813f00d2) (w 0x207c303834880d3 0x1a6008832f00d2 0x185c0b6805b0301 0x136c034815300ce))))) (q (q (q (q (w 0x23409f8138811b 0x1a626d879b00d2 0x54c42e80bd0e09 0x6543df8224811b) (w 0x1af40478213036e 0x24e08284db01b2 0x5fc3f587ab0011 0xcbc049870500b6)) (q (w 0x440828069011a 0x19c03884db0f36 0x150435b4011804e 0x7042258493071e) (w 0x9e424e8103012a 0x1a60a08067065e 0x23638b82670df5 0x1e2409b80691102))) (q (q (w 0x61c02d817f058a 0x19c33e87f90e0a 0x1e040a14069820a 0x24e02d878902fe) (w 0x111c22881f10c1d 0x3942c141398382 0x61c2ba857107e6 0x222419982030272)) (q (w 0x40c02585bf012a 0xcbc13c8159093a 0x1e2413481370126 0x53402d817f058a) (w 0x304034808f020a 0x1a82072c4db00ce 0x3b40b2846507f6 0x35c01b87c501de)))) (q (q (q (w 0x4e619781590006 0x4fc090c16b0241 0xa0401480be8287 0x1f1400483690142) (w 0xbea0d6c4db02aa 0x9fc3ec82b501ce 0xb741a58353064e 0x2fc06180cb002a)) (q (w 0x6b402f80a50206 0x126409c81550286 0x304034808f01ca 0x9c0eb8141020a) (w 0x5626d801100ce 0x204c04f809d0855 0xa6423e84ab05b6 0xbfc22a845304ee))) (w 0x1a60c382b503ee 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425616602532670644250820614),(2,1058472917770231922),(7,1491030),(8,127006143307800),(9,6973621448971180490896),(10,72846303797743118226563096),(11,1040432681274704047),(12,15052993573043837698114),(13,127008760971407),(14,65288156192370657376477319),(15,1053969318680060019),(16,5030619483952530601935874364063858),(19,127006009090072),(22,5111617873820093496899573427691549),(23,20605366639579089140998808677160058909),(24,777458384895057663468281143336),(26,4612203982418220867663),(28,1121515066820337809),(29,1020135437826175645975857856537),(30,96768768655499),(31,14564114486),(33,129207784136843),(34,76171477301775316633043058),(35,61057211016662830317445259),(36,136904970133618),(39,132505983983792),(41,693638465322098827),(42,1062978720179241074),(44,4888575750432803563758522981294222),(50,53198639705774138227523718),(51,15503728755),(52,1282437145588588169503867508872468180469301274),(53,22016489064312358959419517355579918961594124607630),(55,9335137998012799221935),(56,1040434328461271064),(57,1139543212648005808),(60,102814874525843),(63,1058472916428152946),(65,116010826260627),(67,127008157278374),(70,2687559700233361066728676430736463451011530890),(72,75263491412736369298186390),(73,72846451641927632491266193),(81,12282175635),(84,100617059246215),(85,100616455217266),(86,101167352037514),(89,75264635322555715774980240),(90,5030513006901506387877722153680928),(93,34760011924706101771755552),(94,129205167055005),(96,12214255649),(100,16107372633),(104,122407096840672632358789126),(105,6789122479188201341017),(109,6936818045460960821362),(111,16980123835),(116,66800826086393288456257672),(117,1135039063265132753),(121,11053888564014362501355123552439211446735250669600),(122,8855256894083166822423),(131,37783175028475314309881935),(133,34759975017706605244579862),(141,623994322064326024242389631008),(144,52896814146800694762487942),(146,12953297049),(147,12953321617),(148,614088081851533396099344220192),(149,1751957982092255238),(150,1139543212647907389),(152,194620672491619),(153,132504104624303),(154,33853944816841030470271010),(160,1523798),(161,69821923213377989220966538),(164,33853797224871843596697634),(167,12618117929805699014681),(168,842273747377676439),(171,129205167079563),(173,837769598262763635),(174,12953452701),(175,8671010148973494280327),(176,105563586494497),(187,8523238035801391882410),(188,1058470167649075334),(194,8670992131822111735862),(196,594266230737843758948533633056),(197,34759975013199154105229334),(198,129208119910575),(200,131951596798041),(201,12282388594),(203,12550824050),(204,12013690994),(205,102816619585650),(206,1058473471284781170),(207,1098999817731268722),(208,12802558334100885135386),(210,1581239),(211,16107405340),(220,344405803084179665544862900230308938530870),(221,19647221500734295620403217),(223,129208119910464),(228,9187519005028131332210),(231,11806208971389213605905),(235,1040432681274695833),(237,9187564043223495475352),(249,1085496718383620313),(255,842261101785850001),(256,1585335794418778144),(261,614090800938323172062684438607),(263,72846414577305448010981467),(264,134698496884850),(268,4746559272450382979432707090997280),(272,138555177123873),(273,1085473625417834649),(278,75264524660127113913163943),(281,1966170),(282,1040432681274695794),(286,134155586928754),(287,1540278906819895321),(290,9187564043224904753297),(291,105563317084184),(295,1139547607875911832),(298,503638508511097502809358322311511610294306),(301,16712007869),(304,127008761258150),(306,14564352151),(307,40047760311268920864869765440511238286),(308,86321931640974),(311,128102769434758),(321,15503646784),(322,1139542662825123954),(323,129207784546474),(324,12618437700773613142038),(325,1117025214175879373),(326,131953878229050),(329,864776894657552411),(330,2609501640043360578673049615923070501443461176),(335,1585317101915709472),(336,7708108006276379231926934898696224),(340,132505379938449),(341,1099007517198622834),(342,127008760971415),(343,9335137998011658223760),(347,136904768495730),(349,117112149532786),(350,14228807795),(352,1139539913844646002),(353,1058472917166243954),(354,1085494517279613073),(357,124259109585010),(358,1085495068377948360),(359,15532676456459941634070),(364,1540278906014588953),(372,12685074598),(373,87971131957272),(378,16644776088),(382,55011880694578964448329760),(383,284753715308100463677694885914),(389,11806974655895244832800),(390,121509525299357),(391,15168135282),(392,129208119943282),(401,127553550098519),(404,129208120270962),(406,15436898419),(407,15705333875),(408,24831221861),(414,13023964301730452537376),(418,3394610785512663367712),(424,103366643499142),(426,8117288054694178029595),(430,9298276038364058402992),(434,720662262109552774),(439,6936818045460558168178),(440,83567246057496),(442,76171182126824896995754048),(443,14315123812294747291714),(447,1139543211641471164),(450,1135039063265132748),(454,1917158),(458,4464621020978478514208),(460,123616354697178089867509794),(461,13651113095329869389874),(463,1670868451063119914),(464,842266599142613106),(465,16711958642),(469,623996737665277793736596062240),(470,1022573837773095336522956595222),(471,27506014168051021443760157),(472,1139547611030438076),(475,134704335839346),(476,12886401088),(477,124259378307186),(478,134155586650226),(479,134154512908402),(480,16443170982),(481,1058472917434712178),(484,307044495029306091031447011394),(485,106394770402078996147396640),(486,139104933027954),(487,16712114290),(488,16980549746),(494,8855301948774091194429),(497,1058449279075868826),(498,127005338452103),(499,13873068541700488462426),(503,842273746773524594),(506,136903292018802),(510,1139544862318362829),(514,1711436585662898236),(515,14351864145614343323654),(516,12282159242),(517,64475265903537215234865257122017591328),(518,842273745968218226),(519,2028461339989100619057313886584838),(520,15436562490),(521,5030513005692433016841696249905212),(522,26297162157928486757777430),(523,3547451),(525,3547409),(527,1116992773347090489),(529,3547417),(530,1134992873239355453),(536,3383607),(537,247613398103517356856353030178),(538,136903694426226),(539,129208120131698),(540,1058473471284658290),(541,9298280541963685781680),(542,124256760512626),(543,37782326473739374294351901),(544,11437526296992653131814),(546,2892087),(548,3449143),(550,3547447),(552,3416379),(561,3547457),(562,132505983885488),(565,136903694753906),(566,309519768837001462063827255318),(569,134155587002482),(571,2810177),(573,34760011924706101771370518),(574,3514711),(576,3383643),(577,3416411),(579,3514715),(581,1860034480363200537),(585,3514721),(586,34759975013199155648790553),(588,105562780581921),(591,101167351881842),(592,14564352155),(593,136903694671986),(594,136904365793394),(595,16712007896),(596,3416435),(597,3449203),(602,1135031908989550671),(603,124257230536818),(605,460559638038449812276249026592),(611,596758433233301074223644999712),(613,3416445),(615,1017916332539568242),(618,3383667),(619,842274297670066290),(621,174),(626,842274297670320242),(631,1098993770350174322),(635,1139547610493157490),(645,136903292051570),(655,136904365760626),(658,1035913683047768091),(661,1032495794575179479632694444058),(669,15704121379),(670,6899911046513921441906),(672,15704752221),(676,1121528813870317682),(677,16107307089),(678,16980345017),(679,15168151666),(680,103366643630194),(681,9664413777),(686,106114617442449),(691,1135043453391888462),(692,14564352146),(697,136351924822074),(703,1058473471284396146),(707,100615582826610),(712,846779546565034098),(720,3357703783266283421725),(723,1121530462466408600),(728,14094409842),(732,15975938816553603498016),(734,1585333595462623264),(735,990878239617589387),(736,139102986444914),(737,42041297796418856933272514776873041942),(738,4464634533977860276256),(741,235851418828832),(743,139102986150002),(748,1058472918307430514),(752,1966310),(753,124257364795506),(755,16913318012),(756,1966314),(757,1116998272919207993),(760,16107987058),(769,3449209),(770,139104932790425),(771,16712024297),(772,131951864963100),(773,14832705692),(774,1058472368484507787),(775,15704997946),(776,37782916774043986778521632),(777,2892091),(780,1053969317538873459),(781,69821923213377438257037427),(783,9335169524304802873450),(784,193524852006992),(785,37783396443447392205013017),(787,109962371203209),(788,1445688469694595114),(790,1121528814205984944),(791,4612208486567603830816),(792,1040432130981716083),(793,2892097),(794,1085464276884332678),(795,1058470169058599051),(796,2892123),(800,86322065850502),(801,10537361542),(803,1558361479949549659),(804,105563317551137),(805,3449175),(806,3383639),(807,6862977013326143496327),(808,113648325319781065383968884),(809,1040432131183337622),(810,136351656386614),(811,36574249204354885276139549),(812,12766263877484558303291),(813,16107700288),(814,103366643826827),(815,3394597262067920928800),(816,842269349062525062),(819,1085473625686343855),(820,1558295504352665629),(821,18136064257745605194104854),(822,131957100298294),(823,27506309415048039130251290),(825,1966166),(826,16644964472),(827,10201079841),(828,16107651130),(829,1135009371148263485),(830,864793393505976353),(831,9298212941231439749181),(832,1884246),(833,842269899086766219),(834,1117025214578606256),(835,1139543212647907409),(836,132505715417264),(838,3039553),(839,16912195662),(840,869297544634531894),(841,132504104591520),(842,55616491349509745386061958),(843,9150639008432972570679),(844,8633913992245169733770),(846,16644882552),(850,7969682573058819367047),(851,1139543212648317098),(852,1058448728581857422),(853,128653330079772),(854,15939103901042480971832),(855,1445686270402904086),(856,16980476124),(857,8633913992245169840270),(863,7084252354570109820987),(864,16106864721),(865,13872496542762007986201),(867,12953452704),(869,85767141941275),(870,14564253830),(871,75264635322574957228515506),(873,127007620407462),(877,62871485144761566481203340),(878,1121528813870252208),(879,3247018814125625311254),(882,1558314196654440474),(883,3394610785512663023642),(886,693638465322098830),(889,1396214294534086678),(891,1085463728873414798),(895,1544764912113598486),(896,129205167120523),(898,105563586428961),(899,864776895597092923),(901,127558852821192),(904,15436529718),(905,206716307021912),(907,1085496716571312273),(909,129758144512075),(910,129207784259722),(914,1139543212648317149),(916,139103053611165),(918,9002857885867223261337),(919,1441187618913452057),(920,1121528813870317752),(922,544986136809275417),(923,139104396075228),(927,12550750362),(931,85771571306524),(932,15503646855),(933,6789122481387425939592),(935,136903761952921),(936,136905372664009),(937,11806479192865622130720),(938,11806479192865622065184),(939,139104597278907),(941,136905372786904),(942,34760233285634986286137366),(943,12618090910408166268950),(944,12618090910408166268998),(945,9335043381186522202265),(946,139104932823228),(947,1121523866068074647),(948,864774697379110967),(949,74959857870169621215584289),(950,136355549880537),(951,126456052449450),(954,15704965174),(955,1058448728716075162),(956,37782289530702285125320736),(957,37781330205425513064038426),(959,16107618358),(960,1040428282691068039),(964,1085463728604979342),(966,1053944579198673062),(968,9150666051479267565703),(971,571996609764109550677930729494),(972,134705946517679),(973,12550791307),(974,1040432681274695830),(975,11806208973588706598929),(976,6272586602631016144947),(978,1139544860371943580),(979,111829918476942290041921591),(980,11437499272096421175334),(982,11437526291493953937430),(983,100065759912075),(985,10268893322),(988,3039585),(991,11745247375),(992,1932094823784398922),(993,1135039612953886896),(994,127008760971398),(998,1042415336882693115867868577814),(1000,14832787602),(1001,106392335040046446148182074),(1002,127004733890631),(1003,16912711773),(1004,105562780680225),(1005,102265051127866),(1008,136349106503761),(1009,53198639723788536736989320),(1012,16443203767),(1013,842261101517365390),(1014,1058470169796796554),(1017,11437499272096421175318),(1018,1116998272918601785),(1019,1139544862318485692),(1020,105563585888289),(1021,1917014),(1023,16644243545),(1024,10201276494),(1026,128653061865561),(1029,12617998483),(1030,7969822190145430036616),(1032,14564303000),(1033,111829881506892948957519927),(1034,12349530259),(1037,1053921484755968033),(1039,1117024664487215270),(1040,792729752423284875),(1042,1121530463808970936),(1044,1135039063265132714),(1049,7121289990348647784615),(1055,1040432681274720431),(1056,139100771729562),(1057,10201473048),(1058,139104932995265),(1061,85772108693537),(1062,8633913992795529732231),(1063,12953542809),(1067,623985859804967667872587481233),(1070,132502896590993),(1078,1135043455740772441),(1079,1035911484024758359),(1084,85772108242972),(1086,126452226637917),(1087,1053947876122378273),(1088,1058442681200550027),(1090,34759975017706602023329814),(1091,105563317993505),(1092,56825306493165181198278796),(1093,571996609764109550677863374870),(1094,15705047104),(1095,1917018),(1096,15436611648),(1097,1080949679992610849),(1099,96722736381154319414001696),(1100,1085496714557792395),(1101,1085473625686270105),(1102,16644915320),(1103,16913350780),(1106,66496823744058005491163275),(1107,127005874397233),(1108,3357667745123415752733),(1109,1121528813870047398),(1116,139104932954328),(1117,1121528813870399705),(1118,7084369463005371957271),(1119,12765664863547799822362),(1121,1121530462130888874)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076594,get4 s2076594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fc02f81670c69 0x1eca04ec4db0206 0x22072c4db02aa 0x27604e80e78116) (w 0x13c01a87370a5d 0x4e631a80c505ba 0x204c18085cb0959 0x1f1429783250e6e)) (q (w 0x4e40ba81650ef2 0x4e606782930e8e 0xb6c3b0809f081d 0x120417c82730532) (w 0x3343e9848d0c9a 0x15bc29885170fb6 0x39415a81390aee 0x22c0368067002a))) (q (q (w 0x136c0aa81170012 0x1b60088141004e 0x188416e87310ba1 0x7c422a84930642) (w 0x14840c382a5040e 0x1b42c4857509ce 0x4400a814d00ce 0x1452036c117004e)) (q (w 0x1b42af8557019e 0x9c26d81d70022 0x182c014406d822e 0xb416e8737018a) (w 0x27e15a83090b42 0x144428d80690a29 0x1f4a066c361013e 0x3343ed82fb0c72)))) (q (q (q (w 0x33608b8141056a 0x124c06282dd0641 0x7dc0ba84550c6a 0x14840c382a50376) (w 0x157c2c4857509ce 0x54072806d019a 0x45c004808b00ce 0x136c0eb814d02aa)) (q (w 0x1b619c8011004e 0x16a42b8809f0a39 0x45c004808b00da 0x540728155013a) (w 0x50401384db03ae 0x6ec28e40158022 0x27e2c284e30d96 0x1cc429f85a300d1))) (q (q (w 0xb416e82e30372 0xd8418480cf0b42 0x6040018159020a 0xad419c802703ae) (w 0x5d408e8117013e 0x136c02f813f02e2 0x19c0088141029a 0x3163dc8812805b)) (q (w 0x126c1808131063e 0x1a429780d10e6e 0x146c28a87470ef2 0x27c01685190a22) (w 0xd84005814d0282 0x56408b810502ea 0x5c408e81810006 0x75c033805f027e))))) (q (q (q (q (w 0xce4013801109b6 0x38c14d80608017 0x120411482f905f6 0x125c24684630836) (w 0x1f6c26f87d3054a 0x2c2b685710a2e 0x4140ba8141056a 0x4fc0b8811d022e)) (q (w 0x4426d806700be 0x81c314879e8017 0x15d42738521030e 0x45c005855f0b12) (w 0x75c0088067023a 0x5c40ba814d004e 0x2e26d805f027e 0xb740fb86130641))) (q (q (w 0x29408180c30196 0x542e6402d80be 0x16a4058838b111e 0x23c016864300c3) (w 0x442ba8187029a 0x9c26d81d70abe 0xa9403387d90162 0x1a52016c5a909ce)) (q (w 0x193c004809d00ee 0x17340aa802d01ca 0x9c26d838b111e 0xb62d480b10022) (w 0x217400382690119 0x1734049817f058a 0x9c0eb838b111e 0x16c08e85a90162)))) (q (q (q (w 0x81412a408d89b6 0x73c114875505c6 0x124c254845b0642 0x61c22584470862) (w 0x1cc4116874e8127 0x5d404984410ba2 0xce40b9816f026e 0x61c2c485c70a6e)) (q (w 0xa943ec855f0aea 0x1734447838f09ce 0x440a0808d0716 0x19c058802703ae) (w 0x1a5204ec4db0b52 0x17c08087bf0116 0x9c046802d013a 0x182016c4db0162))) (q (q (w 0x3ec07b809d0016 0xb6058808d005a 0x1862be85a10a51 0xcbc10c88bb0d2d) (w 0xb7401f806100da 0x9c26d81d700ce 0x440a0802d056a 0x2c40058117020a)) (q (w 0x1a5c14a87c480c3 0x1b4398832f0ac6 0x19c01384db03ae 0x2c07c80f70022) (w 0xe3c1c580610162 0x14a41d7858e8017 0xe2c005857d0a96 0xb4058801100ce)))))) (q (q (q (q (q (w 0x2e0a68117020a 0x61c184843f005d 0x16142b8855b0a3a 0x136c0eb80670016) (w 0x50401682b5004e 0x45c08280b10022 0xbe1c780688017 0x7d40c382070ab1)) (q (w 0x19a4244841703ee 0x7cc1f64061819e 0x1cdc22083410a5a 0x60429380930d4e) (w 0x61c3bc852f071e 0x144428a84d90e8e 0x147428b85230a32 0x5d409b81410672))) (q (q (w 0x22e398818080db 0x16841a282990ae1 0xc2415a865705c6 0x24e3f080b4811b) (w 0xb742d080bb0ae1 0xad404680930116 0x1b6036830902de 0x504033802703ae)) (q (w 0x41401680b10022 0x2c0b78173022e 0x22005c4db01f6 0xb740454093827e) (w 0x704225847d0ebe 0x35c081809d812a 0x9a409b813f0012 0x19c01384db02e6)))) (q (q (q (w 0xb405880110282 0x6a4059409f8016 0x21404882bc8167 0x272042c0a10112) (w 0x1efc0b98103026e 0x2c0168141010a 0x9c00884db0166 0x27a042c0670162)) (q (w 0x5ca042c08501fe 0x136c0eb814100da 0xb40588011004e 0x62036c0670e0a) (w 0x8a40e783210732 0x146c26c8747053e 0x147429185190a22 0x118c24384930cd2))) (q (q (w 0xc9440984af095a 0x193c03681690f8a 0xad403384db0e0a 0x2c40088141005a) (w 0xa200cc1750016 0x22406180bf010e 0x17c08081690f7e 0xe741c2406d89b6)) (q (w 0xdb4143838b0c3e 0x22742d9834706c2 0x1d7c40982e3064a 0x111c125847d0952) (w 0x2540e084150896 0x4dc09f86430206 0x64042806d02e6 0xad401384db030e))))) (q (q (q (q (w 0x2c40088141005a 0x195408540198016 0x25404580858182 0x5cc09f86430206) (w 0x440a0806700da 0xa9401f800b005a 0x136c0eb84dd0ab6 0x1452043c0b1004e)) (q (w 0x137415280871152 0x19c00c855b0ab2 0x2c401384db03ae 0x2ea00cc175005a) (w 0x15f405a873105ba 0x145c3ed838b011a 0x4542b882a5056a 0x15ca043c56d09be))) (q (q (w 0x50423d82dd0116 0x22e2b684df022a 0xc0418387630b05 0x35c08180950116) (w 0x5cc134813f0012 0x50400c808700da 0x44033802709b6 0x66005802d0162)) (q (w 0x602036c61b0011 0xc1c2c186b106f2 0x22e00181590602 0x22c17d8639063d) (w 0x1b405281030196 0x21c152811504d2 0x19c2b6857109be 0x50401682b5004e)))) (q (q (q (w 0x59400580b10022 0x21e26d801902ce 0xed2045c08f0185 0x11fc25787610faa) (w 0xfc0c381f7082e 0x382046c2b505ba 0x23406180770116 0x75c08180cb0082)) (q (w 0x2c40088141004e 0x59c0b2814d005a 0x294036408b89b6 0x594043808b0142) (w 0x6600584db0032 0x3b4077830d0051 0x2401b808f101a 0x28400580b1004e))) (q (q (w 0x1bfa014c0a501fa 0xb7401f875f030e 0x240aa86aa810f 0x53415a80610a3a) (w 0x236171889c8117 0xe6c10183c50e59 0x111c22884a903e2 0x2460a681870382)) (q (w 0x2143bf829d00b1 0x22c01480390122 0xb40a08067010e 0x440ad80f9012a) (w 0x4dc058802703ae 0x28408080a500da 0x554307402989b6 0x28405280290012))))))) (q (q (q (q (q (q (w 0xa6058801109b6 0x6408e8023018d 0x136c02f813f02e2 0x39a036c0b1004e) (w 0x2c00c80c31042 0x1b4058802709b6 0x1dc00440858052 0x16c37680c30082)) (q (w 0x136c0368085023a 0x1b601480b1004e 0x8e428e8511005d 0xbe15a82ff00c2) (w 0xbc33e87db0dcd 0x32c020800901aa 0xd2a017c14d056a 0x16c0b580bf04de))) (q (q (w 0x136c08b82690112 0x19f43ed80ba810b 0x16c37640898ae2 0x14a400a85268117) (w 0x18428e838b071e 0x22c0a682b50112 0x1b416e803f005e 0x9c0eb8141005a)) (q (w 0xce403380b10022 0x2200ac4db0052 0x6400a8821010a 0x1b34017808b0016) (w 0x440a080670672 0xfc16e8029005a 0x9c26d81d700da 0x1d2c327400b8162)))) (q (q (q (w 0x5c400c811d0046 0xa4005805f027e 0x2c4008802709b6 0x5613486408017) (w 0x15941ee81a10cd1 0x8a2011c57d0a52 0x1fe438388130d1a 0xe2c2c285710ab6)) (q (w 0x17a402183250046 0x1682014c0cb056a 0x1fe428e807701a6 0xa41c580e10ae2) (w 0x1bb406580150046 0x19aa00ac11d056a 0x156c3d086cb0e0e 0xe2c01140298ae2))) (q (q (w 0x33c3044023856a 0xa40a08023051a 0xa6043828c8047 0x18c07783010415) (w 0x5040148039101a 0x5fc08e8173026e 0xa604784db02de 0x112c13883010f81)) (q (w 0x240e080470b7e 0x23c014855b0f42 0x25405080fd0046 0x5d400c817f002a) (w 0x75c0b9816f026e 0xb415a8067004e 0xf9405880110282 0x69a00ac4db0016))))) (q (q (q (q (w 0x39c34a40198b42 0x17402d80fb0202 0x9c00583e5002a 0x622005c0b109b6) (w 0xad400c88790612 0x19e41198015801e 0x81c357872e8033 0x1da429081870136)) (q (w 0x8e2af85890a06 0x13d428a87470929 0x221c01182b50b42 0xd4c1914023801e) (w 0x12ea014c00f0ffe 0x15c42ab84df054a 0xce400c80290046 0x154a011c00f110e))) (q (q (w 0x223a016c747110a 0x125c2c487690b72 0x26c01683210316 0x158c0a982ae805b) (w 0xd41c7856b09b6 0x221c016855f0ab6 0x3c443802d0efe 0x3c011807105ca)) (q (w 0x72a011c00b00ce 0x5c01e81a30812 0x8c00bc4db027a 0x84c1f186068047) (w 0xb601180d9094e 0x1f3411f884301e9 0x61c24684910c9a 0x152c33c877f0642)))) (q (q (q (w 0x221c25383530682 0x1dfc0628320805f 0xc94316854b0cf2 0x5c40ac801b06d2) (w 0xad4017803d02da 0xc8200dc00f110e 0x26c15287f3088a 0x140c3b4857509ce)) (q (w 0xb400d855f0b52 0x5c007800b110e 0xa4064401b80ce 0x141c10f80728053) (w 0x142401a850f071e 0xb6007838b0a06 0x22f42b1812d044d 0xd40c5823f0ad6))) (q (q (w 0x125c231838f056a 0xa94190848d0c9a 0xf9c04d83ac805f 0x12342f5800f0abe) (w 0x3d201ec4910c06 0xc8401e818b005e 0x3c1c585eb054a 0xf618085c2805f)) (q (w 0xd404d84f308f6 0x13c426e84e1056a 0x3c016802f09ce 0xf41d5402f8bd6) (w 0x15c415a809b01e6 0x13fc2ad81290b66 0x16a429985970b0a 0xa400d85eb005e)))))) (q (q (q (q (q (w 0x8c00588870672 0x136c0338017001e 0xa7436e854a8037 0x1fcc18585748047) (w 0x62c1448769111e 0x125c22684630136 0xa6190848d0c9a 0x13ec0ed802d0029)) (q (w 0x9c00884ff0a06 0xce4007803f0052 0x8c16e8067110e 0x5c005801b05ea) (w 0x1ffc3ad81808023 0x44005806705ba 0x1e740e6822a802b 0x25407a801788c6))) (q (q (w 0x163c190818b092e 0x156a00dc5cd0a12 0xa424b8095002e 0x161427f83210316) (w 0x19cc00d838b0b52 0x19c00588870a96 0x5426d801102ea 0x1fdc3a48618802f)) (q (w 0xf042d981d90756 0x161409e88ab05d2 0x6e00584ff00ce 0x74411f84770455) (w 0x13fc15a801b0ab6 0x2c44385a90b0a 0x5c00a817500ce 0x139a00dc01109b6)))) (q (q (q (w 0xc8415282970ec2 0x116c230864d0926 0xd428740238456 0xfc3b483d303a2) (w 0x7342f58731104a 0xa940c540278046 0x162427e84e1117a 0x2b2013c887004e)) (q (w 0x8a014c13d0c62 0x9c1418029039a 0x19c00588870036 0x136c00b801502ea) (w 0x197420440118022 0x4f40c782e90ca6 0x136c008800f0282 0x560c6801e8023))) (q (q (w 0x2200bc15f0011 0x5c19783b10f22 0x5fc3cd82151016 0x46400c40178022) (w 0x58400c401b820a 0x1b4c01280e88033 0x1e441b486b10e52 0x17a4004813f07ca)) (q (w 0x6406a80d700b6 0x19c005801102fe 0xda41f2401f8672 0x98439440238012) (w 0xffc011871d02ca 0x7c1d883d30eca 0x6410f80d701aa 0xce400b801b0206))))) (q (q (q (q (w 0x5fc02d800b00ce 0x1b6c1a640178022 0x3ac1c28165009a 0xb3a00dc17f1052) (w 0x7dc17584530136 0x1dea00fc119030e 0x8e2ac856b0182 0x1da422984ab1025)) (q (w 0x8c0c3801f03ee 0xc9400483e5029a 0x3c008800b00ce 0x6c0498698803f) (w 0x35c06a8679003e 0x46408180cb01b2 0x5fc0ba805b0016 0x46a00fc0170022))) (q (q (w 0x5fc00b801f02c2 0x4400580670672 0x46c10a8350802f 0x7e0b080190d06) (w 0x8e02d811906c9 0x15d2012c4930639 0x1a1c2a040278112 0x124c01283210fae)) (q (w 0x17ac01387a90896 0x960b0800f0ffe 0xe0c2a682cd094d 0x18b40ed835304ce) (w 0xb140b782450dba 0x9417e80268053 0x5c409b800f0ffe 0x8c00f816100b6)))) (q (q (q (w 0x2c00880170f02 0x1652012c33900ce 0x80c3eb82270826 0x5840ca880b1082) (w 0x1ab423180090bd6 0xcbc07b870b069e 0x9434186a90fc6 0xac01487ff0bd6)) (q (w 0x1e04011801f058a 0x2c0338339002e 0x189a00bc01100b6 0x1943f180510486) (w 0xab200fc78102e2 0x5940a98023865e 0x7c0bf80190e7e 0x4402d80670672))) (q (q (w 0x5c3d780fd01f2 0x2f401140198016 0x61c3ae8232803f 0x8e00782dd007e) (w 0x124c32486c10641 0x1fcc0c3844b0eba 0x3c3ff85eb0efe 0x11b42e940258cf2)) (q (w 0x9e2c486490ed2 0x9c3ae82e505d5 0x9445c877f030e 0x3c19283690046) (w 0x1ca43b240278cf2 0x984015c21f0053 0x564013881f0036 0x2540338173003e)))))))) (q (q (q (q (q (q (q (w 0x2c00b87af01f2 0x440bf805b0032 0x8e01184a6803f 0x1ca438e8357064a) (w 0x87c1e984010762 0xc941a08022805b 0x8c00d85e88047 0x5fc3d78095005a)) (q (w 0xc9438e401b82ca 0x19e400d80250bd2 0x5fc00f81650e7e 0x254008805b00ce) (w 0x5c3d780fd01f2 0x6da00dc0190016 0xdac10f80f107f2 0x3f404a8027070a))) (q (q (w 0x13413d807b00ea 0x6403c815900ca 0x5bc07c8781015e 0x1ebc008805b0036) (w 0x19c00581eb002e 0x5bc162806a803f 0xd5c014402382e2 0x7c1c28767043e)) (q (w 0x1e40ac8023004e 0x5bc0578065009a 0x1ebc00c801b0f02 0x16c00b809501f2) (w 0x46008800b00ce 0x5626d801509b6 0x109200bc1d3044d 0x165200cc67f071e)))) (q (q (q (w 0x16f200dc67b0d7e 0x229200fc0170c66 0x19ec2b640238246 0x19642c0401b8036) (w 0x227404683e0804b 0x1eb2013c4910c06 0x10ec0a240298136 0x165a016c1a5108a)) (q (w 0x5d4096402f871e 0x5e0e9822b002e 0xf601783110b3d 0xc0418385cf0b49) (w 0x33c241851b05f2 0xb8c16a866f08f2 0x8e411b83a30b46 0x15bc2cc859b0476))) (q (q (w 0xbc2cf8329007a 0xe442ce402f802a 0x194a017c597005e 0x12da01ec17702a2) (w 0x8f2023c2350326 0xdc444404d8776 0x84c2a840378082 0x14615483a68083)) (q (w 0x922030c3d50491 0xfac1ac85690576 0xf3c0d5825b0b62 0x3fc1d0800880c7) (w 0x17e354815300be 0x66c29e81570655 0xf22032c49f0bc6 0x19e01783050606))))) (q (q (q (q (w 0xc7419083e104ae 0x2c42ee886d0ca2 0x1f441df406b87b2 0xf440c982e90802) (w 0x1cda036c13d0156 0x5419440718e4a 0x1d610a855080e7 0x7c414f82050865)) (q (w 0x118c20b8493039e 0xecc08a84af095a 0xfac01c83c509d2 0x5342bc81e7030e) (w 0x1794306871d0fda 0x14142ea85390bbe 0x5419682b50b16 0xb741c8802f001e))) (q (q (w 0xb7c17282e105c6 0x158201cc00f071e 0xe600a80390722 0x30c24981170795) (w 0x1f4268876b0116 0x82421e84050102 0xf4410883b7036a 0x67203bc3c5035e)) (q (w 0x1dc1de823d0042 0xc3c2b98005086e 0xb8c28682dd0652 0x164c44e800f05ca) (w 0xe400782e30bca 0x1d6c2f440778722 0x141203cc07705ba 0xb7403c807b886a)))) (q (q (q (w 0x1dc1c8800f05ca 0x12403d40798072 0xe41c8807700f2 0xe600782dd05ca) (w 0xafa03bc3c50779 0x5bc003839d033a 0xe426d40798e3a 0x1ee3cd87ec8073)) (q (w 0x2002040c4350b65 0x3c17185b303ce 0x1e9c104839e810b 0x1c742b8814d030e) (w 0x16d41c6860d0fda 0x54196800f0ab6 0xfac1e28605010f 0xb8c2d98081010a))) (q (q (w 0xe4400858509b6 0x172201cc00f05ba 0x10d42d480150722 0xb8c17285d10a06) (w 0xe616e800f0072 0x1d52040c21301b5 0x149a042c753114e 0x14ac1b1820d01b2)) (q (w 0x123c18380cb0dca 0x13ba044c48d0902 0xf1430785910c8e 0xfdc1f882030412) (w 0x123c265848d0902 0x73441f84da811b 0x2242c88203044e 0x23424b84630336)))))) (q (q (q (q (q (w 0x22618382830cee 0x19dc04480850c1d 0x21624b84630506 0x1ffc2a483870321) (w 0x21418e82dd100a 0x21618382830cee 0x2263ff82dd0945 0xc82046c86f0b75)) (q (w 0x1ec26d409185ca 0x24e196838d00f7 0x41c04681250071 0x1c740a680690a4a) (w 0x158429c860d0b76 0x24c2bc84db071e 0x178403885e7060e 0xbc2e4832d071a))) (q (q (w 0x24e0bd858e80d3 0x204ac02f080d 0xbc1bb4001805e 0x276426878c805f) (w 0xfd40ef80830ad1 0x4ec26d40838946 0x136a04fc0dd0012 0x133c195819b007a)) (q (w 0x27c206403d8b06 0x27e0ab840907de 0xf62c1819b007a 0x66c26b836f038d) (w 0x72439a85fa8157 0x80c040850f0fae 0x71c0558065014e 0x16540cd84e509ae)))) (q (q (q (w 0x7b401e85e3034a 0x104430885e6807b 0xca425b40659122 0xe2c34984ec8103) (w 0x2c4082888709c6 0x4421b40ab8222 0x190c004810300fa 0x22440df88810f02)) (q (w 0x41402d86c7111a 0x24a008c0ab0226 0x1b1c28c407d82fe 0x4141c5807d0022) (w 0x4605581130212 0x2ac008855d0b09 0x4626d8113020a 0xe2c26d86930a11))) (q (q (w 0x44082812509fe 0x1f40f1884a80fb 0x24c11184da8127 0x138a049c07d1096) (w 0x24c055c4ed0716 0x2b408681a6815b 0x2aa03ec07d0126 0x24e03e865b022a)) (q (w 0x2c1e1816b0585 0x10da055c00904d2 0x2c194805500f2 0x1202ac05d02aa) (w 0x13a402a80ab0016 0x12641c7839109d6 0x4412384db0e0a 0x1f1203cc09300fa))))) (q (q (q (q (w 0x2c1e18143000a 0x1cc382854300aa 0x1e408a8891111a 0x4403e82470126) (w 0xca4165824880e7 0x2c0048199058a 0x5fc0aa87170f02 0x1e632d854310ba)) (q (w 0x284045800b00fd 0x136a03fc4db00fb 0x91c03f80091132 0x136c0bf878080ff) (w 0x1fe039801100fe 0x24e449838b0ff1 0x2c024876d0afd 0x2ae052813f0d4a))) (q (q (w 0x16fc00587d1086d 0x24c04780ab0012 0x1e403f84db00fa 0x1e6008824700e6) (w 0x1a3c2f3839110f9 0x87c394837e80fb 0x6bc0d183be80ff 0x22e04584da8127)) (q (w 0x8c44487d10b61 0xe442ef8015011e 0x22c05080090096 0x177a011c6430b5a) (w 0x136c34c813f0722 0x8c00180570b5a 0x206c087852703fe 0xe082858d10fe)))) (q (q (q (w 0x8e14e84930121 0xf1422686f3077d 0x12e18e85c5092e 0x4dc18e84450051) (w 0x37c0ae878d0a82 0x4ac017405782fa 0xf8412c800d0296 0x12e405b80290b7a)) (q (w 0x1934211844d091a 0x26c0a786df08fe 0x1fa41f5400d83aa 0xa6007814103be) (w 0x5427f83910119 0xe2044c089005f 0xbc16e808908d6 0xa43ff402f8ffe))) (q (q (w 0xa601782e505ba 0xbe0a987991185 0x1cd2044c0150d39 0x1f42f3808b8412) (w 0x10444488071011b 0x54196838d0bc2 0x1fb2050c089034a 0xcb41c684db0e02)) (q (w 0xee2050c0a1002a 0x193401d40ab834a 0x1a61c880688077 0x1c4403881d50756) (w 0x54196838d0bc2 0x22605080290112 0x5c263802308c1 0xec16c402386f2))))))) (q (q (q (q (q (q (w 0x22201dc24b04ba 0xcf410040898022 0xca402384da8143 0x2b634e889d008f) (w 0x1a1423181750455 0x131c14e8091092e 0x76403883790652 0x24416085e08123)) (q (w 0xe3403684da8123 0x22a036c0290122 0x22e2b885b50d1e 0x227a046c08d0821) (w 0x2342ec888f010a 0x2460a0806d09b6 0x11e3fd80470d01 0x223a04fc19b013d))) (q (q (w 0xf404f838d010a 0x2ac048804700da 0x2aa01ec089015a 0x1e5a01ec03d0226) (w 0xca403840478652 0x227433a869d00db 0x17442c080a10bf6 0xf420f80890052)) (q (w 0x222c125800c810b 0x104404d8329001b 0x24600785570aee 0x156c03883910309) (w 0x32055c77f013f 0x8c2f085f10bae 0x8e1ca800f0156 0x8c04d809f01e9)))) (q (q (q (w 0x8e0148395001e 0x12d42ee809b0019 0x8c2b5808b011a 0x3c01480910142) (w 0x222c01d8250801b 0x136c2e480050652 0x157c11983910136 0x224014800d0b52)) (q (w 0x21401e841f001e 0x1234158848a801b 0x150201dc31d0096 0xea025c3010b9e) (w 0x227c3ba804b0136 0x34447860f0142 0x224014841f010a 0x8ba006c03d001e))) (q (q (w 0x12e099854f0102 0x1a7419484db02fa 0x153a040c5930cea 0x136c2b086670652) (w 0x17ac3bf855b0722 0xf404481cd03aa 0x5f4194804a810b 0xe4426d85610097)) (q (w 0x22e2ac877f0ab6 0x1c4c361825900cd 0x12e405b831d0402 0x11fc3268423091a) (w 0x19e04d82d90dbe 0x1b92037c21b00dd 0xa640de83f703de 0x113424084cb06e6))))) (q (q (q (q (w 0x123424783a50b56 0x8041a7833b092e 0x1bc2f3807d0c46 0x178444884db02fa) (w 0x244033824b008e 0x1722037c00f0136 0x8cc1c884db0096 0x22c03785a90b12)) (q (w 0x2240148081010a 0x227a037c00d007a 0x75401d8057060e 0x1dd444684db0136) (w 0x1bc447889d0bd2 0x3c0448029001a 0x804035400d807a 0x117c23086030926))) (q (q (w 0x1ae188869c80af 0xa401180570615 0x224006806b083e 0xc442e44023807a) (w 0x8c02bc5a90722 0x227a011c00d0112 0x150418380d900ea 0x22743ba809b0076)) (q (w 0xa420f8023111e 0x3401e800f0112 0x1be34885588047 0x8c01e80890115) (w 0x5f4306805e80eb 0x11c2f0889109b6 0x26c0ea80670496 0x224014806b00ea)))) (q (q (q (w 0x8c006803d001e 0x1bc10784da808f 0x17ca02fc5590cda 0xe1c26d85fb041e) (w 0x19e2c985ed01be 0xc1c44680df113d 0x26c03381d50076 0x224014804700be)) (q (w 0x8c006803d001e 0x223c04480568047 0x36008800d0046 0x136c27d8463112d) (w 0xe4400a85048047 0x1764282403b89fe 0xec27f839109b6 0x124c190403d801a))) (q (q (w 0x5c2638461053a 0xa41c5850906f2 0x13fc27e83710a1a 0xf42f5800d09f2) (w 0x2840118496802f 0x17ac00b850f0402 0x13f41b88503007a 0x141200bc00d0052)) (q (w 0xe4428484db0096 0x3400b803b0716 0x141a00bc00d09fe 0x3400b8023871e) (w 0x20c006c00d09fe 0x147c0c986ce802f 0x6f201ec1df079e 0xfac0c1803f03a2)))))) (q (q (q (q (q (w 0xb5c1588093077e 0xf3c01484490c96 0x12840174047801a 0x142c252832b0eee) (w 0xd42e4402f832e 0x7bc20540358722 0xcc1da80950002 0x8fc04b8099067e)) (q (w 0x1d7c3b08345117e 0x14cc2d485ab056a 0x13542658331006a 0x123c231864d0902) (w 0x179c18e8497091a 0x22442f0807100fa 0xcb40148681071a 0xf40074001802a))) (q (q (w 0xf40064033801a 0x8ac0ba8688807b 0x11c163845f05e6 0xfa404d81d10126) (w 0x22342f48775094e 0xcc1e780490c0e 0xce000803d001a 0x1d941e783fd00c5)) (q (w 0x1fdc0d585a6807b 0xf600683cf007a 0x11c150809b007d 0x123c24884630996) (w 0x179c03e831d092e 0x5c0178411007a 0xe3444885e109b6 0x3401480330d02)))) (q (q (q (w 0x93a000c0110002 0x181a00bc00d03ca 0x3400a82b70092 0x11ec2d4402f8002) (w 0x179c01a807d0136 0x3c01480170e22 0x5e0178001034a 0xd6c031866709b5)) (q (w 0xadc0f2881104d6 0xbc000800d08d6 0xec000c011002e 0x4402480228023) (w 0x3600084ff001a 0x34282839109fd 0xdf435840018002 0xfac3a88060801b))) (q (q (w 0x4600081e70e9e 0xdcc08b87d700c9 0x10c1b681750206 0x136c02e81550c6e) (w 0x29c05180090002 0x2a400a832d00e2 0xeaa00bc00109b6 0x1c403485b30fea)) (q (w 0x5419680170072 0x240aa8286802f 0x78405488150022 0x8e196800109b6) (w 0xad41bd871b0689 0x1a42d480110d1e 0xe40a0832d00e2 0x1ec00b80150046))))) (q (q (q (q (w 0x542f08015065a 0x40a00bc015071a 0x2a405187bf02f2 0x5c0828015065a) (w 0xe3400084db014e 0x1c5c0084023802a 0x1c40bf80870ace 0x22442f080690b52)) (q (w 0x5419684db00e6 0x541c68023002e 0x1e34016835c8023 0x5f444d821b013a) (w 0x178200ac00109b6 0x440f1800b0446 0x712005c00109b6 0x409e81dd0326))) (q (q (w 0xf3c41240118016 0x5e005800103ce 0xa142e083d10555 0x20cc40f40238016) (w 0x2c194854f1052 0x8e011800103c6 0x1dbc34283690a9d 0x2c0be889b002a)) (q (w 0x560d2800109b6 0x1b2014c1250001 0x81c355402d8016 0x22742a0801f0e0e) (w 0xbe44687750c1e 0x136c0088141005a 0x8403b83da8067 0xb541258439069e)))) (q (q (q (w 0x10dc00282b1004a 0x193424086030652 0xc742468491005e 0x50400580330fae) (w 0x8626d80110072 0x1fe403c838f0005 0x14ec29940038042 0x9c231822b0292)) (q (w 0x7c0e98497040a 0x22743ba860f063a 0xb41808253111a 0xe4c19c85cf00fe) (w 0x440a080390006 0xf0a010c4db0016 0x15400282c30242 0x282012c00b0002))) (q (q (w 0x1dd4307888f03a6 0x94446889d113e 0x136c00880390042 0x6cc23940218006) (w 0x1f0c2df80370682 0x5fc3c4807f02b2 0x1cc02d82c50dee 0x23c00584db00f2)) (q (w 0xe01080030002 0x153c1e884730801 0x90c12840218016 0x140108045070a) (w 0x136c2f4800b0652 0x29c2c340038006 0x16c2002c00b0002 0x1fdc14583190592))))))))) (q (q (q (q (q (w 0x9600583d10e6e 0x1a74013c01f0e21 0x1400181411122 0x16c0a28788805b) (w 0x136c08287050c9e 0xb4017c0050002 0xc01287d70036 0xf4410f87f6804b)) (q (w 0x1f41048026805b 0x2244208869d0bce 0xaa2013c0050282 0xda405286a50776) (w 0x9a4342800900b2 0x2c02d86f702fe 0x9a019c001022e 0xb4019800300e6))) (q (q (w 0x18340058025011e 0x1400084db0006 0x14001838c800b 0x1400185e0800b) (w 0x88c01185e88007 0x426d800303c6 0xc00a85e0800b 0x197c1ba4003800a)) (q (w 0x215c11087d70036 0xafc05c85b10762 0x1a64359800700a6 0x5d40c0811d00b6) (w 0xfa402683410f1a 0x12400b803905da 0x4421a83cf03ce 0xc00084db0016)))) (q (q (q (w 0x5d432f8890800b 0x80c180804f005e 0xac3d2800d06b6 0xbb43a784f70656) (w 0x79c010803905de 0x140008083086a 0x1e0058003079a 0x58c018812f0269)) (q (w 0xcdc11383f7028e 0x18bc23184170996 0x179c24b848f0cbe 0xbc18e88910822) (w 0xe400387d70036 0xd84041874f04fa 0xd6c1c9804d0656 0xbbc1e781e707d2))) (q (q (w 0x2c0018001086a 0x5fc028400d800a 0xa3c1aa81f4802b 0x1dbc1d38465029a) (w 0x197c24b8175082e 0x179c03e8209063a 0x54448841100e6 0xdec0068117011e)) (q (w 0x1341f4832b06b6 0xe417782ed0e9e 0x20c21a83cf03ce 0x2c001800109b6) (w 0x1a52002c007000a 0x10d42d881b104ca 0x7a4014864f0462 0xc002811f024e))))) (q (q (q (w 0xe00084db0016 0x8541e8819f0ead 0x6400f40058016 0x1e446889d0eea) (w 0x5fc3c087eb0cc1 0x414382805b10ba 0x36001800109b6 0x1419487d7000d)) (q (w 0x3c001800b061e 0x1600684db0022 0xc00585f1061d 0x2c0204005800a) (w 0x16001800501b2 0x2c18780170be1 0x72002c0050006 0x2400981b10ad2))) (q (w 0x3dc0b981fb077e 0x1e6406e80ff01fa 0xcac0ab877702a6 0x2c000830f032e) (w 0x213c26d8003000a 0x10006 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  intro h23 h48 h55 h59 h61 h79 h84 h90 h95 h97 h111 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s2076594 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1499 u95 95) u125 125),(R (R Z3226 u125 125) u128 128),(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z450 65),(R u34 Z1918 34),Z3733,(R u65 Z450 65)⟩,⟨(R u111 (R u79 Z768 79) 111),Z2329,(R Z3929 u107 107),(R u111 (R u79 Z768 79) 111)⟩,⟨(R (R Z1234 u84 84) u86 86),(R (R Z2802 u86 86) u114 114),Z4063,(R (R Z1234 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z130 65),Z1606,Z3418,(R u65 Z130 65)⟩,⟨(R u79 Z539 79),(R u48 Z2016 48),Z3813,(R u79 Z539 79)⟩,⟨(R u79 Z811 79),(R (R u48 (R Z2460 u47 47) 48) u64 64),(R Z3951 u109 109),(R u79 Z811 79)⟩,⟨(R Z1287 u81 81),Z2904,Z4097,(R Z1287 u81 81)⟩⟩,⟨⟨(R u65 Z237 65),(R u34 (R Z1729 u2 2) 34),Z3553,(R u65 Z237 65)⟩,⟨Z613,(R u34 Z2119 34),Z3863,Z613⟩,⟨Z963,Z2624,(R Z4017 u23 23),Z963⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2962 u123 123),(R Z4121 u107 107),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z377,(R u98 Z1828 98),Z3618,Z377⟩,⟨(R Z669 u109 109),(R u48 Z2228 48),Z3903,(R Z669 u109 109)⟩,⟨(R u18 Z1088 18),Z2700,Z4044,(R u18 Z1088 18)⟩,⟨Z1430,(R (R Z3096 u59 59) u64 64),Z4154,Z1430⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1504,Z3318,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z486,(R u98 Z1938 98),Z3741,Z486⟩,⟨(R u48 Z790 48),(R u48 Z2333 48),Z3936,(R u48 Z790 48)⟩,⟨Z1251,(R u63 (R u55 Z2811 55) 63),(R Z4069 u109 109),Z1251⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1630 u31 31) u64 64),Z3458,(R (R Z190 u66 66) u84 84)⟩,⟨Z546,Z2053,Z3835,Z546⟩,⟨(R Z829 u112 112),Z2525,Z3957,(R Z829 u112 112)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R Z2910 u119 119) u128 128),(R (R Z4104 u103 103) u109 109),(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨Z262,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3575,Z262⟩,⟨Z617,(R u98 Z2148 98),Z3873,Z617⟩,⟨(R u18 Z983 18),(R (R Z2642 u119 119) u123 123),(R (R Z4024 u23 23) u109 109),(R u18 Z983 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2990 u26 26),(R Z4127 u109 109),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z403,(R u98 Z1838 98),Z3637,Z403⟩,⟨Z701,(R u48 Z2240 48),Z3912,Z701⟩,⟨Z1161,Z2733,Z4048,Z1161⟩,⟨Z1439,(R (R Z3119 u123 123) u128 128),Z4158,Z1439⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1530,Z3328,(R u1 Z103 1)⟩,⟨Z498,(R u98 Z1948 98),Z3760,Z498⟩,⟨(R u48 Z795 48),Z2349,Z3941,(R u48 Z795 48)⟩,⟨(R u90 Z1264 90),(R u63 (R u55 Z2823 55) 63),Z4076,(R u90 Z1264 90)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1655 u95 95) u128 128),Z3493,(R u1 Z211 1)⟩,⟨Z565,Z2064,Z3847,Z565⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u18 Z2551 18) 34),Z3985,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R (R Z2934 u59 59) u61 61),(R Z4111 u103 103),(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R (R Z1794 u97 97) u103 103) u107 107),Z3591,(R (R Z298 u66 66) u86 86)⟩,⟨Z637,(R u98 Z2160 98),Z3878,Z637⟩,⟨Z1063,Z2670,(R Z4031 u23 23),Z1063⟩,⟨Z1400,(R u90 Z2998 90),(R Z4131 u109 109),Z1400⟩⟩,⟨⟨(R u1 Z417 1),Z1852,Z3661,(R u1 Z417 1)⟩,⟨Z720,(R (R Z2270 u107 107) u112 112),Z3916,Z720⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2752 u119 119) u125 125),(R Z4053 u103 103),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z3198 u61 61) u64 64),Z4162,(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u90 Z1538 90),Z3341,(R u65 Z126 65)⟩,⟨Z521,(R u55 Z1970 55),Z3765,Z521⟩,⟨(R u79 Z805 79),(R (R Z2377 u109 109) u112 112),Z3946,(R u79 Z805 79)⟩,⟨(R u90 Z1271 90),(R u55 Z2869 55),(R Z4081 u107 107),(R u90 Z1271 90)⟩⟩,⟨⟨(R u65 Z227 65),(R u34 (R u1 Z1666 1) 34),Z3505,(R u65 Z227 65)⟩,⟨Z595,Z2088,Z3858,Z595⟩,⟨(R Z940 u23 23),Z2594,Z4005,(R Z940 u23 23)⟩,⟨Z1341,Z2958,(R Z4116 u107 107),Z1341⟩⟩,⟨⟨Z332,(R u34 Z1812 34),Z3613,Z332⟩,⟨(R u79 Z647 79),(R (R Z2195 u47 47) u59 59),Z3896,(R u79 Z647 79)⟩,⟨(R (R Z1074 u81 81) u86 86),Z2690,Z4035,(R (R Z1074 u81 81) u86 86)⟩,⟨Z1413,Z3071,Z4147,Z1413⟩⟩,⟨⟨(R u65 Z443 65),Z1875,Z3718,(R u65 Z443 65)⟩,⟨(R u111 (R u79 Z757 79) 111),(R (R Z2297 u47 47) u61 61),Z3923,(R u111 (R u79 Z757 79) 111)⟩,⟨Z1199,Z2781,Z4059,Z1199⟩,⟨Z1490,Z3220,Z4166,Z1490⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1500,(R (R Z3227 u125 125) u128 128),(R u65 Z24 65)⟩,⟨(R u65 Z452 65),(R u98 Z1932 98),Z3735,(R u65 Z452 65)⟩,⟨(R (R u79 Z771 79) u95 95),(R u48 Z2330 48),(R Z3930 u109 109),(R (R u79 Z771 79) u95 95)⟩,⟨Z1235,(R (R Z2804 u86 86) u114 114),Z4064,Z1235⟩⟩,⟨⟨Z172,Z1617,Z3439,Z172⟩,⟨Z541,(R u48 Z2019 48),Z3817,Z541⟩,⟨Z814,(R (R u48 Z2461 48) u64 64),Z3953,Z814⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z2906 u119 119) u128 128),Z4099,(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1735 98),Z3559,(R u65 Z238 65)⟩,⟨Z614,(R u34 Z2125 34),Z3864,Z614⟩,⟨(R (R Z964 u81 81) u84 84),Z2630,(R Z4019 u23 23),(R (R Z964 u81 81) u84 84)⟩,⟨Z1381,(R (R Z2964 u123 123) u125 125),(R Z4122 u107 107),Z1381⟩⟩,⟨⟨Z391,(R u98 Z1829 98),Z3619,Z391⟩,⟨Z679,(R u48 Z2229 48),(R Z3906 u103 103),Z679⟩,⟨(R u18 Z1089 18),(R u55 Z2703 55),Z4045,(R u18 Z1089 18)⟩,⟨(R u90 Z1432 90),Z3111,Z4155,(R u90 Z1432 90)⟩⟩⟩,⟨⟨⟨Z88,Z1510,Z3323,Z88⟩,⟨(R u90 Z488 90),(R u98 Z1942 98),Z3756,(R u90 Z488 90)⟩,⟨Z791,Z2339,Z3937,Z791⟩,⟨(R Z1256 u26 26),(R u63 (R u55 Z2814 55) 63),Z4073,(R Z1256 u26 26)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1631 u31 31) u64 64),Z3488,(R (R Z191 u66 66) u84 84)⟩,⟨(R u79 Z550 79),Z2056,Z3837,(R u79 Z550 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3958,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z2912,(R Z4108 u103 103),(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨Z275,Z1746,Z3578,Z275⟩,⟨Z618,(R u98 Z2151 98),Z3874,Z618⟩,⟨(R u18 Z986 18),(R (R Z2645 u119 119) u123 123),(R Z4028 u23 23),(R u18 Z986 18)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2991 u26 26),(R Z4128 u109 109),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z404,(R u98 Z1839 98),Z3639,Z404⟩,⟨Z706,(R u48 Z2242 48),Z3913,Z706⟩,⟨Z1167,(R (R Z2747 u119 119) u125 125),Z4049,Z1167⟩,⟨(R Z1445 u84 84),(R (R Z3120 u123 123) u128 128),Z4159,(R Z1445 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u90 Z1532 90),Z3333,(R u65 Z117 65)⟩,⟨(R u90 Z501 90),(R u98 Z1950 98),Z3762,(R u90 Z501 90)⟩,⟨(R u48 Z796 48),Z2374,(R Z3943 u23 23),(R u48 Z796 48)⟩,⟨(R u90 Z1265 90),Z2859,Z4077,(R u90 Z1265 90)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1656 u95 95) u128 128),Z3495,(R u1 Z212 1)⟩,⟨Z575,Z2070,Z3848,Z575⟩,⟨(R u18 Z890 18),(R u34 (R u18 Z2557 18) 34),(R Z3993 u103 103),(R u18 Z890 18)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R Z2935 u59 59) u61 61),(R Z4112 u103 103),(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨(R u79 Z328 79),Z1799,Z3593,(R u79 Z328 79)⟩,⟨Z638,(R u98 Z2161 98),Z3879,Z638⟩,⟨Z1064,Z2678,(R Z4032 u23 23),Z1064⟩,⟨Z1401,(R u90 Z3004 90),(R Z4132 u109 109),Z1401⟩⟩,⟨⟨(R u1 Z423 1),Z1854,Z3670,(R u1 Z423 1)⟩,⟨Z723,(R (R Z2271 u107 107) u112 112),Z3917,Z723⟩,⟨(R (R Z1181 u95 95) u119 119),Z2753,(R Z4054 u107 107),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z3199 u61 61) u64 64),Z4163,(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u90 Z1539 90),Z3399,(R u65 Z127 65)⟩,⟨Z522,(R u55 Z1974 55),Z3773,Z522⟩,⟨(R u79 Z806 79),(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3947,(R u79 Z806 79)⟩,⟨Z1274,Z2897,(R Z4083 u109 109),Z1274⟩⟩,⟨⟨(R u65 Z231 65),(R u34 (R u1 Z1668 1) 34),Z3521,(R u65 Z231 65)⟩,⟨Z599,Z2100,Z3859,Z599⟩,⟨Z960,(R u55 Z2600 55),Z4007,Z960⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2959 u123 123) u125 125),(R Z4118 u107 107),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u79 Z334 79),(R u34 Z1813 34),Z3614,(R u79 Z334 79)⟩,⟨Z650,(R (R Z2196 u47 47) u59 59),(R Z3900 u23 23),Z650⟩,⟨(R u18 Z1077 18),(R (R Z2696 u84 84) u114 114),(R Z4038 u103 103),(R u18 Z1077 18)⟩,⟨(R u90 Z1421 90),(R (R Z3092 u59 59) u64 64),Z4149,(R u90 Z1421 90)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3719,(R u65 Z446 65)⟩,⟨(R u111 (R u79 Z759 79) 111),(R (R Z2299 u47 47) u61 61),Z3924,(R u111 (R u79 Z759 79) 111)⟩,⟨Z1216,Z2782,Z4060,Z1216⟩,⟨(R (R Z1495 u95 95) u125 125),Z3223,Z4167,(R (R Z1495 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1502,(R Z3229 u128 128),(R u65 Z25 65)⟩,⟨Z455,(R u98 Z1936 98),Z3737,Z455⟩,⟨Z777,(R u48 Z2331 48),Z3934,Z777⟩,⟨Z1247,(R (R Z2805 u86 86) u114 114),(R Z4067 u103 103),Z1247⟩⟩,⟨⟨Z174,(R (R Z1628 u31 31) u64 64),Z3451,Z174⟩,⟨(R u79 Z543 79),(R u48 Z2020 48),Z3823,(R u79 Z543 79)⟩,⟨Z815,Z2488,Z3955,Z815⟩,⟨(R u90 (R u82 Z1319 82) 90),(R (R Z2907 u119 119) u128 128),Z4101,(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1736 98),Z3572,(R u65 Z239 65)⟩,⟨Z615,(R u34 Z2132 34),Z3866,Z615⟩,⟨(R (R Z967 u81 81) u84 84),Z2636,(R (R Z4022 u23 23) u103 103),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2965,(R Z4123 u107 107),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z400,(R u98 Z1836 98),Z3620,Z400⟩,⟨Z694,(R u48 Z2230 48),(R Z3907 u107 107),Z694⟩,⟨Z1156,(R u55 Z2704 55),Z4046,Z1156⟩,⟨(R u90 Z1433 90),Z3113,Z4156,(R u90 Z1433 90)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1516,Z3325,(R u1 Z91 1)⟩,⟨Z489,(R u98 Z1943 98),Z3758,Z489⟩,⟨(R u48 Z792 48),(R u48 Z2345 48),Z3938,(R u48 Z792 48)⟩,⟨(R Z1259 u26 26),(R u63 (R u55 Z2817 55) 63),Z4074,(R Z1259 u26 26)⟩⟩,⟨⟨(R u1 Z200 1),Z1649,Z3489,(R u1 Z200 1)⟩,⟨(R u79 Z555 79),(R (R Z2058 u103 103) u112 112),Z3840,(R u79 Z555 79)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3959,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z2922,(R Z4109 u103 103),(R u90 (R u82 Z1328 82) 90)⟩⟩,⟨⟨Z288,Z1751,Z3579,Z288⟩,⟨Z627,(R u98 Z2154 98),Z3875,Z627⟩,⟨Z1023,(R (R Z2646 u119 119) u123 123),(R Z4029 u23 23),Z1023⟩,⟨Z1394,Z2992,(R Z4129 u109 109),Z1394⟩⟩,⟨⟨Z406,(R u98 Z1840 98),Z3641,Z406⟩,⟨Z718,Z2265,Z3914,Z718⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2748 u119 119) u125 125),Z4050,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1447,(R (R Z3122 u123 123) u128 128),Z4160,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u90 Z1533 90),Z3337,(R u65 Z118 65)⟩,⟨Z512,(R u55 Z1961 55),Z3763,Z512⟩,⟨(R u48 Z797 48),Z2375,Z3944,(R u48 Z797 48)⟩,⟨(R u90 Z1267 90),(R u55 Z2865 55),Z4078,(R u90 Z1267 90)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1657 u95 95) u128 128),Z3496,(R u65 Z225 65)⟩,⟨Z581,Z2076,Z3849,Z581⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u34 (R u18 Z2560 18) 34),(R Z3995 u107 107),(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z2938 u59 59) u61 61),(R Z4113 u103 103),(R u90 (R u82 Z1334 82) 90)⟩⟩,⟨⟨Z329,(R u34 Z1810 34),Z3595,Z329⟩,⟨(R u79 Z645 79),(R (R Z2191 u47 47) u59 59),Z3881,(R u79 Z645 79)⟩,⟨Z1065,Z2679,(R Z4033 u23 23),Z1065⟩,⟨Z1404,(R u90 Z3007 90),Z4141,Z1404⟩⟩,⟨⟨(R u65 Z434 65),Z1866,Z3697,(R u65 Z434 65)⟩,⟨(R u79 Z752 79),(R (R Z2272 u107 107) u112 112),Z3918,(R u79 Z752 79)⟩,⟨Z1182,Z2755,(R Z4055 u109 109),Z1182⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z3200 u61 61) u64 64),Z4164,(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1542,Z3412,(R u65 Z128 65)⟩,⟨Z528,Z2011,Z3774,Z528⟩,⟨(R u79 Z808 79),(R (R u48 (R Z2458 u47 47) 48) u64 64),(R Z3949 u103 103),(R u79 Z808 79)⟩,⟨Z1277,Z2898,Z4091,Z1277⟩⟩,⟨⟨(R u65 Z232 65),(R u34 (R u1 Z1669 1) 34),Z3524,(R u65 Z232 65)⟩,⟨Z610,(R (R (R Z2111 u97 97) u107 107) u109 109),Z3860,Z610⟩,⟨Z961,(R u55 Z2601 55),Z4011,Z961⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2960 u123 123) u125 125),(R Z4119 u107 107),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u79 Z340 79),(R u98 Z1826 98),Z3615,(R u79 Z340 79)⟩,⟨(R u79 Z656 79),Z2223,Z3901,(R u79 Z656 79)⟩,⟨(R u18 Z1082 18),(R (R Z2697 u84 84) u114 114),(R Z4039 u107 107),(R u18 Z1082 18)⟩,⟨(R u90 Z1423 90),(R (R Z3093 u59 59) u64 64),Z4151,(R u90 Z1423 90)⟩⟩,⟨⟨(R u65 Z447 65),Z1905,Z3722,(R u65 Z447 65)⟩,⟨(R u111 (R u79 Z763 79) 111),(R (R Z2300 u47 47) u61 61),Z3925,(R u111 (R u79 Z763 79) 111)⟩,⟨Z1217,Z2787,Z4061,Z1217⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z3224 u125 125) u128 128),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1503,Z3317,(R u65 Z28 65)⟩,⟨(R (R Z483 u2 2) u26 26),(R u98 Z1937 98),Z3739,(R (R Z483 u2 2) u26 26)⟩,⟨Z788,(R u48 Z2332 48),Z3935,Z788⟩,⟨Z1248,(R u63 (R u55 Z2808 55) 63),(R Z4068 u107 107),Z1248⟩⟩,⟨⟨Z185,(R (R Z1629 u31 31) u64 64),Z3456,Z185⟩,⟨(R u79 Z544 79),(R u48 Z2031 48),Z3833,(R u79 Z544 79)⟩,⟨Z817,Z2511,Z3956,Z817⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z2909 u119 119) u128 128),(R (R Z4103 u103 103) u107 107),(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨Z244,(R u98 Z1739 98),Z3574,Z244⟩,⟨Z616,(R u98 Z2145 98),Z3868,Z616⟩,⟨(R u18 Z981 18),(R (R Z2641 u119 119) u123 123),(R (R Z4023 u23 23) u107 107),(R u18 Z981 18)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2966,(R Z4125 u109 109),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z401,(R u98 Z1837 98),Z3632,Z401⟩,⟨Z695,Z2233,(R Z3908 u109 109),Z695⟩,⟨Z1158,(R u55 Z2712 55),Z4047,Z1158⟩,⟨(R u90 Z1436 90),(R (R Z3118 u123 123) u128 128),Z4157,(R u90 Z1436 90)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u90 Z1527 90),Z3327,(R u1 Z102 1)⟩,⟨(R u90 Z497 90),(R u98 Z1944 98),Z3759,(R u90 Z497 90)⟩,⟨(R u48 Z793 48),Z2348,Z3939,(R u48 Z793 48)⟩,⟨(R u90 Z1262 90),(R u63 (R u55 Z2820 55) 63),Z4075,(R u90 Z1262 90)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z1654 u95 95) u128 128),Z3491,(R u1 Z201 1)⟩,⟨(R Z562 u107 107),(R (R Z2059 u103 103) u112 112),Z3841,(R Z562 u107 107)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3960,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R (R Z2933 u59 59) u61 61),(R Z4110 u103 103),(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1769,Z3589,(R (R Z296 u66 66) u86 86)⟩,⟨Z628,(R u98 Z2157 98),Z3876,Z628⟩,⟨(R Z1046 u23 23),Z2647,(R Z4030 u23 23),(R Z1046 u23 23)⟩,⟨Z1399,(R u90 Z2995 90),(R Z4130 u109 109),Z1399⟩⟩,⟨⟨(R u1 Z415 1),(R u98 Z1841 98),Z3651,(R u1 Z415 1)⟩,⟨Z719,Z2269,Z3915,Z719⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2750 u119 119) u125 125),Z4051,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1453,Z3177,Z4161,Z1453⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1536,Z3339,(R u65 Z125 65)⟩,⟨Z516,(R u55 Z1964 55),Z3764,Z516⟩,⟨(R u79 Z804 79),(R (R Z2376 u109 109) u112 112),Z3945,(R u79 Z804 79)⟩,⟨(R u90 Z1268 90),(R u55 Z2866 55),(R Z4079 u103 103),(R u90 Z1268 90)⟩⟩,⟨⟨(R u65 Z226 65),(R u34 (R u1 Z1663 1) 34),Z3498,(R u65 Z226 65)⟩,⟨Z590,Z2086,Z3854,Z590⟩,⟨Z917,(R u34 (R u18 Z2561 18) 34),(R Z3997 u109 109),Z917⟩,⟨(R u90 Z1337 90),Z2948,(R (R Z4114 u107 107) u109 109),(R u90 Z1337 90)⟩⟩,⟨⟨(R u79 Z331 79),(R u34 Z1811 34),Z3596,(R u79 Z331 79)⟩,⟨(R u79 Z646 79),(R (R Z2193 u47 47) u59 59),Z3895,(R u79 Z646 79)⟩,⟨Z1069,Z2681,Z4034,Z1069⟩,⟨Z1412,(R u90 Z3010 90),Z4145,Z1412⟩⟩,⟨⟨(R u65 Z437 65),Z1867,Z3716,(R u65 Z437 65)⟩,⟨(R u111 (R u79 Z754 79) 111),(R (R Z2274 u107 107) u112 112),(R Z3922 u23 23),(R u111 (R u79 Z754 79) 111)⟩,⟨Z1196,Z2776,Z4057,Z1196⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z3201 u61 61) u64 64),Z4165,(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u90 Z1545 90),Z3417,(R u65 Z129 65)⟩,⟨Z532,(R u48 Z2013 48),Z3794,Z532⟩,⟨(R u79 Z809 79),(R (R u48 (R Z2459 u47 47) 48) u64 64),(R Z3950 u107 107),(R u79 Z809 79)⟩,⟨Z1280,Z2901,Z4093,Z1280⟩⟩,⟨⟨(R u65 Z233 65),(R u34 Z1719 34),Z3525,(R u65 Z233 65)⟩,⟨Z612,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3861,Z612⟩,⟨Z962,(R u55 Z2606 55),Z4013,Z962⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2961 u123 123) u125 125),(R Z4120 u107 107),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u79 Z343 79),(R u98 Z1827 98),Z3616,(R u79 Z343 79)⟩,⟨(R u79 Z658 79),(R u48 Z2224 48),Z3902,(R u79 Z658 79)⟩,⟨(R u18 Z1087 18),(R (R Z2699 u84 84) u114 114),(R Z4040 u109 109),(R u18 Z1087 18)⟩,⟨(R u90 Z1424 90),(R (R Z3094 u59 59) u64 64),Z4153,(R u90 Z1424 90)⟩⟩,⟨⟨(R u65 Z449 65),(R u34 Z1912 34),Z3724,(R u65 Z449 65)⟩,⟨(R u111 (R u79 Z765 79) 111),(R (R Z2302 u47 47) u61 61),(R Z3928 u103 103),(R u111 (R u79 Z765 79) 111)⟩,⟨Z1218,Z2793,Z4062,Z1218⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z3225 u125 125) u128 128),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
