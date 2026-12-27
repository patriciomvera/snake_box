import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2574520 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 123157785346106) (lf 141838208024582) (lf 141838208024582)) (lf 15906250925) (lf 7718232147) (lf 68727597867093)) (node (lf 113809185431691) (lf 12416622771) (lf 136903762043081) (lf 3187075)) (node (lf 10268893319) (lf 35737953509409) (lf 106389051217826615441096736) (lf 3408207)) (node (lf 53330676293661) (lf 5436448781) (lf 1630361895557480490) (lf 3359103))) (node (node (node (lf 13356032135) (lf 126457662455886) (lf 13356032135) (lf 13356032135)) (lf 96218677297294) (lf 14295916693) (lf 16712130775)) (node (lf 44532435656719) (lf 106115288703129) (lf 1558297154291384394) (lf 3162391)) (node (lf 101715094462601) (lf 56630151028807) (lf 194620672491619) (lf 3539291)) (node (lf 127005338443943) (lf 12322848423588720623686) (lf 13429788191944845393964) (lf 126453501706256))) (node (node (node (lf 5033385995) (lf 128658296356966) (lf 5033385995) (lf 5033385995)) (lf 106114751783081) (lf 135804250415315) (lf 136905641107641)) (node (lf 5570207763) (lf 1414162721943142426) (lf 68725987057693) (lf 3457327)) (node (lf 10537361547) (lf 1035941177416278150) (lf 1108013067185963206) (lf 3309929)) (node (lf 15637815465) (lf 44535523123217) (lf 62129722695729) (lf 138548666662936))) (node (node (lf 95118293082253) (lf 8855301943827497287824) (lf 53332287348809) (lf 1056831)) (node (lf 29139004497941) (lf 16980123829) (lf 6510338135) (lf 3522881)) (node (lf 990878240020267148) (lf 14564270217) (lf 132506789404841) (lf 3424627)) (node (lf 129205167022219) (lf 123709085573265) (lf 64329148424243) (lf 126455514972206)))) (node (node (node (node (lf 9799024774) (lf 138550948364346) (lf 9799024774) (lf 9799024774)) (lf 26941189316623) (lf 133604958691475) (lf 139104933028083)) (node (lf 11745239183) (lf 16443187381) (lf 123709622493337) (lf 3326211)) (node (lf 14429642887) (lf 96718788228421268019740704) (lf 106390194929469984315408416) (lf 3539279)) (node (lf 53330676293649) (lf 14832738507) (lf 129207851638955) (lf 3473791))) (node (node (node (lf 22541666230281) (lf 138552290541646) (lf 22541666230281) (lf 22541666230281)) (lf 35737416622121) (lf 16443482325) (lf 1117028513516142806)) (node (lf 97316511015049) (lf 136902151184553) (lf 1810525) (lf 3375389)) (node (lf 119309428007049) (lf 56630151012359) (lf 15705358563) (lf 3440993)) (node (lf 1384489) (lf 114912858300559) (lf 132507057873069) (lf 136349106503696))) (node (node (node (lf 11476770955) (lf 138553901154406) (lf 11476770955) (lf 11476770955)) (lf 132504104607919) (lf 118211661586583) (lf 1121531562716496056)) (node (lf 5570256915) (lf 102816351084699) (lf 139103322218701) (lf 3309881)) (node (lf 837755303000948874) (lf 7047028807) (lf 1108012517094375590) (lf 3506539)) (node (lf 8560118009301034123400) (lf 62128917192781) (lf 13577380161131920359472) (lf 113260167282716))) (node (node (lf 918828891648401546) (lf 63225878437907) (lf 53332287332377) (lf 2015454)) (node (lf 99516071190675) (lf 16980025501) (lf 6376054863) (lf 3227973)) (node (lf 14966513807) (lf 7181295691) (lf 136905372803241) (lf 3408249)) (node (lf 1053944578930204810) (lf 132505178579089) (lf 134706483585203) (lf 1687630)))) (node (node (node (node (lf 9597689991) (lf 126456722931776) (lf 9597689991) (lf 9597689991)) (lf 97318524510375) (lf 133055269986450) (lf 139104933028053)) (node (lf 13892706443) (lf 35737953542169) (lf 136904298930329) (lf 3514795)) (node (lf 31338296188951) (lf 630857) (lf 123709890961617) (lf 3473751)) (node (lf 1482921) (lf 14027432077) (lf 1062978719843958954) (lf 85771570872336))) (node (node (node (lf 92919001391241) (lf 136353804124246) (lf 92919001391241) (lf 92919001391241)) (lf 62125695688721) (lf 1761367) (lf 13872528070710125199416)) (node (lf 114910844559497) (lf 1116998273120764072) (lf 6510321693) (lf 3326241)) (node (lf 972878684850667656) (lf 127008023060679) (lf 1612345848116297798) (lf 3539297)) (node (lf 7046897705) (lf 999913480378728590) (lf 139104396091597) (lf 102264782405656))) (node (node (node (lf 11476885643) (lf 138554169589866) (lf 11476885643) (lf 11476885643)) (lf 132503030833297) (lf 8191327264458147414166) (lf 1711438235534524524)) (node (lf 12013707411) (lf 12953542813) (lf 139103053652125) (lf 3506491)) (node (lf 10478164982626875817996) (lf 14027399367) (lf 66527500755017) (lf 3285391)) (node (lf 58827831894059) (lf 62127843385361) (lf 132506789224625) (lf 128653330300956))) (node (node (lf 43431850270731) (lf 133603213598867) (lf 66526963769369) (lf 8658067521)) (node (lf 954862087250813074) (lf 1135012671697354908) (lf 14967038159) (lf 3162439)) (node (lf 14899429518) (lf 129206509478091) (lf 1080992019110232232) (lf 3187075)) (node (lf 3288702989) (lf 132506252353681) (lf 1108019665060905138) (lf 1917034)))) (node (node (node (node (lf 11208351879) (lf 136352327729216) (lf 11208351879) (lf 11208351879)) (lf 792729753094504590) (lf 7852499029) (lf 1135041812513849524)) (node (lf 113811198697607) (lf 66524816023593) (lf 9150593986187843240088) (lf 3490065)) (node (lf 84628054252200188107210760) (lf 1745101) (lf 123709958062288) (lf 3391835)) (node (lf 56628003282983) (lf 1695823) (lf 62129722712109) (lf 105562780467216))) (node (node (node (lf 900812294115631238) (lf 131956428636256) (lf 900812294115631238) (lf 900812294115631238)) (lf 62126769446929) (lf 12617996333166656897046) (lf 136905775554777)) (node (lf 936845489248256140) (lf 1531963) (lf 6241755165) (lf 3326245)) (node (lf 3959660571) (lf 127007486173319) (lf 128108608643239) (lf 3359079)) (node (lf 11342766217) (lf 53331750412365) (lf 1135037413930401964) (lf 123155503644696))) (node (node (node (lf 15944059559947) (lf 138554706460786) (lf 15944059559947) (lf 15944059559947)) (lf 132504104607889) (lf 9076798001593970114710) (lf 16980549853)) (node (lf 12013756563) (lf 12550774941) (lf 1135030266232406172) (lf 3408193)) (node (lf 121506572230797) (lf 14564335817) (lf 13282196222757367775272) (lf 3482023)) (node (lf 129205167038635) (lf 114912858316945) (lf 132506722107568) (lf 138548935098396))) (node (node (lf 43433863536651) (lf 3825639475) (lf 119311441764505) (lf 8657969249)) (node (lf 47830433718279) (lf 4362592315) (lf 53332555800657) (lf 3162443)) (node (lf 35736342732825) (lf 128656686538890) (lf 59930564976683) (lf 3416479)) (node (lf 1417387) (lf 8855446076609772716176) (lf 68727597867123) (lf 2064508))))) (node (node (node (node (node (lf 1138823) (lf 128655343566906) (lf 1138823) (lf 1138823)) (lf 1417357) (lf 5839151123) (lf 68727597867061)) (node (lf 9731956871) (lf 1482931) (lf 119311441666201) (lf 3260675)) (node (lf 14429659287) (lf 11806492703664705568816) (lf 106390194929471084095537184) (lf 3440975)) (node (lf 35736342700049) (lf 7315628109) (lf 130307900334283) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 128656685744206) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1450033) (lf 14832836821) (lf 16577880295)) (node (lf 82209907429036952849072140) (lf 136902151184565) (lf 1558297154291384346) (lf 3277079)) (node (lf 119307280507017) (lf 56630687899719) (lf 194621209362531) (lf 3318163)) (node (lf 127005338427527) (lf 12322848423588720623630) (lf 13429788193594314162220) (lf 128652524994576))) (node (node (node (lf 5033517067) (lf 131956831289446) (lf 5033517067) (lf 5033517067)) (lf 97318524493969) (lf 119311441748119) (lf 1121531563521933528)) (node (lf 1812127763) (lf 11584834533905444192282) (lf 68725718556701) (lf 3506479)) (node (lf 12550643867) (lf 1035945575462789254) (lf 1108013067185963174) (lf 3359083)) (node (lf 12416524425) (lf 62128917192783) (lf 13577380161132188991568) (lf 1277980))) (node (node (lf 112710479126669) (lf 8855301943827363070096) (lf 66526963769431) (lf 778303)) (node (lf 10182981059645284720658) (lf 12953428125) (lf 6510338127) (lf 3547567)) (node (lf 10403111055) (lf 15638012041) (lf 136904835915977) (lf 3309941)) (node (lf 837765199746654346) (lf 132505178595473) (lf 1666395641519816786) (lf 131953073193006)))) (node (node (node (node (lf 1105927) (lf 113262583201856) (lf 1105927) (lf 1105927)) (lf 11142112670088899674150) (lf 133605092909203) (lf 136905641320661)) (node (lf 13892722831) (lf 1482901) (lf 136903762026649) (lf 3350935)) (node (lf 963853893275631750) (lf 11806492703664302850080) (lf 123710025212121) (lf 3359063)) (node (lf 10625756967207516176400) (lf 15906480331) (lf 129758144512202) (lf 3506559))) (node (node (node (lf 40133852274697) (lf 123159664394326) (lf 40133852274697) (lf 40133852274697)) (lf 62125695688745) (lf 14832803989) (lf 2039929)) (node (lf 114908697059465) (lf 136902151184537) (lf 6510321749) (lf 3490077)) (node (lf 828746454143238280) (lf 12027736546106405347334) (lf 16242229475) (lf 3473761)) (node (lf 3825541159) (lf 122609573945543) (lf 139104127639757) (lf 138548129792016))) (node (node (node (lf 10403045515) (lf 131957099724906) (lf 10403045515) (lf 10403045515)) (lf 132503030849681) (lf 135804116164759) (lf 1121530463204868280)) (node (lf 5570453523) (lf 102816283967642) (lf 123709890863261) (lf 3359035)) (node (lf 1286173) (lf 5973352521) (lf 1908841) (lf 3244397)) (node (lf 1400875) (lf 53331750395921) (lf 132507057856721) (lf 117658213859356))) (node (node (lf 918828892453707914) (lf 1378164161628233746) (lf 66526426865689) (lf 8658067577)) (node (lf 99516339658901) (lf 16979959965) (lf 15101321431) (lf 3260741)) (node (lf 10335993998) (lf 5302214667) (lf 132506789159081) (lf 3424633)) (node (lf 1417261) (lf 132506252353737) (lf 133605898215603) (lf 1753174)))) (node (node (node (node (lf 11208302727) (lf 128655746220096) (lf 11208302727) (lf 11208302727)) (lf 97318524510351) (lf 1744981) (lf 139104933028021)) (node (lf 113811198697611) (lf 66524816023605) (lf 136903761928345) (lf 3547567)) (node (lf 31337759301641) (lf 178126521466952) (lf 1013431976714764496) (lf 3490135)) (node (lf 1482925) (lf 15906611405) (lf 129207784521898) (lf 95667175669776))) (node (node (node (lf 110511187435657) (lf 138552827412566) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446957) (lf 48934106587207) (lf 13872528070710125068344)) (node (lf 792713258540826760) (lf 1116998273120764056) (lf 8389369941) (lf 3178789)) (node (lf 972878684850651272) (lf 118210990497927) (lf 1612345848116068390) (lf 3162467)) (node (lf 7046766601) (lf 999913480378695822) (lf 139104396091565) (lf 105563317338136))) (node (node (node (lf 13624369291) (lf 133057014022256) (lf 13624369291) (lf 13624369291)) (lf 106114751733905) (lf 9076798002144061571222) (lf 1711438235534524508)) (node (lf 10403111059) (lf 16980123835) (lf 1135030266232471756) (lf 3522875)) (node (lf 10537361557) (lf 14564270279) (lf 66528037642313) (lf 3375473)) (node (lf 102816082665643) (lf 62128917192721) (lf 132506990739664) (lf 131951865233436))) (node (node (lf 25839664226311) (lf 102266662445202) (lf 66526426767385) (lf 8658034801)) (node (lf 954862087519248530) (lf 1135012671697289372) (lf 1827031) (lf 3211591)) (node (lf 14899396750) (lf 129206509461643) (lf 1117020816129196200) (lf 3219847)) (node (lf 7315267629) (lf 8855446076609906966728) (lf 1099011914909499570) (lf 1966192)))) (node (node (node (node (lf 13355835527) (lf 138551351017536) (lf 13355835527) (lf 13355835527)) (lf 96768768688294) (lf 14564368595) (lf 1135043461982617780)) (node (lf 13892968591) (lf 66524816023577) (lf 9150562459341049888920) (lf 3522833)) (node (lf 84122774184073) (lf 14228750536) (lf 123709823844560) (lf 3440987)) (node (lf 56628003266567) (lf 44535523139655) (lf 68727060930637) (lf 113259361976336))) (node (node (node (lf 900812294652502150) (lf 133055940280416) (lf 900812294652502150) (lf 900812294652502150)) (lf 106114751783085) (lf 12617996333166656798742) (lf 136905775554745)) (node (lf 936845489248256136) (lf 1414164371814629418) (lf 8389369885) (lf 3326247)) (node (lf 3959644179) (lf 127008023044231) (lf 135805190037703) (lf 3424615)) (node (lf 15637749927) (lf 62127843434573) (lf 1135039063399170220) (lf 126454038577176))) (node (node (node (lf 24740957921293) (lf 138555109113976) (lf 24740957921293) (lf 24740957921293)) (lf 7084346957107568115856) (lf 1777753) (lf 16980484317)) (node (lf 14161240211) (lf 16980074669) (lf 1135028616360984732) (lf 3440961)) (node (lf 14832345243) (lf 15638077641) (lf 13282196226605859799080) (lf 3506545)) (node (lf 102816082649227) (lf 123709085573321) (lf 1085497268139327664) (lf 1425454))) (node (node (lf 43433863536647) (lf 7852171315) (lf 123709622509769) (lf 8657969217)) (node (lf 1252013892092182534) (lf 4362592303) (lf 53332555800609) (lf 3342667)) (node (lf 53328528777241) (lf 1679437) (lf 1630362445917470794) (lf 3441021)) (node (lf 11611234445) (lf 1728595) (lf 66528306159701) (lf 105565599039546))))) (node (node (node (node (node (lf 1204359) (lf 131953878499386) (lf 1204359) (lf 1204359)) (lf 1941677) (lf 7718199315) (lf 13724936101522781667380)) (node (lf 96216999387271) (lf 16443154611) (lf 136903762043033) (lf 3285391)) (node (lf 118207768879239) (lf 11806492703664705568800) (lf 106390194929471084095471648) (lf 3457359)) (node (lf 53328528744465) (lf 100344827939109294114947084) (lf 130307900334251) (lf 3408255))) (node (node (node (lf 1122313) (lf 131955220676686) (lf 1122313) (lf 1122313)) (lf 35737416622125) (lf 16443449557) (lf 16577880279)) (node (lf 82209907429036952849072136) (lf 136901614280857) (lf 1558297154291318810) (lf 3326231)) (node (lf 119309428007063) (lf 56630687948871) (lf 194621209395299) (lf 3375457)) (node (lf 95668787273862) (lf 12322848423588720590862) (lf 139104396091627) (lf 131951059927056))) (node (node (node (lf 9597722763) (lf 133056342933606) (lf 9597722763) (lf 9597722763)) (lf 132503030849705) (lf 135804250415303) (lf 1121531563521933496)) (node (lf 3422740499) (lf 12550824107) (lf 139103322218709) (lf 3522863)) (node (lf 12550627475) (lf 1646665) (lf 1044962122311188646) (lf 3391851)) (node (lf 15637881001) (lf 53331750412305) (lf 13577380161132188991536) (lf 102265050841116))) (node (node (lf 112711552868493) (lf 1466419) (lf 53332287348761) (lf 210015311609918)) (node (lf 10182981059645553156114) (lf 16980123821) (lf 778327) (lf 3178821)) (node (lf 14966546583) (lf 1663051) (lf 136904835915945) (lf 3252619)) (node (lf 1053944579064430763) (lf 132506252353741) (lf 1666395641519685682) (lf 1523770)))) (node (node (node (node (lf 2617434119) (lf 117660629778496) (lf 2617434119) (lf 2617434119)) (lf 11142112670088899674126) (lf 117661972979858) (lf 136905641320629)) (node (lf 113811198713999) (lf 2007221) (lf 136904298930377) (lf 3449251)) (node (lf 1253401) (lf 12953526449) (lf 123710025212113) (lf 3408215)) (node (lf 160532187676712) (lf 14832771277) (lf 129758144512170) (lf 3539327))) (node (node (node (lf 84122371432583) (lf 128657222615126) (lf 84122371432583) (lf 84122371432583)) (lf 35737416622097) (lf 16443416725) (lf 66528306077753)) (node (lf 114910844559503) (lf 136901614182553) (lf 6510321741) (lf 3522845)) (node (lf 972861642219094152) (lf 118211393167559) (lf 16242262243) (lf 3490145)) (node (lf 7046766631) (lf 113813078204559) (lf 139104127639725) (lf 85772107743256))) (node (node (node (lf 11476787339) (lf 133056611369066) (lf 11476787339) (lf 11476787339)) (lf 106114751766673) (lf 135804116066455) (lf 2072701)) (node (lf 10134659219) (lf 12953542837) (lf 139103322218653) (lf 3391803)) (node (lf 10477894764999764770828) (lf 7047094345) (lf 66528037642343) (lf 3309933)) (node (lf 32438747504683) (lf 62128917192777) (lf 132507057856689) (lf 123155772080156))) (node (node (lf 1171471) (lf 102816485367955) (lf 66526963769417) (lf 8658067569)) (node (lf 117108525703317) (lf 864793395117523100) (lf 15101321423) (lf 3293509)) (node (lf 122056126677134) (lf 7181262859) (lf 136904835670185) (lf 3449251)) (node (lf 3288703019) (lf 123709085524113) (lf 1108019665061036242) (lf 1835104)))) (node (node (node (node (lf 13355786375) (lf 131954281152576) (lf 13355786375) (lf 13355786375)) (lf 97318524477583) (lf 7852433491) (lf 136905641074869)) (node (lf 11745222791) (lf 66524279119897) (lf 9150593986187843240136) (lf 3383707)) (node (lf 48932092846101) (lf 1679561) (lf 123709958095064) (lf 3539287)) (node (lf 12081004712) (lf 14832738445) (lf 1941613) (lf 1179664))) (node (node (node (lf 110512261177481) (lf 126458870415456) (lf 110512261177481) (lf 110512261177481)) (lf 62125695672337) (lf 48934106587159) (lf 13872528070709319761976)) (node (lf 936828446616682632) (lf 1116994424494424216) (lf 6241820701) (lf 3260709)) (node (lf 1269787) (lf 127008023109831) (lf 1612345298024710182) (lf 3309923)) (node (lf 11879653543) (lf 999912930287337614) (lf 132507057627309) (lf 113259898847256))) (node (node (node (lf 13624500363) (lf 136355548954736) (lf 13624500363) (lf 13624500363)) (lf 132504104607913) (lf 9076770979996205891734) (lf 1711438235534458972)) (node (lf 12013723795) (lf 12550840477) (lf 1008927826794610844) (lf 3350935)) (node (lf 121506572230805) (lf 15638012103) (lf 66528037642281) (lf 3408241)) (node (lf 96218878664843) (lf 123709085573325) (lf 132506990739632) (lf 133051376877596))) (node (node (lf 43431850270727) (lf 133052988022930) (lf 123709622509781) (lf 8658034785)) (node (lf 1237015) (lf 1135009372759752860) (lf 1827023) (lf 3342663)) (node (lf 122056126677134) (lf 113263389532298) (lf 1117024664621220008) (lf 3375485)) (node (lf 7315234829) (lf 8265082710607389065360) (lf 1108019114164240562) (lf 1982578)))) (node (node (node (node (lf 11208417415) (lf 117661569302606) (lf 11208417415) (lf 11208417415)) (lf 96768768688270) (lf 14832804051) (lf 16712130803)) (node (lf 7600842263877932630150) (lf 66524279021593) (lf 9150593986187708924056) (lf 3178773)) (node (lf 101715094462613) (lf 1630279) (lf 1859683) (lf 3473755)) (node (lf 1324083581899038726) (lf 44535523139599) (lf 68727060930605) (lf 117657408552976))) (node (node (node (lf 1138699) (lf 136354475212896) (lf 1138699) (lf 1138699)) (lf 97318524526737) (lf 12617996332616565440534) (lf 136905775456473)) (node (lf 936845489248239752) (lf 1414164371814629402) (lf 68725987057749) (lf 3359023)) (node (lf 3959644171) (lf 1035945575865450695) (lf 135805190037671) (lf 3457383)) (node (lf 12416589993) (lf 53331750412361) (lf 1974385) (lf 131951596797976))) (node (node (lf 86321394720907) (lf 8855234388183685070992) (lf 53332287348821) (lf 139104597410012)) (node (lf 14161436819) (lf 16980074653) (lf 1826911) (lf 3473729)) (node (lf 14832345237) (lf 14027399305) (lf 136905372803303) (lf 3539313)) (node (lf 129205167055019) (lf 132505178595529) (lf 1990771) (lf 105564793733166))) (node (node (lf 9731956875) (lf 3825639445) (lf 136904298930391) (lf 8657838145)) (node (lf 10268893331) (lf 4228341807) (lf 53332555735073) (lf 3375437)) (node (lf 35736342732817) (lf 7315497035) (lf 1630362445917470762) (lf 3473789)) (node (lf 15906218155) (lf 5839167571) (lf 66528306159669) (lf 113262180548666))))) (node (node (node (node (node (lf 1204363) (lf 136351925076026) (lf 1204363) (lf 1204363)) (lf 1433647) (lf 118211795902611) (lf 13724936103172250435636)) (node (lf 113809185431687) (lf 1515701) (lf 136904298930389) (lf 3293443)) (node (lf 14429642899) (lf 11806492703664705503264) (lf 106390194929471083827036192) (lf 3490127)) (node (lf 53330676293657) (lf 14027432139) (lf 130307900137643) (lf 3441023))) (node (node (node (lf 13745036271623) (lf 136353267253326) (lf 13745036271623) (lf 13745036271623)) (lf 62125695688749) (lf 14564368533) (lf 16577781975)) (node (lf 114908697059469) (lf 106115288604825) (lf 1558297153620230170) (lf 3375385)) (node (lf 119309428007061) (lf 47834057990151) (lf 133606435250403) (lf 3408225)) (node (lf 126455112851590) (lf 12322848423038629232654) (lf 132507057873101) (lf 133050571571216))) (node (node (node (lf 10403029131) (lf 136354877866086) (lf 10403029131) (lf 10403029131)) (lf 106114751783057) (lf 135804250415255) (lf 1121531563521802424)) (node (lf 3422773267) (lf 12550758555) (lf 123709890928797) (lf 3162419)) (node (lf 12550627467) (lf 5436416071) (lf 1108013067185733798) (lf 3457387)) (node (lf 15637749897) (lf 62127843434513) (lf 13577380161132188794928) (lf 105563585773596))) (node (node (lf 112711552966797) (lf 63225878454323) (lf 66526426882073) (lf 2023647)) (node (lf 86321931657363) (lf 16980123805) (lf 778319) (lf 3195205)) (node (lf 14966546575) (lf 5302231115) (lf 136905372803273) (lf 3375481)) (node (lf 1053937981860438154) (lf 123709085556881) (lf 1666395090623021106) (lf 1572928)))) (node (node (node (node (lf 4764917767) (lf 123158187999296) (lf 4764917767) (lf 4764917767)) (lf 11142112669538808283150) (lf 133055135768722) (lf 139104664576213)) (node (lf 11745222795) (lf 1515577) (lf 123709622395033) (lf 3482023)) (node (lf 31337759301653) (lf 12953518256) (lf 123710025179345) (lf 3424599)) (node (lf 1417385) (lf 15906513101) (lf 129758144315562) (lf 83572547584016))) (node (node (node (lf 92919001325703) (lf 131955757547606) (lf 92919001325703) (lf 92919001325703)) (lf 62126769446959) (lf 9003002018649834406036) (lf 13872528070710125199448)) (node (lf 97316510998665) (lf 864792845361676440) (lf 8389402717) (lf 3178785)) (node (lf 972878684850667668) (lf 113812943986823) (lf 1892455) (lf 3514795)) (node (lf 3825606697) (lf 999913480378728646) (lf 130307900154029) (lf 1245208))) (node (node (node (lf 13624270987) (lf 136355146301546) (lf 13624270987) (lf 13624270987)) (lf 132504104607917) (lf 9076798002144061571270) (lf 14020102025498824900700)) (node (lf 10403094675) (lf 12953542829) (lf 139103053717661) (lf 3473723)) (node (lf 10478164982626875818004) (lf 99135754527527676485877768) (lf 62129454243881) (lf 3342701)) (node (lf 58827831877675) (lf 53331750363153) (lf 132507057660081) (lf 126454307012636))) (node (node (lf 25839664226315) (lf 133603213615283) (lf 53332287234073) (lf 8658067553)) (node (lf 117110136316053) (lf 1135012671697354924) (lf 1843423) (lf 3342661)) (node (lf 14899429526) (lf 12175328513094859710474) (lf 1117024664621465768) (lf 3506553)) (node (lf 7315234859) (lf 132505178546321) (lf 1108019665061036210) (lf 1884262)))) (node (node (node (node (lf 10134610055) (lf 133053792796736) (lf 10134610055) (lf 10134610055)) (lf 96218744414351) (lf 5973385237) (lf 1117027414004367540)) (node (lf 13892706439) (lf 35737953443865) (lf 8265118743802991411352) (lf 3375377)) (node (lf 84628054252200188107210772) (lf 1745097) (lf 123709958095056) (lf 3359067)) (node (lf 1368103) (lf 8707854109071898132620) (lf 68727060930667) (lf 102264245534736))) (node (node (node (lf 110512261243017) (lf 128657893703776) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446953) (lf 12617996333166656897094) (lf 136905775554793)) (node (lf 7674638247921714299016) (lf 1116998273120665752) (lf 8389369933) (lf 3309861)) (node (lf 1946378259) (lf 118211393151111) (lf 135805324288227) (lf 3342691)) (node (lf 12416524455) (lf 1712209) (lf 1080994218401956012) (lf 117657945423896))) (node (node (node (lf 7453250302387237781643) (lf 138554572243056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132503030800529) (lf 9076798002144061472918) (lf 16980549869)) (node (lf 14161207443) (lf 16980074677) (lf 1135030266232471708) (lf 3375425)) (node (lf 10537361549) (lf 13490512009) (lf 62129453998121) (lf 3457393)) (node (lf 129204361732267) (lf 132505178595533) (lf 132506990543024) (lf 136349911810076))) (node (node (lf 43433863553039) (lf 1482805) (lf 136903762043093) (lf 8658034753)) (node (lf 47830433718291) (lf 1135012671294636188) (lf 1843297) (lf 3375433)) (node (lf 18143888220177) (lf 128656552321162) (lf 1925227) (lf 3391869)) (node (lf 11879686315) (lf 8855378520966094717072) (lf 2007157) (lf 2031736)))) (node (node (node (node (lf 13355901063) (lf 123159127523406) (lf 13355901063) (lf 13355901063)) (lf 96768768655502) (lf 16443416787) (lf 16712130791)) (node (lf 1187857) (lf 11511308765289616048152) (lf 6241804363) (lf 3277077)) (node (lf 119307280507029) (lf 47834058006599) (lf 63229100089443) (lf 3490139)) (node (lf 96218610196615) (lf 44535523106831) (lf 13429734148749316948012) (lf 123154966773776))) (node (node (node (lf 5033271307) (lf 138553498501216) (lf 5033271307) (lf 5033271307)) (lf 132503030849709) (lf 122610110882003) (lf 136905641238745)) (node (lf 1204243) (lf 1414164371814563866) (lf 68725987057741) (lf 3408175)) (node (lf 10537361555) (lf 963883583378350214) (lf 135805189808295) (lf 3506535)) (node (lf 11879653513) (lf 62127843434569) (lf 62129722695761) (lf 136349643374616))) (node (node (lf 95117487743115) (lf 8855301943827497320592) (lf 48934106603545) (lf 1056863)) (node (lf 15944596496403) (lf 12953493661) (lf 794719) (lf 3506497)) (node (lf 14832345229) (lf 15638143177) (lf 132506789404873) (lf 3391859)) (node (lf 129204361715851) (lf 132506252353743) (lf 64329148555347) (lf 123156980039726))) (node (node (lf 96216999387275) (lf 7852204085) (lf 123709622509721) (lf 3162371)) (node (lf 118207768879251) (lf 1581121) (lf 106390194929471084095537232) (lf 3359055)) (node (lf 53328528777233) (lf 6241787981) (lf 1630362445917274154) (lf 3539325)) (node (lf 1450157) (lf 7718215763) (lf 68727329415253) (lf 117660227125306))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f7611882390fb9 0x1f743c9822f0f31 0xf0c27183a08f27 0x21761ac831a8fbb) (w 0x1b5a42fc7830e71 0x1a4c37048618f06 0x1fdc23887ae8dc3 0x21963b6876a90c7)) (q (w 0x8e418446db8db6 0x21a6293854090cf 0x1af2435c4830635 0xbec3ed486d8f06) (w 0x1dac3b6872890df 0x153431748718a0e 0x21d600b800890e7 0x21de34a87810cc9))) (q (q (w 0x1e0243cc7830e49 0x1994392887b8f06 0x1b2a43fc50710fb 0x1a3c39e46cb8f06) (w 0x220600c81a48e7b 0x199443dc87b0ecd 0x218435e487390e6 0x220e0dd85748d7b)) (q (w 0xecc442c38710b9 0x22263c18752910f 0x1a443b7488b8f02 0x1ba43b2874a8edf) (w 0x1a622d0c3130b42 0x77411046998e5e 0x1d2e43687528dd3 0x19923b2c4b10fa5)))) (q (q (q (w 0x4040b9486d8f16 0xf4c0c28506911b 0x4160828456911f 0xed2448c2f90fc9) (w 0x7441064887910e 0x1b1e3b886c69127 0x22560c6826b0d66 0x225e33586030ca1)) (q (w 0x8ae11585550b89 0x1ce244cc0130075 0x13c2c747399112 0x75c11f85a9043a) (w 0x227614082729137 0x5ca44fc6cb0dad 0x1ad40c648a189de 0x228e34f86b58d0a))) (q (q (w 0x2212452c5a50ba5 0x16942c548a78836 0x1a1437583129153 0x206c16888088d0b) (w 0x22ae15081948dd7 0x1462456c4910265 0x92418748af891e 0xb9c16e87fa9163)) (q (w 0x76c00446eb8dd6 0x1ddc3bc87269167 0x22de1ef8518916b 0x5ca45cc6270cd1) (w 0x40c3f548bb8206 0x5c245fc16f117b 0x23c00448c18136 0x11fc081812c9187))))) (q (q (q (q (w 0x1f6c04d87e8918b 0x230e46187da918f 0x65234ac6950ee9 0x120c09648c9854e) (w 0xbe418348cb8206 0x233e397872c919b 0x1c12468c5050dbe 0xfac28c47058eb2)) (q (w 0x1c1e397870691a7 0xb840ca46c38d86 0xc3c0ff825511ab 0x1ddc3bc86d891af) (w 0x1c5e3c187168db3 0x1a4436848d98e4a 0x236e3bc86cc8da3 0x1dd2368c6d10e3d))) (q (q (w 0x234418348dd8e2e 0x237e0a0800891a3 0x228c07148e1827e 0xc4c34586ee9147) (w 0xf6c18d48e38d72 0x145428c84c9098a 0x239e19a83ae91cb 0x145a3c3c7870cc9)) (q (w 0x122418d84c907aa 0x23a627688e5091e 0x23ae26484c50635 0x21aa476c2a71155) (w 0x1a3c360447988f2 0x207c04d87de8d83 0x21ae1ea831a8fbf 0x21aa477c4e50fd5)))) (q (q (q (w 0x145428b848f0912 0x1dbe3b7863291e3 0x1c3a479c4df0fd9 0x1e0c385470f8eda) (w 0x1fa247ac7670e17 0x1a4c36248f7876a 0x1dbe3b787128d8b 0x10ec47cc70f0e05)) (q (w 0x118c3fb48fb874a 0x23fe3f688fd8fd6 0x1dda480c70b0e49 0x121432349038ef2) (w 0x241e0dd8194920b 0x1a46348872d0a09 0xb34484c2410329 0x1f6a486c2cf1217))) (q (q (w 0x242e0ff87e51216 0x2440b8490f861e 0x1fe2489c1471223 0x23b248ac7e911d2) (w 0x8ec0ca4917859e 0x246e48b87e49233 0x2248ec1470011 0xc4a48fc7e91226)) (q (w 0x1a2c35c49218dca 0x9f4377868b831a 0x23c0b846b98626 0x249607e816e9247) (w 0x18243234927828a 0x24ae49380089253 0x241a48cc2411231 0x241e32386490c1a)))))) (q (q (q (q (q (w 0x24b60a381450011 0x1f92497c463100d 0x23c0ba492b9256 0xbec4634931828e) (w 0x7742c749338fce 0x26c27a8174926b 0x142645a8508926f 0x1bfa49cc6090bdd)) (q (w 0x14400446958d2a 0x24f627085049277 0x1c9449fc7830dfd 0x14144a1c3a51283) (w 0x251e1f588ea928b 0x1c3438cc7790e31 0x21242ae88568e1b 0x22b615588ac9293))) (q (q (w 0x251e3fc89470fe5 0x252e30e86090c85 0x2536337866b1079 0x253e33986791079) (w 0x151a4a8c5b10bad 0x1fb24a9c1a10ac2 0x1f9a4aac7f70cea 0x3ca4abc7ed0cfa)) (q (w 0x2566145842b02ba 0x145c1d783890635 0x2566066895892b7 0x199418388610f01) (w 0x10ac0aa80f290c3 0x76c10e495d819e 0x17541ad857292bf 0x1cbc3c549618bae)))) (q (q (q (w 0x20e433a88548f17 0xd7c2ec494f929e 0x1a3c3ab496386b2 0x14c2c7852c92cb) (w 0x1f3425d883e92cf 0x7e4102858e92d3 0x1d0e3c1874292d7 0xafa3c1c3390765)) (q (w 0x644159496d83a2 0x64c15a42b3856e 0x8b418442b7831e 0x1d863b6876092df) (w 0xed44b8c38706ed 0x12402680b292e7 0x25de1c785b892eb 0x7144bcc5d90baa))) (q (q (w 0xe3c2b985d892f7 0x25f64b085b9062a 0x199c4bfc10302dd 0x260e0de825a9303) (w 0xed24c2c6d90609 0xa1c17a4987866e 0x262e3b386349313 0x1dac329868d0ef5)) (q (w 0x1dae08380088d1b 0x21123bdc3b70765 0x24b2422c6270c4a 0x26360b981710212) (w 0x6524c7c6210fd5 0x1b5c182499183ee 0xb2c0fc81e69327 0x265e3b8867e932b))))) (q (q (q (q (w 0x1ace0c680010d66 0x1d7a2fdc5fb0c65 0x744107475f8ef2 0x26662ee8628841f) (w 0xe24cdc42701e5 0x4bc0df899d86c2 0x18943fa499f8256 0xc1a4d1c7eb1343)) (q (w 0x235ec20d0d7a 0xd0a33fc6810cfe 0x1c085468186a2 0x240c3aa49a58006) (w 0x8429f81a6934f 0x26ae00f83b29353 0xec24d6c5f90bc9 0x7a2340c3b50d02))) (q (q (w 0x1de435f49af83ee 0x26bc10f46bf8d9a 0x227c15f46cd8442 0x26be1ee831a913f) (w 0x1b4a4d8c0d30011 0x1b2c3ba46938d26 0x1b4e04b81728d97 0x26ce02880530b25)) (q (w 0x26d6026804f0b25 0x16324dbc54d0c69 0x222437f49b98b4a 0x1a3e34786dc8dff) (w 0x872444c2391071 0x1a3c3ab49bb83ba 0x1d5e2d2865c8d1f 0x1fda4dec3630c95)))) (q (q (q (w 0x25400449bf931e 0x14402681709383 0x187c30e852a9387 0x1d1e3ac8746938b) (w 0xa3432e46cf8d9e 0x7f4100821c8eb3 0x7e40ff821c938f 0x272e0da821c9393)) (q (w 0x8840da801d034d 0x14411049cd843a 0xa3430b49cf8d9a 0x7442bf46178cba) (w 0x15fc36782be93a3 0x1d163bc87448d9f 0xeca4e9c28304e5 0x3f400449d587ba))) (q (q (w 0xd840e449d78202 0x276e34982ba93b3 0x1be23a5c74b0419 0x199c0b746f98ee2) (w 0x277e1ef851293bb 0x223633380971119 0x2f24f0c54b0c69 0x197c43349e386c2)) (q (w 0x8b43d248678cc6 0x81c11787e38fc6 0x1f8e3c987e293cb 0xc6a4f3c5970ca9) (w 0x1164229832d08ea 0x11ec196845693d3 0x27ae2cb85c6865b 0xc6a39dc76d0e75))))))) (q (q (q (q (q (q (w 0x64c131476d8846 0x175c0e0857293db 0x109418d49ef8ba6 0x11d423d831a93e3) (w 0x27d619b845893e7 0xc6a4fbc3df0bad 0xd4c18d49f9891a 0x27f64f9845093f7)) (q (w 0x9d24ffc5450c51 0x280e1658a018506 0x190c32482890c31 0x281e2338632940b) (w 0x97e130818f04bd 0x190c32381c50ae1 0x28260e0864884c3 0x15fa505c1df0441))) (q (q (w 0xea40b84a0d8e8e 0x8142db4a0f8a2e 0x21aa508c65d0b6f 0x26c1da486b87b6) (w 0x2856143830e9427 0x1b9250bc4e70fd1 0x265e1898001132e 0x196450cc28d0c35)) (q (w 0x28760de81949437 0x287e229841d0a29 0x5c2510c3eb0635 0xe3428a4a2380fa) (w 0xc6424d8a258a32 0x152c3224a27862a 0x5c406988a09453 0x28b61f6831a9457)))) (q (q (q (w 0x1452471c8e30319 0x1972517c51706b2 0x12ec32a4a31884a 0xbda519c65f0b2e) (w 0xc6a51ac659051a 0xd4c19f4035806a 0x135c18c84d8946f 0x13661e9850689af)) (q (w 0x41251cc72f0eb5 0x10a42f6410588f2 0x12c00c80089477 0x24a630e8928947b) (w 0x191a51fc4ef124d 0x145a520c643038a 0x21ec3194a4387ce 0x29162fc887b8cca))) (q (q (w 0x1e1243ec87d0a05 0x19942508a478e32 0x137c33784af1493 0x1894313852a9497) (w 0xd9c1b58996949b 0x29461028194949f 0x16e2529c6710609 0x10043f54a558726)) (q (w 0x9542ea4a5789e6 0xe8c4a084fe94b3 0x165c2bd4a5b8786 0x541ab803a94bb) (w 0x29862ae85d894bf 0x298e21d89010a0d 0x299620183fd132d 0xc6a533c61f0c89))))) (q (q (q (q (w 0x1762534c48f0912 0xc2431a82230a96 0x121c4fc4a6b8536 0x28861f28a2093f3) (w 0x17642e9820114a9 0x240ea819494ab 0x18d2536c1a30342 0x21c62a6847110e2)) (q (w 0x2f405c80110075 0x29c625784a494df 0xec24e5c9cb0441 0x140a539c0530096) (w 0x29de2518a7591b2 0xdbc34486d50df5 0x28e439646fb8002 0x15240dd81a48e5b))) (q (q (w 0x1f40b54a398a82 0x29ee2d4819494f3 0xc3a53ec3bd0a0d 0x1e2c3894a7f84a6) (w 0x1e14332478b8cca 0x2a0e0fe81e29503 0x21f2542c4c110f9 0x1de43c24a87895e)) (q (w 0xc4a3bbc6650eee 0x1b6432a46ef8dde 0x1e0443c84fe8db3 0x170c39c85308ef3) (w 0x1c4e39787128e73 0xb0c3c0c6930f19 0x7c22947858cca 0x6c1d74879889e)))) (q (q (q (w 0x7141874a898762 0x2a3612a85d91517 0x21e643c8341089d 0x2a3e1d78a890685) (w 0x13fa548c3c30b8d 0x23642824a9388b6 0x2a5e13f8604952b 0x24b2445c88b0cc9)) (q (w 0x1dc43724a998106 0x1b9629283130e66 0x10e2399c54d0a61 0x192254dc7290e1e) (w 0x2a762b28543036e 0x2a7e2e189a70c9d 0x15042a18021067d 0x150444185489543))) (q (q (w 0xb1616282729107 0x1972551c55d0c85 0xd942c74aa58c12 0x15c2554c1cb154f) (w 0xdc45474aab8382 0x2abe18d886b155b 0x194a558c1bb0ae1 0x240427f4ab38bee)) (q (w 0x1bb41894ab58876 0x16860f985a08ddb 0x156a55bc3e90bad 0x6b62988535035a) (w 0x6522adc7790cc9 0x250428247798ad2 0xff45274ab98746 0x141a55ec4031577)))))) (q (q (q (q (q (w 0x1cbc38f4abf9286 0x1e063c086648e3f 0x16342c5805506e9 0x1e063c082bc9583) (w 0x183c561c4c50cb9 0x2b1e1418194958b 0x1754564c24f0329 0x199452384a29597)) (q (w 0x145c2118518948f 0xe82567c667159b 0xc943ee4ad1864a 0x277e27689de95a7) (w 0x113a56ac0d50011 0x15742e94ad7866a 0x2b6e18e83a495b3 0x239a44cc1b91131))) (q (q (w 0xbfc3f148e789e2 0x284e27a8a128fc7 0x2a8a50dc4291435 0x13bc5124aa38c3e) (w 0x27d627889f495bb 0x288a196c4eb0659 0x23c5054adf89de 0x29c626f8a709417)) (q (w 0x8aa447c679111d 0xbe4181422b8ce6 0x239627688e495c3 0x5d2483c61d120d) (w 0x19e426c4ae389e6 0x2a7630f8a9c89b3 0x298a52dc67914b5 0x13bc5074a6389c2)))) (q (q (q (w 0x2a1e26f8a86941f 0x29da55ac4e11569 0x13b44ad4a7789be 0x2b96338886092b7) (w 0x2438c67510e1 0x1a2400046878d0e 0x634180008d13 0xc4a0c6c6b70319)) (q (w 0x1bdc1a743138dce 0xe1637e8384869f 0x1992341c78d0cc9 0x1cbc35546658f12) (w 0x1a6e371869a8d57 0x1bc2356c6e30d59 0x1dc435046b78ee2 0xc4e3b983128d43))) (q (q (w 0x1a1a000c7510001 0x1c8c37646878e46 0x1a9636a86a48dc7 0x1aea358c6d50d61) (w 0x1b5434446bb8daa 0x1b563388ae08d13 0x296a373c2fd12d9 0x1444b346ed89c6)) (q (w 0x1bde27589e88de3 0x2b4237ec66f150d 0x1c64380472386d2 0x1d4609c82bc8e5f) (w 0x171a3b8c8770dad 0x9540ca47739116 0x27ba3c6c24f0f13 0x107451d49678b62))))) (q (q (q (q (w 0x17bc20f85f493d3 0xebc02783769477 0x8042dc4a5b8766 0x2b0a543c5d30bb2) (w 0x182c55145b78b6e 0xc9c18f89969587 0x5c4022816095a3 0x1b641834ae18282)) (q (w 0x2b9e06b840c8db3 0x3c2574c0dd0819 0x58406680f18516 0x132c5214aeb82de) (w 0xb3c02681e695db 0x18d2577c1710596 0x17c2578c3090db6 0xc7c5324af387f6))) (q (q (w 0x2bde2b2819495eb 0x295257cc0050291 0x88c36c4a558aba 0x15742e985d90b2a) (w 0x1dce2cb87728db3 0x1d603a83290749 0x1282194c405149d 0x237425144058e5e)) (q (w 0x128c386843895f7 0x2bfe3ba865295fb 0x2c0615182a90329 0x2bee09c8afb0ca5) (w 0xc2a581c705074d 0xeca185c77f0dc2 0x13e02780030686 0x2c16547877f86ee)))) (q (q (q (w 0x194c3a885e10945 0x2c1e2f086528ea3 0x16ea584c5950b15 0x2c362c98b0b83fa) (w 0x1f40044b0f8b16 0x18ca589c0831623 0xc7c527468d8d1a 0x1d0258bc327162b)) (q (w 0x16945604b198dc6 0x167c371874c9637 0x1d363a387108b3f 0x29258ec08302e5) (w 0xa3c089830f0446 0x2bee25d8afa8227 0x293a58fc2df0329 0x238a590c31f01ee))) (q (q (w 0x1722591c59d0b36 0xa3c316830f0446 0xc3c0ff825c964b 0x1d9c5928634964f) (w 0x2c963b3862f0ea6 0x170a594c88b0b85 0xa1c0ca4b2b8b2e 0x28463088a10965b)) (q (w 0x1d42597c6110cb9 0x17223a8c4bb0272 0x14c2347c3090d1e 0x6c22c4b31864a) (w 0x2cd61c4858a9667 0xda45244b379582 0x2ce61e1855a9493 0x2cee279810308a5)))))))) (q (q (q (q (q (q (q (w 0x133e26784d10635 0x2cf609a806d02d9 0x1d3a464c8c9061d 0x108c518474f8d16) (w 0x193a59fc6171463 0x4fc0044b418b2e 0x113c06b840e9687 0xd6c2ea4b4588ae)) (q (w 0x9642ec4b478bae 0x2d2e293858a9693 0x2a5e3178a970c69 0x225a6c1b50329) (w 0x94c0ca4b4f81ae 0x6525a9c2e116a3 0xe0c2d04b5585d2 0x140a1c1c5c30b92))) (q (q (w 0x2d022d0c653116a 0xa140ca4b418bf2 0x2d661b283a296af 0x150a5adc28504e5) (w 0x140a5aec54906aa 0xedc2e94a9b9536 0x2d2c1c48ac096bf 0xd7c4524b618a4e)) (q (w 0x6dc0ca4b6386b2 0x2d9e36b830896cb 0x23325b4ca210a2d 0x840d24b6b8ee2) (w 0x2dbe192843696db 0x21a25b8c6230cd1 0x8dc18148698c46 0x180c3008b230532)))) (q (q (q (w 0x16ea5b9c6550ca6 0x2dd62c9858b03b2 0x256609889590265 0x13ac5b484750a29) (w 0xc5c1a88b4496ef 0x189c1988b4496f3 0x157c5434331862e 0x2d8c4694a87862a)) (q (w 0x4cc06680f2968b 0xb6c0ca40f38262 0xc3a5bec2d716f7 0xe4c5854b7f84b2) (w 0x299a585c58b0b26 0xc14329828f0bee 0x1cc439386e11206 0x1b6636c83b70a0a))) (q (q (w 0x1b625c0c10908ad 0x1a4443646d98aba 0x156658c85588d23 0x130428288b50ca9) (w 0x2e0e03681709633 0x15025c2c5b10cb9 0x191a5b6c54316da 0x21f41478b8788b6)) (q (w 0x187c3344b89860a 0x2e3654e8b6c9717 0xc6a5c7c5a70b15 0x11dc18d4b918ace) (w 0xd4c5504b938902 0x122c18d4b958a82 0xaac1874b978926 0x2a8c2148a049733))))) (q (q (q (q (w 0x21725cdc55d0c3e 0x281242ec423071a 0x174a5cec3170ace 0xab40ca4b9f8b4e) (w 0x2e8e15586489743 0x28125c6c55d1719 0x178a5d2c31706b6 0x15025d3c7870ec2)) (q (w 0xa3430c4ba98a96 0x2eb60de86489757 0x2ebe2d285690baa 0x22925d8c51d1581) (w 0xbac0ca4bb39442 0xca61ff8328976b 0x2e7a1ffc40116dd 0x1e2c1ff4b6f9442))) (q (q (w 0x2e7e1db85d68f17 0x2a1a4c2c9850ca5 0xb8c58f4a8786b2 0x1d264678748963f) (w 0x17c2595c3c31655 0x2ca5dbc60d04de 0x2ba42f7406180c2 0x2ec42984ae98bda)) (q (w 0x2ee604581709763 0x2a3a5ddc5a70635 0xcaa5dec3af06a6 0x1a2437d86f50622) (w 0x128c00780410186 0xc4621c84370942 0x7040ff828d0329 0x1bee30a86468deb)))) (q (q (q (w 0x178c2f3827b0c0d 0x178e308831a84f7 0xc6a2f3ca110635 0x237c0b84607965e) (w 0x2cbe08080089423 0x171a5dfc1bf0071 0x3c1954bc18e5a 0x185a195c439086e)) (q (w 0xc425e1c31b0b56 0x1341d843118802 0x2d8c5188494978b 0xdc45c74bc78b4a) (w 0x2f262fc8652971f 0x2d4a189c3130de5 0x2352379c30f049a 0xc5c26a4b5385ca))) (q (q (w 0x8cc11b868a89ab 0x8de13c88948467 0x12925e5c3890ed9 0x17b25e6c86d0e3e) (w 0xe2c2e94bcf8c16 0x2f461eb855d11ce 0x26ba5e9c371075d 0x102c22949af87ae)) (q (w 0x2ab618a8aac8817 0xc6a5eac0d51139 0x2f5e2d28b631462 0x12525ecc1bd0bb1) (w 0x5c25edc3150632 0x175a5eec3b500a6 0x29625efc24f040a 0x9c41654be18ac2)))))) (q (q (q (q (q (w 0x1c2c38b831097c7 0x2e32188c5030e4a 0x2acc2f84b8d8cce 0x178e2f1864697cb) (w 0x141a5f3c6e30ec5 0x141a5f4c5c30e5a 0x15745b64beb88c6 0x106c2074bed8c3e)) (q (w 0x2fc6144819497df 0x185e18c85b10c2d 0x187c2b282ad0c91 0x9ee5f3827a97e7) (w 0x652396c72d0b91 0x100421c4bf585c6 0x2fe6200843697ef 0xafa5fdc3010c69))) (q (q (w 0x23ac5e146d18da2 0xd4c5b18a5a9787 0x21743214bfd862a 0x12344754bff8cba) (w 0x1c8a600c5190a2e 0xafa202c369080a 0xe4c2e94c038d26 0xf544fc4c058636)) (q (w 0x30261548648980f 0x16c432e863f0ba5 0x191c2148baa8c7f 0x303616681949817) (w 0x1914607c4250c31 0xf4c5e084d89823 0x94c12681949783 0x30561b28ad29827)))) (q (q (q (w 0x305e260817f0b41 0x1a324d8ca731361 0x5ca60cc6610bf2 0x18045914c1b8116) (w 0x4e42514c1d8c06 0x30862a585c8983f 0x2d3a611c2cf1601 0x17b43fa4b4f803a)) (q (w 0x309e10f87da984b 0x1f0a5a6c2831699 0x12c43fc8c2985ba 0x3044514c2b895e) (w 0x7c408a841704fa 0x5440a784a3035e 0x1ab438b8305119a 0x45639887250dc2))) (q (q (w 0x7c41c084170d71 0x7c60a8814f035e 0x1fd213ec04b1685 0xa6c3fb43818be2) (w 0x1ae608187ae882f 0xb2a451c17f0f85 0x11c435c4b4383ba 0x1ae627b87f711fe)) (q (w 0x1b52616c5270b25 0x106c44346d58ee2 0x30be4fa833708ae 0x30c62a985551645) (w 0x1faa619c1e10595 0x3f408387af08ca 0x1e5412587f2986b 0xb540ca4c378786))))) (q (q (q (q (w 0x227c4664c3985b2 0x132c263831a913f 0x30ee1488304919b 0xb2a4a8c3e912a1) (w 0x27245634c3d8506 0x87411081b50596 0x31061e28794987f 0x2ea2621c4b114ed)) (q (w 0x106c2f64ba98a3a 0x84c2c74c45884a 0x31264e58194988f 0x872625c085043d) (w 0x149c6224c4d8496 0x14e42e8821e989f 0x314e11f821c98a3 0x10324e3c9c70ba9))) (q (q (w 0x69c1104c558836 0x31660ef8c579396 0x313a62dcc450fe9 0x6840ca4c4f8c46) (w 0x317e25d87c298bb 0x19a2630c4f10cd1 0x2dbc4fc4445888a 0x92c10f4c63890e)) (q (w 0x319e0d0854298cb 0x5c2634c38706e9 0xeca635c4ef0286 0x2b9a636c6670136) (w 0x17dc3b74ae78836 0x18a419285f30876 0x18a23b7c7ef0a52 0x262a637c5290be6)))) (q (q (q (w 0x151421c854b0e16 0x188c3fa852d0802 0x9bc122819498e3 0x199c4b98c6c98e7) (w 0xffc3a6858092e7 0x187c3fa87ef0a3e 0x1d361b4845b0c3a 0x1dba636c66702e1)) (q (w 0x1d343fb829b18e2 0x7743f889730fd2 0x1ebc11081cb0592 0x24080801d003e) (w 0x116c636814701a6 0x21bc44886630cc2 0x1dbe57380f50fd6 0x286c24c8a2f0935))) (q (q (w 0xa6c6388c6f084a 0x7743f8874d0fee 0x1ebc16581cb042e 0x58c51b892b01aa) (w 0x231c04780951186 0x3d4573876f0136 0x198c330866708b6 0x21bc17d82f91122)) (q (w 0x5140b744998fd6 0x224433380951186 0x5cc24c886f05f6 0xdd224cc4990cce) (w 0x1d362c9858d0716 0x5ca3b7c92d02dd 0x31be22389738cce 0x1dba638c9410745))))))) (q (q (q (q (q (q (w 0x111c3338c6f012a 0x111e24c889110de 0x145a24ccbe7152d 0xa9c187476f87c2) (w 0x27ea5f3c253152f 0x199c1d883b30712 0x187c31388fe93f7 0x2e40df8a5e98df)) (q (w 0x11944df4a5f816a 0x153457849bf88e2 0x11340854af1845e 0xd942524c75803e) (w 0x1c9438b8c75076a 0x34c09a84af0a06 0x19bc333817302e2 0x6ec0d34c7589be))) (q (q (w 0x2d2c2938b0c98ef 0x31e60d0821a961b 0x175a63dc2cf1819 0xe4c4f74c7d83fe) (w 0x231c0448c4098ff 0x22c3f44c418fb6 0x32061e983c30f2a 0x320e0b0820300d1)) (q (w 0x1b9a642cb710fe9 0x295424d4c878272 0x1e5252ac423150e 0x224543c7f3078e) (w 0x1fbc28c851714aa 0xe8c3f58325076e 0x139c08380fd074e 0x5c46388c306d2)))) (q (q (q (w 0x13bc3f887db00da 0x3226637866894ab 0x1b2e37386cb13cd 0x21e19b80870765) (w 0x14261e9850913cd 0x113e2278b4f08ad 0x2d3e0c7823f12c1 0x1d2a645c6c50419)) (q (w 0xfd23a5c9eb03a2 0xa0c17b4c8d870e 0x115a648c1ff191f 0x63c0f44c9397de) (w 0x32563668c57034e 0x2d6e2fa8b5b0bd9 0x325662b80511929 0x284c4b8c9710765))) (q (q (w 0xecc4538456992f 0x229e19b89f51426 0x6324fac3530681 0x76c5014a13846a) (w 0x26c08488a69933 0x2f760488bdc914f 0x219a64dc10902e5 0xf8c3cf48678306)) (q (w 0x3276117822d1072 0x327e16582cd04e9 0x2a0e2c98a830b15 0x151a650c10702dd) (w 0xcd42a44ca386be 0x28e619a8a38994b 0x329e0cd81990d65 0x163a654c1d10fe1))))) (q (q (q (q (w 0x32b61b28cab8b2a 0x82a2f2c75f0bc9 0x19645d5420b8d8a 0x114c00d89f48ebf) (w 0x8142dd49f588b2 0x6400d8548995f 0xcbe19789d49963 0x21aa4eac55d0a85)) (q (w 0x33c0b74cb3898e 0x32de5e58516996b 0x2eea65cc4dd0cd1 0xd541a14bbb92c6) (w 0x32f61a983429977 0x16602c805b0d65 0x16e09b80df029d 0x164209bc5670ba5))) (q (q (w 0x19741c48283058a 0x2e4c57442c58b56 0x17bc2f680dd058a 0xb1630e8c450c12) (w 0x290444e828116f5 0x17b406e82c50c8e 0xb1630e86090bde 0x16462c6838b0b25)) (q (w 0x10fe334843f15d1 0x1f9a65fc3c70b91 0xf0c5f44cc190de 0x50c0b74be98cf2) (w 0x311421f85ec9987 0x6f4322443f8c3a 0x331e2d4858c998b 0x6540ec82050b19)))) (q (q (q (w 0x191c44e8a410502 0x17b421f85ef01ba 0x8bc3f941d98c3a 0x332633685c2887f) (w 0xe9a665c3c30745 0x33364128843064a 0x32be2c88caf0b19 0x12924edc9db0d05)) (q (w 0x198c33084b1152a 0x5c408088c2952b 0x5ca667c20702de 0x1f6a668c101012a) (w 0x1fca669c91b05fa 0xedc1e38cd58bae 0x129439783a299af 0x25ac3f8472f8cc6))) (q (q (w 0x1cbc1b2836919b3 0x874036820519ae 0x1e5425d813903f2 0x246c3e187f9118e) (w 0x22410382e505c6 0x334e66981f9043a 0x28f610e8a3d0435 0x23b256dc93f15b5)) (q (w 0x13d43694cd399a6 0x334e1868cd28da7 0xe8a66dc41d081d 0xf1c1b489eb0dfe) (w 0x12ec18589e699bb 0x74c0ca430b82fa 0x338611f8a3c99bf 0x3376331866119b9)))))) (q (q (q (q (q (w 0x2a52671ccd30fcd 0x2702672c369078a 0x7544e04ce7811e 0x270611f821b043e) (w 0x2ae2674c1f90595 0x198c33083c506d2 0x33ae5ae833e9573 0x202a676c5270a85)) (q (w 0x13cc27a880d064a 0x33c60db821a99df 0x2ae44994cf3837a 0x33de2588cf580da) (w 0x337267cc41d0819 0x16cc5a74cfb8472 0x75c2d6858c969f 0x1e540c48ab88b5b))) (q (q (w 0x77403680890fe2 0x6f40db821b043e 0x1fa417c87e510de 0x2d6267ecce309ea) (w 0x1fc43928935127e 0x1e540c48cf50a0a 0x1b40448c41040a 0x198467e81951392)) (q (w 0x21bc17d8cd30cc6 0x1f9414384f50fd2 0x1f946158ce305f2 0x2d660b78ce305f2) (w 0x1fb4669c4ef02dd 0x272450e4b5996b2 0x240ed821d050e 0x3f443787e51186)))) (q (q (q (w 0xbec17c8b590202 0x2a9c3f84a1d99c6 0x1e541e38ce5152a 0x3384100823d0fe6) (w 0x4d451e8287032a 0x13d43f4814510de 0x1f0c2588cfd0302 0x287417c87e50286)) (q (w 0x2d6627787ed19c6 0xa9425288ff14e9 0x74c3f8819506d2 0x60467e8b5903ba) (w 0x13d43f687e90962 0x198c33084f309de 0x50c3e1886f026a 0x338c50e82f90fca))) (q (q (w 0x6f40db821894eb 0x24b453a8cd08433 0x338c17c886f0fca 0xf4c412486f943a) (w 0x12c43ec4a75878a 0x15443724b59895e 0x14cc29a840107fa 0x1c0c38c873b0946)) (q (w 0x1cbc1d283670e02 0x2582372c3250cc6 0x19846214ce18b52 0x1f5c23887ac99c7) (w 0x21c61e3887099fb 0x16267fca210bb1 0xf1455f40298052 0x19a255fc6630cc2))))) (q (q (q (q (w 0x340e3108d0189e6 0x19a2682c8910fcd 0x2ae43ca4d078c42 0x34263f887e90fda) (w 0x342e40084b10f89 0x69a686c4b10f85 0x14410c82211172 0x5c408381090012)) (q (w 0xbf43ed84f302e6 0x162c2d589fc9a1f 0xe8c1d28365063a 0xe0c25149fd8cc6) (w 0x18c423584730bc2 0x21943a98b250582 0x1c0c49f86930e32 0x1fb44fe87090e02))) (q (q (w 0x198c330854d10e2 0x268c52685770c9a 0x19a431387ef0862 0xe0e2d285d48583) (w 0xe0c3f983c70581 0x33c468281cb03d2 0xad412081c505ea 0x36c3e18177050e)) (q (w 0x1e540b7813504fa 0x22404788c7020e 0x343c03680951186 0xadc68284f3051e) (w 0x340c3fb886f0f5e 0x69a13ec2fd0fb6 0x87410d8095036e 0x11ae3718a128583)))) (q (q (q (w 0x178634587370a45 0xe8a318c3690741 0x1444e6470986d2 0x5c408381090012) (w 0x19a2438c4f302e6 0xa1c15a49fd8c4a 0x4fc6504a13838a 0x86402881e899e3)) (q (w 0x9f43f2421982e2 0x13cc0a28ca084fb 0x21bc68182b29943 0x34460db821e9a1f) (w 0x652689c23d0329 0x1d242c04d1585b2 0x198425883690a06 0x33ec3f947498cc6))) (q (q (w 0x1fb42608d0899f7 0x1c7268bc7c30ff2 0x12bc3fc4b039606 0x13cc673898c9a33) (w 0x101c18d498d9942 0x27f627989fc880f 0x1ea268dc9a30cd1 0x1e9a68ec827078a)) (q (w 0x343a3d3c7ab0bf2 0x338a687c27d05a6 0x1ebc3e189bf02ee 0x336c28a87ed0f2a) (w 0x189409a83fb0882 0x306625d8c188883 0x1f0c3fb87f91346 0x19a4220845108b6))))))))) (q (q (q (q (q (q (q (q (w 0x5bc041801b0286 0x21bc147810902e6 0x328468184f30862 0xb2a220cd0f04fa) (w 0x343e312828704ea 0x347e28a8a2509b5 0x5c40268d0f0cd1 0x1104004814709e6)) (q (w 0x1fd2220c27d1942 0x1f0c3fb87f91832 0x2bf63318afc9833 0x1004687c5f30fe9) (w 0x1dc47d4d2187f6 0x23ee3318325078e 0x1fba691c61d0cd1 0x24fc1a74d25864a))) (q (q (w 0xf040158551074a 0x2c0c25243c18cc6 0x3dc57e4b038cc6 0xdac1b38a4f14ca) (w 0x1fa419283c11606 0x119c005806d012e 0xc941b288f69607 0x1c2c38b843b094a)) (q (w 0x100c02c81510d52 0x5cc07a801f15fa 0x2c33181771606 0xe4403548f788ce) (w 0x20c581c0b30176 0x188c3f788f70f2a 0x306430186010cd2 0x12ec3fb84670d1a)))) (q (q (q (w 0x1fe458081a90386 0xc3416982cf18f6 0x51c49681430f86 0xa3c6608661026a) (w 0x21bc3d784410fd6 0x349e1918c1c91ef 0x1c2c481843b0caa 0x153431a87670ed2)) (q (w 0x16143f78a590fe6 0x2f8c57785f316e2 0x12ec60c868d0bee 0x3d414786630cc2) (w 0xb443e189a515aa 0x7140d482d30ff2 0x5c08580d718f6 0x2c043fb846702e2))) (q (q (w 0x330447b816f059e 0x11043f5886f0f5e 0x23de52c87f28ed3 0x195431a85951862) (w 0x1c9c394890310ca 0x180c300817b0a06 0x714168868d0f86 0x198c33082b50fee)) (q (w 0x1fb4232828f1982 0x21bc3d7876909de 0x3302346c4410fd6 0x1a343fc4a599846) (w 0xa1c52c82d31856 0x1da427787ed1982 0x198c3308a9a8d1b 0x195469386528ed3))))) (q (q (q (q (w 0x1d5438589030876 0x198c33085c9164a 0xc5c68f4a598a9a 0xf4c5478bbd0fda) (w 0x1fdc2338a59076e 0x2a6e5b8861d0fde 0x2dd42c5838f1559 0x1c2c5fb4b758a56)) (q (w 0x1fdc5e484670eea 0x2a6c3fa8b751716 0x6a412a84bb0fe6 0x31ec3e187af0f2a) (w 0x1fe411186630cc2 0x1fac045866905a6 0x3f40b480f51942 0x2a6e660868d061e))) (q (q (w 0x2725bacc7b1981 0x330416882531536 0x2bbc1878b750012 0x2b540b4868d1982) (w 0x2741298b749537 0x30660b784f5061e 0x2a6e3468cc11536 0xdac693c32715e9)) (q (w 0x1bb455f876906fa 0x30d40bd80771782 0x1f0c3d787950fd2 0x94c5ac87f30fb6) (w 0xb4c5ba87ed04aa 0x3d407e822305a2 0x5ac18784ef09ea 0x3304331866102e2)))) (q (q (q (w 0x34a665087eb0d1a 0x1da42fb85891a41 0x30d460b82cb15de 0x1fac66086630cc2) (w 0x34a40b480f51942 0x3f43d781770976 0xe2421184da8b13 0x1e52507ca0f0a32)) (q (w 0x283c3f687c30b12 0x1fe4129809d0752 0x2b5469481691536 0x330416982d10012) (w 0x1a34660830f16ea 0x33040048d291832 0x250c49e45898d1a 0x1fa4640832502fe))) (q (q (w 0x151c3f787c30f2a 0x2d6412a81c10fe6 0x1fac16882d316ea 0x13bc279830f0fda) (w 0x6c04180190cce 0x5ac0b786d300da 0x1a3466086630cc2 0x1ebc23288fa9287)) (q (w 0x151c3f787950fd2 0x94c0e087f30fb6 0xc3c3f68b7504aa 0x5c433384ef09ea) (w 0x5c00e81010fd6 0x250c07a8109003e 0xe924a1c68d1982 0x24fc13a85271a4a)))))) (q (q (q (q (q (w 0x78439282cb195e 0x5fc1e987f1127a 0x1e543f4807719ba 0x1f6c3f58b590f86) (w 0x13bc27984f50fda 0xb4400386630cc2 0x1fcc66082cd05a6 0x24f62ee8d1a83c3)) (q (w 0x10b428a864b11fd 0x116c079813312b2 0x24f421888fb0216 0xb2c13a8b710fde) (w 0x1c3ed87950fd2 0x7040df82d101ea 0x5c4048804d0fe6 0x2dd412a825303c2))) (q (q (w 0x88c16682d30ff2 0x1624660868d061e 0x9540f048fb9286 0xc3c1118b750ff2) (w 0x23ec0b78a7905a6 0x1a3466089430b12 0x5fc1e9894483c3 0x1f0c3ca87e900ee)) (q (w 0x1f6c0118b59063a 0x13d40b381650fda 0x1fcc331866109de 0x268c5b889f48b13) (w 0xca453287f50fd6 0x1fa41b3836b07f6 0x259465585c691f7 0x198447d84a30e3a)))) (q (q (q (w 0x88c66e87f10cc6 0x1cbc1b28cc1061e 0x1fa43f98795078e 0x151a47dc17300da) (w 0xc843f587ef0c4e 0x32ac32a493d863e 0x24f41d287011206 0x1fc4397836511f6)) (q (w 0x1fa425d8cdd078e 0x198c33087c30f2a 0x1fcc660830f0446 0x172247dc17300da) (w 0x24fc3ad83a50692 0xac05286970d32 0xae1e386630cc2 0x5cc369801b11f5))) (q (q (w 0x1e521a4c7f90016 0x293c02d869982ee 0x2bf4390845f0d5a 0xdac1b38a650946) (w 0x1f0c3d784bb0e5e 0x3d43fc800b0cc6 0xd2408487eb0202 0x95412981c10b12)) (q (w 0x2dd418781b5037e 0x50c66082d3058e 0x514004868d026a 0x1e5202dc1e1028e) (w 0x16c3ed875b80ee 0x33045ba830f04a6 0x9543f983c70d1a 0x1a3418782530f2a))))) (q (q (q (q (w 0xaa02dccc116ea 0x1dc3e187af02ee 0x1fcc111805b0fb6 0x7042c483490202) (w 0xb1c0da81bf04aa 0x2409a814305a6 0x1e540f08147028a 0x2dd4346830f04a6)) (q (w 0x29643f7402b9982 0x19a430e86230fee 0x88c57e84010fea 0x1fac3e184bb0fe6) (w 0x7041a480f50212 0x162409a82c70352 0x240da81bf04a6 0x2dd412a8147028a))) (q (q (w 0x1a3418787f90286 0x16e0f08cc105a6 0x347c28a84290c95 0x119423387ed0fee) (w 0x1dec02d48fb88b6 0xac3f4801f02c6 0xd2408487eb11f6 0x162409a82c70382)) (q (w 0x240da81bf04a6 0x7840a18147028a 0x2dd4346830f04aa 0x4043d78cc105a6) (w 0x94c0e085890692 0xc3c0da81bf04aa 0x240a181350d1a 0x33041698147028a)))) (q (q (q (w 0xae5ba81e1058e 0xbc098899b0255 0x2f6c097405b8202 0x4ac145819483c3) (w 0xb1c1108013033e 0x4040b5886f1392 0x2a521a4c02b012a 0x16261b48ce5186e)) (q (w 0x1fb21a4c3490f5d 0x1e5451f817d19ee 0x243c3f380891186 0xac103892d143a) (w 0x22cc10e468d8572 0x24b4015816b01fa 0x4bc63c899c8ef7 0x1d34068852b0256))) (q (q (w 0x1fc40ee82cb17c6 0x230c04d868d01fa 0x28743bd808f0112 0x1a360158207125a) (w 0x6543bdc1bf0255 0x7fc165828301a2 0x81c10988c301fa 0x23ee4968a1d0056)) (q (w 0x76c1108b4d0595 0x5ac07e89c90012 0x24b43d7868d11f6 0xd261a4802b0f86) (w 0xac0a381db187d 0x51407e816a8d1b 0xb2c068899e91f7 0x5fc55c490f8426))))))) (q (q (q (q (q (q (w 0x279c34a83a2927b 0xc9455f4695878e 0x1e543f587ef0312 0x6e40e385470fce) (w 0xc3c01c87ed1266 0x243c1b0845b146e 0x39c333812b025e 0x328449380fd147e)) (q (w 0x50c03687af10de 0x26c04480950692 0x243e0158ce70056 0x23ec0b5868d165d) (w 0xd243d7890f0286 0x20540c285088693 0x65412182450f32 0xae437582d5095e))) (q (q (w 0x1da2284c80d08ca 0x3494531468d94ae 0x7043ca8a750a8e 0xb540ca8243048a) (w 0x61c3f587e908ca 0x8840ee87f10a12 0x272400f801d043e 0x199c27a80f50216)) (q (w 0x31ac0b8816b0fda 0xac330898d19ce 0xb440a18349021a 0x1bae0ee874c8a13) (w 0x87a487cce70055 0xb34085801d1232 0x243c0b8816b09e6 0x243e1a4810d0056)))) (q (q (q (w 0x1fbc3f587230fd1 0x14142a38725127e 0x19841318a750382 0x27c27a86670cc6) (w 0x250e27787ed030a 0x14744a2c5f50fe9 0x1da43a483fb14ae 0x199c3f587e908ca)) (q (w 0x1d2627787ed09ea 0x1fac3fa84650d19 0x1d22346c4ef0fda 0x1da60ca868d04de) (w 0x250c3468c730e91 0x13bc3f681850962 0x7743f881cb043e 0x1da24a1cce70442))) (q (q (w 0x5ec3ca84b10486 0x7743f887c31286 0x7410f82210396 0x42c4e487ed003e) (w 0x5c40b584ef01ea 0xac487898d19ce 0x1da62848349021a 0x149c0cb85350fdd)) (q (w 0x7742c982210a3a 0xda452787f1063e 0x1c5c42f84a506ca 0x100c1fe87250fea) (w 0x12c453b850314ae 0x13d43f687e908ca 0x5e4331866109de 0x119c5fb45938fce))))) (q (q (q (q (w 0x187c31187f70fea 0x1c1438787230fde 0x146438e871b076e 0x16241b487ed094a) (w 0x325c10f84470fd2 0x5e40a386630cd2 0x1fc400f80f50fce 0x164c0b9801d0dd2)) (q (w 0x4d44c687eb0016 0x1626015892d0692 0x1fb428a84470cd1 0x164c2c484a90962) (w 0x24b43f387eb0016 0xac4c681350692 0x14240158ce70f86 0x243451e44478ed2))) (q (q (w 0x17dc5794509858e 0x1da4284802a8b13 0x14b44ff4447888e 0xb345b2830e8a13) (w 0x5ec25887488b27 0x1f0c27787ed0fe2 0x72c07a8ca10692 0x5ac06a82cb03ba)) (q (w 0xac223814502e2 0x141445a8be48e37 0x198453a81850d1a 0x1fb427a86670cc6) (w 0x684294471d89de 0x1a3412285f5043e 0x77433381850e3a 0x1c7627787ed0596)))) (q (q (q (w 0x203467784651569 0xedc2fa868d030e 0x68405d87ef0a52 0x1e54121821f0372) (w 0x6543fc84af0e3a 0xb4416e82d50fda 0x272416581dd0e36 0x13bc07a80d701aa)) (q (w 0x19840b8816b0cce 0x32840a283490056 0x30ac684468d888e 0x1e5427787ed030a) (w 0x1fb41c885168e37 0x12a425781611906 0xacc0e4471d800e 0x1464246835f06c2))) (q (q (w 0x145c26384cb0636 0x10042024749821a 0x33ec331880d102e 0xacc30e861f0fde) (w 0x19a41ae835b0392 0x131c265831b1442 0x320a0e4c3b7021a 0x1d240e481610722)) (q (w 0x61467a41c98f2a 0x1c740e487ed080b 0x1fc438d816f019a 0x7741098217032a) (w 0xd2416582d905aa 0x111c6508145000e 0x1e54499809b00da 0x726015868d0112)))))) (q (q (q (q (q (w 0x7260e482dd0ff1 0x197451886390935 0x1d142bf85950c73 0x19a41db83a30e02) (w 0x13bc28b8515145e 0x198c25883690fda 0x18e238ec4a90f86 0x1fd231cc515145e)) (q (w 0xd6c2a287ef0a3e 0x28d447585f306a2 0x16042ca851d0c72 0xe8c38087450afe) (w 0x19a41b48663076e 0x23ac1af89d88be7 0x300428b85190566 0x13bc0b780d70be6))) (q (q (w 0x1fc438e893d0fda 0x7741098217032a 0xb2c16d82d70396 0x32840a28349021a) (w 0x1e54499806d088e 0x1f0c015868d0112 0xc5c26d42b38392 0x177c68745f3862a)) (q (w 0x12842c086530a3a 0x198438c87451206 0x1c0452a471d8cc6 0x12ec49e87ed0e3a) (w 0x5bc14680d706d2 0x74c3f8871b05ee 0x81c16581cb03ba 0x1b422381450692)))) (q (q (q (w 0x2243ca89330136 0x7243e1802b0d1a 0x24d20e4c2b30ff2 0xe8c1b286550b2a) (w 0x1c94393893f1206 0x12bc20285050fe2 0x1b433186610ff2 0x1e540c28933078a)) (q (w 0x2b6c39242b38112 0x12c40e085050a8e 0x6543e181a118f2 0x1d3429582db05ba) (w 0x1c331866103ba 0x33d42588c28880b 0x61415984050fe2 0x199c27787ed078a))) (q (q (w 0x9b406a827102de 0xd2449987950392 0x2240368447028a 0x726015868d0136) (w 0x1a52136cb5912d1 0x20e43cf883f06d2 0xace03687df106e 0x101627b81851a2d)) (q (w 0x1bb40e289790f49 0x1e741b4819508ca 0x101620287a30f36 0x2b3a34ac5f3145d) (w 0x175434a831b07ee 0x13bc3348a270b72 0x16e44bc82b28b73 0x10140ca81c50552))))) (q (q (q (q (w 0x43410386630cc2 0x2240368ca10692 0xb3416882cf05a6 0xc3c223809b03ba) (w 0xac34682130392 0x71415485b88567 0xc3c159826d032a 0xd2408681dd0426)) (q (w 0xb4c04d80891942 0x1a3416682d1059e 0xace0e4802b088e 0xac16785930435) (w 0xae448582b30392 0xae0e4802b040e 0xc3a0e4c1dd19e5 0x9c43fa42b38552))) (q (q (w 0x101627586688693 0x223c3008c310e59 0x5dc1e98c171782 0x164e31187f4888f) (w 0x16e665881a3043d 0x28b2346c19f1895 0x172c1f946ed87ce 0x87a38dc38f06b6)) (q (w 0x65238ec017003a 0x8fc0ca472d83fa 0x75c6634749848a 0x191c1af8ab08ed3) (w 0xc641fa47df8c8a 0x242e0de85d490bf 0x7a2487c3c30a09 0x33cc499c21f009a)))) (q (q (q (w 0x24f60de81b7031e 0xe824a1c0330259 0x1d5a47cc43711f2 0x15742ea4969851a) (w 0x266e1db8690931b 0x1972289ca210a25 0xda4252499f8b96 0x27d61f7831a93b3)) (q (w 0x27fe33685971651 0x21a2507c1d10af9 0x150a50ec35f06a6 0x6d45b64a2d8aca) (w 0x17bc06e8272946b 0x149c1624a558bda 0xbc40c982f2858b 0xc3c2ae82b685e3))) (q (q (w 0x19d442d42f38baa 0x14624a6c94d107e 0x4e45e64a598cce 0x21bc0974a6385fa) (w 0xfdc170869494ef 0x9240ff8b1f032a 0xc3c04d80890482 0x1fb456e8a5910e2)) (q (w 0x1fac4df862704fa 0x199c22d87af0fce 0x1fdc23387ae94f3 0xbe415c8a79152b) (w 0x52253cc2fd0fb6 0x87c54dc241163e 0x26940698009003a 0x188433388a102e2)))))))) (q (q (q (q (q (q (q (w 0x3d4200843c9563 0x1b41d287030e1e 0x198c1db82fd118e 0x1f0c2008c1e9573) (w 0x1c6455c89dd027e 0x231c19283a50e02 0x12a4558806d19ce 0x1fb452c8515076e)) (q (w 0x1f9c3d789bf0fea 0x187c30e898f0fde 0x116c33387db14f2 0xbf417c86630572) (w 0x277627786688e03 0x191c32486f5061d 0x1fb423287eb04fa 0xbe43f3845b13ba))) (q (q (w 0x41c49d46f58572 0x1bdc56b817118ae 0xfdc20e88a70136 0x65417085f30636) (w 0x9240ff8247163e 0x146428a830f0482 0x1fb413e84f315ba 0x1fdc54a84710fd6)) (q (w 0x1f9c3ed87af0dea 0xbf417c82b908b6 0x119c3dc427d8e02 0x119441e46f588c6) (w 0x1eda37ac6f50f7e 0xfda380c82b08e2 0x20c23dbc3170632 0x2142380c6f50e02)))) (q (q (q (w 0x119440e47bf86d2 0x13410d48318f6a 0x29dc32386b8914f 0x1fb40ca828b051a) (w 0xc3c11d824108b6 0x26f401c493b90de 0xa3453b81330d72 0x116c3f681950516)) (q (w 0x24ec3338cd110de 0xc3c120823b048e 0xbf415c87db1a0a 0xe249dc27d10de) (w 0x2564120824706ba 0x341428c8515061e 0x26f6277886f19a2 0xae422d893b0fb6))) (q (q (w 0x171a13ec27d05fa 0x229c10f493b9862 0xc5453488d2914f 0x19142128bba94ef) (w 0x87a53cc64912f2 0x25e2558c1c10376 0x19243804ab98ad2 0x31742944abf88b6)) (q (w 0x156618f855895b7 0x2bbe3f584f3117d 0x1fcc579c3c30fd1 0x2ca60e5858e95fb) (w 0x2cbe28b847510d5 0x9725a6c9f30a31 0x172212eca210dda 0x3ac099493b9276))))) (q (q (q (q (w 0x21a643487f496cb 0x1fa2468c18111a1 0xb7c48c4b6d8eb6 0xbf43ed821f16e3) (w 0x125a5bac2b91a0a 0x2b9a5ddc3150632 0x10a43af4ae78886 0x2f3606d8cda8ebf)) (q (w 0x2b5a49cc61d1271 0x13cc45d4ad789e2 0x2ee627a8bb89177 0x21a4f5c66d13d5) (w 0xf7409b408789e2 0x2f263358bc8826f 0x2fda4f3c66d13cd 0x40458e4be589ca))) (q (q (w 0x1c8e273872297ef 0xffa5bcc35916f1 0xd645fe43ff89ce 0x306617c8c3a97fb) (w 0x2fa25eec4f517b9 0x19e44874be989c6 0x2cae33c8b2a921f 0x227a3c5c4e70f15)) (q (w 0x19b4365489f85f2 0x27ee21189fa8d97 0x16a614c18f19c1 0x63c55c405b8322) (w 0x156619285589573 0x2912439c67310e5 0x13b45574a458cd6 0x2a7e3368a9e955f)))) (q (q (q (w 0x261259cc6791671 0x19e45e049858ce2 0x305e3378c169783 0x325a35ec2fb0d79) (w 0xbe45b54c3589ea 0x30de17c89da96d7 0x23e2185c67b0615 0xc841e048f989d2)) (q (w 0xf0617d8af08643 0x2c92088c1110225 0x19dc53541138ce6 0xbe617c86d894d7) (w 0xc4208ac27d0229 0x189c56b431189be 0x2b5e3138ca48db3 0x332a578c4e517f1))) (q (q (w 0x138c4874b2589c6 0x2d063398b40921f 0x27ea44fc671113d 0x1c64c49fb90ba) (w 0x28e63138a3897f3 0x2ce202dc00500b5 0x139c5244b3989c6 0x2c663378b189493)) (q (w 0x2daa61ac09b1869 0x13c46174c3b8ce2 0x30de3388c36985f 0xc2a438c62710e1) (w 0x11cc190430b8472 0xf0633d83c08643 0xbe2239c66d0e95 0x4e408a42f98cfa)))))) (q (q (q (q (q (w 0xf1403b83a4822b 0xdda270c4e1064a 0x186c2f7474b80a6 0x5c5994c3f9476) (w 0x31762fd8a4e9667 0x2fc463827d0cc2 0x31ce17e87db19ce 0x8542e38cab0a11)) (q (w 0xa3c18782230426 0x1fdc089854b18e6 0xc7c19387ef0c3e 0x9f43308431064a) (w 0xc7417e87db118e 0x1d9c3a98d0506ca 0x153408945098bba 0x189c3fb87ef192f))) (q (q (w 0x326613e87eb131e 0xc9428485930fdd 0x341417e88c71932 0x1a8c19080fa8a13) (w 0x1b94006800114ca 0xdac1b38369093e 0x10dc21d80bf026a 0xc941d287030e1e)) (q (w 0x199c0b7866304fa 0x10ec07a861d0fee 0xc941d287030e1e 0x9f43fa86230fde) (w 0x4aa000c9a30cc6 0xd3c3d7802510de 0x9613e83210aa2 0xe0c18781e90581)))) (q (q (q (w 0x152c2a687f30492 0x1fe417280250932 0x1cbc1fe84bb0972 0x4d447080cf0f86) (w 0x23e421d80f502de 0x1fdc38183250e1e 0x188c30e83a30fde 0x19843fa89a30002)) (q (w 0x1d9c682827d0cc6 0x25467388c700da 0x1f6c0448795011e 0x1c3c578402585fa) (w 0xc8633183a50e06 0x31cc3f9828f1161 0xc7c3b38d050a12 0x1fbc30f87f7064e))) (q (q (w 0x1f6c0128321064a 0x231c13e84ef00da 0xe0c3fc434f85fa 0x18cc0ca85f9127a) (w 0x21bc50982b7050e 0x1984124830f051e 0xbf43ed8d0504fa 0xe1437145098c56)) (q (w 0x170431c818d0952 0x15140518585046a 0x6dc63c817700b2 0xb9c0ca87c3127a) (w 0x1ebc2a58697050e 0x17e42fe87f9061a 0x21bc15b86330bf6 0x1e5405f8661051e))))) (q (q (q (q (w 0x1fcc08985550112 0xd3c68287670a12 0x18ac2ee84310c52 0xc84193831f063a) (w 0x1b43ed8ce7004a 0xbf4463827d09de 0x2f242618b22846b 0xd3e17087c30ff2)) (q (w 0x171c0ca8b1f04ee 0xc3c111823b0482 0x1984190831f046a 0x231c03687750ea6) (w 0x44c2aa82fd0fb6 0x13bc01285090fe6 0x3264682827d0ece 0x1d9c68285090fe6))) (q (q (w 0xc8211ac4ef004a 0x187c4c787ef064a 0x9f401282350fee 0xbf4463806d09de) (w 0x21bc5b8830e804b 0x6140bf87af0f86 0x9f433186610a0e 0x1f6c04487951a0a)) (q (w 0x19a211ac2b905fa 0x8d43f684ef004a 0x1fca012c2b90e4a 0x7410f8249192e) (w 0x27343fb80510012 0x2774311861d0fde 0x34c17e87db04fa 0x341445084ef02e2)))) (q (q (q (w 0xd3a190c0250572 0x154c2aa827705be 0xe1615c8d05069f 0x273416f80510291) (w 0x6541c287f70c3e 0x8ec12085c90b8e 0x1dd43a986610446 0x2284277817101a6)) (q (w 0x9468283210fea 0xe1615c82fd0fb6 0x87c437801d0215 0xe143f94509861e) (w 0x1f6c43885090492 0x13bc0b880d305fa 0x9415c8d051142 0xc3c2208508870b))) (q (q (w 0x5c406982490a13 0x14222a8c8a109de 0x2284277817101a6 0xd3c3fb45099a0a) (w 0xd3e2a5828d0c8a 0x42c0d1801f0a8d 0x1fdc2a687ef0882 0x152c1a7886f0546)) (q (w 0x9042e485c7032a 0x1fcc28482230476 0xc843fa83850aa2 0x13bc450817101a6) (w 0x1d4c17e87db0cc2 0x9415c8d050eea 0x1f0c1738d18804b 0x2c7c451432182f6))))))) (q (q (q (q (q (q (w 0xc3c12382410f2a 0x141c19087af10de 0x1c9401287ed09fe 0x341413e86630cc2) (w 0x9615c82fd0fb6 0x1a7c34285570d69 0x53c060841501c6 0x1fcc13e813919c6)) (q (w 0x9040ca82770492 0x91c3ca817f0476 0xbf43ed82b91a0a 0x1cac35689650b92) (w 0x16742cd85070e62 0x305c0bf8b190982 0x2c7c17087c30ff2 0x9f43318661021a))) (q (q (w 0x1fcc12387950446 0x8ec12081950492 0xae468282fd0fb6 0x162c60a87e88183) (w 0x27144c78c750fde 0x1fdc3f8864514ce 0x1f0c3fc84470b2e 0xc3458f828d05c2)) (q (w 0x9040ca82770cc2 0x6145e085950476 0x198c13e82230f5e 0x9243f982470f2a) (w 0xae468282fd0fb6 0x1cac4b285c90a96 0x1fcc06087af111e 0x88c12382490f2a)))) (q (q (q (w 0x341413e86630cc2 0x24fc15c82fd0fb6 0x740b940e3804a 0xc864e48194861b) (w 0x38c18782871a22 0xae417e87db1a0a 0x151c62e800081c7 0x71415481b70fee)) (q (w 0xe8c682827d0cc2 0xa3c18e8795017e 0xc943f78327063e 0xe9415c84410fd6) (w 0xd3e012893f0cc6 0x1fcc58c859719b1 0xb943e182f30ff2 0xd3c0ca8b1f040a))) (q (q (w 0x1fac0c283250fde 0x21bc22082870f5e 0xe946738d05061e 0xd943ed80890f2a) (w 0x24fc331806d0746 0xae417e88c7004a 0x38c11a872910ca 0x7d435942f38fda)) (q (w 0x28c01381b3007e 0x172413b8185014a 0x1fcc0ca87af0b8e 0x92411d82410182) (w 0x1a6c4b282f30446 0x2fc3ca87310e56 0x339c04482350746 0x1fb4071806d118e))))) (q (q (q (q (w 0xae468286630cc2 0x9449f82fd0fb6 0xbf462387da807f 0x24fc33183a306ca) (w 0x28aa060c595004a 0x2f9400040e389de 0x198c1d1870b04fa 0x1fac07a8025127e)) (q (w 0x9c0144001820e 0x1d7434d80a50146 0xda43f880c10b8e 0x24fc33186610746) (w 0x9243f98223004a 0xfc07180bf04ee 0x65416f87c302ee 0x91c3ca823b0482))) (q (q (w 0xbf43ed82b91a0a 0xa601f80e300da 0x341417e8b710fb5 0x26940a440a58572) (w 0x13bc0b884310183 0xa467380a51142 0xbf43ed803f0f5e 0x21c433440a58572)) (q (w 0x339c27780a50fd6 0x1f6c01f87af0052 0x2dd40a4402985fa 0x10c408589a5003a) (w 0x228407184ef02e2 0xcd462b40a58572 0x4240048bdd00a2 0x5c407180a50fd6)))) (q (q (q (w 0xa43f488c71142 0xfc27782fd0fb6 0x1fa458b84a48053 0x2f741fe84030976) (w 0x10ec667831d026a 0x3d44eb80fd0872 0x1fac3e1812b0ff2 0xe416f828b05c2)) (q (w 0x26f4668847f091e 0x9040ca802910de 0x9f433182470476 0x1c2c17e87db1a0a) (w 0xfc27780250e2e 0x433440298572 0x2243ca8ce709de 0xfc28488c700da))) (q (q (w 0xbf43ed82b90052 0x2aec25a8c1e8003 0x5bc09f87c3149e 0xc7c19380bf0002) (w 0x339c3f583a50746 0x1424220806d118e 0xfc2778029061e 0xbf43ed8d050cc6)) (q (w 0x9438b893f0572 0x962d287f28003 0x19a2014c4f31171 0xc57c403f89ea) (w 0x29644fd8516814b 0x1fcc33483d30fda 0x87c12382490f2a 0x2a1a0d9c3b709ea)))))) (q (q (q (q (q (w 0x1fb20fac2470492 0x87a11ac3c30a12 0x34140d987e903ea 0x415c82fd0fb6) (w 0x40fa82348367 0xae468282fd0fb6 0x2ac450a8194846b 0x175c2ec821d03fa)) (q (w 0x34140fa82350fe6 0xedc15c82fd0fb6 0x26c40b842358002 0x13d41d9802102e6) (w 0xedc0d982350fd2 0x71452841b38002 0xc3c50a85d70bb2 0x7d43ca83c70fe6))) (q (q (w 0xedc0d988c70112 0xae468287db0002 0xf143d5400185fa 0xf143e441b39052) (w 0x15434042358f22 0xbce0bd87c684fb 0x15d217ec0511479 0x216a1a7c54316ba)) (q (w 0x5c21c2c8490a9a 0x1440b544158282 0x2ba2220c08f043a 0x1540f1444793d2) (w 0xcba284c58d0b16 0xc8c532432f812e 0x154614686448647 0x155e3cf83c7103d)))) (q (q (q (w 0x16ea2cdc08902e5 0x15222cec58d0b22 0xdcc34045bb99d6 0x2f9441545c18006) (w 0x17f61b485808bf7 0x27ca319c5850ba9 0xf4459146398996 0x215c2fc88528cc3)) (q (w 0x1a6e2fc87f68d03 0x1faa34fc1f50fd1 0x24d43f846ad952a 0x341a35ac5950b2e) (w 0x13b43f446e589d6 0x37c07080588e07 0x191a06fc151029e 0x269c4f540e19566))) (q (q (w 0x5464b289ea829f 0x2f9238bc2330ddd 0x8042c6472988ce 0x1ddc5e4459d8b3a) (w 0x1624329472b8cd6 0x1c7c3ba84a30b13 0x27da397c86d10ee 0x21dc57f475d84aa)) (q (w 0x214e3128c609057 0x15945338c0f0c91 0x2562432c2a90c3e 0x21c61878515037e) (w 0x223e32286570ba9 0x1dc1b48c710a01 0x228e17281948a03 0x22e630e86090c89))))) (q (q (w 0x1b3e00081d10d9d 0x1e5c3fe84b10a01 0x23cc40187c51002 0x23e600087e48a03) (w 0x2d4c49ac2550565 0x240d388a6934f 0x26f665487e4914f 0x27a60bf817b0f1d)) (w 0x8724fdc67510fd 0x284e001801903d2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,516155),(18,139104127639664),(20,1892567),(21,1531967),(26,954875282531164297),(31,2015439),(39,569519521350406864456052703371),(44,15717511525130361974661126),(45,828755250638954631),(48,6494033123002691993736),(58,100949106390483070995275783),(67,968388282986668167),(82,102265051635847),(96,64684394240824845022716050),(111,5760432120494741828757294485217286),(112,940909694565930982537732005980),(113,15100698766),(120,116558434312338),(121,65289816507438526236926088),(130,74357129229054504644845703),(136,673497714993779046120530518030),(137,124526480408516941180502096),(138,7160007531152248079713206966419485),(155,1121528814205788361),(167,14056981996249687916592),(168,15680295474736128458800),(198,222104838832168),(214,891425031574052344718489616454),(217,9298086833846011830353),(228,1058448729185837225),(236,1121530463943221474),(240,614085967227576838220386844820),(248,47189460052425859838996917693020610586),(250,869292046606278735),(261,15975159617400802197542),(263,91277847263391892178780174),(268,579423040631568638141814612110),(277,13577348635934796931113),(281,1842034374364004401),(282,7600761199081552486428),(283,4206114382025037512722),(302,68009899714159784504950952),(303,1080969475564880016),(304,75264709168105197135397064),(310,138553498763357),(317,7504798598752878612143434870915144),(318,569519521350402341061121892486),(345,136902151110825),(347,136351858401432),(352,1035929630933377194),(354,1139547611231772903),(376,138551351525532),(377,7084252339176946802713),(380,41377110001486067257503549450413891616),(382,792729752087707787),(389,37783101309038718083112977),(390,122056999026823),(392,21269980672137193424543188070674579488),(393,179775788908616),(400,98967791927438),(401,31133049962386081989083142),(404,4243124979158011674630),(405,6937391252185562137352696987500616),(406,9076811512392650924182),(407,1085489569880154247),(408,8929264585249633525961),(420,102816350888050),(423,74962477695182193261084838),(448,1108019662846050418),(449,1139543212648366256),(450,9298276032309361516649),(480,299615645461891771489036132384),(511,12618090917005236035663),(514,16510623959),(515,968389932053233811),(517,74357904023837396048199827),(522,122056327938187),(523,136343804387353),(543,131945757810735),(544,96768768524427),(546,122060355068103),(547,9076897096180008984790),(551,74357129233564151586283658),(565,279799839124937236307484409873),(569,2535581007247054731934273276076046),(572,119311441690777),(588,62476312257366017395436919340032163912),(615,139103053611165),(618,1008927826257715356),(619,138553499295900),(620,106389641527148872540094481),(624,100949106403997718168330257),(640,318541518000517318646438231573736865521696),(644,8707921672960638042284),(649,8892344075504718643412),(680,1121531562716233909),(683,8265069165717538734161),(684,297137346941367964621597106216),(685,38689205319407381657550910),(708,940908787760714639551226413139),(712,129207784546474),(713,16577781874),(717,122057535963281),(718,9298240006267967250602),(719,33853944816845430664527916),(720,316950433269001833483577524256),(726,1139539913509036205),(731,76473561182725834091962572),(732,9076838540035648512135),(733,74357461319992925412966534),(736,71032878404550149320851595),(752,4206317070397085155368),(753,76473745677178271937659064),(754,1878064824006098994),(755,76473745650166570851860680),(761,138553297805468),(765,103371422682229364935557142),(766,1630361895557521450),(771,9335174027361386070216),(779,9335169527061703000269),(792,12322906978080524984390),(793,8892389116999019921579),(796,1013431426757615773),(799,76473745654662473696542925),(816,309519165997517736970058792977),(818,233105055793214),(831,213856219643910),(832,9298249016208954138736),(833,237503102304318),(834,220457719136328),(835,222652312666118),(836,224851335921670),(837,224853617901608),(838,792729753027223687),(839,2596428235151315392007591835336736),(840,38689205319407381120532512),(841,3547451),(842,1135030816055304348),(844,79167052029977),(845,136347831410803),(847,927847637990105169),(848,3186967),(850,3350807),(853,3514653),(854,136353804386393),(856,3350817),(857,1918659564040838266886),(858,7453326875124634099821),(859,3187015),(860,136349576077401),(861,3350823),(862,38688024520596339288178702),(863,2580783),(864,3481903),(865,2744623),(866,3547439),(867,3186995),(869,37783101309053561691562010),(870,8633913992245169733770),(871,3984978645767281827866),(872,1562783159517790234),(873,13892763783),(874,316950432457200961457880498224),(876,1040450275608510671),(877,3088705),(880,3547457),(881,222656742391880),(882,16711950551),(883,1414189110826229786),(884,1058448728514674830),(885,8670987641421523443850),(886,123709286916241),(887,224306009833544),(888,1090000867430719627),(889,139101174431889),(890,1117015863091470423),(891,74357239909522246041436310),(892,3187019),(893,9187586552977241342133),(894,563003285641347104),(895,3023183),(896,1117015867252736089),(897,15101321294),(898,3481935),(899,3514703),(900,12322906978080524984334),(901,3383639),(902,2842967),(903,3449175),(905,3514711),(907,34155253799430815851380785),(908,3416411),(909,1067481219825541326),(910,96768768532615),(911,3514715),(913,12322906983028797079631),(916,12618117945200002408470),(917,4612231017210527318078),(918,130304208887976),(919,4990074455159325521440129352712218),(921,13208413754460270772294),(924,316946806196426614562297086022),(925,3449191),(926,3481959),(929,3383659),(930,3416427),(931,3481963),(932,132503232192687),(933,128656552321179),(934,1058470171071824010),(935,200664362090536),(936,63145348290971402350547985948245188637),(939,1139544862318485724),(940,139104060407989),(941,79170139185167),(942,8892393616749014556841),(943,16443654365),(944,3449203),(946,1080949679992873053),(948,1085496717980590253),(949,118207634555014),(950,121510599164104),(951,1013431976714690705),(952,176480206962750),(953,316950433158366405036788400176),(955,209465555796030),(956,1121528814004240556),(957,6789199049178161004692),(959,4746653366775841286068112920764616),(960,4722789855323438333978),(961,8523395675534191083655),(962,38689094494809606832078874),(963,230906032537662),(964,1085473625149415596),(965,38689869442724232757370942),(966,132504104632497),(969,864786795631353905),(979,9298248963432396005392),(987,1080981022584717456),(991,1135035757279961163),(1006,12322934001327489499206),(1007,75264709168105197135134887),(1009,1080959577744744497),(1045,4722929496601049923646),(1048,7896134288640320413774),(1058,135804115370086),(1065,16309215439),(1070,14832836817),(1071,8265100726655300206736),(1072,4722789856972907085856),(1073,136349643186265),(1074,76171514204268461733347497),(1075,96718234961208694821560337),(1076,1058473471284658290),(1077,123709286916303),(1078,235304079048766),(1079,12416393279),(1080,68010268680575252851663001),(1081,36574286196931022201487422),(1082,83022926962826),(1083,227057741840446),(1084,609136020754362200886062203080),(1085,38690090862203211029659704),(1086,38689205319407381657403424),(1087,38689205319405182097276960),(1088,95668787273871),(1089,74962477695182193261347014),(1090,119311240405195),(1091,8191331766408306016398),(1092,8855446014478036377617),(1093,202868486029374),(1094,135803578818695),(1095,76473745677192017711923376),(1096,12482781247),(1097,91277847263391892245962766),(1098,4206091864026900660242),(1099,1711436585998581813),(1100,109962371203209),(1101,1085496714558021771),(1102,102266997989522),(1103,37781330205425513064038426),(1104,15100723342),(1105,139101174399144),(1106,1139543212648366288),(1107,8486295003659353866374),(1108,1139543212648317130),(1109,869296444452176025),(1110,9187491964736656015496),(1111,1013431975909335193),(1112,132504104665263),(1113,842269349062525062),(1114,3121505),(1115,1085491220154351823),(1116,1139547611231748280),(1117,14429659278),(1118,10268893270),(1119,122056126701654),(1120,122059683651738),(1121,80273946492974),(1122,1013428123927216264),(1123,9597206574),(1124,869293695941574809),(1125,968384431072116872),(1126,123709890822301),(1127,3514721),(1128,2596388618048186500215635236487197),(1129,1085491220154351817),(1130,139101174333608),(1131,139104395731128),(1132,2892123),(1133,3416379),(1134,3121499),(1135,86322065850502),(1136,10537361542),(1137,3099395317540793450536),(1138,139103322177743),(1139,1040449725382910154),(1140,139103322103961),(1141,139103322218696),(1142,106115288629401),(1143,1753183),(1144,1013431976714690713),(1145,1835103),(1146,3088727),(1147,1062977068361654384),(1148,1523775),(1149,102814606057614),(1150,136353803935833),(1151,136354475982937),(1152,2892119),(1153,3416445),(1154,9187586568370538348697),(1155,9187573042176412975271),(1156,869293696008708268),(1157,1085497268139139241),(1158,106115422888111),(1159,12987016787981905813536),(1160,122059683479691),(1161,122059683750027),(1162,123705326796878),(1163,106115422953625),(1164,106114953126063),(1165,106115288473658),(1166,102814740267142),(1167,999901931412439118),(1168,213310893555784),(1169,122057535996043),(1170,122056126701715),(1171,122058341294227),(1172,1139547611231617208),(1173,999883239177895994),(1174,12550627462),(1175,9150422783422915862586),(1176,999901933358727307),(1177,70729023428980979902275750),(1178,136905372475561),(1179,113811198787734),(1180,1139547611231699122),(1181,7464243684577268257338904820482096),(1182,1053944579802652841),(1183,3383631),(1184,2892111),(1185,7969898747490334834833),(1186,1108009767241400434),(1187,1013431426219999344),(1188,9298280537558256320614),(1189,1139547611231748312),(1190,138555109933185),(1191,136355549806721),(1192,1139543210634641553),(1193,9076883578782177681577),(1194,16644833409),(1195,15033958529),(1196,995414277253963912),(1197,8301989710653403234502),(1198,121508115734677),(1199,842269899086741643),(1200,9150670557827942449320),(1201,132505715417264),(1202,3481969),(1203,76473708761179823231574216),(1204,1139543212648267957),(1205,15772237997),(1206,11585037197538547327002),(1207,792320313167227027617648738321),(1208,70730351734181270345859210),(1209,16577118350),(1210,792727552393306248),(1211,1135037413930442924),(1212,9298244509318241452204),(1213,76171219020309195453202601),(1214,623996742093032377854448730280),(1215,122060220350617),(1216,135804115697817),(1217,7084382987553988771984),(1218,37783211921949166332739616),(1219,8191322756459936202887),(1220,1135009373095297180),(1221,15200693644016407478328),(1222,1121528814205984944),(1223,16712130646),(1224,98967926169768),(1225,15200693613227263066144),(1226,8633918497494601515146),(1227,3099395317538511470598),(1228,1117028512710705267),(1229,63171096878248091099578400),(1230,977373487780929670),(1231,9335151512112900833489),(1232,16577650802),(1233,16576823382),(1234,117657945956491),(1235,139104932995265),(1236,135803042070695),(1237,8191291231259122057351),(1238,13651153631026661179442),(1239,132505379938511),(1240,8191291231259390566534),(1241,129207784136843),(1242,129207784038539),(1243,113643749955255696299327544),(1244,1139543212648317098),(1245,1058448728581857422),(1246,128655343083563),(1247,135796196319257),(1248,1085463729074913426),(1249,14899568779),(1250,16712130787),(1251,8892375575410322546830),(1252,11745468558),(1253,96218677321870),(1254,1035924132972388494),(1255,8633913992245169840270),(1256,13355929156954310008879),(1257,12483715218),(1258,9187586566722344992934),(1259,10268893322),(1260,12765628835850359529498),(1261,4722789855323438333994),(1262,2015457),(1263,1085491220020134095),(1264,13873000952519625211960),(1265,8006823787225169404044),(1266,1080943079768596527),(1267,1711436585461702748),(1268,684626314707345437),(1269,13577366650333239574576),(1270,8855301946026721869968),(1271,9150670557827942711496),(1272,134704738697416),(1273,123709622509772),(1274,1085484072456257681),(1275,1085497267669557424),(1276,136904298930380),(1277,36573585135079581041541152),(1278,1990871),(1279,37783101309060161110409278),(1280,16241811602),(1281,1089973925570625682),(1282,76171514222288910174322900),(1283,113643749955257344492765209),(1284,9187586552975295127721),(1285,129204361674891),(1286,1914089222441615402),(1287,13355929156955920621615),(1288,999885438738088070),(1289,70729023428980979902242951),(1290,12953493680),(1291,1687647),(1292,138555110105300),(1293,16645005533),(1294,1094503917571219657),(1295,74357239941050742504857750),(1296,132506252378321),(1297,122056126636171),(1298,123709958062285),(1299,9150598492536249622680),(1300,1121531563521540201),(1302,9187586561224450842790),(1303,123709958095049),(1304,139104060383445),(1305,14020088508102268936221),(1306,74357498236005666092597415),(1307,977398780709625990),(1308,8523413693780991524998),(1309,1108019114164265138),(1311,123707608735891),(1312,1121531563521802409),(1313,1013431976714674321),(1314,37783396492988639521259576),(1315,4722789871817656352794),(1316,4722848418612812308542),(1317,563003285238792254),(1318,16577749207),(1319,3099408829990284967942),(1320,15906275496),(1321,11806479192865823457312),(1322,9076897096180008698036),(1323,14966218835),(1325,8634076139976448901318),(1326,13356005721448725102666),(1327,7674741834561635860620),(1328,1121528813870252208),(1329,38689094629925842594422813),(1331,1121530463204991160),(1332,123709622419609),(1333,62480206769714182103696266515259326489),(1334,8523206506205483950226),(1335,62871522110316104501043340),(1336,1558314197057093658),(1337,999913480378343563),(1338,1080977166776803345),(1339,1085491220154228889),(1340,5111783788617615370635496721350828),(1341,1085497818096238760),(1342,871548476862227118711013711904),(1343,106115221495953),(1344,228707009282110),(1345,8670987639222433071242),(1346,316950432568012044583183843357),(1348,999913480378728583),(1349,128106058088617),(1350,132505111371945),(1351,69521425946094587946287304),(1352,111225898279994891749154864),(1353,106393478589529442245902416),(1355,106114684625049),(1356,102814740258959),(1357,58337533782434629347852426),(1358,1121523315976634537),(1359,37783212016548400826384464),(1360,74357498236005668575887560),(1361,1121530463808970968),(1362,1139547611231781084),(1363,129758144053323),(1364,129758143275051),(1365,1080992019110232241),(1366,71032878404550149388493005),(1367,71032878418060948539039944),(1368,128104850071694),(1370,316941969902780279295553617942),(1371,1085497266327126161),(1372,9298280541963685331113),(1373,26297199091960027415724038),(1374,3210107311030276784134),(1375,74357498204473872100819033),(1376,1062978719843991756),(1377,9187573055923462799573),(1378,1139544312227045589),(1379,12013895848),(1380,1085473625149415592),(1381,8892393620596365623464),(1382,123709958037712),(1383,135804787269840),(1384,26297235985448724523532298),(1385,100949475365906288218857546),(1386,98416425255046),(1387,1040455773166624934),(1388,1121528814205984976),(1389,8634098642579275219111),(1390,15101264077),(1391,123705394077835),(1392,999920074092609675),(1393,118207835979918),(1394,4612109392530649776160),(1395,14564352151),(1396,9076897096180008927444),(1397,67103500510853794400239756),(1398,1013431975707648145),(1399,10336018518),(1400,1540294300385599558),(1401,113257281757265),(1402,26297199091960577104363526),(1403,1121524415823511724),(1405,38690238436155800303394845),(1406,131955220553809),(1408,136902151184556),(1409,53199082445646305766228104),(1410,579425459811504063240736440520),(1411,114852675792885822756905011),(1412,129207784521837),(1413,9298240006267967611082),(1414,76171292834334579537576138),(1415,9298240006267967471818),(1416,80274080784518),(1417,9799082127),(1418,26297235985448174767718406),(1419,3210111814629904146450),(1421,9335137998015013961932),(1422,122055858200711),(1423,12953387165),(1424,215426957192791447697619083270),(1425,37783101318056363772248104),(1426,12322934001327489499150),(1427,8855306451275415355536),(1428,129758144315435),(1429,111225787599529900205940815),(1430,12416549032),(1431,8302034753247417917647),(1432,13208337187768711700559),(1433,9076798001593969664135),(1434,1062978719844114637),(1435,1062978719844114638),(1436,4169401060405654708286),(1437,1108004270019068057),(1438,122055857233935),(1439,9335169527061367455961),(1440,114852565094406983399596124),(1441,1058448728716075162),(1442,9335137998014946984137),(1443,132506990485680),(1444,1085495067505336465),(1445,1094504467595583690),(1446,1013431976379154636),(1447,9335169526511208620205),(1448,869293696008683665),(1449,16980123816),(1450,139099765014685),(1451,134702188298408),(1452,138548934877277),(1453,9076892583233458749586),(1454,1108012517094400166),(1455,132506990739537),(1456,8966180598543021744334),(1457,1139543212648243401),(1458,7969822201690302128264),(1459,124524082079557739037982752),(1460,1085491220154384596),(1461,4722789856972705759264),(1462,113259361722383),(1463,8892389116998885998797),(1465,63144820487807105951007829197584867390),(1467,132506252443863),(1468,9076888077435143856329),(1469,139100771745960),(1470,16980074664),(1471,132504104665233),(1472,9076798002144061472903),(1473,14899429391),(1474,1139544862318362829),(1475,1121531563521540185),(1476,435602806870246954666351137779969239269408),(1477,16711999710),(1478,75264524642109967832907950),(1479,1085496717980852429),(1480,1121528814004502732),(1481,136903762043084),(1482,74357498236005668777279694),(1483,136903761952921),(1484,136902151110809),(1485,76171514204273961841959128),(1486,76171514222288910778302665),(1487,132506990280785),(1488,1121498024121827481),(1489,9187586561773535764633),(1490,76171514222288909100523721),(1491,38689906390261073732845630),(1492,1108012515214565475),(1493,138554908754132),(1494,9187586561773535633577),(1495,76473745677192017913512105),(1496,886436403422587108272974389318),(1497,9335137998015416770772),(1498,139100301885597),(1499,9187586567820447015093),(1500,13892796561),(1501,1008925627905581208),(1502,69521425959608685430431946),(1503,900817241917956230),(1505,76473708765686172778922184),(1506,8191291231262544846987),(1507,76473708761182573084483798),(1508,1711436585998639196),(1509,121510599155912),(1510,133055739748507),(1511,9187586567821520969938),(1512,9187564043225576104141),(1513,8670969628123868012742),(1514,102266997989527),(1515,1139543212648243404),(1516,1085495067505270953),(1517,1117015867454570701),(1518,13893157003),(1519,132505111371949),(1520,1085497268072095913),(1521,1094477525197996179),(1522,1540294300385599510),(1523,106114214731921),(1524,34156139369260888915304480),(1525,871548477747684348347026112544),(1526,9187564043226314031272),(1527,133055471313042),(1528,134702590951592),(1529,1121523315305160857),(1530,106114953052317),(1531,122056059527303),(1532,1089973925906169995),(1533,930969599633414123439564136481),(1534,9335137990867584409801),(1535,76473745677193667248193745),(1536,1139547610023706832),(1537,1950092727471652890),(1538,8892375600151817486536),(1539,1121520016837714127),(1540,9187586561773535764649),(1541,76171514222288909436125368),(1542,106115422847144),(1543,1135041812513890484),(1544,623997044508990752148120076468),(1545,106114953126033),(1548,96718788228419618550841369),(1549,122059683446929),(1550,37783396502006285545832488),(1551,12765570287955020832797),(1552,13577853047339735449648),(1553,136902151200953),(1554,1108019663920054386),(1555,96768164479022),(1556,9150670557278186635437),(1557,12550152285),(1558,1094503917571096746),(1559,9076766471994505019527),(1560,37783396483989687744757812),(1561,1058448728715903115),(1562,1053956125547159690),(1563,4612109392530448465962),(1564,12550733981),(1565,4612109392530448449568),(1566,102816485294234),(1567,76171477328801312108085426),(1568,78621591609390),(1569,38689205292380282576674842),(1570,1108019114164297941),(1572,810744151738237070),(1573,792729752825897095),(1574,1085463728873414798),(1575,1094503917571219669),(1576,72846377854976078946623630),(1577,1085463729074946190),(1578,119311374639250),(1579,1035924132972314758),(1580,8671005638774582501510),(1581,1108009767711449202),(1583,10470006877),(1585,9187564045425740357849),(1586,1085463728604979342),(1587,9076843046387410395305),(1588,114912791191690),(1589,123707608768654),(1590,16577151118),(1591,135805190013017),(1595,128108541042822),(1596,1040428282691272873),(1597,12953542824),(1598,132506990543021),(1599,74962293182699961126068424),(1600,78622665482321),(1601,66498447057536491931697290),(1602,15503966322),(1603,1414189110826229789),(1604,127008627212377),(1605,15975159617400802197518),(1606,8265082710607321956496),(1607,1135012671227527324),(1608,1135012671227568284),(1609,609139647531816538974129930386),(1610,70730646787495461475434630),(1611,124526480408516941113393232),(1613,122060220252295),(1614,67707557569739948162424879),(1615,8929093429219252453522),(1616,14429937811),(1617,9076838535089524097190),(1619,31131758528153741401669642),(1622,129204025663563),(1623,1135039063265132714),(1624,1108012517093924999),(1625,1013431426220679325),(1626,122055858233491),(1627,8302034751597546397896),(1628,2015327),(1629,1049465171377447046),(1630,1035947225669755014),(1631,111225898279992691517685777),(1632,12886327359),(1633,122058341326998),(1634,9187586568371679142057),(1635,1085496717980573866),(1636,13577366650333306880080),(1638,6774919088359350094984720541106190),(1640,122057535987847),(1641,15100756118),(1642,129756332163184),(1643,1062946274519146513),(1647,842272098110234792),(1651,11745247375),(1652,102816283992218),(1654,9076892588182737838246),(1656,122060220375187),(1657,101716571013289),(1660,121510397894802),(1662,9150287705671201398812),(1663,1085495068646342832),(1664,2015447),(1665,2040023),(1666,12886425663),(1669,1008908581582118970),(1670,10469777501),(1671,1099002567986659442),(1672,833262699832221838),(1673,810745251451175057),(1674,102816418168989),(1678,9150512881256066981969),(1679,9298172445126060310684),(1681,16712098014),(1682,126449676312647),(1683,3210107311030343884810)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574520,get4 s2574520 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574520 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c263f887090fd1 0x1b0e10686c30745 0x15fe2ca83650afd 0x1402105c20b0d05) (w 0x5fc27b87fd078a 0x1762280c7c50f2e 0x19b43324a2b87c6 0x43c04a3d8002)) (q (w 0x296611783068f03 0xe2532c5f7170d 0x2102055c35d0156 0xe941d1832506d2) (w 0x27943c98814950f 0x1b5633886d48f27 0x9ca4f2c597141d 0xa945d04a95800e))) (q (q (w 0x2be6212849a9567 0xe9257fc0891899 0x9642eb4b19864a 0x1b442524b718b4a) (w 0x2dd627781708da3 0x2e1e04a810102d5 0x2e8611e82430329 0x12f625f84bd0ddd)) (q (w 0xd3a53ec46d14f9 0x19425e0c5431562 0x5c260ac5c50c5a 0x77c10e4c178112) (w 0x257e03f895e988f 0x16ea62ec7470af9 0x5045114c619962 0x31c62ae8a669447)))) (q (q (q (w 0x149c516c1a11459 0x26340fe897898e7 0x300e601868283fb 0x31d62d383710b1d) (w 0x326627683e10a31 0x329628a84c70dd9 0x2bb45348ca98a32 0x28e02c80a29957)) (q (w 0x5aa665c239197d 0x1032667c0fd027e 0x162251dc5f51476 0x12bc43b8a4b0eea) (w 0x19542bc84a48b13 0x33664998c788af3 0x336e30682a30c8d 0x146266ec351067d))) (q (q (w 0x15841c14ce18dda 0xd8c1ae85d899c7 0x1c5e1e4871699cb 0x4bc09580131339) (w 0x31da675c2870516 0x12c460f4c778032 0x33d6036821c99df 0x16c42b48b970c91)) (q (w 0x159c67f4cf7855a 0x2da4243851499f7 0x333c6688a109a0f 0x145c24486ec9423) (w 0xe0c49e4d098a2a 0x12c43484d17838a 0x1b845c44d198002 0xe4c18d4b898d06))))) (q (q (q (q (w 0x22da68dc5d712c6 0x11b427f48b789da 0x29c4656865488db 0x240c436871f095e) (w 0x3486000866f1502 0x276e00081d113b5 0x27e2694c9f90a31 0x34ae28b85190996)) (q (w 0x175a696c611135d 0xfc428b4d2f8b4a 0x346e2118d1a9a63 0x1452699c3df0bb1) (w 0x149c2dd4d3591d6 0x7dc100858e9a6f 0x17642da8b9083ef 0xfa44fa45b58bae))) (q (q (w 0xaea5c8c5b513eb 0x31c11b4d3983a2 0x8de00082bf0576 0x2aaa15dc2451a2d) (w 0x2aae49488b906be 0x17622d1c74f0b45 0x21da1f7c55f07de 0x16ac1fb455f8002)) (q (w 0x15ac18d474f8b4a 0x27461b489d08ad7 0x23aa68bc9f90a29 0x1afc15f4d3b87da) (w 0x1b7235fc1d11126 0x29e42ea415182a2 0x1f542fc87d894f3 0x34fe0ff82f69a7b)))) (q (q (q (w 0x209a6a0c6fd0ff1 0x140c2828463078a 0xb2c0fc82f69a87 0x6542b487f29a8b) (w 0x194c2fb8b889a8f 0x309a3bbc7770cce 0x88c03681970412 0x309e11687948413)) (q (w 0x163a6a4c4af0ca5 0x15a453c45af8b5e 0x17a42f581d894f3 0x17ae5cb86468bd3) (w 0x352e10281ff1319 0x2e42346c2430d19 0x264110425184a2 0x2e4633787f88133))) (q (q (w 0x350c28184630f51 0x1f5c11a8bea9a87 0x216c0d98bea9a9b 0x2fae6a18d4d0982) (w 0x350e3f7855d0fe5 0xe26a6c25514f1 0xf0c3d2436386c6 0x35326a7ca750f36)) (q (w 0x15942a34d4d8cce 0x354e13787f49aa3 0x1eca6aac66d1071 0xd7c24b4d5788ca) (w 0x356632386450846 0x1762415c4af1055 0x356e1f1856904ae 0x35760e9823d0439)))))) (q (q (q (q (q (w 0x218220bc4170f5d 0xa943234d5f845e 0x358e3338d618c26 0x6526b2c60915d1) (w 0x17226b3c6091482 0xf4c3f94d699116 0x943f84d6b8f2a 0x15a412b85d4804b)) (q (w 0x8b403b86bc9adb 0x199c67b8d6c8d7b 0x35be2e387f299ef 0x1fca6b8cc27060d) (w 0x8bc5484d738786 0x35d625787aa9523 0x19fa6bbc4f30fd5 0xe7425284a10192))) (q (q (w 0x1e02064c07b00f2 0x4e43e44d7984ca 0x238e25588e29af7 0x19226bec8930f45) (w 0x30843244d7f8aba 0x199c22d84f91843 0x360e25887d49b03 0x175a6c2c0e70011)) (q (w 0x1922646cb47191a 0x199c5cb831b0ace 0x36262b486489b0f 0xc40318b970265) (w 0x362e073819502c2 0x4aa6c6c0390265 0x1740594d8f81d6 0xdbe020836e9b23)))) (q (q (q (w 0x357a6c9c05d0169 0x7341064d5f8cf6 0x7140db85429b2b 0x2e545c64d978cce) (w 0x19f40c088609b33 0x2aec23084fe9b37 0x128c5388403073a 0x366c3e14abb895e)) (q (w 0x31863338c609b3b 0x367e0c081890f21 0x11b26c1c4011b05 0xca4251446d877a) (w 0xab46c44329894a 0x18343234d898cce 0x169c55b4da1854a 0x17542ca8654956f))) (q (q (w 0x19f443b87750446 0x368c18089e09b47 0x23fc3fb84af0dfa 0x19f443b87670ff2) (w 0x4b26d2c2fb13c3 0x368a6d3c4230856 0x165c4124da3895e 0x299459c4da99046)) (q (w 0x1fcc3f48c2b1056 0x1b84181828f0cce 0x19f417d84f50d06 0x362c0044a658ff2) (w 0x2f403e808310ba 0x18c01882ad0166 0x21740b04d8b972e 0x299653287da9b57))))) (q (q (q (q (w 0xb540ca8d8b1481 0x6043e9814305b2 0x12bc41587770bee 0x88c11787e310ae) (w 0xbec33e866714ca 0xb543e14a658fb6 0xedc2eb81ff032a 0x191c2b4845b09fe)) (q (w 0x19542fb85950c8a 0xc0c14784af1056 0x366c46786e10eea 0x199c436868310ee) (w 0x1f6c3fc82fb0cfa 0x1ddc0c087c29b5b 0xbec16c877796b2 0x1de46d14daf8cfa))) (q (q (w 0x1ddc6d782fb05aa 0x266a3bbc2fb0cfa 0x2d643ec85d70302 0x1de633e82d9040a) (w 0xb540ca8d8b1b11 0xa345c4499b8286 0x2d643ec82f70302 0x1ddc3d587791336)) (q (w 0x88c17d867d0cce 0x29943ed8dad045a 0x1fcc47f8b388eef 0x13d417d87e9095e) (w 0xbec6ce47798ff2 0x95c5cf84fe9337 0x19542ca879511fe 0x1dd40c48195095e)))) (q (q (q (w 0x21b443b8861119e 0x19f44cd82d905aa 0x4ca532c7f905f6 0x36945324b5981da) (w 0x1f943ed87770ef2 0x1f6c16e899a8eef 0x15a4156888e8ef3 0x223e11181950cce)) (q (w 0x60425888ff10f9 0xb7417d867d0f86 0xb6c3bc843f111e 0x30823bcc7db05ae) (w 0x21dc59c875308b6 0x1f924cdc3c30cce 0x1dde27987770ef2 0x3b624580ed025d))) (q (q (w 0x1f223bcc1d10bf9 0x36543454a658302 0xee449086ef0192 0x13fc23682990c02) (w 0x20ac13f88ff0fee 0x233c38f86d5095e 0xbec34186c510da 0x12b447140c98cfa)) (q (w 0x9fe59c85550aa6 0x10fa064c0c90ff1 0x13d43f446d593c2 0x2744548802491c7) (w 0x2e2012c67d0b2a 0x9fc2e449e180da 0x8144bc427f8786 0x12bc42849798baa))))))) (q (q (q (q (q (q (w 0x2a440e882369523 0x303c17785dd03d6 0x6c43228649051a 0xf0c4cd85c90a96) (w 0x1d4c34982b90cce 0x1b84181828f10ee 0x1fcc33e82fb0d06 0xe1c4f08b248363)) (q (w 0x19c0ff896b06ca 0x19241468b9705de 0x17246ba854b0c8a 0x1c1c17883c31336) (w 0x199c43b875310da 0xae43f481b10fe6 0xc0c14788610312 0x19f417d86830dc2))) (q (q (w 0xa7c34386c880cf 0x1ec13c80c70356 0x276c601820b00f2 0x1a0c36281d11126) (w 0x350c28e8b308357 0x7fc2e985090a96 0x169c3ca8ab707d2 0x624332873d0572)) (q (w 0x1fc417d867d10c2 0x80c0b041b18b7a 0x10a40b2820b85de 0x191c0768615085a) (w 0x6ac0d88b971b0e 0xc0c147806711c6 0xae4178810d0cce 0x19f434186e109ea)))) (q (q (q (w 0x1fd2033c62b05f6 0xda4525858914ae 0x1fc44ed82650ff2 0x238c33e82fb0cce) (w 0x16541928bb081db 0x2adc32a854b1a86 0x1fe43ca84af1b46 0x8b421f88e301da)) (q (w 0x13d40338223045e 0x199439e88770eea 0x19f43ed82fb0fd6 0x1fa436a80c880cf) (w 0x1f6c03382fb09ea 0x16ac2f540678eee 0x10da064c6670cae 0x12b42ac83a1093e))) (q (q (w 0x266c2e48d810956 0x1c4c383862b0786 0x3b643b875310da 0x1e520d8c1a90fe6) (w 0xba40ca81b11ada 0x1fc43e180c905d6 0xc0c14787e90356 0x366c43086e10312)) (q (w 0xbec33e810d0d06 0x32631584f50fb6 0x300c6b18bb51af5 0x254467b81d1172e) (w 0x6ae3cd88251046 0x17aa0d8c9d11095 0x195c0d885b11566 0x6c63338595040a))))) (q (q (q (q (w 0xedc3f887230fdd 0x1fcc2eb898d046f 0x88c27a81ab0362 0x19943a3886d0e0e) (w 0x1f3c1b28a628357 0x2a94175896b0952 0x2b046b1852b111e 0x8b43d08ab7172e)) (q (w 0x6c62d28223131a 0xc9458c82090a65 0x34bc2a583b70362 0x14220d8c2230706) (w 0x1fca104c58d03f2 0x21b4383822f0362 0x1fa417d86650e7a 0x8bc27a82fb0356))) (q (q (w 0x1fac064867d045a 0x99c29140c98fb6 0x4f434486b30e6e 0x300c0638581064e) (w 0x276c1b487230c62 0x175c1db87f103a2 0x1c1c11482250446 0xbec332874710da)) (q (w 0x37444e41ab8cfa 0x199c0d8c5ed0bde 0x1d4c01281aa84f3 0xbec332874710ee) (w 0x8bc3f987e90cfa 0x1fdc5fd887e8357 0x19f443b876711fe 0xe0c697854b076e)))) (q (q (q (w 0x295214fc2fb0446 0xa7c3f942f18cce 0x1fac27a822f0356 0x1ddc03380c90fb6) (w 0x175c2b082368357 0x1e52012c0250baa 0xba40ca802504ae 0x963f487c305d6)) (q (w 0x338c2a58b310fdd 0x147410442378706 0x9412b85a5046e 0xba40ca87e90572) (w 0x963ca87c305d6 0x4ec09e807b132d 0x1724601820d0aa6 0xf0c25584ad039a))) (q (q (w 0x1fcc59c829304fe 0x1fa401288ff0fee 0x1cf43a381890606 0x1c1c37086c50ea6) (w 0x21dc3328d9b10c2 0xbec33e886d0d06 0x19c06481ab09ea 0x963bb87db0fd6)) (q (w 0x92033c6671209 0x1834638402589e6 0x6ae09e86868193 0x3662012c0250fd9) (w 0x6aa104c55d0cce 0x183432241ab8276 0x8242428b8c846f 0x9601287e68413)))))) (q (q (q (q (q (w 0x9fe21c83230875 0x1f1a14fc597153d 0x16c456c43238962 0xfa610285d48707) (w 0x12c43b280ed0f91 0x7046a78ba31526 0x88c0ca81a904a6 0xb9c18782e505c2)) (q (w 0x21dc3928667134e 0x7044c840ed9aee 0x3b607687ec887f 0x1d943e78c970fad) (w 0x1c9428084ff19de 0x118c27f8d831a9e 0x9541298d4f0fee 0xb4c17282e1032a))) (q (q (w 0x1c943f582e7061e 0x3b4540871910ee 0x1f6c01287ed09e6 0x148e4d387f281db) (w 0x3b401289550cf2 0x1de43f440ed8fda 0x2a043a2851f0fca 0x14ce3fa87f10fde)) (q (w 0x3b415582d312aa 0x17f2076c7db004a 0x122c5d545598a3e 0x16263338ba30c8a) (w 0x147c29883251aed 0x1e1c39d87e90fe2 0x16242a587f50fde 0x17e426086528b13)))) (q (q (q (w 0x16243fb87f90f86 0x14cc16888770eea 0x1fd43ed802501da 0x162448b85328b13) (w 0x652299c7db004a 0x14cc3f64589859e 0x17ae5c887ec8a67 0x1f0a076c0ed0a66)) (q (w 0x295c677853385ce 0x9454087190fca 0xda452b8a4a8d67 0x1acc3f887e90ff2) (w 0x16c0da85ba8d67 0xb3c0ca82a7152e 0x199c27982cd05a2 0x9429680ed0d66))) (q (q (w 0x1b42359c7ed0fea 0x1d94402813903a2 0x148c3fb46c98fa6 0x9435986790cea) (w 0x253410488568a47 0x14b4291866f0cf2 0x3b63f686b301da 0x124c17881910ae1)) (q (w 0x269c49486091172 0xa8445142098556 0x1ace46b8523854e 0x1fdc36ac46310f5) (w 0x1dc3d047378bee 0x6545698b2504a6 0xc3c17282e10d92 0x1cdc13c46c986d2))))) (q (q (q (q (w 0x1cde2948209051e 0x1b243fe8d7b12d9 0x1fc435982e70e6e 0x2a0433288db0e0a) (w 0x3b43ed84f30fd6 0x14a41048955004a 0x3ca104c0ed004a 0x151c19f8a37062e)) (q (w 0x16c0df81c1036a 0x199c18782e116a6 0x94173852309e6 0x7409642098412) (w 0x9416982088a47 0x183414185ee8413 0x652359c78d0cce 0x93c35985290192))) (q (q (w 0x3261558b9904aa 0x199c141828d0bdd 0x213c64387d68bdf 0xe7c3cd46b3900e) (w 0x5fc6be40a18142 0x13fc21b82350142 0xfec35984630a02 0xa341368beb0be2)) (q (w 0x1b140ca82df0506 0x1a0c392870f11b6 0x1fac43b87871502 0x95412c866709e6) (w 0x1f6c18781ff0446 0x9407680c90412 0x13fc23186b28143 0x21dc540872511b6)))) (q (q (q (w 0xe7e27987eb04da 0xb8c10285d7076e 0xa9c1508195049e 0x1f6c01280c90142) (w 0x2532050c20901da 0x3b401280a10192 0x9cc51d40a18412 0x333a064c4f30cce)) (q (w 0x14060028007013a 0x7fc0ca82530192 0x5aa064c2df1732 0x6c00f812b02a6) (w 0x6d42498547067e 0x6545f98565037e 0x199c27980c90a52 0xb7c1558b9903fe))) (q (q (w 0x5aa064c02501da 0x2b9c06d812b0152 0x191c2f8848b081a 0xa0c1458b2700ce) (w 0x32417a81910c1a 0x2e640ff866701da 0x82405080250556 0x19e4337885680cf)) (q (w 0xb7c54b8bf48153 0x103462a8b588193 0x10b421281328d93 0x9cc36485f10c36) (w 0xa9c12981bf0a02 0x199c16f80c9163e 0x14062a385288193 0xcc13c81a5067e)))))))) (q (q (q (q (q (q (q (w 0x2f42fb854b0106 0x80c36a86350172 0x199c1878989051e 0x2f9c23188770ece) (w 0xcc20d849484f3 0x10e407a812b025e 0xa3414585f107f6 0x22ac33382f50506)) (q (w 0x118c5f38279049a 0xe7c35983b71a9e 0x2a0438788db0192 0x3b43ed80250f0e) (w 0x28405480670fd6 0x2322033c4f30412 0xb3c16680a18f12 0x1622064c067004a))) (q (q (w 0x156a13cc2cd152e 0x7046a78ba308b6 0x9b4167819504a6 0xb34054866705a2) (w 0x14042f642f584f2 0x10b418b8421067e 0x13fc22d813301e6 0x6fc0e081b51a9e)) (q (w 0x654153805b04a6 0xb3433382d104da 0x21dc392827909e6 0x3b401282cf0152) (w 0x1fb410480c900ce 0x32601588f880cf 0x2e44348406780ce 0x9b41e287c302fe)))) (q (q (q (w 0xb7c3f687950fd2 0x7fc0648b53032a 0x94187825516fe 0x346433c87f281db) (w 0x1e543e1817f0fca 0xb9c5a98be71a9e 0x8263f6802501da 0x191c42d81391575)) (q (w 0x233c27f845b08c6 0x298a13cc6670e3e 0x2a403d8279073a 0xe942198cee84f3) (w 0x233c13c8d7309fe 0x1f0c43687070e3e 0x24bc59c42798152 0x2a413c88051336))) (q (q (w 0xb7c146826d0fd2 0x210a13cc4f30fd6 0x163c2a385950b8e 0x8341b2831d0396) (w 0x259427083a3074a 0x1a0c33287070d8a 0x1e5403b866710da 0x1914413439d8152)) (q (w 0x20ac27f85f708c6 0xe744678829095e 0x7040da8d4f10da 0x1fac13c819517ce) (w 0x7fc033866709e6 0x3243ed830f0446 0x82407680a9004a 0x163c2ca8d6e81db))))) (q (q (q (q (w 0xe8c10683650396 0x199438386c512ca 0x1fb2104c86d0d06 0x32344b540ed81da) (w 0x4840b542798b52 0x149c03e86f10166 0x25ac663896106ea 0x6542d481f90406)) (q (w 0xa9c1558259156e 0x9e40ca439f8542 0xa9c1cf8ac904f3 0x9403380ed0542) (w 0xe1c01983f2873f 0x34821f9c0b90166 0x2c943fe88291af6 0xcfc2a38ccd0fda))) (q (q (w 0x6941ba83150aea 0xfcc036808300fa 0xb8c10187eb0cce 0x1c140fc896b06ca) (w 0xa9c0ca82e50cca 0x13cc06480670542 0x3b4155839f129e 0x5fc3d443f3804a)) (q (w 0x2fac27f84630fae 0x298c3e644219a9e 0x1c941f984211002 0xb94136836510ee) (w 0x1fac0ca82e312d6 0xa84153806709e6 0xe7c4a780c90fb6 0xfce01280ed0556)))) (q (q (q (w 0x1c143f4875b0745 0x1f6c3f68d4f0cca 0xaac1cf894f0192 0x6540fb8365049a) (w 0x9407682a70542 0x31ea076c06707e6 0xb3413c439f97ce 0x303213cc39f152e)) (q (w 0x3b413c8255049e 0x9213cc02500ce 0xbd21cfc0ed18f6 0x1dc3ce42f585a6) (w 0x826054839d0412 0x2074231817f13f5 0x82441387c90f36 0x2f9c2798d4f05ea))) (q (q (w 0x2a5c0da81c10446 0x19c3f682d305a2 0xe7c06487db04f2 0x9627a802501da) (w 0x2f82033c51f141d 0x11c441340ed8b4a 0x11c43c742098f6a 0x141410483c50f52)) (q (w 0x6143c842098a06 0x216a13cc9e90f5a 0x6ca17ac7c108e2 0xe762838503095e) (w 0xe7e10484af05e9 0xfce3e084651065 0xaca1cec39f0739 0x36a4414439f84a6)))))) (q (q (q (q (q (w 0x1ed40bd87c88843 0x61425787c0885b 0x15b424b45019aea 0x156e45c8929188a) (w 0x142224cc4190931 0xf0c43f456d8b4a 0x127618c849c8aeb 0x262a359c33508ad)) (q (w 0x18243ef46c990ee 0x1bc62a686c88dab 0x126239bc335110d 0x21cc3b383c9079a) (w 0x153443b89fb10fa 0x8c44458cbe8793 0xf4c11885c88933 0x15346b4473d8a9a))) (q (q (w 0x6cc26082348eef 0x1ef4232882e8ef3 0x1e760a089108f13 0x1ef63d684650f95) (w 0xfa23e5c9c303c5 0xd7401d43e9849e 0x5d23e7c0b30172 0x4405547df8122)) (q (w 0x9626e80248157 0x1e4a197c4f5065d 0x415e4793840e 0xafe00082be857b) (w 0x224a161c0010585 0x13bc457481d8002 0x13a62748b18904b 0x34c2318c4e70c61)))) (q (q (q (w 0x19ec665482f89de 0x1dbe276876e9067 0x31ca443c4df19dd 0x644432488b8c3e) (w 0x21c6153887090cb 0x33aa447c4e314f9 0x435f48938322 0x22be17d896e8d7f)) (q (w 0x1cda236c67508d9 0x19cc39e473789e2 0x11ce00084728e7b 0x33ea368c0010da1) (w 0x187436a48c9862e 0x1e1600087848dab 0x2a1a33ec67d11a1 0x19bc41548d189ca))) (q (q (w 0x235e0008c029057 0x8623a8c0010ea1 0x63c4534219831e 0x2416337887c914f) (w 0x9fa48bc9a71a99 0x19ac49d427f89ca 0x37e0bb80de925f 0x17b249dc67b16e5)) (q (w 0x166a4a6c5270c46 0x18745db494f89de 0x223e33a888e92a3 0x3522236c4e308d9) (w 0x139c4ec44e38cde 0x25be0008d3892db 0x2e922dbc60f0b6d 0x433e498986b2))))) (q (q (q (q (w 0x1dce33687728cfb 0xca226fc4df1055 0xf141d1432989ce 0x20ae18b885e89cf) (w 0x217e599801b1925 0x20724c5c1391885 0x20da40ec1351706 0xa7433049978b2e)) (q (w 0x17142e486030c02 0x126a31ac62f0c6a 0x2d02330c519159a 0x4e43ec414f829e) (w 0x266e025809c8fb3 0x20ec41f826d0e55 0x29a428c483b907a 0x14542448b689387))) (q (q (w 0x22844cd8cd293a3 0x276603688a09337 0x279411588970bc1 0xf1c274422b8b2e) (w 0x11ce1e384728bc3 0x276e28c89e314dd 0x1ffe3ff84631001 0x35d24f0cce50071)) (q (w 0x33f43e649e387a6 0x163c10983b093cb 0x11ce118847293d3 0xf9c37689f3143d) (w 0x295625d8bc8943f 0x146428b82591a35 0x24ce499821a94df 0xc3a3ffc7ff100d)))) (q (q (q (w 0x23644b64a7d8482 0x236609c84b1121e 0x1f3a03fc07f188d 0xf02487c21d03f6) (w 0x6143cc43c18536 0x2a4e1e18630950f 0x4aa543ca870f65 0x22ba4cec12f133a)) (q (w 0x2f123b8c2fb0ee2 0x259c18d48af80aa 0x15b40fc89b892cf 0xc641eb89668adb) (w 0x2ade43b8992953f 0x205a55dc9af075d 0x204c40887fb00ce 0x36406d85f480cf))) (q (q (w 0x6240c3878e81b7 0x1f1c0bf87988beb 0x6f466f48179b3e 0x217a569c21f0442) (w 0x101c37b485f800a 0x8743ed432d865a 0x27cc1c78b3e880f 0x21ac47946f788fa)) (q (w 0x11ca58cc8f308ea 0x5f43c7447380ee 0x2c760848b1c964f 0x1e42599c4670f69) (w 0x32e25a0c1790306 0xc2c4264b598c4a 0x34f42fc87a70d02 0x256a185c663130a))))))) (q (q (q (q (q (q (w 0x137428c8acd088a 0x102a222ca1711e6 0x12ec185440b820e 0x1e940be87d310ae) (w 0x2c9c3d646818fa6 0x1e9c4c287aa909b 0x424228495b8cc6 0xcb24c2c4dd066e)) (q (w 0x23ba196c8f3020e 0xc1bb4445888a 0x2dce08086d2964f 0x23cc26e847b0a31) (w 0x1ea2222c8ef088a 0xcdc5c0495b92b6 0x1b9c3f24b8189ba 0x20cc3f946e78fe2))) (q (q (w 0x26a25c1c7e90f2a 0x26a636681e9031e 0x15742a181b51571 0x70c0554b8997da) (w 0x40c45d88c5025e 0x231622288f30a22 0xedc11c815110cd 0x1a0442a4151888a)) (q (w 0x23cc50b83e107be 0xc2c4274681888a 0x8e4347838502a2 0x105c5a0868112b6) (w 0xf7c1db86630cbe 0x11144798a1707c2 0x2c642224151821a 0x23cc26e85148617)))) (q (q (q (w 0x198e1ef87f2870b 0x27cc340c8cd0a29 0x23cc1ed83d509ba 0x23143d7468f888a) (w 0x21ac347842b02a2 0x137418585150952 0x189422288f3142e 0x23ca0a8ccb90c4e)) (q (w 0x11141ea89f311ca 0x285c0a888f310cf 0x23cc331844482a3 0xad404d8d108cc7) (w 0x8c450a830f0fc2 0x21043d0814f0446 0x198c1f088451092 0x12a4435842b118a))) (q (q (w 0x11144798627076e 0x28ca3f0c30b070a 0x165c2e187551206 0xedc32f87d510b2) (w 0x32545ba45c3888a 0x247232fc8f30136 0x26c32f8b7501c6 0x1e9c14f465f91e6)) (q (w 0xa7e22283b70f56 0xa7c118814f0ff1 0x153422283b70b86 0x198c1f087e10fe2) (w 0x261432f87db0d1e 0xe14254886b083a 0x18940a887e70616 0x23cc50b8cb90c4e))))) (q (q (q (q (w 0x23920a7c7f7088a 0x285c1ea814f13e6 0x53e477844511e6 0x1fac0a786211971) (w 0x404450414f89ca 0xa7e0fc82c082a3 0x23ba185c2b30329 0x25c571438596b2)) (q (w 0x14ac58545c38212 0x107400486d906e6 0x27cc19685151702 0xf540a784dd10d6) (w 0xcb622288f307be 0xea41b9876b02e5 0x21ac20e8b0b130a 0xf7c0a784dd0a2a))) (q (q (w 0xf544f9844511e6 0xcb452688f3088a 0x13943f58385142e 0xcb608486d2829f) (w 0x23cc0a78867142d 0x21320a7c4e50fd6 0x1b2c3f943859682 0x215a222c7f90fe2)) (q (w 0x20a226ec6730cd6 0x1f0a272c85112da 0x19b442a465f8272 0x189420546638cd6) (w 0x202c0c4879a8817 0x6243d1468f903e 0x1d5600083048d97 0x1e8e0a781390da1)))) (q (q (q (w 0x1dd44f347a786d2 0x53c336800110ee 0x1ebc0c387e68fab 0x211646988cc8fc3) (w 0x53c0008d790e5d 0x101631284048e5f 0x134e18a831709a5 0x2a8a365c6cb106d)) (q (w 0x60c3cf48498c1a 0x6522fac5f50f72 0x382426c2df126a 0xe3463f40e1851e) (w 0x219e54585d490b3 0x1462397c1390e5d 0xc745d448c587da 0x2594318857b1656))) (q (q (w 0x1dd43be893f0e86 0xda44f385970786 0x1d0e0fc87ca8af7 0x1df64f388dd12d9) (w 0x23761548a090565 0x20e226ec4dd10b5 0x4d40b748ef932e 0x24761538a7c91e7)) (q (w 0xb7c171895b832a 0x265e1b48a5c930b 0xfba082c3330209 0x3fc09643338496) (w 0x17400440ff81ce 0x28262d28b4687df 0x203a26ac31509a9 0x1fda50bc5f5150e)))))) (q (q (q (q (q (w 0x23aa519c7f30ce6 0x29944054a5d88f6 0x20540c087d294cb 0x53c43e8a651672) (w 0x65460982b294fb 0x296617d8a58950f 0x312a26ec66309b9 0x13cc4bf46638346)) (q (w 0x2a2e1e1884a92ff 0x2a2a571c1a11aa1 0x53c1d383a506d2 0x23be477883e9517) (w 0x20fa43cc4f310f1 0x207a054c0a91aaa 0x60441c4a6594ca 0x53c5234b198fa6))) (q (q (w 0x2aae0de8aaa948f 0x2602595c5690ba5 0xcc2465c8cb02aa 0x10da198c8cd0c72) (w 0x53c2834437829e 0x140e0a785028a0f 0x128a252c14f0949 0x53c25044a3829e)) (q (w 0x14160a785048943 0x10ea27fc14f09fd 0x53c21e443b829e 0x10e60a78438887b) (w 0xe8a253c14f094d 0x53c1d243a3829e 0xe860a783a0874b 0x2b921d3c14f074d)))) (q (q (q (w 0x53c43e4981829e 0x13660a784d890fb 0x21da522c14f1489 0x53c57d4877829e) (w 0x21ee0a7887a95cb 0x1e1a341c14f0d05 0x53c5404787829e 0x21b60a7886c9503)) (q (w 0x1e12332c14f0cc9 0x53c3a84785829e 0x1d60a780748ea3 0x45217cc14f05f1) (w 0x53c2af4115829e 0xcae0a7832a8abf 0x21fa57dc14f1875 0x53c61b487f829e))) (q (q (w 0x298e0a78a629683 0x27fa5a3c14f183d 0x53c5d349ff829e 0x2dae0a78b6a96b3) (w 0x1a4233ec14f0cf9 0x53c4394691829e 0x1c260a7870890e7 0x1caa361c14f0d85)) (q (w 0x53c3c0472b829e 0x1b460a786d08f03 0x28f24fdc14f13f5 0x53c2bc4a3d829e) (w 0x1dce0a787728af3 0x3462430c14f10c1 0x53c4824b81829e 0x235e0a788d6920b))))) (q (q (q (q (w 0xe72104c14f0411 0x53c6cd439d829e 0x2e460a78d5e971b 0x1bc21e4c14f0791) (w 0x53c24c46f1829e 0x20ee0a7883a8933 0x1b22273c14f09cd 0x53c54246c9829e)) (q (w 0x1dc60a78770950b 0x15d22d0c14f0b41 0x53c3bb4575829e 0x53e0a78ab68eef) (w 0x1dfa55bc71f10d9 0xf7c2eb8a8f0716 0x2e7e00c81a68eff 0x1bea5d2c5691811))) (q (q (w 0x30445d246fb8546 0x269c0c885690552 0x1f9c33887f8974b 0x2ea6389843a974f) (w 0x1e8a5d5c61d13b9 0x21240ca47a38976 0x16a40fb85d69093 0x2ec65d587f483ef)) (q (w 0x336a5dac3250879 0x348c3fa4bb78c3a 0xf942e58ac0978b 0x2fae200843c9793) (w 0x2fee10d8c770439 0x20b25e4c52b1791 0x20b61d1836911a2 0x1fca468c3a50fd1)))) (q (q (q (w 0x5c42f4c038cda 0x11a423786ee90bf 0x11be14482ae88d3 0x1b0a604c31d0749) (w 0xe0a361c36903a2 0x346c28c4c0d87ca 0xee42568504981f 0x19f6258867c9823)) (q (w 0x2a8a60fc5b318f9 0x8045304c218c22 0x13c4359420195b2 0x30de4b1812c8d67) (w 0x118c43688cf09fd 0x217405e4c3b8cea 0x56405a4c43825a 0x31160478c5282b3))) (q (q (w 0x257628a895d0259 0x2312619c1471865 0x1dd449d4c47891e 0x434188770dc2) (w 0x288c4eb4c4b8ce2 0x2060408d9298e7 0xbf263bc9031501 0x5040b042fd800e)) (q (w 0xbec5c84c7d80ba 0x1e160e887849723 0x2cec22886270681 0x31fe6ab880e9677) (w 0x281a4b8c9710769 0x23d639485f911ea 0x281e0ed89c91891 0x175a624c401148d))))))))) (q (q (q (q (q (q (q (q (w 0x13b44c685d51792 0x15a466285d89793 0x17bc3fa4c878cce 0x2dbc2b089668bdf) (w 0x259e18a831907ca 0x129a5b7c56b1765 0xa1c3234bb38802 0x2f2646c6670c26)) (q (w 0x1fca649c1ff0406 0x290264ac7e70cf6 0x325e3338c870a1e 0x174c2ea850f1759) (w 0x1fda287c6670ad2 0x27e46464bad8cee 0x16c432b8c97032a 0x255c3f38bad040a))) (q (q (w 0x32e63ac8194992f 0x32e42858c8d0329 0xf941f58606991b 0x143c6468c1f0a1a) (w 0x325c4ab87e7175a 0x2e9c3f3867b0fe6 0x157430f8b9487d7 0x181e1c483748a1f)) (q (w 0x1f9a4e3c23f138d 0x7e40ca4bad975a 0xc049827c991b 0x2ab2049c1e503d2) (w 0x4dc4d7831b15b2 0x7962b48bd8826f 0x17642d885671609 0x9f669785d714c2)))) (q (q (q (w 0x17b20f2c1e50c91 0x2c9c5de4aad8c3a 0x2c1652d8b93197a 0x27e2593c71f12d9) (w 0x2f665d6895707ca 0x1f9a0f7c1ef057d 0x132430b4c97882e 0x255c4fc8bac9973)) (q (w 0x1fbc28f87f0997b 0x13245ec863e997f 0x255c5d68cbd174e 0x1bb428b4bad992a) (w 0x32f630e8d6497b3 0x34d2662c4cd0a29 0x234c69a4cc7918a 0x2eb464a895711a7))) (q (q (w 0x1c8a1f5c3eb174e 0xc94298873f0e0e 0x34440ca473f8a3e 0x2e9e2b385d892af) (w 0x187c54e8baf0a59 0x192a5d6c5691296 0x352c0ca499f933e 0x2a8c3098bad175f)) (q (w 0x2d9e43b8b66992b 0x128a544c4f51511 0x29449b4ccb8802 0x84c1d98cbb003e) (w 0x26e40ca82d70ada 0xe242678c1f06ee 0x1734547865d009e 0x27142b385690c6e))))) (q (q (q (q (w 0xfc333862104fa 0x260c32b864a809f 0x5c231bc09b0116 0x18dc1d8837714e6) (w 0x22942e985b30b62 0x1884333827d009e 0x200201fcc95007e 0x1b7c46785050abe)) (q (w 0x264c407404f8dae 0x9f61f5869110ee 0x2fec3ed86911939 0xedc0278093060e) (w 0x192a027c5d107be 0x1a42049c5691216 0x18de68283b707d6 0x18dc13c888d1b19))) (q (q (w 0x1b421eec3dd07c6 0x162c09c81cb06ca 0x20040be804f1372 0xf74407879f0f9a) (w 0x192c682852b0c42 0xa2c16b89290c8e 0xfac0ca828705d2 0x24c1f183df09ea)) (q (w 0x1a42027c65b0cb2 0xb6c68287ed102e 0xf7c1f5804f05d6 0x285a027c3b707c6) (w 0x330413e8195055a 0xedc1ef828f040e 0x19742d9899f050e 0x24e02783e31a5a)))) (q (q (q (w 0x19742d985cf12ad 0x267c14386690c76 0x9f627a809b1a5a 0x13c13e80930fb5) (w 0xc8c16e8066809f 0x17d41824067901e 0x2a0436b874500ce 0x252c0ca82ad10ee)) (q (w 0xa1c2ca85b30b96 0x1d5c4cf865d051e 0x9f466087db1a5a 0xf8c1f5804f0952) (w 0xfe64a803f07be 0x13e2c583871581 0x331a01fc03f0fd1 0xd442a0406789de))) (q (q (w 0x259433240939542 0xf7611c85c684fb 0x150a2e5c4bb0e5d 0x199c1a78c611562) (w 0x173e389843c869f 0x17c22f2c5e51501 0xa0e333828d0506 0x2ea2faca8d0329)) (q (w 0x199231bc085005a 0x4fc492463b941a 0x29dc46689d08caf 0x190414482b08cb3) (w 0x1b460538daa8c83 0x582397c5610bb1 0x1542446c00901ce 0xa8c11b4551850e)))))) (q (q (q (q (q (w 0xcfe00d833e846f 0x11be321846f0c91 0x86a485c7470cc9 0x24a249bc21d173e) (w 0x13bc0124957972e 0x264e1e985049307 0x267e6848c4711d5 0x1292506c3c30a0d)) (q (w 0xd4419f4a738962 0x684397821f0a8a 0x1c1c436433f8ac2 0x29de27a83b28a8b) (w 0xda431d4a8d8116 0x2e0e5c187e68c77 0x1fc42008369094d 0x2e7e3fa84a78fd2))) (q (q (w 0x1d5c307852b1635 0x1d741f289470636 0x16946978a0919c6 0x6523aec7f30ff2) (w 0xb843c682e510ce 0x19ac3f987f910cf 0x28261f587f70ce6 0x1b3c3ed82bb061d)) (q (w 0xb9c3e183690272 0x1fa42ca87f10fca 0xb940ca875d05a6 0xfac4aa82e10f1a) (w 0x1fe450486730fe6 0x1dfa367c7f70cd6 0xf7c4b189f30e5e 0x16c432d86cf13be)))) (q (q (q (w 0x1e340ca875d1412 0x1fcc3fc82e105ca 0xfac4aa86730cd6 0x1d7633386cf8fee) (w 0xeba504cc770ca9 0xb9c3fc4bfb8712 0x275c0b74c778f86 0x27bc2c18a8e992b)) (q (w 0x29344e286670a52 0xb1c46b87e48b07 0x1fba64ec1350396 0x26de3fb8673136e) (w 0x29aa663c5450e45 0x1bba535c6d70ece 0x1fda1ddc3bf0776 0x1fe2666c7ef0c3e))) (q (q (w 0x19bc3ae87f3134e 0x263c3ae887c99b7 0x188c4e64ce38002 0x5c2672c1db17f2) (w 0x33ae04d8667125a 0x235a677c09b18d9 0x1f941f581cb026a 0x33bc0018c3503ba)) (q (w 0x33de00f801d0132 0x30d467b81dd1535 0x7400f871d0132 0x5cc67780050006) (w 0x1a4204cc09b0cce 0x88254dc66f0982 0x14fe04d8c570a7e 0xec429f80551351))))) (q (q (q (q (w 0x30d604d86670766 0x14fc4d480511245 0x264675809b0cce 0xe1c5ee83769353) (w 0x199c61a89a9076a 0x26a604c8ceb0136 0x33bc5eec0d302e5 0x14fc1da83730012)) (q (w 0x26a404c809b0cce 0x26c3338bdc8a7f 0x26a429f81df0012 0x26c33381710132) (w 0x14fe09c8a728133 0x2e7a4d4c13911ad 0x26cc3ae87eb156e 0x14f4311861f0c4e))) (q (q (w 0x4d40288221139a 0x1f940008b751142 0x14f607180090132 0x14f44968ce51261) (w 0x14f633380e30012 0x1400182c70291 0x14f400e822118da 0x218229ec66702e6)) (q (w 0x273617f817d07d6 0x29ce33682e10ff1 0x1c241d18cad0b8d 0x21b443b87070ea6) (w 0x8ec0ca87f314e6 0x1f9c12082490d3e 0x1fa41118213139a 0x1e5403687c30132)))) (q (q (q (w 0x1a7e29e80c90112 0xc3c30f829f1601 0x1fe214fc3eb0eba 0x1d443f9845b11a6) (w 0x263c3fa85e10f16 0x273606486670c3a 0x199c4698cb913e5 0x1c2464e874c94e7)) (q (w 0x18a453987f3078e 0x1fa443687070a56 0x346c28b46298192 0x13a43f983b711a6) (w 0x18a42ee89a30bc2 0x1fbc43687070cce 0x1fc2314c0c90fd2 0x129446b85951552))) (q (q (w 0x1fe425d865512da 0x1dd434989cd0c52 0x21dc34187070e3e 0x4d43f487ef10da) (w 0x17e457246298192 0x28bc3a78b3e939b 0x2d1c25485150a2e 0x1fd42008667173e)) (q (w 0x27343fc8ab70e9f 0x1fd43fb87eb0802 0x18a4311861f0c4e 0x1f94064869f053e) (w 0x1f0c04c8135028a 0x254047800900da 0x18a629e80890f2a 0x1fd43a7870d0e51))))))) (q (q (q (q (q (q (w 0x21b234fc1390fee 0x1fe2386c3251752 0x1fd434f8401139a 0x1fa438687ef0c46) (w 0x3d43ae87f70192 0x1c2234fc66702de 0x16544368cd70e0e 0x72c10987f10c76)) (q (w 0x1a7c3f282cb1686 0x2643f4875d0d5a 0x2243ca806d0f86 0x275c3d78ad50192) (w 0x199c0b781070fd6 0x25404780090c52 0x7d414f469f8a7a 0x1c1443684e907d6))) (q (q (w 0x1fa406487110e26 0x1fbc1928beb0132 0x1a7c30e861f0fea 0x5bc07a81070fd6) (w 0x1b404c87e90cce 0x14f404a808f0012 0x1cac3fb41f58c52 0x8e457d453d93f2)) (q (w 0x60c29e88450fe6 0x132c25480c90cce 0x1fda29ec4cd0ff2 0xc3c159828f11ea) (w 0xb7c0ca8241053e 0x1fe429e87e705c6 0x3d460b8795099a 0x41c3f589d70f5e)))) (q (q (q (w 0x254491800902de 0x14f60fa866702e2 0x320c28b839102c1 0x1ab438646298cce) (w 0x188c30e87ef0eba 0x18a429e87f50d3f 0x275c08380cd0fd6 0x5bc04a800901ea)) (q (w 0x199c0b88923182e 0x7d406480990fd2 0x1a7c3f5453d8fca 0x1ca41928ccc8c53) (w 0xafa21ec401087a 0x10f438a869f8d26 0x8840e586290fea 0x3d4084801d0fd6))) (q (q (w 0x25466881730f5e 0x1f9429e813511c2 0x32404c87e90cce 0x1c3c21e453d83ea) (w 0x1fac31487870fea 0x3d44eb81070f5e 0x5bc04a83eb0012 0x50c63582d11246)) (q (w 0x199c0fa80c90a7a 0x1fca0fac0990fd2 0xfac33c829f0492 0x32443681f50fda) (w 0x1fa43d7843d0e26 0x19e466d429f8132 0x23840b7443d87d6 0x1f0c2588c488a7b))))) (q (q (q (q (w 0x3252314c13511c2 0x199c66886291246 0x3240fa87ed087a 0x5bc04a86288e23) (w 0x1c4414f80f502e6 0x7d43f6843d0cce 0x5fc5c0429f8192 0x1f0c62087950fca)) (q (w 0x23840b9859b125a 0x199c45f810319a2 0x7d43f6843d040e 0x12c467146298fd6) (w 0x18a43d789bf02f6 0x230a314c1f50fda 0x199c0b8816f020e 0x1f0c31487e48e23))) (q (q (w 0x81c38888e1125a 0x326a314c29f0fd6 0x199c3148711812a 0x13fa14fc29f0fd6) (w 0x5c2314c7231282 0x1fc461586291882 0x199c0a28be303ba 0x23fc3f6843d040e)) (q (w 0x1fbc0fa86250c3a 0x2643f487f50c46 0x1aa314c29f1346 0x15cc05b8cc3062a) (w 0x240cf8013003a 0x92c0ed821f0bb2 0x1e543f98d5d15fe 0xedc62083c50786)))) (q (q (q (w 0x2643f482070cce 0x187431181f50fda 0x76314829f0fea 0x18a4004809512e5) (w 0x10f46158ab4816f 0x3d449880b68c53 0x23fc3f686670c52 0xc940fa86250c3a)) (q (w 0x1fa43fa86230fde 0x7414f89a30132 0x1f0c0bd87ae803b 0x1fb421e870c816f) (w 0x23fc00e87e50002 0x1fbc0fa86250c3a 0x2643f487f50c46 0x5ca04cc29f1346))) (q (q (w 0x1fb410386671882 0x18a604c80f503ea 0x26407a86670b35 0x1c8e000887e8e2b) (w 0x5cc3e1809511c1 0x1e54391817f02de 0x26407a86290e2a 0x187447f801d0fca)) (q (w 0x10f414f87f50c4a 0x7633381f50fda 0x2661e583cf1241 0xec41d983531795) (w 0xa7e293874c83eb 0x35fa21ec90b0b01 0x280461946258c3e 0x19b6336886c8c53)))))) (q (q (q (q (q (w 0x33b238ac24518f1 0x2f5c01f47238c46 0x4de2d381368e9f 0x1aa45fc52b0ad9) (w 0x23d605d80bd008a 0x242e69781c11149 0x1ba2359c6270d65 0x24c60ee821d036a)) (q (w 0x4ac09783610ed9 0x12242478bc28edb 0x20fc592882892e7 0x273642e8d1a937f) (w 0x1e3a500c3c30ee5 0x2bb468b4a7388ca 0xc945f54aa9919a 0x23946038c00956b))) (q (q (w 0x20365f2880c95cb 0x21b4592c2fb0fcd 0x1e2441c4b9f87d6 0x2f0e25886909753) (w 0x206a207c41f081d 0x191a20fc857045e 0x20e2207cbef081e 0x2b922abcd4f0aae)) (q (w 0x17c3e74ae589da 0x7742c6405f8006 0x111e333844697d7 0x20c260bc3c310ad) (w 0x142261acba90786 0x122c15745098a56 0x9443058ac318e2 0xe92157c18f0326)))) (q (q (q (w 0x21ac6954ac3878e 0xc3a381c7e90e06 0x288424b4c6d848e 0x1894530842512c6) (w 0x2f744604c9b98e2 0x160a5eec09b09ea 0xdc41eb8abb0a76 0x14ee18a8319171e)) (q (w 0x19a22c1cbe30fe9 0x2e3e27a8abb803a 0xece1da83870765 0x239428b8bfd11d5) (w 0x15ac67f4bfd87be 0x2d760d18b5c8ad7 0x176264ec4630a05 0x25c0ba4ccd8496))) (q (q (w 0x28b630f8a2c99af 0x2b8a205c4f30815 0x18245564ae38c3e 0xfe4d3803e955b) (w 0x111a460c4f51181 0xc642db444793fa 0x336e33887548b6f 0x231233dc67b14b1)) (q (w 0x13d43ef48c589de 0x29660ea8c448fbf 0x264a622c4ef145d 0x13d466b49938cf2) (w 0x283633c8a0c99af 0x4123d3c4bb0f4d 0x8145f54105862a 0x17e0c7805e97d7))))) (q (q (q (q (w 0x245a5fec4ed17f9 0x45c649178552 0x168633785a0971b 0x1b0a42cc31510b1) (w 0x13bc5ec46c38002 0x2d362758b4c97b3 0x1d3a504c0011411 0x12444b9474f934e)) (q (w 0x287e2758a1e92e7 0x1dda542c66f1509 0x187c5c447778ce6 0x2cee0818b3a9713) (w 0xcfa17dc2fb1ae1 0x1c314433f848a 0x156e30e855a8c53 0x29f2487c18f121d))) (q (q (w 0x19dc0a74a7d87d6 0x18d633986348cef 0xf8404584f50761 0xbfc1f5830699c7) (w 0x33962778cc4860f 0x245a11bc61d046d 0x19cc3784917831e 0x19c63388a088ce7)) (q (w 0x15d229dc6670a75 0x13cc59d45758cf2 0x28262778ca88de3 0x243a503c08f140d) (w 0x144437b490f847a 0x15ee257857a8a23 0x25da37bc4ed0efd 0xabe4c68a61055e)))) (q (q (q (w 0x2df23bfc5650a51 0x217447349778aca 0x1cdc2274b3b9796 0x2b5c65883350006) (w 0x242c564444f9472 0x19ac40447379a5e 0x15d43e94a39900e 0x172c3e647d38f9a)) (q (w 0x1ef2564c83f1002 0x33ae43f83f31536 0x21f22f0c5450bc1 0x1bf23bcc87f0ef2) (w 0x12bc1f94ced88ca 0x33be21885070a0a 0x1da40ca856118cd 0xa7c54a8c3e8ed3))) (q (q (w 0x6540eb8beb0b5a 0x31a42c7429f8a4e 0x75c44d823f0bae 0x167410e45ad8b52) (w 0x10fc2e9489b936a 0x16442d3804f0bae 0x164627187f8887f 0x1fa43f88a930fe5)) (q (w 0x65449e830e8ba7 0x26d60eb8936927b 0x226c3a64a93832a 0x20dc477863a9137) (w 0x26fa054c0a9103e 0x26fe41488570f7e 0x2a9254ac3690745 0x10fc58d4a5194a2)))))))) (q (q (q (q (q (q (q (w 0x1d965798764887f 0x20a2552c2051549 0x2b6c66c4af3895e 0x87a5f5c18f0a52) (w 0x10da009c0130022 0xf0c2104cd9864a 0x3262210c5c90b8a 0x1a541f08ce3196e)) (q (w 0x2cdc28d4c9989ea 0xde01b80f28a37 0x3012079cb971745 0x1fba59bc42310ba) (w 0x5f43cf4ba399b2 0x205e40b87cd101e 0x762595c5a71655 0x2540114c058c1a))) (q (q (w 0x1f8c43040238202 0x141c1de84bc8fc7 0xd2c0f843bd8a06 0xd2e215813283e3) (w 0x12f669583ed1551 0x216042802d00c1 0x13346628a2f13e1 0x2d344f98ca493e3)) (q (w 0x18741304a2f95da 0x13a437f85c884c3 0xdc47546ff8a9a 0x13340c882a714d2) (w 0x26da01bc4c9098a 0x131614788ed0d5a 0x17461ad85d10ae1 0x1462554c00312e1)))) (q (q (q (w 0x2adc4b64ca589de 0x32de2cb8cc8956f 0x23d2664c4ef0a29 0x290201ac253006a) (w 0x74446b48f58c12 0x290617387e683a3 0x2dbe2d28ac516dd 0x1fca416c5451059)) (q (w 0x9542b54cf78cf6 0xf761e383dc8ad7 0x8d22e3c22f0b8d 0x8d643e887f0962) (w 0x2aba5cec5dd1739 0x2abe243848d0c3e 0x33ee4c6838f14c1 0x2e9a09bc319026d))) (q (q (w 0x2cb24d7c31b135e 0x36a596c92911ea 0x6c43234ba78a4e 0x5e43e641b18c3a) (w 0x33fe231887e99fb 0x2aa2688c9370049 0x26c1108c570042 0x233428b402189ea)) (q (w 0x315e38383a69553 0x96e697890b04b5 0x2c6a596caa51659 0x2fb258dc5a5166a) (w 0x6d64ea898d036a 0x27561f083df0f25 0x255c49489f91ab1 0xd8a4abc6090c3a))))) (q (q (q (q (w 0x287418d4363838e 0x12bc61d4a1d989e 0x148e0168522966b 0x345e041810102d9) (w 0x21fa078c00701e1 0x172268cc3c5030a 0xd7c45b4d1b84fa 0xbba2b7c56f0ae6)) (q (w 0x5c4d545739926 0x1e6426c88149357 0x22bc2c74d21901e 0x287c28c48af86e6) (w 0xe545344a1f89d6 0x267a691c5191a12 0x1c7c252499f89de 0x34be1178b669a5b))) (q (q (w 0x2f024f6c19113d9 0x17c25e0ccb10346 0x5b22f8c9d31436 0x30f250dc14100fa) (w 0xc6a658ca0703b6 0x11f428c4d318766 0x175c4f481e29a6b 0x31d41b885a703ee)) (q (w 0x15a40f241e387ae 0x7de19a8d3083cb 0x2d6202fc07d00bd 0x293c39a85ff0a42) (w 0xdae1b583690d0e 0x7c0ed876b0b75 0x22420edc5490442 0x5aa290c7e70056)))) (q (q (q (w 0x29604a8101014a 0x188c5d389b30291 0x13cc67845698a4e 0x20dc55b881e8bff) (w 0x19343378cea8c47 0x9f4497466f8192 0x11ae2a9846a84fb 0x288c343c5ff0011)) (q (w 0x290c4fc476b963a 0x124443848918a2a 0x8a414b8b6693d3 0x2e9e6078516956f) (w 0x7c212dcc1f04b5 0x2a1454d814f0d56 0x248a607c4c110da 0x199c2a849238282))) (q (q (w 0x31d605f8894983f 0x23c254dc3c31535 0x7d428c4ceb89da 0x6ec4994cf189da) (w 0x18542174d31831e 0x185624f83a0885f 0xcfc38a85610c65 0x6045e14561848a)) (q (w 0x7f62ae81fc8e2b 0xf564f983d517a5 0x19da4e6c9cd1089 0x18b40a74bc38536) (w 0x185a316c2ff07d6 0x34c42ec4bd391d6 0x18c62a286309a73 0xfda070c0e119b5)))))) (q (q (q (q (q (w 0xe3431084eb16f2 0x2edc1728d6696f3 0x1c6c6288ac09a7b 0x1c6c3198aa08e37) (w 0x134a319c8990176 0x11bc37a471b85d2 0x23840b546f588b6 0x13ec21a84a29543)) (q (w 0x12ac2568920886b 0x185630a84fe8947 0x3c663e842701e1 0x19e63f986790fd9) (w 0x306a2a1c61f0a85 0x19d42834c1b89ea 0x131c5108d2a8ceb 0x269400b809c9a93))) (q (q (w 0x26f26a6ccd316ea 0x1fe26a7c3eb05a6 0x19ac3fc4c039806 0xb341f5466b8fee) (w 0x65412a897a9aa3 0x13761f584dd059e 0x1374154858907d5 0x13766a783eb1aa2)) (q (w 0x353c6a8878d1805 0x13761f584dd061e 0x199c32585d10a31 0xfac1878c0b0ebe) (w 0x137626e89bc8b13 0x1b3a2e8c9a712a9 0x1b3e1f584ef134e 0x2f5444e80d919a5)))) (q (q (q (w 0x1bb424889da8ebf 0x27dc3f4489d99c2 0x2c7c10287c30f4e 0xaa43f881950ff2) (w 0xfac2f584dd0cd6 0x1cfc3fe497b850e 0x152c3f586f7076e 0x25e446486e50bae)) (q (w 0x28e45d888030a5e 0x28e41548195040a 0x17ac1f5828712f6 0xc3a372c3eb061e) (w 0xfac372873f9846 0x2e243f746e58cd6 0x1b945d885dd0a5a 0x1b9633582070bd6))) (q (q (w 0x13bc03683df0761 0x1e8c35f87e906ca 0x1f943e181390f4e 0x1e343fc82cd05be) (w 0x137437282230fe2 0x1faa1d8c3eb0bd6 0x1b3c1d844dd89d2 0xfac2e883b08d9f)) (q (w 0x100425043b18d9e 0x1b3e3ae89dc8ba3 0x150a372c3b11465 0x22423aec61f146a) (w 0x1e8e2778c011a76 0x1fa41db80770d85 0x1e541188ae51802 0x1fcc3f284ef0f46))))) (q (q (q (q (w 0xb4c1d886790fe2 0x2dd2361c6e507d6 0x300a071c0e30292 0x14521d8c3b10d86) (w 0x13c2d589f90cb6 0x2eac2958c0115ca 0x300c27783b11716 0x2b041518a7a809f)) (q (w 0x269c45b8a250b12 0x2e2c29583eb126a 0x318a2c4cbb10bba 0x162633485890c7a) (w 0x14ac0ca85a90a35 0x14346058b9b0546 0x162433384ed0a16 0x17741f58935134e))) (q (q (w 0x16a45e4450b9762 0x1734284424f849e 0x285416685510aba 0x81c333824f032a) (w 0x17741f589350762 0x142c683424f9762 0x13e1d8804f049e 0x19aa127c2670579)) (q (w 0x2d1447542bd809e 0xaf41d884ef12d2 0x142e0278a328a13 0x2d843fa45098a12) (w 0x142445183ea8a1b 0x28ca284c04f0cd6 0xec402783eb01da 0x22fa28dc2bd0a12)))) (q (q (q (w 0x142c4b38b6f05a6 0x13c28482bd0a36 0x13e1d8820707d6 0x19e215ec255152d) (w 0x269c2f543b1809e 0x25541f5804f0762 0x199c228404f809e 0x1b3c4aa43b188aa)) (q (w 0x115600e87da88a3 0x13bc33c4509809e 0x269c284c5090cd2 0x24da285c3eb08a2) (w 0xc3c49a8b011a96 0xfac02787db0492 0x142e2858c0308a2 0x114418781f91601))) (q (q (w 0x1f6c1f582490a16 0x38a027c509009e 0x1d6a1f5c8a1134a 0x3532228c7e91826) (w 0x2f12284c2cf16a2 0x126c3fc84bb1892 0x4d434a87eb1a3e 0x43448682cd0a12)) (q (w 0x13c01584ef0296 0x2b345a887b68a13 0xb3427782cf0a12 0x291c3ba8b068a13) (w 0x142e02788770f02 0x368228dc2011091 0xc0436445898c3a 0x1d4c2a983bf0b92))))))) (q (q (q (q (q (q (w 0x3052180c04f10ee 0xc0c14982991646 0x8ce3778233009e 0x2f0418c85cd1581) (w 0x2d6c39185e9081a 0x142dc81a31476 0xefe29384f30cce 0x2e522dcc1d71135)) (q (w 0x111c5968a510aca 0x159627986670c12 0x173627b80250f5d 0x17340bd82d10f85) (w 0x173627b80250fc2 0x1e643468d5d0329 0x339c0c381850012 0xc2a2f4c7af140e))) (q (q (w 0x17a467389191392 0x2e6416789088617 0x272c68988168bd3 0x5ac1648143043a) (w 0x22164c4f70202 0x17a467382c9140e 0x9bc2e682710616 0x28dc2a3882c84df)) (q (w 0x4ac0978557038e 0xac0738ab90d1e 0x2acc0368089042e 0x33a46a281950426) (w 0x5145f188fb01fa 0x199c27a84f3000a 0x50c02d4271809e 0x884569816b1322)))) (q (q (q (w 0x240d18101043e 0x9c451d8ce70a52 0x9bc27b84f3140e 0xb5440b405b8cce) (w 0x13cc62a88fb0112 0x13dc02d89510b12 0xb34167895a80b7 0x1cfa02dc05b04df)) (q (w 0x1f841688279048e 0x943f0405b80b6 0xb34543427189ee 0x941688279059e) (w 0x16e02d827109ee 0x17dc39389030b21 0x14042ab864509fe 0xacc1cf845b0382))) (q (q (w 0x13dc49a88dd0552 0x199c16f8bf5009e 0x13dc012827189ea 0x1f0c3d387e48593) (w 0x10b43f887f9137a 0x16c3ed84f50592 0x943f084f7004a 0x9c405b42c989ee)) (q (w 0xa943a440b78fc2 0x17b42948c71131a 0xfec3d285f70b2a 0x29243ea84df0ce2) (w 0x1a3c3cb87ab1aea 0x13dc17f81890d96 0x23e427a80b70592 0x9c6027805b0cce))))) (q (q (q (q (w 0x18c4392843309fd 0x12bc1e288771496 0x204c40d879906d2 0xc2e02784f70d1e) (w 0xb7c22d826d09fd 0x6542ab8725176e 0x247411d824910ee 0x23e4138830b1732)) (q (w 0x13dc27987eb09ea 0x13c05b82c900b6 0xc2e1238b9884e3 0x183430582510329) (w 0xfec22d843884a3 0x1c3c12885ed0362 0xabc55c85290f0e 0x20520d8c04f0cce))) (q (q (w 0x1fec0d884af0faa 0x6c668288131036 0x200c3fe8a011009 0x315414142519012) (w 0x65458c8589199e 0x13dc2798a01102a 0x202c5798670855f 0x90c04482af1b52)) (q (w 0x88c1258251047a 0x9c41858d0509ea 0x94602d82c9016e 0xa943068a290841) (w 0x13c333819510ae 0x2ce422d8588855f 0x208c54881951096 0x21dc3a982af04a2)))) (q (q (q (w 0x88c1258243047a 0x2dc138830b1a0a 0x13c27a805b0592 0x17f428e8a3a84a3) (w 0x2d043e18265199e 0x1fc43fc87e50fd2 0x13cc3f581b10302 0x22410e81cb0cce)) (q (w 0x13d412886650e8e 0x2dc138830b1a0a 0x6c6027805b0592 0x2384136843509fd) (w 0x2cc05c8013076e 0x4d417e81e903f6 0x1c7c0d880f502d6 0x87443b886d0e4a))) (q (q (w 0xc2c682808904a2 0x16c16480b704e2 0x13c27987eb09ee 0x6c60278d1a816f) (w 0x13c20085f916b1 0x94658b83a283f7 0x3012132c2b70989 0x130459c42718a4e)) (q (w 0x1fcc3e187f90fda 0x1bec67042af8fd2 0xade31084eb08fa 0x1fd2164c61d0fe9) (w 0x149c3fa42fd8c1a 0x10862ee86188617 0xc22216c5dd0a59 0x13c1814309809e)))))) (q (q (q (q (q (w 0x9d62ee82748607 0x140a21ac04f0a0d 0x18243fa4501809e 0x141e30787f48a07) (w 0x1fd2293c04f0c5d 0x177420844098812 0x14b6027864e8823 0x17122c8c04f0ca9)) (q (w 0x13c32845c5809e 0x141602785048b9b 0x194a27fc04f09fd 0x182c3fa45e9809e) (w 0xc1602783048bd7 0x1fd22e4c04f0b91 0x177429545ed920e 0x17f62ee8a048a57))) (q (q (w 0x1ce2304c04f10f9 0x2b143fa460b809e 0x16de2db87f48c1b 0x21ea307c04f10ed) (w 0x13c3414619809e 0x18be02787868c3b 0x21b231ec04f1501 0x13c332464f809e)) (q (w 0x194e0278a488ca3 0x1fd232ac04f0ea1 0x17744c4465b9696 0x19ae57487f48ccb) (w 0x2cfa338c04f0f15 0x13c08a46798bba 0x157e027855e822b 0x1fd230bc5dd0c2d)))) (q (q (q (w 0x13c60c4683989e 0xc4602783108d87 0x21fa0ecc1d90fe9 0x2c343fa46cb809e) (w 0x1b962ee8c9e8d9f 0x2f3237dc5dd17f1 0x13c53147398bba 0x1d460278b588e7f)) (q (w 0x1fd23adc9390fe9 0x13c5b54787987e 0x1a4602786908f17 0x1fd23ccc5dd10c9) (w 0x22e43fa47a590a6 0x1f564a887f48f4f 0x1e023f0cb5b0fe9 0x13c2bc4781809e))) (q (q (w 0x204e02788608af3 0x1fd240ac9290fe9 0xb143fa48239476 0x20b60278b80858b) (w 0x1fd2424cc2d0fe9 0x13c46b48539116 0x1af602786bc90c3 0x1fd2104c04f0411)) (q (w 0x13c1e442f185e2 0x126602784988793 0x1fd241dc5dd1075 0x13c4c54865929a) (w 0xe76027839c90db 0x1fd22adc55b0fe9 0x13c36446d58daa 0x1dc602787708d93))))) (q (q (q (q (w 0x144242fc5dd10bd 0x36c3fa45118bba 0x21de4fe87f481b7 0x1fd243dc04f148d) (w 0x13c2e5440b8816 0x2aac3fa45cb8fea 0x21fe2ee8ba490fb 0x3042445c5dd1971)) (q (w 0x13c624489b809e 0x22fe0278b669173 0x1fd246bccbd0fe9 0x252c3fa48dd955a) (w 0x101620287f4920f 0xbea3aac04f0ea9 0x1c8c3fa42fb809e 0x1c36027870c8e47))) (q (q (w 0x10f211bc2370fe9 0x13c31d443d809e 0xa0e14187f48c77 0x331a314c5dd0c51) (w 0x13c64e4909809e 0x24660278cee921b 0x103a223c4470fe9 0x1774501440f8bba)) (q (w 0x24e62ee8bee9253 0x1fd24a5c5dd12e5 0x1de24a6c04f1592 0x13c2f24779809e) (w 0x178602785e08bcb 0x1fd24a8cbcf0fe9 0x13c11a4955954a 0x256e5b787f4846b)))) (q (q (w 0x1f8a14fc29f0fe9 0x13c4d447e3809e 0x53e027814e92e7 0xf7237fc04f0dfd) (w 0x13c3c243dd809e 0x23d647a87f48f0b 0x1fd21dec04f0779 0x13c55b426184c2)) (w 0x255e4ab87f492f3 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,516155),(9,96768768417927),(14,2023599),(16,1053968770534858922),(17,7305698874393506152583),(18,123160269013145),(20,1892567),(21,1531967),(26,524949448326762068645235622033),(27,9335065932722179743897),(31,1139547611097399374),(39,129),(44,15717511525130361974661126),(45,623997044398274253959027499041),(47,792728652374745227),(48,6494033123002691993736),(51,139103322177681),(58,12322888955985366491143),(63,1058442681200550027),(64,7674777866107433869448),(66,53199193202678539496857735),(67,968388282986668167),(73,74357498236005668575912142),(76,1747449987371507729),(80,1085473625149374617),(81,370240508544743051130977787889309098033158),(82,837765748428578951),(84,623994323983093682368382746666),(85,114910240563337),(91,76171514208773712640745505),(96,64684394240824845022716050),(100,63),(109,1108009763550158962),(111,703177749083817277195007696902),(112,517282371890586984194557086910195232628768),(113,1013412181209890954),(118,9335137998015349399721),(120,8117544759873206624395),(121,9187586561772730458265),(127,7969961800084342595720),(130,9076798001593365766279),(136,673497714993779046120530518030),(137,124526480408516941180502096),(138,106691098182756692148879389),(155,75264524660122166715080909),(167,35738289111072),(168,123705326944391),(172,66800826086393288456257672),(198,222104838832168),(213,222655064268806),(214,891425031574052344718489616454),(216,508963937866727472),(217,9298086833846011830353),(218,75264709154592199297220782),(228,1058448729185837225),(232,576519580135317530),(236,1121530463406276722),(237,4990044759108370479032292644937870),(240,614085967227576838220386844820),(241,72846451601408981753872522),(242,9187586566721338212521),(247,1414190210337841178),(248,5760432135305891026069159831379994),(250,8191349783555661750414),(251,69823657405504043890573454),(253,4612231017210795712574),(254,76171514199766513923522731),(256,1121528813870252205),(260,871584748658467005220858331168),(261,623988277804297955955510034580),(263,91277847263391892178780174),(268,70730351639595781023146126),(277,4237642543515028428393852329292736487647207468),(281,4237642536536581450522740695042061408007602228),(282,62265435742876078438858784),(283,1121523863517569138),(295,1414193508872790042),(296,826970243478623977606033326094),(301,76473450479729097831727248),(302,68009899714159784504950952),(303,1080969475564880016),(304,75264635363109005289914482),(306,931005871429888224074912694385),(310,138553498763357),(311,106115422871705),(312,1121529913650503861),(314,98968060182643),(316,702645114417979425),(317,7504798598752878612143434870915144),(318,2596457950851410545183517164601392),(319,846782119958073996655630303238),(321,122609640841330),(335,5030646719237857898196177545134194),(343,76171182081796595289620542),(345,136902151110825),(347,9187491976833968545937),(349,9335137971074227364009),(350,132504104542361),(351,172627285327898),(352,1035929630933377194),(353,1414162721943142426),(354,1139547610694869106),(356,16712130674),(376,9003029044094077141106),(377,7084252339176946802713),(378,9298275989428407902297),(380,5050916748228279694518374927654944),(381,1441231049958219808),(382,136905640812658),(384,299615644908448921279753863201),(385,1441187619047669808),(386,1441187619047669792),(387,1441187619047604256),(388,11806208975238511067168),(389,129208120270962),(390,122056999026823),(392,2332739578539458082275106189066272),(393,179775788908616),(400,98967791927438),(401,864776896872423488),(404,104576326562176978068389894),(405,846849518089030855946956030024),(406,14430101639),(407,132505044328583),(408,73148535495879095664435357),(409,1085494517279613073),(415,72846304045474638944657577),(420,102816350888050),(421,8154433775209471484040),(423,5030631862748276263157399928823974),(433,128102769434758),(437,174245343383684301577612462793498346799110),(439,12175328513094859710491),(448,1108019662846050418),(449,9335174030110903369933),(450,702645114417717281),(462,871585959134056320822714048544),(463,136902151053457),(464,1504246261309063238),(465,1504246261309063182),(466,1504246261309030414),(467,1504245711217672206),(472,972895731106496662),(473,999912930488664206),(477,1837530776011939919),(478,123323420671523352985853984),(479,601709892007997351097886171271),(480,299615645461891771488432029721),(484,2515318406800869481697668424515616),(490,71032693937111062030180550),(494,13577312604387052888081),(500,132506721984685),(501,8301998705754607124622),(503,707145415577936006),(505,9298122867041077305433),(511,12618090917005236035663),(514,15101255794),(515,96768432914478),(516,117112149532786),(517,118761685409906),(519,9187586550226515804275),(520,117661905338483),(522,122056327938187),(523,136349642924089),(527,9298239982621621100591),(528,1135041810500321395),(534,15705333875),(535,75263749811297729922900116),(538,1585320401054597152),(539,1540279456911474758),(540,1540279456911474710),(541,1540279456911376406),(542,481939041164967978),(543,9335137998015013961908),(544,96768768524427),(546,76171182126769912890646554),(547,1099002568859426930),(551,609136323133418078730930741422),(552,7600927852064342925327),(554,2023470),(564,1837521980254421017),(565,2454451368228132777430305919533073),(566,12987052816778924777545),(567,75264709114048804916887704),(569,37783101309046414865981457),(572,119311441690777),(588,4169432578454475628561),(590,9150593986187239162008),(592,190221686292554),(593,213311766110280),(594,190221686226970),(595,12766200854577230307354),(606,1121520017172832401),(610,931005871429888224074912858225),(615,139103053611165),(617,138553499295945),(618,123160135016604),(619,138553499295900),(620,12987016787981636993041),(622,12323388868188455952398),(623,68727262158910),(624,100949106403997718168330257),(625,208915598835809),(626,104581381609634144050708506),(627,12322861933837510909966),(628,12322888959833724805134),(639,1585320401323098192),(640,1585320401323098144),(641,139104933027954),(642,1585320401323032608),(643,139104664330354),(644,41875550202667429208070032017225654297),(645,4612203982966231621658),(646,8707921675711766184050),(647,75264524642109967430238414),(648,9335065930524633210995),(649,8892344075504718643412),(653,75264598474125007254061224),(656,1572927),(657,7969745625102869995655),(659,1693419988130267224),(661,15436898419),(662,1711436585663037532),(665,16980123676),(669,1112521614883938509),(670,122056328003718),(671,1558298802350678045),(673,1121523866068074662),(674,22482518078),(680,136905708339381),(683,1080987069696835665),(684,13355960682153647923242),(685,5132066192176010650078611258933362),(687,3383355),(688,72846451641945226757922985),(690,626472924476831505361627889844),(692,8966176092741350686875),(693,8892344070006086574249),(694,9335137998015013798062),(695,9150634525732053311656),(697,76170001346049696297263240),(698,4169401058206027333664),(700,114860718573297562074570778),(701,74357460865073831067000911),(703,1630433370859986986),(705,842266599142613106),(708,1121529912375025817),(712,208915598770268),(713,16577781874),(717,122057535963281),(718,9298240006267967250602),(719,33853944816845430664527916),(720,4612208489316651565088),(721,37480832969660159670714408),(726,1085496716638412973),(727,1058458625931321514),(730,9187564032779745624237),(731,9335133493865563725938),(732,76171182131347189663129773),(733,74357461319992925412966534),(736,71032878404550149320851595),(737,118211392782471),(738,1657386792527921200),(739,111225898279994890608189487),(740,1657386792259289136),(741,1107954235460771869),(742,208915598835820),(743,1932092074401251350),(744,1558308699163517002),(745,12323506033805235068998),(752,34155954825249060804501518),(753,76473745677178271937659064),(754,522480784197009458),(755,76473745650166570851860680),(756,208915598835804),(757,136905641074802),(758,9187451427393482580082),(759,124259780698226),(760,74962477708687493511463058),(761,138553297805468),(762,1085481872359063724),(765,103371422682229364935557142),(766,76171514222283411542409331),(767,14429692051),(771,121509860958346),(772,436899747295903776),(773,34156139369264188121284678),(774,1139540463198052466),(775,3383358),(778,7140235163120835915633900621783110),(779,9335169526510537777267),(780,544999332492329016),(782,3539006),(785,579423645832091459789945028634),(786,1121528813870317752),(788,129205166760051),(790,4464639044722836881440),(791,3440702),(792,4722848412015541141566),(793,12354813716811362391606273233828898603806628826199012133707918),(794,62481180038146773838015939080303616017),(795,7674638264415126954119),(796,1013431426757615773),(797,486447588930207786),(798,3407934),(799,76473745654662473696542925),(800,1103501218603802792),(807,3506238),(808,3473470),(809,481935743167094846),(810,114860719424487788795879453),(811,122056328028307),(812,1085491220153868441),(813,1062978720179503218),(815,10469466139),(816,74961702850856957110714520),(817,1040428282691068039),(818,9298280544710786883699),(821,9076897086833354768498),(822,235303877877822),(823,64683287418149527574151200),(824,4243215056099166773310),(825,4464621029226359275576),(826,12987052816778656350240),(827,544971293200941088),(828,9335169523761758806131),(829,1441214007527989280),(830,3579028674007930372125),(831,213856219643910),(832,1013431976446197917),(833,1058472920589443186),(834,220457719136328),(835,118208037208198),(836,224851335921670),(837,224853617901608),(838,96218610016391),(839,8265069192107898028065),(840,436899746759032864),(841,3547451),(842,1135030816055304348),(844,79167052029977),(845,136347831410803),(847,238048227180570),(848,3186967),(850,3350807),(853,3514653),(854,136353804386393),(856,3350817),(857,1040450275608486038),(858,7453326875124634099821),(859,3187015),(860,136349576077401),(861,3350823),(862,2914878323463230324753),(863,3947868970543292301326),(864,3481903),(865,11806208973589042167833),(866,3547439),(867,3186995),(868,544992735422562360),(869,436897547735777312),(870,8633913992245169733770),(871,76171182131349938308202610),(872,65591937160266257146192015),(873,13892763783),(874,76473745650164369412382834),(876,1040450275608510671),(877,3088705),(880,3547457),(881,222656742391880),(882,7121285479051029528691),(883,1414258938337419290),(884,1058448728514674830),(885,8670987641421523443850),(886,123709286916241),(887,224306009833544),(888,65289927305010855409819782),(889,139101174431889),(890,609136625290950872262014345303),(891,596757829582516449792287637680),(892,3187019),(893,842269347921617011),(894,563003285641347104),(895,299615645461887276137289482254),(896,1117015867252736089),(897,1121520016501743694),(898,3481935),(899,3514703),(900,1504330932227276814),(901,3383639),(902,3800425643785434152982),(903,3449175),(904,122060220522631),(905,3514711),(906,4722803376018327846941),(907,279803768429039432424491483185),(908,3416411),(909,1008927826056224925),(910,96768768532615),(911,3514715),(913,1058473471284396146),(916,12618117945200002408470),(917,563016481593065534),(918,130304208887976),(919,1085494517749383337),(921,13208413754460270772294),(923,9335137998013805895860),(924,121510196109427),(925,3449191),(926,111225640025575111036100625),(927,414371851608121373),(929,122058274357419),(930,3416427),(931,3481963),(932,132503232192687),(933,128656552321179),(934,1058470171071824010),(935,9335174030111171772494),(936,522480785270915134),(938,1441187618846343200),(939,1139544862318485724),(940,139104060407989),(941,1139547610090455154),(942,9187523510829667721390),(943,123707541889203),(944,3449203),(946,8855364982672240386129),(948,74357830295416143441461423),(949,122060220375185),(950,8154379716068944035988),(951,123709823770769),(952,292764765259038737),(953,4612194984014522073136),(955,4464621029225822404656),(956,623984045235574534627597467680),(957,6789199049178161004692),(958,4612194984015327518746),(959,1121524965713928361),(960,3959832602),(961,8523395675534191083655),(962,481917599077490714),(963,76171477328791963172225138),(964,8855401009271242760281),(965,35738087718944),(966,132504104632497),(969,1080969473349263407),(972,9298280536463375671411),(974,122059683504267),(977,139104932864145),(978,14430101618),(979,1139547610493157490),(987,1080981022584717456),(990,7895909108658951888924),(991,1135035757279961163),(997,999901383535984811),(999,53198934853679317580349574),(1001,594278924458661462384822190108),(1002,1121511768487010418),(1004,1134992876326314011),(1006,12322934001327489499206),(1007,113809789468811),(1008,9076816013242089488498),(1009,8855220860884947025952),(1023,9150593984536695742522),(1030,103371053648268698405306390),(1033,35738289045536),(1034,1139547609419415666),(1035,1008911880117420065),(1038,91282090217190828674506779),(1041,9076816015440575873138),(1042,123709018415257),(1045,1008923428546789520),(1046,436893148279734301),(1047,132506252443793),(1048,7896134288640320413774),(1049,13577312602188029632529),(1053,76171477229674284100354110),(1058,8892344075504785752221),(1060,1058472919582457970),(1062,1121528811319820445),(1065,9187537021625127215218),(1068,1117025214175879373),(1070,14832836817),(1071,9076798001589473304691),(1072,3959767066),(1073,136349643186265),(1074,1099007517198532722),(1075,139104396083393),(1076,1058473471284658290),(1077,123709286916303),(1078,3579064712150798041117),(1079,12416393279),(1080,8302034751046783672473),(1081,4464634545523806371902),(1082,83022926962826),(1083,1761394),(1084,74357424381469331744735432),(1085,50583038312474),(1086,76473745650164368942637170),(1087,9187586566719794389107),(1088,95668787273871),(1089,74962477695182193261347014),(1090,119311240405195),(1091,1558298802887548957),(1092,8855446014478036377617),(1093,9335169526510873321587),(1094,66496713050082214058999942),(1095,12987052816778052313120),(1096,1121520017173348497),(1097,815243352043864208),(1098,4206091864026900660242),(1099,1711436585998581813),(1100,109962371203209),(1101,1585320400450592800),(1102,616562149832781928407183270028),(1103,37781330205425513064038426),(1104,15100723342),(1105,139101174399144),(1106,1139543212648366288),(1107,8486295003659689410694),(1108,1139543212648317130),(1109,869296444452176025),(1110,9187491964736656015496),(1111,8707921670763091452043),(1112,132504104665263),(1113,842269349062525062),(1114,3121505),(1115,132506252411087),(1116,517964540521463834),(1117,14429659278),(1118,10268893270),(1119,292768064398032928),(1120,13892968602),(1121,80273946492974),(1122,123709555286161),(1123,9597206574),(1124,1121528813467541680),(1125,74659323790468362500513928),(1126,123709890822301),(1127,3514721),(1128,1504315530608689166),(1129,1139543211977195736),(1130,139101174333608),(1131,9335174021863425343602),(1132,34156102444237646553415709),(1133,3416379),(1134,1139547610090717298),(1135,86322065850502),(1136,10537361542),(1137,1826894),(1138,139103322177743),(1139,1040449725382910154),(1140,139103322103961),(1141,139103322218696),(1142,106115288629401),(1143,9298240005718076661856),(1144,1013431976714690713),(1145,14899396635),(1146,9335174032858675486834),(1147,1062977068361654384),(1148,1523775),(1149,102814606057614),(1150,136353803935833),(1151,136354475982937),(1152,2892119),(1153,3416445),(1154,4612122918174683807776),(1155,1139547610493419634),(1156,3948067150369588371518),(1157,1139543212648169641),(1158,12987052816778924843040),(1159,6457139632106493821062),(1160,122059683479691),(1161,122059683750027),(1162,123705326796878),(1163,1121528813333258409),(1164,106394769969700992501547040),(1165,106115288473658),(1166,106114617516185),(1167,999901931412439118),(1168,213310893555784),(1169,122057536020619),(1170,122056126701715),(1171,122058341294227),(1172,842266599142604915),(1173,999883239177895994),(1174,12550627462),(1175,911161652310523858267926855728),(1176,1058448728514699406),(1177,8633913992795529773222),(1178,136905372475561),(1179,1035924683063902376),(1180,119311172780147),(1181,7708107968796173888456230609363006),(1182,70729281728436757157241004),(1183,3383631),(1184,2892111),(1185,7969898747490334834833),(1186,1108009767241400434),(1187,1013431426219999344),(1188,9298280537558256320614),(1189,9335110970919087186035),(1190,76171403442714484688175200),(1191,123706803404945),(1192,9187586558474799693938),(1193,9076883578782177681577),(1194,1139547609687761010),(1195,76473745564587181741637746),(1196,995414277253963912),(1197,76473450479738444485828722),(1198,557140121031213908621675118728),(1199,842269899086766219),(1200,9150670557827942449320),(1201,132505715417264),(1202,3481969),(1203,76473708761182573151494313),(1204,1139543212648267957),(1205,15772237997),(1206,1558304301116940314),(1207,1414189110826254383),(1208,8634076139426088599690),(1209,3959767069),(1210,792727552393306248),(1211,1139547610560651451),(1212,2398355978600413659161),(1214,623996742093032377854448730280),(1215,14429667481),(1216,562985691710357536),(1217,14966702233),(1218,106114617417881),(1219,8191322756459936202887),(1222,1121528814205984944),(1223,16712130646),(1224,98967926169768),(1225,12987016787981905428497),(1226,8633918497494601515146),(1227,13356005721448725102671),(1228,1117028512710705267),(1229,8301962670360115675270),(1230,55616786497414924738887814),(1231,139103321661585),(1232,16577650802),(1233,16576823382),(1234,117657945956491),(1235,139104932995265),(1237,999913480378310791),(1238,13651153631026661179442),(1239,9187564032779678744752),(1240,8191291231259390566534),(1241,129207784136843),(1242,8671005639326553186472),(1243,13873068562588591915064),(1244,1139543212648317098),(1245,1058448728581857422),(1246,128655343083563),(1247,827020117424760866123138695182),(1248,1085463729074913426),(1249,1013431975909359769),(1250,16712130787),(1251,1085495065290580110),(1252,11745468558),(1253,96218677321870),(1254,8892344075504785424541),(1255,8633913992245169840270),(1256,1085491220154384537),(1257,12483715218),(1258,8301976199303757439023),(1259,10268893322),(1260,15100723215),(1263,1085491220020134095),(1264,8892123369431062618246),(1265,9297807593624872656977),(1266,9150593952648576835612),(1267,1711436585461702748),(1268,9187491980682259144857),(1269,13577366650333239574576),(1270,1080969475833340048),(1271,9150670557827942711496),(1272,9335156006915696853149),(1273,123709622509772),(1274,132505379938449),(1276,136904298930380),(1277,4464548963385447268384),(1279,4612194984016132833342),(1283,102816418226315),(1284,123709554925713),(1285,129204361674891),(1286,12987016787981637378080),(1287,13355929156955920621615),(1288,999895335081025678),(1289,70729023428980979902242951),(1290,12953493680),(1291,1008911879848984609),(1292,138555110105300),(1293,999885439006548107),(1294,1094503917571219660),(1295,9076811512942943191185),(1296,132506252378321),(1297,122056327962763),(1299,9150598492536249622680),(1301,1085495067438088337),(1302,1121523315976298665),(1303,1013431976378736785),(1304,139104060383445),(1307,977398780709625990),(1310,233104854622267),(1311,123707608735891),(1312,16979828800),(1313,1013431976714674321),(1314,4612231017210124419128),(1317,563003285238792254),(1318,16577749207),(1319,3099408829990284967942),(1321,11806479192865823457312),(1322,1711436585998639133),(1323,14966218835),(1324,132502896615563),(1325,8634076139976448901318),(1326,1139534415615697111),(1327,7674741834561635860620),(1328,1121528813870252208),(1330,8265069192108703334433),(1331,1121530463204991160),(1332,123709622419609),(1333,8356949506672030896337829201444889),(1334,8523206506205483950226),(1335,8892344075503913148561),(1336,1558314197057093658),(1337,5608458770086332391440),(1338,1080977166776803345),(1339,114363102445710),(1340,623997044508986222157462077609),(1342,594273485620945024532903297086),(1343,106115221495953),(1345,8670987639222433071242),(1346,4612122915973915475997),(1348,114363102478471),(1349,100954161428872561093558286),(1350,114363102445713),(1351,69521425946094587946287304),(1352,1135035756072149085),(1353,8671005641525643567272),(1354,1504261104783187982),(1355,106114684625049),(1356,102814740258959),(1357,37783101264010418793480221),(1358,1121523315976634537),(1359,76473708761179823164465352),(1360,86321730273414),(1361,1121530463808970968),(1363,129758144053323),(1364,1013431975909327005),(1367,75264746021052700698525903),(1368,128104850071694),(1369,136901614207129),(1370,12618090917005168861206),(1372,9298280541963685331113),(1373,1818799),(1374,3210107311030276784134),(1375,74357498204473872100819033),(1377,12322933991431280402446),(1379,12013895848),(1381,8892393620596365623464),(1382,123709958037712),(1383,135804787269840),(1384,26297235985448724523532298),(1386,98416425255046),(1387,1040455773166624934),(1388,1121528814205984976),(1389,8634098642579275219111),(1390,15101264077),(1391,123705394077835),(1392,999920074092609675),(1393,1121523314097250473),(1394,139104932864207),(1395,14564352151),(1397,67103500510853794400239756),(1398,1013431975707648145),(1399,10336018518),(1400,1540294300385599558),(1401,1135020362305347662),(1402,26297199091960577104363526),(1403,1121524415823511724),(1404,9150688561780017922200),(1405,562985691509030944),(1406,131955220553809),(1407,132502896590993),(1409,53199082445646305766228104),(1410,616564870211069025041126121676),(1412,129207784521837),(1413,9298240006267967611082),(1415,9298240006267967471818),(1416,80274080784518),(1417,9799082127),(1418,26297235985448174767718406),(1421,9335137998015014084814),(1422,122060220276871),(1423,12953387165),(1424,215426957192791447697619083270),(1426,12885418031),(1427,1932103070188691482),(1428,129758144315435),(1429,9187564045424129581225),(1430,9335174032860487844056),(1431,8302034753247417917647),(1432,13208337187768711700559),(1433,7600743172038122463310),(1434,4612231007314452807742),(1435,1085495068377948360),(1436,4169401060405654708286),(1437,8523391176882903441608),(1438,122055857233935),(1441,1058448728716075162),(1442,9335137998014946984137),(1443,1558296054108479517),(1444,1085495067505336465),(1446,123709488234700),(1447,9335169526511208620205),(1449,16980123816),(1450,139099765014685),(1451,134702188298408),(1454,9076838540037326233735),(1455,132506990739537),(1457,1139543212648243401),(1458,7969822201690302128264),(1460,1085491220154384596),(1462,113259361722383),(1464,9335137998013805895825),(1465,13892788359),(1466,15100756110),(1467,132506252443863),(1468,5050919226832131266740565703245968),(1469,139100771745960),(1470,16980074664),(1471,132504104665233),(1473,13577884615423382650984),(1474,1139544862318362829),(1475,96217603448967),(1476,76171514199766513923932334),(1477,16711999710),(1478,436884901942657053),(1479,1695919),(1480,62126769430560),(1481,136903762043084),(1483,136903761952921),(1484,136902151110809),(1486,76171514222288359344644211),(1487,28724166703),(1488,98967926202513),(1489,12618608822715979284559),(1491,1085491220154286256),(1492,8855446079355061403737),(1494,9335174030110903435433),(1495,1121528813870022824),(1497,1558308698827866138),(1498,12618036865013211848726),(1500,13892796561),(1501,1008925627905581208),(1502,69521425959608685430431946),(1503,900817241917956230),(1504,74962477695182193261142151),(1505,544971293200744473),(1506,16711925874),(1507,76473708761182573084483798),(1509,121510599155912),(1512,9187564043225576104141),(1513,76473708765689471313748168),(1515,1139543212648243404),(1516,123709823811729),(1517,1117015867454570701),(1518,13892968595),(1519,132505111371949),(1520,1085497268072095913),(1522,1540294300385599510),(1523,106114214731921),(1524,34156139369260888915304480),(1525,70730536107033769406750889),(1526,9187564043226314031272),(1528,134702590951592),(1529,1121523315305160857),(1531,122056059527303),(1533,8191349778607792300230),(1534,139104395993295),(1535,76473745677193667248193745),(1539,1121520016837714127),(1540,1504311682318065678),(1542,9335174030110903509197),(1543,2596457943596084640968429753573402),(1545,106114953126033),(1546,7708226811946787259666526789640240),(1547,9298239945236414079055),(1549,13892763793),(1550,37783396502006285545832488),(1551,136904768741557),(1552,9335174030110903435477),(1554,1108019663920054386),(1555,79169199677487),(1556,9150670557278186635437),(1557,12550152285),(1559,9076766471994505019527),(1560,37783396483989687744757812),(1561,129205167079563),(1562,594278926599015239825683587153),(1563,72845197015616696140071048),(1564,12550733981),(1565,4464548965584940433470),(1566,102816485294234),(1568,78621591609390),(1569,547222695745580433061920735368),(1570,15101296841),(1571,1013431975439179921),(1573,37783396483980339681173563),(1574,1085463728873414798),(1576,72846377854976078946623630),(1577,1085463729074946190),(1578,119311374639250),(1579,1932087675817869326),(1580,8671005638774582501510),(1581,1108009767711449202),(1582,1914089222441812010),(1583,10470006877),(1584,69823805015486530030190735),(1586,1085463728604979342),(1587,9076843046387410395305),(1588,114912791191690),(1589,123707608768654),(1590,106115221545105),(1591,135805190013017),(1592,1121530463808970936),(1593,999885439207923857),(1594,5423856196618853646376),(1595,12953026588),(1596,1040428282691272873),(1597,12953542824),(1598,990878239617589387),(1599,8265006119719191371840),(1600,78622665482321),(1601,66498447057536491931697290),(1602,15503966322),(1603,9187577559522553233577),(1604,127008627212377),(1605,15975159617400802197518),(1606,12080996520),(1607,1135012671227527324),(1608,1135012671227568284),(1609,114360820310152),(1610,122056126701706),(1611,136352327991353),(1612,1135030815048302737),(1613,75264524642103368145567896),(1616,14429937811),(1617,9076838535089524097190),(1618,15101264080),(1619,31131758528153741401669642),(1620,1013431976445845649),(1621,1013431972486389905),(1622,129204025663563),(1623,1135039063265132714),(1624,102816082509963),(1625,1013431426220679325),(1626,122055858233491),(1627,13577366650333239771216),(1629,1049465171377447046),(1631,128658296430691),(1632,12886327359),(1633,122058341326998),(1634,1139534415682797725),(1636,15101296856),(1637,1558308699163516954),(1638,1085495067505189009),(1639,86321931640974),(1640,122057535987847),(1641,15100756118),(1642,129756332163184),(1643,113809789468807),(1644,12618036865563303231567),(1645,11806479192865622130720),(1646,963885233048445062),(1647,842272098110234792),(1649,123708951314577),(1650,139103322177693),(1651,11745247375),(1652,102816283992218),(1653,123709823770777),(1654,4612122915424159662105),(1656,1013431426153570446),(1657,101716571013289),(1658,96768768688143),(1659,1441283826516353056),(1660,121510397894802),(1661,1121528813870227632),(1662,8264843959344669401113),(1663,38690090776630969282052128),(1664,2015447),(1665,2040023),(1666,12886425663),(1667,1121528813467713756),(1668,1013431976714248337),(1669,1008908581582118970),(1670,10469777501),(1671,1099002567986659442),(1672,69521499773585684761477273),(1674,102816418168989),(1675,999883789940433031),(1676,38689205292378635322466321),(1678,9150512881256066981969),(1679,9298172445126060310684),(1680,871582331471090706600543387680),(1681,8302034746646052610189),(1682,126449676312647),(1683,3210107311030343884810),(1684,1121520017173250252),(1685,1121520017173250205),(1686,235851418779674),(1687,38689795484596856347287584),(1688,8634125667475641458857),(1689,1085495068646301872),(1690,1121520017173307600),(1691,609139950242958847791714320518),(1692,72846414644858892733243561),(1694,9335174032860487811265),(1695,1135012671294677148),(1696,1134960438317400096),(1697,136904834941030),(1698,76169411027718040785748122),(1699,1121524412400894064),(1700,9187564039927511097501),(1701,136905372786861),(1702,68009973487623629851263120),(1705,102816485367922),(1709,1121528812259319953),(1710,842269349196734606),(1712,9335174032858675585177),(1713,9335174020214291865753),(1717,131951059804241),(1722,1134986277444886544),(1723,1826902),(1730,707149264137044102),(1735,6789217056979600720008),(1736,6493961058811382947976),(1739,1040455773703315625),(1747,995412625906122888)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574520 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fd20e8c04f03a1 0x15a43fa497b943a 0x17c62f887f48ad3 0x34ba311c04f0c45) (w 0x13c13e4989809e 0x262e59687f484fb 0xdaa2e3c04f0b8d 0x13c68c436b809e)) (q (w 0x276e0278c0e9353 0xcc238ac04f0e29 0x13c67f43318bba 0x27de69b87f493bb) (w 0x18c24fec5dd17a5 0x13c60a4631809e 0x38602780e09403 0x1fd22eec5dd16f1))) (q (q (w 0x13c2a24a039a7a 0x13e02786148a8b 0x1fd228dc51b0fe9 0xefc3fa45898b12) (w 0x15962b287f4877f 0x1fd202dc05b0fe9 0x9c43fa40b7816e 0x18560eb8b5684e3)) (q (w 0x25323fac4f308ad 0x236c400814b0caa 0x32431e89030e32 0x12c441e494d907e) (w 0x287600e8d00940b 0x20fa41dc0c91075 0x2c9c3274a2585ea 0x1642514c0c90976)))) (q (q (q (w 0x139c41f4a338b2a 0x139e41487bf0f56 0x183c40987251a41 0x12ec2bc82be8f7f) (w 0x23c62c45798272 0x105c45f4a358006 0x9cc56d88229473 0x194428f8c5c9047)) (q (w 0x350c5f487ec8a3f 0x18ec3f44a3b8fd2 0x454282463b8fe2 0x20643eb84b110da) (w 0x25ba08ac807107a 0x99e30e869304ce 0x20f641e88870fad 0x182238bc3cd0e2d))) (q (q (w 0x1ce44d0496f8952 0x135222bc3b108ae 0x23841a0809d118a 0x189c0b9801b0096) (w 0x13cc1d88453003a 0x238458e87948097 0x13cc06484d51352 0x11ec24187af0fda)) (q (w 0x5ec304434188b6 0x1e545b887f08763 0x5fc3f9896d0fce 0x182459c871f0302) (w 0x4d43f684d70c9e 0x217422d84a90fd2 0x1cac3fc44d58f86 0x1324523c7f7118b))))) (q (q (q (q (w 0x292625480c908fa 0x1c7c467846d0651 0x26a43ca43298c9e 0x116442f8a5f08db) (w 0x1fdc24286210f5e 0x1354470800b0652 0xc6c1ca8a490fda 0x12a43f481350192)) (q (w 0x108c42e845b09e6 0x12c1a087390096 0x1faa025c7390fd2 0x4d4064804b1172) (w 0x494187404b8952 0x1ebc3f3879504b2 0x5ec0c0817f0fe6 0x116c06486091672))) (q (q (w 0x297453480c08653 0x34c19487ed0992 0x12a43e187e90096 0x13d40b181f48183) (w 0x1ccc2ef887281a7 0xc6c54f87f310f6 0x116c254831d06a6 0x18bc39d87f70846)) (q (w 0xd941d741638fde 0x13d409a84a9094a 0xcd45ed41f590ba 0xd4c0b1831b11d6) (w 0x108c09a80c103ea 0x12a43fb872b0ff2 0x306064864f0e3e 0x1eba0b1c1391171)))) (q (q (q (w 0x1fb4304817b15de 0x30439587f914ba 0x10c422d84a90fee 0x1fb2060c7c30192) (w 0x121423e87af0762 0x32422d84a90182 0x116c30440c18f86 0x11f43d787ed02f6)) (q (w 0x7d63e184a9090a 0x29743f6845b12dd 0x60416987e68653 0x29743f683290683) (w 0xec60bd8a848653 0x7d43fb83291189 0x1fb20fac7c30952 0x2914542841708fe))) (q (q (w 0x1fdc06487c308b6 0x116c25886088653 0x5dc521879489ab 0x1fcc4fe87f88bbf) (w 0x1f6c22d83c10652 0x1fbc68187f7143a 0x1ebc2ef847b0052 0x7d427589f308fe)) (q (w 0x1fca1e0c7c30192 0x1fe434d887316d2 0x11d41e087e705a6 0x3240fa845b09d6) (w 0xa43f78d030fee 0x1cce260872a8783 0x1ce63fb80c90f86 0x1ce639c82d30ff1)))))) (q (q (q (q (q (w 0x1fdc23c8c970ced 0x2e443f948c58fce 0x1fe4462861712df 0x1ce43f381810652) (w 0x1f6c68183c10fda 0x3243e181f5143a 0x604686860883eb 0xf063e180c908b6)) (q (w 0x1ebc64b85df029d 0x13ac23e84c908fe 0xbfc06483c10fda 0x53a39cc7f90f86) (w 0x11e43f68c970302 0xbfc06489f31726 0x5e419448c58f86 0x1fb423e847f0f5e))) (q (q (w 0x1f0c46287390782 0x3060fa80c08653 0x149c26182951861 0x1a6c3958a450b9a) (w 0x1fdc06487c308b6 0x1f942af87750ece 0xf0428887f88783 0x11d45b485170fe6)) (q (w 0x7d423e847f0f5e 0x1272060c4eb0182 0x15d43f943c1862a 0x5ec06484d4893b) (w 0x130e3e180c10fda 0x23b46408b7f0fe5 0x5fc3ca82e51176 0x1fe4258850109fe)))) (q (q (q (w 0x1fdc2af87250e66 0x1fb426187af090a 0x1f9419487e70182 0x3243e1845b03ea) (w 0x18241a087e48183 0x1f0c22d8d0d02c6 0x7d606087eb0192 0x24543b786990f5d)) (q (w 0x1a24377831f0fd2 0xafc5d982690086 0x12a425c84b50f02 0xb4c3f281630272) (w 0x1a4c327871f0c9a 0x1e52021c7eb0c3a 0x5f43d78329933e 0x10e02187e702f2))) (q (q (w 0xe2c1ee83af0fd1 0x19e43f98595071e 0x267c47587951116 0x13bc248848f14d2) (w 0x2bc418e860f0ea6 0x1fac22d864f0e26 0x32406081f50fda 0xebe5e187f68683)) (q (w 0x17dc3a843dd8f5e 0xf944858b85197e 0x204a242c4c9181a 0x65424287f30472) (w 0xf744fc82db05ae 0x2bc400780430802 0xd043e181f50fda 0x324327871317ca))))) (q (q (q (q (w 0x121606087eb08b6 0xa5c08780590299 0x1f9409c87550d86 0x183c35486d7090a) (w 0x1fb4578800f0086 0x1ebc07b87c303ea 0x193c3898be50682 0x3043f5845b0192)) (q (w 0x2e4441787f280b3 0x5ba087c1630952 0x43c3f281731532 0x1643ca894f0fb6) (w 0x3c02180f509de 0x193c3898af117ca 0x7d43f687eb08b6 0x1663e180c90182))) (q (q (w 0x1dbc3d78b210fd1 0x28a087c00f1a12 0x1fcc36482310aaa 0x231c5728bfd0fee) (w 0xedc0888b150fd2 0x3dc450851700da 0x183c34b845b0f5e 0x43c3ca800f01ea)) (q (w 0x129a051c7eb09de 0x2ecc05188e91296 0x4e425484b5049e 0x1f9c16987e502c6) (w 0x2bc4007804300b2 0x1c4c38f869317ca 0x1f0c22d864f0c3a 0x1fb406087eb0192)))) (q (q (q (w 0x116c5f2404383ea 0x3043f5864f0e26 0x96415740598192 0x1f9c3ca8b991836) (w 0x2a143d7818102fe 0x1f0c22d87ed0762 0x23cc45c40a38ff2 0x3d405184ef0976)) (q (w 0x10c3fc87c300b2 0x16606480c10fd6 0x183c3ba8a550f85 0x10c3fc80590fee) (w 0x1c4c5f240598192 0x124433c40a38c9e 0x23345348aa9071e 0x30602c84ef091e))) (q (q (w 0x1a8c25084b30d09 0x3c06280fb06d6 0x10045f28af1135a 0xdec23f87eb021a) (w 0x193c38f871314d2 0x23c43f4862f0ec2 0x154c439848f119a 0x3043fc869b0a4e)) (q (w 0x116c064860f0ece 0x13bc02c86590fe6 0x2baa060c4910fee 0x1a2087c31b0722) (w 0x5b41018045014e 0x1b4c3f4404582c2 0x4d44708bb3162a 0x3c07a80f7008a))))))) (q (q (q (q (q (q (w 0x1c4c38f84370872 0x109c3f5864f0802 0x116c18c841308ea 0x145c06087af0192) (w 0x1faa022c4ef00b2 0x1a607a81090146 0x44642f8a4d0b15 0x1fbc2a5861f0a8d)) (q (w 0x1fac24d86710362 0x8c435f87f10222 0x25400c801b0fb6 0x22141db88a100da) (w 0x1e54622831b071e 0x1fa45b487f317b2 0x13bc28b804510d6 0x1a40a187e5026a))) (q (q (w 0x16406480c111c2 0x145c022810f08b6 0x30402c84ef188a 0x13346958a468033) (w 0x13bc00c84a910ba 0xc1a00cc0590192 0x15d466a401b8e2e 0x643f686cb076e)) (q (w 0xe7c58f404588b6 0x87a034c1870fce 0x3060d082430112 0x10d2087cc850fdd) (w 0x115c57741118e4a 0x40c42e843106a2 0x1f0c0bd87ec829b 0x1daa0fac4cf11d6)))) (q (q (q (w 0x14cc3f3420389e6 0x2352127c18702f6 0x1e5417286ed006a 0x1f0c0bc81770fce) (w 0xc5c12787ed099a 0xd63d781f5062a 0x7d617288ed0de5 0x2d4a127c777021d)) (q (w 0x1e540bf87ed006e 0x1fb201bc03503ea 0xa5e0c0817d0652 0xd414b80370fcd) (w 0x1fb40c48a40806f 0xca601b87c3099a 0x3fc50d81050011 0x13cc08184831196))) (q (q (w 0x36144a140ff8066 0x4162678c731436 0x345c08081551285 0x562082c4cf020a) (w 0x275a1a0cd170106 0x5b405a83b180ba 0x115c03e8c9488af 0x41442e834111c2)) (q (w 0x5aa082c4cf0066 0x5660ac80b50762 0x2e8461d8d610fed 0x5ac4eb805d0166) (w 0xd0604486670192 0xd040aa81651285 0x2240ac83b710ba 0x3fc3f58105004a))))) (q (q (q (q (w 0xcc26687ed0952 0x19cc3f74033899e 0xca4019879481ff 0xce01a80370f86) (w 0x1f404188e11119 0x238201ac171014e 0xd601a803797ee 0xd405a815708ad)) (q (w 0x20c4eb853c806b 0x2d5201ac03500fa 0x275a053c03105d6 0xba40b58ba11b22) (w 0x1840ca41058112 0xa1c6c740619742 0x23840b2868d00c2 0xd40128089020a))) (q (q (w 0x1864cf8033014e 0x1f0c14b81f50fcd 0x1474687406180c2 0x1534187860b0ebe) (w 0xb843f78c13064a 0x1fac169859510ca 0x109420d860d0b6e 0x1fdc1db804313e6)) (q (w 0x290c5ec87e90fe6 0x13bc3d1851700ce 0x1f9c3f6876f105e 0xcc3e1817902f6) (w 0x3fa082c0610f5e 0x106c2db87f310ca 0x116c00c87f7192e 0x12f45ec882f13e2)))) (q (q (q (w 0x1fb42778aed198a 0x32417387e7030e 0x41403087af0066 0x3fe2a6810e80c3) (w 0x1fcc3fb8239049d 0x196424883b70032 0x1ebc277851719ca 0x1f9c0c481830fda)) (q (w 0x1e5401980c905ce 0x1bfc087410580c2 0x247411187db08a2 0xb944768195061e) (w 0xb843f987eb0fee 0xedc021847f0922 0x13bc28b8cc913a2 0x1fb43f38ceb122a))) (q (q (w 0x5dc0bf817d0f5e 0x1843ca81050f86 0x27fa019c64d0066 0xcc3fc80c901fe) (w 0x15343f7865b0fe2 0x12443fb860f0226 0xedc1c783870fe6 0x2da422d80190f5e)) (q (w 0x13bc56e85df0a2e 0x10e3e183190192 0x91c0448a150641 0x1cfa030c02517ce) (w 0x1f942ca87f1154e 0x1f6c3e5859113ce 0x29fc12387f318f6 0x1304476830f16fe)))))) (q (q (q (q (q (w 0x1ebc0bf879500c2 0x183c3ba87ed02f6 0x3fe06480330ff2 0x1f941cb83650a7d) (w 0x3fc03282cf040a 0x1e54064864f0e3e 0x1f0c02187ed02fe 0x1ccc4d085ca80cb)) (q (w 0xc3c3fb88ff1236 0xcc3fc80c91732 0x4163f6817b0f5e 0x2c4476828b0265) (w 0x116c082824d1826 0x1941ec89f5055e 0x5ec0bf87af0f2a 0x32418c80430fda))) (q (q (w 0x3fa021c7c30066 0x1c9427f4065849a 0x1304064860f020a 0x19401987f90fda) (w 0x41415740ff876e 0x81409085d71836 0x32418788ed1926 0x1943e180ff0066)) (q (w 0x182032cd090f86 0x1642032c06509de 0x1b2430187751862 0xa3c25d86190c1e) (w 0xcc3fc80c9061e 0x116c41787f30826 0x224428a8bd90fee 0x1ebc0bd87ed09de)))) (q (q (q (w 0x9f207fc7c300ca 0x3fc1118c1304ee 0x104c3f983b70fee 0x2f6441785171122) (w 0x1ebc0bd87ed09de 0xcc3fc80c900ca 0x29a466440658f86 0x5dc0bf87af0fda)) (q (w 0x10c3e180650f2a 0x10c01984d68087 0x2e6405888ac80cb 0x2c4476813281ff) (w 0x32c1354105849a 0x4e43c08b470c06 0xc3c48d85e90e56 0x1c7c07f87f7020a))) (q (q (w 0x10ac307864f0eea 0x3244e18a690636 0x1fe42778c470952 0x62c35786c70066) (w 0xbfc27b809f021a 0xc3c09480bc81ff 0x18041dd827c820b 0x304c3f982770bd2)) (q (w 0x1dd4082822304b2 0x2b74248860f0fee 0x1fa407f838d072a 0x4340c58c990d62) (w 0xbfc01987f90192 0x13dc3e180430952 0x111204fc09f00ca 0x1f942b881390a1a))))) (q (q (q (q (w 0x91c28482370fb6 0x12a412c82531826 0x289c1c983150f5e 0x326456e801910ee) (w 0x13bc04f80330086 0x227207fc7c300ca 0x21dc51380ff0566 0xc641ca8add0032)) (q (w 0x27c03284ef0086 0xb244fb826081ff 0x287a082c7eb02c6 0x240828621020e) (w 0x22404188810fe2 0x17c09c80e30efa 0x10a43f487f30fca 0xf841f88c7b032a))) (q (q (w 0x27e415983ed0dda 0xcc3fc80c91a52 0x19427780430952 0x1f0c50a80ff013e) (w 0x154c60e859080bf 0x183c08986190eea 0x1fcc39588770d5a 0x136c56683b707e2)) (q (w 0x12a401987f90192 0x3fc03284ef0086 0xad40d487f7051e 0xc3c04f8a1500be) (w 0x2b341db827c80bf 0x1fe406484db0826 0x19427780430066 0x9643f9822301fe)))) (q (q (q (w 0x1fdc02f8c1304ee 0xb3405683ea81c7 0x304c0718d29056e 0x13bc04f80ff00be) (w 0x2ac0a8405f80ca 0x14644ac835d0072 0x13bc4f484910556 0x1fbc45c8848813f)) (q (w 0x1fcc3ed8777088a 0x324111878d0476 0x38e02184a90066 0x11142e088b90ad1) (w 0x1fac01980c907ee 0x3fe0a387e5026a 0x22e43f888491851 0x3fc45b87e91452))) (q (q (w 0x23b4071821d0fb6 0x21c401c89590542 0x3241db885d071a 0x1fac3fb84ef0952) (w 0x4d4080809f1176 0x1f9402980510ff2 0x22844eb85f3028e 0x17c3ca81770f5e)) (q (w 0x10c019806516ea 0x14343f840e38f86 0x1fa43868a290fde 0x34c1c9845b0032) (w 0x4d407189c30a32 0x22845ba87eb01ea 0xcc3fc80c91176 0x1e540bb87af09de)))))))) (q (q (q (q (q (q (q (w 0x1f0c021806500be 0x10e4693843a81a7 0x23c4cd87e901ea 0xf6001803d0122) (w 0x1fbc42c85e10fe5 0x12a44b687f10cb6 0x2a3a071c3930712 0x2dcc49686e70cb6)) (q (w 0x4d407187e9118e 0x1a4c01e89d702de 0x193c30e87130e3e 0x116c00c847f0fd6) (w 0x20941bd83890726 0x13bc06489c30a32 0x1e540bb87af013e 0x1f0c021806500be))) (q (q (w 0x167a01ec0d300da 0x1cfc1d2837d063e 0x1c7c34985910af2 0x18743f287750e0e) (w 0x16f4167860f0c9e 0x24446187e90f6e 0x369c4eb80fd0202 0x1fe40648d1f0826)) (q (w 0xedc03684a90066 0x2ac4ac88ed03d6 0x217406984ef10e2 0x5dc3d787eb007a) (w 0x10c032805f0f2a 0x196c3f7409f8f86 0x40c4ae8aee81c7 0x2564150809f0862)))) (q (q (q (w 0xf442e88710156 0x1e540bb87af01a6 0x1f0c02184ef00be 0x2ca4430403d80ca) (w 0xc0a021c7e50dce 0x183c62186d70446 0x49409381291a46 0xa3c68480c910ba)) (q (w 0xc0c30786d680bf 0xa3c064822300cb 0x2b7a04fc03d0fce 0x275c03e80b3008e) (w 0x17c68f8d091b4e 0x13bc01981790f5e 0x6043f6817d0f2a 0x27c3e1803d0fce))) (q (q (w 0x2ac09088a0808f 0x17c28c80470062 0x1e540bc87af09de 0x1f9c0c087ed02fa) (w 0x1db2023c7c3007a 0x1fda02fc3190856 0x321408287ef0eee 0x1f6c0d287f1045e)) (q (w 0x87445c877d0fca 0x5c40288135028e 0x2ac4eb87eb0fe6 0x1bc41db83f10162) (w 0x10742148acd00be 0x12a462380c90846 0x32643f487f91a12 0x6043f6803309de))))) (q (q (q (q (w 0x1e540168031008e 0x1f9c0bc87af02fa 0x10a02fc7c3007a 0x1a4c3ed8135125a) (w 0x48c30e859b02de 0x136c68f83890726 0x3424064802d00be 0x1e540c087ed09de)) (q (w 0x1f9c0bc87af02fa 0x10e01987c3007a 0x275c0048cb50255 0x5e43d7807d0106) (w 0x1fb4277817d0f2a 0x1f0c01e87e70302 0x1bb202fc043008e 0x2d204fc85d0696))) (q (q (w 0x10c02f809f1a46 0x1e542778d09008e 0x5e40be87ed0f5e 0x1f0c01e87e70302) (w 0x10e4eb812a807b 0xde01e803702e1 0xdc023c0e71625 0xdc03e804280bf)) (q (w 0x11e01e8037008e 0xf403ec2a7163d 0x1b441438572813f 0x494661813f02da) (w 0x2c4c0b940b1824e 0x49401e80330162 0x11e023809f008e 0x4b204fcc730079)))) (q (q (q (w 0xf4023809f00be 0x2c4c4708924808f 0x11e023802d007a 0xc6c0ff838d0171) (w 0x17c414685eb032a 0xda02fc9d30702 0x6fc0214037808e 0xf458f8a9715c2)) (q (w 0x38a021c03d00fa 0x1dcc0d887f10a9a 0xedc11c838f0fee 0x29a424488850922) (w 0x332428b87f30032 0x1f9c0c487ed0cb2 0xcc3fc80c90086 0x10e01b8795007a))) (q (q (w 0x8e4099828f00c9 0x1fcc247882506ba 0x6243f68659119a 0x1e5401e80c90fce) (w 0x4ca023c043006e 0xfdc03ec35d00fa 0x217401b8047007a 0xfd204fc043071a)) (q (w 0xf404f865900fa 0xe3442e8047006e 0xb8c050407d8086 0xfe204fc03d05be) (w 0x27c1c6803309a6 0xdc01e807d1966 0x270a03ec0470086 0x2444004409f8996)))))) (q (q (q (q (q (w 0x195c050cb7311c2 0x1e6443440b1807a 0x11cc51b87ef0fe2 0x1fcc09987f70bc2) (w 0x9540e081bf1876 0xb441538a970fca 0x2bbc4bf806d163e 0x248c0a084150fb6)) (q (w 0xcc3fc80c90006 0x2c43f483c50952 0x11c03e809f0fda 0xdc3ca803d0086) (w 0x12c43b84948167 0x4ac0968da70556 0x5bc0b9801109a6 0x2c405989d70012))) (q (q (w 0x11c03e809f0cae 0x10e01e80330086 0xf44eb816f02a6 0x1fb40ae8cc8808f) (w 0x47c01b87950312 0xf40a0804302de 0x2fcc34d84de8097 0x1fcc2f087ef190a)) (q (w 0x2c7c66482550fda 0x12c3f38959061e 0x2bbc08d811f023a 0x5043ed807702de) (w 0x1fe406480471246 0xdc3ca803d0066 0x43a01bc7e90086 0x22e41c040478bc2)))) (q (q (q (w 0x39c05080368097 0x13d401bc03d0086 0x1f64c2803c8087 0x14742a881fb0fed) (w 0x28d4125859d0a72 0x1fc403f8a0b03be 0x33e402f8a570ca6 0x31f402e8cb109a6)) (q (w 0x199c06488e10012 0x13cc3f580430fd2 0x333c01987f9095e 0x1fb40c487950112) (w 0xdc012807d0fce 0x12a021c03d01d6 0x19041408c55026a 0x404095812d02d6))) (q (q (w 0x3240758043005a 0x12bc27987eb0cce 0x22466780330ff2 0x1f9c3f681890f2a) (w 0xf401b802500fa 0x87453688a68087 0x2e84042821f0097 0x2246678043032a)) (q (w 0x1f9c3f681890f2a 0xf401b802500fa 0x90c4ba80088087 0x10c018868d1396) (w 0x6243ca8089199e 0x1fb4012807d0fce 0xdc2778037007a 0x10e2778aa8806f))))) (q (q (q (q (w 0x1c240e58cf50fb5 0x3074367863b0b8e 0x1d4c38385550fde 0x193c36486730c32) (w 0x3c41ba83010c1e 0x1fe406487e7192e 0x6422d80370066 0xf843f483e7076e)) (q (w 0x12f43fb83f10fe6 0x131202ec03d09de 0x6418782e3190a 0x1d9c02e83f10fe6) (w 0x28bc25e80c90c1e 0x145a02ec03d09de 0x3114021405f89de 0xbba02ec03d00ba))) (q (q (w 0x145c05681ff18d6 0xcc02e8c1309de 0x324181405d807a 0x1fcc2ca85da80ff) (w 0x1fc111893b0b22 0x1fe406487e7192e 0x1fe3fb80370066 0x1fc609815f0179)) (q (w 0xd8430786d70eea 0x21741a2835f091a 0x32402e84a9119a 0x1dd42c8405d807a) (w 0x1fcc3078619183a 0x132c21183450ad6 0x1fe406484a9119a 0x6a422d803d0066)))) (q (q (q (w 0x1c8c3f8407f8fee 0xcc3fc89e7136e 0x23dc04fc7750ece 0xcc3fc85910b2a) (w 0x2863ba801908b6 0x26f427488650fdd 0x72c10d87db00ee 0x1a4c6418135057e)) (q (w 0x193c30e8ae10e0e 0x2be43f484270836 0xf946998b690fd6 0x6dc00c80c916ee) (w 0x311416887e5038a 0xacc03f8517076e 0xf458f830f051e 0x1e5427781830fce))) (q (q (w 0x11aa056c0370f5e 0x165c65b89eb112e 0x12cc4db87230fe2 0x1d9c3ba80a1096e) (w 0x1f9c00c845b0ea6 0x6a401987f90306 0x13bc28b83b70fee 0x1fcc30780370f5e)) (q (w 0x714159807f015a 0xc3c58f828f036e 0x1e540c187e70192 0x1fe01e80370f5e) (w 0xf443a98c1d0b89 0x21cc3bb854d0c1e 0x2c7c0d48c850fde 0x6422d80c90fee))))))) (q (q (q (q (q (q (w 0xcc3fc803d09de 0x1fc3c687f30446 0x1743ca81830fce 0x11a050c0370f5e) (w 0x65412087db08a2 0x301c3f581ff0e06 0x284695847d090e 0x13bc03f878d0fe6)) (q (w 0x1743ca81830fce 0x1ebc01e80c90032 0x131c2104047806e 0x192c33382c90a2a) (w 0x1760de81c10c92 0x1fe27786650d01 0xcc02e81ff0329 0x353202ec047007a))) (q (q (w 0x56c395824110ee 0x60c1ed87e7163e 0x1fdc3ca84a9119a 0x17450485150a32) (w 0xcc3fc80c909de 0x11c01b87af007a 0x1ab4307809e80bb 0x1cac14781b710ee)) (q (w 0x60c3f38b1f061e 0x23341ad83ed0f2a 0x32428a85190952 0x1ebc01e80330ff2) (w 0x11c27787f7006e 0x211428a409f80ba 0x2c7a050c03d09de 0x1e540c187e70566)))) (q (q (q (w 0xdc3d7803d1412 0x17405087f3013e 0x89c4f54047808e 0x1fc42c8822b09fa) (w 0x1d1c3918553183a 0x1b2430c87530eea 0x1f6c3078651148a 0x32433987ef0182)) (q (w 0x1fdc10187010ff2 0xc3c0e281b7051e 0xb443f28b1f0352 0x6143ca8c1300d2) (w 0x11c3f681870fce 0xcc01e80370f5e 0x17641db8b3480bb 0x80c3f587f90192))) (q (q (w 0x1743f980330fee 0x1a458f830f038a 0xf40c287951826 0x11c3f681870fce) (w 0x1f9a023c0370f5e 0x1ebc01e818705be 0xf202ec047006e 0x1fb2034c04705be)) (q (w 0x325c032405d80ba 0x1f9c0c18795097a 0xf4064822300d2 0x17427780370f5e) (w 0x13bc4e6882e80cb 0x8cc25b893a80d3 0x180403487f30aa6 0x186436b87530eea))))) (q (q (q (q (w 0x1fdc64b86c90c1e 0x1e5451784bd0d5a 0xf406487e70306 0x11c13b80370f5e) (w 0xcc3fc805d09de 0x11c01e82df00ca 0x31ac0a186d08067 0x13bc65486ed084e)) (q (w 0x15340898c96806f 0x1d9c3fb87ef136e 0x220a023c0c90c1e 0x18c44cb831d0a3a) (w 0x11c2c9897b0fe2 0x3243fc8a3d0e8e 0x1f943f487f30032 0xc1436d89b680bb))) (q (q (w 0xb9c34187e7192e 0x1fcc01b805d0b6e 0xd641f886ed07c2 0x2bb40648033076e) (w 0x28bc25e8cab0d5a 0xde2778ca90032 0x293c1d38b3d0949 0xff420180f501f2)) (q (w 0x1ebc5d183250e1a 0x193c38f87130e0e 0x1fa202ec7ef0192 0x1ab44bd805d151a) (w 0x321402e40658fd6 0x19841a287eb0d5a 0x12f401b85170952 0x32a400c8cab145e)))) (q (q (q (w 0xddc671405d89de 0x19402e87e90102 0x12a41a2835306c2 0x6401b85170cc2) (w 0x28bc25e8aed1952 0x1f9a01bc4ef1956 0x1b5c168805d85f6 0xcc63588c70c1e)) (q (w 0xc12032c3990192 0x1a601987e7192e 0x19fc135813d0f01 0x9c072869d0d8e) (w 0x186408c81170c06 0x9e30786a70066 0x24bc31a85bf1401 0xb7c111878d0fe6))) (q (q (w 0x9c1478295061e 0x1dd43b387530296 0x10e41fe84030c1e 0x9e32787130146) (w 0x3d40b786d311c1 0x1ebc3fb8069004e 0x183c36b86ad0fd6 0xf7452040698192)) (q (w 0x1943f280690ff2 0x32401b87950066 0x1a6019814e80cb 0x2d32040cb2f0a29) (w 0x20446684cb07b6 0x27e4d086688103 0x196276808100c9 0x126a040c8e102d9)))))) (q (q (q (q (q (w 0x27e00c8319013e 0x27c1db89f309b9 0x1943f48c450a2e 0x2af41d3409f8fde) (w 0x1c4c0b98cd900da 0x193c07a80f90e0e 0xd143f583250e1a 0x1ebc46686390192)) (q (w 0x3242a240a188b6 0x1fbc050809f015b 0x1943f48019190a 0x1dc55d87da813f) (w 0x1943f4809f0143 0x19627780370f2a 0x1ab40138c4b0fcd 0x3d447081090fd6))) (q (q (w 0x31ac3f2817302e2 0xdc3ca80c900da 0x1fe41a284a90fee 0x131c51087f319ca) (w 0x13bc28c8515119a 0x3dc1b540278f5e 0x11c55e88690872 0x1fac35683270bc2)) (q (w 0xe941d187130f5e 0x11e064864f0e0e 0x21dc198852b1615 0x1c241d18365008e) (w 0x1e54064864f0e0e 0xd141a883b7006e 0x1fcc67287f906b6 0xf6c3f484c71442)))) (q (q (q (w 0x13bc28c8515119a 0x21a43f74027804e 0x11e3f487090bc2 0x1b403b8a110fb5) (w 0x26b4063836a813f 0x11c19384011172 0x27c1d183a50bc2 0x1c1c3b0814d0fd6)) (q (w 0x1fa4327862f004e 0xd141ed835b0fe6 0x131c1db83511442 0x14643fc84a9119a) (w 0x3242778ce50a2a 0x9e3fb80370f2a 0x11e3f7865b0e11 0x27c32785e10e0e))) (q (q (w 0xedc1c3838f0fd2 0x10c3f987eb11e2 0x123c32c847f0996 0x9c00c806514d2) (w 0xdc3ca80c909de 0x10e2f08046804f 0x3d421c8af50875 0x10c036807102e6)) (q (w 0x32432787070e26 0x2bac3f588e10016 0xe3c1c887030fe6 0x301c442837b07ca) (w 0x11f44fc848710ba 0xdc3ca845b0922 0x13bc0138d2b076e 0x11e2778c848087))))) (q (q (q (q (w 0x1fba032c0a10bc1 0x21dc3f58065008e 0x352426387030fe6 0x1e5401380430a2a) (w 0x10e27780c9006e 0x1fbc3ed80770bc1 0x187c00e87030fe6 0x1fc2638d49131e)) (q (w 0x10c00c8ce50a2a 0x3243ca80271a56 0x2e0a013c4ef006e 0x11ba01bc54b0aba) (w 0x12bc3484043837a 0x1f140c08800808f 0x28143eb40658ff6 0x1fe34889dd00e3))) (q (q (w 0x33f204fc3531945 0xbcc40740a1830e 0x1f32050c7af0142 0x9e43cf87b902ee) (w 0x1f140bf87968163 0x1b744b285c48167 0xc1205ac67b045e 0x1b2a063c7310dc2)) (q (w 0x1fb422d8033076e 0xcc37e40d38032 0x38e00c87ed08b6 0x10b428783ff0fdd) (w 0xe641e187f317ae 0x1fac00c87ed08b6 0x31c2072c7f91726 0xc240ca828f0c26)))) (q (q (q (w 0x10b4111875d18ce 0x2984100855d0fce 0x1b5c06989a717ae 0xcc07187f90c1e) (w 0xc7454640f18c3e 0xf4c3ca80f795e2 0x1fac06980f10fe6 0x38c07287e91726)) (q (w 0x1fb4365862f0e1e 0x3c6019845b0032 0x2e4c3f580d301ed 0x1c3c07180e50fd2) (w 0x643f686cb0c5e 0x2c1207bc03308b6 0x3dc3ca40f989ea 0x116c01986cb07a6))) (q (q (w 0x3e207bc0190fda 0x3c407b87f317ae 0x38c3fc80e50fd2 0x116c01986cb01a6) (w 0x18bc38780190fda 0x396200832a81a7 0x85404685d71ad5 0x189c0fb838b089e)) (q (w 0x1fac27888e715ae 0xedc29787e901ca 0x185a046c319062a 0xf0c3f985b115b2) (w 0x128c3fc86b7011a 0x1c3c254842d095e 0x182436583b70c5e 0xcc22d80190fda))))))))) (q (q (q (q (q (q (q (q (w 0x128c35b80e4811b 0x6461587ec81e3 0x9a409d82c281ef 0x1a840c680fb039e) (w 0xd1c3f884a30dc6 0x28c5788bd7001e 0x11e400d87eb0fe6 0x325c14d82990526)) (q (w 0x1c3c25684ab0d96 0x1b5c31e88db0c5e 0x3dc3f287f70c1e 0x182406986fd0ff2) (w 0x116c00c87ed0192 0x186200dc7e70066 0x1f9c00d86c90c5a 0x116c06480d30fee))) (q (q (w 0x1fe402c82e70066 0x643f680c90dfa 0x16200dc03308b6 0x4ec3c040d385ba) (w 0x248435080fb04d2 0x2bc4255800f068e 0x1c3c36586090146 0x32406987e50c5e)) (q (w 0x116c3f58497021a 0xc5400c87ed0066 0x6c3fc837b0632 0x13440538034801f) (w 0x6c00c83c100b2 0xf4c30b87f2806b 0x1b2c01280350f2a 0x1fb4019845b0782)))) (q (q (q (w 0x6c02c84d10032 0x1d8424f827a806b 0x18bc21e83cf0956 0xcc65f86cb0c12) (w 0x250438440a78fe2 0x1fa41e28077086a 0x10b44de80a7089e 0x29e47c87db0066)) (q (w 0x13641db8b2b0fe5 0xc1c36f88cf086a 0x65417387e7045a 0xcc2d582eb0eb2) (w 0x13cc05340d389a2 0x1f6c1bd831901a6 0x188431588f90ff2 0x65412b8044814f))) (q (q (w 0x1fcc17585b105d2 0x643f680330786 0x2d52022c01b00b2 0x10f2069c2eb1ab6) (w 0x1fc44de808d197e 0x1f6c00d836506e2 0x26f428f408d91f2 0x1fbc2ca85ab0fe2)) (q (w 0xf3404688e7072e 0x1143f480d30fe6 0x29c3ca8063076e 0x3c47c803508b6) (w 0x1f6c3fc805909a2 0x1b2c00c87ed0036 0x1fb4019845b11f2 0x1643fc82dd0032))))) (q (q (q (q (w 0xd606486fc801f 0x2c72007c0e3001d 0x324007404589e6 0x25fc66888e0801f) (w 0x2365ed83c109e6 0x1a1a053c711001d 0x3c02c80a71246 0x31044eb8080814f)) (q (w 0x125c365892319a2 0x164019845b014e 0xc6418a80190fda 0x3c06482070036) (w 0xedc31f87f88103 0x1b2c37e87f30952 0x13d43f485750c12 0x3c064808d0102))) (q (q (w 0x16400c87ed0036 0x2e2007c45b0066 0x66125863707de 0x35d425781891035) (w 0x192455883208037 0x199c27780250112 0x2364a687cc8103 0x199c323828d0101)) (q (w 0x29e06480a88103 0x1f0a054c2350fd9 0x1f9452b87ed10da 0x38e064877881a7) (w 0x20c43c783c50cdd 0x1fac054846507e6 0x13bc27984f50fda 0x1822058c4ef0162)))) (q (q (q (w 0x2eba07bc691186a 0x182207cca150f32 0x3dc12c80f90e02 0x13bc13684f309ea) (w 0x13bc3f6803d0162 0x100432987e8807b 0x324277826d0fe2 0x2c627a84f30fd6)) (q (w 0x9445885ad1155 0x2a6a07cc4f509de 0x1f143fe88050166 0x58c3e140b39012) (w 0x18407c808d0166 0x9448e826f0162 0x13d4333826d007a 0x32427987eb09de))) (q (q (w 0x2c64c28024807b 0x1fb2059c4ef0fd9 0x3e601987e9093a 0x3fe0198d410fd9) (w 0x33b43fc41058e02 0x2c7a087c0330fda 0xf405881050f32 0xf627984ef0192)) (q (w 0x1ee43d884b102c5 0x247445140b18f5a 0x2c6058802505c2 0xb4c3f584ef05ce) (w 0x3e2082c4f3007a 0x65412a81c1157e 0x13d4333830f05ca 0x10b208bc4f309de)))))) (q (q (q (q (q (w 0x269c15a8d9701da 0x45c3f6846501f2 0x43401e84ef09ea 0xb8427987eb020a) (w 0x65201ec0c9007a 0x4162d680ed8ac2 0x401e80690fcd 0x10b2000c7e5051e)) (q (w 0x87c10d8c6103ae 0x45e10b816a80d3 0x10b208cc0c9029d 0x6f46cb8c7903ba) (w 0xb6453281188237 0xf427781951016 0x9408d828709ea 0xa3c27784f50f6a))) (q (q (w 0x34fc10e411d8002 0x59c5bd811f99be 0x9408d803d0286 0x20da090c28709de) (w 0x155c20086530d22 0xc6402c85fc8247 0x1bac4b5853906ea 0x1a46a588170246)) (q (w 0x47c64882f70112 0x13d43338b7d04da 0x46c15882cb10de 0x9437d803d050e) (w 0x13cc3f5812109de 0x13bc012811b1a2a 0x46c1438cdf050e 0x4743d784ef004a)))) (q (q (q (w 0x32430740018002 0x46e280872500d3 0x6cc4a48ccd10ad 0x3042ab411d876e) (w 0x19245cb8383032a 0x199c277802509ea 0x47416b8af7076e 0x1a43928a0d086a)) (q (w 0x13d4297811b095e 0x215a08ec4ef004a 0xb6c06485750dfa 0x3b208ec11d1a96) (w 0x1574287842d183e 0x13d42798d4b0c4a 0x13bc08e87ec81db 0x47e11c81b0823b))) (q (q (w 0x8e419182dd1035 0x48602381b10d22 0x2522091c61316f5 0x35d2092c123008e) (w 0x49409086910246 0x152c27784f50aae 0x47c41c41218192 0x324090879f101e)) (q (w 0x2fcc2a580810aae 0x47422d86470c92 0x199c01e84f50a5e 0x476277802501da) (w 0x28dc21680951261 0x13cc5f98ae3145a 0x47e277802509ea 0x32402381231051))))) (q (q (q (q (w 0x116c365412194ea 0x32453a81210c8e 0x32437e88288243 0x357422d819505ae) (w 0x4843cd80890102 0x3b408e881f023e 0x13bc01284f50cce 0x1584216833e81db)) (q (w 0x47e0a386fa823b 0x4ac09880ef0929 0x68c5ae8549002a 0x10b427986670202) (w 0x30f2077c4ef004a 0x240a280fd022e 0x47c33380ef0b76 0x13d4277802501da))) (q (q (w 0x2702077c42d09e6 0x45e00281950346 0x33a449480d10255 0x314c4f0816702d2) (w 0x6540e9823f15fe 0x9408e80ef022e 0x3be27984f509de 0x51400481a30dd1)) (q (w 0x7740ca8c3d02ce 0x13cc08e80ef0b5a 0x13bc012811f09ea 0x68c374842c81df) (w 0x47633380951782 0x2240ff877b04c5 0x940ee86e90436 0x7841ba412189de)))) (q (q (q (w 0x4840d0819512d6 0x3f461e82cb01a2 0x13cc0ee8009028a 0x486277802509ea) (w 0x30e44ee8b7d1075 0x2243fb85570056 0x13cc27787eb004a 0x51407e816b09ea)) (q (w 0x10b41a781a10012 0x3b4077811d0242 0x47c279803d09ea 0x1ebc01984ef004a) (w 0x1a7c390402b8002 0x452076c139110e 0x27c5df40ef9a3a 0x339c073812f0256))) (q (q (w 0x199c04a8169042a 0x19d208ac4ef004a 0x1fdc47f8be51202 0x1d4c01b411d8066) (w 0x3d408e86490c1e 0x8840d188e102d6 0xf46828667022a 0x3c279802b0fd6)) (q (w 0x1e5427a87e9078a 0x43400084ef004a 0x19f43e140378166 0x1f9c3ca83c5006e) (w 0x88c01e84f50fd2 0x43401587e50166 0x16ec0ef842c806f 0xbc4c841158012))))))) (q (q (q (q (q (q (w 0x454097813101d6 0x3c09780cf0292 0x13d4333816b00a2 0x13cc086802b0002) (w 0x13bc01282130422 0x3f40808114805f 0x199c01b8211005e 0x13bc01284f509e6)) (q (w 0x58438d8038805f 0x7540ca80eb16ca 0x43400080090092 0x684080816501fa) (w 0x940178169043e 0x3b43e1403789de 0x3b60e584010fda 0x47407c83b70031))) (q (q (w 0xdc04087ed11fe 0xf4682800f01da 0x401580f50fd6 0x13d407e8169021a) (w 0xde277802509e6 0x1ffc5258d631011 0x200c051836908b6 0x20040048a6d03be)) (q (w 0x40408a80370ffa 0x199c27a80f501fa 0xf427780251a0a 0x43401587eb0802) (w 0x4c1b1403789e6 0x204324802f0262 0x427780250cce 0x118c0774013821a)))) (q (q (q (w 0x2407388170fda 0x13d4017812f0882 0x42778025007a 0x43401587eb0802) (w 0x4e01b801309e6 0x87c017802d0261 0x13bc01280950346 0x522016c10d0002)) (q (w 0x4bc02880cf11c2 0x13bc012808902d6 0x39c40b80a8819f 0x4c09784410012) (w 0x9468284f5005e 0xac01e800109de 0x33c01b802d021a 0x434000802b005a))) (q (q (w 0x2240b54013806e 0x4e0078012805b 0xde04a81a30441 0x22e2067cccf11bd) (w 0x4d4076cd051a1a 0x33e0b580cf0fda 0x19468583c30d21 0x13bc076865f100a)) (q (w 0x1fb427987eb1a0a 0x3b627784f50fd2 0x12a425087190c79 0x2402b816106ca) (w 0x10040078b65015e 0x9410e84f30fd6 0x59407680eb09de 0x2e8412580cf01fa))))) (q (q (q (q (w 0x4682821d005e 0x43401587eb007a 0x94009803709e6 0x23c6c2405789de) (w 0x940448169133a 0x21b43f640af89de 0x33c3e987c8819f 0x33ec18d40cf9a0a)) (q (w 0x33c4b180eb892a 0x100422d84270fca 0x25ac21640ed8fd6 0xdd42a080e9032a) (w 0xe418a83570012 0x205c076813106c6 0xbc63c899d015e 0x15c047808902d2))) (q (q (w 0x40158013006e 0xf4277810d004a 0x633384f309ea 0x1fb43de84b101ed) (w 0x1fac2008d05019e 0x2eb42fe40138fca 0x157453086f51056 0x207a015c7eb0e02)) (q (w 0xa3c55f402f9062 0x8e441988bf0a96 0x1e7a01cc60f0ea6 0xe43d9405794e6) (w 0xbc02b84650f12 0xae3f58a170056 0xac3f4846d0f5d 0x13bc00084f50cce)))) (q (q (q (w 0x1fb401e852109e6 0x392015c00f09de 0xf3c1e584ab0626 0x1b2c3048713078a) (w 0x14bc3f68795173e 0x157402140af942e 0x2bc22d87010c4a 0x199c103825f1aee)) (q (w 0x13bc01e800109e6 0x2fc455140438056 0x2be122823f0c4a 0x285c02b803918fd) (w 0xbc0578ba90fd6 0xf4277845b0e02 0x433384f309ea 0xbe02187db0056))) (q (q (w 0x1fa450b85750fd9 0xf400084f50fe6 0x1892017c02f09de 0x22fc1478c97001e) (w 0xf40008a170fce 0xac017822309de 0xb5c5d0402b8192 0x284009402f8056)) (q (w 0x13bc01782e90027 0x13d45d08001007a 0xbe015824b09e6 0x1f9c3fc8033113d) (w 0xf400480370396 0x50c0a0813f0fca 0x88c044816b026a 0x20fa01cc02f0056)))))) (q (q (q (q (q (w 0x9b407b880f1302 0x92c01780390142 0xf427784f50446 0x324279802b0002) (w 0x9b407b87ec805f 0x4c6ae819505ae 0x13bc27a84f30142 0x22455040398112)) (q (w 0x326c143872c8087 0x34a057c21d131a 0x10c27780a10e02 0x4015802f0cc6) (w 0x2c0a050c03d09e6 0x2bc050895f1aba 0x10c01c83330076 0xf4064802f0cc6))) (q (q (w 0x30404484f30002 0xc5444c402f8056 0x243c3e78b0300d6 0x76a01cc663043e) (w 0x30f410881dd085a 0xe45d0824b0026 0x199c27a803d09de 0x59401580c10112)) (q (w 0x4279802f134a 0x1ebc23280f88027 0x34143f580398fda 0xb5427984f509de) (w 0x4c000803d0077 0x10e015824b1742 0x4c060803b0329 0x2240218663121e)))) (q (q (q (w 0xee01e80010056 0x87c10e83330c65 0x18c16a81e90076 0x87448787cf032a) (w 0x269400980430cc6 0x13bc04480c1005e 0x433384f309ea 0x13d401c40138056)) (q (w 0x13cc3f5800109de 0xae01e80131982 0x3c0878bad08dd 0x199c015855d0f5e) (w 0x13cc3f5800109de 0xae01e80131982 0xbe3f38033075d 0xac01780010f5d))) (q (q (w 0x601e80131982 0x332a009c4010bc9 0x240c31e402b8976 0xedc089402f93ce) (w 0xee04888748073 0x262a01ec5cf0c9d 0x264c3f640438592 0x1e52031c7950fe6)) (q (w 0x112c33440a18462 0x107466440af89ea 0x244a067c86b0836 0x315428c40d389ea) (w 0x110c28c40e581ae 0x13d407280cf09ea 0x1c2c08840cf819e 0x3a606787ec81cb))))) (q (q (q (q (w 0x26ac21c83b701c9 0x3d43f5810b0e02 0x33c27a80d707f6 0x13d406b8411178a) (w 0xc6420640cf81d2 0x3a641e880681cb 0x275a057c0af019d 0x3212067c0af06e6)) (q (w 0x13d40b840ed89ea 0x3941bb80530122 0x33c06b80af0206 0xee01d83b480a7) (w 0xc5c1a1841101d9 0x7c22480d7081a 0x13d406b803a815f 0xee0198053015e))) (q (q (w 0x14e327870711a1 0x2be5f085371595 0x33e30e8b6d1915 0x1c04072c0c901fd) (w 0x3be09a81d081db 0x69a07bca151279 0x3fe4d38ab903fa 0xe92087c9770a51)) (q (w 0xec359411184a2 0x2f4433c403b8db2 0x44e01d85a517ae 0x19aa08ac245043d) (w 0x116c070411d98b6 0x47e27a879c81c3 0x175a08ac1a10229 0x12bc60b412193ea)))) (q (q (q (w 0x29c365860915e6 0x48e0418174814f 0x26d2092c4710c11 0x102418d4127831e) (w 0xa0c323856718aa 0x199c17e82870aa2 0x240ef88228253 0x272c667819f1166)) (q (w 0x6442798667043e 0x116c3df412d831e 0x90c0e086490192 0x199c11182450482) (w 0x4ce01282ad0066 0x2540b385830011 0x4f64dd813b83ba 0x1b2c40788890f3d))) (q (q (w 0x2c0a09fc5570f7e 0x63c0188089025a 0x71c0b481308063 0x199c2f68649043e) (w 0x4fa0a0c2ad031e 0x32451a803114f2 0xab4019818f0cce 0x116c54b885309ea)) (q (w 0x4ce01281330282 0x2409580e705d9 0x2a5c09e802302d2 0x7040dd8ab1067a) (w 0x23d43d38493038e 0x199c4298a350266 0x13d40c7819109e6 0x34c2011c2ad004a)))))))) (q (q (q (w 0x122c33581c1021e 0x199c47a85030f4e 0x4fa087c2ad09e6 0x29c0e589cb0112) (w 0x13d455c80c90066 0x43c54b814108b6 0x4fa011c0250046 0x704064864908b6)) (q (w 0x8c12282410486 0xab4019866709ea 0x278c42b4023804a 0x1c9421a86fd0c12) (w 0x8a053c7ed0c1e 0x324053402389de 0xacc0e08253157e 0x245c15480330cce))) (q (q (w 0x29e279802309de 0x23e427a8a7f0151 0x23d416982e708b6 0xaa40198667014e) (w 0x1dfc3d340a789de 0x31c3f340a98ab6 0x30466087ed086a 0x321c1db83ab07ea)) (q (w 0x27c24b84230bce 0x116c05380330a8e 0x199c28188f51776 0x2a40db81c5051e) (w 0x27e279802309de 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15503974515),(7,1777779),(9,522480784532553778),(12,596749969535240828280741437582),(13,9298023783449416671265),(14,2023599),(16,1053968770534858922),(17,1121518914104402034),(18,123160269013145),(19,1843357),(20,1892567),(21,12765709912188188336154),(22,96217603424401),(23,563012083009683518),(24,552174456714464264546436595826),(25,33),(26,68725987016736),(27,127005338452103),(28,124527071028590871707451480),(29,127008090284239),(30,391858252256100374),(31,1139547611097399374),(33,1139547609688113266),(34,14429593735),(35,563003285104476192),(37,445711613335939583000269930630),(39,871610736541910247767034945606),(41,927785508401561614),(43,8264825971336050040848),(44,14563901555),(45,623997044066183301240246247457),(46,1441257443538886688),(47,15101296848),(48,1008928925030752401),(49,12987588814957059997728),(50,8265006138415385100321),(51,139103322177681),(52,413),(56,1117015863360159837),(58,12322888955985366491143),(62,106114617384993),(63,614085965087268083579109228576),(64,9187482970183865409681),(66,53199193202678539496857735),(67,968388282986668167),(70,9298267021815732994144),(73,74357498236005668575912142),(76,1747449987371507729),(79,76473745623143324021235826),(80,79172420902959),(81,517962341498208278),(82,837765748428578951),(83,1121518915715145842),(85,114910240563337),(86,335),(87,74660061754823400429723828),(88,42041379178628777509725291117923516440),(89,1826912),(90,4169450606597081784352),(91,76171514168235261365592097),(96,127005338443921),(100,63),(103,7600707110802758688810),(105,13893066891),(109,1108009763550158962),(111,703177749083817277195007696902),(112,63144820787425165611592573603472171040),(113,76169927396920719559032864),(114,16913268824),(116,104581233990634565132025938),(117,596756922666754781139208569008),(118,1135043460573347992),(119,85219332284463),(120,6936868841489094409859680042598472),(121,9187586561772730458265),(123,8633945523490546639020),(124,1080987069696376894),(127,616566985978696676300192800902),(130,72846451641945226757963951),(136,100948516049636716015927310),(137,626470506330044367624853905523),(138,1085494515534733454),(139,8892371074009718390919),(140,4362534944),(141,53332488683552),(142,9076897086833556111474),(143,13892821131),(144,1085497266796888209),(145,999883789739106439),(146,4464548965583262318617),(147,1058472368081854637),(148,75264524606074572468822130),(150,552174456714464266745996755058),(155,75264524660122166715080909),(157,71032619992485685657419890),(167,35738289111072),(177,4243165515951831998493),(198,222104838832168),(213,222655064268806),(214,891425031574052344718489616454),(217,9298086833846011830353),(218,75264709154592199297220782),(228,1058448729185837225),(232,58827831894042),(236,1121530463406276722),(241,72846451601408981753872522),(242,9187586566721338212521),(247,1414190210337841178),(248,5760432135305891026069159831379994),(256,1121528813870252205),(257,14429692049),(260,871584748658467005220858331168),(261,623988277804297955955510034580),(263,91277847263391892178780174),(268,70730351639595781023146126),(282,62265435742876078438858784),(301,76473450479729097831727248),(302,68009899714159784504950952),(306,931005871429888224074912694385),(307,4243233056202145833007),(310,138553498763357),(311,106115422871705),(312,1121525515335147634),(314,98968060182643),(319,846782119958073996655630303238),(321,122609640841330),(335,5030646719237857898196177545134194),(345,136902151110825),(349,9335137971074227364009),(350,132504104542361),(352,1035929630933377194),(354,1139547610694869106),(356,16712130674),(376,9003029044094077141106),(378,9298275989428407902297),(380,5050916748228279694518374927654944),(381,1441231049958219808),(382,136905640812658),(386,1441187619047669792),(387,1441187619047604256),(389,129208120270962),(390,122056999026823),(392,2332739578539458082275106189066272),(400,98967791927438),(401,864776896872423488),(406,14430101639),(407,132505044328583),(415,72846304045474638944657577),(420,102816350888050),(439,12175328513094859710491),(448,1108019662846050418),(450,702645114417717281),(462,871585959134056320822714048544),(463,136902151053457),(464,1504246261309063238),(466,1504246261309030414),(467,1504245711217672206),(473,999912930488664206),(478,123323420671523352985853984),(479,581901642158387174701452550258),(484,2515318406800869481697668424515616),(490,71032693937111062030180550),(500,132506721984685),(501,8301998705754607124622),(505,9298122867041077305433),(514,15101255794),(515,96768432914478),(517,118761685409906),(519,9187586550226515804275),(523,136349642924089),(527,9298239982621621100591),(534,15705333875),(535,75263749811297729922900116),(539,1540279456911474758),(541,1540279456911376406),(542,481939041164967978),(543,9335137998015013961908),(547,1099002568859426930),(554,2023470),(564,1837521980254421017),(567,75264709114048804916887704),(588,4169432578454475628561),(592,190221686292554),(593,213311766110280),(594,190221686226970),(595,12766200854577230307354),(615,139103053611165),(624,100949106403997718168330257),(625,208915598835809),(626,104581381609634144050708506),(627,827020117203354891342584971278),(628,12322888959833724805134),(639,1585320401323098192),(640,1585320401323098144),(641,139104933027954),(642,1585320401323032608),(643,139104664330354),(645,4612203982966231621658),(649,8892344075504718643412),(653,75264524642104469267742834),(655,4243237584543737692202),(657,7969745625102869995655),(661,15436898419),(662,1711436585663037532),(665,16980123676),(669,1112521614883938509),(671,1558298802350678045),(673,1121523866068074662),(680,136905708339381),(683,1080987069696835665),(684,13355960682153647923242),(687,3383355),(690,626472924034087127944053293170),(694,9335137998015013798062),(695,9150634525732053311656),(700,114860719424487788259008541),(701,74357460865073831067000911),(703,1630433370859986986),(705,842266599142613106),(708,1121515066619011186),(712,208915598770268),(713,16577781874),(720,4612208489316651565088),(721,37480832969660159670714408),(726,1085496716638412973),(727,1058458625931321514),(730,9187564032779745624237),(732,76171182131347189663129773),(736,71032878404550149320851595),(737,118211392782471),(740,1657386792259289136),(744,1558308699163517002),(745,12323506033805235068998),(750,5050914270538354700687120524247155),(752,34155954825249060804501518),(753,76473745677178271937659064),(756,208915598835804),(757,136905641074802),(759,124259780698226),(762,1085481872359063724),(765,103371422682229364935557142),(767,14429692051),(771,121509860958346),(774,1139540463198052466),(775,3383358),(778,9039963040448148496552),(780,544999332492329016),(782,3539006),(785,70730425516595134570414106),(786,1121528813870317752),(788,129205166760051),(791,3440702),(792,481929145895927870),(798,3407934),(807,3506238),(808,3473470),(809,481935743167094846),(810,114860719424487788795879453),(816,74961702850856957110714520),(817,1040428282691068039),(821,9076897086833354768498),(822,235303877877822),(824,4243215056099166773310),(826,12987052816778656350240),(827,544971293200941088),(831,213856219643910),(837,224853617901608),(839,8265069192107898028065),(840,436899746759032864),(841,3547451),(842,1135030816055304348),(848,3186967),(850,3350807),(853,3514653),(854,136353804386393),(858,7453326875124634099821),(860,136349576077401),(861,3350823),(862,2914878323463230324753),(864,3481903),(865,11806208973589042167833),(866,3547439),(868,544992735422562360),(869,436897547735777312),(870,8633913992245169733770),(873,13892763783),(874,76473745650164369412382834),(880,3547457),(881,222656742391880),(882,7121285479051029528691),(886,123709286916241),(887,224306009833544),(889,139101174431889),(891,596757829582516449792287637680),(892,3187019),(896,1117015867252736089),(898,3481935),(899,3514703),(900,1504330932227276814),(902,3800425643785434152982),(905,3514711),(906,436893148682633245),(908,3416411),(910,96768768532615),(911,3514715),(916,12618117945200002408470),(917,563016481593065534),(918,130304208887976),(919,1085494517749383337),(923,9335137998013805895860),(925,3449191),(926,111225640025575111036100625),(929,122058274357419),(930,3416427),(931,3481963),(932,132503232192687),(933,128656552321179),(934,1058470171071824010),(935,9335174030111171772494),(938,1441187618846343200),(939,1139544862318485724),(940,139104060407989),(941,1139547610090455154),(942,9187523510829667721390),(946,8855364982672240386129),(948,74357830295416143441461423),(952,292764765259038737),(960,3959832602),(961,8523395675534191083655),(962,481917599077490714),(963,76171477328791963172225138),(965,35738087718944),(966,132504104632497),(969,1080969473349263407),(977,139104932864145),(978,14430101618),(979,1139547610493157490),(1002,1121511768487010418),(1004,1134992876326314011),(1006,12322934001327489499206),(1007,113809789468811),(1008,9076816013242089488498),(1009,8855220860884947025952),(1018,1108004270018969750),(1030,103371053648268698405306390),(1033,35738289045536),(1034,1139547609419415666),(1035,1008911880117420065),(1038,91282090217190828674506779),(1045,1008923428546789520),(1046,436893148279734301),(1047,132506252443793),(1053,9298276029012974133344),(1062,1121528811319820445),(1068,1117025214175879373),(1072,3959767066),(1073,136349643186265),(1075,139104396083393),(1083,1761394),(1084,74357424381469331744735432),(1085,50583038312474),(1086,76473745650164368942637170),(1087,9187586566719794389107),(1091,1558298802887548957),(1095,12987052816778052313120),(1097,815243352043864208),(1098,4206091864026900660242),(1101,1585320400450592800),(1104,15100723342),(1106,1139543212648366288),(1108,1139543212648317130),(1111,8707921670763091452043),(1112,132504104665263),(1113,842269349062525062),(1114,3121505),(1115,132506252411087),(1116,517964540521463834),(1117,14429659278),(1118,10268893270),(1120,13892968602),(1124,1121528813467541680),(1127,3514721),(1129,1139543211977195736),(1131,9335174021863425343602),(1132,34156102444237646553415709),(1134,1139547610090717298),(1136,10537361542),(1137,1826894),(1138,139103322177743),(1139,1040449725382910154),(1140,139103322103961),(1142,106115288629401),(1143,9298240005718076661856),(1146,9335174032858675486834),(1149,102814606057614),(1150,136353803935833),(1151,136354475982937),(1153,3416445),(1154,4612122918174683807776),(1155,1139547610493419634),(1156,3948067150369588371518),(1158,12987052816778924843040),(1164,106394769969700992501547040),(1166,106114617516185),(1167,999901931412439118),(1171,122058341294227),(1172,842266599142604915),(1173,999883239177895994),(1174,12550627462),(1176,1058448728514699406),(1177,8633913992795529773222),(1178,136905372475561),(1179,1035924683063902376),(1180,119311172780147),(1183,3383631),(1186,1108009767241400434),(1187,1013431426219999344),(1192,9187586558474799693938),(1193,9076883578782177681577),(1194,1139547609687761010),(1195,76473745564587181741637746),(1197,76473450479738444485828722),(1198,557140121031213908621675118728),(1200,9150670557827942449320),(1201,132505715417264),(1203,76473708761182573151494313),(1204,1139543212648267957),(1206,1558304301116940314),(1207,131945757794336),(1208,8634076139426088599690),(1209,3959767069),(1212,2398355978600413659161),(1213,1058472920589369458),(1214,623996742093032377854448730280),(1215,14429667481),(1217,14966702233),(1218,106114617417881),(1219,8191322756459936202887),(1220,4169256928722756689952),(1222,1121528814205984944),(1223,16712130646),(1224,98967926169768),(1226,8633918497494601515146),(1228,1117028512710705267),(1230,55616786497414924738887814),(1231,139103321661585),(1232,16577650802),(1233,16576823382),(1234,117657945956491),(1235,139104932995265),(1236,3579064710501731868689),(1237,999913480378310791),(1239,9187564032779678744752),(1240,8191291231259390566534),(1241,129207784136843),(1244,1139543212648317098),(1246,128655343083563),(1247,827020117424760866123138695182),(1250,16712130787),(1251,1085495065290580110),(1252,11745468558),(1255,8633913992245169840270),(1257,12483715218),(1258,8301976199303757439023),(1259,10268893322),(1260,15100723215),(1261,309514328670826703181588963354),(1262,4464548962835691454496),(1263,1085491220020134095),(1264,8892123369431062618246),(1266,9150593952648576835612),(1267,1711436585461702748),(1270,1080969475833340048),(1271,9150670557827942711496),(1273,123709622509772),(1274,132505379938449),(1275,609137532243669100349292068978),(1277,4464548963385447268384),(1279,4612194984016132833342),(1281,9335174032858675683442),(1282,1117015860944019485),(1283,102816418226315),(1287,13355929156955920621615),(1289,70729023428980979902242951),(1290,12953493680),(1292,138555110105300),(1297,122056327962763),(1298,9298276029012705771609),(1299,9150598492536249622680),(1301,1085495067438088337),(1304,139104060383445),(1305,208923115102300),(1306,129208052736139),(1308,9150269643441586962464),(1309,5050896939075019366194511887400992),(1311,123707608735891),(1313,1013431976714674321),(1317,563003285238792254),(1318,16577749207),(1321,11806479192865823457312),(1322,1711436585998639133),(1323,14966218835),(1324,132502896615563),(1325,8634076139976448901318),(1326,1139534415615697111),(1328,1121528813870252208),(1331,1121530463204991160),(1332,123709622419609),(1333,8356949506672030896337829201444889),(1334,8523206506205483950226),(1335,8892344075503913148561),(1336,1558314197057093658),(1339,114363102445710),(1342,594273485620945024532903297086),(1345,8670987639222433071242),(1348,114363102478471),(1349,100954161428872561093558286),(1350,114363102445713),(1351,69521425946094587946287304),(1352,1135035756072149085),(1353,8671005641525643567272),(1354,1504261104783187982),(1355,106114684625049),(1358,1121523315976634537),(1360,86321730273414),(1361,1121530463808970968),(1367,75264746021052700698525903),(1369,136901614207129),(1370,12618090917005168861206),(1373,1818799),(1377,12322933991431280402446),(1379,12013895848),(1382,123709958037712),(1383,135804787269840),(1384,26297235985448724523532298),(1386,98416425255046),(1390,15101264077),(1394,139104932864207),(1395,14564352151),(1400,1540294300385599558),(1401,1135020362305347662),(1405,562985691509030944),(1406,131955220553809),(1407,132502896590993),(1412,129207784521837),(1415,9298240006267967471818),(1416,80274080784518),(1417,9799082127),(1418,26297235985448174767718406),(1421,9335137998015014084814),(1423,12953387165),(1426,12885418031),(1432,13208337187768711700559),(1433,7600743172038122463310),(1435,1085495068377948360),(1437,8523391176882903441608),(1441,1058448728716075162),(1442,9335137998014946984137),(1444,1085495067505336465),(1447,9335169526511208620205),(1451,134702188298408),(1455,132506990739537),(1457,1139543212648243401),(1465,13892788359),(1466,15100756110),(1467,132506252443863),(1470,16980074664),(1474,1139544862318362829),(1475,96217603448967),(1476,76171514199766513923932334),(1477,16711999710),(1478,436884901942657053),(1479,1695919),(1480,62126769430560),(1481,136903762043084),(1483,136903761952921),(1484,136902151110809),(1486,76171514222288359344644211),(1487,28724166703),(1488,98967926202513),(1489,12618608822715979284559),(1491,1085491220154286256),(1494,9335174030110903435433),(1495,1121528813870022824),(1497,1558308698827866138),(1498,12618036865013211848726),(1500,13892796561),(1501,1008925627905581208),(1502,69521425959608685430431946),(1506,16711925874),(1507,76473708761182573084483798),(1509,121510599155912),(1515,1139543212648243404),(1518,13892968595),(1519,132505111371949),(1525,70730536107033769406750889),(1526,9187564043226314031272),(1529,1121523315305160857),(1531,122056059527303),(1533,8191349778607792300230),(1534,139104395993295),(1535,76473745677193667248193745),(1540,1504311682318065678),(1549,13892763793),(1552,9335174030110903435477),(1554,1108019663920054386),(1555,79169199677487),(1559,9076766471994505019527),(1561,129205167079563),(1563,72845197015616696140071048),(1564,12550733981),(1565,4464548965584940433470),(1574,1085463728873414798),(1576,72846377854976078946623630),(1577,1085463729074946190),(1578,119311374639250),(1579,1932087675817869326),(1581,1108009767711449202),(1583,10470006877),(1586,1085463728604979342),(1588,114912791191690),(1590,106115221545105),(1591,135805190013017),(1592,1121530463808970936),(1594,5423856196618853646376),(1595,12953026588),(1602,15503966322),(1604,127008627212377),(1606,12080996520),(1607,1135012671227527324),(1611,136352327991353),(1612,1135030815048302737),(1613,75264524642103368145567896),(1616,14429937811),(1618,15101264080),(1619,31131758528153741401669642),(1622,129204025663563),(1623,1135039063265132714),(1629,1049465171377447046),(1631,128658296430691),(1632,12886327359),(1636,15101296856),(1637,1558308699163516954),(1639,86321931640974),(1641,15100756118),(1643,113809789468807),(1644,12618036865563303231567),(1645,11806479192865622130720),(1646,963885233048445062),(1654,4612122915424159662105),(1656,1013431426153570446),(1657,101716571013289),(1659,1441283826516353056),(1661,1121528813870227632),(1665,2040023),(1666,12886425663),(1667,1121528813467713756),(1672,69521499773585684761477273),(1674,102816418168989),(1680,871582331471090706600543387680),(1682,126449676312647),(1684,1121520017173250252),(1686,235851418779674),(1690,1121520017173307600),(1692,72846414644858892733243561),(1697,136904834941030),(1698,76169411027718040785748122),(1699,1121524412400894064),(1701,136905372786861),(1702,68009973487623629851263120),(1705,102816485367922),(1722,1134986277444886544),(1723,1826902)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574520 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13cc3338c5b11ad 0x2a404f85288153 0x1f9a04fc66711ea 0xa3c6798cc1029e) (w 0x28c42c280a70066 0x199c47a80a9013e 0x64405a8d46818f 0xcc3f3854b031e)) (q (w 0x1f6c3d38595014e 0x21f406386d50436 0x13bc5dd8bd712f6 0x28c42c284f30046) (w 0x199c47a809f0152 0x1f9c4c487f2816b 0xc1469040c7964a 0x2f430786d70e4a))) (q (q (w 0x341432e82ed02be 0x1f6c67981c90b0a 0xd843d3828f018e 0x2d424b835906be) (w 0x27c5eb897b10fa 0x140c22d8bbb0152 0x644279866711ea 0x13bc0118033031e)) (q (w 0x199c08e409f814e 0x11943d740a789e6 0x27e04f87f88153 0x1ebc2798ced0fd5) (w 0x27c01980230192 0x168a011c4ef0fda 0x27e0f9822f0452 0x33da05aca4313e5)))) (q (q (q (w 0x43e592860f0dae 0x1e603d80790cfd 0x14a41af8bcb0b5d 0x1e9c40a81f912ae) (w 0x1ee2818955088e 0x1fba08ecb1b12d1 0x100432984f91212 0x13e41d041338192)) (q (w 0x31407d413d8942 0x1a9400983c500ea 0x20437785f70f2a 0x1c94559889b0c8e) (w 0x194430781d70e0a 0xc9451a874d007a 0x23fc3d787ef0fe2 0x429581330066))) (q (q (w 0x13d4333845b0802 0x1174232846109de 0x4e06484f30fd6 0x6b42a7800d0339) (w 0x1d0429285310a6a 0x1bbc37186bb0e6a 0x4f41b38369064a 0xf438c873b0e0a)) (q (w 0x118c31e862f0ca2 0x324192845d08c2 0x4c27987eb040e 0x155c0368110801b) (w 0x264411f823d0442 0x192414481951526 0x14d42a581970c86 0x13d4333851d0a62))))) (q (q (q (q (w 0x1fac192852f09de 0x18543a6407589e6 0x28d403a81d9128a 0x8c29784f50cce) (w 0x2061db85b480eb 0x1b3403684e91516 0x26443f08005034e 0x254419281d303aa)) (q (w 0x30944a28b57050a 0x4ce333852f0a52 0x155c318804710a1 0x4cc49b8749047a) (w 0x309405b828516ae 0x1d429488dd128a 0x13bc27a86670046 0x18bc39d83250a5e))) (q (q (w 0x13cc3f586510e0a 0xfec20187f70192 0x1174231845b001a 0x3600984f30fd6) (w 0x212a03ac4f311f9 0x4ce1db83c30a36 0x241c0218563099d 0x1c5405b87d1027b)) (q (w 0xda424f81330d22 0x146c2e9413f8192 0x116c09f83a1076e 0x1fac219802309ea) (w 0x324328870509e6 0x16240368320827f 0x13e40218919152a 0x116c32984a909f6)))) (q (q (q (w 0x32430787250046 0x12a40218a908283 0x141409e80b68087 0x4cc38a87d10086) (w 0x2b430787250282 0x13cc3f5845b027e 0x1d43f380c90046 0x8fc2da40438026)) (q (w 0x18c43ee83b71086 0x5041fd843312a2 0x16240568369032a 0x10c3dd88410a52) (w 0x1fac232866708b6 0x1d4011800d09e6 0x652021c0c90026 0xc2c13887690b72))) (q (q (w 0x8c27a8667058a 0x6540ff8a928267 0x10c09987bb0b12 0x4c00680750046) (w 0x13cc3f5845b08ca 0x314c39685d6801b 0x343f64013847e 0x2a4059400d89de)) (q (w 0x13cc3f5800d1306 0x118c33a400d91c6 0x1d608e843e8087 0x83208ec08b02d9) (w 0x324183413d8192 0x5060648a4a827f 0x18620a4c0c914a5 0x32430e414b8192)))))) (q (q (q (q (q (w 0x53e064862e829b 0x193a0a8c0c90c79 0x32432841538192 0x55e064865282ab) (w 0x1b2a0acc0c90ce1 0x3244ff415b8192 0x57e064869082bb 0x27ea0b0c0c90e55)) (q (w 0x324409416b8192 0x5de064890482db 0x12620bcc0c90791 0x324364417b8192) (w 0x5fe064867682fb 0x21ea0c0c0c914f9 0x32445c41838192 0x61e0648c3a830b))) (q (q (w 0x1c320c5c0c914d5 0x32421e418f8192 0x676064866c832f 0x17820cfc0c91211) (w 0x32411a41a38192 0x6b606487e2834b 0x188a0d8c0c912f1 0x3244d441bb8192)) (q (w 0x70606489da837f 0x142a0e2c0c90e29 0x3244ee41c78192 0x1fe064807e8393) (w 0x33a0eac0c91471 0x32402940cf8192 0xf6064803c80a7 0x11a051c0c90145)))) (q (q (q (w 0x3240b140478192 0xbe064802e82c7 0x83a0ebc0c90a3d 0x32413341d98192) (w 0x2c606480b083b7 0x49207cc0c901f1 0x13bc5a240c98192 0x77e27788d2824b)) (q (w 0x2aba0f0c19117d5 0x187c0da41eb8c42 0x7d62c989f6836b 0x26c2099c0010265) (w 0x284c49941f79356 0x7f61648a0283f7 0x1e12102c593053d 0x2b44df420d84d2))) (q (q (w 0x169c45781e2815b 0xc3400441e387ae 0x39c61b831a841f 0x7040b6421181fa) (w 0xc9462b81528383 0x14b445a85048427 0x85e12b872e842b 0x1fe42ca84af0429)) (q (w 0x7945d6898d076e 0x189423785f7037a 0x6f63f98d431546 0x920f2c72f0329) (w 0x31b43ed407d80fa 0x19c52e80b4842b 0x239c2b740b589e6 0x11f459b8bcb04aa))))) (q (q (q (q (w 0x22dc5bb8ba708f6 0x58210ec4f307be 0x24e422c422798be 0x20d2114c4f30fea) (w 0x62640887a10312 0x13fa115c3850fcd 0x175c3c9401b8036 0x89c40d42338446)) (q (w 0x13cc69a42279032 0x35dc05487ec846b 0x295c5d1423789de 0x54c38982370002) (w 0x8e647184f30fd6 0x5663f481590fdd 0x5fe20b817f0fed 0x216c50282e70fad))) (q (q (w 0x8dc40c80350236 0xd42588c768487 0x1e342ec424d992e 0x93e13b87e701f2) (w 0x13d412780350c09 0xd3420c86e30ec6 0x9340be814b0a96 0x46c0ad837f076e)) (q (w 0x5fc1218239046e 0x5fe27780330fda 0x1c4c578834701e1 0x3c60a9811b02b6) (w 0x46a121c0350ff1 0x5fc11b89550952 0x13cc5c28128849b 0x12a4174876505fa)))) (q (q (q (w 0x5fc11b811b02b6 0x1fb411c82370486 0x934121412989de 0x8c0948195046e) (w 0x13bc3f6823902fe 0x49a094c03309ea 0x16ac3ac41278476 0x1fac006815882ff)) (q (w 0xd211bc00109e6 0x13d411b423988c6 0x12602481e8846f 0x25f20f4c2451a71) (w 0x34440fd893301fe 0x9240c8819305c2 0x344207fc129004a 0x4a40128249191a))) (q (q (w 0x234136815e83f7 0x22c417082438aae 0xb7c15084f500c2 0x4a401282370cce) (w 0x92454b81fa849b 0x9340948025046e 0x2c412140018002 0x4a4086866700c2)) (q (w 0x427982370fd6 0x9411b898509ea 0x1f411b40018252 0x92000c0010252) (w 0x8dc000812904de 0xbf4638400189de 0x1f60008129054a 0x2c63f781790fed))))))) (q (q (q (q (q (q (w 0x17ba086c8ff0fe6 0x17ba0bcc0010616 0x3fc68889610b0a 0x4a401280010492) (w 0x25a402440ff8322 0x224626824b0172 0x46c0d283b70952 0x1fac094802500fe)) (q (w 0x340c984f509e6 0x2e6136811a8093 0x1fb4024c00d0092 0x4c0f242378066) (w 0xedc06080891742 0x9427a807f034a 0x79627987eb0252 0x792082c4f30209))) (q (q (w 0x7963f68237001a 0x314407e80db0059 0x319400989c714da 0x3040448c4d032a) (w 0x9411b81e5102e 0x4e33380010252 0x35d40448ccf0031 0xedc1748af3078a)) (q (w 0x4a427a811b02b6 0x94016c00d0033 0xcc3f681290026 0x9140f0833e81b7) (w 0x2244ce41e189e6 0x2407e8ccf01ce 0x654158811714b2 0x4c06d810503c2)))) (q (q (q (w 0x4e27a8129004a 0x3e206dc0010bdd 0x4c00680f989ea 0xefc0d081f48027) (w 0x68600084f3040a 0x29404481a718c9 0x6440948025102e 0x1260098049034f)) (q (w 0x4a401280330059 0xbb2016c7ed0092 0x13d409480250b5a 0x205c03f4049805a) (w 0x6540f483b713ea 0x13cc3f58b4f0a0e 0x14a4094802505e2 0xb400080130092))) (q (q (w 0x1943ec84e483c3 0x784136811b0bd2 0x1c7c00682f10bee 0x14a403481530eea) (w 0x4c27a80010092 0x24ca024c7ed005a 0x4ac09781b9178e 0x23c0b4800901ce)) (q (w 0x91415d812d012a 0x42798b4f032a 0xbba032c129004a 0x82a047c4f50b5a) (w 0x9cc06c80d10852 0x14a417887870c36 0xb40248065011e 0x4a401280010cce))))) (q (q (q (q (w 0x4e00680f90026 0x67a016cba10061 0x2154423884f0786 0xc940274031904e) (w 0xb4094404999b2 0x124347402d8002 0x1c942ab815b0312 0x54c389870700d2)) (q (w 0xfec0ab88268093 0x155c14187f1030e 0x22c4136808d02f2 0x433382a105c2) (w 0x13cc3f5806109ea 0x94009891d163e 0x2864335404f8252 0x2f7c1f4882b0a72))) (q (q (w 0xb9400084f30cce 0x9411d81f90436 0xbc3f940658252 0x9b40368065015a) (w 0x68417289c90fe2 0x18427a804f032a 0x4c012891d163e 0x1c7c074404f8252)) (q (w 0xa0c0a9818707f6 0xb842ab826d011a 0x13d4000866701fe 0x2c7c27987eb00c2) (w 0x4a40128013123a 0x61c0184065809e 0xb94093826d011a 0x1940fd81950aae)))) (q (q (q (w 0x18448e8b1f009e 0x4a401286670026 0x4e27a84f30fd6 0x1b34003840d0505) (w 0x14e449989ed0112 0x1f42458a67014e 0x162417e82a504e2 0x4a401280010326)) (q (w 0x139a018c01309e6 0x14042d08725127e 0x17dc40b826d0166 0x2e5c4158aa30422) (w 0x33ec03680890b66 0x175400680090156 0x45c100823f138e 0x942ae810514b2))) (q (q (w 0xc40ca84f50252 0x13e00080130046 0x1f943e188d90fe5 0xbac3f880330fd2) (w 0x65427a85650616 0x400980230062 0x15ec3f94031809e 0x199c3f887f90fd2)) (q (w 0x4c09480250266 0x1fb401884f5009e 0x13e0d3811a8063 0xba40bf85710952) (w 0x124c5cb87a70a52 0x162415280db001a 0x4c01880230252 0x8f402440658002)))))) (q (q (q (q (q (w 0x1ec160800d047e 0x94032819503f2 0x13d427987eb0252 0xc400080130046) (w 0x194136804e80cb 0xa943228571001a 0x1624249866705fa 0x400980230252)) (q (w 0x2cc4347404f8062 0x92c090407b8312 0x6439d807a811b 0x3427a87eb029e) (w 0x13c2a5851d09e6 0x29c29485a7011a 0xa943228571172e 0xc4011849305fa))) (q (q (w 0x400985890916 0x6609480250cce 0xbc40ad85eb0101 0x8fc29480b7001a) (w 0x13d409480250b5a 0x640ca80650062 0x13e00080130046 0x1ee136800d0301)) (q (w 0x19627a804f00ca 0x21410f8ccf0095 0x3402480891742 0x640ca804f00ca) (w 0x13cc3f58129004a 0x4009802309ea 0x267200cc7ed0062 0x1624141828b15ce)))) (q (q (q (w 0x2e64052823b032a 0x6403082ab163e 0x9400080130046 0x23ec45940138252) (w 0x22457f824b0cc6 0x4c0948025102e 0x4c16b80b88033 0x3aa00cc019001a)) (q (w 0x4c40958963084e 0x2bfc62989e102d2 0x65408b81d3047e 0x9400984f30562) (w 0x25466e40318252 0x45412289530e5e 0x199c00c80318062 0x13d4094802509e6))) (q (q (w 0x4c16b807a8033 0x160a024c01909ea 0x74c01b8009028a 0xde5038001032a) (w 0x35dc40b855700fd 0x6402480370182 0x13d40098129004a 0x1260c88c388033)) (q (w 0x9427986670061 0x6a018c4f50252 0xb74034815b0e4a 0xdc0608557001a) (w 0x13d400c80490062 0x660098129004a 0x6e000802316f9 0x1fe41bc86b51475))))) (q (q (q (q (w 0x16c00387f30a96 0x1f416b8c5514ce 0x1f542c482fd054a 0x13d4279852f0002) (w 0x4a401280130266 0x1fcc48189e68063 0x14043f887f90e4e 0x6c6a5826d00b6)) (q (w 0x340998031032a 0x9400c80010046 0x8c61c81290026 0x6600980010032) (w 0x224c1458c550a45 0x59411083810012 0x774146814502ce 0x354c2948c331686))) (q (q (w 0x4a427986670bde 0x7fc49b401b8002 0xc600d819503a6 0x4294813b1261) (w 0xb440b81a4806f 0xc427a8a07001a 0x9400980190036 0xb743c3400d8252)) (q (w 0x2e1c094401b8692 0xb400d8008805b 0x281c68a8023006e 0x6400682d50286) (w 0x4a401280010cce 0x4c13787ed0026 0x62778129004a 0x2d8c59d400d990a)))) (q (q (q (w 0x296a009c03b0226 0x1faa00cc00117f6 0x6e22d84630076 0x401d833507a9) (w 0xee425f85048047 0x1a2c23483bc804b 0x1fe2012c0250522 0x1dd4271402d95f6)) (q (w 0x7cc2be403180d2 0x259c4ad4037839e 0x12e35e87aa8093 0x19a2027c35513dd) (w 0x13c452405b8002 0x32b42c8404f8b4a 0x18444fa4061894a 0x1962d288a517fe))) (q (q (w 0x298410b824b17d9 0x24c23b8c2080f7 0x157430f807b13ea 0x1f62408b9c80f7) (w 0x187c032842d00f5 0x45c540658aba 0x15745a4879480f7 0x1fa41db8afd078a)) (q (w 0x21659988268103 0x29ba046cbc50219 0x2ef2047c00107e2 0x145c00c8cf1075a) (w 0x41ef821d116e 0x2f7410789ce8033 0x24e00088c10136 0x274a018c5f90061)))))))) (q (q (q (q (q (q (q (w 0x2563ad88dd01ba 0x230401080510125 0x1b407781708043 0x40a686c503b2) (w 0x2f7451a800880a3 0x285415d81948127 0x2962b68249061e 0x29429582e1015d)) (q (w 0x1c740b940a58b4a 0x404d80930492 0x26e29f85328127 0x743f28a8306ca) (w 0x5c200ec0010cd2 0x7400080911366 0x1e94046401d8a56 0x43f6864d003a))) (q (q (w 0x306c0fb8bb8803b 0x12bc0238063076e 0x1c7c3f6801d0ff2 0x760008153119e) (w 0x63465381ab0419 0x16641b681db00c7 0x1d1465f81d70b02 0x1fbc0cd819902a2)) (q (w 0x1cf460d8794811b 0x25405887f70d72 0x2563f787f30c9a 0x2543fc84af005d) (w 0x1f6c4de8051011a 0x743f885290042 0x1fb43f280690ea6 0x3224078401d8fe6)))) (q (q (q (w 0x4642852f0fda 0x3214007803b0fd6 0x76000801d0732 0x23fc3e18a9d163d) (w 0x1fac20080f1110e 0xe64007842d0076 0x1c7c29787ed0fca 0xb8c426402f82a6)) (q (w 0xc43e187f7011b 0x1c7c34987f90caa 0x54c0a687750ada 0x2563f280690a56) (w 0xedc3fc89690e6d 0x243402180350952 0x54c3fb88ff119e 0x19a44d089a30592))) (q (q (w 0x743f68093012a 0x20740f740938002 0x76c0318001006e 0x1b14349874506da) (w 0x5440cb81990336 0x32fc0eb8051029a 0xb842fa40378fde 0x1fdc3f58043076e)) (q (w 0x10e4d382e510ee 0x146196840b0011 0x47c028808d11fd 0xd42bc845b0f86) (w 0x1a4c3ba80430ff2 0x534034871f119e 0xdc00e87ed02a6 0x1fc401087db137a))))) (q (q (q (q (w 0x19a201bc7e50126 0x10e00082e5014a 0x157409b80f30f5d 0xc4463788ff08ca) (w 0x15dc02187f9095e 0x14bc00e87ed0732 0xdc007803b0fd6 0x321401b802f0002)) (q (w 0x1d0a00ec001006e 0xf14023402f8002 0xfa42a88194806f 0x10e30f89350aba) (w 0x14612482c1061d 0x9240288a151919 0x18e12480f680a3 0x2f12046c5a510cd))) (q (q (w 0x455d40938002 0x1f944168532814b 0x29e00e87ed15fa 0x29c055c0470ff1) (w 0x29e00e87ed15fa 0x24d404080510129 0x1fb401880470fee 0x268447f803480a3)) (q (w 0x1fe40288669178a 0x743f680a7011a 0xda404d40518002 0x1fb43f281530e3e) (w 0x1ae2040c7f10fd2 0x1e5458f816f073e 0x29c41e287c3026a 0xda401a80470af2)))) (q (q (q (w 0x1a438f86930eea 0x1fb43f28153029a 0x2043fc87f10fd2 0x76000801d00a2) (w 0x1e444f281bf0f91 0x41da40478f5a 0x206000817280a3 0x114a046c00102e9)) (q (w 0x40b740958002 0x29e00081708137 0x247a056c001124d 0x449540af8002) (w 0x2ce0008a268163 0x1e0a05bc001151d 0x45fb40c18002 0x366000851281a3))) (q (q (w 0x86206dc0010d29 0x42e040dd8002 0x3a60008acc81cf 0x288a075c0010cc1) (w 0x44ae40ef8002 0x3de000897081e7 0x4da07cc0010765 0x468340ff8002)) (q (w 0x43600089aa820b 0x34a2089c001174d 0x44c341158002 0x47e0008122822f) (w 0x78a08ec0010239 0x130410440018002 0x11e071804705ea 0x2d466485dd03f9)))))) (q (q (q (q (q (w 0x1f6a071c23508fa 0xfdc6524121848e 0x3fc08a412395ba 0x81c04e411587be) (w 0x49e10381e6813b 0x1f6a094c2410fb5 0x3743ed40898112 0x4ae103825c81bb)) (q (w 0x15b2096c20717d9 0x81c5c4412f840e 0x4de10389948267 0x6b209dcb8f0fb5) (w 0x81c0da414f840e 0x596103825a82af 0x35320b3c2070eb9 0x2943ed4169840e))) (q (q (w 0xbe103802e814b 0x1f6a010c0210fb5 0x5465d406380c6 0x24407340158176) (w 0x48404484068177 0x85450a80dd191a 0x178a044c1210112 0xcc00e40e78ac6)) (q (w 0x486254805e803b 0x1fe405280670141 0x12a41db81610b92 0x157c6648ca50ea6) (w 0x31d2050c02700b2 0xa540048781039a 0x5f404b8861053a 0x1ebc1f581390176)))) (q (q (q (w 0x239447489a108b6 0x28401387c300b6 0x1fdc3f987ef0a9a 0x286052801d0fca) (w 0x267c05a82650de5 0x1a40bd87670f2a 0x153405280a10fd2 0x743fb87f30fde)) (q (w 0x4e425d80608143 0x1c7c3ba80a5005e 0x2843fc819d00d2 0x9c3e187e50fe6) (w 0x12a40b04061803a 0x1640ef8cc90ff2 0x2582050c01d004e 0x49430689ef0256))) (q (q (w 0x12617285a50092 0xf7c06d80e90635 0x600e80270002 0x17c2c784a91465) (w 0x13a410983b706ca 0x1c1c00087e900ee 0x1fe403481530eea 0x11544d1802f0092)) (q (w 0x23c3ca80a100b6 0x1fdc3f7801d00c2 0xc3c03680dc8003 0x6541e381290e12) (w 0x8417287950fd2 0xb843f987070112 0x742010c00102a6 0x9c3e1802f8272))))) (q (q (q (q (w 0x1f9400080210fe2 0xedc0904021803a 0x843fc815d13ce 0x1fbc00e87f30a9a) (w 0x1a43ba87f10fee 0xbc03140218002 0x9c3e187e505ca 0x1fe2017c7f1003a)) (q (w 0x1a4c010802f0af2 0x54c0a687750e3e 0x1f9400087f100d2 0x600e80270f86) (w 0x1e543f580770345 0x1e8c05287e901c6 0x43f7801d15ca 0x1a4c32a40218fe6))) (q (q (w 0x54c0a687750e3e 0x9c3e187e50abe 0x24c01087f9003a 0x4e40e340218002) (w 0x41404987f90952 0x1f0c3f28021134e 0x6000801d004e 0x1f0c01481630fd5)) (q (w 0x3402c8cc90952 0x7400087e5004e 0x12a41db81868003 0x17dc2a58757114a) (w 0x76231814b02fa 0x22c010c04f14ed 0x33c402f402f87c6 0x3a442c84da8093)))) (q (q (q (w 0x122027c3df00be 0xfc4089405987c2 0x17e57d82fb0446 0xd2030c1350239) (w 0x1dd436b84af01c2 0x118c078406380d2 0x2a32044c819101e 0x39c324408f87c6)) (q (w 0xbe2050c61f172e 0x5454640b5895e 0x560458a2b07c6 0x6dc0508b931935) (w 0x4b40b385b1175a 0x2862ae854302ae 0x43a024c3df0091 0x4ec00087e70066))) (q (q (w 0x7140f885008177 0x2e343aa84b10272 0x1b5c0a988cf0d56 0x843fc40dd80d2) (w 0x5ac01a83b70043 0x3743e18aa10d72 0x1f9400087e70176 0x17c01040e18fee)) (q (w 0x2ec07087ed07be 0x1b5c3f280010fce 0xbea010c13b00d2 0x43f381d100c2) (w 0x4ec03486d70fca 0x1ebc21d88bc80c3 0xedc53b818b063a 0x1a43fb86b902d6))))))) (q (q (q (q (q (q (w 0x38607a81530e26 0x18407080490fd9 0x1f9c05d80210fe2 0x22c17d40218002) (w 0x1a436b80210093 0x8609d80010fce 0x80c01682230029 0x23fc05c402d805e)) (q (w 0xb601784f7005a 0x1fe4016805f0fd9 0xbec01783e3010e 0x27ba016c0690dae) (w 0x14202fca890afe 0x1fac2e183370e96 0x18604b87f70392 0xf5c03083df0fd9))) (q (q (w 0x26f43f8805f076e 0x843a2832f005a 0x43f387e502a2 0x8601980bb0276) (w 0x3c01d80f10fd5 0x8400d852f0732 0x843f6800d0fee 0xf7c11181128037)) (q (w 0x2e443f980218f16 0x4ec00087e70fca 0x1d3a00dc0330036 0x1f9a016c39901fe) (w 0x17e000803b92de 0x42461740618276 0x1e52043c621012e 0x2bec111822d002a)))) (q (q (q (w 0xfc0078092802b 0x18a05dc01b0732 0x52031c7f90c42 0x2ec3fc8063016a) (w 0x43f387e50fda 0x5600d80610276 0x43f380210fc9 0x560198061002a)) (q (w 0x6e019805f0149 0x2bec66d82250049 0x2ecc06180fa8043 0xc9c1cd818b0d42) (w 0x2bc405183b70946 0x1fac47f81c9121a 0x1c4c00087e70036 0x1c9444781530e3e))) (q (q (w 0x1fa43f687e50abe 0xbea012c7f7002a 0x1b5c3e180250406 0x1f943f6855f01ba) (w 0x9605280010fce 0x1dd452a89471949 0x3c2af87c31992 0x16f43f280270fee)) (q (w 0x9601980250036 0x1eea02fc46502b1 0x3022030c7b5156a 0x1e543fa8077078a) (w 0x1fac4c782030206 0x18e00a87e90fda 0x1e5404d80ef13ad 0x9c3f6806309c2))))) (q (q (q (q (w 0x1c143f788e1001e 0x543f4802502aa 0x27c0b64063814a 0x26f4507858106fa) (w 0x1fe40978cbf0fe2 0x1ebc0d886c30042 0x1b5c392874700c6 0xcc295806902aa)) (q (w 0x1fb43f280010fce 0x543f4801b004e 0x2fcc5d74063814a 0x3c3128aa30512) (w 0x14bc30f81bd0036 0xcc2de800100c6 0x6c01280270fda 0x8b40b64063801e))) (q (q (w 0xcc068809f8f2a 0x29400080b58fce 0xf1402940bb80c6 0x1fd43ca831d00ee) (w 0x1fac4c782030212 0x543f4800f0fda 0x1fe4032815880a7 0x1b5c39280210f2a)) (q (w 0x119403481b1037e 0x18c05d87af00a6 0x1f9c3f287ed0fd2 0x9c01980150002) (w 0x8605280250036 0x1f9401080dd0f85 0x8600087e70066 0x843f683f11949)))) (q (q (q (w 0x3c0b6822d0f2a 0x6c00087e70066 0x1e41d3401b814a 0x10dc2518403093e) (w 0x1fac47f8325121a 0x1c4c447809f0406 0x5540a987250e0a 0x1fa400087e700d2)) (q (w 0x2943f687f7002a 0x406e87e68043 0x1fb401087c30fca 0x32c5da87ea8043) (w 0xa4c44a8877018a 0x1e0438981ed035e 0x4e40a9816d0232 0x8401387c312e6))) (q (q (w 0x1f943f487f70fde 0x6c00a80010fce 0x400d800c8003 0x6c04940018066) (w 0x5615c80018002 0x75a00dc2d30001 0x8641b883511de 0x2012c2cd0001)) (q (w 0x50c0004053828e 0x1960a2800080c7 0x203cc2dd0001 0xb3c00040bb8596) (w 0x31616380008187 0x2056c0ad0001 0x24b400040af815e 0x5600a80b08197)))))) (q (q (q (q (q (w 0x2058ca3f0001 0x328400040dd8dca 0x38e6a2800081c3 0x2073c2d10001) (w 0x18a400040e9826e 0x3c6494800081df 0x207dc2db0001 0x7043e1400181a6)) (q (w 0x16a069c7f90fce 0x2bf405541039332 0x1fbc2ac87e88157 0x44e258896c820b) (w 0x40408ec05f00c1 0x4143f8412181ea 0x49609f87e6820b 0x4a60aa87470209))) (q (q (w 0x4ae0a686e10249 0x7543f3412d8446 0x4de25387ea825f 0x4f209cc0ab0fd9) (w 0x65209dc1550d82 0x50e1cf813d8186 0x51629580c51371 0x20620a1c0250285)) (q (w 0x1f020a3c80f0472 0x206a0a5c85b0e52 0xdfc2504147828e 0xc9c5688b150222) (w 0x26c00b809c82af 0x2c440534159814e 0x58e084811e82bb 0x2320b3c33b0451)))) (q (q (q (w 0x5ae052809d15aa 0x3c413a8193024d 0x5be002812781d2 0x5c6052816b01d1) (w 0x29a01dc03b0149 0xc8c0c24173812e 0x9b40c24175901e 0x5ee077800882f3)) (q (w 0x4ca01dc0330075 0x3c2050c0a50142 0x28407781290396 0xec00480ef085a) (w 0x17e02f87ae8253 0x1fac099c07b0fda 0x4a609480ad1a06 0x52440c80c90f65))) (q (q (w 0x80c136811b144a 0x54c4678c97073a 0x29a064c14d0dc2 0x5260788009009a) (w 0x46c00e807900e1 0x1c043f58c9701ca 0x2b4094803b01c2 0x85c563401d8292)) (q (w 0x3a40b883b701f6 0x1c00e815b01ca 0x4a401d80e10e02 0x40c0528149015a) (w 0x1fb40a4812901c2 0x1fa401b8794803b 0x1c4c090811f0ff2 0x27143f5807502a6))))) (q (q (q (q (w 0xec02d807b0c42 0x8b43f34037803a 0x1b4038c13b0f2a 0x72c0848163011a) (w 0x1fa072c00501e2 0x16c03c853716be 0x1e601d80750b4a 0xc07680d102b1)) (q (w 0x1d403c852a80ff 0xdc07287eb00fe 0x49c00e803b014a 0x740028003014a) (w 0x5843d4401d8fda 0x5b40d9822d006f 0xea40b2407f82be 0x2934017808d1152))) (q (q (w 0x4e02d8013020e 0xbe07e8c970231 0x22401780490119 0x4c3f589990a5e) (w 0x14ec0a6874f0dc2 0x5ec1cc80a500b6 0x206a009c03b003a 0x12640788190062)) (q (w 0x1fb43fb80310ff1 0x1e52044c0131a06 0x26bc18b8343011e 0x1f9c09f8223045a) (w 0x1b8401d801d014a 0x7403d80ff029a 0x1eaa072c0890076 0x22c3d4879f0062)))) (q (q (q (w 0xbc0b6808d045a 0x2243f580e5028e 0x74052817b0026 0x232009c01d02e6) (w 0xc6045808f089a 0x15602a844d00a1 0x16c3f3803105f5 0x22604f80a48063)) (q (w 0x2940a686e10061 0x52018c01d0076 0x5608580a70122 0x1c047c0d501d1) (w 0x4c01880a5002a 0x22c02e4015803a 0x5343708015011a 0x5ba00ac01d014a))) (q (q (w 0x29400980150006 0x3b403c85fa8027 0x40407a807b0e02 0x4243f581530e26) (w 0x1fb200ac0130196 0x54c3898015023a 0x3d408481010fd6 0x59a00ac0130196)) (q (w 0x1fa00ec0650c4e 0x20ec02480c901a2 0x340c00e814504da 0x4c0658063014a) (w 0x1fb200ac0150076 0x1ec00a87eb00f2 0xc4069883a8063 0x4c031813500f6))))))))) (q (q (q (q (q (q (q (w 0xc40a281788063 0x4d401d80150fd6 0x7200ac01300c6 0x44c3f8401d8212) (w 0x1c7c3f687e90f86 0x18c09a801502a6 0x32c00940158026 0x9b4282883a8063)) (q (w 0xddc1db88cf028a 0x3e40288a7702a6 0x25c00e8087066e 0x4c03180530062) (w 0xbea018c03b002a 0x2940a280c107c6 0xddc0284049812e 0x176060833907ae))) (q (q (w 0x1744cc800f007d 0xe64029805b0092 0x5e404b814d0dc2 0xec3f581750196) (w 0x540098063026a 0x3c2009c0330062 0x3840bd4015809a 0x1ec00d80ec8063)) (q (w 0x4c018817b015a 0x16c09989988077 0x2b401887eb0076 0x2c4c053403b82f6) (w 0x72c0238020807f 0x25fc06e80e71a06 0x4c00d8153119e 0x86014803b007e)))) (q (q (q (w 0x21e2024c0250329 0x654151840f001e 0x188403e887f0186 0x4c01480210036) (w 0x39c02387ec8043 0x840098153119e 0x4c4bf801b007e 0x28402f402181c2)) (q (w 0x2b407687ed0156 0x8400d87eb0292 0x86009803b085a 0x56401dc083014d) (w 0xe05280210006 0x3143a640218196 0xc00e852b00a6 0xfec0c1401d8042))) (q (q (w 0x23b4098403f812a 0x82445d80c30022 0x5dc22d803f0c42 0x6c13684e50376) (w 0x1c7c4678045003a 0x4d4009810902a6 0x76010800300c6 0x8615e80c30091)) (q (w 0x7400d81790fd5 0x4c001813500c6 0x7600d80128007 0x16c3ef809100a9) (w 0xc2e1800901e2 0x46c6818862807f 0xfc2ff826d0fda 0x54a00ec97f003a))))) (q (q (q (q (w 0xd9400d826d1a5a 0x4c0658097022e 0x7403181350006 0xfe07e809a803b) (w 0x502023c0b90fd9 0x100466586f906de 0xfcc22e83cb0132 0x1fb40a9871f02be)) (q (w 0x1fac1cc804700ae 0x5ec01f826d0aee 0xc5dc801d0036 0x1742023c01301ce) (w 0x1441b281530e3e 0x25c66b801f04da 0x6c00180e7008e 0x11e009801d0fd6))) (q (q (w 0xc004c0010011 0x1fac054811a8093 0x6c073826d0fda 0x4c024803f003a) (w 0x294023800102de 0x18c0bc40018006 0x6c3f58001026a 0x60198013003a)) (q (w 0x32a001c015024d 0x1af43d4401396e6 0x5623380851032 0x7640d804b1051) (w 0xfe000800f00cd 0x107c11784bb0f8d 0x11e254882f0fe6 0x55a024c02f044d)))) (q (q (q (w 0x614250803d0082 0x1843f4845f0802 0x11c024807b0146 0x54c38387130e3e) (w 0x3d43f580bf0276 0x1b405d81cb007e 0x29404d80a715aa 0x3bc0bd80310002)) (q (w 0x1ebc00a880c807b 0x54c38980f5005e 0x1d43c940158fd6 0x52017c52b019e) (w 0x56052802f00f6 0x1642017c42f01b1 0xbc25486071612 0x28c067845b0f26))) (q (q (w 0x1243ba807b0a56 0x35c07a800100d2 0x38c052801d019a 0x23405d81cb002a) (w 0x1fac01e809d02d6 0xc4052817b01de 0x540138000802b 0x1f9c5fe814e802b)) (q (w 0x760008bb9014a 0x163465785a9191d 0x72c038402f8176 0x2ee4052801d005e) (w 0x1b400080230a56 0x31a00ec107011a 0x40528c9717fa 0xc63c9812a8047)))))) (q (q (q (q (q (w 0x2ee40528023005a 0x1f9c3b887948047 0xf603d802d992e 0x8cc4648587016d) (w 0x2944ea87930446 0x14ac017812b0206 0x2ee40528023007a 0x540bd801d0002)) (q (w 0x41200ac001004e 0x72c0a887450052 0x1f9a00ec01501e2 0x492011cc970232) (w 0xc04640278f26 0x29400a801d0216 0x1c047809a803b 0x1e00a801d014a))) (q (q (w 0x1c5dc80890fcd 0x1f9c61380ce800f 0x72c01d80a5002b 0x16003800501e2) (w 0x335c08683df0061 0x1c01d80a5000a 0x5ec00140058002 0x2c404d8101000f)) (q (w 0x140528001014e 0x28c0888084800b 0x1bb420981530e0e 0x70c03580bd076e) (w 0x94c1cf830f0166 0x3bc03680f51772 0x940ca80bf01ce 0x5ec07087eb0186)))) (q (q (q (w 0x46698b75002e 0xacc111813a803b 0x1ca43d44029814a 0x54c11887130f1e) (w 0x3ac1ef87f30276 0x740b480db0052 0x1fac05d81950396 0x38406a80250036)) (q (w 0x294061817b01ce 0x2dd400b806d01ea 0xa00ec00119a6 0x2945ba8cd3020e) (w 0x23a001c01d0002 0x74001810b134a 0x334c5ba8017014a 0x2c400340038002))) (q (q (w 0x334c5ba80170006 0x12001c001014a 0x32c001c0030066 0xfc46348b0e800b) (w 0x28c22d8ca515ba 0x11404087eb01ea 0x1e8c29580050106 0x4001805300f6)) (q (w 0x19c22d80a2800f 0x20407a80450fd6 0x136a00bc0010106 0xfc4059805b159e) (w 0x5c3f3810f105e 0x18c0528005008a 0xcc00380010006 0x5e1158026800f))))) (q (q (q (q (w 0x5a00ec4a90309 0x72c00a40178dc2 0x29403d852b0e9a 0x56003800300a6) (w 0x54031822b0045 0x4da003c003000e 0x2e7c38f80cb008a 0x1c00180a5026a)) (q (w 0x1c7c6818136802b 0xc09a8007173e 0xb40524007814a 0x18c00a822b000e) (w 0x2d400240078006 0x6c003c007014a 0x8e0a18006802b 0x9e06d800f0245))) (q (q (w 0x8c01389350279 0x9400a800300c6 0x52a011c001000e 0x3c66440278056) (w 0x4d43f581850952 0xda014c0030002 0x6a43fc84bb01be 0x1f0c01280c3032a)) (q (w 0x1140a986ab0016 0x8c06580290f5e 0x1c0318135002a 0x3c079400b8006) (w 0x32c08088a10022 0x4003800b004a 0x2b9400040078006 0x1e4c097400b800e)))) (q (q (q (w 0x32c04b80590456 0x18c052800b17fa 0x6c00380010006 0x53402c80168017) (w 0x18c0528005012e 0x3e00080070006 0x7ac3f5801d13bd 0x409a805b1a06)) (q (w 0x46003800f0006 0xcbc043812d0ded 0x326411580cb0142 0x3c00180630016) (w 0x4421680070002 0x16c4e28cae801f 0x1b4c00f80f68023 0x14c0088005012e))) (q (q (w 0x4600180c5000e 0x87402181150031 0x1c000800f0022 0x9c3f540018016) (w 0x1c4c38f80f50212 0x1f0c00281530da6 0x18c09a800b0002 0x1c00980070006)) (q (w 0xe43b80018006 0x24a002c0010019 0xcc08c40078002 0x2e3f38007192e) (w 0xd2006c0010809 0x6c3f587f908ca 0x2c3d787ed0006 0xe92006c00d0007))))))) (q (q (q (w 0xedc38280f513b2 0x36c0758155031e 0x1ab43f583250036 0xc07387e9000e) (w 0x14005800d0fde 0x15340348038801f 0x13c06d87f301d6 0x143f7800301ce)) (q (w 0x1ab43fb800f0036 0xcc006800b000e 0x2b4065815c8007 0x224003c00301a2) (w 0x2b0a005c0330fce 0x6c005400d9a4a 0xc01080330272 0x2b4057400f8016))) (q (q (w 0xc007839916e6 0x4615e813c801f 0x1e52004cb730011 0x3d413f4013800e) (w 0x1cc03788a11042 0x1c4c3f5806d00ee 0x29a41bd845b02a6 0x39c00d80db0246)) (q (w 0x1c0008877000a 0x2940058003001e 0x343f940078026 0x1400980070fd2) (w 0x21dc0a987070fd6 0xc01280110002 0x3c05880090016 0x6))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h55 h59 h61 h79 h80 h91 h94 h95 h109 h119 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u45 := (R (R (R Z4040 u27 27) u91 91) u109 109)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2574520 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4056,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1115 82),(R u45 Z2076 45),Z2977⟩,⟨Z330,(R u82 Z1316 82),Z2257,Z3318⟩,⟨(R u79 Z543 79),Z1623,Z2457,Z3682⟩,⟨Z793,(R u34 Z1918 34),(R (R Z2726 u55 55) u61 61),Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4108,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2152 98),(R u127 Z3050 127)⟩,⟨Z362,Z1432,(R (R u45 Z2297 45) u61 61),Z3422⟩,⟨Z599,Z1752,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3741⟩,⟨Z950,(R Z1979 u55 55),(R Z2778 u50 50),Z3912⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4153,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1213,Z2199,Z3113⟩,⟨(R u1 Z415 1),(R (R Z1472 u30 30) u61 61),Z2345,Z3540⟩,⟨(R u79 Z646 79),(R Z1795 u97 97),(R Z2641 u119 119),Z3799⟩,⟨(R u82 Z1009 82),Z2018,Z2872,Z3939⟩⟩,⟨⟨Z287,Z1233,Z2228,(R u63 Z3236 63)⟩,⟨Z471,(R u94 Z1539 94),(R u63 Z2388 63),Z3619⟩,⟨(R Z719 u80 80),(R u98 Z1840 98),Z2680,Z3837⟩,⟨Z1069,Z2046,Z2922,Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4064,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1135,Z2100,Z2992⟩,⟨(R u79 Z334 79),(R u82 Z1329 82),Z2262,Z3327⟩,⟨(R u79 Z556 79),Z1631,Z2461,Z3688⟩,⟨Z797,(R u98 Z1936 98),Z2745,Z3884⟩⟩,⟨⟨⟨Z158,Z4113,Z158,Z158⟩,Z1187,(R u98 Z2160 98),(R Z3068 u91 91)⟩,⟨Z385,Z1438,Z2329,Z3451⟩,⟨Z611,Z1765,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3760⟩,⟨Z970,Z1988,Z2783,Z3916⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4157,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1217,Z2211,(R Z3122 u128 128)⟩,⟨(R u1 Z424 1),Z1490,Z2369,Z3586⟩,⟨(R Z669 u109 109),(R u34 Z1802 34),(R Z2646 u119 119),Z3808⟩,⟨Z1021,Z2025,(R Z2884 u55 55),Z3949⟩⟩,⟨⟨(R Z296 u66 66),Z1254,Z2236,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨Z488,(R u94 Z1545 94),(R u63 Z2399 63),Z3635⟩,⟨(R u79 Z768 79),(R u45 Z1866 45),Z2691,Z3859⟩,⟨(R Z1074 u81 81),Z2053,Z2948,(R (R Z4038 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4073,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1156,(R (R Z2116 u97 97) u109 109),Z3003⟩,⟨(R u79 Z341 79),Z1406,Z2268,Z3337⟩,⟨Z571,(R u34 Z1719 34),Z2472,Z3721⟩,⟨(R u82 Z907 82),(R u98 Z1944 98),(R Z2751 u125 125),Z3896⟩⟩,⟨⟨⟨Z184,Z4122,Z184,Z184⟩,Z1192,Z2170,(R Z3093 u59 59)⟩,⟨Z398,(R Z1442 u91 91),(R u45 Z2333 45),Z3475⟩,⟨(R Z616 u80 80),Z1780,(R (R Z2615 u55 55) u59 59),Z3764⟩,⟨(R u18 Z985 18),(R Z2008 u119 119),Z2793,Z3924⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4161,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1224,Z2218,(R (R Z3199 u30 30) u61 61)⟩,⟨(R u65 Z440 65),(R u94 Z1529 94),Z2375,Z3595⟩,⟨(R Z695 u30 30),(R u98 Z1826 98),Z2655,Z3823⟩,⟨Z1038,Z2030,Z2904,Z3956⟩⟩,⟨⟨Z304,Z1280,Z2242,(R u63 Z3268 63)⟩,⟨(R Z509 u66 66),(R u94 Z1549 94),(R u127 Z2425 127),Z3642⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),Z1881,(R Z2696 u114 114),Z3866⟩,⟨(R u18 Z1088 18),Z2057,(R Z2961 u125 125),(R (R Z4045 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4077,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1176 u95 95),(R u34 Z2134 34),(R Z3016 u114 114)⟩,⟨Z345,Z1412,Z2272,Z3397⟩,⟨Z590,(R u98 Z1739 98),(R (R Z2486 u80 80) u128 128),Z3735⟩,⟨Z924,Z1958,Z2757,Z3903⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4137,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1202,(R Z2193 u59 59),Z3100⟩,⟨(R Z403 u80 80),Z1447,(R u45 Z2338 45),Z3496⟩,⟨(R u45 Z628 45),Z1791,Z2624,Z3784⟩,⟨(R u82 Z999 82),Z2013,(R Z2804 u114 114),Z3931⟩⟩,⟨⟨⟨Z249,Z4166,Z249,Z249⟩,Z1228,Z2222,(R u94 Z3222 94)⟩,⟨(R u65 Z449 65),(R u94 Z1534 94),(R Z2379 u109 109),Z3615⟩,⟨Z706,(R u98 Z1836 98),(R Z2671 u50 50),Z3830⟩,⟨Z1058,Z2041,(R (R Z2910 u119 119) u128 128),Z3960⟩⟩,⟨⟨Z316,(R u18 Z1290 18),Z2253,(R u63 Z3272 63)⟩,⟨Z521,(R u63 Z1557 63),Z2446,Z3661⟩,⟨Z789,(R (R Z1904 u97 97) u109 109),Z2710,Z3875⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2063,Z2966,(R (R Z4049 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4060,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u94 (R u82 Z1119 82) 94),(R u45 Z2077 45),Z2978⟩,⟨(R u79 Z331 79),(R u94 (R u82 Z1319 82) 94),Z2258,Z3323⟩,⟨(R u79 Z545 79),(R Z1628 u30 30),Z2458,Z3683⟩,⟨Z794,(R u34 Z1922 34),Z2732,Z3881⟩⟩,⟨⟨⟨Z139,Z4109,Z139,Z139⟩,Z1182,(R u98 Z2154 98),(R u127 Z3055 127)⟩,⟨Z377,Z1433,(R (R u45 Z2299 45) u61 61),Z3427⟩,⟨Z600,Z1754,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3756⟩,⟨Z962,(R Z1982 u55 55),(R Z2779 u50 50),Z3913⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4154,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1214,Z2200,(R Z3118 u128 128)⟩,⟨(R u1 Z417 1),(R Z1473 u61 61),Z2348,Z3542⟩,⟨(R u79 Z647 79),(R Z1796 u97 97),(R Z2642 u119 119),Z3801⟩,⟨(R u82 Z1010 82),Z2019,(R Z2880 u55 55),(R (R Z3944 u27 27) u91 91)⟩⟩,⟨⟨Z288,Z1234,Z2229,(R u63 Z3246 63)⟩,⟨(R Z483 u2 2),(R u94 Z1540 94),(R u63 Z2390 63),Z3620⟩,⟨(R u79 Z761 79),(R u98 Z1841 98),Z2681,Z3848⟩,⟨(R Z1070 u81 81),Z2047,(R (R Z2933 u59 59) u61 61),Z4030⟩⟩⟩,⟨⟨⟨⟨Z88,Z4067,Z88,Z88⟩,(R Z1151 u55 55),Z2106,Z2994⟩,⟨(R u79 Z335 79),(R u94 (R u82 Z1331 82) 94),Z2265,Z3328⟩,⟨(R Z562 u91 91),(R Z1632 u30 30),Z2462,Z3716⟩,⟨(R Z802 u15 15),(R u98 Z1937 98),(R (R Z2747 u119 119) u125 125),Z3885⟩⟩,⟨⟨⟨Z159,Z4115,Z159,Z159⟩,Z1189,(R u98 Z2161 98),Z3071⟩,⟨Z386,Z1439,(R u45 Z2330 45),Z3456⟩,⟨(R Z612 u80 80),(R Z1769 u33 33),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3761⟩,⟨(R u18 Z972 18),Z1989,Z2787,Z3917⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4158,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1218,Z2212,(R Z3123 u128 128)⟩,⟨(R u1 Z426 1),(R (R Z1499 u95 95) u125 125),Z2370,Z3589⟩,⟨Z671,(R u34 Z1810 34),Z2647,Z3813⟩,⟨Z1023,Z2026,Z2897,Z3950⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1259 u17 17) u27 27),Z2239,(R u63 Z3265 63)⟩,⟨Z497,(R u94 Z1546 94),(R u127 Z2414 127),Z3637⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u45 Z1867 45),Z2692,Z3860⟩,⟨Z1076,Z2054,Z2958,(R (R Z4039 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4074,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1158,Z2117,Z3004⟩,⟨Z342,Z1407,Z2269,Z3339⟩,⟨Z573,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2482 u128 128),Z3722⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),(R (R Z2752 u119 119) u125 125),Z3900⟩⟩,⟨⟨⟨Z185,Z4123,Z185,Z185⟩,Z1197,Z2172,(R Z3094 u59 59)⟩,⟨(R Z400 u80 80),(R Z1443 u91 91),(R u45 Z2335 45),Z3488⟩,⟨(R Z617 u80 80),Z1781,(R (R Z2619 u55 55) u59 59),Z3765⟩,⟨(R u18 Z986 18),(R Z2009 u119 119),Z2794,Z3925⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4162,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1225,Z2219,(R (R Z3200 u30 30) u61 61)⟩,⟨(R u65 Z443 65),(R u94 Z1530 94),(R Z2376 u109 109),Z3596⟩,⟨(R u94 Z703 94),(R u98 Z1827 98),Z2664,Z3826⟩,⟨Z1051,Z2031,(R (R Z2906 u119 119) u128 128),Z3957⟩⟩,⟨⟨Z306,(R (R Z1282 u81 81) u91 91),Z2243,(R u63 Z3269 63)⟩,⟨(R Z510 u66 66),(R u94 Z1550 94),(R u127 (R u79 Z2427 79) 127),Z3644⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),Z1894,(R Z2697 u114 114),Z3868⟩,⟨(R u18 Z1089 18),Z2058,(R Z2963 u125 125),(R (R Z4046 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4078,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2145 98),(R Z3017 u114 114)⟩,⟨(R u79 Z346 79),Z1413,Z2273,Z3399⟩,⟨Z593,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2487 u80 80) u128 128),Z3737⟩,⟨Z936,Z1959,Z2767,Z3906⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4138,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1210,(R Z2195 u59 59),Z3101⟩,⟨(R Z404 u80 80),(R (R Z1469 u30 30) u61 61),(R u45 Z2339 45),Z3506⟩,⟨(R u45 Z637 45),Z1792,Z2634,Z3787⟩,⟨(R u82 Z1000 82),Z2014,(R Z2805 u114 114),Z3934⟩⟩,⟨⟨⟨Z261,Z4167,Z261,Z261⟩,Z1229,Z2223,(R u94 Z3223 94)⟩,⟨(R u65 Z450 65),(R u94 Z1535 94),(R Z2380 u109 109),Z3616⟩,⟨(R u94 Z707 94),(R u98 Z1837 98),(R Z2673 u50 50),Z3831⟩,⟨Z1063,Z2042,(R Z2911 u128 128),(R (R Z4017 u27 27) u91 91)⟩⟩,⟨⟨Z319,(R u18 Z1297 18),Z2254,(R u63 Z3273 63)⟩,⟨(R (R Z533 u15 15) u27 27),(R u63 Z1562 63),Z2448,Z3670⟩,⟨Z790,Z1905,(R (R Z2721 u55 55) u61 61),Z3876⟩,⟨(R u82 Z1108 82),Z2064,Z2968,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4061,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u94 (R u82 Z1120 82) 94),(R u45 Z2083 45),(R Z2990 u50 50)⟩,⟨Z332,(R u82 Z1323 82),Z2259,Z3324⟩,⟨Z547,(R Z1629 u30 30),Z2459,Z3684⟩,⟨Z795,Z1929,Z2733,Z3882⟩⟩,⟨⟨⟨Z141,Z4110,Z141,Z141⟩,Z1184,(R u98 Z2157 98),(R u127 Z3056 127)⟩,⟨Z378,Z1436,(R (R u45 Z2300 45) u61 61),Z3430⟩,⟨Z601,Z1763,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3758⟩,⟨(R (R Z964 u81 81) u91 91),(R Z1983 u55 55),Z2781,Z3914⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4155,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1215,Z2204,(R Z3119 u128 128)⟩,⟨(R u1 Z420 1),(R u94 Z1478 94),Z2367,Z3543⟩,⟨(R u79 Z656 79),Z1799,(R Z2643 u119 119),Z3803⟩,⟨(R u82 Z1011 82),Z2020,(R Z2881 u55 55),Z3945⟩⟩,⟨⟨Z289,Z1235,Z2230,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R Z484 u2 2),(R u94 Z1541 94),(R u63 (R u45 Z2394 45) 63),Z3632⟩,⟨(R u79 Z763 79),Z1852,Z2682,Z3854⟩,⟨(R Z1071 u81 81),Z2051,(R (R Z2935 u59 59) u61 61),(R (R Z4034 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4068,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1153 u55 55),(R (R Z2112 u97 97) u109 109),Z2995⟩,⟨Z336,(R u94 (R u82 Z1332 82) 94),Z2266,Z3333⟩,⟨Z565,(R u94 Z1643 94),Z2463,Z3718⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1942 98),(R (R Z2748 u119 119) u125 125),Z3886⟩⟩,⟨⟨⟨Z172,Z4119,Z172,Z172⟩,Z1190,(R u98 Z2163 98),Z3086⟩,⟨Z389,Z1440,(R u45 Z2331 45),Z3458⟩,⟨(R Z613 u80 80),Z1777,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3762⟩,⟨(R u18 Z974 18),Z1997,Z2788,Z3918⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4159,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1222,Z2216,Z3177⟩,⟨(R u65 Z434 65),(R u94 Z1527 94),Z2371,Z3591⟩,⟨(R Z692 u30 30),(R u34 Z1811 34),Z2652,Z3816⟩,⟨Z1025,Z2028,Z2898,Z3952⟩⟩,⟨⟨Z300,Z1267,Z2240,(R u63 Z3266 63)⟩,⟨Z498,(R u94 Z1547 94),(R u127 Z2416 127),Z3639⟩,⟨(R (R u79 Z772 79) u80 80),(R u45 Z1872 45),Z2693,Z3861⟩,⟨(R u18 Z1077 18),Z2055,(R Z2959 u125 125),(R (R Z4041 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4075,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1161,(R u34 Z2125 34),Z3007⟩,⟨(R u79 Z343 79),Z1410,Z2270,Z3341⟩,⟨Z581,(R u98 Z1735 98),(R (R Z2484 u80 80) u128 128),Z3724⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1949 98),Z2753,(R (R Z3901 u27 27) u91 91)⟩⟩,⟨⟨⟨Z186,Z4135,Z186,Z186⟩,Z1198,Z2174,(R Z3096 u59 59)⟩,⟨(R Z401 u80 80),(R Z1444 u91 91),(R u45 Z2336 45),Z3493⟩,⟨Z618,Z1789,(R (R Z2620 u55 55) u59 59),Z3773⟩,⟨(R u82 Z997 82),(R Z2010 u119 119),Z2795,Z3928⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4163,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1226,Z2220,(R (R Z3201 u30 30) u61 61)⟩,⟨(R u65 Z446 65),(R u94 Z1532 94),(R Z2377 u109 109),Z3613⟩,⟨Z704,(R u98 Z1828 98),Z2665,Z3827⟩,⟨Z1052,Z2039,(R (R Z2907 u119 119) u128 128),Z3958⟩⟩,⟨⟨Z307,(R (R Z1285 u81 81) u91 91),Z2250,(R u63 Z3270 63)⟩,⟨Z512,(R u94 Z1551 94),(R u127 (R u79 Z2428 79) 127),Z3651⟩,⟨(R (R u79 Z776 79) u95 95),(R (R Z1900 u97 97) u109 109),(R Z2699 u114 114),Z3873⟩,⟨(R u18 Z1095 18),Z2059,(R Z2964 u125 125),(R (R Z4047 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4103,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2148 98),(R u127 Z3045 127)⟩,⟨Z349,Z1414,Z2275,Z3412⟩,⟨Z594,Z1746,Z2488,Z3738⟩,⟨(R (R Z938 u17 17) u27 27),Z1962,Z2768,Z3907⟩⟩,⟨⟨⟨Z194,Z4139,Z194,Z194⟩,Z1211,(R Z2196 u59 59),Z3105⟩,⟨(R Z405 u80 80),(R (R Z1470 u30 30) u61 61),Z2341,Z3536⟩,⟨(R u45 Z638 45),(R Z1793 u97 97),Z2635,Z3789⟩,⟨(R u82 Z1007 82),Z2016,Z2859,Z3936⟩⟩,⟨⟨Z275,Z1231,Z2224,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z452 65),(R u94 Z1536 94),Z2382,Z3617⟩,⟨(R u94 Z716 94),(R u98 Z1838 98),Z2678,Z3832⟩,⟨Z1064,Z2043,Z2912,Z4019⟩⟩,⟨⟨(R u79 Z328 79),(R u18 Z1302 18),Z2255,(R u63 Z3274 63)⟩,⟨(R u79 Z539 79),(R u63 Z1568 63),Z2450,Z3671⟩,⟨Z791,(R u34 Z1911 34),(R (R Z2722 u55 55) u61 61),Z3877⟩,⟨(R u82 Z1109 82),(R u45 Z2065 45),Z2969,Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4063,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1129,Z2094,(R Z2991 u50 50)⟩,⟨Z333,(R u94 (R u82 Z1325 82) 94),Z2261,Z3325⟩,⟨(R u79 Z551 79),(R Z1630 u30 30),Z2460,Z3686⟩,⟨Z796,(R u98 Z1932 98),Z2736,Z3883⟩⟩,⟨⟨⟨Z146,Z4112,Z146,Z146⟩,Z1186,(R u98 Z2158 98),(R u127 Z3061 127)⟩,⟨Z383,Z1437,(R (R u45 Z2302 45) u61 61),Z3432⟩,⟨Z607,Z1764,Z2525,Z3759⟩,⟨(R (R Z967 u81 81) u91 91),(R Z1984 u55 55),Z2782,Z3915⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4156,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1216,Z2206,(R Z3120 u128 128)⟩,⟨(R u1 Z423 1),(R u94 Z1481 94),Z2368,Z3553⟩,⟨(R u79 Z658 79),(R u34 Z1800 34),(R Z2645 u119 119),Z3806⟩,⟨(R u82 Z1012 82),Z2021,(R Z2883 u55 55),Z3946⟩⟩,⟨⟨Z293,Z1242,Z2233,(R u127 Z3258 127)⟩,⟨Z486,(R u94 Z1542 94),(R u63 (R u45 Z2396 45) 63),Z3633⟩,⟨(R u79 Z765 79),(R u45 Z1854 45),Z2690,Z3858⟩,⟨(R Z1072 u81 81),Z2052,(R (R Z2938 u59 59) u61 61),(R (R Z4035 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4070,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1155 u55 55),(R (R Z2115 u97 97) u109 109),Z2997⟩,⟨(R u79 Z340 79),Z1394,Z2267,Z3335⟩,⟨Z568,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2466,Z3719⟩,⟨(R u82 Z906 82),(R u98 Z1943 98),(R (R Z2750 u119 119) u125 125),Z3895⟩⟩,⟨⟨⟨Z175,Z4120,Z175,Z175⟩,Z1191,Z2166,(R Z3092 u59 59)⟩,⟨Z391,(R Z1441 u91 91),(R u45 Z2332 45),Z3469⟩,⟨(R Z614 u80 80),Z1779,Z2594,Z3763⟩,⟨(R u18 Z981 18),(R Z2005 u119 119),Z2789,(R (R Z3923 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4160,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1223,Z2217,(R Z3198 u61 61)⟩,⟨(R u65 Z437 65),(R u94 Z1528 94),Z2374,Z3594⟩,⟨(R Z694 u30 30),Z1824,Z2654,Z3817⟩,⟨Z1032,Z2029,Z2901,Z3955⟩⟩,⟨⟨Z303,Z1268,Z2241,(R u63 Z3267 63)⟩,⟨Z501,(R u94 Z1548 94),(R u127 (R u79 Z2418 79) 127),Z3641⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),(R Z1875 u33 33),(R Z2695 u114 114),Z3863⟩,⟨(R u18 Z1083 18),Z2056,(R Z2960 u125 125),(R (R Z4044 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4076,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1167,(R u34 Z2132 34),(R Z3015 u114 114)⟩,⟨(R u79 Z344 79),Z1411,Z2271,Z3392⟩,⟨Z588,(R u98 Z1736 98),(R (R Z2485 u80 80) u128 128),Z3733⟩,⟨Z917,Z1955,Z2755,Z3902⟩⟩,⟨⟨⟨Z187,Z4136,Z187,Z187⟩,Z1200,(R Z2191 u59 59),Z3099⟩,⟨Z402,(R Z1445 u91 91),(R u45 Z2337 45),Z3495⟩,⟨(R u45 Z625 45),Z1790,Z2622,Z3774⟩,⟨(R u82 Z998 82),Z2011,(R Z2802 u114 114),Z3929⟩⟩,⟨⟨⟨Z244,Z4164,Z244,Z244⟩,Z1227,Z2221,(R u94 Z3221 94)⟩,⟨(R u65 Z447 65),(R u94 Z1533 94),(R Z2378 u109 109),Z3614⟩,⟨(R u94 Z705 94),(R u98 Z1829 98),Z2666,Z3829⟩,⟨Z1053,Z2040,(R (R Z2909 u119 119) u128 128),Z3959⟩⟩,⟨⟨Z310,Z1288,Z2252,(R u63 Z3271 63)⟩,⟨Z516,(R u94 Z1552 94),Z2435,Z3652⟩,⟨Z788,(R (R Z1903 u97 97) u109 109),Z2700,Z3874⟩,⟨(R u82 Z1103 82),Z2060,Z2965,(R (R Z4048 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4105,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2151 98),(R u127 Z3049 127)⟩,⟨Z353,(R Z1418 u27 27),(R u45 Z2281 45),Z3417⟩,⟨Z595,Z1751,Z2499,Z3739⟩,⟨Z949,Z1965,(R Z2776 u50 50),Z3909⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4140,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1212,Z2197,Z3111⟩,⟨Z406,(R (R Z1471 u30 30) u61 61),Z2343,Z3538⟩,⟨(R u79 Z645 79),(R Z1794 u97 97),Z2640,Z3791⟩,⟨(R u82 Z1008 82),Z2017,Z2871,Z3938⟩⟩,⟨⟨Z276,Z1232,Z2227,(R u63 Z3235 63)⟩,⟨Z460,(R u94 Z1538 94),(R u63 (R u45 Z2385 45) 63),Z3618⟩,⟨(R u94 Z717 94),(R u98 Z1839 98),Z2679,Z3835⟩,⟨Z1065,Z2045,Z2920,Z4025⟩⟩,⟨⟨Z329,(R u18 Z1303 18),Z2256,Z3317⟩,⟨Z542,Z1606,Z2456,Z3680⟩,⟨Z792,(R u34 Z1916 34),(R (R Z2724 u55 55) u61 61),Z3879⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u45 Z2070 45),Z2971,Z4054⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
