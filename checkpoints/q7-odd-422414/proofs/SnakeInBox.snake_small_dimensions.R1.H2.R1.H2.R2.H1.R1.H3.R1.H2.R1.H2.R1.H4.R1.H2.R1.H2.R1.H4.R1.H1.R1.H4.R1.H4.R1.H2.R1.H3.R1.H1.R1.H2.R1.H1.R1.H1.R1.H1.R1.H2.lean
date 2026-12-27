import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2567410 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 102266795671606) (lf 155655) (lf 155655)) (lf 58827026571307) (lf 13893198023) (lf 1666395641519816754)) (node (lf 927828394321723526) (lf 63225878454323) (lf 14564368533) (lf 2040049)) (node (lf 50029859659795) (lf 1116994424628740264) (lf 121510733455517) (lf 3342663)) (node (lf 53328528777241) (lf 127007486173319) (lf 62129454243881) (lf 3539321))) (node (node (node (lf 13356032135) (lf 131953878499386) (lf 13356032135) (lf 13356032135)) (lf 129205167022219) (lf 62128917192721) (lf 68727329415221)) (node (lf 5570453523) (lf 1089971177462849682) (lf 66526426767385) (lf 3547567)) (node (lf 102815008776331) (lf 103916399583387) (lf 6510338127) (lf 3244381)) (node (lf 1008894837687255184) (lf 15638143177) (lf 1630362445917470794) (lf 85771570872336))) (node (node (node (lf 1269899) (lf 131955220676686) (lf 1269899) (lf 1269899)) (lf 12684992653) (lf 8265082710607389065360) (lf 1693419988130267224)) (node (lf 954862087519273109) (lf 16443220149) (lf 50033349713947) (lf 3195173)) (node (lf 51131384602653) (lf 139100906021045) (lf 15101305041) (lf 3506535)) (node (lf 96218610196615) (lf 129206509461643) (lf 68727060930637) (lf 113259898847256))) (node (node (node (lf 11745239179) (lf 128658296356966) (lf 11745239179) (lf 11745239179)) (lf 62125695688721) (lf 16309182611) (lf 1711436585662906428)) (node (lf 119309428072601) (lf 12349530278) (lf 53332555817037) (lf 3359031)) (node (lf 1302559) (lf 178126521466952) (lf 57731273482279) (lf 3539313)) (node (lf 7046766631) (lf 13758980237) (lf 1135039063399170220) (lf 136349911810076)))) (node (node (node (node (lf 1204363) (lf 123157516910646) (lf 1204363) (lf 1204363)) (lf 58827026554891) (lf 62127843434573) (lf 134706483716275)) (node (lf 927837191354269830) (lf 11289920813158069854226) (lf 14564352199) (lf 3162371)) (node (lf 85232590957988797898440714) (lf 1531963) (lf 123709890928797) (lf 3440975)) (node (lf 88521357631641) (lf 5436416071) (lf 13282160193960348811304) (lf 3391869))) (node (node (node (lf 110511187435657) (lf 1785946) (lf 110511187435657) (lf 110511187435657)) (lf 3288703019) (lf 123709085573321) (lf 13724936101522781667380)) (node (lf 12013756563) (lf 7852171315) (lf 15101272265) (lf 3490065)) (node (lf 120409073868939) (lf 103366643826842) (lf 6375989279) (lf 3408225)) (node (lf 1482925) (lf 58829979623499) (lf 130307900137643) (lf 1179664))) (node (node (node (lf 13624369291) (lf 123159932829786) (lf 13624369291) (lf 13624369291)) (lf 1433647) (lf 1728595) (lf 16712114393)) (node (lf 30238650327059) (lf 31339772796951) (lf 12765570287405265141786) (lf 3211559)) (node (lf 103914386186381) (lf 139100905971869) (lf 15101272225) (lf 3359083)) (node (lf 127004935774343) (lf 1053962173263995018) (lf 139104396091627) (lf 131951596797976))) (node (node (node (lf 13892722823) (lf 131957099724906) (lf 13892722823) (lf 13892722823)) (lf 97318524493969) (lf 5973385299) (lf 16980549821)) (node (lf 972878685320454292) (lf 66524279136297) (lf 68725987057749) (lf 3359035)) (node (lf 10551960982613844549654) (lf 14228750536) (lf 1612345848116068390) (lf 3473779)) (node (lf 11879653543) (lf 15906611405) (lf 1657386792527921200) (lf 1294366)))) (node (node (node (node (lf 2617434119) (lf 136351656640566) (lf 2617434119) (lf 2617434119)) (lf 102816082665643) (lf 53331750412305) (lf 134156727894194)) (node (lf 14026940553) (lf 102816485367955) (lf 14497235142) (lf 3260675)) (node (lf 120407194837147) (lf 34638576115755) (lf 139103053652125) (lf 3162451)) (node (lf 123705863954585) (lf 7047159881) (lf 132506789404841) (lf 3359103))) (node (node (node (lf 2885787659) (lf 1966192) (lf 2885787659) (lf 2885787659)) (lf 7315267629) (lf 123709085573265) (lf 136905641320629)) (node (lf 86321931657363) (lf 12416622771) (lf 14564270233) (lf 3326235)) (node (lf 8043618172539944263818) (lf 33539064504349) (lf 53332287299617) (lf 3539297)) (node (lf 56628003282983) (lf 12175328513094859710474) (lf 129758144315562) (lf 126453501706256))) (node (node (node (lf 112711552835723) (lf 136354072559706) (lf 112711552835723) (lf 112711552835723)) (lf 1360121175480811558) (lf 1522279351851835410) (lf 16712016057)) (node (lf 31338296188951) (lf 11437260579666835947542) (lf 120960977617098) (lf 3309867)) (node (lf 121508719730837) (lf 1135011022027194524) (lf 194620672491619) (lf 3309933)) (node (lf 127005875298439) (lf 6241755211) (lf 139104127639725) (lf 1277980))) (node (node (node (lf 11745353867) (lf 138554572243056) (lf 11745353867) (lf 11745353867)) (lf 132503030800529) (lf 7852466261) (lf 139104664395965)) (node (lf 17044376608787) (lf 11511025036863824265240) (lf 68725987057693) (lf 3350935)) (node (lf 1318945) (lf 1468216364308684806) (lf 127558852821190) (lf 3309941)) (node (lf 12416589993) (lf 1695823) (lf 132507057856689) (lf 126454441230366)))) (node (node (node (node (lf 11208302727) (lf 119859250413626) (lf 11208302727) (lf 11208302727)) (lf 129205167038635) (lf 62127843418129) (lf 2007157)) (node (lf 1812127763) (lf 133603213631667) (lf 66526963769429) (lf 3416479)) (node (lf 120407060603019) (lf 11584834534455803985946) (lf 9298167940976811278492) (lf 3391835)) (node (lf 123705863938193) (lf 15638012103) (lf 1117020816129196200) (lf 3473791))) (node (node (node (lf 1155211) (lf 119860592590926) (lf 1155211) (lf 1155211)) (lf 11611234445) (lf 123709085524113) (lf 1135041812513849524)) (node (lf 99516339658901) (lf 12685090997) (lf 9150593986187708924056) (lf 3490079)) (node (lf 33537319477275) (lf 68723570860061) (lf 12986944728738332016672) (lf 3359079)) (node (lf 56628003266567) (lf 120410282221707) (lf 62129722712141) (lf 85772107743256))) (node (node (node (lf 774704907479523466) (lf 131956428636256) (lf 774704907479523466) (lf 774704907479523466)) (lf 1450033) (lf 133605361361107) (lf 2072701)) (node (lf 101715631349909) (lf 101167352135846) (lf 990912328639266970) (lf 3506479)) (node (lf 8117414157133615939732) (lf 4228309039) (lf 15705358563) (lf 3441009)) (node (lf 1035927981531652230) (lf 7315628109) (lf 1135039063399416012) (lf 126454307012636))) (node (node (lf 13892837511) (lf 1080961228892078224) (lf 16443416787) (lf 25636356158)) (node (lf 32437539397651) (lf 136901614297257) (lf 123709890977997) (lf 3227973)) (node (lf 18144022437905) (lf 15503794375) (lf 127008761233574) (lf 3408249)) (node (lf 15637749897) (lf 1504253957957607494) (lf 1990771) (lf 138549069316126))))) (node (node (node (node (node (lf 141838208024582) (lf 1490998) (lf 141838208024582) (lf 141838208024582)) (lf 58827831877675) (lf 114363102478534) (lf 1666395641519685682)) (node (lf 927837190414745734) (lf 63225878470707) (lf 16443482325) (lf 2040033)) (node (lf 32437673615371) (lf 1116994424628740248) (lf 139103053766861) (lf 3342667)) (node (lf 53328528777233) (lf 15503777927) (lf 66527500755017) (lf 3187075))) (node (node (node (lf 9740205152083657170950) (lf 136351925076026) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 837765199746654346) (lf 123709085573325) (lf 68727597867093)) (node (lf 10403094675) (lf 1089973376486105234) (lf 15101272277) (lf 3383707)) (node (lf 120407194820747) (lf 102816351084699) (lf 6510338079) (lf 3342685)) (node (lf 160532187676712) (lf 8560262142083443769480) (lf 1630362445917470762) (lf 86871082516496))) (node (node (node (lf 1400971) (lf 133054732320846) (lf 1400971) (lf 1400971)) (lf 15906349229) (lf 8855446076609906966672) (lf 1693419988130267192)) (node (lf 17044108140563) (lf 9002857885867424759956) (lf 12765570287955625001034) (lf 3260709)) (node (lf 121506840682651) (lf 103916399599773) (lf 15101304993) (lf 3178857)) (node (lf 127005338443943) (lf 129207314768011) (lf 68727060930605) (lf 119856968712216))) (node (node (node (lf 13892722827) (lf 131956831289446) (lf 13892722827) (lf 13892722827)) (lf 62125695639569) (lf 133605361344659) (lf 1711436585126035516)) (node (lf 119309428007049) (lf 12282380454) (lf 68725987057755) (lf 3424567)) (node (lf 18144022454295) (lf 1679561) (lf 57731273252903) (lf 3359091)) (node (lf 3825606697) (lf 14832771277) (lf 1974385) (lf 138548935098396)))) (node (node (node (node (lf 9799024774) (lf 126456051843126) (lf 9799024774) (lf 9799024774)) (lf 58827831861259) (lf 53331750412361) (lf 134706483585203)) (node (lf 1187857) (lf 102816619602099) (lf 14497235142) (lf 3187075)) (node (lf 87421711769747) (lf 33539064487979) (lf 123709890863261) (lf 3457359)) (node (lf 88521357631633) (lf 5973286983) (lf 13282196222757367775272) (lf 3416479))) (node (node (node (lf 900812294115631238) (lf 1835104) (lf 900812294115631238) (lf 900812294115631238)) (lf 4094009387) (lf 132505178595529) (lf 13724936103172250435636)) (node (lf 14161240211) (lf 4094107701) (lf 16711950553) (lf 3522833)) (node (lf 6862900449933387776138) (lf 103366643761306) (lf 1843297) (lf 3440993)) (node (lf 12081004712) (lf 58829979639883) (lf 129207851638955) (lf 113259361976336))) (node (node (node (lf 13624500363) (lf 126458467762266) (lf 13624500363) (lf 13624500363)) (lf 11142112670088899674150) (lf 63228026200147) (lf 16712114361)) (node (lf 30238650327047) (lf 31339772698647) (lf 121510733439179) (lf 3326247)) (node (lf 121508719730843) (lf 139100905906333) (lf 1013430876934635680) (lf 3391851)) (node (lf 100617059360903) (lf 1053962173398212746) (lf 132507057873101) (lf 138548666662936))) (node (node (node (lf 11745353873) (lf 136355146301546) (lf 11745353873) (lf 11745353873)) (lf 132503030849705) (lf 6241820755) (lf 16980484317)) (node (lf 972878684850651272) (lf 66524279136281) (lf 53332555767837) (lf 3391803)) (node (lf 10551960982613777399830) (lf 1630279) (lf 1612345298024710182) (lf 3506547)) (node (lf 12416524455) (lf 14832738445) (lf 1657386792527724592) (lf 113260301500446)))) (node (node (node (node (lf 4764917767) (lf 138550679928886) (lf 4764917767) (lf 4764917767)) (lf 96218878664843) (lf 62127843434513) (lf 134156727763122)) (node (lf 114908697043081) (lf 133603213615283) (lf 1769670) (lf 3293443)) (node (lf 102814874558611) (lf 32439015923739) (lf 9298167940976811344076) (lf 3293523)) (node (lf 123705863954577) (lf 5973286921) (lf 136904835915977) (lf 3383707))) (node (node (node (lf 2885902347) (lf 1982578) (lf 2885902347) (lf 2885902347)) (lf 7315365933) (lf 132505178595473) (lf 139104664576213)) (node (lf 99516071190675) (lf 12685058227) (lf 16711884953) (lf 3359007)) (node (lf 8043618171440365453450) (lf 68723570860085) (lf 12986944728738600517712) (lf 3162467)) (node (lf 56628540153895) (lf 120410416455883) (lf 129207784521898) (lf 131951059927056))) (node (node (node (lf 95118293082253) (lf 138553095848026) (lf 95118293082253) (lf 95118293082253)) (lf 11879702695) (lf 14698586323) (lf 16711884985)) (node (lf 48929945346057) (lf 11437260579666835849238) (lf 990912328639266970) (lf 3359023)) (node (lf 121508719730829) (lf 4228341815) (lf 194621209362531) (lf 3285391)) (node (lf 819750800968704134) (lf 7315497035) (lf 130307900154029) (lf 113260167282716))) (node (node (node (lf 13892837515) (lf 138555109113976) (lf 13892837515) (lf 13892837515)) (lf 1080961229026328744) (lf 7852499029) (lf 139104127525053)) (node (lf 17044376608779) (lf 101717107974297) (lf 105180088500219139439820828) (lf 3547567)) (node (lf 18144022470681) (lf 1468229558448218118) (lf 127558852821158) (lf 3342709)) (node (lf 15637815465) (lf 44535523139655) (lf 16175145169) (lf 128653464518686)))) (node (node (node (node (lf 13355786375) (lf 123157785346106) (lf 13355786375) (lf 13355786375)) (lf 102816082649227) (lf 62128917192777) (lf 68727597867123)) (node (lf 3422740499) (lf 133602945163411) (lf 66526426865689) (lf 3449251)) (node (lf 120409073885339) (lf 11584834533905444192282) (lf 9298154428528259072156) (lf 3440987)) (node (lf 123705863905425) (lf 13490512009) (lf 1117024664621220008) (lf 3506559))) (node (node (node (lf 10403029131) (lf 123159127523406) (lf 10403029131) (lf 10403029131)) (lf 15906218155) (lf 132505178546321) (lf 1135043461982617780)) (node (lf 117108525703317) (lf 12416622741) (lf 1794139) (lf 3522847)) (node (lf 51129505521691) (lf 68723570810909) (lf 12986944727638820388896) (lf 3408231)) (node (lf 10847144907794660253702) (lf 129206375243915) (lf 62129722712109) (lf 86871619387416))) (node (node (node (lf 918820095555379338) (lf 133055940280416) (lf 918820095555379338) (lf 918820095555379338)) (lf 26941189365777) (lf 133604958691475) (lf 68727329366109)) (node (lf 119307817394325) (lf 101167352135846) (lf 120410617757850) (lf 3522863)) (node (lf 8117414157133615939724) (lf 4228309023) (lf 16242229475) (lf 3457393)) (node (lf 3288670247) (lf 14027432139) (lf 1135039063399415980) (lf 128653330300956))) (node (node (lf 13892968583) (lf 1466419) (lf 14295916693) (lf 2072825)) (node (lf 32437539397643) (lf 136901614297241) (lf 139103322218715) (lf 3293509)) (node (lf 53328528793625) (lf 13490512007) (lf 1908841) (lf 3424633)) (node (lf 8560118009301034123400) (lf 1504253957890457670) (lf 64329148424243) (lf 100067235512366))))) (node (node (node (node (node (lf 1138823) (lf 113261912113206) (lf 1138823) (lf 1138823)) (lf 32438747488267) (lf 1712209) (lf 1666395090623021106)) (node (lf 927837191354318986) (lf 63225878437907) (lf 14832803989) (lf 1974497)) (node (lf 50029859659787) (lf 1116994424628641944) (lf 121510733389981) (lf 3359055)) (node (lf 53328528744465) (lf 1035941177416278150) (lf 66527500754985) (lf 3219847))) (node (node (node (lf 84122371432583) (lf 138550948364346) (lf 84122371432583) (lf 84122371432583)) (lf 1053937981860438154) (lf 132505178595533) (lf 68727597867061)) (node (lf 12013707411) (lf 1482805) (lf 16711885013) (lf 3211529)) (node (lf 120409073901723) (lf 846779546229620890) (lf 6376087631) (lf 3318163)) (node (lf 1417385) (lf 1663051) (lf 1630362445917274154) (lf 100065222246416))) (node (node (node (lf 1663115) (lf 136353267253326) (lf 1663115) (lf 1663115)) (lf 15906218125) (lf 8855446076609906933904) (lf 1693419988130136120)) (node (lf 17044108140551) (lf 1499191) (lf 12765570287955625000986) (lf 3309861)) (node (lf 103914386186389) (lf 139100906021037) (lf 15101272273) (lf 3309929)) (node (lf 100616656707719) (lf 981897982156300426) (lf 13429734148749316948012) (lf 126454038577176))) (node (node (node (lf 10671497351) (lf 136354877866086) (lf 10671497351) (lf 10671497351)) (lf 97318524526737) (lf 1089990970819895442) (lf 16980549869)) (node (lf 828750302635262088) (lf 1515577) (lf 53332555816989) (lf 3522871)) (node (lf 86441664369572614550798358) (lf 1745097) (lf 1612345848116297798) (lf 3391859)) (node (lf 7046832169) (lf 15906513101) (lf 62129722695729) (lf 100066161770526)))) (node (node (node (node (lf 1105927) (lf 128655075131446) (lf 1105927) (lf 1105927)) (lf 10994520702001000833034) (lf 62127843434569) (lf 133605898215603)) (node (lf 10035389090458612408332) (lf 100617462112403) (lf 14497235142) (lf 3195139)) (node (lf 87421711769739) (lf 33539064487963) (lf 139103322218653) (lf 3490127)) (node (lf 123705863954589) (lf 5973352521) (lf 13282196226605859799080) (lf 3441021))) (node (node (node (lf 900812294652502150) (lf 1884262) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315234859) (lf 114912858284177) (lf 139104933028083)) (node (lf 14161436819) (lf 7852204085) (lf 15101272217) (lf 3326231)) (node (lf 8043492070650799079562) (lf 102816283967642) (lf 53332555800609) (lf 3490145)) (node (lf 1368103) (lf 50033081278475) (lf 129758144512202) (lf 119856431841296))) (node (node (node (lf 9887797121271134789642) (lf 128657491050586) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1360121175547961386) (lf 63228026183699) (lf 136905641107641)) (node (lf 10256632912558071889926) (lf 30239992635415) (lf 121510733439131) (lf 3162411)) (node (lf 103914654638229) (lf 1135011022429913260) (lf 1859683) (lf 3457387)) (node (lf 127005875364007) (lf 1679437) (lf 132507057873069) (lf 86871887822876))) (node (node (node (lf 13892837521) (lf 138554169589866) (lf 13892837521) (lf 13892837521)) (lf 132503030849681) (lf 7852433491) (lf 16980484285)) (node (lf 972878685320454280) (lf 66524279119897) (lf 68725987057741) (lf 3506491)) (node (lf 10805829787) (lf 56630151028807) (lf 128108608643271) (lf 3178869)) (node (lf 11342766217) (lf 15906480269) (lf 1657386792259289136) (lf 119857371365406)))) (node (node (node (node (lf 4765048839) (lf 1523770) (lf 4765048839) (lf 4765048839)) (lf 129204361732267) (lf 62128917192781) (lf 1099011914909499570)) (node (lf 7674638256168252833928) (lf 133602810945683) (lf 1720518) (lf 3326211)) (node (lf 120407060603027) (lf 11584834534455804051498) (lf 8265136760400524181660) (lf 3342675)) (node (lf 88521223381137) (lf 14027399367) (lf 136904835915945) (lf 3408255))) (node (node (node (lf 5033385995) (lf 2031736) (lf 5033385995) (lf 5033385995)) (lf 11879686315) (lf 123709085556881) (lf 139104664576181)) (node (lf 117108257235091) (lf 12148170901) (lf 123709622493337) (lf 3408159)) (node (lf 8043618172539877081226) (lf 33539064438813) (lf 12986944728738600517664) (lf 3309923)) (node (lf 30239724199943) (lf 129206509478091) (lf 1941613) (lf 136349106503696))) (node (node (node (lf 112710479126669) (lf 126458870415456) (lf 112710479126669) (lf 112710479126669)) (lf 11745452199) (lf 16309199059) (lf 136904835801273)) (node (lf 48932092846103) (lf 11437260579116744491030) (lf 120960977617050) (lf 3408175)) (node (lf 6936696433977169445004) (lf 4228341807) (lf 194621209395299) (lf 3375473)) (node (lf 1035923583082487942) (lf 6241787981) (lf 139104396091565) (lf 119857237147676))) (node (node (lf 13892968587) (lf 1080961229026328720) (lf 14564368595) (lf 1139544861982818492)) (node (lf 32437673631771) (lf 136901614297269) (lf 105181121517887267174711324) (lf 3178821)) (node (lf 18144022470673) (lf 13893181639) (lf 1044962122311188646) (lf 3252619)) (node (lf 12416524425) (lf 12322848423588720623686) (lf 16175145137) (lf 131951999451166)))) (node (node (node (node (lf 1368199) (lf 126456320278586) (lf 1368199) (lf 1368199)) (lf 129205167055019) (lf 53331750363153) (lf 66528306159669)) (node (lf 5570224147) (lf 133603213598867) (lf 66526963769417) (lf 3482023)) (node (lf 102815008776339) (lf 103916399648939) (lf 9298167940976408625308) (lf 3473755)) (node (lf 1008894837821505680) (lf 14564335817) (lf 1925227) (lf 3539327))) (node (node (node (lf 11476770955) (lf 126457662455886) (lf 11476770955) (lf 11476770955)) (lf 12685025453) (lf 132506252353681) (lf 2039929)) (node (lf 954862087250813074) (lf 16443187381) (lf 51133398278171) (lf 3293473)) (node (lf 51129237069837) (lf 68723570745373) (lf 15101305049) (lf 3424615)) (node (lf 10847144912192706764806) (lf 129207314800843) (lf 68726792478797) (lf 102264782405656))) (node (node (node (lf 918828891648401546) (lf 136354475212896) (lf 918828891648401546) (lf 918828891648401546)) (lf 62125695688749) (lf 16309248211) (lf 1711436585663037532)) (node (lf 119307280490633) (lf 12349530290) (lf 1810525) (lf 3162419)) (node (lf 8117414155484147122316) (lf 4228243487) (lf 16242262243) (lf 3482023)) (node (lf 3825541159) (lf 14832738507) (lf 1080994218401956012) (lf 131951865233436))) (node (node (lf 13892968607) (lf 32439284441139) (lf 14832836821) (lf 2072817)) (node (lf 50031738724379) (lf 136901614280857) (lf 123709890977949) (lf 3342661)) (node (lf 53328528793617) (lf 15503843527) (lf 66528037642343) (lf 3449251)) (node (lf 1400875) (lf 14027448523) (lf 63228563054643) (lf 1425454))))) (node (node (node (node (node (lf 1204359) (lf 119858981978166) (lf 1204359) (lf 1204359)) (lf 58827831894059) (lf 53331750412365) (lf 134706483716307)) (node (lf 927837191354318982) (lf 11289668611578937106450) (lf 16443416725) (lf 138555110064352)) (node (lf 50031738740763) (lf 1116994424494424216) (lf 139103053766813) (lf 3408207)) (node (lf 10625473221738958618640) (lf 1646665) (lf 66528037642281) (lf 3375485))) (node (node (node (lf 92919001391241) (lf 1687630) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 114912858316945) (lf 13724918087124272185396)) (node (lf 14161191059) (lf 4094074931) (lf 14564368537) (lf 3326221)) (node (lf 120409073868947) (lf 103366643826858) (lf 6376087583) (lf 3375457)) (node (lf 1482921) (lf 50033081294923) (lf 1630361895557480490) (lf 102264245534736))) (node (node (node (lf 11476885643) (lf 138552290541646) (lf 11476885643) (lf 11476885643)) (lf 8707709976289488486540) (lf 8855446076609772716176) (lf 1693419987324829752)) (node (lf 30238650343447) (lf 31339772796967) (lf 12765570287955624935450) (lf 3326245)) (node (lf 121506572230805) (lf 139100906021021) (lf 123709622460577) (lf 3342697)) (node (lf 127005875314855) (lf 1053955576194228362) (lf 13429788191944845393964) (lf 128653061865496))) (node (node (node (lf 11745239175) (lf 138553901154406) (lf 11745239175) (lf 11745239175)) (lf 132503030849709) (lf 1744981) (lf 16980549853)) (node (lf 972865490711117960) (lf 66524279136309) (lf 68725718605853) (lf 3211577)) (node (lf 10551960982613844549658) (lf 1745101) (lf 1612345848116297766) (lf 3424627)) (node (lf 7046897705) (lf 14027432077) (lf 1657386792527921232) (lf 102265185058846)))) (node (node (node (node (lf 2617319431) (lf 131953610063926) (lf 2617319431) (lf 2617319431)) (lf 10994736881380184383498) (lf 62128917192783) (lf 134156727894226)) (node (lf 10035389090458612408328) (lf 133602945179827) (lf 1769682) (lf 3227907)) (node (lf 102815008792731) (lf 33539064422427) (lf 139103053717661) (lf 3539279)) (node (lf 88521357598865) (lf 7047094345) (lf 132506789404873) (lf 3473789))) (node (node (node (lf 1138699) (lf 1917034) (lf 1138699) (lf 1138699)) (lf 4094042157) (lf 132506252353743) (lf 136905641320661)) (node (lf 945853788618653843) (lf 7852236853) (lf 16711885001) (lf 3244315)) (node (lf 8043618172539944263826) (lf 1548349) (lf 53332555735073) (lf 3514795)) (node (lf 30239724216359) (lf 58829174300683) (lf 129758144512170) (lf 123154966773776))) (node (node (node (lf 86321394720907) (lf 131956025983066) (lf 86321394720907) (lf 86321394720907)) (lf 1360121175547961382) (lf 1522266157712302098) (lf 16712016089)) (node (lf 1253401) (lf 11437260579666835947558) (lf 120410684874907) (lf 3244331)) (node (lf 121508719763613) (lf 1135011022429913244) (lf 63229100089443) (lf 3244397)) (node (lf 127005338427527) (lf 5436448843) (lf 139104127639757) (lf 102265050841116))) (node (node (node (lf 13892968593) (lf 136355548954736) (lf 13892968593) (lf 13892968593)) (lf 132503030833297) (lf 6241853525) (lf 16980353213)) (node (lf 1269787) (lf 66524279021593) (lf 53332555702301) (lf 3522875)) (node (lf 10738720922) (lf 56630151012359) (lf 127008828350631) (lf 3277173)) (node (lf 15637749927) (lf 8707854109071898132620) (lf 16175177961) (lf 123155906297886)))) (node (node (node (node (lf 1122439) (lf 113262180548666) (lf 1122439) (lf 1122439)) (lf 102815948431499) (lf 53331750395921) (lf 133605831098546)) (node (lf 1204243) (lf 102816619585683) (lf 1777753) (lf 3350935)) (node (lf 102814874558603) (lf 11584834534455804051482) (lf 9298167940976811344028) (lf 3359067)) (node (lf 123705863938201) (lf 14564270279) (lf 132506789159081) (lf 3441023))) (node (node (node (lf 5033517067) (lf 2064508) (lf 5033517067) (lf 5033517067)) (lf 12684992683) (lf 132505178579089) (lf 1117027414004367540)) (node (lf 99516339626131) (lf 16443154611) (lf 123709622395033) (lf 3473695)) (node (lf 1286173) (lf 68723570860077) (lf 12986944728738600452128) (lf 3342691)) (node (lf 56628540203047) (lf 129207314784459) (lf 68727060930667) (lf 138548129792016))) (node (node (node (lf 112711552868493) (lf 128657893703776) (lf 112711552868493) (lf 112711552868493)) (lf 96768768688294) (lf 14295916691) (lf 1121530463204868280)) (node (lf 48932092911641) (lf 101717107957927) (lf 120960977551514) (lf 3457327)) (node (lf 8117288054694580748428) (lf 4228341791) (lf 133606435250403) (lf 3408241)) (node (lf 1035927981128999046) (lf 7315529805) (lf 132507057627309) (lf 123155772080156))) (node (node (lf 11745353863) (lf 1080961229026295952) (lf 14832804051) (lf 778303)) (node (lf 50029859676187) (lf 101717107875993) (lf 123709890978005) (lf 3195205)) (node (lf 53328528793629) (lf 127007486189767) (lf 127558852591782) (lf 3375481)) (node (lf 15637881001) (lf 1504253957957607498) (lf 1085497268139327664) (lf 136350046027806)))) (node (node (node (node (lf 1630343) (lf 128655343566906) (lf 1630343) (lf 1630343)) (lf 129204361715851) (lf 62127843385361) (lf 68727329415253)) (node (lf 5570256915) (lf 837769598330101906) (lf 66526963769369) (lf 3514795)) (node (lf 120407194820755) (lf 103916399648923) (lf 6510338139) (lf 3490139)) (node (lf 1008894837821472912) (lf 14027399305) (lf 59930564976683) (lf 83572547584016))) (node (node (node (lf 13624254603) (lf 128656685744206) (lf 13624254603) (lf 13624254603)) (lf 15906250925) (lf 8855446076609906966728) (lf 66528306077785)) (node (lf 954862087519248530) (lf 12685058197) (lf 51133398212635) (lf 3178789)) (node (lf 51131384569883) (lf 103916399665309) (lf 123709890961569) (lf 3457383)) (node (lf 100617059377319) (lf 120410416439435) (lf 68726792478765) (lf 1245208))) (node (node (node (lf 10671497355) (lf 138553498501216) (lf 10671497355) (lf 10671497355)) (lf 62125695688745) (lf 14698569875) (lf 1711436585663037500)) (node (lf 119309428007061) (lf 101167352135846) (lf 53332555817045) (lf 3277107)) (node (lf 8117414157133615890572) (lf 630857) (lf 1892455) (lf 3506545)) (node (lf 2751782921) (lf 15906480331) (lf 1135037413930401964) (lf 133051376877596))) (node (node (lf 783713206245867654) (lf 63225610018867) (lf 16443449557) (lf 2072801)) (node (lf 32437673615379) (lf 136901614182553) (lf 139103053766869) (lf 3211591)) (node (lf 18143888220177) (lf 13893165191) (lf 62129454243913) (lf 3506553)) (node (lf 32438747504683) (lf 14027448519) (lf 1666395641519816786) (lf 138550143057966))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ff243ac45d0915 0x21e63d4887784c2 0x124a43dc39d06d1 0x21fe1b4887d86ea) (w 0x21e42f64881876a 0x22163c987389107 0x2172359c7930d65 0x1f12443c8550afa)) (q (w 0x127c3e447c5893e 0x1fa444c86f10b2 0x1f1442a488b8086 0x1df43bd47c590ca) (w 0x223e1ce84b8911b 0x124a448c5570ae1 0x12c41b448938742 0x16b41da8881112b))) (q (q (w 0x18cc33284950c0e 0x225e3c986d29103 0x22663bd877d0e55 0x15f4320489b8a72) (w 0x227e3598726913b 0x1e6c33c48a182d2 0x1ae4451c69f0f37 0x19e2453c169114b)) (q (w 0x1ddc454c6a30f22 0x22b63c987769157 0x1e42457c7930e4d 0x22ce39388b18f26) (w 0x22de29c88b58cf2 0x159445cc8850eed 0x1ba245dc57d113a 0x10843d846e98f26)))) (q (q (q (w 0x1c9436248bd90c6 0x22fe1b081a30df6 0x1cfa460c8ab0c89 0x230e2b5873f8d3a) (w 0x1dda462c1eb05b9 0x22b437048b19162 0x231e1de84d0915b 0x1342464c1ef0b35)) (q (w 0xf6c43d48cb88ba 0x233e3c98754919b 0x10b41b448d18f22 0xfbc1b448d3884e) (w 0x235e054861691ab 0x1d3a35dc6a10d75 0xd842e386f90eea 0x1aa639786a88b8f))) (q (q (w 0x6dc125474f8ebe 0x236e14c82dc91b3 0xef426886070b59 0x1d5246ec6670cca) (w 0xa641934897912e 0x1b5c3ae86b691bf 0x238e08e832891c3 0xd4c33c48e5853a)) (q (w 0xa6c14e8803102a 0x10840c2853891cf 0x1184473861691d3 0x23a43d480690016) (w 0x1a8c34d87910e56 0x127c44e87770ef6 0x22042b887bf105a 0xed41b483751126))))) (q (q (q (q (w 0x199430c85ad0782 0x20d433e88310c66 0x2374414851f0cf6 0x199633f882b105e) (w 0x19e4440c3550ff9 0x16ac193881500de 0x224c46984029127 0x239e03e87e89127)) (q (w 0x14e42f6817d10ee 0x1d6444987a90842 0x1a8c34d87910e56 0x22ec3bb877b06d6) (w 0x153428f8619113a 0x125c24747598afa 0x1824416875910ef 0x20a433285570c0e))) (q (q (w 0x20bc418883511ba 0x19fc33e867b1056 0x1fa2332c6330cd2 0x224e401875986b6) (w 0x59a46ec4970925 0x15f444148e9820e 0x23ae103824c9107 0x2a476c1cf0aed)) (q (w 0x1e0c36e48ef853a 0xa260d182890d7e 0x197a36ec2bd0c75 0x17a2478c6250666) (w 0x124a479c25f0b0e 0x1ce247ac395073a 0x10941b44739919e 0x23e602285b091ef)))) (q (q (q (w 0x59a47dc2150b9a 0x31c0b448fd91c2 0x24061ad817b11ff 0x20da481c1971055) (w 0x2416414882b09f6 0x184a483c1cd0ae5 0x1a1441849098c5a 0x20dc1a388149217)) (q (w 0x1e243c58728921b 0x24461a38328921f 0x239e3fe88e7104d 0x1e1a489c19102dd) (w 0x1cbc39649158d46 0x1c2e3ae870a922f 0x1b64386c72f0e19 0x1b8e34d86e29233))) (q (q (w 0x2a48dc89f0a6d 0x247e08a891d8232 0x1c9c490c7930e2d 0x249634f86ec9247) (w 0x1ad4493c78b0dd5 0x2496492871e9253 0x24ae08981170015 0x1e1a496c18902dd)) (q (w 0x434005492f9242 0x24ce21483689263 0x24ca49ac37d0805 0x1e5c33c493389f2) (w 0x140c1d984d68f2f 0x22562538894926f 0x4ba49cc69d0dad 0xda2097c1310012)))))) (q (q (q (q (q (w 0x24ee41381318846 0x47c49ec1230015 0x17b43508760927f 0x250e1ab87e89283) (w 0x19e436b875d0f31 0x1b6a4a2c24f0daf 0x252612789478d42 0xda24a5c1cd05c5)) (q (w 0x1e2c3c4494d8a06 0x1ae634f86b8929f 0x1a7e34f872d0a6d 0x1b1a4a8c6f506c1) (w 0x2a34bc1a30d2e 0xc9c05486c78082 0x135a4a9c2110656 0x1c43fe4955877e))) (q (q (w 0x200c005835912af 0x256e08e816e92b3 0x2a4acc81512b2 0xc9a4aec81512b6) (w 0x14da4afc329008e 0x10c1964961916a 0x259610d800a92c7 0x2a4b3c45f091d)) (q (w 0x209c22f896980e6 0x474005496b9052 0x95a4b7c12112db 0x25a44134971843a) (w 0x25d61ac87fc92e7 0x25de413880300fa 0x25e6351870507f1 0x1c9a4bdc21d0b61)))) (q (q (q (w 0x18b4308497992f2 0x25fe33f81a092fb 0x5ba4c0c5570b5d 0x1e4c3824983823e) (w 0x1c624c3c727130b 0x155c30b49898f16 0xfe438586b69317 0x70c2c88576931b)) (q (w 0x12140a880be931f 0x11403f4151857e 0xefc26849918806 0x26560e685769327) (w 0x1a1441a857d1061 0xd743fe49978d06 0x15f42b449998fd2 0x26762a788569337))) (q (q (w 0x55a4cfc2b5017d 0x3dc42449a18a0a 0x175c2fb49a38fae 0x115c24749a5884a) (w 0xb724d4c4a7134f 0x1a743ad49ab852e 0x15723adc5ed0d3b 0x21224d6c0490b62)) (q (w 0x26be3eb885f09ce 0x8dc4d8c2430b61 0x1d263c987489367 0x26d619c82070631) (w 0xc0e18281a70605 0x1d9a182c44909b5 0x1e4c3b147678efa 0x6940d483008f27))))) (q (q (q (q (w 0x26e603c800a936f 0x212a4ddc14f06a1 0x1e1a4dec807036e 0x114c1b449bf8e92) (w 0x1d8e48a87629383 0x191a48ac8990a75 0x1a6c3c649c38eee 0xca234dc77b0cc2)) (q (w 0x1de23bdc2b10572 0x1e0c344478d929e 0x68c00186bf138b 0x27261008209138f) (w 0x1d924e5c49f0c89 0x81c12847658f16 0x273e0d6856a939b 0x1a2634586890005))) (q (q (w 0x180a345c94f0ead 0x1e2c36a47578c36 0x274621583688dab 0x198a350c6a10ddd) (w 0xbac4e546ef8b6a 0x15aa48ac49f122a 0x1ba43c349cb836e 0x274e278865c8dd3)) (q (w 0x275602380490b65 0x275e02180450b65 0x14ee29d88990c8d 0x276621082610bd9) (w 0x1c124edc5c90b5d 0x233e2f68705919e 0x136a27fc4ff1299 0x117c26d494d927e)))) (q (q (q (w 0x15ec1d149dd824e 0x278609384d493bf 0x16923a6c75d0e99 0x1e2c3a5475d840e) (w 0x279622c84d093c7 0xc524f3c54f0b4d 0x225c12649e98d42 0x1b5636a874a93d7)) (q (w 0x1bd4388c7830e21 0x10842be853a8e97 0x27b630d88468a77 0x198a499c4f71265) (w 0x2ac49e49ef8b6e 0x20d249ec4d109ae 0x120406049f185d6 0xda24f9c0af0576))) (q (q (w 0x125424783750946 0xecc005845f13eb 0x1fa42938829077e 0x27e61cb838493ef) (w 0x27f624a89fb891e 0x2c041845f039a 0x24fc0b780450326 0x14a429287e91052)) (q (w 0x100424a49ff904e 0xefc005845f1403 0x147c2908829104e 0x2816055800a9407) (w 0x12a443e4a078092 0x1004503849490fb 0x10042494a0782de 0x27fc4fb8a070a92))))))) (q (q (q (q (q (q (w 0x27de00e8a031056 0x24fc0b785431279 0x280e22e84da93ff 0x20aa504c5b70bd5) (w 0x14a43f4852113fe 0x27dc2928829003a 0x283629f848e9417 0x136a39ec77d0e79)) (q (w 0x27dc25d893f12d6 0x5ba3beca0b003a 0x283e247896b8a92 0x1df4414851f1056) (w 0x231646281d49423 0x209c4b9807d0152 0x7424a837d1422 0x752508ca0b104e))) (q (q (w 0x24ec16e81eb126a 0x25cc03e8457015a 0x147c415887d1422 0x744fb877d1052) (w 0x24ea3beca0b104e 0x135a49dc8270852 0xdd41b48a1189f2 0x24ec020840308a6)) (q (w 0x209c22f84530016 0x285627c83689427 0x134250bc4f709a1 0x286e4fa8a1989f2) (w 0x149c41588291426 0x209c3be87e90a46 0x1df64fb801d1416 0x123a4fbc3390fa1)))) (q (q (q (w 0xfc449d8a0b8946 0x287e0108494943b 0x2532510c47d06d1 0x253641487e9143e) (w 0x288e415851f0a46 0x28641b44a1d943a 0xdd42938829142e 0x76403e84030fd2)) (q (w 0x287449a8a230efa 0x14944a64a17803a 0x253650b88270a52 0x100a50bc87d104d) (w 0x1e44b94a1d86ea 0x842494973904e 0x28964b987e89447 0x115c41485250a4e))) (q (q (w 0x1fa2513c94d08a6 0x764414807d0a4e 0x24ec49a801d1426 0x289c4a6877d104e) (w 0x28a62a1816e9427 0x1fa2515c3790925 0x1494414852913fe 0x19fc41b49ff9426)) (q (w 0x1ddc322861b145b 0xa0c16786e10d46 0x13e426b8125102a 0x1efc41a836905d6) (w 0x125c25684ab0952 0x1df440181ad0cee 0x20cc29487e9144e 0x284c292882908ba))))) (q (q (q (q (w 0x27fc0108493129a 0x1fa422f89728dc3 0x284e291882913ff 0x1b84415851f0a42) (w 0x283426a46e1929a 0x28361cb848e929b 0x2c22f840113f5 0x1352513c021008a)) (q (w 0x128c1b48a2f87ba 0x117c5138379091e 0x1fa44158829023e 0x2c29485210a4a) (w 0x842008045104e 0x117c24a4a278dc2 0x15c2519ca271463 0x115c1b483b50aba))) (q (q (w 0x74c24a81ef08c2 0x149c41387e900fa 0x1df451988290a4a 0x1b84022800b144e) (w 0xf1443e882a946b 0xd8c37084bb0a3e 0x28dc5188828946f 0x1140058a27146a)) (q (w 0x28cc4144a278dc2 0x28c2519c5271463 0x1fa403e88270a4a 0x2c51381d91466) (w 0x766370877d008a 0x124a370c1a904f1 0x740ec477d8946 0x128c254836883b3)))) (q (q (q (w 0xbac17088028953 0xdfc24a4a2785ca 0x4ca519c00b1463 0x9ec1714a358156) (w 0x1fa403c8a06946f 0x12a41d988290a4e 0x281e20084930a92 0x1254509c51f1425)) (q (w 0xfc42008a071056 0x28e60d28306940f 0x125424984cf12d5 0x148441585290fd2) (w 0x281c41385251052 0x2c22f8a0e9477 0x11451d801f127e 0x148441585290fd2))) (q (q (w 0x281c41385251052 0x28ee2548492940f 0x20ba51ec2071029 0x81c2da8a3f8b62) (w 0xce4126865f03fa 0x1b4c3c487fd10f2 0x19403b88150fa2 0x49408886a30d32)) (q (w 0x1fa43bb8779127a 0x209c30d85290c8a 0x100c5138831106e 0x1a1433f854509ae) (w 0x12b425587bf106a 0x11744198493092e 0x125450381d90cee 0x148429189fe8d33)))))) (q (q (q (q (q (w 0x1a6634c882b092a 0x25cc22b893b0805 0x209c503851f1056 0x20a429387e90a4a) (w 0xda234cc4950d32 0x125447a86d388ee 0x209c201869907c6 0x13e451d4779940e)) (q (w 0x1484292882b1052 0x285a34cc6990ef2 0x286a3bcc7e90a52 0x7c020800b0156) (w 0x24f64148699140e 0x1fa44ffc01f127d 0x209c34c88290a52 0x13dc50a493d927a))) (q (q (w 0x285e3418834942b 0x28a43bc4a1b8c36 0x20a427b84f906d2 0x20a449e84d7127a) (w 0x25243c04779940e 0x200c3218781836e 0x289c41982e30c36 0x123c3df8461015a)) (q (w 0x76433b85490322 0x20dc3418835132e 0x1e04323493d8cfe 0x1efc1718a271006) (w 0x5bc24b84ad0152 0x25cc43c893d0a96 0x265c41a883100da 0x76433b86830d0a)))) (q (q (q (w 0x149c3f4807d0ffa 0x14944138935105a 0x5ba0ecca070ef2 0x14f42a1848f0156) (w 0x149c3f481d912e6 0x20520ecc7790a4a 0x69413a47798652 0xffc34c427584ee)) (q (w 0x1a6213bc82703b2 0x9dc292882913fe 0x9dc292882909ae 0x114c4fa4277940e) (w 0x20a4413893b0846 0x9dc3f485270a52 0xffc413427783b2 0xda427b88290a4a))) (q (q (w 0x7641ca827707c6 0x284c26d41d98d32 0x148c3f4837f127e 0x209c28f8829140e) (w 0x76434c882b0a42 0x9de2a7882e83b3 0x1a0c4154699905a 0x24ee3a685a48f03)) (q (w 0x1b6a098c4290261 0x7ac0ea46db9282 0x250646282e2927b 0x1a8e35187870cc5) (w 0xd8400189c50de9 0x2526160863a8deb 0xa6417146718ce2 0x27d614c832c938b))))) (q (q (q (q (w 0x145e28b83670a31 0x135228cc4210a71 0x1cbc3af49ff88ba 0x281e0f581aa8ebf) (w 0x135a509c45d091d 0x124a514c503076e 0x120c3074a41912a 0x29160c8895a9487)) (q (w 0x1252523c3bd0805 0x11fc31d4a0d941a 0x28be51784da9493 0x156a525c2990c2d) (w 0xa3416e4a4d8ade 0x29463c586b4949f 0x14d2529c61b1181 0x26243ca4a55916a))) (q (q (w 0x296633c84c314af 0x1bd252dc51f09c6 0x123a1d3c3a7075a 0x1241e343ad8956) (w 0x18da52ec4d509a2 0x177a52fc2b70c16 0xc4c3024a6187d2 0x1a8c38b43138b4e)) (q (w 0x16dc2d046a38986 0x41c1ab81648e2f 0x1c66528871894c7 0x12d625b84b506d1) (w 0x12de1d580f7098d 0x84e00582130355 0x14e2528c1cf0386 0x10440b38a65913e)))) (q (q (q (w 0x127c44d864694cf 0x5c016489b8afa 0xdf424a402d812a 0x29ae27184c694d3) (w 0xd42332c6650c25 0x248c29a4a6d8cfe 0x1cbc3b54a6f898a 0x1c0a538c71f0bfe)) (q (w 0xc1d886950de2 0x1c0e2e785ac8763 0x1842396c75f0e59 0x106c2f3475f8532) (w 0x29940b24a738afe 0x29d620785e694cb 0x14e253bc22113e9 0x127c29a4a798816))) (q (q (w 0x29f64528a6294f7 0x295253fc7950cf1 0x138c52a4a8189e2 0x1e243c587949507) (w 0x1e5632e87898cf2 0x39237ec6fd06c1 0x1e1c32f4a85804a 0x228e451871e950f)) (q (w 0x14ca3ccc7990cf1 0x1e723c8c791115e 0x22be33c831b0d42 0x100a372c6f30dc9) (w 0x7c2014a89880a 0x2a3619c83169517 0x14ca455c8ab1139 0x248c29b4a8f892e)))))))) (q (q (q (q (q (q (q (w 0x234646886789523 0xb82549c57d0ac9 0x71c2b94a9583e2 0x1be637c8360952f) (w 0x15e21c0c3810af1 0x29fa464c5711192 0xc64375c6eb0f16 0x2a66324848e8f17)) (q (w 0xb7254dc3a50b61 0x41c18d4a9d8c9a 0x28661db8a18953f 0xd82550c107098d) (w 0xedc26846fb8df6 0x2a9629386789547 0xbac55288b10c8d 0x153430742eb86b6))) (q (q (w 0x185c15b863a9163 0x8c42e34aa78c1e 0x226644c86408b8f 0x1632554c1770a69) (w 0x2aae2b2856b03c2 0x14da3c8c7910cf1 0xd82556c3f7130e 0x25e429c474b8e96)) (q (w 0x1c7e397871e92f3 0xf12397c12909b5 0x2abe2d785ad0096 0x14da375c6eb062d) (w 0x22ce2718aa51166 0x295e33c8a570989 0x59a552c36b07f1 0x2944cf498d931a)))) (q (q (q (w 0x19c62418670933f 0x298a480c5231201 0x147c5354a638a4e 0x25664ac889294d7) (w 0x2a0a533c52914cd 0x148c5324a838a3e 0x29be28f8a6e94cb 0x22ca4c6c5291319)) (q (w 0x1a4c00148b38a46 0x1a5634a80028d27 0xa346c68d0005 0x1a44001468f8d1e) (w 0x1a4635f81a28007 0x68a35fc6c10345 0x1b140d146c18d86 0xd8637b83608347))) (q (q (w 0x1aaa33cc79d0cf1 0x1e0c39946ab8de6 0x1b163c186cc8d87 0x1afa346c7850d19) (w 0x1e141b046bf8f0a 0x1a3e3ba868e86c3 0xa366c7750df1 0x1d4c36040038ea6)) (q (w 0x1af639286bc8d83 0x1a4a379c7250e25 0x1c9437d46938e4a 0x1a9e37886a68def) (w 0x1ac2356c6f10d59 0x1bc436546b18de2 0x1a5637886948d97 0x26d2378c47914bd))))) (q (q (q (q (w 0x11c4d646f986aa 0x1c4e0be8a668df7 0x1c1a392c3830015 0x3f454647339312) (w 0x6600c81d48ea7 0x22fa3bac01d05c5 0x25023c1c5830b0a 0x8dc1124785800e)) (q (w 0x2ac3cec32d0652 0x23442f549ad8012 0x297e18785a4936b 0x185a521c4771485) (w 0xf22533c61108f2 0x131a546c403008a 0x3f43318ab1925e 0x12da559c33909ce))) (q (q (w 0x11244584ab589ce 0x2ade34e85ea9163 0x184a55cc0430449 0xa6c16e4abb8892) (w 0x26d62db89b4957b 0x3bc55fc44909a9 0x2b0e1c184949583 0x2b163cd86b902c9)) (q (w 0x1312226c44d074d 0x1c7c2624ac7925e 0xeac3514ac98ed6 0x2b1c33046a38b6e) (w 0xfea563c33901fa 0x17ec2624acb8e16 0x17822fdc6610ea6 0x2b3e2d98acd8476)))) (q (q (q (w 0x740054ad18b5a 0x1a6e34d864495a7 0x8cc2e286f70ea1 0x1716022800a8467) (w 0x133c0208a8b0015 0x2b1e2738ac68ea3 0x2b562e185c1117d 0x179a56bc27b0c01)) (q (w 0x16dc2f34ad991a2 0x2b461de8ad095b7 0x17ea56ec449091d 0x13122fdc4e701fa) (w 0x1e1256fc0f709ce 0x1d9c38d4785815a 0x29c653884c295c3 0x57c0ad80a30179))) (q (q (w 0x2b961b5849495c7 0x2662573c01f0929 0x1d2c2284ae9831a 0x29661d58a588e97) (w 0x1622575c40f0f21 0x14441b44aed83ce 0x15343024aef8a1e 0x2bce22484c295e3)) (q (w 0x161c2f681e30c85 0x2bd62db865c8b0f 0x2bde1b584490915 0x1cd257cc3790ae1) (w 0x11462a984510de6 0x1bce1c181d10af1 0x2a9a57dc3830925 0x155c2d64afd8aae)))))) (q (q (q (q (q (w 0x191c156862895ff 0x2c0622a860e8c53 0x18cc5804b0388fe 0x18a631486408c67) (w 0x1842580c3790aed 0xf441fa4b058c6a 0xf7c1e34b0787aa 0x190457686449613)) (q (w 0x1b3439084f495db 0x172c1db85ac89eb 0x135c22f891c8d9b 0x117c005472189a2) (w 0x17b41ec85c6923b 0x124a585c57d0bce 0xf442d04b0d86d6 0x1a5c3a34b0f87b2))) (q (q (w 0x2c4e1bc848a9623 0x198458ac90f0a69 0x2c6630d8af4962f 0x135a58dc12502dd) (w 0x2c7e0948b1d8786 0x3aa590c2b70c6d 0x1b7416e4b23933e 0x2c9e08d8328964b)) (q (w 0x155c57f83dd155d 0xcac15982a09653 0x124a596c32d1657 0x246c0b24b2f86f6) (w 0x18d414986109237 0x2cc608b832a8c6b 0x2c40574b338442 0x2cde05482dc966b)))) (q (q (q (w 0x26b2579c3a515e5 0x17042f349ad815a 0x198259dc4091673 0x11243014b3d8f12) (w 0xa6416d4b3f84f6 0x141428083689683 0x16cc1f48acc9687 0x243c3314acd8b5a)) (q (w 0x2d1627883390a6e 0x15cc2b8802103a5 0xb8415882a2968f 0x2d2e0e88b4985c6) (w 0x16b2552caa50925 0x12941b44b4d8b96 0x11c1114b4f895e 0x2d462d685b30ba6))) (q (q (w 0x21ea2c9c59315f1 0x5a243dc47d07c6 0x1352069c08f01a6 0xedc3814af9822a) (w 0xcac05482a08e07 0x1b141064b53864e 0x1d9c2ff4b558d22 0x15ec2b84b578f2e)) (q (w 0x2d6e14b82e296b3 0x11325aec02701d9 0xa5c005444d8896 0x14d449184c696bf) (w 0x2d8e077816e96c3 0xc9a54eca9d0c21 0x185a5b2c2990432 0x1cb429b4b6788c6))))) (q (q (q (q (w 0xfa41ef84d096d3 0x2db61f1836896d7 0x2b6a5b7c2990651 0xa4c3094adb881e) (w 0xce42fd4b718c62 0x2dce1be85708bf7 0xda25bac475118d 0x8ec1114b77876a)) (q (w 0x2dee1bf849296f3 0x18aa5bec0630015 0xaa62ff86050552 0x18ae2418479118d) (w 0x17aa5bfc2c10651 0x2d0c26b4b818e5a 0x188413f86009707 0x2e161be84928c43))) (q (q (w 0x2e1e1e080430b65 0x19d25bac47d16e9 0xed45a64b898de2 0x135c0558750969b) (w 0x2ba3a8c3bd118e 0x186c33040b5816a 0x5437f83709717 0x12525c6c56706c2)) (q (w 0xd8437f4b8f8892 0x2e461b2851486c3 0x6ce2c281b30acd 0x189a5c9c36b0ac9) (w 0x28825cac6f70ee2 0x1c7c2634b9787ba 0x11c45ca4b998f36 0x11842474b9b855e)))) (q (q (q (w 0x1154317860e973b 0x198c5cd865c8c5f 0xa6446289c49737 0x118c09384da918b) (w 0x2e861da8402973f 0x28724e8c42513a1 0xdd45464a1d8856 0x2e9614e832c9747)) (q (w 0xa1a369c3dd0da5 0x1bdc3b842878dbe 0x125420084d28dbf 0x82e10585a68ee3) (w 0x2be21c0c1d10701 0x11d42324ba788c6 0x2eae0558a689753 0x23225d6c49d1615))) (q (q (w 0x14e25d7c5710742 0x7a40e948999132 0x146439685ec9763 0x15f42f6472d8842) (w 0x2ed647783289767 0x14625dbc9250631 0x2c5a5c0c4211702 0x186c34d4bb989e2)) (q (w 0xe840f9859a9777 0x18943118ad4977b 0x2efe07e84c495ab 0xcaa464c5571191) (w 0x42c0054bc18436 0x16dc2d8880c9787 0x12b42494bc58b6a 0x2f2610e880c978f))))))) (q (q (q (q (q (q (w 0x117c24a840109b5 0x125c1b589789797 0x2f36290848f092a 0x16ca5e7c21d0659) (w 0xce43314bd18aae 0x16dc5e48bc497a7 0x88419647fb8ff6 0x2f262ef85f6978b)) (q (w 0x2f561a1833f0355 0x2f5e07f81030d29 0x2f6608081050d25 0x2f6e285850906d1) (w 0xcb25eec12509b5 0x17fa5efc32b0566 0x46c1954be18c36 0x741298bb097c7))) (q (q (w 0x2f962728a6e9763 0xcaa5f3c54d16b1 0x8741954be9868e 0x2fb62ab8b0297d7) (w 0x29325f7c61b0c81 0x2ac2684a4d8bf2 0x70c2b94bf189ae 0x14d449184c297e7)) (q (w 0x16bc1ef83c497eb 0x261c1fb4bf78b66 0x1b7e36f862897f3 0x15a25fdc29d0651) (w 0x57a45cc6471172 0x75a5fec15b0146 0x155c5674bff83de 0x18c43084acf95fe)))) (q (q (q (w 0x7c2494c018526 0x22c645887169807 0xc9a602c1c304ad 0x59a603c32b0152) (w 0x124a604c0f70a4e 0x1352605c2e10ca6 0x11f426a4c0d89fe 0x1cf42b34c0f86d2)) (q (w 0x21ec02084d29823 0x100a609c3bf0806 0x186432b4c158856 0x1b6e36d824e982f) (w 0x23de2018a1d11ed 0x27ae504820713d5 0xe5c607ca2f181d 0xd4260cc495091e))) (q (q (w 0x307611e8c1b8566 0x2db260fcba90925 0x2db626d84d708ee 0x235a610c2fb05b9) (w 0x308e00588d788c2 0x27f2612c5bf0cbd 0x117430b4c2788be 0x183c15b86169853)) (q (w 0xa7c30b4c2b88ba 0x2cb214fc45d1856 0x7341704c2b8436 0x15e40f781d2985b) (w 0x2a44a041d38ae2 0x30c62308b34985f 0x124a3adc75b0ed1 0x30ce1bf8a3108ea))))) (q (q (q (q (w 0x178261ac54d0b4d 0x2de42d64c3787d2 0x1b542d24b798b66 0x30e61be85788dab) (w 0xda261dc39b01cd 0xdf40e94c3d86f2 0x30fe224860483a7 0x69c0f582a305b9)) (q (w 0x271a620cb4903aa 0x16c20d8c1b90362 0xdc24e3c3a50b6a 0x1d94301436186c2) (w 0x92e4a3824a9887 0x124a622c283059d 0x27e21ccc3a10732 0x27e624a848f003e))) (q (q (w 0x1782623cacd09ad 0x745a44c498486 0x125c5864c4b9882 0x7400f8578989b) (w 0x314613d8756989f 0x12542478379181d 0xd8c47a8ba2981f 0x314e14d89409747)) (q (w 0x21523c6c78d0cbd 0x127c34d4c55836e 0xccc18a469b8c36 0x28da62bc35304fa) (w 0x1b240de4a37835a 0xf7c2d94c598d1a 0x104c2f643df8b5e 0x25d64ba880298b7)))) (q (q (q (w 0x14e262acc551011 0x31762078bf997f2 0x20ac3f4817d0f51 0x28461db8a1098bf) (w 0x5ba630c45d0c1d 0x17342d74c63821e 0x5c404a8c5e98cb 0x31a620783f698cf)) (q (w 0xcaa635c40f104d 0x31261ef85af1892 0x131a4f4c9e90cf1 0x2a4633b84e51522) (w 0x834636c6930da1 0x1cce39983f698df 0x1daa638c677098e 0x1045694c73922e))) (q (q (w 0x21dc3224ad384ae 0x31de090832a98eb 0xcac63ccc0715a5 0x133423b846498f7) (w 0x31f63618554899b 0x190a63fc34512a5 0x8440d5478d8f1a 0x18042d782769903)) (q (w 0x1e4c569855b047e 0x157c2be86430eee 0x301c0d5827b0656 0x320419382991066) (w 0x18042bd875a84ef 0x209c2a685770826 0x1ec627801f0f52 0x31fc3adc25904ca)))))) (q (q (q (q (q (w 0xb9413b882d15a6 0x9ec19582fb106a 0x20cc60381ab05ae 0xbdc64083270532) (w 0x250c40a899905e6 0x21dc62e4c839126 0x25ec4158c5f074a 0x209c2ae867f099a)) (q (w 0x99403d8c4f0cea 0x19dc5698c7f047e 0xa641958c071332 0x224c4a18815064e) (w 0x317c43b853a98ff 0x19fc26e84cd1056 0x8fc13286750f52 0x31fc41682571332))) (q (q (w 0xb5c0d58c830c32 0xc9c603832b0532 0x320417d883505ca 0x266444982f305ee) (w 0x2b4a29dc943102a 0xcac4188c7f84ce 0x32041a2853b180e 0x6ac4cc8943102a)) (q (w 0x14ee44982f305ee 0x20b4569875b12a5 0x186c63f883104ee 0x9ec14c82d71066) (w 0x20d417283270656 0x250c40a8c8105f6 0xbcc17b81ab1332 0x9de29d88371126)))) (q (q (q (w 0x22143adcae50ad5 0x320460382769907 0xbdc4cc8943102a 0x1e3213bc89305e6) (w 0x2aa23c6c5b70afa 0x20ac273872710ee 0x2ac34288291906 0x1e344188c7f024e)) (q (w 0x20d433b861b0a9e 0x299c36e4aa9905a 0x32164198c838c22 0xb942ce85591552) (w 0x1982554c32d106e 0x184c27386191562 0x156c09380ab1052 0x25ec2d78ad3074a))) (q (q (w 0xcb40778aa9105e 0x19dc0d681cd05ae 0x90c3e88257106e 0x9dc197823d0686) (w 0x205464081ab0a76 0xbcc17d82f70fd2 0x9de4a189991126 0x1ff229dc0770015)) (q (w 0x20541aa8aa984ae 0x1d8c5c54ab1938a 0x20ac13d84f10c02 0xd0c3e8868505c6) (w 0x95c3fe8355102a 0x186c2a7878d1062 0xcbc4168ab11066 0x6ac11e8237106a))))) (q (q (q (q (w 0x2eec01088dc8ec7 0x47409084f10016 0xcbc1a1832d0fa2 0x42c56948dd846e) (w 0xd540c487fd02de 0x20ac46e8815069e 0x186c3c688310d0a 0x20d4197882d0cb2)) (q (w 0x20cc0d5823d046e 0xbdc3b182d71906 0x156432c827705ca 0x25721a7c2b90b3a) (w 0x1d8e12b821b00ee 0x7ac1a8834d0312 0xc044db835303e2 0x9dc1a789751006))) (q (q (w 0x95a1a7c2b90cb2 0x8dc11e807703ae 0xbec17f89750356 0xd3e13b82b9069e) (w 0x1c403b8c070015 0xd4c40a89751902 0x117c246478d9006 0xfdc1b583ab1052)) (q (w 0x14dc393898507f2 0x62407087d109e2 0x20ac208876302e2 0x25dc00587a9148a) (w 0x95c10d807700d6 0x20544ba82770cee 0x1d8e0f8880306a6 0x2a4246ec3ab1051)))) (q (q (q (w 0x14ea548c3ab0822 0x2eee4ba8ab180e2 0x1e3415888e304ee 0x200c1a988150ec6) (w 0x31d21a7c34f04ee 0x153c30087930eee 0xa6c05688330c36 0x20d441682e504f6)) (q (w 0xd3c171834f05f6 0x1e3630d8ac68ec7 0x20ac27884110a6d 0x63c0c887d10f52) (w 0x25cc0b781710312 0x153c300876b122e 0x20544e288330c36 0x19dc55887fd06aa))) (q (q (w 0x180c2738ac891c7 0x43c41988290fa2 0x3bc33b89c5024a 0x180457084c6958f) (w 0x186c2a783ab09ce 0x43c41988290fa2 0xd5440a89c5024a 0x19dc4b98ab10ffa)) (q (w 0xb8c13d88e301de 0xd3c17d88350ec6 0x2ac21a7c82d04ee 0x15a23b1c16f0156) (w 0xb5c64148e3961a 0x186c419863d0cb2 0xc041588c829593 0x196430d88331592))))))))) (q (q (q (q (q (q (q (q (w 0xd3c0f5859d0ab2 0x1dc0eb4ac98c7a 0x7ac13b8c7592ea 0x1c5c4184c87869e) (w 0x1da4415874d0d0a 0x19dc53885ff09c6 0x125450f89fa94e3 0x153c538844913f7)) (q (w 0x287e1d583f1105a 0x1ea441580fd1521 0x6240c781910fa2 0x287c6424a7182e2) (w 0xd3c64382d70c7a 0x19642ce85591592 0x1e403e81d4943f 0x9dc50f88271593))) (q (q (w 0x1ff250fc34f03d6 0x117c0574c898396 0x47c4c180d91917 0x20a400e81d51562) (w 0x9dc64382d7143e 0x31d250fc34f03d6 0x7ac50f883505f6 0x1de21a7c277069e)) (q (w 0xd4c3bcc2b10572 0xca250fc8030602 0xd5440a832d046e 0xb5c0e681ab0ffa) (w 0x287e0f58a1f05e6 0x200c0e7835312b1 0xd5440a4c7592ea 0x7340e887fd12de)))) (q (q (q (w 0xd4c4b78814990f 0x321c4ba8803039e 0xcb405684da990f 0xfdc1d283ab1052) (w 0x104429b8727130a 0x13c44bb82551562 0x20543e887a91056 0x5c40c4818f0322)) (q (w 0x25d44018c7506a6 0x9dc1a78c870cee 0x10441d58aac98eb 0xbec50f4aad8cee) (w 0xd3c13b8c8718ea 0xd5414b8814943f 0x1f44b987fd05c6 0x205263ac82712ee))) (q (q (w 0x261455248819102 0x323620885370e4e 0x1ea441584f118ea 0x63c0c880e10fa2) (w 0x9dc33b81710312 0x25bc0b74c75943e 0x15742bc801f191f 0x287c63a859d138a)) (q (w 0x25621a7c277069e 0xd3c648c97500ee 0xd3e13b8c75102a 0x324e17180a902dd) (w 0xd5440187fd1562 0x287c63a834f06a6 0x384249434f84ee 0x744b7832c943f))))) (q (q (q (q (w 0x7c5c74c7585ae 0xb8c13d896f158e 0x7c50f816e958f 0x2714419861b158e) (w 0x9dc63a82fb106a 0x6ac1a7882f0432 0x20544ba82f705e6 0x26ca64ac7fd06aa)) (q (w 0xcac64a800b008a 0x20cc14b861b158e 0x86463a89c505c6 0xbdc40a81ab106a) (w 0x25d41aa82f305f6 0xd3c41782770ffa 0x20a40c88982869f 0x2b1e27884e71056))) (q (q (w 0x6440708c8d1055 0x9dc33b816f02e2 0x1f44138ab1158e 0xd3c13b806b0f52) (w 0x2b1c49687d0958f 0x155c2bc4ac784ee 0x32562ab8572991b 0x6ac1a982f31005)) (q (w 0x325e10e8215102a 0x20b264cc55f13f1 0xb8c643cc99190e 0x2ac4ae83531006) (w 0x1c4558816d0152 0xd3c563807d00ee 0xae4193434f84ee 0x20ac2728c7092bb)))) (q (q (q (w 0x20a4418867f0826 0x42c08f867d0fa2 0x117c4144ac781de 0x14dc3e8887709ca) (w 0x20ac0b8818918ba 0x2614393867f02de 0x209c209867707ee 0x19f44184c71874a)) (q (w 0xe945638c711933 0x6ac64b85d10b62 0xd3c41b82f305ee 0x1ea403e88271562) (w 0x95a563c27700d6 0x6ac64bc1f103d6 0x301c15c83451937 0x200c1a98815043a))) (q (q (w 0x20dc13b8ab1158e 0x11245614ac7869e 0x131c38d87670c0a 0x15342ad83a509ca) (w 0x19fc2d785b11056 0xa6441487d11066 0x25bc092810f04f6 0xd14195832701de)) (q (w 0x20540d582190ba2 0x25d41aa82f305ee 0x9dc33b8ac70ffa 0x19d2563c34f106e) (w 0xf241b383dd0c6e 0x209c1f38a8a8793 0x60c1238a9100b6 0xf2403287a904ea)))))) (q (q (q (q (q (w 0x49408788290fa2 0xcac077896f0242 0x20ac33e8345105e 0x7c50f405b8cfe) (w 0xc8c10b816f0016 0x6ac17d827700b6 0xd3c41b82f305ee 0x2ac45638299052e)) (q (w 0x25ba02dc277052e 0x16c1718329003a 0xd3c41b834504ee 0x16e17982f70356) (w 0x60c2f584e516d1 0x1ea443c882b0842 0x20a43e880650cfe 0x25bc092810f18f2))) (q (q (w 0x8ec11f88310656 0xd1402d85b50baa 0x9dc1a788370cee 0x16e17982f70356) (w 0x68a123c8850acd 0xf4c2f686f704c6 0x1ea42d185a70842 0x1d8c302818f0622)) (q (w 0x127424c861d0892 0x1ddc323864310ee 0x22144f187650eaa 0x1ff42a785670e76) (w 0x238a131c57d06aa 0x190c0708777110a 0x184430b86190ec6 0x15642be82631066)))) (q (q (q (w 0xb8c0d681cd105a 0x9dc563882f05ca 0x6ac11382fb106a 0xd543fe82f305ee) (w 0x19f4418867f1056 0x20a2131c34f106e 0x1ea45388c7109b6 0x5bc03e806b104e)) (q (w 0x98c55880a9015a 0xd3c41b867d1062 0x1ff413b8ac7105e 0x16e02d881506aa) (w 0x2d4a131caad12ed 0x13941314275868a 0x6443e887a91056 0x9dc0b88189031e))) (q (q (w 0x98e02d8ac7105e 0xc4640183531921 0xc421e4c07712dd 0x20a402d827704c6) (w 0xc4614e8ab084c7 0x256423180d9015d 0x25d418880771562 0x205413b8263024a)) (q (w 0xc4602d880306a6 0x95c06c831d1915 0x2ac40f881eb12b2 0xae41a281ab00ee) (w 0x4944ba834f106e 0xd4c40a827704c6 0xf1a06cc05b1006 0xd3e26d8a2f00fa))))) (q (q (q (q (w 0x86c15882a1015a 0xc4406c832b0652 0xd4c40a8263024a 0x9dc02d89751006) (w 0x8644d6405b958e 0x139455640d9865a 0x9de2e885ae84c7 0xac44ae4311842a)) (q (w 0x104421088408ba3 0x138c27287e28bab 0x1d8e56189f88e77 0xc1a4acc45d0265) (w 0x20a4aec1a10956 0x2b2250fc9f9039a 0x7ac6438a7194d2 0x2c05480ab05c6))) (q (q (w 0x1f8424f87b89523 0x214424f87c2958f 0x2a460208a9090a3 0x25e2564c4131135) (w 0x20da4bcc6770822 0x138c41a8b698cf6 0x16c3df8829093e 0x2a944c287270a6e)) (q (w 0x5c433b841112f2 0x124c1b5845f02de 0x1ea4413882b091e 0x1c4005807d00d6) (w 0x31e603587a898e3 0x12541b58979104d 0x5c40e682e3015a 0x19f42894c87892e)))) (q (q (q (w 0x2b2402e883102ba 0xc1c41a81a90572 0x6843df8827105a 0xb9433b84b906c6) (w 0x117c0b7817100b6 0xb8c0f580a708ae 0x321c32989f9015a 0x1c403e806b02de)) (q (w 0x2c6388c791056 0x20da564ca9100e2 0x285c33b867f0f1a 0x112422f88331052) (w 0x1f444b5848f173a 0x2c40a8ac9031a 0x2204548816f00e2 0x1e3403b88808f1b))) (q (q (w 0xd4e1a988028f1b 0xdac4bc4a91902a 0x25e62478495092e 0x154a564c98507ed) (w 0xfd2638c6970e6e 0x42c0b743f58756 0x324623089fc990f 0x2ac23c6c78d1521)) (q (w 0x327e3c68c9d92b6 0xa5c17182550659 0x27ce4f9848e9943 0xf1e26d8a2f078d) (w 0x1dc005845f069d 0xd3e10e821b024a 0xa5c24786530605 0x1dc005805b13e6))))))) (q (q (q (q (q (q (w 0x1c72651c78d0436 0x2b2e261836b1596 0x1dec1948a6d0341 0x84463c808b00b6) (w 0x1dc0058ca3015a 0xb8a651c78d0436 0x1a0c1814ca58396 0x16c0d0896d194a)) (q (w 0xc8c10d8c790116 0x2ab24b6c78d1946 0x19ec414883709c6 0x16c181882b12ee) (w 0x9540058b5b105e 0x5c44b6818d00ee 0xd3c10e821b18f2 0x25b63c68c9d0f1a))) (q (q (w 0x20aa556c16d0655 0x2d6a4bcc97712f2 0x25e2651c007143e 0x123c65183030956) (w 0x1c40b88c790116 0x2ac43c6807d193e 0x2b4196497980b6 0x2ac408e897918f3)) (q (w 0x2dca4b6c78d12da 0x1e324bccb850caa 0x31d64b6897518ea 0xd0c64fc6830341) (w 0x25d402d82f90356 0x20d4271869a9947 0x20a4415890d1066 0x16c17281a10f7e)))) (q (q (q (w 0x29b234dc32f0612 0xc1c0d2869b15d2 0x7c005805f1946 0x271423284750926) (w 0xc7c0b782b116b6 0x25d402d82e30f1a 0x6945364ca392da 0xac45748683060e)) (q (w 0x2ba64ba805b05c6 0x329e02f80650015 0x20ac4b9841117f1 0x180a5fcc6770f52) (w 0x125c5fc4c7398e6 0x114005801f0926 0x6840a784d7074a 0x5bc0b88ca315d2))) (q (q (w 0x2d6c171831f194e 0x25b44ba878d00b6 0x2fe617c81aa95d3 0x16c0d0869b0686) (w 0x114397854912ea 0x123c24a801f0016 0xc7c0b78ca715d2 0xac43c68b5b138a)) (q (w 0x1a6e4b6897505c6 0x1e400f8c1f0ec5 0x1a6c55647638016 0x1d8a556c78d18ea) (w 0x2ab40b78121024a 0x25d463a8b5b138a 0xcaa3b1c78d12da 0x7c0054aad824a))))) (q (q (q (q (w 0x31d624a8ae98086 0x7ac538818b143d 0x256c14b8b5b13e6 0x31d40038009023a) (w 0x287e3bd81aa93e7 0x7ac4ba829701b2 0x1d8c4f9811d16b6 0x16c3c6896d12ea)) (q (w 0x8e45a1815c81b3 0xc1c0d5895d095e 0x186c63944af80b6 0x20cc41b88350a6a) (w 0x137428386771056 0x12e41b1805d02ba 0x29c624b8171031a 0x29c40d08a110951))) (q (q (w 0x12bc0d282f9044a 0x119413d82b1017a 0x11d44e282e30d36 0x2ba40058493003a) (w 0x11240b78043194e 0x25b44ba876313e6 0x12be06c805b0f1a 0x48419187750015)) (q (w 0x25d43b180d9095e 0x214a06cc96d0f1a 0x12be39d87d509e2 0x202a34dc9ed1085) (w 0x114501473b8a9e 0x98e0c182628ec7 0x2fda3c6cc9d12e9 0x8742d94843843a)))) (q (q (q (w 0x27b630c8aba92db 0x27ce1b183650a35 0xca24d7c4af135d 0x29c609384db015a) (w 0x1fca55dc4610c25 0x1e344494ae98b6e 0x127c0c28b808f1b 0x19c030800a97ef)) (q (w 0x10d421c836898e7 0x328e13381aa98eb 0x8546324ca984d6 0xf0c08c84d69957) (w 0x16bc02585ac995b 0xe4c0078022995f 0x110c1b184448047 0x11061b384408887))) (q (q (w 0x17a2222c40f0a6d 0xa40734cb18afa 0x2f8e1a38be29967 0xeac3cd870d07ed) (w 0x1240954cb58a4a 0x32de1d584c68257 0x135221dc43b06d1 0x1c1c24cb98236)) (q (w 0x2b6265dc4650926 0xe842cd4ad98b6e 0x168a65ec65503ee 0x138c3f64cbf840e) (w 0xe841cb88909983 0x330e2ca85729123 0x2d1a662c5910bed 0x2d1e0d282150b36)))))) (q (q (q (q (q (w 0xb82663cc8305b9 0xd9c1e24cc98ca2 0x33361ef8c3c9997 0x1e62667c4610c2d) (w 0x2e62668c54f1186 0x21b21aac35501fa 0x2ac2474b998756 0x3356021825699a7)) (q (w 0x23e266bc39f0055 0xf942d848f9843e 0x336e27c84a899b3 0x224a266c0ab0999) (w 0x77c011497792ee 0x77e2938aa08047 0x2b7a25bc525096d 0x14a40b34aa18a4e))) (q (q (w 0x2ad62928ab495bf 0x2d2a293c52711d1 0x58463348e9800e 0x2576070895c9697) (w 0x2160428005010d 0x149a043cbbb1125 0x1484634435786ae 0x111629084448a4f)) (q (w 0x30aa5ddc52118b9 0x14845754c2b8012 0x29662928a5895d7 0x184211dc23b0bb9) (w 0x2d2262eca670c76 0x153c2b34c678396 0x337648b853498d3 0x337e42384110f6d)))) (q (q (q (w 0x33863d084110fa5 0xb72559c3ab1565 0x1a144154ce381b2 0x73403e89fc99cb) (w 0x36416e82e1015a 0x22044a18353000e 0x250c4408ab10612 0xacc16e43538612)) (q (w 0x339e1c284929287 0xb8a5dcc6771771 0x33ae5588ce98536 0x84e147829b0425) (w 0x33b641b85b70b45 0x2b4a0c0c1810fa1 0x103c1fc4cef808e 0x1afc37382f099e3))) (q (q (w 0x1b9e59b816e85e3 0x88a59bc60d0ab5 0x33ce2d785ad0096 0x2a2c5cb110b15) (w 0x2d8267ac2e10396 0x104c41d4b6189ca 0x1d40054cf78f5e 0x33ee19c8b8a99f3)) (q (w 0x33f62d783df0bc1 0x33fe1d283ab147d 0x34062ae860d09b5 0x169a681c3ab0991) (w 0x19dc5b04d058756 0x341e10a825696c3 0xb62177c2ef117d 0x320a684c00703aa))))) (q (q (q (q (w 0x142c2544c838532 0x1d3e3a7808e9a17 0x18e2686c28b0355 0x186c408463988f2) (w 0x34461d984a89a1f 0x31ea689c57d0c85 0x3c434a4c7b843a 0x46c26b40f181e6)) (q (w 0x34561e1872e81e7 0x1a2e4f7868b1411 0xcb419583431a19 0x2a6e54d8a6a9a2f) (w 0x34660e28d0d05b9 0x288233bc67714f5 0x28862478495072e 0x6aa68dc4131411))) (q (q (w 0xe0c2bb4d1d868a 0xb82690c5591a3f 0x1041964d23803a 0x34761a08d1c9a4b) (w 0x2a693c28b06a1 0x104c3454d299a46 0x33f411f85ae8d17 0x34b61d284da9a57)) (q (w 0x3432697c1cd05b5 0x34c616e82e1038e 0x19823c4c7891715 0x1e1c4f6c4c513da) (w 0x34ce3cd88a90e3e 0xb4269ac12715a5 0x174464d4d378506 0x2fe617a8bf89937)))) (q (q (q (w 0x1d7a69cc3410651 0x1c341fd4b7f96fe 0x12c5014d3b8f36 0x8446034d3d808e) (w 0x20f40db88049a7f 0x1f5607a87d49a83 0xd4c10386d511d5 0x20ec1d588488dab)) (q (w 0x1f5608387d49a87 0x29526a2cae10c09 0x76440d87bd093e 0x31161a98c449a8f) (w 0x352607e81070f99 0xfda6a5c989096d 0x19e248cc24d1232 0x117460c424b8496))) (q (q (w 0xe541ce88749833 0x228645084449a9b 0x1baa6a7c3530f31 0x2cdc19646eb86a6) (w 0x1cbc09482210b66 0x2cde24b8a128e5f 0x1d7a13bc21904ed 0x1b726a8cc830c96)) (q (w 0x11745734d5388fe 0x355e1db85b09aab 0x178268ccd1905c1 0x15428943ed87da) (w 0x1fa26acc15902aa 0x2440154d5b86ba 0x21e4418439f873e 0x20340db88609abb)))))))) (q (q (q (q (q (q (q (w 0x32fa6afc24f11d6 0xa643094d618b6e 0x3596056848e9ac7 0x26d251cc1a91471) (w 0x2edc2634d678826 0x35a626e815a976f 0x2ce237bc4e90ded 0x13a437e4b39882a)) (q (w 0xf0c2d94d6b89da 0x35be64188da9adb 0x1bda53cc49d14f1 0x16445f946f789da) (w 0x44c14883289ae3 0x6ee00881ba9ae7 0x1a5a6bac1ff0d2d 0x34926bbc2e905ce))) (q (q (w 0x6340b74d798436 0x13c0aa4d7b821e 0x35fe08983289afb 0x14da6c0c74d0b45) (w 0xef45f84d8389c6 0xdce38083729b0b 0x1c0624c849d06c1 0x2a2a397c3c30e5d)) (q (w 0x744e24a8b877a 0x362608186889b0f 0x353a661c1c31985 0x16c26c5c5b71b02) (w 0x363e2e58d8d876a 0x25826abc5cb1aad 0x167c2634d918822 0x26244f64d938cc6)))) (q (q (q (w 0x10846c149ed929e 0x365606586889b07 0xd4c08384e31235 0x1c6425b45238a46) (w 0x246e00e8bfe896f 0x1a425ffc4e5177d 0x103c44d4335866a 0x22964528ade9b2f)) (q (w 0x36661a984e512c1 0x366e17481af059d 0x1a446c4c0ff1b11 0x94419b81b5035e) (w 0x251c457831518ae 0x36761a986790d42 0x159a6cac0c91b29 0x127429945558aaa))) (q (q (w 0xd4c10389e89b3f 0x1a44361855093d3 0x154430e86009b43 0x77a6d1c7350346) (w 0x8542d84da58756 0x8d411f85b09b4f 0x10ee21b843a9b53 0x15626d5c54f0c09)) (q (w 0x137452a4dad839a 0x2a5e0fb8a969b5f 0xb6a6d8c19502b5 0x36d61598db38572) (w 0x2d9a6dbc3531151 0xeac3ae4b678536 0x36e60df82e08ebb 0x36ee41b8a831051))))) (q (q (q (q (w 0x15da598c21b1661 0x8dc1a84dbd86d6 0x4226dfc329065a 0x1982357c68f0d5e) (w 0x174c2d84dc189c6 0x229c3f445d38432 0x1eac20787b29b87 0x16542bb45d58baa)) (q (w 0xcac1218c1a8f57 0x138c20888389b8b 0x2cf26e3c5350a72 0x27c43df4b3d89c6) (w 0x36362e78d8c93e3 0x25125bbcb770b59 0x1aec6044945836e 0x91c3934dc98cf2))) (q (q (w 0x372e6e487da848f 0x2c2255bcab70d6d 0x1eb2584c04b0b52 0x1fe26e6c7b709c6) (w 0x3dc4274cc19982 0x10444594dcf8fba 0x374625b8c089167 0x13ae27784eb0df9)) (q (w 0x1baa277c2e505b9 0x1ae46044dd384f6 0x19841eb82329bab 0x14c0ad42338cba) (w 0x14003812c9baf 0x6ac6868d389bb3 0x337666e86d89bb7 0x377600280070269)))) (q (q (q (w 0x375a6efc05502ad 0x2ec0ab4dd78696 0x2e40724de18a02 0x155636185549bc7) (w 0x2d725b2c34516c9 0xa3c16e4b5d85ee 0xa5c6bf4de585e6 0x379e089800a9aff)) (q (w 0x1baa2b9c1eb0ae5 0x7440054de98506 0x102c6cf4deb8ab2 0x131c22684c49b3f) (w 0x20fc2db8840889b 0x660f680189083 0x37b643684e31099 0x9061a6824102ad))) (q (q (w 0x2d661b58b5914e9 0x2d5a6f7c90d0fa1 0x173c5bb4df18c36 0x137426c4b7786d2) (w 0x37ce0bb87d089b3 0x1f4254fc207153d 0xe6c0764df589ca 0x37e611a81aa9bef)) (q (w 0x18126fdc1b718d1 0x344c43544c18982 0x208a6fec86110d2 0x208640e88211a26) (w 0x1f843fb80f50df1 0xb7237cc82310e6 0x10444c647f79646 0x2c8e1b287f6931b)))))) (q (q (q (q (q (w 0x6aa6ffc17b0f7d 0x127c42243498692 0x127c3cf4e018f82 0x14dc70084110f6a) (w 0x1aac069479f8a6a 0x271440a40d38d76 0x1f2c24f88729c07 0x14d42718cde9c0b)) (q (w 0x138c7024e078a72 0x1f8a704ce070f3e 0x103c4444e0b9812 0x14ac29a85371c02) (w 0x380642088469113 0x198a706c4e315d5 0x2f2420c8471082 0x12160aa815b090a))) (q (q (w 0x35ba239c4730dbd 0x27ec17046df8aae 0x383e5818aa693f7 0x1b72708c40f116d) (w 0x21446e3462b8c56 0x1e7c7048dcd10a6 0x371e2b7849490a3 0x144a6e6cbaf0925)) (q (w 0xd9c25c4e0987c6 0x1be637c886a9c27 0x373270ac11909a5 0x846204dcd86fa) (w 0x2b2270bc7851692 0x270a564c7270822 0xe5c25c49c39152 0x270a70cc48f092a)))) (q (q (q (w 0x106c2394e1b8afa 0x29544558777082a 0x11ce2be88a9116e 0x123c074847b133d) (w 0x234462d499f85ba 0x15f44ec4e1d84c2 0x387e1de8b7893b3 0x279a710c2610e59)) (q (w 0x388e1d289e7840e 0xe12712c5b70f29 0x23f41264b239646 0x337c2788ce091fb) (w 0x389e4f7884e99c3 0x208a714c0430445 0x48c60c48239a8e 0x15d630685749a8f))) (q (q (w 0x1040418bab0015 0x5c1cf4e2b82de 0x91612283ec873f 0x35ca1f6c2491ab9) (w 0x6246434d5d867e 0xc5e1a983169ae7 0xc6a18cc3530631 0xd4c18a431b86a6)) (q (w 0x1d4e1a98752862b 0xfd2475c35311d5 0x147c5ff43f58a4a 0x2dfe1458b7e97ff) (w 0x360a53cc52114f1 0xae44a14d838a3e 0x27ae1a989ea9287 0x2eda684c0a91a11))))) (q (q (q (q (w 0xd644a24bb786a6 0x22be1a988ae928b 0x22826afc3531abd 0x14a445348a18a42) (w 0x1e2e1a9878a9c5b 0x34ea2fdc3530bf5 0x14a44524d3b8a4a 0x34e0bc80d28a53)) (q (w 0x183a452c51f1b91 0xd4c69b4dc98aae 0x366e1ac8d9a9a6f 0x32da290c5211b3d) (w 0xd4c54f4cb78a4a 0x22861ae88a0953f 0x38b228fc51f1679 0x14942264b3d86ba))) (q (q (w 0x14960bb88a4889b 0x1102452c41107ed 0x7c60f444186ca 0x15f43964c1f95ce) (w 0x1b9c6944d9f84c2 0x215a694c16f0082 0x17c0054e2d8b6e 0x217c4d787889c5f)) (q (w 0x32e2718c85d10b6 0x23c46384e338892 0x23ce2db8d6111e6 0x33f24f5c41313d5) (w 0x6fc4b84c718486 0xe001828692e3 0x36414b807119e9 0x153c436428799c6)))) (q (q (q (w 0x2b1e56387d699eb 0x117450c84a9091d 0x27ae13089ea99fb 0xc5e19c80f5062d) (w 0x104003895915cd 0x15bc6a9861492b3 0x324c5ce829b092a 0x1044ac800b08c2)) (q (w 0x251c475461582de 0x14a6083852892b3 0xe0c65e857505c5 0x2c5738afb03a2) (w 0x34a4643816f021a 0x2c4e58983688aeb 0x15d669485750c29 0x33ea30ac49715b9))) (q (q (w 0x40de4cfb89ce 0x76c35f82890d92 0xc64128822f054e 0x24e410388eb153e) (w 0x41c35a86b7124e 0x14602883ee8003 0x6f61b581ad1335 0xdac3028a370ad5)) (q (w 0x8be24784930892 0x61a9800106ad 0x8ba144c0d91a51 0x6fc66a46bf8a9e) (w 0x34f456987628d93 0x184c23f8e188ec7 0x28de2308b9d0536 0x1ea269ecdff0fd1))))))) (q (q (q (q (q (q (w 0x367e41688311b3e 0x7b40ea4e358ffa 0x38de0c287a883ab 0x34f44ad8ab11a79) (w 0x2dfc62e4e3982e2 0xa6453b85591c77 0x38fe0c5816e9c7b 0x3906373893d1925)) (q (w 0x147a721c2971281 0x13c6d84e458c36 0x391e0c7895a9b63 0x186c2478b3f1281) (w 0x2cfe24b88371066 0x1f4264ec1711939 0x2c0bb8e3d022e 0x2c546e04e498fd2))) (q (q (w 0x2b345f84b1589c6 0x2b45a44dc1877a 0x4645c14e4b85c6 0x393e27189ee9c9b) (w 0x2a728c52b0d0d 0x266402f8e539c86 0x38bc3d44e359c6a 0x38d40b881851c82)) (q (w 0x367a71ac7bf1332 0x38d40b78171031e 0x367e4cc896f0ffa 0x62403981d51645) (w 0x364144800b05c2 0x127c3df8e430926 0x2c8e4cc8d9f092e 0x1d45138d97104d)))) (q (q (q (w 0xd146ed4a27837e 0x22145c94d978656 0x11242a78727092a 0x13945f2882f0cee) (w 0x1243e888290b66 0x365c07781170252 0x19de2be821b144e 0x6fc18382550ba1)) (q (w 0x2c14b8b5b05ba 0x19de71c87bf0cee 0x289e1968d391901 0x91a33bc6771059) (w 0x139441785350a9e 0x1243e888290b66 0x6fc6cb81170252 0x2e4e170821b035a))) (q (q (w 0x2e4c5f2c9ab0015 0x2a5c9c05b105a 0x35fe1a38b311afe 0x20b42be8b930ced) (w 0x2c030819c8cef 0xa1c02d89ab133e 0x14ac24b849f0f7e 0x5dc3f4419d9afe)) (q (w 0x1f440ce8677193a 0x6762ad88331afe 0x2a33bc2991af1 0x28de2958677146e) (w 0x28dc5c9c05b05b9 0x2e4c3df4a378532 0x28dc0ce4b93893e 0xd4c40a8e511646))))) (q (q (q (q (w 0x36bc26b419d9062 0x18c4134a378096 0x15f471087a91c22 0x1ff43df849f105a) (w 0x14944144b238016 0x45c0948d9f8fa2 0x2c8e7218b229b5f 0x2c8c0b88c8f1a79)) (q (w 0x390c55289729647 0x38843aa8497130a 0x63c3d4842113b2 0x20b42be896f02de) (w 0x13741a38db09c6b 0x36c62928a550fa2 0x135c44a815101d5 0x209a0a8c3bf126e))) (q (q (w 0x9c0a88e399c22 0x28dc1958d9705ee 0x1ea40058db11052 0x390c416857d1c42) (w 0x5463fe8e350fd2 0x2c09381131b3d 0x38d43f481511b5e 0x23444ec41518ffa)) (q (w 0x35f2468c7fd0f52 0x11ec3e88347032a 0x36bc41484650a4a 0x365c10b8dda946f) (w 0x2d740ca87f69b2f 0x114c6cb82f7004e 0x23146d788d1146e 0x125c721848f0016)))) (q (q (q (w 0x1ff471a87e902a2 0x10c0054151905a 0xcac194829711a3 0x1fa40bb87d1068e) (w 0x1f4251bc17102de 0x25bc3f481771256 0x2c8c0a88a371b3f 0x212a0a8c19d1ca2)) (q (w 0x14963f887d90a4a 0x17c0218be90341 0x24dc1b44a3782de 0x2d7c1944b2386ea) (w 0x5460a8883097d3 0x36be41384dd12a9 0x25cc3d4857d1c39 0x2402f87fd105a))) (q (q (w 0x1e6c35c83569b63 0x20543f488291bb7 0x38d65778dd69c43 0x5440ce8db11c41) (w 0x29547088dae9b63 0x209c3868cf09b5f 0x114c1b58b230f36 0x36bc24b848f0926)) (q (w 0x33c60ce8e511b62 0x124a6d8c4df1615 0xdb41d58db1151e 0x103c1fc852706d6) (w 0x27643d48063104e 0x1e6c39387550e1a 0x196441688291152 0x38dc3df4a8f8ffa)))))) (q (q (q (q (q (w 0x38860b8816e9b63 0x1f44283804509ad 0x2a3c71087e902ee 0x2a3e0ce8e5119e2) (w 0x38fc0368df51111 0x1d544ec87a9031e 0x22260b788a90e4e 0x63c3df849f1c21)) (q (w 0x20a45e58083104e 0x2c3fe816f1112 0xef44f3882e9113 0x11cc26e84d7074a) (w 0x278c45487270a6a 0x125c4b349e794fe 0x33c44f38e3899e3 0x22243f48ddb1052))) (q (q (w 0x2c40a87fd0cb2 0x375c1a481589113 0xd26013802915de 0x6ac029834b02a9) (w 0xd2407282f305ee 0x5dc3e889e78162 0x5bc69e8c5f0fd2 0x20b4005888902e2)) (q (w 0x5440ce8e510a56 0x6540724177951e 0x2c41a448898162 0x1fa408587d08693) (w 0x20ba547cddb09ca 0x20a44638bf11c46 0x384426e8827151e 0x2ac32c8a5508e6)))) (q (q (q (w 0x2ac43b8a7f13c6 0x20543fe80410016 0x9c6844a8f905a 0x34a469e812f1112) (w 0x37cc3f44d0982e2 0x37ce08f81151bb7 0xb944ec8d090f51 0x37cc45489c30eaa)) (q (w 0x10400580ab10ee 0x1ff4416857d151e 0x39440ce815102ee 0x5de03881519062) (w 0x1d944148abf0c09 0x258453f84dd09ca 0x209c417840f0a9e 0x1f44419807513ae))) (q (q (w 0xa642ad827b105a 0xcac1a3821b065a 0xd5c40a49d98436 0x2d22547c79b0d72) (w 0x125c60c8493037a 0x1cf454788291b5e 0x2441687e90f2e 0x87c6b649d993b2)) (q (w 0x39440bb89d8951f 0x5de0208151033a 0xa5c51381bf16b5 0x1bc3d449d98016) (w 0x1c9c7088519104e 0x6f47254a279152 0x125c5ce88770926 0x1e5c39e800b144e))))) (q (q (q (q (w 0x39444ec81bd905a 0x27660bb8151033a 0x874513c2970659 0x34266fa8828957f) (w 0x49c089887714aa 0x6740bb800b0156 0x5440ce81bd13b2 0x35fc6ed417782ee)) (q (w 0x35f46ed41bd993a 0xacc15a817100be 0x141c26a49d98546 0x15a46268e1a993b) (w 0x2d2416e81ad05ca 0x1e5c39e857d13b2 0x12c471a81aa9adb 0x6fc2b4836b0926))) (q (q (w 0x14ac62f8171035a 0x33526becd3d1bb6 0x386c29885ed04b2 0x37946be82e105ca) (w 0x1e5c3aa873d1ada 0x34f40de857d1152 0x20b4295807118be 0xd1c5f441bd8016)) (q (w 0x293c6be82e08a63 0x392a6b6c17102de 0x35f424b8877173a 0x35b417282f31c36) (w 0x34f42be87970e7a 0x14c4416817102de 0x6f4004816f1bb6 0x5c40a8819d1ca2)))) (q (q (q (w 0x340c413415182ee 0x386a0bbc82f1052 0x2ac43b882d09de 0x544020800b0152) (w 0x13120a8c831033a 0x1e6c38f8a550c2a 0xaec06f8306833b 0x2e7417180af037e)) (q (w 0x6f614d8461157a 0x339a0a8c1511069 0x27e4232836508ea 0x1c403988c51a07) (w 0x349a6b6c7e90012 0x276c196832b18ca 0x19f42574d278442 0x3dc35f87de9afb))) (q (q (w 0x35f452a819d092e 0x14946e5873d0ece 0x14960b089990f2e 0xeac6bec075104d) (w 0x1cfc3b3822e9b5f 0x2d8438e871b092e 0x139407b8daf098e 0x20cc3e8882f0a9e)) (q (w 0x8be2ad8d27105a 0x1f643ef86bf0fb5 0x29540ce849701ee 0x1e5c39e87671bea) (w 0x14942ad8d27045e 0x156c6b681511a4e 0x1c6e33e8836845f 0x5844cc87df9506)))))))))) (q (q (q (q (q (w 0x1c6c32c8b3e9a4f 0x26643cb87671a4e 0x2cfe6b6816102a2 0xcbc3c98ad70649) (w 0x138c29a8b150e4e 0xdac0d688c2864b 0x180424982e10ed2 0x2e4c3df827b00b6)) (q (w 0x186c1928497093e 0x20bc6bf854f106e 0x20ba192c82d1066 0x1afe41688330d7e) (w 0x11941b280750709 0x1f7c24b848f0926 0x86c0048151064a 0x275a117c22f167e))) (q (q (w 0x38f2117c22f0ab6 0x20a40a8822f0cfa 0x138c1198960845f 0x230e1178e52864b) (w 0x6fc02d8a39143d 0x8bc0058b5b1356 0x2afc0054ad79186 0x20cc5298836957f)) (q (w 0x20cc668882e962b 0x124c1b58b3f905a 0x2d6c0d68b15092e 0x2c33e89ab05ca) (w 0x5444618abf15ae 0x19f471d48c3845e 0xa64196821d0ab2 0x5444618e5315af)))) (q (q (q (w 0xd4c40a422f845e 0x1fac49687c09187 0x2a0c41b47c18fa6 0x35b60048c409a4f) (w 0x24b43e34d7f845e 0x1d46814daf8fe6 0x35fc6f9c0091b97 0x21b454f87f89aff)) (q (w 0x22043ef8150953f 0x24b454f47df845e 0x29645124a9f9c0a 0x36be6d787da9beb) (w 0x2ffc0ce81071bea 0x26ba6fac79b0e3e 0x14ac6fa84e3153e 0x36ba54fc6790d42))) (q (q (w 0x67408387c114b2 0x1f063cd871f17fe 0x9ec40a867d153d 0x127c43b89410892) (w 0x22043fe81510012 0x2a0a54fc7df045e 0x1f026d7c83706a6 0xd4c43b844900ea)) (q (w 0x36bc41b84e3093e 0x54454f867d102a 0x18344eb47c1845e 0x1f0454188771282) (w 0x20dc1178d7f1102 0x381a54fc1510cfa 0x1b2245ac353116a 0x138c0ce46c984d6))))) (q (q (w 0x37943dd8e05020e 0xd4c45a849f00e2 0x6ac03a8061102a 0x2a7c36488fb0cfa) (w 0x8bc0a88d7f0f82 0x124c70b88768f77 0x1f0611787df092e 0x1eec3e08c530015)) (w 0x1f7e1d28a888f83 0x54245ac8c31a4d 0x22d611788b50cfa 0x544c353167d))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312459644815663473045342135779359),(1,17531416866987303042629638),(12,126455515504777),(17,1188999232510689289),(22,515043509127709532471063355532),(40,71334740861516989502693515),(45,12416393279),(66,113261375897744),(67,12215009343),(90,7859258829188887683219),(105,8782516118010110189787700764286993),(108,12416442431),(120,1841989291971141638),(121,990912328102273181),(149,7490215850328657715346),(151,981886983952629915),(152,123709286916303),(168,74962256289190918019096670),(187,104580717454789894455574554),(192,85768416796697),(206,29319919527921812540489754),(209,222104838832168),(216,31131758528153741401669642),(217,13208413748962376736809),(221,10847144907794660253719),(222,9150679535886447886483),(233,8523413689381267292294),(234,1035923583015133318),(236,95),(239,12765561280205473407007),(261,13355924648406880313355),(265,73448995856160252103032966),(279,337598327712478110571808927761474494644256),(281,7707625169460437423097580949741640),(285,1080994218401956011),(288,5111711970866114490478215791067284),(290,138554573168781),(291,1589827849979445286),(293,3468267135425726201894),(305,32342344752912631104512017),(314,76473487157030168680571050),(315,1139539913509134509),(323,842273747377578047),(324,100616052662335),(335,8966135553747634798738),(340,921139219441970303187357958226),(373,36573843375985812415176729),(375,299606879753503323454850826265),(376,2103172047373022330904),(385,136351858475160),(386,120410080493651),(392,1139539913509036205),(393,7505387856700126030729720984199195),(394,1414163272303001642),(395,11585118260681968443421),(396,1414163272302936090),(397,1414162721943142426),(402,4237311748180356697353015551323621680359129120),(410,14314948153214964662301),(420,626446022704158281875865084041),(423,986391134476787871),(425,516155),(426,28413151371721600143843357),(427,1288079525166710815),(432,3099404326940413845510),(441,1837524727892598790),(448,1040455772629557383),(460,1908937),(463,14027128969),(467,27506161805062804009533446),(470,16711950546),(472,32039412254177976394006534),(483,8634062630277010899082),(484,102816082550939),(495,129207784546474),(502,131951059410991),(506,12322906976431257542726),(541,132505379938449),(544,1008923428546789520),(545,1080987069898670224),(546,12987016787981905813536),(550,856689267197407851383156326406),(552,4206317070399232958482),(569,20605488388512722794067303033911885856),(578,465519862336850895076083253388),(596,15101272268),(599,1135026963334570077),(602,123709622419609),(603,86744375574962615928217629),(608,111829881506892948152139803),(614,133055739748507),(620,986403780672307293),(629,1837521980522823709),(631,12282380345),(634,37480131907821365445066780),(639,139103053766856),(651,1135030266232520860),(652,106389641527148872540094481),(655,4612208489316584243260),(656,12987052816778924777545),(657,309514329630138465305336471574),(658,22107899822968844742814938526421827698302904434719),(659,1504264404458922058),(660,3357663239874520809503),(664,76471457997153916479946886),(669,96217938935946),(682,117581244339748101895807014),(697,1044962122311082153),(698,5111781311830805514628941024067743),(707,113652604392412726822567977),(709,36271648864101102147436584),(713,136904701657289),(738,13624295558),(739,37480722275689318188646449),(744,102816753819818),(745,1058458625931436205),(746,1080977169931051089),(765,7708172398800109287982643586490397),(778,729171),(784,13651153627726985224245),(788,931043344219167655751412547668),(789,76171477324293313964662969),(791,136905506963669),(793,139104530219221),(794,1139544311555645621),(796,1135041812513841332),(818,9335146991469098057834),(824,136355885326525),(827,1094477526070583435),(828,28991799358),(836,213856219643910),(837,309519165923766788373264859153),(838,216055242899462),(839,218254266155014),(840,213308745809960),(841,222652312666118),(842,224851335921670),(843,224853617901608),(844,128658296430691),(845,9298248997517256466510),(846,3481969),(847,15827743316089871400992),(848,3547451),(849,2535581007247571375893920432644156),(851,3350797),(852,3514641),(853,3547409),(854,3350807),(855,27202970889757340920266758),(856,3350811),(857,3383583),(860,3514655),(861,3547423),(862,3318049),(863,111838847273109742820196535),(864,220455571390504),(865,3187043),(866,3186987),(867,10403070086),(868,1085468127255666827),(869,3350823),(870,1085496717980950733),(873,121510196502728),(874,3984978645767281836079),(875,20334755902),(877,34155991687202664043896870),(878,1135043461982617785),(879,76171477315286115515064503),(880,1080963428250878096),(881,3449143),(882,3547447),(883,828762947488833683),(884,3121467),(885,423371354281492506),(887,1711498158918041660),(888,136355885244595),(889,127008761110663),(890,3099395317538511470598),(891,1824026575072108616),(892,6369300612288459074867893543829551),(893,1090000867430719627),(894,224306009833544),(896,36573585112556085078188038),(897,1139539913509396685),(898,3023183),(901,3481935),(902,3514703),(904,3187027),(905,29319698108430187871027217),(907,13356005721448725102666),(908,2842911),(909,1974396),(911,3514715),(912,990912328102027398),(914,127006948868234),(918,279805884528897659532103385105),(919,1058472370967634059),(921,1562800753113423946),(924,3023207),(925,8486321992267675230262),(926,3449191),(927,3481959),(932,3383659),(933,4206235996809310306322),(934,3481963),(935,13614057440758265421832),(936,1058466873409667279),(937,11585118278274758623261),(939,13651153631026661179442),(940,10603716663),(941,1612404122232569894),(942,109411771653779054783848495),(943,1099011914909311159),(945,8966104004910004715659),(946,3416435),(947,3449203),(952,990912328639307930),(954,12282380423),(956,101716973535290),(957,102816753819802),(958,15101239494),(960,2039904),(961,36573880323514957748928556),(962,1035943925054292115),(964,37783396492988639789695036),(965,423371354281426970),(966,102816552321087),(968,3579091739248066953278),(969,3383667),(970,4612208495364099768382),(971,28186492990),(972,28454928446),(973,28723363902),(974,8633918497494601515146),(975,7140022261010161706769271583637536),(981,1121523314097201318),(989,2765605500620539480360788379164692467566731296),(992,2765605500620539529882923422403458322936848416),(994,9150621011629736509529),(1002,981870484633411611),(1007,113812741693515),(1019,65289816507440175504367752),(1021,500184299868538469886584078382),(1040,931005871798895159290219675704),(1041,614085966194320428728758779936),(1056,940910601039015841510602686524),(1057,71032730812578761746538634),(1064,58491143595840572172175143682689450016),(1082,133605361385670),(1083,1720409),(1084,95667176218673),(1085,14832836817),(1086,15101190345),(1087,118761484574924),(1088,12483674175),(1089,111227595520068409375907920),(1090,3383655),(1091,9150621011627119288416),(1092,6789108968389117878408),(1093,783720354011021446),(1094,3449209),(1095,9150593986187708997784),(1096,1094503917571219657),(1097,12215107647),(1098,14564294809),(1099,3023151),(1100,299616552193190518950048956448),(1101,2454451367624149564049094705676313),(1102,13872496542763753201752),(1103,2892063),(1104,279803768724178316658479456278),(1105,23287545918),(1106,12322861942084184129553),(1107,423372451981025302),(1108,27716730942),(1109,36574286196931022201487422),(1110,3088695),(1111,423370803921633306),(1112,896342341883292443312474710090),(1113,309514329630133963354976542737),(1114,2765605500620539480359276742166740224124321824),(1115,3579091737048506679328),(1116,36573843430029008950460454),(1117,36574286196931022469922886),(1118,8855473062466563088465),(1119,3099395317540793450536),(1120,4464634535077439062072),(1121,1523775),(1122,8966153550553756844166),(1123,1058466873409683663),(1124,74962367014719950362837190),(1125,133605428519114),(1126,119311240405195),(1127,1508768004556062768),(1128,11476811910),(1129,116562259992721),(1130,71334740879533037279838348),(1131,133605830647955),(1132,91277699689437103546294314),(1133,133603213639863),(1134,119853948723275),(1135,1094478076094898346),(1136,2482463),(1137,1612407420834603046),(1138,1094478076094701715),(1139,5234868254),(1140,1089998115900416135),(1141,1360145915297792047),(1142,1044962120431952007),(1143,1094477525801844870),(1144,14020088512500382261301),(1145,4237642543515028428393852329292736487647207468),(1146,1712329),(1147,1085484072322023622),(1148,129758144094347),(1149,1085496714558021771),(1150,232751467506954641783738589210),(1151,86441664369585259001667609),(1152,1288082823433150489),(1153,88521223381088),(1154,121504357154906),(1155,1044962122311065775),(1156,1139547611231568050),(1157,1843312),(1158,103914385932346),(1159,3121505),(1160,1139513522008596634),(1161,123705729695897),(1162,299616551934913576221182001177),(1163,3514721),(1164,232756908816962648371146121258),(1165,128108541165735),(1166,120410684342406),(1167,120407060603014),(1168,3383643),(1169,2892123),(1170,2842939),(1171,3416379),(1172,2580767),(1173,102814874558598),(1174,87421711761561),(1175,3121499),(1176,716158662817759366),(1177,1013431426891784399),(1178,127007553347786),(1179,1139531116141191322),(1180,3481903),(1181,1914089222441615402),(1182,1035929630799093894),(1183,120407194820742),(1184,1035928531555958918),(1185,12685074613),(1186,463922442357047343),(1187,3547439),(1188,1135043461982617789),(1189,127005875388591),(1190,1013430326775783578),(1191,3416445),(1192,213310893555784),(1193,846779546028318854),(1194,990912328437547147),(1195,10671448110),(1196,1950117466483327023),(1197,102815075917971),(1198,65591051820141207971135632),(1199,103366643826827),(1200,3579091739247529934880),(1201,102816283836555),(1202,842269349062525062),(1203,14698610835),(1204,113810124980358),(1205,123709622050970),(1206,1058470170803527855),(1207,102815008776326),(1208,8670811988390934077609),(1209,10671505486),(1210,12215238719),(1211,12214452287),(1212,1121523315976560825),(1213,1062978718233223343),(1214,1139547611231699122),(1215,1139499226880999568),(1216,1094504467595583658),(1217,120407261962387),(1218,3383631),(1219,2892111),(1220,3416411),(1221,1094503917571162290),(1222,240184246489124573347131375633),(1223,1085494517078286505),(1224,62871780463815627174445190),(1225,990912328639307915),(1226,1044962120432017583),(1227,15100354663),(1228,11678236735),(1229,13208413754460270542886),(1230,8634085096041432768608),(1231,7969822202790015107225),(1232,66196252509633430609363084),(1233,8265123215508995563547),(1234,8892375592454766067885),(1235,14497259667),(1236,14295441555),(1237,102816686727315),(1238,1053958323832209555),(1239,1135030266030686301),(1240,1058456975791464618),(1241,129206173802669),(1242,37783101309054662612598832),(1243,136351858475181),(1244,113810124980362),(1245,9298154412583192723617),(1246,8486484158686758821927),(1247,3121515),(1248,120410684883144),(1249,4464580491881910616120),(1250,133603213631654),(1251,129204025663563),(1252,32340684347767820887670790),(1253,13208332681418425950255),(1254,11142315339769518088230),(1255,1612380482732572742),(1256,132505379938511),(1257,14020088509751603503133),(1258,129207784136843),(1259,15772434571),(1260,4908803691883431086592124913459233),(1261,1139543212648317098),(1262,120410080764051),(1263,7969930299079226622057),(1264,990912328639144083),(1265,3416427),(1266,1094495670428672202),(1267,626452974138315041784917549201),(1268,3948026603128125538351),(1269,37783101309046414865981457),(1270,8458366497383650343857979038072858),(1271,14020088508102268911676),(1272,136349642858551),(1273,1135028616763613340),(1274,1094477526070542490),(1275,85770296074299),(1276,15436759246),(1277,1035943376842064055),(1278,126457931743366),(1279,133605428519066),(1280,14094557387),(1281,133605361270938),(1282,116008879734918),(1283,101716906573991),(1284,13577366650333239574576),(1285,15101239506),(1286,1720521),(1287,123709152288922),(1288,1058469622188712090),(1289,16309248216),(1290,123709890977992),(1291,1843320),(1292,1058469622188753101),(1293,123703447691379),(1294,132505044336841),(1295,842274846687953050),(1296,14832779468),(1297,14496882823),(1298,9798533150),(1299,842273747041992851),(1300,1139539913039519898),(1301,15503917257),(1302,1843324),(1303,120410617782426),(1304,14094557319),(1305,115462613647498),(1306,8043730777923791315082),(1307,76472823074230869007990923),(1308,136351858401432),(1309,15101165766),(1310,102261762416683),(1311,129755929460842),(1312,13691830425),(1313,133605831188693),(1314,1013412731167121555),(1315,1058466322915647686),(1316,1135043461982658740),(1317,1094498968359362743),(1318,124807925784691),(1319,101167352160403),(1320,8523206506205483950226),(1321,37783396492988639521259576),(1322,3579091739248066805792),(1323,3468402267056396288026),(1324,3948017612972844769342),(1325,4612122917624525439038),(1326,8634067138824709456076),(1327,109411771653769707727052827),(1328,1135037413930541228),(1329,10551947470165694996502),(1330,240186966941153587736965496854),(1331,133605831123122),(1332,15503868111),(1333,12765709902292852490266),(1334,1013413832088191132),(1335,29319845736440270149648410),(1336,986399381686542483),(1337,13577312604388663763017),(1338,13577312604388730871887),(1339,8966176068551893532811),(1340,12987052816778052313120),(1341,106389936675054052161355801),(1342,28413114347620815381717014),(1343,27918057534),(1344,37782510954694209008042013),(1345,4612122917624927993888),(1346,6789122479188067098759),(1347,1855551773738893372),(1348,73148646198791157179703334),(1349,1058466322915647623),(1350,8634058125577939419334),(1351,1058470171944280203),(1352,12483739711),(1353,13208413754460270772294),(1354,100617193595046),(1355,1040455771153162409),(1356,16712114386),(1357,856725842479575808657630912538),(1358,9187573047676185796786),(1360,12765709898993713274909),(1361,1058466873409683661),(1362,1504321029106434127),(1363,9298276039463033012434),(1364,96768433111086),(1365,891425031574052344718489616454),(1366,986391685037899935),(1367,8707921672962785788108),(1368,11745353874),(1369,309517654766501283884396142621),(1370,104576695564619044209549341),(1371,1292595222710714416),(1372,128654538801323),(1373,134156727500947),(1374,133603012305043),(1375,71031291808897980798419078),(1376,120960976576539),(1377,15503868039),(1378,3468267126628559306774),(1379,9150593952648576835612),(1380,13023838216885147090961),(1381,60147527928094857838059594),(1382,9298240006267967611082),(1383,76171292834334579537576138),(1384,76171182131347190535807180),(1385,792729753094414482),(1386,37783396502006285545832488),(1387,614091710621456779331247661210),(1388,37783101309060161110409278),(1389,111225787599529900205940815),(1390,1769555),(1391,10551893428619433992218),(1392,3039579),(1393,544757697290793403921059741836),(1394,1720391),(1395,1720455),(1396,8633787863964255625246),(1397,4169401060405654708286),(1398,931039717331005828323848421448),(1399,139103053611165),(1400,1666456664415027250),(1401,12766097270135124099163),(1402,14020088509751939129436),(1403,14496194631),(1404,990912328638898323),(1405,15503917191),(1406,76171477315286115515269330),(1407,1094504467595583690),(1408,127558852616358),(1409,133605831155925),(1410,1139544311555596466),(1411,12322848430735546228806),(1412,130305953980587),(1413,61147003124512628533347499552801423432),(1414,1769543),(1415,1630361895557636173),(1416,198465338834984),(1417,1040450275407184076),(1418,76171255404840551293894712),(1419,309520072249205632218914324512),(1420,114852565094406983399596124),(1421,120409073909919),(1422,1058466873409224843),(1423,1058466873409495179),(1424,1117027414004367539),(1425,9335038906177552965786),(1426,9298276040561604878514),(1427,986391685037965469),(1428,73450951463264434129682638),(1429,73146911988722182323912850),(1430,8929066404872709161106),(1431,14497161351),(1432,846779546028187787),(1433,1058449279075721355),(1434,7748434238013682426003),(1435,16309248089),(1436,13577366650333038387277),(1437,13577366650333038239821),(1438,355810211233259542),(1440,1094477526137757862),(1441,121510733349021),(1442,309517654397566396361548759069),(1443,5030631863957386563715866889134251),(1444,1089973376687325330),(1445,67707520536664406315245599),(1446,1085496717980852429),(1447,16711885004),(1448,71032730754029767500349595),(1449,8929070911221921120426),(1450,17531343052985563827470346),(1451,4280162592940142247998),(1452,911193692718559914615343013959),(1453,102816619479187),(1454,7969817691493806317713),(1455,842273747645841542),(1456,240187873930720264126225162266),(1457,10738720795),(1458,9335147005211651268781),(1459,1094498968963309715),(1460,2039932),(1461,130306826453197),(1462,986403230916870298),(1463,1094478076094898330),(1464,1121529911972421813),(1465,127558852821199),(1466,1058466323519676623),(1467,9335110971468507898056),(1468,8670987639222433071242),(1469,14497210503),(1470,113809252556934),(1471,8966135536155247419546),(1472,279807093454717274161278091281),(1473,986399382491603098),(1474,15503917263),(1475,129207784562827),(1476,76473708738656327737770163),(1477,14020088512500852293692),(1478,7261360160768925166130698052501575),(1479,1622099),(1480,8265136760399987286172),(1481,6752310038238331609151),(1482,36272091640008665385730100),(1483,121510599155912),(1484,9298212923638247186507),(1485,7707625170669437038695704552898632),(1486,16309223571),(1487,1094495119531794579),(1488,1058460275534569670),(1489,128657491878089),(1490,1094477525197996179),(1491,1094495670428213395),(1492,1089990971155439762),(1493,127007485812883),(1494,500916249596007452945182734355896176640080),(1495,9150666051479267909830),(1496,12215263399),(1497,13577348635934461657136),(1498,8965964399367460831366),(1499,232760536037143348928926007322),(1500,309520072249178594676352221213),(1501,4169401058206027431968),(1502,1117024664621359281),(1503,104575551798932480008347677),(1504,846779546028163211),(1505,716158662817693830),(1506,1058448728715903115),(1507,15101116569),(1508,623994626214584615929455706284),(1509,120410416038035),(1510,945809253431107616),(1511,1058448728716075162),(1512,1094503917571096746),(1513,14020088505352482938909),(1514,103916399558813),(1515,1842004685268148230),(1516,1824007878944710662),(1517,123709890822301),(1518,986403780672577695),(1519,102816485294234),(1520,13651153631026661310546),(1521,1139531114798727325),(1522,842274297670090886),(1523,127006881423459),(1524,6936818045460759527558),(1525,1058449279075868826),(1526,1094503917571219669),(1527,13872514559911175979096),(1528,120960977551507),(1529,1044962122311000233),(1530,240188780772735502628699062304),(1531,299615645646399760565159534609),(1532,136901614297260),(1533,1094478076094660755),(1534,8117414157133615882380),(1535,12765583798204147130397),(1536,1121529913046163637),(1537,1769607),(1538,1040428282691272873),(1539,103366643761299),(1540,10551947471814962438173),(1541,136902486712486),(1542,1139531116342476954),(1543,127008291569818),(1544,1896072624640639014),(1545,8080651300866537078923),(1546,1085481323207401670),(1547,1121523865061097589),(1548,16309248154),(1549,1135011021960085660),(1550,1135011021960126620),(1551,133055537889415),(1552,136901480038553),(1553,1094498964667973766),(1554,14020088509751536091181),(1555,1035948324644085894),(1556,133605831172274),(1557,8929066404873044705419),(1558,127005942538415),(1559,8486326528306117238918),(1560,8965919346878512832659),(1561,14295883911),(1562,1630427866859126826),(1563,1135039063399309484),(1564,127008761307302),(1565,7969898772779773403284),(1566,127007821758663),(1567,1666447868322136114),(1568,73148498426729119146459270),(1569,1878064824006098994),(1570,11437499272096421175334),(1571,76171182131347190535766170),(1572,76171182131347188388020378),(1573,8929260061856581927058),(1574,729159),(1575,15503999111),(1576,13651396827605965365330),(1578,8486511180284925698087),(1579,11585118260682304167978),(1580,30829600828698431366184966),(1581,13577312602188029493265),(1582,9298276039463032750258),(1583,123155906691105),(1584,134156727894235),(1585,102815075917981),(1586,1085496717980573866),(1587,8929061901823173083271),(1588,13208386729564038815782),(1589,113257281757265),(1590,164378196393990),(1591,17531121683048928624328710),(1592,76171182140359338062487722),(1593,11745247377),(1594,123709286916241),(1595,846779545692659851),(1596,950362337122140307),(1597,1058449279075877039),(1598,213862662881379),(1599,8892118868581959295122),(1600,842272098110234792),(1601,76171477315281164759933111),(1602,9298276030114432434290),(1603,87971601817747),(1604,100616522227758),(1605,986386185264988307),(1606,1094503917571063974),(1607,102815075917958),(1608,1094501167113855110),(1609,824250002012627091),(1610,1094503917638443174),(1611,101716571013289),(1612,2072688),(1613,842274846889312426),(1614,1139531116342124698),(1615,1121484828371517584),(1616,842273747377537171),(1617,1085466478122492072),(1618,100617260753031),(1619,10671505553),(1620,132503232192687),(1621,1085496717980590253),(1622,1058466873409249419),(1623,129758144512139),(1624,13577348635934797389872),(1625,7969898751338826858641),(1626,481935193277063230),(1627,12765628834750780792858),(1628,990912328639144093),(1629,599232500292505204447992463560),(1630,131957033476281),(1631,13355929156955920621615),(1632,9298140884736309698590),(1633,1121523315976298665),(1634,8892393620047616409769),(1635,9298276039463032774834),(1636,136904835522726),(1637,981901830581215370),(1638,8671010170416454492330),(1639,133605830836371),(1640,34760565381074805980643366),(1641,14496784531),(1642,96768768655499),(1643,941344690761965702),(1644,1058460825156141226),(1645,123709890978009),(1646,11179163809515064459296),(1647,9298086833846011830353),(1648,76169927396920719559073873),(1649,100617260621887),(1650,1974368),(1651,1035946675377078406),(1652,133602945056915),(1653,1094475326510383263),(1654,13356577678601401155626),(1655,792729752087707787),(1656,14698045529),(1657,8707921672960638042284),(1658,9298212923639857995875),(1659,8265069165717538734161),(1660,113811198722182),(1661,114852565094406981922807837),(1662,133606435201243),(1663,1062942976655351883),(1664,8634098664021563957402),(1665,8929260079450311245958),(1666,13355924648408021327914),(1667,1058442681200779430),(1668,119857237205085),(1669,123709890961565),(1670,842273747646120104),(1671,9150404784419448447030),(1672,1013430327245922507),(1673,13872496542763753201720),(1674,1058466323049701515),(1675,6899906535768945041562),(1676,842274297670369415),(1677,111225787599529898527817745),(1678,139100906021032),(1679,127558852329607),(1680,1053969871388590215),(1681,12349530247),(1682,102816283967627),(1683,9297595912347154104352),(1684,101167351988383),(1685,9298240006267967250602),(1686,120410617364555),(1687,1040432681274720431),(1688,1040434330609311916),(1689,4929066278123741773621262914387994),(1690,8080516174183870578843),(1691,11437499272096421175318),(1692,1139513522210095258),(1693,409871001766641726),(1694,86871619936289),(1695,846779546028318867),(1696,8486430115490425069607),(1697,8265123242997524987979),(1698,1562812299193499698),(1699,133605360918667),(1700,711654509138894875),(1701,126034464712438064106168349),(1702,133605361328329),(1703,28454928443),(1704,9298253512116429856951),(1705,1135043461982658745),(1706,16309248135),(1707,1085496717511073962),(1708,41875225666782005104206695762565955729),(1709,10603716655),(1710,102816485187731),(1711,91282533493058972573630511),(1712,109412398870107956040917039),(1713,1099011913835569335),(1714,14496981139),(1715,309519165923775795572653817873),(1716,6936696433977169379421),(1717,1837537373954220104),(1718,73148498426729119146401926),(1719,9298276039463032807607),(1720,1085494518957334697),(1721,87421711753363),(1722,15089702393262884872232),(1723,1842038771873669164),(1724,102816284008587),(1725,123707608785053),(1726,11745189966),(1728,1914089222441812010),(1729,106390084321065885076029457),(1730,1058466873409659027),(1731,133603213631623),(1732,1751932692720738310),(1733,37783101309056862575353898),(1734,1139539912234213546),(1735,1085496716705767594),(1736,29319919527915215470723089),(1737,63145347823023719496319548222385512474),(1738,1751930493697449994),(1739,9334894775043940892811),(1740,29319919523412165397839901),(1741,11437526291494759424041),(1742,309513421755069538678564274207),(1743,842258351462817825),(1744,3911169165217732329512),(1745,8195009592078595304595239553302568),(1746,104576031414278396255363103),(1747,1062978718233125037),(1748,129206173704365),(1749,13651108587333000773682),(1750,1053967119656804519),(1752,83572548182049),(1753,851280947035127974),(1754,103916131229862),(1755,27716730939),(1756,101167352111273),(1757,9298140851200600817696),(1758,127558852329543),(1759,9298001285247925452954),(1760,76171182131347190535807123),(1761,711620422332055574),(1762,76171071234684124352708762),(1763,127008828440743),(1764,1099011915513651410),(1765,73148498570839907296698502),(1766,1117024664487215311),(1767,8855419025868774957083),(1768,264946977058585755172139687965),(1769,806196014372839450),(1770,15827716276895894200349),(1771,76472675437228434505547921),(1772,981871590655615111),(1773,86871888371745),(1774,981886983952621703),(1775,66498483964537087903039633),(1776,66196547657538609962229900),(1777,6789217058629136621704),(1778,133602945179801),(1779,842259452384067718),(1780,4243174508307478405146),(1781,8634098644228005576842),(1782,9298212975316300472413),(1783,103912170799132),(1784,37783396492990838947332158),(1785,8929260079448230813830),(1787,7969898772781384073369),(1788,98967926169768),(1789,108203104088588605979025455),(1790,931005871798913197877985361976),(1791,83569393541151),(1792,9298240005716868702286),(1793,133602945056826),(1794,9298275989428407902297),(1796,9298167940976811344081),(1797,708177870553815886263419666463),(1798,37783101264017017608462398),(1799,9298276039463033053394),(1800,34155733495850322625019936),(1801,9150593986187239162008),(1802,8117553796212875042955),(1803,73148498539327906729353390),(1804,1117015867118993560),(1805,36574175471425635465281592),(1806,34155991750262405615443985),(1807,71032730817082911062605962),(1808,10671570977),(1810,37783212016547850399481918),(1811,940906973449409311594649436220),(1812,102266259734699),(1813,8523179476360577024134),(1814,8634085101539662078048),(1815,87420973490310),(1816,41875712504037242514240564064210632764),(1817,990912327095394387),(1819,79171347030041),(1822,623996742166801316111747072139),(1823,87421711761553),(1824,69519986919886462005698694),(1825,8486344547653704114310),(1826,37783396492990288990027836),(1827,842260551761551505),(1828,343045836853370346192603097219632787628065),(1829,1089987120784138406),(1830,986399382491603083),(1831,114852565058373787260248124),(1833,8486344547653704040582)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2567410,get4 s2567410 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2567410 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20dc45487870649 0x127424c85690c7e 0x20b41a987970e7a 0xdac2f18a890b3a) (w 0x19f40a884970926 0x21dc72581ad102a 0x8be0a8822f116a 0x1f0411781bd0015)) (q (w 0x6fc12b41bd8f76 0x6f4414422f84d6 0xc965e08be8837b 0x2d5c3e884dd1c65) (w 0x1a7a31fca8114aa 0x135c208876b09ba 0x9ec02287a90c02 0x5846718a2500be))) (q (q (w 0x1a7e4cc8e431ca6 0x117c0d586c90015 0x137465c8343067e 0xcbc5dc8b170fa2) (w 0x153c31f869f064a 0x20cc4168151105e 0x1cbc55f8e528c7f 0x20cc30d81bd0c7e)) (q (w 0x1cfc4e782e08c7f 0x17fc5ab876900b6 0x1a7e416882f0a9e 0x112422f800b0e5e) (w 0x1efc249848f06d6 0x186c31f8497093e 0x18fe0de8833106e 0x18fa3b4c36b1481)))) (q (q (q (w 0x247231fc1510cfa 0x2d5c2a7882f0786 0x137426a84d70892 0xd4c416861b14aa) (w 0x1a7a3b5c837102a 0x124c224836b13ae 0x33c43df800b10ee 0x186c3b58497093e)) (q (w 0x1a7e2ad8833106e 0x1a7a3b5c0ad05b9 0x310231fc1bd0c7e 0x19f431f469f8f0a) (w 0xe6c075463f82a2 0x38f400547bb872e 0x6f44ff863e8f83 0x118c3388d62916b))) (q (q (w 0x273e14c87c10652 0x6f431f8b3714a9 0x230a4ffc8b509ba 0x22d44ff81bd139e) (w 0x6f60a8867d0c7e 0x45c3f485251051 0x6f40a88e530242 0x36ec34f88768a4b)) (q (w 0x1e0a292c5251102 0x190419e844b0752 0x2e2c53784c7054a 0x20bc0d587d10c36) (w 0x20b44198829106e 0x1ca44a787271242 0x12bc29a872b111a 0x45c3648c7f054b))))) (q (q (q (q (w 0x6f40778009008e 0xa9219ec1510a4a 0x6fc52a805b1472 0x44c4d582e3095e) (w 0x3bc19e800b0152 0x21dc152c525037a 0x2e4c0ce8828867b 0x1b2463f84af1a1a)) (q (w 0x2ac0058047022e 0x6f407782a5067a 0x14920cec1510a4a 0x13bc58a42a59be6) (w 0x6f4461800b0152 0x21da0cec2a5033a 0x67419ec00b0156 0x2a0cec1bd054a))) (q (q (w 0x1f42152c1270252 0x29541d4c83709e2 0x13be08c88c3095f 0x230c0058115095d) (w 0x13be15284ef095f 0x1e5c39e87670d7d 0xa9427788c3092e 0x16ca0cec1bd033a)) (q (w 0x87442180ab1402 0x6744ea8e530016 0x2a152c1bd0ab6 0x275415284ef824e) (w 0xa960ce855b037a 0x230c6dd45259ada 0x372c292463f854a 0xcf431f45258012)))) (q (q (q (w 0x12ba19ec1bd0a4a 0x2a257c55b13aa 0x12bc24b852592ce 0x674152833d13aa) (w 0x54433e855b037a 0x235c36381bc833b 0xa962ac819d037a 0x26cc1a885d111b5)) (q (w 0x124023811712be 0x390c14c867d0016 0x21dc3068940867b 0x17244148d2713aa) (w 0x2c02480470b62 0xa940a8833d1102 0x6f461781bd033a 0x16c41fe83c4867b))) (q (q (w 0x99c2e682150bee 0xd941b381ab0b32 0x184c15e86dd037e 0x2a405582dd05c6) (w 0xcf433e80410016 0x6741528151037a 0x12be23e848e867b 0x184c16e862b13f9)) (q (w 0x10400580a90156 0x674152833d0cfa 0x26620cec151037a 0x32dc3f541bd9c42) (w 0x18c68142a58fe6 0x38842958c5f0016 0x20a47228836867b 0x5c46ac832f1066)))))) (q (q (q (q (q (w 0x18ae6ed852b18be 0xcf405889a90cfa 0x6f47108d3d1bb6 0x2a19ec19d02a2) (w 0xcf431fc041185e 0x390c4888e48867b 0x27f235fcddb0532 0x138c262844900c6)) (q (w 0x20a43f481070e36 0x2c53f8989102a 0x38842958c5f02a2 0xa6c618472b833a) (w 0x34f46ed86bf0e56 0xcf40ce81bd1c42 0x1b1c71041bd8c7e 0x2e0a19ec1711306))) (q (q (w 0x12c444a863f8772 0x6ac10b8d168d7f 0x250414586bf16ba 0x34f42958c5f0016) (w 0x1afe19e8ddb02e2 0x2502363cc9d106d 0x317c00586bf13b2 0x67429581bd067a)) (q (w 0x22240ea82e08d7f 0x19f441b8a5305ca 0x14ac62f883319e2 0xcf46ed8d3d1332) (w 0x5440ce81bd0d7e 0xf0c2ac8aa683ab 0x117426a84db0a0e 0x34f40b8804f1bc2)))) (q (q (q (w 0x1afe6ed852b18be 0x2c231829b1669 0x376c69e81d50d7e 0x247c0ce81bd067a) (w 0x6740de833d1bb6 0x7562a78d04837b 0x317a35fca430a25 0x26aa395c52b00c2)) (q (w 0x153c6f8488d80b6 0x2234419882f106e 0xa5c29880af0892 0x2c058882d157e) (w 0x1902298cddb1a7a 0x11241e988770f06 0x13143ca8333066e 0x138c30d878914d6))) (q (q (w 0x20cc315883708ce 0x1fa44148815020e 0x29fc4c488a90eee 0x5c44f343d39186) (w 0x34f4005852b18be 0x2c41e98e211bb6 0x14c46ed8d3d0016 0x6f4710882d0e56)) (q (w 0x16642fb43d3833a 0x55c289836307c6 0x35641a680530486 0xb7422d81bf05e6) (w 0x2b5c14d80af05c6 0x2c05883d30cfa 0x317c6ed826d0e56 0x5c42958e211a7a))))) (q (q (q (q (w 0xf4e0a881bd033a 0x116e3e881830f51 0x104005810b00d6 0x1cae677800a8c57) (w 0x1e0a446c06f13f9 0x188c2998a6b079e 0x270c39389890c4a 0x138c4548a7f1182)) (q (w 0x1cac055888c8c4b 0xf4c3158c5f04da 0x5440de819d0a56 0x18456b853087a7) (w 0xf4c19e852b18be 0x14c60a8819d037a 0x20bc0138cab0355 0x1804172854f1112))) (q (q (w 0x1b1c13d861b14a6 0x117c05880af051a 0x33c441987970ece 0x18400588c30ab6) (w 0x34f42958c5f1bb6 0x20b42988151037a 0x14c60ce83d3067a 0x14c4231829b015d)) (q (w 0x6f4030800b0162 0x376c2958c5f1a7a 0x247c0ce83d3067a 0x6741e9833d1bb6) (w 0x2ab20dec835033b 0x1c5a4433d8086 0xef45b68a4687a7 0xb7c69882a28a63)))) (q (q (q (w 0x166c65e81a7034a 0x30cc2328a308c57 0x1c60f46c7800e 0x223610d832c8e57) (w 0x134245ac29b199d 0x35944a043b98772 0xefc02084d6939f 0x279e22f89e093b3)) (q (w 0x29b21dcc3b914b9 0x4844b149ff8486 0xf0c2684a018532 0x329c7154a6b94ba) (w 0x2a7e22487569513 0x2b3256bcbcf0ff9 0x1b4e5218aa70da6 0x297258ac34f0659))) (q (q (w 0xf1a22cc36708b2 0x48c58e4a5d88be 0x2c7661e88748247 0x2f259acc030015) (w 0x9142d84b37814e 0x3b415d80be967f 0xf942d640bf81ce 0x27c64f888029727)) (q (w 0x21b44238cb710a5 0x2f06713884c9773 0x253c4c48bb9098a 0x16dc5594bb983b2) (w 0x20a44178827106e 0x2ace0ec88310fa2 0x1fb43f58a590fe5 0x76408384c497d3))))))) (q (q (q (q (q (q (w 0x124c6018384983f 0x11062208e08985f 0x1efc415849f1385 0x30c60ec89f1106a) (w 0x1f443df81730fd1 0x3f419c8bb682e7 0x27ba5dbc3ab03b2 0x1e1c2d28cb7061e)) (q (w 0x1e6c454874d0e3e 0x7642db83531a9e 0x213c6d287f49867 0xeac52f8cb69883) (w 0x34ca52fc7491242 0x314e0ec83531ba6 0x31fe1b183650a25 0x7642088ac90a6d))) (q (q (w 0x2a960ec8aa49593 0x2a942088e3f0f51 0x262438684c501de 0x123c2248a7f0f36) (w 0x137441488271056 0x764342851706a6 0x20ac6c887a8999f 0x942677c1d9104e)) (q (w 0x33c60ec81b70dae 0x2ca42ab83e90d7d 0x1fa44518c1e8d7f 0xd4c26e848f0892) (w 0x333e41481d9199e 0x29fc4c48cb7105d 0x30ca693c1d906a6 0x20c44178c338756)))) (q (q (q (w 0x34ce26e8ccf104e 0x209a351c1d90d45 0x27cc6174d279a4e 0x5bc60189309a9f) (w 0x20a2498cd4f031a 0xdac1fa4d339a66 0x11243c3848b130a 0x1a8e20786a313de)) (q (w 0x353e19c80fd18a5 0x1f426accccf1061 0x6ca6b6c4dd1a9e 0x2b544a88c7d98fa) (w 0x200c4168bdb070e 0x16d42e086231652 0x17e426e86630cc2 0x1cf453f894f0b3a))) (q (q (w 0x188e0ec83530f2e 0x76457e8af3159d 0x27c46fb8a408cc3 0x31f434b4ad585ca) (w 0x190c23886fd12a2 0x15f459d8ad51c36 0x2f6c1c38661105a 0x188c19983371006)) (q (w 0x209c2ce85f909ba 0x1d5453f89891a66 0x1e5c39e88a90eee 0x14246ac8353199e) (w 0x7646b6818d0a16 0x188c2ba89308c47 0x333c1848b9d031a 0x41c3f445759ada))))) (q (q (q (q (w 0x2a4a498cc530c47 0x122c553836b0a9a 0x198460f882d0892 0x142428585750fd2) (w 0x34cc26e8d591ada 0x1e5c39e8a7f1312 0x20d40ec8353199e 0x20ac2078aa48aeb)) (q (w 0x1e6c3868831104e 0x1112330c1d906a6 0x15d43304ad58e52 0x1ea22bac829199e) (w 0x20c441586619b06 0x245c0b781710316 0x112426280ef0f36 0xd4c53f8989091e))) (q (q (w 0x1a0c28b84dd03b2 0x1fa22bacccf0aea 0x123c26e8449183e 0xd4c53f89890aea) (w 0xe442c5457583b2 0x28242998adb03ca 0x297c20787270eaa 0x20c4417882b0b6e)) (q (w 0x7641998337104e 0x2b6c1b58be68667 0x1d2434e83f50b42 0x103c3c3878f130a) (w 0x162e1d589ef0b6e 0x1e3e4f7892f196d 0x22860bd80c71141 0x20a2497cae90fe9)))) (q (q (q (w 0x2efa2bac8370aea 0x14f42ba48a39146 0x5bc0778d2694bf 0x188c6934ae98312) (w 0x145c26e862395d2 0x31fc23e84b90d7e 0x2ba6414857514be 0x20c2579ce2d10b1)) (q (w 0xccc415882f0b16 0x18f434088271052 0x13742af86bf15d2 0x188c414433394be) (w 0xb8c4db458b8972 0x5c00e8e2901ca 0x27e4005860d00ee 0x16c40b78043028e))) (q (q (w 0xc240c48d730b5a 0x15aa311c47d0972 0xb741f98803058e 0x1cf413d81df0a66) (w 0x22bc1728989122e 0x189453f879b0f2e 0x20ac3f4882d020e 0x7641a98931066e)) (q (w 0x16b42d8854d03fa 0x13744138623106a 0x20a41ee83e9092e 0x31fc28b84dd0b16) (w 0x297c2ba847d0a26 0x2bac41841df8666 0xd4c26e8681058f 0x77c413882b092e)))))) (q (q (q (q (q (w 0x1d720efc57514be 0x103c42743338b6e 0x5ec3fa43f39072 0x76452a8aeb0f92) (w 0x15d6620886882f7 0x20da2c5c3ab0e2d 0xdec52041df83be 0x21ac53d87c68c47)) (q (w 0x1e6c52c891710ae 0x2964417462583b2 0x26de26e88291263 0x1f4a52fc67d03bd) (w 0x29ee41d883917fe 0x11241a989b7104d 0x376c41549b7891e 0x2cee05880e695d3))) (q (q (w 0x20aa5f3c66b1651 0x18cc28a4c1f8a1a 0x2ca6594855707d2 0x2e42620c67f1091) (w 0x103c64c4b9186c6 0x300c0a84c53904e 0x1fd263ec1d90cfa 0x1f5a667c7eb081e)) (q (w 0x19fc0ec83531146 0x77c26e848f0892 0x77c62081df183e 0x29d42e385ec9147) (w 0x103c575857d0932 0x1f843ee87d90a42 0x1d5438f8bbf14f6 0xd4c454879b0e4e)))) (q (q (q (w 0xf3441481d90a56 0x123c22484770a2a 0x196426e867d17ce 0x14ac0ef89b70b3a) (w 0x1da461845c79146 0x20d4418857d1526 0x19ac557854d105a 0xd4c63e87970e7a)) (q (w 0x19f45f385110a56 0x77c4db88a30b8e 0x36c441545c783b2 0x77c33d85c68ed3) (w 0x20ac163882683bf 0x297c24b835309ba 0x29620efc1df0a7a 0xa6459242c79102))) (q (q (w 0x352c53f45c78ebe 0x209c41787d10fd2 0x1a1428b47e183b2 0x1fe425b8e0a9103) (w 0x12de42387e310da 0x1f443f480f70f1d 0x12dc4138831105e 0x1f4c52c87da896f)) (q (w 0x29fc4c484c501ee 0x1e3e0ec889317d2 0x1f823edcafb191d 0x12da3f0c4dd0f1a) (w 0x257c1978d791332 0x2e7457d82990016 0x220440a87db0fc2 0x14f42a184dd03be))))) (q (q (q (q (w 0x2d8c26244b78a2e 0x7643c68a7f1312 0x1f6c6418d288fb7 0x35bc3f047db8ab2) (w 0x156424784490fb6 0x13740ef8815096e 0x12de28b853d0a86 0x1f440bf8ca70f51)) (q (w 0x12dc0b9895b0f7e 0x77c40a85170a86 0x5bc601896e896f 0x145a3edc4ad0322) (w 0x15bc66348818a86 0x1f8414c82e30926 0x1f8628b87db095a 0x11243c78c83133d))) (q (q (w 0x22043f08559091e 0x205425b87db095a 0x12de26e851703be 0x29644f186191161) (w 0x1e3e1d58a7f1c4a 0x282a3edc1df1029 0x288c46247e188ee 0x88459a4881938a)) (q (w 0x1b5c12648a38b62 0x123c23088a28daf 0x146c1f483dd0fb6 0x14f425b85170fc2) (w 0x1e3a25bc8290a2e 0x2a843f5451b83b2 0x104c48c478f8fa6 0x20bc41887a90756)))) (q (q (q (w 0x1e923f0c1d907da 0x200a3d8c7b1036e 0x228e6ad882d19e2 0x12de28b8683096d) (w 0x206c28bc3ab1591 0x22c640b881f0f4e 0x2bec45888d10655 0x1a0425c48d1973a)) (q (w 0x20a24dbcc7f08fa 0x6240c589b711a2 0x53c0b881df09ba 0x234625b86850286) (w 0x1f9c3d388b31035 0xa4c64047a7902e 0x22ce57d88ee8fcf 0x1e9a505cb310652))) (q (q (w 0x282e0b88a0b1186 0x208a511cb311769 0x65457d8a231186 0x5c40ef84dd1416) (w 0x12dc3428143029e 0x263c0d5482391a2 0x288c10882930706 0x2064461c32b0652)) (q (w 0x50c0a781df1046 0x1b5a411c4b70d02 0x1b5e0ec87fd04b2 0x85c5308cc50355) (w 0x7f414986d71166 0x1104458832b0652 0x53c0b881df09ba 0x266425b86850286)))))))) (q (q (q (q (q (q (q (w 0x1124312444191a2 0x11040ca848f104e 0x1a14340817109ba 0x208c4688999096e) (w 0x230c3d344419052 0x50c0a7817103be 0x3846168893032a 0x110425b8685136e)) (q (w 0x2954424462591a2 0x137461688930c4a 0x38424b88d102e2 0x7642208685136e) (w 0x266426e8cee8c4b 0x11044db81950c4a 0x234425b868502e2 0x18960638b3c8883))) (q (q (w 0x2b243db81950f96 0xeac40988c30ffe 0x21b43fc885f16de 0x11044238853104a) (w 0x53c0a1868511a2 0x12dc0ef84dd02e2 0x11064498cee8287 0x1b5e19587e70651)) (q (w 0x1f6c63184dd0881 0x110625b86850286 0x1f6c22082991295 0xc7455d800a8883) (w 0x6ac0e18c0519aa 0x288c1a1833f0ce2 0x9b403386811256 0x12dc3ed84410f4f)))) (q (q (q (w 0x11043d38c5e8883 0x1a140a187db18c6 0x145c3d44143896e 0x892220c827105e) (w 0x2b2a3d3c04f00a6 0x76424784930892 0x27123f3c4970f6f 0x11c6f347ff83a2)) (q (w 0xfea023c8df16de 0x2964385844915ca 0x25d441783ab0f32 0x7640a1882709ba) (w 0x52c4b1879c9047 0x208c14c87ff008e 0x77c25b8143102a 0x1dc51141439052))) (q (q (w 0x208e0878c63029e 0x209c458c8931261 0x137440a88231ade 0x2a9c22484b703be) (w 0x22ce0a185591486 0xb1e40b82c7103d 0x171c4ba8931104d 0x2a9c22488b3058e)) (q (w 0x156452181df09ba 0xa6454e41438286 0x50e3408142858f 0x20a22e3c10f1259) (w 0x28ac5ed41438286 0x379c511453d8a7a 0x146c41848179662 0x207e41b882f0a37))))) (q (q (q (q (w 0x12dc0a1853d0d0d 0x230e20788689167 0x21642c589bf13dd 0x6aa468c85f10ae) (w 0x84432885950586 0xc9c1c188ed028e 0x181c30688170652 0x1654690800a828f)) (q (w 0xcb40d5821b14a2 0x51c0a5833f0686 0x123c0a3c4610c1a 0xe0c47642c3902a) (w 0x9a42ea8bcc8ca3 0x6ac4688c051a7a 0xcbc1a1831d00e2 0x209c32888170016))) (q (q (w 0x19243278613053a 0x2dc42a682c30966 0x13743418815028e 0xb0e0e187aa828f) (w 0x1eae1c181cf0af1 0x205c1a18cc30355 0x20540a38c010f56 0x12dc459814303be)) (q (w 0x1d24682882e828f 0x5c441585350e4e 0x45c195848503fa 0x76424b854d0016) (w 0x258c0898bfa92c7 0xfe41d588c292c7 0x209a461c1d907f6 0x2dc434184dd12c6)))) (q (q (q (w 0x2b0c5a783eb0966 0x12dc4598815091e 0x22843e3496383be 0xca23e3c80d10d2) (w 0x2bcc42f48a19256 0x26dc69e8534936f 0x1c9c41783ab0b42 0x131438e89210e9a)) (q (w 0xca40ec80ef021e 0x2bec24b84b3104e 0x258c224860d1142 0x22cc341854d102a) (w 0x13740ef8143096e 0x32dc3e382a48e3b 0x20bc3518830854b 0x153446886a3906e))) (q (q (w 0xb6a3e3c4dd104e 0xb6e14c8bf9038e 0x2c02f85d50f21 0x230a2eac1d912b6) (w 0x1c9c4c2849506d6 0x20ba3c8c1d90a6a 0x11245fa88a18756 0x7642ea8d3d0f22)) (q (w 0x125c259882711a2 0x25d40a7832f0f8e 0xd0c19f81ab05b6 0x1a0c2a688150e3a) (w 0x13740ef8143096e 0x15da16dc1471166 0x165416d83830392 0x1c7419f83430356)))))) (q (q (q (q (q (w 0x12dc45981df102a 0xeac67b89188393 0xb6e0ec885710b2 0x62c19581fd0fc1) (w 0x17563fe810f02de 0x123c30585730cad 0x23bc10b81ab0b2a 0x300449583290656)) (q (w 0x20aa2b9cafb102a 0x209c2b9832f0d46 0x1f222b9c4dd0d06 0x76440787f511fe) (w 0x1a8e0bd882a8c17 0x11c24b8975104e 0x25d441385d50966 0x248c15245d5808e))) (q (q (w 0x43c4158d3d0a6a 0x76424b882701de 0xb6c66e824c854b 0x62c19583ed03fa) (w 0x121435181d902e2 0x25d43fe8827054a 0x13742ea80070ffe 0x125c60083eb0d06)) (q (w 0x27bc41742a58966 0x1aec4a788370c16 0x34f429a87310e52 0x125c4ba816f1056) (w 0x53c16381d90966 0x15cc152832f0296 0x7245218513102a 0x13744598683028e)))) (q (q (q (w 0x20a40a184b703be 0x5f60be8ac8828f 0x209c6bd8893103d 0x156440a84dd1ade) (w 0x77c25b8143028e 0x7240a186868393 0x2bdc1fd41c99052 0xa960ec83ab14b2)) (q (w 0x146a16dc6830391 0x5ec42b43eb9126 0x21c4575885e82f7 0x125c259817b07d6) (w 0x1124458417b9126 0x209c411817b091e 0x7240ef881505b6 0x50e26e84b70286))) (q (q (w 0x123c0bdc4491261 0x19240bd860e85b7 0x50c4ba855905b6 0x51c0e484dd104e) (w 0x52c4b2832c8287 0x220414c8ca5008e 0x50c1638559116a 0x77c25b81c9102a)) (q (w 0x50e41481470ab2 0x210a0a3c477095d 0x2cc4193848f0c1a 0x1834247417b843a) (w 0x5ec0a58c49065a 0x12dc28586850952 0x25ea0bdc143043a 0x144a0e4c3e907ba))))) (q (q (q (q (w 0x5ec0e481df828e 0x28aa0bdc7db0286 0xb1e2ab86d31a16 0x2b3462481170789) (w 0x7f40db85670a9a 0x228c4168803132e 0x1e5c39e854318c6 0x1a14163850b0fb6)) (q (w 0x25d43fe84b70286 0x1f02163c1d902f6 0x2f6c5ce8b2f1256 0x12dc16386df1a16) (w 0x2cd2163c7db0286 0x228a16dc48f08c2 0x51c16d84b90b8e 0xf742d881fd0442))) (q (q (w 0x12dc0a3851307d2 0x5ec3fe8c7f0fb6 0xfae0a182c70d7e 0x12e40e28de50355) (w 0x8847298881138a 0xfa41ee85d30b62 0x1afc63f81470a26 0x120c6b144858286)) (q (w 0x12141f5448388ee 0x5ee3ed817b058e 0x2bac41542c78d06 0x125c4ba84dd1062) (w 0xb6e11082da87d7 0x16c416d83eb104d 0x5ec3ed81c90d02 0x51c28983dd07d2)))) (q (q (q (w 0x236a16dc2c70286 0xf743ed85d317f2 0xb1c0bd81470a26 0x19fc0a1c2db0286) (w 0xb1e4488a2a82f7 0xa963cc870b0549 0xb6e3e88dd1105d 0x137452c84491441)) (q (w 0x121633e814287d7 0x2964224887715d5 0x20a4417882b1062 0x12140bd882709ba) (w 0x19bc4728086890b 0x1f6c0a184851126 0x50c33f8b28890b 0xfb420986da895f))) (q (q (w 0x30ba25bc8310f52 0x1d0448b8533092e 0x6dc2be840f0ace 0x20d4401882b1062) (w 0x1ff42a68827105a 0x14541ee81c90b5a 0x137433e866b028e 0x121425787db0286)) (q (w 0x12160ec817b1722 0x112452a84971625 0x764413882f14b2 0x20ba163c829058e) (w 0x25ea1f5c82707d6 0x1444598866b078a 0x153412344af868e 0x20c455784450afa))))))) (q (q (q (q (q (q (w 0x1ff40db867d0cd6 0xb1c41683eb095e 0x1f6c287851109ba 0x200c41a88271052) (w 0x1214577850d1056 0x76415242478286 0xa94599882e854b 0x188c0148b3b0016)) (q (w 0x318c62f8d3d0962 0x20ac577824702e2 0x144426e8829104e 0x121428687db068e) (w 0x1dc40b42478286 0xd1c12389751126 0x91e3ed8143090a 0x91a152c1d914ad))) (q (q (w 0x130a123c1430cf6 0xb1e0ec83ab0e66 0x156423087ff0015 0x199c4af875f1ac6) (w 0x50c3ed82990cde 0x12e444043eb848e 0x12be17b81aa890b 0x7242428de505ba)) (q (w 0x5ec5c88b290a2a 0x50c5b284830532 0x5ee12387db07d6 0x5ec1a38d87008d) (w 0x19ec0a182470fb6 0x51c65d41438286 0x21120a3c143091e 0x1ba43a9417b8d36)))) (q (q (q (w 0x7640b241c999f6 0x5a60ec816882cb 0x14d2123c1d90a71 0x7640b343eb83b2) (w 0x5ae0ec816a82cf 0x1312241c1d9098d 0x764261448583b2 0x13160ec85368987)) (q (w 0xfda263c1d90991 0x7641fc43f783b2 0xfee0ec83fa87f3 0x2952264c1d9114d) (w 0x76428c450d83b2 0x14460ec8a528a1f 0x22a2289c1d91135 0x764460451583b2))) (q (q (w 0x146e0ec86788a33 0x29fa299c1d90f2d 0x7643cd453583b2 0x14e60ec87988a6f) (w 0x2b122b9c1d9115d 0x7642fd45d583b2 0x182e0ec8b068bf7 0x36da333c1d91689)) (q (w 0x7645c0466b83b2 0x1a6e0ec88b68cf3 0x2efa1aac1d906a9 0x76456c46a383b2) (w 0x1b4e0ec8cd08d7f 0x226236fc1d916ad 0x7645fb46e983b2 0x1cce0ec89608e3b))))) (q (q (q (q (w 0x24623a0c1d91155 0x7643ca475f83b2 0x1e260ec87888f23 0x1baa396c1d90e59) (w 0x7646b346eb83b2 0x1e5e0ec8d8a8f2b 0x27a23ccc1d91b25 0x7644da479b83b2)) (q (w 0x1f1e0ec89ec8f83 0x36623e4c1d91b39 0x76412547db83b2 0x1f860ec89448497) (w 0x1e2a3ffc1d91b85 0x7643cf478b83b2 0x34e0ec80d28f3f 0x11ca40fc1d91bd1))) (q (q (w 0x76447e447383b2 0x22060ec8e1a9047 0x387244cc1d91c49 0x764718489b83b2) (w 0x22960ec88a49147 0x270a428c1d910a1 0x76454048a783b2 0x6760ec819c9153)) (q (w 0x2c5a0bbc1d902ed 0x7640a848ab83b2 0x22be0ec8e1082a3 0x6f2458c1d914f9) (w 0x375429b41bd83b2 0x22ce38f853683b3 0x1f4245bca15028d 0xeac36a48c1831a)))) (q (q (q (w 0x75e00e81d68dab 0x95a351c9250d45 0xecc49a48d19236 0x23fe5a78b8491fb) (w 0x131248cc935084e 0x13c0ab491b913e 0xeac103875e9247 0x24966de83f88ebf)) (q (w 0x7c454b89710ab9 0x30b41718a391a1a 0xf642f54931839a 0x10543938755098a) (w 0x1462eb8050928b 0x175e20384e10989 0xb7424782b70c71 0x27ba15bc6570cf6))) (q (q (w 0x3d40b3463989ba 0x258608d8d1692bf 0x91a4b1c1f11b71 0x103c4bdc6b30e4e) (w 0x27c37a49b582d2 0x117c53449bf88d6 0x27a64c384c49387 0x1e16003878513f9)) (q (w 0x38fa4f6c121146d 0x15444a4a0b821e 0x39c43d80949447 0x290e2bd8576946f) (w 0x5ac528c6bb0a35 0xe7e1cf80e694a7 0x14d2090c1211789 0x12b42a54a55929e)))))) (q (q (q (q (q (w 0x914121815e94af 0x37404a42458bc2 0x2c822f0c05502ae 0x15ca52fc6750cf6) (w 0x261c1fc4a61840e 0x291a4c3c40f048e 0x135a1cbc39d072e 0x1dd44a04a7b824a)) (q (w 0x123c055832c8eeb 0x26ac17a8c81052e 0xd4c40a81cb0016 0x29f64498999037e) (w 0xae424780ab0651 0x6fc24b8a7d060e 0x2c4d5805b052e 0x205444989990396))) (q (q (w 0xd4c3bc4a7f86a6 0x1de4640832c8ef3 0x2c4d58297037e 0x205444989990396) (w 0x153c3ad477986a6 0x1c9c2e98885105e 0x13945b083eb074a 0x12ac6b1882b1066)) (q (w 0x28e453e864d169e 0x29fc0e6882d035a 0x1f44093882901de 0x26ac02d811302e6) (w 0x1de40558353102a 0x266444981cb0016 0xdac4cb88b88eb7 0x73441681ad092a)))) (q (q (q (w 0x1de405582e514fe 0x1d6c0d582f5106a 0x72c00589ab037e 0xd4c40a88931332) (w 0x1de40ce882a8ef3 0x1d6c0d582f5106a 0xd4c40a800b1356 0x26640df81cd0396)) (q (w 0x1ec67c475b9126 0x22160bc87be8ef3 0x22e64498db91331 0x27ea53ecc1d19a9) (w 0x2b842634a7f8892 0x153c1d58a7f0c0a 0x12441485b3105e 0x20b41f880ef0252))) (q (q (w 0xb7413d8c2d0ab6 0xd4c40a821b1066 0x2ad2540c8931332 0xfc43f48a7f1a8a) (w 0x2664616882d0a9e 0x1a0441a4a9d9126 0x27bc5c58831156b 0xcbc41b84d709ba)) (q (w 0x343412188f9105e 0x20cc16e8005064a 0x205445c88931b2e 0x1e1c022899906a6) (w 0x29fc3024abb8f26 0x153c54e88291576 0x1f4412188f9105e 0x365c68b8325106e))))) (q (q (q (q (w 0x20b400283f11502 0xb74686827b185a 0x224c4cc821b1066 0x236c1a988151172) (w 0x22e64498353102a 0x205447cc1cb17c9 0x22e4449899906a6 0x18e245cc89305c2)) (q (w 0x22e46be4639865e 0x23e417048b99332 0x26641a988151172 0x1d6c17148b99126) (w 0x7c4ca475b9126 0x20c247cc9311992 0x19142be861b0e36 0x191645c82e50c8e))) (q (q (w 0x22e253fc61b106d 0x36ac4174a818ca6 0x7c43bb89710f26 0x2a0441a83070c8a) (w 0x300c57384970892 0x2c41988f9105a 0xa64145829705ae 0xd4c40a875b04f6)) (q (w 0x22e402d88931332 0x13ec27e83508c8b 0x340c26b877b064a 0x2054498819d1056) (w 0x24002889306a6 0x266403a80450082 0x16c51c88350c8a 0xb5c53e405b9172)))) (q (q (q (w 0x1419683251a2e 0x27d402d82f91b2e 0x224c45c89990436 0xd4c40a86450082) (w 0x19162e881aa80b7 0x138c41584e71181 0x282438283f68eb7 0x209c3d483ed0826)) (q (w 0xbe416e48939062 0x23060e685789173 0x16c247cc75b106d 0x114021818d1b8a) (w 0x20544b7800b02de 0x37ba498c05b06a6 0x16c1a9875b09ca 0x8dc15c8a069333))) (q (q (w 0x27144fa8b6f05ba 0xd4c40a8a078532 0x29f60b6805a9413 0x142144c2890f19) (w 0x1edc29f84a90a8e 0x1143fe83ab1126 0x365c41b875b1a62 0xb845048d03038e)) (q (w 0xfc41438d230106 0x58406c89ab144a 0xa244148a7d0326 0x14602d8353102a) (w 0x365c0288931105d 0xb846718d03038e 0xa1c69180831412 0x3644d58a2507e2))))))))) (q (q (q (q (q (q (q (q (w 0xa2453e819302c2 0x14602d8353102a 0x114028854309ad 0x28941f88d230106) (w 0x3640b082871356 0x16c1448a7d0326 0x21a028c353102a 0xcb44a68543815a)) (q (w 0x29f40288975069e 0xd4c40a805b0512 0x16bc2e68c488a8f 0xb1c33f88f88f1b) (w 0x1ea434288310826 0x20bc2a388290326 0x16c1448a7d179e 0x25dc1a9881512ea))) (q (q (w 0x29f4507844900a2 0xd4c40a805b0512 0xa2453e8a0e858f 0x150c1a9881500b6) (w 0x2f32028c051058e 0x2b43d482c78822 0x5c4043897700d6 0x205402d80878512)) (q (w 0x25d4028882b06a6 0x11044d98d308a87 0x5c44148d0309c6 0x329c69180511056) (w 0x26ac1448a2507e2 0x5841a9881501b2 0x12cc41a444180b6 0xac3c987f70eae)))) (q (q (q (w 0x306c1b18727034a 0x53c28e84c50342 0x110426b845309ba 0x5c45e6832b0892) (w 0x10c419883704f6 0xfc46918083008a 0x329c3d48411050e 0xa64144816d144a)) (q (w 0xd4c40a80d91356 0x20ac2a1805b02c2 0x12cc15b444180a2 0x365c0e381ef037a) (w 0x329c1f8808313da 0xb840b68a251a46 0x58414389ab0532 0x205402d828901b2))) (q (q (w 0x1104028882b06a6 0x144043882a81b3 0xd4c40a80d912ea 0x338c4bb408780b6) (w 0xca206cc05b010e 0x20ac0b885171332 0x2f3c41780d900a2 0x1ea40438ce312ea)) (q (w 0xd4c40a82890316 0x98c3d4418b80b6 0x364028882b00d6 0x62c3e88bcf105e) (w 0x338c4ba8b151052 0xd4c40a805b010e 0x205402d828902da 0x3dc6f7405186a6))))) (q (q (q (q (w 0x153c435405b820e 0x36638c84c6810f 0x1ff20b6c3dd0789 0x1aec0b3418b849e) (w 0xbf40d541ef8e1e 0x17445a9426385fe 0x7be0f783f6850f 0x36608380d906ad)) (q (w 0x357c40e87e11001 0xade49483188513 0xbf62d683db155d 0xbfe30087670a65) (w 0x14e2220c4dd0989 0x139c6a745178d3a 0x151e27387c68a87 0x136a387cc430a69))) (q (q (w 0x24ec29c4719877a 0x1f1e2858dde8f27 0x22923fbc4e307d5 0xeac0be48018756) (w 0x15421b809482fb 0x20765028b70886f 0x224e0d381a904e5 0x2a1a452c74d0a71)) (q (w 0x95a47cc5b70a2a 0x2b415041d783ae 0x24c621084c49253 0x131a49dc40f048d) (w 0x8744ed45fd8bfa 0x25d63868536929b 0x3c23c9c3ab0f25 0x25de0b381690196)))) (q (q (q (w 0x131a4ccc4e30e65 0x2a4c41649db8756 0x103420486fc93db 0x103627887328813) (w 0x2542502c61b0f21 0x135220bc417083a 0x6aa095c4d10256 0xbcc257441d847a)) (q (w 0x28260288534895f 0x20aa2d3c8a50b4d 0x88459548a59bfe 0x186c3004a0f8242) (w 0x29f61418572944b 0x111a540c26b1809 0x87c2d94447873a 0x2adc0b3421f8782))) (q (q (w 0x26b41e34a878842 0x22c254ec009024e 0x3ca458c353018e 0x6546594ab78a0e) (w 0x188e1b186229577 0x32e452f84790ce9 0x210a23cc3470a0e 0x1bc0308c050ab6)) (q (w 0x55252fc21d04d2 0x88463b4ac58226 0x144e20785129597 0x24762478c031239) (w 0x2b6642f8527108d 0x95a570cc110a65 0x2b96145822f1946 0x1f0217fc54f05fd)))))) (q (q (q (q (q (w 0xfb412647c1881e 0x22943f74aeb80a2 0x267442a48a59a7a 0x2bce1ed8cd8933b) (w 0x16c257bc0510a6d 0x33043f74b078776 0x317c08b89229627 0x27ba58ac17115d2)) (q (w 0x275462449ef94aa 0x2c5e10e85ae94ab 0x20943f1895f0ff1 0x209652883568fc7) (w 0x209c41584e302f9 0x2c8620983f882fb 0x294a50fc1eb143d 0x23da3acc1610eb2))) (q (q (w 0x10c6924b25808a 0x118424a4b298532 0x2cc60058b2b86fa 0x287c1714b339652) (w 0x27d411b8299157a 0x2d166b180ab16de 0x1a044158b330379 0x2cce34288271b0e)) (q (w 0x2d5e4fa8237143d 0xa6430886691aa1 0x1fc2188a8c96c3 0x1ad2546c94b1316) (w 0x20a441b81670a8e 0x152a5b1c7e90fa2 0x11fc5b18171073e 0x47405186870dba)))) (q (q (q (w 0x19c41a180ef024e 0xc1c1978b570cd2 0x2d1415e81ab0c96 0xb740f58b290016) (w 0x2a321cfc29905c6 0x192c34386dd06ce 0x2ba40b387e88c97 0x1b6435c864b0cfe)) (q (w 0x1ff4462856f04a2 0x2394077812703fa 0x2dbc46f80471a7e 0xaf430381ab073e) (w 0x6b4594800b168a 0xa6417182dd03d6 0x2d846118b6e808f 0x2ca414c82dd008e))) (q (q (w 0x2ccc0288d87104e 0x20b417f8832808f 0xc8469a41eb905e 0x9d60d48274857b) (w 0x303211dc23b0bba 0x2cba17fc36508a6 0xb82190c369169e 0x15621cfc1c505f2)) (q (w 0x1776614845d1b8e 0x2ba2325c0631321 0xd1c5934671993a 0x1fa40ba87a88db3) (w 0x86463241758fa2 0x23961798a4e918b 0x38fa4c8c0071c85 0x1c6134a8d8216))))) (q (q (q (q (w 0x23661ac88d8964f 0x257a3e3c1990f8d 0x264c1dc495f86a6 0x264e4c98a6a8773) (w 0x208a535c4e7176d 0x1c720482386ba 0xd4e1a9875e9653 0x192a11dc23b0bb1)) (q (w 0x6542f045d9800a 0xd6e1ad89768bc3 0x7aa325c009141d 0x1443ff41eb80a2) (w 0x12de02884b68ebf 0x2a1a16dc05105b5 0x18f40ce47ff84c2 0xd661ac8cf0833b))) (q (q (w 0x26d23b1c0090ec5 0x8743c6435d86ba 0x18ae1d0862a8f1b 0x284a4bbc4ad1425) (w 0x90c2ef49b58966 0x2a1e088892c941f 0x1c92446c1291119 0x351c60c8495023e)) (q (w 0xe0c5d7472588ba 0x10c59a4b2f95f6 0x2cd619b8c249667 0xade4af80f5056d) (w 0x131c26180ef1ad1 0x199e2db8666968b 0x215442d899d15c1 0x1a6c670850c90b7)))) (q (q (q (w 0x209c68482da95c3 0x201a16dc8291056 0x57a3e1c7c3018e 0xee09a812f0076) (w 0x205a097c24102b1 0x7cc6024241868e 0x41c4ed481797e6 0x118414e861693b7)) (q (w 0x2a560f48a9496af 0x4d21d1c3a311a9 0x1141e54b618082 0x1c004808096c7) (w 0x2e065cc885296e3 0x20ec42b89b70f25 0x2e0456c4b919092 0x1cca56cc84710e2))) (q (q (w 0x138c44c4b998822 0x5c40ad8ae8976b 0x1efc2898830976f 0x20ac413882d106a) (w 0x2efe457886e8a27 0x59a5e6c9170a6d 0x225459d497b92f6 0x209c294881497cb)) (q (w 0x7c45a045299052 0x1fa24b8c1bf12e2 0x5725a0c0510a52 0x5625f3c03916c2) (w 0x23ec6d6403b8076 0x2c66a86c90356 0xa6c3438ca915ce 0x1a14309860f051e))))))) (q (q (q (q (q (q (w 0x2792307c67d0c12 0x291c1de81311266 0x1fa445288b091f7 0x1cf42b548b18f7e) (w 0x6dc4f2c54d0a66 0x1f43fe8b7917d3 0x144458849506d6 0xbba458c8150012)) (q (w 0xbb624d84a105da 0x152c657816d0b59 0xbbe1df8e4c82db 0x1a1424dc1bd1055) (w 0x138c38d44a18d02 0x70c13581fa97e7 0x116e22d882a83f7 0x123a5facc6b1061))) (q (q (w 0x2a44844bf78966 0x1ce45494bf98156 0x102c6b547399962 0x2b12600c3eb048e) (w 0x156430b4ac58162 0x2cae14d84611656 0x20d20e4c2830391 0x2ece418882d1766)) (q (w 0xfda459c8b3196d 0xaec0734c0d8756 0x35243e74c1181da 0x1f3e3ea881901ee) (w 0x1f5641888811059 0x159240cc04507dd 0xfb468d4b8d971a 0x217260fc8310f52)))) (q (q (q (w 0x50a422c845177e 0x1c648485d9406 0x308e1028358977f 0xf3e1e783d70b41) (w 0x79e0f381dd0acd 0xe441c9874f0bd9 0x24c409e808c8727 0xf5e21086a9122e)) (q (w 0x123a3a7c55711ad 0x123a612c455094e 0x2032581c4551606 0x81c46c473b8e76) (w 0x309e516882a91b3 0x30be5ba839706d1 0x14428d86bb1201 0x146a480c7bf1006))) (q (q (w 0xed447b4c3180a2 0xdf4620c895094e 0x31045bd4c43970a 0x1bc62f4c4186fe) (w 0xd6447387fd02c2 0x209c29580511b76 0x1f4457488a891cf 0x231c5e58505127e)) (q (w 0x209c295805111ce 0x10c0058489106e 0x16c447b880303fa 0x172c1da867d037a) (w 0x125c44a84a70966 0x209c6208c43105a 0xeac2a785a691cf 0x1f44218827105e))))) (q (q (q (q (w 0x20b402883590ffa 0x26b424a4c418976 0x6dc2ce86d306d6 0x310e40180510ffa) (w 0x12544fe84010b65 0x310c417832d015a 0x156c41684bb0e56 0x1cc6814c438bf2)) (q (w 0x17e43958c430016 0x1c341fd4c438976 0x2cb2631c53706d6 0x127c55a4c658012) (w 0x1c9c222850d1062 0x145441587bf1a12 0x20c0c9818f1416 0x5bc0b88051104e))) (q (q (w 0x63c63c8a68831f 0x1cac6218c650016 0x20aa505c4bb0bf2 0x2b46b28549058e) (w 0x1ea44138171065a 0x282c03e8ab100d6 0x318c2bc42c782de 0x20bc2ae83ab1882)) (q (w 0x1f412a821d104e 0x10c0fe85f900a2 0x101434d882a9417 0x15742d589350a92) (w 0x63c5c281d3092e 0x282c3fe8359105a 0x1cac16381fd0086 0x12ec2fc80511006)))) (q (q (q (w 0x287a163c16f02e2 0x25e451c45498432 0x8940c78b8501c2 0x95449e85490aba) (w 0x10c00589ab16b6 0x17e4163872b02de 0xdac69d418f8976 0x1d6c3db8ba9092a)) (q (w 0x20bc02888290756 0x20c41f6868a8f6f 0xcbc3c488350d02 0x1edc53d833d09ba) (w 0x5bc0d28d97106e 0x1144178a071066 0x1ff44b9801d0016 0x329c3d480511562))) (q (q (w 0x19bc60d468b944e 0x29ec19e832d029e 0x20da337c04502de 0x340c3db81c71b2e) (w 0x25cc039868b0cde 0x281c00e8a270016 0x104c65a468b82de 0x1edc41b867d1062)) (q (w 0x25cc028882f1052 0x25fa3dbcca70f52 0x24341a28d0d05ee 0x20aa486c309106e) (w 0x1efc0c68511093e 0xbe417b8c1b106a 0x19641728051034a 0x20d417d8c9e927b)))))) (q (q (q (q (q (w 0x11453d84dd0f12 0x25844ae8c030016 0x2ab4197890d127a 0xb84653828b0f6e) (w 0x1443458b5b05c6 0x1a2e503883302de 0x25742d88c030b89 0x86419589610486)) (q (w 0x24723dbc28b1a1a 0x24f45658511092e 0x20d402882e505c6 0x11e2486c2e105f2) (w 0x14ac38e81a10b6a 0x1c6c41883ed184e 0x20d43df890d106e 0x5bc3db82f905ee))) (q (q (w 0xb841718a071066 0x329c3d48ab10ffa 0x24f441b447996b6 0x16c44d9866d1a1a) (w 0x63c005832b008a 0xb8423c88290e56 0x20cc0b78b5b05c6 0x90c6984479940e)) (q (w 0xfc40228d030b62 0xa5c16b89730016 0x20a40c7832d0656 0x11e400e8a071066) (w 0x19bc4d88aca85af 0xb5e16b8043008a 0x26ac14b85490659 0x11e400e82d70016)))) (q (q (q (w 0xc84282815c85af 0x257423a8a39017a 0x2ccc5738d2301c2 0x69411c8ca70016) (w 0x2ae414b828b063a 0x63c414834f0f3a 0x20cc16b868b0086 0x30620c7ca0702de)) (q (w 0x8e622e8ae7127e 0x339216bc67b1069 0x20a402883a514b6 0x20ac0c28dba8643) (w 0x172c52084a90f7e 0x19f441b83210b62 0xd643f081fd07da 0x1ff400e8c8d105a))) (q (q (w 0x1943d4807700a2 0x7c24984970472 0x2de21a7cae70892 0x383441543218642) (w 0x20c43ea88350956 0x125c02888290642 0x1c6c3ea82d68643 0x18341728321106e)) (q (w 0x200c4e2877505c2 0x2b9c24b8449069e 0x323400280510926 0x1dc11c801d003e) (w 0x83a16bc00712e6 0x2f6408383218da2 0x1f843ac8229020a 0x41c701434f86b2))))) (q (q (q (q (w 0x1aec1a7816b1006 0xbaa23cc0510a36 0x14a46c38803132e 0x19c03d87a902f2) (w 0xb5c3f4882d00a2 0x2f1c3df84971052 0x323424984ab106a 0xd3a175c01d003e)) (q (w 0xd3e3df8829018e 0x11e406886850fa9 0x200c4e28815104a 0x167417587fd069e) (w 0x1fa4416800d00a2 0x1efc24b882905ae 0x124c2558835178e 0x34600e801f191a))) (q (q (w 0x2054421860d179d 0x209c38980ef020e 0x144033807b0f52 0x20a416b87e9000a) (w 0x20ac249849715ce 0x11e2175c01f01a2 0x1441a38dbb02c6 0x58e41480f70fa2)) (q (w 0xd3e4528a23176d 0x19f452089f10a25 0xbac16b808500aa 0x14424984971b76) (w 0x7c64680d11056 0x19f42894529803a 0x14a40ad819513e2 0x58c1a78dbb0cf6)))) (q (q (q (w 0x167407780f70fa2 0x125c41487e9001a 0x1ff4068882b0926 0xbac16b808500a2) (w 0x32344168d870286 0x25ea0b1c01d003e 0xb5c3f48dbb18a6 0x3444158493092e)) (q (w 0x144e0b18051003e 0xbf436d82591695 0x20c45fa86070afa 0xd1c2e7867d0cea) (w 0x20d4415882d00a2 0x20dc27182a48a53 0x225425980550a52 0x58c2898ae9114a))) (q (q (w 0x5c6c38803036e 0x124c41487e9105a 0x3444158ae70892 0x1ff400e801f191a) (w 0xbac16b808500a2 0xdb41d341638286 0x14bc26f84c707f2 0xa9404d89890e1a)) (q (w 0x1bac29a853708f2 0x144574834f065e 0x1fa4083882b105a 0x29bc5f98bf4869f) (w 0x3774083834f12f6 0x2140a18163102a 0x1fa4006859d104e 0x124c24b882905ae)))))))) (q (q (q (q (q (q (w 0x3444158ae70892 0x1ff400e801f191a 0x25ea042c05105d6 0x36608380d90fbe) (w 0x83a0b1c4211931 0x251c128824f0452 0x4145ec87310da2 0x36ec0b1897b048e)) (q (w 0x20546c38803036e 0x1a43d48c5f01b2 0x20ac17587fd010a 0x2b9c24b844901a2) (w 0x1442ce88290926 0xb5c3f4882d001a 0x21600e801f191a 0x23bc5e740d19aaa))) (q (q (w 0x12d461d8a1481b3 0x2ba40b988fb1432 0x30620b1c8c702e2 0x155c4eb800b0e9e) (w 0xce445542d781a2 0x13fc26e882b106e 0xe5c46381631432 0x27e430c8497185e)) (q (w 0x28c40a86131426 0x2c3e881270152 0x34460c8041123e 0x28e16b845d0472) (w 0x1a144158bf307d5 0x1ae457b4163892e 0x41c0288a528473 0xb5e40a80a31052)))) (q (q (q (w 0x184c25c864d1579 0x20c2175c4610536 0xeb434288350e82 0x184c243861905d6) (w 0x31c401829b015e 0x20b402887bf05ae 0x12541ba848f092e 0x344005846113f2)) (q (w 0xb2c39f899a85af 0x20c43ea87590a72 0x20ac0de88e71006 0xb5c25984ad106a) (w 0x20b44148051020e 0x12541b5848f092e 0x2c23089f907e2 0xb5e051881501a2))) (q (q (w 0x14e4401873f1395 0xd3e4168051037a 0x129445882eb1005 0x20a4415834f0966) (w 0xbae0058461105a 0x1ff45bc854d12d6 0x28c16b87e900fa 0x10041ba836b091e)) (q (w 0x2c23089f9092a 0x2fa43fe42d781a2 0x11c06c8b571006 0x27e41b583f105ae) (w 0x1440058461092a 0x279216bc82d01a2 0x6dc4eb882d00a2 0xd3e416880305ae))))) (q (q (q (q (w 0x16cc1b6c60d13f1 0xd3c3fe8075179e 0xd3e16b80450086 0x275c020836d179d) (w 0x22145a0436d80ea 0x125c389882b178e 0x1ea441380510926 0x1fa44148815020e)) (q (w 0x152c0b88b40874f 0x20ac62f898c88f3 0x12241c2839508f2 0x41c4fe83a706d6) (w 0x1fa43d4836d102a 0x1c403088270286 0x20a4068805100ea 0x58c418436d8146))) (q (q (w 0x25ec35984210e4e 0x1444158c5f02ce 0x58e3d487e9092e 0x20d434288bb1061) (w 0x125c1b58163075a 0x153430c807d00de 0x184c5df848f092a 0x2a405588d701de)) (q (w 0x3441b6800b05ae 0x58e41680a31052 0x20c41f685171961 0x14425588350d0a) (w 0x285a1b6c5b5105a 0xfb4249836b0e72 0x16d441686851062 0xdb60b187fd06da)))) (q (q (q (w 0x124c023836b069d 0x19e40838497102a 0x20a441883ed0ffe 0x1440b187fd0146) (w 0x365420b434f8f52 0x6f439984c91006 0x20dc23384e30d02 0x363c2e48a1d06d2)) (q (w 0xdb44158c5f069e 0x275c2d8854d0b6a 0x222c01780450082 0x20a406887a900fe) (w 0x1fa402881630146 0x367c6dd407f87e2 0x1a1441582eb0cca 0x153402887fd0b3a))) (q (q (w 0x123c1b5849711ae 0x2ac24a83750152 0x229454142eb8016 0x12ac25988371056) (w 0x20c445d883517f2 0x125c1b5840105d6 0x123c24a854d0c32 0x2a405588d70c26)) (q (w 0x1fc031800b05ae 0x58c051882901a2 0x5ba03fc82d00a2 0x15f46fd41639786) (w 0x15c43278bae85af 0x2fb4448836885d7 0xdb60288732869f 0x26621d3c0510d35)))))) (q (q (q (q (q (w 0x1940b1441780a2 0x3094419446780be 0x121e086892c88f3 0x56a252c0510819) (w 0x13c05e84b5857e 0x61434d45138012 0x145c2f641858822 0xb8c0fb8d0c8a2f)) (q (w 0x1c633452985c2 0xdfc00e8c0a8a93 0x15c61798de286ff 0x20ac3d4850f1061) (w 0x193602185b08b93 0x99c12b43c18782 0x1e3a336c1cb0422 0x14dc386871f07f2))) (q (q (w 0xda42298829106e 0x10142188439086a 0x5d45e3836b00a2 0x12b433f848f0892) (w 0xa9221cc17315d2 0x11940568dbf0f9e 0x11dc26e8051099a 0x123c4cf82f30892)) (q (w 0x19fc2a58a151052 0x5c40b984ad0872 0x2dec5be466f95d2 0x28543378b9d0286) (w 0x12b421c854b02ea 0x19be574817102e6 0x27cc1bc8b27017d 0x11dc33783750736)))) (q (q (q (w 0x12b42a5848f0cfe 0x2ba40b88439178e 0x194c5ce40bf82e6 0x306c5f54439957a) (w 0x69c3704477979e 0x19e624b8d648cdf 0x14e2345ce0f091d 0x1dec07446db80a2)) (q (w 0x1b8605580a71b7e 0x1b8405780b31b7d 0x1b8663885ae8167 0x1a4436183590aa5) (w 0x3584475825d04be 0x19246e44553840e 0x1c4e0638a628d87 0x1c7603c80731661))) (q (q (w 0x249239cc18d190d 0x1c1462d425384a6 0x1b846958c7a8e0b 0x1a343524759843a) (w 0x1e3e4eb8e1e8d4b 0x4042ea809d098d 0xfda3dbc5370e3e 0x13541d284dd13d2)) (q (w 0x110426847cf89b6 0x7bc35983a50e4e 0x7be3e780ef02ce 0x1032220c45f0e31) (w 0x7340ce440d881e 0xddc60a47cf8396 0x7cc0f4857686ef 0x1f562118ba083d3))))) (q (q (q (w 0x63a3efc23d1935 0x191469747ff92de 0x95c5728a8104ce 0x1f7c1934645839a) (w 0x1f7e0e682571a5e 0x15dc1fb857b119d 0xe943d4801f0826 0x8f46d4826512a6)) (q (w 0x95c12c81f11a1a 0x73414b8779104e 0x30b410e86451062 0x94a322c21d0fbe) (w 0x1d5438585ed0af6 0x964209866b0a72 0x313c0fb821284a7 0x84e0e68c2d04ae))) (q (q (w 0x37e40d5823f1301 0x155c147821303e6 0x1f7e4a581cd192a 0x7340d5828d1691) (w 0xa3632287df1296 0x15b62b68cbd0921 0x2b45348253104d 0x99415188310f52)) (w 0x14414681a904ce 0x1f7c4b1894b102a 0x2538c8a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459644815663473045342135779359),(1,17531416866987303042629638),(12,126455515504777),(17,1188999232510689289),(22,515043509127709532471063355532),(29,4462669911486872350414054800654482),(35,133603213631566),(40,63),(45,851248505401106459),(63,1094503917504028830),(66,133606435143815),(67,9150638968851158327395),(81,16309379291),(89,5111702066741042059649330885894291),(90,7859258829188887683219),(95,824245603696648223),(104,16309379207),(105,1072082975572384044922563665937),(108,73450914353572713774268550),(120,1841989291971141638),(121,990912328102273181),(144,1058448728715944075),(145,1058466873409265803),(149,66499000698567076326113426),(151,623988277582909994478114914452),(152,123709286916303),(161,133605495619790),(163,8486497689285307252936),(168,9150666050926625734753),(177,720663362090909830),(178,10551816850933027127318),(179,1288063580436160538),(180,1288063580436160534),(181,1288063580369010710),(182,4787230566592869173743951543910560),(185,86871888822305),(186,86871888756769),(187,12766200861180406939674),(189,9298276038911934242894),(190,67707446519986385519370257),(192,85768416796697),(194,3579064710501731868689),(197,1360182749138649126),(199,102816619421850),(206,1035928528602734689),(209,222104838832168),(216,31131758528153741401669642),(217,13208413748962376736809),(221,10847144907794660253719),(222,1117019163707097185),(228,37783396492986988307603485),(233,8523413689381267292294),(234,109412029908202684592807978),(235,8486322025807343861928),(236,409861653098913821),(239,1135030266232520908),(243,1612345298024603689),(244,127006882013353),(245,1089999768120098866),(247,542281209391555010142201446431),(253,72846340961464289745772680),(261,13355924648406880313355),(265,601709287545101041937327456431),(271,1058470171138973835),(279,1085468127255675049),(281,7707625169460437423097580949741640),(284,287),(285,73148867591322213893497014),(288,9335146978822566682758),(290,623994324093756131316914692244),(291,1585320401054597152),(293,279249568330498086),(297,1058472918307446959),(305,136901614207129),(314,9335142475223409205418),(315,1139539913509134509),(323,8929070911222122463402),(324,91282533493061179851276335),(335,8966135553747634798738),(338,414381199000584218),(340,921139219441970303187357958226),(347,2213875024315052974109),(350,8080525187430506422427),(353,1121523314097250473),(355,6899902026121063850075),(363,886401642377635721902182293551),(365,70730425570698807533109279),(373,1080990919330308294),(374,4464512927989814886425),(375,986402131270672523),(376,2103172047373022330904),(382,8707921672962785812686),(383,139102919499930),(385,136351858475160),(386,120410080493651),(392,1139539913509036205),(393,7505387856700126030729720984199195),(394,1414163272303001642),(395,11585118260681968443421),(396,1414163272302936090),(397,1414162721943142426),(400,14905446625006609326090),(402,6936818045462168944774),(409,896306371543924372040243961903),(410,14314948153214964662301),(414,986391685037809803),(420,626446022704158281875865084041),(423,1094503917571219660),(425,32342123342444150420537391),(426,3394610777814538248221),(427,1288079525166710815),(428,56628540203050),(429,15090724712026558685213),(430,279803768576604364068803043350),(432,3099404326940413845510),(438,53332488618016),(441,1837524727892598790),(443,1085494517682487497),(447,136903090692231),(448,1040455772629557383),(457,34155438284886500071178257),(459,1058466323519627465),(460,1908937),(463,136901479964807),(465,39216931939441972540383522010923368584),(467,53332220182560),(468,138548934877277),(470,16711950546),(472,32039412254177976394006534),(476,1053963273782313099),(480,129758144356491),(483,8634062630277010899082),(484,102816082550939),(487,1630361895557537869),(489,1089973376687325319),(491,1062186709440144929813533253649),(495,129207784546474),(501,1585320401323098144),(502,131951059410991),(505,8855419053355559501905),(506,12322906976431257542726),(507,183623811194954),(508,183623811194950),(509,183623744045126),(516,1837530776011939919),(518,37783101264010418793480221),(523,563003285842821152),(526,103915929870504),(539,72845344589573134576918664),(540,136905506611347),(541,132505379938449),(544,1058466322848104595),(545,1080987069898670224),(546,12987016787981905813536),(547,8855446081008154804368),(550,856689267197407851383156326406),(552,4206317070399232958482),(556,8966171583096624423118),(557,123155772473377),(563,87971601817745),(569,2515318406800869481697668424515616),(571,76170997447705630625464474),(572,14295441522),(577,1558296054712582170),(578,1558296054712647706),(579,87421711753355),(589,1117019166458962054),(592,132506587684998),(594,563003285104230429),(596,15101272268),(599,101717107900569),(602,66497598520821549844570252),(603,8855085730906832756774),(608,111829881506892948152139803),(609,1558296054712647754),(610,1585320401323032608),(611,1558295504352788506),(612,34087008198678),(614,133055739748507),(620,986403780672307293),(629,1837521980522823709),(631,986391133134340230),(634,37480131907821365445066780),(639,139103053766856),(646,436899747295903776),(647,12987016787981636993041),(648,4612231017210124419128),(649,4462655047742850250367179798225035),(650,3383358),(651,508963937866727472),(652,544999332492329016),(653,3539006),(655,4612208489316584243260),(656,12987052816778924777545),(657,309514329630138465305336471574),(658,120411019886726),(659,1504264404458922058),(660,1049441529796853926),(664,8670956116774760267930),(665,3440702),(666,3407934),(667,3506238),(668,3473470),(669,96217938935946),(670,127008694313117),(673,1094443435035156509),(675,1032515441575152628214060523546),(676,1089973376687399047),(681,60153692406487214430015465461605892143),(682,117581244339748101895807014),(694,8855486621102590542009),(696,6752323570481717518472),(697,32438948806682),(698,7018308004812538888719964559761467),(707,113652604392412726822567977),(709,109412398870107956041179215),(713,136904701657289),(723,481939041164967978),(738,13624295558),(739,102815008792729),(740,12987588814957059964960),(744,102816753819818),(745,1058458625931436205),(746,279240771163602966),(747,12986944727088460570656),(748,7674777888649368551563),(750,1094503367009779879),(752,4462667441652123926058495919726737),(765,940939013525403965817992208413),(766,104576326593708772664172570),(773,1504253408134668358),(775,614091710621443281176749301935),(778,729171),(784,13651153627726985224245),(785,13490135175),(786,2914833287466285522969),(788,931043344219167655751412547668),(789,5030636817228774789258891844960402),(791,136905506963669),(793,139104530219221),(794,1139544311555645621),(796,14020520895449146466411),(799,8080597252170094690443),(802,1058472918575931567),(805,73148682898672905106964619),(806,129758144315531),(808,127558852403335),(816,106390785351392678063595552),(818,9335146991469098057834),(819,309519165923789306921090285597),(821,3383355),(822,8892172917275381571719),(823,131953543487632),(824,76472823218374094898806817),(827,1094477526070583435),(828,12013690969),(836,213856219643910),(837,1135043461848514770),(838,216055242899462),(839,218254266155014),(840,213308745809960),(841,222652312666118),(842,224851335921670),(843,224853617901608),(844,128658296430691),(845,436897547735777312),(846,3481969),(847,73148498539320759702372486),(848,3547451),(849,11621863147636018077725),(850,145686498721798),(851,3350797),(852,3514641),(853,3547409),(854,3350807),(855,27202970889757340920266758),(856,3350811),(857,3383583),(860,3514655),(861,3547423),(862,3318049),(863,4612194984016132833342),(864,220455571390504),(865,9187573052624927924434),(866,3186987),(867,133055538389127),(868,1085468127255666827),(869,3350823),(870,1085496717980950733),(873,4243233078742872473638),(874,32644945142697762320941103),(875,8965964399368870363290),(876,1139531114798792861),(877,424),(878,1135043461982617785),(879,522480785270915134),(880,9298240006267967348906),(881,3449143),(882,3547447),(883,828762947488833683),(884,36574286156395326617550880),(885,32989308665882),(887,1711498158918041660),(888,136355885244595),(889,127008761110663),(890,3099395317538511470598),(891,1824026575072108616),(892,6369300612288459074867893543829551),(893,1090000867430719627),(894,224306009833544),(896,36573585112556085078188038),(897,1139539913509396685),(898,12359827493323199086609),(901,3481935),(902,3514703),(903,522480784197009458),(904,3187027),(905,86441553675610017862246425),(907,13356005721448725102666),(908,1058466323049865370),(909,1974396),(910,133606166618271),(911,3514715),(912,990912328102027398),(914,133606166716575),(917,16242131079),(918,34155991763778151360233489),(919,1058472370967634059),(921,436899746759032864),(924,123705729720467),(925,8634112154473641828406),(926,3449191),(927,3481959),(928,4464634545523806371902),(932,3383659),(933,4206235996809310306322),(934,3481963),(935,1094503917570711699),(936,1058466873409667279),(937,11585118278274758623261),(939,13651153631026661179442),(940,9298240006267967332527),(941,725166959570427995),(942,109411771653779054783848495),(943,10603462678),(945,1094495117786865803),(946,3416435),(947,3449203),(948,123155504037921),(949,116010826260627),(952,990912328639307930),(954,126456119574702),(956,13892968594),(957,102816753819802),(958,15101239494),(960,2039904),(961,36573880323514957748928556),(962,1035941176275222675),(964,4612231017210392854588),(965,32989308600346),(966,76170997623352613364146330),(967,8670987648569691291822),(968,563013732344234046),(969,3984978655114472964138),(970,37783101309046415067316241),(971,4612194984015730008106),(972,7708172341677700124820318760296474),(973,481918149437308975),(974,8633918497494601515146),(975,871584748658467005220858331168),(979,8633859946850014077069),(981,127008761045127),(984,8486322008206566809616),(987,3357640721874572009491),(989,905332938857717908),(992,37783101309056311812931632),(993,8043600154838469697559),(994,9150621011629736509529),(995,8301958157414907936913),(996,37781108826483329887191071),(999,824254950284402785),(1002,1058469621383405766),(1005,3579078221850168524829),(1007,1094503917570941103),(1008,56628540211247),(1009,708177871660773688811612258336),(1011,414381199470485578),(1019,12987070831177367224352),(1021,500184299868538469886584078382),(1023,102816619421830),(1024,12322906979730530623505),(1035,1040455770481967273),(1036,8707854109071897624715),(1038,75264598230903135491145862),(1039,517946946456313882),(1040,931005871798895159290219675704),(1041,1771099123350495289370),(1042,409861654910861343),(1056,940910601039015841510602686524),(1057,71032730812578761746538634),(1058,614090803299794646622169186336),(1064,7140032177226632345236223594078240),(1069,599233709661082646261868773414),(1070,1094496219311980698),(1082,133605361385670),(1083,1720409),(1084,95667176218673),(1085,14832836817),(1086,15101190345),(1087,118761484574924),(1088,4464621029226359275576),(1089,111227595520068409375907920),(1091,9150621011627119288416),(1092,6789108968389117878408),(1093,783720354011021446),(1094,986391134678147211),(1095,9150593986187708997784),(1097,131953543487662),(1098,14564294809),(1099,3023151),(1100,4612208498113751253054),(1101,4169432578454475628561),(1102,13872496542763753201752),(1103,2892063),(1104,128648968003659),(1105,5111781311527983705351631355232316),(1106,123155906756641),(1107,544992735422562360),(1108,4612122915973915475997),(1110,3088695),(1111,4169401058206027333664),(1113,3948017612972643303450),(1114,133605830877331),(1115,8486515705333084176584),(1116,136901480038569),(1118,8855473062466563088465),(1119,3099395317540793450536),(1120,1040455772025577647),(1121,100954161428872561898938438),(1122,1085496717980688557),(1123,1058466873409683663),(1124,74962367014719950362837190),(1125,133605428519114),(1126,119311240405195),(1128,8597218666330316988586),(1129,116562259992721),(1130,71334740879533037279838348),(1131,133605830647955),(1132,91277847448039477437923375),(1133,133603213639863),(1134,119853948723275),(1135,1094478076094898346),(1136,2482463),(1137,1612407420834603046),(1138,100617461899411),(1140,1089998115900416135),(1141,1360145915297792047),(1142,1044962120431952007),(1143,1094477525801844870),(1144,14020088512500382261301),(1145,4237642543515028428393852329292736487647207468),(1146,1712329),(1147,1085484072322023622),(1148,4612208498113751007292),(1150,1040451924406165709),(1151,136904701501644),(1152,100065759469599),(1153,88521223381088),(1154,121504357154906),(1155,1044962122311065775),(1156,1139547611231568050),(1157,1843312),(1159,3121505),(1160,1139513522008596634),(1161,123705729695897),(1162,299616551934913576221182001177),(1163,3514721),(1164,1121523314701451409),(1165,1292586425543950368),(1167,120407060603014),(1168,3383643),(1169,66496823744058005491163275),(1171,3416379),(1172,1089987120515678387),(1173,102814874558598),(1175,8855491084563197567006),(1176,12987016787981905428497),(1177,1013431426891784399),(1178,127007553347786),(1179,1139531116141191322),(1180,3481903),(1181,12987016787981637378080),(1183,120407194820742),(1184,1035928531555958918),(1185,12685074613),(1186,15200626076826045120544),(1187,3547439),(1188,1135043461982617789),(1189,127005875388591),(1190,9335137998015013806255),(1191,3416445),(1192,213310893555784),(1194,990912328437547147),(1195,10671448110),(1196,1950117466483327023),(1197,102815075917971),(1199,1288061931168718877),(1200,8080516178031825715357),(1202,842269349062525062),(1203,14698610835),(1204,113810124980358),(1205,123709622050970),(1206,1058470170803527855),(1207,102815008776326),(1208,8966176068551893704873),(1209,10671505486),(1210,2744382),(1211,133605764063385),(1212,1121523315976560825),(1213,29319698112933787565547546),(1214,1139547611231699122),(1216,1094504467595583658),(1217,120407261962387),(1218,3383631),(1219,4169401058206027399200),(1220,3416411),(1221,1094503917571162290),(1223,1085494517078286505),(1224,1035930730914758803),(1225,990912328639283339),(1226,1044962120432017583),(1227,15100354663),(1229,13208413754460270542886),(1230,8634112177563386011744),(1232,66196252509633430609363084),(1233,8265123215508995563547),(1234,8892375592454766067885),(1235,14497259667),(1236,14295441555),(1237,102816686727315),(1238,1053958323832209555),(1239,1135030266030686301),(1241,129206173802669),(1242,136905506906265),(1243,9298240005718076661856),(1244,113810124980362),(1245,9298154412583192723617),(1246,8486484158686758821927),(1247,28110587807869520008265734),(1248,120410684883144),(1249,127008291545235),(1250,133603213631654),(1251,129204025663563),(1252,32340684347767820887670790),(1254,11142315339769518088230),(1255,8486475152042897858694),(1256,132505379938511),(1257,14020088509751603503133),(1258,129207784136843),(1259,15772434571),(1260,120960977592459),(1261,104576031409769848825667615),(1262,120410080764051),(1263,7969930299079226622057),(1264,990912328639144083),(1265,3416427),(1267,120960977428627),(1269,37783101309046414865981457),(1270,13208904651218371756102),(1271,4612194984015327379516),(1272,136351656902713),(1273,1135028616763613340),(1274,1094477526070542490),(1275,85770296074299),(1276,15436759246),(1277,1035943376842064055),(1278,126457931743366),(1279,1067476819429982364),(1280,1094477526070452363),(1281,133605361270938),(1282,4612231017211466842174),(1283,133603213631642),(1284,416),(1286,1720521),(1287,1135037413930401981),(1288,1058469622188712090),(1289,16309248216),(1290,123709890977992),(1291,1843320),(1292,1058469622188753101),(1293,123703447691379),(1294,132505044336841),(1295,842274846687944858),(1296,14832779468),(1298,13651153631026661310514),(1300,1139539913039519898),(1301,15503917257),(1302,1843324),(1303,120410617782426),(1304,14094557319),(1305,115462613647498),(1306,8043730777923791315082),(1307,547222696003848360892736569480),(1308,136351858401432),(1309,15101165766),(1310,102261762416683),(1311,129755929460842),(1312,13691830425),(1313,127006881923177),(1314,1013412731167121555),(1315,1058466322915647686),(1316,1135043461982658740),(1317,1094498968359362743),(1318,124807925784691),(1319,101167352160403),(1320,2351166),(1322,76171182131347188388020363),(1323,1013430876397371545),(1324,3948017612972844769342),(1325,4612122917624525439038),(1326,8634062628074497925258),(1327,73148683038287243408384145),(1328,481917599077490714),(1330,240186966941153587736965496854),(1331,133605831123122),(1332,15503868111),(1333,37782879876059936313393181),(1334,1013413832088191132),(1336,986399381686542483),(1337,13577312604388663763017),(1338,13577312604388730871887),(1339,8966176068551893532811),(1340,12987052816778052313120),(1342,517946396431958042),(1343,138546586230899),(1344,1085494515534741673),(1345,4612122917624927993888),(1346,6789122479188067098759),(1347,120407194837145),(1348,8523179476360577040518),(1349,1058466322915647623),(1350,87421711704209),(1351,1058470171944280203),(1352,12483739711),(1353,13208413754460270772294),(1354,12282372265),(1355,1040455771153162409),(1356,16712114386),(1357,856725842479575808657630912538),(1358,8634062628076712738963),(1359,13651540942794041221170),(1360,12765709898993713274909),(1361,1058466873409683661),(1362,183632938008655),(1363,9298276039463033012434),(1364,96768433111086),(1365,891425031574052344718489616454),(1367,8707921672962785788108),(1368,11745353874),(1369,76171182126839191989092411),(1370,1974392),(1371,1139531115805499549),(1373,7969898749689559416977),(1374,133603012305043),(1375,71031291808897980798419078),(1376,120960976576539),(1377,15503868039),(1378,56826413324833400894414988),(1379,9150593952648576835612),(1380,3579082724901046714385),(1381,1058449279075737739),(1382,9298240006267967611082),(1383,76171292834334579537576138),(1384,76171182131347190535807180),(1385,792729753094414482),(1386,15348200029416728420384),(1387,1058448728715903022),(1388,827020117424760866123944673404),(1389,111225787599529900205940815),(1390,1769555),(1391,10551893428619433992218),(1392,623984045235574534627597467680),(1393,544757697290793403921059741836),(1394,72844680538322124993282214),(1395,1720455),(1396,123155906789409),(1397,1360219038525284394),(1398,931039717331005828323848421448),(1399,139103053611165),(1400,1666456664415027250),(1401,129206643695786),(1402,14020088509751939129436),(1403,428),(1404,990912328638898323),(1405,15503917191),(1406,76171477315286115515269330),(1407,1094504467595583690),(1408,127558852616358),(1409,16309305557),(1410,1139544311555596466),(1411,1062978718434410635),(1412,130305953980587),(1413,61147003124512628533347499552801423432),(1414,1769543),(1415,1630361895557636173),(1416,198465338834984),(1417,9298167939323516395550),(1418,67707963308071667656384545),(1419,1062978719843836079),(1420,114852565094406983399596124),(1421,120409073909919),(1422,8966158071747785162956),(1423,1058466873409495179),(1424,1504264403250888721),(1425,9335038906177552965786),(1426,1085484072321990795),(1427,126458535723155),(1428,8486326528306452881555),(1429,1094503366204514451),(1430,8929066404872709161106),(1431,1117024664487215239),(1434,14020088509751536082989),(1435,954879131560116373),(1436,13577366650333038387277),(1437,7969714102104837218440),(1438,355810211233259542),(1439,9298240006266356580493),(1441,121510733349021),(1442,856711332602670283501880361034),(1443,5030631863957386563715866889134251),(1444,1089973376687325330),(1446,1085496717980852429),(1447,16711885004),(1448,71032730754029767500349595),(1449,8929070911221921120426),(1450,17531343052985563827470346),(1451,133605830910099),(1452,911193692718559914615343013959),(1453,102816619479187),(1454,7969817691493806317713),(1455,842273747645841542),(1456,981886983952621714),(1457,128657491869899),(1458,9335147005211651268781),(1459,1094498968963309715),(1460,2039932),(1461,130306826453197),(1462,986403230916870298),(1463,1094478076094898330),(1464,113260302065808),(1465,127558852821199),(1466,1058466323519676623),(1467,9335110971468507898056),(1469,14497210503),(1470,113809252556934),(1471,8966135536155247419546),(1472,9298212975317508284491),(1473,986399382491603098),(1474,15503917263),(1475,129207784562827),(1476,76473708738656327737770163),(1477,14020088512500852293692),(1478,886396504000112935318688727112),(1479,1622099),(1480,5111761502069503500065462410526762),(1481,1058470171273437386),(1482,36272091640008665385730100),(1483,121510599155912),(1484,3579082724900241408017),(1485,7707625170669437038695704552898632),(1486,16309223571),(1487,1094495119531794579),(1488,1058460275534569670),(1489,128657491878089),(1490,1094477525197996179),(1491,1094495670428213395),(1492,1089990971155439762),(1493,127007485812883),(1494,500916249596007452945182734355896176640080),(1495,9150666051479267909830),(1496,12215263399),(1497,13577920662914648899632),(1498,37783212016547850600800318),(1499,67707963312575267686416417),(1500,69291121041790809157195973726378098714),(1501,4169401058206027431968),(1502,1117024664621359281),(1503,133606099501203),(1504,940906974040123966614305194044),(1506,1058448728715903115),(1507,15101116569),(1508,623994626214584615929455706284),(1509,120410416038035),(1510,2891838),(1511,1058448728716075162),(1512,1094503917571096746),(1513,14020088505352482938909),(1514,103916399558813),(1515,1842004685268148230),(1516,1824007878944710662),(1517,123709890822301),(1518,986403780672577695),(1519,102816485294234),(1520,13651153631026661310546),(1521,1139531114798727325),(1522,7526992244335807979656),(1523,4462669911486872341406305186103435),(1525,1058449279075868826),(1526,1094503917571219669),(1527,13872514559911175979096),(1528,120960977551507),(1530,131955220553809),(1531,16711827609),(1533,1094478076094660755),(1534,8117414157133615882380),(1535,12765583798204147130397),(1536,123323420671523352985853984),(1537,1769607),(1538,1040428282691272873),(1539,103366643761299),(1540,10551947471814962438173),(1541,136902486712486),(1542,1504261105521393743),(1543,127008291569818),(1544,972877036053012616),(1545,8080651300866537078923),(1547,1121523865061097589),(1548,16309248154),(1549,1135011021960085660),(1550,1135011021960126620),(1551,111230030490288337657126959),(1552,136901480038553),(1553,463903200903553035),(1556,133605831172274),(1557,8929066404873044705419),(1558,127005942538415),(1559,1058466323519627468),(1560,432),(1561,37783101309053563839307835),(1562,1630427866859126826),(1563,1135039063399309484),(1564,127008761307302),(1566,127007821758663),(1567,1666447868322136114),(1570,11437499272096421175334),(1571,76171182131347190535766170),(1572,76171182131347188388020378),(1573,8929260061856581927058),(1574,729159),(1575,15503999111),(1576,13651396827605965365330),(1577,139102046134353),(1578,8486511180284925698087),(1579,11585118260682304167978),(1580,30829600828698431366184966),(1581,13577312602188029493265),(1582,9298276039463032750258),(1583,123155906691105),(1584,134156727894235),(1588,13208386729564038815782),(1590,164378196393990),(1591,17531121683048928624328710),(1593,11745247377),(1594,123709286916241),(1599,1135030266232520905),(1602,9298276030114432434290),(1603,87971601817747),(1604,100616522227758),(1605,986386185264988307),(1609,824250002012627091),(1610,1094503917638443174),(1611,101716571013289),(1612,2072688),(1613,842274846889312426),(1614,1139531116342124698),(1616,842273747377537171),(1618,100617260753031),(1619,10671505553),(1620,132503232192687),(1621,1085496717980590253),(1622,1058466873409249419),(1623,129758144512139),(1624,13577348635934797389872),(1627,12765628834750780792858),(1630,131957033476281),(1631,13355929156955920621615),(1633,1121523315976298665),(1635,9298276039463032774834),(1637,981901830581215370),(1638,8671010170416454492330),(1639,8855364983771751915550),(1641,14496784531),(1642,96768768655499),(1643,941344690761965702),(1645,123709890978009),(1647,9298086833846011830353),(1650,1974368),(1651,1035946675377078406),(1652,133602945056915),(1653,1094475326510383263),(1654,13356577678601401155626),(1657,8707921672960638042284),(1658,9298212923639857995875),(1660,113811198722182),(1661,114852565094406981922807837),(1662,133606435201243),(1663,1062942976655351883),(1664,8634098664021563957402),(1665,8929260079450311245958),(1666,13355924648408021327914),(1667,1058442681200779430),(1668,119857237205085),(1669,123709890961565),(1670,842273747646120104),(1671,9150404784419448447030),(1672,1013430327245922507),(1673,13872496542763753201720),(1674,1058466323049701515),(1676,842274297670369415),(1678,139100906021032),(1679,127558852329607),(1681,12349530247),(1685,9298240006267967250602),(1686,120410617364555),(1690,8080516174183870578843),(1691,11437499272096421175318),(1692,1139513522210095258),(1693,409871001766641726),(1695,846779546028318867),(1696,8486430115490425069607),(1697,8265123242997524987979),(1702,133605361328329),(1704,9298253512116429856951),(1705,1135043461982658745),(1706,16309248135),(1707,1085496717511073962),(1710,102816485187731),(1712,109412398870107956040917039),(1713,1099011913835569335),(1714,14496981139),(1717,1837537373954220104),(1720,1085494518957334697),(1722,15089702393262884872232),(1723,1842038771873669164),(1725,123707608785053),(1728,1914089222441812010),(1729,106390084321065885076029457),(1730,1058466873409659027),(1731,133603213631623),(1732,1751932692720738310),(1734,1139539912234213546),(1735,1085496716705767594),(1738,1751930493697449994),(1741,11437526291494759424041),(1744,3911169165217732329512),(1745,8195009592078595304595239553302568),(1747,1062978718233125037),(1748,129206173704365),(1753,851280947035127974),(1754,103916131229862),(1756,101167352111273),(1757,9298140851200600817696),(1758,127558852329543),(1759,9298001285247925452954),(1760,76171182131347190535807123),(1763,127008828440743),(1764,1099011915513651410),(1766,1117024664487215311),(1767,8855419025868774957083),(1771,76472675437228434505547921),(1772,981871590655615111),(1777,6789217058629136621704),(1781,8634098644228005576842),(1782,9298212975316300472413),(1788,98967926169768),(1789,108203104088588605979025455),(1790,931005871798913197877985361976),(1792,9298240005716868702286),(1794,9298275989428407902297),(1801,9150593986187239162008),(1802,8117553796212875042955),(1803,73148498539327906729353390),(1804,1117015867118993560),(1808,10671570977),(1815,87420973490310),(1819,79171347030041),(1827,842260551761551505),(1829,1089987120784138406),(1831,114852565058373787260248124)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2567410 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15cc69d87650981 0x303c1b588290a6a 0x7dc413854d132a 0x6ac53480a9152e) (w 0x7f410a8e4b1692 0x94c61682570562 0x252c13d87df1066 0x7340288645102a)) (q (w 0x19e445342158ffa 0x241c2bd8051106a 0x30b417282150aba 0x259c46e42538ffa) (w 0x854417882707f6 0x30e43fe88c106d6 0x94c32a85390e16 0x157448381cd00a2))) (q (q (w 0x2c3fe8c2d042a 0x8542ae8043189e 0x2c82129c7fd1296 0x30e4413428d8e0a) (w 0x99441887a9051a 0x252c15881ab1952 0x95c40b8259185a 0x23042bd836b04a6)) (q (w 0x1ff40e6855d120e 0x2cac0054253842a 0x8543fe807b00ea 0x1834307464584a6) (w 0x252c1588ca90426 0xb6a109c7fd04a6 0x21745018be70d0a 0xaec17987bf02f2)))) (q (q (q (w 0x99c4fa81ab1b6a 0x335402180450082 0x265400f80810d92 0x2dc43f482150426) (w 0x1ff40e6825319d6 0x30b434087a90c8a 0x18342b642138ffa 0x313c00f894b132a)) (q (w 0x1ff40e68cd50016 0x21d441442b184a6 0x1d541b58985181a 0x15ec65e8c5b051a) (w 0xa363d488310826 0x2c8215dc67f1055 0xa344ca836b12ea 0x854417805104b2))) (q (q (w 0x84c41887fd04a6 0xac43d48645104e 0x7341298ceb16e2 0x30b432282130ffa) (w 0xa3c4a542138ffa 0x99413481ab04a6 0x2a10ac2130ffa 0x85466a806719d2)) (q (w 0x1ff40e682530426 0x85634283ec8427 0x23aa146c0fd0fa1 0xe9418942b187da) (w 0x135c31c832a8627 0x1c5c2d183a503fa 0x4e45c5456d8b6e 0x1443a041398276))))) (q (q (q (q (w 0x183e19c87888277 0xfd231cc61b11f1 0x2e144c843f592ea 0x1916601800b0106) (w 0x162a32ac465091d 0xce437546798a9e 0x207c25e870e8d93 0x1c1630d82830f12)) (q (w 0x138626f84e112a1 0x154a3a0c2070f91 0x251c3a6828304fa 0x154e28d85390e82) (w 0x14142808b4f1639 0x1f7e61488328f93 0x1efa442c34f1425 0x6c0154891818e))) (q (q (w 0x3ae24680eb0f76 0x20ca3ddc4fb09a9 0x353441946178c2e 0x22c648488329157) (w 0x20ca45dcc5d1065 0x29440b348c18c22 0x11fe23f8948919f 0x279a46ec2490425)) (q (w 0x2e9441946738ce6 0x23e65df883291cf 0x299c5fd86691291 0x184614e88d70c22) (w 0x20c247dc87707d5 0x241e41b882f0c72 0x242640f80bf1005 0x12b42a18a131051)))) (q (q (q (w 0x2ba40b9867f106e 0x10142c345438fa2 0x3d448488328b0f 0x19fc41b83390fd2) (w 0x150e2a187d115d2 0x5cc484c4ad091d 0x26245508449121b 0x20dc3e880510a6a)) (q (w 0x20a248ecae90cfe 0x2ba40b9891d12ee 0x150c40a491d8fd2 0x249655988148a87) (w 0x341a496c9ed1061 0x2d0c70a493d84ce 0x1d42ec4953877e 0x2854499807306ea))) (q (q (w 0x2604419493393b2 0x117622e883292bb 0x20ca151c5f90545 0xa4c419428f851e) (w 0xa5614a88328527 0x20ca318c6311065 0x155c41946138c26 0x18de2fc86368aaf)) (q (w 0x1572477c8ef1065 0x1824419455d8bf2 0x183630688328c13 0xa82303c6071065) (w 0x17e423242a18bf2 0x18b6316883288cb 0x20ca22ac4551065 0x1184419446388c6)))))) (q (q (q (q (q (w 0xa6614c883288c3 0x20ca14ec29d1065 0x17e437d429b8536 0x258e50188328df7) (w 0x20ca2adc5f90ab5 0x2a9c41949759496 0x260653b883292ff 0x20ca4c6c9c51065)) (q (w 0x2bf441946658cca 0x18ce3198832932b 0x20ca4cccabd1065 0x18bc419499f94ce) (w 0x26c657f88328c5f 0x23a243ac8751065 0x2e7441948e98bf2 0x236e46d8832938b))) (q (q (w 0x20ca4e5cb9f1065 0x2fb441948c99192 0x27965d3883293b3 0x2d2214fc29f1065) (w 0x2b3c41949e98bf2 0x280e2fc8c2a93db 0x1332505c5f91895 0x2fec41944cd8bf2)) (q (w 0x25f64be88329447 0x20ca509ca131065 0x237c4194a2798c2 0x292e582883291bf) (w 0x20ca528cd631065 0x2dfc4194a539aaa 0x299e60c883294c7 0x20ca31ac6351065)))) (q (q (q (w 0x2f444194a6f9aa2 0x29ee663883294ef 0x20ca451c5f91145 0x17e470b4a979b92) (w 0x2a9e67e88329543 0x20ca45ac8b51065 0x17e434f4aad96ce 0x1cae2fc872a8d3f)) (q (w 0x1b1a55cc5f91c95 0x17e468146c78bf2 0x18ae2fc862a957b 0x20ca1e9c5f907a5) (w 0x1d8c41946778cee 0x280650088328ec7 0x20ca46bc8d71065 0x116441941438286))) (q (q (w 0x232e465883288b3 0x20ca36bc6d71065 0x2c744194acf96ca 0x5ee2fc817a95fb) (w 0xa1a4fac9f51065 0x17e45a942878bf2 0x207640e883295ff 0x20ca52fc5f914bd)) (q (w 0x3254419498b9316 0x2c765b78832960b 0x8ea325c5f90c95 0x11c419423b8bf2) (w 0x7ae2fc81ea808f 0x20ca2a3c5471065 0x17e45964a07940e 0x2cc62fc8ba8965b))))) (q (q (q (q (w 0x20ca42dc5f910b5 0x26d441945dd8bba 0x1c963928832936b 0x9d2599cd871065) (w 0x90441942758bf2 0x217642e88328483 0x20ca595cb2b1065 0x25c44194b4196ae)) (q (w 0x1d3e3a7883292e3 0x20ca1a7c34f1065 0x28c419471d8e3a 0x21604288328147) (w 0x20ca2a4c5f90a91 0x364419497792ee 0x2c0e581883281b3 0x20ca494c5f91251))) (q (q (w 0x1a2c41944398872 0x1b0e36188328d17 0x20ca03fc07f1065 0x17e412940d181a2) (w 0x17e62fc865484a7 0x20ca32ac7c91065 0x184441947c9910a 0x20ce48e88328c23)) (q (w 0x26820c5c8790315 0x17d45de4879832a 0x22166848cb68beb 0xcaa451c0511145) (w 0x22ca48eca2312ca 0xf1a459c05109ce 0x1bbc4824b4988ba 0x156c1d28ac9162e)))) (q (q (q (w 0x279c6078bdd09ba 0x1e1c16387a91052 0x256c0b880510a2a 0x14ec603832f00d6) (w 0x2f7c162832d1252 0x20bc03e88270792 0x123c06d81a08ddf 0x2bc15f814d14da)) (q (w 0x1bbc10e882e94db 0x11841088a6c8ddf 0x1bbc473829d1446 0xf2429d806b12b6) (w 0x53415f80c08ddf 0x123c05780db0902 0x36e16388288183 0x11820a6c0c10651))) (q (q (w 0xf24162845f01b6 0xf2416280da858f 0x36c14e814c81b7 0x1bbc2ce82c7078e) (w 0xf2429d895b00fa 0x288c23080c081b7 0x200a060c95b053a 0x1dc06d800b1942)) (q (w 0xc6206dc0710792 0x3f427383390f32 0x5365cc882a81fb 0x1ac3ad818d0f52) (w 0x1e1c07e87d1190e 0x249c29b871f0a2a 0xb1e06d88150a6a 0x1044269853f1055))))))) (q (q (q (q (q (q (w 0xdac1fd83f9074a 0x1ac24a848f0f52 0x20a408f898308be 0x14dc3868ab1058e) (w 0x2a44417807d104e 0x303a163c0db106e 0xce608f831988be 0x386448a861b13b1)) (q (w 0x20d4415848f0f7e 0x1f442fd89948793 0x1a041e481891352 0x20c43508921129e) (w 0x22bc39887270e52 0x25ac41583eb0822 0x1f441380db102a 0x1ea441b816f0eb6))) (q (q (w 0xf26247849700d6 0x532240c6a30ea5 0xa0c24087d1031a 0x1ea41e4844908c2) (w 0x20dc0b7806b0eb6 0x1f441380db102a 0xeb43fb882a829b 0x125c3768835122e)) (q (w 0xa0c24787530392 0x42c3a780ab0fa2 0x20dc19c8829029a 0x42e55880db102a) (w 0xb1a0a6c55713ad 0x42e06d8a910216 0x3602163cb99104d 0x20fc1d6c5390a9e)))) (q (q (q (w 0x5721e4c051107a 0x1e4c40240b7816e 0x209c53587d08903 0x12044064535905e) (w 0x2ff409a815a8903 0x14fe2be8c688a73 0x17ee401828303d5 0x20b44178dfb1005)) (q (w 0x1bb61418a608d47 0x1c7c48b85210899 0xd8c709444d8a6e 0x1bbe278860e8a43) (w 0x10fa398c19113e1 0xda450984a30cfa 0x1d4e46588ab07b6 0x1e6605580a90c25))) (q (q (w 0xc02402c23d0699 0x4340b743018572 0x22ae4c28aa4821b 0x3ca48ac4fd0285) (w 0x155c3ac4985876e 0x196e32d873293b3 0x75e0d2821103ad 0xb3a146c28d1051)) (q (w 0x2520ddc2d10376 0x2aea168c26f00a6 0x119c71b4a238962 0x20aa233c7bf1056) (w 0x20b20c0c7bf0302 0x62c59085630aee 0x145c4a3870d0af6 0xfb4028851b0a6e))))) (q (q (q (q (w 0x1ea420987fd0bc6 0x63c092872a8ac7 0x145a0c7c01d131a 0x200c3f0882d1486) (w 0xfb400e801f00a2 0x104c55887fd0bc6 0x63c4b980650f52 0x16d42cf8a3e831f)) (q (w 0x1c3412685eb07ee 0x145429b89470eaa 0x178c1f680510a36 0x17c3d484130ffa) (w 0x63c00580450086 0x19c20c7c9731562 0x235c53345178f76 0x59214fc29f0ce3))) (q (q (w 0xdac590416580a2 0x29860288b909487 0x20da535c9071069 0x36c3fe49f793ee) (w 0x29b62db83ac81b7 0x152a552c22d041d 0xdac5e34ac9880a 0x2d4e5e388909697)) (q (w 0x13225abcb7d18bd 0x262450444c980a2 0xfc024815696cb 0x248e0ca892296cf) (w 0x2dbe218819b0a95 0x1ff24fbc9f71029 0x156c4eb4b7999f2 0x2054333883696fb)))) (q (q (q (w 0x1f44415882f1062 0x216413088d88ccf 0x215c3d788551036 0x146c39989471012) (w 0xf601e8b3e8a37 0x50a399c9490c25 0xd9c282846588ca 0x1a2419883348f5f)) (q (w 0xa0c07d80f90f36 0x3e60d781b50dda 0x3ee2d1854d1181 0x34620dac5590fbd) (w 0x132198c1a905ea 0x1ae40468167027a 0x1bf435385370d52 0x11bc2f585bb0b72))) (q (q (w 0x8a026c2610726 0x23c00880990d4a 0x34c127816902ce 0x1d844a386bb0d56) (w 0x98428784c5009a 0x125c5c24023979a 0x34e5ba88f6809b 0x4f62ab86cd0f91)) (q (w 0xef45c2837d01a5 0xcd62558b8481a7 0x6aa2d1c67b0eb1 0x87431a8277102e) (w 0x12a213bc55713b2 0x17346d345bb8faa 0x18d411781aa8c6b 0x2e1443d89348c6b)))))) (q (q (q (q (q (w 0x2a3c2778abe8d13 0xe7c0d544ef8396 0xbac24943318662 0x1a962ab8685073f) (w 0x115435285571999 0xf7c1a7848e8d4f 0x2a353c6a70aae 0x26541c186ab88c2)) (q (w 0x12c33f86a50d06 0x2aba025c6a71362 0x26c402583670802 0x27b2025c6a50aae) (w 0x16a433f83670d0a 0x2a025c6a70096 0xe0c23085a993ae 0x1a942ab8683132a))) (q (q (w 0x59a025c04b0cfe 0x1a642d346a5820a 0x329a353c59d00a2 0x342415d4761951a) (w 0xeac25d87d106aa 0x16741038535106e 0x8f4139435587e2 0x3442ac4273805a)) (q (w 0x22ec04a8bbd0aee 0x1cac00e8017003e 0x46c08b831f0016 0x69c0d2834d0226) (w 0x1541b1824904e6 0x1a1433f81990956 0x69c449802c8a6b 0x664342853515c6)))) (q (q (q (w 0x1541b383630492 0x6ac0e2898c805b 0x237c19f83431256 0x1f266d983268a6b) (w 0x2b441de8b931515 0xc6618c87848fab 0x258a265c4cb1441 0x115c05a4809877a)) (q (w 0x21664e08a20816b 0x1efc3d481790fd1 0x1fdc487865c82f3 0x186c5da490f89c6) (w 0x20d44148837105e 0x2e141d08b729383 0x1c54680828743 0x1c0c1a749d98012))) (q (q (w 0x28aa381c5571426 0x1aaa4f6c369069e 0x313a355c48f15f6 0x70c0d54a2b8aae) (w 0x2a2e33e8b4719e6 0x143434d84e507e5 0xd8c33e8b4695a3 0x245c27288fa95c7)) (q (w 0x1904374877f07e6 0x5743e8882b108a 0x2a4407281710cd2 0x6ac2c881f903ee) (w 0x2a2c582857b15c6 0x2a5c14a80a50c32 0x11845a088b50c2e 0x2c290849711ae))))) (q (q (q (q (w 0xeec1ee867b0d56 0x173c4d883b507c2 0x27b4025836307be 0x28ac2ab86330e06) (w 0x1184581899482bb 0x155c51585a90aae 0x1aac23086c283ef 0x28ac0fb814d0016)) (q (w 0x183424a414d82ba 0x57657d838305d6 0x160c2b2838b0c81 0x7e61a2832a83ef) (w 0xe2e13d86191181 0x102c3528d9509c1 0x14dc34d850d0d72 0x19f42ef43e180a2))) (q (q (w 0x13860d2826b0bee 0x111a272c3991601 0x100c24580630952 0x14de0288a5a888f) (w 0x15965c284b31b99 0xfe42c1c70d15ed 0x2cec0fa80e88b53 0x7d605884ad032e)) (q (w 0x177e1a1821915fd 0x302a30bca5f16e1 0x3122319c38303a2 0x88453b85570092) (w 0x1a6e1108a548093 0x252355c2491281 0x21a2361c40504b2 0x14428a46e98a9e)))) (q (q (q (w 0x1436028850c8a2b 0x2bc205bc943016d 0x19946a947038892 0x2cac309859d0872) (w 0x11844e289990536 0x19960b88c868873 0x1dfe4be8a4b060d 0x7d4015839b178d)) (q (w 0x1184057402b9676 0x93e028824e908b 0x942126c0510499 0x1440b4425180a2) (w 0x59e028816682d3 0xb3a169c05105a5 0x14416a42cf80a2 0x1446028851085ab))) (q (q (w 0x299245ac0511505 0x14428c48fb80a2 0x14ce02885328a33 0x17524a0c05114b1) (w 0x14456f45d580a2 0x26560288c089287 0x1b4a35fc0510d7d 0x14436f46d380a2)) (q (w 0x1e4602887908dbf 0x1e523c4c0510f11 0x14469d479580a2 0x92e028824a9333) (w 0x11ca28fc0510a3d 0x144440447380a2 0x226602888989103 0x229a44dc0511135)))))))) (q (q (q (q (q (q (q (w 0x14445448a780a2 0x22be02888ae9153 0xa924f6c0511b75 0x14450242a580a2) (w 0x76602881d8940b 0x1e4a2d3c0510b4d 0x1443f1479380a2 0x216e028885a8fc7)) (q (w 0x1c3a525c05115c1 0x1444bd470f80a2 0x2096028882492f7 0x7ba0c2c0510309) (w 0x1443db41ef80a2 0x1036028840c8f6f 0x1f022a9c0510aa5 0x14438247c180a2))) (q (q (w 0x233e02888ce8e0b 0x62a1fac05107e9 0x144483418b80a2 0x18e60288638920f) (w 0xb1a377c0510ddd 0x14453642c780a2 0x183e028860e94ab 0x5aa28dc0510a35)) (q (w 0x144226416b80a2 0x27be02889ee889b 0x27321d6c0510759 0x14424049cd80a2) (w 0x29660288a6a8903 0x196a0ddc0510375 0x144011465b80a2 0x1a9602886a48047)))) (q (q (q (w 0x2b424e0c0511381 0x14d44fa405180a2 0x2fe0b080be8a6b 0x1e322efc1a90bbd) (w 0x60c1eb43118622 0x42e162810a8307 0xf5e5c28b3114d1 0x20bc3f480231055)) (q (w 0x8e44af40238f52 0x1041df89628f1b 0x2c9423a8c1294b7 0x282a52fc37d170a) (w 0x297c52d800900ea 0x26962cc89a494cb 0xcb460d8c1d034a 0x2d0c02188590656))) (q (q (w 0x4a434084d7143a 0x21661df8a5f14ca 0x2876031807302e9 0x1e3640a878d0fa1) (w 0x287650e80730fd2 0x254c1b18375088d 0x23d42014447877e 0x1434f844692a7)) (q (w 0xacc151469f94b6 0x32f40cf82dd02b6 0x4c42ae8b730aca 0xe40398475195a) (w 0x1a2449a844700c6 0x46403a869f170a 0x296c1df8009143a 0x1084415419f90b2))))) (q (q (q (q (w 0x20c43fe87a90046 0x24cc0318b570047 0x2164039802f0012 0x135c34480050e5e) (w 0x67e0cf8129077e 0x67a151c87d1429 0x2c8c4a9419f80ea 0xefc26b82ff09fe)) (q (w 0x200a0cfc041033e 0x2d5a17fc815103e 0x24cc0398009000a 0x15961518954888f) (w 0x100c2028b2d0a35 0x10c031800911ee 0x1a242ad89d708a6 0xefc4b184d709ba))) (q (q (w 0x1d43fe84470aca 0xbc011451b833e 0x1594223807300c6 0x258c03a855b13ae) (w 0x27dc3c44023877e 0x13743f186810df2 0x30c43508af70d72 0xdd41778023165a)) (q (w 0x156c4eb851b1646 0x67c00484d70d12 0x1cc02180750ffa 0x114c1df8963088e) (w 0x1fe2011c3bf09b6 0x67e3f787cd094a 0x2a011c0410045 0x91a177c0231b0a)))) (q (q (q (w 0x117426a437599be 0x111e2c18ad8877f 0x55a28dcc4d07f1 0x31344cd45658156) (w 0x31ba34fc8810b07 0xeac68285a1045a 0x6946d489a4845b 0x24d41e082230d02)) (q (w 0xd8c21285cb1b1e 0x15842f443c1876a 0x92e28a824b0eaa 0x36a42cd83630789) (w 0x1a1454a85290d06 0x2ccc12b855b0aee 0x72c0028843043a 0x3442a4807b003e))) (q (q (w 0x34ac12b40d194a6 0x72c4f480d084af 0x1f240d540d1800e 0x72c336822f15ca) (w 0x1d6446e855a8397 0x8740e58b330cfe 0xebc10540d181a2 0x82e51e882e8397)) (q (w 0x1ff20b1c07702c5 0xd2c0af43af80d6 0x31cc62f43c580a6 0x103c0f744258a56) (w 0x166e2db87928a53 0x17a6271891b06ad 0x30ba336c0ef02cd 0x1ff237ccb850a42)))))) (q (q (q (q (q (w 0x158430041fb83f6 0x1f3608086948f93 0x101c1fb83d106d9 0x1a4a3f1caf70e1a) (w 0xdbc1fd40c38186 0x230c1f983f890b3 0x20a408388149187 0x23de25f83f691bb)) (q (w 0x254248dc4e31409 0x1a946ca83e10932 0x184a1f0caf70d72 0x1ff214ac2950c62) (w 0x256c717407b80f6 0x5fc3ee463180ca 0x139c3e847b38f66 0x7243e847dd8f12))) (q (q (w 0x1a3634686fe8393 0x144237fc4610c25 0x6dc34f493390ee 0x366c6d0860092a7) (w 0x206c4ac8c3092ab 0x2254509481b90ae 0x11745b5889492b3 0xffc1f749a59426)) (q (w 0x2140bb43ff8802 0x2a1c3958af70e3e 0x2f1c573845b0892 0x1940b8816f01de) (w 0x20ba50ec079003e 0x20ac3d480851002 0x2cc424a48019052 0x20d252dc493147b)))) (q (q (q (w 0x12ac2bd89f1114e 0x19400e87690aee 0xe0c57d8497143a 0x229c58d88e8914f) (w 0xe0c003817114b6 0x1a140c787b2914f 0x5bc3b4810f0f7e 0x2874003817100ca)) (q (w 0x20bc20983528f67 0x20543d488311052 0x1a143fe83ed12e6 0x1c032876900ee) (w 0x5341a9c7b3143a 0x229c1c1849508ba 0x1336266816e8f67 0x7f439583b70b65))) (q (q (w 0x251c34283ed049a 0x229e3b484a91862 0x1ff400e83d30511 0x1a141f68b1b00ee) (w 0x156c4538c31128e 0x7c24980770ffa 0x2874032876902e2 0x1f421e9c72b0f66)) (q (w 0xd4a0bfc7a902fe 0x25fa042c3d3010a 0x2a9c25584a30ab2 0x19fc0428a1308ba) (w 0x1ecc1e980650ed2 0x188c5a14085943a 0xd4e04288a515d2 0x28540b9837b178d))))) (q (q (q (q (w 0xd4e042835309fa 0x1ff405e802d1341 0x1c04a80671126 0x12a402a84a30d0a) (w 0x152c256817302f2 0xdee042817106a6 0xf4e02a84b50f8d 0x2d421bdc01706f5)) (q (w 0x15dc26782890ab6 0x740038ae713d2 0x30c44a387fd003e 0x964033811b14a6) (w 0x2ba444a8055012a 0x317c452802502e2 0x2ef2144c08506f6 0x133c1f782890be2))) (q (q (w 0x254259835315ce 0x5c4574889500aa 0xdec62f88a5004a 0xd1c4834289810a) (w 0xcbc0428ae9130a 0xe942938830896b 0x28a43868b831036 0x9c425a880515ee)) (q (w 0x56c05c823d0356 0x1ff4413828910f2 0x254033806904b2 0x12c444a883500aa) (w 0xd4c52981710966 0x229462f802515d2 0x1072144c08506f6 0xd4e04a815b03e2)))) (q (q (q (w 0x20b2144c2891805 0x19c3fe82590fc2 0x57a1bdc08518be 0x2e42b88a850602) (w 0x12cc16882710356 0x1540b88025012a 0x12b462f8ae9112a 0xd4a180c0851806)) (q (w 0x200c59982e1026a 0x142fa857706f6 0x1cac00f801d0966 0x1ebc18088930512) (w 0x254003806915ce 0x1540b8802500ce 0x12b462f8ae9112a 0x1f1a144c0851806))) (q (q (w 0x1ff4449802d017a 0x128c003809500ce 0x1a140bc80551a16 0x5c44528c030952) (w 0x5c042828902e6 0x5e45e38c5e802f 0x31d205ec01b010a 0x2f401288a50efa)) (q (w 0x6e00b80850036 0x124c05ec36b0b51 0x128c4138017080a 0x2140bc8c750862) (w 0x12b46014289802e 0xbfc3a942898512 0xd1c0d5813505ee 0x57c077832f0572))))))) (q (q (q (q (q (q (w 0x5c406f83c502ae 0x21ec5748007000a 0x1a1c44a83e711a6 0x5c62f84a70876) (w 0x2144528c030966 0x303441440df8512 0x20bc09acaf70e1a 0x1403382230b62)) (q (w 0xd2c5b6882718be 0x234c2028145068e 0x317c21d868707ca 0x2294574817101ca) (w 0x20b409d8830828b 0x186431b8607175e 0x39405c81450cea 0x6c0b8848901be))) (q (q (w 0xe7443d849715d2 0x22541f288cd106a 0x317c253843b0d0e 0x229460184b3002e) (w 0x5e5738289010a 0x2c0200dcae90e42 0x2ec43f0882d0b1e 0x109404a87fd04b2)) (q (w 0x2c02781710876 0x22940148ae9002e 0x277a042c2c518be 0x9641fc85ed06d6) (w 0xe5424940df812a 0x214418840f01be 0x19ac57b87550e1a 0x13c40a81711056)))) (q (q (q (w 0xa457480170016 0x2164138c5f114a 0x16c40a8881b0ff9 0x8fc168806104b2) (w 0xde417d8095046a 0x124c07688f50356 0x214401857116ba 0x141444a850102e2)) (q (w 0x22945a18029009e 0x2c00d802318be 0x2aea042cae9002e 0x2140588b43112a) (w 0x2ba4452801b0a0a 0x145c41b401b98be 0x216574845f022a 0x171206fc1f101d9))) (q (q (w 0x21600d8017010a 0x248c0ad80b91009 0xa45f240e5809e 0x4ba0a2c5051686) (w 0x2bc0a281590566 0x11400580b108be 0x2ba4452801702e2 0x21448f865918be)) (q (w 0x6e00b8ae90036 0x2962042c0170015 0xfc0ad80af865e 0xefc341867f09ae) (w 0x32b40b886850232 0x150c00d808509fa 0x21622f890c807f 0x117c04284fd15f1))))) (q (q (q (q (w 0x24fa00dc01b007e 0x6e00d8e21002e 0xdac1fc871b17e9 0x196457b870d092a) (w 0x2ac077881f13ee 0x93a01fc01b0266 0x1c344a383f90d86 0x15c042caf71862)) (q (w 0x71c071836b0356 0x1b9c5948495035a 0xfc40188e51926 0x1ac3fe881502e2) (w 0x1b42478895104e 0x116c00d81330156 0x22841fd403f8302 0x12541b58af70e1a))) (q (q (w 0x209c01f88f90e9e 0x4cc055845b00da 0x20ba01fc01b1052 0xfc415405786aa) (w 0x116c02f817102de 0x123c22b800a807f 0x5c332800a81c7 0xfc086c171021a)) (q (w 0x4660bf87be807f 0x24240b780411469 0x6c08681710232 0x38c63a410d807e) (w 0x46625680e3802e 0x1b40a184cd1211 0x5c425681190a96 0x50c266848e8233)))) (q (q (q (w 0x2aca097c1710a96 0x2a447c88151316 0x25ac01681330156 0x50c342867f0952) (w 0x464097806b0ffa 0x20d43ee8836805b 0x321c4fb806b9052 0x20da08cc1710cfe)) (q (w 0x20543e888350c1e 0x2c25581188267 0x1b400b812f005a 0x38e2a280e2805b) (w 0x43401f801b005a 0x2962016c10d00be 0x55c19786fb05fa 0x115423d803b048a))) (q (q (w 0x2400d8171091e 0x1a0c027802d02e6 0xb40b9867f0a12 0x10d42548c75087a) (w 0x2ec0208922807f 0x150c01f8c750a12 0x335a01fc0e3005a 0x5c0b88b3b03ea)) (q (w 0x2d2c590405f895a 0x20c43d48af70e1a 0xfc41381790d0a 0x2ac1a4403f805a) (w 0xfd441740e39676 0x46622a848a821b 0xda41f18cd302ad 0x5c459d8abb0126)))))) (q (q (q (q (q (w 0x101405e412f8162 0x55c0558495104e 0x4bc44a887b07ce 0x2ba445281710162) (w 0x4be016803f18be 0x2eda0a2c01b1479 0x2ba4027815996c2 0x2d940bb417f98be)) (q (w 0x1ae40b541779192 0x200c57b86eb0592 0x20d441681511102 0x6045c781768303) (w 0x20540a2817f065e 0x1fa400d88dd1056 0x4bc005843b1062 0x12c424b8c5f002e))) (q (q (w 0xfc45284b310f6 0x26c40864145805a 0x101405e8144821b 0x6c2fc40bd904e) (w 0xda41ed83e5021a 0x10141b58395070a 0x4bc00d88271052 0x2f424980bd002e)) (q (w 0x43633e81de817b 0x6c0b88b6102ad 0x5c097c00b009e 0x4340168c5f15d2) (w 0x2ec1b389a90036 0x10fc0168ae9114a 0xfc05e836506ce 0x229423c88d2807f)))) (q (q (q (w 0x2f601f802d18be 0x138c086cadd0549 0x20ac414867b106e 0xb43f4801b11ba) (w 0x20dc54d89c0828b 0x2f920bbc82b1052 0x2bbc01d815f0126 0xcbc2da81fd02ee)) (q (w 0x200c17f85e714fa 0x51441a81510afa 0x145457b87550e3e 0x20ac46e8831017a) (w 0x6c00b81710fd2 0x10b42198815080a 0x20b457488d30176 0x317c2138895170a))) (q (q (w 0x24e016803f114a 0x265c0fe86bf147d 0x237441688370f16 0x2d9c19787e9102a) (w 0x2f6c05d803b048a 0x2e1400581310cfe 0x5d441884ad00be 0x10bc211842902f2)) (q (w 0x101401f80930862 0xb400d801702e2 0x152c43e8bda8077 0x317c0ba84ad007f) (w 0x150a02fc17102f2 0x5c42a5887d17b6 0x1ff2049c02d0076 0x237408640bd80de))))) (q (q (q (q (w 0x6c41484dd0fd2 0x207c3144145805a 0x19d434b832f0ee6 0xb9c17485b50462) (w 0x227444085e70c32 0x19f44188bb30afa 0x138c26f852d106e 0x4343aa87770a5e)) (q (w 0x23740de88030a2a 0x205400b87e91056 0x20b441a801b1052 0x24e0a2802d0126) (w 0x27120bbc0ef14f9 0x200c17281b7188a 0x5c405889cf01d2 0x20aa0bfc7fd002e))) (q (q (w 0x12b441a8017033a 0x15341ef41818126 0xdac1ac856b03fa 0x6dc299873d1742) (w 0x7d44e6882e83eb 0x251c0c08803036e 0x20b440a87fd1862 0xec25884a706d2)) (q (w 0xec02f806f0126 0x6941a64093805a 0x14e40378273034e 0xd8c285805500c6) (w 0x604254803e8303 0x22940b9867f0d0a 0x6c0b8805f0126 0x20b201fc03b005a)))) (q (q (q (w 0x24e30d8641132e 0x13744148c330ae9 0x35c2a588211bfa 0x1c7c3bb8093092e) (w 0x5c430d8af70a2a 0xf4c59b40d78d0a 0x1542308b6102ae 0x152c25184a912fe)) (q (w 0x6c2ac80d70286 0x19fc3df8837104e 0x5e40b981710076 0xb441a803f114a) (w 0x696289815681af 0x15447c800b16c2 0x50c2a584a30952 0xec01f801b002e))) (q (q (w 0x22940bc817302e2 0x16d450241f5805a 0x152c0b684dd0447 0x14543bb8093092e) (w 0x20d406b81f50ab6 0x5c4452867f106e 0xfc01d802d0036 0xe6c5f28abc8127)) (q (w 0x22dc1b189f30926 0x5c4256854b0cfe 0xfc01d801b002e 0x246c41540d78126) (w 0x2abc1b18ce682db 0x5b42da855b002e 0x20a441a803f106e 0x20aa0fac0d70036))))))))) (q (q (q (q (q (q (q (q (w 0x754300830b0a3e 0x1d944f1882f0a9e 0x75641a861b1412 0x17dc136826f19e5) (w 0x125c320857b0d0e 0x317c2ad803b03ea 0x5b40ea85b50c36 0x14543bb8837106a)) (q (w 0x20a401f8827105a 0xb406b88150036 0x153c5868a9283ab 0x12320fac5330e7a) (w 0xd8c005838501c6 0x5c42d68aaf0776 0x38e62f8ae9002e 0x38c2da8a751055))) (q (q (w 0x156c2be81f5105e 0x20b428a8755106a 0x24c06b81d5104e 0x20c400d802d007e) (w 0x16d45b183ee81c7 0x20bc2a783ab0b42 0x317c02a88271052 0x15944fe41f595d2)) (q (w 0x173c657800b0162 0x2254577805503ea 0x75433e80e30962 0x317c4168a0913c6) (w 0x5c42ad80d715d2 0xec016801b002e 0x1a1a06bc093007e 0xeec1f785cf0b96)))) (q (q (q (w 0x20bc4ed87e881c7 0x2bdc38f889501c6 0x392071cc5f009e 0x7c45b081ab1bae) (w 0xe6c07680951822 0x11240718493070a 0x50c01d817113fa 0x209c00d8829102a)) (q (w 0x24c47c800b009e 0x35c4198017007e 0x50c52b802d18be 0x5c401f809301ae) (w 0x39201fc03b0036 0x24e027809516c2 0xa42598b5719cd 0x19ec00b800b0126))) (q (q (w 0x317c452801b15d2 0x5c401d803f0d06 0x18c0a34093805a 0x5c005809318fe) (w 0x22942598c5f0036 0xfc33d802d0d06 0x30c4372817e8127 0x124c55d838500de)) (q (w 0x20b425980930162 0x22945748c5f102a 0xb400b803f0d06 0x8dc4a08a3e807f) (w 0x2ac0aa82b90356 0x123c07480270892 0x20a405881711676 0x1dda049c8270036))))) (q (q (q (q (w 0x17dc2bd86410a2a 0x186c343826d092e 0x12cc0448835106e 0xf7434481430126) (w 0x2bbc1b4805507d2 0xb400d801717b6 0xfc4d480090076 0x11ac228409389ba)) (q (w 0x278c24184c70b42 0x16d457b8a090e3e 0x20bc1e583ab07de 0x25c004855f0e9e) (w 0x35e413882901de 0x207c401894b0111 0x205406b832f002e 0x57c07780a91756))) (q (q (w 0xda4049805502ae 0xb400d81711446 0xfc4d480090076 0x12b401540938162) (w 0x5c0b8809318be 0x24e0168543005a 0x5c42a5853d0a85 0x2a601f803b005a)) (q (w 0x1ff206bc0610ff9 0x24c09740e384da 0x2a462f8ae9002e 0x252074c145005a) (w 0x206206fc02701be 0xda406f81ab0486 0xec0b8849306f2 0x24c005804f007e)))) (q (q (q (w 0x2e40a28c5f002e 0x2a457480e90176 0x13c0a28159005a 0x2a45748c5f0016) (w 0x24c016801b002e 0x103c205823281bf 0x253c225882b0b52 0x266450482a50756)) (q (w 0x12540aa836b01de 0x209c26e817101ba 0x20dc30d8b970d12 0x20d457484b115de) (w 0x21206ec4ad0966 0x23740b5844d0022 0x1ae41b587e91056 0x1843fe8af7092a))) (q (q (w 0x209c0a1846501ba 0x56426e8b970d12 0x12c4253803f02e2 0x12cc41a801b1052) (w 0x5c049800b009e 0x37c2568c5f15d2 0x2e2c41b40dd805a 0x3a657484dd15de)) (q (w 0x16d42e7875d105d 0x3a41f785e101ca 0x5c450489e3129e 0x317c574804f102a) (w 0x16d412c86d481cb 0x29dc1f785e1105e 0x209c3fe80e50286 0x114021806116c2)))))) (q (q (q (q (q (w 0x205401f803b16ae 0x12c41b4801b1052 0x13c2598835094e 0x2ba400b80930016) (w 0xb406f84ad18be 0x5b2049c0dd065e 0x1040d240dd8b6a 0x39610989f081bf)) (q (w 0xf2c1f782430bb5 0x92407285110096 0x60406f85390112 0x128c68580550d0a) (w 0x12a441b8835092e 0x5e4341867f0152 0xfc04988a502e6 0x5c400d802d0076))) (q (q (w 0x28bc510401b802e 0x2ba408d8a66805b 0x50c0ad403b8036 0x5c408b8063009e) (w 0x2c4422403f8036 0x5c00588ef0226 0x24e57488a50036 0x2ba404981171789)) (q (w 0x3240c340a98036 0x1b4416a868f0d7a 0x83c1b786e50d9e 0xd640428c310452) (w 0x1ff441681b70fc2 0x33c0b8806114ee 0xbc0458137114a 0x167462f8ae9009e)))) (q (q (q (w 0x9c054827b008a 0xd0c19f88270356 0x2294184803f00c6 0x200c1108c5f0076) (w 0x2ba404981171302 0xde4416403f8036 0x22541b487e10746 0x2541f7825903e6)) (q (w 0x1ff429a880302e2 0x9c58a80bb00c2 0x2edc1a1833f0356 0x2400b8b570286) (w 0x24c02781170076 0x317c452801b15d2 0x253c727882a80c3 0x1842028c0d0e0e))) (q (q (w 0x20bc41488310bb6 0xd0c1978827007e 0x50c5db8347106e 0xec004801716ae) (w 0x317c049804f022e 0x25201fcae90036 0x9c01f843b04e2 0xd0c19f80bb0356)) (q (w 0x2d5c0a18bb7162a 0xec452801702e2 0x13c00d81170012 0xee62f8ae90126) (w 0xfe05c833f02a9 0xea030c0430125 0xee0498061008a 0x2c08b82170655))))) (q (q (q (q (w 0x5c40298343158a 0x2ba4452801b002e 0xcac00d405398be 0x18e138843680c3) (w 0x18fc58380dd1051 0x18c4188639105e 0x12c42598895106a 0x9c08b803b02e2)) (q (w 0x317c45280530356 0x6c1a38837065e 0x2cb401d406395d2 0x6c57481170012) (w 0x317c02981ab16ba 0x1840318171114a 0x22945748117007e 0xee02181710036))) (q (q (w 0x9c44481f1146d 0x2c401f81570356 0x5c401d800b0226 0x2ba4452801b002e) (w 0x2d201dc05318be 0x9c1b481ab0522 0x2f9408980b11576 0x13c02a800b112a)) (q (w 0x2ba462f80530076 0x6c00b8171114a 0x2cc0148bda804f 0x2b4053854b01ce) (w 0x26a42478c750156 0x12b433f801b02e2 0xa601380170016 0xa40ba802b0015)))) (q (q (q (w 0x9c00b8171095a 0xae26e87888053 0x118422b8c750a96 0x3594194832f091e) (w 0x1a0c41a801b0226 0x5e433f883702e2 0xee013802902e6 0x20b45e78a690111)) (q (w 0x184c30d813b120e 0x2ff405380a5065e 0x12a452480550f8e 0x20c401d84971a16) (w 0x20dc00581131aba 0x1a0c342867f106a 0x5c4014817302f2 0x5e013801b002e))) (q (q (w 0x13c2518d0b0349 0x55c23d8c748053 0x21f4232403b8a96 0xec5ed84fd0a12) (w 0x13c014803b891e 0x33c0b98179022e 0x24013801b02e2 0x13c01d4029802e)) (q (w 0x2400d8171022e 0xee01384ad002e 0x1a6c59682230df5 0x186c44c882f0442) (w 0x1a0c34288351062 0x19fc41b80090036 0x20cc3f480bf002e 0x9c01487bf0076))))))) (q (q (q (q (q (q (w 0x16d467f403f89ba 0x20a42738483140a 0x13e0048b2d0252 0x20bc52c81411131) (w 0x253c09c804f0442 0x186c57b8a090e3e 0x1a0c4188827106a 0x1f4401f868516de)) (q (w 0x20dc01d8833017e 0x1fa400b801b0cfe 0x9c01487bf095a 0x2bac44b8c1e8077) (w 0x86c11087fd105e 0xefc09a403f83fa 0x104c4178907122a 0x1a0c41a88310f52))) (q (q (w 0x209c01f832b065e 0x9c342867f106e 0x6c01d8175022e 0x2894024404f802e) (w 0x1c243b2873d125a 0x124c1b583f90e0e 0x9ec027869b0a9a 0x12b43418835065a)) (q (w 0x20c43d48413022e 0x19fc41b8827007e 0x9c34280290f7e 0x6c00b803b02ea) (w 0x1afc01e882e807f 0x2ec4cb8b6702ae 0x4c42028541105a 0x20dc01f805f170a)))) (q (q (q (w 0x1a1408b867f1062 0x1efc256803b02ea 0x9c00d81710052 0x63c4184017802e) (w 0x6c00b817112b6 0x18c422d40278d0a 0x9c00d801702e2 0xa42e384668053)) (q (w 0x5c400d8017004e 0x2fd428d88ae802f 0x1c3400b882b104e 0x11740f7401b95ee) (w 0xa61f085d4804f 0x169a01dc45d0d15 0x1ff201ec033006a 0x8443fe403f84ce))) (q (q (w 0x14e16187fc809f 0x17e41589010fd1 0x59a030c2770ff9 0x13742864063807a) (w 0x2264b687fc810b 0x3112045c0ef12f5 0x24e2bd8647115a 0x218a052c26703ad)) (q (w 0xe9a053c83d115e 0x290c2b140a98836 0x2bdc38688310f52 0x1ff41f6824f035a) (w 0x67a058cc31128e 0x29e41f040b3999e 0x2e60fe878a816b 0x2e1205dc04d0a19))))) (q (q (q (q (w 0x2fe2ab8b4d069e 0x33e2bc81ad1399 0x2dcc24b81ad0125 0x1a42049cb851872) (w 0xdf42dd40dd9b2a 0x209441440df970a 0x5c073c81501cb 0x7f42da895c81d3)) (q (w 0x101c27684c48227 0x14c4202808a822f 0xdf449a84970962 0xef437c808b970a) (w 0x4c634482ee825f 0x20dc24c861b0465 0x1374283850d06da 0x1c9c3c384d714f2))) (q (q (w 0x233c3c6866b01de 0x209c41a88150b3a 0x4d62f1882b01d2 0x4de0098bd706e5) (w 0x1c9c3868a7907f6 0x233c59e866b15ee 0x2bec2924139904e 0x94c02f88950283)) (q (w 0xe941db83c30272 0x3a42af8161026a 0x4f44158835102a 0x32b40a0413581d2) (w 0x137435c895f0fa2 0x22bc1b68af7092e 0x20ac5fa881501d2 0x4d641381351062)))) (q (q (q (w 0x3a409a812f1055 0x22e1de808a825f 0xfdc1fd8389026d 0x13f438684d7074a) (w 0x233c3c68af701de 0x4bc074855f167a 0x2e2a09ac827102a 0x13f427d890513ee)) (q (w 0x4de29584bb09ba 0x264c08a87ab0015 0x1f442a68a1909aa 0x1d5c18b86010892) (w 0x4dc33f88370c36 0x30c43c387670d42 0x3a4097866b0a66 0x20544018283106a))) (q (q (w 0x53409a87fd04a6 0x45600b812f01be 0x4be0ed801118b1 0x4d61ec8b590c15) (w 0x3fc475812f1399 0x94c4678b3d0206 0x251c413855f058a 0x1264600412f9862)) (q (w 0x4e608b8a790dfa 0x190c62281e10375 0x1d0409c86cb1aee 0x4f6141861b166a) (w 0x1b8c09788030e36 0x1c9c3bb87870a66 0x20d441788270a2a 0x5062af8115102a)))))) (q (q (q (q (q (w 0x4d40a2c95f09e9 0x20c445784450932 0x4bc401813d0282 0x3a425d855f14f2) (w 0x20bc41a88150aba 0x1d5439388271056 0x1ae428a87870eee 0x14cc3718af70e1a)) (q (w 0x2a09ac017022a 0xe0409ec0231386 0x23f20a3c55d0283 0x27c41d38895080a) (w 0x3a45c28093092e 0x205409a81150aba 0x51c401882b106a 0x5c08a80e9026a))) (q (q (w 0x4d622e8a688127 0x51e4f283b90015 0x2b0c0a38a0d1685 0x32c0b4415588ba) (w 0x16fc30c80fa82af 0x2a07dc203166a 0xadc3e84159955a 0x24c33e815513ee)) (q (w 0x20bc40a820701d2 0x9a0aac213022a 0x3a4049815517ea 0x4d400b88271056) (w 0x1a520aac0e90126 0x57e26480cb0192 0x111424c8b0f0289 0x20dc33e8831115e)))) (q (q (q (w 0x15340e5815f0272 0x20bc40a84bb053e 0x278c57b86b91006 0x1c9c4138a791412) (w 0x3a404980170a2a 0x5544158115106a 0x24e0748093026a 0x19fc04941458d0a)) (q (w 0x2054097882e82ab 0x336c57e412f822a 0xb7a0b5c4f709f2 0xa6c3cc85dd0dba) (w 0x11641df81470256 0x55422e8ac302d6 0x3a40978093022a 0x3a2095c01702c2))) (q (q (w 0x4ac08a855d0282 0x4ae074812b026a 0x102427983d107ed 0x11244998d770e46) (w 0xc5c3ab833708d6 0x19fc41b8a591632 0x14ac07484bb0506 0x20bc41a88150126)) (q (w 0x14543c38803104e 0x14cc3b38af70e1a 0x4ac08a8c310d42 0x1322097c1451062) (w 0x4bc4bb88031122 0x4ae095809301d2 0x4ac2ae81451b99 0x3444465412f822a))))) (q (q (q (q (w 0x3a40978b8502d6 0x24e00b812b0126 0x1a7a074c4490625 0x2ae43b581ad05ca) (w 0x4ae2a489fd157a 0x4be3aa84991759 0x111453c84991615 0x8ca0a2c40f115e)) (q (w 0x105c45a8499093a 0x51e28a878709c6 0x179a0aaca731ad5 0xbc20b0c3cf0b72) (w 0xc3c11585d501ba 0x79c2d083ad006e 0x37615585330e7a 0x5b607784d711b9))) (q (q (w 0x17540d180c50185 0x37401b830f0456 0x1cf40f385a1075a 0x392061c2ab0a66) (w 0xf6438040c5948e 0x10141b683a70bce 0x159c1b58015018a 0x20d4418857d125a)) (q (w 0x1cf428a8755105a 0x56413882b0a66 0x1be46e806f0f1d 0x20a446e85fd0ae5) (w 0x16bc1d283bd03fa 0x2bdc38f88150b5a 0x1ea40378166818b 0x3142da85e70842)))) (q (q (q (w 0x20ac0a28827002a 0x20c42be88150ab6 0x1d54393882d106a 0x1c6c57b86b90a2a) (w 0x20dc33f859d0126 0x3274074816c802b 0x237407a87d10a0e 0x14cc3b3881501de)) (q (w 0x59c037ca0913c6 0x1ae441b8699105e 0x56049801515ee 0x1124186802b09a9) (w 0x1d9c30d86df0c02 0x1352015c0ef0a66 0x197c26e830d153e 0x376077861b140a))) (q (q (w 0x57c00681bd1005 0x31441381390d2a 0x3fc01580dd0b6a 0x20d440a855b0206) (w 0x14543c38727002a 0xae04985330ece 0x1bdc0d181dd11c5 0x190c3208497093a)) (q (w 0x13b427483370f06 0x2054502865f11e2 0x14543c387770c36 0x1a52062c5330e7a) (w 0xac0b340e9850a 0x5430d81471052 0x167457b86b9106a 0x233a015cce50bc6)))))))) (q (q (q (q (q (q (w 0x200c0ce800d1b12 0x170c4a886fd1aee 0x31459c8499093a 0x344c2be8755102a) (w 0x20c409d85150eee 0x5430d8093105a 0x161c2a5416d906a 0xa0c140890305e2)) (q (w 0x112417687570f7e 0x37426a85c10b86 0x237407a81370fa2 0x1d5430d881501de) (w 0x1d9c28a87870eee 0x59c41584970a66 0x20c409d8d1302da 0x5430d882d0056))) (q (q (w 0x1ae428a8777106a 0x1e0a015c09315ee 0x21dc1f5864109d2 0x1c9c41680c50b7a) (w 0x1e1c30d8b350eee 0x112440a82810a2a 0x1a6436f882f19ca 0x5430d802b03d6)) (q (w 0x30a062c093106a 0x20c452c8d130b6e 0xac34c882f018a 0x1454504877713c6) (w 0x1964049882d102a 0x5641a80150c36 0xae20788f70889 0x2202061c4dd077d)))) (q (q (q (w 0x284c4fd849705ca 0x117451940c588ba 0x3d6556802301bb 0x4de49d84971425) (w 0x1ff209dc4050ea1 0x125c086406780ce 0x1fda0b6c4e3116a 0x262439384850c2a)) (q (w 0x5ce27186b50d66 0x6aa0bac89510fd 0xb74170828f037e 0x39c00a80a282f3) (w 0x22bc097836c82ff 0x1454393412f8a2a 0x11cc4184137826e 0x196450984970cfa))) (q (q (w 0x39c41688350076 0x24c0bf8559002a 0x3d607a829e8303 0xa7c34280c51061) (w 0x60441580f5105a 0x20d4073817f0ab2 0x198a00ac093002a 0x2c2a062c483138e)) (q (w 0x5207ac35f07aa 0xbd45274015802e 0x606455872682ff 0x36e20c3c1d11a3d) (w 0x1d8c3fe419f85f2 0x124c2298c3c834b 0xd5c3de41bb891e 0x31c5c284b30f86))))) (q (q (q (q (w 0x75e44a81ba83ab 0x36f20edc55d1b99 0x316c59081ad0af6 0x112426c41dd849e) (w 0x1804236844e83c3 0x10545cd41e78c0a 0x212c0b6886683df 0x7ce24c8b8c83e3)) (q (w 0xdb20fac0cb0991 0xb5207ac41501ea 0x2a2101cb3d1a82 0x11ac28640a9893a) (w 0xab4387844f08d2 0x31140ff81e30346 0x15440db83590fc2 0x1a4c39b871503ce))) (q (q (w 0x41c14180cb17ae 0x1d9c37180ff0206 0x1e3c4de40ff8a66 0x3fc3fe820305aa) (w 0x167408385330dc6 0x3fe141855b0ffa 0x32c064868d06e1 0x8a434983208207)) (q (w 0x32c1ac87e10066 0x1d5407a41078192 0xd429340f58a2a 0x355c4ac403582ce) (w 0x21624b808483c7 0x51a101c20706b1 0x360c3fc41478c36 0x8463f687a30fea)))) (q (q (q (w 0x23f41d983e31195 0x5de0fe8176842f 0x88e4c18b2f0015 0x8c66678b1306d9) (w 0x154439b8d771265 0x1d5c30083370892 0xa0c2af861b0e0a 0x2732119c5330ece)) (q (w 0x3e6618894701f2 0x11cc24c80f512a1 0x1c942ac40f58152 0x13c45e94235853e) (w 0x1f603e87fc846f 0x26ba11bc5b7046d 0xfac1d384dd0276 0x169a09dcaf7122e))) (q (q (w 0x1d9c30284491a5a 0x6143e9423f8a66 0x6163dc87a1158e 0x61470284f10f3d) (w 0x1f2432141859496 0x916141861b188a 0x94e299873d12a5 0x1c603889830a75)) (q (w 0x1ff2133c33b1729 0x8743fe41bf837e 0x73e0e787fc843b 0x1ff20e0c1c10ff9) (w 0x1dc3fe426d91da 0x20e124808280ef 0x1ff2137c2491115 0x924112426b84d6)))))) (q (q (q (q (q (w 0x86e10d87fc844b 0x1ff20e6c1cd0ff9 0x1d43fe425584aa 0x70e0e187fc80eb) (w 0x1ff2134c2690ff9 0x924441426584ca 0x9ce12489ac84e3 0x1ff213bc24916a1)) (q (w 0x280c3fe4285931e 0xa3e1248a0a8513 0x1ff20e9c24903a5 0x32a43fe42a5980a) (w 0xab656987fc8557 0x1ff2159cc970ff9 0x210c3fe42b79562 0xb2665587fc8587))) (q (q (w 0x1ff2168cca50ff9 0x326c3fe42d59a7e 0xbb66b887fc85bf 0x2a82178cd350ff9) (w 0x9244c842f58492 0xbee1248b2885f3 0x1ff217ec2490f1d 0x924544422f845e)) (q (w 0xc0619287fc85ff 0x1ff2185ca8f0ff9 0x92400c430d957e 0xc3e36b87fc8033) (w 0x1e72189ccc30ff9 0x1eac3fe43178492 0xc9612487a68643 0x1ff219dc6510ff9)))) (q (q (q (w 0x9243ba434991a2 0xd3612487848697 0x1ff21a7cbeb0ff9 0x2c5c3fe43118622) (w 0xd5e4a687fc86a7 0x2a7210fc21f0ff9 0x2a043fe435f8492 0xdc644687fc86cb)) (q (w 0x1ff215ec2bd0ff9 0x9242ec437b95ca 0xe163bc87fc8703 0x1ff21c4c8170ff9) (w 0x3643fe439592e2 0xe6e3ac87fc81b3 0x1ff21cec4770ff9 0x9043fe43a38cee))) (q (q (w 0xece49e87fc8483 0x62a1dcc2490c89 0x1f3c3fe418b8492 0xf164b287fc8777) (w 0x1ff2052c0a50ff9 0x42c3fe43d1923a 0xf4e2d187fc8217 0x1ff21eac6350ff9)) (q (w 0x92418c43db89de 0xf7612489d88633 0x1ff21efc4e10ff9 0x9241e043e38c2e) (w 0x58e0b187fc8783 0x1ff2058c2490161 0x95c3fe40d181a2 0x3fe12480fe84af))))) (q (q (q (q (w 0x1ff20cfc19f0ff9 0x5e43fe412b8256 0x9262a487fc82f3 0x231a038c0710ff9) (w 0xc521f2c2fd0e06 0xb9c4aa81ff066e 0x144437286a10ece 0xc561418c310a66)) (q (w 0xcdc07d827b0f35 0xcde00b812e81f7 0x1ea21f3c0150fd1 0x179c21083e980da) (w 0xfae2be85af0b6a 0xfac0fe835900f9 0x20ac418866b0eaa 0x156c1f38815105a))) (q (q (w 0xcdc41343eb906a 0x20b4415883117ea 0x20d41f586590b3a 0x1cf42aa43378cfa) (w 0x3d62be853301ea 0x6dc00b86590b3a 0x20d4415883100fa 0xcde1f38337105a)) (q (w 0x20c45fa812f104d 0x19642ce882d1056 0x19f441a8017066e 0x5d219bc687025f) (w 0x444404417588f2 0x1efc24f89ed0276 0x20ac12283c102ea 0x30c437285150eee)))) (q (q (q (w 0x205441b85330ece 0x51c17e88288277 0x5d21f5c59d0ab6 0xb1409d89f10782) (w 0x178c1f3807d07d6 0x20dc415882d066e 0x2a1c4f8413b825e 0x51c12287d11052)) (q (w 0xcdc2f1859d0dde 0x14543bb882b105a 0x14cc3b38c310dca 0xb1440a812f106e) (w 0x23e415b433787ce 0xcde09d83e7066e 0x15a41ac85851ae9 0x26c13e869506de))) (q (q (w 0x30c437282cf05a6 0x308c0db85330e7a 0x35dc0ff835884fb 0x1c9c09c833704fa) (w 0x20dc09d88270a2a 0x4bc40a882d1056 0x19fc097c835002e 0x9f61c582ce8277)) (q (w 0x14543bb8d13188a 0x159c2a68c310dca 0x14cc39e857d036e 0x1dc4e2800a85a7) (w 0x2e40624337892e 0x1e1c414828d09ce 0x1f4457b871f0a2a 0x173)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2312459644815663473045342135779359),(1,17531416866987303042629638),(10,16644522015),(11,33),(12,126455045496879),(13,131956429406321),(17,14698537099),(19,66192894918442902714843167),(20,20106541055307373028807192243696033818),(21,871610737132246594920365948955),(22,121510733430938),(26,827030388608137522873677111307),(29,1135043460707606642),(30,58830448975883),(31,132503030833198),(35,102816619053134),(36,76171182131349937166835826),(37,1058472921126355058),(38,15503843417),(39,102815948431406),(40,72543592885088743304986653),(41,1121523314097201198),(43,8633778838071021101103),(45,851248505401106459),(47,123157517418648),(48,8855495628299160141870),(49,10552019549200209666059),(51,9731891246),(53,9298276025714439249980),(55,76471420797393502849982491),(56,120407261962286),(58,13892673582),(59,10671415342),(61,13892640814),(62,13892837422),(63,1058472370162090098),(65,927820697337643055),(66,121510598287392),(67,9150638968851158327395),(68,1058470170803527726),(69,581901642010817707564226314271),(73,136354945515551),(81,15772377202),(82,8892366574258851520558),(83,72544035606949261717733408),(84,544997683828957216),(87,9298276037814302253171),(88,131951059656751),(89,5111761499046524597998770563842078),(90,58488486226286213858576681870402248727),(91,66497672402373436857540748),(92,8670951585132552093755),(93,1040445319886372896),(94,13892722734),(95,1085496718316396658),(96,842260551828660338),(97,120406858940509),(103,91282422794588931121176623),(104,1058469619772219438),(105,1085496718316495055),(107,9731924014),(108,71031291678273249297186862),(109,12550660142),(110,986402127646638194),(111,129208120254671),(113,132503030603822),(114,119850727112735),(115,119859249938463),(116,15089954598690576482310),(117,65289742720455634127585424),(120,1841989291971141638),(121,990912328102273181),(122,2515318406800869495211766445293600),(124,4243233054552609906717),(125,940943842255763620476385353773),(126,940939013525403961419945697309),(127,2620650651513158067819519514432334757147959323),(129,23576710133417695275835402),(131,262474420308425731350280232983),(133,9298199432078402371616),(134,118753430560794),(137,1058472913676378155),(138,1117021915707818015),(139,12987070831176561827872),(140,118761551609970),(144,1058448728715944075),(145,1058466873409265803),(149,487322569157738077124950816799053092544558),(151,9150643532931240771639),(152,8671010166567828275334),(153,9298276008122253205596),(154,127008291545202),(155,8080187376771221020704),(156,123323420671536547729367072),(157,9335169523212673826871),(158,127008291545222),(160,1040455773435060407),(161,121510666289266),(162,61151627521332319459823603763085172768),(163,309521584070644009649404862496),(166,15772475506),(168,9150666050926625734753),(170,1010270297844469834767580012637),(171,1288059732145463303),(172,8338914710249687531634),(174,1080990916175519858),(175,1842002486312034314),(176,111234531356220838533414989),(177,720663362090909742),(178,1288047087694594070),(179,157232310509594),(180,157232310509590),(181,1040455223813562482),(182,563003285842427930),(185,10588994101595125055514),(186,113813144936562),(187,770200756149510199),(188,828762948293771310),(189,9298276019114752237646),(190,67707446519986385519370257),(191,136901480063123),(192,194078298472527),(193,129661463554705191426285585),(194,58491143595842385560922584426161643552),(195,127558852468871),(197,1360166259886776358),(199,102815008702577),(206,1035928528602734689),(207,136901479964718),(209,222104838832168),(210,986385084746448942),(216,31131758528153741401669642),(217,13208413748962376736809),(218,1053968771340189810),(221,127008291619020),(222,1117019163707097185),(223,100616656707630),(224,92919940833326),(225,127004935774254),(228,47152719195987748139262007),(229,13355924648407215857675),(230,127005875298350),(231,127004801294382),(233,8523413689381266964527),(234,389324404664698830578083149166215768039447),(235,127008291520665),(236,50029926801437),(237,9150666053128870813811),(238,7464753769372479635652969415172113),(239,1135030266232520908),(240,986399379404070995),(241,8892389109848368947314),(243,111838108831314865574789138),(244,127006882013353),(245,1053968764427460658),(247,517249969341432040698140380590894528208968),(248,76170813119836344769839130),(249,59485407240459688791779573989647155272),(250,30238717501447),(251,113652235457531251960594505),(252,1139513521673158810),(253,72846340961464289342849070),(257,481941788937347119),(261,128655343083563),(264,7140032174808780489829781929721886),(265,15503646766),(266,123704722202671),(267,1040451924339040370),(269,102815813951534),(270,129205167022126),(271,1058470171138678830),(273,614090803558139190077308526730),(274,1053936882281431087),(278,60149737269758787654810196241998233606),(279,1085468126920122414),(280,5111761499046967536030421218492446),(281,571966081546338682240187719735),(282,8634062617081260793970),(283,114852565058373787259985949),(284,287),(285,72544293987523164351414387),(287,66194370739048437453832234),(288,9334894760748007702574),(290,62481221061005004897964556338986418231),(291,1585320401054597152),(292,837770145065492526),(293,34156139364758386114945066),(294,166029477404714),(295,166029477404710),(296,166029410254886),(297,4464621029224211734575),(298,11476983854),(299,76171182131347187247136814),(305,136901614207129),(306,97318390079534),(307,2535598341431173753980246311804957),(308,97318121644078),(309,132503030800430),(310,1044962120431624238),(311,770202407363723311),(312,111226488611836796655501359),(313,1053958323831988271),(314,9334894774494520754291),(315,71032730754029767500193839),(318,93700089475438910080737318),(322,1085494517078237230),(323,6936818046562150465651),(324,6899902023371278147630),(327,8486340044052197433391),(329,102816485367922),(330,1121511768084078706),(332,102816619585650),(333,100617327632498),(334,102816350888050),(335,1017933924792713330),(336,819754100241612915),(337,123709890977999),(338,1040428282355720238),(340,921139219441970303187357958226),(341,132503232192558),(342,792727003308638254),(344,11142914363603156426799),(345,101716235460654),(347,10671505454),(349,2072672),(350,8080525187430506258478),(353,71032730812578761746235438),(355,927794855726546961),(356,1085496717980573742),(359,1396146674501828646),(360,100617260425262),(361,36574175471406391864254511),(362,846779545893888046),(363,886401642377635721902182293551),(365,70730425570698807533109279),(367,842274846687969326),(373,1080990919330308294),(374,1085494518957285422),(375,1058466873409659014),(376,8080516174183534911534),(378,69521020050158875686363183),(380,1035930730914537519),(381,8486326520609804279855),(382,8670987648569691291695),(383,8523116425415165526063),(384,6936818045460759494702),(385,136351858475160),(386,120410080493651),(389,1058470171943985198),(390,71031291808886434852552750),(391,6936818037214422122542),(392,8670987630975223283758),(393,1121523315976249390),(394,20771641892938202008934586470543843375),(395,8633918497493259206703),(396,8080601746423671840815),(397,1414162721943142426),(400,127008760717358),(402,8633846428353745231919),(408,1121499123834781831),(409,896306371543924372040243961903),(410,136904701649103),(411,716148214705365038),(412,127008291152019),(413,127558852075566),(414,986391685037809803),(420,8597218666330316947502),(421,126456119574575),(422,1035941176275001391),(423,1058449279075696686),(425,1062978719843835950),(426,5755866086190589894703),(427,9335137998015013806126),(428,56628540203050),(429,15090724712026558685213),(430,279803768576604364068803043350),(431,8634062628076712517679),(432,3099404326940413845510),(434,1085494515199189038),(438,53332488618016),(440,986391134677852206),(441,1837524727892598790),(442,871585957584250580057897762848),(443,1085494517682487497),(445,72844680538322124657705006),(447,136903090692231),(448,7674777888648294653999),(450,13892730926),(452,1040455770146414638),(457,34155438284886500071178257),(458,8670811988390463815726),(459,1058466323519627465),(460,1908937),(461,9298240006267967332398),(462,76170997447703980284264494),(463,131956899332294),(464,127008761307337),(465,842273744961290286),(467,53332220182560),(468,138548934877277),(470,517973337956999210),(471,10671497262),(472,32039412254177976394006534),(473,1085496714423746606),(476,7969835713587823329327),(477,824250549150687278),(479,120960977158258),(482,842267148361449518),(483,8634062630277010899082),(484,70730646877534465519370282),(487,1630361895557537869),(488,6936818029516498550830),(489,9187559541825710022702),(490,72846451511323793389076526),(491,1040451374582743155),(493,71032730817071915744944174),(494,927828944950026287),(495,72846414752957380297039918),(496,20106541055307373028807192243696033815),(497,4766906060981850529059638250201134),(498,7505073451668582870645960121663535),(499,16644522142),(500,13892837392),(502,131951059410991),(505,8855419053355559501905),(506,481935193277063238),(508,183623811194950),(509,183623744045126),(511,8707854108522142294156),(516,1837530776011939919),(518,4612194978516896579613),(523,563003285842821152),(526,103915929870504),(540,113811735601266),(541,132505379938449),(544,1058466322848104595),(545,1080987069898670224),(546,12987016787981905813536),(547,76171182126842491329691772),(554,14295916658),(558,14698569842),(560,14161174642),(561,120410684416114),(569,307045703955184262902547415072),(572,14295441522),(575,1135043461982658749),(576,70729761325728686972256298),(579,87421711753355),(589,1117019166458962054),(592,132506587684998),(594,563003285104230429),(599,101717107900569),(603,8855085730906832756774),(608,111829881506892948152139803),(609,1558296054712647754),(610,1585320401323032608),(612,2147737622),(613,121510733381835),(626,15503794342),(629,1837521980522823709),(639,139103053766856),(646,53332488683552),(647,12987016787981636993041),(648,563016481593032760),(650,413),(652,66528238829624),(653,183624415182927),(656,1117015867454496920),(657,309514329630138465305336471574),(658,120411019886726),(659,1504264404458922058),(660,66196436765371994835517471),(664,8670956116774760267930),(665,420),(666,842273747042017394),(667,563003285842837578),(670,127008694313117),(671,108203325485551235583762470),(675,1032495794575179479080858001434),(681,37783101309035419481268255),(683,129208120270962),(685,15436898419),(686,15705333875),(694,7708211984171665776226566818062434),(705,13208413754460270698534),(709,109412398870107956041179215),(713,136904701657289),(717,4612194984015260409898),(723,58830449360938),(724,5369356358),(739,102815008792729),(740,12987588814957059964960),(744,102816753819818),(745,1058458625931436205),(746,17594266632214),(747,12986944727088460570656),(750,1053962721274683506),(751,8670811987840976789619),(756,37782510941179011878092831),(765,8634112154473709068347),(772,134705409581170),(774,124808731189362),(776,1117016964952383602),(777,134154512908402),(778,729171),(784,13651153627726985224245),(785,13490135175),(786,2914833287466285522969),(789,5030631863352923613366808732647539),(790,139104933027954),(791,136904366006386),(793,136904701304967),(805,71031291804385585078034547),(806,129758144315531),(810,9187519001732012286066),(813,4612212999513684181024),(816,106390785351392678063595552),(819,623994323983093671377293148192),(821,3383355),(822,157240564908063),(823,131953543487632),(824,124259511984242),(825,9335119974817928274067),(828,896306371617738378730550288463),(840,213308745809960),(841,222652312666118),(842,224851335921670),(843,224853617901608),(844,128658296430691),(845,9298240006267967332491),(846,3481969),(848,3547451),(849,108207494967663784778072111),(850,1288079523354763275),(851,1035891143395065898),(852,3514641),(853,1035928531555631151),(854,3350807),(855,27202970889757340920266758),(856,3350811),(857,3383583),(860,3514655),(861,3547423),(864,220455571390504),(866,3186987),(867,119860660068467),(868,562982392370012186),(870,1085496717980950733),(873,517972787932479526),(876,1139531114798792861),(877,424),(878,1135043461982617785),(879,63779392733266),(880,9298240006267967348906),(881,3449143),(882,3547447),(884,8855491060922825105507),(886,4243233054552609906714),(887,4612231017210728374301),(888,136355885244595),(889,127008761110663),(890,3099395317538511470598),(891,1824026575072108616),(894,224306009833544),(895,134152365170802),(901,3481935),(902,3514703),(903,63779392602162),(904,3187027),(905,86441553675610017862246425),(907,13356005721448725102666),(908,1058466323049865370),(909,1974396),(910,127007485845618),(911,3514715),(914,127008291151986),(917,14630838387),(918,34155991763778151360233489),(919,1058472370967634059),(920,9150598470542459920441),(921,76171477175660780352585842),(924,123705729720467),(925,8634112154473641828406),(926,3449191),(927,3481959),(932,3383659),(933,4206235996809310306322),(934,3481963),(939,13651153631026661179442),(941,725166959570427995),(943,10603462678),(944,10671595665),(946,3416435),(947,3449203),(949,116010826260627),(952,990912328639307930),(957,102816753819802),(959,76472896852210410891444338),(960,2039904),(961,36573880323514957748928556),(964,563016481593065532),(968,68727262249052),(969,486447589735653418),(970,4612194984014454849553),(971,4612194984015730008106),(972,134150821666930),(984,8486322008206566809616),(987,409868250168680467),(989,1139534415481421978),(992,4612194984015663063088),(994,9150621011629736509529),(998,15089846496904746188806),(1002,76171182131347190535807111),(1005,3579078221850168524829),(1007,124259512238194),(1008,56628540211247),(1009,53331616178208),(1011,414381199470485578),(1019,12987070831177367224352),(1021,500184299868538469886584078382),(1023,102816619421830),(1024,100953571061030450631688271),(1038,75262532168530987465097330),(1041,1771099123350495289370),(1042,50031738748959),(1049,86871888511009),(1056,940910601039015841510602686524),(1064,7140032177226632345236223594078240),(1068,1504258905692782599),(1069,70730646958599258543751206),(1070,995408780903792754),(1082,120411020378226),(1085,14832836817),(1088,544997684231733304),(1090,856720399398518237010145697818),(1091,9150621011627119288416),(1095,9150593986187708997784),(1096,83566574952471),(1098,14564294809),(1100,563013732679901276),(1101,508963937799495697),(1102,13872496542763753201752),(1103,2892063),(1105,623996741465770981068261556284),(1106,123155906756641),(1108,563003285641101341),(1109,227063647305807),(1111,508960090113040416),(1112,1139547609016713330),(1113,4612167953620597448730),(1114,563003285842886688),(1116,136901480038569),(1117,9298276030114096889970),(1118,8855473062466563088465),(1119,3099395317540793450536),(1120,134155586650226),(1121,827016490425869025854142144582),(1122,1085496717980688557),(1127,2147737626),(1130,71334740879533037279838348),(1131,124255217016946),(1132,91277847448039477437923375),(1133,102816686727282),(1134,119859249930267),(1135,846779546565165170),(1136,2482463),(1139,842266599142613106),(1140,1040433780785995891),(1141,1360145915297792047),(1143,842271545871089778),(1145,4237642543515028428393852329292736487647207468),(1147,12322843926036474355739),(1148,126457662824562),(1149,29319698112917294823981078),(1151,136904701501644),(1157,1843312),(1159,37783211994024354503131168),(1160,1139513522008596634),(1161,123705729695897),(1163,3514721),(1164,1121523314701451409),(1165,4612231017211466883163),(1168,3383643),(1170,76171182126839191989338268),(1171,3416379),(1172,950359589014364275),(1173,102814874558598),(1174,13208949747138566045766),(1175,8855491084563197567006),(1176,12987016787981905428497),(1178,127007553347786),(1179,1139531116141191322),(1180,3481903),(1181,12987016787981637378080),(1183,120407194820742),(1184,481935743771099215),(1185,1288072926284996634),(1186,15200626076826045120544),(1187,3547439),(1188,1135043461982617789),(1191,3416445),(1192,213310893555784),(1195,10671448110),(1197,102815075917971),(1198,1062978720179241074),(1200,8080516178031825715357),(1201,120410080493682),(1203,14698610835),(1204,113810124980358),(1205,123709622050970),(1207,102815008776326),(1209,10671505486),(1210,1017928977057505394),(1211,123709756219506),(1212,1121523315976560825),(1213,3579064711049474465818),(1214,1139547610090455154),(1217,120407261962387),(1219,4169401058206027399200),(1220,3416411),(1222,102816619479154),(1226,1288079523354763293),(1228,50033081270342),(1229,13208413754460270542886),(1230,8634112177563386011744),(1231,124259109585010),(1233,8265123215508995563547),(1234,130306825986162),(1235,14497259667),(1236,14295441555),(1237,102816686727315),(1239,1135030266030686301),(1241,129206173802669),(1242,136903895752818),(1243,9298240005718076661856),(1244,113810124980362),(1245,9298154412583192723617),(1247,28110587807869520008265734),(1250,14496718962),(1252,32340684347767820887670790),(1253,986399381619105906),(1254,1360145915297783846),(1256,132505379938511),(1257,14020088509751603503133),(1258,129207784136843),(1259,15772434571),(1262,120410080764051),(1264,990912328639144083),(1265,3416427),(1266,990912325082046578),(1267,120960977428627),(1268,837770147146121331),(1269,37783101309046414865981457),(1270,1135026959375073312),(1271,563012083009683516),(1272,136351656902713),(1274,842273747041992818),(1275,138550948626493),(1276,15436759246),(1279,1067476819429982364),(1280,842273746303672434),(1283,102816619380850),(1284,416),(1287,1135037413930401981),(1288,1058469622188712090),(1289,14698610802),(1291,1843320),(1293,123703447691379),(1295,842274846687944858),(1298,13651153631026661310514),(1299,134155586986098),(1300,1139539913039519898),(1301,129208119517298),(1302,1843324),(1303,120410617782426),(1304,14094557319),(1305,115462613647498),(1308,136351858401432),(1309,15101165766),(1312,13691830425),(1314,1013412731167121555),(1317,76169927396920719559032864),(1318,124807925784691),(1320,1098993770350174322),(1321,14697947250),(1322,4612203994514123972650),(1324,9298276037814301646908),(1325,119860056178803),(1326,8634062628074497925258),(1328,623994323983093688972834766890),(1329,8338770595064497520754),(1331,14698102898),(1332,15503868111),(1335,9298176929482153582706),(1336,986399381686542483),(1337,13577312604388663763017),(1338,13577312604388730871887),(1340,12987052816778052313120),(1341,9298276030114298216562),(1342,517946396431958042),(1343,138546586230899),(1347,120407194837145),(1350,87421711704209),(1354,12282372265),(1356,16712114386),(1361,1058466873409683661),(1362,10994750418568285085706),(1364,96768433111086),(1365,891425031574052344718489616454),(1366,1017933924591100018),(1369,76171182126839191989092411),(1370,1974392),(1371,1139531115805499549),(1372,950361788238839923),(1374,8486484171884657164403),(1376,120960976576539),(1380,1013430876934242385),(1381,1058449279075737739),(1382,9298240006267967611082),(1383,9335110950026084720754),(1386,15348200029416728420384),(1387,1058448728715903022),(1389,111225787599529900205940815),(1395,1720455),(1396,123155906789409),(1398,931039717331005828323848421448),(1401,129206643695786),(1402,14020088509751939129436),(1403,428),(1405,15503917191),(1407,6936818044912748806259),(1411,1062978718434410635),(1412,130305953980587),(1416,198465338834984),(1420,114852565094406983399596124),(1422,846779546565034098),(1423,1058466873409495179),(1427,126458535723155),(1429,1053956124540297330),(1430,6899902032168378056819),(1431,1117024664487215239),(1433,102816619225202),(1434,14020088509751536082989),(1438,355810211233259542),(1440,124257364500594),(1441,121510733349021),(1442,856711332602670283501880361034),(1444,8634062628074497851506),(1446,1085496717980852429),(1447,16711885004),(1449,1013418771500752919),(1450,17531343052985563827470346),(1453,102816619479187),(1455,842273747645841542),(1460,2039932),(1461,130306826453197),(1464,113260302065808),(1465,127558852821199),(1467,9335110971468507898056),(1468,113809252466734),(1469,14497210503),(1470,129208052441203),(1472,9298212975317508284491),(1473,986399382491603098),(1474,15503917263),(1475,129207784562827),(1476,76473708738656327737770163),(1478,886396504000112935318688727112),(1483,121510599155912),(1488,1058460275534569670),(1489,128657491878089),(1493,127007485812883),(1500,69291121041790809157195973726378098714),(1501,4169401058206027431968),(1504,940906974040123966614305194044),(1507,15101116569),(1508,623994626214584615929455706284),(1509,120410416038035),(1514,103916399558813),(1516,1824007878944710662),(1519,102816485294234),(1520,13651153631026661310546),(1521,1139531114798727325),(1527,13872514559911175979096),(1528,120960977551507),(1530,131955220553809),(1531,16711827609),(1535,12765583798204147130397),(1537,1769607),(1539,103366643761299),(1542,1504261105521393743),(1543,127008291569818),(1547,1121523865061097589),(1549,1135011021960085660),(1550,1135011021960126620),(1551,111230030490288337657126959),(1552,136901480038553),(1559,1058466323519627468),(1560,432),(1562,1630427866859126826),(1563,1135039063399309484),(1564,127008761307302),(1567,1666447868322136114),(1570,11437499272096421175334),(1571,76171182131347190535766170),(1572,76171182131347188388020378),(1574,729159),(1575,15503999111),(1576,13651396827605965365330),(1577,139102046134353),(1578,8486511180284925698087),(1579,11585118260682304167978),(1583,123155906691105),(1590,164378196393990),(1591,17531121683048928624328710),(1602,9298276030114432434290),(1604,100616522227758),(1605,986386185264988307),(1612,2072688),(1614,1139531116342124698),(1619,10671505553),(1624,13577348635934797389872),(1627,12765628834750780792858),(1631,13355929156955920621615),(1637,981901830581215370),(1645,123709890978009),(1647,9298086833846011830353),(1650,1974368),(1654,13356577678601401155626),(1658,9298212923639857995875),(1661,114852565094406981922807837),(1664,8634098664021563957402),(1668,119857237205085),(1670,842273747646120104),(1671,9150404784419448447030),(1673,13872496542763753201720),(1674,1058466323049701515),(1676,842274297670369415),(1678,139100906021032),(1681,12349530247),(1691,11437499272096421175318),(1692,1139513522210095258),(1697,8265123242997524987979),(1710,102816485187731),(1712,109412398870107956040917039),(1714,14496981139),(1717,1837537373954220104),(1725,123707608785053),(1729,106390084321065885076029457),(1734,1139539912234213546),(1738,1751930493697449994),(1741,11437526291494759424041),(1745,8195009592078595304595239553302568),(1759,9298001285247925452954),(1760,76171182131347190535807123),(1763,127008828440743),(1766,1117024664487215311),(1767,8855419025868774957083),(1772,981871590655615111),(1777,6789217058629136621704),(1781,8634098644228005576842),(1782,9298212975316300472413),(1788,98967926169768),(1792,9298240005716868702286),(1815,87420973490310),(1827,842260551761551505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2567410 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcda038c19100e1 0x14543bb8881048a 0x14cc3b38c310dca 0x2e2062c837102a) (w 0x1cc4038816313ee 0x20b441b80c513e2 0xf9c4ab812f102a 0x1a1409d8831058a)) (q (w 0x2f1c4f84071825e 0x6dc4cd836b05a6 0x4bc1628815105a 0x1c603885330e7a) (w 0x1c44188685025d 0x31633d8071906a 0x15a4387857b182d 0x124c247836b0892))) (q (q (w 0x29f2097c5330e7a 0x2c0fe8dc111ba 0x31403d89d704ae 0x1b9462281ad0ab6) (w 0x196c53a413b9862 0x158409d882717ea 0x123c224870f0c0a 0x34dc06387bf0966)) (q (w 0x14543aa8283188a 0x14cc3b38c310dca 0x20dc418882d00e2 0x12cc3df413b818a) (w 0x132416580c7025e 0x1fa441680710506 0x20ac3f4813b05ca 0x2b34177413b902a)))) (q (q (q (w 0x4ea122c3bd0faa 0x1dc292425780fa 0x22bc20b84971052 0x20c441b882717ea) (w 0x255c06282571056 0x3fc467413b8276 0x205441582c50fd2 0x360c1f440ff8276)) (q (w 0x95e41888371052 0x156c062828d85fa 0x4ba169c5150e4e 0x22bc622849705ca) (w 0x20b44188827036e 0xb4c61886e50506 0x4ec415881501fe 0x1c4341801700e2))) (q (q (w 0x20a446e816c81ff 0x1fa441580a3025f 0x4ee07f80c5106e 0x4ea169c2310fdd) (w 0x28a09dc0710d06 0x1c9c12b40ff81fe 0x105c41442578a2a 0x95c177c83717ea)) (q (w 0x4ec062882b01fe 0x2e605c8836818b 0x5c03886830189 0x3fe03d800a818b) (w 0x1c603886810189 0x1ea2062c0e50fd1 0x4ee1d480e5858e 0x1fa2163c7610f51))))) (q (q (q (q (w 0x1c408a838b80fa 0x1c408a87e88783 0xfae19c82b687d3 0x58e243818902c5) (w 0x127c1fbc7d10f7e 0x209c41488af0fb6 0x20d4415883117ea 0x20541f483eb0817)) (q (w 0x42a1e0c0710782 0xf0403883e90cfe 0x19f408543c1802e 0x5c1f483c100e2) (w 0x1724026801a8783 0x6a1f4c8310ec2 0x14cc3b384ff07ca 0x2fd21f2c4e51062))) (q (q (w 0x20a468487db0176 0x6b41f243eb8fa2 0x30c43728283188a 0xfac3e886ef106e) (w 0x20ac335872707d2 0x5dc2d843e580e2 0x75c2e78a29076e 0x20dc1f583e513e2)) (q (w 0x1c9c1f487d10dde 0xb1441a882b0cd6 0x1c408a83c10fd2 0x48c1114177902a) (w 0x8cc30088290a9a 0x14f433f88370c36 0x1d9c41a82830b3a 0x1fa40c688150a66)))) (q (q (q (w 0x4560bb8071022a 0x1b2426e8ac11051 0x20dc09981c90eae 0x20d40bb82830cfe) (w 0x1f4440a85330ece 0xc5208ac017022a 0x20dc30d87570c2a 0x1c42af859d0cfa)) (q (w 0x14cc3b388150506 0x45641a81150782 0x532088c1111705 0x9f208ac071022a) (w 0x5de61885190dca 0x6ea0c6c67b0229 0x6ee0388115169e 0x275413b83210015))) (q (q (w 0xedc6238acd17e2 0x63403881bb0d9a 0x181407783048393 0x14cc3b3828314fa) (w 0x15340fe85ab102a 0x6ec1db81c90b62 0x181414188148447 0x2dac22485330ece)) (q (w 0x6ec0e4854d0446 0x726177882a8377 0x4bc41b4223831a 0x9de02689ec8467) (w 0x634038827d9056 0x6ec00b8223002e 0x6343408114831b 0x1aec01a815e831b)))))) (q (q (q (q (q (w 0x6ee57b870d1862 0x45608a86830319 0x148c21080bd0f51 0x20ac41b88311052) (w 0x1c408a814c831b 0x45614f882880e3 0x1322111c4b312cd 0x88c3df838b018e)) (q (w 0x8c1f3807b0016 0xc5633d83e6860b 0x16dc0dd81550889 0x20c441387e9105e) (w 0x1c9c416882b106e 0xc1418a85150eaa 0x31440a415580e2 0x1812062c01702aa))) (q (q (w 0x2fd434c83a70c2a 0x55629987671056 0x21ac41f814510c1 0x1d54393885710d2) (w 0x1f40aa41458a2a 0x1c406288150506 0x18141d281e0818b 0x20bc34c8717088a)) (q (w 0x20ac41b8831104e 0x14cc3b385150e4e 0x3120aaca0913c6 0x78633f80c5802e) (w 0x17ea182c6e910c5 0xb140f088371436 0x31640a80c500e2 0x209c4148679105d)))) (q (q (q (w 0x78641688371062 0x1a8c46c85e5197d 0x20b4418882f0d32 0x30c44a38815058a) (w 0x28244f185330e7a 0x2a062c0c500e2 0x2cbc4b3831592ae 0x209c205893b092e)) (q (w 0x1c9c418882b1b9a 0x24c33f87e90a2a 0x1c440a80c50aba 0x125c05e85c88127) (w 0x19ec04943c1970a 0xe446b54093802e 0x24ec222803502be 0x20ac1e0882714ea))) (q (q (w 0x1aec28a87550e4e 0x20c457b870d1862 0x1fa42db80150d06 0x31441b8831105e) (w 0x3120afc0710126 0x5c0af80930216 0x154c5b480148127 0x2054418882f0fd2)) (q (w 0x1f420afc0710126 0x1c9c06280f907d2 0x1c4417815f0a2a 0x19fc062c093102a) (w 0x1124269882881f3 0x2c643ab84dd097e 0x31450b83a501de 0x81c37685b70b4a))))) (q (q (q (q (w 0x1e1c418882f106e 0x278c29987670a2a 0xa0c03880931412 0x24e00b80f9102a) (w 0x226428684710c4d 0x58c5ff87d0818b 0x123c3df88290892 0x11cc24b849f053e)) (q (w 0x1964416882b106a 0x156457b871f0fd2 0x24c40a8015058a 0x11ca07cc83100e2) (w 0x20ac41a81b70b06 0x14cc39e8659105a 0x5c41880f90126 0xe2c11a840a81f3))) (q (q (w 0x1c40498815058a 0xfaa0afc3e7002a 0x24c16283e9046a 0x245c1f380f9102a) (w 0x3e6415807115ee 0x3e211ac26111d5 0x12cc5c240f9802e 0x3e633d80f884c3)) (q (w 0x20b21e0c10b0fd1 0x1c4417820706b2 0x23ca1f2c15f102a 0x157c41b883501f6) (w 0x278c418882f07ca 0x145450487550f0e 0x3e440a809302be 0x4ba07dc01700e2)))) (q (q (q (w 0x24c162812f853e 0x3e42ac882b106e 0xa7c0e4415f80e2 0xb142ac815f0716) (w 0x57e07c80710126 0x205416281d50319 0x4d40af80fb01f2 0x30c435d815f0126)) (q (w 0x13a41c886fc831b 0x111456d81170376 0x20c40c68827115e 0x1c9c4158837105e) (w 0x1c407c85150eaa 0x57e0af80f90782 0x3bc3df80c711f5 0x284c1df84970966))) (q (q (w 0x5c0af418d8caa 0x1bdc3b780c482bf 0x97c12e81a30d82 0x1a841258a7318ae) (w 0x145461887970eaa 0x3ec31e8093105a 0x3e441b85b71056 0x20540af82071062)) (q (w 0x1c4a062c071105e 0x1efc41487f7113e 0x2e141308217092e 0x17a441441bb91fe) (w 0x6ec5fa8667031a 0x3ec41b882b018a 0x24c40a807101f2 0x27ac163866681f7))))))) (q (q (q (q (q (q (w 0x1fa438e882717ea 0x205404980c501f6 0x20dc038882f1062 0x5c0af882b01f2) (w 0x2a07cc67f018b 0x1f455989571306 0x1c40c8816300ee 0xcda03bc0c5102a)) (q (w 0x1dc4f8888112ae 0x20d44188093105a 0x42c16280150fd2 0x1a0c07c80150fd2) (w 0x1a0c1f34077818a 0x452062c0c501f7 0xac403688270666 0x24c41b8d610a9a))) (q (q (w 0x278c6188947018a 0x3e441788311412 0x1dc40a82c500e2 0x118c26a4077802e) (w 0x1e4011893f0016 0x20b40db81768127 0x19f403b40c58ab2 0x42e588858c81f3)) (q (w 0x45641a8a7f03d5 0x1c407c88150506 0x30c435d806282bf 0x1dc340815e80c7) (w 0x5de342807682bf 0x20ac41b812f0fd1 0x3e40af8559058a 0x4be03b868500e2)))) (q (q (q (w 0x20a424f80fd07ed 0xb1414f883713da 0x14543c3815f0ab2 0x2bdc38f8c310d42) (w 0x1c4417812f102a 0x1dc4158ab501f2 0x80c40a40fd82ee 0x20b4038882f01fa)) (q (w 0x541e080fd802e 0xe3c576412f81f2 0x209c02683a70c82 0x2cd434b87470272) (w 0x178c141861b1b36 0x1c9c07e855f00ee 0x1b9428a87870eee 0x30c4350820718ae))) (q (q (w 0x57e07c8837102a 0x2ec4f684dd0125 0x24e07e80f9009a 0x25043a5809f196d) (w 0x20a44f684e30932 0x209c08b8a790e4a 0x1c9c07e815f0126 0x20dc57b871f0a2a)) (q (w 0x1fa441a8ce501f2 0x1c403b882f002a 0x1dc3408017025e 0xf9a038c803002b) (w 0x8cc415407780fa 0x259c04287708127 0x3bc005882908be 0x1d441281671056))))) (q (q (q (q (w 0x205461886bb06fe 0x1c5a03bc07700e2 0x21641788370d32 0x20c203bc0770fd1) (w 0x1f403b409f810a 0x2ee011815880ef 0x1da07cca7303dd 0x1f41f38683002e)) (q (w 0x1f621c896880ef 0xa0437e844b0c05 0x7fc0d886950c3a 0x93420c841f040a) (w 0x1ea413880970372 0x1b44b9818b07da 0x20c441688351052 0x156c17e83f1102a))) (q (q (w 0x30c44a385150eaa 0xf9c03b85330ece 0x2c14d86aa81fb 0xf9c07e807900e6) (w 0x93207ec07100ee 0x3f403683ed0416 0x1dc618894707ce 0x4be03682b081fb)) (q (w 0x1e403884a101f9 0xe9461a40fd87ce 0x81c1be8935019e 0xe9c4a389e3080a) (w 0x1722067cc311412 0x2bdc026891700da 0x2ae20acc3e701fa 0x47c29887190ade)))) (q (q (q (w 0x8c1de800b06ee 0x3f4474807705fa 0x17405b411f87ce 0x77c0d08a39060e) (w 0x71c0b78ba101c2 0x2ae43b580ab13a2 0x11d4039806d07ae 0x19f41be8b8514d2)) (q (w 0x17608f83e701fa 0x1c402e80bf01f9 0x33c417405d82b2 0x1740268077102a) (w 0x26e2026c82b01fa 0x13202ecb2b00e6 0x76c05bc0fd01be 0x174026868501fa))) (q (q (w 0x5c1f38071016e 0x1fa433d8092809b 0x1dc2ad82fd009a 0x2464137409380fe) (w 0x1dc47f83b51b1a 0x24c026807106fe 0xdfc1de8130816f 0x2fe049804d00e2)) (q (w 0xdf45d084050bd1 0x20ac41b882911fe 0x24c02688150fd2 0x13434180bf016e) (w 0x2de341804c8127 0x1aaa049c0170125 0x249c037831b04f6 0x1a6452a8a09106e)))))) (q (q (q (q (q (w 0x20b43f4882f0416 0x20c403b8093102a 0x1be038804d06fe 0x1564026837f0175) (w 0x1bc049807101ce 0x23844e6406f8fd2 0x30e446e81ad02ce 0x205403b855d0282)) (q (w 0x13744f240bb905e 0x1e1c11b8af50fa2 0x20dc30c8d610e92 0x118c2a688b10c26) (w 0x8c005829b155a 0x441440bf86fe 0x20bc41580bb017e 0x13400a88151062))) (q (q (w 0x157c03b809300e2 0x5c05b87e900de 0x1da000c04d0d02 0x433d855b051a) (w 0x2bdc4158917009a 0x4097882e802b 0x5403b8c31128e 0x118414a4015902a)) (q (w 0x1c41bf807c80df 0x602680150002 0x2e1409e849713d9 0x13433d837f002b) (w 0x600080711056 0x29a42ae89790ed5 0x1a04000405d80ba 0x5c0268683009a)))) (q (q (q (w 0x22bc62685a88003 0x2fd40008827009b 0x1de00088311056 0x73455e8b270629) (w 0x1f6000824913d2 0x20a417f818906a9 0x27145098afb0f7e 0x5344178497093e)) (q (w 0x4593807c8127 0x2de1f3807d80e2 0x4416812b1069 0x2dc36d873f00e2) (w 0x1a0c03b40b79062 0x1da05bc0b70177 0x11744fc40bf81f6 0x2de05b80cf8002))) (q (q (w 0x39e06887390629 0x39c4fb80b91029 0xada05cc0770cfe 0x19fc49240e78e72) (w 0x1c405c800101ce 0x2de03b80bf016e 0x2e60c98983194d 0x1ea40c982fb194d)) (q (w 0x20b441a857d1136 0x39e0008831104e 0x296c55e802113d1 0x1da010c001069a) (w 0x2fc03880b701ce 0x1c410980b78176 0x20a467d8a2c817f 0x20543b080b90fa2))))) (q (q (q (q (w 0x7743d440e7906a 0xf9c03b80e707da 0x2bdc3868827016e 0x253c36d89390d3a) (w 0x39e00080bf1412 0x2e4414804b00ad 0x44c41740578ec2 0x104c11a824d0bd6)) (q (w 0x39c02b83ed0f52 0x1dc36d869d1272 0x205405b80bf07ce 0x2ec4188001104e) (w 0x1de5468e2e80af 0x19f402bc01700ad 0x2e63428056816f 0x2ee1f3868100ad))) (q (q (w 0x9240de40bf875e 0x1f40b189f71146 0x214441540e780e2 0x1f428a80010e4e) (w 0x2ec05f80b701ce 0x20d4032819c80fb 0x290417a848e817f 0x1b345438a4b092e)) (q (w 0x15c33e882b017e 0x1f403880010ab6 0xf7414740e78176 0x20ac05f80e7030a) (w 0x15c33e8af7122e 0x2ec03e80710002 0x4e40e580e8817f 0x20dc34c8115105e)))) (q (q (q (w 0x1d340008815104e 0x67405b800d0db6 0x2bdc48b882b106a 0x1c40108071017e) (w 0xea4099402180fa 0x1dc02b867d1056 0x8403880bb11d2 0xe9c385851a8043)) (q (w 0x209c3d484110db6 0x1a1441580210002 0x15c340801700ae 0x200203bc0cf0043) (w 0x20d4415819d00ca 0x1b6c3858077104e 0x405d802100e2 0x1c9203bc0570d0a))) (q (q (w 0x1f605d80770042 0x1c6038821300ed 0x20d4415809313d9 0x19f40008815104e) (w 0x2ec02b80770042 0x5c05c807100fa 0xc24000c0570d02 0x2c3398c068043)) (q (w 0x8742ad830b06a6 0x32c441a40578002 0x2cb417882591062 0x8741cd8057000e) (w 0x42ad83530b6a 0x28c28a8755105a 0x1d5424b88aa80af 0x1ea412c85ed0e5a)))))))) (q (q (q (q (q (q (q (w 0x2aa44138bf518be 0x5441dd807b00ce 0x20d4415882d0afa 0x410e80571062) (w 0xef44e580fe80af 0x2242ad800100ea 0xf4a038c001077a 0x15e00080570ab6)) (q (w 0x43978a5301b1 0x1f6529800a80ef 0x15c3978077024e 0x7cc1d340578002) (w 0xdac0b08403080a 0x24b4054857d074a 0x20ac41686990d4e 0x1d5441788351062))) (q (q (w 0x1b6c3a6873f0a2a 0x8ec33a407787e2 0x141c64e89370de2 0x408d83470db2) (w 0x7f402b80768113 0x11141ad84ea8127 0x20ac41387d114f2 0x20d440188310fd2)) (q (w 0x30c435d85150e4e 0x28c1d28ab68147 0x432c81450d4e 0x32745848b88816f) (w 0xd1c55b86d90a0e 0x2da05cc0010236 0x24e0fe80570126 0x24c57480890171)))) (q (q (q (w 0x60c3d4408980ae 0x2aa405e825902ce 0x20ac416853f035a 0x1f4441788310fd2) (w 0x1b6c39f8af7106a 0x24e61886bb15d2 0x2f8c0498ae90145 0x22600080570112)) (q (w 0x21bc4328a5510e5 0x21544db83ac8127 0x22604486868147 0x1f6205bc40d0fa1) (w 0x2e652a883d081a 0x17541548d950ed9 0x135c26880ef0892 0x137423785a7074a))) (q (q (w 0x22bc22280350a9e 0x1c9c409884710ce 0x1c2c61886bb0a2a 0x2ee29987670db6) (w 0x24a41e340b98172 0x45ef832d0512 0x33e33d8088817f 0x39e3f88a550ff1)) (q (w 0x212074c54f10cd 0x1ec1e289dd074a 0x20c400086db0e9a 0x39e07387f481f7) (w 0x3ee067805701f5 0x2051c0a310ad 0xa4400040fd8516 0x47e14980008227))))) (q (q (q (q (w 0x2095c3410001 0x864000412f867e 0x4ce11080008263 0x209ec21d0001) (w 0x4a4000414191de 0x49e09380008253 0x208dc11b0001 0xc8c0004125824a)) (q (w 0x57e18f800082b3 0x2087c10f0001 0xc9c000411d823a 0x58e195800082c3) (w 0x20bbc3290001 0xcb40004183868e 0x636010820e8313 0x4220c8c0210419))) (q (q (w 0xa6400041098042 0x13e02780008343 0x20d8c21b0001 0xa5c00041bb853a) (w 0x73618e80008397 0x20eac3450001 0x25bc00041dd8686 0x7ae4ba800083bf)) (q (w 0x20f7ca450001 0x2c7c00041f3931a 0x80e139800083ff 0x2102c8db0001) (w 0x278400042079396 0x83647380008417 0x2107cc070001 0xa2400042179892)))) (q (q (q (w 0x86e0108c6e8433 0x210ec2c30001 0x256c000422196b6 0x8d63bd80008467) (w 0x211bc5d10001 0x3454000423b9a1a 0x92e3fd80008493 0x2138c02116a9)) (q (w 0x29c4000427391be 0xa0e52880008503 0x2144c72f0001 0x34e4000428b9a32) (w 0xa3e5318000851b 0x2148c2d50001 0xb7c000429394de 0xa5e6ae8000852b))) (q (q (w 0x214cc2f10001 0x84357429b8ba6 0xa7e68e8000853b 0x2154c92b0001) (w 0x26ac00042b185f2 0xb0e1808000856f 0x2163c30d0001 0xc3c00042d59c8e)) (q (w 0xbc66df800085bf 0x217ac5c70001 0x3cc00042f9862e 0xbee4fa800081e7) (w 0x2143c2870001 0xd3c00042fd95fe 0x486090800085ff 0x2180cad70001)))))) (q (q (q (q (q (w 0x258400043098622 0xc3640e80008617 0x2187cbd50001 0xd5c000431186a6) (w 0xc5e58e8000862b 0x218dc35f0001 0x2b2c000431d8c96 0xc8e4f38000863f)) (q (w 0x2023c0470001 0xaf4000432786e2 0xca61bd8000857b 0x2195ca1f0001) (w 0x2cb4000432d940e 0xcde46280008667 0x219fcb330001 0x2d04000427584ea))) (q (q (w 0xd0e1ca80008683 0xa06cc0d90001 0xe6c00040038042 0xd1e1ce8000868b) (w 0x21a7ca010001 0x15b400043538ffe 0xd5e308800086ab 0x21adcbdf0001)) (q (w 0xe8c000435f959e 0xcf619e800086e3 0x2120c2410001 0xf1400043778772) (w 0xe2e0108aa486f7 0x2052c0a50001 0x304000438f87a2 0x36e06d80008183)))) (q (q (q (w 0x21cacd7b0001 0x184000418f831e 0xe6e1ed800080c3 0x21cecb5f0001) (w 0x14d400043318662 0xebe4ee80008747 0x21dacab70001 0x177c00041f983f2)) (q (w 0xf061f180008773 0x2024c0490001 0x8411643c58d36 0x64888000845b) (w 0x20ba010c021020d 0x1374079410780ae 0xf242d28445074a 0x1c9c05c80bb0b6e))) (q (q (w 0x20c436d874d0a2a 0x41c06780a301ce 0x7f4044863d00ae 0x1812051c01701f6) (w 0x32404d809d0e76 0x2c0778bca8173 0x30c435d807b02ce 0x233a05dc7e90046)) (q (w 0x39e05f80cf81de 0x46c07380b30fdd 0x28c33d80bb017e 0x22600b80570112) (w 0x2d22051c67101fd 0x28a059c7df02b2 0x22402b85590046 0x209c09b882a8147))))) (q (q (q (q (w 0x5c05180891062 0xfc403b80468113 0x1f1405340a383fa 0x8ec30282f70a9e) (w 0xb4422482e104f6 0x32240d8804f078e 0x29e299876702a2 0x21aa05dc15905a1)) (q (w 0xb44224814518a2 0x5440d883c7014e 0x54405d85330ece 0x29e0d885590166) (w 0xb8c13d8159047d 0x7f44ce885b035a 0x29c44380b310ae 0x20c402b85590146))) (q (q (w 0x622051c1b10112 0x29e1ce800b024e 0x54205dc02300f6 0x1a6430240e785a2) (w 0x14cc3b383c70892 0x1aec0b387e881e7 0xb9417040fb9862 0x3ee07780fa820f)) (q (w 0x14073827b01e6 0x1f7a073c82b02a2 0x28c05d80e70342 0x28e02b80890ab2) (w 0xcc41bd817f0355 0x224051819f009e 0x8c1bf80a681cf 0x49c168800a814f)))) (q (q (q (w 0x2240738189064e 0x29c0fc815481e7 0x3ec0cf823b04f6 0x28c07980e700ae) (w 0xcfc00540a38112 0x28c0d08aad064e 0x5c04480570ab2 0x10ac2cb83de80af)) (q (w 0x117c1918a2f1686 0x4f4052812f0356 0x127c41a408986f6 0x322a051c50d0f7e) (w 0x19f404482f1057e 0x1ec02b817706f6 0x337c34c8be08113 0x20d46018497074e))) (q (q (w 0x14cc3b3844900ce 0x4f41e3845f0016 0x4ea053c67d0362 0x343c2ff40e781c6) (w 0x29a079c73b1026 0x3ec02b882b0112 0x22609e85590fbe 0xa041058a2f0995)) (q (w 0x7340ac837b015a 0x8fa053c07b0112 0x219209bc857133a 0x33d44334087810e) (w 0x19f4043c0870c36 0x14cc38787670c0a 0x15c05383c70892 0x56413d81b1027a))))))) (q (q (q (q (q (q (w 0x1ec05940a78112 0x156404480a70282 0x20aa044c13d0362 0x46c15e80a781ce) (w 0xc5403881610312 0x53c04a40b38ab6 0xd1a04ac35102a6 0x7b404a843b0a02)) (q (w 0xaac0d5820b1552 0xccc1ad8b71015a 0x3ac0c2409585fe 0x292c28a84970e4e) (w 0x1fbc4a1883a81d7 0xad461880eb0d76 0xa8414380e304d6 0x49c0af8299099e))) (q (q (w 0x2cc04a80ef0236 0x2942ad83150b66 0x256038808900ae 0x624193812700f9) (w 0x70414480d880fb 0xaac0d58aa9055a 0x25403e811f0376 0x1f60448057014a)) (q (w 0x28bc1a483fd07bd 0x2b415581ab09b6 0xccc05f835b0312 0x4a407f4095814a) (w 0x15c0448095024e 0x4ac0d540b380fa 0x29441580b301ce 0x25414c826b0236)))) (q (q (q (w 0x25602b808900fa 0x58413d867d0229 0x1f40448057012a 0x7040d2800a812b) (w 0x6ec15581ab1552 0x1f404a81b5023e 0x5c02b80a50112 0x1f4340805680fb)) (q (w 0xca42ad839a80fb 0x22609e830105f6 0x8dc0058c8905b1 0x8ec0b0829f06a2) (w 0x4a40938299007e 0x4f4117830b0112 0x88419582b68113 0x13c011800b012b))) (q (q (w 0x29603e807b0176 0x4dc3ab849706e9 0x19c13d88351806 0x1c9c593837b05a2) (w 0x1a0429987670a2a 0xf1c22481fd0cfa 0x217a059c0890362 0xeec13d899d144a)) (q (w 0x2cc41a81891552 0x1a0429987670cfa 0xa3c45d40b38112 0x2ee340867d0342) (w 0x37e433e812f014d 0x9ac11d818902ee 0x156405d80b3007e 0x15c05280170112))))) (q (q (q (q (w 0xb441bd408980fa 0x22409382ad02b2 0x8ec16840a580fa 0x2c052803f04d6) (w 0x15c0448129024e 0x7f403b403f80fa 0x1b6c3a681e080af 0x1f6197816280ef)) (q (w 0x20a43f489950fa1 0x2260c18c310d76 0x1112052c20d0709 0x175c01440a79a12) (w 0x209c41487e90056 0x1c3428a87271006 0xa641880a915ee 0x3fa059c34106f5))) (q (q (w 0x4f453040bb841a 0x4f402b40e383fa 0xd0403d837a80af 0x15c09e855901cf) (w 0x83c1c24057802e 0x15c01f808901d7 0x87202bc0170d0e 0xa441a408993aa)) (q (w 0x20ac00b8057007e 0x22410c821c8053 0x1454393802a80af 0xa209bcaf70e1a) (w 0x129414e413b8cf6 0x1eb404c80cb0842 0xdc05e81670992 0x214c2a78a550e2e)))) (q (q (q (w 0x201c427884b109a 0x1b6c3a68c310d76 0x86a01bc55b068a 0xec452a89ef0456) (w 0x125c24784490a6e 0x105c45a84e3082a 0xfc426480cb106e 0x40601b81050202)) (q (w 0x1a40058d6502ed 0x198c45e8497065e 0x16dc20b88b509c6 0x14543c3886110ce) (w 0x360c05e87a480d3 0x1d403481011026 0x156c1a285150e4e 0x1d0c5554069806e))) (q (q (w 0xe342648d950206 0xc144388417116a 0x4140348863101e 0x1b6c39f83f10c7a) (w 0x1a601b855b068a 0xdc034816d106d 0x1c9c05e821080d3 0x2ac5fb41018a2a)) (q (w 0x1ec063800b0f96 0x3bc0b2816d1026 0x1aec080803700d2 0x4ec014803f1862) (w 0x2a643cc403780ea 0x2ec03d800b0156 0xa401b8075027a 0x2e8c1ff836880d3)))))) (q (q (q (q (q (w 0x77432485db0926 0x23044cf814b0292 0x3ac46b815f025a 0x1a42ac80e70176) (w 0xa401f8075006e 0x1edc11640298276 0x25443628190806f 0x1f042748a730452)) (q (w 0x111401a8a550b6e 0x213c425884d022e 0x1c9c61886bb1072 0x2bdc38685150eaa) (w 0x1a670083c8806b 0x187c13885811719 0x1e442a7822b055e 0x20f4700883f1082))) (q (q (w 0x156c1a28137082a 0x1b6c39f85150f0e 0x39e08284e3082e 0xfc09d80290391) (w 0x1242014c82b002e 0xe9426184490802 0x197424b87871242 0x20dc30d84e3121e)) (q (w 0x16bc2d985b51052 0x4f441a867d0ab6 0x20dc0b9816681d7 0x4f403a80bb01de) (w 0xa407588290cfa 0xa434087e9007e 0x2f462f40bb9056 0x156c02b40bb8176)))) (q (q (q (w 0x101c1f0816880af 0x30c420b849d0d76 0x20d433e89ed104e 0x200c33e88371052) (w 0xfc01480bb0fd2 0x3ae01486811056 0x35c03382a901b1 0x15c0758ae918be)) (q (w 0xa202bc03f0176 0x60c68440bb8cfa 0x16fc2de88be81b3 0x6cc13f849d0932) (w 0x45441b89ed075a 0x1cfc416882f0d32 0x16fc13840eb8db6 0x6cc13f891b00c6))) (q (q (w 0x1a6408a883701d6 0x1b6c39f882d105e 0x2ec3f488351052 0x18e401803f00ae) (w 0x1d42ac834101fd 0xa4340806300ae 0x15e05e8c5f1056 0x233c0ab86a50f99)) (q (w 0x200c41388290272 0x30c435d8837106a 0x2ec3f485150e4e 0x15e4158057007e) (w 0x21b45c0854f006d 0x1a9436d874d10ce 0x15a01bcc310d76 0xa600b80290d02))))) (q (q (q (q (w 0x6f202bc07b0379 0x18e02b821d000a 0xaa457481d90fad 0xa403d821f058e) (w 0xfc42487ef0ab6 0x2ec4eb821c8177 0xa401f855b00c6 0x1b7466583d480c7)) (q (w 0x2ac16e82830572 0xa7c34380410016 0x9cc1d183f11bb2 0x11c0d082fb0686) (w 0xa401f813d00c6 0xa402b882a80c7 0x20fc6f6844480af 0x20d4395819c8177))) (q (q (w 0x2662075c029007e 0x1edc352822d06de 0x26746a1883b002e 0x1fbc42a884910ae) (w 0x1b6c35d874d01d6 0xfc03180571862 0x23e41b8800a80af 0x11c0d083f105a2)) (q (w 0xd1202bc02900ae 0x20da031c67b0d02 0x2f428a87270cc2 0x1a0441888290cf6) (w 0x20ac01f8057002e 0x13c198837a817b 0x6ac0ea829081d7 0xd601a885281ff)))) (q (q (q (w 0x1a40b68a7301cd 0x14543aa88471c02 0xfd41b7803680d3 0x153c034840f0b16) (w 0x2ec01a86db0e9a 0x7c201bc5150e4e 0xd401b883d026e 0xfc418867b0462)) (q (w 0x15c2ad8063017a 0x153c42c822c806b 0x1a0401a40378756 0x1a9401b403580ae) (w 0x1b6c35c870d0e9a 0x350c41d8af70f6e 0x1fbc42a884910ae 0x18c05e8017006a))) (q (q (w 0xd602b803f0ab6 0x111439485471051 0x1f44077832f135e 0xc0413983a3106e) (w 0x684023813d0cf6 0x2b5201bc6811062 0x3bc19789af1772 0x3ac17d82730746)) (q (w 0x25f40f588f90892 0x68401f80370ab2 0x1a04418804707e2 0x20ac0148057006a) (w 0xc8a014c0db002e 0xd61bd80290546 0x9ec49487bb0229 0xa401a835b0312))))))))) (q (q (q (q (q (q (q (q (w 0xdea01ac07b00e2 0x30da01bc13d14ba 0x117c19187bb0d0a 0x2fc19983110612) (w 0x156c0148219006e 0x1d5c074403f806a 0xcbc0bb827b047e 0x1d9c417809314b2)) (q (w 0x112433f86850a66 0xccc0fe813d078e 0x86401a803f000e 0x336c24740358052) (w 0xfe014845d077e 0x1a141a24035806a 0x18e2ad867f00af 0x5da034c67f0051))) (q (q (w 0x452038c063015e 0x1a4038809384f6 0xa4342802900c6 0x1c6342802880c7) (w 0x2ca03ec07d14b1 0x2be031813d0ab2 0x2ba05dc24b0901 0x2ec40940af80f6)) (q (w 0x252446040bb900e 0x7c5a940bd839a 0x20c405d80290992 0x2cc0d883cb03fa) (w 0x4f42ac8069015e 0x1e4a059c03500c6 0x1fe43f587ed125e 0x2bc05980bb8fe6)))) (q (q (q (w 0x4f40fe803500d2 0x27e2057c0290d0a 0x19fc1a2860d070a 0x2bc0c4820d0052) (w 0x8a410d40b380c6 0xeac3c98cb10f6e 0x209c35281f50b6e 0x20a44168837105e)) (q (w 0x2bdc35c85150eaa 0x1fa405288031062 0xd401480b30cfe 0x1a1403180af106a) (w 0xd63f480cf0052 0x18e09e88f90559 0xd2052c06706f5 0xd60148683002e))) (q (q (w 0x20a43e888b3106d 0xd2057c82f104e 0xacc16c403581b6 0x58409581ab037e) (w 0x5841218057027a 0x156c188821f073a 0xa406883f1008e 0xe7202bc13d006a)) (q (w 0x34418082fb16fa 0x2ce09e80350052 0x49c073c1290015 0xd401480d101d3) (w 0xa540bc40d18166 0x156c1398063047a 0x4f401a80d10112 0xdea02bc0b300ae))))) (q (q (q (q (w 0x1a452c4063812a 0x15c03d82c3065e 0x22601a83f1008e 0x1c404486830051) (w 0x1814043870e80e3 0xf1c168844904f6 0xa40d880370cfe 0xd401f85330ece)) (q (w 0x9ec33f8114810f 0xa401f80870312 0x18a01fc05700e2 0xd4027803f0e56) (w 0xc5c4cf80bc80c7 0x156401a80630342 0xbea031c06900ae 0xfc031806900ee))) (q (q (w 0x1a0c01a805700e2 0x3ec01486850052 0x1e543d44029802e 0xa606d8028806b) (w 0xc0401fc55d1b9a 0x1a1c33486fe80af 0x128c399406382ee 0x20ba034cb8508c2)) (q (w 0x19fc034407199da 0x5dc03d837b00c6 0xdea02bc02900ae 0x157401480638642) (w 0xb6a03bc30100d3 0x1c0d88001006e 0xc0402b87e900ee 0x5dc180832f14b2)))) (q (q (q (w 0xcbc33f8a588003 0x20a2000c0010602 0x20bc41388370b36 0x5c000817680ef) (w 0x29440088268003 0x1c345a4846106f6 0x184c18081b115ee 0x15c34381770cd2)) (q (w 0x1d3403840578002 0x20c4627854d0db6 0xd5c2a68070810f 0x1d34418808706f6) (w 0x19fc18081fd0db6 0x62400080570052 0x15e09e803e8003 0xaea034c13d00d1))) (q (q (w 0x15e41b588271186 0x44c1e381ab0386 0x13c0148069015a 0x2bdc386855d0362) (w 0xf1c03b4071827a 0x1c403480ad1062 0x40d881fd00ae 0x5740a04057827a)) (q (w 0x401481b100ae 0x9a45348b7080af 0x24a401480ff054a 0x402b833306b6) (w 0x21e07b882880e3 0xd6c044c92914d1 0x8f46e38aa8814b 0xd6c49482ff0356)))))) (q (q (q (q (q (w 0x402b8071068a 0x9a415240718052 0x1c052808100e2 0x401482190666) (w 0xfe01f807180ae 0x29613a835b0355 0x1c6038805700fa 0xa94150826916e1)) (q (w 0xa401f8071034e 0x1da01fc0570002 0x20c406480cb0436 0x258c3f484c91006) (w 0xbc0ea822700c2 0x73c0058075008a 0x8f410680291552 0x1c601f805702c6))) (q (q (w 0x90403bc2db0fd1 0x11468083850cfe 0xa940f4801f0016 0x6ac1c48061041a) (w 0xfc000811f00e2 0x20da03ec0570052 0x20bc4188827006a 0xe1412c826900fa)) (q (w 0x18403881ab054a 0xfc000811f041a 0x600b802900ae 0xe841d78b970645) (w 0x95461c4035970a 0xfe014813d0aba 0x6c41e3845f00d1 0x1aa01fc13d007e)))) (q (q (q (w 0x5dc197803f025e 0x157433e82ed0356 0x13c0148001027a 0x1f4404380ae807f) (w 0x44c03140578fd2 0xa401f82ed0356 0x4f42ae804f0002 0xecc6e382c8807f)) (q (w 0xd6c19980ad0356 0xa400083650602 0xd41994069807e 0x1aa01ac55d017e) (w 0xd6c19781ab03ba 0xd41b280a502c6 0x1ea40be8828806b 0xd2035c82f106e))) (q (q (w 0xa4000803f00d2 0x2e1423f8612806b 0xdec1c7814108c2 0xa401a867d00f6) (w 0xa1201fc1b10002 0x6c45a44069803e 0x1c601a813d007e 0x17bc2f9805911a9)) (q (w 0xdec19d80670b1e 0xb04309846108aa 0x6c40278029025e 0x17dc04881fa80b3) (w 0xd9c4d48a0f0606 0xdec23086131292 0x164413580690102 0x19f40a180590356))))) (q (q (q (q (w 0x5dc02780010052 0x4f40d883cb006a 0xb7a01fc03f00e2 0xa40e6814100d2) (w 0x401a803f0362 0x1d40d28076807f 0x257441981cf0282 0xaac12181dd1552)) (q (w 0x58c1ad81890356 0xd4342803f06ca 0x18a000c0290002 0x3ec0004035824e) (w 0x2eac5bc4001802e 0x125201fc07b0052 0xab446b856f0156 0x84c00040599552))) (q (q (w 0xe7c01440018052 0xa41be813d0aba 0x18c0d8803680c7 0x125c07b810c806f) (w 0x38c1b6805107e6 0x14609e81fd0176 0x1f440318037135e 0x44c1468683052e)) (q (w 0x157418981ab06f6 0x13c0148001027a 0x15741908028806f 0x5c01b4063827a) (w 0x157401a403780c6 0xd60148037027a 0x18e09e855d189d 0x1f444d78bab00a1)))) (q (q (q (w 0xd4031837b0552 0xa401b86830cf6 0x946f140358002 0x229462f82a904c6) (w 0x1a0c01a817115d2 0x157418981ab006e 0x4014813d009e 0x6244948c0e804b)) (q (w 0xd6012802906b6 0xde01480890601 0xa45c2837d05d5 0x941ad80370aba) (w 0xccc1e081aa806f 0xc3c0b140518772 0xa4028855d0712 0x14601b8035004a))) (q (q (w 0x30745548a4d0929 0xd1418082ff1252 0x14401280010cf6 0x268c09b8dce80c7) (w 0x210422381671782 0x1e1c57b86b9065e 0x19ec16989af0a2a 0x9402881630002)) (q (w 0xd601a803700c6 0xd6c01a86830001 0x2eac1eb4035804a 0xde01a802901d2) (w 0x19ec34180cf05a5 0x401a803701d2 0x19bc11e82fc806b 0x19c00f805304f2))))))) (q (q (q (q (q (q (w 0xd201bc1cf1552 0x40128037002e 0x1ac3f440258052 0x118454c8612806b) (w 0x941bd81410002 0x6ac02983830362 0xde0148001009e 0x195c5a7885d07dd)) (q (w 0xc4c2ca82b30c12 0x19ec0ee830f0bb6 0x110c01c804502c6 0x50403a868301ae) (w 0x164a027c0290312 0x46424583690c1a 0xda2028cb4f0052 0x1442b783790c5e))) (q (q (w 0x2aa4014885d07de 0x13c1a88c1d0486 0x35c02280390886 0x1a0c33d814100ea) (w 0x58c0c480610002 0xe60128029006e 0x7c55480530839 0xdc0b18039039e)) (q (w 0xfc01cc0290002 0x5840208140807f 0x164014404f86a2 0x2c094803480a3) (w 0x19ec132823d0522 0xaa402780510002 0x18400086830cf6 0xfc01b80390052)))) (q (q (q (w 0x193c6014035804a 0xd401bc01f04da 0x2a01ac0290002 0xd41ad81b100de) (w 0xa401b80250002 0x10418640398002 0x401a8039006e 0x434080250052)) (q (w 0x606d80290426 0x200a012c02d0415 0x59a014c82d06b2 0x200c016c4c90042) (w 0x1ae43f4859d105a 0xde000803595ee 0x20d440182d7105d 0x1b6c39f8039905a))) (q (q (w 0x5c00080371062 0xb4416403f8cf6 0x200c57b86b90b3a 0x9fc38a81e68083) (w 0x40c4e486950cf2 0x82426480b90196 0x2954369857f0b02 0x20bc3518699036e)) (q (w 0x1b6c39f882d106e 0x28243b289e31006 0xfc41880350fd2 0x19f401ac0170002) (w 0x2bdc35c802c807f 0x9fc17382ce805b 0x1a4c0d981a2809f 0x32c10482010a9e))))) (q (q (q (q (w 0x13241ac802d0172 0x13c3b386db0e7e 0xb629986e3036e 0x1d143888bd9089d) (w 0x11a41c885890e86 0xb3428886430e1e 0x14543bb81af0596 0x190a028c0cb0c36)) (q (w 0x9444e482e903ca 0x13e028804f049e 0x4416802d1069 0xf644df402d8fd2) (w 0xc15387890cbe 0x4c36940038142 0x59c01e80030372 0x1e1c57b86b90992))) (q (q (w 0x7dc29987670c02 0x14543bb86db0e7e 0x2044687880d0007 0x1f9407988130e76) (w 0x14cc3b3802d1016 0xb601f8001006e 0xd640f282010215 0x112436f40378fc2)) (q (w 0xd4340802c807b 0x24e4126402d802e 0x31b40c640358db6 0x1b8417e40338066) (w 0x14e62781d2807f 0x135c41440598002 0x111401583a509ba 0x20c433f882b0a4e)))) (q (q (q (w 0x1c3428a8727104e 0x1aec0b380ef15ee 0x19f42ae80591862 0x1932015c7e9005a) (w 0x28a40eb40618786 0x368c13f869080c7 0x1022033c25f04ba 0xb342f586050896)) (q (w 0x19c01a824f0716 0x1a5439a86d10aa2 0x20a43528bd91b2a 0x1d9c07787bf00c6) (w 0x251c35d80c90196 0x14cc46786250eaa 0x428a8c310992 0x209c3f4859d0abe))) (q (q (w 0xac41a867d1062 0x9ba033c67b005a 0x1cac6c68ba1084e 0x17c41588950116) (w 0xac06f87e90002 0x19c0168b8506fa 0x4cc583402b9006 0xa6c00584d7186e)) (q (w 0x2bec0eb8223076e 0x233c3df80ef0966 0x72202fc4c9018e 0x20aa02fc05f0d06) (w 0xedc5088b83016e 0x20c43df81d706c6 0x59c0778837104e 0x30c426486bb018e)))))) (q (q (q (q (q (w 0xf2033c02d0056 0x12b439a848f0aa2 0x20a40e4861b17b2 0x59c41b88350f7e) (w 0x132435d80c70196 0x16742af80671862 0x1fa4016802b00be 0x9441148032807b)) (q (w 0x1444a38033849e 0x1d7c61880990196 0x441a8837119e 0x1a042f1859d0abe) (w 0x1fa4016802b007a 0x16a42078780807b 0x1efc259849306d6 0x209c26480c71062))) (q (q (w 0x56c192816280a3 0x4fc3e8819500bf 0x296458c832f09ba 0x20bc41887bf183e) (w 0x1d5441b80ef106a 0x132406385150f0e 0x457b86b902ce 0xf40158051104e)) (q (w 0x20bc30d804e80a3 0x14543bb86e5106a 0x32c0648c31128e 0x1a042f1855f106e) (w 0x1ae4264800102ce 0xac016805115ee 0x162015c7e9007a 0xb34019403d8aba)))) (q (q (q (w 0x29a42a684490c0a 0x324065816700b2 0x132435c89470ece 0x457b8c310a66) (w 0xb4015803d0b3a 0x7fa015c8030fd2 0x604005844509ba 0x14a422f840f15f6)) (q (w 0x3c41c38372805b 0xed403187d10972 0x25ec00983a501de 0x125c1ae89871776) (w 0x103c2948453005a 0xb633d855f0002 0x74457d862b030d 0x20aa019c1cb073a))) (q (q (w 0xb64188827005a 0xdb438688f71051 0x209c2078af7119e 0xb6418802d1056) (w 0x30da01ec40f0099 0x4cc03081630486 0xc62026c1ff0252 0x4319800b024e)) (q (w 0xac0168687009a 0x15bc0558216809b 0x6ac249848f0262 0xadc0bf88b90ca6) (w 0x18cc005839d0442 0xb402681c8809f 0x71c09881aa805b 0xb741718189046a))))) (q (q (q (q (w 0x18042a683c4809b 0x1d9c026827b0066 0x233c30d853301de 0x1a0c33f8837106a) (w 0xb63f4802b005a 0x20c4413803d1055 0x3b2028c67f0067 0xb843df80190336)) (q (w 0x344c24b82e501aa 0x1d7c30d80b1113a 0x20c441b8827106a 0x14428a8777105a) (w 0x401580330d06 0x1a0c0194019805a 0x1f440cc805e805b 0x2c6419784dd027e))) (q (q (w 0x1e1c028883714b2 0x233c058851501de 0x4413882f106a 0x6601680330032) (w 0x20c2001c0030dbd 0x1a0400cc7e90032 0x1d5c2248c0e805b 0x3bc414804d04f6)) (q (w 0x14cc46781470ece 0x16744158835106e 0x1f9a019c5e30cfa 0x27b4028c3ab09c6) (w 0x94202cc8371052 0x444e983fb0b3e 0xbc34a81090026 0x16425d831b0016)))) (q (q (q (w 0x1e1c57b870d0de6 0x2cf446780990a2a 0x20dc4178c31128e 0x20dc09c861b0d62) (w 0x245c2ae882b106a 0x19f4016803315ee 0x1a14000802b0032 0x27438740118032)) (q (w 0x4441340138136 0x146424f80cc8023 0xa2c09c82e50d5a 0x1a14250882b001a) (w 0x4c2ad82c5066e 0x209c59e88350c36 0xa006caf7122e 0x186c006882f0d32))) (q (q (w 0xb1441688350e36 0x4400080190056 0x2a001c7e9005a 0x156c1e2800d8562) (w 0xe040218af28023 0x41be88ff009e 0xac34080030cf6 0x433d86810022)) (q (w 0x46015800306fe 0xdfc19a80151055 0x9ec26088288027 0x59c07786ab06aa) (w 0x14543c38af70d72 0x28244f185330ece 0x4c04f8699002b 0x278c1bf80011062)))))))) (q (q (q (q (q (q (w 0x1a0441788371412 0x19ec01580030022 0x153413d8c3e8023 0x3bc6e6804d14d2) (w 0x14cc35c876702ce 0xc015801115ee 0x661ce82f88027 0x44001801303b5)) (q (w 0x3600680008027 0x912016c55b170e 0x1b1c229839716ee 0x156c0168a3116f6) (w 0x20dc00a8084805b 0x20c434c882b0cfe 0x54450489e3105e 0x44009802d0002))) (q (q (w 0x41a00ac02b0006 0x20c429f8881035a 0x125c41a882f105a 0x1cf4016801516f6) (w 0xac00180130a66 0x34c41440138022 0x20d441b882b028e 0x19f4342859d0bc6)) (q (w 0x20d45f78836802b 0x2e145b984970af6 0x1ddc00a855d0cfa 0xc00980110a2a) (w 0x2dec61786c6802b 0x2d342ad8b87001a 0xc00a855b0026 0x24c1a540038056)))) (q (q (q (w 0x5400980010cfa 0x1fa4001802b0022 0x29c4154003802e 0x6c418400d904e) (w 0x4e0fe80348023 0x34418401582c6 0xa840d48224801b 0x20c200dc2f90666)) (q (w 0x4c579402b831e 0x15740368ba107da 0x40e9837d11fe 0xc03c80110006) (w 0x25a400140138022 0xc437a402d8022 0x2341c9846f001e 0x1084498850f011e))) (q (q (w 0x62c62a87b1128a 0xd43548917128e 0xfb457b8c310a2a 0x4418809700da) (w 0xc01680130022 0x3e008800300f2 0xe74158804d00b9 0xdfc00080730016)) (q (w 0x77c00780110006 0xc008800f06fe 0x10c199400f802e 0xb5404140138016) (w 0x2f2c005402d8012 0x74c01c402f8046 0x36449840318aba 0x1b41f687a9002a))))) (q (q (q (q (w 0xbc57b89170d0e 0x4400780030002 0x4403c882b1062 0x245c006400f8006) (w 0x1b1c0ef400d95ee 0x3c092810f001a 0xd4c001400d8006 0x3600b800c801f)) (q (w 0xc7400540118d02 0x26bc05140158006 0x2bdc48b88510ec2 0x20ac19c867d005f) (w 0x147423e89a68067 0x19f401783230d9a 0xbc10189f8805f 0x20c3b080330ab6))) (q (q (w 0x4c415802d0012 0x3400180010022 0x16ac0888a4a8023 0x2bec2728c4f092e) (w 0x19433e8029003a 0x1c19981fd0002 0x1cac00680110006 0x14000801b0022)) (q (w 0x464158011000e 0xf0c09189b31375 0x13400580fd067a 0x2a009c16f0672) (w 0x400982b10512 0x10443ab87b48027 0xe9c3b3817b19be 0x125c13d85330e1e)))) (q (q (q (w 0x2b9c60182e30892 0x19f40098065003a 0x4400680030d02 0xa633e800c8027) (w 0x3e395800f0021 0x2f22009c82b0026 0xc1c51c8399152a 0x1a04290888f0972)) (q (w 0x114c07e8d2301c2 0xf1c17c816f06ee 0xa41a9800500ca 0x4400680030002) (w 0x20da007c00f0026 0x20ac41a8829028e 0x16742f186810023 0x3400780150882))) (q (q (w 0x3c00180790052 0xa603680028027 0x8c00d82030049 0xe4401b40258002) (w 0x1a8c41b89ed0c42 0x200c416882f0d32 0x14cc3b3873d1056 0xb62ae81d30c7a)) (q (w 0xf3c24c825b0f05 0x1d6c1b687e10c42 0x1a8c41b89ed0f52 0x20a4416882f0d32) (w 0x1cf44158803106a 0x28244f185330ece 0xa4012816f005a 0xc00081d30cfa)))))) (w 0x1574006800f0bc6 0x8940b140258026 0x14003801a8053 0x4e0008013004a))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(1,1294451),(6,16107962483),(7,1008919576564359200),(8,623996741465770958528071942176),(9,1008906382424825888),(10,8670789454447865020531),(11,33),(12,8633900469899536416815),(13,70728875755933253222948911),(16,32040334496790677406572567),(17,14698537099),(19,66192894918442902714843167),(20,8633922997794351693871),(21,16107430034),(24,7261716727096581779620595579625519),(26,3221610538),(29,1135043460707606642),(30,62128917176352),(31,623994324019996164526555086963),(32,8671005642616496979999),(35,12281856078),(36,9298240006268302483570),(37,1058472921126355058),(40,4612167956919938129999),(41,1040455772629549103),(43,9298212975323011858588),(45,851248505401106459),(63,1058472370162090098),(65,927820697337643055),(74,100616857927827),(84,544997683828957216),(90,58488486226286213858576681870402248727),(96,87421510377586),(97,120406858940509),(98,579425456084811334407837638703),(110,986402127646638194),(111,129208120254671),(114,927820694585835552),(115,120406926311558),(122,2515318406800869495211766445293600),(124,4237642504136547623886238370229647202535022673),(135,10671595675),(141,14698127515),(142,10671579283),(144,129204562944139),(146,14698143899),(152,15772000427),(153,15771984011),(154,127008291545202),(160,98415552807026),(161,121510666289266),(166,15772475506),(172,12013887643),(179,157232310509594),(181,1040455223813562482),(182,563003285842427930),(186,113813144936562),(192,194078298472527),(196,11946770586),(208,12282388594),(239,10671579270),(241,8892389109848368947314),(247,123705729687699),(249,12282282098),(258,12349530226),(259,120410080436338),(266,123704722202671),(281,10738720915),(284,287),(291,1585320401054597152),(292,129207314825355),(297,4464621029224211734575),(299,76171182054775547482611744),(304,136904701501593),(307,2535598341431173753980246311804957),(315,9298199464524196356128),(318,9298199467823470338080),(324,129208053096587),(329,1135031363327942770),(359,1396146674501828646),(362,87421443268753),(375,9298239996920775581728),(378,10671595673),(381,100616723710066),(382,846776797584769139),(399,129205234032779),(406,12282183794),(416,15167807602),(422,1035941176275001391),(423,100615985389682),(425,12282224774),(429,12148097178),(431,1139539910623338610),(432,3099404326940413845510),(438,53332488618016),(443,972878134490775599),(458,15100797085),(462,100617327558790),(465,100616723734642),(468,138548934877277),(479,120960977158258),(508,183623811194950),(523,563003285842821152),(558,14698569842),(569,307045703955184262902547415072),(572,14295441522),(589,1117019166458962054),(594,563003285104230429),(599,101717107900569),(603,8855085730906832756774),(610,1585320401323032608),(612,2147737622),(646,53332488683552),(650,413),(660,66196436765371994835517471),(665,420),(683,129208120270962),(685,15436898419),(740,12987588814957059964960),(750,1053962721274683506),(777,134154512908402),(785,13490135175),(790,139104933027954),(822,157240564908063),(857,3383583),(860,3514655),(877,424),(882,3547447),(901,3481935),(910,127007485845618),(911,3514715),(917,14630838387),(924,123705729720467),(926,3449191),(943,10603462678),(959,76472896852210410891444338),(1007,124259512238194),(1009,53331616178208),(1019,12987070831177367224352),(1041,1771099123350495289370),(1082,120411020378226),(1085,14832836817),(1090,856720399398518237010145697818),(1096,83566574952471),(1098,14564294809),(1100,563013732679901276),(1108,563003285641101341),(1111,508960090113040416),(1148,126457662824562),(1157,1843312),(1161,123705729695897),(1192,213310893555784),(1204,113810124980358),(1205,123709622050970),(1211,123709756219506),(1220,3416411),(1229,13208413754460270542886),(1234,130306825986162),(1242,136903895752818),(1250,14496718962),(1270,1135026959375073312),(1271,563012083009683516),(1272,136351656902713),(1279,1067476819429982364),(1284,416),(1288,1058469622188712090),(1289,14698610802),(1299,134155586986098),(1301,129208119517298),(1305,115462613647498),(1308,136351858401432),(1309,15101165766),(1331,14698102898),(1341,9298276030114298216562),(1361,1058466873409683661),(1380,1013430876934242385),(1403,428),(1405,15503917191),(1442,856711332602670283501880361034),(1474,15503917263),(1507,15101116569),(1530,131955220553809),(1537,1769607),(1542,1504261105521393743),(1549,1135011021960085660),(1551,111230030490288337657126959),(1552,136901480038553),(1560,432),(1577,139102046134353),(1602,9298276030114432434290),(1612,2072688),(1619,10671505553),(1650,1974368),(1668,119857237205085),(1738,1751930493697449994),(1772,981871590655615111),(1781,8634098644228005576842),(1815,87420973490310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2567410 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xe740c481310129 0xc012c0730016 0xb40398018805b 0x3c00980030002) (w 0x3e001800f00f2 0x178c340867d0021 0xc006800f024a 0x2214417400d8b3a)) (q (w 0x1c7c41588271052 0x3bc092810f15ee 0x36001800f001a 0x1e400181df001d) (w 0x3600b800d0006 0x1141ad89ff0b61 0x64c0418133063e 0x34001800102de))) (q (q (w 0x3e0068003072a 0x306a008c67f0019 0xbf42d7803f0b9a 0xd2009c35b0312) (w 0x4400981fd042a 0x37c2ad806d0002 0x1ce40078003001a 0x94001800d002a)) (q (w 0xa007c003001e 0x307c41b40139c5e 0x1d54342882f104e 0x3c00680130a2a) (w 0x20a008c0110002 0x4400482330326 0x26000800d0006 0x1cf434180311215)))) (q (q (q (w 0x2400780010a66 0x25ac1bb400f801a 0x34036800100e6 0x26004800f0006) (w 0x28ea007c4ab1805 0x4600f872b1422 0x1c00080050036 0x22009c009001a)) (q (w 0xa2008c00d0022 0xb8c33f8a391836 0x741ca800505c2 0x24009800f0022) (w 0x244c00680030002 0xaa002c00d0006 0x140068685023a 0x3bc19640038006))) (q (q (w 0x812002c00302ce 0x2600185570526 0x1fa4006c2390009 0x460018204801f) (w 0xdac24b88751051 0xc1fc8247181a 0x200c448875e8027 0x4a00ac7e9002e)) (q (w 0x1c2c001804718a6 0x1435987270d6e 0x32009c82b105e 0x363f48015002e) (w 0x299a00ac0030299 0x30c1b64019824a 0x2fd400b82ef024a 0x6e34080030cf6))))) (q (q (q (q (w 0x5c41388af1061 0x1efc4158835093e 0x143409280c2803b 0x19f400b800313da) (w 0x6c41a849f003a 0x6e41587bf001a 0x8cc015401d8d06 0x15f425b801f8326)) (q (w 0x64025882d036e 0x3441880030002 0x20d400d8803104e 0x7600d8685003a) (w 0x14543aa801f183d 0x20bc000867f106e 0x7400d8827001a 0xcb200ec01b0d0a))) (q (q (w 0x321200fc003024a 0x1c0e28deb0efe 0xd3c1a981f305ba 0x6b425b40078342) (w 0x41a681f3194e 0x12c416857d104e 0xc3428831003e 0x1a0c0038683106a)) (q (w 0x34001801d0036 0xc0b583be800f 0xef410380dc8037 0x7e010816c803b) (w 0x1c001871d0019 0xc00c800c8043 0x1a0c12b882a804b 0x138c07c84168053)))) (q (q (q (w 0x1e1c3aa800313da 0x20bc2db88290a2a 0x19ec014402d906e 0x1c0068681004a) (w 0x27c41298830804b 0x1c1f880471006 0x20b401288350006 0x2a014c0010042)) (q (w 0x1e409081df0182 0x30c437282cf04f6 0xfc40238803036e 0x3392017c0010006) (w 0xbc01480c5093e 0x1efc4018835105a 0x944f8800d0002 0x1c1f880470042))) (q (q (w 0x3044b440078006 0x5c003400d8006 0x863f180b4800f 0x50200ec0230039) (w 0x11743ef8a2b0492 0x1a012c0030aae 0x284a014c003136a 0x140c551402f8006)) (q (w 0xc22e802f112a 0xa60148687000e 0x16642fb82591045 0x184c43d863b034e) (w 0x3bc0fe81591546 0x11e44d281e3112a 0x2c247862314ce 0x1c001845d11f2)))))) (q (q (q (q (q (w 0x414486810cfa 0x743f48029004a 0xd04005401d8006 0x12400185571456) (w 0xbba005c67b0006 0x74001882b00fe 0x209a005c00b0cf6 0x20c40298025807a)) (q (w 0xc2ab80011056 0x16740db80f48053 0x19640008003105a 0xa4401882b106a) (w 0x7c264400b8016 0x20ac4168829106e 0x1fa400fc0011006 0x167401488310016))) (q (q (w 0x3084003400b803a 0x812014c0030342 0xd7c0038003095e 0x1a1a017c0030016) (w 0x2e005802f0052 0x167400f40298cfa 0x1fa400a8029003a 0xe8c6ec849a802b)) (q (w 0xbcc0d5813105f6 0x74003801105ee 0xc33e80090d02 0x25da004c0150016) (w 0x2e00480070006 0xc005804b0081 0x2712004c0010012 0x243f4400b8006)))) (q (q (q (w 0x209a004c017001e 0x9840018bf5004e 0x3e4158681000e 0x1564001862d144d) (w 0x11c413340118012 0x22644f7838d082a 0x20dc1d488a9094a 0x18f400188310022)) (q (w 0x1a043e88009105e 0x4408d8a668023 0x3e001882b001e 0x2fd441381810989) (w 0x138c00384b304c2 0x3c4158829106e 0x20b2008c6810cf6 0x19ec4158831005a))) (q (q (w 0x2400780110c7a 0x92007c7e90d02 0x20ac4188003026a 0x16c0ca8b448023) (w 0x342425e84bf00aa 0x225428685c902ce 0xf44138b85092e 0x20c4414882b000e)) (q (w 0x2bdc35c85150e4e 0x19640088a091312 0x20ac13b82ee802b 0x1d7a008c0150022) (w 0x145439388270042 0x4633e8010802b 0x1ae4001866d14cd 0x54414401d95ee))))) (q (q (q (q (w 0x3c00fc82b106a 0x27b44154021803a 0x7413e8020804b 0x3262008c8030022) (w 0x76001845d0a52 0x7441380231465 0xd04001845d1056 0x4400485590006)) (q (w 0x242ac80030076 0xd8200ec00f0022 0x11cc054899b0932 0x19f40ba8831079a) (w 0x13241f8873d0196 0x20a40db80150a66 0xc4158835105a 0x3c0088001000e))) (q (q (w 0x464018659003a 0xf340828d9512a1 0x126424e817502da 0x20a4012801f0992) (w 0xc4158835106e 0x74008800f000e 0x4a007c7e91006 0x3c001804707e2)) (q (w 0x17740f940118012 0x1fda009c0030342 0x20ac417882900a2 0x1c9c00888370026) (w 0x11c00480050d66 0x5c3f48003001e 0x12007c67f000b 0x39c00d40118d06)))) (q (q (q (w 0x1c2568afb0016 0x65c564400b800a 0x209c0a18057181a 0x1c00184ad170a) (w 0x1b6c3858829000a 0x2c0078009105e 0xdac4cd890a8017 0x20b441a81b7178e)) (q (w 0x1cf400380011006 0x1400580110a66 0x156433f8a7a8003 0x40d086830016) (w 0x60018009000a 0x1c03282d51c5d 0x39441540058002 0x2400c8d088013))) (q (w 0xc00080051056 0xe000800705ea 0x403c81df0019 0xaa001c0170006) (w 0x4001800703de 0x30d0a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h71 h75 h95 h96 h107 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2567410 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4034,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1027,(R u71 Z1997 71),(R (R Z2934 u59 59) u61 61)⟩,⟨(R u71 Z348 71),Z1242,(R u98 Z2158 98),(R u128 (R u127 Z3295 127) 128)⟩,⟨Z631,(R Z1442 u96 96),Z2362,Z3651⟩,⟨Z790,Z1791,Z2654,Z3864⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4061,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1069,Z2031,Z2972⟩,⟨(R u1 Z426 1),(R Z1285 u81 81),Z2243,Z3339⟩,⟨Z658,Z1481,(R u63 Z2390 63),Z3745⟩,⟨(R Z829 u96 96),(R u98 Z1839 98),(R (R Z2721 u55 55) u61 61),Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4110,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u82 Z1119 82),Z2059,(R (R Z3092 u59 59) u64 64)⟩,⟨(R Z511 u66 66),(R u82 Z1332 82),Z2294,Z3489⟩,⟨Z687,Z1533,(R u128 Z2475 128),Z3791⟩,⟨Z949,Z1894,Z2767,Z3928⟩⟩,⟨⟨⟨(R u71 Z329 71),Z4153,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1192,(R u107 Z2106 107),(R (R Z3200 u61 61) u64 64)⟩,⟨Z610,(R (R (R Z1392 u75 75) u95 95) u123 123),Z2331,Z3572⟩,⟨Z724,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2598,Z3832⟩,⟨(R u18 Z974 18),(R u98 Z1938 98),(R Z2805 u114 114),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4041,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1039,Z2014,Z2947⟩,⟨(R u71 Z352 71),(R Z1259 u17 17),(R u107 Z2198 107),Z3317⟩,⟨Z643,Z1447,Z2368,Z3683⟩,⟨Z804,(R u34 Z1800 34),(R Z2670 u50 50),Z3874⟩⟩,⟨⟨⟨Z185,(R (R Z4069 u32 32) u96 96),Z185,Z185⟩,(R u18 Z1077 18),Z2042,(R Z2990 u50 50)⟩,⟨(R u65 Z449 65),(R u18 Z1297 18),(R u107 Z2254 107),Z3397⟩,⟨Z664,(R (R Z1496 u95 95) u125 125),(R u63 Z2402 63),Z3759⟩,⟨(R u82 Z910 82),Z1860,Z2736,(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4124,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1129,Z2064,(R u128 Z3109 128)⟩,⟨Z524,Z1344,(R Z2302 u61 61),Z3500⟩,⟨Z705,Z1545,(R u128 Z2480 128),Z3801⟩,⟨Z953,(R Z1903 u97 97),Z2781,Z3936⟩⟩,⟨⟨⟨(R u71 Z333 71),Z4158,(R u71 Z333 71),(R u71 Z333 71)⟩,Z1214,(R u34 Z2119 34),(R u128 Z3216 128)⟩,⟨(R Z614 u75 75),Z1403,Z2341,Z3589⟩,⟨(R Z749 u7 7),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2619 u55 55) u59 59),Z3839⟩,⟨(R u82 Z997 82),(R u98 Z1948 98),(R (R Z2881 u55 55) u64 64),(R (R Z3966 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4048,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1051,Z2020,(R (R Z2960 u123 123) u125 125)⟩,⟨(R u71 Z386 71),Z1267,(R (R u107 (R Z2220 u75 75) 107) u123 123),Z3323⟩,⟨Z648,Z1458,Z2375,Z3697⟩,⟨Z810,(R u34 Z1813 34),Z2680,Z3880⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4075 u32 32) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1089 18),Z2046,Z2995⟩,⟨Z486,(R u82 Z1316 82),(R u107 Z2258 107),Z3449⟩,⟨Z668,Z1506,Z2453,Z3764⟩,⟨Z924,(R Z1875 u33 33),(R (R Z2750 u119 119) u125 125),Z3912⟩⟩,⟨⟨⟨Z283,Z4131,Z283,Z283⟩,(R (R Z1155 u7 7) u55 55),(R (R Z2088 u33 33) u43 43),(R u128 Z3115 128)⟩,⟨Z571,(R Z1364 u59 59),(R (R Z2323 u111 111) u125 125),Z3524⟩,⟨Z716,(R Z1552 u96 96),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3816⟩,⟨Z963,(R u34 Z1910 34),Z2788,(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z340 71),Z4164,(R u71 Z340 71),(R u71 Z340 71)⟩,Z1227,(R u34 Z2131 34),Z3222⟩,⟨Z619,(R Z1415 u32 32),Z2345,Z3613⟩,⟨Z777,(R (R Z1768 u33 33) u43 43),(R (R Z2641 u119 119) u123 123),Z3848⟩,⟨(R u82 Z1007 82),Z1958,Z2898,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4055,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1058,Z2027,Z2965⟩,⟨(R u1 Z417 1),Z1274,Z2235,Z3331⟩,⟨Z653,(R Z1471 u61 61),Z2379,Z3735⟩,⟨Z818,(R u98 Z1828 98),(R Z2697 u114 114),Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4104,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u82 Z1108 82),Z2055,(R Z3016 u114 114)⟩,⟨Z497,(R u82 Z1325 82),Z2275,Z3465⟩,⟨Z674,Z1510,(R Z2460 u64 64),Z3784⟩,⟨Z936,Z1887,Z2756,Z3918⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4137,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1182,Z2096,Z3177⟩,⟨Z603,(R (R Z1388 u75 75) u95 95),(R Z2327 u125 125),Z3542⟩,⟨Z720,(R u63 Z1571 63),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3828⟩,⟨(R Z969 u81 81),(R u34 Z1922 34),(R Z2800 u114 114),Z3955⟩⟩,⟨⟨(R u71 Z344 71),(R Z1234 u96 96),(R u98 Z2151 98),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z624,Z1429,Z2357,Z3635⟩,⟨Z782,(R u107 Z1780 107),(R (R Z2646 u119 119) u123 123),Z3859⟩,⟨(R u82 Z1012 82),(R (R Z1983 u7 7) u55 55),Z2912,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z4035 u32 32) u96 96),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1032,(R (R Z2005 u111 111) u119 119),(R (R Z2935 u59 59) u61 61)⟩,⟨(R u71 Z349 71),Z1248,(R u98 Z2160 98),(R u128 (R u127 Z3296 127) 128)⟩,⟨Z632,(R Z1443 u96 96),Z2363,Z3670⟩,⟨Z792,(R u107 Z1792 107),Z2655,Z3866⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4063,(R Z165 u2 2),(R Z165 u2 2)⟩,(R Z1070 u81 81),Z2039,Z2977⟩,⟨(R u65 Z437 65),(R Z1286 u81 81),(R u107 Z2250 107),Z3341⟩,⟨Z659,Z1490,(R u63 Z2392 63),Z3749⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1850,(R (R Z2722 u55 55) u61 61),Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4111,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u82 Z1120 82),Z2061,(R (R Z3093 u59 59) u64 64)⟩,⟨Z513,Z1337,(R Z2297 u61 61),Z3493⟩,⟨Z701,Z1534,(R u128 Z2477 128),Z3793⟩,⟨Z950,Z1898,Z2768,Z3930⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4154,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1201,Z2109,(R (R Z3201 u61 61) u64 64)⟩,⟨Z611,(R (R (R Z1393 u75 75) u95 95) u123 123),Z2332,Z3575⟩,⟨Z725,(R u98 Z1735 98),Z2604,Z3833⟩,⟨(R u18 Z981 18),(R u98 Z1942 98),Z2859,Z3960⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4044,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1043,Z2016,Z2948⟩,⟨Z353,Z1262,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3318⟩,⟨Z645,Z1452,Z2370,Z3684⟩,⟨Z805,(R u34 Z1801 34),(R Z2671 u50 50),Z3875⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z4070 u32 32) u96 96),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1081 18),Z2043,(R Z2991 u50 50)⟩,⟨(R u65 Z450 65),(R u18 Z1299 18),(R u107 Z2255 107),Z3399⟩,⟨Z665,(R (R Z1497 u95 95) u125 125),Z2435,Z3760⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1866,Z2745,Z3906⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4127,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1151 u55 55),Z2070,(R u128 Z3110 128)⟩,⟨Z529,Z1349,Z2307,Z3506⟩,⟨Z707,Z1546,(R Z2483 u111 111),Z3803⟩,⟨Z960,(R Z1904 u97 97),Z2782,Z3939⟩⟩,⟨⟨⟨(R u71 Z334 71),Z4160,(R u71 Z334 71),(R u71 Z334 71)⟩,Z1215,(R u34 Z2122 34),(R u128 Z3217 128)⟩,⟨(R Z615 u75 75),Z1404,Z2342,Z3591⟩,⟨(R Z750 u7 7),Z1746,(R (R Z2620 u55 55) u59 59),Z3840⟩,⟨(R u82 Z998 82),(R u98 Z1949 98),(R (R Z2883 u55 55) u64 64),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4049,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1052,Z2021,(R (R Z2961 u123 123) u125 125)⟩,⟨Z392,Z1268,(R (R (R u107 (R Z2221 u75 75) 107) u111 111) u123 123),Z3325⟩,⟨Z650,Z1464,Z2376,Z3704⟩,⟨Z812,(R u34 Z1814 34),Z2681,Z3881⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4076 u32 32) u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1094 18),Z2047,Z2997⟩,⟨Z488,(R u82 Z1319 82),(R u107 Z2259 107),Z3460⟩,⟨Z669,Z1507,(R Z2456 u64 64),Z3765⟩,⟨Z926,Z1880,(R (R Z2752 u119 119) u125 125),Z3914⟩⟩,⟨⟨⟨Z287,Z4132,Z287,Z287⟩,(R u71 Z1161 71),(R u107 Z2091 107),(R u128 Z3116 128)⟩,⟨Z574,(R Z1366 u59 59),(R Z2324 u111 111),Z3536⟩,⟨Z717,(R u63 Z1566 63),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3823⟩,⟨(R Z964 u81 81),(R u34 Z1911 34),Z2789,Z3949⟩⟩,⟨⟨⟨(R u71 Z341 71),Z4167,(R u71 Z341 71),(R u71 Z341 71)⟩,(R Z1230 u96 96),(R u34 Z2134 34),Z3223⟩,⟨Z620,Z1423,Z2351,Z3620⟩,⟨Z778,(R (R Z1770 u33 33) u43 43),(R (R Z2642 u119 119) u123 123),Z3849⟩,⟨(R u82 Z1009 82),Z1959,(R u128 Z2902 128),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4056,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1063,Z2028,Z2966⟩,⟨(R u1 Z420 1),Z1277,Z2239,Z3333⟩,⟨Z654,(R Z1473 u61 61),Z2380,Z3737⟩,⟨Z821,(R u98 Z1829 98),(R Z2699 u114 114),Z3885⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4105,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1109 82),Z2056,(R Z3017 u114 114)⟩,⟨Z498,(R u82 Z1328 82),Z2276,Z3467⟩,⟨Z675,Z1519,(R Z2461 u64 64),Z3786⟩,⟨(R Z940 u17 17),Z1888,Z2757,Z3919⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4138,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1185,Z2100,Z3194⟩,⟨Z604,(R (R Z1389 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3543⟩,⟨Z721,(R u63 Z1572 63),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3829⟩,⟨(R u18 Z971 18),(R u98 Z1932 98),(R Z2801 u114 114),Z3956⟩⟩,⟨⟨(R u71 Z345 71),Z1235,(R u98 Z2152 98),(R u128 (R u127 Z3291 127) 128)⟩,⟨Z626,Z1430,Z2358,Z3639⟩,⟨Z784,(R u107 Z1781 107),Z2647,Z3860⟩,⟨Z1021,(R (R Z1984 u7 7) u55 55),Z2922,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4038,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1037,Z2011,(R (R Z2938 u59 59) u61 61)⟩,⟨(R u71 Z350 71),Z1254,(R u98 Z2161 98),(R u128 (R u127 Z3298 127) 128)⟩,⟨Z633,(R Z1445 u96 96),Z2364,Z3680⟩,⟨Z795,(R Z1795 u97 97),Z2656,Z3868⟩⟩,⟨⟨⟨Z172,Z4064,Z172,Z172⟩,(R Z1072 u81 81),Z2040,Z2978⟩,⟨(R u65 Z440 65),Z1288,(R u107 Z2252 107),Z3352⟩,⟨Z660,(R Z1494 u95 95),(R u63 Z2396 63),Z3756⟩,⟨(R u82 Z906 82),Z1852,(R (R Z2724 u55 55) u61 61),Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4112,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u82 Z1121 82),Z2062,(R (R Z3094 u59 59) u64 64)⟩,⟨Z517,Z1341,(R Z2299 u61 61),Z3495⟩,⟨Z703,Z1535,(R u128 Z2478 128),Z3799⟩,⟨Z951,(R Z1900 u97 97),(R Z2776 u50 50),Z3934⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4156,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1211,(R Z2115 u97 97),(R u128 Z3214 128)⟩,⟨(R Z612 u75 75),Z1394,Z2333,Z3579⟩,⟨Z747,(R u98 Z1736 98),(R (R Z2615 u55 55) u59 59),Z3835⟩,⟨(R u18 Z983 18),(R u98 Z1943 98),Z2872,Z3964⟩⟩⟩,⟨⟨⟨⟨Z88,Z4045,Z88,Z88⟩,(R Z1044 u17 17),Z2017,Z2958⟩,⟨(R Z377 u7 7),Z1264,(R (R u107 (R Z2218 u75 75) 107) u111 111),Z3319⟩,⟨Z646,Z1453,Z2371,Z3686⟩,⟨Z807,(R u34 Z1810 34),(R Z2673 u50 50),Z3876⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4073 u32 32) u96 96),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1083 18),Z2044,Z2992⟩,⟨(R u65 Z452 65),(R u18 Z1303 18),(R u107 Z2256 107),Z3430⟩,⟨Z666,(R (R Z1499 u95 95) u125 125),Z2448,Z3762⟩,⟨Z917,Z1867,(R (R Z2747 u119 119) u125 125),Z3908⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4128,(R Z272 u2 2),(R Z272 u2 2)⟩,(R (R Z1153 u7 7) u55 55),Z2083,Z3113⟩,⟨(R Z536 u43 43),Z1355,Z2309,Z3517⟩,⟨Z709,(R Z1548 u96 96),Z2488,Z3806⟩,⟨Z961,Z1905,Z2783,Z3940⟩⟩,⟨⟨⟨(R u71 Z335 71),Z4161,(R u71 Z335 71),(R u71 Z335 71)⟩,Z1218,(R u34 Z2125 34),(R u128 Z3218 128)⟩,⟨(R Z616 u75 75),Z1410,Z2343,Z3595⟩,⟨(R u71 Z752 71),Z1752,Z2623,Z3842⟩,⟨(R u82 Z999 82),(R u98 Z1950 98),(R (R Z2884 u55 55) u64 64),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z4050 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1053,Z2025,(R Z2962 u123 123)⟩,⟨Z405,Z1271,(R (R (R u107 (R Z2222 u75 75) 107) u111 111) u123 123),Z3327⟩,⟨Z651,(R Z1469 u61 61),Z2377,Z3706⟩,⟨Z814,(R u98 Z1826 98),Z2682,Z3882⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4077 u32 32) u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1103 82),Z2052,Z2998⟩,⟨Z489,(R u82 Z1322 82),Z2262,Z3462⟩,⟨Z670,Z1508,(R Z2458 u64 64),Z3773⟩,⟨Z934,Z1881,Z2753,Z3916⟩⟩,⟨⟨⟨Z288,Z4135,Z288,Z288⟩,(R u71 Z1167 71),(R u107 Z2093 107),Z3117⟩,⟨Z575,(R Z1367 u59 59),(R (R Z2325 u111 111) u125 125),Z3538⟩,⟨Z718,(R u63 Z1568 63),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3826⟩,⟨(R Z966 u81 81),(R u34 Z1916 34),Z2794,Z3951⟩⟩,⟨⟨(R u71 Z342 71),(R Z1232 u96 96),(R u98 Z2145 98),(R Z3228 u125 125)⟩,⟨Z621,Z1424,Z2354,Z3632⟩,⟨Z779,(R u107 Z1777 107),(R Z2644 u123 123),Z3854⟩,⟨(R u82 Z1010 82),(R Z1979 u55 55),(R u128 Z2903 128),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4059,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1064,Z2029,Z2969⟩,⟨(R u1 Z421 1),Z1280,Z2240,Z3335⟩,⟨Z656,Z1478,Z2381,Z3738⟩,⟨(R Z827 u96 96),(R u98 Z1836 98),Z2700,Z3886⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4108,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1113 82),Z2057,Z3071⟩,⟨(R Z509 u66 66),(R u82 Z1329 82),Z2283,Z3473⟩,⟨Z680,Z1520,(R u128 Z2473 128),Z3787⟩,⟨(R Z941 u17 17),Z1892,Z2761,Z3924⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4139,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1186,(R u107 Z2102 107),(R (R Z3198 u61 61) u64 64)⟩,⟨Z606,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2329,Z3553⟩,⟨Z722,(R u63 Z1573 63),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3830⟩,⟨(R u18 Z972 18),(R u98 Z1936 98),(R Z2802 u114 114),Z3957⟩⟩,⟨⟨(R u71 Z346 71),Z1236,(R u98 Z2154 98),(R u128 (R u127 Z3292 127) 128)⟩,⟨Z628,Z1436,Z2359,Z3641⟩,⟨Z786,(R u107 Z1789 107),Z2652,Z3861⟩,⟨Z1023,(R u71 Z1988 71),Z2932,(R (R Z4019 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4040,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1038,Z2013,Z2946⟩,⟨(R u71 Z351 71),(R Z1256 u17 17),(R u98 Z2163 98),(R u128 (R Z3316 u96 96) 128)⟩,⟨Z634,(R Z1446 u96 96),Z2365,Z3682⟩,⟨(R Z798 u32 32),Z1799,Z2665,Z3873⟩⟩,⟨⟨⟨Z184,(R (R Z4067 u32 32) u96 96),Z184,Z184⟩,Z1076,Z2041,(R Z2989 u50 50)⟩,⟨(R u65 Z441 65),(R u18 Z1293 18),(R u107 Z2253 107),Z3380⟩,⟨Z663,(R (R Z1495 u95 95) u125 125),(R u63 Z2398 63),Z3758⟩,⟨(R u82 Z907 82),Z1854,(R (R Z2726 u55 55) u61 61),Z3902⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4113,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1126,Z2063,(R (R Z3096 u59 59) u64 64)⟩,⟨Z518,Z1343,(R Z2300 u61 61),Z3496⟩,⟨Z704,Z1536,Z2479,Z3800⟩,⟨Z952,(R Z1901 u97 97),(R Z2778 u50 50),Z3935⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4157,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1212,Z2117,(R u128 Z3215 128)⟩,⟨(R Z613 u75 75),Z1398,Z2339,Z3582⟩,⟨(R Z748 u7 7),(R u98 Z1739 98),(R (R Z2616 u55 55) u59 59),Z3837⟩,⟨(R u18 Z985 18),(R u98 Z1944 98),(R (R Z2880 u55 55) u64 64),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4046,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1048 u17 17),Z2019,(R (R Z2959 u123 123) u125 125)⟩,⟨(R Z378 u7 7),Z1265,(R (R (R u107 (R Z2219 u75 75) 107) u111 111) u123 123),Z3321⟩,⟨Z647,Z1455,Z2374,Z3688⟩,⟨Z808,(R u34 Z1811 34),Z2679,Z3877⟩⟩,⟨⟨⟨Z194,(R (R Z4074 u32 32) u96 96),Z194,Z194⟩,(R u18 Z1087 18),Z2045,Z2994⟩,⟨(R Z455 u75 75),(R u18 Z1306 18),(R u107 Z2257 107),Z3445⟩,⟨Z667,Z1500,Z2450,Z3763⟩,⟨Z922,Z1868,(R (R Z2748 u119 119) u125 125),Z3909⟩⟩,⟨⟨⟨Z275,Z4129,Z275,Z275⟩,(R (R Z1154 u7 7) u55 55),(R (R Z2086 u33 33) u43 43),(R u128 Z3114 128)⟩,⟨Z565,(R Z1363 u59 59),Z2320,Z3521⟩,⟨Z713,(R Z1549 u96 96),Z2499,Z3813⟩,⟨Z962,(R u34 Z1906 34),Z2787,Z3945⟩⟩,⟨⟨⟨(R u71 Z336 71),Z4163,(R u71 Z336 71),(R u71 Z336 71)⟩,Z1224,(R u34 Z2128 34),(R u128 Z3219 128)⟩,⟨Z618,Z1414,Z2344,Z3596⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),Z1765,Z2636,Z3847⟩,⟨(R u82 Z1000 82),Z1955,(R u128 Z2896 128),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4053,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1057,Z2026,(R (R Z2964 u123 123) u125 125)⟩,⟨Z406,Z1273,Z2223,Z3328⟩,⟨Z652,(R Z1470 u61 61),Z2378,Z3733⟩,⟨Z816,(R u98 Z1827 98),Z2692,Z3883⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4078 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1107 82),Z2053,(R Z3015 u114 114)⟩,⟨Z491,(R u82 Z1323 82),Z2267,Z3464⟩,⟨Z671,Z1509,(R Z2459 u64 64),Z3774⟩,⟨Z935,Z1886,Z2755,Z3917⟩⟩,⟨⟨⟨Z289,Z4136,Z289,Z289⟩,(R (R Z1177 u95 95) u119 119),(R u107 Z2094 107),(R Z3121 u123 123)⟩,⟨Z584,Z1369,(R (R Z2326 u111 111) u125 125),Z3540⟩,⟨Z719,(R u63 Z1569 63),Z2525,Z3827⟩,⟨(R Z967 u81 81),(R u34 Z1917 34),Z2795,Z3952⟩⟩,⟨⟨(R u71 Z343 71),(R Z1233 u96 96),(R u98 Z2148 98),(R u63 Z3246 63)⟩,⟨Z622,Z1428,Z2356,Z3633⟩,⟨Z781,Z1778,(R (R Z2645 u119 119) u123 123),Z3858⟩,⟨(R u82 Z1011 82),(R (R Z1982 u7 7) u55 55),(R Z2908 u119 119),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4060,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1065,Z2030,Z2971⟩,⟨(R u1 Z424 1),(R Z1282 u81 81),Z2242,Z3337⟩,⟨Z657,Z1479,(R u63 Z2385 63),Z3739⟩,⟨(R Z828 u96 96),(R u98 Z1838 98),Z2710,Z3895⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4109,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1115 82),Z2058,Z3085⟩,⟨(R Z510 u66 66),(R u82 Z1331 82),Z2285,Z3488⟩,⟨Z681,Z1532,Z2474,Z3789⟩,⟨Z948,Z1893,Z2762,(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4140,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1189,(R u107 Z2103 107),(R (R Z3199 u61 61) u64 64)⟩,⟨Z607,(R (R Z1391 u75 75) u123 123),Z2330,Z3559⟩,⟨Z723,(R u34 Z1719 34),Z2594,Z3831⟩,⟨(R u18 Z973 18),(R u98 Z1937 98),(R Z2804 u114 114),Z3958⟩⟩,⟨⟨(R u71 Z347 71),Z1239,(R u98 Z2157 98),(R u128 (R u127 Z3293 127) 128)⟩,⟨Z630,Z1440,Z2361,Z3644⟩,⟨Z788,(R u107 Z1790 107),Z2653,Z3863⟩,⟨Z1025,(R u71 Z1991 71),(R (R Z2933 u59 59) u61 61),Z4033⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
