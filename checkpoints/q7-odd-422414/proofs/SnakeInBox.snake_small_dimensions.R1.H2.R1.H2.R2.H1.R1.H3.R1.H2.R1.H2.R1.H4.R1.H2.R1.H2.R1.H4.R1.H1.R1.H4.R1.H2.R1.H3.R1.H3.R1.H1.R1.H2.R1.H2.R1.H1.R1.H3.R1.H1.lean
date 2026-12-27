import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2074842 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 15704342595) (lf 548871) (lf 548871)) (lf 102815948431499) (lf 7852466261) (lf 3162419)) (node (lf 25840603750411) (lf 133602945163411) (lf 138553297830044) (lf 3178857)) (node (lf 100615582834823) (lf 102816283967642) (lf 139104127639725) (lf 10201251864)) (node (lf 35736342749213) (lf 50032947060747) (lf 136904768684216) (lf 15436374118))) (node (node (node (lf 4764852231) (lf 15435874394) (lf 4764852231) (lf 4764852231)) (lf 4094009357) (lf 48934106587159) (lf 3350935)) (node (lf 82209907429036952849055752) (lf 31339772796967) (lf 1876195) (lf 3178869)) (node (lf 119309428072601) (lf 95509714816837451367415836) (lf 15839592624) (lf 10469507100)) (node (lf 88521223381137) (lf 14832738507) (lf 3195139) (lf 11677769774))) (node (node (node (lf 9740205152083657170950) (lf 16241279077) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3288719375) (lf 66526963769417) (lf 3162443)) (node (lf 3422773267) (lf 66524279136309) (lf 127558852591782) (lf 3506557)) (node (lf 50031738740763) (lf 598083) (lf 133605831098546) (lf 12482723870)) (node (lf 10773348927599370633250) (lf 1663119) (lf 3457297) (lf 128655075131446))) (node (node (lf 11476787339) (lf 35737416622097) (lf 53332555817045) (lf 3391835)) (node (lf 117108525703317) (lf 1531963) (lf 7181262891) (lf 9664503824)) (node (lf 121506840682651) (lf 126457260597382) (lf 1135043461982863588) (lf 12215148598)) (node (lf 1035923583015338118) (lf 63228026200147) (lf 3490079) (lf 548928)))) (node (node (node (node (lf 1204359) (lf 737366) (lf 1204359) (lf 1204359)) (lf 129205167055019) (lf 7852433429) (lf 3408183)) (node (lf 9731956875) (lf 1089971177395601554) (lf 1585320401054597152) (lf 3457387)) (node (lf 100065692762246) (lf 35738222026781) (lf 15906480301) (lf 15369175064)) (node (lf 53328528793625) (lf 129206375243915) (lf 1711436585663037532) (lf 16241680498))) (node (node (node (lf 9597689991) (lf 16912449626) (lf 9597689991) (lf 9597689991)) (lf 11611234445) (lf 1540278906820018198) (lf 3506497)) (node (lf 7674566190327676371080) (lf 1396146674501828630) (lf 1892455) (lf 3375481)) (node (lf 7969822190145161576584) (lf 139100905906333) (lf 64329148424243) (lf 10469769244)) (node (lf 1335331) (lf 14027432077) (lf 3326211) (lf 133052584837166))) (node (node (node (lf 109961364447366) (lf 16912449637) (lf 109961364447366) (lf 109961364447366)) (lf 11142049619144025096206) (lf 136903761928345) (lf 3293521)) (node (lf 10403094675) (lf 66524279136297) (lf 16712016103) (lf 85771570872336)) (node (lf 102814874558611) (lf 11953940565911115726914) (lf 68727329415253) (lf 737310)) (node (lf 1368103) (lf 53331750395921) (lf 3375385) (lf 12482773050))) (node (node (lf 13624500363) (lf 11879702701) (lf 68725718605853) (lf 3244381)) (node (lf 17044108140563) (lf 1414163272303001642) (lf 130307900137643) (lf 133050571571216)) (node (lf 8117288054694580748428) (lf 7047094345) (lf 2039929) (lf 1335360)) (node (lf 3825606697) (lf 102157552558725185994768402) (lf 3227941) (lf 827456)))) (node (node (node (node (lf 1335443) (lf 15435874390) (lf 1335443) (lf 1335443)) (lf 8633859947400709554314) (lf 14295916693) (lf 3359035)) (node (lf 11745222795) (lf 7852171315) (lf 133606435250403) (lf 3211631)) (node (lf 84628054252200188107210760) (lf 68723570860061) (lf 876591) (lf 136349643374616)) (node (lf 35736342732825) (lf 6241755211) (lf 139104597410012) (lf 16912769148))) (node (node (node (lf 10134610055) (lf 15704342624) (lf 10134610055) (lf 10134610055)) (lf 15906250925) (lf 48934106603545) (lf 3195205)) (node (lf 7674638256168252833928) (lf 101717107957911) (lf 6912794663) (lf 3506553)) (node (lf 17044376608779) (lf 1441187618913452080) (lf 1666395090623021106) (lf 128653330300956)) (node (lf 811043) (lf 8707854109071898132620) (lf 3514795) (lf 12214337590))) (node (node (node (lf 1812045835) (lf 136354877866086) (lf 1812045835) (lf 1812045835)) (lf 96218744414351) (lf 51133398278171) (lf 3359063)) (node (lf 14161207443) (lf 35737953443865) (lf 1117020816129425608) (lf 95667175669776)) (node (lf 1286173) (lf 1745101) (lf 112434528969722038816768052) (lf 15435874334)) (node (lf 88859811084653856798556166) (lf 14027432081) (lf 3244315) (lf 12483035194))) (node (node (lf 95118293082253) (lf 1466419) (lf 53332555702301) (lf 3440993)) (node (lf 30238650327059) (lf 103916399648939) (lf 129758144315562) (lf 10200793112)) (node (lf 8117414157133615890572) (lf 7047028745) (lf 1693419988130136120) (lf 1335382)) (node (lf 7046897705) (lf 16242082003) (lf 3162407) (lf 16241279040)))) (node (node (node (node (lf 2617319431) (lf 16912449622) (lf 2617319431) (lf 2617319431)) (lf 4094009387) (lf 16443482325) (lf 3506491)) (node (lf 44533509398543) (lf 4094074901) (lf 827491) (lf 3391859)) (node (lf 119307817394327) (lf 68723839311917) (lf 15906709681) (lf 10940022812)) (node (lf 35736342700049) (lf 7315529805) (lf 1139544861982818492) (lf 11677491246))) (node (node (node (lf 13355901063) (lf 15435874405) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 66526426882121) (lf 3342661)) (node (lf 3422724115) (lf 101167352037526) (lf 128108608413863) (lf 3375485)) (node (lf 32437673615379) (lf 581699) (lf 133605898215603) (lf 286750)) (node (lf 1859747) (lf 1712327) (lf 3293449) (lf 12214599734))) (node (node (node (lf 5033385995) (lf 138554169589866) (lf 5033385995) (lf 5033385995)) (lf 96218677297294) (lf 1558296054712647706) (lf 3490135)) (node (lf 7748434236364146507923) (lf 136901614297241) (lf 7315742763) (lf 9664225296)) (node (lf 85837127663781805736280076) (lf 1630279) (lf 136905641320661) (lf 16912449566)) (node (lf 127005338427527) (lf 14027432081) (lf 3359007) (lf 128655343566906))) (node (node (lf 1171471) (lf 92487031301390908245950482) (lf 139103053652125) (lf 3162467)) (node (lf 47830836371463) (lf 846779546229620890) (lf 16980484331) (lf 100065759117336)) (node (lf 1288047087694561294) (lf 15638077641) (lf 136904835801273) (lf 1335392)) (node (lf 90068884478223274941366282) (lf 6241820755) (lf 3326251) (lf 737347))))) (node (node (node (node (node (lf 548875) (lf 16241279043) (lf 548875) (lf 548875)) (lf 129205167038635) (lf 5973385237) (lf 3277107)) (node (lf 25840603750407) (lf 133603213598867) (lf 1585320401323098192) (lf 3211625)) (node (lf 83573018345606) (lf 1548349) (lf 130307900154029) (lf 10201284632)) (node (lf 53328528793629) (lf 58829979607051) (lf 2072701) (lf 15704342563))) (node (node (node (lf 2617434119) (lf 15704342618) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 1540279456911474758) (lf 3375425)) (node (lf 97317584773257) (lf 31339772796951) (lf 1908965) (lf 3309941)) (node (lf 6789122479188201341064) (lf 103916399599773) (lf 15839396016) (lf 10469531676)) (node (lf 10805805208) (lf 15906480331) (lf 3227907) (lf 15369355310))) (node (node (node (lf 84122371432583) (lf 16242221170) (lf 84122371432583) (lf 84122371432583)) (lf 3154468903) (lf 66526963769369) (lf 3342667)) (node (lf 5570256915) (lf 35737953558569) (lf 127008761233574) (lf 3539325)) (node (lf 50031738707979) (lf 630851) (lf 2007157) (lf 524318)) (node (lf 1417379) (lf 1630351) (lf 3178773) (lf 133053121708086))) (node (node (lf 13624270987) (lf 35737416605713) (lf 53332555817037) (lf 3440987)) (node (lf 116558434312338) (lf 33539064487979) (lf 13355929156955920744490) (lf 15369109520)) (node (lf 121506840682645) (lf 1646665) (lf 1117027414004498644) (lf 12482723875)) (node (lf 1035927981061849222) (lf 63228026216531) (lf 3522847) (lf 704576)))) (node (node (node (node (lf 1335431) (lf 786518) (lf 1335431) (lf 1335431)) (lf 129204361715851) (lf 14564368595) (lf 3424567)) (node (lf 96216999387271) (lf 1089973376418857106) (lf 1859683) (lf 3244397)) (node (lf 1253401) (lf 68723839311931) (lf 139104127393965) (lf 126454038577176)) (node (lf 35736342749201) (lf 15772246155) (lf 1711436585663037500) (lf 16643981347))) (node (node (node (lf 10134560903) (lf 827488) (lf 10134560903) (lf 10134560903)) (lf 15906218155) (lf 1777753) (lf 3522881)) (node (lf 7674638247921714299016) (lf 1396146674501730326) (lf 7047274595) (lf 3408249)) (node (lf 7969822190145161560200) (lf 138551150198956) (lf 1666395641519816786) (lf 10469810204)) (node (lf 319523) (lf 15906611405) (lf 3350935) (lf 136351119769646))) (node (node (node (lf 109961364504713) (lf 16913309820) (lf 109961364504713) (lf 109961364504713)) (lf 97318524510375) (lf 136354006204616) (lf 3162451)) (node (lf 12013707411) (lf 66524279136281) (lf 15638257865) (lf 9663922192)) (node (lf 102814874558603) (lf 1679561) (lf 68727329415221) (lf 786462)) (node (lf 30239724199943) (lf 53331750363153) (lf 3424537) (lf 12482797626))) (node (node (lf 7453250302387237781643) (lf 11879702673) (lf 68725987057749) (lf 3318163)) (node (lf 30238650343447) (lf 1414163272303001626) (lf 129207851638955) (lf 136349106503696)) (node (lf 8117414157133615939732) (lf 5436416009) (lf 66528305946681) (lf 548899)) (node (lf 3288670217) (lf 102158438002440724053245970) (lf 3260709) (lf 1876032)))) (node (node (node (node (lf 89070240874630) (lf 15704342614) (lf 89070240874630) (lf 89070240874630)) (lf 8633913990596238000266) (lf 14832836821) (lf 3391803)) (node (lf 11745222791) (lf 4094107701) (lf 1053968771944571042) (lf 3285391)) (node (lf 84628054252200188107194376) (lf 35738221977629) (lf 843823) (lf 138548666662936)) (node (lf 53328528777241) (lf 7315497035) (lf 139104597409980) (lf 100067235512366))) (node (node (node (lf 11208351879) (lf 16241279072) (lf 11208351879) (lf 11208351879)) (lf 15906349229) (lf 53332287348809) (lf 3227973)) (node (lf 1204243) (lf 100617327796375) (lf 13208337187768711561254) (lf 3539321)) (node (lf 32437673631771) (lf 1441187618913452064) (lf 134706483716307) (lf 133051376877596)) (node (lf 1368227) (lf 14027415751) (lf 3547567) (lf 12214362166))) (node (node (node (lf 1812062219) (lf 138553901154406) (lf 1812062219) (lf 1812062219)) (lf 96768768688294) (lf 51133398212635) (lf 3408215)) (node (lf 12013756563) (lf 66524816023593) (lf 1925227) (lf 100065222246416)) (node (lf 33537319477275) (lf 1876173) (lf 112434676543674628493180980) (lf 15704342558)) (node (lf 88859811120682653817520134) (lf 1712329) (lf 3326235) (lf 12483076154))) (node (node (lf 112710479126669) (lf 63225878470707) (lf 68725987057693) (lf 3490145)) (node (lf 47830836371475) (lf 103916399648923) (lf 129207784521898) (lf 10200834072)) (node (lf 17044242358287) (lf 14564270279) (lf 1693419987324829752) (lf 737315)) (node (lf 1400875) (lf 14228807826) (lf 3309863) (lf 16643981376)))) (node (node (node (node (lf 4764803079) (lf 786522) (lf 4764803079) (lf 4764803079)) (lf 4094042157) (lf 14832803989) (lf 3522875)) (node (lf 82208726765350394861289480) (lf 7852236853) (lf 860261) (lf 3424627)) (node (lf 101715631349909) (lf 68723839311901) (lf 15906513073) (lf 95667980976156)) (node (lf 53328528744465) (lf 5436448781) (lf 1139544861982818492) (lf 11677646894))) (node (node (node (lf 13356032135) (lf 15436914790) (lf 13356032135) (lf 13356032135)) (lf 3288719403) (lf 48934106505241) (lf 3162439)) (node (lf 1812127763) (lf 100617260679318) (lf 127008828350631) (lf 3391869)) (node (lf 50029859659795) (lf 614467) (lf 134156727894226) (lf 1335326)) (node (lf 434217) (lf 14027382927) (lf 3211535) (lf 12214640694))) (node (node (node (lf 5033517067) (lf 136355683172466) (lf 5033517067) (lf 5033517067)) (lf 1450033) (lf 1558296054712582170) (lf 3539287)) (node (lf 10182981059645284720658) (lf 12416630936) (lf 59930565173323) (lf 9664380944)) (node (lf 85837127663781805736230924) (lf 12027736542807803314182) (lf 139104664576213) (lf 11677319203)) (node (lf 127005875298439) (lf 14027399313) (lf 3408159) (lf 133053390143546))) (node (node (lf 17043571204107) (lf 92487031319405306755432466) (lf 138553297895628) (lf 3195235)) (node (lf 47832447049751) (lf 103366643826858) (lf 15906726093) (lf 102264782405656)) (node (lf 1288046537603203086) (lf 15638143177) (lf 136905574121688) (lf 1335397)) (node (lf 102816082665643) (lf 7852433491) (lf 3440943) (lf 786499))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981379) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129204227498123) (lf 7852499029) (lf 3309875)) (node (lf 9961448974183116652550) (lf 837769598262853778) (lf 1585320401323098144) (lf 3309929)) (node (lf 100065759912082) (lf 35738222026805) (lf 16980484301) (lf 10201333784)) (node (lf 18144022437905) (lf 12175328511995280900106) (lf 68727329366077) (lf 15704809578))) (node (node (node (lf 4764917767) (lf 16241279066) (lf 4764917767) (lf 4764917767)) (lf 11879686315) (lf 1540279456911474710) (lf 3408193)) (node (lf 114909770817673) (lf 11437233557518980268054) (lf 1941733) (lf 3342709)) (node (lf 7969822190145161576596) (lf 139100906021037) (lf 15570960560) (lf 10469687324)) (node (lf 10805805200) (lf 14832771277) (lf 3260675) (lf 126455514972206))) (node (node (node (lf 110511187435657) (lf 16643981413) (lf 110511187435657) (lf 110511187435657)) (lf 3154468879) (lf 103972048106303450790821912) (lf 3211601)) (node (lf 5570453523) (lf 35737953558553) (lf 1908841) (lf 3383707)) (node (lf 85231410240267290920763402) (lf 696387) (lf 68727597867123) (lf 548894)) (node (lf 1876141) (lf 114362766901390) (lf 3277077) (lf 136351656640566))) (node (node (lf 11476885643) (lf 35737416572945) (lf 68725987057755) (lf 3490139)) (node (lf 116558702747794) (lf 33539064487963) (lf 130307900334283) (lf 126453501706256)) (node (lf 121508719763613) (lf 5436416071) (lf 1135041812513980628) (lf 12483584058)) (node (lf 3288670247) (lf 50033618214931) (lf 3178789) (lf 737344)))) (node (node (node (node (lf 1204363) (lf 827478) (lf 1204363) (lf 1204363)) (lf 129205167022219) (lf 14832804051) (lf 3506487)) (node (lf 9731956871) (lf 3825639475) (lf 63229100089443) (lf 3309933)) (node (lf 48932092846103) (lf 68723570860085) (lf 9298226494919463764140) (lf 128653061865496)) (node (lf 53328528793617) (lf 128656552321162) (lf 1711436585662906428) (lf 16644333688))) (node (node (node (lf 11208302727) (lf 1876064) (lf 11208302727) (lf 11208302727)) (lf 12685025453) (lf 53332287348821) (lf 3547567)) (node (lf 7674638256168252850316) (lf 1396146124410372118) (lf 7047274567) (lf 3424633)) (node (lf 1269787) (lf 138551150084252) (lf 1666395641519816754) (lf 15369207836)) (node (lf 352291) (lf 14832738445) (lf 3449251) (lf 138550143057966))) (node (node (node (lf 1138699) (lf 128658296356966) (lf 1138699) (lf 1138699)) (lf 97318524510351) (lf 119311240331416) (lf 3277139)) (node (lf 10403111059) (lf 35737953542169) (lf 136904835915977) (lf 9663963152)) (node (lf 85772310036618) (lf 1745097) (lf 68727597867093) (lf 827422)) (node (lf 56628540203047) (lf 1513254010118275088) (lf 3490073) (lf 12482953274))) (node (node (lf 86321394720907) (lf 11879686289) (lf 53332555767837) (lf 3375457)) (node (lf 47830836387863) (lf 1414163272302936090) (lf 129758144512202) (lf 138548129792016)) (node (lf 8117414157133615939724) (lf 7047159881) (lf 1693419988130267224) (lf 1335363)) (node (lf 7046832169) (lf 102158438020455122562727954) (lf 3309861) (lf 15435874368)))) (node (node (node (node (lf 1105927) (lf 16241279062) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 16443449557) (lf 3440955)) (node (lf 1187857) (lf 3825639445) (lf 1089997568963535010) (lf 3482023)) (node (lf 88520954929301) (lf 68723839311925) (lf 201217742258222) (lf 10469228572)) (node (lf 35736342732817) (lf 5167996941) (lf 139104597278908) (lf 102266258800686))) (node (node (node (lf 13355835527) (lf 16643981408) (lf 13355835527) (lf 13355835527)) (lf 15906218125) (lf 66526963769431) (lf 3260741)) (node (lf 1543675923) (lf 101167352135846) (lf 128108608643271) (lf 3187075)) (node (lf 50029859676187) (lf 1441187618913386528) (lf 134706483716275) (lf 136349911810076)) (node (lf 1400995) (lf 1712331) (lf 3383707) (lf 12214517814))) (node (node (node (lf 2885804043) (lf 133056611369066) (lf 2885804043) (lf 2885804043)) (lf 96768768688270) (lf 1558296054712647754) (lf 3424599)) (node (lf 14161240211) (lf 66524816023577) (lf 7315742819) (lf 102264245534736)) (node (lf 51131384569883) (lf 1876181) (lf 112434676557187076642734132) (lf 16241279006)) (node (lf 100617059360903) (lf 14027399313) (lf 3391773) (lf 15369453626))) (node (node (lf 112711552966797) (lf 63225610002451) (lf 105181121531399715324264476) (lf 3514795)) (node (lf 47832446984211) (lf 103916399583387) (lf 1941613) (lf 10939990040)) (node (lf 1288047087694594070) (lf 15638012103) (lf 136905641238745) (lf 1335386)) (node (lf 32438747488267) (lf 1744981) (lf 3244331) (lf 16912449600)))) (node (node (node (node (lf 1543626759) (lf 827482) (lf 1543626759) (lf 1543626759)) (lf 3288702989) (lf 16443416725) (lf 3277117)) (node (lf 82209907429036952849072140) (lf 7852171285) (lf 893029) (lf 3506547)) (node (lf 119307817394325) (lf 68723570810909) (lf 15638077617) (lf 100066027552796)) (node (lf 53330676293657) (lf 7315628109) (lf 3162371) (lf 11677679662))) (node (node (node (lf 7305658333200028598407) (lf 15704342629) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941189316623) (lf 66526426882073) (lf 3211591)) (node (lf 3422740499) (lf 1515577) (lf 127558852821190) (lf 3416479)) (node (lf 32437673615371) (lf 680003) (lf 134156727894194) (lf 11677319198)) (node (lf 434221) (lf 1712271) (lf 3244303) (lf 15369420854))) (node (node (node (lf 11476770955) (lf 138554706460786) (lf 11476770955) (lf 11476770955)) (lf 35737416622125) (lf 1558295504352788506) (lf 3293529)) (node (lf 10182981059645553156114) (lf 16644513974) (lf 7181459531) (lf 9664413712)) (node (lf 88521223397525) (lf 15503794375) (lf 139104933028053) (lf 11678277678)) (node (lf 819750800901554310) (lf 1728595) (lf 3440927) (lf 136351925076026))) (node (node (lf 17043571204103) (lf 102816619585683) (lf 121510263619740) (lf 3342691)) (node (lf 47832446984199) (lf 103366643826842) (lf 15906726061) (lf 10201071640)) (node (lf 1318945) (lf 15638012041) (lf 136905574121656) (lf 1876131)) (node (lf 96218878664843) (lf 5704933397) (lf 3457327) (lf 827459))))) (node (node (node (node (node (lf 1138823) (lf 16912449603) (lf 1138823) (lf 1138823)) (lf 102816082649227) (lf 6241820693) (lf 3359031)) (node (lf 96216999387275) (lf 1089973376620322978) (lf 1585320401323032608) (lf 3359083)) (node (lf 100065759912070) (lf 35738222026797) (lf 16980484269) (lf 10201374744)) (node (lf 35736342749209) (lf 15772262603) (lf 68727329235005) (lf 16241279011))) (node (node (node (lf 4765048839) (lf 16643981402) (lf 4765048839) (lf 4765048839)) (lf 12684992683) (lf 1540279456911376406) (lf 3440961)) (node (lf 6493974569610265067656) (lf 1396146674501828646) (lf 2007269) (lf 3252619)) (node (lf 7969822186296669536392) (lf 139100906021021) (lf 1990771) (lf 10469720092)) (node (lf 10805772432) (lf 15906513101) (lf 3293443) (lf 128654538260526))) (node (node (node (lf 109960827576454) (lf 16644874360) (lf 109960827576454) (lf 109960827576454)) (lf 3154436111) (lf 136903762026649) (lf 3244369)) (node (lf 10134659219) (lf 66524816023607) (lf 13282128667113555558440) (lf 83572547584016)) (node (lf 85232590957988797898440714) (lf 630857) (lf 66528306159701) (lf 704542)) (node (lf 15302230178) (lf 1712209) (lf 3326229) (lf 138550679928886))) (node (node (lf 13624369291) (lf 97318524526737) (lf 53332555816989) (lf 3539291)) (node (lf 1237015) (lf 11584825526706189451290) (lf 130307900334251) (lf 128652524994576)) (node (lf 6936696433977169445004) (lf 5973352521) (lf 1135043461982748884) (lf 524323)) (node (lf 3825541159) (lf 63227757748243) (lf 3195173) (lf 786496)))) (node (node (node (node (lf 1335435) (lf 1876054) (lf 1335435) (lf 1335435)) (lf 6862972516324592599178) (lf 16443416787) (lf 3522871)) (node (lf 11745239183) (lf 4094074931) (lf 106993846205060452603936802) (lf 3162479)) (node (lf 84628054252200188107210772) (lf 68723570860077) (lf 876647) (lf 133051108442136)) (node (lf 53330676293663) (lf 5436448843) (lf 1711436585126035516) (lf 16912449571))) (node (node (node (lf 13355786375) (lf 15435874400) (lf 13355786375) (lf 13355786375)) (lf 11879686285) (lf 66526426882133) (lf 3178821)) (node (lf 7674638256168252850312) (lf 101717107957927) (lf 6913024071) (lf 3449251)) (node (lf 17044376608787) (lf 35738222010417) (lf 1666395641519685682) (lf 126454307012636)) (node (lf 417827) (lf 15906480269) (lf 3482023) (lf 102266795671606))) (node (node (node (lf 1006739467) (lf 133056342933606) (lf 1006739467) (lf 1006739467)) (lf 97318524477583) (lf 51133398278219) (lf 3342675)) (node (lf 12013723795) (lf 66524816023605) (lf 16712016073) (lf 10939924496)) (node (lf 102264984453258) (lf 1876169) (lf 68727597867061) (lf 1875998)) (node (lf 88858040197222780681601030) (lf 1712333) (lf 3522841) (lf 12482986042))) (node (node (lf 95117487743115) (lf 97318457409680) (lf 68725987057741) (lf 3408225)) (node (lf 47832447000599) (lf 1414162721943142426) (lf 129758144512170) (lf 85772107743256)) (node (lf 8117414155484147122316) (lf 5973286921) (lf 1693419988130267192) (lf 704547)) (node (lf 3825541129) (lf 133604958691475) (lf 3326245) (lf 15704342592)))) (node (node (node (node (lf 1006706695) (lf 16643981398) (lf 1006706695) (lf 1006706695)) (lf 3288703019) (lf 14564368533) (lf 3473723)) (node (lf 44531361898509) (lf 7852204085) (lf 1089999767986790562) (lf 3359091)) (node (lf 101715631349911) (lf 35738221912093) (lf 15906709713) (lf 10469269532)) (node (lf 53330676293661) (lf 6241787981) (lf 139104060407996) (lf 11677466670))) (node (node (node (lf 11208417415) (lf 16912449632) (lf 11208417415) (lf 11208417415)) (lf 8707709976289488486540) (lf 53332287348761) (lf 3293509)) (node (lf 1812111379) (lf 101167352135830) (lf 128108608643239) (lf 3219847)) (node (lf 50031738724379) (lf 1441187618644951072) (lf 134706483585203) (lf 138548935098396)) (node (lf 1466531) (lf 14027415695) (lf 3178761) (lf 12214550582))) (node (node (node (lf 5033287691) (lf 136355146301546) (lf 5033287691) (lf 5033287691)) (lf 96768768655502) (lf 12765561280206010400794) (lf 3473751)) (node (lf 14161436819) (lf 66524279021593) (lf 7315742795) (lf 9664200720)) (node (lf 85837127663781805736280084) (lf 125358554317000) (lf 139104933028083) (lf 16643981342)) (node (lf 127005875364007) (lf 1712273) (lf 3490077) (lf 126456320278586))) (node (node (lf 918828891648401546) (lf 92484965266054652776169490) (lf 139103053717661) (lf 3539297)) (node (lf 30238650327047) (lf 102816351084699) (lf 13429720636300764741676) (lf 95667712540696)) (node (lf 1288047087694594062) (lf 14564335817) (lf 136905641238713) (lf 786467)) (node (lf 58827831894059) (lf 5973385299) (lf 3309867) (lf 704579)))) (node (node (node (node (lf 2617368583) (lf 1876058) (lf 2617368583) (lf 2617368583)) (lf 7315267629) (lf 9003002018649834406036) (lf 3309885)) (node (lf 82209907429036952849072136) (lf 1499191) (lf 958565) (lf 3539315)) (node (lf 119309428007061) (lf 68723570745373) (lf 15839592656) (lf 102265050841116)) (node (lf 53330676293649) (lf 6241755149) (lf 3187075) (lf 11677728814))) (node (node (node (lf 22541666230281) (lf 15705350250) (lf 22541666230281) (lf 22541666230281)) (lf 3288719399) (lf 66526963769429) (lf 3342663)) (node (lf 5570224147) (lf 35737953558581) (lf 127558852821158) (lf 3441021)) (node (lf 50029859659787) (lf 811075) (lf 134156727763122) (lf 12214255646)) (node (lf 827437) (lf 1663175) (lf 3375377) (lf 126456051843126))) (node (node (node (lf 10403045515) (lf 138555109113976) (lf 10403045515) (lf 10403045515)) (lf 35737416622121) (lf 1810525) (lf 3359067)) (node (lf 86321931657363) (lf 16644513944) (lf 7181459499) (lf 9664462864)) (node (lf 103914654638235) (lf 15503777927) (lf 9298276040563618513108) (lf 12214255651)) (node (lf 1035927981531652258) (lf 50033618231379) (lf 3473695) (lf 138550948364346))) (node (node (lf 25840603766799) (lf 133603213631667) (lf 138553297895580) (lf 3457383)) (node (lf 100615582834835) (lf 103366643761306) (lf 139104127639757) (lf 10201096216)) (node (lf 18144022470681) (lf 1663051) (lf 136905573990584) (lf 15435874339)) (node (lf 129204361732267) (lf 6241853525) (lf 3522863) (lf 15435874371))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1762430c37706ad 0x218e31185d98d8a 0x1abc2fd486582ea 0x219e36286228bf7) (w 0x5d2434c8630669 0x1f740c7886b8282 0x18aa436c8270eae 0x16c4314462b8b66)) (q (w 0xbf2437c5e1066e 0x1abc3564871825a 0x15bc43ac62710e7 0x1f4243cc33710ef) (w 0x124425e487b8282 0x21fe357867090fb 0x15c424488818d5a 0x22160c784889107))) (q (q (w 0x1aa2443c5d90cd9 0x1b1433648898d8a 0x184636286109117 0x19ac2f6488d8cda) (w 0xd24447c1c10c6e 0x19fe2d7867e9123 0x181a449c2810025 0xaf415b48899112)) (q (w 0xf441ea8356912b 0x22664408570912f 0x178a44dc5b10d61 0x5040bb889d8b66) (w 0x22861048258913f 0xae2451c27f056d 0x13b2452c10103aa 0x1a542ef48a78a66)))) (q (q (q (w 0x3ec43548a98bfa 0x1d02456c18f1157 0xada457c73d0412 0x39c15b48b181fe) (w 0x22d60a081769167 0x62c36f48b7831e 0xa0c00948b9831e 0x1ad430048bb836e)) (q (w 0x70413c85e50c03 0x22fe16382a6917b 0x12e61ba84b909a1 0x162a460c30b0661) (w 0xd5a186c54f061a 0x18c27848c3879e 0xc0c438406384aa 0x624075817890e3))) (q (q (w 0x89c1158592918b 0x23263088622918f 0x13e428f48cb85d2 0x233e0eb84be919b) (w 0x1e5c3d887ed0992 0x234e27c84ec91a3 0x235619a886302f1 0x235e35d86bd0cdd)) (q (w 0x4a46cc32705f9 0x16d435c48db8ee2 0x237e33a867291bb 0x238e24388e18c52) (w 0x121a2d6c5ad0c15 0x1af431248e5910e 0x23a619a88e78d76 0x19b4475c6c50cbd))))) (q (q (q (q (w 0x23be2d8861891db 0x176c309c6bd0c25 0x23be477866491e3 0x23ce3e88327106d) (w 0x52c3bac7750025 0x1ae247ac7cf0292 0x238c19a48f791d6 0x23ee3c8801291f3)) (q (w 0x4a3b4c7690025 0x1d9400947798ef2 0x23f60eb82528ecb 0x17f247fc8e10669) (w 0x1df400945af8b5e 0x181a3bec3570bfb 0x226c2b849018d8a 0x240e43a85709137))) (q (q (w 0xaac482c9010c45 0x242613882ea920f 0xaac485c5b10c19 0x129c2c8490d8bc2) (w 0x1abc32a490f894a 0x109c489c5dd1223 0x245e3628650922b 0x16b42ee49198d52)) (q (w 0x1d863b080129237 0x19622ffc5b30bfd 0xb1c40b489b9136 0xaea48ec7e30f6a) (w 0x10d43e2491f83ae 0x19b2490c7b90f6a 0x1af435d4923922e 0x16c62d885e08d77)))) (q (q (q (w 0x1ee43f382c71069 0x203c3b881c68bc3 0x249631783488ee3 0x249e25284a70b25) (w 0x1e464258791038d 0x17ba494c513098d 0x223a2d5c1c10b56 0x9622f7c349052a)) (q (w 0x962447c2070122 0x34c157801300be 0x24ae0fd82ff05f6 0x15fa328c651084d) (w 0x129c29e492d8aae 0xbf403282fa925f 0x1e7c10387789263 0x24d610484f09267))) (q (q (w 0x14f249bc6130c11 0x124427749398aae 0x24f635e86609277 0x250622c893f8ca6) (w 0x11624a1c4c910a5 0x155c2bd494587c6 0x25262648810928f 0x13022fdc5fb0c15)) (q (w 0x75c12c460b83ae 0x25361f188209297 0xc2439b494f909e 0xc2439749518616) (w 0xc243ed49538fae 0x223c00949558e66 0x8ac129488f8e82 0x5e24abc2690a46)))))) (q (q (q (q (q (w 0x1d74009486f90de 0x1236246883092b3 0x256e39481351035 0x257625084a70a75) (w 0x257e048820704a9 0x13420f0c1b303c1 0x2586291852106f2 0x258e25184a70af9)) (q (w 0x259607f827d056d 0x259e1bb837b0a49 0x25a63cd84350f55 0x25ae3cf85111061) (w 0x1ca441b84691035 0x89c11984f092db 0x1a1e362868692df 0x1a6a4b8c261066d))) (q (q (w 0x25ce30a869b8d5e 0x14824bac6c50d2d 0x239c199497789ea 0x18224bdc58d12f3) (w 0x1a5a304c6990d7a 0x1844354469791ba 0x25f6252850c91bb 0x9524bfc6bb0d55)) (q (w 0x188c199498183f6 0x261646482ea9307 0x17ec15349878666 0x262635a859c8bf7) (w 0x262e0e080050bca 0x15c22a3c5470ae1 0x15143ab498d8886 0x264618182fc931f)))) (q (q (q (w 0x148a34cc6bd0d31 0xb1c3f7499384b6 0x263c3ac499590ae 0x167c2ce8004931f) (w 0x16d430382a88b3f 0xaac44485728b6b 0x95c1128212932f 0xc0c199499984b2)) (q (w 0x9624cdc2fd0c46 0x26664cc81b3036a 0x267616282c70e21 0x77a464c8c905d9) (w 0xb1c3cb41df8366 0xb143d7499f8f26 0x268e1e983569343 0x186a4d2c27305dd))) (q (q (w 0x15142c645b38b66 0x2636165898c8c37 0x12560dc84a10929 0x13ca4d3c4730b11) (w 0x1f9a4d4c06500ce 0xb1c19b49ab8636 0x26be27c84ee935b 0x16524d8c20904a9)) (q (w 0x16424d9c5430606 0xb1c3a149b589f2 0x26e648282a8936f 0x26ee22f85430b29) (w 0x1a2249bc93705d1 0x8c412a46898d2a 0x8b412a49bd8456 0x9cc17549bf844e))))) (q (q (q (q (w 0x270e265851e9383 0x165a4e2c4f50a3d 0x1ad432549c78832 0x150c2b8464b8c5e) (w 0x190635a86409393 0xaaa4e5c4c50ae5 0xb2c3f949cd8392 0x27461ae84bc939f)) (q (w 0x147a4e9c41306ad 0x13d44c944d189a2 0x275e206835693ab 0x15c24ecc5650af5) (w 0x27762a289db887a 0x18ba37ac6f50025 0x26261a480051312 0xc024efc27f0575))) (q (q (w 0x10542c849e184fe 0x124e250849293c7 0x120247fc8ff0909 0x14ea23fc47f06a2) (w 0x241419b44818832 0x1e4c03f86d293cb 0x27a6489842493cf 0x5d44f5c8870909)) (q (w 0x27be076817493db 0x15024f8c31105d9 0x12ec24a49f384fe 0x27d635e85da8977) (w 0x62c17588f102ed 0x124429d49f78616 0x27ee47882ec93f3 0x5e24fec2330b21)))) (q (q (q (w 0xcca4ffc2a91236 0x240c1994a018636 0x14361d5850c9207 0x14ec26285430ad9) (w 0x13242924a03897a 0x109c4918488940b 0x19864fa8660940f 0x27d60a0845b10d6)) (q (w 0x1914002807d0799 0x18c435a86b70b3a 0xe3c02b83490c5e 0xf941ef89888b3b) (w 0x96c26285248c5f 0xb54504c3370ae6 0x4c0fe81c69417 0x14241ab4a0d83b2))) (q (q (w 0x1222507c9670a42 0x4cc0ba4a11910e 0x3b421b89149427 0x119422d4a1593de) (w 0x11644768484942f 0x16a431086429433 0x1e5250dc005070a 0x9fc29e4a1d84fe)) (q (w 0x288627e81c6943f 0x1962511c18f0f2d 0xbf43ca490b9216 0x289e13882a8944b) (w 0x5d448dc91b0551 0x195443f84849453 0x21fe03c83c48cab 0x1834515c4b10559))))))) (q (q (q (q (q (q (w 0x28b607d86730cea 0x28863d1875d1441 0x28be212891302f1 0x5d2508ca1102e9) (w 0x28c607d8915922a 0x1c6a519c20d13c1 0x1b143284a35864e 0x3ec242866d145a)) (q (w 0x18e631c83488ca3 0xaa4242888b0c0d 0x222e07581890c0f 0x181a473c8e70b1d) (w 0x1e4c3cb899f031e 0x28de1e38486945b 0x194251cc5170af5 0x19d432c4a3b831a))) (q (q (w 0x28f610688ba8cb3 0x28fe33b862b1401 0x183a516c0fb1459 0xc44175460f8c5a) (w 0x290e30782ac9483 0xf12522c88702ed 0x10ac242436186c2 0xadc01b81e0948f)) (q (w 0x13ec1ab4a49856a 0x293647684869497 0x1c6a527c2ff0f29 0xc0c096815302d6) (w 0x3ec0ba415382fa 0x18dc33586a294a3 0xd22529c3490aa6 0x19b424146338c66)))) (q (q (q (w 0x295e1af84c294ab 0x164252cc4c90af5 0x19b42434a5b8aae 0x1e540a082ee94bb) (w 0x29862a1858c94bf 0xd22531c14108b5 0xbc42c946378c6e 0x8940e34a658a7e)) (q (w 0xf3c278852314cf 0x1e8c5108357070e 0x5045274a698eba 0xb644514a4f825a) (w 0x4d451a879494d7 0x192c1a44a358282 0x199633a86648c97 0x9fc2f1886b0f29))) (q (q (w 0x194433b87930c5a 0x1bdc0768189090a 0x178e138842b088e 0x504243888d05dd) (w 0x288c2918795078e 0x13c40f982250406 0x197c5278a16911b 0x1e5c19b86230d8a)) (q (w 0x148c12d8a23045a 0x22341bf84eb076a 0x178c2bf82bd038e 0x1e8c3ae84650e7a) (w 0x9c429d87a51442 0x1e6c53485590a7e 0x219c32f45e38f3e 0x4dc0cb845b0666))))) (q (q (q (q (w 0x25bc3ca837f0f2e 0x1c6c0e382bd064a 0x11dc181879f0afe 0x296c2c9845f0826) (w 0x1e8c3ae85e30f5a 0x178e53485591442 0x1e7232fc0fb0551 0x38420f45e38bc6)) (q (w 0x1b1651f8484883f 0x121450b81530b19 0x119433886630d7e 0x1afe43a833282a7) (w 0x28ec3c9827f14bd 0x1e52433c27108ca 0x29941818a3505ce 0x186443387ad0b26))) (q (q (w 0x63424486730cea 0xf5c27886d103e6 0x25a426883c7076a 0x9c43ce873d0f3e) (w 0x178c3d287a30a7e 0x1482173c79b1442 0x1ac42b684c514ce 0x120c27886730cea)) (q (w 0x119426883c7076a 0x1eb43cf89690f3a 0x1d7417385430ab6 0x29a42f187ab0f46) (w 0x4b422c42e79442 0x19ce26285208bc7 0x219e1788227041d 0x15b2446c38706ad)))) (q (q (q (w 0x224c4cf4a3b898a 0x1ab4501857106be 0x1d744b481530d5e 0x1eac29d85430a82) (w 0x10642ac87ad0f3a 0x24ec034855b083a 0x1244276837f0a76 0x22343cf82e71442)) (q (w 0xb9c24884ed0f46 0x132428f41539442 0xadc01b82b485cf 0x1d7606580e48d5b) (w 0xa2a249c1b90925 0x6cc0ee428b836e 0x157e253855e83bb 0x15922b1c4a70ac5))) (q (q (w 0x6e424b4565894e 0xa260db8288892f 0x84a107c1b5041d 0x6d41084213836a) (w 0x78e0d981e28423 0x158225cc4a30971 0x6dc1434561894e 0xa160db8284850f)) (q (w 0x219a2b3c4a70acd 0x6b40fc4867836e 0x131e24d84c683f3 0xe122a9c49f0aa5) (w 0x127c2aa43858676 0x154624f85508aab 0x9e213dc1af04f5 0x6bc13b4279835e)))))) (q (q (q (q (q (w 0x73e0d581ce84ef 0xfb227bc49d09ed 0xcf41f443ed867a 0xfae19e83ea87d3) (w 0x7420e9c1ab03a5 0xce41ad41d18356 0x6c60d8848e86b7 0x22f2247c49b1251)) (q (w 0x6d45064893835e 0x24a619d8a1a917b 0x18ba447c73b111d 0x70c495462f867a) (w 0x2e00581c69257 0x122d3c5a70009 0x168400245a98b52 0x168e2d180048b43))) (q (q (w 0x702002c5a50009 0x179c0e045a58bca 0x179e2f481c08bcb 0x7022f4c5eb0381) (w 0x18c41a441c18bda 0xd2631a83488bd7 0x14522f6c6910a29 0x1af42ea45158d1e)) (q (w 0x172e35785ca8bab 0x17322e0c6950b81 0x19d42eb45cd8cea 0x173e31685ce8baf) (w 0x18ea316c6b50cf1 0x1ad42f846318d6a 0x145635a85148be3 0x168231ac6b70cf5)))) (q (q (q (w 0x1adc2f245a18d6e 0x17ae35b85ea8bcb 0x179a2d1c6a70b45 0x1a9c31945e78d4e) (w 0x1634980048c67 0xd222f4c6930bd1 0x19ac2dc43498d26 0x18ee33586488b73)) (q (w 0x169a324c66b0cb9 0x19ac31b45a78cd6 0x171e31085c68c6f 0x17e22e9c6210ba5) (w 0x18842d445f98c42 0x6ce0d980128b53 0x4a0dcc1b90025 0x6d400941a98352))) (q (q (w 0x6de0db8012836b 0x4a0e1c1c30025 0x1dec00946218eda 0x19ae39d80128cbb) (w 0x4a33ac7810025 0x1c6400946798f12 0x1a3e3c680128cf7 0x4a348c7850025)) (q (w 0x3c0e340138d9e 0x4600881c6801f 0x6c624c833f0361 0x28520e3c4a1092d) (w 0x10bc31b44978312 0x76c142442f8872 0x1a4e30982ea8933 0x6da34ac1371481))))) (q (q (q (q (w 0xcca353c00f0016 0xeac29146af8612 0x1ade113832c8d6b 0x181235ec66102ed) (w 0x246421246058b4e 0x143c3d246cf8ae2 0x1cee21781c08e33 0x15ca349c6930bb5)) (q (w 0x4d4528476d90e6 0x1e0628284d08ef7 0x1502240c40d0901 0x25f2207c53d081e) (w 0x1e1628f85250462 0x16a23c4c66108b9 0x1e360bc80f901e6 0x29624cfc3190b55))) (q (q (w 0x239c19a4a038ab2 0x34606883f291cf 0xfca506c23104dd 0xc0c2c74a1581ae) (w 0x28fe12d83349437 0x131419b88750ae5 0x2906291851f04b6 0x3c008800b12b1)) (q (w 0x297e1ee853e949f 0xb4c4c54a6584e2 0x2256138889494cf 0x149427a825b11cd) (w 0x224a473c4c90a3e 0x3ec4374a6985a2 0x29be315833294db 0x1162367c0ef0d9d)))) (q (q (q (w 0x13d42914a718cc2 0x162253ac58f14e7 0x1aec22a852b09b6 0x1a54294845889b7) (w 0x218c1994a778b1a 0x23a6474858c94f3 0x109253dc3270b29 0xcc0d94a7d81de)) (q (w 0x2a0613888b294ff 0x14aa367c2cb0d9d 0x18dc3424a838a86 0x2a1e0768424950b) (w 0x1aa419989b30ae1 0x26ce32d89170c56 0x2a2627b86370d19 0x1a0c2634a8b8446))) (q (q (w 0x12bc29545e58bca 0x282a547c423151b 0x17742ec88730c46 0x2836506851e9523) (w 0x2942549c12d02e9 0x13f42904a95825a 0xaf42a1857e952f 0x11a409b8a769533)) (q (w 0x4d4234845894ef 0x4b413882fc9537 0x2a7e2b18590953b 0x293a550c3a109d9) (w 0x2a8e1948a4f8f46 0x1e5c552c19711fd 0xc0c291871b04b6 0x16442c983a508f2)))))))) (q (q (q (q (q (q (q (w 0x192c1f54aa78a0a 0x13441d289b487d7 0x131a325c4910a66 0x11e41ab4aa983e2) (w 0x2ab62cb8aab88ee 0x1e8c09a8a350e36 0x2ac61bf8454955f 0x54c24883dd09da)) (q (w 0x278e20989e29567 0x6741994ab5953e 0x163411184f6956f 0x1a2c27b4ab98b12) (w 0x162426289c48d17 0xf7422c4abb8ada 0xde42904abd825a 0xc640e043798a46))) (q (q (w 0x2b0619b8796957f 0x13b2561c25b066d 0xa5c2a94ac58922 0x702563c56d0ae6) (w 0x2fc1f64ac985a6 0x1482565c423084e 0x2aa42b84acd845a 0xa8c13b4aa98ada)) (q (w 0x162c10f83348547 0x235c2424acf8632 0x2b46470848491af 0x1a3455c4ad38666) (w 0x17cc0e84ab98c6e 0x130c1ba84be95ab 0x2b562d38ad486eb 0x147a552c3091549)))) (q (q (q (w 0x229c4da4ad7878e 0x17c40e748a789f2 0x17c61448300839f 0x233256cc8e502e9) (w 0xbfa56dc37706f6 0x2b7e1068add8296 0x1632570c3590979 0x80c17f4ae38606)) (q (w 0xd2c265878495cb 0x1aec4398aba95cf 0x2ba60d8852a9577 0x228a575c27f0569) (w 0x31c07248a3857a 0x25da063c1290256 0x1aec19a858f04b6 0x121c33b866f0c56))) (q (q (w 0x15f2473c8e7078e 0x17d40fc49778a86 0x239e26488e68beb 0x1642576c03b03b9) (w 0x2bb425e4aef8a0a 0xa2c15d4aed897e 0x2bce215857e95e3 0xd5a57ac4fb09d9)) (q (w 0x133425e4af7899e 0x1124223835695f3 0x2b0615e8ac095f7 0x218620983a510c1) (w 0xc2c2c68a990665 0x2bf618583329533 0x165a57fc30b0669 0xa22580c501064a))))) (q (q (q (q (w 0xbec581c2ff01a6 0x6240768a06960b 0x2c2613e82ba960f 0x1404585c3290b2d) (w 0x2a0e0d88a82961b 0x9ba587c4c51199 0xc2c47f4b11844a 0xdfc47584549627)) (q (w 0x2c5e18588e6962b 0x1222573c37715cd 0x14245274b1991c2 0x29be1818a6e9637) (w 0x15fa58ec0eb02e9 0x9fc17e4b1f85b2 0x16241e389c49643 0x119433686b90906))) (q (q (w 0x29e03880a6938b 0x164a591ca210a3d 0x285429e4b258a0e 0x9fc5244a158a76) (w 0x29de1888a76964f 0x1e9c28784c90f49 0x2cae43085909653 0xd6a596c50515f5)) (q (w 0x16a4494863f068e 0x116401280590176 0xd1e212842308aa 0x2562597c1e51121) (w 0xe124acc08d0112 0x13b2320c9250c82 0x13240f04b31892a 0x2cd62ae83569667)))) (q (q (q (w 0x17b452c86351505 0x19b44ba8a838952 0x9942d54b3787c6 0x1e5c19983370632) (w 0x19142bf83cd057a 0x18e42f585430a96 0x1d6c3cc87a11572 0x2ce613685229573)) (q (w 0x1b445278b3b89fa 0x134c2438ab90792 0x29f621b8a7c9573 0x2cf62c082d915d9) (w 0x2cfe0bb81310f19 0x1094211802506b5 0xd1e1f183469683 0x19c24e2ca3b1389))) (q (q (w 0x121451dc66f1576 0x2b6c4f1844a9577 0x1aa44e24b4389f2 0x245c4ba8a8e938b) (w 0x2a3e1f18545138a 0x17b44ba863515d1 0xf8c2a28a8f138a 0xdfc2548b308bdb)) (q (w 0x2a3e1c38af48c6b 0x18f2440c8810909 0xd3423e4ae98bd6 0x2d1629482a895eb) (w 0x2cc25a3c0fb02f1 0x18d422a4b3186fe 0x245c26983e3068e 0x2884559463591d6)))))) (q (q (q (q (q (w 0x2d2614688929567 0x2d2e31b86a30aa1 0x14fa4e9c3a113a5 0x13025a6c86b143a) (w 0x10045a54b4f898a 0xa6e2c785890536 0xd6415e89cd0981 0x3bc2ac84270afa)) (q (w 0x2d463cd86f7089a 0x268a571c54315c5 0x133c3c249a3879e 0x22d25a9c35707a6) (w 0x2c6c3c24b5593d6 0xd5a58dc4c90a3e 0x2d5e27c8adb13c6 0x2d664da840d02a5))) (q (q (w 0x296c5ac84930901 0x1e8c1e78a3906ae 0x155c2bd84cf14b2 0xd2c1a8844a96b3) (w 0xbbc186827896b7 0x1427084d70c06 0x50407c807b08b6 0x2fc50c430d916a)) (q (w 0x22ac0a0886b061a 0xc3650e8792817f 0x274624884cb13a1 0x109a50ecadf1175) (w 0x23ac1a34b5d86b2 0xd1e242866d122e 0x9da35ec6bd08b1 0x152c00285310c06)))) (q (q (q (w 0x162401284af01f6 0x1aec211842509ea 0x19bc48b89750c6a 0x4ec09f81410cda) (w 0xf8c50c8485068e 0x1324591427789a6 0x13b41158a4e8a97 0x23ac22a837f09e6)) (q (w 0xe3c4944b5f8cda 0x3e4079813f16c3 0x23ac0bc817708aa 0x1ae455c4b638bb2) (w 0x4ec2ce4ab98c46 0x23ac5b1845508b2 0x2d7c2438ab90b3b 0x10b43d0854b092a))) (q (q (w 0x1d6c13b842b0866 0x1e6c1f184d30f32 0x1cf43ce87ad0f52 0x2cdc24a8b5e8a97) (w 0x10ac2a583c7090e 0x1d6c3cc84d304ee 0xf8c3d6873d0f3e 0x152e3cd879d0f52)) (q (w 0x245c3d28ae10845 0x1214336850f1652 0x2cf255cc7a707c6 0x1bdc38c8ae18992) (w 0x2ae42158719886e 0x1e7c2a587a7038e 0x152e3cd879d0f52 0x25d422a84dd0a55))))) (q (q (q (q (w 0x15144e285ed11d6 0x1e7c2a587ab12d2 0x1e743d483e30f5a 0x1cf43cf8a230f36) (w 0x17b64e88ab28a97 0x54c1e984cf1645 0x1e4c53586f6938b 0x39c07d80ed0f2a)) (q (w 0xf7450c84250282 0x12143368917138a 0x29ae2488ae093a3 0x1e5417e83931435) (w 0x4fc0a085390c82 0x115422c8b5f025a 0x271447586bb07ba 0x1e643d0866d0cde))) (q (q (w 0x2a3c1ab453989a6 0x15fc2ac8533138b 0x96c2ce86231582 0x54c51083dd0a46) (w 0x121c1e38b23099e 0x10ac219842d0a72 0x1e843d184d313a2 0x14e63d6875b0f32)) (q (w 0x3b42ac8b4d0f25 0x1e6c37b844d16a2 0x2b044bb85888b3b 0x281428f825b09ea) (w 0x1e8c2238b53079e 0x102c2ce47a18f5a 0x18ac57387a1089a 0x245c33b860f113a)))) (q (q (q (w 0x121433786bb0cda 0x1e9c28787a51652 0x1cf43ce854b0a72 0x2d4a2cec79f0f36) (w 0x280c3d0cb1b079e 0x1e8c28787a50b3a 0x1e742a585390f4e 0x16763cf879b0e7a)) (q (w 0x15ec3d285590f41 0x1e9c3d18b290a1e 0x1e6c29c859d0856 0x1e7c2a5879d0e7a) (w 0x8642d185f48a73 0xbbc17580f900ae 0x22d40a0886b08b6 0x19443c9827f0f2a))) (q (q (w 0x28ec2a1853f04e2 0xf741f2815307a6 0x16cc44e875b0f32 0x17b43d284d30cee) (w 0x1676242866d11d6 0x1e543c988a30ae5 0x50407380fb095a 0x167450c84250846)) (q (w 0x23ac48b85ed0f4a 0x121433888730cda 0x9fc51687928b3b 0x17b613881410f2a) (w 0x17b417e8ae30a7d 0x17d609681410f2a 0x21413f80bf0f29 0x168c2a185bd0a7e))))))) (q (q (q (q (q (q (w 0x135c3c980f90b12 0x29440bb81750706 0xf741f285f508b6 0x2274293875b0f32) (w 0x19b447586770b66 0x2fe242866f0d76 0x1e4c2c7827f1321 0x50407d84d70f2a)) (q (w 0x28642128455025a 0x1aec2ce87a7017e 0x19b4337891711d6 0x14e43d58969090a) (w 0x1eb439e879b0f3e 0x1e7c511854b0f3a 0x18d433640bf8e7a 0x2a0c5984539890a))) (q (q (w 0x1ea4475897508aa 0x2cd42bf454b89a6 0x96c24a8ac1151e 0x233429184c9099e) (w 0x188c3368487078e 0x25a427c87a30a96 0x1e6427c85390856 0x1e6c3d483e30eb6)) (q (w 0x137413885308a97 0x25d43ca845505fa 0x4b451a814111d6 0x16762428a190cda) (w 0x25a22fac6370d45 0x71c2ce842b0e32 0x1ea41f1854b0f4e 0x152e3ce873d0f36)))) (q (q (q (w 0x278c14083f302a5 0xb642bf82b715b6 0x5d43c986f701ce 0x164c51a8a5113de) (w 0x13e43ce879b0aae 0x164c551847c8b3b 0x13142b68543136a 0xd2c1a683d3119a)) (q (w 0x192c4eb463589f2 0x115c1bf84ed114e 0x18d40a98aaf07ba 0x23ac439859d0f56) (w 0x19dc3368671113a 0x1e7439e87a3090a 0x2fc3cf854b09f2 0x96c3118ac082a7))) (q (q (w 0x1674291857f0bb2 0x10ac4b48b590aae 0x152c39e84f902a6 0xc320a9c79f017e) (w 0x9c4076888b10d6 0xc3452f8424861b 0xaf457d86f701da 0x245c2bd857d154e)) (q (w 0x19dc3368b29113a 0xc362ab87a3090a 0xc342158b290af5 0xbbc3ca430d8aae) (w 0x116c3c984e104fe 0x115e13885ed14a2 0x4b451a81411449 0x14fc15e89c88b3b))))) (q (q (q (q (w 0x1e4c07383dd056e 0x1674528817508b2 0x16cc475887308ae 0x19dc3368671113a) (w 0xc343d58969090a 0x1e7c2a581530f4e 0x2fc3ce873d0f36 0x2fe3cf873d1446)) (q (w 0x13020a9c1db14ad 0x115e0ed830d86be 0x1e7c3d684650f39 0xc0c19a454b817e) (w 0x17b632c869c8b3b 0x2a7a31ac5430a5d 0x293a325c3510a0a 0x117c55185970a0e))) (q (q (w 0x2fc2a584670e36 0x2be205fc79d0f3e 0x296c268454b86ba 0x2842328c3570a0a) (w 0xf8c21246f7878e 0x1c6e1f184228e33 0xbf23adc5451205 0xf8c51747959176)) (q (w 0x24fc214479d81da 0x23bc17647a188aa 0x1644430857a8f47 0x1e9e07589fe8f4b) (w 0x222e1ab83ab0a3d 0x147a453c4c90979 0x14142c889698aea 0x27265388a5092ef)))) (q (q (q (w 0x10542b249d187c6 0x23a250dc57d13af 0x248424248e98a8a 0x1f1c193871c9443) (w 0x2c4a511c46508ce 0x100c2f74a2588ca 0x55c0f4821d0736 0x11cc362440382b2)) (q (w 0xc6c23988fe8bdf 0x28b616a87c48d8b 0x2bfa51ac2090601 0x13ca51dc46511c6) (w 0x9ac12b4a838922 0x2a8e0f98254953f 0x170c06d4aa785da 0xb545694aaf8b3e))) (q (q (w 0x14443e04ab38886 0x4e409e85a89573 0xb3c18a83328273 0xccc14b858c9583) (w 0x97c2d24297862a 0x232457f4ae384ba 0x23c12a48c98616 0x4ec09f85a695cf)) (q (w 0x2c4e0c787b095f3 0xcca58dc4671549 0x702166c305059a 0x1d82591c25d04be) (w 0x2ca63de8011001e 0x2ca2598c4650f6d 0x8c459ac4c103b2 0x143c3c987bf0a3e)))))) (q (q (q (q (q (w 0x23343e089670a22 0x2cde1bb837306f6 0x772598cb310f8e 0x14945a6c033049e) (w 0x14e25a8c7bf0982 0x1cfc3da87b71626 0x1f0c5a883c509ca 0x10ac3af87b310fa)) (q (w 0xdec25e8b3106ee 0x1e1229cc7bf06e6 0xddc1bd834b166e 0xdfc43f45398a72) (w 0xbfc0968a1702ee 0x1ebc44e88eb0412 0xc0c18586770cda 0x1ec40c788ff090a))) (q (q (w 0x149439f87b704b6 0x1f043c988cd0f8e 0x2cc429c850f0a26 0xddc1b9837b0856) (w 0x143c5a843778f72 0xe8c1e245398f82 0x2d6c26485390a3e 0xe8e3e0850f0f7e)) (q (w 0x1a412a8269001d 0x2ca243fc3c1071a 0x24c29c84b712ae 0x1ef429d887f078a) (w 0x143c3df85110f26 0x119455d45398f82 0x119c50c487f8a8a 0x1f1c2838b2892af)))) (q (q (q (w 0x148c0c6887f1577 0x2cc60478b4d0da6 0x2ad445c887f0f8d 0x95413585190f62) (w 0x2cc41e2838d00d2 0x130c26481d90f8a 0x14e43e181c7097a 0xd5c20984150816)) (q (w 0x1cfc3dc87b70746 0x144428787930f7e 0xddc21587bd0f82 0x14e60058b288747) (w 0x21fe43f8b130e7d 0x1cfc3da8b1304ed 0x1d7c3d987b908ca 0x1edc3e183a30856))) (q (q (w 0x125455089b4956b 0x2d0c550c4c90aea 0x1f1c46684f916ae 0x2ad61d187bd156a) (w 0x233427c8aa116ad 0x1054205853a9543 0x9a400581e29663 0x1394275852304b2)) (q (w 0xd5c20a840b0a76 0xddc3de83c1070e 0x13ae3df85130f26 0x22ec2328b550f5d) (w 0x102c5ab853f0f8e 0x10ac3de8351082a 0x148c12684f0966f 0x24c59b835709f6))))) (q (q (q (q (w 0x13ac1e280790122 0x1e4c39f87b91626 0xddc3de87bf0a26 0x13ae55a87b70746) (w 0x2cde2488b311389 0xddc3de8ab509d6 0x11941a343a38746 0x2ad6135825489d7)) (q (w 0x26d43da84eb0f8d 0x1ecc1eb86d3031a 0x13ae25484d30ebe 0x82449a851b04a9) (w 0x9c40fc82ee9687 0x17dc2c7853f061e 0xf8c2d383930f86 0x1ec03e80f31252))) (q (q (w 0x22d44358a6308b2 0x1aec5a187af0282 0x19bc44e85b311d6 0x119424486770cda) (w 0x26d436987c7031a 0x1ecc289879307ae 0xe4e26983c70ebe 0x1f0a2fbc4911661)) (q (w 0xe4c3df85f709d6 0x102c1da83bd0f6a 0xe8c430842b082a 0xe4e3dc873f0f7a) (w 0xe8c1bb87bd1185 0x27a443543938726 0xe4c3db44eb87c6 0x145c2838b348727)))) (q (q (q (w 0x1efc288879313c6 0xddc1e783570a1e 0xe4c3e083a30f7a 0x27a62a2856c9187) (w 0x12f426284c90f8a 0x143c3df87c3038e 0x13841774b358f82 0x95a5a6c14114c6)) (q (w 0x95228ec4b70a3a 0x2d565948b5184d2 0x147426081d9117a 0x24c3b048bd8f7a) (w 0x1ebc14188bd0122 0x2cc429f8271169a 0x1efc2888793166a 0xd5c20584150a1e))) (q (q (w 0x16cc3de8377079e 0x21cc46187c708ca 0x19dc33688eb0ce2 0x1b4c0c683c70912) (w 0x1f041d187b907ae 0xe4e39f842b0726 0x14821d1c51d0981 0xe4c3db451d937a)) (q (w 0x22f620583f28727 0x2ca2461c66d1109 0x23243e349bd84d2 0x147c12d85050f62) (w 0xd5c22584c9140a 0x1f0a59ac3770f7a 0x21fc25a8b4d9662 0xe4c21587c70f0a))))))))) (q (q (q (q (q (q (q (q (w 0x122c271487f86a2 0x12143e1844f1662 0x196446f84230e36 0xbb430b86190d12) (w 0x278c2ca84f50606 0x105422387c510fe 0x125c37c8b350826 0x81c3e087af0282)) (q (w 0x2c4c5aa81f30416 0xd843db83590856 0x24400383770772 0x1ee439f83930f6a) (w 0x192a227c393077e 0x11943e38b571542 0x1ef43e1834708be 0x1f04215875f0f66))) (q (q (w 0x1cfc3dc8b13166e 0x1f041bb87bd0f6e 0x144c3df87b50a22 0x1ec230bc44f0f26) (w 0x245c3368489033e 0x10ac2fb87c30e36 0x1edc3df839306b2 0xf3c3dc86d306ae)) (q (w 0x1ed430b83c707ae 0x1e4c28885130f82 0x113e1bb87bd089e 0x194230bc4650905) (w 0x232438e87c708f2 0x22e43db81411636 0x96c13587b10f72 0x148c39f87af03e6)))) (q (q (q (w 0x13ec24a893509e2 0x144c3c98a8f079e 0xe1c1a887bd0f7e 0x13ec25a851e8c97) (w 0x2502328ca8f079e 0x192a344c71b07c6 0xe4c21583770ca2 0x2c4c23282768c97)) (q (w 0x10ac3af87b30f72 0x9de3da87c30f6e 0x192c13b8b570f8d 0x121213bc73f0f7a) (w 0x224a328c4651626 0xccc0f4821f018a 0x2bfc1758a190b1e 0x119414b81410616))) (q (q (w 0x163c4ea8334818b 0xd401d825890ff 0xc0c10482fb1176 0x1ec4062887f0f5e) (w 0x149c1c987bb1626 0x19dc2d9862b08ca 0x10ac328866f0d76 0x63406287b0806b)) (q (w 0xf5c5a186d30f5e 0x1aec01a83b30776 0x19dc337862b0b66 0xe4c21587bb0ca2) (w 0x2d5c3e38527089e 0x17dc3df85130f26 0xddc1ab87b704ee 0x1ee439f864b0f7a))))) (q (q (q (q (w 0xeac173844a806b 0x1ef4209886106ae 0x1f0428787bf06ee 0x119455d40c5806a) (w 0x245c38d8b4c84ef 0x12d413b84850cda 0xcd412d82778a4a 0x1ed41af83590856)) (q (w 0xd43e0850f0f7e 0x1eba1d9c7b70726 0x14fc138828305d6 0x108c24287c308a2) (w 0x184448b88df0e36 0x264a25ac6230c52 0x1ee425a83350766 0x1d843da83590856))) (q (q (w 0x1f0428787bf06be 0x1edc2278393006a 0xddc1ab840b082a 0x10ac13b43b38f7a) (w 0x1efc3da835f06b2 0xe4c01a87c10a1e 0x16544be42778f6e 0x1054062827704d2)) (q (w 0x1e4c3de837706ae 0x31601a87c10a22 0xc0c06289bd0a45 0x1ec41af83b30f72) (w 0x14443c9850f0f7e 0x3161c980350f82 0x1ec4062818f0f71 0xe4a062cb5b0e7e)))) (q (q (q (w 0xd7c59442778772 0x132429282690726 0x9dc062850f0f7e 0xd43e085110f26) (w 0x3162328588806b 0x121213bc30b0eb5 0x102c068437788be 0xe4e476845481a3)) (q (w 0x24fc21143b3890a 0x17d4563444f88ba 0x14e63de8538896b 0x5c22fac08f04ad) (w 0xbea064c16d0192 0x148a325c2ff01a6 0x13242604651845a 0x21fe09a81768f27))) (q (q (w 0xaaa449c2730a59 0x150c15e852b0c12 0x265a304c57b0b02 0x12f426184c50392) (w 0x2506134896091db 0x6da4c9c22d0659 0xa142a04997819e 0x17c610385f0937b)) (q (w 0x9624eac1d70571 0x130a4f1c1b50366 0xf5c36e4aa183ba 0x65419a4abb84c2) (w 0xf5c36f4b138612 0xeac23e4b2984c2 0x2cde139852e966b 0x211a5a6c4f509e1)))))) (q (q (q (q (q (w 0x9cc1534b5592c6 0x188c48082a696b3 0x2d8e1308afe96bf 0x12fa4bfc97f0b15) (w 0xc644484b658992 0x292e4b38a4a96cf 0x147a506ca0d0a49 0x155c50a4b69899e)) (q (w 0xc942c94b6b9662 0xa1425186a70a02 0x14ec06b8b6b0af6 0x10925b5c5570a7a) (w 0x63436b4b6d81f6 0x13ba0c6c7e70e86 0x2dc61018b6f89fa 0x19e25b9c0fb13fd))) (q (q (w 0x2dd6421800f0016 0x1f54007800b0ec9 0x6d40d982528ecb 0x29fa5bbc00f0016) (w 0x29fe12a825300be 0x1d925bcc3e31431 0x192c53f47658022 0x2dde0088b7696f7)) (q (w 0x7ec5bdcb7b05fd 0x2dfe3a78b7716fb 0x1d3c005800f0cd5 0x158a5c0c74f0022) (w 0x165c5c1c5930832 0x25fe4bf856e970b 0x2c5c3c0110ed1 0x2e263f581fb040e)))) (q (q (q (w 0x1fac005800f170d 0x2e2e1348a7e970f 0x2e360ea81010575 0x2e3e29e840f0acd) (w 0x148429283a712f9 0x2e46440857092fb 0x2e4e180822705f9 0x130a5cac35f0079)) (q (w 0x124425f4b978922 0x14045c18b009733 0xd642614b01864a 0x2e6e1928b049707) (w 0x26622b1c9c70ac5 0x25024e3c25903fe 0x14042774b9d8a0e 0xbfa5d0c1ff173f))) (q (q (w 0x15825d1c1fb137e 0x119c39b45638ac6 0x119c38f4ba588ca 0x11943e34ba78fa2) (w 0x1c9c23988289753 0x15143744ba5974a 0x155c2c94bab8dda 0x195632a8718975b)) (q (w 0x59c0b583ad00ed 0x2ebe10484f2875b 0x25b252fc54314bd 0x22ec5c7496d974a) (w 0x95a5d8c00d0012 0x2d7c1984bb383b2 0xc401b825696bf 0xad45dbc997176b))))) (q (q (q (q (w 0x9a45c04bb98572 0x2aac1d2847c9777 0x165c4638bbd8832 0x1cf25dfc2270456) (w 0x76c0ea87510a26 0x2fc0eb87508e7b 0x2dba5e0c5110a1e 0x4424a8bc383fe)) (q (w 0x8c41294bc58502 0x2343354bc78456 0x1841094bc98112 0x9b45c04bcb84ae) (w 0x2f3e29a8494979b 0xa3614680bd0545 0xa8e2c98bbd0b2d 0x1d4a5dec4c90a41))) (q (q (w 0x116c1bf84e112de 0x19b42d988eb05da 0x119c09b84870cee 0x1b2c0ca874b0e92) (w 0xca438a8303078e 0xa8c19287410e86 0xf5c3a7850707a6 0x2f462878752832b)) (q (w 0x1d4a5e9c4f90b25 0x13243a84bd58a22 0x2f66232874897af 0xdcc43e4bdb890a) (w 0x17dc4e2437386f6 0x2f761ae84910e9e 0x12443a785591389 0x27161ae8bdd14b2)))) (q (q (q (w 0x2b1427f85671429 0x2f762488351070e 0x121438a817d02d1 0x245c2d9866d0d2a) (w 0x119421a84230cb6 0x1d0427c87590e96 0x13cc51e806500ba 0x1d24335838b158a)) (q (w 0x1d1c1ee841107de 0x124420782710902 0x10461158b8087df 0x2f7e2488ac509e6) (w 0x131434a88dd0ad9 0x8a40b78aed0e2a 0x1d04138820f10ce 0x219e5e18b808d2b))) (q (q (w 0x2dbc5c046958d2a 0x1d2c21a869511bb 0x22ec14080d30716 0x1d645ef838b0cd6) (w 0x150c20e855b0e92 0x120420783ef0a76 0x27143ab8bdd06ae 0x1d3c1af835d0e8e)) (q (w 0x1b3a1aec3590922 0x8145c043ef887a 0x126624c866a8d2b 0x13242b346cf81ae) (w 0x1a54367853d081e 0x130c5c085830406 0x1b3e1ae887d0922 0x126400482811541))))))) (q (q (q (q (q (q (w 0x117c2cb44998986 0x2f760ca8522938b 0x12642a086cf0eb2 0x2e0411281ff0406) (w 0xd7424886950822 0x53a1aec49111ba 0x16043ab441180ce 0x166a24cc42b086a)) (q (w 0x1e822cdcaab0652 0x10d45aa469587c6 0x10f438246cf905a 0x10dc41a48dd886a) (w 0x1c025efc8dd0e22 0xa2a5f0c80b0886 0x205a29bc53701ae 0x1c325f1cbdf17c2))) (q (q (w 0x20ca5f2c831086e 0x94a5f3c70f086e 0x33c145406180c2 0x18a5f4c2b9056a) (w 0x18412b40638416 0x2fae1d7807680c3 0x1d445f6c35d0ea9 0x15f420a8a4a97df)) (q (w 0x14c2525c58112fa 0x17b61f187190bda 0x15ea58ec17f1639 0x129c1aa84a3089a) (w 0x17e4321434f869e 0x1b2c0cf874a8bf3 0xb242b946439172 0xc240cb88f89173)))) (q (q (q (w 0x1436252850c91f3 0x6324acc08f12b1 0x23745f0418d8c86 0x1a9e00886a691bb) (w 0x2e725f0c3d316d1 0xcf41f54b9d838a 0x2d2e24f8b4a87d7 0x1902583c437160d)) (q (w 0x65c36246418676 0x166e0e2859a8d8b 0x41a507c1c5141d 0x2502082c1050012) (w 0x342f84107838a 0x25060ce8ab28be3 0x2ace2d185bd0109 0x226a3b2c7d50ec9))) (q (q (w 0x121244dc71b0a8a 0x8ac1094bf191be 0x7825f9c25300c2 0x14825fac28b0012) (w 0x41a5fbc4a3094a 0x23f6119822711fa 0x182a5fcc1d712c1 0x28525fdc4c506b2)) (q (w 0x8941074bfd8902 0x1a649d8ac500d2 0x19aa107c1d513c5 0x278a5ffc0930122) (w 0x443474c018022 0x211c601c00b001e 0x206c38c880a980b 0x151440c4c079066))))) (q (q (q (q (w 0x1e12605c8151813 0x2dea3c2c51f075e 0x22042b94c0d8412 0x2f762838bdc9103) (w 0x1632607c0cd0299 0x12247bca9b11ee 0xf7406c404986fa 0x304e06682fc9823)) (q (w 0x165a60ac27f171d 0x158c5924c178a0e 0x8ac17d4c198a0e 0x210c2a2884a9837) (w 0x440dc4c1d908e 0x307e250800b001e 0x14ba610c0110365 0x17a430e46978d2e))) (q (q (w 0x308e2a287c48c3b 0x19c0a64c258f86 0x1c62613c64b05fe 0x4bc2d44c2981da) (w 0x12542774c2b8262 0x2594452866a985b 0x1aec530857e985f 0x30ce19186a69863)) (q (w 0x30de1808c3585fe 0xbea61cc08b04b1 0xe415c4c3b84fe 0x2bac01b82b6987b) (w 0x1a9c15b4c3f84fe 0x94a621c0371883 0x150c2c94c4583f6 0x312618182fa988f)))) (q (q (q (w 0x49a625c43d0e31 0xc415c4c4d8202 0x9fc2b24c4f8066 0xc0402f89be98a3) (w 0x31560ea825898a7 0xad2629cc5305f5 0x31660ea8c578d4e 0x1c6262dc1d70569)) (q (w 0x11cc3a54c5d922e 0x116452f858c98bf 0x1d541ae875294bf 0x318e4eb858098c3) (w 0x2bb2632c2730551 0x4437a4c678992 0x1c240058709001e 0x27f64fe85948e13))) (q (q (w 0x7bc1b7842d1121 0x2214243839f0442 0x27404f8335066e 0x17642e086230cda) (w 0x2c348409f8bbe 0x7be41f8011001e 0x6d21b7c1fb0c95 0x2132634c0110016)) (q (w 0x1c9a635c5130a22 0x5dc45a8c6d8266 0x31c62ab857c98df 0x1c02636c14118d9) (w 0x1dd2639c0fb01d6 0x2c33d877908ce 0x1de263ac00f0022 0x31de00780110016)))))) (q (q (q (q (q (w 0x31e609b81410e29 0x1f3263dc1350e3d 0x31f637d874101da 0x31cc37c80ed0f69) (w 0x31de4168c7698e7 0x3c008800b0ce9 0x445ba4c7f9076 0x320e1eb85249903)) (q (w 0x1b7c0c682610669 0x3ec1554c858fce 0x32260998b1c990f 0x30ea5cfc203173d) (w 0x61c1994c8b8406 0x310c15c4c8d858a 0xbb412182aa9887 0x176c2ee86130b5a))) (q (q (w 0x59c039847a991f 0x144c4174c9182d6 0xb9c27d8afa9927 0x98403f886e992b) (w 0x2cde1f18b36992f 0x157e2af89a31199 0x121464cc54315e5 0x128c2bd4c9b8b1a)) (q (w 0xabc1294c9d894e 0x11a447b4c9f85f6 0x9fc29f48f78636 0x1e8e3d1845a9943) (w 0x2b2651c1d7178d 0x1e6a652c2350462 0x119c4044ca78a22 0x18a446f84871953)))) (q (q (q (w 0x67c1e38303066a 0x1c941eb86db1016 0x50403f81769957 0x32be2358636995b) (w 0x267a55bc2d5156d 0x144c3cd499f862a 0x32ce1198b7a9963 0x32d6237846b0c71)) (q (w 0xae2657c46f195d 0x2fa265bc1db0202 0x76452b4cb98a4e 0x32ee26a858a94af) (w 0xb2616482c10b55 0x236a629c20718a5 0x14b440a4cbd8292 0x33060a482fc997f))) (q (q (w 0x224a661c3250ee1 0x492449c8151816 0x24412a4cc58202 0x33262898810998f) (w 0x204c665c50f1021 0x333e0498998999b 0x95a668c09111b5 0xf32669cc4f03aa)) (q (w 0x18cc2d5864704ca 0x87c5444cd58c72 0x163c1fb838f06ce 0x1ae422c8487090a) (w 0x1864308866511be 0x50446482ed0f46 0x335e0c7830b08ca 0x20343fb8cd99012))))) (q (q (q (q (w 0x202266dc1f30fc6 0x337630882ed0282 0x260a66fc4c90af9 0x1f8c0c7891d19ba) (w 0xaac00f81789307 0x1844176813901ee 0x188c65a85d91202 0x240c199897b0882)) (q (w 0x20343fb8817123a 0x63c18587b50ede 0x179c3454ce18fc6 0x1d1c66d880a8d17) (w 0x7cc185898299b7 0x8ac4be49838fc6 0x338e2548949177a 0x338c672c2690ee1))) (q (q (w 0x134c2c1898319cf 0x134c24987471016 0x260e3e68cdb0a7a 0x160c6708ce71995) (w 0x202c2a184d303e6 0x1f343a38cdb1306 0x224c6058cba9307 0x1f8c1858583102e)) (q (w 0x92c25f4cbb8f6a 0x143c408894919c6 0x1ae465d84d30b06 0xba430a86110d36) (w 0x260c40a81c704e6 0x1ed40f98cdb09a6 0x12fe3e687e30616 0xdfc4048141142d)))) (q (q (q (w 0x32ee23288089307 0x13c427a8cdb8b1e 0x189447586bb1306 0xc2c0c783330c46) (w 0x24743a38ce19016 0xe1c2784ce38fc6 0x156457b4ce789f6 0x339c57d857f0b02)) (q (w 0x338415e82c50e02 0x13f43b84ce1901e 0x204c670874699d3 0x204c3f187b519c6) (w 0x19944c1880a99c3 0x20240a082eb0c32 0x9cc185849509e6 0x4e433e4ce3902a))) (q (q (w 0xbac44980230362 0x18444ba88bf18ca 0x160c3b787f71202 0x8e40a82730616) (w 0xffc1b6839d1511 0x15bc30d858b043e 0x1aa435c88c10ae2 0x247460580230c46)) (q (w 0x160c40687f7102e 0x1ed440a87e30616 0xdb665d88e68047 0x8c405830b031e) (w 0x204c3f18ce30952 0xffe67087470f6a 0x336c18584d919b9 0xccc31286bb0616)))))))) (q (q (q (q (q (q (q (w 0x202c3f1830b031e 0x19f60c7880a89b3 0x188a449c30b06d9 0x19f4185833309b2) (w 0x14243b844d98fc6 0x15645a989a305ce 0x136415e891d19be 0x160c407850f1022)) (q (w 0x13661ff874709a6 0x14c4327854907d1 0x137c0a081390a5a 0xba417580f101ee) (w 0x2404308897518ca 0x9cc18583330c46 0x24741b6880a87d3 0x1dbc3fb867d07d2))) (q (q (w 0x1ed440a87e30616 0x12fc1ff84d91996 0x239a1b6c7470f9a 0xffe0c783e988ca) (w 0xfce2a0840f07e5 0xfaa25fc1c90559 0x82c27943eb86ce 0xe3c1fb83ea8417)) (q (w 0x285c22c8485090e 0x1764059893d0cda 0x24c45a88db0bb6 0x50440680790122) (w 0x24f452f43eb88ca 0x1e455144d98d76 0x95a26fc17705da 0x16cc26f454980f2)))) (q (q (q (w 0x135c4944a5f913a 0x3c407b8057071e 0x22d450b84870b1e 0x199446f86b910d6) (w 0xbac30c86110b62 0x1dbc40484650282 0xc2c1b682710f6a 0xdb640587cd0fc6)) (q (w 0x31cc16289b91919 0x1f8a4dcc7b50e02 0xdb63a3836d0cfa 0x2622551c0f70b3d) (w 0x102405a801d06ce 0x121c2c6839b009e 0x55c0bb8175090a 0x16c446f86b902b2))) (q (q (w 0xbac30c86110bae 0x76188813308e6 0x137a5a9c3290ee1 0x2aaa26fc5d90c22) (w 0x332e283859706f2 0xf0c2614cdb901e 0x336c3b84cdd84ae 0x20646728b5319b7)) (q (w 0x2540424ce186da 0x25c47c4ce38472 0xcd431285d502b2 0x1b6c4058ca90612) (w 0x1542d085bb19c6 0x5dc17680f101ee 0x188c2ec86111426 0xc243b787f7066a))))) (q (q (q (q (w 0x1f8c3da825b0266 0x1f343a38ce10e4a 0x137e26f8622812f 0x148a019c03303c5) (w 0x2bec27c89b5074a 0x24e4264857f0926 0xaf448e8c710aae 0x137c19945a1901e)) (q (w 0xc241b688190b42 0x1f8c3e687250266 0x25e3a38ce1012e 0x188c2ec886b1011) (w 0x1ed412d82c5066e 0x2d4c40c44df8e8e 0xdb440c8cdb06da 0x1d1c63984df0b43))) (q (q (w 0x1f343f180970e02 0x17643118c8c89bf 0x1c941848133163a 0x1f3404b870109be) (w 0x25e3a387e30f6a 0x155226fc045015d 0x141c3b843fb87f6 0x165c1b688190aab)) (q (w 0x23e651f87e28b77 0x203c2c88b2d0afd 0x89c1158596947f 0xdb440c82550ee2) (w 0x188c47c817700f2 0xbac30c85b10c22 0x4cc3da881504e6 0x1f343f187250612)))) (q (q (q (w 0x25c3a38ce111f3 0x24742ab8a3e965b 0x18443118333057a 0x1c9447c813305d6) (w 0x20643e68ce50b42 0x9c43a387e306da 0x8d45f545a1965a 0x32c0b5816f0342)) (q (w 0x14dc4de800d01a6 0xa1c2ca85970a6a 0x168418183090e4a 0xdb440c87cd165a) (w 0x25c40a40cb8fc6 0x1ed43e6827104e6 0x8d64dc8746812f 0xa1e09986931911))) (q (q (w 0x32c11a83030b75 0x25c3f1836d1032 0xfdc1c789888197 0x3c407b8057046b) (w 0x298c22c8485090e 0x199446f886b116a 0x50417586190b62 0x2aac40483631016)) (q (w 0x1dbc407880d0fee 0x261229bc45f0e8e 0x13c2cf45a18266 0x284c0bb80f101ee) (w 0x56410e85a50266 0xbac30c85d70b62 0xcd419982c3057e 0x1ed43b7880d0fee)))))) (q (q (q (q (q (w 0x1684099845f0fc6 0x1d1c3da85370e4a 0x3dc02a82348a6f 0x1164242848701e2) (w 0x5d40bb82ef14c6 0x176430888eb11be 0x8d60a086230c52 0x15c17788ef14c5)) (q (w 0x3c407b859f00aa 0x1560a0817502ee 0x116424283e10889 0x176c2ec893d0cda) (w 0x1924496881500aa 0xb0c22485a50382 0x1fdc15e891d058e 0x42c3da876f101a))) (q (q (w 0xf863f1814106c6 0x1b6c0d083db09bd 0x15403c85a504ca 0x1dbc40687f702ee) (w 0x335202ac25b0282 0x121424383f7071e 0x24f43368a6308b2 0xcdc02a85db0bb2)) (q (w 0x202c0a0823507c2 0x1c94555880906c6 0x14dc1838309060a 0x1dbc407880d0fee) (w 0x117c3a387e30f6a 0xc1c1fb8b2e80ab 0xe3c22c82a5090a 0x19b464682cd066e)))) (q (q (q (w 0x8d456c893d0b5a 0x27d42ed85dd0bb2 0xd8c405814110d6 0x20343fb8aab1012) (w 0xb1422f876f101e 0x1c941848286846b 0x1543808c73046a 0x1ed43e680970196)) (q (w 0x1d1c3f1836d1032 0x1563f187470cfa 0x165204bc5431369 0x28dc29140cb8aae) (w 0x19dc2d989c0846b 0x13cc0f98cd8850f 0x204401189830922 0x144428988eb1026))) (q (q (w 0x1fdc48e83330c46 0x1f8c0c7830b101a 0xa962488c668047 0xd8e28988931021) (w 0x221427a83c705cd 0x16042a1842b0b16 0xdb6408894919be 0xf862a1842b14b1)) (q (w 0x13d41e3858b110a 0x20444a48bbd0a4a 0x160420a8a0e87ef 0x25245de8cdf1496) (w 0x8a222c811101e 0x1e6c405818f06c6 0x1f343a388190fc6 0x1314641402380aa))))) (q (q (q (q (w 0x259c1d5835686c7 0x24dc15344df8a46 0x199c44f8808854f 0x17ec12445379306) (w 0x5c41148b6e8b43 0x27fa0b8c0e10ee2 0x5c43808c730312 0x7241ba83570902)) (q (w 0x1d1c3da880f0b42 0x20442488a8f1016 0x9c428888130a26 0xdd64a48c8282e3) (w 0x6c2240c0f11545 0x32c22d0c5a50c5a 0xed429145bb80aa 0x124403484ed0baf))) (q (q (w 0x144440985fb89f2 0x192601180550f36 0x9cc5af823b054d 0x1ed43e68649102a) (w 0x2042153c0550f36 0x232c19846498c92 0x2054139823f0486 0x1ed43e682a70c92)) (q (w 0x247440880550f36 0x268a153c5bb0fc6 0xb9c3d2867d8aba 0x2044407894909f2) (w 0x14b41fd85308d27 0x16ac31686a50362 0xfee16182bf0b4a 0x1a4e28886931025)))) (q (q (q (w 0x1e9601180550f36 0xa9a449c49116d5 0x1922153c5bb0f4a 0x16ee02a879b0a26) (w 0x11dc55584cb0abd 0x204c27c85970b26 0x16ec2afc80f0a22 0x1543cd85131022)) (q (w 0xc2439283030046 0xa9e3f187cd054e 0x1a4a2ddc5111025 0x1e6c15386498a26) (w 0x169a011c02300aa 0xa1202ac0830102 0x156c2ca40d781ae 0x1a4e27c8522854f))) (q (q (w 0x137a3d2cc730e8d 0x50426c44df8826 0x7cc464489f88ca 0x75c4a5825704b6) (w 0x7cc67282549197 0x1f3440687f719ae 0x149c1f584d31016 0x23be3e6880b031e)) (q (w 0x204c28788cb1021 0x20240a083eb11de 0x1d1c0c785270f9a 0x2a0a1f5c0231016) (w 0x204c0f982450a6e 0x336428988110a22 0x1f3440687f70a22 0x1d1c1f5879b031e))))))) (q (q (q (q (q (q (w 0x297a1f5c8191016 0x186c47486c304b6 0x63c18584650282 0x20543e6880b1012) (w 0x8ec4744537902e 0x63c185846519ae 0xa409348cb8a22 0x1e6c465880891d3)) (q (w 0x202c40687f70a6e 0x1d1c40a88170f9a 0x227a29bc81907d6 0x13c244fc1411212) (w 0x8c427848cb83fe 0x142457b48ef844a 0x225c47cc5230a4a 0x8d627a82349213))) (q (q (w 0xa4454481f705d1 0xe642008b4b037a 0x184435d858f0b1a 0x2894311862506ce) (w 0x119418583351476 0x7de11a858e837b 0x189431486bb11be 0x10061368770846b)) (q (w 0xbb417480c11691 0x1f405e8928926f 0x163c175839900b6 0x335c45a886b14c6) (w 0x202423281411476 0x176430888eb0d76 0xcd436d86230c4a 0x20343fb825b04d6)))) (q (q (q (w 0x2064185880b0ede 0x163a05ec4d30f9a 0x199c3618983169a 0x50466b8a5f03e6) (w 0x20343fb880908ca 0x2f4269830b1016 0x2f63cd87cd1032 0x1aec46f850f07ed)) (q (w 0xc2c40586250c52 0xaf4287844487ef 0x204c67283f70666 0x1f3440c830b017a) (w 0x2f63a3879b0a6e 0x2eda1fbc0710159 0x75c4ea82b500c2 0x125422f8b16888b))) (q (q (w 0x4cc3928b6f02da 0x69c03f8177025a 0x894116822f0db6 0x8c16c877104da) (w 0x1d1c05e83eb0a6e 0x96c19a86230bb2 0x202c3e688190616 0x144c1b643eb8fc6)) (q (w 0x18a435d88df07d6 0x202c12d83350c4a 0x14dc3e688190616 0xdb63a387e3017a) (w 0x1dc427e8bbd1991 0x1f8c05e836d0a6e 0x2f63f180bd0b76 0x2f41b6c18f0e8d))))) (q (q (q (q (w 0x1dc205ec80b0fc6 0x2f0c3b843eb973a 0x95a1f5c3eb0922 0x141c1348523077a) (w 0x143c40881d70ee2 0xfae01183eb1026 0x1dc460c826911f9 0xbaa1f5c3eb0046)) (q (w 0x1764308886b1502 0x14de0a083350c46 0x143c4088ce50889 0x2b2419b48fd9026) (w 0x260e0308bb892cf 0x27f21f5c3eb0179 0x18a446f848708be 0x166c39283090666))) (q (q (w 0x148c1bc8577078e 0x1dc467285550a42 0x2b622aac7cd057a 0x4cc15b80e71952) (w 0x2d4c46d8725178a 0xf1c5dc82a303aa 0x1114349806306f2 0x1f3440784f919ca)) (q (w 0x8c47e85550046 0x202c1f587470aaa 0x236a031c0bd0fc6 0xdec55543eb81fe) (w 0x15564968c710196 0x3062031c0630f35 0x18a2cdc771045a 0xf6c4e148fd9992)))) (q (q (q (w 0x1dc411382a287b7 0x1a449d869306f2 0x8e42cd84f9101e 0x9841eb86da8b37) (w 0xde41518b531956 0x13e447e859b0d26 0x1f8c05e8063101e 0xdde1bb85968b37)) (q (w 0x1924031859b0b75 0x2ab2031c0bd00c6 0x11242c043db87b6 0x18a266c2d9099a) (w 0x18e3f1880b06da 0x1e6a2cdc3750db5 0x27ac65648fd8c92 0x151439b498588ca))) (q (q (w 0x22fc3e149b98e66 0xb1c19949bd8fe2 0x283e13088fe93eb 0x2dda51bc2c70e39) (w 0x9540fd8a3b97ee 0x1816302827a947f 0x1c64029813b00fa 0x29445a382c1055a)) (q (w 0x1f943d88c8701f6 0x22743b387e10e86 0x19b448b86770c1e 0x292e23288268583) (w 0x161c2b84a5f90be 0x49a540c6a90666 0x1aec53a4aa3805a 0x14e2564c4850cde)))))) (q (q (q (q (q (w 0x1d84564830306de 0x30343c2816e9593 0x2ffc18184c501be 0xb1c5a383330ae6) (w 0xef44af80791592 0x19dc44e862b0126 0x1e16242867110e6 0x1e143a18b470f61)) (q (w 0x1e42428677113a 0x1764138899a8f0b 0x266e1638b4716e6 0x11943f287b70e92) (w 0x25f23c2c0790f0a 0xbfc6068ac983f6 0xccc2b98303098a 0x266c3ac4af7858e))) (q (q (w 0x1e43c287f50f8e 0x19b452584848f0b 0x1f143ab8b470bb2 0x11944f5499b90be) (w 0x1d84596cb471497 0x24c5ff88fb11ea 0x266c3c2814b0292 0x5ba3c2c07905c2)) (q (w 0x163c181836f17d6 0x1a3c06f852309ea 0x257c1de809308ca 0x98c0e0436f904e) (w 0xccc19a82bf0586 0x16ac132809e965f 0x32bc5978319062a 0x19b43118487196a)))) (q (q (q (w 0x1a3a597cb470bb2 0x257c049836f0292 0x1d5c5a385db0d76 0x1e1421a892110be) (w 0x6940be8a3f00f2 0xbfc101853886df 0x283c28883030f82 0x1e163db87b108ca)) (q (w 0x176446f8b4717b5 0x26b25a4c6230c52 0x2cb43f249ad84c2 0x2cb65a489ad0e86) (w 0x11940968a450909 0x2cb43db873f0f0a 0x26b23c2c73f00fe 0x1d243a1846515a2))) (q (q (w 0x1e14522cb2d00fe 0xb1c03f8a6c8f0b 0x1f1c3ac8a6d84c2 0x266a3c2c7850fea) (w 0x1e163c2875700fe 0xf2415f82c316cd 0x3ec597886f11aa 0x1d5c130807f15a3)) (q (w 0x21143c587f310be 0x10cc2168921100a 0xdbc05f8785086a 0xf8c297436f82fa) (w 0xbfc1128538965b 0x96c23288ff0606 0x1ec4c54b4d8f6e 0x227419b817705a6))))) (q (q (w 0xc6418a83e50c56 0x121447f8a190cee 0x1d843db801508ca 0x2d34096814b0292) (w 0x1d7c3d987b10e7e 0x51a5a6c25b0f76 0x29445b685d30186 0x1fe43a4863900f6)) (q (w 0x101423784650796 0x15c424284890936 0x245c43988df0ae6 0x189c3148b490bb2) (w 0x2d2616383370c46 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,15302230151),(7,15302230155),(8,15302230163),(9,657604719695413264),(14,20771215915279992755492794126762762269),(17,12483739734),(25,126456052375695),(26,14564114486),(36,128103306305670),(42,122406174417886809864421391),(48,96768768655499),(49,1523798),(52,73450951463264431780536494),(75,139103993299061),(79,214768032062890090241803503869556212477074084810858510),(83,53199119357155448965939336),(94,16912957526),(95,1425454),(98,14020088509751603503195),(99,65289816507427531120648328),(100,8117414157133615882380),(101,1139547611231649980),(104,14564352151),(107,116010960470195),(130,12215058583),(131,1117022465396433069),(156,123615100291544634567647238),(169,127008761110663),(184,2709796464204963109035270068232832603465793550),(198,1179681),(202,139102248083486),(212,80273610948643),(216,194620672491619),(217,91819019944070),(218,94018043199622),(219,98416089710726),(220,124804368777350),(222,1393959929387813417891734286796725465397977120),(224,14905419600110310195234),(225,95117554827398),(227,16242262243),(231,14351810109017361276934),(232,10847144907794660253702),(233,10847144912192706764806),(238,100067236438150),(239,126456052433063),(240,126455515504774),(241,126456052375686),(247,15704883306),(251,940940821822832013522380488736),(252,10994736874783114616842),(261,1058470170803429515),(263,6752296552731505705098),(264,1053937981860438154),(265,1053944578930204810),(282,97022790840991222942105632),(315,309521584070535900715809177632),(316,11289920813158069854226),(317,11289920815357093109778),(322,102266796662930),(323,13023919262985399754778),(324,133053122240658),(325,133053390676114),(326,1378133375638200343),(331,114859759342597481028821024),(333,517249969341432039186687935647780430217282),(337,9335115476167445512380),(338,9187573052624927637678),(339,1139544311153205436),(352,58655877012165366581012924392037154833),(356,123617129618052973334986786),(358,11806208973589042167833),(371,136905037242576),(390,127558852329607),(419,156547503123621811077211596800598703620128),(420,14794739153262386675778),(423,16711983256),(429,1468229558448218118),(430,133606435250206),(432,8486439133692984148102),(433,11812348009),(438,53332085841953),(439,2810231491680407232133698513670423553298325521),(441,1094503917571219657),(442,1121493073970118742),(443,106394807241541537069989920),(444,15839338672),(450,1486246156249423882),(457,1589821252104241226),(465,69823841845915484492710030),(470,465517444485211665817465389194),(473,29319845736440270149992480),(493,76473265994284957074432145),(496,136904700764249),(500,616563959642325039357987618848),(501,6752197464743073595478),(502,12470512453668838203410),(503,4464634531228745654297),(505,133605830836370),(507,62870636653085369849487502),(509,33798608172834084806772845579824859166915435003938),(511,616563959642325039357987618847),(512,11879456854),(513,212523165492200682788326650029407069528578917757329434),(519,133605831123122),(520,111612913737874),(527,73752592536779443454320793),(535,122408203798455938494070850),(546,1040432681274704047),(551,27506309415048039130251290),(555,127558852468871),(575,16913244316),(576,117570471175457090184601610),(582,1053905541636317280),(583,1621353595046060072),(585,15705358563),(586,16242229475),(587,3579060201952221806617),(588,8560117965864955469854),(602,511805285337479959051515661745160391819330),(604,136355079839911),(605,133056142303399),(607,1396207697397170198),(611,1621353597059530792),(614,1121523314298642585),(616,9150648036531136757960),(620,1032515441575152628765896966170),(621,69293514628534381390676508779802746962),(623,1026942225639669936),(629,284753715345052498618726211606),(635,1639370194860736556),(646,1135037413930541228),(650,213862125977646),(654,1044931882318667918),(667,3732416480631746550397719739105311),(668,12215222326),(675,13872496542212319518776),(676,96768768655375),(677,136904701657289),(680,13724918087124272185396),(681,13724936101522781667380),(682,76473745663674069051441309),(687,626472622208483092661764014127),(688,138555110105330),(689,1117027414004564156),(690,138554908754132),(691,138555110105300),(717,1121493071084306448),(718,1441255788969852960),(719,14351864145614343323654),(720,262474119626695491017844785186),(721,14647012050793696149510),(722,14315123789751604543522),(723,14942159955973048975366),(724,15089733908562725388294),(725,15089887040847405711394),(726,3449143),(727,3481903),(728,3514655),(729,3547451),(730,1860017436120989718),(732,3318025),(733,15704178735),(736,3481873),(739,3350805),(741,3449113),(742,3514649),(743,3547417),(745,3350811),(746,3416349),(747,15839355056),(748,3383583),(752,136351656443961),(753,1558330689396105298),(754,259998239548003133278107533346),(755,14647165183078376472610),(756,14794739135668052885538),(757,14499591248083033849922),(758,34760233285634986286137366),(759,37782510927659966457446429),(760,8929066404873044705419),(762,96768768655505),(763,1094503917571219669),(764,2711851),(765,9335147005214604083374),(766,125903880405126),(767,3547439),(768,3186995),(770,2312358120432819174024336059219974),(771,240188176162094098593387642902),(772,5050894460773731803735194545209366),(773,1044962120432017583),(775,3547447),(776,3383611),(777,3416379),(779,12987070831177367224400),(781,14020088512500852293692),(782,11695686131284848214050),(784,80273610948675),(789,3547457),(790,3187043),(791,2028466291749516060052333485178886),(792,3187015),(793,14647165200672710262850),(794,1666466560019677234),(795,14942313105852063088706),(796,15052993570294320398402),(797,3318097),(800,32040223946946570214768650),(801,9664208929),(804,139104931725359),(805,103366643761299),(808,129756332269741),(810,284755528881373903497283764246),(812,3514711),(814,80273610948709),(815,11437373169657520209951),(816,2842911),(818,3514715),(821,80273610948638),(825,15839133801),(826,1035908187906162790),(828,1089951383434608754),(829,702641815480746012),(830,1139547611365933265),(831,3481959),(835,3383659),(836,34760011924706101771681818),(837,269902968788123804504984715298),(839,1116972981198831736),(840,1053922586415644778),(841,139103993200816),(842,34760011924705551143452694),(843,1715935237420761138),(844,3416435),(845,3449203),(851,15302287532),(854,101167352135815),(855,11806208973589243494429),(858,121509995192496),(859,138551150076060),(861,3416445),(862,27808651527870649867649038),(863,1697892797673570336),(866,4612122915974116933661),(871,125906430140503),(890,684627416971264024),(891,63169953139549035506647062),(900,11543969816),(908,12618090910408166268950),(909,12618090910408166268998),(925,20106601897586841678289148997976522786),(926,100616522227742),(941,309521584070535900715876286496),(942,116560246309013),(944,819735405792378934),(946,12483657786),(948,80273610948672),(950,1896081970556502072),(952,1409110),(954,80273610948698),(956,80273610948704),(957,86441553801710807428620317),(958,7822338331537795268742),(960,76473708711639127818870984),(962,41875712367851140007324464655643181073),(964,1292583126337929242),(966,8296213655892576140887563882840074),(968,16912842876),(969,136904701427878),(970,8965964399367460831366),(974,284753715345052483775252078606),(976,27808651550416138681237526),(977,27808651491857247890653210),(978,100065759379479),(979,16926990841650492131713038),(1072,125359158403281),(1073,2629919),(1074,1445673074652561430),(1075,129207784300574),(1076,1292568831210160160),(1077,10551947470165694996502),(1078,86447346525242053827764246),(1079,19647110820264355939139598),(1080,102816283074587),(1081,3449209),(1082,3088705),(1083,1445722008624889912),(1084,36574286156377732283760672),(1085,837722313356206107),(1086,1094503917638443206),(1087,10551947455322220896270),(1088,36573843403009611417452576),(1089,36574286124865180886564896),(1090,12986944725439260139551),(1091,2892063),(1092,3088695),(1093,8560316192426536075464),(1094,1058471270986375368),(1095,6457108103609828458526),(1096,2028448957264014187371642338213922),(1097,9335174031210683621558),(1098,100615380738099),(1099,125358554357905),(1100,1589837196700614712),(1101,309521584070549424160954171448),(1102,3547423),(1103,8458542304514273450104985848602655),(1104,1058448728514674830),(1105,1094477526070378553),(1106,828762948495417479),(1107,136904701657286),(1108,2482463),(1109,86441553801713007995387935),(1110,708131022280062442320593084447),(1111,1058439924568932382),(1112,828762948696744083),(1113,101167352135703),(1114,10551947470165694996494),(1115,86441775180659589822799886),(1116,13872496536165005320233),(1117,1094477525801844870),(1118,14564352146),(1119,11437526296992653131814),(1120,11806479192865622130736),(1121,15200554014284406333471),(1122,10551974489564368805902),(1123,139104596893867),(1124,37781330205425513064038426),(1125,1062978718233125037),(1126,139103993397456),(1127,1044962122311065775),(1128,9187496418302530863150),(1129,139103993348298),(1130,19647258394216945615552526),(1131,1715924790516842528),(1132,1139513522008596634),(1133,80273610948694),(1134,10201538649),(1135,3514721),(1136,2892097),(1137,1445708812874547232),(1138,1292586425543950368),(1139,616563959642325039907743432736),(1140,65288783350142316842180743),(1141,3383643),(1142,571996609764109550677930729494),(1143,129206173704365),(1144,2580767),(1145,851266649558089786),(1146,707150362641645626),(1147,37783211917454912755327005),(1148,9187505485984589807789),(1149,1134987379708313724),(1150,139104932446294),(1151,29319845722916825407553568),(1152,3383607),(1153,36574286084320138514333728),(1154,2629943),(1155,1445686270402805782),(1156,9187505485982442299537),(1157,2810167),(1158,1292563883072208918),(1159,16980418780),(1160,3449175),(1161,2810143),(1162,26599578080260235488083990),(1163,3383639),(1164,3088727),(1165,1292563883072307222),(1166,136351656362041),(1167,1040432131183337622),(1168,136351656386614),(1169,2892119),(1170,14315123807345938333762),(1171,16980418748),(1172,32039338462675541940060166),(1173,56826413437437686706446470),(1174,1139547611231617208),(1175,133606032556210),(1176,103366643826827),(1177,6899852479376994861102),(1178,1062978718233223343),(1179,52174511276858908223245567086349860904),(1180,1139547611231699122),(1181,1094504467595583658),(1182,3416411),(1183,2842967),(1184,4464548965583463874585),(1185,1135044010932404326),(1186,12765664863547799822362),(1187,1139547611231748312),(1188,136904834859094),(1189,1040432130981970062),(1190,1035891143059628115),(1191,1089997560506671187),(1192,1134992872366907451),(1193,8486340029205837258813),(1194,8929061886975671803965),(1195,29319808829438021958082586),(1196,80274080784430),(1197,85768349671451),(1198,16309330130),(1199,102816149790859),(1200,1117022465396867248),(1201,16711983288),(1202,842274297670213779),(1203,67132504457823135167041255073621753888),(1204,1121531013229125840),(1205,15704899680),(1206,16912711773),(1207,129206173802669),(1208,11806208971939372072977),(1209,3039547),(1210,3383667),(1211,9335174018565091754189),(1212,1715907196183052320),(1213,37783211921949166198521888),(1214,1135035764528513196),(1215,37783396497499936803749944),(1216,842269899086995598),(1217,828762948562706598),(1218,2535541388330389455694742132350993),(1219,19647258443769736931311642),(1220,2028448957264014187361744988487686),(1221,2028404384168011861222355525255174),(1222,13872496542762679066649),(1223,1135043453391888414),(1224,102816283836477),(1225,138551150125212),(1226,1117021357562339383),(1227,98416425255046),(1228,8633913992245169733770),(1229,5111781293390258943391923236503566),(1230,1116976274834137143),(1231,123617277192009961460531234),(1232,6863008486290155315225),(1233,15302557905),(1234,11585073224686030372890),(1235,14020088509751603503133),(1236,129207784136843),(1237,68725919686685),(1238,96718529974000387191210001),(1239,139103993348266),(1240,1058448728581857422),(1241,849303339624973870246088081440),(1242,139104597401820),(1243,66524279136286),(1244,9298248970029465772060),(1245,139100838338653),(1246,93700680063987096748441638),(1247,103915594293390),(1248,11585073225236054728730),(1249,129757875929289),(1250,139104060145757),(1251,6862977020473640075402),(1252,227808473501008997628787286042),(1253,1693481561116835896),(1254,1396207697464320022),(1255,1116927895785627673),(1256,284754017687187864519253942298),(1257,1026942225639629000),(1258,1040432681274695830),(1259,138554908754137),(1260,76171514204269013838266580),(1261,13872496542762007986201),(1262,113643639274792352479641625),(1263,1094477526070509718),(1264,1094477526070542490),(1265,788210208669253766),(1266,1400655221998616608),(1267,6715398548333900587023),(1268,13872514559911175979096),(1269,1292586425544015904),(1270,29319845722898681519357974),(1271,10551929440923711389721),(1272,11585118260681431556122),(1273,1094498968359362743),(1274,11806461178467179749408),(1275,309504657042854804172140847118),(1276,1099011915513651410),(1277,1292566082363932698),(1278,139104597278893),(1279,16926990841650492131688462),(1280,11806479192865420607517),(1281,1121529913381945557),(1282,136904701509808),(1283,29319698144468883111936022),(1284,931027631282565655659077369888),(1285,931027631282565655659077173273),(1286,127557308891280),(1287,240188176162134633738611720209),(1288,29319698112917294823981078),(1289,10551803340134145040406),(1290,134156727894228),(1291,12765709902292852490266),(1292,29319845736440270149648410),(1293,9298280542513307263160),(1294,73450914358082912149282950),(1295,1099011914909311159),(1296,106394622530856391981580320),(1297,57128644878783260614418486),(1298,309514329630174497402702397472),(1299,1396214294534086678),(1300,16926990841650492131721238),(1301,11437445235497895346198),(1302,9150404751430072582169),(1303,26599578134303431016497166),(1304,26599578080272879938953242),(1305,8966176068551893532811),(1306,1058448728716075162),(1307,6715317470896962609180),(1308,1121530463540412625),(1309,11812593836),(1310,8966176068551625236614),(1311,102816149790862),(1312,71334297747781722267123744),(1313,1950088878576943126),(1314,2535600811265664009475069671899153),(1315,1585386372356341792),(1316,1035929081647349934),(1317,10588994101595125514272),(1318,1562802403186180128),(1319,11678351406),(1320,10551929453568162258970),(1321,2515308503280075497729613917339700),(1322,1855536378965327952),(1323,127008761045127),(1324,136905574113496),(1325,1139547611231781084),(1326,1855536378965262368),(1327,1135043453593067613),(1328,1711502556964552764),(1329,12765561280205473407007),(1330,134156726722611),(1331,164713282278481511039913544070692832624646),(1332,18943527341844850648433164718503567378),(1333,75264598447103409489559705),(1334,299607786041963098112555999249),(1335,1950162546862784544),(1336,1292583676697788442),(1337,13960085613),(1338,14020462341507164897340),(1339,940939013525403965817992208413),(1340,1292568831210225696),(1341,1139544860908806301),(1342,12618009843415447429145),(1343,792729753094414482),(1344,8357145076113027251948350610014240),(1345,1094503917571096746),(1346,13318999627365622546498),(1347,12617969311018800898073),(1348,269902968788159846498022473772),(1349,269902968788159846498022473789),(1350,13651113095330674655303),(1351,15772434637),(1352,86748101947868244244430873),(1353,1288114707726852118),(1354,10552235715936553009183),(1355,129208186962093),(1356,7708108006276379231926934898696224),(1357,12765709898993713274909),(1358,103366642786331),(1359,96218408689806),(1360,8523413684433464967302),(1361,65288783413194361027068039),(1362,29319845722916825340444701),(1363,94907170881870340119027738),(1364,113652309244507546731610184),(1365,1139536064882999453),(1366,9335115476166841434269),(1367,1703885830509216127492984450138118),(1368,1558357077675171922),(1369,163421989087055435124835434502),(1370,96218677125262),(1371,11806461196059701379097),(1372,128655074705455),(1373,941301804506161199),(1374,1558361479949549659),(1375,1000293334364091801536485982242),(1376,11806479223652350337056),(1377,1441249191900151840),(1378,1094504467595583690),(1379,931043344219167655751412547668),(1380,76170960756886063776391339),(1381,846853145309220565352855535686),(1382,129757942882477),(1383,114859759342610675168288800),(1384,766322608178099644490160242152456404755712004308582146062),(1385,29319845722916825407619104),(1386,2068969201561778894192116961984518),(1387,15839592529),(1388,29319845686869884500394006),(1389,139103993274569),(1390,846779545692643467),(1391,1058449279075721355),(1392,9187519004480590168217),(1393,117269494144196338226946082),(1394,1058449279075852442),(1395,96768768688273),(1396,12064621030353373036610),(1397,1094477526137757862),(1398,1044962122311057582),(1399,139104597278925),(1400,8929061901822569136274),(1401,136905573728345),(1402,121509726724252),(1403,4192975700627891065470471028798760592469319712),(1404,122407096840658888262115334),(1405,1121521666105114777),(1406,11806479192865622130720),(1407,11806479192865622065184),(1408,9335169527061300076717),(1409,8929070911221921112234),(1410,1089974476467519658),(1411,3579060207452397232153),(1412,842273746773524627),(1413,1139540462862180509),(1414,1139539913106366621),(1415,139103993200745),(1416,97318457401488),(1417,11806208973588706598929),(1418,1860098252708995154),(1419,616563959642325039907743424544),(1420,1445708812606111776),(1421,29319808829428677921341469),(1422,10551785325185745502233),(1423,1121530462130856089),(1424,1094478076094898330),(1425,122105197422654854925770786),(1426,139104597016749),(1427,8966153550553824026798),(1428,941305103041044527),(1429,9335151509363786195153),(1430,13651113095329869389874),(1431,93545240256115678594438766042168089456201226023739406),(1432,133605831155925),(1433,1121524411998199942),(1434,130306960687260),(1435,111829918476942290041921591),(1436,129756332138641),(1437,129206576324753),(1438,75264192600716640590872729),(1439,8296213655892576140887563882962958),(1440,103375185313602399407587400),(1441,8670911078028834889870),(1442,93696068076206599713513494),(1443,10551929453568162258958),(1444,1393961287692428196920738991601430010727202833),(1445,297140974714950986839901093940),(1446,2085367431038085761505611401913249211779121169),(1447,127006881923177),(1448,96218878656654),(1450,15369437304),(1451,1139539913643598028),(1452,11437499272096421175334),(1453,16644776141),(1454,1540340479873966102),(1456,32039522930116279035576326),(1457,96718677547955175890878481),(1458,136904701657254),(1460,136905037054153),(1462,12617969311018801094687),(1463,129207784284330),(1464,129207784399021),(1465,26296202859679909463449614),(1466,133052450881650),(1467,125356138160300),(1468,284755528881373903497283764250),(1469,846779546095444138),(1470,846779546095444141),(1471,846779546095443998),(1472,1409054),(1473,127008760971335),(1474,1139547061408858300),(1475,1409088),(1476,102816082649152),(1477,788225053955416210),(1478,824256600088977543),(1479,1135043461848514738),(1480,36574286124867380446691360),(1481,102816283992218),(1482,8523143442064859005063),(1483,1094503917571063974),(1484,1094503917638443174),(1485,9335142475223409205418),(1486,1139547060603052205),(1487,1139539913509134509),(1488,1139539913509036205),(1489,842269349196808334),(1490,138548934877277),(1491,837755298839748666),(1492,9297978721614351261750),(1493,9298248963432396005392),(1494,1139547611231781052),(1495,1058470170803527855),(1496,9298276039463032807571),(1497,1040428282691043463),(1498,96768768532615),(1501,11879702558),(1502,136905037242544),(1503,9335079436924461883563),(1504,100616521998366),(1505,129207784300717),(1507,130303873360038),(1508,80274080784414),(1509,70729023428980979902275750),(1510,11879456798),(1511,134705611301043),(1512,15704317982),(1513,139104597401788),(1514,15703859230),(1515,136904834859038),(1516,68725987057694),(1518,139100033490974),(1519,136349643120727),(1520,16712040649),(1521,16644243545),(1522,1053925882802675799),(1523,1089954680358510679),(1524,1089973376754573478),(1526,129208119345182),(1527,129200267509790),(1528,1932097572630626336),(1529,8744810635517526139046),(1530,8929260061856313491623),(1531,1876144),(1532,74962108706231131907154087),(1533,1040432130981437511),(1534,134156727894237),(1536,8412503522113875951750),(1537,136354744074360),(1538,16644407416),(1539,1540364119910842390),(1540,1134973634403524694),(1541,1135040155125456982),(1542,1058449279075877039),(1543,85772310077578),(1544,6567734527056520831059),(1545,846779546229465235),(1546,9298276039463032807607),(1547,139102986404013),(1548,1139547061408465069),(1549,1067456478330634413),(1550,1135043461781430389),(1551,1859756),(1552,1026915284248772742),(1553,9150404784419448447030),(1554,9150675031733708955702),(1555,914334090999971996),(1556,103367400738063698075312153),(1557,123615100178952994481725446),(1558,1090000867968204970),(1559,56524071293057988377526302),(1560,126039704146252481790967868),(1561,1026924631440122013),(1562,8412557569159574298778),(1563,1026923530787463322),(1564,788223404419457159),(1565,1094478076094898346),(1566,896317493198766215),(1567,1094477526137757831),(1568,1026921882392559766),(1569,8412544060559849603207),(1570,842269899086995622),(1571,139104060145781),(1572,102816283967549),(1573,103367622207080622914215958),(1574,65288783485251954930679943),(1575,101167351849095),(1576,9298262511619103187123),(1577,842270998598623371),(1578,824254950485901447),(1579,1026921882392559782),(1580,8412544060560051110023),(1581,1040432681274720431),(1582,15237528568874922598422),(1583,68725718106141),(1584,127001244287006),(1585,9298280544163245916344),(1586,11437499272096421175318),(1587,1121523315976356014),(1588,125355869692042),(1589,15705358383),(1590,85765866643483),(1591,10552240204141474078734),(1592,1139547611231748280),(1593,100065758928919),(1594,125355869569117),(1595,1409120),(1596,85768014356507),(1597,6862891406993494630427),(1598,102264782405655),(1599,15436447846),(1600,133056209191026),(1601,15570698385),(1602,1441231052038701103),(1603,11437373169657520111647),(1605,8966176069101918019757),(1606,11806208974138932191257),(1607,710595718614070529746301829142),(1608,623985859804967667872587481233),(1609,15435825199),(1610,75264303281182182427197593),(1611,19647110815760756311769105),(1612,136901546647641),(1613,7708187234437712904646561622360096),(1614,16711983320),(1615,56826413437437686773571754),(1616,1099011913835569335),(1617,1067480117562171565),(1618,8744693534779314937998),(1619,11677818966),(1622,86441553675605619815735313),(1623,122408351372412926619615298),(1625,8744598960837414461610),(1626,123315045737123898500644930),(1627,1040432681274515591),(1628,837770698042949747),(1629,68725987057750),(1630,6899789433930282745942),(1631,13651680549433143640114),(1632,846779546229514387),(1633,139100906020950),(1634,65288783485255803557019783),(1635,96768768688267),(1636,15435743279),(1637,9335079425377979179165),(1638,15705358422),(1639,8633913992245169700999),(1640,788210208736329814),(1641,828762948562706567),(1643,20771337617174625256993328191460687903),(1646,1040455770549117094),(1647,136905574113464),(1650,11879702614),(1651,15772262570),(1652,15906725974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2074842,get4 s2074842 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2074842 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13040e884c51171 0x12c42d387ed0be6 0x1ec03e813b06b2 0x7245a38a51084e) (w 0xb0444e891710e6 0x121433b866d0ce2 0x1d0c3f280fb08ca 0x7465a487670fc2)) (q (w 0x96c0a882e1169a 0x114441448b98472 0x237c5288b6d090a 0x188c31485d9122e) (w 0x1f1c3ac82c7066e 0x3e44c54b498fea 0x5e4169813f0276 0x18ac44e833702ee))) (q (q (w 0x283c33b8319062a 0x283e03f8465090a 0x1ecc3d8873f0f6e 0x2fc52287bb0ebe) (w 0x22e612d8b491172 0xb0c5a6caf90381 0x227419b8b5394a2 0x19dc18c83150c56)) (q (w 0x209c232848511fe 0x1f143ab899b00fa 0x21143c587f310be 0x22e612d88b9100a) (w 0xa5c16183191699 0x1aec19b833514a2 0x19dc337862b113a 0x16a409d89c896bf)))) (q (q (q (w 0x121c1e486390c5e 0x1f4413846516be 0x217c3ab8ad100f6 0x2014422878b0fe6) (w 0x10d4219842d1242 0x5f41b7825b1172 0x7ec353436f834a 0x7542fe8c371393)) (q (w 0x4b407382b70572 0x17f64b2817702f2 0x148c0ea8bc718b1 0x11941e3881f0eea) (w 0x176433684850912 0x17f64b2895f0bfa 0x7cc5b3c1c90491 0x4b407382ff0572))) (q (q (w 0xcd40bb81790606 0x2dae31585ff113a 0x2354012851306b5 0x15b42a285871596) (w 0x17ac262864d0c7a 0x20743fc85250692 0x11ac23283c70796 0x1acc242848908de)) (q (w 0x9845b5865b0cee 0x30ba31ec5fd017e 0xd1c5f7464d92be 0x2ede28885130ea6) (w 0x1d24232864d017e 0x1a425dcc7390e8a 0x8245e2c6750a1e 0x95c12a81d503ae))))) (q (q (q (q (w 0x1e403f80bf12be 0x18f64b28bb90c7a 0xadc1a3827f0fe1 0x2fc07385110a26) (w 0x1f843b385fd02f2 0x11942428677113a 0x7543b44bb98fca 0x1fc3cb895f04ae)) (q (w 0x1d0c4b28bb900f2 0x9845b5463d8c7a 0x17f62fe80bf1773 0x257c12b81d50d1d) (w 0x17f403c807f0f56 0x209c23284850cee 0x18f43f9875712ca 0x18f60a58c368bfb))) (q (q (w 0x334c47d87ab840e 0x12bc2984bc79096 0x1c6438d828d1682 0x12d4318860107c6) (w 0x20a42b98461124a 0xf2c1cb8525098a 0x1acc2428489078e 0x2dac32d86770d3e)) (q (w 0x2f1c05f807f04c2 0x21243fa885f0eb2 0x259417085fd100e 0x23d41258c36851b) (w 0x9a43538b8d056a 0xb842428465103e 0x2b761038adc8bfb 0x39c08087190cf1)))) (q (q (q (w 0xbfc13f824b0572 0x19e25e3c96505fa 0xadc15c827f03aa 0x5d422c80e707c6) (w 0x25942328bc7025a 0x259456e8c2f0eea 0xcd45c34bc7914a 0x23ac5e38303045a)) (q (w 0x19b4315889d122e 0x17f612d85fd0cee 0x17f447d884b0f55 0x31aa2fec965114a) (w 0x76c1128231185a 0x30fc08082b904de 0xb4c55f4bc7817e 0xcdc19a8ac1157f))) (q (q (w 0x1343c685d90c46 0x32d46578bc70eea 0x20743fc8773104e 0x1e36232825b12ca) (w 0x2f6e1378225186d 0x121424483cb0f19 0x96c03f8b6b0cee 0x11945db4beb817e)) (q (w 0x2ede3a287390e92 0xa342fe80bf17d6 0x2fbe0a58bda97d7 0x2fac4258bc711f6) (w 0x2f1e14685fd12ca 0x1fc40bc827f1165 0x144c33b8347113a 0x1f9423284850a22)))))) (q (q (q (q (q (w 0x1fc3a187e10ece 0x2fc5e387430fea 0x1a3a146c28d0bfa 0x2f1e66985fd8f56) (w 0x116428880590c81 0x13d414d83e308aa 0x121c1e383c90a46 0x10b4219882708ca)) (q (w 0x199c21a8845100a 0x2dac320c6c30cee 0x2f1c05f826100fe 0x2f1e21a87570d9e) (w 0x17f64b288a50bf9 0x216c5ed83e30bc5 0x2fbc34745e3987e 0x2594413878d0bc6))) (q (q (w 0x1fc12d8b6b0cce 0x178e3f985fd017e 0x217c3ab85fd978e 0x10d421986cf0fe6) (w 0x6941b78965051a 0x161c242478d82fa 0x19b45e3c5710666 0x17742ec88730c46)) (q (w 0x188c3548bc697d7 0x2f1e306890111be 0x1d6c481854f04f5 0xbf400283030c06) (w 0x14c00f82710182 0x294464382a9025a 0x2f1c36580fb168e 0xb8436982c717d6)))) (q (q (q (w 0x1bb436686d902fa 0x4a002c4350dae 0x1b8c66986038f56 0x9fc24883f28f57) (w 0x1b9c37283470dd2 0x1b7423285110a26 0x1b44481c6cd0db2 0x180a3d5c7ab17df)) (q (w 0x2fbc4b286e3114a 0x180e4b2817d034a 0x1bb43758435000a 0xa5c0e0478d8f1a) (w 0x99435d86230c6e 0x176c2ec83c904c6 0x11945a38b2f15a2 0x2114402882704c7))) (q (q (w 0x143754ad18f16 0x6d21b7c36f000b 0x2c2412982570126 0x2ec44214b2f92be) (w 0x31a43ad8c1f13c6 0xc04181832304a2 0x2cbc15781d505fa 0x2cba4f1c2bd12be)) (q (w 0x5240bb8079041e 0x2fac4f1812d0296 0x9a45ba420f857a 0xc02597cb0913be) (w 0xabc0ea824b11ea 0x12142a28465165e 0x18a443988df0ae2 0xb8412d83370c4e))))) (q (q (q (q (w 0x57c5bf424b857a 0x5f412589e3041e 0x13141e38a0c841f 0x21cc46f85730912) (w 0x98419b86270c52 0xaf40be820f017e 0xc8c64f420f834a 0xaea125cb7703f6)) (q (w 0x44005800f0366 0x9a412549e38d4e 0x2f6c292424b9096 0x122409684c5078e) (w 0x21cc46f81770ae6 0x188c31386290bb2 0x2fc130807f066e 0x212c3ac89e30496))) (q (q (w 0xaf40be8435041e 0x24c12c420f834a 0x7ec49581d50497 0x8a40b74a0d8646) (w 0x4b45bfcc37165f 0xcdc31185d902ee 0x283405f826100fe 0x211c3ab8c050646)) (q (w 0x69415e817d041e 0x2dfe1918b7e9763 0x4b40bb8a4b0fc9 0x283405f807f16fe) (w 0x1fd43f98b87086a 0x6945d887eb0e86 0xdbc08d811702fa 0x28343684bb18f1a)))) (q (q (q (w 0x6945bf81491206 0x1bb437589e3086a 0x46c1b78bb10dc6 0xdbe0be878d022e) (w 0x294424281550665 0x24042d888df0c46 0x2a7415441558c1a 0xb1c5f58bc714a2)) (q (w 0xcb45c0853901f6 0x7ec57346d1886a 0xc02368c6d104ce 0x282235bc2fd0d6e) (w 0x17641e388730c46 0x1e360ba8a110bba 0x3ec3c681351051 0x1f1c39b8759058e))) (q (q (w 0x1b4621a86d11413 0x7da54ec77b104d 0x176c2ec86bb0cda 0x11cc3ab817d153a) (w 0xc6c42f81a10e6a 0x1b4439a87c510be 0x7de0be836f0342 0x7da1cdc39b1121)) (q (w 0x1f920fbc36f04d6 0x121433b889d0ef6 0x1c843d8843508e6 0x1b463a187f50fe6) (w 0x1aec53ac3d714e9 0x1b14242825b0cde 0x10d438e84730636 0x168c2e8814695cf))))))) (q (q (q (q (q (q (w 0x321c12381789763 0xb1c07d8beb178e 0x17ba573c43515ce 0x2b9c39f8715058e) (w 0x282621a8a09086a 0x2d1c528812f00a9 0xafc33b8b23113a 0x11cc36285ef090a)) (q (w 0x18dc1cc858e95cf 0x28045edc2bf1646 0x188c3368335090e 0x2a742ed85d90d76) (w 0xc6c5738433085a 0x1cd43e2875708e6 0x2014422878b10be 0x1b440fb80bf1412))) (q (q (w 0x7de1b781a102fa 0x2fbe10380871569 0x21c5d14bff8cf6 0x1adc13f8b750cf2) (w 0xadc17b8254985b 0x5d40bb80e700f2 0x30b43268c2f825a 0x19bc44e86bb0c36)) (q (w 0x1b14242825b0cee 0x25945ff84730636 0x25b447f464d914a 0x99c35382fb0606) (w 0x81c043825504b6 0x10d4326884b11f6 0x2a4a326c8a512ca 0xc042ec8a9381ce)))) (q (q (q (w 0xcd43538623056e 0x21c12a825b04ce 0x1d5c347831b040e 0x1934423885f0e6a) (w 0x1ada043c965114a 0x186c399864d84fe 0x162426a873097ff 0x1ccc4dc82030a5a)) (q (w 0xbf4138827f0d4e 0x1aec5ff830305fe 0x1214336866f12ea 0x1cca5ffc96d0e5a) (w 0xadc13f872716f2 0x19dc44e817501ce 0x10d4096896d090a 0x2ffe21a871517fe))) (q (q (w 0x13f410185d709e1 0x9fc42188550d4e 0x169c5914c2d8d6e 0x9fc3c388411006) (w 0x20c07380f3056e 0x2edc0bb81750102 0x186c2888c2d025a 0x19dc337889d0d76)) (q (w 0x17bc242825b059e 0x2ffc239831b0d8a 0x2ffe21a8087017e 0xbfa616c3dd1941) (w 0x32261198c598456 0xbfc196838b12dd 0x12545b74c9f841a 0xae435381db0406))))) (q (q (q (q (w 0x216464f88fb0202 0x259432686b70a22 0x2ffc043884b017e 0x20a45bc885c9953) (w 0x5d407382b704fe 0x32ae2428677113a 0x1d64654812d12da 0x215a5ffc43517fe)) (q (w 0x6cc5198ca98a22 0x2bae05f8aeb187e 0x76c658c51310a1 0x32a266ac1010572) (w 0x259466a868f193e 0x6845ff8087017e 0x13642ed4cd582fa 0xadc0738175104e))) (q (q (w 0x215a66cc12d04fe 0x9040bb4cdb8a1e 0x18ac44e833519c3 0x209c1f18a9b0cce) (w 0x33540968cd910b6 0x1cd43ab84730636 0x21c05f8bff10be 0x1682043c1a102fa)) (q (w 0xc7426a81f10956 0x15c4296856d063e 0x1fc42a2861b134e 0x1d9c3f4827104fe) (w 0x19bc35d866d12ea 0x11cc242867110e6 0xadc54986b683e3 0x121433b889d03e2)))) (q (q (q (w 0x1fd43908473086a 0x21c3a181f18fe6 0xdbc0d0817d03ee 0xbfc1158a4083ef) (w 0x1d6c4418303078e 0x1adc13f87331372 0x15c27145a18bde 0x1cc42d3848b03e6)) (q (w 0x70413f8b8f1876 0x16140f689b91916 0x2b042b985710606 0x1a1c4398333066e) (w 0x19dc33686710c56 0x1c5c3958723057a 0x25b42424057842a 0x3e4079805709c7))) (q (q (w 0x1684096817502ee 0x1cb438a82dd13c6 0x10d415e85ef17d6 0xf7454d87e480af) (w 0x150c2a287f11942 0x19c447588730ae2 0x1b4423984850cda 0xaf402b87430e42)) (q (w 0x9c435b4057886a 0x1686154812d0b0b 0xaf407d81550f1a 0x1a1e39b87f5086a) (w 0x2fc368c51110b1 0xbfc4d3c1fb0406 0x19dc31583330606 0x1eb24dcc7f509c6)))))) (q (q (q (q (q (w 0x1e40e080551302 0x15cc189825b03da 0x21cc199833702ee 0x19dc338862b113a) (w 0x8543c78849100e 0x4b43c680f309c6 0x1a1c3e389e31372 0x1fd442587370eb2)) (q (w 0x15e15e843500ae 0xf1c2c784f51671 0x237c2438c050627 0xc6c31286290d76) (w 0x217c39a8a0108e6 0xaf408b80570fe6 0x5f41b781a103ee 0xdbe1918c7683ef))) (q (q (w 0x2d3440d44e385fa 0xcdc560831904ca 0x16c43118a510666 0x2dcc306890100fa) (w 0x1fec3bb882b0552 0x138a343c74b01f6 0x20d441b868704e2 0x1eb604982568d0f)) (q (w 0xcdc0e480bf04b6 0x16b43118c87135a 0x29443bc85dd0bb2 0x1a1c096814b0292) (w 0x1d2c41a87b90bc2 0xf8c40d46878fce 0x26e64ba89818a5e 0x26c04e836b0081)))) (q (q (q (w 0x3e407985a700a2 0x1462dc817702f2 0x2fc04ec8a51265 0xbfc0e0805100fe) (w 0x2a4e1818319065e 0x26e42df86b90c36 0x1fec3bb882b0216 0x20cc2a2827d04e2)) (q (w 0xb4c16784e304fe 0x2d364dc86a89673 0x2fc12d8bf91305 0x162c642833509ea) (w 0x1ae431187e7105a 0x26e42df8a9317d7 0x1fec3bb882b0216 0x20cc2a2827d04e2))) (q (q (w 0x1b7c3a584e304fe 0x20d43f382d3059e 0x6c4269896a9527 0x1694417862d119e) (w 0x14b418c848b0956 0x176c2ec869917d6 0xb3c16984c51526 0x20ac5a685710ada)) (q (w 0x20cc2a282710eee 0x20d43f384e304fe 0x46c5bf8c768363 0x87c39d44ab905a) (w 0x1ae42c58335073a 0x2821cec6231582 0xe5c1cf807d0082 0x7042dc842f00a2))))) (q (q (q (q (w 0x2ce41ce8319065e 0x1ddc415810b05a6 0x2b042df84390ff6 0x20cc2a289b90c46) (w 0x146271827104fe 0xc0c05f809d05fd 0x188c028833312e2 0x151413e82711372)) (q (w 0x146271827f1066 0x1442ed86991301 0x20cc2a284ab0362 0x5f4271827104fe) (w 0x1f9c3a586df106a 0x14bc5b5869e813b 0x15141f1826100fe 0x229413888330f3e))) (q (q (w 0x28608082b7187e 0x1fc4b8886302ed 0xaf463b8a0d0f3e 0x5243bc881b0142) (w 0x1a1c04e812d0296 0x20d43f3817d0e96 0x2760fb86df106e 0x15141f186970c35)) (q (w 0x286138827f1066 0x294204ec09d0349 0x188c2ec89010b42 0x1ee42f080fb1402) (w 0x20dc3f387290e96 0xe74339856c873f 0x162c169825b09ea 0x1ae450083350b1a)))) (q (q (q (w 0x15144dc86230d52 0xe76138827f1066 0x1fec3bb882b0d6e 0x20dc3f387290636) (w 0x10e626c8832885f 0x1aec4b6881b0c36 0xadc07381750bb6 0x20ac1ce812d106e)) (q (w 0x1ca418d87fb0eee 0x13c557439d906e 0x5640ab854f0a9a 0x18942ea831b12f6) (w 0x1ddc085896d1402 0x1ca441b812d0ff6 0x5d40bb80f901e6 0xaf450086230bb2))) (q (q (w 0xe7c217812d073a 0x2740d087290e96 0x7dc3f38835106e 0x2ddc05f404f82fa) (w 0x7de12d809d8482 0x10ac01a88ff168e 0x2d1a255c9630afe 0xcd412d8539013a)) (q (w 0x1634361862b013b 0x12ae4b184ab0a86 0xfb40a385d30c9d 0x30451543ed8186) (w 0x174c318814706b6 0x162c24e8639124a 0x7dc19a86250d76 0x10cc19c80211696)))))))) (q (q (q (q (q (q (q (w 0x14c1f68b6d0852 0x3ec15f8b4714a2 0x11bc23584650f6e 0x15a448089170956) (w 0x26436e43ed92c6 0x153e24487b7168e 0xfb404ec6230139 0x1aec64d43ed92c6)) (q (w 0x16862ec866d0bb6 0x2d2c2dcca730b15 0x109c1e3833d06ca 0x11bc12d848916da) (w 0x10a22dfc0fb08d6 0x1dfa2e9c339067a 0x32bc28781c10992 0x127410f85d31512))) (q (q (w 0x15fc2c085430b16 0xafc2df842b0866 0x11ac23287b701f6 0xcd40f485a108de) (w 0x1aec48886230cda 0xfb42ed85dd0bb2 0x6ac15643ed8ad2 0x51c2e885a3035e)) (q (w 0x109c029802107ce 0x2d1c5288b6d0ba6 0x240448b87b701f6 0x19b42a783348b7f) (w 0x14ba2a7c5bf0c46 0x17440a383e70182 0x1aec2c5849d0c66 0x14c0fb83350c4a)))) (q (q (q (w 0x3ec5a38a510ba6 0x258c48b89750f6e 0x10cc2bf8543013a 0x11ac232854f0856) (w 0xfb44b184ab08de 0x9c258835a813b 0x14a449282ad0c62 0xf1c1b285b9093e)) (q (w 0x11bc2448b6d084e 0x3ec2e9825b08d6 0x13540d7852c828f 0x87c65a8a890b56) (w 0x15fc2a1858b093a 0x174c0a3842b0866 0x1edc0f480fb057e 0x11bc2358465066a))) (q (q (w 0x16b448886230cda 0x17642d086990d76 0xfb404e85db0bba 0x7c0608bb0813b) (w 0xaa42e980530356 0x3ec5a38a51190e 0x245c25584650f6e 0xccc31185d91202)) (q (w 0x95c05f409d813a 0x96c03c81c9047a 0x6bc0608604828f 0x8f603f86dc83ef) (w 0xbf418183230139 0x31aa1f3c15105c2 0x153e29a83ed98ce 0x474070857f0aca))))) (q (q (q (q (w 0x80c11480bf02de 0x27419182ff03f6 0x6841f3815105c2 0x2d741e2409d82fa) (w 0x23543118079122e 0x24c5d945b9866a 0x27604e804e8b7f 0x13c302c9630d4d)) (q (w 0x15fc2a782888c5b 0x2fc0b7811d01be 0x18b40fd82030452 0x5f402781a107ce) (w 0x27604e830305fe 0x7ec1018ab9017d 0x98453f80be87cf 0xf2431c454f84b6))) (q (q (w 0x121c316c433085a 0x12241e58cb48d2f 0x2c47a473b890a 0xfca4c0c96305c2) (w 0x11641f18b75183e 0x524096898108ca 0x28ae5de8c6a9303 0x8ac1128203017e)) (q (w 0x24f417d898103f6 0x26060968a510bb6 0x96c11f8253017d 0xe642c44a738392) (w 0x10b465a8639090e 0x10b42a88a938866 0x20742d586a50e76 0x12744484aaf8dba)))) (q (q (q (w 0x10cc2168b4b0b12 0x285c2428487071e 0xcd418c8aaf08ca 0x6ac0f382bf14e6) (w 0xa2415682a90a4e 0x15a44c0827105ee 0x176c35d893d0292 0x176433686230b5a)) (q (w 0x29442ee89110ba6 0xcda4c0c0fb025a 0x1cea132c2c304ca 0x1dcc13285ab1526) (w 0x2a22557c6dd103a 0x10b424e8ab989ae 0x121c2c4838f0866 0x2abc2328a17090a))) (q (q (w 0x2ce62a18acf959e 0x57c0d0817d1301 0x16241ef8ab89303 0x24f435d8a1708b2) (w 0x2b642ed83c90796 0x2fa5a6c46502ea 0x9643df8b5d8a26 0xbc014802d0986)) (q (w 0x2d3418c85a08053 0xa25a6c46502ea 0xa617b82890a6a 0x14e401483e705f5) (w 0x150c5a680e7024e 0x1d843db80350afe 0x26043dd87b30da6 0x52c0a4815d02be)))))) (q (q (q (q (q (w 0x6840be809d025a 0x2e2c5ae4029809e 0x2762648b810ea2 0x268c05f8bbb0a49) (w 0x15f424c8559176e 0x2fa04ec963013a 0x1d860fd820317aa 0x27414449819702)) (q (w 0x5240af898105f6 0x144405f409d82fa 0x26064c082fe9717 0x26045d9c3231701) (w 0xa6014804f013a 0x27607d891b14a1 0x246e22c84210909 0x176447588df02ea))) (q (q (w 0x153c19b86230c52 0x27436987b708ca 0x2fae096827105ee 0xa5c1f18b4b159d) (w 0x188c33684590ba6 0xf2449e86bb1222 0x2b642ed85dd0bb2 0x10b421980fb14a2)) (q (w 0xf9c29c4c9b88ca 0x15ec2518b7687cf 0x2b3c05f854303f6 0xcdc18a825b047e) (w 0x19b464385d30666 0x1aec2d689110c46 0x176c2ee85d9127a 0x2b3e1f380fb14a2)))) (q (q (q (w 0x57c0968beb05f6 0x16d25f5c17d0292 0xccc29c862301f6 0x1da2dac3030646) (w 0x8a402e86a706a6 0x9c42da82ff02de 0xf2424f8638995f 0x121c4bd8433085a)) (q (w 0x16f42328085090a 0x91c2d485a31762 0xb8456780c100a6 0xccc31488df035e) (w 0x2d1c64385d3003e 0x3ec2ec8901122e 0x16d419985390c46 0xc0417e83030646))) (q (q (w 0x5440be8beb195e 0x237c48d82a8810b 0x188c314890111d6 0xbec2a78271066e) (w 0x5243a484650ec2 0xbfa060c323025a 0x2e0419180c1165e 0x46c04286cb0e7e)) (q (w 0x5f401482bd0242 0xc82014c1a1009e 0x2ba41ad40858c3a 0x21410a86a68237) (w 0x2742a782bf066a 0x2124170827105ee 0x188c132878f1096 0x1f1c0968a510bb2))))) (q (q (q (q (w 0x212c4d3800a8a9f 0x57c47d854f05f6 0x5440be814b0292 0x153e3ac81a10dda) (w 0x188c1568a730669 0x16d62ee85d90b5a 0x1a9a2dec84b1869 0x16f62de884b134e)) (q (w 0x187617e83230f21 0xa6014854f0b7a 0x76c2a7c5131041 0x40445282b9017e) (w 0x2d322dec9650eea 0x10cc1e488411696 0xcec1ef83e30842 0x285c22c8485090e))) (q (q (w 0x168449e866d062a 0x11942b485db0bb2 0x29ce13486a69237 0x5dc03f80bf185e) (w 0x16f2567c12d12c6 0x9fc09682d91236 0xae22dec2d9159e 0x180c080842b1546)) (q (w 0x25940be85bd0026 0x150c5a645bd85b2 0x4c47a86210cba 0x39c08c81010afe) (w 0x52c0ae85bd056e 0x6840be82e1025a 0x31aa0aec2d912ca 0x30dc05f820303b6)))) (q (q (q (w 0x404452800b0572 0x9844af80be8b7b 0x2dfc353465d84b6 0xb644b1857f023a) (w 0x257e5bf800a823b 0x17617f805d02dd 0x172551c4650b19 0x257c0db8ae99866)) (q (w 0x258c08e8c5101c2 0x6d2597c2d912ca 0xadc1918101001e 0x574597830105fa) (w 0x13c16c896512c6 0x1cf415c415d8052 0x25940a5866b0202 0x19ac5d9805c8e7b))) (q (q (w 0x47462880e112be 0x2cbe16c896512c6 0x1cf45978bb305f9 0x13c01482d902ba) (w 0x1cf6289885282bb 0x229415c80bf03b6 0x25940a588fb0202 0x1fc46a4b2f85b2)) (q (w 0x257c57488fa9697 0x258c08e8c5101c2 0x2cbc30e82d912ca 0xa6027802902ba) (w 0x15fc09385590eb9 0x187607d871c82bb 0x532281c50309e1 0x23e43534ae981a6))))))) (q (q (q (q (q (q (w 0x5742ac80a50146 0x2942051c9630afe 0x121433b8035113a 0xa240be80a30856) (w 0x2ba4003810912da 0xa40d2812d01a6 0x156448440a3809e 0x2862052c9630a7e)) (q (w 0x1edc1f188f71932 0x1684528871d0f86 0x22f4299857e82bb 0x4b40ae83f3014a) (w 0x14cc06a80a48a67 0x8b4096896d02ba 0x29617d8303065a 0x444b182251211))) (q (q (w 0x14ce29f855912c6 0x1c7439989d10e4d 0x354299815d0636 0x194096896d029a) (w 0x12ae2d084aa82bb 0x5f4051815d0149 0x28e01481a5009e 0x2962f586450799)) (q (w 0x2124403845b071e 0xa540f4839a82bb 0xcd41998159042a 0xe6e181832d02ae) (w 0x20a404a812d02b9 0x2b642428433085a 0x176c49e80fb12da 0x1f1c52885d90cda)))) (q (q (q (w 0x250c2c04533825a 0x22f611689088c8b 0x14ca4e8c2fb065a 0xa40d2817d0146) (w 0x5d42108a9a8147 0x280431185d911d6 0x14ce38e87b70bde 0xa6c0f284d70d15)) (q (w 0xe3c64385d30e2e 0xc6418a8433142e 0xccc242872b0e4e 0x188c3368a01066e) (w 0x24f435d85ad1222 0x2b642ed85dd0bb2 0x25b429980fb14a2 0x28044a2872695d3))) (q (q (w 0x176c2ec893d0c46 0x25b42998ae914a2 0x2ba60968569128b 0x2fc0e68bbd10a5) (w 0xc0c17d81fb0456 0x321c19b833304b6 0x176413885ad0c46 0x1e44528809d0bba)) (q (w 0x28c15e8ae90f8e 0xa4096804f02fa 0x23c4578ab48147 0x144c28780bf0ea6) (w 0x317c18d88e70ea2 0x13c4119832c95d3 0xb845744b4d85f6 0x2fae3ac8ae98e2a))))) (q (q (q (q (w 0x13c0be81a50146 0x16ac54940a38052 0x16842c48319093a 0x15fc2a185db0d76) (w 0x176433684850856 0x9c415681ab185f 0x16b448885d30d6e 0x25142ee82c3057e)) (q (w 0x25b407d856914a2 0x1cbc49d8730928b 0x26fc05f85130a22 0x8cc2d08b4700f2) (w 0x30ce17f8303065a 0x1cc261ac2070cf5 0x317e10181fb1716 0x1adc6198c998c0a))) (q (q (w 0xb0c15f85a49867 0x167c2bf854312f6 0x2fc57380830856 0x2d1c10a80791746) (w 0x12ac40e87730ff2 0x4c409781350b42 0x25b4619812f8636 0x239c3974131928a)) (q (w 0xb0c4cf44ab8a26 0x1ae4154858d1526 0x1a744ba860f11be 0x150c2c2852f0d3e) (w 0xf8c32a842b0afe 0x1cac38b87330e4e 0x4c407d812f0e46 0x30e2097c96d128a)))) (q (q (q (w 0x5f409741318412 0x161602780290146 0x23dc360842117e1 0xd42bf85430b1a) (w 0x16843db813502ea 0x251638e84730636 0xa4027817d0b0a 0x1a9c62f82fe8b0b)) (q (w 0x2804199872d0606 0x3ec15489010c46 0x8b453a4a9384e2 0x1aec29c83e705fe) (w 0x11cc18d8a010c4a 0xaf435b8a930e3a 0xa40be81a50b0a 0x239c3a845858146))) (q (q (w 0x2e8c5c04a758a26 0x69453a80bf011e 0x13c0be87150636 0x2a4e2c280a30052) (w 0x2a4c573c4730e29 0x1e422c2c0290b0a 0x269e18182ff134e 0x12141fe843302b9)) (q (w 0x24f4336815708b2 0x2b642ed85d90baa 0x3ec41481350ef6 0x8cc1168bbc82bb) (w 0x2544d3815c87fb 0x1d6439b817d034a 0x27ac5a3415d92da 0x16140ae87c6934f)))))) (q (q (q (q (q (w 0x18d2051c0290146 0x10ac331857f0d36 0x5761f18a1908b2 0x30ec39382710e66) (w 0x1616181831b05f6 0x1c8c38b84ab1565 0x10ac61886248c6b 0x18d412086c5066a)) (q (w 0x3e40798ab5017e 0x16142d0817502ee 0x534026805f00ca 0x259404a812d12da) (w 0x694574858585b2 0x229461a463582fa 0xb6464c4a9392ca 0xc0c18d82ff05fa))) (q (q (w 0x2a4c19682fe9567 0x259405f89591746 0x2a4e55982d90956 0x2fc4ac8ba30d4d) (w 0x256616c896512c6 0x10740db80431899 0xb644b2857f18a2 0x1dd40ed882095d3)) (q (w 0x23fc15c824110fe 0x5f4574842b0232 0x2ba628982d912ca 0x2ba464f88e71099) (w 0x6944ac85130a22 0x5f416c896d0b42 0x1adc0be895914ea 0x2acc54981a512da)))) (q (q (q (w 0x18d40be896d034a 0x160428989428c6b 0x2fbc50c80bf0856 0x4b4414814d07c6) (w 0xb644b2827f10ba 0x40403288fa92b3 0x2a4e4b282b705f6 0xe6a4acc96d12b1)) (q (w 0x121c24283f50866 0x188c33689d112da 0x5d42ed85d90baa 0xadc54980e705ea) (w 0x201c16c896302fa 0x4b439b878f1092 0x256431a8759034a 0xbd631a817d034a))) (q (q (w 0x20a40aec13502b9 0x25b41cdc2710e6e 0x1adc16c817d0eb2 0x18d417a864d10ba) (w 0xa602780290146 0x23bc49a8513149d 0xb9c29187ef0fda 0xf8c14d84f509ae)) (q (w 0xdfc1c783c70796 0x116c56c8459090a 0x119449e86bb0cda 0x5d43f285db0bb2) (w 0x1f843f48569025a 0x2c10187ee8147 0x1fac5c480bf0a22 0xfd65c587ee85eb))))) (q (q (q (q (w 0xbd43b48a3d15ba 0x3ec36b80a305fe 0x2e1a17ac2830f62 0xbd617a89358646) (w 0x240678047024d 0x1594144834d01c2 0x1fc432a842b0afe 0x3ec3fa87e505ea)) (q (w 0x1e5a17ac7b10e86 0x2e1c03c807f1746 0xbd43d882bd16e6 0x1ec407d80a304e2) (w 0xbd63a186d70fea 0xbd44acc4650fc9 0x24d417e42f58fea 0x1ec407d80a305ea))) (q (q (w 0x6843fa87430dae 0xbd60d280a382fa 0xe3c0f384331121 0x121418f831d07be) (w 0x168454d845b055a 0xaf449e85ad0cda 0x2742ed85dd0bb2 0x11cc09a877b15b2)) (q (w 0x5f413887e501f6 0x1c843f087670fd2 0x88c55c41e78fea 0x10cc3f8829b09b2) (w 0x12141ef83e3071e 0x1aec3368a9b08b6 0x2b642ed85d9127a 0x1f843f481350ef6)))) (q (q (q (w 0x79c3f280fb08e6 0x1fd4390856902fa 0x13c3d880a30e86 0x29c456740a38052) (w 0xc0c02e41e7825a 0x257c35c87690b1a 0x314429780e112ea 0xf8c0f3811d0a86)) (q (w 0x5f4138827f0fe2 0xb644b287f50fd6 0x52c5bf8b8680bb 0xadc08a81010ed2) (w 0x45616c89650fd6 0x4543fa846500b9 0x13c0d287430fca 0x17601486d70146))) (q (q (w 0x9fc3f8815d0fc9 0x1d0c16c817d04e2 0x1fd40d0872108e6 0x19462485a0822b) (w 0x404096876902ea 0x45415b86b701ce 0x1d0c16c896502fa 0x1fd40d0872108e6)) (q (w 0xa4051805d022b 0x1a2c2c44029809e 0x167c2a883810706 0x116c1f283df07c6) (w 0x2e5a02ec5a508b2 0x25ac289882f06be 0x2cb441940a38f3e 0x1742c3824b0146))))))))) (q (q (q (q (q (q (q (q (w 0xc6415686a50392 0x1a6435d85ad133e 0xafc2da8015127a 0x206c2ed85dd0586) (w 0xbdc0ba809d0ef2 0x20ac096814b0292 0x1d2c07d87fb0eee 0x16b425f401584e2)) (q (w 0x1fc5a385dd0146 0x25aa02ec0fb0f3e 0x1fc46a830315be 0xdbc56e40a38f3e) (w 0x31da051c65d0146 0x1de402e80931746 0x3ec0be82830146 0x150c66f405d84e2))) (q (q (w 0x144c34c882f0a5e 0x2d1c4ff85db057a 0x192a051c0fb00fe 0xb9c417411d86de) (w 0x1dc1d4850f075e 0x7ec104816f1062 0xa2406f811d05e2 0xf8c05180bf0be2)) (q (w 0x5f440d805d1066 0x9c43dc874b0dbe 0x1ee42b4817d002a 0x7241af8792802b) (w 0x1fc2898249105e 0x764186405d84c2 0x20c4287882f0992 0x16bc02e80bf0412)))) (q (q (q (w 0x1de417d85df03e6 0x52c0a4815f02ea 0x2d2a02ec17d025a 0x174271407784c2) (w 0x69407d80150e96 0x20dc3f3804f0e96 0x5601486df0f72 0x337a02ec271097d)) (q (w 0xaf435d882f14c2 0x1dec04e85db0a26 0x20dc4b6881b12b6 0xf8c41940a38e52) (w 0x176c49e84d91536 0x28c3bd8271023b 0x20dc4b6881b12b6 0x135c41840a38e52))) (q (q (w 0x1aec104845b0b1e 0x1dec2ed85b5127a 0xc6c4b6881b12b6 0x2fc07d88370e52) (w 0x20dc394831b0146 0x4743bd415d82fa 0x20dc4b6881b12b6 0x5f40ae82710e52)) (q (w 0x47641b87290636 0x1ee400a81a10e96 0x5601487e7009e 0x144c2a18cdf105d) (w 0x9fc41983e30a5e 0x1de20aec69f04e2 0x138c15b814b0202 0x57440d415f92ca))))) (q (q (q (q (w 0x5be130807f16d6 0x22943bc89330c79 0x1d2c0af816f017e 0xa441687e702fa) (w 0x5402782d912ca 0x57e01486df034a 0x227419a824110fd 0xc6c0ae81e78c56)) (q (w 0x2fbc3bc415d9036 0x20dc0ae80bf114a 0x16320aec2d912ca 0x176c2a186bb12da) (w 0x46409681750afe 0x57415b86b701ce 0xc6c3a582d902fa 0x20dc3f381a10e52))) (q (q (w 0x13c014815f02bb 0x1fc3644015802a 0x21fa014c77b168e 0x279c3db8485110e) (w 0x1efa027c9210e3a 0x4d45bc415f8992 0x1b7437484350507 0x20a214dc6eb0d92)) (q (w 0x217439b896d0506 0xc3609a89ec8507 0xfb4635853519bd 0x2fc18ec3ed038e) (w 0xc7e30281fb0406 0xe0621589a70069 0x30c0d584b115a9 0x174c213807d00f6)))) (q (q (q (w 0x2d1c52882ad16da 0x2274307891704ca 0x3ec33b866d0c56 0xe0e2158035090a) (w 0x5940b0831f05fd 0x1fca18fc015034a 0x10cc216892115a2 0x2fc03f8785086a)) (q (w 0x1b3c60143a983f6 0x23a2239c8b9086a 0x22ec2398a3f176a 0x117c05f8383040e) (w 0xbfc1d4816304e2 0x69400a816502c2 0x30120b1c31f02fa 0x58c03f8b73058e))) (q (q (w 0xbfc18f83a904e2 0x69400a816502c2 0x51c5a3416382fa 0x19dc160889d0707) (w 0x10d42428a4503a2 0x5f417081630fe6 0x6940a8801508be 0x24c45d4163863e)) (q (w 0x1e1405f8207147e 0x5f40b189211172 0x6940b2816105fe 0x26220b1c31f002a) (w 0x121c09d81d18792 0x1e2c4138b5f1936 0x10cc2168805108a 0x28fc12d88b9086a)))))) (q (q (q (q (q (w 0x69403c807d00f6 0x1ee0be801508be 0x266c219842d15a1 0x5f403d8b73058e) (w 0x10d432a87e480f7 0x1a5a03ec7f30fe2 0x21143c5899b133e 0xb1c161866d100a)) (q (w 0x1dc5a38b730bb2 0x1f403d80bf00fe 0x5422f817d01f6 0x162426a87c080f7) (w 0x25d435d82090a5a 0x1e14336866f017e 0x1f0c4908c25090a 0x117c0be816300f6))) (q (q (w 0x5940b082ff04e2 0x1ee18f8015034a 0x3ec21a82c70c0d 0x58e3fa87c710be) (w 0x1214160c435104d 0xc7c03d81628753 0x5f400a845f04e2 0x11fa002c31f000a)) (q (w 0x54002807b8342 0x1d445dd8bbc800b 0x22bc3a9850d0a1e 0x12645db4163817e) (w 0x58c28987510992 0xbfc3ac82e10ec2 0x6940b1c16502c2 0x6845f5431f82fa)))) (q (q (q (w 0x1d0c00a817d063e 0x2bdc05f431f800a 0xcdc3658a4504b6 0x18ac43981a102c2) (w 0x17bc33b86710e2a 0x1d5c21a82c7090a 0x1d643a1873f063e 0x5422f817d000a)) (q (w 0x5940b082fc800b 0x14239c47f063f 0x8ac2914005802a 0x96c04c86e30d4e) (w 0x188c2438337078e 0xaa4306890111be 0xf9c13880fb16e6 0xbd40b2816105fe))) (q (q (w 0x5422f817d034a 0x5403d8005057a 0x1416e801508e6 0x5940b08980800b) (w 0x1600a800508fe 0x1fba03dc41918a1 0x1eac288807f1772 0x2fc36884850cee)) (q (w 0x1a9c11281fb0406 0xb645aa857f0856 0x9f422f817d0ad2 0xbfc0d0800500f6) (w 0xb7600a816102ca 0x1baa17ac4350519 0x10d421986cf0bfa 0x5f41468602897f))))) (q (q (q (q (w 0x1fca286c1a1000a 0x6842868435097e 0x217a25fc17d000a 0x12fc17ac6ed05ea) (w 0x12fe0d0800502fa 0x28341018ca9017d 0x2eac44c4587980a 0x161c21a820f090a)) (q (w 0xbfc0d0845f02fa 0xaf400a816102ca 0xb7413f84bf022e 0xfd2107c00504fa) (w 0x83c5c38b890406 0x540b0816505fe 0x1431a8114841f 0xe6c42e4115834a))) (q (q (w 0x9fc22f817d022a 0x54107800505b2 0x5f404381f0822b 0x45410781a5000a) (w 0x237c1898486810f 0x280431286290d76 0x1fcc42f87350636 0xaf408b8057180a)) (q (w 0x69422f817d010e 0x11cc08a8015041e 0x58c31a4087802a 0x1d0c3ac817d05b2) (w 0x4560438015000a 0xc6c15e850d0e29 0x1aec439861b0ae2 0x10d4242866f0ce2)))) (q (q (q (w 0x1d5408a8757131e 0x1422f817d04fe 0x5404387430eb2 0x25aa002c01508e6) (w 0x4560fd80878406 0x5940b082ff18ee 0x1f9a08bc015000a 0x45c002874b023a)) (q (w 0x2fc0ea8932822f 0x5840b782b905fe 0x69436f811902ca 0x1ec16c815d0afe) (w 0x5f408b87b904fa 0x5400287e70e96 0x1a1c0d086de80f7 0x45e002817d073e))) (q (q (w 0x13543bc8adf1061 0x162434c852d0b7a 0x26e402886b90bb6 0x1f9c3a5882d0362) (w 0x14636f88350a8a 0x14463b8a0d010d 0x5940d0816105fe 0x20cc23f845f02fa)) (q (w 0x1ec08b827f04fa 0x54002883704e2 0x1132002c01508e6 0x15fc2be841306f6) (w 0x1462328654802b 0x1be203dc26704a9 0x1bf2043c99d145a 0x220208bc99d139e))))))) (q (q (q (q (q (q (w 0x3bc378411d88ca 0x13f4635415d98e6 0x596264858082c7 0x227419b824102f1) (w 0x6c624286770c56 0xf5c0f8c26d1409 0x3142107c5131042 0x132466f8581082a)) (q (w 0xc4e120833685bb 0xe6e3f280510fe1 0xfb2239c00f18d1 0x231c1018557038e) (w 0x1a9c23fc0bf07db 0x80c2ab8854897f 0x2c9435344d5918e 0x34c49382890aae))) (q (q (w 0xbfa179c00505e6 0x2eb225fc927097e 0x12286c0cb166a 0x327435344bf897e) (w 0x14b409086048a5b 0xbcc00284bf064a 0x1dec23389ea85e7 0x161e1158472897f)) (q (w 0xc7c17d89270b2e 0xfb423945b5864e 0xfb664e80bf05f6 0x3c0a645f18856) (w 0xc9464e85fd8022 0x181644684ec8c07 0x180c303c4730601 0x32742f883250c07)))) (q (q (q (w 0xd1c3e145f18856 0x29443af87b30f6e 0x12142548677113a 0x165c302845f092a) (w 0x11fc10884d309fe 0x244c38c44ff924e 0x1ee441980fb14a2 0x2bec28684ff1036)) (q (w 0xbec1f68449088e 0xbf4498812d124e 0xfb423f8b8087db 0x327430143ed85f6) (w 0x16d42f883ed064a 0x11fe002817d05e6 0xc9427fc5fd0c0d 0xfb423f812112c6))) (q (q (w 0x1417985b50be2 0x2f8455642f382fa 0x1a9c4b183270a0e 0x2f5a1f6c2d912c6) (w 0x5bc36f447f8a26 0xfb4002416f8fce 0x11fc2c043ed85e6 0xbec49881b488ff)) (q (w 0x1419383ed0d5a 0xfb617982d912ca 0x80c2808c2709e1 0x9b428385228a1b) (w 0xb644b186a707ae 0xbcc1f681a5000a 0x24c4192800e87db 0xad435681b30b6b))))) (q (q (q (q (w 0xb644b1896507da 0x2bb2179c00505e6 0x337c2c089d70a6a 0x32fa1f6c8111292) (w 0x122c29a854312ea 0x25c45708a590c46 0x20441f682bd0242 0x2fc138817d0a26)) (q (w 0xb6416e8cc88c07 0x1b6c32480bf0c06 0x2042301c0bf0342 0xc6c405851307fe) (w 0x1d1c40c83ff8e4a 0x180c32487e31012 0x180e17987e3017e 0x177c26085af16cd))) (q (q (w 0x7cc0da817706be 0xbec498812d0292 0x2044473830305fa 0x98403f85131292) (w 0x1d1c0be81a10db6 0x202c1ff880908ca 0x20643a388090fc6 0x23f430182f3017e)) (q (w 0x68439342f385e6 0x2dcc154823d02aa 0x1f9421a82c701f6 0x5f43a488270f6e) (w 0xb1c03f8b7287ff 0x2902301c8510dca 0x13e45628605876a 0x1bac3738435058e)))) (q (q (q (w 0x165c4e18aaa8c0f 0x215c04f84f9078e 0xafc40288450f16 0x1fc4378179058e) (w 0x1444301860704c2 0x2712301c0fb0a26 0x10d432a860789f2 0x18d637586e90dce)) (q (w 0x13e41f18c470a5d 0x176c42b885b0d32 0x1fc4378179058e 0x1444301863504c2) (w 0x14be193892701f6 0x165c0b083e705fd 0xc9c28887c109f2 0x9c405f817d0a5e))) (q (q (w 0xf241e5811a82c3 0x12240e581cd07be 0x19b41568425084e 0x17742ec85ad1222) (w 0x10d403f80fb168e 0x1f843f986d70f62 0x2fc0be81610fd2 0x26ec242411b84e2)) (q (w 0x21cc46f81618ae2 0x26b431ac6270c52 0x1d5c3658435058e 0xc9c08d87430e7e) (w 0xffc002817d0342 0x46e05f82f304e2 0x1dec19b82c70e69 0x183448085b10c46)))))) (q (q (q (q (q (w 0x3ec1208247055a 0xdfc562885a8cbb 0x1a1e22c845b07c6 0x24f427c8467026a) (w 0x176c42b873510a2 0x19745b98b47058e 0x9c434bc5130a22 0x26f427c8ac48d9f)) (q (w 0xf8c1bf87bf0f82 0x116c2898511048e 0x23ac33b860f08b2 0x702368c4850cda) (w 0xcd416982cf062e 0x1e1613686a68ec3 0x19dc44e86d110fd 0x1c742338135090a))) (q (q (w 0x9c436789210f8a 0x1b4621a84be8d9f 0x1b3c3f987210f62 0x15cc12d83628d9f) (w 0x19c43158873066e 0xb1c23384850cee 0x1cfc3ab8715086a 0x46c0d286cf0e86)) (q (w 0xbcc05f817d07fe 0x208a08dc271000a 0x25c21b1c51109f2 0x9843158b6b057a) (w 0x1e7e1b180be87ff 0x14443d5c4f910ad 0x223627c86e69103 0x18c42f5833d1681)))) (q (q (q (w 0x2aa424d86810d06 0xf2c2ca85430ada 0x221422f846308c2 0x196c33b86b3090a) (w 0x1444446807f07fe 0x22042f5c4350a26 0xc9c5c280bf0f3e 0x144427c87ee8c63)) (q (w 0x144427c87528d03 0x2e1434086310d07 0x2fc0be81a1064e 0x208c58086a68c63) (w 0x13c244cc81f0a22 0x226405f48af8716 0x119c1a3489984fe 0x1cc440087831173))) (q (q (w 0x10d427c88e990aa 0x307c27749338f56 0xbc4602843511d2 0x14444998b85064a) (w 0x5f444c827f0a26 0x9fc3188005017e 0x46e17980050236 0x24c411584f90421)) (q (w 0xc7c193859705f6 0x22661eb8a408c63 0xd8c21a8935858e 0x257e41387b70fca) (w 0x4d42ed893d0d0d 0x214442b8a9d08ce 0x1f143ab87350f56 0xb1c23381b08d0f))))) (q (q (q (q (w 0x10d43e0873101f6 0x144434184f91303 0x26064c087529337 0x2a8249ac9350f7d) (w 0x2b141f983bf0012 0x22e438e499d8922 0x26743af87b30f86 0x26045208935058e)) (q (w 0x144434384351336 0x22e605f83d70a26 0x3ec233899d00f9 0x1ec434087ed0fde) (w 0x257c45c87430e42 0x1f605f85130a22 0x18ac44e8383066d 0x15cc1ac8b4e8707))) (q (q (w 0xe0c32d86b3084e 0x321c0e481cd1042 0x3ec21a82c702aa 0x209c3db87e50e4e) (w 0x1f40d241558e92 0x14179817d0c62 0x1e7c2cb41cd8236 0x13ba1c1c31f064e)) (q (w 0x1ab425b8775041a 0x226415e8965056a 0x208441183d7119a 0x18c6289851106c6) (w 0x22ba3cfc3251835 0xc9428648af841a 0xe0c31881a48a1b 0x5f441387e5086a)))) (q (q (q (w 0x46c00282f3017e 0x17ac3414383839a 0x165c34088810bd7 0x5f40d0831f064e) (w 0x143442b4631817e 0x24d605f8511180a 0x26061ee8c1f0a81 0x1cc423381351432)) (q (w 0x1a0c49984f91337 0x1e7c05f85130a22 0xc36233830c9267 0x266a499c4351265) (w 0x23a41eb852304da 0x23a605f85110a26 0x278c08080ff0cf5 0x2574421467b8e5a))) (q (q (w 0x39c1ee83e313c6 0x119c09a830d1432 0x23a4457850d0cf6 0x150c22f8b908cf7) (w 0x19ea474c5930b2e 0x2f34349467b886a 0x2576288875307ae 0x5f449a89330cf6)) (q (w 0xe0c31881a5017e 0x14179811b039a 0x321c11f83368237 0x17642d68623039b) (w 0x684394877b0bba 0x178407d8c970dbe 0xe0e3f3817d0f72 0x2e14318c4f912d5)))))))) (q (q (q (w 0x8ac63b467b84fe 0x19ec18f82fb0b2e 0x23ce2c182e111e6 0x24ce4b5850d18ed) (w 0x1d2c40d838311e6 0xbcc05f80050236 0x10fc22081d0800b 0x5dc2428487027e)) (q (w 0x3dc07885d911be 0x26b464b86230c52 0x100411a411b80fe 0x1c9418d8a0103a3) (w 0x247408d86db0342 0x20343fb817d0f6a 0x119440b87e30ede 0x124450f48f39032))) (q (q (w 0x2a2249ac5431816 0x24d42c685890632 0x144c28888111026 0xf2440c880d0fee) (w 0x1214243843f0882 0x1fc1ff86770d86 0x1b0a4cdc81908ca 0x79e49a858d03ce)) (w 0x144c28888111026 0x1b6c0d087250636 0x206423288f31336 0x23ce40b87e302fa)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,842268798635679831),(5,15302230151),(7,15302230155),(8,15302230163),(9,657604719695413264),(10,1121530462466408600),(14,20771215915279992755492794126762762269),(17,12483739734),(20,5801155427461321985286155127750687),(25,126456052375695),(26,14564114486),(36,128103306305670),(39,41209759698730543755411676444498329631),(40,309519770017737215563647942678),(42,122406174417886809864421391),(43,41875712367852048878684218197201838112),(46,1396214301983170582),(48,96768768655499),(49,1523798),(52,73450951463264431780536494),(59,19647258389713345988182033),(61,788225053955334286),(62,42041865854943648013868887175137517600),(66,2515266397298923014271456770277404),(67,1116992773347090489),(75,139103993299061),(78,26296202859679909463449626),(79,214768032062890090241803503869556212477074084810858510),(80,31074416525650194245387629942215991356),(81,41875732573482468949118597175949131807),(82,30226244908203468663570448),(83,53199119357155448965939336),(94,16912957526),(95,1425454),(96,17083229614487683509716384242653978950763830034449),(98,14020088509751603503195),(99,65289816507427531120648328),(100,8117414157133615882380),(101,1139547611231649980),(104,14564352151),(107,116010960470195),(130,12215058583),(131,1117022465396433069),(138,102815948431456),(139,136349642858551),(141,90552084902868796892862835542071662937939965211041809),(142,309521583664748077786442694688),(151,188591533959583534422745192472613929654299446359621663),(152,8670811983992216232071),(156,123615100291544634567647238),(163,3288653839),(169,127008761110663),(170,614073271366162131622511894560),(174,819738700904062999),(175,1121524412534538294),(176,7627057597232179598503592690384928),(177,130307564347439),(178,136904701575352),(183,338952311890072689249079565120262564479007),(184,2709796464204963109035270068232832603465793550),(198,1179681),(202,139102248083486),(212,80273610948643),(216,1967621539120206901572308702584854),(217,91819019944070),(218,94018043199622),(219,98416089710726),(220,124804368777350),(222,1393959929387813417891734286796725465397977120),(224,14905419600110310195234),(225,95117554827398),(227,16242262243),(230,6491138622289426377013143517003807),(231,14351810109017361276934),(232,794801333394298084967370424352),(233,10847144912192706764806),(238,100067236438150),(239,126456052433063),(240,126455515504774),(241,126456052375686),(243,12656077817219767346895010148487024830717441057374883811680285),(247,15704883306),(248,1121523314768322705),(251,282270278373146871828672757766),(252,10994736874783114616842),(261,1058470170803429515),(263,1121491424702578735),(264,1053937981860438154),(265,1053944578930204810),(282,97022790840991222942105632),(286,648567827518971919),(293,96218677297287),(305,766322608178144250065939670140614936123505058641409613838),(306,11806208971389213605905),(315,309521584070535900715809177632),(316,11289920813158069854226),(317,11289920815357093109778),(321,5111766430251917265286124487835679),(322,102266796662930),(323,13023919262985399754778),(324,133053122240658),(325,133053390676114),(326,23021416334928125171812327167345256316764548235281),(331,114859759342597481028821024),(333,41210976598737292929888115818592722960),(337,9335115476167445512380),(338,9187573052624927637678),(339,1139544311153205436),(352,1116946039942357079),(356,123617129618052973334986786),(358,11806208973589042167833),(366,76171514154704675972505779),(371,136905037242576),(377,1121499123230711961),(378,2810231486197280904762246968670090077991002144),(390,29319808829410534100279318),(393,11806208971939372072975),(398,75264266175999561203826735),(399,995398333932773533),(419,156547503123621811077211596800598703620128),(420,14794739153262386675778),(423,16711983256),(429,1468229558448218118),(430,133606435250206),(432,8486439133692984148102),(433,139104126451759),(438,53332085841953),(439,103916399468640),(441,1094503917571219657),(442,1121493073970118742),(443,106394807241541537069989920),(444,15839338672),(448,537320986753730234229943689230),(449,5030488240544823519129958850355231),(450,1486246156249423882),(457,1589821252104241226),(461,599200761525051725112798347286),(462,2810148456801271348098847036128369129912795167),(463,623996740100549790025894256672),(465,69823841845915484492710030),(468,106394622148047674742071328),(470,465517444485211665817465389194),(473,29319845736440270149992480),(493,76473265994284957074432145),(496,136904700764249),(499,102816552411190),(500,616563959642325039357987618848),(501,6752197464743073595478),(502,623997042221324241890548957270),(503,4464634531228745654297),(505,133605830836370),(506,15704899648),(507,62870636653085369849487502),(509,33798608172834084806772845579824859166915435003938),(510,136904701354157),(511,8782746403266620561577615816794126),(512,11879456854),(513,212523165492200682788326650029407069528578917757329434),(519,133605831123122),(520,111612913737874),(527,73752592536779443454320793),(535,5111630265009026004198671231148064),(540,8458205549159870315165983231672346),(546,1040432681274704047),(551,27506309415048039130251290),(555,127558852468871),(569,15302230187),(575,1121515066819469342),(576,117570471175457090184601610),(582,1053905541636317280),(583,1621353595046060072),(585,15705358563),(586,16242229475),(587,3579060201952221806617),(588,8560117965864955469854),(597,41375385734218005871681530531533815836),(602,511805285337479959051515661745160391819330),(604,136355079839911),(605,133056142303399),(607,240187873930778806523334483997),(611,1621353597059530792),(614,1121523314298642585),(616,9150648036531136757960),(618,76473745411442252207505514),(620,1032515441575152628765896966170),(621,69293514628534381390676508779802746962),(623,1026942225639669936),(625,842270997390508128),(629,284753715345052498618726211606),(635,1639370194860736556),(639,1026923531324457116),(641,1058458625931321514),(646,1139539910891774108),(650,213862125977646),(654,1044931882318667918),(662,136903694639276),(663,189339731454007866724775831885711806506977733390893087),(665,247751485599902394381473410793774451515418),(667,3732416480631746550397719739105311),(668,12215222326),(675,13872496542212319518776),(676,96768768655375),(677,136904701657289),(679,15435776047),(680,13724918087124272185396),(681,13724936101522781667380),(682,76473745663674069051441309),(687,626472622208483092661764014127),(688,138555110105330),(689,1117027414004564156),(690,138554908754132),(691,138555110105300),(706,188591533959582168973266237538345421138101641507242015),(707,15906668715),(717,1121493071084306448),(718,1441255788969852960),(719,14351864145614343323654),(720,710652844971044110869247524896),(721,14647012050793696149510),(722,14315123789751604543522),(723,14942159955973048975366),(724,15089733908562725388294),(725,15089887040847405711394),(726,3449143),(727,3481903),(728,3514655),(729,3547451),(730,1139536062601117835),(732,34564025155051493782075139429155201046),(733,15704178735),(734,564557181985426453446840754311),(735,127005405601927),(736,3481873),(739,3350805),(741,3449113),(742,3514649),(743,3547417),(745,188022327369750),(746,3416349),(747,15839355056),(748,3383583),(752,136351656443961),(753,102032733133924486351154668197648290989541362646835216955222515729),(754,259998239548003133278107533346),(755,14647165183078376472610),(756,14794739135668052885538),(757,23112637534524342613922756106083364027620970061856),(758,34760233285634986286137366),(759,37782510927659966457446429),(760,626472922410575466332849143897),(762,96768768655505),(763,1094503917571219669),(764,2711851),(765,9335147005214604083374),(766,125355869569179),(767,3547439),(768,3186995),(769,1551071085187279911221738528688203433796745994796093669407),(770,71334113280340985171607584),(771,139103993036893),(772,5050894460773731803735194545209366),(773,1044962120432017583),(775,3547447),(776,3383611),(777,3416379),(779,12987070831177367224400),(781,14020088512500852293692),(782,6715317452202982998039),(784,80273610948675),(789,3547457),(790,1010189298781429888547734175761),(791,2028466291749516060052333485178886),(792,139104127139936),(793,14647165200672710262850),(794,794833976715825522382461141024),(795,14942313105852063088706),(796,15052993570294320398402),(797,3318097),(798,1026923530787463307),(800,71783342245759839090456752598058008593),(801,9664208929),(802,9298280528216434114662),(804,139104931725359),(805,103366643761299),(806,9298253490675684442266),(808,129756332269741),(810,284755528881373903497283764246),(812,3514711),(814,337586029777403456761400835348676026294287),(815,11437373169657520209951),(816,2842911),(818,3514715),(821,80273610948638),(825,15839133801),(826,1035908187906162790),(828,1089951383434608754),(829,626472620216036571570226184288),(830,1139547611365933265),(831,3481959),(832,139104126238767),(833,139104126099486),(835,344406965083643878845541934146982460973088),(836,34760011924706101771681818),(837,269902968788123804504984715298),(839,1116972981198831736),(840,1053922586415644778),(841,139103993200816),(842,34760011924705551143452694),(843,2821381853644022935228821447596233872296378399),(844,3416435),(845,3449203),(851,15302287532),(854,101167352135815),(855,11806208973589243494429),(858,121509995192496),(859,1135009922381217946),(861,3416445),(862,27808651527870649867649038),(863,1697892797673570336),(866,4612122915974116933661),(871,344406965083700834967349347232867208658975),(872,299610809315886946104511815709),(890,684627416971264024),(891,63169953139549035506647062),(900,11543969816),(908,12618090910408166268950),(909,12618090910408166268998),(925,8276094665860160089353457924046865),(926,138553901154351),(941,309521584070535900715876286496),(942,116560246309013),(944,67132504457823135167063773071087501341),(946,12483657786),(948,80273610948672),(950,1896081970556502072),(952,1409110),(954,80273610948698),(956,80273610948704),(957,86441553801710807428620317),(958,7822338331537795268742),(960,76473708711639127818870984),(962,125356339503249),(964,1292583126337929242),(966,2454411749008239845541545320333334),(968,16912842876),(969,136904701427878),(970,8965964399367460831366),(974,284753715345052483775252078606),(975,1139541010403442861),(976,27808651550416138681237526),(977,27808651491857247890653210),(978,100065759379479),(979,16926990841650492131713038),(981,1139547061072363626),(982,96768768655495),(1072,125359158403281),(1073,2629919),(1074,1445673074652561430),(1075,129207784300574),(1076,1292568831210160160),(1077,10551947470165694996502),(1078,86447346525242053827764246),(1079,19647110820264355939139598),(1080,102816283074587),(1081,3449209),(1082,3088705),(1083,1445722008624889912),(1084,36574286156377732283760672),(1085,837722313356206107),(1086,1094503917638443206),(1087,10551947455322220896270),(1088,1139547061072363567),(1089,36574286124865180886564896),(1090,12986944725439260139551),(1091,2892063),(1092,3088695),(1093,8560316192426536075464),(1094,1139541007517171728),(1095,6457108103609828458526),(1096,2028448957264014187371642338213922),(1097,9335174031210683621558),(1098,100615380738099),(1099,125358554357905),(1100,71331973458028434863620128),(1101,309521584070549424160954171448),(1102,3547423),(1103,8458542304514273450104985848602655),(1104,1058448728514674830),(1105,1094477526070378553),(1106,828762948495417479),(1107,136904701657286),(1108,2482463),(1109,86441553801713007995387935),(1110,708131022280062442320593084447),(1111,129758144192651),(1112,828762948696744083),(1113,101167352135703),(1114,10551947470165694996494),(1115,86441775180659589822799886),(1116,2821381857965657002226597263267650052630781984),(1117,1094477525801844870),(1118,9187505485983314714769),(1119,11437526296992653131814),(1120,11806479192865622130736),(1121,15200554014284406333471),(1122,10551974489564368805902),(1123,139104596893867),(1124,37781330205425513064038426),(1125,1062978718233125037),(1126,139103993397456),(1127,1044962122311065775),(1128,9187496418302530863150),(1129,139103993348298),(1130,19647258394216945615552526),(1131,1715924790516842528),(1132,1139513522008596634),(1133,80273610948694),(1134,10201538649),(1135,3514721),(1136,2892097),(1137,1445708812874547232),(1138,1292586425543950368),(1139,616563959642325039907743432736),(1140,626468993438280442822187745312),(1141,3383643),(1142,571996609764109550677930729494),(1143,129206173704365),(1144,2580767),(1145,41875712367844795212847358706232713247),(1146,707150362641645626),(1147,37783211917454912755327005),(1148,9187505485984589807789),(1149,1134987379708313724),(1150,139104932446294),(1151,29319845722916825407553568),(1152,3383607),(1153,254561619508853917268165880032996651958288),(1154,2629943),(1155,1445686270402805782),(1156,9187505485982442299537),(1157,2810167),(1158,1292563883072208918),(1159,16980418780),(1160,3449175),(1161,2810143),(1162,26599578080260235488083990),(1163,3383639),(1164,3088727),(1165,26218462391824194116772591911749268162369934278673),(1166,136351656362041),(1167,1040432131183337622),(1168,136351656386614),(1169,2892119),(1170,14315123807345938333762),(1171,16980418748),(1172,32039338462675541940060166),(1173,56826413437437686706446470),(1174,1139547611231617208),(1175,133606032556210),(1176,103366643826827),(1177,1139513521740152928),(1179,52174511276858908223245567086349860904),(1180,1139547611231699122),(1181,1094504467595583658),(1182,3416411),(1183,2842967),(1184,4464548965583463874585),(1185,1135044010932404326),(1186,338951813388942585613969875524962543206431),(1187,1139547611231748312),(1188,136904834859094),(1189,1040432130981970062),(1190,1035891143059628115),(1191,1089997560506671187),(1192,1134992872366907451),(1193,8486340029205837258813),(1194,8929061886975671803965),(1195,29319808829438021958082586),(1196,68725987057728),(1197,85768349671451),(1198,139097952083998),(1199,5132063702994832951020655477121056),(1200,1117022465396867248),(1201,16711983288),(1202,842274297670213779),(1203,67132504457823135167041255073621753888),(1204,1121531013229125840),(1205,15704899680),(1206,16912711773),(1207,129206173802669),(1208,11806208971939372072977),(1209,3039547),(1210,3383667),(1211,9335174018565091754189),(1212,1715907196183052320),(1213,37783211921949166198521888),(1214,1135035764528513196),(1215,37783396497499936803749944),(1216,133602609561683),(1217,828762948562706598),(1218,2535541388330389455694742132350993),(1219,19647258443769736931311642),(1220,2028448957264014187361744988487686),(1221,2028404384168011861222355525255174),(1222,13872496542762679066649),(1223,1135043453391888414),(1224,102816283836477),(1225,138551150125212),(1226,1117021357562339383),(1227,98416425255046),(1228,8633913992245169733770),(1229,2810148456633860193134037408248683272341807121),(1230,73450951463264431512109230),(1231,123617277192009961460531234),(1232,6863008486290155315225),(1233,15302557905),(1234,11585073224686030372890),(1236,129207784136843),(1237,68725919686685),(1238,96718529974000387191210001),(1239,139103993348266),(1240,1058448728581857422),(1241,849303339624973870246088081440),(1242,139104597401820),(1243,66524279136286),(1247,103915594293390),(1248,11585073225236054728730),(1249,129757875929289),(1250,139104060145757),(1251,6862977020473640075402),(1252,1026923531391590571),(1253,1693481561116835896),(1254,1396207697464320022),(1257,1026942225639629000),(1258,1040432681274695830),(1259,138554908754137),(1260,76171514204269013838266580),(1261,13872496542762007986201),(1262,113643639274792352479641625),(1263,1094477526070509718),(1264,1094477526070542490),(1265,125356607897750),(1266,1400655221998616608),(1267,6715398548333900587023),(1268,13872514559911175979096),(1269,1292586425544015904),(1271,10551929440923711389721),(1272,11585118260681431556122),(1273,1094498968359362743),(1274,11806461178467179749408),(1275,309504657042854804172140847118),(1276,1099011915513651410),(1277,1292566082363932698),(1278,139104597278893),(1280,11806479192865420607517),(1281,1121529913381945557),(1282,136904701509808),(1283,29319698144468883111936022),(1284,41874373652053834883035719709359464480),(1285,931027631282565655659077173273),(1287,766338322517847296614438874161603742754959523008118775825),(1288,29319698112917294823981078),(1289,10551803340134145040406),(1290,134156727894228),(1291,12765709902292852490266),(1292,29319845736440270149648410),(1293,9298280542513307263160),(1294,73450914358082912149282950),(1296,106394622530856391981580320),(1297,57128644878783260614418486),(1298,309514329630174497402702397472),(1299,1396214294534086678),(1300,16926990841650492131721238),(1301,1121526065292247087),(1303,26599578134303431016497166),(1304,26599578080272879938953242),(1305,8966176068551893532811),(1306,1058448728716075162),(1307,6715317470896962609180),(1308,1121530463540412625),(1309,11812593836),(1312,71334297747781722267123744),(1313,1950088878576943126),(1314,2535600811265664009475069671899153),(1315,1585386372356341792),(1316,1035929081647349934),(1317,10588994101595125514272),(1318,1562802403186180128),(1320,10551929453568162258970),(1321,2515308503280075497729613917339700),(1322,1855536378965327952),(1323,127008761045127),(1324,136905574113496),(1325,1139547611231781084),(1326,1855536378965262368),(1327,1135043453593067613),(1328,1711502556964552764),(1329,12765561280205473407007),(1330,134156726722611),(1331,164713282278481511039913544070692832624646),(1332,18943527341844850648433164718503567378),(1333,75264598447103409489559705),(1334,299607786041963098112555999249),(1335,1950162546862784544),(1336,1292583676697788442),(1337,125356339503279),(1338,5050629505638932899962874677690398),(1339,940939013525403965817992208413),(1340,1292568831210225696),(1341,1139544860908806301),(1342,12618009843415447429145),(1343,792729753094414482),(1344,8357145076113027251948350610014240),(1345,1094503917571096746),(1346,13318999627365622546498),(1347,12617969311018800898073),(1348,269902968788159846498022473772),(1349,269902968788159846498022473789),(1350,13651113095330674655303),(1351,15772434637),(1352,86748101947868244244430873),(1354,10552235715936553009183),(1355,129208186962093),(1356,7708108006276379231926934898696224),(1359,96218408689806),(1361,14020088509750865256508),(1362,29319845722916825340444701),(1363,94907170881870340119027738),(1365,1139536064882999453),(1367,2329656649018875959785029625128348714232357102406219431968),(1368,1558357077675171922),(1370,96218677125262),(1371,11806461196059701379097),(1373,941301804506161199),(1374,1558361479949549659),(1375,8194403001458791881268203455152162),(1376,11806479223652350337056),(1377,1441249191900151840),(1378,1094504467595583690),(1379,931043344219167655751412547668),(1380,76170960756886063776391339),(1381,846853145309220565352855535686),(1382,129757942882477),(1385,29319845722916825407619104),(1387,15839592529),(1388,29319845686869884500394006),(1389,139103993274569),(1390,846779546028187787),(1391,1058449279075721355),(1392,9187519004480590168217),(1393,117269494144196338226946082),(1394,1058449279075852442),(1395,702630267856855070),(1397,5030639277088778253009957982191736),(1398,1044962122311057582),(1399,139104597278925),(1400,8929061901822569136274),(1401,136905573728345),(1402,121509726724252),(1404,122407096840658888262115334),(1405,1121521666105114777),(1406,11806479192865622130720),(1407,11806479192865622065184),(1408,9335169527061300076717),(1409,8929070911221921112234),(1410,1089974476467519658),(1411,3579060207452397232153),(1412,842273746773524627),(1413,1139540462862180509),(1414,1139539913106366621),(1415,139103993200745),(1416,97318457401488),(1417,11806208973588706598929),(1418,1860098252708995154),(1419,616563959642325039907743424544),(1420,1445708812606111776),(1421,29319808829428677921341469),(1422,10551785325185745502233),(1423,1121530462130856089),(1424,1094478076094898330),(1425,122105197422654854925770786),(1426,139104597016749),(1427,8966153550553824026798),(1428,941305103041044527),(1429,9335151509363786195153),(1430,13651113095329869389874),(1431,623997042332009197836531081340),(1432,133605831155925),(1433,1121524411998199942),(1435,111829918476942290041921591),(1436,2329656651395778749365406550006301441376052151490982445082),(1437,129206576324753),(1438,75264192600716640590872729),(1439,8296213655892576140887563882962958),(1441,8670911078028834889870),(1442,93696068076206599713513494),(1443,10551929453568162258958),(1444,5111617867775685782271660938100768),(1446,76170997515266222508556444),(1448,96218878656654),(1449,214019743157674430025922052971258104918595119113035782),(1450,15369437304),(1451,1139539913643598028),(1452,11437499272096421175334),(1453,16644776141),(1454,1425511),(1455,264157379021342216462800895761574168494240968395186182),(1456,32039522930116279035576326),(1457,96718677547955175890878481),(1458,136904701657254),(1460,136905037054153),(1462,12617969311018801094687),(1463,129207784284330),(1464,129207784399021),(1465,26296202859679909463449614),(1466,133052450881650),(1467,125356138160300),(1469,846779546095444138),(1470,846779546095444141),(1472,1409054),(1473,127008760971335),(1474,1139547061408858300),(1475,1409088),(1476,102816082649152),(1477,1425515),(1478,824256600088977543),(1479,1135043461848514738),(1480,36574286124867380446691360),(1481,102816283992218),(1482,8523143442064859005063),(1483,1094503917571063974),(1484,1094503917638443174),(1485,9335142475223409205418),(1486,1139547060603052205),(1487,1139539913509134509),(1488,1139539913509036205),(1489,842269349196808334),(1490,138548934877277),(1491,837755298839748666),(1492,9297978721614351261750),(1494,1139547611231781052),(1495,1058470170803527855),(1496,1825580289944514897476308764278790),(1497,103916399468574),(1499,37782510927672060481372190),(1501,11879702558),(1502,136905037242544),(1503,9335079436924461883563),(1504,100616521998366),(1505,129207784300717),(1506,1053968766440915078),(1507,770036487831918451533405421600),(1508,80274080784414),(1509,70729023428980979902275750),(1510,11879456798),(1511,134705611301043),(1512,15704317982),(1513,139104597401788),(1514,15703859230),(1516,68725987057694),(1517,2329486767356351424437063343924869841002446768916767563810),(1518,139100033490974),(1519,136349643120727),(1520,16712040649),(1521,16644243545),(1522,1053925882802675799),(1523,1089954680358510679),(1524,1089973376754573478),(1526,129208119345182),(1529,8744810635517526139046),(1530,8929260061856313491623),(1531,1876144),(1532,74962108706231131907154087),(1533,1040432130981437511),(1534,134156727894237),(1535,23021416334928125171809851287303687135701028577312),(1536,8412503522113875951750),(1538,16644407416),(1539,1540364119910842390),(1540,1134973634403524694),(1541,1135040155125456982),(1542,1058449279075877039),(1543,85772310077578),(1544,6567734527056520831059),(1545,846779546229465235),(1546,9298276039463032807607),(1547,139102986404013),(1548,1139547061408465069),(1550,1135043461781430389),(1551,1859756),(1552,1026915284248772742),(1553,9150404784419448447030),(1556,103367400738063698075312153),(1557,123615100178952994481725446),(1558,1099011912292032595),(1559,26218462312868881366726105121343485133128858877984),(1563,1026923530787463322),(1565,1094478076094898346),(1566,896317493198766215),(1567,1094477526137757831),(1568,1026921882392559766),(1569,8412544060559849603207),(1570,842269899086995622),(1573,103367622207080622914215958),(1575,101167351849095),(1577,842270998598623371),(1578,824254950485901447),(1579,1026921882392559782),(1580,1067456478330593434),(1581,1040432681274720431),(1582,15237528568874922598422),(1584,127001244287006),(1585,9298280544163245916344),(1586,11437499272096421175318),(1587,1121523315976356014),(1588,125355869692042),(1589,15705358383),(1590,85765866643483),(1591,10552240204141474078734),(1592,1139547611231748280),(1593,100065758928919),(1594,125355869569117),(1595,1409120),(1596,85768014356507),(1597,6862891406993494630427),(1598,102264782405655),(1599,15436447846),(1600,133056209191026),(1601,15570698385),(1602,1441231052038701103),(1603,11437373169657520111647),(1604,130304678666394),(1605,8966176069101918019757),(1606,11806208974138932191257),(1607,710595718614070529746301829142),(1608,623985859804967667872587481233),(1609,15435825199),(1610,75264303281182182427197593),(1611,19647110815760756311769105),(1613,13154908695904689285198517600047065258824632057873),(1614,16711983320),(1615,9298217461876853522571),(1616,1099011913835569335),(1617,1067480117562171565),(1618,8744693534779314937998),(1619,11677818966),(1621,2810148456801271268853154027532434338948046874),(1622,86441553675605619815735313),(1624,136354877866031),(1625,8744598960837414461610),(1626,123315045737123898500644930),(1627,1040432681274515591),(1628,837770698042949747),(1629,68725987057750),(1630,6899789433930282745942),(1632,846779546229514387),(1633,139100906020950),(1634,65288783485255803557019783),(1635,96768768688267),(1636,15435743279),(1637,9335079425377979179165),(1638,15705358422),(1639,8633913992245169700999),(1640,788210208736329814),(1641,828762948562706567),(1643,20771337617174625256993328191460687903),(1645,136355146301543),(1646,1040455770549117094),(1647,136905574113464),(1648,10551758312384275669018),(1650,11879702614),(1651,15772262570),(1652,15906725974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2074842 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c409f84411311 0x1764439854302ee 0x118407b80f10b2a 0x188c313845f08c6) (w 0x26b408d8c97064e 0x5f436d81a500fe 0x202c3b7880d0fee 0x1a4a078c7470fc6)) (q (w 0x144440983d70802 0x1ed448e80f1126b 0x20243a388f3102e 0x2fc17980051016) (w 0x165c13f831e81e3 0x204440984f90abe 0x69419385130a22 0x202c404874711e6))) (q (q (w 0x3c405f82f3000a 0x20243a388f3126a 0x2fc17980051016 0x3c61158b02800b) (w 0x13ba179c8431901 0x2b9218fcc1f08e6 0xc9462c48f3864a 0x26e61928c16934f)) (q (w 0xad24ddc42b0b01 0x2c00789bd8366 0x258c0808c42939f 0x269c5c249d185b2) (w 0x249c17e86a704fe 0xd5423e890e934f 0xc944d3435386a6 0x1bb423286dc93db)))) (q (q (q (w 0x283618d85a093ff 0x1d6250fc41d0eb9 0xb1c08d4a2d97b2 0x11ca51ec4650237) (w 0xf6423e4a3f8406 0x9b42ae83d98a46 0xc944dc8b250a0e 0x11c42368638949f)) (q (w 0x26e420c83d888db 0xf661368b250a0e 0x11c613f8491171d 0x1b8436a8cd70dd9) (w 0x1fc11e82450db2 0x3ec03b4a938a22 0x1b744148a9b8616 0x2e6254ec7cf0f6e))) (q (q (w 0x2a863eb87d90992 0xdfc4298a8310b1 0xbac22d81f30616 0x176c309893d05de) (w 0x7745508141116a 0x144c13882850012 0x1f620eec0bf0a22 0x31aa142c7d7054a)) (q (w 0x23e411888ef05ce 0xf741e3853f0ab2 0x116c22c848706fe 0x176c2ec893d0cda) (w 0x7741428141116a 0x77605f85110a26 0x176c49e898108b1 0xa143538141116a))))) (q (q (q (q (w 0xa1605f85110a26 0x7761c08c9d03ba 0x119442982a510b1 0x14442898a9d03ba) (w 0x26120eec0bf1526 0x1f0c42e81411936 0x260654e87db0dd2 0x132464b82bd0b01)) (q (w 0x1ebc3eb86d501f6 0x50453888b49543 0x2aa628983811542 0x1dc34c830707f5) (w 0x3ec13985db192e 0x1f7c3c787c7116a 0x2aa44ff84651092 0x2a4c0ee898107c6))) (q (q (w 0x14442898a9d0ad2 0x2a6c3e841dd817e 0xfee41b87b90dbe 0x1405f817d03ba) (w 0xf1c15f809e9303 0x2d1c13082e7192e 0x8f41b1882101f6 0x20743b987f90dba)) (q (w 0x269254dc5130f6e 0x224c2ed86e90c26 0x1b94373886b0282 0x1fc12280fb0daa) (w 0x2696288851313ce 0x10ac3ed89110e31 0x2d1c55088930bba 0x1ebc3eb87d901f6)))) (q (q (q (w 0x31ac47786929543 0x29641e3837f050a 0xe04243845b193a 0xa162ab80bf134a) (w 0x14146358afb14b1 0x117c4878a5b136a 0xa1605f8557050a 0xafc46683c7013d)) (q (w 0x215413089710992 0x1e1c4018841109e 0x176431186e90f86 0xab412182ee955b) (w 0x14e2121c0fb04e6 0x117c12187c1161a 0xa1455683e31552 0x184c49e85ad0cda))) (q (q (w 0x22d42ed85dd0bb2 0x2a6c4d28aa10282 0x18c05f85130a22 0xb9c5f082a2850b) (w 0x144c3188303105e 0x1ee436f80fb00ee 0x2fc0be8285105a 0x140318981034a)) (q (w 0x28b41858a749303 0x6545c04aa98eb2 0x144c341875105ce 0x1d04554caa9032b) (w 0x2fc0be89810e96 0x2c5c4104981800a 0x2fc28987cf1052 0x2ae618d88e69567)))))) (q (q (q (q (q (w 0x2b3e3ef871f0fae 0x188c176823b0669 0x2b462ed85d90c26 0x1ecc3e3824519ad) (w 0x2b4452881770f76 0x2acc56789510282 0x2b5605f85130a22 0x1ee4394831b0145)) (q (w 0x2fc4b68ad5106e 0x13e417340a380c6 0x1f64572c3d715ab 0xf5c1734ae98fae) (w 0x2bde28983631042 0x90c398889312a9 0x184c2d6830912a6 0x22ac2ed85dd15a2))) (q (q (w 0x2c0e0a085110a26 0x2cd63df8ae50f81 0x14445748af71606 0x18c05180bf0a26) (w 0x29d40ca875895d3 0x1c543a0830908ce 0x684574874b0e92 0x1405f817d1302)) (q (w 0x3ec18180769303 0x27044b98b369683 0x2d2e4318a0092e7 0x1b543ef84351489) (w 0x217a5a7c7af0fba 0x2b4418586ed135a 0x21ac0a085d90c46 0x2eda5b3c0fb153a)))) (q (q (q (w 0x2dae3ab8759086a 0x1b4c3e389211309 0x2d3c5b58a9d16ce 0xfec3a54a9d80c6) (w 0x325a1fdc063153a 0x29b436a4a9d858e 0x29b63d787410fba 0x2a764138a9d0db9)) (q (w 0x216c4ce82710c05 0x211c440885110ae 0x732301c5110a26 0xc0c1218603058e) (w 0x176c309814115a2 0x176431185dd0b5a 0x73607d8a9d1156 0x1224301c3c71481))) (q (q (w 0x26b4314868311be 0x1d5c3658435058e 0xf2c44841cd839a 0xc1c169846308c2) (w 0x25c42428885060a 0x1764311866d066a 0x1f144908261195a 0x1ecc3db873f0da6)) (q (w 0x7360e687bb0ebe 0x7343a583831035 0x5f40d283fb14da 0x140318981017e) (w 0x1f74368871e8707 0x1a5c138807c933b 0x5044558ad112a2 0x1f605f8155133a))))) (q (q (q (q (w 0x256c4558309191d 0x17843e887291036 0x1f605f80fb00fa 0xc2434bcad119c1) (w 0x1c743db81411636 0x1f43dc87af1242 0x2b4a03ec063017e 0x119c4cec435058e)) (q (w 0x1cfc3a087490612 0x1f438a87570e96 0xe0c0d0807d80c6 0xe0e002817d1302) (w 0x1fbc4c0c2a50fe1 0x144c28882430fda 0x176c2ee86130b5a 0x1f943a181411156))) (q (q (w 0x1fc25a7c17d0f62 0x1fb43f7869300d2 0x144434083c70486 0x284430985ad0a26) (w 0x1fd407d85db0bba 0x29143a181411156 0x10d43e480bf0fca 0x2fc0be8b4f0fe6)) (q (w 0x18c36b87c90f62 0x1a600283830fce 0x1fb43f78a6b0fe1 0x144c28882430856) (w 0x16b42ed8613097e 0x1f940998a510bba 0x1f92522c7430f62 0x29143f98435097e)))) (q (q (q (w 0x6843a187b10e42 0xe0c3f387c900d2 0x1403180bf02fa 0x9240f98b6e80d3) (w 0x72429a87650bfe 0xae415b85650cee 0x10ac08c8447090a 0x1f642648cdf0b02)) (q (w 0x5f428985110fae 0x1f3c3ef846505b2 0x23321c1c74100fe 0x1f642648cdf0cfa) (w 0x258c28985110fae 0x98416c8383148b 0x1403480bf0daa 0x2b3e2898ace8707))) (q (q (w 0x5f43e78ba7148a 0x2fc1c181a105b2 0x20821c1c069000a 0x22d25a7c5130992) (w 0xc2c5a7814115a2 0x2bea5b3c5131286 0x14444118b79951e 0x2e665bc885896ff)) (q (w 0x12145cc89f713fd 0x50445a85d90cda 0x1594138853516fe 0x10ac08c8447056e) (w 0x2a4c5b385810afa 0x144416c896302fa 0x19f428f4535817e 0x22342b2ccdf0992))))))) (q (q (q (q (q (q (w 0x213a2bec9630dca 0x9241718b2d0992 0x176c2ef86990b5e 0x2fa445a85370392) (w 0x15fc4968b4f0a86 0xb8e28982d90b02 0x2ef41da88ef04dd 0x20844118b4f0a3e)) (q (w 0x19f6288851306c6 0xf1c22f897715f5 0x17643368885090a 0xb8c215867d116a) (w 0x14d42be826100fe 0x2fc0be85130a22 0x1552171c2d912c6 0xb8c031453592c6))) (q (q (w 0xb8e1c18069000a 0x1a5a2aacad102ed 0x254455985370282 0x1cc233ec0bf12da) (w 0xc244a989f795ca 0x2acc34b85369567 0x144433e8af70282 0x68434bc0bf0a26)) (q (w 0xb64002817d05c6 0x2aa2171c38300d2 0x31843a84ab382fa 0xe0c1718ab295cb) (w 0x281464942e3817e 0xc2c29b825b1652 0x206c16c817d106e 0x18c42b2882e8707)))) (q (q (q (w 0x2fc1c185658a26 0x1f4403482d912c6 0xb8c3a5800505c6 0x10d41308a0e85c7) (w 0x21fc12086c48707 0xe0c36a81a10e3e 0x11942428677113a 0x1f4c3e5876302fa)) (q (w 0x2c343b246d5886a 0x1f6c1a3845f174e 0x1b543ef8a0f8bf6 0x144c28887d70fb2) (w 0x1f2c3b180bf02fa 0x18c3ee84350f9e 0x224236ac2e3000a 0x25c424282d308c2))) (q (q (w 0x188c33683cb0792 0x10d445a85d9013e 0x1e3c42f88290dda 0xc1418388071092) (w 0x335c36e4ab38616 0x8ec36c86e10dda 0x1cea370c51104c2 0x1fe44148139086a)) (q (w 0x209c36e881d0ee6 0x176446f88b702ee 0xcd407c86230c52 0x2a4c3708ab311aa) (w 0x23ac35d8a768dc3 0x217c0de87350c22 0x18944028845104e 0x23fc19a84350c46))))) (q (q (q (q (w 0x2b420dec951174a 0x6f41208c6f18da 0x5f437081a112a2 0x2e14194831e8e77) (w 0x208c549c5fb14ef 0x144c40f83631042 0x2a4c3724ab38a22 0x2ca6371888d0dce)) (q (w 0x22044288a9310ad 0x2a4e2888513108e 0x20043c1883d1121 0x11841e5859709f2) (w 0x1214442845f08c6 0x25c4549843505a6 0x32b42ec86230cda 0xc0c18283071652))) (q (q (w 0x2fc28885130a6e 0x29041e388848a6f 0x32b4375888d086a 0x188c31485d911be) (w 0x144429b82bd066e 0xf1c4614537817e 0x22d421a85230bb2 0x98412086eb111a)) (q (w 0x694559853704b6 0x1b5439d806902fa 0x2fc288806305c6 0x9b463a4891800a) (w 0x10d41eb8aa50a46 0xd4c413872706c6 0x2a4e21a8b1a9187 0x25542cb845f068d)))) (q (q (q (w 0x1cc42fd843509f2 0x254c39187170e6a 0xbb24a9c3030612 0x22dc4aac611048a) (w 0x254c19a8ad10c46 0x144c4618141154b 0x148a461c0bf0a22 0x2aee12d83631576)) (q (w 0x2aec0a0895315a1 0x684461824118de 0x5f428985111122 0x18c17186d50e76) (w 0x232236ac005017e 0x2b4445a8241048a 0x69239dc30b0282 0x31da448c82d14ee))) (q (q (w 0x22441eb852304da 0x144c41785fb0c62 0x20dc00280bf12d6 0x1b543e8881b0e76) (w 0xb8c00280bf02fa 0x127c24d856c8dab 0x119c53b8714893f 0x1d4c1ae8755068e)) (q (w 0x144c28886830ea2 0x1d3c3a287390e92 0x2dac2b6c757086a 0x1403180bf02fa) (w 0x1b72171c6d505c6 0x224637586c91526 0xb8e36a82e30e95 0x1ab408c8b330b01)))))) (q (q (q (q (q (w 0x46616c82b7056a 0xbbc57d81f319cd 0x46426482710b02 0xb643f585130fda) (w 0x184c0a085110fde 0x5f43f28cad0bb6 0x743fa46d58dae 0xf5c2648271119a)) (q (w 0x14443f687ef0232 0x1b540d087210a26 0x1f843b387e902fa 0x1f243f38069017e) (w 0xc7a00ec00505c6 0x144422f87ef161a 0x1fd43368681090a 0x69465689850bb2))) (q (q (w 0x1f9c3f5817d0dae 0x9144f887f480d3 0x16cc3f888b50bf6 0xf8c3f687ef113a) (w 0x286428985110cee 0x6843908467090a 0x5f43f2814100d2 0x1fcc21a87c9017e)) (q (w 0x1f9c0028063003a 0x16171874305c6 0x19b466f8543155d 0xc5415e86bb0c46) (w 0x21bc2ed85d90632 0x3ec5a3882900ee 0x1fe40c787b71536 0x9842898821047a)))) (q (q (q (w 0x325200ec0bf0dba 0x19dc2158885078e 0x7416c83ff0b02 0x1b745a788211046) (w 0x63c404881f047a 0x7605f85110a26 0x15f466f8b390dd9 0x321c19a82bd0526)) (q (w 0x1aec2d686230cda 0x176c2ee85d9127a 0x1b9436c818f14a2 0xcd4138899080d3) (w 0x17642d68623055a 0xa9414441198bba 0xbfc10183ad01be 0x239a0d2cadf05fa))) (q (q (w 0xc0c19386ed13fe 0x1a4096823d834a 0x91c36d86e50dce 0x63c4f3807f0482) (w 0x1a605f85110a26 0x1912171c465185d 0x15a424283811936 0x63c0bb85d90cda)) (q (w 0xd6443e885c875b 0x16042158a310e32 0x1194429894310b2 0x177448880fb075a) (w 0x291a322c18f02ee 0x252440c858108ca 0x5dc2ec866d0c8a 0x13e40f74645831e))))) (q (q (q (q (w 0x116422f89b90b2e 0x192429a8aad07c6 0x24f428885130c8a 0x188c4b882bd0bb6) (w 0x63c05f81770bb2 0x1efc01a81648c8b 0x144c4b882bd0c8a 0x5dc2ec8623017e)) (q (w 0x1822322c303031e 0x7241f187190856 0x12f426086e90916 0x524009835f054a) (w 0x3ec2648adf034a 0x1b6c37286e70da6 0x144428983030c8a 0x1774488801d017e))) (q (q (w 0x4e0c7806902ee 0x15f415f82e30dd9 0x1b6c36c86cd0da6 0xccc130825f057a) (w 0x17643118013066a 0x1444289818f02ee 0x4e034801d017e 0x27c04d83cb0081)) (q (w 0x16dc19081bf0442 0x2be42cf82e30c3e 0x17040d581cb0ba6 0x17742ef81191222) (w 0x4b417080fb168e 0x994130813b027e 0x63c4b88293057a 0x10432483ec8083)))) (q (q (q (w 0x144c0c78971057a 0x4b418182fd017e 0x26e10187708083 0x188c2ec8b471026) (w 0x42c18182ff0082 0x4b405f8511031e 0x20441f488188083 0x10446a80fb0c92)) (q (w 0x2fc1308513031e 0x307c19182fe8083 0xd42648b3d07ce 0x69605f85130f7e) (w 0x104372823d0dcd 0x1a4009812d034a 0x14442898151031e 0x240a009c01d017e))) (q (q (w 0x132437685810856 0x10636d86e50afa 0x30fc1f989310371 0xb7417e406984fe) (w 0xb642898b2f10a6 0x176431183350606 0x9840c7807f02ee 0x271422c41a5817e)) (q (w 0x6fe426894f09f2 0x117c29289b904dd 0x10ac4428485078e 0x6940df84c90b02) (w 0x199c28885131236 0xcd418183ff0cee 0x1fc0bb85d90c46 0x2fc16c8261031e)))))))) (q (q (q (q (q (q (q (w 0x6fe50d8580834b 0x1a40d286491292 0x176431183350606 0x74289818f02ee) (w 0x1fc13082d912ca 0x2b7c33a41a5817e 0xb742de81cb909a 0x2fc288851305fa)) (q (w 0x88616c896312ca 0xc8c46a80e71881 0x215211ec18f0606 0x1922171c67915be) (w 0x337c2a182e3165a 0x88413885bd0396 0x4b411e806905fa 0x1fc1ff869f034a))) (q (q (w 0x25944b1804104c2 0x144400e801305b2 0x63c05f80050a26 0x202407d87b68027) (w 0x63c3db8a9d034b 0x10d464d89208397 0x8f60c78465090a 0xb8e42f84351691)) (q (w 0x63c0bb88870479 0x20144228262847b 0x10d44908433085a 0x19b412484850356) (w 0x63c2ef85d90b5e 0x6ae232807f04c2 0x1d7c3d983830f89 0x7cc0d58b470f76)))) (q (q (q (w 0x63c11e812d05fe 0x12120d5c07f0396 0x8f649087c10c0e 0x21415082190491) (w 0x99429788450f16 0xcd4149823d135a 0x16bc311866d12e2 0x54417085df0bb2)) (q (w 0xb8c03f81cb0a22 0x98e0c782610356 0x17cc16981d30491 0x2be447485ff03e6) (w 0x3e427c867705fe 0x1f143e0823d025a 0x5e43af87b31242 0xb8c1318b4702ee))) (q (q (w 0x1444289818f0356 0x6ae03f82610396 0x20640e9c4f90b2d 0x204c08d845f08ca) (w 0x20343b787b5102e 0x14440c781ab0fee 0x119451041ab8396 0x206211ec2e301f6)) (q (w 0x1dbc3da8817147a 0x237c11e87f7101a 0xc9c03b83350c52 0x63c13081ab0606) (w 0x22342cb41ab8396 0x6c422f89ff064e 0x1bac07d8435058e 0x63c0d586db0da6))))) (q (q (q (q (w 0x39c4f141ab8a22 0xaf45208c9709fa 0x10d4442828d078e 0x1444413881f1046) (w 0x2fc03f83ff0cee 0x1084558423d831e 0xaf41378c9711de 0x190442388570bc6)) (q (w 0x119424284350866 0x1fc1ff86770cce 0x2b5a131c18f017e 0x1e4444284c509fa) (w 0x216415e84350ae6 0x8f413182f510be 0xffc35986770a22 0x8f60c780bf00fe))) (q (q (w 0x98e1d483631389 0x2aac132c9a31385 0x164c2cb8b850ab6 0xc9c49387ab10a2) (w 0x10d42f58376851b 0x8f41938263051a 0xffc33b85110a26 0x8f60c780bf00fe)) (q (w 0x1244645801107e5 0x266c193855f04fe 0x202440888171026 0x144c0c7823d101e) (w 0x2fc00981ab0a22 0xd1c23886e8847b 0x1b3436c86dd13fe 0x1bac21a86e70dca)))) (q (q (q (w 0x259403486e88543 0x23a422f82bd068e 0xa84193888d0b2e 0x1b6436686eb086a) (w 0x6ac11e86db0dba 0x63c05f85130a22 0x4b409740138026 0x16044a18945075a)) (q (w 0x4be0c78ba50702 0x1c743e381350a65 0x4bc15e8c9701f6 0x4be289807f031e) (w 0x2401580e50249 0x1574063837d008e 0x1cc2015c5810afe 0xe0425f845f03a6))) (q (q (w 0x21fa063c42b006a 0x3ec311871d0bb2 0x1fc0c78c9712e2 0xd45a080c681cb) (w 0x4bc07282bd0056 0x63c0028511003a 0x31e00980bf00fe 0x1b9c1f18a6b0dd1)) (q (w 0x144c28884590dca 0x12fc2ed842b127a 0x1b24014813508ce 0x2fc06386dd0da6) (w 0x2062063c013031e 0x188c19a831b11fa 0x98403f887f0bb2 0x31c36d88090e4a)))))) (q (q (q (q (q (w 0x31e009818f017e 0x13e38e8467009d 0x27c25f85ab0c59 0x21143c58735062e) (w 0xb0c15f8077100a 0x39407d8029058e 0xa603f8261031e 0x205c39284670235)) (q (w 0xa43fb880d0ede 0x1b44364409f831e 0x27c36d811b8dd6 0x2fc06381cb009e) (w 0x2a2204fc013031e 0x1274111831b0e46 0x250c2a185890b1a 0x10b41e485810afe))) (q (q (w 0x1214243842b0866 0x2b5439840c7974a 0x221423383c70e5e 0x31c015842b090a) (w 0x63c05f85130a22 0x19dc00e80c785b2 0x2fc03f83ff0d86 0xac40c401d831e)) (q (w 0x21fc2428a0d0856 0x74404872508ce 0x1fc1ff867705b2 0x98a00ec18f017e) (w 0x176431183350606 0x22141e5846d167e 0x209c1d4843512da 0x20743b987f90e4e)))) (q (q (q (w 0x2fc03f8261031e 0x143427c831e824b 0x1cd439883830e6e 0x1c8c39587170e5a) (w 0x27ca097c511031e 0x216c42888570922 0x12141ee83e3086a 0x4bc09a846708b2)) (q (w 0x19dc33385130a22 0x2fc0c7807f07fe 0x1fc1ff8677024a 0x25c2097c18f017e) (w 0xf2431186370ec2 0x121c2ec8441087e 0x1c94233887f090a 0x20343b78809102e))) (q (q (w 0x19dc00e812f0fee 0x2fc130807f07fe 0x1444020401d831e 0x10616c89650a26) (w 0x90414d88a3066d 0x1b743648467031e 0x39c315889d10fe 0x10d4242830d0cee)) (q (w 0x1b2423380410dd6 0x2fc00e86db0dba 0x14009809f031e 0x208460f8aec8027) (w 0x76289820f169e 0x13dc1e6863b0d19 0x1aec18c85890732 0x2a2a020c5db0b42))))) (q (q (q (q (w 0x27e2c4858d0732 0xab434a831503ed 0x183c1ad838f066a 0x1b0c31f86390c56) (w 0x1e82097c09f0b52 0x6ae19c833b067a 0x4bc36181af1485 0x20e2097c1ab013e)) (q (w 0x294409d812f0992 0x150c020815f01f6 0x121c2c0857f1286 0x121421684330856) (w 0x7c429c41cb831e 0x188c4808c870f7e 0xf1c0e582bd066e 0x144c04a818f090e))) (q (q (w 0x90404080830a22 0x2d4a0e5c0bf048e 0x16240d581af093a 0x150c18c80fb055a) (w 0x16042bf894302be 0x74e14982bd031e 0xab419e83e303ed 0xd45b680fb14a2)) (q (w 0xa4c0e981f18856 0x245c35d8335066e 0x19bc315889d0c1e 0x63c0e586770cda) (w 0x90404080830a26 0x18ba0e5c0bf048e 0x116422d81af071e 0x24f42d6812d055a)))) (q (q (q (w 0x4662ed85dd0232 0xbfc35382030639 0x28fc41e41d385fa 0x2944144811905f6) (w 0x3ec0e9812d0292 0x63c496858102be 0x20404185110a26 0x249c05f82470482)) (q (w 0x2b543e0420f864e 0x188c4808c870f7e 0xf1c10782bd066e 0x1214243842b0866) (w 0x9042888513031e 0x57a107c0bf048e 0x144c2c081d3152a 0xaf414981f1124e))) (q (q (w 0x183c48b8335066e 0x19dc336862b113a 0x63c0e58327041e 0x904040808305c2) (w 0x11ca0f8c0bf048e 0x1e42107c2fb0f3e 0x21641eb851f09fa 0x3c435342239286)) (q (w 0x165c078c927041e 0x119411183270196 0x10452e423d88be 0x57c2a18b470bb2) (w 0x1060c785810afe 0x177411f85ad190d 0x3ec131cb4710de 0x13f41734293831e))))))) (q (q (q (q (q (q (w 0x1f0429c829b87ae 0x144c15e82930f7e 0x13545ba42a18a22 0x116414483e305f6) (w 0x24b40e9812d0292 0x10cc0208223064e 0x1764336893d090a 0x16040af8b470bb6)) (q (w 0x7c41c08c9d0542 0x144c288801d047a 0x7604a818f017e 0xc7a0e9c905190d) (w 0x7c627c869304da 0x3c418f82031609 0x290c32d40f19126 0xa2613683f6847b))) (q (q (w 0xdd2078c92701e1 0x74171c5130802 0x2ae4414401d817e 0x2bdc3938821174a) (w 0x46217ac0bf0a26 0x1dec25f8ad90866 0x1cbc41c813508ce 0x7ba18bc0fb031e)) (q (w 0x319c1738491194a 0x2fc288807907ae 0x23345d281ca8643 0xf5c63384c9038e) (w 0x91c17a83170642 0xb840c785130482 0xc5e05f80810106 0xc86215852d0be1)))) (q (q (q (w 0x72a18bc005062d 0x2fc2898511166a 0x1edc38e84670f6e 0xbd20e5c2e1062e) (w 0x10cc0204317831e 0x2e941118381090a 0x14442898095031e 0x27dc3974041817e)) (q (w 0xc84286831c8447 0x10411184bf0be2 0x144c2888293057a 0x2d1c2ec866d017e) (w 0x740e58317031e 0xa842c040418026 0x10ac05f851302be 0x21fc2ec866d090a))) (q (q (w 0x1043db871d08ce 0x4c00e818f0396 0x7600980bf05c6 0xb1c4148bc7190d) (w 0x2fc413895f086a 0x27e442d4041831e 0xd6c3d0869507ba 0x150c492863f071e)) (q (w 0x4ec097859f0b52 0x2d7c243811914a2 0x21143c5885110ae 0x63c21a8433085a) (w 0x3ec23281ab05c2 0x1e2c44e8b528233 0xafc33b8319108a 0x6c424288ff058e))))) (q (q (q (q (w 0x63c23281ab0232 0x466040808301f6 0x4be0c781d3066d 0x57e27c832707b5) (w 0x2d54428885710be 0x46409782bd058e 0x144412082470082 0x23520d5c0bf0a26)) (q (w 0x11520e5c18f17b6 0x18e42a8838f07c6 0x27c0e5899f0d4a 0x24f407d8465090e) (w 0x176433685db0d76 0xafc163818f168e 0x72e21684330586 0x2144193888107b5))) (q (q (w 0x72c24241d38a26 0x209c0e9885f08ca 0xb1c5aa88450f16 0x19b42888293057a) (w 0x174c0c78b470bb2 0x6ac5a385dd1222 0x6ae0c780bf01f6 0x22740e08af902e9)) (q (w 0xb4c16786770632 0x11940d8848511fe 0x18ac4b341d3831e 0x19dc18a831900aa) (w 0x74c24288ff01e6 0x1f040af87c708ca 0x144c28882410f7e 0x1d7c3dd87bd031e)))) (q (q (q (w 0x2fc04187b70f66 0x23fc55f83368447 0x3e42cf85a715c6 0x5dc0bc813f0276) (w 0x19dc315889d1582 0xa860c78465090a 0x14443df815f0f81 0xa843e387bd0a26)) (q (w 0x1edc49087c50446 0x6ac3dd875f0f66 0x57e00e8013017e 0x10fc50b838f1249) (w 0x12141b381730902 0x23ac46f84870556 0x188c31484651202 0x91c49a83371032))) (q (q (w 0x20343fb818f0482 0x20240d5c0810ede 0x302c0f981708447 0x4b404f82ff05fa) (w 0x1aec46f8177090e 0x188c31286290bb2 0x20343fb818f066e 0x10fc22088190a22)) (q (w 0x96c6748522813f 0x5c61eb85111026 0xcdc04f830303a1 0x11940b88819031e) (w 0xcda04fc8091032 0x121433b862b02e2 0x24d440c8465013e 0x1ed41118809031e)))))) (q (q (q (q (q (w 0x140af8817123a 0x27e00e8013017e 0x9c416388b910bd 0x91c32e812f0232) (w 0x2fc28985110482 0x72c42f4119831e 0x1e2c39a8687097e 0xa4c1638805108a)) (q (w 0x55428985110232 0x22e208cc18f017e 0x4643e28a090d9e 0x4660c780bf02aa) (w 0x24d443f8b4b1031 0x2474392818f0356 0x46440487b5102e 0x4c05f801d013e))) (q (q (w 0x1a9c4e889bc803b 0x25940a583d70512 0x30da04fc2d912c6 0x27c110832308e6) (w 0x229a08cc2d912c6 0x313c1e186750372 0xa24353415f8112 0x46419382fd07ae)) (q (w 0x2fc289815f013e 0x27e16c896312ca 0x9fc61f81b907e5 0x2bec1e880a88233) (w 0x4044e8812900e2 0x23416c89630086 0x250c4dd8caa82bf 0xb640c7812d0b0a)))) (q (q (q (w 0x1a9c101884c82e3 0x258c17e82ff05ba 0x15fc53089428357 0x189421586bb0b02) (w 0x6ac181833511fe 0x1444289818f0482 0x168443f41cb974a 0xa0a0e8c18f0956)) (q (w 0xc0c0e889431376 0x5c432681cb0356 0x144c16c818f174a 0x1a9c27f41718a22) (w 0xbd40b88a4f0357 0x258c0c780bf05c6 0x4c00e809f05b2 0x80417f409f800a))) (q (q (w 0x76c6458c6a82e3 0x40400582bb0646 0x5241f984a10372 0x2e3a0e5c27f0296) (w 0x72c17e8323183e 0x32dc41041d184fe 0x10d41a3422191ea 0x213c3bf87ff0447)) (q (w 0x6a4111428390a2 0x6a634786790c42 0x2a111c283196e 0x23d41eb808d0512) (w 0x76c5ca42bf903e 0xb0e0218101011a 0x23ea0d4c2830352 0x6a423288530586))))) (q (q (q (q (w 0x52c0a482bf0353 0xa0e288851305c2 0x20ec15fc6a71491 0x7bc25288ae85bb) (w 0x2241eb8289001e 0x208c51f8c3685c7 0xb8c0d442f5903e 0xd5463441a985ea)) (q (w 0xbf418083f10646 0x9f406f80ff01b2 0x144c14181a9001a 0x32f206cc1d10a22) (w 0x32243b841a98296 0xb0c0d484010a46 0x144c06c881107ae 0x13e4080869081b3))) (q (q (w 0x117c4dc85971882 0x249c17082210446 0x8860a4814b064e 0x23a41078c190d4d) (w 0x144c0e58221057a 0x10d419389270a22 0xc9c49a828d134e 0x2fc289851101b2)) (q (w 0x12ec62b40d9831e 0x22bc27983c5194a 0x19403383d71506 0x211c42888570112) (w 0x83e4b28bff029a 0x8b442c82350665 0x19c4988b4d0606 0x88605f851100ca)))) (q (q (q (w 0x15c42b84fd115d 0xaf45d282210562 0x2fc2898511041e 0x13ca110c005031e) (w 0x8840f78223983e 0x2fc288806500ce 0x30141eb8b3a80cf 0x53407f805710ae)) (q (w 0x63c002820f00ce 0x19e05f85110a26 0x2044409831b03cd 0x202440b87251032) (w 0x3640c78ba500ce 0x14009801d013e 0x19e05f85110a26 0x30620f3c27f0b69))) (q (q (w 0x5340f385fd064a 0x278c19283d883cf 0x19c1a981e701fe 0x4c00e809f01b2) (w 0x28cc4094067800a 0x63c575811917fe 0x14009809f01b2 0x259405f851100ce)) (q (w 0xb0c3484119803a 0x6e20f3c51118d6 0x13ba107c4950586 0x236a110cc890406) (w 0x8d64b2868f17fe 0x88411a82c305b9 0x3640c781e7041e 0x19c0028013013e))))))))) (q (q (q (q (q (q (q (q (w 0x744b280bf0a26 0x8b42eb41198232 0x80403782ff00d6 0x215a037c0891912) (w 0x46464f881317fe 0x7404f80d9031e 0x144403380050026 0x15c6024119817e)) (q (w 0x83c11040578ee2 0xac402b806f03ce 0x46435b827f04fa 0x27c06c818f017e) (w 0x19c0028013003a 0x48c20b875c80af 0x27b40d5406f8252 0x364033805706a6))) (q (q (w 0x740098005013e 0xbfc11481668027 0xc8c0b8401d8646 0x19e1638b7280af) (w 0x1ba04fca1d05f9 0x40435682b9005a 0x1be0c781dc805b 0x3660038009029d)) (q (w 0x53a08cc3d70511 0x207a091c011001e 0x63c3ea884b0e76 0x148c502816282e3) (w 0x319c33a416384da 0x2c0088c1f001e 0xf5c0b1c16303bb 0x79e05f851302e2)))) (q (q (q (w 0x1ba107c26d152d 0x1be009806303ce 0x11ec1d0806b0385 0x8b40b3816d01c2) (w 0x2a40568043044a 0x1cec3ba406b80e2 0x1e443b2800b001e 0x20ea054c171031e)) (q (w 0xf5c0b184a118ce 0x2fc289818f050a 0x1602037c06f0026 0x58e57d8357099e) (w 0x4aa0f3c32b02d9 0x58c1a680e1008e 0x1042023c96315f6 0xd82064c3b10192))) (q (q (w 0x3244cb83a100be 0x2ccc1168a490572 0x142428f88f905ce 0xd2c1a883cf00ea) (w 0x36416c8963008e 0x32616c804680eb 0x22c2095c26f1409 0x4ac1b0423581a6)) (q (w 0x1d4064834b079e 0x53c02f841101b2 0x11ea03ac2d9046a 0x46409140c98832) (w 0x8d40a7805f00ea 0xb644b18013000a 0x384662407580de 0x258c57d8163008e))))) (q (q (q (q (w 0x339c635404785b2 0x142447c82e7044a 0x2fc0238351079e 0x148a091c2d912c6) (w 0xebc0f3412b84de 0x11c1e7812b0756 0x11405840478246 0x384116835707aa)) (q (w 0x324038816902da 0x1164b18afb0afe 0x1ac0448c4f0385 0x37c45e8c9080d7) (w 0x1141a883d100d6 0xafa022c2d912c6 0x1ae16c8963099a 0xd5c070841902d5))) (q (q (w 0x2bec195857f00d6 0xafa035c2d912c6 0x1cc0f383ab05ce 0x11c022806b07a2) (w 0x258c009800500ea 0x4a2022c06f05b2 0x13341be8a490566 0x16042bf855d06ae)) (q (w 0x11e16c896315f6 0xca423c850b0b2d 0x14d40238be880d7 0x11e16c832900d6) (w 0x258c035c6a7139d 0x258c023801105b2 0x4c002804505b2 0x63c051404580de)))) (q (q (q (w 0xac581803480df 0x1b4a015c18f148a 0x2a8415e8b0301ca 0x144454d89a50056) (w 0x2fc0028ae90a26 0x1140378063031e 0x63c567402b8026 0x63c05f867d174a)) (q (w 0x2c4c393406f85b2 0x1aec311866d018e 0x1fc63785db0bb2 0x1444522857d04c2) (w 0xb640c780bf0a26 0x2fc34b8a4480e7 0x1bc16c8073031e 0x18c00280450056))) (q (q (w 0xb1c0d8402b8026 0x1f7407d8465086a 0x63c3d787df0f9e 0x1be39d885e808b) (w 0x4bc020c041058e 0x1eda039c18f017e 0x1eec3d987c719ae 0x1444123824500e6)) (q (w 0xc2c42f4073817e 0x3ec14988d5058e 0x1cec3db4075831e 0x1d2044c18f0f8e) (w 0x1ce05f808900e6 0x90411f80410525 0x2fc022808900e6 0x63c05f83fb031e)))))) (q (q (q (q (q (w 0x13e444c404180c6 0x10d416385110fb2 0x63c53687af0fba 0x22041ed8850808b) (w 0x144c15e82c716aa 0x1cc189829280e7 0x176456886230606 0x1ce0a0818f1156)) (q (w 0xf5c349826d0a71 0x14444af80730f82 0x1040318045039a 0x46a020c18f017e) (w 0x1f40aa804f0052 0x104031818f017e 0x3cc18c8a668053 0x74c47f8ac1066e))) (q (q (w 0x20c04082410c56 0x10d424282a10cee 0x1f7c3e787dd08ca 0x63c3b187cb0fa6) (w 0x63c03788268083 0x37c07f8c10808b 0x1dd4212812d04e2 0x184448b88c905d2)) (q (w 0x16e431182450716 0xc2c57f82c311aa 0x63c41488211046 0xf32027c5110a26) (w 0x1214323836508c6 0x19b418385e7084e 0x2b4416782d31222 0x21243c685dd0bb2)))) (q (q (q (w 0x1cec4358a110f1e 0x2540c7804f0282 0x5cc464404f886a 0x27a4565406f848a) (w 0x193c65a836506d2 0x221403781770272 0x176448b887311be 0x188c313862908d6)) (q (w 0x20a41858aff11fe 0x63c40e87730ff2 0x1e42037c0f9086a 0x1bc39d88591676) (w 0x14440c781bd009e 0x1552027c04507ae 0x44054406f831e 0x5c4288882309fa))) (q (q (w 0x1774197876c80e7 0x1cc0a088b700de 0x9046418523098a 0x11421a804f04b6) (w 0x2fc02086e107ae 0x10d45074041831e 0x1f3c3ee87d70fb2 0x3012022c7630f96)) (q (w 0x63c29b83db0652 0x21444408827108e 0x50455280bf0a26 0x1444289818f104e) (w 0x14dc559404f817e 0x7c2039c18f017e 0x144440f882307ae 0x1f631a833680eb))))) (q (q (q (q (w 0x7d445b88a90491 0x7040e4859f00aa 0xaf416982b90b4a 0xc0c183830500fa) (w 0x25543114055831e 0x2060c7833500de 0xfe41b284630149 0x174c2128427090a)) (q (w 0x21cc488866d093e 0x21ac50885dd0bb2 0x1a9a041c141086a 0x121422f8089921e) (w 0x464177861911be 0x28e1388079048a 0x117424f833d00a9 0x6b40fa84631252))) (q (q (w 0x21cc33682ef090a 0x17742ec8613127a 0x9c405188b70bb6 0x39c07c80f3056e) (w 0xc0c03e82bd0106 0x25403a81410102 0x2fc288818f00e6 0x254c0924055886a)) (q (w 0x1764311866d066a 0x230c448807f18de 0x104022804f00aa 0x2fc2898511000a) (w 0x4c031802b0052 0xf6c39a404f831e 0x211c44088510dd6 0x10d40b040558a26)))) (q (q (q (w 0xcbc439866d00aa 0x17742ec83030612 0x2aec0a088b700de 0x11402782610482) (w 0x2fc28985110082 0xac0148063031e 0xca45d640138026 0x83c63b40298a02)) (q (w 0x318c66f402b8992 0x1b7c64b82bd0083 0x3c426480bf0056 0x144c4b5882f054a) (w 0x3ec41a8303017e 0x116009880b0f72 0x20bc020c4c90081 0x13e41685130aca))) (q (q (w 0x13a02ac07f07fd 0x1a405f801305b2 0xc0c02282d912ca 0x20ba022c013106a) (w 0xae289896b0056 0x20d405f80450c86 0xac36f40458026 0x20d407d80bf00ee)) (q (w 0x4c40587b9008a 0x5bc4598076809f 0xac05f40698dbe 0x202c05f806900df) (w 0x4c41a82d9008a 0x4b46444045809e 0x9b403c852302f6 0x20d2027c3d70232))))))) (q (q (q (q (q (q (w 0x4c022864300de 0xaa412089e4808b 0x2b0a033c0fb00ce 0x10c2ec80af0c46) (w 0x5240da8a51011a 0x9c417e82fb025a 0x1b7c4b58adf00ce 0xdbc05f80fb192e)) (q (w 0x19c499839e80cf 0x3ec64b86df07ae 0x2fc00287b90bc2 0x31da033c5690026) (w 0x2cb413882fb0406 0x20dc0e888330a8a 0x15434f881b0ad2 0x72c5c240559016))) (q (q (w 0x154318867b09c6 0xdbc05f896b0ad2 0x18c4457877880ab 0xaf441b8965005a) (w 0x188c64289710636 0x154394887f0bb2 0x1436f807f12d6 0x114033881b017e)) (q (w 0x3302016c0131016 0xdbc56f877904fa 0x144c4b5882f0586 0x10e43124055817e) (w 0xaf44bd83330a8a 0x25b41ce831b0142 0x1ca440d842f106e 0xb402a893312b6)))) (q (q (q (w 0x4c405804500ce 0xf5c59d8c76805b 0x156321804592d6 0x1de2016c013005a) (w 0x20ca033c14b0292 0x25ac121882f0bf6 0x1f4440d81410a26 0x184c2d6873b106e)) (q (w 0x2944034c5db0bba 0x1f4440d8141017e 0x4c40587b9005a 0x91c483833080df) (w 0x1784647817b0482 0x50405f830b0056 0xae00987b91036 0x144c31883db105d))) (q (q (w 0x190c0158837105a 0x2fc3dc80fb00de 0x4c01687d11016 0x1be39d881a8057) (w 0x158a023c04718ed 0x18c441785930bf6 0x11c039c51312d6 0x2fc002806f106e)) (q (w 0xac009802d0fa2 0xadc07f83f28057 0x4c02a802a808f 0x2fc034877a8057) (w 0xb43e8881b1016 0x4c01587290302 0x2fc16c856480d3 0x1bc41b8073105a))))) (q (q (q (q (w 0x1ca40c080690f72 0xb43e880bf0056 0xca463b402b8026 0x1f4405f806f106e) (w 0x1540158013005a 0x32b436f40558026 0x50405f804515a2 0x1ca40c083031036)) (q (w 0xb43e8802b00aa 0x13f411b40138026 0x1d22015c0710406 0x30400e402d8026) (w 0xaf438a81dd083a 0x126418d8a5913b2 0x1b2c5db8a750856 0x28b43ac874f031a))) (q (q (w 0x1d4c1ae84c90e7e 0x2fc28987510a22 0x320a00ec013000a 0x132400e8045979a) (w 0x4c05f85130ea2 0x1aa458a83c4803b 0x151444d857106b2 0xf5c1ae875507c6)) (q (w 0x144c28887510ea6 0x17440a24055886a 0x2cec00840698b46 0x1543a983d71792) (w 0x2dac16386430a22 0x1d3c39f801d0eae 0x119400980bf0e8e 0x1d040098759005a)))) (q (q (q (w 0x144c3a8401d8026 0x1a0c1ed8750805b 0x65c32187150a26 0x1d5c21a82c700fa) (w 0x1564938747032a 0x164c2ca84e717f9 0x4c02a80be80df 0x15600e80130e7e)) (q (w 0x1c540af8adf0cd5 0x10ac5db86c50c86 0xb644b2874708fe 0x278a039cbd50eb2) (w 0xb0c59d866b01fe 0x190c289875107ae 0x10d43ac874f176e 0x2f5456f87470eae))) (q (q (w 0x1d5c21a86c50e2a 0x1ce03987470eb2 0x1d608080ff0cd5 0x30ec645820d13c6) (w 0x1dc3418b8480ef 0x1cc4938bd5032a 0x1d040028013017e 0x2e0202ac01300aa)) (q (w 0x214a039c3d71676 0x10d42b9407788ca 0x1cc365407d858e 0x2fc02a8bd504c2) (w 0x28dc39a40558026 0xc940098b8080e7 0x20e21a8ad28103 0x15400980810e81)))))) (q (q (q (q (q (w 0x65c53a401d803a 0xc0c191871515ce 0x2ecc02a40818eb2 0x154040832d0026) (w 0x1c52040c013017e 0x10d43ac86c51766 0x2ffa04ac7470eae 0x1c540cb85ef057a)) (q (w 0x2ecc3ab84350eb2 0x1d1c04a82610d96 0x15400980bf0102 0xc945c0401d803a) (w 0x1d0402a8013003a 0x114321401d8026 0x144c3a88aa90992 0x15627d82e6808b))) (q (q (w 0x740098045017d 0x2ec0a18b60808b 0x116422a8617004a 0x23ac46f871b0e32) (w 0xf8c35c86c1122e 0x11941ae87550c36 0x14443a487510ea6 0xc2c21a87390a26)) (q (w 0x2fc02287590eae 0x7417080630026 0x21642328822804b 0x15b44ae8642808b) (w 0x18c00980bf032a 0x76012801d05c2 0x9629d80d70a79 0x1d2a040c23309dd)))) (q (q (q (w 0x1e5a009c013003a 0x7600987ed0a26 0x176261805d0a81 0x2e0a04ac01307e9) (w 0x2cec5c340a18392 0x1fc36b80a387ae 0x2b82052c7970e86 0x2e1a054c7eb16f2)) (q (w 0x1f8c5a3818d041e 0xf8421240b18e86 0x177434c89110a56 0x122c26480b10bb6) (w 0x3ec3f283e30152 0x1d0c05287b10fc6 0x2604009801d012a 0x2a6009801d012a))) (q (q (w 0x1c843e4804f170d 0x5ec0c1818d0282 0x1c6432d889d168e 0x2943d880fb0fca) (w 0x10d400280950e86 0x1f9c3f180a90fe6 0xb2447640058026 0xc3c1ef83590c72)) (q (w 0x1164213838f06ca 0x19b42418a63113e 0x1194309893d1222 0x1fd42ed85dd0bb2) (w 0xb840a085fb02f6 0x1f943f087670fd2 0x12443f1843501f6 0x4b41108b86809f))))) (q (q (q (q (w 0x1d0c3f180fb02f6 0x172058c4910f62 0x109421383dd06b2 0x2c42ee85ad1222) (w 0x1fc4248804f0f92 0x2a43f98435000a 0x2543f180fb014a 0x4c3a187b10fce)) (q (w 0x60c3904005803a 0x1762338720809f 0x111c57d89a300a9 0x25416c84c90b02) (w 0x7400280130fd6 0x2962eb896e80ab 0x2e1c2808c19045a 0x2c60a587688153))) (q (q (w 0x11941a380a30319 0x1d9c3f880a90fea 0x1f9426984a90fc2 0x7404a87e3086a) (w 0x4c3f380550fe6 0x2e1c5cf85fa8147 0x8145c340a98922 0xa043b4838b1506)) (q (w 0x2ee2488cb7008e 0xefc060c4fd1589 0x2e3c5c382af0986 0x28c24880a90176) (w 0x1400e8055012a 0x89423940058026 0x119c472887e8027 0x15635383f2803b)))) (q (q (q (w 0x284a035c01100d5 0x13f405240958306 0x2960c184be8147 0x2a60c781890df9) (w 0x2ee0c7819d0de1 0x270a063cb0d170d 0x1fbc0638aab07a6 0x144c28886810fda)) (q (w 0x3b421b830d0e42 0x1bf43f187eb0152 0x8e400287e50e86 0x4460f8054818f) (w 0x3c005877480ab 0x60c37740c98022 0x64c38a40d78312 0x32206bc0d70de2))) (q (q (w 0x150c59640c9903e 0x1c4c221885e81bf 0x1c4c21b881881c3 0x3c621b870a81cb) (w 0x50423289eb13dd 0x1bf43fa87e5017a 0x31c3a180a90f92 0x1f8a05ec239000a)) (q (w 0x1437e80bd086e 0x25643fa40bd8472 0xbf409689ee8237 0x1c8413f889d0646) (w 0x1214186839b0cee 0x1f8c3f2843701da 0x1d0c0548b870236 0x8e400286fd0fea)))))))) (q (q (q (q (w 0x38a05ec0bd018e 0x31e0b3816d0836 0x1e72071c6a71271 0x504414411b80fe) (w 0x2c61041238fbe 0x4d43e74125801e 0x2fd45f4412b8e3e 0x21ac393412f9492)) (q (w 0x52437a41399426 0x5165f288128287 0x53e37d84370f99 0x55637784370e49) (w 0x15a0aec29f02b9 0x7145df40578296 0x5860678c1282bf 0x2582015c26d0055))) (q (q (w 0x1274345416397ee 0x5ae0c58c9682d3 0x24220b6c1c511f1 0x714665416f838a) (w 0x5ce24f84b482e3 0x137a015c3230055 0x9b40b7419397ee 0x6560c1830c82df)) (q (w 0x720d6c1970bdd 0xca40b8401d8306 0x200c38d87f682e3 0x4dc4ab41b18672) (w 0x7061128210837b 0x72e49e869909b5 0x1fda0e6c0ed1425 0x4dc41041d18ba6)))) (q (q (w 0x9f40db41d38e5e 0x1f3421a87d083bb 0x2164287885283cf 0x8165e0875283eb) (w 0x84642a850f109d 0x88641b84351031 0x8d63ec850f0fad 0x8de397850f0e61)) (q (w 0x90e410850f1045 0xbaa0bfc17f0e51 0x2f2c12941338266 0x9260f387dc848b) (w 0x1d22141c467104d 0x11ca142cc7918da 0x12b43b6428983f6 0x28d8bba))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1425561),(5,15302230151),(7,15302230155),(8,15302230163),(9,15302271147),(10,1121530462466408600),(14,3579078221848289452046),(17,12483739734),(18,1099011914909302966),(20,9335174031210683146397),(21,1058448728380383377),(22,15435423774),(25,126456052375695),(26,14564114486),(32,1135044011537260728),(34,1135035756072149085),(35,8966135534505979953305),(36,128103306305670),(39,702614872478982175),(40,309519770017737215563647942678),(42,16309321900),(43,102815948316811),(46,702614874425614400),(48,96768768655499),(49,1523798),(51,842259452384034912),(52,1338782645162543749576811622776838),(53,125356675096748),(55,9335151513212546416811),(57,9150404801458388541468),(58,824242854582894622),(59,9298194897145512566875),(61,788225053955334286),(62,113643491624268673533354039),(64,1058470169930997930),(65,299610809352780439751368310816),(66,2515266397298923014271456770277404),(67,1116992773347090489),(68,139102986330284),(74,10551974491763392094230),(75,139103993299061),(77,129205167022166),(78,26296202859679909463449626),(79,73450914358082910672863366),(80,127008760193063),(81,129205301280941),(82,29319808829440772280672285),(83,53199119357155448965939336),(84,83569393541151),(88,6899789433930819616832),(93,83569393803297),(94,100611824025647),(95,1425454),(96,1094503917571096749),(98,14020088509751603503195),(99,56825417187140972361957516),(100,1409114),(101,1139547611231649980),(104,14564352151),(107,85772108308513),(108,12483518599),(111,13651694059681800183858),(112,9298275989428407902297),(113,9335174031210213818540),(114,1134990677303369817),(120,8486186877131357364311),(130,12215058583),(131,1117022465396433069),(138,102815948431456),(139,136349642858551),(140,779210707002597518),(141,2332702436106670014641409597054993),(142,309521583664748077786442694688),(145,1135009369000501275),(146,15302230183),(149,837755296490446875),(151,8929260061856649109678),(152,8670811983992216232071),(153,11584825526706189361181),(156,10552240204141474078742),(161,56523075042764573104979992),(162,128653061865561),(163,3288653839),(167,837753100084912186),(169,127008761110663),(170,702645111263797276),(174,83568722632727),(175,1139525618113028267),(176,103366643605651),(177,136355281420464),(178,136904701575352),(180,32947139636544433371283490),(181,2398328957001978265617),(182,1121512869407883437),(183,136903426154641),(184,139100033491101),(185,62476231120297846563851675032787419202),(191,702614320642777113),(198,1179681),(201,121510599196848),(202,3579078226246335963158),(210,100061598179351),(212,842259452384034902),(213,125356876333212),(214,4612122915974116999197),(216,1540364119575298115),(217,91819019944070),(218,94018043199622),(219,98416089710726),(220,124804368777350),(222,29319808829438023770046493),(223,1135044011537268920),(224,1053939631262097546),(225,95117554827398),(227,16242262243),(229,1032479775976032704315389599826),(230,86441406101644783734988825),(231,14351810109017361276934),(232,22951780374),(233,1035913683047768091),(238,842273747645841542),(239,126456052433063),(240,126455515504774),(241,126456052375686),(243,102262702284858),(247,15704883306),(248,1139539913643524241),(250,138554170458236),(251,282270278373146871828672757766),(252,10994736874783114616842),(258,128655142739998),(261,1058470170803429515),(263,129208186937489),(264,133056612319346),(265,1053944578930204810),(272,138546787590233),(273,129206173663402),(282,128658297012282),(283,128658296766492),(286,1544764912113598486),(289,15705358426),(290,8633913992795529773222),(292,136351924822074),(293,96218677297287),(305,1764730584649793254458840997609486),(306,1062976520955003081),(315,309521584070535900715809177632),(316,11289920813158069854226),(317,11289920815357093109778),(321,1116958684795871261),(322,10469466139),(323,13023919262985399754778),(324,125356876357803),(325,133053390676114),(326,10588976090494949449784),(331,114859759342597481028821024),(333,1121525515335082129),(337,9335115476167445512380),(338,9187573052624927637678),(339,1139544311153205436),(352,1116946039942357079),(358,11806208973589042167833),(371,136905037242576),(377,16241754226),(393,11806208971939372072975),(399,129758144528556),(419,156547503123621811077211596800598703620128),(420,14794739153262386675778),(423,16711983256),(438,53332085841953),(441,1094503917571219657),(444,15839338672),(450,1486246156249423882),(457,1589821252104241226),(465,69823841845915484492710030),(473,29319845736440270149992480),(501,6752197464743073595478),(503,4464634531228745654297),(505,133605830836370),(506,15704899648),(510,136904701354157),(512,11879456854),(513,212523165492200682788326650029407069528578917757329434),(519,133605831123122),(527,73752592536779443454320793),(546,1040432681274704047),(551,27506309415048039130251290),(555,127558852468871),(566,123314123386407213708361757),(569,15302230187),(582,1053905541636317280),(583,1621353595046060072),(585,15705358563),(586,16242229475),(587,3579060201952221806617),(591,206716307021912),(604,136355079839911),(611,1621353597059530792),(616,9150648036531136757960),(620,1032515441575152628765896966170),(629,284753715345052498618726211606),(641,1058458625931321514),(646,1139539910891774108),(650,213862125977646),(654,1044931882318667918),(668,12215222326),(675,13872496542212319518776),(676,96768768655375),(677,136904701657289),(679,15435776047),(681,13724936101522781667380),(688,138555110105330),(691,138555110105300),(707,15906668715),(717,1121493071084306448),(718,1441255788969852960),(719,14351864145614343323654),(720,710652844971044110869247524896),(722,14315123789751604543522),(725,15089887040847405711394),(726,3449143),(728,3514655),(729,3547451),(733,15704178735),(735,127005405601927),(739,3350805),(741,3449113),(742,3514649),(743,3547417),(745,188022327369750),(746,3416349),(748,3383583),(752,136351656443961),(754,259998239548003133278107533346),(756,14794739135668052885538),(758,34760233285634986286137366),(762,96768768655505),(763,1094503917571219669),(764,2711851),(768,3186995),(769,71331087865690260811218976),(770,71334113280340985171607584),(773,1044962120432017583),(775,3547447),(776,3383611),(777,3416379),(782,6715317452202982998039),(784,80273610948675),(789,3547457),(791,2028466291749516060052333485178886),(793,14647165200672710262850),(795,14942313105852063088706),(796,15052993570294320398402),(798,1026923530787463307),(804,139104931725359),(805,103366643761299),(808,129756332269741),(810,284755528881373903497283764246),(812,3514711),(815,11437373169657520209951),(816,2842911),(818,3514715),(821,80273610948638),(825,15839133801),(831,3481959),(833,139104126099486),(836,34760011924706101771681818),(839,1116972981198831736),(841,139103993200816),(842,34760011924705551143452694),(844,3416435),(845,3449203),(851,15302287532),(854,101167352135815),(855,11806208973589243494429),(858,121509995192496),(861,3416445),(862,27808651527870649867649038),(863,1697892797673570336),(866,4612122915974116933661),(890,684627416971264024),(891,63169953139549035506647062),(900,11543969816),(908,12618090910408166268950),(909,12618090910408166268998),(925,37782289463144991374442527),(926,138553901154351),(941,309521584070535900715876286496),(946,12483657786),(948,80273610948672),(952,1409110),(957,86441553801710807428620317),(958,7822338331537795268742),(960,76473708711639127818870984),(962,125356339503249),(964,1292583126337929242),(968,16912842876),(969,136904701427878),(970,8965964399367460831366),(974,284753715345052483775252078606),(976,27808651550416138681237526),(977,27808651491857247890653210),(978,100065759379479),(979,16926990841650492131713038),(982,96768768655495),(1072,125359158403281),(1073,2629919),(1074,1445673074652561430),(1075,129207784300574),(1076,1292568831210160160),(1077,10551947470165694996502),(1078,86447346525242053827764246),(1080,102816283074587),(1081,3449209),(1082,3088705),(1083,1445722008624889912),(1084,36574286156377732283760672),(1085,837722313356206107),(1086,1094503917638443206),(1087,10551947455322220896270),(1089,36574286124865180886564896),(1091,2892063),(1092,3088695),(1093,8560316192426536075464),(1095,6457108103609828458526),(1098,100615380738099),(1099,125358554357905),(1102,3547423),(1103,8458542304514273450104985848602655),(1104,1058448728514674830),(1106,828762948495417479),(1109,86441553801713007995387935),(1110,708131022280062442320593084447),(1114,10551947470165694996494),(1115,86441775180659589822799886),(1117,1094477525801844870),(1119,11437526296992653131814),(1120,11806479192865622130736),(1122,10551974489564368805902),(1123,139104596893867),(1124,37781330205425513064038426),(1125,1062978718233125037),(1126,139103993397456),(1127,1044962122311065775),(1128,9187496418302530863150),(1129,139103993348298),(1130,19647258394216945615552526),(1131,1715924790516842528),(1132,1139513522008596634),(1133,80273610948694),(1134,10201538649),(1135,3514721),(1136,2892097),(1137,1445708812874547232),(1141,3383643),(1142,571996609764109550677930729494),(1143,129206173704365),(1144,2580767),(1145,1139539910891774106),(1147,37783211917454912755327005),(1151,29319845722916825407553568),(1152,3383607),(1157,2810167),(1158,1292563883072208918),(1160,3449175),(1161,2810143),(1162,26599578080260235488083990),(1163,3383639),(1164,3088727),(1166,136351656362041),(1167,1040432131183337622),(1168,136351656386614),(1169,2892119),(1170,14315123807345938333762),(1171,16980418748),(1173,56826413437437686706446470),(1174,1139547611231617208),(1175,133606032556210),(1179,52174511276858908223245567086349860904),(1181,1094504467595583658),(1182,3416411),(1183,2842967),(1184,4464548965583463874585),(1187,1139547611231748312),(1188,136904834859094),(1189,1040432130981970062),(1190,1035891143059628115),(1192,1134992872366907451),(1197,85768349671451),(1201,16711983288),(1204,1121531013229125840),(1205,15704899680),(1206,16912711773),(1207,129206173802669),(1208,11806208971939372072977),(1209,287236849089221411937397956634),(1210,3383667),(1211,9335174018565091754189),(1212,1715907196183052320),(1213,37783211921949166198521888),(1214,1135035764528513196),(1215,37783396497499936803749944),(1217,828762948562706598),(1219,19647258443769736931311642),(1220,2028448957264014187361744988487686),(1221,2028404384168011861222355525255174),(1222,13872496542762679066649),(1223,1135043453391888414),(1225,138551150125212),(1226,1117021357562339383),(1228,8633913992245169733770),(1230,299610809352780439751368302624),(1232,6863008486290155315225),(1233,15302557905),(1235,9335169497371264868506),(1236,129207784136843),(1237,68725919686685),(1238,96718529974000387191210001),(1239,139103993348266),(1240,1058448728581857422),(1241,849303339624973870246088081440),(1242,139104597401820),(1243,66524279136286),(1244,139102986395821),(1247,103915594293390),(1248,11585073225236054728730),(1251,6862977020473640075402),(1252,1026923531391590571),(1253,1693481561116835896),(1254,1396207697464320022),(1257,1026942225639629000),(1258,1040432681274695830),(1259,138554908754137),(1261,13872496542762007986201),(1262,113643639274792352479641625),(1263,1094477526070509718),(1264,1094477526070542490),(1265,125356607897750),(1271,10551929440923711389721),(1273,1094498968359362743),(1274,11806461178467179749408),(1276,1099011915513651410),(1277,1292566082363932698),(1278,139104597278893),(1280,11806479192865420607517),(1281,1121529913381945557),(1282,136904701509808),(1283,29319698144468883111936022),(1285,931027631282565655659077173273),(1288,29319698112917294823981078),(1289,10551803340134145040406),(1290,134156727894228),(1291,12765709902292852490266),(1292,29319845736440270149648410),(1295,134702188167317),(1297,57128644878783260614418486),(1298,309514329630174497402702397472),(1299,1396214294534086678),(1300,16926990841650492131721238),(1301,1121526065292247087),(1302,138544975421470),(1303,26599578134303431016497166),(1304,26599578080272879938953242),(1306,1058448728716075162),(1308,1121530463540412625),(1309,11812593836),(1312,71334297747781722267123744),(1316,1035929081647349934),(1317,10588994101595125514272),(1318,1562802403186180128),(1320,10551929453568162258970),(1321,2515308503280075497729613917339700),(1322,1855536378965327952),(1323,127008761045127),(1324,136905574113496),(1325,1139547611231781084),(1327,1135043453593067613),(1330,134156726722611),(1332,18943527341844850648433164718503567378),(1335,1950162546862784544),(1336,1292583676697788442),(1337,125356339503279),(1340,1292568831210225696),(1341,1139544860908806301),(1342,12618009843415447429145),(1343,792729753094414482),(1344,8357145076113027251948350610014240),(1346,13318999627365622546498),(1347,12617969311018800898073),(1350,13651113095330674655303),(1351,15772434637),(1352,86748101947868244244430873),(1355,129208186962093),(1356,7708108006276379231926934898696224),(1359,96218408689806),(1361,14020088509750865256508),(1363,94907170881870340119027738),(1365,1139536064882999453),(1370,96218677125262),(1371,11806461196059701379097),(1374,1558361479949549659),(1376,11806479223652350337056),(1379,931043344219167655751412547668),(1380,76170960756886063776391339),(1382,129757942882477),(1386,1139547610694869200),(1388,29319845686869884500394006),(1389,139103993274569),(1390,846779546028187787),(1391,1058449279075721355),(1394,62679277158430),(1398,1044962122311057582),(1399,139104597278925),(1400,8929061901822569136274),(1401,136905573728345),(1402,121509726724252),(1404,122407096840658888262115334),(1405,1121521666105114777),(1406,11806479192865622130720),(1407,11806479192865622065184),(1408,9335169527061300076717),(1410,1089974476467519658),(1411,3579060207452397232153),(1412,842273746773524627),(1413,1139540462862180509),(1414,1139539913106366621),(1415,139103993200745),(1416,97318457401488),(1419,616563959642325039907743424544),(1420,1445708812606111776),(1421,29319808829428677921341469),(1422,10551785325185745502233),(1423,1121530462130856089),(1424,1094478076094898330),(1425,122105197422654854925770786),(1426,139104597016749),(1427,8966153550553824026798),(1429,9335151509363786195153),(1432,133605831155925),(1435,111829918476942290041921591),(1437,129206576324753),(1441,8670911078028834889870),(1442,93696068076206599713513494),(1443,10551929453568162258958),(1448,96218878656654),(1451,1139539913643598028),(1452,11437499272096421175334),(1453,16644776141),(1454,1425511),(1457,96718677547955175890878481),(1458,136904701657254),(1460,136905037054153),(1462,12617969311018801094687),(1463,129207784284330),(1464,129207784399021),(1465,26296202859679909463449614),(1467,125356138160300),(1469,846779546095444138),(1470,846779546095444141),(1472,1409054),(1474,1139547061408858300),(1475,1409088),(1476,102816082649152),(1477,1425515),(1478,824256600088977543),(1479,1135043461848514738),(1480,36574286124867380446691360),(1481,102816283992218),(1483,1094503917571063974),(1485,9335142475223409205418),(1486,1139547060603052205),(1487,1139539913509134509),(1488,1139539913509036205),(1489,842269349196808334),(1492,9297978721614351261750),(1494,1139547611231781052),(1495,1058470170803527855),(1496,1825580289944514897476308764278790),(1497,103916399468574),(1501,11879702558),(1502,136905037242544),(1505,129207784300717),(1506,1053968766440915078),(1511,134705611301043),(1512,15704317982),(1513,139104597401788),(1518,139100033490974),(1519,136349643120727),(1520,16712040649),(1521,16644243545),(1523,1089954680358510679),(1526,129208119345182),(1529,8744810635517526139046),(1531,1876144),(1532,74962108706231131907154087),(1533,1040432130981437511),(1534,134156727894237),(1536,8412503522113875951750),(1538,16644407416),(1539,1540364119910842390),(1540,1134973634403524694),(1541,1135040155125456982),(1542,1058449279075877039),(1543,85772310077578),(1546,9298276039463032807607),(1548,1139547061408465069),(1550,1135043461781430389),(1551,1859756),(1553,9150404784419448447030),(1556,103367400738063698075312153),(1557,123615100178952994481725446),(1558,1099011912292032595),(1565,1094478076094898346),(1566,896317493198766215),(1567,1094477526137757831),(1568,1026921882392559766),(1570,842269899086995622),(1573,103367622207080622914215958),(1575,101167351849095),(1577,842270998598623371),(1578,824254950485901447),(1581,1040432681274720431),(1582,15237528568874922598422),(1585,9298280544163245916344),(1586,11437499272096421175318),(1587,1121523315976356014),(1589,15705358383),(1590,85765866643483),(1591,10552240204141474078734),(1592,1139547611231748280),(1593,100065758928919),(1595,1409120),(1596,85768014356507),(1597,6862891406993494630427),(1598,102264782405655),(1599,15436447846),(1601,15570698385),(1603,11437373169657520111647),(1604,130304678666394),(1605,8966176069101918019757),(1606,11806208974138932191257),(1609,15435825199),(1614,16711983320),(1616,1099011913835569335),(1617,1067480117562171565),(1618,8744693534779314937998),(1619,11677818966),(1624,136354877866031),(1625,8744598960837414461610),(1628,837770698042949747),(1629,68725987057750),(1633,139100906020950),(1635,96768768688267),(1636,15435743279),(1638,15705358422),(1639,8633913992245169700999),(1640,788210208736329814),(1641,828762948562706567),(1645,136355146301543),(1646,1040455770549117094),(1647,136905574113464),(1650,11879702614),(1652,15906725974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2074842 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4e05480bb0e85 0x25020cdc19b0dad 0x235c55142a188ca 0x119c32a42bf88ca) (w 0x1c840a480b08587 0x6d2058c7430306 0x60e17f82fd04fa 0x1d0a0cdc19b0df9)) (q (w 0x9f4180404f809e 0x1743f242c98412 0x65c0c7871480bb 0x63c3a8404f809e) (w 0xc9c0c142dd8fda 0x5240c7866a85c7 0x2a9a058c04f0162 0x143c3f742e98b66))) (q (q (w 0xc165b7832c85eb 0x1fb2186cc6b017d 0x1e041ab42f585ea 0x22d2187c351079e) (w 0x144c42743158f12 0xc665e88750862f 0xc760cf819d0d8d 0x2c6027814b0161)) (q (w 0x1864199889505d5 0x75466743218c52 0xa2614482588657 0xcbe25184a50a3d) (w 0x1e92198c9790b15 0x45c3d8415d82ba 0xd365f98522822f 0x19841a9c14108b1)))) (q (q (q (w 0xc2c4a0435590d6 0x20c40c787ee86b7 0x1d240c787e486bb 0xd761ae875286c3) (w 0xc4609b83110f45 0xd8e64680eb10c9 0xc7438281990dbd 0xc761b0881a8333)) (q (w 0xe8447783a50d69 0xdbe309889e86c3 0x6043a543758bb6 0x13e02787e70e52) (w 0xde21bbc90d02e9 0xd2c57a438189f2 0xc2453c8a128707 0x6640cd87e68733))) (q (q (w 0x66e63c82ea8333 0x11621cdc087066d 0x16cc63c819b14ca 0xe7633688eb0cee) (w 0x1e521cfc2f10a79 0x272417e43a195ba 0x6d453f43a985fe 0x6d21d5c14b0292)) (q (w 0x30ec59080650292 0x6e60a481b8875b 0xbea058c0b100cd 0xebe45d8149036a) (w 0x6e21d0cadd0742 0x52c1d741b98296 0x15e02b800e8297 0xccc12d830316f5))))) (q (q (q (q (w 0x63c3ab43af866e 0x63c39f43b1906a 0x307c07143cd8f72 0x2c840328c3a81c7) (w 0xaf4138898680cb 0xf460eb89d50576 0x337c264850718c5 0xc412c43d5977a)) (q (w 0xf6613e82b3036e 0x1cfa1edc03118a9 0xc420aecc7302ba 0xec61e431188d2) (w 0x13f447785228077 0xf9e489842887c3 0xce129803304a9 0xfa60ba886b18f5))) (q (q (w 0x16aa1f6ca6f0ced 0x1c40d143f185a2 0x63c3f840ab8156 0xfe406189888347) (w 0x101c05b89888187 0xfe6283865087ef 0x2962055c0ab015d 0x8c450243fb8aba)) (q (w 0x2c644b843ff85ce 0x105e27e8bbc8823 0x3a408780b702e9 0x21cc262807c816f) (w 0x106e16387c281d3 0x27ba20ec51110a9 0x1152210c43d1522 0x754450442f88ca)))) (q (q (q (w 0x10fe38c87e48873 0x6de1258091036d 0x110613e80cd0601 0xadc0ea827d0365) (w 0x24644ed446b8572 0x1152238cc4b0a8a 0x109a23cc653127a 0x150c616447b9246)) (q (w 0x12060eb84c288ff 0x27a05ec0bd0fcd 0x284214409f8296 0x2862d68911055a) (w 0xef44b78b5112d5 0xf8c22e414b876a 0x3c0058c008907 0x12640ff8b508933))) (q (q (w 0x12d6134851c8957 0x45a25dc11b0e09 0x133c2924117810e 0x130e2838b0a897f) (w 0x1df218ac1410629 0x3c00585050a96 0xffc1738c1f0022 0x29641fd84a71346)) (q (w 0x3c0058bc487f7 0xcbc28384f90022 0x11cc4d78bc4899b 0x307c008800f0016) (w 0x9a418644d5865e 0x2eb424a89af09b7 0x148c26a822507f2 0x52a1fdc3fb099a)))))) (q (q (q (q (q (w 0x237c2438c7702be 0xf4c1e383330c52 0x1fc05f414b8606 0x1f9c36b89bf003a) (w 0x1d0c5c387e50e42 0xf5c0c683c70296 0x164422f8aab077a 0x15fc51c82bd0546)) (q (w 0xf4c64e89a30aba 0x20bc2878830803b 0x1f4435787288297 0xfa43e7415f8fce) (w 0x741fd41398272 0x1c144ad8362803b 0xa8a1f4c7e70f72 0x9a45be43fb89f2))) (q (q (w 0xd841138596899b 0xd8a26ac507135e 0x8241d74363830e 0x138e0ff847289bf) (w 0x7e227bc43d150d 0x16c1c883850bf2 0xbac1a9845d0432 0x1a742d9866505de)) (q (w 0x16e0a085310d3e 0x1ea0fcc46909b1 0x61c4f7407b83fe 0x227419988710433) (w 0x2021c2c1870c56 0xf5c291408183fe 0x13ee2008ce908d3 0x94c25b8a970ee1)))) (q (q (q (w 0x2ba27fc20919ca 0x202a057c08b0086 0x12121b6c7e306da 0xc8c3b8450188ca) (w 0x14761048ccc8a13 0x14b612d82610b35 0x1602226c0050899 0xff4266452f85b6)) (q (w 0x8cc1188c0c8a67 0x14de57d892c8a6b 0xbea29dc3c109e5 0x22fc46d8271040e) (w 0x33422a0c1c903b2 0x1dc22a8c2590496 0x2e6c3b8455583f6 0x158e01185550abf))) (q (q (w 0x14922b2c209135d 0x2dea25cc4b90772 0x7b42f2425184a2 0x205c299877083db) (w 0x24744bf456d8046 0x131428c8b7b0606 0x146627a85690046 0x13cc28d83b71361)) (q (w 0x15421dbc20909de 0x162c181864b0a82 0x188c31289010d76 0x96c3f1891d066e) (w 0x13d42b487b506da 0x146e011820909de 0x146c28c83b70a49 0xede011820909de))))) (q (q (q (q (w 0x14662908cb312f9 0x24742b78875075d 0x339428c84c50fc6 0x146e2b4802306da) (w 0x146a2a0c3bb0979 0x28021dbc819076e 0xdb43f1891d10ee 0x8a28dc7250ad2)) (q (w 0x15b460583b70aaa 0x31440443b78ac6 0xca062c6bb1016 0x8c28ecce50a3a) (w 0x13fc24a43b7876e 0xede01183b7038e 0x21e227fc55f0045 0x148c28f825b098a))) (q (q (w 0x8c04d84fe8aa3 0x302c198409b838e 0xcc640c836d058e 0x1b0c315852d0669) (w 0x32ec40544ff86da 0xcc440b84ff0b1e 0x206424a84a909ea 0x9ba198c3030fc6)) (q (w 0x205c5de83fd0802 0x25b420f88dc89ff 0x25d429583dd1346 0x25ec215862308be) (w 0x15843ad85510666 0x13fc2b482c71816 0x203c1b683030662 0x1254245879b102a)))) (q (q (q (w 0x2372198c7e31032 0xdb44058883000a 0x1f8c3da82c7076e 0x107e1e3809b1816) (w 0x107c2a884e71609 0x71c1b682c71816 0xedc04d83310fc6 0x8a20fc0230f6a)) (q (w 0x9bc5de44ff960a 0x71c27f820309ce 0x8c3da83b70662 0x125404d841f102e) (w 0x1aaa04dc1c709f6 0x2bb2198c56f018a 0x144c408809b0a2e 0xed427683b70f36))) (q (q (w 0xedc3cd85111026 0x314312441f8136 0x205c605891d066e 0x319c3f1881906da) (w 0x14444088813119a 0x149427a825b0a26 0x26c1db879b0a3e 0x330c2c9409b883e)) (q (w 0xdb42a885431816 0x1e6c27c85ba818b 0x2064605833089cf 0x247406284f509ce) (w 0x107c1db80230fc6 0x26c2648817098a 0x26e1db879b1992 0x5dc0bc80f71855))))))) (q (q (q (q (q (q (w 0x202c47189ac818b 0x117c1e388970db6 0x203c1b685970aa2 0x156c3cd8817123a) (w 0x2c942668bad0a86 0x1ed43b883250a0e 0x3de3f180230136 0x124429e82f10609)) (q (w 0x144440985131022 0x8c07b809b0a12 0x163c26b845a860b 0x20244b68747026a) (w 0x188c31288eb0d76 0xe7a198c7251032 0x96c66f80330926 0xccc19a82bd123a))) (q (q (w 0xdb426985090662 0x2fc18180f70136 0xcc63f18023060a 0x82407b89930065) (w 0xc1405f83311026 0xcb21cfc0230a12 0x14241cf84910102 0xc1405f80f70136)) (q (w 0x20619888130046 0x252440b85090a35 0x131407b88190046 0x144c040c0810a86) (w 0xc1428e80be860b 0x20604084a90046 0x2044409849116e1 0x1dc4182c5130a22)))) (q (q (q (w 0x1dc2196c0230136 0x8c19680bf099a 0x339465340818102 0x124457643319026) (w 0x3394040809b1022 0x33943cd85130662 0xcc656485188137 0x82412a83bd0a49)) (q (w 0x26c07b80810662 0x8e011832d0f36 0x2cda040c32316ed 0x3ec5b68c650ad6) (w 0x1a6c48886670c1e 0x282a04dc3e30cc6 0x122207bc6230d52 0x248c38c432d886e))) (q (q (w 0x1f02198c4370912 0xa644c5439f8a1e 0x43c0f580170436 0x5e40888337016e) (w 0xa66317842283d7 0xcca0f5c1eb0665 0x17c1ec43b790ca 0x11e202fc2b304b2)) (q (w 0x1d221ecc71b07c6 0x107e38d8427034a 0x139e3ee82c70f91 0x1cd227dc1350e61) (w 0x1f9a27fc7f30302 0x26ac39440a98152 0x58e28381628a13 0x109c28cc90b18c9))))) (q (q (q (q (w 0x14765ab801c8a37 0x1c3c42d8afb02c9 0x210c15e82c5058e 0x14f607d88148a5b) (w 0xfaa105c38b0415 0x245c53e43eb8202 0x13a627483c48aab 0x157e07d83e7168d)) (q (w 0x94a0c9c8610325 0x4c1ed456194e6 0xac44b181dd19a6 0x1d2c0c380a88ac7) (w 0x20ba054c2930e0a 0x2dc40054187891a 0xac44b18c6b0527 0x2fc13f81dd092a))) (q (q (w 0x17b440d448d8ac6 0x5d22b1c8331016 0x15ae3a388191496 0xe415987930919) (w 0x10fc3f1448d83ba 0x15861038560887f 0x12341588963061a 0x9fc0e38b650566)) (q (w 0x2d5c0b2456d8566 0x13e427884950712 0x9fc2b6820d135e 0x8361588963091a) (w 0x2fc1c4cb6f18d5 0x10424a86a70402 0x258c2b0827f041a 0x836159848d0562)))) (q (q (q (w 0x61e41981870ac5 0x1262159ca2d0e95 0x9645a882af12c6 0x7822b0c2070122) (w 0xe22020c2b90082 0xffa100c201092a 0x80426484c10772 0x9fc3538041055e)) (q (w 0xd3c05f8007041a 0xd3a020c561000a 0x13ba100c96305b2 0x5d43ab44ef8412) (w 0x1c0c07681788ac3 0x66a2b1c7491012 0x1d2c40d81cd11e2 0x1f44382880b0e52))) (q (q (w 0x10dc07784268337 0x83610682b8839b 0x1106220822702c1 0x15b62398c1f125d) (w 0x15f613f89e1044e 0x58661d81610369 0xccc3f989db0df9 0x17742ec88730c46)) (q (w 0x15f62be8b20836b 0x12122c0c87300f9 0x83415a4585886a 0xad62528586841b) (w 0x13ba032c06502c1 0x2fdc0c941618a6a 0x134619784d08327 0x7b2151c9270545)))))) (q (q (q (q (q (w 0xbdc02f41ed8936 0x30e19e80c280bf 0x1fc130886902ed 0x2ec40298b4680ff) (w 0xbde4d9842484c3 0x307a277c4351721 0x26dc39f4535864a 0x1d0c041874a8b0f)) (q (w 0x162e29a85948107 0xa3c10d81e50109 0x51e0a38c86810b 0x1ca20f2c25b0a91) (w 0x2f3c1c4421b826e 0xff452480bf044e 0xe26598844c851f 0xe2424983b509e1))) (q (q (w 0x8cc1168523044e 0xa3c2bf83fd025e 0xff4186428f899e 0x2c9c0f084950526) (w 0xff40e2828f041a 0x97c14b85e883c3 0x7841198acc84bf 0x8b41de852283c3)) (q (w 0x7841138b510466 0x394232870283c3 0xa3e2448487086e 0x35e06b817f0e09) (w 0x22da0bfc2dd105d 0x1f1a16ec30b06ea 0x20dc42f8713131a 0xe2619383a086eb)))) (q (q (q (w 0x5da267c1ff0065 0x1fca2a4cc6f0256 0x161c3ab43b18762 0x139e27387ae8b0f) (w 0xffa2c6c4150acd 0x8cc52d459b878e 0xb1c57e45a38196 0x1f9c18583628b4f)) (q (w 0x1c7c18d87de8b53 0x3dc38945af92a2 0x6de0db82588b6b 0x12de12784b70a49) (w 0x13b627682b509e5 0x117c23289b50fe9 0x1efc07d87508b6f 0x104c430888a8b73))) (q (q (w 0x44207877c8b77 0x3c353800b183e 0xa5c10f85a48b7b 0xcd419981e90b1e) (w 0xd9e1b384028b83 0x16ac06d821d02b5 0x36e1a486390b8a 0x2aac1ab85050b2d)) (q (w 0x2ecc2668b8082b7 0x29a201c04f043b 0xfba045c08b0086 0xb1c2a840a787c6) (w 0x4ae636812a87df 0x5d22a8c91309ed 0x175e1f185d194e2 0x15240bd81810c39))))) (q (q (q (q (w 0x152621e80f682f7 0x12122efc18f0e75 0xcd4199848706ce 0x17642ea86230cda) (w 0x10922f1c3090bb6 0x179648b8901168a 0xe9e5de83a71409 0x12fe1ab89a3097d)) (q (w 0x247a2f3cc9d01c5 0xa9a2f4c281019a 0x2743a542a788ee 0xcc00245eb8f72) (w 0x17c61b583f68bdf 0x522f3c5a30bcd 0xd5a29bc5570a6e 0x23321b9c5f706e6))) (q (q (w 0xeec30545f387f6 0x17de0ea8a9e8777 0x4a22ec14108b9 0x24c2fcc2570fd6) (w 0x17ee3b481d50496 0x17ee2fd80bd017d 0xa2221cc0930871 0x1c322fec1d50126)) (q (w 0x17fe40987530432 0x13ba303c4350845 0x211c60e819f08ca 0x1b8c40f882d1096) (w 0x136c3d6830c833f 0x277c35381c702a6 0xc3226dc2010576 0x136e26d81d503b6)))) (q (q (q (w 0xbec0e0822b1455 0x2e4c05f8c0f0646 0xdc246800b0512 0x80400384db0062) (w 0x71c16f8c3e806f 0x31ac0e0c00502a6 0x212a144c037017e 0x29cc32a8465134e)) (q (w 0x61c1088243199a 0x1ab4138805f05e2 0x17e0738be3187e 0x90c6668c5d0c45) (w 0xac419b83f30422 0x24073805f057a 0x17e5f1849304b6 0x1c02f82df08d5))) (q (q (w 0x67a02fc1d504ae 0xbc415e8771124e 0x2e3445289df13c6 0x7ec0ea805f0202) (w 0x115c25185fc80bf 0x24c0ea824b00be 0x242fd80370512 0xaea01bc18d000e)) (q (w 0xb7a02fc4a30d4e 0xdc21c8187800a 0x67c35386ac833f 0xdc22b84a30406) (w 0xed428b84f0833f 0x1d54210870e8513 0xac62b585ed10b6 0x202441384210e05)))))))) (q (q (q (q (q (q (q (w 0x9c409682b10e92 0xb7c11686ad05fe 0x2f8c291826f1602 0x12ec3a542b1800a) (w 0x1b7c40d88331016 0xbc616f82b88577 0xa241e284e50561 0xbc40738031033e)) (q (w 0x242fd8be30576 0x1405f818d000e 0xd7c5cb84570872 0x54c245803703b6) (w 0xa4a018c4570992 0xc8c0a6419f892a 0x9fc0058c8b1726 0x240038201033e))) (q (q (w 0x30fc00282df033f 0xa2601b84390062 0x213c3a8811b0e15 0x144c37288211022) (w 0xc40cf828917c6 0xdc21c80bf000a 0x61c61f4031831a 0x46e1eb8030806f)) (q (w 0x209c3888c290ead 0x1c2a0c3c81710b6 0x13dc016419f8a26 0x245c07b402d87c6) (w 0x153c6648317005a 0x17ec0cf80a917c6 0x46c65880070012 0xb60028037017e)))) (q (q (q (w 0x46c0e08b3b0015 0xc401684570946 0xb6018808d0bee 0x49c0d08a1f0afd) (w 0x111c22640378252 0xc402180370892 0x40415b800708d6 0xf1201bc02d05b2)) (q (w 0xd441c680ab005e 0xf5c0b78b710f0a 0x234003827f092a 0xb40058031006e) (w 0x8ac11982fa805f 0x2c017826d08d2 0x132422b402f8062 0xb6016802f006f))) (q (q (w 0x7140a9851318fd 0x17dc05f802d0942 0x2a016c031011a 0x1c01689c70402) (w 0x66a017c09303aa 0xc64b685af11fe 0x1f5a021c02f0009 0x21aa046c513006e)) (q (w 0x27ba07bcafd10c6 0x40638987590246 0x31c2ac8af30061 0x69c12d822f06ae) (w 0x13f459d852317c2 0xcbc01b8c6b070e 0x2fc00380090bf6 0x36402180a9005e))))) (q (q (q (q (w 0x7843568271005a 0xc42838bac8063 0xc6197800b03c2 0xa2a063c73b1041) (w 0x1ab401680090062 0xc601d8c4f078a 0x1cf401dc0c70ea1 0x17ec01b808d0a26)) (q (w 0x2fc01680070012 0x31e02180a9005e 0x7428385790a3d 0xc4197800b018e) (w 0x18c21b819e8063 0x2d8c42940c79926 0x144c63586e50a3a 0x18ac1eb83cf011a))) (q (q (w 0x31c64984890cee 0xbc05f80a9069e 0x1c00485fb0086 0xc41e38037005a) (w 0xc6003832a805f 0x27cc1f980d50af9 0x294438a403784fe 0x2361be84c08087)) (q (w 0x2a02063c147168d 0x35632d89170c56 0x2d9206cc8e115f9 0x20ba08dc125183e) (w 0x110c08e40f181e2 0x94c0eb8850823b 0x24434741278a1e 0x51e5f388148253)))) (q (q (q (w 0x44408980b501b9 0x28040f683710a9a 0xb5408e85710b8a 0x217442d829704be) (w 0x96c12e8693140a 0x20943d488410f0e 0x19dc2e7862b0952 0x19c4439866f0d76)) (q (w 0x54e3f8819d090a 0x13d42a1858910b9 0x13241738cdf119a 0xcdc15e82d510b6) (w 0x19bc31586bb02a6 0x1fc40ce84850cee 0x11940f8885c82a7 0x1074412884302a6))) (q (q (w 0x1ea41eb83170f52 0x275a0a9c70f028e 0x132466f8165119a 0x1fc415e82d510b6) (w 0x144c427851110aa 0xffc137419b8f52 0x2a14247419f940a 0x216c2b88573080a)) (q (w 0x21cc46f8485033e 0x66c4b886270c52 0xf1c1e483cb028e 0x1c3c0ce88411006) (w 0x213c0a986e90fe2 0x10420cdc7a90a26 0x6860ce82d50886 0x217424384651049)))))) (q (q (q (q (q (w 0x337c20a8164834f 0x19dc3158971057a 0x268c1e7851d034e 0x66c0d0885b033e) (w 0x14442898855109e 0x1c3c0ce87a91086 0x66e0a986e90fe2 0x1a8c06e81ad0aa5)) (q (w 0x15c431c86370b8e 0x44c42d8407016a 0x51c0cf84850222 0x200c1e383c90796) (w 0x21cc01f81bb1082 0x18a446f86270b96 0x1ba4289884f12e2 0x54c0cd82d1033a))) (q (q (w 0xfe3f887a90e1e 0x216c215801d034d 0x237c01f81a10912 0x66c16889710c52) (w 0x1ea40ce81530dd2 0x14419870f0fe2 0x96c19a87f0807f 0x1e40bb8754816b)) (q (w 0x51e29e81748227 0x2ef40eb841b10b5 0xfc0ff822b0422 0x87c26b816882a7) (w 0xa5c243858f071e 0xccc0f48a1708ca 0x237c31186b9104a 0xbb430c86110cca)))) (q (q (q (w 0x20cc3f888c90616 0x54c17941698f0e 0xccc089825704aa 0x2d42d887f1007e) (w 0xbb430c86110c46 0x1f0c0a38754816b 0xd34108814783ae 0x20520a9c03f0d26)) (q (w 0x10ac00e885b086a 0x6761c083fa8337 0x95a0cdc19b0911 0x6741088113028e) (w 0x44e01f884302a6 0x51e1e3819b1065 0x51c291850705e5 0xc0c08985d90cda))) (q (q (w 0xfc13482f28227 0xb8405a8113028f 0x1f0a05ac16910ba 0xaf401f852d18b6) (w 0x54e16c82b68227 0x50439980810fb5 0x5a601f8843026a 0xbfc3ed81411049)) (q (w 0x66e0968225045a 0x5040b48b7d0fb5 0xbcc01f819b104a 0xfc5e182f282d3) (w 0x9520cdc4950422 0x2d43ed419f8a76 0x5a401f81f30412 0x12da05ac8330346))))) (q (q (q (q (w 0x954129819f077a 0x2d60cd803f016a 0x1184231836502e5 0x161448a8a110a02) (w 0x149442d84c5086a 0x67e0d18803140a 0x67c1e781130fe1 0x16b433682ad04e2)) (q (w 0xddc2ee85d910e6 0x75c3e180fb14a2 0x2d40e38cdd0392 0x20cc41288150346) (w 0x51c0cd8169007e 0x75c584403f8eaa 0x44e0ce8692816b 0x3403081d70211))) (q (q (w 0x13242a041098b7e 0x7640984147940a 0x5a61168c1e8263 0x75c4678c4500bd) (w 0xd2c28284d080bf 0x94c0b482fa8337 0x9f40db416983ae 0x1da20cec20903ae)) (q (w 0x5a406683db1352 0x8240ce891f146a 0x252c048876882d3 0x1f941f18314833b) (w 0x1b5c49d8185007e 0x23bc133823106fe 0x1bf45c3874300f2 0x94c0ce80ff0fc6)))) (q (q (q (w 0x5a43e481d71296 0x5a63f584e3123e 0x5a400380090bf5 0x1c3f58a72800f) (w 0x138c12940078f2e 0x1e5c0eb87eb000e 0x71c0eb8cdc800f 0x1e5c1268797000e)) (q (w 0x12a414f88d082d3 0x24520cec007038e 0x1f9c0c68141086a 0x9ac3f187e50e86) (w 0x39c0ce87f3033f 0x95c4cc800d15e2 0xd640eb87c902d2 0x1e5c00381c70902))) (q (q (w 0x5a63cb87eb1392 0x84c0e180ff05bd 0x6840cf80608343 0x2e243e480e70fe6) (w 0x5a448f8c5b0072 0x1c0e3848106b2 0x1e0ce879703ae 0x75c1298269170d)) (q (w 0xffa003c797000e 0xe6264811b0776 0x10f42b98bfb084d 0x21cc48880390fe6) (w 0x1bf40c281790bba 0x1f8c07380ff057a 0x1da4140891f18b6 0x1fac04980910e86))))))) (q (q (q (q (q (q (w 0x1e36b80070f2e 0xe662d8a730889 0x75c00385f91295 0x75c2fc40078f2e) (w 0x1e5c00380791296 0x1c1358796800f 0x1e5c0eb80070bea 0x18609b8720800f)) (q (w 0x8320b4c26102e9 0x9ac641418583ae 0x10ac2978bde833b 0x6865cb803e833f) (w 0x68e23084631249 0x1bf40d3c0bb0e09 0x7061b7803e8377 0xf8c381843d104d))) (q (q (w 0x301a0f0c4270852 0x1a9a0f6c70501de 0xde415141f1894e 0x336c42842018a46) (w 0x1fcc2ce864a8423 0x96c0bb85d90c46 0x5de12c825300f2 0x278c116823317f1)) (q (w 0x5dc0f1864b108e 0x36a004c0090952 0xccc1ca829503d2 0x5640ab845b066a) (w 0x175449e86230fe6 0x10cc21685db0bb2 0x1f140528a51086e 0x20140048851123e)))) (q (q (q (w 0x2cc096878b108a 0x1d5c27f80d3019a 0x119c3258303102e 0x209c0a48735106a) (w 0xc0c19a87f28013 0x188c156827105f6 0x2ce2ee85d90b5a 0x1d5a066c12d0ac1)) (q (w 0x3012069c07902f2 0x9c418040db937e 0x96c12981c9055a 0x177400488d50b5a) (w 0x24c069868f0eae 0x1f1406d80790122 0x215a069c7f30606 0x2354164825b024e))) (q (q (w 0x24c34787570012 0x28d206dc0790122 0x188c42b85d9019a 0x214435383350a1e) (w 0x9544a589bf04b6 0xc0c3f980d301b6 0x12ac42b40cd908e 0x252c42888470a1e)) (q (w 0x2413e82f881a7 0x34c04880930d1e 0x33417f40db819a 0x7240598560819b) (w 0x96c09680db0f8a 0x2ce066800914fe 0x2cc125812904b1 0x205a059c0cd0012))))) (q (q (q (q (w 0x13fc059c0b301f6 0x30143e283230eae 0x24325830104fa 0x331c04981c28013) (w 0xbfc602822d137e 0x8b460240cd8012 0x1f1206dc00914fe 0x1bac0c580b301a6)) (q (w 0x93c60282670fe6 0x29fc06d82fb036e 0x263ab8009019a 0x240fd884708e5) (w 0x3361ff811a8167 0x2b6421a83c70fe6 0x1ec409a80fb014a 0x144400387e500ba))) (q (q (w 0x1d0c02787ef05ea 0x1f9c3f187eb0e42 0x1c8405287e481a7 0xf041de83e081b7) (w 0x1bf400284ab170e 0x1fac3d880db086e 0x13c206dc7e70fc6 0x12ac0ff84fd0782)) (q (w 0x1fcc37e82d900d6 0x1f8c3f58435086e 0x21fc03c84aa824f 0x49c2428677113a) (w 0x2f405f87e500ba 0x1f9c3f5872101b6 0x36e3a1804f01a6 0x2df429b800505b5)))) (q (q (q (w 0x162c2c982310a16 0x49e2508c1f0a6a 0x1262094c08f0009 0x11fc4ed415784ce) (w 0xe1432d86b309ee 0x8a0acc03f04fe 0xbaa0bbc063006e 0xfa0c5c1410616)) (q (w 0x14fc01f41b79276 0x8ae248803e83ff 0xfa0e3c527038d 0x156c01f422f8aae) (w 0x93613f803e8497 0xfa127c559007d 0x149c24a425d8502 0x9864ef803e84bf))) (q (q (w 0xfa133ca03007d 0x103c01f426f90fa 0x9fe50a803e84fb 0x2bc2140cb31007d) (w 0x149c58042898a4e 0xa4e60a803e8517 0x306214acb8f007d 0x30fc01f42978a4e)) (q (w 0xab661d803e8547 0x2e12158cbad007d 0x328401f42bb8a4e 0xb9e638803e8593) (w 0xfa176cc8b007d 0x24b401f40cb8196 0xbce1f9803e85e3 0xfa17cc4d9007d)))))) (q (q (q (q (q (w 0x149c58242a5854a 0x11e023803e862b 0xfa012c025007d 0x30401f406f80de) (w 0x4be293812e8183 0x6c218bc9f9007d 0xe8401f41b18a4e 0xcbe1d6803e8657)) (q (w 0xfa1a6c39d007d 0x149c1ea40298052 0xdbe4f0803e869f 0xfa02ac055007d) (w 0x251c01f409f813e 0xc16182803e86f3 0xfa1becb21007d 0x149c0df438197fa))) (q (q (w 0x7e60fc803e837f 0xfa1c6c56d007d 0x19401f438f8afa 0xe562938b9a80cb) (w 0xfa1cec5a3007d 0x38c01f43898712 0xe862de803e81c7 0xfa16ec2dd007d)) (q (w 0x14dc01f42a7854e 0xdce1b9803e875b 0xfa0c3c527030d 0x17a401f43bb8bce) (w 0xde01b803e878b 0xfa0f6c52703d9 0x5dc01f4127824e 0x5de10b8334807f)))) (q (q (q (w 0x20da10bc2831069 0xba433b40e181c2 0xa0e47f848504b6 0x1c6a160c2c11035) (w 0x119c21a85851246 0x27bc1f1855085d3 0x14e40fd83948793 0xf564b485988797)) (q (w 0x58a1e6c3cd0f61 0x9a45ae4163845a 0xfce430801c87c3 0x101629085750039) (w 0xaea203c329052d 0xca402742bb864a 0x141c1368200881f 0x2aaa100c40f031a))) (q (q (w 0x268c1ea426d97c2 0x141c2cc855d038a 0x2ef41348c6687ab 0xca41ea801c881f) (w 0x9b628381c504da 0x101a186cb9d0619 0x9b418643d584da 0xc34132815a861b)) (q (w 0xca41ea82a7038a 0xfbc3f642658a0e 0x32c40db89a30a26 0x9a400980bf036e) (w 0x8040e282650226 0x164c2a182a704da 0x6de283832907aa 0x1f440f380a50e81))))) (q (q (q (q (w 0xa7c011871f0f9e 0x9961348b8a83cf 0xca136c1fd198d 0x135428e430d83f6) (w 0x133405f43d5838a 0x1f5c5cf832518d6 0x2f0c186823487df 0xfbc28980bf04d2)) (q (w 0x72186c25f053e 0xfbe20285231656 0x144c05f8269020e 0x2142083c507038a) (w 0xcd4163825b07de 0x270430886230d5e 0x74c39787ed0612 0x80428381c5020e))) (q (q (w 0x1f92083c30d036e 0xe0c2cb406180c2 0x13241fe81c70be6 0x74e28381c5081e) (w 0x164422f84870fa1 0x21cc46f856f0a86 0x1f2419986270c52 0x148426287dd09ce)) (q (w 0x86e10d881a861b 0x184446f89c1090e 0xa1a1c1c6230c52 0x1f943908487026e) (w 0xa1e1c1833302be 0xb1c09bc137104d 0x16cc4e0806100e6 0xa1c2f084870cee)))) (q (q (q (w 0xf1c186845f053e 0xa5c181822d07f2 0x41c0db81d30576 0xa1e14f85070402) (w 0x206a1c1c6bf0add 0x185441387e50b02 0x8c14289c112e6 0xc3414389fd0a86)) (q (w 0xfe429083c7098a 0xa5c15d8303045a 0x141c14f810703a6 0xe0a083c1b70402) (w 0x4dc39a41d3858e 0x64c00e413783a6 0x92c1a64287873a 0x85c14bc9a3090e))) (q (q (w 0x85e1e38735104e 0x74c3f2805d052d 0x6dc10081c5042e 0x148c1e38521098a) (w 0x1f9a02ec1070a0e 0x131402e883503a6 0x17610085070a42 0xfcc28383f90561)) (q (w 0x41c0e2805d073a 0x34c28885fe80bb 0x8040028117036a 0x8c1b08269017e) (w 0x106423e81070562 0x17411685970b26 0x34e14f81b70a0e 0x1314069813700c1))))))))) (q (q (q (q (q (q (q (q (w 0x41c15882010a3e 0x164c20c847d074a 0x1741168597036e 0x19cc0e9405d8a0e) (w 0x26e42cb87dd045a 0x19ca069c2010a0e 0x1f743ec81d304ca 0x2e2c0e98856826f)) (q (w 0xe94266851f098a 0xc942c9841908fa 0x6dc1008507026e 0x58a09bc05d01a6) (w 0x92c2068bd3062e 0x34c09b836108fa 0x34e02e8107036e 0x106423e836107e9))) (q (q (w 0xc942cb84cd0b26 0x6dc28380d30f92 0x8b4143405d80ba 0x141c02e82b101a7) (w 0xf1c471405d820e 0x34c27385230666 0xc9428387c90fa2 0x1f403040d3845a)) (q (w 0x85c2d9887305d6 0x34c24386770ce2 0x9c41e3820108be 0x1484262840d03fe) (w 0x148c1d2847d0046 0x1644592822d036e 0x1742a181c50a0e 0x17aa030c29f020e)))) (q (q (q (w 0x8c03085e10436 0x11f420681ff04e2 0x34c1168523074a 0x141c2c8845f036e) (w 0x41c02e8543164a 0x8b4143829f0402 0x41c02e8543164a 0xd845c5899480bb)) (q (w 0x11f41d2852304d2 0x6dc2cb85930832 0x141c02e83030562 0x13bc42b4061820e) (w 0xa7c011896b1716 0x148c134806108be 0x106423e8361074a 0x165c2c982b10a86))) (q (q (w 0x6dc083805d0606 0x148a02ec5070402 0x492030c505079e 0x15740c9898313fa) (w 0x1f641d8061097e 0x15e463f85070a41 0x17463f407d80fa 0x745c5807d0f7e)) (q (w 0x9a463f407d909a 0x1f64268b8b00fa 0x34e0028129153d 0x2bc056806d0365) (w 0x14c2057c26b153e 0x18ac4ba833305ca 0xecc33b866d09ba 0xf8c2c28a19068e))))) (q (q (q (q (w 0xe9c1ab4107886a 0x2f400341378896 0x195422f82f6800f 0x64e134811a82c7) (w 0x196446f848503d9 0x71652f8834836b 0x74e31586b91531 0x147c25083b509d9)) (q (w 0x12f2100c4a50946 0x20fc287883b0772 0x128c28f84a10402 0xacc1ad4201894a) (w 0x24642b942178eb2 0xe4c243421b884a 0x21ac0a087888497 0x886110885e84cb))) (q (q (w 0x1eba143c86d0fe5 0xd5a14bc7b704ca 0x80400842b18402 0x3e100800e8023) (w 0x2d5a005c2010015 0x80457d430d8402 0xd361008aaa862f 0x268a1abc2010d4d)) (q (w 0x8044e9435b8402 0xe0e1008c4086c3 0xc7a1c9c20113c5 0x8040d5431f8402) (w 0xe9e10084728357 0xc3a035c20100d5 0x8041d4430f8402 0x15e10080568753)))) (q (q (q (w 0x225a1e7c2010955 0x80424c43ef8402 0x156100805487e7 0x2021fac20107f5) (w 0x80400940818402 0xfe6100851c8027 0x4921fdc2010c79 0x80407141258402)) (q (w 0x56e100815a81c7 0xe82202c2010b75 0x8041d643a18402 0xdce1008372875b) (w 0x46a203c2010be5 0x8040ab411b8402 0x44e100811282af 0x33201cc2010071))) (q (q (w 0x80409b40cd8402 0x64e1008192826f 0xe32100c54303fd 0x197c138830103f6) (w 0x96c2df832a8603 0x188c19983370606 0xe62180c3011202 0x152a0c0c18101f6)) (q (w 0x13245928405183e 0x32e11780cb003a 0xe5c08785f10221 0x2e2c2898ae48657) (w 0xb9432f438d817e 0x8661628c8d0432 0xc9c528812d0751 0x1f2c4038723113a)))))) (q (q (q (q (q (w 0x1194233865b1716 0x1e840c785d304ca 0x1fe43fd87f701f6 0xcec19c87e10e8a) (w 0x2e8c0924399867a 0xb1418943a99142 0x1437f87e1017e 0x1e43e5812d0752)) (q (w 0xce42af88ab14a2 0x1fe41cc8801067a 0x174c32d889d0c56 0x1f82189c7f701f6) (w 0xc4e3fd8313031e 0x27d412d83030225 0xdca089c2c7066e 0x11721b9c22b151e))) (q (q (w 0x1d121ccc33d0676 0xcec21743138626 0x143c400440d867a 0x96c19b87e0881f) (w 0x15cc1e384c50a4a 0x18ac33686a90912 0x10d4211865b122e 0x1522208c33d0672)) (q (w 0xe643a24419922e 0x107628987988837 0x108619e83390c0d 0x20021e2c3c50c41) (w 0x13f446544299716 0xe9c111c223085b 0x119452643a7885a 0xf1c3fd8199081a)))) (q (q (q (w 0xb6408d80cd02de 0x99c1bc8165100e 0x1fe418987b30992 0xcf419d824a82df) (w 0x2c00786208333 0x201c39184c30022 0x1fe422f846508ce 0x92e0c78744801f)) (q (w 0x1fe43f0800f0332 0x10820ccc3c70ff6 0x1fec217c40d127e 0x92c2084439900e) (w 0x1fec2148039057a 0x1fdc18987b30fc2 0x1a4a125c16f100a 0x104611589af0026))) (q (q (w 0x6643fb824b0872 0x5be3fc816f100a 0x159c13f424b86e6 0x59a1b9c16f0502) (w 0x7f4090811f078a 0xb7c3918229044e 0x1f2c0188311183e 0x1ecc0f987f90676)) (q (w 0x344164411f8626 0x75c01c811f04c2 0x1ecc1b9858d1716 0x2004403816f0626) (w 0x307c14940d18496 0x23ac20687fa823f 0x47c3e588c10c46 0x94c15e825b04d2))))) (q (q (q (q (w 0x1ecc3f081d70072 0x2e2c40387f90626 0x334125880101a2 0x11944758a5481a3) (w 0x3441e387fb081a 0x5bc21587f9100e 0x38e1ff80e281a3 0x66428f850700a9)) (q (w 0x27f41d0411f81a2 0x112c5ad84150826 0x664071811f0996 0x73a068c16f01a2) (w 0x2b1c2b986a105a6 0x245c33f86a90966 0xce421a84210cae 0x1f841a28001067e))) (q (q (w 0xcec23c40e38626 0x2c7c37f411f867a 0xc4c3d9842b086e 0x3c08f82988243) (w 0x38c402822f0242 0x1ff41a18339098a 0xd0400180010ed6 0x160c06887ff0ff2)) (q (w 0x124c140827e801f 0x38e1bc822f061a 0xc7a08fc40f0ffd 0x38c5ce811f09f2) (w 0x8e43fb80d1001e 0x65c0de400f8ff6 0x66c39187cb0242 0x164c1d2834d0a6a)))) (q (q (q (w 0x1f8419e8aef04fe 0x1fec3fb80d10ff2 0x3c28283510696 0x38c117830e81c7) (w 0x3e068800f0696 0x13d41c38b690561 0x93c2c483a706b6 0x10bc47588050d72)) (q (w 0x1fe43fd840d08ca 0x48414c40e38a86 0x10bc33188051222 0x200407187fb081a) (w 0xce400788070a1e 0x43b587fd0686 0x1fdc3fc83410006 0x1ffc20e80d10ffe))) (q (q (w 0xb640b2400181a2 0x10ac21b88050dfe 0xce43fb84230842 0xe18987b3067a) (w 0x54a007c3090265 0x201437f812103e2 0x7440d8842101da 0x1fec5e187f90fee)) (q (w 0x2004000825f0e8a 0x1ffc28987990a1e 0x1f2a068c3130f66 0x1fe415e841b09be) (w 0x1f843a2818f056e 0x9c418987b30ff6 0x18ac49e86990a62 0xcfc068865b0ca6))))))) (q (q (q (q (q (q (w 0x143c4008001067a 0x3463ff85130f32 0x11943e58565100d 0x1fe43fb82650d2a) (w 0x20043cc80d101ce 0xcec19c850f0a26 0x1f843a2818f067a 0x412f87ff0ff6)) (q (w 0x198c488800281a3 0x1fec3a2839901c7 0x47e3e587f901a2 0x1bfc58383c715a9) (w 0x1d143fd8339000a 0x60a090c23901a2 0xc9c096813395be 0xba421a8723089e))) (q (q (w 0xcec19c8121100a 0x1f843a2818f067a 0x1ecc01687f90ff6 0x408f87f70626) (w 0x201c071840c823f 0x3443fd87f9023e 0xa071c2390852 0x9c4298869d0cb2)) (q (w 0x1fec000833d067e 0x7940bc400181a2 0x47e315889d066e 0xaf408f865b0005) (w 0x448f8c5b01ce 0x1fec3f08745031e 0x1e6418987b303ae 0x6ca000c0d101c6)))) (q (q (q (w 0x1fca001c27d04ba 0x16dc3fa8173045e 0xd9425683df08c6 0x284421284850a02) (w 0x1f8c21b8915087e 0x176443989110cda 0x50443582f50bba 0x34600087ed0fca)) (q (w 0x9340a481b905e5 0x2e15683230016 0x13e45de82bb063d 0x4865d183f281c7) (w 0xb8414289fb0271 0x5264fd81748273 0x572051c22d0145 0x5220a9c0e70572))) (q (q (w 0x268437d41498282 0x19dc3158a25066e 0x118452941678a02 0x1520b7c00108c6) (w 0xa740b7416182c2 0x12242b9810f06d2 0x20dc0708375090a 0x3862b4810b1092)) (q (w 0x214a0c1c1910d5d 0x2e2c2898859054a 0x321c01141918472 0x90419b86231202) (w 0x65e07d8263048e 0x66617e8ba306ad 0x124c1bd83610a05 0xb9c17888c7075a))))) (q (q (q (q (w 0x66e117839d0702 0x90c0d8c269099d 0xcbc19180548367 0x285c26b85fe839f) (w 0x23ac33b889d025a 0xaf408f41d18cda 0x31f43a081d70072 0xb220f2c7d91716)) (q (w 0x150c0f2837d157a 0x163c2c483030616 0x1aec33688eb0cee 0x7441c741f18cde) (w 0x119400380bb03e2 0x24dc11d80be83a3 0x96c0f4821f088a 0xc2c57e8aff057a))) (q (q (w 0x7c424e81d103ca 0x1c05d8465053e 0x74633b85b30c56 0x2f8c066c3c70199) (w 0x2ec0e88485090e 0x3c205dc465000e 0x124c0a2803f0a1e 0x7461348522807f)) (q (w 0x79628980bf09fa 0x10b2078c0f11021 0x144c0f280bf076a 0xfe02a803f01e2) (w 0x10b40f2c3c1079d 0x57e15e815e83d3 0x294403c812d0751 0x2c8c05f41f1968e)))) (q (q (q (w 0x16120fec33709be 0x22242b8421f910e 0x254478800e844f 0x27d44318b46801f) (w 0x8a60768194812b 0x1404148836902dd 0x19b42b88573090a 0x28a42ee85d910e6)) (q (w 0x18ca11dc1751422 0x41a442418002 0x92e0008636848f 0x18e2129c0011249) (w 0x42cf42618002 0x9f60008af884c7 0x5ca13fc001068d 0x461541738002))) (q (q (w 0xa4e000846c8503 0x7da14cc0011761 0x403441f78002 0xa9600083f680d3) (w 0x7aa062c0010189 0x41b341eb8002 0xaee00085e28573 0x68a0b4c00102d1)) (q (w 0x408341a38002 0x6000832a820f 0xf2005c00b06dd 0xb8403141df83be) (w 0x6a60d4806285cf 0xfa2179c30500c5 0x4ac0bd40d781ae 0x7b60f6880a82f7)))))) (q (q (q (q (q (w 0xbf607d83e714a1 0x20e2c380830ead 0x2119c2330999 0x98c12943058596) (w 0x94e154854704ea 0x9341518065056d 0x25b409a85d684eb 0x15c2151c7371052)) (q (w 0x2a7a186c2c7168a 0x5a2187c1d7011e 0x44405b84270036 0x18342e685b10cb2) (w 0xa6200dc0eb0cbe 0x14c08880b7002e 0x5c23182a4816f 0x43c242848906d6))) (q (q (w 0x18342e688df0222 0x1e9c1548a2900a6 0x20b4c0eb0312 0x12142448017027e) (w 0x237c0888175118a 0x3ac0c485cd0b62 0x118c2948a18802f 0x98c123827b027e)) (q (w 0x3742e185c50c02 0xdc400c80b90812 0xa440c48111021e 0xda412981f68033) (w 0x122409f801f08c6 0x19dc0ba88c5090a 0x642e485cf0bb2 0x26342b982ab0522)))) (q (q (q (w 0x5a400b86b10c1a 0x66221818901d6 0x1d0200fc10b0151 0x13b205cc7c9031e) (w 0x165c15940eb983e 0x42e116823108be 0x626112822d05fd 0x5c20c7c3c71521)) (q (w 0x9440cc41f784d2 0x2e43e840818102 0x95c00982588173 0x8b601680308333) (w 0x12241b280210185 0x14c07d851b16da 0x237c32c809d16e6 0x14e139865f0c1a))) (q (q (w 0x150c3078a2703fd 0x27624284ef0cee 0x18ac2ca830313e9 0x122444186770a86) (w 0x206407682a28463 0x1c22128c7590e26 0x83c6418401086e 0x122c2768144841f)) (q (w 0x1154295837f09ba 0x23ac380870307c6 0x1c14243866d12ea 0x10ac00e8be2828b) (w 0x96638280e504a7 0x164c09382b50559 0xc82093c3810a6a 0xc2c1aa866501ce))))) (q (q (q (q (w 0x77213dc14106a6 0x2ac36340418082 0xa3c12d8099078e 0x23ac315866d066e) (w 0x1af422c80790cce 0xaf43848b93025a 0x1c042bd857f0092 0x6ec37887030e0a)) (q (w 0x12601780410dfa 0x1c2402b81431725 0x1242a188f70dde 0x1bf413d814f0082) (w 0x2f8c215802f0376 0x96438284650b06 0x1bc4381870107c6 0x10ac16d857e8093))) (q (q (w 0x3224291409997c6 0x51438483c70312 0x53c09680990a86 0x1c041f185d106aa) (w 0x57412c870508ca 0x6ec37887030092 0xfc58b86fc8093 0x964382870308ca)) (q (w 0x2ea04ccbe30092 0xfe01b803f0456 0xd6c07883e102d9 0x15fc1278be30992) (w 0x1c04055c19f05b6 0x2640a7803f00aa 0x10ac38182590e0a 0xfe0dd804917c6)))) (q (q (q (w 0x18c011892b0309 0x23cc0d4850c8093 0x15c171409980c6 0x15e03180230352) (w 0xe74078c22f024d 0x5d2093c0630ee2 0x18942ed8333021a 0x73c0aa831b03f2)) (q (w 0x1f8c1b68747005e 0x9343b88b93025a 0x49c07280630046 0xfc21b880917c6) (w 0x49e0658492821b 0xe02078c0f10775 0x8bc0148329024e 0x12466640298776))) (q (q (w 0x19241928099017e 0x126011802f00c6 0xf0412f84ed1999 0x53460789bf016a) (w 0x8c0fd8c5305f6 0x26603187711726 0x204c4a4820f0db5 0x2fc5c5851300fe)) (q (w 0x6a40aa831b0132 0x3940208b93025a 0x1f8c01787470092 0x7c01180630ee2) (w 0x7e01f8be3086e 0xb4457e818308e9 0x90416685ab0cd2 0x17641c8862304c2)))))))) (q (q (q (q (q (q (q (w 0x3b4132886b06aa 0x188c0bb814880ff 0x21ac03f85d9060e 0x20ac3bb87e70152) (w 0x10ec03fc74b01da 0xfc40d83e30862 0x174204cc01f1016 0x2e4c096806712da)) (q (w 0x2a463b82530082 0x206c1f18be3005e 0x202c01f874b01da 0x2d600f80990fa2) (w 0xc54181832301ad 0x31dc06bc74b022a 0x7c04c87d1016a 0xbc4014815e803f))) (q (q (w 0x2bf4534818a8053 0xb341f28029106e 0x20ac14f87e700fe 0x176c3098055042a) (w 0x3b443585d90c46 0x1d2c3e8881b1016 0xa42d4883680ff 0x21ac2ec86230282)) (q (w 0x1f4440d880b01da 0x1543a5807f0f72 0x434405843b0862 0x7c5f1842b007e) (w 0xbe42ed40298152 0x4b44b6850913de 0x202c126836f0016 0x202a03fc8371036)))) (q (q (q (w 0x3c408a807f0156 0x4343a580290856 0x7c5f18055007e 0x12bc02d401f8152) (w 0x1c64413402985fa 0x30242328b90807f 0x15c392407f9032 0x18c3a3802d032a)) (q (w 0x2e2a04cc8091016 0x71c409825b00be 0x18ac5e98337199a 0x2e4418186770a86) (w 0x1c942338941090a 0x26401680e700ae 0xb54031880900fe 0x15e40b880b0fc6))) (q (q (w 0x236453d827101bd 0x4b422f81c50e6a 0x1a6432a82c3050e 0x194c076889d13de) (w 0x209c0c387570cb6 0x17e00f8057106a 0x7aa03fc3e302c5 0x266315889d0b9e)) (q (w 0xcb45088677027a 0xd642408b8a8157 0x13e421381c71046 0xf1c2a48a41122e) (w 0x20743a487cf0156 0x1c16a807f0ee6 0x34606887c8816b 0x13e430140df8e86))))) (q (q (q (q (w 0x1d243e782430156 0xb5403f8773103a 0x16d205ac0b501be 0xcc42388917078e) (w 0x39616a801f0e32 0x3943e782771051 0x342078c01f05aa 0x2d40788743000e)) (q (w 0x130c5c040b5803e 0x1ce4254810708be 0xf8c0de87150e86 0x13e430240d18e92) (w 0x34412f831911a6 0x9dc3ac40d18e86 0x31f43a182d501a2 0x15c02f80b501da))) (q (q (w 0x2c4427840b5803e 0xef41da83d71686 0x34607184f91482 0x47c1ac865b03c1) (w 0x208c5c581d70902 0x38e00f80d1038e 0x90c410856516b9 0x1fc3a480e304be)) (q (w 0x1592071c01f05aa 0x1c17a80bf04be 0x7c02b80e3017a 0x27ba071c0b500be) (w 0x22742e78563016e 0x20a44ee81ad0d66 0xb5407287730e92 0x1443fa40b7803e)))) (q (q (q (w 0x15c07180b70fca 0x2d4170805f003e 0x2e2c584888e81c7 0xb41708753040a) (w 0x41e1da88d281cb 0x13e40688a4104be 0x263c1598b9081a3 0x1d0c16a80e501a2)) (q (w 0x15c07180e701da 0x2d605a805f003e 0x109409f80990cb5 0xf8c07683c905aa) (w 0x20ac40d874b0fce 0x15c02f80b50eee 0x45c0b44057803e 0x4b43ee88d904e2))) (q (q (w 0x1cd40e28a5110d6 0x196c0528655113a 0x1f140c3875701de 0x7c41388450f16) (w 0x152202fc0570046 0x31940558901078e 0xee420c841e8133 0x71c12188ed06b2)) (q (w 0x1edc04c87cf01a2 0x1fc3b9881d0e92 0xb8405b40998046 0x7c043809901e2) (w 0x6204cc15d0046 0x50424d82970ec6 0xb0c1e4821b08a6 0x14a05ac3e30caa)))))) (q (q (q (q (q (w 0x237c0da832d072e 0x1edc3e78c650c1a 0x14e05a8773103a 0x1d243a085190e31) (w 0x62029c0530e7e 0x1d9c3d887e90586 0x6205ac7430fca 0x2d205bc78f1092)) (q (w 0x26408b805305c2 0x15c011801f02ba 0x7ac3f3405380be 0x196c31185c9113a) (w 0xb2c0f6813f0bca 0x1ee41e480a702ba 0x20ac40d874b106a 0x8c00f80530eee))) (q (q (w 0xcba029c0a900ae 0x3642804057864e 0xc1c1f8810e80bf 0x9e42e282eb01ba) (w 0xe5c300824704c2 0x12140d183df07ca 0x19b41b28425059a 0x184c2e589110c46)) (q (w 0x17742ec84971422 0x1f7414381410bb6 0x1fcc3c58845053e 0x1d5c41380ed032a) (w 0xb40dc838e8133 0x1cd404c80a7806e 0x205c3ab80ed032a 0x3b406f4099904e)))) (q (q (q (w 0x2d603180070e86 0x36611581070821 0x20f4435818f0155 0xb545c5838d0f06) (w 0xe616f803881bb 0xe343ec80ed01b9 0x18c00f80391716 0x2e2a06cc0d901bb)) (q (w 0xf1c20888230072 0x1d243e780ed0156 0x18c06c8773103a 0x2ada06cc2d5003e) (w 0xcb418186770c56 0x29041e383d307ea 0x2a42071c2d509f2 0x21ac0a080f18dee))) (q (q (w 0xc6411a80ed020f 0x90a086c06301c6 0x18c06c810d01c6 0xee450540d9803e) (w 0x19c4137862b10e6 0x47428084c50cee 0x3c4080410d85aa 0x2fb4076810d0246)) (q (w 0x11ea078c063003e 0x4742808101895a 0x85a08ac7d70fbe 0xb540318115020e) (w 0x3b410b8c7c822b 0x3c406e412380c6 0x2d406c8123022a 0x37600f80530132))))) (q (q (q (q (w 0x158c21380210001 0x2a4448b85cb027a 0x188c3138941076e 0x2ac57e830b078e) (w 0x20743a487cf1052 0x36409180dd0ee6 0x26403180b505aa 0xb22000c053003e)) (q (w 0x2e4450c854307ba 0xa8205ac467026a 0x15c19788190606 0x1d1c16a80b50e4a) (w 0x56205ac7e31012 0xc0c03240d985aa 0x38c23380e51282 0x36401680570e2a))) (q (q (w 0xc0c197871480cb 0xacc3ac8941035a 0xb5406c874900ca 0xbd2032c02d016a) (w 0x1c05f800b0412 0x403280bd01b6 0x600f80530132 0xd6443989cb04dd)) (q (w 0x50443589150bba 0xb54405874b01da 0x2e40d87e7106a 0x504435828d1229) (w 0x202c417874b01da 0x2c01c896a80cb 0x14c00f87d100ca 0x206c3f3883505aa)))) (q (q (q (w 0x3643a5400b8002 0x20d440580530016 0x605480010fce 0x2142005c22b11d9) (w 0xd640e484b10342 0x1d5c0a08a3106ee 0x96c1224065904e 0x18a41bb839b0392)) (q (w 0x1d5c00b814100ba 0x217c03288571716 0x1f143ee80ef00be 0x7c41388450f16) (w 0x4043802300a6 0x2660a8801880cb 0x1d8c3e981e70e82 0x17402a40b58f5e))) (q (q (w 0x17c083873f0eb2 0x21c00f8065016a 0x176000815d00a6 0xb942e583051281) (w 0xaa40e68627004e 0x245c09e82190556 0x2a442a48a511202 0x1edc3e780ab078e)) (q (w 0x1743b9881d0e92 0x21c011801f02ba 0x155202ec0650002 0x121404e866d07ba) (w 0x1a1425684c680cb 0xf7c231824b02e6 0xd9421284850a02 0x284443989110cda))))))) (q (q (w 0x5042ee85d9092e 0x1edc3d7873f10d6 0x27616582d70f76 0x177411d8873093d) (w 0x5ba055c86b0282 0x127c4ed829d06d6 0x43c08884850a02 0x245c2e7866d0d52)) (w 0x3bc0e68a070cb6 0x1b3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136351724011545),(1,68312167945452498931728498),(2,1425561),(3,15503646784),(4,1116995523670524024),(5,4766938245002585091763329097457686),(7,29318849468124207614500886),(8,1409171),(9,1450155),(10,1121530462466408600),(11,71281879755114352782148243267682295833),(12,164713282907300581937537245383196120678425),(13,1003653327783565184292127319654322263709417497),(14,16980582616),(15,1245273),(17,1491030),(18,1099002566376079474),(20,10505725098022843752266862011004689251791003705370),(21,1058448728380383377),(22,12550856839),(23,16711606407),(24,1053944579668435079),(25,1035927981665935530),(26,14564114486),(27,124257364795506),(28,1117019713463247000),(29,69517846773262505013010464),(31,103372307702606537484328982),(32,9298280512273448853638),(33,86443951878440389670305818),(34,1135035756072149085),(35,8338757084265414074482),(36,139104932438102),(39,1277985),(40,309519770017737215563647942678),(41,136349643333657),(42,1409138),(43,9334894775043202531442),(45,2332739577330310856679650824142879),(46,74960263689502902821584921),(47,309514329630174497402702463008),(48,16980222128),(49,1523798),(50,164715609056295690488480747563534778572822),(51,842259452384034912),(52,143611321533501596293037899782),(53,12349530284),(55,9335151508811345649778),(57,9150404801458388541468),(58,824242854582894622),(59,9298194897145512566875),(61,1058442131310518414),(62,1139547610627752038),(63,344385862230143264171385650368692571340822),(64,6899875013320265408666),(65,74960115845328837609259038),(66,2515266397298923009770605854867484),(67,1116992773347090489),(68,139102986330284),(69,435807790716356108556700885127),(70,1040442028130091145),(74,299607786041985620508739362830),(75,139103993299061),(76,213717433028266750145567800494174752727065),(77,859166961513258265664530341919),(78,253200323380536165343366601996387511115798),(79,8670816494188309299314),(80,1042415336882693115867868577814),(81,15772131501),(82,29319808829440772280672285),(83,102816619405426),(84,1245217),(85,164715609056293214607369159134857245483030),(87,515035952750991587235421364366),(88,842259452384034849),(89,136351992635512),(90,460568705203502892923161608217),(91,343025231344652387281787569148786353864729),(92,12482723873),(93,579425760603833660335813566555),(94,12281446447),(95,1425454),(96,1058472919582482546),(97,2028471242300489109506482273075206),(98,1012721392360838498943123038222),(99,767609265763023917067901599775),(100,1409114),(101,1139547610426081394),(102,16711999569),(104,5132031518064083442999948814516256),(105,11141324945),(106,849264650346164774728439889952),(107,6899902033817511026784),(108,164715609056293214608402239853931062886425),(109,1278016),(111,69520097253520947873521686),(112,34349213789589285292483401352783769635786288472086),(113,5132031498115921854045289678372889),(114,1053945129424044062),(116,127248039242166956353658935),(117,15772237996),(123,309512515282083774287235506198),(128,13023874250630572466198),(130,12215058583),(132,1040428282691117195),(133,97318389653534),(134,319903808899661261505333030677839809347609),(137,96723400680084068257685536),(139,136351656902713),(140,779210707002597518),(141,16711999660),(142,309521583664748077784295014425),(143,1072108970650359255324858507286),(144,102816082509966),(146,1409191),(148,10268844175),(149,102265050619931),(151,8486340044604436758643),(152,8671010148973494280327),(153,71031328720404924974973062),(155,1040450825162916016),(156,47150320839994852866514966),(163,1121523315976306831),(165,15705358432),(169,101166211072023),(171,97318524297358),(173,1139527267380592797),(174,12215058455),(176,1058470169796796530),(178,136904701575352),(179,30908242676918713102727459530913218592),(181,2398328957001978265617),(184,139100033491101),(185,7626493056676983223126425174900808),(189,708157924237167049704187617294),(191,15435874337),(192,26296534919090934823247901),(198,1179681),(199,86744892065776782788526105),(200,9298280509520709828655),(201,136904701255855),(202,3579078226246335963158),(203,450636470834783999648929677343),(204,11745411214),(205,9335174024060435013746),(206,15570690193),(208,1058472919313989746),(209,14315123814493904920648),(210,100061598179351),(211,83567246057496),(212,86322065752150),(213,12550766748),(214,4612122915974116999197),(216,1058472368484507821),(217,1035927981598810202),(219,139099832033335),(221,10200817688),(222,29319808829438023770046493),(223,1135044010865786995),(224,1032479775902164654429017956383),(225,95117554827398),(226,138555109081181),(227,15705333875),(229,1032479775976032704315389599826),(230,12618009843414642122777),(231,842273746169413746),(232,129756332155053),(233,8783303496237146274366720655712288),(239,569512266614744402236087009415),(241,126456052375686),(242,15772246191),(243,837755300718526519),(244,15772016813),(245,29233222134314316329594321042099601097795785900042),(247,15704883306),(248,708172733763010338040922243103),(250,138554170458236),(251,139099966382237),(254,67132504740099759552015212288579747872),(255,134154512908402),(256,115460667252850),(258,128655142739998),(261,129207784300683),(262,1121499123901980838),(264,136355147202680),(265,1053944578930204810),(270,102816082534430),(271,10588976087196683132960),(272,138555109113945),(273,129206173687978),(275,1400686012351053880),(276,29319808829440770670043161),(277,129208120270962),(278,128655142805639),(279,139104933027954),(280,42041297796421577053251128640680681504),(281,130304678682797),(282,128658297012282),(283,128658296766492),(285,1349350269887736214376938461898709597021224982),(286,1544764912113598486),(289,15705358426),(292,136351924822074),(295,136905641074802),(296,9297861658262689964064),(302,100617327632498),(303,15436898419),(305,1751918947952836614),(307,1121523315305521266),(310,96768768712843),(314,846779546632380530),(317,3711990470286728560539865455001631),(318,14942272545964605792262),(319,19109802627395240610011181250072821792),(320,15089589791726120427526),(321,29079742750146929419105613692732178458),(322,10469466139),(324,6863013045421294633075),(325,9335169523209788039283),(329,15052993577442286829597),(330,1135043460707270770),(333,1121525515335082129),(339,1139527816330846322),(344,14228750536),(345,16912195614),(346,1941675),(348,3166841946426044148029137236295895989476368410),(349,47688082829932397421023843468236267546),(351,37783211944481459865616416),(352,136345482371159),(353,284755528844466903997535723542),(366,309519467786282299260091490318),(371,704571),(372,299616249703454172813558284317),(374,8670816494190054449266),(377,95115406917679),(378,15705358400),(379,42041297796418856933272514776873041942),(384,2575990630720790962240843792506959070314627103),(390,7626953570371634206016490975977494),(391,127005875363985),(394,846779546498056307),(395,136903761952921),(396,15705358366),(398,737313),(408,284755528844462396549617623062),(423,9187518981388161622131),(425,12765561280206010277919),(426,27808651527885493341773846),(429,1736913),(430,15704342561),(433,2398346975798534291481),(438,704545),(443,16926990787607296603275286),(449,101167352086678),(450,1072112597870639041122626953241),(452,9334894770645156020338),(454,11677876254),(457,12282331286),(458,9334894774494520754291),(461,96723215973969593341706272),(462,1139547609687761010),(463,128655075106870),(465,69823841845915484492710030),(468,1058448728514576526),(469,6899875013319594303622),(471,96720965439677298989531168),(472,16643981345),(473,29319845736440270149992480),(475,19647258430245742634549270),(485,9334894774494654521398),(486,12214255649),(487,15772016782),(488,4685689757393953241241532473016346),(490,1139547610694828205),(492,34760011924706101771714630),(493,824254950485975175),(501,824242854582894678),(502,1589874576673144864),(503,14228791441),(505,11745460366),(506,1139539912368390332),(508,139104932946124),(509,102815746990219),(510,136904701354157),(511,136904701509805),(513,102816081518622),(514,127558181658824),(515,1139539913911894204),(523,1121525515335106733),(527,12618392664777339625542),(543,1540294300385411094),(544,842273747243294867),(546,1040432681274704047),(564,15839133841),(576,1040455772025577647),(577,12765664862997775466522),(585,15705358563),(602,127555094290574),(604,136352797950119),(609,139102986281117),(614,103366643802285),(615,8671005642625155195053),(623,96722736381154319414001696),(627,1116994974383554617),(628,8744815151213257777294),(629,284753715345052498618726211606),(637,8633778846318163386395),(640,12987070831177367224352),(650,213862125977646),(665,1121523313359052973),(668,12215222326),(677,136904701657289),(706,12987052816778924843040),(707,136351656124446),(717,136904701222993),(720,710652844971044110869247524896),(722,14315123789751604543522),(723,96718677800160054364004384),(724,37782473903561930608689177),(726,3449143),(728,3514655),(732,1035927976699158551),(736,64475265903537215234865257122017591328),(741,3449113),(742,3514649),(743,3547417),(744,27808651527870649867649046),(746,3416349),(748,3383583),(751,37782510941170765541007391),(752,136351656443961),(759,1035927981665894553),(775,3547447),(789,3547457),(810,284755528881373903497283764246),(833,139104126099486),(836,34760011924706101771681818),(839,1116972981198831736),(861,3416445),(866,4612122915974116933661),(890,684627416971264024),(900,11543969816),(908,12618090910408166268950),(909,12618090910408166268998),(926,138553901154351),(946,12483657786),(957,86441553801710807428620317),(968,16912842876),(974,284753715345052483775252078606),(1073,2629919),(1075,129207784300574),(1077,10551947470165694996502),(1081,3449209),(1085,837722313356206107),(1089,36574286124865180886564896),(1091,2892063),(1092,3088695),(1095,6457108103609828458526),(1102,3547423),(1104,1058448728514674830),(1109,86441553801713007995387935),(1110,708131022280062442320593084447),(1129,139103993348298),(1132,1139513522008596634),(1135,3514721),(1141,3383643),(1142,571996609764109550677930729494),(1143,129206173704365),(1152,3383607),(1160,3449175),(1162,26599578080260235488083990),(1163,3383639),(1168,136351656386614),(1189,1040432130981970062),(1190,1035891143059628115),(1197,85768349671451),(1205,15704899680),(1206,16912711773),(1210,3383667),(1211,9335174018565091754189),(1214,1135035764528513196),(1222,13872496542762679066649),(1230,299610809352780439751368302624),(1241,849303339624973870246088081440),(1247,103915594293390),(1254,1396207697464320022),(1258,1040432681274695830),(1271,10551929440923711389721),(1282,136904701509808),(1288,29319698112917294823981078),(1292,29319845736440270149648410),(1297,57128644878783260614418486),(1300,16926990841650492131721238),(1302,138544975421470),(1303,26599578134303431016497166),(1304,26599578080272879938953242),(1309,11812593836),(1312,71334297747781722267123744),(1320,10551929453568162258970),(1323,127008761045127),(1342,12618009843415447429145),(1350,13651113095330674655303),(1351,15772434637),(1352,86748101947868244244430873),(1370,96218677125262),(1376,11806479223652350337056),(1380,76170960756886063776391339),(1388,29319845686869884500394006),(1389,139103993274569),(1414,1139539913106366621),(1415,139103993200745),(1419,616563959642325039907743424544),(1421,29319808829428677921341469),(1422,10551785325185745502233),(1426,139104597016749),(1443,10551929453568162258958),(1448,96218878656654),(1452,11437499272096421175334),(1454,1425511),(1458,136904701657254),(1462,12617969311018801094687),(1464,129207784399021),(1472,1409054),(1477,1425515),(1481,102816283992218),(1486,1139547060603052205),(1488,1139539913509036205),(1492,9297978721614351261750),(1495,1058470170803527855),(1501,11879702558),(1505,129207784300717),(1506,1053968766440915078),(1518,139100033490974),(1520,16712040649),(1526,129208119345182),(1538,16644407416),(1553,9150404784419448447030),(1581,1040432681274720431),(1586,11437499272096421175318),(1589,15705358383),(1593,100065758928919),(1595,1409120),(1599,15436447846),(1617,1067480117562171565),(1618,8744693534779314937998),(1628,837770698042949747),(1638,15705358422),(1646,1040455770549117094),(1647,136905574113464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2074842 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1ec405a80ab0e85 0x1fcc3f28023013a 0x4029801f02ba 0x8fc05f405d80ba) (w 0x18341cd84df0556 0x1f143ab80170c52 0x21c41388450f16 0x140408087be802f)) (q (w 0x38c3e3810d023a 0x38204ec0230f6e 0x21cc2e588df0a02 0x6205ac6270c52) (w 0x144c0ca88390efe 0x2d200cc0bf071a 0x2c00c84df01c6 0xb8401180d906b2))) (q (q (w 0x26341ee82008017 0xe1432d86b314fa 0x20a40d6801b04e2 0x2c3b9874901c6) (w 0x7c0ae8017013a 0x174170802300a6 0x2fa005c001010e 0x2cc5c5401782c2)) (q (w 0x2340ad401990ae 0x24c0ec835f007a 0x6e1938389054e 0xebc262825b1591) (w 0x1f1c05a811d0736 0x2e2c38e87bf0036 0x1cfc3e081950a1e 0x14c043801f0f6e)))) (q (q (q (w 0x2c00c810502ba 0x10a01ec00100ba 0x2fa021ca910036 0x29040218a510d06) (w 0xbdc1e384511522 0x8c233845f0462 0x23605b87588087 0x114418c8a9114a1)) (q (w 0x8c417b8043078e 0xb842328467011a 0x10e011806508be 0xa4c06280210501) (w 0x1c9c5488365163a 0x26cc00d83c7039a 0x20743b9845f0462 0x28440c78a50811b))) (q (q (w 0x2344b68301025a 0x1d2441182431716 0x6401e80650086 0x14c00f815d020a) (w 0x4043805d0046 0x43d8400b8016 0x2643a140198016 0xb2c3b387e901b6)) (q (w 0x1743f9801905c2 0x2e00587e50016 0xc0c1ad82a7106d 0xd8c54885a90e52) (w 0x1d2c43581410302 0x3bc40d87d10fce 0x6601187b90596 0x8c1158197002d))))) (q (q (q (q (w 0x137c43181f0802f 0x20bc28980bf007b 0x1ee4011874b002e 0xe8c47640178fce) (w 0x2a441ac81c9077a 0x256c3bd8a3106ee 0x3bc165881b0e52 0xe8c54840438e96)) (q (w 0x295c049835f03b2 0xc04096806714a2 0x52c3f3874b0086 0xb2c00c801712d6) (w 0x7c00588350f72 0x2a4000802300a6 0xc9c01681328003 0x5d4435812d0df6))) (q (q (w 0x1c64043865b113a 0x1bbc380871100fe 0x2e000801f032a 0xf7c2318b0f02e5) (w 0xd941e38425090a 0x284443989110cda 0x5042ee85d9122a 0x15a00bc58310d6)) (q (w 0x150c1134019805a 0xbfc138806f0552 0x45c11d812d11b2 0x1bec19380190df2) (w 0x1c44383800b002e 0x65437786fd0e02 0x2e000801f0e06 0xc0c15e8275010d)))) (q (q (q (w 0x98c13e85c103fa 0x4fc09d80210df6 0x5d40bc886b084e 0x227448b86bb1582) (w 0x19dc336866f0c56 0x1c4c23285010caa 0x1bcc383801f0016 0x1c0c37e87010e22)) (q (w 0x2c34044400b8002 0x6f450c86ef08be 0xf8c00f86fb0282 0xe0a00bc0010e02) (w 0xaf415b80170516 0x57400086f101ce 0x220c23b8096802f 0x6f41e3835b0dde))) (q (q (w 0x34427c86fb1482 0x1c4400f83e3002e 0x5e00086fd0e02 0x1c1c2d282150e11) (w 0x2d7438540198de6 0x13437a81db03aa 0xadc12e801904c6 0xaf416982cf02a6)) (q (w 0x57407387110de6 0x1c0437880f901e6 0xfb41fa40198002 0x29041e383d30912) (w 0x7c00b801909f2 0x5e00086fd0e22 0x151413f8a8d0e35 0x25d448b846507c6)))))) (q (q (q (q (q (w 0x1bba010c5010cda 0x17c0d686fb014e 0x5c38980210032 0x1c140d3800b02ba) (w 0x1c4438086f3003e 0x1c0c37886fd09a6 0xc34212400b8002 0x5e43985ad1222)) (q (w 0x130c04440198bba 0x143c5c5870b18b6 0xaf404386ef08be 0x7c03f81950caa) (w 0x2c38687010e22 0x1c0c0d387050de2 0xb7c4ea402d8002 0x5742878b8b0e16))) (q (q (w 0x1bf4386802d01ce 0x19ba016c0010016 0x10e23285010396 0x1c0400f870307c6) (w 0x1c442a2800b0e1a 0x1c4c38281a70002 0xb600086fd005a 0x414055801b0df5)) (q (w 0x1bbc01c86f9022e 0xb4388801f032a 0x1c0c37e81a70e0a 0x143c3858b8b0de2) (w 0x6e000800b0e1a 0x1c2c00d803902b9 0x2c386850f1716 0x31c1cd401b8002)))) (q (q (q (w 0x1c2c05d86f9022e 0x143c315889d0c1e 0x1c0c37885010cee 0x2c3868701003e) (w 0x6c389802d0dfa 0x6ec00087050002 0xc0c1db40018002 0xaf40d687248017)) (q (w 0x1045c982b70352 0x400f802f1016 0x6e40c80630046 0x18ac19983031649) (w 0x32c0a0800a805b 0x121440d882f0fa2 0x5415e802d0cee 0x7c117839d08be))) (q (q (w 0xc0d0400b8002 0xe1c1c583bf0562 0xbc11580c10a96 0xe6127835a805b) (w 0xf6a020c3ff19be 0x316c0678103044a 0xa22026c9d5088a 0x14e09280110206)) (q (w 0x1463e780510fbd 0x15e1f1846506a9 0xbc029405d83ea 0x166c19840538002) (w 0x2b6c20340658f9e 0x13241fe81651046 0x13ac03287d080cf 0x1345c5806700cb))))) (q (q (q (q (w 0x18c0768001003e 0x90c275823480cf 0x19c12f812f1742 0x19e03180ed003e) (w 0x14c03384c9037d 0x1740a5406f8002 0x4bc5e18243046a 0x3b4033806f04be)) (q (w 0xffa02ec05300c6 0x19e0eb8199077a 0xa6c36e406f8002 0x2e2c0b580651046) (w 0x7c003806f017e 0xaf403180ed0002 0x8d41ea805080cb 0x2f0c121406f84be))) (q (q (w 0x1be03787d0810f 0x13ac410808716b9 0x174032825f00de 0x18c0768001003e) (w 0x15dc0ff405380a6 0x70c26083dd04ba 0x1e404883c3145e 0x7c02681d70332)) (q (w 0x2162026c001005e 0x2e2c4b588230176 0x1c016800b009a 0x402a80630952) (w 0xb60f48234800f 0x117c1ce81e903e9 0x400f8501090a 0x1760f4814a809b)))) (q (q (q (w 0x3b443588870099 0x1340f48242809b 0x1c02a802d00ba 0x1cf2026c06301da) (w 0x20843eb800b0bbe 0x2fc05e8513105e 0x18c0768007009a 0x7aa003c05300aa)) (q (w 0x173c16289ef027e 0x1d8c3e9862b113a 0x13ac32d87af0f92 0x7aa005c0ed0e32) (w 0x4f42e685b10c46 0x3194514860d1202 0x1edc3e782c504e6 0x2c3b9881d0fca))) (q (q (w 0x273408f400b81da 0x14e06f87e6809b 0x17616d804100a9 0x96c26740658002) (w 0x1f7c2898167017e 0x1f4411a87cf0fae 0x52c28081f480df 0x17643368269099e)) (q (w 0x22600f81b310d6 0x2fc289803b0321 0x14c0cd806f0112 0xb6c02a80ed00ca) (w 0x7c03180070016 0x40c1c940078002 0x2e000802f0022 0x6a008c4410205))))))) (q (q (q (q (q (q (w 0x105a00dc0010092 0xed425e81c711de 0xffc264803b8772 0x1952024c0010016) (w 0x20bc41083f900ee 0x2fc6358513151e 0x6e00d87e280a7 0x21c3ce807916a1)) (q (w 0x31aa032c25f03f6 0x6c03280bf16e2 0x12412f800b0022 0x1c000801f005e) (w 0xfcc03c879c8017 0x2c011801f0192 0x6e08d80008023 0x1265d783c107e5))) (q (q (w 0x6c12f801100a5 0x31cc0118001003e 0x16840bc40118016 0x26fc4b6825100f2) (w 0xe5418a83030646 0x6e639800103f6 0xff41a782250629 0x2dc2029c2db0002)) (q (w 0x2fc0298c6b04be 0x4406b82db0036 0x152005c00b000e 0x400580070a66) (w 0x208c11487308023 0x1540e782f312d6 0x7c01b802f0456 0x6e00080bf1716)))) (q (q (q (w 0x172029c2db0081 0x2c00380110036 0x7a402a40118002 0xde01b84930037) (w 0xce0fd82690065 0x2c003803700aa 0x4140ef40378022 0x27c02583c1077e)) (q (w 0xac5f084f105da 0x15427e80a30406 0x208407681950e5e 0x31ac2898811105e) (w 0x7c0088037017e 0x1e000800b000e 0xacc085806107f1 0x45c5875304fe))) (q (q (w 0x1d1c3a4874b0e72 0x45c08067003e 0x214155400b8952 0xccc19b8c650552) (w 0x196c232862b0c1e 0xb1453e86550586 0xf8c005873f02ba 0x1ce43a187490e96)) (q (w 0x1c00f87470e9a 0x144c43380be8017 0x2c12f87510632 0x96c5ee400b800e) (w 0xaf433b862b066e 0xe7422f8015090a 0x7c05d8759045e 0x14c5f6874b0002))))) (q (q (q (q (w 0x4005874900aa 0xe32008c0070e86 0x2c00883190036 0x1f42003c0a9000e) (w 0x28b432a400b80a2 0xec1ff40118e96 0x1c00084c90e12 0x5045d786fa802b)) (q (w 0x6e1d98a1906fe 0x2a3c23283f90e25 0x143c05f870d0036 0x1bc438280010a26) (w 0x7c380870307c6 0x6ec00a870b04be 0xabc0ff4015800e 0x130412782670816))) (q (q (w 0xffc16d83b906b6 0x132400387090082 0x1c32000c0150002 0x144c28780bf03d2) (w 0x1c000870b0e12 0x1e00c81f08003 0x64c00e84b512f9 0x21ec40d40158992)) (q (w 0x74299897c8033 0xe4a00dc4c90326 0x88a00fc00107d6 0x1d9410488a10782) (w 0x400281d703d2 0xf0c009894a8057 0x4e0e3848119ba 0x400281d70056)))) (q (q (q (w 0x3ec03f87de8057 0x1d8c27387af0042 0x1f3c12487dd0f92 0x3ec00340378046) (w 0x1774488843e800f 0x1e07d81f1000e 0x1d7c13f8a230629 0x2421a80070f6e)) (q (w 0x1426980370412 0xac01184a90002 0x3ec03f800a800f 0x1f743e484e70f5e) (w 0x2e01187cf0492 0x400284350165 0x308c02140378046 0xec1e587c68077))) (q (q (w 0x8c3db87c107c6 0x14003800b006e 0xfa003c02b0002 0x244421f8911002e) (w 0x4b403c8120802f 0x5c2ee8175168e 0x8c01b800701f6 0xac0058001000a)) (q (w 0x7a40f280ea800f 0x400281d70026 0x21140d185d08027 0x10cc07d83e30282) (w 0xb9c49082c1086a 0x169c08988288057 0x5c41387e50c4e 0x5e17380fb09d6)))))) (q (q (q (q (q (w 0x117c3e384c30a71 0x6f413f80210e3a 0x1edc3e2875f07c6 0x134c28a802b002e) (w 0x12a400080050472 0xae003801305ce 0xf8c45580a10bb9 0x248416080fb04e6)) (q (w 0x5c43e3403785ce 0x6f4134803b0e3a 0x1edc3e0853907c6 0x12e466e403b85ce) (w 0x324163826911da 0x3ec27588270fca 0xac0e380370076 0x4c1738001000a))) (q (q (w 0x122c02d4007800e 0xb0401b827307c6 0x400282391242 0xf43e884eb05ce) (w 0x206c000800509a6 0xae40587b901f6 0x2d4418180790129 0x1463b81fb099a)) (q (w 0xee3dc880b0002 0xec3e8803709d5 0x178407d802b038e 0x206c3f380130f72) (w 0x1e003880b106a 0xb640eb820d1971 0xef450240138002 0x1c015c3cf0326)))) (q (q (q (w 0x6a01bc001000a 0x5200dc7af006a 0x174200ac193028e 0xc54022832309f6) (w 0xf8c0f781fb072a 0x71c00a403b8046 0x40028007006e 0x19b40668488807b)) (q (w 0xf42158719122e 0x8c01b801b01f6 0x400280070026 0x1f3c299811a8037) (w 0x400280070036 0x1f442998c768037 0x1c00080050036 0x9cc11e841e8037))) (q (q (w 0x10ac01a835901f6 0x2d9400a84bd0392 0xdc0e3801b0992 0x1400380130046) (w 0x2c345c040078002 0x117c15984670e2a 0x1ce425484d304fe 0x1d2c3a384350e92)) (q (w 0x3fc4474013800e 0x1d0400081d701ca 0x12f407486708037 0xba423383590b0a) (w 0xdc10e8714806f 0x1d1c3a0801b0e7e 0x6e0e38a570e92 0x13142b9888916b1))))) (q (q (q (q (w 0x81425e85870e7e 0x2eec66e84b90392 0x10d400981c70036 0x1d0c00080050eae) (w 0x4e00387470e96 0x4c000802b0009 0x3f402c80688037 0xf643628b1701ea)) (q (w 0xacc3ac80110d12 0xd6c4bb835904b6 0xc5c20284bd026e 0x8142158447006a) (w 0x152c5b280150992 0x1d24009801b038e 0x1ce43a1874b0e8e 0x1e0008005000e))) (q (q (w 0x4c404780b10751 0x6340278001000a 0x18541774011800e 0x13cc05081f30027) (w 0x120c02d837f0916 0x50407d809b04e6 0xc3c18e83cd07c6 0x8e426980110172)) (q (w 0x6341b68001000a 0x202008c0070762 0x1413580d30756 0x138400940158002) (w 0x26c13984830142 0x3ec00a80b90282 0x295c18e83cd07c6 0x441ae81c7061e)))) (q (q (q (w 0xdb400080050762 0x46003818d009e 0x1400884c90339 0x46003818d0002) (w 0x11a455a84b909d1 0x23c13583d701a6 0x634009c001000a 0x4002802b000e)) (q (w 0x32940368212802b 0x11a40478255015a 0x100c00a826b07ae 0x5f4027818d0022) (w 0x1e0008005000e 0x12008c01f0045 0x234a00ac0011476 0xc2c3b3401b83ca))) (q (q (w 0x10d42a28021057e 0xae16c806a803f 0x1d94000801f180a 0x1e4463b80110192) (w 0x2f0c10584d30036 0x4002800704be 0x1c12f801a803f 0x1d0200dc001000a)) (q (w 0x3ec02b400b8016 0x248421a82210eae 0x5c5d48a18806b 0x843ac40378282) (w 0xd401b87390eae 0x1eda010c4d307c6 0x843a482c1002e 0x82c5e180110016)))))))) (q (q (q (q (q (q (w 0x4002800704be 0xa2005c01b003e 0x214c3e3801784e6 0x1ec2010c14107c6) (w 0x3ec33388eb03a6 0x84232805706a6 0x1c00080050472 0x445c083e309a6)) (q (w 0x1c12f820b1786 0x7a010c001000a 0x1c12f8bc30092 0x32200fc001000a) (w 0x2c3b283170042 0x97c5e18a8f0036 0x7c0008005000e 0x1ee41f180168017))) (q (q (w 0x1d2c00c882f0fa2 0x134c11c800b1036 0x97c1058bc30022 0x7c0008005000e) (w 0x40028bc30092 0x9ea005c00704be 0x11413d401188ca 0x7ba00bc24303ea)) (q (w 0x2c0038c7f0a1e 0x214c03e8b9c8033 0x20844a687d70022 0x400287510fda) (w 0x64031800b000e 0x7403083168023 0xc641f18017173a 0x143c016808705ea)))) (q (q (q (w 0x1400c82690022 0x2c003825f0002 0x2c003814b00c6 0x1a3c10380088023) (w 0xe4c07f84350056 0xfec11b40098002 0x90c5e282c3040e 0xe4c07380ff0012)) (q (w 0x40028ccd045a 0xef411985228013 0x5e13481fb04aa 0x52c00080050012) (w 0x2600580070022 0xc642dc80fb073d 0x7d400e82108023 0x13ac02b842b086a))) (q (q (w 0x8d412183190022 0x2400580070046 0x6600580070296 0xcc01d850f18fd) (w 0x52c00c8001000a 0x2c12180110632 0x260048023000e 0x464057800d0425)) (q (w 0x2e0008ab507ae 0x23c03d826b0029 0x240c68001000a 0xd74287817e801b) (w 0x1e0048007001a 0x20a43e388ab0fbd 0xaec03c817a8013 0x248418484670506))))) (q (q (q (q (w 0x143dd875f0e3a 0x3609580630002 0x1cc39a84350155 0x211415c401581f6) (w 0xb1c19a8ad9035e 0xc2423380a5001e 0x175431180150302 0x3ec52885db0bb2)) (q (w 0x4ac0318007001a 0x209c1638180801b 0x1ca2007c7b70e4e 0x343dc85e10302) (w 0x148a006c063001e 0x1541de82691946 0x140eb80070332 0x79c3ee400f8002))) (q (q (w 0x3c06d800d0f5e 0x13241de84b4801b 0x3400ac05507fe 0x360038001000a) (w 0x9b414a825d0385 0x2e7413484930062 0x66003805503d2 0x2f1200dc001000a)) (q (w 0x124c136804704ba 0x1c00ec1e904d2 0xbc02a8001000a 0x4003801b05b2) (w 0x860d88234803f 0x4411b83090271 0x142f784cf03e6 0x15401082690002)))) (q (q (q (w 0x4002800d003e 0x3600380db00c6 0x2008c00f0035 0x15400dc007003a) (w 0x3c00882d9005e 0x460038001000a 0x140433b860f0099 0x3ec3b281b70fbe)) (q (w 0x1ebc3e484e70492 0x18c00080050fa2 0x70200ec00d0022 0x1e4141401f8616) (w 0x217c0e282dd0616 0x5040008005000e 0x227400f80088043 0x18c00386770cde))) (q (q (w 0x3ec163823a8013 0x7e28087c71092 0x1fcc232821f1155 0x176a011c7f50f62) (w 0x884456830b0382 0x82014c0071242 0x1c0048029003e 0x18c011814100c6)) (q (w 0x1c0fb80548013 0x40028009003f 0x3dc00f88368013 0x1f9c3dc85e101f6) (w 0x4002801d0012 0x26006801100c6 0x12241b280270185 0x237c2138b6d0556)))))) (q (q (q (q (w 0x354237813d1202 0x26741db86230c52 0x76163830b0b4e 0xb0400e801f1051) (w 0x1edc0d287cf104e 0x1f943b9881d1036 0x3400080050012 0x152004c01100c6)) (q (w 0x52006c007173a 0x560008005000e 0xe4012401d8012 0x133c15a849303a2) (w 0x400282690bde 0x7402a8021800e 0x2600380110012 0x2b4249800307dd))) (q (q (w 0x14009800a8007 0x4a4027817d0002 0x24000800b831a 0xc0f14011802a) (w 0x22c038807b04da 0x440ab805504ae 0x5f4027818d0252 0x1c00080050012)) (q (w 0xc2423380828007 0x1d2004c74b0e86 0x241e8825b0212 0x1c5414283091636) (w 0x1d243a18001000a 0x263a58757086a 0x161c02f801f0eb1 0x40028009001e)))) (q (q (w 0x10d43a087490e86 0xc3a580630eae 0x17c00687588013 0x1400480190b0e) (w 0x1d043a487430002 0x1d2c0318757086a 0x26000800b0006 0xbc00d400b802a)) (q (w 0x40028b8105b2 0xc0058b810042 0x5c0d540038012 0x260018001000a) (w 0x1c02a83230999 0x2400080050006 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h84 h90 h95 h96 h97 h103 h120 h123 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s2074842 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4093,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1057,(R u34 Z2131 34),Z3553⟩,⟨Z314,Z1277,(R (R Z2379 u109 109) u112 112),Z3793⟩,⟨Z546,(R (R Z1499 u95 95) u125 125),Z2788,(R Z3929 u107 107)⟩,⟨Z780,Z1861,(R (R Z3122 u123 123) u128 128),Z4006⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4127 u109 109),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1093 18),Z2174,Z3613⟩,⟨Z379,Z1343,(R u98 (R u82 Z2577 82) 98),Z3842⟩,⟨Z610,Z1525,(R (R u120 (R Z2907 u119 119) 120) u128 128),(R Z3946 u96 96)⟩,⟨Z814,(R u98 Z1936 98),Z3319,Z4026⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4147,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u55 Z1139 55),Z2240,Z3661⟩,⟨(R u1 Z423 1),Z1398,(R (R Z2645 u119 119) u123 123),Z3878⟩,⟨Z634,(R u34 Z1714 34),(R (R Z2964 u123 123) u125 125),(R Z3965 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u111 (R u103 Z1999 103) 111),Z3395,Z4045⟩⟩,⟨⟨(R u65 Z232 65),Z1190,Z2330,Z3735⟩,⟨Z498,Z1447,(R u55 Z2716 55),Z3910⟩,⟨Z701,(R (R Z1796 u97 97) u107 107),(R Z3013 u90 90),Z3984⟩,⟨(R Z966 u84 84),Z2070,Z3465,(R Z4065 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4114 u107 107) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1064,(R u34 Z2137 34),Z3574⟩,⟨(R u103 Z330 103),(R Z1285 u90 90),(R (R Z2460 u47 47) u64 64),Z3806⟩,⟨(R (R Z564 u79 79) u107 107),Z1503,(R u120 Z2795 120),Z3933⟩,⟨Z784,Z1888,(R (R Z3198 u61 61) u64 64),Z4012⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4132 u109 109),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1108 82),(R (R Z2196 u47 47) u59 59),Z3618⟩,⟨Z401,(R (R Z1364 u31 31) u59 59),Z2594,Z3858⟩,⟨Z616,Z1546,Z2922,(R Z3952 u112 112)⟩,⟨Z830,(R u98 Z1944 98),Z3327,Z4031⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4151,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R Z1150 u31 31),Z2269,Z3694⟩,⟨(R u65 Z437 65),Z1403,(R u120 Z2678 120),Z3896⟩,⟨Z650,(R u34 (R Z1729 u2 2) 34),Z2971,(R (R Z3971 u79 79) u109 109)⟩,⟨Z917,Z2026,Z3432,(R Z4050 u96 96)⟩⟩,⟨⟨(R u65 Z239 65),(R u120 Z1212 120),Z2339,Z3745⟩,⟨Z513,(R (R Z1469 u31 31) u61 61),Z2736,Z3915⟩,⟨Z719,(R u34 Z1811 34),Z3071,(R Z3988 u96 96)⟩,⟨(R u18 Z981 18),Z2086,Z3491,(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4118 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1072,(R u98 Z2152 98),Z3589⟩,⟨(R u103 Z342 103),(R u18 Z1297 18),Z2525,Z3820⟩,⟨Z590,Z1510,(R u63 (R u55 Z2821 55) 63),Z3938⟩,⟨Z789,(R u34 Z1910 34),(R (R Z3224 u125 125) u128 128),Z4016⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4136 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1115 82),Z2227,Z3633⟩,⟨Z405,Z1370,(R u55 Z2613 55),Z3863⟩,⟨Z620,(R (R Z1628 u31 31) u64 64),(R (R Z2938 u59 59) u61 61),Z3956⟩,⟨(R u18 (R u1 Z840 1) 18),Z1955,Z3337,(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4156,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1167,Z2283,Z3716⟩,⟨(R u65 Z447 65),Z1411,(R Z2697 u84 84),Z3900⟩,⟨Z671,(R u98 Z1739 98),Z2989,(R Z3975 u79 79)⟩,⟨Z940,(R u103 Z2041 103),Z3445,(R Z4056 u112 112)⟩⟩,⟨⟨Z287,Z1235,Z2344,Z3760⟩,⟨Z524,Z1478,(R (R Z2750 u119 119) u125 125),(R Z3919 u79 79)⟩,⟨Z723,(R u34 Z1815 34),(R (R Z3094 u59 59) u64 64),(R Z3996 u107 107)⟩,⟨(R u18 Z985 18),(R (R (R Z2111 u97 97) u107 107) u109 109),Z3498,(R Z4076 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4123 u107 107),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1081 18),(R u98 Z2160 98),Z3595⟩,⟨Z363,(R u18 Z1305 18),(R u34 (R u18 Z2551 18) 34),Z3835⟩,⟨Z598,Z1515,(R u120 Z2898 120),Z3942⟩,⟨Z794,(R u34 Z1917 34),(R Z3228 u125 125),Z4020⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4141,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,Z2231,Z3641⟩,⟨(R u1 Z414 1),(R (R Z1392 u95 95) u123 123),Z2630,Z3873⟩,⟨Z630,(R u34 (R u1 Z1663 1) 34),Z2958,(R Z3961 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u111 (R u103 Z1989 103) 111),Z3357,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4161,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2299 u47 47) u61 61),Z3722⟩,⟨Z455,Z1430,(R u55 Z2704 55),Z3904⟩,⟨Z695,Z1746,Z2994,(R Z3980 u79 79)⟩,⟨Z962,(R u120 Z2053 120),Z3460,Z4060⟩⟩,⟨⟨Z300,Z1259,Z2375,Z3765⟩,⟨Z530,(R Z1494 u95 95),(R u120 Z2781 120),Z3923⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1837 98),Z3117,(R Z4000 u112 112)⟩,⟨Z1046,(R u34 Z2122 34),Z3525,(R Z4083 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4097,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1058,(R u34 Z2132 34),Z3559⟩,⟨Z317,Z1280,(R (R Z2456 u47 47) u64 64),Z3794⟩,⟨(R (R Z560 u79 79) u107 107),Z1500,Z2789,(R Z3930 u109 109)⟩,⟨Z781,Z1872,Z3177,Z4007⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4128 u109 109),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1094 18),(R (R Z2191 u47 47) u59 59),Z3614⟩,⟨Z396,Z1344,(R u98 (R u82 Z2583 82) 98),Z3848⟩,⟨Z612,Z1534,(R (R u120 (R Z2909 u119 119) 120) u128 128),Z3947⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u98 Z1937 98),Z3321,Z4027⟩⟩,⟨⟨⟨Z172,Z4148,Z172,Z172⟩,(R u55 Z1142 55),Z2242,Z3670⟩,⟨(R u1 Z424 1),Z1399,(R (R Z2646 u119 119) u123 123),Z3879⟩,⟨Z638,(R u34 Z1715 34),Z2965,(R (R Z3966 u79 79) u96 96)⟩,⟨(R u82 Z902 82),(R u111 (R u103 Z2002 103) 111),Z3412,Z4047⟩⟩,⟨⟨(R u65 Z233 65),Z1196,Z2331,Z3737⟩,⟨(R (R Z509 u66 66) u90 90),Z1452,(R Z2725 u61 61),Z3911⟩,⟨Z710,Z1799,(R Z3015 u90 90),Z3985⟩,⟨(R Z967 u84 84),Z2076,Z3467,(R (R Z4068 u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4115 u107 107) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1065,(R u98 Z2145 98),Z3575⟩,⟨Z332,(R Z1286 u90 90),Z2488,Z3813⟩,⟨Z565,Z1504,Z2799,Z3934⟩,⟨Z785,(R u103 Z1894 103),(R (R Z3199 u61 61) u64 64),Z4013⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4133 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1109 82),Z2223,Z3619⟩,⟨Z402,(R (R Z1366 u31 31) u59 59),(R u55 Z2595 55),Z3859⟩,⟨Z617,(R (R Z1548 u90 90) u96 96),(R (R Z2933 u59 59) u61 61),Z3953⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1948 98),Z3328,Z4032⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u84 84),Z4152,(R (R Z193 u66 66) u84 84),(R (R Z193 u66 66) u84 84)⟩,Z1156,(R (R Z2270 u107 107) u112 112),Z3697⟩,⟨(R u65 Z440 65),Z1404,(R u120 Z2679 120),(R Z3897 u79 79)⟩,⟨Z652,(R u98 Z1735 98),Z2972,(R (R Z3972 u79 79) u112 112)⟩,⟨Z934,Z2029,Z3434,Z4051⟩⟩,⟨⟨Z244,(R u120 Z1218 120),Z2341,Z3756⟩,⟨Z518,(R (R Z1470 u31 31) u61 61),Z2745,Z3916⟩,⟨Z720,(R u34 Z1812 34),Z3087,Z3989⟩,⟨(R u18 Z982 18),Z2088,Z3493,(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4119 u107 107),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1074,(R u98 Z2154 98),Z3591⟩,⟨(R u103 Z345 103),(R u18 Z1299 18),(R Z2537 u97 97),Z3823⟩,⟨Z591,Z1512,(R u63 (R u55 Z2824 55) 63),Z3939⟩,⟨Z790,(R u34 Z1911 34),(R (R Z3225 u125 125) u128 128),Z4017⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4138 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1120 82),Z2228,Z3635⟩,⟨Z406,Z1381,(R Z2618 u59 59),Z3864⟩,⟨Z621,(R (R Z1629 u31 31) u64 64),Z2946,Z3958⟩,⟨(R u82 (R u65 Z859 65) 82),(R u103 Z1985 103),Z3339,Z4036⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4157,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1177 u95 95) u119 119),Z2285,Z3718⟩,⟨(R u65 Z449 65),Z1412,Z2700,Z3901⟩,⟨Z674,(R u98 Z1740 98),Z2990,(R Z3976 u79 79)⟩,⟨Z941,(R u120 (R u103 Z2043 103) 120),Z3449,Z4057⟩⟩,⟨⟨Z288,Z1248,Z2345,Z3762⟩,⟨Z525,Z1479,(R (R Z2752 u119 119) u125 125),Z3920⟩,⟨Z735,(R u98 Z1827 98),(R (R Z3096 u59 59) u64 64),(R Z3997 u109 109)⟩,⟨Z1023,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3505,(R Z4077 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R (R Z4124 u109 109) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1087 18),(R u98 Z2161 98),Z3596⟩,⟨Z374,(R u18 Z1306 18),(R u34 (R u18 Z2557 18) 34),Z3837⟩,⟨Z603,Z1516,(R u120 Z2901 120),Z3943⟩,⟨Z795,(R u34 Z1918 34),(R Z3229 u128 128),(R Z4023 u107 107)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4142,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u55 Z1133 55),Z2232,Z3642⟩,⟨(R u1 Z417 1),(R (R Z1393 u95 95) u123 123),Z2636,Z3874⟩,⟨Z631,(R u34 (R u1 Z1666 1) 34),(R (R Z2959 u123 123) u125 125),(R Z3962 u79 79)⟩,⟨(R u18 Z891 18),(R u103 Z1991 103),Z3384,Z4042⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4165,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1182,(R (R Z2300 u47 47) u61 61),Z3724⟩,⟨(R Z483 u2 2),(R (R (R Z1441 u84 84) u90 90) u96 96),Z2706,(R Z3907 u107 107)⟩,⟨Z697,(R Z1769 u39 39),Z2997,Z3981⟩,⟨Z963,(R u120 Z2056 120),Z3462,Z4062⟩⟩,⟨⟨Z302,Z1260,(R (R Z2376 u109 109) u112 112),Z3767⟩,⟨Z531,(R (R Z1495 u95 95) u125 125),(R u120 Z2782 120),Z3924⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1839 98),(R (R Z3118 u123 123) u128 128),Z4003⟩,⟨Z1051,(R u34 Z2125 34),Z3539,(R Z4085 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4099,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1059,(R u34 Z2134 34),Z3560⟩,⟨(R Z323 u39 39),(R Z1282 u90 90),(R (R Z2458 u47 47) u64 64),Z3799⟩,⟨(R (R Z561 u79 79) u107 107),Z1501,(R u120 Z2793 120),(R Z3931 u112 112)⟩,⟨Z782,(R Z1875 u39 39),Z3195,Z4008⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4130 u109 109),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1103 82),(R (R Z2193 u47 47) u59 59),Z3615⟩,⟨Z397,(R Z1362 u31 31),(R u98 (R u82 Z2586 82) 98),Z3849⟩,⟨Z614,Z1535,(R (R u120 (R Z2910 u119 119) 120) u128 128),(R Z3950 u107 107)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u98 Z1942 98),Z3323,Z4028⟩⟩,⟨⟨⟨Z185,Z4149,Z185,Z185⟩,(R u55 Z1145 55),Z2247,Z3690⟩,⟨(R u1 Z426 1),Z1400,Z2647,Z3881⟩,⟨Z639,(R u34 Z1716 34),Z2966,(R Z3967 u79 79)⟩,⟨(R u82 Z912 82),(R (R u103 Z2007 103) u119 119),Z3417,Z4048⟩⟩,⟨⟨(R u65 Z237 65),Z1199,Z2332,Z3739⟩,⟨(R (R Z510 u66 66) u90 90),Z1453,Z2732,Z3912⟩,⟨Z713,(R u34 Z1800 34),(R Z3016 u90 90),Z3986⟩,⟨(R u18 Z971 18),Z2077,Z3488,(R (R Z4069 u96 96) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4116 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1069,(R u98 Z2148 98),Z3578⟩,⟨(R u103 Z333 103),(R u18 Z1290 18),Z2499,Z3816⟩,⟨Z575,Z1507,Z2804,Z3935⟩,⟨Z786,(R (R Z1903 u97 97) u109 109),(R (R Z3200 u61 61) u64 64),Z4014⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4134 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1113 82),Z2224,Z3620⟩,⟨Z403,(R (R Z1367 u31 31) u59 59),(R u55 Z2600 55),Z3860⟩,⟨Z618,(R (R Z1552 u90 90) u96 96),(R (R Z2934 u59 59) u61 61),Z3954⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1949 98),Z3333,Z4033⟩⟩,⟨⟨⟨Z194,Z4153,Z194,Z194⟩,Z1158,(R (R Z2271 u107 107) u112 112),Z3703⟩,⟨(R u65 Z443 65),Z1406,Z2681,Z3898⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1736 98),Z2977,(R Z3973 u79 79)⟩,⟨Z935,(R (R Z2034 u39 39) u56 56),Z3437,(R Z4054 u107 107)⟩⟩,⟨⟨Z275,(R u120 Z1224 120),Z2342,Z3758⟩,⟨Z519,(R (R Z1471 u31 31) u61 61),(R (R Z2747 u119 119) u125 125),Z3917⟩,⟨Z721,(R u34 Z1813 34),(R (R Z3092 u59 59) u64 64),Z3991⟩,⟨(R u18 Z983 18),Z2089,Z3495,(R Z4073 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4121 u107 107),Z88,Z88⟩,Z1076,(R u98 Z2157 98),Z3593⟩,⟨Z353,(R u18 Z1302 18),(R Z2538 u97 97),Z3830⟩,⟨Z592,Z1513,(R (R u55 (R Z2829 u39 39) 55) u56 56),(R Z3940 u79 79)⟩,⟨Z791,(R u34 Z1912 34),(R (R Z3226 u125 125) u128 128),Z4018⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4139 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1121 82),Z2229,Z3637⟩,⟨(R u1 Z408 1),(R (R Z1389 u95 95) u123 123),Z2623,Z3866⟩,⟨Z622,(R (R Z1630 u31 31) u64 64),Z2947,Z3959⟩,⟨(R u82 (R u65 Z862 65) 82),(R u111 (R u103 Z1986 103) 111),Z3341,(R Z4039 u107 107)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4159,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2297 u47 47) u61 61),Z3719⟩,⟨(R u65 Z450 65),Z1413,(R u55 Z2701 55),Z3902⟩,⟨Z681,(R u98 Z1742 98),Z2991,(R Z3978 u79 79)⟩,⟨Z960,(R u103 Z2044 103),Z3452,Z4058⟩⟩,⟨⟨Z293,Z1251,Z2355,Z3763⟩,⟨Z528,Z1481,Z2753,Z3921⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1828 98),Z3111,(R Z3998 u109 109)⟩,⟨Z1037,Z2117,Z3521,(R Z4078 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4125 u109 109),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1088 18),(R u98 Z2163 98),Z3602⟩,⟨Z377,(R u18 Z1308 18),(R u34 (R u18 Z2560 18) 34),Z3840⟩,⟨Z604,Z1519,(R u120 Z2904 120),Z3944⟩,⟨Z796,(R u34 Z1922 34),Z3317,(R Z4024 u109 109)⟩⟩,⟨⟨⟨Z139,Z4143,Z139,Z139⟩,Z1135,Z2233,Z3644⟩,⟨(R u1 Z420 1),Z1394,(R (R Z2641 u119 119) u123 123),Z3875⟩,⟨Z632,(R u34 (R u1 Z1668 1) 34),(R (R Z2960 u123 123) u125 125),(R Z3963 u79 79)⟩,⟨(R u18 Z894 18),(R u111 (R u103 Z1993 103) 111),Z3385,Z4043⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4166,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1184,(R (R Z2302 u47 47) u61 61),Z3730⟩,⟨(R Z484 u2 2),(R (R (R Z1442 u84 84) u90 90) u96 96),(R u55 Z2712 55),(R Z3908 u109 109)⟩,⟨Z698,(R u103 Z1778 103),Z3003,Z3982⟩,⟨(R Z964 u84 84),Z2064,Z3463,Z4063⟩⟩,⟨⟨Z305,Z1273,(R (R Z2377 u109 109) u112 112),Z3774⟩,⟨Z532,(R (R Z1496 u95 95) u125 125),(R u120 Z2783 120),(R Z3925 u96 96)⟩,⟨Z777,(R u98 Z1841 98),(R (R Z3119 u123 123) u128 128),Z4004⟩,⟨Z1052,(R u34 Z2126 34),Z3540,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4101,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1063,(R u34 Z2135 34),Z3572⟩,⟨Z329,(R Z1283 u90 90),(R (R Z2459 u47 47) u64 64),Z3801⟩,⟨(R (R Z563 u79 79) u107 107),Z1502,(R u120 Z2794 120),Z3932⟩,⟨Z783,(R u103 Z1881 103),Z3196,Z4011⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4131 u109 109),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1107 82),(R (R Z2195 u47 47) u59 59),Z3616⟩,⟨Z400,(R (R Z1363 u31 31) u59 59),(R u98 (R u82 Z2587 82) 98),Z3854⟩,⟨Z615,Z1536,Z2912,(R Z3951 u109 109)⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R u98 Z1943 98),Z3325,Z4029⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4150,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R u55 Z1148 55),Z2265,Z3691⟩,⟨(R u65 Z434 65),Z1401,(R Z2670 u56 56),Z3895⟩,⟨Z643,(R u34 Z1719 34),Z2968,(R (R Z3970 u79 79) u107 107)⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90),Z2011,Z3420,Z4049⟩⟩,⟨⟨(R u65 Z238 65),Z1211,Z2333,Z3741⟩,⟨Z512,(R Z1468 u31 31),Z2733,Z3913⟩,⟨Z718,(R u34 Z1810 34),(R Z3017 u90 90),(R Z3987 u96 96)⟩,⟨(R u18 Z972 18),Z2080,Z3489,(R (R Z4070 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4117 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1070,(R u98 Z2151 98),Z3579⟩,⟨(R u103 Z336 103),(R u18 Z1293 18),Z2511,Z3818⟩,⟨Z588,Z1509,(R u63 (R u55 Z2817 55) 63),Z3937⟩,⟨Z787,(R u34 Z1906 34),(R (R Z3201 u61 61) u64 64),Z4015⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4135 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1114 82),Z2226,Z3632⟩,⟨Z404,Z1369,(R u55 Z2606 55),Z3861⟩,⟨Z619,Z1617,(R (R Z2935 u59 59) u61 61),Z3955⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1950 98),Z3335,Z4034⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4155,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1161,Z2281,Z3706⟩,⟨(R u65 Z446 65),Z1407,(R u120 Z2690 120),Z3899⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1737 98),Z2978,(R Z3974 u79 79)⟩,⟨Z938,(R u120 (R u103 Z2040 103) 120),Z3439,(R Z4055 u109 109)⟩⟩,⟨⟨Z276,(R (R Z1229 u84 84) u96 96),Z2343,Z3759⟩,⟨Z522,(R (R Z1473 u31 31) u61 61),(R (R Z2748 u119 119) u125 125),Z3918⟩,⟨Z722,(R u34 Z1814 34),(R (R Z3093 u59 59) u64 64),(R Z3995 u107 107)⟩,⟨(R u18 Z984 18),Z2100,Z3496,(R Z4074 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4122 u107 107),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1077 18),(R u98 Z2158 98),Z3594⟩,⟨Z357,(R u18 Z1303 18),(R Z2539 u97 97),Z3833⟩,⟨Z597,Z1514,(R u120 Z2897 120),Z3941⟩,⟨Z793,(R u34 Z1916 34),(R (R Z3227 u125 125) u128 128),(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4140 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1126,Z2230,Z3639⟩,⟨(R u1 Z411 1),(R (R Z1390 u95 95) u123 123),Z2624,Z3868⟩,⟨Z628,(R (R Z1631 u31 31) u64 64),Z2948,Z3960⟩,⟨(R u82 (R u65 Z864 65) 82),(R u103 Z1988 103),Z3351,(R Z4040 u109 109)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4160,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1180 u95 95) u119 119),(R Z2298 u47 47),Z3721⟩,⟨(R u65 Z452 65),Z1414,(R u55 Z2703 55),(R Z3903 u96 96)⟩,⟨Z694,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2992,(R Z3979 u79 79)⟩,⟨Z961,(R u120 (R u103 Z2047 103) 120),Z3456,Z4059⟩⟩,⟨⟨(R Z296 u66 66),Z1256,Z2374,Z3764⟩,⟨Z529,Z1490,(R Z2776 u56 56),Z3922⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1836 98),Z3112,(R Z3999 u112 112)⟩,⟨Z1038,(R u34 Z2119 34),Z3524,(R Z4081 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4126 u109 109),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1089 18),Z2166,Z3603⟩,⟨Z378,Z1341,(R u34 (R u18 Z2561 18) 34),Z3841⟩,⟨Z607,Z1520,(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3945⟩,⟨Z797,(R u34 Z1923 34),Z3318,(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z158,Z4144,Z158,Z158⟩,(R u55 Z1136 55),Z2235,Z3651⟩,⟨(R u1 Z421 1),Z1395,(R (R Z2642 u119 119) u123 123),Z3876⟩,⟨Z633,(R u34 (R u1 Z1669 1) 34),(R (R Z2961 u123 123) u125 125),(R Z3964 u79 79)⟩,⟨(R u18 Z896 18),(R u111 (R u103 Z1995 103) 111),Z3392,Z4044⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4167,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1187,Z2329,Z3733⟩,⟨Z486,(R (R (R Z1446 u84 84) u90 90) u96 96),(R u55 Z2713 55),(R Z3909 u112 112)⟩,⟨Z700,(R u103 Z1791 103),Z3012,Z3983⟩,⟨(R Z965 u84 84),Z2065,Z3464,Z4064⟩⟩,⟨⟨Z308,Z1274,(R (R Z2378 u109 109) u112 112),Z3789⟩,⟨Z541,(R (R Z1497 u95 95) u125 125),Z2787,Z3926⟩,⟨Z778,Z1852,(R (R Z3120 u123 123) u128 128),Z4005⟩,⟨Z1053,(R u34 Z2128 34),Z3543,Z4091⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
