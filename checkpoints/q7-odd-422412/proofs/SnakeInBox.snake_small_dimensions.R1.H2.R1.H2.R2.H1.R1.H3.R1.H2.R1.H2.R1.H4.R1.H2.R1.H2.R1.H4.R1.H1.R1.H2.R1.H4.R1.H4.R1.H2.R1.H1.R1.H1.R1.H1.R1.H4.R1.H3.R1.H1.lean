import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 133057014022256) (lf 141838208024582) (lf 141838208024582)) (lf 62125695688749) (lf 14832836821) (lf 3244315)) (node (lf 10403094675) (lf 828762948696850582) (lf 121510733455517) (lf 3359067)) (node (lf 87421711769747) (lf 1630279) (lf 132506789404841) (lf 3473791)) (node (lf 819750800968704134) (lf 1695823) (lf 134706483716275) (lf 126455514972206))) (node (node (lf 891803995751907463) (lf 16174686377) (lf 14430134423) (lf 3408175)) (node (lf 954848893111279762) (lf 11584834534455803985946) (lf 6510338127) (lf 3309923)) (node (lf 8043618172539877081226) (lf 1646665) (lf 1062978719843958954) (lf 133050571571216)) (node (lf 12416524425) (lf 62128917192781) (lf 138554908508340) (lf 113262180548666))) (node (node (lf 11476885643) (lf 133603213598867) (lf 1794139) (lf 3506491)) (node (lf 118208171548823) (lf 11658900734476825231388) (lf 15101305041) (lf 3178861)) (node (lf 1302681) (lf 1663051) (lf 139104396091565) (lf 138548666662936)) (node (lf 129205167055019) (lf 132505178595473) (lf 139104664527037) (lf 133054732320846))) (node (node (lf 5301985297) (lf 16443154611) (lf 1810525) (lf 3162443)) (node (lf 10330573028832560988180) (lf 4228341807) (lf 1612345848116297766) (lf 3309941)) (node (lf 1368103) (lf 1053955576194228362) (lf 132507057660081) (lf 102265185058846)) (node (lf 15906250925) (lf 120410953375891) (lf 3187075) (lf 1785946)))) (node (node (node (node (lf 9799024774) (lf 2064508) (lf 9799024774) (lf 9799024774)) (lf 62125695639569) (lf 9003002018649834406036) (lf 3440927)) (node (lf 12013723795) (lf 1405154423310975000) (lf 139103322218709) (lf 3490139)) (node (lf 120407060603019) (lf 12027736546106405347334) (lf 131957033337000) (lf 85771570872336)) (node (lf 1384489) (lf 114363102478534) (lf 1099011914909499570) (lf 1425454))) (node (node (lf 756688309946753158) (lf 32439284441139) (lf 53332287348821) (lf 3309875)) (node (lf 30238650343447) (lf 103916399583387) (lf 6376087583) (lf 3424615)) (node (lf 10478164980977407000588) (lf 5973352521) (lf 62129722712141) (lf 86871619387416)) (node (lf 1400875) (lf 53331750363153) (lf 1892567) (lf 126456320278586))) (node (node (lf 918820095555379338) (lf 1089973376486105234) (lf 12765570287955625000986) (lf 3277119)) (node (lf 118208171532435) (lf 16980091067) (lf 63229100089443) (lf 3375473)) (node (lf 1286297) (lf 58829979607051) (lf 1135037413930401964) (lf 113260167282716)) (node (lf 1053944579064430763) (lf 132505178546321) (lf 139104597409980) (lf 123159664394326))) (node (node (lf 5301854215) (lf 16443220149) (lf 53332555816989) (lf 3490127)) (node (lf 17044376608779) (lf 4228243487) (lf 15638257863) (lf 3187075)) (node (lf 56628540203047) (lf 7315497035) (lf 132506990543024) (lf 123155906297886)) (node (lf 1433647) (lf 1089990970819895442) (lf 3293443) (lf 131956428636256)))) (node (node (node (lf 4764917767) (lf 97318524493969) (lf 12617996333166656897046) (lf 3178789)) (node (lf 14161436819) (lf 12416622745) (lf 139103053652125) (lf 3375457)) (node (lf 102815008776331) (lf 118210990497927) (lf 1630362445917274154) (lf 102264245534736)) (node (lf 7046832169) (lf 13960339654) (lf 1675407238955171892) (lf 119858981978166))) (node (node (lf 1138699) (lf 63225878470707) (lf 12691760790363645214744) (lf 3506487)) (node (lf 47832447000599) (lf 103366643761306) (lf 1843297) (lf 3309929)) (node (lf 14832607389) (lf 13490512009) (lf 68727060930605) (lf 113259898847256)) (node (lf 58827831861259) (lf 123709085573325) (lf 2072701) (lf 1523770))) (node (node (lf 2080514059) (lf 4094074931) (lf 121510733439131) (lf 3195205)) (node (lf 6715326495144419672198) (lf 12685058205) (lf 15705358563) (lf 3506545)) (node (lf 1843353) (lf 120410416455883) (lf 62129722695729) (lf 126454307012636)) (node (lf 4094009387) (lf 63227623530515) (lf 1056863) (lf 133055269191766))) (node (node (lf 5436219409) (lf 11437260579666835947542) (lf 68725987057741) (lf 3342675)) (node (lf 50029725442059) (lf 1515697) (lf 15504007335) (lf 3416479)) (node (lf 100617059377319) (lf 14027432139) (lf 64329148424243) (lf 1294366)) (node (lf 97318524510375) (lf 6241820755) (lf 3449251) (lf 131956831289446)))) (node (node (node (lf 13355786375) (lf 132503030849681) (lf 14564384979) (lf 3309863)) (node (lf 29139004497941) (lf 33539064422427) (lf 9298154428528259072156) (lf 3490145)) (node (lf 120409073868939) (lf 127007486173319) (lf 130307900137643) (lf 123154966773776)) (node (lf 15637749927) (lf 53331750412361) (lf 139104664330421) (lf 131953610063926))) (node (node (lf 614411) (lf 100617462112403) (lf 119311441666201) (lf 3359035)) (node (lf 47830836371463) (lf 68723570860077) (lf 12987084341976450695248) (lf 3441003)) (node (lf 10551960982613777399830) (lf 15638143177) (lf 132507057873069) (lf 126454038577176)) (node (lf 129204361732267) (lf 132505178595529) (lf 14020102025498824900668) (lf 123159127523406))) (node (node (lf 3154255879) (lf 7852236853) (lf 120960977617050) (lf 3342661)) (node (lf 7896026205551489900678) (lf 16980091037) (lf 57731273482311) (lf 3473779)) (node (lf 1417385) (lf 120410416439435) (lf 13577380161132188794928) (lf 1277980)) (node (lf 11879686315) (lf 12470512453668838203410) (lf 8658067569) (lf 126458467762266))) (node (node (lf 1812127763) (lf 12416639155) (lf 123709890978005) (lf 3473751)) (node (lf 32437673615371) (lf 1679561) (lf 62129454243913) (lf 3359103)) (node (lf 127004935774343) (lf 14832771277) (lf 1666395090623021106) (lf 113261375242286)) (node (lf 11812593830) (lf 7852499029) (lf 3383707) (lf 131957099724906))))) (node (node (node (node (node (lf 1138823) (lf 1966192) (lf 1138823) (lf 1138823)) (lf 62125695688745) (lf 16443449557) (lf 3391773)) (node (lf 12013707411) (lf 1515577) (lf 139103053766861) (lf 3391835)) (node (lf 102815008792731) (lf 56630687948871) (lf 132506789159081) (lf 3506559)) (node (lf 1035927981531660455) (lf 5436465223) (lf 134706483585203) (lf 128654538260526))) (node (node (lf 13745036271623) (lf 16174686353) (lf 14430036119) (lf 3440943)) (node (lf 1237015) (lf 11584834533905444192282) (lf 6510338079) (lf 3342691)) (node (lf 1286173) (lf 5436416071) (lf 129207784521898) (lf 1179664)) (node (lf 15637881001) (lf 53331750395921) (lf 1990887) (lf 117660227125306))) (node (node (lf 13624369291) (lf 837769598330101906) (lf 51133398278171) (lf 3522875)) (node (lf 100615582834823) (lf 12685107381) (lf 15101272273) (lf 3244397)) (node (lf 15100797081) (lf 50033081294923) (lf 139104127393965) (lf 86871887822876)) (node (lf 129204361715851) (lf 132506252353741) (lf 139104664395965) (lf 1687630))) (node (node (lf 3154370571) (lf 12685090997) (lf 53332555817045) (lf 3244363)) (node (lf 10330573028832560988168) (lf 4228341791) (lf 1612345848116068390) (lf 3342709)) (node (lf 30239724216359) (lf 1053962173263995018) (lf 132506789224625) (lf 113260301500446)) (node (lf 15906349229) (lf 133605361344659) (lf 3195139) (lf 138553095848026)))) (node (node (node (lf 188423) (lf 11879702701) (lf 1761367) (lf 3473695)) (node (lf 14161207443) (lf 12416639157) (lf 139103322218701) (lf 3539291)) (node (lf 120409073885339) (lf 118211393167559) (lf 1925227) (lf 86871082516496)) (node (lf 3825541159) (lf 114363102478534) (lf 2007157) (lf 102266795671606))) (node (node (lf 900803498022609030) (lf 63225878454323) (lf 53332287348809) (lf 3408183)) (node (lf 47830836387863) (lf 102816351084699) (lf 6376054863) (lf 3457383)) (node (lf 10478164998020038606868) (lf 14027399367) (lf 62129722712109) (lf 95667712540696)) (node (lf 32438747504683) (lf 62127843385361) (lf 1892535) (lf 128655343566906))) (node (node (lf 918828891648401546) (lf 1089973376620322962) (lf 12765570287955624935450) (lf 3350935)) (node (lf 100615985488007) (lf 139100906021045) (lf 194620672491619) (lf 3408241)) (node (lf 1286289) (lf 12175256455500821782538) (lf 1135039063399170220) (lf 117658213859356)) (node (lf 1053937981860438154) (lf 8855446076609772716176) (lf 139104597278908) (lf 126458199326806))) (node (node (lf 5301985311) (lf 9002857885867424759956) (lf 68725718605853) (lf 3244369)) (node (lf 32437673631771) (lf 11732412989545260630046) (lf 15638257831) (lf 3219847)) (node (lf 56628540137479) (lf 6241787981) (lf 132506722107568) (lf 126454441230366)) (node (lf 3288719403) (lf 1089990970954113170) (lf 3326211) (lf 133055940280416)))) (node (node (node (lf 4765048839) (lf 132503030849705) (lf 12617996333166656798742) (lf 3227941)) (node (lf 7748434236364146507923) (lf 12416524441) (lf 8265136760400524181660) (lf 3408225)) (node (lf 120407194820747) (lf 127007083520135) (lf 1630361895557480490) (lf 113259361976336)) (node (lf 7046897705) (lf 13893189830) (lf 139104664576213) (lf 123157516910646))) (node (node (lf 2885787659) (lf 11289668611578937106450) (lf 123709622509781) (lf 3522871)) (node (lf 30238650327059) (lf 102816283967642) (lf 106390194929471084095537232) (lf 3342697)) (node (lf 8117414155484147122316) (lf 14564335817) (lf 13429788193594314162220) (lf 117657945423896)) (node (lf 10994520702001000833034) (lf 132505178595533) (lf 68727329366077) (lf 138550948364346))) (node (node (lf 3154255883) (lf 7852171315) (lf 121510733373595) (lf 3227973)) (node (lf 7895918115861830975622) (lf 16980091061) (lf 16242229475) (lf 3359091)) (node (lf 1843345) (lf 129206509478091) (lf 62129454063665) (lf 128653330300956)) (node (lf 7315234859) (lf 63228026216531) (lf 1056831) (lf 1753174))) (node (node (lf 14027202705) (lf 11437260579666835849238) (lf 53332555702301) (lf 3359063)) (node (lf 50031738724379) (lf 12617973936) (lf 15503777959) (lf 3473789)) (node (lf 96218610196615) (lf 14832738507) (lf 1666395641519816786) (lf 138549069316126)) (node (lf 96768768688294) (lf 7852433491) (lf 3482023) (lf 133056342933606)))) (node (node (node (lf 11208417415) (lf 11879686289) (lf 14564384967) (lf 3162411)) (node (lf 46731190542357) (lf 32439015923739) (lf 9298167940976408625308) (lf 3514795)) (node (lf 6862900449933387776138) (lf 963883583378350214) (lf 129758144512202) (lf 126453501706256)) (node (lf 12416589993) (lf 62128917192783) (lf 138554908754132) (lf 133053121708086))) (node (node (lf 5033385995) (lf 102816485367955) (lf 1008925627905638552) (lf 3391803)) (node (lf 47832447049751) (lf 68723570860061) (lf 12987084341976450662480) (lf 3457387)) (node (lf 10671579287) (lf 14564270217) (lf 139104127639757) (lf 128653061865496)) (node (lf 102815948431499) (lf 114912858284177) (lf 14020102025498824769596) (lf 126457662455886))) (node (node (lf 5301739527) (lf 12416622771) (lf 120960977551514) (lf 3162439)) (node (lf 7896026205551422750854) (lf 139100905906333) (lf 57731273482279) (lf 3539315)) (node (lf 1482921) (lf 129206509461643) (lf 13577380161131920359472) (lf 138548935098396)) (node (lf 12684992683) (lf 120410953392339) (lf 8658067553) (lf 128657491050586))) (node (node (lf 5570224147) (lf 12416639143) (lf 123709890977997) (lf 3490135)) (node (lf 50031738740763) (lf 1745097) (lf 62129454243881) (lf 3383707)) (node (lf 100617059360903) (lf 15906513101) (lf 16443662563) (lf 117659421818926)) (node (lf 11745444006) (lf 14564368595) (lf 3244303) (lf 133056611369066))))) (node (node (node (node (node (lf 1204359) (lf 138554572243056) (lf 1204359) (lf 1204359)) (lf 62125695688721) (lf 16443482325) (lf 3522845)) (node (lf 14161191059) (lf 31339772813337) (lf 121510733389981) (lf 3440987)) (node (lf 120407194837147) (lf 56630687883271) (lf 131957033582760) (lf 3539327)) (node (lf 1035923583082487942) (lf 12322848423588720623686) (lf 16309313747) (lf 131953073193006))) (node (node (lf 22541666230281) (lf 8855234388183685070992) (lf 972895731106496662) (lf 3457327)) (node (lf 17044108140563) (lf 103916399648939) (lf 6376087639) (lf 3359079)) (node (lf 33537051025429) (lf 5973286983) (lf 1941613) (lf 138548129792016)) (node (lf 15637749897) (lf 62127843418129) (lf 1990871) (lf 119859250413626))) (node (node (lf 13624500363) (lf 1089973376620331187) (lf 50033349713947) (lf 3178813)) (node (lf 118207768879239) (lf 12685107373) (lf 123709823844560) (lf 3342701)) (node (lf 1302673) (lf 58829979639883) (lf 1135039063399416012) (lf 100066027552796)) (node (lf 129205167022219) (lf 132505178579089) (lf 139104127525053) (lf 138552290541646))) (node (node (lf 5301854219) (lf 16443187381) (lf 53332555817037) (lf 3342667)) (node (lf 7969822186296669536392) (lf 4228309039) (lf 1612345298024710182) (lf 3252619)) (node (lf 56628540153895) (lf 5436448843) (lf 132506990739664) (lf 117658348077086)) (node (lf 15906218125) (lf 981902380739747986) (lf 3227907) (lf 126458870415456)))) (node (node (node (lf 319495) (lf 132503030849709) (lf 48934106488855) (lf 3490079)) (node (lf 12013756563) (lf 12416639145) (lf 139103322218653) (lf 3342685)) (node (lf 102815008776339) (lf 127007486189767) (lf 1630362445917470794) (lf 95667175669776)) (node (lf 7046766631) (lf 114363102478534) (lf 68727329415253) (lf 113261912113206))) (node (node (lf 900812294115631238) (lf 63225475784723) (lf 53332287348761) (lf 3424567)) (node (lf 30238247673863) (lf 103366643826858) (lf 6376054815) (lf 3506535)) (node (lf 12684861595) (lf 14564270279) (lf 68726792478765) (lf 100065759117336)) (node (lf 58827831877675) (lf 62128917192721) (lf 1761463) (lf 131953878499386))) (node (node (lf 918828892453707914) (lf 1482805) (lf 12765570287405265141786) (lf 3547567)) (node (lf 118208171532423) (lf 139100906021037) (lf 194621209362531) (lf 3457393)) (node (lf 1843357) (lf 12175328513094859710474) (lf 1974385) (lf 119857237147676)) (node (lf 1053944578930204810) (lf 1728595) (lf 139104060407996) (lf 128657222615126))) (node (node (lf 9961593105863934033926) (lf 1499191) (lf 68725987057749) (lf 3162451)) (node (lf 50029859676187) (lf 1548473) (lf 128108608413863) (lf 3375485)) (node (lf 10846928735012546469894) (lf 7315529805) (lf 1990771) (lf 128653464518686)) (node (lf 3154468903) (lf 1744981) (lf 3350935) (lf 1835104)))) (node (node (node (lf 10134560903) (lf 11879702673) (lf 12617996332616565440534) (lf 3309861)) (node (lf 1220629) (lf 833265998702641304) (lf 9298167940976811344028) (lf 3440993)) (node (lf 120409073901723) (lf 127008023109831) (lf 130307900334283) (lf 117657408552976)) (node (lf 11879653543) (lf 1712209) (lf 139104664576181) (lf 126456051843126))) (node (node (lf 221195) (lf 11289920815357093109778) (lf 119311441764505) (lf 3178809)) (node (lf 47830836371475) (lf 1548349) (lf 12986944728738600517712) (lf 3359083)) (node (lf 1302559) (lf 15638077641) (lf 139104396091627) (lf 119856968712216)) (node (lf 10994736874783114616842) (lf 114912858316945) (lf 68727329235005) (lf 117661569302606))) (node (node (lf 5301739531) (lf 4094107701) (lf 120410684874907) (lf 3260741)) (node (lf 7896026205551489900690) (lf 12684992669) (lf 16242262243) (lf 3391859)) (node (lf 1008893188419813520) (lf 129207314784459) (lf 13577380161132188991568) (lf 131951865233436)) (node (lf 4094042157) (lf 63228026183699) (lf 778303) (lf 138552827412566))) (node (node (lf 936845489248239752) (lf 11437260579116744491030) (lf 68725987057693) (lf 3408215)) (node (lf 32437673615379) (lf 630857) (lf 1044962122311188646) (lf 3506557)) (node (lf 127005338443943) (lf 15906480331) (lf 1666395641519816754) (lf 100067235512366)) (node (lf 96768768688294) (lf 6241853525) (lf 3514795) (lf 1884262)))) (node (node (node (lf 13355901063) (lf 16174686381) (lf 14564384919) (lf 3244331)) (node (lf 117108257235091) (lf 11584834534455804051498) (lf 6510338139) (lf 3539297)) (node (lf 8043492070650799079562) (lf 1035941177416278150) (lf 129758144512170) (lf 128652524994576)) (node (lf 11879653513) (lf 53331750412305) (lf 138554908754100) (lf 1490998))) (node (node (lf 5033517067) (lf 133603213615283) (lf 977398781112287384) (lf 3440955)) (node (lf 87421443301523) (lf 68723570810909) (lf 12987084341976316444752) (lf 3506539)) (node (lf 10671571094) (lf 15638012041) (lf 139104127639725) (lf 131951596797976)) (node (lf 129205167038635) (lf 132506252353743) (lf 14020102025498287898684) (lf 128656685744206))) (node (node (lf 3154370577) (lf 12685058227) (lf 990912328639266970) (lf 3211591)) (node (lf 1253401) (lf 9298010295745849426076) (lf 56631493189671) (lf 3178869)) (node (lf 1482925) (lf 129207314768011) (lf 132507057856721) (lf 95668115193886)) (node (lf 15906218155) (lf 133605361361107) (lf 8657969249) (lf 131956025983066))) (node (node (lf 3422773267) (lf 12282388631) (lf 139103322218715) (lf 3539287)) (node (lf 85231410240267290920763402) (lf 1745101) (lf 1621357445551554600) (lf 3408255)) (node (lf 127005875364007) (lf 15906611405) (lf 16443662547) (lf 119858445107246)) (node (lf 1450033) (lf 14832804051) (lf 3473689) (lf 1917034))))) (node (node (node (node (node (lf 1204363) (lf 1982578) (lf 1204363) (lf 1204363)) (lf 62125695672337) (lf 16443416725) (lf 3408159)) (node (lf 10403111059) (lf 31339772715033) (lf 139103053766813) (lf 3473755)) (node (lf 102814874558611) (lf 12027664488512367419398) (lf 128108541313192) (lf 83572547584016)) (node (lf 1035927981128999046) (lf 114912858300615) (lf 16309313715) (lf 133052584837166))) (node (node (lf 92918464454791) (lf 1466419) (lf 1777753) (lf 3522863)) (node (lf 47830433718291) (lf 103916399648923) (lf 6376087631) (lf 3408231)) (node (lf 51131384569883) (lf 7047028807) (lf 68727060930667) (lf 85772107743256)) (node (lf 8560118009301034123400) (lf 62128917192777) (lf 1990839) (lf 123157785346106))) (node (node (lf 909820593553113227) (lf 1089971177462849682) (lf 12765570287955625001034) (lf 3162431)) (node (lf 100615985488019) (lf 12685107357) (lf 1859683) (lf 3285391)) (node (lf 1843359) (lf 50033081278475) (lf 1080994218401956012) (lf 102265050841116)) (node (lf 837765199746654346) (lf 132506252353737) (lf 139104597410012) (lf 119861129461846))) (node (node (lf 3154370567) (lf 12685058197) (lf 68725987057755) (lf 3359055)) (node (lf 1269787) (lf 4228309023) (lf 15638257891) (lf 3449251)) (node (lf 30239724199943) (lf 6241755211) (lf 132506990739632) (lf 119857371365406)) (node (lf 8707709976289488486540) (lf 1089988771796639890) (lf 3260675) (lf 128657893703776)))) (node (node (node (lf 581639) (lf 11879702697) (lf 12617996333166656897094) (lf 3522847)) (node (lf 14161240211) (lf 12416639129) (lf 139103053717661) (lf 3318163)) (node (lf 120407194820755) (lf 113812943986823) (lf 1630362445917470762) (lf 100065222246416)) (node (lf 3825606697) (lf 13960339658) (lf 1675403390463148084) (lf 117659958689846))) (node (node (lf 900812294652559497) (lf 32439284424723) (lf 53332287234073) (lf 3473719)) (node (lf 47830433718279) (lf 103366643826842) (lf 6375989279) (lf 3539303)) (node (lf 14832345243) (lf 15638012103) (lf 68727060930637) (lf 102264782405656)) (node (lf 58827831894059) (lf 101553901283135817486237712) (lf 133056343752886) (lf 133053390143546))) (node (node (lf 918828892453732493) (lf 3825639475) (lf 121510733439179) (lf 3178821)) (node (lf 118209782210711) (lf 139100906021021) (lf 194621209395299) (lf 3482023)) (node (lf 1253521) (lf 12175328519691929477130) (lf 62129722695761) (lf 123155772080156)) (node (lf 1053944579064422538) (lf 63228026200147) (lf 1139544861982818492) (lf 131955757547606))) (node (node (lf 1187857) (lf 11437260579666835947558) (lf 53332555767837) (lf 3277139)) (node (lf 50029725442067) (lf 1548465) (lf 15504007367) (lf 3391869)) (node (lf 10847144907794660253702) (lf 7315628109) (lf 64329148555347) (lf 131951999451166)) (node (lf 11142112670088899674150) (lf 5973385299) (lf 3416479) (lf 138553498501216)))) (node (node (node (lf 11208302727) (lf 16174686383) (lf 119311441748167) (lf 3326245)) (node (lf 15944596496403) (lf 1531963) (lf 9298167940976811278492) (lf 3473761)) (node (lf 120409073868947) (lf 118211393151111) (lf 130307900334251) (lf 119856431841296)) (node (lf 12416524455) (lf 53331750412365) (lf 134706483601589) (lf 128655075131446))) (node (node (lf 352267) (lf 102816619602099) (lf 123709622509769) (lf 3309881)) (node (lf 30238650327047) (lf 68723570860085) (lf 12987084341976450695256) (lf 3391851)) (node (lf 2080595991) (lf 14027399305) (lf 132507057873101) (lf 123155503644696)) (node (lf 102816082665643) (lf 123709085573321) (lf 14020102025498824900700) (lf 119860592590926))) (node (node (lf 2080514055) (lf 7852204085) (lf 120960977617098) (lf 3293509)) (node (lf 7896026202252887867526) (lf 16980091053) (lf 1892455) (lf 3424627)) (node (lf 160532187676712) (lf 129207314800843) (lf 13577312604388730732592) (lf 133051376877596)) (node (lf 7315267629) (lf 12470404365078758055954) (lf 210015311609918) (lf 123159932829786))) (node (node (lf 1204243) (lf 101717107957911) (lf 105181121517887267174711324) (lf 3424599)) (node (lf 50029859659795) (lf 178126521466952) (lf 1908841) (lf 3539325)) (node (lf 100616656707719) (lf 13758980237) (lf 1666395641519685682) (lf 102266258800686)) (node (lf 11812593834) (lf 7852466261) (lf 3547567) (lf 138553901154406)))) (node (node (node (lf 13356032135) (lf 11879653521) (lf 14430134471) (lf 3309867)) (node (lf 810733705035423890) (lf 11584834534455804051482) (lf 6510338135) (lf 3162467)) (node (lf 8043618171440365453450) (lf 1035945575462789254) (lf 129758144315562) (lf 131951059927056)) (node (lf 15637815465) (lf 62127843434513) (lf 134706416484532) (lf 138550679928886))) (node (node (lf 13624254603) (lf 133603213631667) (lf 1008925627905540248) (lf 3473723)) (node (lf 100615985504407) (lf 68723570745373) (lf 15101305049) (lf 3539307)) (node (lf 1302685) (lf 8560262142083443769480) (lf 139104396091597) (lf 1245208)) (node (lf 102816082649227) (lf 123709085573265) (lf 139104664527069) (lf 131955220676686))) (node (node (lf 5301854225) (lf 12148170901) (lf 120410617757850) (lf 3342663)) (node (lf 10330428896601853558792) (lf 4228341815) (lf 1612345848116297798) (lf 3277173)) (node (lf 12081004712) (lf 981897982156300426) (lf 132507057856689) (lf 100066161770526)) (node (lf 12685025453) (lf 120410819158163) (lf 3162371) (lf 133055537627226))) (node (node (lf 5570256915) (lf 12282290327) (lf 139103053766869) (lf 3211609)) (node (lf 85232590957988797898440714) (lf 14228750536) (lf 132506789404873) (lf 3441023)) (node (lf 127005338427527) (lf 15906480269) (lf 16443662515) (lf 123156980039726)) (node (lf 26941189365777) (lf 16443416787) (lf 3522841) (lf 138554169589866))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x202e1cd84a10709 0xe3a406c33305fd 0xcac1c7480f872a 0x17438d48118726) (w 0x205637d86a49027 0xe3a311c6e70c45 0x39c1574817876a 0x206e07d87a69033)) (q (w 0x1a5221cc43905fd 0x3ec3d4481d8dce 0x1be42eb481f8fb2 0x1bec37c48218bf2) (w 0x12ec411c5d70d22 0x1fc41d6871a904b 0x195c3478614904f 0x1aaa414c2f702ae))) (q (q (w 0x20ae27286ab8be6 0x115a409c8130ed5 0xc5c1c9482d86ae 0x2032418c009105f) (w 0xdc41c8483386e2 0x20de37d86c8906b 0xeec17f46f98df2 0x17dc30743b5876a)) (q (w 0x20e60e081fa8777 0xe4241dc16903dd 0x11a43aa483d872a 0x1c0c2eb483f8fba) (w 0x175c2fb87049083 0xc041c8460f8c1e 0x21161d684ba9087 0x1f1e24e849f0f8d)))) (q (q (q (w 0x1f1c3e484a50fad 0x211e12080088f8f 0x141a424c0cf0279 0xbfa425c32f09da) (w 0x2136195831d0766 0x90a427c20d03ed 0x7742e4485184b6 0x14d42b2485383b6)) (q (w 0x215e29a851a90ab 0x1a4a42cc29102bd 0x1a6242dc6ef0de2 0x1a6c334485d8d36) (w 0x17c62f8862c8cd3 0x1a0242fc2df0ec1 0x218634886818df6 0x18ea431c5f50c81))) (q (q (w 0x219e30388658de2 0xbfa431c8630d11 0x175a434c47b076e 0x122417f46ff8dfe) (w 0xa4c42c486b8916 0x120c1a8845a90b3 0x10d621a843890db 0x1f2221cc5f30c49)) (q (w 0xbfa312c4a10956 0x44c004486f8762 0x12743f14871821e 0x17d431848738fde) (w 0x21de306827310eb 0x182443cc6e70ced 0x19ce37d867290f7 0x36a43ec5f10c11))))) (q (q (q (q (w 0x17dc313487f810e 0x220624182fe8c4f 0x1bba441c6730d21 0x17d430648858de2) (w 0x1836105815e8beb 0x7ea443c64f05ed 0x17b430b488984fe 0x22c22c45ed82ae)) (q (w 0x1836107860c8c2f 0xb1417981d90559 0x223616482ae9117 0x1e8a447c1150279) (w 0x22448c7a7093e 0x4340044893837e 0x7040fa48958222 0x2266088813c912f))) (q (q (w 0x18aa44dc21705e5 0x9d414f889d90ca 0x216e42d84bc913f 0x7e2450c10f0011) (w 0x127c25c48a382fa 0x229e37d8666914b 0x1a0a454c3c710d5 0x22b633a88ab8de2)) (q (w 0xc2c1c848af8892 0x1fb2459c86b1163 0x17743f648b58bb6 0x188e311862c916f) (w 0x18b63ae82e30eed 0x18b417482e10ec1 0x22e61ac84568c5b 0x1f6245dc17d03f5)))) (q (q (q (w 0x7d245ec7f307a6 0xef4106856903ba 0x1dc425487e0917f 0x1dc425787c29183) (w 0x1dc425687d2895f 0x2316264876c9187 0x1f5a463c4c90fcd 0x7da464c74f01da)) (q (w 0x21342b548cb837e 0x159c19a8506909b 0x83c0fc48cd8ad2 0x3ac3a848cf82e2) (w 0x1c0a468c7a90ed6 0x22dc40147038d36 0xb0c11b82ac916f 0xccc19c856a91a7))) (q (q (w 0xccc1b883ca91ab 0x1b3246bc3910726 0x11ac3eb46cd8be6 0xcfa46cc74f0fde) (w 0x152a46dc3b909fe 0xbf41e548dd86f6 0x1bec35a48df85f6 0x238e18c839091c3)) (q (w 0xa82472c49f0fd9 0x23a615d88e7835e 0x23ae0ac815d0529 0x23b618083cd0849) (w 0xab4158808d048d 0x23c637386d691df 0x20dc35a48f38c7a 0x1bee37d86d28d6b)))))) (q (q (q (q (q (w 0x152247ac5250acd 0x23de2b5856706f6 0x30409e48f98346 0x23ee18b80208183) (w 0x23f63c881690fb1 0x1fb447fc4a30ee1 0x156435a85109203 0x33406480088d6b)) (q (w 0x117c09e83591207 0x159c1d98548920b 0x16943f949078ad6 0x168c3e847f38b52) (w 0x15223f9c7f30f96 0x141c466890985f2 0xaba483c8f9120e 0x2412485c25b04c6))) (q (q (w 0x1092482c13d0842 0xe4c486c8d708aa 0x44c09d8009062e 0xbc44838905021e) (w 0x16a40a088eb028a 0x1f0c3e987e10b5a 0x1fb424e84a11202 0x6dc0fb490791ca)) (q (w 0xacc0ed81ca921f 0x129c3eb4911855e 0x1ba42ef49138f72 0x55c0008611122b) (w 0x246637886d4922f 0x1b4e2fc86d30ae9 0x1fd448dc5a90fa5 0x247e1a0850c923b)))) (q (q (q (w 0x201c490c5a50fa5 0x1e3c2d387d09247 0x16b42d2879a924b 0x177c000479b924a) (w 0xcac18f45df8bc2 0xe4c1c785ab0bc3 0xc003835901ae 0x32c0638008924b)) (q (w 0x24a60ec81ca924f 0x72c16281d905e5 0x2484123492b839e 0x24b643286a69243) (w 0x24be13a82311245 0x732498c199030d 0x24ce0fc81fb0416 0x2214365493582c2))) (q (q (w 0x2496492813c8d97 0x4f249bc01d0721 0x249230bc10f0c2e 0x23943e949258226) (w 0xe4c2f0838e9273 0x24ee0ec81cc8bc3 0x249a49ec6f10c41 0x126a05fc0bf124a)) (q (w 0x76c179493f87fa 0x24ee48381cd1276 0x7dc039821711ad 0xe4422a84251276) (w 0x43c00483170726 0x241409d8113022a 0xcdc01740739272 0xbca0c1c18311f6))))) (q (q (q (q (w 0x56c47dc22105ba 0xf040c1493b82b2 0xc5c1c8893b019a 0x44c08a810f0012) (w 0x24e42d485ad120e 0x24e2039c13f00e6 0x5144864907920a 0x2406683170726)) (q (w 0x241c089810f00e6 0x6bc3c440739272 0x50403949078f62 0x1fb425087c280e7) (w 0x250608a8458921b 0x24324a1c04508bd 0x12843db407380e6 0x1f82489c913093a))) (q (q (w 0x251e3f68945893a 0xbfa039c90100e6 0xe242a589498772 0x116c20f83db06fa) (w 0x8c4151494b88be 0x17dc321494d8baa 0x146c29285bc8bef 0x1d2c26984750576)) (q (w 0xe4c18b83190faa 0x24486849f0ba2 0x23fc039810f020a 0x190e24e87e10ada) (w 0x253e4a283571219 0x1bb403980410c86 0x146a321c6390bf2 0x135c3e1835709a6)))) (q (q (q (w 0xaec2de8525123a 0x127c25085d108ea 0x24143a549518ada 0x24143ea49538e92) (w 0x4fc4a989510f8a 0x23fc24f84a100e6 0x1bb424e86430fc2 0x2231cc6390bf2)) (q (w 0x324321c4211286 0x250e47f813d019a 0x21cc15d813f0e99 0x21ce47f849d1286) (w 0x1f5415d813f0e95 0x253414e80e710e6 0x127c2ea82310c72 0x134a31cc1a911fe))) (q (q (w 0xde428d838909de 0xabc098849b06fa 0x116c1fe83e70122 0x1e8c1ab811508be) (w 0x128403987c70f6a 0x4f2098c8ff093e 0x18e409888738192 0x23fa4a1c8ff0ada)) (q (w 0x3343214951827a 0x18e4098894312a2 0x20ba321c8ff0ada 0x43c3d0800906ae) (w 0x1cc32181150082 0x18e409888ff0942 0x28c09e46398ada 0x127431c87e08c87))))))) (q (q (q (q (q (q (w 0x1f1c2d687908c73 0x20c608788309287 0x146c0ee894b0082 0x16a43c684d306ae) (w 0x85c46e494b8b5a 0x240bd838f03f2 0xa5c020810f038e 0x134c28d81dd0262)) (q (w 0x1ed41ab878f0b56 0x128447f856d1296 0x127431c8943093e 0x31c09e413180e6) (w 0x116c1fe83e711bb 0x1e3c1ab813108be 0x18e44a1894b0f6a 0x128424e80730ada))) (q (q (w 0x127c49188ff093e 0x1f1c2d287de8263 0xd5c26985228c73 0x5a427249438f82) (w 0x7ec352877b1297 0x1bb4180801f0bf2 0x2415d85bd0726 0x44c23088910e96)) (q (w 0x115c08a810f020a 0x131c2c2852508be 0x1ed41ab85230a3e 0x18e44a185a50faa) (w 0x17443f9879b09ae 0x127c250849d00e6 0xe4a082c13111fe 0xd5c29184d309de)))) (q (q (q (w 0x127c25080730f6a 0x1616082856d0262 0x1f0a2e8c9030279 0x16a4269852306ae) (w 0x4c425080730b0a 0x1ce4a281050ada 0x41602080430a45 0xe4a039c0730fd9)) (q (w 0x127c3da413186ae 0x14d428e45858f72 0x18e641b86668bf3 0x7da333c58b0b8d) (w 0xb2415646a58382 0x1fce15a85ca8f37 0x67401748378b16 0xcee20d80210676))) (q (q (w 0x171a44ec89d04dd 0x253c3f648ff8a6a 0x241408288309287 0x1fb425087c309a6) (w 0x20c64a185a90b4a 0x24e24a1c08b0279 0x1e72418c9011062 0x127c49cc7d30b5a)) (q (w 0x16ac269494f8fda 0x20c44a349518b4e 0xe3c18583ca9063 0x11fc44049538726) (w 0x117a4aac4571103 0x255e20f831110e2 0x222c2c6250b09 0x9842e54625803a))))) (q (q (q (q (w 0x1b5649e86d492b3 0x199e2b985250ccd 0x116249ec05d0e31 0x314004495b822e) (w 0x257618b8008818b 0x107c18588811171 0x22024afc3590726 0x25861c984570616)) (q (w 0x18fc4b1c6cf0d75 0x6bc4a6851312cb 0x173413485c692cf 0x7740f081f692d3) (w 0x25b60ef81f692d7 0x25ac2e6896f83b6 0x25c60ca81f692d7 0x7ec0ca801b030d))) (q (q (w 0x9842cf497383ee 0x258620f896092eb 0x1040fd49778726 0x251a4bdc93312f3) (w 0xbfa4a3c07312c2 0x115c23f848312ae 0x240403989471226 0x9a42cf4947883e)) (q (w 0xdd44abc5cd0b8e 0xd8422982fd12c3 0x169441880731226 0xdcc4b049138086) (w 0x20c4039836305fa 0x257448949618b4a 0x251c0218961021e 0x251e4808423027a)))) (q (q (q (w 0x18fc4aec231053d 0x1aec0fb85f30eee 0x151c28681cd0ac2 0x171c15a852503c6) (w 0x109441984030b96 0x39c41885d5019a 0xd440398901022a 0x114c22a89130722)) (q (w 0x251c1a0804312c2 0x10c4b0810f0012 0x259c3d847779202 0x240408a80e70eee) (w 0x1ff41a0804312c2 0x6bc28847779062 0x7dc2f987810d76 0xa7c0e685610c7e))) (q (q (w 0xad429281e30a8e 0x20cc20185cb0b8e 0x1ea44818231084a 0x16a441885d50992) (w 0x1cc480811501ce 0x1154489839106a2 0xd04021896108a6 0x20c43fe8777128e)) (q (w 0x14444b282a08eef 0x15840fb8787035e 0x14940f18547039a 0x100c2e585c7056a) (w 0x1ebc48184251066 0x169441885d50ff6 0x1cc480811501ce 0x1154489839106a2)))))) (q (q (q (q (q (w 0xd04021896108a6 0x18fc4734787928e 0x1aec0fb85f30eea 0x151c28681cd0ac2) (w 0x171c15a852503c6 0x109441984030b96 0x1e543c589030992 0xe443c387770f2e)) (q (w 0x114c22a891306a2 0x39c0218961022a 0x240441880730baa 0xd044a385a90b5a) (w 0x2514482890c8eef 0x1dde3f689010eee 0x18ac3c3c6f10d6d 0x1ddc1c9890c8ff7))) (q (q (w 0x13244914777928e 0x17bc35384e51067 0x18ee2ea82a30c76 0x239e23f83dd08ad) (w 0xdec22b857d0b8d 0x239e47382ff0906 0x1dec0b481af0c75 0xc64118897b0f96)) (q (w 0x4540048891003e 0x185c22d80e70226 0x20c43e683011202 0xe4c19588e70fa2) (w 0x1cc3e38585071e 0x2594287463b8eee 0x1dec482c1af0542 0xad4292897b0992)))) (q (q (q (w 0x172c2e3801f0f96 0xffc00488910b56 0x39c08981150f1e 0x185c22d863b07ce) (w 0x239c3e8888108ae 0x20c403985d50f9a 0xe3c19587c71202 0x18ee3bb85850726)) (q (w 0x1f943bf84c91209 0xc6415a852512f6 0x22442e585c7003e 0x44c08a83ff0012) (w 0x185c22d83e701ce 0x239c44087eb08ae 0xcac31d849f0fce 0x1cc2ea8393071e))) (q (q (w 0x16143e389011062 0x974121463b8eee 0x239e16485ca8487 0xf9a482c3e707fe) (w 0xa34179490d87fe 0x25161dc83909227 0x91a4a3c2c90b91 0x15842a3496184c2)) (q (w 0x72c2e481f912cb 0xe44490815d04c2 0x22400486250036 0x20c403982af0562) (w 0x4f405f835906a2 0x1f1c480863b022a 0xb243bb88e50b0a 0x1324289462580e6))))) (q (q (q (q (w 0x2472490c91d1246 0x1adc49048339066 0x25ca2f7c62b0bde 0x6a40d7877b1236) (w 0x20c43e683410bde 0x161405f86251122 0x2394480863b0f8e 0x24cc3bd45ef8eee)) (q (w 0x17bc497816102d2 0x224441885d5123a 0x2fc3c780a30c4a 0x18ec3e3858506b2) (w 0x2fe3bb88e51202 0xe440af896512d1 0x25ac0fb801f02e6 0x6a40d7877b12f6))) (q (q (w 0x1aec49045ef8f9a 0xad4150863f0be6 0x43c00485ef0baa 0x114c2c2835106b2) (w 0x2fc09e80e70f8e 0x1f3431288911202 0xd04418877711ca 0x248a35bc0730c76)) (q (w 0x17cc31f894f129a 0x173429285110d76 0x114c00485ef0d6e 0x2fc09e80e7021e) (w 0x23943e686251122 0x18ec1a0835106b2 0x1cc3bb87c70b0a 0x1ae2039c9011062)))) (q (q (q (w 0xa7205fc6d70dce 0x13fc2b245858bee 0x17ce20285cc8bdf 0x1982312c6e90cd9) (w 0x22843f0463b8dd2 0x19b623c88688cc3 0x11f435bc3bd0989 0x1dde0fe85588daf)) (q (w 0x1f1e198832f034d 0xe42418c5270b79 0x6c09e4869861a 0x228629385589123) (w 0xe4a354c6e70d51 0x11ec17f46e7862a 0x240600f842491cb 0x141a497c10f0279))) (q (q (w 0x25362b28569033e 0x253e219843705fd 0x2392311c62303dd 0x199c28648e588f2) (w 0x259e021838e8ccf 0x14424b5c1c303f5 0xcb41c8497392c6 0xede1db886e92fb)) (q (w 0xbdc00089150c9d 0x8a411789168c9f 0x170c13485a090df 0xf1e1e382fe8b43) (w 0x171a2e1c2c50561 0x188c13a49158806 0x1f1e3e3831e8c47 0x125624a82fd092d)))))))) (q (q (q (q (q (q (q (w 0xe2224bc69b0da1 0x11f42e5497f86ae 0x260e02e870e9303 0xdcc22c49858eea) (w 0x2ac09c498788be 0x1bc43034989895a 0x263641184b69317 0x111c4c7c8ab0df9)) (q (w 0x12742ed84670bae 0x16942d484d29323 0xd0c1a3864e9327 0x262443382a08687) (w 0x10c1b0486781d6 0x167a4cac45908ae 0x15224cbc2610b06 0x454157499986fa))) (q (q (w 0x267611085669337 0x12ea4cfc5270a19 0x4e24d0c4131106 0x1a0a4d1c0fb05c6) (w 0x112c4d186839316 0xf0c1e3498b81f6 0x15940f089988787 0x1b3c34343c78ad6)) (q (w 0x1aee28984470d76 0x1b3e13082690559 0x269617180eb0271 0x7ea4d3c4670895) (w 0xd041c7497192e2 0x112443084b69353 0x17ac32586649357 0x146a4d6c001069a)))) (q (q (q (w 0x125c34c49af8a76 0x13e41d38554892f 0x21d643a867a874f 0x183c09c49b184e2) (w 0x21f643e82709367 0x19de33b881d096d 0x61240ec39b0aa9 0x1c0c33d49b5832a)) (q (w 0x268a381c4130bae 0x1bf42eb49b78c1e 0x26e6233898c8dfb 0x12da32cc65905ed) (w 0x1bbe37786f10d26 0x1c0e05d82e70e05 0xe3a4ddc2e70ee9 0x1a6c33d49bd877a))) (q (q (w 0x26fe2fb87048cf7 0x18ca4e0c5d70546 0xe541c446338c9a 0xaec14f49c38602) (w 0x271e14182f2938b 0x16f2013c02700e9 0x1a6634c869b0dea 0x4e24e4c8610971)) (q (w 0xdec26249cb8176 0x1be42eb49cd86fa 0x1a5443c84108df3 0x194e32982f68d2b) (w 0x26a24e7c6cb0b6d 0xd0428f49d1872a 0x11ec22b49d38352 0xc041c649d586aa))))) (q (q (q (q (w 0x275e07d844a871b 0x276620988830965 0x175a32bc65705ed 0x1a6c34447018e02) (w 0x1a6e08c845e8d13 0x9c24dfc9bf0bad 0x1141af49db8176 0xa7a4eec51d0a36)) (q (w 0x26ec3ae49bf937e 0x26ee41184b88ebb 0x11224efc2b505e5 0x20b24c7c5d7131e) (w 0xf2c1c849e188f2 0xb1c15749e3803a 0x168620285a093cb 0x268a46dc30d11b5))) (q (q (w 0x12744d349a38952 0x21162ee8844934f 0x227a4e5c2e71395 0x107419d489f85be) (w 0x107624f89a08677 0x26e2433c2e310cd 0x127c4ec49a1893a 0x26ae24e89aa9373)) (q (w 0x22f4c5e90001 0x178c00045eb8bd6 0x17962f280008bc7 0x55a000c5e70001) (w 0x184c0ab45e78c22 0x55e30a81568c23 0xbaa309c64905d5 0x194417b42eb8c8e)))) (q (q (q (w 0xbde32a82f68c2b 0x180a2ebc7050bad 0x19342ff46038de2 0x181632686048bff) (w 0x196a323c6e90d3d 0x1ba430d46498dd2 0xbae37482ea8c37 0x18522f1c6eb0bc5)) (q (w 0x1b942f246158dd6 0x184637286108bcb 0x2326c6e50ca5 0x1b1c17b40018d8e) (w 0x17a634785e885ef 0x17aa328c68f0cad 0x66442545eb8c96 0x194e1ff89968c97))) (q (q (w 0x272a32ac37b12c9 0xb844744657895a 0x1a3e254898a8cb7 0x1c0a34fc5db1341) (w 0x141c2b546c7895a 0x1b962a481e102b2 0x3cc4e246e9929a 0x1bc613b88508dd7)) (q (w 0x72a381c8ab0df9 0x23c48847058082 0x1be42ac484b800e 0x18a62f486288df3) (w 0x195a474c351071d 0x14fc4a6496581da 0x15ac0f085489317 0x78c2a349978aca)))))) (q (q (q (q (q (w 0x17ac35149a18b96 0x272e2f58670938b 0x17324ecc005023d 0x149c37c49e78592) (w 0x39c1e684588df3 0x26224f5c41113d3 0xf541a1460f8c1e 0xc18f83908687)) (q (w 0x18e41c243d586c6 0x15c42dd46398aaa 0x1dde29287768ae3 0x152a4f6c3ff0b95) (w 0x146c29189ef83ba 0x271e0fe89c693e3 0x1ac24f9c0b10821 0x16ac3c046b18ca2))) (q (q (w 0x19e64b1867893eb 0xc0c264840f0a1a 0x104a4fbc3d3068a 0x20a2421c8791086) (w 0xc22297c5310a5e 0x171a298c5eb0cbe 0xd5c4f848299342 0x3b423584489343)) (q (w 0x9a613485cc93f3 0x17324fdc3730a35 0x132428649fd85b2 0x123c24882fe93ff) (w 0x1b162f686c48923 0x255c48ac4011229 0xcbc19585649403 0x15a419a85669407)))) (q (q (q (w 0xe400585ea940b 0xdd41b04a07870a 0x171c1ff89569413 0x28361cd88249417) (w 0x283e29b83550a35 0xd3e1c28039069d 0xd9e1b783670a19 0x16ea359c5ed0d65)) (q (w 0xd7422d46ef8dde 0x284622982ae86bb 0xaba509c2c90561 0x12da2c1c5cb0b06) (w 0x11d425b46958d2a 0x285e12e8246942b 0x286e1598a198562 0x2876199833910a9))) (q (q (w 0x287e22d808f07cd 0x212a510c303081d 0xd8422d484b8122 0xf9c003808f1447) (w 0x13fc2694a25932a 0x289e29a885513ba 0x1206242848105fd 0x146c291837d13dd)) (q (w 0x184430e81b4890b 0xd3c31d88868c23 0xaec34c84b8869f 0xd04333461d88ea) (w 0x199e22c845b079a 0x20324f7c5370a35 0x115a406c40106f2 0xd544d74a1f943e))))) (q (q (q (q (w 0x14f416685cc935f 0x28ae02680749453 0x186e2f3861b0365 0x1dd2516c4f709c5) (w 0xd0a395c72b0162 0xf4c5104343879e 0x28860548138879f 0x28be1be837508ad)) (q (w 0x1722518c37905fd 0xb141794a338a82 0x111c1a0838c946b 0xe363398681081e) (w 0x268424282fd143d 0x28e61ab838e946f 0xc2251dc351143d 0x17ac4d6865f05ea))) (q (q (w 0x1124008803b00f2 0xbd6208840f088e 0xe4a4d6c1dd038d 0x28fe4c88a3d8682) (w 0x15cc2bc82530b21 0x290e29e85c89483 0x291620283ff1059 0x28ea4f9c42d13e5)) (q (w 0xeb425c4a4785fa 0x28de1ab8a369493 0xc22525c4970ab1 0xc26208840f0022) (w 0x27ba17ac3d305e9 0x185432e49ef86a6 0xb5c169815e949b 0x294617d8492949f)))) (q (q (q (w 0xe32529c357101d 0x13a41c8438d87a6 0x2956197839089d3 0x163a52bc30109bd) (w 0x9641fb86510dc2 0x205a1fbc5bd0b6e 0xdd42b2458f86a6 0x1b861d989488b6f)) (q (w 0x1b9240bc0bb1345 0x1b964a6838f06ea 0x26722dbc5b7132d 0xcbc4cb49498a02) (w 0x123c2e549978722 0x19cc34082f494b3 0xe4a17ac4b70d22 0xf7c22c4a5b8632))) (q (q (w 0xbf429f895694bb 0x29861bd82fe94bf 0x151a4c5c98b05fd 0xf4c2084a6385fa) (w 0x299e1e9840e94cb 0x29a622388ad0829 0xe2a431c8630541 0x172220bc457082e)) (q (w 0x17dc1504a6b8b2a 0xbfc1be856494db 0x29c604883e694df 0xbca539c1e10b91) (w 0x1a6425b4a7583fa 0x211253bc4750d33 0x1bba525c3ad1496 0xddc02546ef88ea))))))) (q (q (q (q (q (q (w 0x29e607984488097 0x29ee0a0828f0eb9 0xaca53ec0cd0279 0x1843ba4a7f8382) (w 0x2a0615d85bc8eeb 0xa84541c1a903ed 0x2a1e0e282b2950b 0x2a2607a80f90bd5)) (q (w 0x2a2e158825d0565 0xac2546c05f0e1d 0x11a44d54a8f8216 0x2a4e02f878c9523) (w 0xac254ac21903ed 0x158c0fc4a978382 0x2f605e813c8ac7 0xf922b1c4eb0ac5))) (q (q (w 0x13cc0fc4a9987f6 0x25c40c381fa9537 0x299c1e988ae953b 0x2a7e10b81f8915f) (w 0x2a8622d808f08ad 0x7ea551c21903f1 0xfec22c4aa58a2e 0x16242d74aa78802)) (q (w 0xdc41b14aa989a2 0x103a555c3910726 0xab2556c44d115a 0xdd41af4aaf847a) (w 0x10fa558c5230a3a 0xaba21dc43b05f6 0x13cc0c342418482 0x77c0f085cc887f)))) (q (q (q (w 0x7421180d69567 0x2ade0ba81f4956b 0x2ae616282c302bd 0x2aee158808d0559) (w 0x2af62be83ff0b3d 0x20c255fc88108b1 0x143a42dc3ad10b6 0x7740fb4ac18a4a)) (q (w 0x56410688cc9587 0x24be064892e958b 0x28c2563c0890011 0x28c622f845b07fa) (w 0x2a740c381590399 0x2b2654e80411266 0x24ca565c1bf1435 0x85c0fb4acd82f6))) (q (q (w 0x227644e829e959f 0x26b629189ad0a35 0xe4c1c7832b1461 0x2b461ab85228657) (w 0x12f645084970979 0x172c2e4837d0925 0x23ce479857695a7 0xc1a56ac2310aed)) (q (w 0xde41e54a4d949a 0x2b6648c857695af 0x9ba56dc62703dd 0x87451a4add8462) (w 0x2b86030871895bf 0x152a353c7870d4d 0x43c4a14ae383c6 0xf9c1fe845a9287))))) (q (q (q (q (w 0x1c06b469b8d36 0x7842a34ae58006 0x2ba61fe83e695cf 0x1f92575c2770279) (w 0xc3c4a24aed82d2 0xbfc1ee8abe928b 0x265e1dc899695df 0xbec23f89ed157d)) (q (w 0x2bc61dc831e93db 0xb7c11482b70539 0x2bce046813c856f 0x2bd60d784c90a1d) (w 0x51c0394af78fb6 0x2bee196831e95f3 0x25e07780970255 0x2bf628e83750a45))) (q (q (w 0x2bfe030806b0e15 0x2bfc3b1805d0e25 0x2c0e1cf855a9603 0x2c1617482e50ebd) (w 0x1e4a583c06b0ed1 0x3ac3a44aed95da 0x1d52584c7a10ec6 0x2c2e3d6876f01d6)) (q (w 0x1552586c5390a39 0x177440e4b0f8bb2 0x147457182b0903b 0x16142eb4ae395fa) (w 0x11a44e4844a8b0b 0x187a4e4c5d50ba6 0x6ce0d9861f8bd2 0x2c46292846113cd)))) (q (q (q (w 0x26aa42fc85f0ebd 0x243c0af4b1387a6 0x2c5e1498291162b 0xa3c0a08b0514f5) (w 0xb8c3c54a7b962e 0x50442f4b1785ce 0x29ee1478a7b162e 0x1d7258cc3451391)) (q (w 0xbc453d475d960a 0x2c1608882b094f7 0xfa258bcb1710bd 0x167a58dc45107fa) (w 0x173458ec5c9080a 0x2c860cb81f8963f 0x43409e419b8336 0xd141ce89c89647))) (q (q (w 0x2c9e048845e964b 0x9e428e81e30559 0xab213cc1bd12a2 0x2c745144b2984c6) (w 0x23ba514c2cd0a7a 0xff41f24b1d859a 0x17ce2f9859e9657 0x2b12596c85303ba)) (q (w 0x14f428e4b2f8a82 0x2ca612d8b289663 0x1efa2f9c5f30b39 0x1d6a599c39d075a) (w 0x1e9a3adc46708d2 0x5ec4bd4b35912a 0x174c1028a4a966f 0x174c5484b398baa)))))) (q (q (q (q (q (w 0x2cf61e1856a9677 0x1d1a59fc0610f41 0x159a5a0c7a708d2 0xbc40fb4b438a6a) (w 0x2d1e3258390968b 0x16b45a4c2df0f39 0x2d360cb81869697 0xe125a5cb4b0f61)) (q (w 0x51c3d34385868a 0x2d460a28722969f 0x261e22f898706c1 0x45453e892f0011) (w 0x21cc004492f837e 0x2d2c0df85d096a7 0x109c1ce84ba8ba3 0xf342e5842511b2))) (q (q (w 0x2174225844d08c2 0x2d562ea85d30d12 0xd145aa86bd1241 0x1ff43e187e10816) (w 0x7c14a8aab04ca 0x29ec2d681f9032e 0x7040df81a916a2 0x51c0048b4b125e)) (q (w 0x4ec08682a905e2 0x2d2c0df85d101ce 0x2cec3a445d1827e 0x2d1235ec7b90f6e) (w 0x45415845d18ba2 0x24be563813c9243 0x1df63be82e50f21 0x2d163bf82e50f25)))) (q (q (q (w 0x1e225a5c2e50f39 0x11d43f145d18ba2 0x1eda3adc75b0e9a 0x1c8a5aac71700c2) (w 0x16b45a54b5780c2 0x2d2c3c445d18ba2 0x1e6417287849697 0x19de33b8a648f0b)) (q (w 0x1a525acc4c90f29 0x1c3a5adc5d50ba6 0x151a386c70d05ca 0x17240e08b5d86fa) (w 0x5cc0fc4b5f8b96 0x2d8e0bf81fa96c3 0x273e450858b139d 0x148a558c1c11561))) (q (q (w 0x168c5544b658382 0xd141cf86b496cf 0x2c420e46b58ba6 0xbe417d849896d3) (w 0x23663ad88d896d7 0x16240e085a309a1 0x906120808f1576 0x172a5b6c5270ed9)) (q (w 0x9945aec5c916ba 0x2c86590829496df 0x16242d284511655 0x2dc60bf81f888a3) (w 0x124a5b9c01b03f1 0x12441bc886b1102 0xe6c25c4b75880a 0x2de616482f296ef))))) (q (q (q (q (w 0x9a629a826911fd 0x2dd62e48b750b99 0x17225bdc3c30989 0xb4c44d4b7d8a6a) (w 0xf040aa4b7f8c5a 0x217c1458b7e9703 0x2dfe313867c90bf 0x10408e82410395)) (q (w 0x90611e82ad055e 0x8dc12d889b0eb9 0x2e161a2844a9707 0x11625c3c3c905fd) (w 0x6bc2874b898216 0x22d645a88089717 0x20ae264882b0e01 0x7da534c3d314d1))) (q (q (w 0x16b43e94b8d8416 0x2e460a38770971f 0xb8c49c842d0fda 0x142216fc73f05be) (w 0x10b43f64509866a 0x2e4e3e989398e7e 0x1ed25cac3450ffd 0xbca5cbc731085a)) (q (w 0x7ca5ccc20b05ae 0x2b0c56241f38352 0x228c5974ac59146 0xb7e0a082de9147) (w 0x1dc20dcc1b903ed 0xb7e16f8b9b85c6 0x2e7616a82d102bd 0x2e7e110821d02bd)))) (q (q (q (w 0x67c5d0c19903f1 0x265e17c89969747 0x2e9617c83631021 0xe5422588611149) (w 0x12941c983910682 0x2c8c44c8008914b 0x2e9e181841c9647 0x13445d4c17502bd)) (q (w 0xac40df8ac69757 0xfc0264bad855e 0x2a4e549870e975f 0x19525d8c59905fd) (w 0x23c58d465583c2 0x12e01f804a9637 0x275a21fc01f087d 0x176445049d78952))) (q (q (w 0x20c62ec88309143 0x27e2532c4a514c9 0x129c1e744a98952 0xcce199897c879f) (w 0x28a24bec5dd16ed 0x129455649f982ba 0x292e2ee8a4a9453 0x12f242dc5dd10b5)) (q (w 0x12b430744bd8bb2 0xbd624e82f4895b 0x35606a800501b1 0x27ca06cc5dd074d) (w 0x129453343a7893e 0x1286250897c8c1f 0x2e0a4bec0071595 0x176c30e49f384ba))))))))) (q (q (q (q (q (q (q (q (w 0x289e17c8a268c3b 0x29a2457c4a5115d 0x12ac4fb4a67894a 0x1296252838c8957) (w 0x3524fbc1dd0a8d 0x18a2534c145029e 0x2bc12982330076 0x15cc224844700f2)) (q (w 0x13241e98a650af2 0x17ec03640798baa 0x99417940af8bca 0x2aec0db81f102be) (w 0x134a119c1751572 0x28d2129c4f10b0e 0x15fc4ba44f191d6 0x10c229836292eb))) (q (q (w 0xc002811a955b 0x2cee1e98b3a9597 0x10725bbc3151539 0x11625c1c5d30c86) (w 0x3cc5894bb388c2 0x1382589c2df0ba6 0xc4ec4bb58992 0xd5c19549d9827a)) (q (w 0x2ee647582f2976f 0x24925ddc9250011 0x13b44984bbd92be 0xb843c444ed803e) (w 0x17542e98a769263 0xa2c16982f294ef 0x2f06467815f177f 0xe743924bc38a82)))) (q (q (q (w 0xe743a44bc58f8a 0xaec53b4bc78e12 0xb7c5e28bc71793 0x1140ee81cc9797) (w 0x2f361c781f70a32 0x2f3e376881509c5 0x2f0c5e68bcb0fd9 0x4fc2b485251262)) (q (w 0x2d2414b8145028e 0xb7c5e44bc3872a 0x2e7413d82f29793 0x18b45a481f902e2) (w 0x1dcc5e48743052e 0xbca5e5c2e30a4a 0x2f4e0af8bd18516 0x2f0c1ca8bcb0ad1))) (q (q (w 0x2f56145815e9797 0x2dac5bd4bd7851a 0x2f3a5b5c2fb12fe 0x11843b285bd0606) (w 0x2d242e98b7b0b5a 0x14942b584f705c6 0xce45b587630ad2 0xaec325850705f6)) (q (w 0xb740ad87730e86 0x5f43b5816105e6 0x15a429c8bd703f2 0xa5c3168b490ad6) (w 0x78c484453985c6 0x5c413d82f30a0e 0xa5c31681f902fa 0x1da40a685391692))))) (q (q (q (q (w 0x15a42b582e31796 0x57a29cc3951786 0x217c5b5c1f902e2 0x18b42b485390a82) (w 0x2d2417182971786 0x7340fb4539872a 0x217e0b081f88c5b 0xf3c27286a3099d)) (q (w 0x229c3398815140e 0x174c25989b90d22 0x21c409e44b38baa 0xe3c57883928d47) (w 0x2d2413f81f8902b 0xc0c4fa4a07827a 0x1dec0a3877f1706 0x14e416f82e1140e))) (q (q (w 0x23323bdcb491092 0x1d245e4877f8a4a 0x51c09f87c50f72 0x2f5c0af82f305a6) (w 0x7e44678ac502fa 0x2d24170877b0ef2 0x1af41e987b48ef3 0x51c2d687c10f6e)) (q (w 0x242d38101021e 0x7e40bd80e705be 0x1de40fb80411692 0xc0c25987ea8203) (w 0x1f52259c8bd07a6 0x1af63a587c90c3a 0x1f943f58879079d 0x12cc22489ab0d0a)))) (q (q (q (w 0x1f8a1e7c5d50ba6 0xf3c3a687d70c3a 0x175408f88d900ee 0x21c407382df052e) (w 0x233416985250d7a 0x58429c85d502be 0xbcc2d3817b02fa 0x7342858b4904f6)) (q (w 0x16b40a382970082 0x233c5628101027e 0x1de45a481f903ee 0x15741c840779262) (w 0x146447b41018c96 0x16b446688150202 0x5f456288cf03ee 0xbcc16981f902f6))) (q (q (w 0x233c5628bd702be 0x2d2403b89310203 0x1f1418187f680ef 0x12ce5628bd6879f) (w 0x2e6a29cc9090a0d 0x174c377407780ee 0xc0c5c1464b8baa 0x2aac5d2831e8d7b)) (q (w 0x1de602285e08ddf 0x2e9a3bdc4691625 0x54c38548158ba6 0x51c3f649098ed2) (w 0x27d623487169357 0x26ac503c3ad0e45 0x169c40049ab828a 0x43c3e787dd0ef6)))))) (q (q (q (q (q (w 0x24063813d0b5a 0x2ccc1c781f7008a 0x26ac3aa87e90e3e 0x7e40bd8077072a) (w 0x51409f81471692 0x2044424831e9357 0x212602280410726 0x1faa562c9c90fc1)) (q (w 0x2bc63e487d7115e 0x1d2c3a6838d0ead 0x2bc425d8ac50d22 0x124c2d3895711b2) (w 0xc7c5e682f905f6 0x17542e98301070e 0x4fc0a382df052e 0xd0408780e71356))) (q (q (w 0x31c09e85ad0bc2 0x5f40fb88490012 0xe365a481f902f6 0x1d2c3a788a50e99) (w 0x2b143f648a58ba6 0x169c4ab88d9114a 0xdc446f85190926 0xd041c683911556)) (q (w 0x39c2d6810f0bc2 0x212400480c7027a 0x5f40bd807703ee 0x4fc0a38b4903f2) (w 0x2d2203bc9ab028a 0x1a8c3f0438d971e 0x201c40a877b0146 0xb7c3fa87c30fda)))) (q (q (q (w 0xe345a4817d02f6 0x51c03b89ab03f2 0x4fc3ac8b490b4e 0xb843c482e30ee2) (w 0x146c02281c680ef 0x8e4140417d8a3a 0x25140c28009038f 0x5ec0044239924e)) (q (w 0x114c1ab861712f6 0x114444813c85c3 0x1c5a1c6c38f12ce 0x4fc384877b05c2) (w 0x1c541c68927027a 0xa5c2d385ad0e42 0x854385838f1692 0x1c4c49882e300ee))) (q (q (w 0x1dc1d6839b042a 0x1ee2170c3951262 0x51c1cfc719073e 0x1dc5a4838d042a) (w 0xe3617083951262 0x21c230bc3d31451 0x185c3eb8357166e 0xc041a0813d01ce)) (q (w 0xe7c1c8838f124e 0x8540a387eb0f92 0x24c403b82df052e 0x16b42d382e1072a) (w 0xa02170c38d1692 0xb843b8438d8492 0x13042e542e185c6 0x1a8e1ab881085c7))))) (q (q (q (q (w 0x192a424ca370fc1 0x13e415d852f0b1a 0x1fd4403875909f6 0x156429285c91012) (w 0x12ec34b86cd0ab6 0x7f416f85d50ba6 0x169c2d582e100ee 0x1dc17787ed1692)) (q (w 0x147457e854a8a5f 0x4fc126852e8ab7 0x14be5cd81471736 0x14bc498860d00ed) (w 0x5ec06582808a5f 0x1fb43bd86608c97 0x4fc3ac8147027a 0x201c0028007018e))) (q (q (w 0x2d242d687d30b4e 0x1834130864a9113 0x44c35e87c28c97 0x1fb43bd87e1124a) (w 0x4fc3ac81470282 0x1f4c444864b0012 0xb7c29787f5100e 0x2e6c170893100ee)) (q (w 0x2d242d685a70b56 0xb7c178807685bf 0xc1ad85e085bf 0xd6e2938a4a85c3) (w 0x1fac3eb8a650f91 0x192e1a285128a5f 0x200a18ec2fb0639 0x1dc49882df042e)))) (q (q (q (w 0x10c2d685e080ef 0x85c25942df8006 0x7d415282808967 0x28d4161815f02e2) (w 0x12ce10b84b31136 0x2c8235ec1b7109d 0x16ba3bdca7b1216 0xbfc27f832f084a)) (q (w 0x12fc24482411636 0x99448585cb1302 0x53417681a302be 0x213e13f8a9e8483) (w 0x222644d8ba31571 0x1e72452c0ed1631 0x213e3b882e7109e 0x1dc4498c2e70f39))) (q (q (w 0x14945d1856692cf 0x1d1423a85d30b7a 0x2ae45bc879f0292 0x1e4c53d889b056a) (w 0x1dc41738b1702a2 0x3b43c8497b842e 0x27409582ff145e 0x140c0728095010a)) (q (w 0xe542b58569034a 0x217425b84b9084e 0x25ec37b86f50c0a 0x213c2ea85d30012) (w 0x5243a284751196 0xad455c8b790f3e 0x5443c98a7b1136 0x85c3b882e7162e))))))) (q (q (q (q (q (q (w 0x29ec44d8ab916c2 0x2d82042cb17042e 0x9042a44095842e 0x85c466850705f2) (w 0x15ac17188f6813b 0x27644d8217013a 0x172c45288810f21 0x15ac47b83950792)) (q (w 0x28aa095c2e70f2e 0x4ac283855d05f2 0x1e4c466874502aa 0x52c546424185ce) (w 0x7dc0e0809d0482 0x213c54f817f002e 0x1af414a82650006 0x2ae444d8085042e))) (q (q (w 0x1dc41738b17012a 0x23dc52c86e08483 0x251428342e38ad6 0x15ac1718b808def) (w 0x5fc0e0809d0dee 0x9043c681f903ee 0x226c35e829504ca 0xb9c10b80951572)) (q (w 0x21458b884f0ee2 0xf041de8154813b 0x1361bf804c8483 0x9042b58b4703f1) (w 0xaba171c217010a 0x57c4f982e3020e 0x6fc00481b71572 0x226a171c09d162e)))) (q (q (q (w 0x41e16381070ef6 0x2c5c0df8009042e 0x68c44446f7813a 0xb8c37b82410ad6) (w 0xb8e58b8085042e 0x7e45d184eb030d 0x1172275c09d042e 0x16fc17f811707be)) (q (w 0x229409583c90f22 0x1d143cb879302aa 0x15ac1bd839505ce 0x4ae58b88f70ace) (w 0x7e40cb8233030d 0xd8409584c10b96 0x23dc1bd8b790592 0x85c27585670ad6))) (q (q (w 0x6fc00481b7010a 0xb8c3c6809d162e 0x24083877105ce 0x27458b8217037e) (w 0x2c5c352821703ee 0x213c2594085842e 0x1dc3d84085810a 0xaba042c085013b)) (q (w 0x1c141574107810e 0x4ae161815d11a6 0xa02119c2e90f11 0x1404382e3830a) (w 0x214119877086c3 0x8ce1748770810b 0x244a259c53513cd 0x17cc51944eb8442))))) (q (q (q (q (w 0x11f42e646f78a82 0x12602481e68ef7 0x57a0f3c20b121d 0x82c51a484f846e) (w 0x1d6423587e09113 0x234c0f882f2914b 0xb9c3b849138586 0x186e0e8861a92f7)) (q (w 0x26ae5c6897102bd 0x2aec15880430239 0x28a60558a6493e7 0x28ae08b8b27055d) (w 0x2922519c01f0011 0xa022eac5d50ba6 0x29661128a4982ee 0x1b2e41886cb1141))) (q (q (w 0x228253dc23f0559 0x5745b74ac5892e 0x194c58d85ca95e3 0x6f453d89f88ca7) (w 0x298c2cf4a7b858a 0x27ca531cb5d163e 0x78458f4b1388a6 0x78428e4b1794c6)) (q (w 0x5c40fc4b198ab6 0x14e629c88f69643 0x2eca593c34108bd 0x1141c74b37879a) (w 0x2dbe1de856a9693 0x2ade0e0820f156d 0xaba5c0c23104e1 0x113c1c54b838596)))) (q (q (q (w 0xf3447982a2971b 0x1dc22d845701ce 0x1eec0b4878c91e7 0x2e9e075874c9737) (w 0x13245c580bf0ae9 0x1b540f740bf8462 0x2ad41c946d58aea 0x2cfe59f87109767)) (q (w 0x9ba5d3c0fb174d 0x13240b48b8b0ff6 0x1ac23fdc23105ca 0x64427e836907e6) (w 0x144c2bc8575064e 0x1fec0f784e109ca 0x1aac21c84c9035e 0x18ac48c862f12c6))) (q (q (w 0xb940b4823104de 0x7ce0b081f28c57 0x10b453288830969 0x73c024462f8162) (w 0x1c8403087c08093 0x2ec0548732839f 0x1e2c0d787968d63 0x2b7603b8adc8e67)) (q (w 0x1d0a316c0030c59 0x1d1a5e1c0f301f6 0x18b40c34bc981da 0x1d8405587a29797) (w 0x2ac3c74bcd8e5e 0x1db2358c6b10e5a 0xd04288478f80ba 0x1e3c38e4bcf8a4a)))))) (q (q (q (q (q (w 0x2f6602e87668f1f 0x1fd256dcadb0bad 0x1c5a5edc79d02d2 0x1743b84bd997b2) (w 0xf042b54bdd8e46 0x2f8605d827297bf 0x26fa5f1c0eb1441 0x7044b849bf80ee)) (q (w 0x2cc60de8b3097cb 0x1ee2570cae10f71 0x2c640fb4b07960e 0xdfe1bf854a97cf) (w 0x152e0c5825702ad 0x2b525f4c67b0a5d 0x1b8442a4ad587a6 0x149c5c54beb8b36))) (q (q (w 0x100e201843c97db 0xa72431c8630895 0x6a42884bef9506 0x11b432c4bf183ee) (w 0x1a84266446d88e2 0x133628a838e88e3 0x143a28ac17f0011 0x119c25c46a192c6)) (q (w 0x2fd61ab8aa097e7 0x177a5fbc359071d 0xd5c4de4bf981f2 0x2ff603b882097f7) (w 0x175a5ffc519071d 0x13dc47a4a6d94da 0x300600f8aaa91eb 0x300e0fd8a9d0006)))) (q (q (q (w 0x7e2542c0771509 0xec44744c0582ea 0x30262fb8a84980f 0x28ee17e847b1475) (w 0x2fce2ec83ad17e5 0x177a605c37b1471 0x96c44d4c0d816e 0x14045a14c0f84ba)) (q (w 0x173450284909823 0xcdc2b544918a82 0x1b842b54337867a 0x305650288809827) (w 0x29e260bc3b70989 0xfcc2c84c1988d2 0x2fbe03b8bee9837 0x257260ec3ad0ab1))) (q (q (w 0x8c44df495d80ee 0x308603b898c983f 0x2b5e4088ad7071d 0xbcc611c2650b95) (w 0x1dc23489ba984b 0x139419384fc984f 0x13dc5ef44fd89c2 0x23541be82fe9853)) (q (w 0x88c614437d8ad2 0x30ae1118bde9853 0x2fe2616c13704e9 0x58c2f38bf981ea) (w 0xadc61682b902ce 0x17dc31989c1053a 0x30320b1c0770bae 0x6bc2c241678166))))) (q (q (q (q (w 0x1dc44e42b980ee 0x15d460d85788b0b 0x191c37184cb113b 0x17a2265c5e70bda) (w 0x172a323c06700c6 0x14d42b44c0d8b26 0x1d9635887649837 0x55a1bec40106f9)) (q (w 0x23c2284c2f8c8e 0x18438a408f8b12 0x10419544518f6a 0x19fc2184c318a46) (w 0x78428f44318c2a 0xf145c3461583b2 0x19fe0d7829c878b 0x2e1e13282630b91))) (q (q (w 0x15aa362c6c50a65 0x144a1e4c4ff0792 0x30ce26486fd0f0e 0x144261ac50305fd) (w 0x1a7c3c849a99352 0x8d63148234986f 0x18a640484670fc1 0x1dca61cc1b711ed)) (q (w 0xe743e14c3b80ba 0x180407f4c3d8972 0x1ac3e240ff8bca 0x31061ca8074987f) (w 0x1e22621c05f0f71 0x1f411a4c4583f2 0x2ec43e8656846b 0x311e1d6880490fb)))) (q (q (q (w 0x1c222ddc4670b75 0x30f43914c4980ba 0x1d6423a8808987b 0x1d22626cc3d1897) (w 0x1c7a627c70900be 0x2cce59987130736 0x314625c83ad1005 0x1fa2629c05d0e45)) (q (w 0xe743db4c558bb2 0x30de61b879e98af 0x102c35880b10e51 0xd400780fe8e53) (w 0x2624208841300fe 0x1a7434883bb0ce6 0x84459040ff8156 0x1c8452588009643))) (q (q (w 0x19ec22184108e43 0x110e420898d1366 0x91c00381cb1575 0x316e599882498b3) (w 0x282262ec06b0ee1 0x2072504c0450a32 0x1c5a24bc4a1092e 0x196240ec72508ce)) (q (w 0x26ca237c47308de 0x1843a4465981d6 0x1ac58489b298bf 0x318e02e871098c3) (w 0x112a62fcc5f0e11 0x1bf44dd88ab06ca 0x1408e4c6588ca 0x9840af4c678006)))))))) (q (q (q (q (q (q (q (w 0x31ae07d878a98d3 0x1ff2636c5470b99 0xec1a64907920e 0x179430080fc8077) (w 0x1122300c07f01fb 0xaba1a1c44b0686 0x149c3df4c6f847a 0x78c47b4c718f7a)) (q (w 0x119c3ed4c738ace 0x269c1604c758ffe 0x31de0ec815e8583 0x5a45da4c79833e) (w 0x298c110815e98f7 0xb5c37b4c7d8592 0x32060b08adc98ff 0x320e0ae82d316b9))) (q (q (w 0x32162ee85db1009 0x321e0ad815d0449 0x1c22644c1410eb9 0x1c92645c71101d6) (w 0x2bd43a847259876 0x24f60a7893c95eb 0x110a61dc21d05e5 0x2522221c42d0156)) (q (w 0x88c0aa4c8d8a6a 0x8cc6304c8f85e6 0x1f8407d87b098c3 0x1d2423a87c49923) (w 0x201423a87549927 0x30f42338808992b 0x1d0421687d4992f 0x326612085688fab)))) (q (q (q (w 0x200a64dc06b0f6d 0x327625c87c30736 0x216c3fe48239046 0x1ff242dc7231006) (w 0x1f1225ec803097a 0x40c1584c7198e2 0x26cc43c89ea993f 0x1bfa4f5c0ab0dfe)) (q (w 0x328605588439086 0x210e41283951085 0x31d43ee820506b5 0xd6e2d88467103a) (w 0x10b44c6846113d5 0x31d60ae8c7e93d7 0x134c63fc53502f9 0x27aa651c5ab18ea))) (q (q (w 0x21ec4d149eb8466 0x1e843db87c114ca 0x2ac21689eb00d6 0x10b442147c18b4e) (w 0x1f063e082330156 0x10b461f869f1935 0x10b411989eb1086 0x39c2564c3f8156)) (q (w 0x8fe164823f055e 0x4ac134812f191d 0x213c157815f0516 0x472256c2c918ea) (w 0x7141b082250296 0xab4157828b17a2 0xb244fc884f02be 0x150c4fb43618b56))))) (q (q (q (q (w 0x284c15789e7109e 0x26cc4c680e708c2 0x8fc4f584ad06c2 0x7a43e08c3f0592) (w 0x10b406e82330962 0x27b453843618156 0x42c2438b89055e 0x1f7407f8844895b)) (q (w 0x48c22184ad0e2e 0x2de410f822102aa 0xa5c61f82c9047e 0x10b41b0828d0f82) (w 0x37411984b10816 0x48e64b87e081ff 0x12dc40e835b188d 0x3ec3f142338976))) (q (q (w 0xe44580423f8f66 0xd861cd8c9486b7 0x1c8a07fc0ff171d 0x26341ce8c4b0296) (w 0x4aa2a1c7c3104a 0xb5c61d412b846e 0x1ece1698958846f 0x290a3e0ca7316b9)) (q (w 0x1ecc124495985ae 0x14f42f9895893d7 0x2d043d245f385ae 0x88428088f692b3) (w 0x3fc3b849f982b2 0x290e0f0822481ff 0x1cfa4d6c3571359 0x17c39140ff81fe)))) (q (q (q (w 0x1d32539c7c314e3 0x1c8a5a0c9a51346 0x30fe02e8c3b829e 0x132433340ff81fe) (w 0x3fe07f87708ccf 0x3252623ca5311b1 0x26344128723075a 0x28d40de8b18991f)) (q (w 0xd542428a1e946b 0x30744014c9785fa 0x56447d4c1d8e46 0x2f1423a8bc691f7) (w 0x2e4c625898c978b 0x16b409f809d0962 0x10b43e74c9b81fe 0xeb43aa4ca58e7a))) (q (q (w 0x20c43ee4ca78e12 0xe541c88b329953 0x1cbc21687a29957 0x1c9c216874a995b) (w 0x3fc0a08c9a8e4f 0x326e02185e08e97 0x32be39180610f85 0x2d540e7867708a1)) (q (w 0x11461b98aac839f 0xdfa026c1e50099 0x9b439441e583ca 0xa7e03b829e86ff) (w 0xa8a150c0770541 0x1dc14e42a380ee 0x184e03b8612853b 0x1baa175c07705d5)))))) (q (q (q (q (q (w 0x98c57846eb80ee 0xe1625383848e53 0x2692556c49d1831 0x5742f944a38946) (w 0x41e04481068be7 0x2f8a510c2e71441 0x12745f94af185ce 0x1bde0ae86f697c7)) (q (w 0x21f2431c07710c5 0x1dc4e0487d85ce 0x18be24f862e9383 0x3142536c07714d9) (w 0x127433b4bf3893e 0x12b616784ac893b 0x313233bcb130561 0xba4616449f893e))) (q (q (w 0x1e603b807885d3 0x2e02589c2e717c1 0xb9c4ed4b8180ee 0x16ee2ed85ba93b7) (w 0x19fa5c2c4a71709 0xa2c489467f80ee 0x1be62ec86f89227 0x325a16dc2db0921)) (q (w 0x129c1a14491941e 0x1a6c46c81ce8687 0x1f1c00480450726 0xabc17782c302be) (w 0x16ac13f827d0566 0x169c5c98145027e 0x4ec05181410962 0x2b7c07f80c70196)))) (q (q (q (w 0x9dc15741cf8e96 0x1d2c09d81cf05da 0x223c07f41cf81fe 0x4f213bc74b039e) (w 0x57a253c0ff039e 0x112c3f04a0f91a6 0x61400f83930682 0x32bc50782ab0502)) (q (w 0x5142d582f30442 0x1a443408adf039e 0x4fc13b88d9096e 0x50425881e91726) (w 0x1d2c07f84a701ce 0xa040bb815e84ef 0x9dc15382c30012 0x4340888adf039e))) (q (q (w 0x73e3a580ff094e 0x1b9213bc27902bd 0x9dc6578ba50dc2 0x12541f5809f0812) (w 0x129c08a8111021a 0x73c146828b0b3a 0x10ec0a2813f0b56 0x504258874b0b4e)) (q (w 0x4f204fc5ad01fe 0x134c57181c5124e 0x27c2d5874b0b4e 0xeb425e41cf81fe) (w 0x7f440182798e46 0xa9e42d82b505e6 0xfae40484b111b2 0xacc49580450d35))))) (q (q (q (q (w 0x73c1f580c704fa 0x12c42d381411726 0x3fc09f814503d2 0x288a0e7c74b013e) (w 0x261c1f383fd05fa 0x3fc0e7813c87d7 0x2e4c1538808839f 0x45446c8141028a)) (q (w 0x3fc09f874b039e 0xbca153c09f0962 0xaa4155800914b2 0x16ac2698a350ab6) (w 0x4ec088810d054e 0x27c2d38145039e 0x73e0f480ff0e96 0x1f3c3f880790ff1))) (q (q (w 0xbb457582ae80f3 0xa9e0e780ff0e96 0x9e424ac2050e45 0x1e439e42799012) (w 0x2e4c64782791002 0x1bec34086730962 0x8cc3f085ab0d22 0x2e4c136811511b2)) (q (w 0x51409f82a70962 0x1d2c04f85a70282 0xa2c146827701fe 0x1e62d6874b039e) (w 0xb24157827d0279 0x31f204fc0ff00f2 0xb240958b1f03c2 0x1a5c3668c1c8257)))) (q (q (q (w 0x185c38b41cf896e 0x73c41f8a4b0e2a 0x1c5c2348708839f 0xc041a081ce8467) (w 0x2415580210a46 0x67429282810e42 0x321c1128b1f032a 0x39c2588b9303fa)) (q (w 0x1664249419d89a6 0x57c28d85c906e6 0x67411085350966 0x4ac53d85ab09a6) (w 0x4ec08a8111021a 0xb2425881e9013e 0x3fc0a08145027e 0x57a04fc07916f2))) (q (q (w 0x2cec3aa412b83ba 0x67640087dd0f9e 0x6760ce8b390e45 0x20fc65383ad13e9) (w 0x6740e7c98d104a 0xac442780e70a82 0x149409582ad1242 0xa341458b1f1726)) (q (w 0x4fc0a28141013e 0x1e416480ff0962 0x6766438b16813f 0x253213bc0f31521) (w 0x101424982f906f2 0x2cfa13cc5cd0b92 0x1e8c3d787a5094a 0x12dc4c6869100ee))))))) (q (q (q (q (q (q (w 0x1d5c57a875284fb 0x1f6457b87de854f 0x1e1c153c2a708d2 0x9f44ac80770dfa) (w 0x12c413c85250caa 0x9e60f4819d0b56 0x118413ec09d1319 0x31c0e343798b9a)) (q (w 0x2cfc5de8238838f 0x8e60f4898d00ee 0xf9c4a280c705c5 0x118422c87b3144a) (w 0xde429f82ff0472 0x88413c89ed02be 0x7a40ce82370b56 0x5045c98145027e))) (q (q (w 0x1e417984b101fe 0x292c388419d813e 0x167c2e542398f5a 0x73c4c689ed08c2) (w 0x149411c807705c7 0x328c643895102fa 0xbcc0fe819d0be6 0x4fc04f807903d2)) (q (w 0x3fc0a08b93028a 0x2740e7419d8962 0x21b42a38a0a8473 0x1ec403b88251666) (w 0x8e413e846108b2 0x15a429282a684fb 0x20944ac8787072a 0x2e4c04e898d0dfa)))) (q (q (q (w 0x1f2a153c5ab0962 0x10443e887cd0cce 0xf7c12482810146 0x15ac0cc850305fe) (w 0xe5452f8459079a 0x118443c88f10f0e 0x263437f86fd104a 0x16ac15387b100ee)) (q (w 0xb4c16b827d05de 0x12c40a08b93033a 0x27c07f813f028a 0xb5c169815f00f2) (w 0x316a0cec079033a 0x3084230845b06ae 0x328c3d88077039e 0xb8a13ec07903d2))) (q (q (w 0x1bdc0af42e3813a 0xa2c17682e306f3 0x1e413e819d051a 0x2e4c0a2813f013e) (w 0x67625880ff0282 0x43c1248a490011 0x56c11c827d8226 0x61400f8caa8473)) (q (w 0x11844f585ab0502 0x73c4c68825021e 0x1e40f48239013a 0x2e4c0a2813f013e) (w 0x67409d84b10282 0x1324403418581fe 0x14943fe8b8b0473 0x16ac2e687b1104e))))) (q (q (q (q (w 0x1bf441284610f0e 0x27c03c809d131a 0x3fc0a08b93028a 0xb8e0c282ed0962) (w 0xa2c17185f302bd 0x61603c8185051a 0x56c110827d054d 0x67409d8141027e)) (q (w 0x1e40c28ca301fe 0x2f4213ec1e9013e 0x4fc0af82d304f2 0x12c40a08b93028a) (w 0x27c0f48ca301fe 0x9f403c8185046e 0x172c52f8bb084f3 0x251459f42a79102))) (q (q (w 0x2892171c009054e 0x241538599128a 0x263423085cb14be 0x57c16982e300ee) (w 0x51413c8113021e 0x67425881411726 0x27c0f48ca301fe 0x9f403c8185046e)) (q (w 0xa2c1768378813f 0x1e40c2809f051a 0x1f9a03cc5ad0b4e 0x1e43f6409f8a4e) (w 0x2f7207fc14700f3 0x3fc03c818582a6 0x3fe0758c6280f3 0x279a0cec0ab1349)))) (q (q (q (w 0x9e623e8a3b15ce 0xf4c53c80770e05 0x20243f088a50f62 0xb1c547427d8eb2) (w 0xde60f1855a85c7 0x1e221efc20f0f11 0x225a252c079119e 0xeb4562417182e2)) (q (w 0x200c3fe872317e6 0x129e3f687d31012 0x312c52581491271 0x1ff439184a70a4e) (w 0x1fb43e988091006 0x1e2417981fd042a 0x52c50344a780f2 0x1dc4c688251896))) (q (q (w 0x200c0af890f0f62 0xbc41478b930fda 0x1e2425284a70516 0x70450744a780f2) (w 0x12f60a48c4a8963 0xeb441289bb1272 0x1f4c401872300ee 0x85425887b10fda)) (q (w 0x21222cec2f30416 0x202403b85430d3e 0x2e4c35287b10fda 0x134c2ce82f1051e) (w 0x129c03c8789094a 0x21c14044a78b56 0xabc0f881bf023a 0xe443e1411d855a)))))) (q (q (q (q (q (w 0x1b24450805f072a 0x143c06988e1003a 0xabc0d48281022e 0x213c08e82ad1226) (w 0xbcc44481fd02be 0x2f522a1c7710a4e 0x13242a182f1121e 0x200c3fe87f50e46)) (q (w 0x1e43c488071012 0x51c0a8814d094a 0x19622a1c4a702a6 0x1d64055859d80ee) (w 0x1f4c39f87b10ee2 0x5440a685430b3f 0x1a922a1c4a7028e 0x167c3c484b10416))) (q (q (w 0x53425280790a86 0x16ac253814702a2 0x175461d8938894f 0x1bd4410885d14ee) (w 0x312c3ac85bd0dda 0x149c5ce88090fda 0x1f4c40488030ffa 0x7042ad4543856a)) (q (w 0x28dc3e142c5858a 0x201c625827d0942 0x208434888030fa6 0x1fb45ce87b100ee) (w 0x16ac2698543058a 0x129c25280790f12 0x2ae42ce87b084fb 0x1d6439f87710156)))) (q (q (q (w 0x5340a881470fa6 0x9f625284a704fa 0x2334162cac302bd 0x13ac44d82170516) (w 0x129e44d8788894b 0x1e413e84a50f11 0x233c55c44a58b56 0x129403c87890a87)) (q (w 0x14e629c88cc8b3b 0x1fb44048c4b0d31 0x167e15a88cd0a4a 0x167449d8b9305de) (w 0x185e13e84a505da 0x185c16882d516d5 0x1e43c485ab05de 0x16ac2cf42d1894a))) (q (q (w 0xcde19b802c85ab 0x5ec19b827f01c9 0x99c16a842703f2 0x24ec46681e305ba) (w 0x16ac168814f0292 0xbb4177859d0f12 0x99e13e8079094a 0x85c2758bd11629)) (q (w 0x219c3d8427f8a86 0x1f4c3ac873f0ee2 0x129415a81f70352 0x51c3c4821704fe) (w 0x9f4133814d02a2 0x1daa133c5a700f2 0x1ea439c8751033a 0x6743b8427d8f96))))) (q (q (q (q (w 0x1f4c39f87b10eb2 0xb461d5865084ff 0x1c543858ca10e0d 0x13840098a4c85ab) (w 0xb760a98b008027 0x8163f882050e35 0x1efa176c05f0e39 0x197c183433780be)) (q (w 0xb461d282d08757 0xb720dcc20b0371 0x3ac14f42dd828e 0x16b413343a58576) (w 0x56c14688fa84cf 0x1e603c8788894b 0x2f4414682c5163d 0x150e16482c596f2))) (q (q (w 0x2e0c489813b0501 0x82c1078b17109e 0x150e164854305e2 0x1fe43df84ab0fb9) (w 0x1ad43e144ab8f9e 0x16763fe87e10e46 0x1fd42ce84ab1001 0x195449b87711366)) (q (w 0x12b409785cd0a4a 0x7f40698b9302aa 0x28c07382c9042a 0x30c00444ab810e) (w 0x6fc0d485430956 0x244c140808711a6 0x213c58b8b8305e2 0xb2403c820f0416)))) (q (q (q (w 0x28bc2e640c384ce 0x47413c847d144a 0x21c48680c3029a 0x2e0c48985990502) (w 0x83c58b87c1109e 0x150c16482f10416 0xb24162826700f2 0x5c2061c07904ce)) (q (w 0x4762f984b1041e 0x1e408e85ad0185 0x2cbc5e940c384ce 0x30a08ec4eb042e) (w 0xb2403c811d0b4e 0x5ec43840c384ce 0x2ef44998927027a 0x1fb40e788251666))) (q (q (w 0x5140a08b93013a 0x99c09f8079028e 0x237c50f411d8186 0x316c1ab8a3915ae) (w 0x2e4c08e813f039e 0x51c0a28141013a 0x169c0a387ed0186 0x9e6061809c823b)) (q (w 0x21141ca82d51665 0x1fb4420885d104a 0x210c59942c59726 0x1dbc39e88250156) (w 0x2e4c16287cf0fd2 0xb5608e8279058b 0xb54169821505e5 0x99c5cc88cf02be)))))))))) (q (q (q (w 0x23a463642d580f2 0x73c1ca8b3308c2 0x210442e8825096e 0x233c0af82d30fda) (w 0x12ae03c82671732 0x2d423780510bd5 0x10ac2518bf30172 0x1ec43ac87710e46)) (q (w 0x12ac3f680b98fa6 0x47416a814f0292 0x9e4420885d0bea 0x54413f42d58186) (w 0x17d408e82d5029a 0xb5606182791082 0x200c3f688450e45 0x17d45c9827f0296))) (q (q (w 0x9fa237c84110ba 0xb54147846f029a 0x30c13c88410bea 0x2c840af4279823a) (w 0x55410a82f305a6 0x1e408e82790be6 0x52c162428f84ce 0x30c08e809d051e)) (q (w 0x99c13c85f317ae 0x73c5298b32851f 0x2740a487ed104a 0x30c147814f04f2) (w 0x21742fa80b8839f 0x2740e787ed1082 0x30c147814f0292 0xb9823a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(9,59485062437019035034756677438475403335),(19,7674638261116055158919),(29,12175328513094859710491),(36,321265438430319699119964784956359499186314),(37,111611974123661),(38,130302598029450),(57,1835103),(59,516155),(60,100616991932510),(66,16174530623),(71,9003105606939358675099),(74,132502896582791),(75,85837127803408787347546131),(78,1523775),(79,8634085101539662078048),(87,2877899250978227568646),(92,599235523049812128684609372254),(94,87421510426771),(95,287236849716500806075570118703),(96,118208171557017),(97,1035930730914381918),(98,968358042658816138),(106,963870386419859607),(108,13577312604388663763017),(126,17530531315172179787726854),(127,6862837339606898417691),(128,1085481321932128431),(130,129207784136843),(131,103366643605651),(142,72544035643022593118699614),(145,871585958027251672001020698718),(149,130304208887976),(152,129207314800838),(171,222104838832168),(177,2596457942689168883803926728884255),(179,1751930493697449994),(184,8670811988390934077609),(190,8707921672960638042284),(193,313095504809186275352397210782344267563143),(194,15100788783),(205,12416573609),(206,86441664482177448642060313),(217,17531121683048928624328710),(220,15772016813),(227,6789226077373867483283),(242,138554573168781),(243,12550791341),(249,96768767647783),(258,8855473062466562695215),(281,8043483056850581823504),(282,34456525915544701768908806),(283,139104395657389),(284,133048088453219),(287,9298140900131283918875),(288,8892272009660182266008),(289,851282596369686674),(297,15235178663),(307,138550747070558),(308,1139543212648267957),(315,38689205305894383349358621),(318,5801338663746843266007961497813086),(319,86446092146665936259317854),(334,1414163272303001642),(335,1414163272303001626),(336,1414163272302936090),(337,1414162721943142426),(339,76473487400244890865991861),(347,11585118260682304167978),(348,38689574254271261716135983),(352,57495520299320238845096499909224529946),(360,1824019977129828369),(365,1139543208688459933),(366,15101181999),(367,1035941726030880907),(368,1058472370632253579),(369,120409073991837),(372,93693780387187691532574747),(373,1751934893287653406),(374,1053921484756082719),(378,21269980672137193424543189720009203790),(379,220457719136328),(388,6937391252185562137352696987500616),(398,1035945026109628550),(405,120410416431258),(409,14564319433),(411,1080977167783026705),(413,65592158611273731546415239),(417,856689267197407851383156326406),(423,55497418992198156086805039802011418694),(429,936857584748593199),(430,1058466873409224843),(432,76171181775491893016797263),(435,1630361895557636173),(444,76171182140359338062487722),(446,1085489020795486384),(447,711652309847171095),(450,12322906976431257542726),(454,599219200853962210131911557266),(463,8265069165717538734161),(466,11585118260681968443421),(467,12618009843415447429145),(469,15052930516600733884422),(474,116562259992721),(475,123709286916303),(477,3547423),(481,132506252378321),(482,132505379938449),(483,9298244509318241820880),(484,1085494517279621265),(487,9298194954321929101383),(490,4746653365566915466453483746058440),(495,11879653422),(501,599233709255209296722970951818),(507,7707632599820830025495640416026696),(513,1103501220080320664),(523,66499000730108219992170698),(526,38689205292383034577305622),(536,3283907800872843280408),(538,119311441690777),(540,3481903),(541,123159866687640),(543,109413622153383),(545,316941969976580766388065656857),(552,128657693171867),(566,1837537373954220104),(568,222109000056931),(576,121510733349021),(578,9298240006267967611082),(584,76171255918323485374070989),(586,79172420902959),(587,4169450606599229636687),(590,316947410253454002462005059606),(591,871585957584304634250622935127),(592,1585329197751697487),(594,9298244482926673993884),(595,132503769120814),(596,12765709898993713274909),(598,9335142492817742848157),(599,13825720415),(601,1139543212648267963),(606,138548733550685),(613,7504798597241389314228625806295080),(614,1067482319538487503),(628,128108608487631),(629,132503769112745),(630,128106460790951),(632,842273197688987800),(638,108816532138533191453835302),(644,131957033410728),(650,1040427732398391434),(663,846824135148410040490903928854),(664,30830486416546749686562822),(668,76171219020333934464827560),(677,1819518574713471015),(685,9298240006267967209642),(689,1085495618804785327),(696,940873120095320660024565923891),(705,76473524199153047258488986),(706,18136064262251954405949466),(711,129206509478033),(720,16443482301),(731,9298244509318241714379),(733,14020088509750865256508),(737,102815948423322),(744,118209916428351),(746,12987016787981905682449),(747,237503102304318),(751,213856219643910),(752,1035945575932575878),(753,216055242899462),(754,218254266155014),(755,213308745809960),(756,222652312666118),(757,224851335921670),(758,224853617901608),(759,1085497268072218825),(760,3449143),(762,3514655),(763,3547451),(764,1139543212648317098),(767,3547417),(768,25087350714439489479065606),(769,3416349),(770,3547421),(774,12081045679),(775,12618090910408166268998),(776,32038452888361113923944458),(777,1801474489188728862),(778,129206173704365),(781,18438258805648117498970122),(782,37782916796577929243353117),(783,164378196393990),(785,153521189446297461233054695446),(786,3187027),(787,3547439),(788,138553095626845),(789,284760062906653807818505117743),(790,8633913992795529773191),(791,284755528881373902947058376729),(793,3547447),(796,2596428236361126785952045410631750),(797,3187019),(801,10671570967),(803,222654258995218),(804,3187015),(805,13355924648408021327914),(806,218258695880776),(807,3099395317538511470598),(809,9335142488417951441051),(810,130307833077937),(811,1288077325875011610),(813,94905289007684416478355482),(816,716157562165182554),(820,3514703),(822,1013431426891784399),(825,3383639),(827,66800641758581733673123996),(828,2974039),(829,3514711),(831,11585037196439035723823),(832,3383643),(833,2842911),(836,3514715),(839,3394610777814538117142),(842,316941969976585270539126980630),(845,599229175598864247485581377675),(847,563003285842886718),(848,1914089222441812010),(849,129207314800841),(850,129205167063215),(851,2974055),(852,3449191),(853,3481959),(856,963870386016215063),(857,198465338834984),(858,2292179712603247737977171568050193),(859,1085491220020134095),(861,264948790558054204299589271594),(862,132503701938349),(866,37480832969660159670714408),(867,4722762847470307696671),(869,37783101309053563100954672),(870,3481969),(871,134702725243050),(873,1860050425496748082),(874,2353044269853599608671035514503206),(875,9335137992516986142927),(880,132505379938511),(882,76171219020333936612597960),(883,127008023109834),(884,76171219020333936612573384),(885,11585118278274758623261),(887,70730646931632093517660294),(888,837771247530205330),(892,37783101309054662612598832),(894,228707009282110),(895,230906032537662),(896,233105055793214),(897,190773858123838),(898,1053937981860438171),(902,819750799357239312),(914,1134993977180651567),(915,7895909108658951888924),(916,1139542662825058485),(917,6715398552734161813527),(921,8633913996085943459883),(941,1135026963334570077),(942,100067236364351),(946,7896026205551489368087),(954,819750794995089425),(955,13577871088677286715472),(956,8486466158037581258886),(957,1139540463198101692),(958,981884786002575423),(959,1085493965846020205),(962,1080963977804906559),(963,3416427),(967,1053929183887835183),(973,139100771729578),(985,139102986346675),(992,9335151511563211866289),(995,569517102945257209550647640198),(1002,9298122867041077305433),(1017,139104597278781),(1021,284758853980834193189330411567),(1029,12322934001327489499206),(1030,14832836817),(1031,13893189713),(1032,13893189833),(1033,1035914785378320431),(1034,255044967790932805512935759894),(1035,10551947485560669921311),(1036,103366643826715),(1037,8264979067335235330075),(1038,9298140877039728304144),(1039,8486484160886587252763),(1040,227057741840446),(1041,72543149811950203743993918),(1042,4722803383716452892734),(1043,8855473062466563088465),(1044,9335151511563212128460),(1045,316947410622438425180156444710),(1046,1058466873409683663),(1047,118211393175687),(1048,14020088508102268911676),(1049,7181459542),(1050,113813212455110),(1051,139102985822269),(1052,129205167055014),(1053,91277699689437103546294314),(1054,13893156945),(1055,8855419025868775497821),(1056,235304079048766),(1058,12987016787982040104977),(1059,1094477525801844870),(1061,1053958323832209555),(1062,72846340956976084891861126),(1063,842273747646120104),(1064,837771247731761298),(1065,139104596893867),(1066,1139543212648366288),(1067,1139543212648317130),(1068,12416549017),(1070,3514721),(1071,11812593703),(1072,2892123),(1073,232760536037143348928926007322),(1074,3416379),(1075,26296350451642499535708185),(1076,127007553347785),(1077,139103322218696),(1079,17833685210871661313736710),(1080,120407194820742),(1081,118208171557011),(1082,2810167),(1083,10588710352276196474902),(1084,3449175),(1085,2810143),(1086,3209985700644520189978),(1087,7896026205551691227270),(1088,139103053766856),(1089,2892119),(1090,3416445),(1091,213310893555784),(1093,102816686686381),(1094,139100771729562),(1095,120409073901718),(1096,91819892490375),(1097,842269349062525062),(1098,102815008776326),(1100,102815008735371),(1101,132503769120943),(1102,112443752373284640605503538),(1103,18136064257745605194104854),(1104,13577366650333239574576),(1105,9335137969424355942573),(1107,3383631),(1108,1139543211977187537),(1109,3416411),(1110,2842967),(1111,34760011924706101771681818),(1112,118211460325577),(1113,9335065932723656458447),(1114,16913268865),(1115,16107962497),(1116,990912328639307915),(1117,127005875364010),(1118,8929260079443331440723),(1119,8892344067255361183910),(1120,14631026783),(1121,14362591327),(1122,8633787858466026315806),(1123,8634085096041432768608),(1124,8265123215508995563547),(1125,102816149790859),(1126,1085497268004847784),(1127,12282355881),(1128,8486340030308973068315),(1130,132505715417264),(1131,8855446081008020537488),(1132,1135030266030686301),(1133,8892371093803075444872),(1134,100615985512595),(1135,1080987070167130256),(1136,3383659),(1137,127007553347719),(1138,123709890977992),(1139,139104597278907),(1140,120410483581133),(1141,101717040799896),(1142,972895727079022663),(1143,8929070911221921120426),(1144,3449203),(1145,544759813427198308464242081834),(1146,132502963200105),(1147,9298244509318241452204),(1148,76171219020309195453202601),(1150,8486484158686758821927),(1151,1139544862318485724),(1152,7969961829222340280455),(1153,118208171532426),(1154,76473487305666550650331282),(1155,128655344123947),(1156,86867861291024),(1157,102816753819802),(1158,1103514963975757970),(1160,8633918497494601515146),(1161,842273747780362407),(1162,139104060383445),(1163,1918659564040838266886),(1164,3416435),(1165,1892438),(1166,835670),(1167,1630414672786972770),(1168,986391685037899935),(1169,933974),(1170,8080637788415165923467),(1172,1053939631262097546),(1173,1053943479552794762),(1174,2941243),(1175,806231754809622662),(1176,12214329375),(1177,1053944579131490442),(1178,1053944579131260967),(1179,114363102060679),(1180,123155503587415),(1181,9298244482926741102748),(1182,1008890435613351967),(1183,9298167940976341516444),(1184,990912328639144095),(1185,120410684514451),(1186,132505044328583),(1187,139104597409979),(1188,132506990731433),(1189,13208332681418425950255),(1190,1085497268005109960),(1191,123709622509772),(1192,1859767),(1193,72543814286610505391489168),(1194,1139531116342493384),(1195,1139543762471190740),(1197,990912328639144083),(1198,11585073225236054728730),(1199,1139531116678078603),(1200,1103514961828012178),(1201,3481963),(1202,10551947485560401289245),(1203,12215107647),(1204,139104060407989),(1205,129204361674891),(1206,103915594293418),(1207,12685009069),(1208,11745444009),(1209,1914089222441615402),(1210,16443408563),(1211,1139531116678078666),(1212,96218408771723),(1213,10603716663),(1214,8929066404873044705419),(1215,1058466322915647686),(1216,1139544861244612796),(1217,819734300642893855),(1218,819750799357165599),(1219,8634062630277010899082),(1220,10551929457416385806361),(1221,9335137995265295384776),(1222,4722803383716721393726),(1223,38689094629935189986885658),(1224,4612122917624525439038),(1225,1859799),(1226,8634067138824709456076),(1227,1135039612953682121),(1228,1135037413930541228),(1229,986391685037965471),(1230,132506990739625),(1231,13356005721448725102666),(1232,76171182131347190535807180),(1233,1288079525166702614),(1234,10551960980964509982742),(1235,12765709902292852490266),(1236,13356379571894910541866),(1237,12081029290),(1238,71032730817082911062605962),(1239,1139539913509396685),(1240,12654745688531666354198),(1241,4722789855321559089174),(1242,1035925232752582790),(1243,38689094625415645897154582),(1244,316941969902780279295553617942),(1245,4722803383716721328190),(1246,132506252337354),(1247,4722789854223926706202),(1248,4722789853673566847002),(1249,113813010128967),(1250,195164521971718),(1251,12616933425),(1252,29319808793404828972982298),(1253,186368428949510),(1254,130307229155533),(1255,4969507303327817624782860611878960),(1256,13892198475),(1257,129758143275051),(1258,1058469622188753101),(1259,12765561280205473407007),(1260,8043618173089700036743),(1261,11437373169657520209951),(1262,8707921672962785788108),(1263,12349472829),(1264,8670983144970466771151),(1265,594278926340751841986398519431),(1266,102816283861146),(1267,139104060407995),(1268,120960976576539),(1270,1139531116543705242),(1271,1085496717980852429),(1272,9298240006267967471818),(1273,65893947393870761792094364),(1275,1080994218401956011),(1276,1135039612953878697),(1277,1062978719844114637),(1278,139104060407965),(1279,13355960682703672369226),(1280,1139543762471190745),(1281,132506990485703),(1282,132506990485680),(1283,79172421296209),(1284,130305953980587),(1286,38689795628729638756933694),(1288,8154447280511064170674),(1289,139100771664026),(1290,106390195055573523063570461),(1291,1089975025887764626),(1292,73146911988722182323912850),(1293,8929066404872709161106),(1294,1139543212648243401),(1295,8929215044004330766538),(1296,10551960978765486702617),(1299,626470808782878213465190285513),(1300,103367400738063698075312153),(1301,986399381686542483),(1302,1612416766616059942),(1303,130306826453197),(1304,986403230916870298),(1305,109412615340170),(1308,129207314809039),(1310,13893156939),(1311,62569216638713534616322110),(1312,112443752373284640605765714),(1313,8855504605810728960144),(1314,1103511116020621519),(1315,8929215044004330725581),(1318,25995004526041467670028294),(1319,16980091048),(1320,8265136760399987286172),(1322,128107064975561),(1323,1612398074985767010),(1325,127007486197895),(1326,990912328840200339),(1327,1139543762806735053),(1328,130306356682952),(1329,76473487395749536770457772),(1330,12618090910408166268950),(1331,34760011924705551143452694),(1332,117659959222417),(1333,1139544312226742453),(1334,4722789854223926640666),(1335,8892375600151817486536),(1336,9664323615),(1337,13825605663),(1338,12617973809),(1339,37782916796574629567627293),(1340,104575551798932480008347677),(1342,118208171556999),(1343,1058448728716075162),(1344,114852675792881974466011165),(1345,11812593707),(1346,11585348008035310067738),(1347,1058448728715903115),(1348,1842004685268148230),(1349,102816485294234),(1350,819734302320672799),(1353,927841588460568607),(1354,132502896590993),(1355,1058449279075868826),(1356,981904030141407378),(1357,127006949114031),(1358,1035927981598785670),(1359,16174669990),(1360,120960977551507),(1361,132502896558225),(1362,1067482319538217126),(1363,120411087610010),(1364,73753109108664451860971698),(1365,1053962173465280650),(1366,12765583798204147130397),(1367,1094478076094881962),(1368,71032730812578761746538634),(1369,139102986313901),(1370,896316391606640786),(1371,1058472918575866025),(1372,12685107368),(1373,103366643761299),(1374,16443400372),(1375,1139531116342476954),(1376,1630433364417462314),(1379,98416425255046),(1380,70730646787499311108415622),(1381,837756402579759239),(1382,8633913996643820191879),(1383,16174669994),(1384,1058470171944542378),(1385,76473561110659443088392348),(1386,111829918476942290041921591),(1387,8855446083207043825808),(1388,1878064824006098994),(1389,38689094494803559316799526),(1390,11437499272096421175334),(1391,132503702012077),(1392,1008919575893114927),(1393,76171182131347188388020378),(1394,963870386017198219),(1396,1089992620221554834),(1398,8486511180284925698087),(1399,9335146996416699236506),(1400,86441664356074460052430873),(1401,98416962224275),(1404,1302623),(1405,1035947225669755014),(1406,129207784546474),(1407,86871082917935),(1408,113260302041135),(1409,111225898279992691517685777),(1410,846779545692659851),(1411,1008919576832639023),(1412,7600896314770914394139),(1413,8855274911783164182555),(1414,1085496717980573866),(1415,13577366650333306880080),(1416,139100771164253),(1417,11437373169657520111647),(1420,9298240006267967250602),(1421,133055739748507),(1422,76473487157030168680571050),(1423,1139543762470928564),(1425,102815008735366),(1426,264948488215860274008162517009),(1427,120410617364555),(1428,102816753819818),(1429,995415378779332754),(1430,9335142475773030801579),(1431,1139543212312354989),(1432,1139539913509134509),(1433,1080977169931051089),(1434,8264857502583775559738),(1435,120406858768467),(1438,1085495068646342832),(1440,86446239585475346231975958),(1441,1139543212648366256),(1442,1008906383766847551),(1443,128107064975527),(1444,114363102224523),(1445,12215238719),(1446,1035929631335964806),(1447,102265252479034),(1448,1302544),(1449,968361341394960518),(1450,981897978128842799),(1451,9664323631),(1452,8486321992267675230262),(1453,29319845722928921511976982),(1454,9335151511563211866284),(1455,626471413208682846405227020459),(1456,96768768680071),(1457,127005338452103),(1458,1058470170803527855),(1459,73753441168072177142382770),(1460,316941969755201819257287925785),(1461,824257699667894444),(1462,8633787863964255625246),(1463,1085495068646301872),(1464,127005405601927),(1465,96768768532615),(1466,1139540462124204220),(1467,64987400652649227045126278),(1468,139100771778736),(1469,1085491220020134100),(1470,1139544862318485692),(1471,2810159),(1472,11437499272096421175318),(1473,1139513522210095258),(1474,12765628834750780792858),(1475,139104060121269),(1476,990912328639144093),(1477,13355929156955920621615),(1478,8154447284910453022918),(1479,1499222),(1480,1843230),(1481,123159664853081),(1482,9298212923638247186507),(1483,7896134288640320413774),(1484,139100570378413),(1485,8486430115490425069607),(1487,16174710961),(1488,128104917229737),(1489,15637799081),(1490,1053962173465305226),(1491,981870484633411611),(1492,1040430481714544807),(1493,8634098642579275219111),(1494,6936818041062713122950),(1495,918845935957803149),(1497,7637861873706243121298),(1498,13208386729564038815782),(1499,129207314800794),(1500,846776797316358296),(1501,66196584762697039245099142),(1502,9335038903425552285835),(1503,139100503318704),(1504,1139511322851270828),(1505,711654509138894875),(1506,76169927396920719559073873),(1507,7600761199081552486428),(1508,6862891406993494630427),(1509,4746653355894328173782950527434919),(1510,7896044219949998620695),(1511,1630433370859986986),(1515,12416639148),(1516,981871589849776175),(1517,126456051392551),(1518,10604380207),(1519,1085495067438088337),(1521,12987070839973862924305),(1522,129205167055017),(1523,9298240006267967234218),(1524,1062225701984066208323351543830),(1525,74055635761024430757281999),(1526,109412398870107956040917039),(1527,11585348008035310067762),(1528,13356235439114648641610),(1530,1058466873409659027),(1531,120410483581067),(1532,1751932692720738310),(1533,1085496717913841871),(1534,227057741840443),(1535,1067482318263410859),(1536,8634058125025498710151),(1537,70730646931628243549544618),(1538,127005405601961),(1539,123709756661965),(1540,15975673097578183352346),(1541,1067482319001608397),(1542,1139544311153205436),(1543,132503299317935),(1544,9335137998015349260457),(1545,1085495067773886640),(1546,9335137998564434337968),(1547,1013430876934668495),(1549,1139543212648169648),(1551,38689869402176441069002778),(1553,1139531664621772981),(1554,1139531664621740208),(1555,38689205319406831364694045),(1556,132505043869801),(1557,132506722099345),(1559,1918673077040220200978),(1560,8670987648569691422859),(1561,316947410622438425180424880170),(1562,1085495617529675945),(1563,76170370235846239772459062),(1564,623994626214584604382704558251),(1566,106393072833234457305268316),(1567,10268041247),(1568,792713258406576209),(1569,1008919572671356945),(1570,11812519982),(1571,76170997614356407949959249),(1572,702640709861367836),(1573,138548934877277),(1575,927827294809219100),(1577,9664061471),(1578,1080987064529297504),(1579,8043708210992957235217),(1580,4908922536848503224489126426689708),(1582,10603847727),(1583,927827294809350172),(1584,4178636939805184104236678524428310),(1586,38689205319406831163392026),(1587,981871590655615111),(1588,134702188298408),(1589,6863008500583537827867),(1591,1094478076094881946),(1592,9298240005716868702286),(1593,9298244509318241558704),(1594,139104463233197),(1595,98967926169768),(1596,128105185681579),(1597,108203104088588605979025455),(1599,76473450479738993033724076),(1600,11437733490063571353655),(1601,1139544862251368629),(1602,138554572284001),(1603,1080963428250927248),(1604,100067236323391),(1605,6862891436128740794384),(1606,1139543212648358057),(1608,119859249930267),(1609,9298086840441269624910),(1610,9298239962829606887517),(1612,72846488427326089177825432),(1613,8486466158036507517062),(1614,106394327491054646451748956),(1615,846779545692659869),(1617,76473487400253686019449006),(1618,8855401009271242760281),(1620,940906973449409311594649436220),(1622,7896044216647773003834),(1623,13825605679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x53442085f504fd 0x474061809d02a2 0x310c38c40b98172 0x2e62d380b88187) (w 0x2e1208ec4690fc1 0x3cc23484a110c2 0x2e62d680b8839f 0x1e410b8b2f1781)) (q (w 0x1db203cc2670172 0x16ac03c40b985da 0x99e0e08be680f3 0x9e61ab84851541) (w 0x9fe3d089b70f6d 0x116c1e684610d29 0xf4c556428f88be 0xb562438458858b))) (q (q (w 0x13a176c1110011 0xecc4c5404f8766 0xd042f0446f85fa 0x17e40ed8c7e8947) (w 0x12ae2e28c1483b7 0x392258c6e10721 0xe22198c32d0662 0x315c38b43898dc2)) (q (w 0x1676264864a8a87 0x25fa2cfc3c117ed 0x230a2f9c3571462 0x4b44c0461795f2) (w 0x16b430b412d948a 0x1c08c869a8c2f 0x19660878a5c8ca3 0x197e17e8375143d)))) (q (q (q (w 0xef421984371315 0x10de1f0895a8867 0x199e4a7837b1401 0x1a564a7841913a9) (w 0x1cc34cc351129d 0x1cc26284af082e 0x253c03944179186 0x1cc0a6811a8d37)) (q (w 0x7f462246f5810e 0x238436488a100ba 0x1ff44198723133e 0x6c40187711012) (w 0x109404380c501a2 0x116422b8341070e 0x102c1df86171172 0xef41ca83b10d36))) (q (q (w 0x21e2578073082e 0x21c062c3db076d 0x21e2578073082e 0x105c04380c51059) (w 0x151a043c073095e 0xb244f386551772 0x22e430b86f502a2 0x10941d883bd13c2)) (q (w 0x11643338457070e 0x105c04383b707b6 0x230446184af00e6 0x1d92043c8c30b4a) (w 0x22c417f40c586fe 0x21c068c47908f6 0x1cc26084af00e6 0x148a043c8c3010e))))) (q (q (q (q (w 0x21c460437f93e6 0x1e343ba870e810f 0x1cc0a380868763 0x21e572813c80e7) (w 0xf9a1aec11306b9 0x2e3426243bf9286 0x26604c80e087cf 0x1e5c3a2865b0f15)) (q (w 0x105e293851081c3 0xe4a23cc1bf1539 0x14d44ee447b86c6 0x185e0398820895f) (w 0x1ffc3e28b850fc5 0x199e3818b848cb7 0x200a34dcca90fb5 0x17c38b46f58bb2))) (q (q (w 0x1cc13f8073136e 0x1cc07d844884ff 0x1f9a341c9a30d06 0x199e03987b90cce) (w 0x2ff2378c0890de1 0x2db43b746f780e6 0x1c0e03989ba8df7 0x1f7204fc09f0fd1)) (q (w 0x267a390c7b70736 0x21dc09c474b868a 0x8641e4475580e6 0x1d9629a8a048eaf) (w 0xa8a3bac2f914a1 0x1a2c2fb878f035e 0x1bd637a88088d17 0x1dc43ce80ed1441)))) (q (q (q (w 0x1e3e039873f0eb2 0x12a63a484a90ec5 0x1f2e38d81690e1d 0x1f3611e81b702bd) (w 0x2e1401a805b0c01 0x12e43488681088e 0x18060398345073a 0x1f3615887cd055d)) (q (w 0x1fba300c05f0c01 0x52414a47cf813e 0x1f7e0818a7c8fa3 0x20063f881690f31) (w 0x20866428c550fdd 0x2237fc0730dfd 0x1cc411484396e2 0x2d743e084f09047))) (q (q (w 0x1cc4c744f18592 0x216e546875e9093 0x4e23c1c2e50f05 0x1cc207413980e6) (w 0x12ee03984ba881f 0x211225bc073096d 0x1cc225484580e6 0x112603984488897)) (q (w 0x12e2223c073088d 0x1cc25a44b980e6 0x104e0398412896b 0x104220ac0730829) (w 0x1cc226441180e6 0x21b6039898c889b 0x18e243bc0731349 0x1cc2eb463980e6)))))) (q (q (q (q (q (w 0x1bf603986fc8baf 0x1c02420c0731081 0x1cc4e0470180e6 0x225e03989b29113) (w 0xd3a30ec0730c39 0x1cc35d434f80e6 0xc2603983088d77 0x29e2412c0731049)) (q (w 0x1cc41548a580e6 0x22c60398a209057 0x218a45cc073137d 0x1cc578486380e6) (w 0xae603982b89183 0x58a37cc0730df1 0x1cc613416380e6 0x234e0398c329187))) (q (q (w 0x319247dc07315b5 0x1cc536490f80e6 0x25660398c3c924f 0x110a4c6c0731939) (w 0x1cc60f444380e6 0x26960398b40931f 0x67213ec07304f9 0x1cc50a419d80e6)) (q (w 0x48e03981229367 0x1e24ddc07318c1 0x1cc506407980e6 0x26de03989b6937f) (w 0xf52039c073051d 0xef42b4838f06ea 0x27060fb8788851f 0x1d7a4eac67b0825)))) (q (q (q (w 0x1042062c6b1018a 0x1e224d8c5d31362 0x2f2c0fc49eb842e 0x28062db838e93eb) (w 0x1052431c0f310c5 0xc0c20a4a0b90f6 0x181c4558448941b 0x1edc1e984a8941f)) (q (w 0x2f22254c7b50f8a 0x1e223dac1391346 0xcdc38f47c580ba 0x12e41b78558866f) (w 0xdbe1d086910d92 0x28561f8807f0c9d 0x2a1a510c3bb0bad 0x185c3764a238222))) (q (q (w 0x28c60d78888944b 0x112a51ac86910d5 0x13c023486190c2 0x70454e4047871e) (w 0x28de21e89cc809f 0x28ee33a88ab088d 0x10b44d988830825 0x5fc5914a498ba6)) (q (w 0x29461e988489497 0x1ff2131c2630b95 0xdcc1af4a538992 0x29665bf841486bf) (w 0x61c00b843f067d 0x1d401f804c802f 0x22ac556403f871e 0x201c4ff87f4867f))))) (q (q (q (q (w 0xc3bc443f8ffa 0x2ca44774779839a 0x16405385de93ff 0x290453286dd00a6) (w 0x1aec35c83f910f2 0x14e1e985730a26 0x1660e580450ca1 0x174c0b482310da9)) (q (w 0x16244a88b66814f 0x122e2458a5e87f3 0xd0a2b9c2311361 0x14d44ca434380d2) (w 0x17bc43546518a7e 0x289a2f7c4c50b7e 0x1aee23e886b0982 0x1e2202cc0590391))) (q (q (w 0x1b56141862b0336 0x1e92224c3d30891 0x1962513c7af14ce 0x225a32cc2ff1102) (w 0x1ed43d24a4181ce 0x14d45ba47b5934a 0x178432c8362934b 0xc23d4a5d8012)) (q (w 0x146c1b889dc88f7 0x299e30b86c893bb 0x225a282c19f0a09 0x19ec20a4a6d8176) (w 0x16e651285b894f3 0x22c2512cad90df9 0xf042b448b181da 0x25ce4b9870094f7)))) (q (q (q (w 0x12da543c2c70561 0x14042b54a8f88ce 0x2ab64b187009523 0x16e629385d90b71) (w 0x12e22ecc091048d 0xc640044ac3875a 0x2b6659689fe958b 0x156256dc4690895)) (q (w 0x2b9e1d68ac31622 0x298a28ac51503f5 0x6dc575cb5d04c2 0xb2c36785c895e3) (w 0x2bd65c38b1e8597 0x21ac24484ff1679 0x2be62cc894695ef 0x15262a489990cbd))) (q (q (w 0x2ca448585350e09 0xd144b9465f970e 0xabc38282ac92e7 0x2c4623387028e0b) (w 0x2c560a881470189 0x226a58bcc3903ed 0x51c42d4b218522 0xf5242dc78d02a6)) (q (w 0x193a1eac38f06e6 0x275c03d83ef0072 0x2c344890f114a 0xca407588971082) (w 0xd2a327c70310da 0x13344a6436586ca 0x50457244cd89a2 0x2b1a4ebc13d121f))))))) (q (q (q (q (q (q (w 0x29fe41c8a7f0036 0x22597c94f0d6d 0x169406680c912fa 0x168c26a84f49673) (w 0x12ec4418a649677 0xf2c1c74b3f885a 0xc09f811e9683 0x218425c411f800a)) (q (w 0x11d4381486188d2 0x50455a4b678bb6 0x3cc56d4ab5827a 0x2db64ea884095b7) (w 0xea44434b7f8606 0xfc409443a98746 0xafc2f3409b8136 0x174c03c4129857a))) (q (q (w 0xfc60ef815e857f 0x28ea394c72914c5 0x144a51dc60f07a6 0x3ec3d64aad955a) (w 0x71450c4b878fba 0x168422c4a199446 0x15f62bf857d055e 0x78e0f185c51331)) (q (w 0x22dc2a0821d1199 0x16862d18159116a 0x17160ac85411199 0x13d2466c2311111) (w 0x21d45c043138626 0x145c3cd48758826 0x15ec2c384d1128e 0xfbc1ec45878b46)))) (q (q (q (w 0x23fa511c413082a 0xee43708881148a 0x2e361ab8c30948b 0x1c08b884b130d) (w 0x306c0cf8854973b 0xb3e1678c9e9763 0x117a582c1c51609 0xdf249fc45b127e)) (q (w 0x8340af437d901a 0x231e46387e4841b 0x10425e0c42d0e0d 0x1bfc43c886d166e) (w 0xdde1bb8bae966f 0x130e1c884c311ad 0x1fa246bcca50fd1 0x1f721cfcb33073e))) (q (q (w 0x53c39c449d893a 0x235c1cd8b969667 0x26de03b89b691af 0x2a1630388651509) (w 0x2ebe0cb890b02bd 0x2b5a524c0b11491 0x7c0fc8145042e 0x44c08788e50012)) (q (w 0x20441c9845f08ae 0x1cbc6568b689793 0x1f4c0a381410f4e 0xcac0898009062e) (w 0x2da618085d300ee 0x250c5b481151569 0xe541c9826d1792 0x2c42094ab5871e))))) (q (q (q (q (w 0x2ddc5724b69885a 0x1072572c01d037e 0x2406487d31272 0x174c051801d15ca) (w 0x9b40a081470602 0x22843a049398ee2 0x1b345b4873b0e7a 0x12e434886970ce6)) (q (w 0x195456b85cd11b2 0x20e415481fd042e 0x7c3e981fb03f2 0x22640868009062e) (w 0xc042e98939027a 0x2ad41c783950726 0x5040a3813f028a 0x273c13549398ee2))) (q (q (w 0x28446c87ef0f9e 0x2b5c46f87e90b9a 0xbc432a8c770fce 0xaac0fe8217041e) (w 0x7ec0fc88390552 0x1dc0868b35003e 0xe3c1ca83930ba6 0x51c0a0813f028a)) (q (w 0x2eb41778a9a8143 0x324135c6ef003a 0x74572800914fe 0x50449c80a1027a) (w 0x9b41c98ab5013a 0x2e8c58b40a18ee2 0x126c5d688df1572 0xe4455583711282)))) (q (q (q (w 0x126c4a0493994fe 0xabc3e683bf15e2 0xdc410b820f11be 0x2dcc53f81fb1556) (w 0x334448801d126e 0x4fc0a28bad0006 0x221dfc13b028e 0xefa448c8cb16e6)) (q (w 0x1f8a1dfc89105de 0x22463a687351492 0x4ec53f826b1555 0x24e40ba831e84d7) (w 0x256c24d82fb1572 0xb240fc826b06a2 0x324045810705de 0x4ec1df8005000e))) (q (q (w 0x3260a3813f028a 0x2da438385d50e79 0x1a1434088790d22 0x23643f688910896) (w 0x11441b1837513ce 0x1f4c0fc8839042e 0xd041808317003e 0x1ecc58c426b81ce)) (q (w 0x70415682530c1a 0xbbc1e58775042e 0x70441c81f7042e 0x9ac1c88aab06e2) (w 0x226408a810d0012 0x51c0a080c9027a 0x28404e8145027e 0x292c41c40a18ee2)))))) (q (q (q (q (q (w 0x2843e140c98276 0xe2427784cc8143 0xbf44f783530766 0xb943c4426b85f2) (w 0xafc3ce40a18142 0xc64d40a18142 0x10445d8c9a857f 0x195422889e686a3)) (q (w 0xabc00e89370726 0x320c0df82610012 0x41c41c81fb03f2 0xd4e0fc860d0592) (w 0x284c3d9812f0ced 0x2dd21b8c2c90f36 0x20441c783bf8caa 0x279c1ba89f68937))) (q (q (w 0x984157849b08a2 0x7045ae81f90c1a 0x282266c2c903ce 0x2862e980791262) (w 0x22da2eac8350725 0x20d603c868582a6 0x51c3b888cf0f89 0x20d403c88b70e46)) (q (w 0x22ee3e287229123 0x51c3b880ab0d05 0x118423e87e107a6 0x1bd445b81510e7e) (w 0x9ec0fa87c49197 0x7740a382f30ee2 0x1ec446585cd1566 0x1bd42d38807171e)))) (q (q (q (w 0x25fc21f41f5916e 0x29941a0832d0fc2 0x1314213838f087a 0x17342cc8525076e) (w 0x201c37a88b70b96 0x1f841e9868284f7 0x21e413d846108fa 0x67430386090f0e)) (q (w 0x57c0a387710156 0x1d640a8873f03ea 0x293c3918b8f100e 0x5342d585ad0f62) (w 0x1f0c45b86f50b4e 0x2ae448883500f2 0x6760a9814717b9 0x141c3b88c2b18a5))) (q (q (w 0xef41c8830f028e 0xd5c24c41f5916a 0xbe417d8997029a 0x7d457d831f0d6e) (w 0x22d41de8391071e 0x1e242d685ab00f2 0x22d403c41f58156 0x7d4252814d04f7)) (q (w 0x52c45d41f58156 0x17e221fc13f0ee2 0x12660d4890712a2 0x2372252c5a71945) (w 0xa9c4a280090cc2 0x23c402987e1124a 0x13245c985130d72 0x1fd42d68b8f0682))))) (q (q (q (q (w 0x169c2d885ab0936 0x1cfc11187230ffa 0x1c8c02e87710282 0x293c0af82f30446) (w 0x1aca029c5a7100e 0xa7427e81ff0456 0x189c2fb86a903de 0x14945c586bf0d72)) (q (w 0x15340b081990ace 0xe320ffc4c90312 0xee40158005002a 0x8840ad856b034e) (w 0x1f8434482c4802b 0x92433f86590c82 0x218a015c7b1044e 0x2ef41a087e108d2))) (q (q (w 0xa040658a5d0bc2 0x54281846f0056 0x5140a0872303fe 0x16ac3fe87b1100e) (w 0x13ac15a822102b6 0x562d38b8f0b5a 0x1dc44338c3f0e7d 0x1fd415a8b8f002a)) (q (w 0x126402985ab09d6 0x12943c487b10eb2 0x1cda00acbd7087e 0xe32015c867127a) (w 0x56c00281770196 0x1f5c0638bba80a7 0xa8407380f3027a 0xd0428986bf0bee)))) (q (q (q (w 0x50402985ad0bc2 0x16b43e4802b0ee2 0x13ac2d582b5118e 0x2ac2d387eb0f4e) (w 0xb7c09e402b8fce 0x144c33c852e80a7 0x11c5c9834106b2 0x14c051813b019e)) (q (w 0x11e4da81c70012 0x251406582a713b1 0x11a029c2d30b4e 0x16ac3f387eb118e) (w 0x1743b8814100a6 0x57c5df82230e32 0x72400a874f0056 0x10fc2d3878917ae))) (q (q (w 0x7d425289070142 0x7d42d38c750156 0x16ac28340158156 0xef45b78391065e) (w 0x172a015c2f1051a 0x11e17785ad0806 0x66456587c70721 0xbfc283828f154e)) (q (w 0x15a429f85ab129e 0x21ac35b804716de 0xac1de8151029a 0x112a023c147094a) (w 0x14e5ec8bc30d16 0x14c5e68a270f45 0xa04113838f0682 0x14e1de878901a6)))))))) (q (q (q (q (q (q (q (w 0x26d402980071749 0xc34187830b0ad6 0x11841c88301065e 0x11c19986b70dae) (w 0x5440158153028e 0x129400a83bd029a 0x1f0c05581f50b4e 0x2dbc5a388be802b)) (q (w 0xa2c146815f077a 0x228c45a402b842e 0xa3403c815f0056 0x1f0a015c2170516) (w 0x2ac00a82170202 0x11e45b8078802b 0x57c48983530501 0x79c5bc820f109e))) (q (q (w 0x79c5eb80790dea 0x1dc2029c0150f86 0x1a140a380ab9176 0x14e023807900a6) (w 0x4bc20284530925 0x27bc5be85350a36 0xa2c44d892b0966 0x1e6c157815f0082)) (q (w 0x31d427584d3109e 0x1f0c13d82c90b56 0x314a03cc053002a 0x67403c40c782a6) (w 0x152414740cb8f12 0x2dbc64c85ad0a06 0x51c0a681510f86 0x14c11085ab00f2)))) (q (q (q (w 0xb0c55c817102be 0x32c10b889b16f2 0x56029801515be 0xae029802b0f85) (w 0x54015819d0f11 0x291a00ac5a700f2 0x84c602402b8906 0x1e60ae8b1c80a7)) (q (w 0x151a065cc351679 0x4f2067c9f700f2 0x6f458640d3820e 0x41e2ed89b28203) (w 0x20ea0b8c48314bd 0x1774561417785ca 0x69e2ed8a8e8333 0xdba0e3cb250141))) (q (q (w 0x1ad405041c98bba 0x7fe40a80a083eb 0x1d52115c9af0921 0x57432f424985ce) (w 0x33e06785448503 0x2b62145c0071431 0x1dc327428d859a 0xb160018350851f)) (q (w 0xa32166c5dd137d 0x15f42c4428d82ba 0x239c2c3808e85bf 0x2832047c2c9055e) (w 0x150438243338176 0x23ac44543518b9a 0x2044530838e86a7 0x2efc4518b6a86df))))) (q (q (q (q (w 0x5213dc27b042e 0xe3613d878916ae 0x541c6814518b9 0x11e023827b0f12) (w 0x9ee3ac80eb0f61 0x521c6cb91008d 0x11c1c6815314e2 0x11e293861c802b)) (q (w 0x20943ea8b670e4d 0x20945e2886c871b 0x11be3d9815e887f 0x1592248cba31685) (w 0x14dc4ee856918f2 0x2a43c8449995fa 0x53c01644a58e6a 0x3ec3d044c581ca))) (q (q (w 0x1f8a275c7630f6e 0x1f3c4b944fd972a 0x20843eb87b90fce 0x151612782348a6f) (w 0x15262e6877705e5 0x12ba147c469051d 0x544b344998932 0x193e45383848afb)) (q (w 0x197e4048a4f0b95 0x832330c5951011 0xc0c207420d8426 0x19e618b8aaa881f) (w 0x19fe22d8ae908bd 0x154c1c5830109c5 0x154e1ca817702d2 0x28ea342c30113a9)))) (q (q (q (w 0xe3c1c883410602 0x20e40868a328d17 0x10044068a6e8d67 0x1e5405887388d6b) (w 0x2e22207c40f0822 0x22412545838b06 0x13b627683908113 0x1d1a35cc527161d)) (q (w 0x2e9c3d280ed1786 0x1c9e50781388daf 0x1d5644b80bb1525 0x2a423bbc1af124d) (w 0x20dc56a47a38442 0x1e9648c886512ba 0x137a3d3cc6b0f21 0x99413140138026))) (q (q (w 0x299445688a484c7 0x11a42a147b787a6 0x150e4368825178e 0x64e0c9818b09c1) (w 0x1ea2247c48f1819 0x1e5a3e2c7ab0992 0x6bc0bb47c796b2 0x1fae4c985228f93)) (q (w 0x12be29a89fb095d 0x2aba406c2c318dd 0x269442a48158586 0x1b8e37185909043) (w 0xf7456584811059 0x295a240c2fb176e 0x20945f4482d89ee 0x110c38c48359082)))))) (q (q (q (q (q (w 0x1c5438b870b0e0e 0x1cfc51487708887 0x1c563e988070fc2 0x12e02581e50a35) (w 0x11e20f2c0031599 0x1a2422544798006 0xde61bc851c906f 0x6bc0bb864708e1)) (q (w 0x8041018c2e88e3 0x15ca238cbed08e2 0x24cc3c4457387a6 0x514030870c9077) (w 0x1e2400a857d0142 0x10b40588b5a909f 0x21540a0872e90ab 0x119c00a878b07a6))) (q (q (w 0x1dc3d7857d00ee 0x2ae406482b08e5f 0x168c39781c1156e 0x1a92064c84f0afa) (w 0x215445e88150c1a 0x1ea40e081410e72 0x1dc22080c90f2a 0x119c42780150afa)) (q (w 0x119e2d487f48193 0x4f2064c0c91239 0x134a08fc0cd023e 0x85c3068be7102a) (w 0x274397c1c10d4a 0x213c2d880c909ae 0x2c1455d80088193 0x20e439782ef02fe)))) (q (q (q (w 0x2d3c2be81c10d4a 0x15f40648077109e 0x1fc22540c98b62 0x15434081b3088e) (w 0x7d40e886c900b6 0x1c641a286cb1142 0x7a403b87e7013e 0x4fc46c80c9109e)) (q (w 0x5142a6839f0882 0x15f40a380a10702 0x22843fe40558b62 0x15425c86970d9a) (w 0x174c220813f11b2 0x5142a6839f03fa 0x15f40a380a10702 0x186a02dc0c90b62))) (q (q (w 0x1fc07e8191057a 0x15642de800f006e 0xe145c284470a22 0x1a0447086cd110a) (w 0x1a4434b8693114e 0x7a409a85d300ee 0x110409f88d9109e 0xe040a2854d073e)) (q (w 0xd142d8857d028e 0x2fc204fc5270142 0xd1402d884f12c6 0x37a07ec0a10a4e) (w 0x4a42ef80ad0046 0x16f403f80f1024a 0x1a1c3798b85088e 0x15410480fd0bfa))))) (q (q (q (q (w 0x128438c874f0f26 0x1ff41a28527013e 0x51406480a10ba6 0x540a3813f11b2) (w 0x8e22085b10afa 0x3c01b807f0365 0x81c5c284470a22 0x1c6402a868111c2)) (q (w 0x1ae431c84970d92 0x174c03b83450a4e 0x4fc46c884f03d2 0x5142a6839f0882) (w 0x15f40a380a10702 0x3243fe80558b62 0x1bcc4ef85bc815b 0x1ff4141852701fa))) (q (q (w 0x3242e980ad0046 0x15f40a3813f11b2 0x8e02d84410b62 0x1cec25c809f00a9) (w 0x50406485d30e6e 0xe7c220813f11b2 0x2841c081450a9a 0x8c2d8857d028e)) (q (w 0xd1c07889c88047 0x9340af40558142 0x23dc29689171746 0x7dc0d481b70a22) (w 0x32442785b1042e 0x16e0508345013a 0x179c32182850131 0x177c0948a770a5a)))) (q (q (q (w 0x2e1400780e701de 0x28402a87fd070a 0x51c09f88d90192 0x17fc22085b10afa) (w 0x1a4434088a70d3a 0x2d442be4099834e 0x3c04b805a813f 0x1e643cb8129070a)) (q (w 0x229c470809905d6 0x69c34e86910c0a 0x32442781e9026a 0x15f40a3813f11b2) (w 0x15401184410b62 0x54050809f073a 0xf3459c84248047 0x2e14223830101ce))) (q (q (w 0x1f4c3fe8345070a 0x229c0508427085a 0x174c25c86910d02 0xe74011805b802a) (w 0x4fc46c80a1013e 0x32404e8441028e 0x8e2d8857d109e 0x25e38486010ea5)) (q (w 0x184c321828701c5 0x3c07380ef0002 0x4d40508385170a 0x15401281e90ffa) (w 0x17fc03b8145012e 0x1a4434088a70d3a 0x2364050839d0972 0x11042be8147027e))))))) (q (q (q (q (q (q (w 0x8c1ce805b0ba6 0x174c03b8097013e 0x514064884f0142 0x2740a3813f11b2) (w 0x1fb422085b10afa 0x50439f857d028e 0x58412440238afa 0x8c2ed8b10804b)) (q (w 0x16e541890680ab 0x202436684610a91 0xeb402387010e06 0xbc41778803116e) (w 0x1fb43ac805b042e 0x1ec403b8147027e 0x1dc45a889070ffa 0x16e0e08b62808f))) (q (q (w 0x26b204cc819112d 0x258c4d4409f971a 0x1ec22640ad8e02 0x210434480f7112e) (w 0x37e1a089a68193 0x7045b2837111dd 0xe6c5b340e3802a 0x3c60e086ce81df)) (q (w 0x269207ec4ab11fd 0x2dd42b441258eca 0x7e20d3ca050253 0x11844364025804a) (w 0xe4c0228aaa840f 0x15ac27681f88413 0x4960928c1a8493 0xa1e0a382c901c5)))) (q (q (q (w 0x210215ec2170491 0xf442bc42eb8d0a 0x1b0c2ef864d045a 0x154429986c50d82) (w 0xe400781d70322 0x1aac5da88fb064e 0xda437e89190e02 0x166a01cc4c9155a)) (q (w 0xef435b85ef080a 0x1d0401187348323 0x8b62d2880683af 0x85c6398bb911ed) (w 0x13243a54347802a 0x287448a843c870b 0x7cc14e43d18a6a 0x8c431985f715ba))) (q (q (w 0x11362d1880683e7 0x11962318465110d 0x11c20b1c1af02c5 0x258c1188229045e) (w 0x175c38081630c4e 0x23344f48a2488e3 0x1a4457344978462 0x298a276c6170d92)) (q (w 0x14e146829500a6 0x14b62a382f9146d 0xaac0af8595011d 0x7dc0fc8baf032e) (w 0x14ce16482f303ce 0x57c40a859516bd 0x14cc10b820f0416 0x1acc1c8459b8592))))) (q (q (q (q (w 0x114c1af8ad311be 0x4141438b6501c6 0x239c1648a97025e 0xab4129896a81c7) (w 0x22129c2c90382 0x38c269825300b6 0xb245ae81c11576 0x16e10b82150b36)) (q (w 0x1dc43aa897b1525 0x1f5a129c7d3002a 0x2c4180841d115e 0xbc3ce80090042) (w 0x43439f8b930eea 0x94c0a081150276 0x166c4038461025e 0x94e07380150fa6))) (q (q (w 0x1c643eb81f50fd1 0x2c420e88350fce 0x24010879d0602 0x43439f8b93005e) (w 0x166c0a081150276 0x7d645b80150fa6 0x200c4bd8a670a91 0x151c17c81f50f3a)) (q (w 0x22dc12989e70a4a 0x8540fe8015073e 0x7c40df81a905e2 0xb2413082af0d9e) (w 0x57c02d80f1042e 0x17c3e140f1841e 0x51c539877083eb 0x7c4266821501e2)))) (q (q (q (w 0x83c0af805b0d9e 0x2bdc473405b842e 0x262443d871481e3 0xf241538b930ee2) (w 0x94e3e9808502aa 0x3c4129810d1085 0x99407388e7025e 0x1cfc0df80531216)) (q (w 0x27fc0e0872910b2 0x166c02d82f3002a 0x166c00a85af0592 0x14c0db807880a7) (w 0x2cb2029c0150b36 0xb2400a807902ba 0x540ec8bb880b7 0x6143c440f18592))) (q (q (w 0x290c5dc418580a6 0x564164801513ce 0x6160a3818484a7 0x504055c0530155) (w 0x21b43f642f1829e 0xec40e387828b37 0x1c343be8381012e 0x14842cd80a1168a)) (q (w 0x554490849306e6 0x164c2c08b93116e 0x94c2e48461025e 0x2de411b821b03c2) (w 0x6140298297002a 0x3c415685c301ce 0xa54164805b05e2 0x540ae815905e2)))))) (q (q (q (q (q (w 0x27fc6438b7880b7 0x25e164801511de 0x23a078c4610b35 0x239a0e3c595047a) (w 0x2e4c2d7857f01e2 0x3c600a8185116e 0x16ba013c21f004d 0x3c404c41e18afe)) (q (w 0x22dc16480c50ee2 0x279a04cc015030a 0x17541e585190eea 0x1c1415683910726) (w 0x3c60a282c9027e 0x81c00a81e111cd 0x22dc5c9805b01e2 0x2640c280530fda))) (q (q (w 0x86e0a28a0681e3 0x1a4410d883f096d 0xc0420e84130ce6 0x1fb445b8b9301e2) (w 0x26409f87d3030a 0xd5c1ac81ca81e3 0x3c408a892100e6 0x22dc5c9805b0592)) (q (w 0x1f4c0c280530fda 0x2c43cc40738132 0x2c43ce40f18e7a 0x1f4c039821b8e7e) (w 0xe7c4124073802a 0x1fb404c814500e6 0x1ce0c288b71726 0x2663c082e50f29)))) (q (q (q (w 0x7fe0ff80610e55 0xe6c0a2870d0132 0x2845a287850eba 0x14c00a87d300e6) (w 0x7fa039c1851726 0x2640a2870d073a 0x540508085168a 0x5410d87d28133)) (q (w 0x86e0c287ec83ff 0x8840af81c70b5d 0x16c00a828316f2 0x239c23084b484a7) (w 0x1c142b5857f072a 0x88417981250346 0x542d781c702be 0x217402d80530592))) (q (q (w 0x5a412982730c62 0x2e4c03980990f12 0x7fc02987d3030a 0x543ce87f50436) (w 0x26600a879c80e7 0x19fa0c2caeb0e09 0x2cea0ffc1151456 0x19ec209821b8602)) (q (w 0x1c1411382710c62 0x15fc39442539822 0x13d2178c70516ba 0x27fc57a851705d6) (w 0x94c45b82f10b46 0xbcc14181970346 0x543ae82c9043e 0xbc628c837085d7))))) (q (q (q (q (w 0x2324446820708dd 0x19fa103c89701ce 0x57c0e3888d0476 0x2e4c1038a4100b6) (w 0x124a103c05b116e 0x2be41b982611422 0xb2417889e70b92 0xbc43ae820685e3)) (q (w 0x57c16481c7030a 0x2645c980c505d6 0x543e9805300e6 0x54c0a5814500b6) (w 0xbca103c1450ee2 0x57c10382230502 0x5145c980c505d6 0x14c16487d302a6))) (q (q (w 0x264039801500b6 0x1f0a055c0ab040f 0x18bc1ca839d0d16 0x1d6439187e108d2) (w 0x1f4c3f6873f027e 0x201c5c982070132 0x251a140c1c70156 0x7fc13080590a32)) (q (w 0x2ac140899b1242 0x16c02982c9038e 0x2d1410d841c8503 0xa0c0cb82530ba6) (w 0x140460882f3072a 0xa040af82210f46 0x16c02982c90fa6 0x2e4c0398099002a)))) (q (q (q (w 0x65c058873e832f 0x1aea0cbc0990fa6 0xf442598b7d0322 0x1cc0cb85a30592) (w 0x10541e987e08323 0x130451a8b008437 0x1e24103815b08de 0x1c140cb8073028e)) (q (w 0xb24029805b0322 0x168c0c8870518b2 0x16c02982c9002a 0x51c055419180e6) (w 0x65e23087268157 0x8ce4228233096d 0x94e39b80b10a5d 0x94c25b8233107d))) (q (q (w 0x2102140c67b10ba 0x1272175c78905ca 0x3c63f480f1107e 0x1dc409f828105d5) (w 0x81c04c80530fa6 0x64405588b71726 0x14644ba85c88503 0x4544cd81ff13da)) (q (w 0x25c14084ad02aa 0x16c02982c9030a 0x168c0558191040e 0x174221407380e6) (w 0x6443c48135116e 0x1cc029809905ce 0x160a0c8c2070156 0x644256810b090e))))))))) (q (q (q (q (q (q (q (q (w 0x2ac039813502aa 0x146a039c2c9040e 0x2c02055c53505e2 0x71c63382a7128a) (w 0x6540af82250302 0x2de400a87890292 0x16c42c8141029e 0x64603980530592)) (q (w 0x6566338313054d 0x21fc19886b50989 0xb2c2af84f5032a 0x1c1415587b304be) (w 0x57c0e385af0156 0x2de40a480150442 0x21640c8814102a2 0x1cc02982c900b6))) (q (q (w 0x14645a0831a8157 0x61447784f50a76 0xf2c1ad41958b5e 0x2d720ffc7890a76) (w 0xc7c0ff870503c2 0x2c020cac1950b46 0x20428c83310726 0x151c08280091576)) (q (w 0x21fc3c4819505f2 0x206112819f190e 0xc4c440890512a9 0x65600280150b5e) (w 0x23c55e85bf08ad 0x321c1558519032a 0x2046338225033e 0x5440a781410322)))) (q (q (q (w 0x2ac00a814916f2 0x14c164805b10b2 0x19dc473408180e6 0xab447785230afe) (w 0x5040a480150102 0x2de402980ab190e 0xb2402d8859029e 0x15fc0c2408180e6)) (q (w 0x16c040870516ba 0x20605580530592 0x23e046857f12c1 0x114c1b9877505fd) (w 0x101404787050a36 0x5404089e70b92 0xb2402d81510292 0x2c02040c07300a6))) (q (q (w 0x101464382f10712 0x5244f385c9163e 0x53c0a88b790f12 0xb2402d88590282) (w 0x25a055c07300a6 0x13bc05585350a2e 0x2042c384d509a6 0x2060398053029e)) (q (w 0x1dbc3b485dd09d9 0x25e0fe88bb0e16 0x1dd406d84010989 0x24a402c80030926) (w 0x97c4a38b7d0a7e 0x11bc0e382610476 0x223404b8221173e 0x53c0a080811426))))) (q (q (q (q (w 0x52442c8b7902a2 0x14c02d80731912 0x225a02dc0150592 0x15ca039cc4901fe) (w 0x7a448340818162 0x2ae054873e812f 0x1cfa07fc19d116d 0x88c391418582a2)) (q (w 0x9c41418b790323 0x39c09c86090be2 0x174c3cd8a13044e 0x3fc04b805d116a) (w 0x54c39141958352 0x65602e8195033f 0x39419880190059 0x14fc0aa8435084a))) (q (q (w 0x194c165825f025e 0x88c2d2815f08de 0x1e6c56f8b790442 0x27fa00cc2c91426) (w 0xb2400c802d8b4a 0x28c09a8185116a 0x65405d87d30152 0x540d480ff0132)) (q (w 0x3965c88019812e 0x1ab43448b8516a9 0x1324212830109ca 0x1fd420087c302d2) (w 0x194c2d48ad30936 0x9842308451100e 0x8740af846f0b4a 0x1ff407f80990442)))) (q (q (q (w 0x24843cd8145059e 0x4ec073805b0592 0x25c0d488b51426 0x6607280190ee2) (w 0x16c00c802d16f1 0x6a400a88b50592 0x9d200cc0e5012e 0x50439f402d8c86)) (q (w 0x201c26487f4812f 0x14942d285a90a1e 0x7bc31087870b92 0x119a072c1fd0ba6) (w 0x22d43ce80e502d2 0x98400a80190ffa 0x2c404b87708277 0x1f4c00a879d0176))) (q (q (w 0x88410e815f0276 0x92c0448af2812f 0x545ed80150b46 0x4ee2e986228113) (w 0x7a445d80890ee1 0x89c00a879d0276 0x88c0fe805b0032 0x1fd42d48097116a)) (q (w 0x1e7404b813b02d2 0x7f41138019002a 0x1dc41118c528113 0x22607f8089028e) (w 0x25e17c853f0251 0x54122828d18b1 0x123c37040ff84b6 0x68c149856b0482)))))) (q (q (q (q (q (w 0xb6c0a780488277 0x4ec0af82950a82 0x4f43b8806b0f86 0x2144003808d012e) (w 0x3fc2d2805b0de2 0xbcc12d81e9002a 0x1260ce88b70112 0x124044c19d1169)) (q (w 0x138c35385108093 0x1b5c141887c812f 0x4ee23e845881ff 0x10242d28afb06b5) (w 0x1704026898b00ea 0x15a428181a503c6 0x20c5cf8a910ad6 0x57c00280070122))) (q (q (w 0xb6416b8243048a 0x12412e80150592 0x6161e0872280eb 0x1dc4035805d0f86) (w 0x1d60ce88b500ea 0x168c3fa81690059 0x23414e863d0be2 0x90c122879d0f62)) (q (w 0x89c00a85d30592 0x1d445a825d056a 0x64024819d116e 0x17dc17482a2805b) (w 0xf3452c40498c66 0x204c3ce8aa902ee 0x1f4c2df884d03fa 0x280c187832f018a)))) (q (q (q (w 0x51c51a83010616 0x6400a839102a6 0x5444358489005a 0x22445482dd0112) (w 0x100c196835a80eb 0xbbc29f85cb129e 0x1adc5b781470aca 0x2240a883bd02a6)) (q (w 0x10ca0cac07505ba 0x16ba0e3c6b70b52 0x100c1fd83f909d2 0x1adc19c81c7087a) (w 0x65416e8151077a 0x224016801500ea 0xb4c2cc85ca80eb 0x150429f815f05fe))) (q (q (w 0x15a44b483f0832b 0x21a40ca41c78b9a 0x8da0e3c7a3038e 0x540ae81590fa2) (w 0xb4c1118c2483c3 0xfa0ffcbdd0112 0x7fc0af81a50296 0x30ac53d83c10a82)) (q (w 0x1f0c0448bdd0446 0xd04180809683ff 0x1fd40b4838f0722 0x15a43d184f70a4a) (w 0x1e743fe80190ad6 0x25e11087c3002a 0x8c45da892d0539 0x2cec0bc8008840f))))) (q (q (q (q (w 0x1f841808659177a 0x135c48e857310ea 0xd0447987e082f3 0x14442088a650ade) (w 0x19044b1867b0a1e 0xbcc15a829d0c7e 0x1ec411881790506 0x247402d8b930162)) (q (w 0x168c29288070b52 0x1ff426b85011292 0x50439f80150f3a 0x258c56041798442) (w 0xa7427b863f0ace 0x1b5417982b5040e 0x8842a684c90462 0x1d6419f8674844b))) (q (q (w 0x2c416c84110fc2 0x2e4c2e583cd07ba 0x16942c983f90fa6 0x1e743fe8225100e) (w 0x8963f6873f002a 0x1ec4120c2c90e09 0x5e43fa8bdb044a 0x25c1d983b905fe)) (q (w 0x7a400a81590282 0x1d43e1802d0032 0x201a04bc1ff0112 0x150405f815f0cc2) (w 0x197c2e6858b0a4a 0x293c00a879d0b62 0xd443d887fd0fea 0x7a40168097149e)))) (q (q (q (w 0xee40ca40bf8112 0x293c05f81c70b9a 0x25e04b87c30112 0x7f4053858b01c9) (w 0x1324315828305e6 0x642d487f502d2 0x1e7452787fd0a9a 0x16ba053c0150112)) (q (w 0x5405380bf8ada 0x1edc09f875881cb 0x1cfc3e980b11726 0x13d20bcc0150f3a) (w 0x238c27f830d0302 0x11fc01586e105fe 0x29c07281790fc2 0x7a400a856d09aa))) (q (q (w 0x50404b84610f86 0x9ca053c08900ea 0x189c3198177138e 0x2aa41e684110cfa) (w 0x5a4058815f0b2a 0x1fd43e98b930b42 0x642e985a30b4a 0x293c00a879d005a)) (q (w 0x1d404481410e7e 0x1ec41a9870481cb 0x5040728807014e 0x293c01681e9002a) (w 0x30a463d40a78112 0x12402e86af0e46 0x543ce823102d2 0x52c15380fe8093))))))) (q (q (q (q (q (q (w 0x1e7411183c905e6 0x1f4c6298771002a 0x8c402487f50b52 0x640f487050f62) (w 0x293c3e187fd005a 0x29c3b880150f3a 0x2242b68c7502be 0x220437088688093)) (q (w 0x31d438240e588fe 0x5e62d2805a81ff 0x2c4a0c0c14f1175 0x189c3198177138e) (w 0x2aa41e684110cfa 0x3145c9859502d2 0x6040af87f50fa6 0x7a42d085a30b4a))) (q (q (w 0x543ce802d0032 0x2240538771149e 0x126024880700ea 0x2aa40d183fd1825) (w 0x540f185bf05e6 0xff455440a78442 0x29c2b486e1080a 0x88400a85a50b46)) (q (w 0xad410387b0814f 0x1fd45ba8b7902d2 0x15a450284f70346 0x543ce899d1292) (w 0x2043f041818442 0x16a407287d31726 0x1ec43fd873f0fea 0xbcc38282830526)))) (q (q (q (w 0x1ff40c0852503c6 0x8840ac80150f3a 0x25c02480a7100e 0xb404480750f86) (w 0x2d5a00cc1e90032 0xb60358771028a 0xf4c22340198032 0xbcc0a882948093)) (q (w 0x16546414075802a 0x6406388b68103 0x6445b81470ee2 0x2262d4805a8033) (w 0x174c1e981970f49 0x205c30380fb0176 0xdcc2738856812f 0x2df4202882105fe))) (q (q (w 0x323452785350b9a 0x67445a8019116e 0xb601687c2814f 0x29ac05384ff17d6) (w 0x2df410e840502be 0x323452785cd024a 0x22dc00c88b50a6a 0x112c3f040a7833a)) (q (w 0x223445580e708a6 0x5dc634817d0c42 0x11840fe821d0442 0x7a42e6812516fa) (w 0x1fd429a80150f3a 0xd042fc81a9014e 0x67445a88b710ae 0xb240ed40e58032))))) (q (q (q (q (w 0x22dc00c81e901ca 0x112a072c19d116a 0x1f8407982a113a6 0x5e43d884610956) (w 0x17dc11082b509a6 0x138435686890d5e 0x14d4527899d09ee 0x1e740b488b70032)) (q (w 0x1fd407284c7002a 0x22d416c8759014e 0x1b84657417d833a 0x5f447f8593078a) (w 0x6445a8a4f1762 0x394269819d116e 0x29ac5cf417d814e 0x394269817d024a))) (q (q (w 0x22dc45a8535014e 0x69a00cc019033a 0x643c488b7042e 0x1ec42b98806814f) (w 0x16c5c983f90162 0x1cfc00a879d0fa6 0x22041fe87e10b52 0x85c141812505fe)) (q (w 0x226c1328c0f0a7e 0x1e242a0815f1642 0x39605388b70032 0x2e0c054868f0f61) (w 0xd1409f812f0ee2 0x543ce87e10eea 0x303c10b81250ffa 0x643c48b210e7e)))) (q (q (q (w 0x261a097c461116e 0x21c44d883cd010e 0x1ec405882310c5a 0x266c3e98b93100e) (w 0x121c0aa85a90b46 0x15ac1dc87c3025e 0x1e74072875709fe 0xa0c10b8125002a)) (q (w 0x2c8439f8c0f1136 0x1e24053854102be 0x9942e588b70032 0x29c2a0815f1136) (w 0x21e45b80190f12 0x643c4801513e9 0x61c5b9890081cb 0x643c48217002a))) (q (q (w 0x239c58d837d153e 0x3940298179111a 0x57c6078265010e 0x1e2410b81251136) (w 0x22dc05385410032 0x1e2445b889b0336 0x66c03a40878032 0x21c00c878905e6)) (q (w 0x9203ac2f31846 0x1d423e87e101da 0xbcc141814d0eb2 0x1e240a8873f0152) (w 0x21c0a387710032 0x13340fa40258132 0xa1c3e086cf03e2 0x85439185a509a6)))))) (q (q (q (q (q (w 0x51c3b880530b52 0x21c105820f02be 0x643c48025042e 0x14b43bd87e080a7) (w 0x15d4419840b012e 0x2a443b86071232 0x201c11881470ee2 0x2043ac858b0b32)) (q (w 0x2640a687c10ffa 0x83c0af81510e7e 0x85c02987b10416 0x21c00c8789004a) (w 0x155c04d82d080eb 0x184429284db0066 0x62c0ab851d0996 0x9c40d481d1098e))) (q (q (w 0x25742ba857704ea 0x24642f886cd0546 0x182c401860310ca 0x9ec43b86070c12) (w 0x8c43ac87710152 0x1654403814d028e 0x2640fe85b10b16 0x1cfc12682150e46)) (q (w 0x82c107815f02a2 0x85c02987b1010e 0x174c00c8789004a 0x1faa019c0750a16) (w 0xa8c3e980818352 0x184204bc231012e 0x9d40e8803d02ca 0x642e982a3053e)))) (q (q (q (w 0x18242f8860710ca 0x162201ec0a910ee 0x5c01e8227154a 0x201c2d185050fea) (w 0xf341a08865012e 0x21dc341868f0c0e 0x12fc26087710152 0x93404c8015028e)) (q (w 0x21ac23085c90a16 0x57c0a8873f00ea 0x1d64079820b041e 0x14c3d885cb091a) (w 0x21c01989810fc2 0x643c48025042e 0x57c24888b6802f 0x1e2400b82d305ae))) (q (q (w 0x15ec40340258032 0x23040758a848067 0x1e7415a81470ee2 0x1ec416c8759002a) (w 0x940a8873f0592 0xbbc00c8789002e 0xbbc00b4025802e 0x3ac5428138807b)) (q (w 0xad43ac87710156 0x5440a3801705b2 0xf42e980190f12 0x1ec12b891680a7) (w 0x15d400881b1035a 0x23c4272850f0af2 0x18fc31e86ab12c6 0xad44ae8585113e))))) (q (q (q (q (w 0x8c40b085250312 0x5d43fa87fd0992 0x22dc5d0856703f2 0x643c4803d004a) (w 0x460298017149e 0x143c02380eb0eb1 0x5c16482d912c6 0x1b8a03ac4c9004a)) (q (w 0x6b41f982570bda 0x1b6414e85790aea 0xad42d880750c7e 0x1f8203ac4c9002e) (w 0xd0422283cd08ba 0x1afc36d850d0af2 0x44073807503e6 0x1ff415a82310992))) (q (q (w 0x1fd40f185250312 0x2e842b381f902ea 0x1e2401e8025116e 0x14c00b8a4f0032) (w 0xee450481f68023 0x3cc3f08aef08b6 0x15ac1bd81e301ce 0x2e842b38011100e)) (q (w 0x1e2401e88b7149e 0x14c3ac80250032 0x19f203ac01705b2 0x16241e684111812) (w 0x2e4c058889f044e 0x170415a81410e7e 0x159c0fc8bab02c2 0xf41698a4f1742)))) (q (q (q (w 0x1f4c012801705ae 0x22dc00888070b4a 0x1d400c878900a6 0x1054182886e810f) (w 0xa841e681b1035a 0x89c43288790b12 0x195c44f86070c12 0x1d404387710176)) (q (w 0x4440385a50fa6 0x5845d581750fea 0x2e842b385c103f2 0x1e2445b8a4f0312) (w 0xb4c16b82b50032 0x14c3fe803d002e 0xb243d88099004a 0xef41244011802e))) (q (q (w 0x22d400a805f0f86 0x1e2400886f5042e 0x22d40a987230032 0x4445a8b910022) (w 0x1e744bd8a210023 0x8e45564017802a 0x6a40e087fd0b4a 0xd041c080a10fea)) (q (w 0x6600883170726 0x194c22a872f1555 0x205415684c3084a 0x85c10a860d1572) (w 0x25c40fb83930006 0x6418b81fb0036 0x4c408f81208033 0x9618b80050006)))))))) (q (q (q (q (q (q (w 0x16cc2c585cf1011 0x258c28685750a4a 0xad437f870111e2 0x8c4264898f0022) (w 0x7942d2879d100e 0x2843fa87fd08a2 0xe4c1a080e70702 0x9400887b1062e)) (q (w 0x5454e40198032 0x1e72012c4d7000a 0x16ac3e9803d94da 0x1dc401287f50b52) (w 0xe0405080e7021a 0x5c32b40258022 0x1dc416287d30f3a 0x2d8c44a80090b52))) (q (q (w 0x5401e401781ce 0x441c080a101ce 0x20ac5b287fc807b 0x584180880709a6) (w 0x11e40fd83930b4e 0x1fd41c080a10086 0xf43e940538022 0x5c02980090032)) (q (w 0xf600885d6802f 0xab411382750c66 0x1e7455c83810142 0x14e0fd8161002a) (w 0x57a03ac96f02bd 0x9455d8a8b12da 0x1d4158402592e2 0x21e4b880759516)))) (q (q (q (w 0x1c8a00bc025002d 0x5c0434025842a 0x50c43087ec802f 0xe5402980b10e7e) (w 0x1f843e9879d0682 0x5ec3ac83930722 0x7ec5b18019003e 0x1dc444a8103022a)) (q (w 0x25c404380e7002e 0x1bb42b840178022 0x4430b88b91092 0x1f2c0308b9a8033) (w 0x18611e880680a7 0x201a04bc597100d 0x1624403409b8b2a 0x3964238806814f))) (q (q (w 0x91a08fc581100d 0x15b41f441218ada 0x50e00884ba825f 0x201a0aac011096d) (w 0xf8c403416587ba 0x5ee008855882f3 0x16f20bec0110aa9 0x4425c41818022)) (q (w 0x6562b6890c8313 0x21b20cbc56d09a5 0x444dc419d8022 0x71e00886c68347) (w 0x185a0f1c56d12ad 0x4437f41e58022 0x7d600886fc83e7 0x1c020fdc0111081))))) (q (q (q (q (w 0x4444441ff8022 0x82e0088896840f 0x287a112c01107ed 0x4437b42398ada) (w 0x90e00882f4847b 0x286a122c0111049 0x15b44be42478ada 0x9362b68b1a8497)) (q (w 0x2c0a12bc0111055 0x44381425d8022 0x9c62b68b1e84bf 0xae213dc56d14c5) (w 0x4446142818022 0xa3600888d2850f 0x249a150c01111f5 0x4424f42a38022))) (q (q (w 0xb1600889588573 0x263a167c0111319 0x15b415342d18022 0x9de0088276854f) (w 0x48a16dc56d18e9 0x4454041238022 0xb9e00889ba85bb 0x26da115c56d0455)) (q (w 0x15b40b842eb8022 0xbc63e6880682e3 0x9fa17ac56d142d 0x15b4245427f8022) (w 0xc360088a508617 0xfaa02cc56d00b1 0x15b44ff430f8ada 0xc6e2b688ee8627)))) (q (q (q (w 0x2332196c56d12c1 0x4459f432f8022 0xce60088b7e8663 0x25ca19fc0111559) (w 0x4414743518022 0xa2e2b6828a851f 0x33a1a9c011166d 0x445b640cf8ada)) (q (w 0xdce008838c86e3 0x10fa015c56d0055 0x44512437b8022 0xb7e16f88068713) (w 0x19fa03cc56d00f1 0x442a1438d8ada 0xece00888228763 0x15221dcc0111461))) (q (q (w 0x203440343c58022 0xf4640a88068793 0x199a1eec0110eed 0x15b42ec43e38022) (w 0xfae240880687d3 0xfc6008856d1069 0x322056c0110159 0x4401c40c98022)) (q (w 0x58e00881628073 0x125a1fbc01108e1 0x15b439443f98022 0xff6299880687f7) (w 0x8ca071c56d01c5 0x15b412942338022 0x3c600880f084a7 0x3fa008c01100e5)))))) (q (q (q (q (q (w 0x97c1f140738ada 0x8c3f740ff8fc2 0x4743f644018fae 0x101600186788807) (w 0x239c126837d0849 0xff40af8b7904ca 0x5fc53e82170a72 0x33400f81e702e6)) (q (w 0xfec46c80fe82e7 0x45407382f30ba2 0x1f7c0fb82a9045a 0x5140b9839f03ce) (w 0x51c53e8115080a 0x196c01187e084cb 0x100409186910d02 0x13c41fec8d901fe))) (q (q (w 0xbbc0f882ad011e 0x39c0b9839f04ca 0x45420281450b5a 0x1f7c0a3814114fa) (w 0xbc17d812e82e7 0xbe0028021084a 0x1ff2097c39f07f9 0x62434887e10c9e)) (q (w 0xe7c07f80a10fda 0x996201875881ff 0xcec017830101fe 0x7e454f820f045a) (w 0x39c3ef840502e6 0x5040a38a7d022a 0x38a017c0cd028a 0x8b44c98267011e)))) (q (q (q (w 0x1a941778217055a 0x16b40a2802f0382 0x56447c402f94fa 0x1e44011879e811f) (w 0x4f4125890281c7 0xbb207fc22d002a 0xbe07f810d005e 0x3fe00181c31539)) (q (w 0x5ce0ff84c90d41 0x70e05087bb0f7a 0xbb60fc82831901 0xcee3d582570f51) (w 0x1e2a1fec1510155 0x100e3d587a918f6 0x8b21dcc2310771 0x1e62126c425049a))) (q (q (w 0x120c11c42cd859a 0x31211cc2fd06aa 0x21e40f9435582a2 0x2812204ca65080b) (w 0x104e4408541043a 0x17340ef844d0b89 0x77e16d85410826 0xa540a887750251)) (q (w 0x5640ae85cd046e 0x9b416b821d0a82 0x82a094c1e103be 0x99412f41df8176) (w 0x1b3423083c483c3 0x49210ec1ff04be 0xbc02d4237842e 0x9b61e9830884cb))))) (q (q (q (q (w 0x9da14acba302bd 0xae4129427787a6 0x38a16bc67b10ba 0x235c0ce42e585ca) (w 0xb343c9430984be 0x10243f042cd8f1a 0x13dc12e44138162 0x10565cb87b884bb)) (q (w 0x14da20ecbc10e31 0x94a184c8d90612 0x94e33d885d02aa 0x34a219c6290fd9) (w 0x29e40fd4435821a 0x10fe4878898887b 0x704221c5091675 0xc640bf820f042e))) (q (q (w 0x83e5b888e316c6 0xb0c1778ba903f1 0x83c004810d01a6 0x1452107c5ab087e) (w 0x4ba222c1c1086a 0x1c8a097c0e7022a 0x2cec05086d104ba 0x7418482d701e2)) (q (w 0x2e4c097813d061e 0x10fc22287d30f3a 0x6a40bf8005002a 0x34c06b40f196c6) (w 0x1114078812f027a 0xbbc0a3813f0282 0x83c0fe8215042e 0x3c600a843f00b6)))) (q (w 0x5fc591843501ad 0x2ae40a0801503f2 0x35e07881f902ea 0x1e22078c943061d) (w 0x12f81ae 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(8,56220806644783688360124438),(9,7261360160768925175141195976376392),(10,183),(11,113812004266154),(12,309519769833269760531089547290),(17,8389353535),(18,11879702544),(19,936841640957542535),(21,9335038907277064642675),(22,1687599),(23,118210050777247),(25,16443531378),(28,20605366681673887102344423472401563686),(29,12175328513094859710491),(30,3539006),(31,71636529590043332133920904),(35,128655343050782),(36,12765664863547799822410),(37,76171182131347187381174413),(38,130302598029450),(39,8671005645374336917638),(41,8486430115494854254631),(42,68725987041360),(44,70730241085226080816947315),(45,16980295867),(48,102816485367922),(57,626470506292957206549032714355),(58,842269348995596442),(59,516155),(60,9334894774494520754291),(64,129207046324267),(66,16174530623),(67,102816082641050),(68,16980435131),(71,9298244509315087335593),(74,132502896582791),(75,134704470073458),(76,54),(77,139104664068210),(78,1523775),(79,8670987648569691291822),(80,639039),(83,1099002567986659442),(85,83566574952471),(86,7674777839166848221226),(87,2877899250978227568646),(92,1053929183887835215),(94,87421510426771),(95,126458199982195),(96,118208171557017),(97,1008919575893114911),(98,963870386419859479),(99,15099879455),(100,409868252181946387),(101,8892344070006086434985),(103,72544293987523164351414387),(104,8302030249097900458191),(105,846779544954421395),(106,963870386419859607),(107,69823362131477731657113715),(108,13577312604388663763017),(111,12766061198457352970266),(112,6369256027706776000641441565368346),(113,1135026965079121974),(114,842271545871089778),(119,4612194978516896825373),(120,4746626129677014678974773643526259),(126,76473561187229983072297136),(127,1058472368484507787),(128,1085496717980688557),(130,129207784136843),(131,1585335794821431325),(142,119853277749277),(143,134705409581170),(144,819754100241612915),(145,12987642854858214735969),(146,1139543212648005808),(148,139104395567159),(149,130304208887976),(150,626468692572326017162544390299),(151,69823362131476081516896302),(152,129207314800838),(156,1288063580369010710),(157,1139534415481421978),(161,193520556769360),(170,193520556802136),(171,222104838832168),(177,37782879731931553494065183),(178,120410819158130),(179,1751930493697449994),(184,1139543211574403187),(185,4243237584543737692202),(187,11142297321521979711530),(188,120410684416114),(189,1657386792527724592),(190,1657386792527921232),(192,1711436585126035516),(193,313095504809186275352397210782344267563143),(194,132505178595344),(196,193520556802128),(200,16174686224),(201,1612345298024603689),(202,1103499570611110003),(203,15436898419),(204,1585329197751697425),(205,12416573609),(206,53332488683582),(207,1843216),(209,29319845722928921377816598),(211,1139543212715114672),(217,17531121683048928624328710),(220,15772016813),(225,70730646877534465519370282),(227,396364600662482975),(228,1855545175393804336),(231,34156102444244244965580829),(235,1135026963065856024),(237,76473450479738993235148974),(239,391847256132935706),(240,8265123215509063073854),(241,1139540462862499955),(242,3383358),(243,12550791341),(249,3440702),(250,3407934),(253,3506238),(255,3473470),(258,8855473062466562695215),(259,32438948806682),(260,1053962173465280683),(261,34086941048854),(262,132503232192687),(269,12618554794363857715222),(270,76471494895121470444929086),(274,940872212995096054234085949512),(277,8670987648570161209459),(278,1761394),(281,106393515609144219029741656),(282,34456525915544701768908806),(283,1139543212648005807),(284,9335110967620351402099),(286,3383355),(287,9298140900131283918875),(288,9335106446426121814188),(289,2332739578539458082276755523690574),(290,53332220182590),(291,6899902032168378056819),(292,8892267506062165672111),(293,6899902034917157068915),(294,8154433776309922652310),(297,71284395073523871926744963256978956343),(299,4243233078742872473638),(303,53332488618046),(305,139102986379445),(306,139100771704991),(307,9298240006267967332527),(308,1139543212648267957),(309,132506923425997),(310,6937391256114866212516770131591240),(312,1139540460714754163),(315,34760196392146838867107869),(316,76171182131347190535807123),(317,76473413581726354863652979),(318,708171223601909578370112487526),(319,539804123670973301113630220310),(320,481918149437308975),(323,436899197003194397),(325,71031291804385585078034547),(326,4243233078743140909098),(327,436899195593678877),(330,128105185665196),(334,1414163272303001642),(335,1414163272303001626),(336,279249568330498086),(337,32989308600346),(339,76473450407667105478910067),(347,11585118260682304167978),(348,106394770212927811797917783),(350,1085481873298604207),(351,1035945575932190859),(352,57495520299320238845096499909224529946),(354,1585380328196546652),(357,1139540460647653546),(358,72543814246064357064032310),(359,1585399024054968412),(360,517946946456313882),(362,1139531116342124698),(365,139104395567219),(366,14020088505352482938909),(367,68312389427989571186147442),(368,1058472370632253579),(369,120409073991837),(370,1135026965079121967),(371,62266542610603328636444694),(372,93693780387187691532574747),(373,50031738740758),(374,93698577108170782976466999),(376,6936818041063652671602),(378,851280397144834163),(379,220457719136328),(389,1139543211977056371),(390,4243165518152533000218),(391,579422134970316159343226077299),(393,6936818046562150465651),(397,6936818044912748806259),(398,1035945026109628550),(405,120410416431258),(406,1103481976277581939),(407,517946396431958042),(408,34760196392146288641253398),(409,103366957998188231465033759),(411,1080977169931173919),(412,3800425643785434152982),(413,579425458482892557694504747046),(415,481939041164967978),(417,856689267197407851383156367386),(419,9298244509318241443992),(423,6774587278111916776881606179225670),(424,3984978655114472964138),(425,66194370657973198062600214),(426,1013427576117641239),(429,936857584748593199),(430,1058466873409265803),(431,995415378242396298),(432,76171181775491893016797263),(434,12175256457150223441930),(435,1630361895557636173),(439,130306356666570),(440,396364600662540310),(441,76170222544830296958304318),(443,111611974221965),(444,9298240006267967348906),(445,76169927396920719559032894),(446,132505983983792),(447,581900130816564151434016440476),(450,896306371617738378730550288463),(452,522480784197009458),(454,8080637785666051260531),(463,1080987069696835665),(466,11585118260681968443421),(467,12618009843415447429145),(468,1747449987371507729),(469,15052930516600733884422),(472,65894057930196371574030398),(473,1080977166776893502),(474,116562259992721),(475,123709286916303),(476,4243233054552609906714),(477,3547423),(479,9335106458522226229425),(481,132506252378321),(482,111230510447942465569562704),(483,9298244509318241820880),(484,102816485163122),(487,9298194954321929101383),(488,102816485294194),(490,579425459774628592790428836040),(494,481918149437284378),(495,11879653422),(497,579423645831947342402778808346),(499,68010158000120707809927366),(500,950359589014364275),(501,581898015011997952938223919218),(504,554663031952743786333545676822),(507,309519165923631669388991914015),(508,544759810254353795049513738282),(509,76473413581726355199197299),(510,123698749366295),(512,1135030266030194751),(513,7261682063565781206096727329161263),(514,2809918),(516,4243161012903638188054),(519,846820506821127387566534443087),(520,1540279456911474710),(521,65890700316498843343970329),(522,8265105228602035347534),(523,13356005721448724906026),(526,8264825971336050040848),(536,3283907800872843280408),(537,138553499271261),(539,990912328974688403),(540,3481903),(541,123159866687640),(542,391858252256100374),(543,963873136809599115),(545,72544183293550672729145510),(547,1558296054712647754),(548,12765664863547799822362),(549,1558296054712582170),(550,1892466),(552,128657693171867),(562,1747449987975569480),(563,1761382),(566,1837537373954220104),(572,1035930730847658123),(573,8634058125027982229639),(578,9298240006267967611082),(586,79172420902959),(588,76473450479738995181469876),(592,1585329197751697487),(593,1035945575932018763),(594,8043600154838469697559),(595,132503769120814),(596,7018337710537631101633530939990094),(599,76473450479738995382894798),(600,132505379922118),(606,138548733550685),(614,76473413460128614833283238),(628,128108608487631),(629,8043708259925788049435),(638,9298212975317508284491),(664,30830486416546749686562822),(668,76171219020333934464827560),(674,34456525938062699905761286),(677,1819518574713471015),(681,59489078611643519304379446552884011050),(685,9298240006267967209642),(689,1085495618804785327),(702,1294399),(711,129206509478033),(718,109412029908202684592807978),(719,1085487920612253835),(731,9298244509318241714379),(732,4612208498113751007292),(733,14020088509750865256508),(746,13893214406),(751,213856219643910),(752,1035945575932575878),(753,216055242899462),(754,218254266155014),(755,213308745809960),(756,222652312666118),(757,224851335921670),(760,3449143),(761,8670956116774760267930),(762,3514655),(763,3547451),(764,1139543212648317098),(774,12081045679),(775,12618090910408166268998),(778,129206173704365),(782,4612172460518827057181),(783,164378196393990),(786,3187027),(787,3547439),(788,138553095626845),(790,8633913992795529773191),(793,3547447),(797,3187019),(803,222654258995218),(804,3187015),(805,13355924648408021327914),(806,218258695880776),(808,76473450488742895968469198),(810,130307833077937),(811,1288077325875011610),(820,3514703),(822,1013431426891784399),(828,8634058129426229575815),(829,3514711),(836,3514715),(842,1058469622188810455),(844,8302021240799134081227),(845,940906974040123966614305194044),(847,563003285842886718),(849,129207314800841),(850,129205167063215),(852,3449191),(853,3481959),(856,963870386016215063),(859,1085491220020134095),(862,132503701938349),(873,1860050425496748082),(875,8043618172539943247899),(880,132505379938511),(882,76171219020333936612597960),(883,127008023109834),(884,76171219020333936612573384),(885,11585118278274758623261),(887,70730646931632093517660294),(892,4612194984014522073136),(893,8855491084563197567006),(912,8855419053355559501905),(914,1134993977180651567),(919,1135036314150199471),(921,8633913996085943459883),(941,1135026963334570077),(954,1008927827197239452),(956,70730646913613845308473515),(959,1085493965846020205),(963,3416427),(967,10552357352165933776987),(973,139100771729578),(977,132506654998697),(979,8043618185727237677083),(985,139102986346675),(986,86446239720617420114878486),(994,8634112156672665083962),(995,8634112154473641828406),(996,91277847448039477437923375),(997,8486322008206566809616),(999,9298240005718076661856),(1000,833265998702641309),(1002,9298122867041077305433),(1013,129207046324394),(1017,139104597278781),(1024,8855473083357954695207),(1029,12322934001327489499206),(1031,13893189713),(1032,13893189833),(1037,8264979067335235330075),(1038,9298140877039728304144),(1039,8486484160886587252763),(1040,9335137998015416565948),(1043,8855473062466563088465),(1044,9335151511563212128460),(1046,1612416773058781282),(1047,118211393175687),(1048,14020088508102268911676),(1049,7181459542),(1051,1932094823784333338),(1053,1053944578527281198),(1054,13893156945),(1055,8855419025868775497821),(1058,1585329197751664657),(1061,1053958323832209555),(1063,1425471),(1065,139104596893867),(1066,29319845718422571830403097),(1068,12416549017),(1069,123708884041782),(1070,3514721),(1071,11812593703),(1077,139103322218696),(1079,17833685210871661313736710),(1081,118208171557011),(1083,1288061931101593622),(1088,139103053766856),(1089,2892119),(1094,139100771729562),(1095,120409073901718),(1097,842269349062525062),(1098,102815008776326),(1101,132503769120943),(1102,112443752373284640605503538),(1112,10551947467966604615705),(1113,9335065932723656458447),(1117,11678122015),(1122,8633787858466026315806),(1128,8486340030308973068315),(1130,132505715417264),(1132,1135030266030686301),(1133,8892371093803075444872),(1137,127007553347719),(1138,123709890977992),(1140,120410483581133),(1141,101717040799896),(1142,972895727079022663),(1144,3449203),(1146,132502963200105),(1147,9298244509318241452204),(1150,8486484158686758821927),(1151,1139544862318485724),(1153,118208171532426),(1156,86867861291024),(1157,102816753819802),(1160,8633918497494601515146),(1163,1918659564040838266886),(1164,3416435),(1165,1892438),(1166,835670),(1167,1630414672786972770),(1169,933974),(1175,806231754809622662),(1177,1053944579131490442),(1178,1053944579131260967),(1179,114363102060679),(1181,9298244482926741102748),(1183,76170591763467142023053466),(1184,990912328639144095),(1186,132505044328583),(1189,13208332681418425950255),(1190,1085497268005109960),(1191,123709622509772),(1193,72543814286610505391489168),(1194,1139531116342493384),(1197,990912328639144083),(1199,1139531116678078603),(1201,3481963),(1202,10551947485560401289245),(1203,12215107647),(1207,12685009069),(1208,11745444009),(1211,1139531116678078666),(1212,96218408771723),(1217,819734300642893855),(1218,819750799357165599),(1219,8634062630277010899082),(1224,4612122917624525439038),(1225,1859799),(1226,8634067138824709456076),(1227,1135039612953682121),(1228,1135037413930541228),(1231,13356005721448725102666),(1232,76171182131347190535807180),(1233,1288079525166702614),(1235,12765709902292852490266),(1237,12081029290),(1246,132506252337354),(1248,11812552750),(1249,113813010128967),(1250,195164521971718),(1251,12616933425),(1253,186368428949510),(1254,130307229155533),(1256,13892198475),(1259,963870386486984843),(1261,11437373169657520209951),(1264,8670983144970466771151),(1265,594278926340751841986398519431),(1266,102816283861146),(1269,16174686254),(1272,9298240006267967471818),(1273,65893947393870761792094364),(1276,1135039612953878697),(1278,139104060407965),(1280,9298244509318241714383),(1282,132506990485680),(1284,130305953980587),(1285,1292580927314640918),(1289,139100771664026),(1290,28110587807869520008265734),(1297,846853145309220564801958363154),(1301,986399381686542483),(1302,1612416766616059942),(1303,130306826453197),(1308,129207314809039),(1310,13893156939),(1311,62569216638713534616322110),(1314,9335137998014544224463),(1318,25995004526041467670028294),(1319,16980091048),(1321,128650578813027),(1322,128107064975561),(1325,127007486197895),(1332,117659959222417),(1336,9664323615),(1337,13825605663),(1338,12617973809),(1341,1085497266461343889),(1342,118208171556999),(1347,102815746990234),(1348,1842004685268148230),(1349,102816485294234),(1350,819734302320672799),(1353,927841588460568607),(1354,132502896590993),(1356,981904030141407378),(1358,1035927981598785670),(1360,120960977551507),(1361,132502896558225),(1365,1053962173465280650),(1368,71032730812578761746538634),(1372,12685107368),(1373,103366643761299),(1375,1139531116342476954),(1378,1040445326731919498),(1379,98416425255046),(1380,70730646787499311108415622),(1383,16174669994),(1384,1058470171944542378),(1387,8855446083207043825808),(1389,12765583798203610259485),(1390,11437499272096421175334),(1392,1008919575893114927),(1393,76171182131347188388020378),(1398,8486511180284925698087),(1407,86871082917935),(1408,113260302041135),(1411,1008919576832639023),(1412,7600896314770914394139),(1413,8855274911783164182555),(1418,123709420912663),(1427,120410617364555),(1428,102816753819818),(1429,995415378779332754),(1431,8892344074404871397580),(1432,1139539913509134509),(1433,126453568815128),(1437,1053969871657287846),(1441,1139543212648366256),(1444,114363102224523),(1445,12215238719),(1446,1035929631335964806),(1449,968361341394960518),(1454,9335151511563211866284),(1456,96768768680071),(1457,127005338452103),(1459,563003285104476189),(1465,96768768532615),(1468,139100771778736),(1469,1085491220020134100),(1470,1139544862318485692),(1472,11437499272096421175318),(1473,1139513522210095258),(1475,8855419042361449373723),(1476,990912328639144093),(1477,13355929156955920621615),(1478,1058470171944542347),(1479,1499222),(1481,123159664853081),(1484,139100570378413),(1485,8486430115490425069607),(1486,8634062628076712738963),(1487,16174710961),(1489,15637799081),(1490,1053962173465305226),(1497,7637861873706243121298),(1498,13208386729564038815782),(1499,129207314800794),(1511,1630433370859986986),(1518,10604380207),(1519,1085495067438088337),(1521,12987070839973862924305),(1522,129205167055017),(1527,11585348008035310067762),(1530,1058466873409659027),(1532,1751932692720738310),(1533,1085496717913841871),(1535,1067482318263410859),(1536,8634058125025498710151),(1537,70730646931628243549544618),(1539,123709756661965),(1541,1067482319001608397),(1543,132503299317935),(1547,1013430876934668495),(1549,1139543212648169648),(1556,132505043869801),(1557,132506722099345),(1563,76170370235846239772459062),(1568,792713258406576209),(1570,11812519982),(1571,76170997614356407949959249),(1573,138548934877277),(1575,927827294809219100),(1583,927827294809350172),(1592,9298240005716868702286),(1597,108203104088588605979025455),(1599,76473450479738993033724076),(1601,1139544862251368629),(1605,6862891436128740794384),(1606,1139543212648358057),(1608,119859249930267),(1609,9298086840441269624910),(1610,9298239962829606887517)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573322 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1042107c52702e5 0x54406a425d880a 0x57409042d7802a 0xc2612389110396) (w 0x21741c080a103f5 0xc02e883a880b 0x10d402d84bc886b 0x1dc439187ed0312)) (q (w 0x4c400d80d5080a 0x7449b839505ae 0x101600a808b01b6 0x15e411882470f61) (w 0x1fd414684c90352 0x7cc478879d0ffa 0x28420283b502ca 0x24dc09883cd0702))) (q (q (w 0x741c984550682 0xa3600a808b01b6 0x14441fc85b30539 0x20243d881af0462) (w 0x7d42fb87870f3a 0x1e2418485c7007a 0x53c1e585630aba 0xcd41c080a10ffa)) (q (w 0x2cec2268195089a 0xd0422a844f051a 0x35449b83930baa 0x74098801b0006) (w 0xb5c00a808b01b6 0x36c16b89e28037 0xf9417e82fb002a 0x2dca06ac08b0036)))) (q (q (q (w 0x20740c4428d842e 0x79402e86910e32 0xa343c48937072a 0x2a6435b83810142) (w 0xf941ff80d511fe 0x22c06d801b1656 0x7423d4189802a 0xe040508a3e851b)) (q (w 0x6243b487670ee6 0x35435b828d11fe 0x5406d801d079a 0xffc17e8b2b1532) (w 0x29a4045801b07ca 0xf9a00dc421002a 0x6a045c3db076e 0x2e4c12e40d5828e))) (q (q (w 0xf3405183810142 0x66206ac7d301aa 0x1c3c3c8874508d2 0x35206dc7930f32) (w 0x6e00d81410842 0x1e4a029c0530541 0xb9439f8413186e 0x626047853881ab)) (q (w 0xfbc03f89cb07b1 0x1a41818339087a 0x28e203fc20b006a 0x302c28d425d948a) (w 0x5b2146c3571342 0x23b42bc416d831a 0xd5c4bb418d89be 0x116c550811a85af))))) (q (q (q (q (w 0xb963d981208237 0x1d60e08be500e9 0x1f4a17dca150821 0x71e1808315038e) (w 0x85c3528ba3068d 0x21404e82650282 0x62406b844c8613 0x226c352802f11d6)) (q (w 0x27413283091572 0x21400a82170282 0x15f2042c0151696 0x62604e884f005e) (w 0x1dc0c4805b0f61 0xe04078898680ef 0x27421f81150142 0x1d40c4857d002a))) (q (q (w 0x213c04e857d022a 0x2c419887e081e3 0x3c407181d70802 0x5140a08147073e) (w 0x6242be87d300ee 0x21400a80a10702 0x10b40d14077889a 0x38c0eb875b0162)) (q (w 0x45421f89868163 0x11d442a87d9079a 0x1e543a887390046 0x2841c08303079e) (w 0x1f4c132813f0282 0x8e03b8015005e 0x2840a18883081d 0x10fc4c383cd1726)))) (q (q (q (w 0x50401180b1022a 0x51c1cf8265027e 0x51404280a10702 0x1dc00a802f0fa6) (w 0x216132872e8047 0x1dc04280230fd9 0x2d2c00a8967028e 0x9a2011c09d002a)) (q (w 0x28240f14077895e 0xdec1ce841c810b 0x7ea04ec02306e6 0x8c01e40a18046) (w 0x2c601181e4807b 0x1262071c0230489 0x8c4c8407780ee 0x152c0b585e881e3))) (q (q (w 0x8c05d89db04ea 0x62626487f88287 0xc320cec0230339 0x20fc0aa41a38046) (w 0x77e01181de83af 0x2ac0f1c0230415 0x19402883ae83cb 0x119432681670cd6)) (q (w 0x8c0f741fb88c6 0x4e6011813883df 0x9ba105c02304e5 0x8c13a42458046) (w 0x9ce011869e84df 0x7d20f9c02303e5 0x8c0ff41f58046 0x95e011825683ff)))))) (q (q (q (q (q (w 0x1be212fc02304bd 0x8c15042758046 0x9fe011827e8543 0x16e2181c0230f69) (w 0x8c19f43098046 0xc560118350861b 0xd4a198c02316cd 0x8c1b843358046)) (q (w 0xcfe011837a8673 0xec21a8c0230711 0x8c1d943538046 0xdce01183e286e3) (w 0x2b21bdc02307e1 0x8c06440ad8046 0x3be01180ee8193 0xfda00cc0230031))) (q (q (w 0x8c00843898046 0xe601180388023 0x7821d7c02307f1 0x8c02941e18046) (w 0x83e011820e80a7 0x10221d8c0230879 0x8c10e43b38046 0x5ce0118172843b)) (q (w 0xb3219dc0230675 0x8c03f42cd8046 0xf4319820a8047 0x1fe3cc87891002) (w 0x2c521dac1350dad 0x5412343b7802a 0x1ce1648072879f 0xb9a06bc02f01ad)))) (q (q (q (w 0xa5c13f42e7826a 0x94e205825284ff 0xd64001840b0bc1 0x9d21ecc5ab171e) (w 0xd641954275872a 0xf960ac818687c7 0x264c1958b8d1591 0xd6400186e708f2)) (q (w 0x25e419543e787b2 0xf9c2f0839309e6 0x195a1f3c3590006 0xec21f7c0bb1416) (w 0x66438743b18176 0x24ea1f8c7990f26 0x1fac170408f811e 0xb861f1804106b2))) (q (q (w 0x1da43a183310ee5 0x1f2c12b871a87ef 0x25541fb805d0e3a 0xe54370822d07b6) (w 0x20441c785e10602 0xc2cf8393137a 0x44c08483d906b2 0xf9c3c482e107c6)) (q (w 0xf8c11682be87f3 0x1994294834a857f 0x1e2c2f58b8b061a 0x1f1c3cb87990e66) (w 0x7d43c380bb016a 0x3844af879e816b 0xf42fb810901ce 0xb841ec83e30232))))) (q (q (q (q (w 0x95a070c3e70f12 0x5a42f584f90756 0xee43d687a90806 0xe944af87fe8697) (w 0xd2c3d587530462 0x2d43e980e10166 0x78c2fb86a90016 0xe0415f803d03e6)) (q (w 0x42407380310882 0xb841fc83e70f12 0x2d61ec83e30232 0x1894182800b1445) (w 0x80c3e985e710de 0x94411781d50cf6 0xf7405082a1045a 0x6bc0b483b9040e))) (q (q (w 0x1db43b587610ede 0xfe405a84410ebe 0x1e241ec803105c2 0x44c08c80e707ce) (w 0x2d6226803187c6 0x1da2070c91903e9 0x25544f087730c3a 0xdbc0708579079a)) (q (w 0x2e3428f84c70a4a 0x1e241dc82310eda 0x204402080e707ce 0xf643af838f072a) (w 0x1d84084874306b2 0x11341f181190226 0x1fcc15140418062 0x6541f787330f16)))) (q (q (q (w 0x1c4aa8881079a 0x204407383e70f12 0x1f4c02083930602 0xf641ac80310dce) (w 0x2d61f18119016a 0x1e2c3cf82bb0545 0x77c3c487330e8a 0x42407383e7016a)) (q (w 0x1b9c3e980410232 0xf641f183590062 0x1042778b8c8083 0xc61ac80310726) (w 0x1060188bf50011 0x192c28681d30365 0x1aac0ff40b5868a 0x19ec05040e1976a))) (q (q (w 0xe601c81728213 0x44e0e683e51265 0xe6c0f181fb0685 0x28434483970732) (w 0x6562f1865c8233 0xd8a0d9c2190f11 0xcd20e9c04308aa 0x24d413741d581ce)) (q (w 0x78a0fdc03d0c66 0x62c0f740f781ee 0x2f943c441ef831e 0x79e0f387888433) (w 0x12a20dbc1b70f11 0x121c3a7422f80be 0x2d0c169829484a3 0xa8e3978788852b))))))) (q (q (q (q (q (q (w 0xbea03ac0750f11 0xc8c007803506d6 0xce40f1819d0cf6 0xecc1bd87d70142) (w 0x9b43248464801f 0x38c33d860f0646 0x1862136c0a1033a 0x1f5a0b7c16f0bd2)) (q (w 0x23d407042bf9036 0x3860d4816102e6 0x1e72170c39503c1 0x8c3e142fb8176) (w 0x271426743058fea 0xce60a687448647 0x6d21a1c0bb1235 0x4b408d41b58c3e))) (q (q (w 0xd5c23e8c1708b6 0x7540f1411b8062 0x7561b987d6825b 0x4ee09d82d50e9d) (w 0x248a128c47d04a1 0xdac0be42d58176 0x4643df417d8a52 0x116a08cc721170e)) (q (w 0x7640924345890a 0x7660ed85f918fe 0xf344148a2f0b8d 0x76e2ba85790b16) (w 0x5ba13fc15304fd 0x534173416f8316 0xc0c0a587168317 0x940fc42e79346)))) (q (q (q (w 0x17c3c4826f02c2 0x8c40f9806b0be2 0x11343e183430f62 0x3d40b7826e804b) (w 0x2620b7c2311702 0x32440f14025804a 0x38a1acc3430697 0x8c43d8436b907a)) (q (w 0x78c0738bb703f6 0x71c1b5436f8062 0xd641b78024838f 0x31c3f6436b8686) (w 0xa22063c36b0f12 0x7bc32382550c6e 0x2e0407a81af0502 0x1f4c3d8842d0462))) (q (q (w 0x39c5db87fd038e 0xf40f185f10c4e 0xd642d4802503e6 0x31c1b587890686) (w 0xd42012c44d0132 0x121c4fe40c78b16 0x1740a5871a838f 0xba407581690ea2)) (q (w 0x1ff404c82310772 0xd0e01281f30be2 0x1fda1acc8fd05d1 0x21bc137436b8712) (w 0x1f240b482030402 0xa221b5c0f906d6 0xadc31b8289885a 0x2014323833503de))))) (q (q (q (q (w 0x541b587e900fe 0x7cc2f887fd035e 0x2ec01e85f70c4e 0x19c32b80f501ce) (w 0x1fe3c480a10bea 0x121c0e38bcf08b5 0x80c100886e83df 0x5a41378b0b0403)) (q (w 0x1fc0f787510f92 0x21dc07380f900ce 0x4d404c80bb0cae 0x8b43e987fd035e) (w 0x2842fa87890686 0xf431381f30be2 0x1fe01281f50f0e 0x802101c6571245))) (q (q (w 0x1f240b482e900ce 0x17c440f80f9170e 0x80c01e862703e6 0x9404c80a10bea) (w 0x1fc3c483430ffa 0x96427d891680ff 0x15e42ba818d00f6 0x7cc47886a9053e)) (q (w 0x1ee051803d0bee 0x15e42ba83f307ad 0x63648e84c90147 0x2ec05b8a890ce2) (w 0x3d407d81f311e2 0x6b40b9429f8462 0x13242ba854b0a56 0x9bc00685e902de)))) (q (q (q (w 0x17c40f4829f1702 0x3d407c81f311e2 0x1fd2006c8030462 0xe84112416f804a) (w 0xd0422d846104be 0x1e1c05886ed0a22 0xc22112c52703ea 0xa6c14c81ad0286)) (q (w 0x3e40f985f1044a 0x2ec19a842b01ea 0x1fb43fe880901ce 0x8b43e9816f1006) (w 0x26403f87fd001a 0xa641b28510801b 0x11b434d825f0942 0x2c437686910cca))) (q (q (w 0x89629381f50f0e 0x2a2405b805705cd 0x8fc29380d9044a 0x3e4006881f170e) (w 0x1b243f687fd01f6 0x26405085f50162 0x19bc0c6400d804a 0x8c419781b10002)) (q (w 0x7cc4788441045a 0x10cc0ce40018fa6 0x7440d8807b084e 0xb44118832f0992) (w 0x1b203dc1e3016e 0x17ec23684a10332 0x8b2036c5e50bd6 0x1ee3f687fd00f6)))))) (q (q (q (q (q (w 0x8b41ca838f0231 0x1f744d380550682 0x448e807b100a 0x78c3e980b3016e) (w 0x1fb43fe800d0cae 0x26405086890bea 0xf140a488ea801b 0x116c1ba88270a8e)) (q (w 0xb6424381c70296 0x4d400a87f111a2 0x39c01280b10d92 0x153c0a1801280ab) (w 0x97c25081ad06da 0xd0423085130a1a 0x2afc22f84590642 0x15e42ba83cd07e6))) (q (q (w 0x2c434882310992 0x7cc47886a90be2 0x5f2009c1f50f0e 0x288c23b836709b2) (w 0x2bc338868d0332 0x2c436486911512 0x7d43c380a10cf6 0x8c07a80f901d6)) (q (w 0x7bc3ac407b81f6 0x17c40b5826f0536 0x39c0fa878703e6 0x364214807a81b3) (w 0x8b43e980bb066a 0x3d407c85b10026 0x2e62009c0e701d6 0x151c0ae81590fa2)))) (q (q (q (w 0x121c0e3845b06ea 0x5402a80131616 0x1f8407381e9026a 0x5243a8401381f6) (w 0x1563ec8739051e 0x59c12c86dd1139 0xcbc26481b10aea 0x7cc47882d10462)) (q (w 0x402a822d03c6 0x1f4c05980b70152 0x16c4009865703c6 0x26405085f5001a) (w 0x1fc3f687fd004a 0x172c1e680c68003 0xebc2da8808801b 0x6a414e837108c2))) (q (q (w 0x156c01e85f70462 0x39c1a283570372 0x1f840008025032e 0xc94036401381f6) (w 0x1e3416680691016 0x1e7c1a2834106ae 0x19a400987990f4e 0x65c11e80a10d22)) (q (w 0x40f48025002a 0x4e07a80f901ce 0x2ec02acbb70609 0x3244012822d0fa6) (w 0x4c07d80e700db 0x4e00a879d0002 0x2a43ac81490e7d 0xb4c10e407b81d6))))) (q (q (q (q (w 0x7e410a860d073e 0x9bc1418161176e 0x7cc2f8807b1702 0x4c401823101ce) (w 0xd5c549407b8002 0x1d14243814b08b6 0x3ac073801500f6 0x129203dc0010026)) (q (w 0x98c5c0815f0526 0x66410e84610506 0xb640a58717075a 0x1ec3c88b87076a) (w 0x1a4407d81b9002a 0x4c0f985f10162 0x1b43ce40138002 0x39c00080150026))) (q (q (w 0x52c061401381f6 0x1d3c073834506ae 0xb64006406d81d6 0x8c403682510276) (w 0x1d3c3c980e7032e 0x1ee2006c01501d6 0x1f4c05d8023176e 0x1e4c15f800d045a)) (q (w 0x401280150026 0x360b780fb01ce 0x2cc01b81d10369 0x26400582d1065e) (w 0x142c0f4800d03c6 0xf2c51c40138002 0xbec3e940378d46 0x5400981e3045a)))) (q (q (q (w 0xb540f1400d801a 0x1ac5cd826e8027 0x1cc40a7871280db 0x2a4035805d00f7) (w 0x400a809f00da 0x340f985f10f12 0x1fe1188025032e 0x1e2400a80fb06b1)) (q (w 0x8c401281f30be2 0xa3c1a682c08187 0x95440187e10392 0x179456e86450cc6) (w 0x6ac0f681eb0bbe 0xcbc05980b700c6 0x30c03581e305a2 0x1e24000850b00fe))) (q (q (w 0x17c405086890162 0x5da03fc00d03e6 0x1efc061c29b0402 0x19c5db806d0f76) (w 0x39c07c82d500d6 0xf431381f30be2 0x31e05085f50406 0x4dc13780670185)) (q (w 0x3e440f8b8711fa 0x7cc2f8801501f6 0x80c012803d0c4e 0x400a807f018e) (w 0x3405085f50f12 0x604c87ed004a 0x4c417f83eb063d 0x52439c400d8d46)))))))) (q (q (q (q (q (q (q (w 0x19c405184c911a2 0x2ec05b80a91512 0x3ec1188025026a 0x217c137407f81ea) (w 0x17c4478807f0147 0x1fe118821703e6 0x81a061c0010ffa 0x30c0fb80c78352)) (q (w 0x30e00082170462 0x6a400f8a3d0619 0xc40fb81f90226 0x1f1c10b87a71526) (w 0x293200fc025002a 0xfb41b48327081a 0xc3412b8bb501c6 0x5841ca86e102e6))) (q (q (w 0x7dc0fc82490352 0x78c02f800b1526 0x1c3c0f986a9003e 0x5406187950f8e) (w 0x410b87fd004a 0x25bc1168778803f 0x58410582831136 0x17c453981f703f2)) (q (w 0xb54012821703e6 0x7e04c8001003e 0x8c403f80c71529 0x2a8c0708a9480ff) (w 0x9400a807f0f2a 0x52c3ac407f842e 0x1fc04c801301d6 0x7e3fe8001003e)))) (q (q (q (w 0x23440b181ef0fed 0x3ec17488fd02d2 0x541dc823101ce 0x7cc2f881af026a) (w 0x1fe01281f50f0e 0x1f4c09686350511 0x8a41058bf9031e 0x1b45cd87c9045a)) (q (w 0x4d400a87bb09d6 0xf431381f30be2 0x1fc09b806700d6 0x149405640c3804a) (w 0x6bc06183c114f6 0x1fc45d82030446 0x2643c480a10bea 0x7e00087fd003e))) (q (q (w 0xbb444d82b517dd 0x17c40008231042e 0x1fe01e85f703e6 0x28e0f985f10145) (w 0x1f4c1828bb70fc1 0x7c03f82d5045a 0x2b607d80e7004a 0x264056807f0025)) (q (w 0x9bc04f88fc8027 0x17c409b878900da 0x8c40cb80fb03e6 0xa0c0c882f280db) (w 0xad402e81ed15ba 0x7cc19782d10be2 0x4c03680010f12 0x1b600a8025003e))))) (q (q (q (q (w 0x23f438b8c2909c1 0x15203fc81f09d6 0xc8c03f87d3004a 0x7cc354806700ba) (w 0x142c0128135002a 0x3d411680e700d6 0xb543c480fb01f2 0x400f801300da)) (q (w 0x603682d503c6 0x262009c0df071d 0x63d887ed0002 0x2dc0598195060d) (w 0x1514105401f8176 0xd40b4806704de 0xd61dd86330272 0x1e2c02ac3fd0001))) (q (q (w 0x534181406d802a 0x1b40f180e7176e 0x1b605085f50002 0x1e8402f81530e21) (w 0x1b6000806d00ff 0x2682006cc070019 0xd5c28d811b139a 0x27c34a80be813f)) (q (w 0x65c0008135002a 0x5443c7409f804a 0x5343c880a10bea 0x54000813500aa) (w 0x27e04f834b013e 0x2b600a81531309 0x8b401281350019 0xd52006c001013e)))) (q (q (q (w 0x2de0008135002a 0xd2a061c1510001 0x27c116800d016e 0x5402a885a801b) (w 0x313a04fc00d0002 0x8c40518215029a 0x3ac19c81e301d6 0x540c581e30f12)) (q (w 0x8c3a440a38002 0x1f4c061814d04fa 0x78c2fa80eb045a 0x422080250142) (w 0x2011c0a3026a 0x3404f802304fe 0x2fec03f400d80da 0x216a04fc00d0002))) (q (q (w 0x8c0a880150156 0x40068bfb013e 0x5415e80ac8047 0x340a880ab077a) (w 0x8c64881e30002 0x28e00a82bc813f 0x792056c001077a 0x8c00081511922)) (q (w 0xaec2358018816f 0x1e443d387450f3e 0x403680b7029a 0x940cb8077002a) (w 0x36006809f0046 0x4006822d076d 0x2dc3c5879105d6 0x2006c023002a)))))) (q (q (q (q (q (w 0x14ac48f4019829a 0x64c18081570726 0x17a411a87c50676 0x93c0a9871100ae) (w 0x3a449981610416 0x1540fd81e300fa 0x1aa401e86330062 0x40fa878703e6)) (q (w 0x543c580250f52 0x1d1c03f800d0f56 0x8e00087ad0032 0x17d402a88770eb1) (w 0x8c00a879d0142 0x1544c140238032 0x400c81530022 0x8e0118789002a))) (q (q (w 0x6400081530021 0x4402a89848023 0x8c056878902a6 0x322a008c001002a) (w 0x4d40f18b0900be 0x8c1fe885a8047 0x400a801102a6 0xc54e40118032)) (q (w 0xe00a8aab0412 0x137a011c05503c5 0x18643e3825702da 0xc2f4822d0602) (w 0x1440058985014a 0x1e5c387872d00ba 0x8c35483b70f2a 0x3401281f303c6)))) (q (q (q (w 0x54c0a883b5002a 0xe00880190002 0x540a980231525 0x641da80030002) (w 0xe3b880018022 0x1fda006c0710f91 0x5a43e5880117c6 0x6656b80408023)) (q (w 0x14a011c433059d 0xbe44a6402583fa 0x2fa020c651132a 0x8e401b405185ae) (w 0xde00a80510b52 0x65c1ab8a5b0031 0xc0a28037051a 0xcbc1a080808033))) (q (q (w 0x1d643f080f315b6 0xde05086891726 0x1ec2028c23303ad 0x28442e8051006e) (w 0xde09f81450282 0x14640486eb0fc1 0xda029c2430e99 0x663f680030032)) (q (w 0xde14389d115b5 0x73202ac47505b9 0x15443e4405790a6 0x26ac3c48b8b18f6) (w 0x15d42c58c8300ae 0x1aa401e86270992 0x7d43c381f311e2 0x119c40182310062))))) (q (q (q (q (w 0x15e00c87b10ffa 0x209c08788e30011 0x15d41e684c908b2 0x1184414858b06a2) (w 0x2e4c071819d072a 0x1ec411880570056 0xc0a281410ffa 0xc400c81f311e2)) (q (w 0x1f8401b87588057 0xde05086890f62 0xae001813f0056 0x200c404852700a9) (w 0x2c437687590f62 0x4fc00c87fd0056 0x2b7200cc7ed0006 0x15e42c884dd050a))) (q (q (w 0x1b7c21283cd06a2 0x10bc1a782f70602 0x1fd41ae873f1206 0xa1c23985a90fc2) (w 0x1ec43ac8b930462 0x19a42d8850b0f86 0x23c401e86330142 0x97c1fa846103e6)) (q (w 0x5041cf80e3084e 0x640018145027e 0x1d6407788088057 0x97c02acc93192a) (w 0x5141cf813f0056 0xae3f680190006 0x1f840ed84c908cd 0x1f0c4018231039e)))) (q (q (q (w 0x5043d887591726 0x7cc47887fd027e 0xac12f846101c6 0x640018145073e) (w 0xe7c09f825f00aa 0x1fb400c8003028a 0xae1168b928033 0x1c8a02ac3311011)) (q (w 0x28442e802b108a 0x6400181450282 0xa5200cc7ed1006 0x15e0ec8237042e) (w 0xbbc60d80fd05c1 0x15c0cb803316fa 0xc09f80190252 0xe5451c80508067))) (q (q (w 0x8c440487590662 0x38a028c03d0bee 0x28442e8155188e 0x1f662582c480db) (w 0x1ec4050885d00a2 0x2e4c036833e80a3 0x5140a08051045a 0xce0198003027e)) (q (w 0x1fe19f809d0829 0x9742e687751041 0x323402b8a4f09ce 0x4c2040c1290a6a) (w 0x9ac49f810f158a 0x1f8204ec3570062 0x1f4c5c9805304ee 0x50428587b10b52))))))) (q (q (q (q (q (q (w 0x1d6c1c0844d09ae 0x4fc0198081013a 0x1b4a029c0190006 0xb143d886910462) (w 0x9a45be84610b16 0x15c0af8a4f098e 0x11340a28129191a 0x14c00180190066)) (q (w 0x4fc0a2805080a7 0xc019844d00a6 0xf34593830c8067 0x20cc0f988f10af2) (w 0x1e240d783b901ce 0x2fc0e6840b159e 0x8c409480150062 0x4fc3fe87b1006e))) (q (q (w 0xde01980190006 0x189c071800d0e45 0x1e243d887f5007a 0x8b43bc8b93159e) (w 0xcc3fe8129006e 0xc0a281410032 0x23c4cb8506801b 0x23d201bc217068e)) (q (w 0x1f2463d817303fa 0x1dfc16e4051835e 0x20243ac808f08ea 0xf431387c903fa) (w 0x1fd43d880b10dda 0x643fe80370f12 0x34001813f0282 0x11c14e400d8066)))) (q (q (q (w 0x61c0cd889b056a 0x5410b81f90c5a 0xf42fb81290002 0xcc00c87b10462) (w 0x14409387508003 0x43c483b90502 0xf4313813f0ffa 0x217416281f30d52)) (q (w 0x643d882310142 0x340198003028a 0xe9c20787308003 0xdc1e68040806f) (w 0xd4c1ca822d0fa6 0x1184000802b01c6 0x28433d885d058a 0x504019800d002a))) (q (q (w 0x64001813f028a 0xae56787888003 0x4050885d00f9 0x340018145027e) (w 0x362338b928003 0x236c0af82a70e99 0x10ec15a812704da 0x16a41dc82810fa6)) (q (w 0x1e8c05180290f12 0x674071839511c6 0x135c3fe8381001a 0x8c401981450252) (w 0x11340a0813f0f62 0xa600c80010006 0x1c1a01bc5a91725 0x1f4c1d38731073a))))) (q (q (q (q (w 0x5c44ca85a9079a 0x118401b835301c6 0x19ec42e8029058a 0x5140a080330142) (w 0x4001844d027e 0x312c0ce40198032 0x400c84d7001a 0x1fb4001813f0282)) (q (w 0xe0a380028003 0x1e2200cc2150f11 0x5fc3c440298382 0xde10987888067) (w 0x1e22020c1e90395 0x5d43c44047837e 0x14e108878880a3 0x60a02bc1f10f11))) (q (q (w 0x25bc3c4408183d2 0x2764b88788811f 0x1e2204fc1e91095 0x92c3c440a3953a) (w 0x2b63068788814b 0x1e2205bcab10f11 0x2e8c3c440c396e6 0x3665b08788818f)) (q (w 0x1e2206fcc0f0f11 0x7a448840e185e2 0x1660f4805881c7 0x1e22074c1e91739) (w 0x2d8c3c44095812a 0x3be266878881d7 0x1e22079c20d0f11 0x11e43c440f59806)))) (q (q (q (w 0x3ee133878881f3 0x1e22039c1e900e5 0x5c3c44087810e 0x3f61248788802f) (w 0x1e22087c1e90481 0x1af43c441139126 0x3fe07f87888233 0x1e22017c02f0f11)) (q (w 0x9943c440d781ae 0x13e02787888237 0x600180010131 0xe32001c1ed04dd) (w 0x6243f8412786ae 0xc0451685b68253 0x4c637084b1071e 0x4d646c825f0fd9))) (q (q (w 0x209cc2970001 0xb943cd404f809e 0x13c002824708a6 0x65c014852301f6) (w 0x8b402d404f8002 0x2740af413b8002 0xa40f383d1013b 0x13e00a804f0002)) (q (w 0xcda03ac0750001 0x3bc3b8839f043a 0xfec5bc801900ae 0x416487ed036e) (w 0x50e1968b5c81df 0x3bc03c879b1576 0x13c077c0010592 0x1fd4107880882ab)))))) (q (q (q (q (q (w 0x1ff440181a902af 0x1ff40ab880282b3 0x1f943e7817282af 0x5e00b800082c3) (w 0x12820b1c2e30001 0x58c3e188031896 0x2c434887ed002e 0x556027815502b2)) (q (w 0x261a0b1c0ad1381 0x2a2c15980a507d2 0x83c3b941678002 0x5b60b087e682d7) (w 0x20b7c23b0001 0xb0c000406180c2 0x5d60de800082e3 0x20bec1c50001))) (q (q (w 0x39400040298052 0x45e08b800081cb 0x2085c10b0001 0x4440004115822a) (w 0x5fe15580008223 0x2081c1030001 0xb1c000410d821a 0x61e15680008307)) (q (w 0x20c4c2b10001 0xacc000418b855e 0x63e0db8000831b 0x2023c0470001) (w 0xa9400041918592 0x6560dd80008327 0x20ccc2a90001 0x242c000419b912a)))) (q (q (q (w 0x27e04f80008357 0x20d6c88f0001 0x2aec00041af92b6 0x6d657180008363) (w 0x20dbc3cf0001 0x284c00040a5814a 0x6ee5bc80008373 0x205bc0b70001)) (q (w 0x2ca400041bd9712 0x7064f98000837f 0x20e2cab90001 0x2e0c00041c79456) (w 0x72e3cd80008393 0x2070c0e10001 0xc4c00040e381c6 0x73e18d8000839b))) (q (q (w 0x20e8c9410001 0x2a1c00041d78596 0x76e4f2800083b3 0x20f2c2190001) (w 0xa2c00040e981d2 0x33e067800083cf 0x20f4c4370001 0x34c00041ef9662)) (q (w 0x7c61bf800081a7 0x20fbc2470001 0xb7c00041018202 0x1e603c800083f3) (w 0x20fdc3c90001 0x2234000420187a2 0x3e607c8000840f 0x207dc0fb0001))))) (q (q (q (q (w 0x16c000420d8546 0x1ce039800080b7 0x2043c0870001 0x43c00042119516) (w 0x44e0898000821f 0x208cc1190001 0x35c000402f805e 0x4be097800081af)) (q (w 0x208dc11b0001 0x4e405a40018112 0xd609c80348113 0x7e2056c0ad01b1) (w 0x2d608980e502f2 0x7ec0af83df01b2 0x1dc209cc047031e 0x8b43e9879d0cae))) (q (q (w 0x2022109c13901ce 0x84a10ac7fd082e 0x13c268803d0776 0x14c06c404f82aa) (w 0x554100816280a7 0x23da027c015009e 0x6440e280c7818e 0x13c0c5811913d6)) (q (w 0xccc3e141558052 0x1f4c3ce87710fea 0x80604a815e82c7 0x98a109c9eb0a71) (w 0x129c06188d5049a 0x24153831113d6 0x2fc0cc8047022e 0x13c08c8201009e)))) (q (q (q (w 0x30e02381170012 0x46406180950425 0x11c08b8009009e 0xbfa061c1550052) (w 0x556370894511d2 0x240aa810902c5 0x7e41e6817902ca 0x30c1168047009e)) (q (w 0x29a084c02909a2 0x5540af8165012e 0x16fc3284095812a 0x26c0af8037034e) (w 0x6cc0298538806f 0xf3405380370572 0x66411687d302c6 0x19ec05886910216))) (q (q (w 0x45c00480950142 0x134406180470212 0xde014804f0232 0xdc3c986570ed1) (w 0x424073803d0776 0xde061822d0fa6 0xdf4212838701f9 0x6bc4c380f3017e)) (q (w 0x2b1c048816f038e 0x5fc023804f0226 0x14e01480370326 0x48204aca530fe9) (w 0x14c002809781be 0x362029c037009e 0x39403080e101e6 0xdc0bf819300a6))))))))) (q (q (q (q (q (q (q (q (w 0x13a01bc04f008e 0xae00a80370056 0xde0c9816f04f5 0x3ba027cc011889) (w 0x3ec0ac405380ea 0x14e029809b832e 0x29e3ca820f0f3d 0x2ba029c053010d)) (q (w 0x14c09d40af8166 0x13c11686ee8167 0xac0fd815f07be 0x14c014818f01f2) (w 0x1a440114053810e 0x14c01580b30162 0xa407740538fda 0x80c3cc409b8136))) (q (q (w 0x30e04d813a8167 0x2ba059c0b30edd 0x78c1a48be30016 0x1e7410a88090fc2) (w 0x6a41c087fd0ee2 0x7fc4b180b10d22 0xeec04d80b30186 0x14c0738029007a)) (q (w 0x1efa005c0170056 0x26e3f887dd0b3a 0x1282057c105016d 0x3bc40187c30c52) (w 0x65c05780b10d22 0x14e01580530016 0x2ce0d88143030d 0x2c4348813b0045)))) (q (q (q (w 0x1fb4029800b0056 0xae06480888017 0x272029cc710385 0x834014853503ae) (w 0x1fd2044c00b0232 0x270429281a902e6 0x64409d87fd034e 0x276005808913d6)) (q (w 0x2de4f580c70425 0x22404e800b0232 0x13f4264802a8017 0x7fc4b187f70ffe) (w 0x54005402b80ca 0x280441683908017 0x2261ca84c900cb 0x2fa04ec1450245))) (q (q (w 0x21a061c00b005e 0x45403a84d10272 0x5a063c00b0186 0xd7c2e740178052) (w 0x47c0af853d0c2a 0x834527818700c2 0x270400b80af03ca 0x30c01480ff00ea)) (q (w 0xdd42e64017818e 0xbc1c783d506c6 0x13c5d283bf174a 0x2022027c02f0dde) (w 0xe5434487e10026 0x40c07381e10142 0x7409e8199009e 0x3d4555802f0dde))))) (q (q (q (q (w 0x2c063801701f2 0x46c00540138fda 0x2c4348809c802f 0x2c0638013002e) (w 0x342005c0150fda 0x2fc00581e90cda 0x1162009c0a30226 0xc5c1c8808b0cda)) (q (w 0x4c05f832b0d32 0xf844c340138016 0x59a00bc0290226 0x2fc052801700ea) (w 0x21422d40178026 0x2b40af404f88fa 0x1dc40a98a7080c3 0x13c0d480530016))) (q (q (w 0xc3c4c3800b07b6 0x4c05281f70052 0x82042c017000a 0xf1c502833d00ae) (w 0xf0c5bd88e51332 0x108420c841f010a 0x261c1ed804f031e 0x7dc0528029061e)) (q (w 0x2c0098017000a 0x21c02380b48027 0x5e009807509a2 0x63c010c1fb00c1) (w 0x4e0438013002e 0x173420381930125 0x305c17e80cf1052 0x21ac20f84230836)))) (q (q (q (w 0x2fc0238ba50412 0x5e009800b00ea 0xef418588b3165d 0x44c18b8208809f) (w 0x1d405f804f002e 0x81a00bc00b0026 0xc740654037806e 0x2b1c0af80f3084a)) (q (w 0x253c103816f0122 0x44c01b830b017e 0x11c0c7800b00ea 0x81c17a8142806f) (w 0x63c0e48200809f 0xdc002804f012e 0x5e0c78075002e 0x1e743b888b10fc1))) (q (q (w 0x1dac0b5876c806f 0x54401b873e809f 0x17d40c180378eb2 0x311202bc18b0142) (w 0x1f6a042c2f3169a 0x22e3ec87e3041e 0x64c0af83df0109 0x63c089805702de)) (q (w 0x86a02bc0130016 0xc5c0a887d3018a 0x19ec02b82090602 0x2c00980750142) (w 0x1d644588a8c8123 0x2140a881830e7e 0x14c05085f502a6 0x200c045804f0122)))))) (q (q (q (q (q (w 0x2c03a81a9002e 0x6453840858026 0x13c0488053010a 0x1d40d480171006) (w 0xac1c2871a810b 0x258c03480b900be 0x2dc042402b83fe 0x17e03a8017031e)) (q (w 0x1840b881ab05e5 0x1a604587dc80c3 0xbd4090825b05e5 0x1860c78060810b) (w 0x6405c802b0135 0x14c0ff896300c2 0x1d43b881a900d2 0x5c048805f016e))) (q (q (w 0x21c0098075031e 0x4c01080568027 0x1bec18a4013831e 0x1db43b987630ece) (w 0x4e0098086802f 0xae3cb80a70f31 0x1e72027c04f0edd 0x39c00581e307fa)) (q (w 0x2a009c7710026 0x2e00a8013028e 0x57c02883df1889 0x2c0c781710027) (w 0xf4c1d840518316 0x14e3e987e10f3a 0x110a028c0510319 0xcc18c88e302b6)))) (q (q (q (w 0xa400581130242 0x4e0b780128067 0x2c0c780510066 0x217401187ec8067) (w 0x53411740238142 0x5c00c87230046 0x6a42d4830f010a 0x2c0008051008e)) (q (w 0xa401980a10d12 0x2c028818f0026 0x4c01080e48027 0x21c0288047031e) (w 0x71406f818a8027 0x2c00089f902be 0x21c014818f0026 0x1dc40ef879c8027))) (q (q (w 0x39c00585a90fa6 0x3ac00440138026 0x2c2d58012802f 0x6606b844c8027) (w 0x86009800b031e 0xbc097808f0311 0x113400580130042 0x6c09e40218016)) (q (w 0x2c0c780168037 0x64009810d0222 0x2e009800b0042 0x4e12f811d0eb1) (w 0x254c0a587ed101e 0x12540bd401780b6 0x200c0a9838f072a 0x71c05886c9002e))))) (q (q (q (q (w 0x310200bc00b0322 0x1340dd80130342 0x54c0a5821f0fda 0x14ec0e380171602) (w 0x4ac0ee80410a32 0x64400582710a4a 0x4e1038121000e 0x1c943f080ed134d)) (q (w 0xe3c1a08377004e 0x1fb446c825f072a 0x28434487590ee2 0x663c787e0802f) (w 0x2842fa8037002d 0xa340ed800902be 0x2c0cb817d02ea 0x4d200bc1210026))) (q (q (w 0x2d240188395006e 0x2842fa818301c6 0x2c09080170316 0x52c00c40178026) (w 0x9e40a780a10bea 0xdb42184021832e 0xca406e89650b1a 0x1f842dd83f10302)) (q (w 0x236409a806d0032 0x1d6442e87710fda 0x2842fa81830e4a 0xdc15a80b10dda) (w 0x6605085f50306 0xd0400882e90895 0x1dc43f683f10fc2 0x1a240998461090a)))) (q (q (q (w 0x7cc2f880a110ba 0x2bb2011c18b044e 0x912008c8fd0022 0xfc400882a1138e) (w 0x21740cb802311b2 0x89c0f985f10142 0x53401b40238316 0x640c580830046)) (q (w 0x2842fa80210096 0x6a40cb817504f2 0x6a4005801702ae 0xd8464940178026) (w 0x1d64583837100aa 0x2c0200cc00b02a6 0x6458040218296 0x2c00980170042))) (q (q (w 0x6e40cb81b48027 0x20c440440178026 0x6605886ed0ffa 0xad404f81af08c2) (w 0x62010c00b1006 0x8415a815311b2 0x6e440181d9039e 0x2f7400981f7002e)) (q (w 0x77413d40138016 0x1c020401784e2 0xb6c5cf8121024a 0x2c0dc82070322) (w 0x69401f40078026 0x2f7c1e08a7b02be 0x1ac3e140198296 0x88400c87228043))))))) (q (q (q (q (q (q (w 0x17400cc02102be 0x4c0cb81010016 0x30ac39140238ee2 0x13dc035805d0f86) (w 0x1aac0b4809509c2 0x1b92013c00b03fe 0x1eec38d89970782 0x2c013806b00ba)) (q (w 0x4c011879d0ee2 0x29d40bb4007800e 0x1fd4009c1ff0872 0x8440d581a902e2) (w 0x1e3ce800b000e 0x57408782611905 0x9e0a7873e8047 0xa82014c327003d))) (q (q (w 0xf045ff402f82d2 0x102c05f403394f6 0xfe599871a806f 0x2472023c05d0152) (w 0x5240624037806e 0x2b441ad81f1062e 0x9bc01682230ac2 0x6c4113800905e6)) (q (w 0x6a428e8187037e 0x65c0038105005e 0x7cc2f8816902e2 0xcc383404b8016) (w 0x1ac02e80a90e62 0x734148820b0ee2 0x12c0fe82f30506 0xdc0b481f30be2)))) (q (q (q (w 0x141a019c1710016 0x1c3c61583c114aa 0x1d7c035878d00ba 0xce0ad800b0066) (w 0x65c01981010031 0x663b8800b00ba 0x4a019c2910e7d 0x5c40ae855b0352)) (q (w 0x65c054803f0066 0x39c00c81e300ba 0x1dc43ce800b000e 0xbcc149873e8027) (w 0x5d40af802f03fa 0xde2019c1cf0352 0xfc0cb80330332 0x1740f180130152))) (q (q (w 0x2c00380e70032 0x269c0a987928027 0x163c3c889f10682 0x1e7c3c6870f051a) (w 0x1ac344805d0026 0x1c07381970142 0x4e3b8800b0032 0x644291814b0381)) (q (w 0x6ec42c873e8033 0x640d4802f03fa 0x1f4c16b803f0e46 0x2a402e819703de) (w 0x1c07381e30176 0x17403d800b0026 0x2c03581e30152 0x2422009c00701ce))))) (q (q (q (q (w 0x4c3b8401980de 0x11c0f140138f3a 0x1ba2017c0e70016 0x4c417e8997030a) (w 0x2c0b481ff0d56 0x95c27c801e8067 0x7e0b4871d18f6 0x4a44a5802909c1)) (q (w 0xde0b481ff0d56 0xcc01b8027003d 0x17403581ff0d56 0x39c03181e30152) (w 0x2c0038013005e 0x31ec0148256804f 0xbc0b480270f7a 0x78c03581ff0d56))) (q (q (w 0x1c073801300c6 0x6f41fb40278016 0x10c22881d306c6 0xe4c2ea8395077a) (w 0x31ec27b8c2b06b6 0x95c18081ff0d56 0xe2a014c1690eda 0x267c1a081eb04ea)) (q (w 0x1c014876f009e 0x1dcc46281ff12c6 0x4c3b682570602 0x2c013876b02d2) (w 0x52c19887428053 0x95c57f83830032 0xa43b1800b02d2 0x1dac009876d0ee6)))) (q (q (q (w 0xe3c0164019804e 0x2140eb84510caa 0x2340bf812105ca 0xe412b402780e6) (w 0x53c0d4873b0053 0xdc011801f039e 0x7fc3558191004e 0x5a403180a90b62)) (q (w 0x17403580a9007e 0x7e00580e703c6 0x9c0c880790165 0x1db40b480290352) (w 0x642d8801f0ed6 0x66009800b000e 0x6440118017039d 0x1c0058017804e))) (q (q (w 0x270c27240078026 0x7b40f5817b0682 0x1e640158527133e 0x7cc35480b10d92) (w 0x1e543e381f50f0e 0x19200fc79f0f2e 0x1e34003801f0782 0x1e5402e806b0e1e)) (q (w 0x1aa400c87c70ebe 0x1e005801303e6 0xf41dd86571235 0x600080068027) (w 0x663b880210015 0x1f8419280f70a61 0x67c3e9800f00a6 0x4dc5db85a9001f)))))) (q (q (q (q (q (w 0xe0426b801301ce 0x6402e806700c6 0x144200fc0070016 0x38c1a082270006) (w 0x18cc00580310656 0x3c0fa8787007a 0x18c1c084d70a4e 0x1743fe80e700ce)) (q (w 0x7c2d48013026e 0x1c00080191012 0x30aa000c8030016 0x17439183c109d2) (w 0x400580070032 0x600a879d0ee2 0x2d4a001c19500b1 0x574020400783ce))) (q (q (w 0x3e07181f70242 0x38a009c0070001 0x79c0044019925e 0x29f4000401f8002) (w 0x1f4c5c980d48043 0xc456380e2804f 0x1400740298016 0x4e00a8012801f)) (q (w 0x514015c07f15c1 0x1f4c02d8001027e 0x40a080130016 0x8c09082068027) (w 0x5140004023802a 0x6a403e816c805b 0x217400081b7027e 0xb400580230142)))) (q (q (q (w 0x92011c5a90026 0x6e404281a9028a 0x54000800b00e6 0x4fc03e87ec804b) (w 0x514050885d0002 0x4c2d48023004a 0x8e00088730002 0x2c0db80030011)) (q (w 0x960a080268007 0x16c00a80010016 0xe00980230006 0xc0a080e9004d) (w 0x2c009802300b6 0xe01080150002 0x1f4c02d813f0055 0x2c0a281410006))) (q (q (w 0x11a412f40038002 0xe7c62f8ae10fc2 0x2c0cb810300ee 0x51400185a9022a) (w 0xb1457040138002 0x2174081801311b2 0xc08a800b0142 0x5a009c001028a)) (q (w 0xb140ea4017802a 0x514009801711b2 0x39c00580a110ba 0x400181150206) (w 0x4c02d80248027 0x40058003022a 0x540034003802a 0x6b2003c00114fa))))) (q (q (q (q (w 0x1145d940138052 0x6e400a8009027a 0xc000819101a6 0x4e53e8012802f) (w 0x1c410285530e3d 0x440b082a104be 0x236406d80450352 0x217409f800903ee)) (q (w 0x1aa401e86270142 0x5400587fd03e6 0x4c0018001028a 0x1c06085a9002e) (w 0x26000800314fa 0x1aa412f808908cd 0x236400487ed03e6 0x5c00987fd027e))) (q (q (w 0xc00380c114fa 0x1e00088730002 0x9c2004c19b0001 0x460c881cb0a32) (w 0x236405088370fc1 0x2040ad81210022 0x50441783910682 0x16a40668317028a)) (q (w 0xc00a800b0012 0x454086810301ce 0x66a004c001000e 0x44408a80090cf2) (w 0x1e0018001000e 0x8ac2f984ef032d 0x16c1ab893f05f2 0x1b412987928013)))) (q (q (q (w 0x34008c8d90142 0x2400a87d309ae 0x1c02d813f0006 0x3c2009c001017a) (w 0xf4c224863b0076 0x10a41d187350752 0x1a2412f87d5085a 0x128c22340178142)) (q (w 0x107400b87d707a6 0xe0405080110d12 0x4c46c850b0fa6 0x16c00f8009017a) (w 0xc0a28015000e 0x1f5a004c001027e 0x28412f86890092 0x23641c983950682))) (q (q (w 0x4f4093801d126e 0x409f8009000a 0x1c3e9805b0006 0x1600a89d68007) (w 0xc00580010032 0xc002800f000e 0x1c00a80010016 0x1cd421681068007)) (q (w 0x1a443eb87e30e9a 0x23640a080b10346 0xc07381150206 0x4003805b0fa6) (w 0xc0a380008007 0x1132001c22d0003 0xd401e40058002 0x26000813a800f)))))))) (q (q (q (w 0x343f282730fb1 0x4b43f2400d8fee 0x1f4c0628b93006a 0x2c01e8001045a) (w 0x1ac2007c015000a 0x3c0068035045a 0x24000800b007a 0x2a004c015000a)) (q (w 0x1c6a003c001000e 0x2ac003805d02a6 0x1dc4002800b0012 0x1fa002c0150f3a) (w 0x1f4c02d813f028a 0x74408a801b000a 0x1fb40ce846111b2 0x4fc001805b1726))) (w 0xe0028147000a 0x113405d80070fe9 0x264000822d0fa6 0x181410ee2))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h55 h59 h60 h61 h80 h95 h96 h123 h124 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u97 := (R (R Z4100 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4162,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1186,(R u98 Z2154 98),Z3445⟩,⟨(R u65 Z437 65),(R Z1388 u95 95),Z2362,Z3733⟩,⟨Z645,Z1746,Z2680,Z3884⟩,⟨(R Z964 u81 81),Z1958,Z2947,Z4028⟩⟩,⟨⟨(R Z139 u71 71),(R u96 Z1226 96),(R u123 Z2212 123),Z3538⟩,⟨(R Z507 u66 66),(R Z1471 u61 61),(R u63 Z2390 63),Z3773⟩,⟨Z670,Z1799,(R Z2751 u125 125),Z3915⟩,⟨(R u82 Z1010 82),Z2025,(R (R Z3017 u114 114) u124 124),Z4053⟩⟩,⟨⟨(R u65 Z237 65),Z1280,Z2276,Z3595⟩,⟨Z545,(R Z1526 u32 32),(R u80 Z2476 80),Z3810⟩,⟨(R u96 (R u80 Z809 80) 96),Z1852,Z2794,Z3939⟩,⟨Z1064,Z2047,Z3221,Z4111⟩⟩,⟨⟨(R u7 Z310 7),(R u82 Z1323 82),Z2329,Z3661⟩,⟨(R Z588 u16 16),(R u63 Z1568 63),(R (R Z2616 u55 55) u59 59),Z3848⟩,⟨Z917,(R Z1901 u97 97),Z2901,Z3965⟩,⟨(R u82 Z1115 82),Z2103,Z3318,(R (R Z4131 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z4167 u60 60) u124 124),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1201,Z2166,Z3463⟩,⟨(R u65 Z446 65),(R (R Z1420 u32 32) u60 60),Z2367,Z3739⟩,⟨Z653,(R Z1769 u33 33),(R (R Z2699 u114 114) u124 124),Z3896⟩,⟨Z970,(R (R Z2005 u111 111) u119 119),(R Z2963 u125 125),(R (R Z4032 u60 60) u124 124)⟩⟩,⟨⟨(R Z188 u66 66),Z1236,Z2224,Z3560⟩,⟨Z518,Z1481,(R u63 Z2398 63),Z3787⟩,⟨(R Z693 u16 16),(R u34 Z1810 34),Z2756,Z3919⟩,⟨Z1023,Z2029,(R u127 (R u123 Z3061 123) 127),Z4059⟩⟩,⟨⟨(R Z295 u66 66),(R Z1286 u81 81),(R Z2299 u61 61),Z3610⟩,⟨Z551,(R u96 Z1530 96),Z2499,Z3826⟩,⟨(R u96 (R u80 Z815 80) 96),Z1872,(R Z2804 u114 114),Z3949⟩,⟨(R Z1071 u81 81),Z2056,(R (R Z3225 u125 125) u128 128),Z4115⟩⟩,⟨⟨(R u7 Z318 7),(R u82 Z1332 82),Z2333,Z3686⟩,⟨Z620,(R u63 Z1573 63),(R u123 Z2628 123),Z3866⟩,⟨Z935,(R u34 Z1911 34),(R (R Z2909 u119 119) u128 128),Z3972⟩,⟨Z1129,(R Z2115 u97 97),Z3325,Z4137⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1214,(R Z2193 u59 59),Z3488⟩,⟨(R u65 Z452 65),(R u96 Z1432 96),Z2375,Z3758⟩,⟨Z658,Z1781,(R (R Z2724 u55 55) u61 61),Z3902⟩,⟨(R u18 Z983 18),(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z2991 u50 50) u60 60),Z4040⟩⟩,⟨⟨Z194,Z1248,(R Z2247 u60 60),Z3578⟩,⟨Z522,(R (R Z1497 u95 95) u125 125),Z2435,Z3799⟩,⟨(R u80 Z713 80),(R u98 Z1829 98),Z2768,Z3928⟩,⟨Z1043,Z2039,Z3177,(R (R Z4063 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z302 7),(R u18 Z1293 18),Z2309,Z3633⟩,⟨Z559,(R u96 Z1538 96),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3831⟩,⟨(R u96 (R u80 Z822 80) 96),Z1880,Z2872,Z3955⟩,⟨(R u18 Z1081 18),Z2074,(R u63 Z3235 63),Z4121⟩⟩,⟨⟨(R u7 Z363 7),(R Z1364 u59 59),Z2343,Z3706⟩,⟨Z627,(R u96 (R u80 Z1649 80) 96),(R u123 Z2635 123),Z3875⟩,⟨Z948,(R u98 Z1932 98),Z2922,(R (R Z3979 u60 60) u124 124)⟩,⟨Z1156,(R u34 Z2122 34),Z3333,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1218,(R u123 Z2199 123),Z3505⟩,⟨Z471,Z1455,Z2380,Z3762⟩,⟨Z664,Z1791,Z2736,Z3909⟩,⟨(R u82 Z1000 82),Z2016,Z3010,Z4046⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1264,Z2258,Z3589⟩,⟨Z530,Z1509,(R Z2459 u16 16),Z3805⟩,⟨(R Z747 u16 16),(R u98 Z1839 98),Z2783,Z3934⟩,⟨Z1053,Z2043,(R Z3199 u61 61),Z4105⟩⟩,⟨⟨(R u7 Z306 7),(R u18 Z1306 18),(R (R Z2325 u111 111) u125 125),Z3641⟩,⟨Z563,(R u96 Z1542 96),Z2597,Z3839⟩,⟨(R u82 Z906 82),Z1893,(R Z2883 u55 55),(R (R Z3959 u60 60) u124 124)⟩,⟨(R u82 Z1103 82),(R Z2089 u33 33),(R u63 Z3266 63),Z4127⟩⟩,⟨⟨(R u1 Z417 1),(R u123 Z1371 123),Z2356,Z3721⟩,⟨Z632,(R u98 Z1735 98),Z2653,Z3880⟩,⟨Z953,(R u98 Z1942 98),(R (R Z2938 u59 59) u61 61),Z4022⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R u34 Z2134 34),Z3341,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4163 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1189,(R u98 Z2157 98),Z3452⟩,⟨(R u65 Z440 65),Z1394,Z2363,Z3735⟩,⟨Z647,Z1763,Z2692,Z3885⟩,⟨(R Z965 u81 81),(R u7 Z1965 7),Z2948,Z4029⟩⟩,⟨⟨Z146,(R u96 Z1228 96),(R u123 Z2216 123),Z3539⟩,⟨Z512,(R Z1473 u61 61),(R u63 Z2392 63),Z3774⟩,⟨Z671,(R u34 Z1800 34),(R (R Z2752 u119 119) u125 125),(R (R Z3916 u60 60) u124 124)⟩,⟨(R u82 Z1011 82),Z2026,(R u127 (R u123 Z3055 123) 127),Z4054⟩⟩,⟨⟨(R u65 Z238 65),(R Z1282 u81 81),Z2283,Z3596⟩,⟨Z546,(R u96 Z1527 96),(R u80 Z2479 80),Z3813⟩,⟨(R u80 Z810 80),Z1854,Z2799,Z3940⟩,⟨Z1065,Z2051,Z3222,(R (R Z4112 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z314 7),(R u82 Z1325 82),Z2330,Z3665⟩,⟨(R Z590 u16 16),(R u63 Z1569 63),(R (R Z2619 u55 55) u59 59),Z3849⟩,⟨Z922,(R Z1903 u97 97),Z2904,Z3969⟩,⟨(R u82 Z1120 82),Z2109,Z3319,Z4132⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u96 Z1210 96),Z2170,Z3464⟩,⟨(R u65 Z447 65),(R u96 Z1421 96),Z2369,Z3741⟩,⟨Z654,Z1777,Z2700,Z3897⟩,⟨(R u18 Z972 18),(R (R Z2006 u71 71) u111 111),Z2965,Z4034⟩⟩,⟨⟨(R Z189 u66 66),Z1242,Z2228,Z3574⟩,⟨Z519,Z1490,(R u63 Z2399 63),Z3789⟩,⟨(R Z694 u16 16),(R u98 Z1826 98),Z2757,Z3922⟩,⟨Z1025,Z2030,(R u127 (R u123 Z3062 123) 127),Z4060⟩⟩,⟨⟨(R Z296 u66 66),(R Z1287 u81 81),(R Z2300 u61 61),Z3613⟩,⟨Z555,Z1533,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3827⟩,⟨(R u96 (R u80 Z817 80) 96),(R Z1874 u33 33),(R Z2805 u114 114),Z3950⟩,⟨(R Z1072 u81 81),Z2063,(R (R Z3226 u125 125) u128 128),Z4118⟩⟩,⟨⟨(R u7 Z320 7),Z1337,Z2339,Z3691⟩,⟨Z621,(R Z1574 u32 32),(R u123 Z2629 123),Z3868⟩,⟨Z937,(R u34 Z1916 34),(R (R Z2910 u119 119) u128 128),Z3975⟩,⟨(R u7 Z1132 7),(R Z2116 u97 97),Z3327,Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1215,(R Z2195 u59 59),Z3491⟩,⟨Z455,(R u96 Z1437 96),Z2377,Z3759⟩,⟨Z659,Z1782,(R (R Z2726 u55 55) u61 61),Z3906⟩,⟨(R u18 Z985 18),(R (R (R Z2010 u71 71) u111 111) u119 119),Z2997,Z4041⟩⟩,⟨⟨(R u1 Z200 1),(R Z1256 u17 17),Z2250,Z3579⟩,⟨Z524,(R (R Z1499 u95 95) u125 125),Z2456,Z3800⟩,⟨Z722,(R u98 Z1836 98),(R Z2779 u50 50),Z3929⟩,⟨(R Z1044 u17 17),Z2040,Z3195,Z4064⟩⟩,⟨⟨(R u7 Z303 7),(R u18 Z1297 18),Z2311,Z3635⟩,⟨Z560,(R u96 Z1539 96),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3833⟩,⟨(R u96 (R u80 Z823 80) 96),Z1881,Z2878,Z3956⟩,⟨(R u18 Z1083 18),Z2076,(R u63 Z3236 63),(R (R Z4122 u60 60) u124 124)⟩⟩,⟨⟨(R u80 Z399 80),(R Z1366 u59 59),Z2344,Z3716⟩,⟨Z628,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u123 Z2640 123),Z3877⟩,⟨Z949,(R u98 Z1936 98),(R (R Z2933 u59 59) u61 61),Z3980⟩,⟨(R (R Z1176 u71 71) u95 95),(R u34 Z2125 34),Z3335,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u96 Z1222 96),(R u123 Z2204 123),Z3517⟩,⟨Z472,Z1464,Z2381,Z3763⟩,⟨Z665,(R Z1794 u97 97),(R (R Z2747 u119 119) u125 125),Z3912⟩,⟨(R u82 Z1007 82),Z2019,(R (R Z3012 u114 114) u124 124),Z4047⟩⟩,⟨⟨(R u1 Z212 1),Z1267,(R Z2272 u124 124),Z3591⟩,⟨Z531,Z1510,(R Z2460 u16 16),Z3806⟩,⟨(R u80 Z751 80),(R u98 Z1840 98),Z2787,Z3935⟩,⟨Z1057,Z2044,(R Z3200 u61 61),Z4108⟩⟩,⟨⟨(R u7 Z307 7),(R u82 Z1316 82),(R (R Z2326 u111 111) u125 125),Z3642⟩,⟨Z564,Z1546,Z2598,Z3841⟩,⟨(R u82 Z907 82),Z1894,(R Z2884 u55 55),Z3960⟩,⟨(R u82 Z1107 82),Z2091,(R u63 Z3267 63),Z4128⟩⟩,⟨⟨(R u1 Z421 1),(R u123 Z1376 123),Z2357,Z3722⟩,⟨Z634,(R u98 Z1736 98),Z2654,Z3881⟩,⟨Z960,(R u98 Z1943 98),(R u123 Z2940 123),Z4023⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R u98 Z2145 98),Z3385,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4164,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1192,(R u98 Z2160 98),Z3458⟩,⟨(R u65 Z441 65),Z1397,Z2364,Z3737⟩,⟨Z648,Z1766,(R (R Z2695 u114 114) u124 124),Z3886⟩,⟨(R Z966 u81 81),(R Z1979 u55 55),(R u123 Z2952 123),Z4030⟩⟩,⟨⟨Z158,Z1231,(R Z2218 u111 111),Z3540⟩,⟨Z513,Z1478,(R u63 Z2394 63),Z3784⟩,⟨Z677,(R u34 Z1801 34),Z2753,Z3917⟩,⟨(R u82 Z1012 82),Z2027,(R u127 (R u123 Z3056 123) 127),Z4055⟩⟩,⟨⟨(R u65 Z239 65),(R Z1283 u81 81),Z2294,Z3598⟩,⟨Z547,(R u96 Z1528 96),(R (R Z2482 u111 111) u128 128),Z3817⟩,⟨(R u96 (R u80 Z811 80) 96),Z1866,(R Z2800 u114 114),Z3944⟩,⟨Z1069,Z2053,Z3223,Z4113⟩⟩,⟨⟨(R u7 Z315 7),(R u82 Z1329 82),Z2331,Z3670⟩,⟨Z615,(R u63 Z1571 63),(R (R Z2620 u55 55) u59 59),Z3854⟩,⟨Z926,(R u34 Z1906 34),(R (R Z2906 u119 119) u128 128),Z3970⟩,⟨(R u82 Z1121 82),(R Z2112 u97 97),Z3321,Z4135⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1212,Z2179,Z3465⟩,⟨(R u65 Z449 65),(R u96 Z1425 96),Z2371,Z3749⟩,⟨Z656,Z1778,(R (R Z2721 u55 55) u61 61),Z3900⟩,⟨(R u18 Z974 18),(R (R Z2007 u71 71) u119 119),Z2971,Z4038⟩⟩,⟨⟨(R Z190 u66 66),Z1245,Z2230,Z3575⟩,⟨Z520,(R (R Z1495 u95 95) u125 125),(R u63 Z2401 63),Z3791⟩,⟨(R u80 Z700 80),(R u98 Z1827 98),Z2762,Z3923⟩,⟨Z1032,Z2031,(R u127 (R u123 Z3063 123) 127),Z4061⟩⟩,⟨⟨(R Z298 u66 66),Z1288,(R Z2302 u61 61),Z3620⟩,⟨Z556,Z1535,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3829⟩,⟨(R u96 (R u80 Z819 80) 96),(R Z1875 u33 33),Z2859,Z3951⟩,⟨(R Z1074 u81 81),Z2064,(R (R Z3227 u125 125) u128 128),Z4119⟩⟩,⟨⟨(R u7 Z323 7),Z1341,Z2341,Z3697⟩,⟨Z622,(R u96 (R u80 Z1644 80) 96),Z2630,Z3873⟩,⟨(R Z938 u17 17),(R u34 Z1917 34),Z2912,Z3976⟩,⟨(R u7 Z1141 7),Z2117,Z3328,(R (R Z4139 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u96 Z1216 96),(R Z2196 u59 59),Z3495⟩,⟨Z459,(R Z1444 u124 124),Z2378,Z3760⟩,⟨Z660,Z1789,Z2732,Z3907⟩,⟨(R u82 Z997 82),Z2011,Z2998,Z4044⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z1260 u17 17),Z2253,Z3581⟩,⟨Z525,Z1500,(R Z2457 u16 16),Z3801⟩,⟨Z724,(R u98 Z1837 98),Z2781,Z3930⟩,⟨(R Z1046 u17 17),Z2041,Z3196,Z4103⟩⟩,⟨⟨(R u7 Z304 7),(R u18 Z1299 18),Z2320,Z3637⟩,⟨Z561,(R u96 Z1540 96),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3835⟩,⟨(R u80 Z825 80),Z1886,(R Z2880 u55 55),Z3957⟩,⟨(R u18 Z1087 18),Z2083,(R u63 Z3246 63),Z4123⟩⟩,⟨⟨(R Z402 u71 71),(R Z1367 u59 59),Z2345,Z3718⟩,⟨Z630,(R u34 Z1719 34),(R Z2643 u119 119),Z3878⟩,⟨Z950,(R u98 Z1937 98),(R (R Z2934 u59 59) u61 61),Z4017⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2128 34),Z3337,(R (R Z4156 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u96 Z1223 96),(R u123 Z2206 123),Z3521⟩,⟨Z489,(R Z1469 u61 61),(R u63 Z2385 63),Z3764⟩,⟨Z666,(R Z1795 u97 97),(R (R Z2748 u119 119) u125 125),Z3913⟩,⟨(R u82 Z1008 82),Z2020,(R (R Z3013 u114 114) u124 124),(R (R Z4048 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z213 1),Z1268,(R Z2273 u124 124),Z3593⟩,⟨Z539,Z1519,(R Z2461 u16 16),Z3808⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u98 Z1841 98),Z2788,Z3936⟩,⟨Z1058,Z2045,(R Z3201 u61 61),Z4109⟩⟩,⟨⟨(R u7 Z308 7),(R u82 Z1319 82),(R Z2327 u125 125),Z3644⟩,⟨Z565,Z1551,Z2610,Z3842⟩,⟨(R u82 Z910 82),Z1898,Z2897,Z3963⟩,⟨(R u82 Z1109 82),Z2096,(R u63 Z3272 63),Z4129⟩⟩,⟨⟨(R u1 Z423 1),(R u123 Z1383 123),Z2358,Z3724⟩,⟨Z639,(R u98 Z1739 98),(R (R Z2673 u50 50) u60 60),Z3882⟩,⟨Z961,(R u98 Z1948 98),(R u123 Z2941 123),Z4024⟩,⟨Z1182,(R u98 Z2148 98),Z3436,(R (R Z4160 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4165 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1198,(R u98 Z2163 98),Z3462⟩,⟨(R u65 Z443 65),Z1402,Z2365,Z3738⟩,⟨Z650,(R Z1768 u33 33),(R (R Z2697 u114 114) u124 124),Z3895⟩,⟨(R Z967 u81 81),Z1985,(R u123 Z2953 123),Z4031⟩⟩,⟨⟨Z173,Z1235,Z2223,Z3543⟩,⟨Z516,Z1479,(R u63 Z2396 63),Z3786⟩,⟨Z681,(R u34 Z1802 34),Z2755,Z3918⟩,⟨Z1021,Z2028,(R u127 (R u123 Z3057 123) 127),Z4056⟩⟩,⟨⟨(R Z244 u71 71),(R Z1285 u81 81),(R Z2297 u61 61),Z3606⟩,⟨Z550,(R u96 Z1529 96),Z2488,Z3823⟩,⟨(R u96 (R u80 Z813 80) 96),Z1867,(R Z2802 u114 114),Z3945⟩,⟨(R Z1070 u81 81),Z2054,(R (R Z3224 u125 125) u128 128),Z4114⟩⟩,⟨⟨(R u7 Z317 7),(R u82 Z1331 82),Z2332,Z3680⟩,⟨Z618,(R u63 Z1572 63),(R u123 Z2622 123),Z3861⟩,⟨Z934,(R u34 Z1910 34),(R (R Z2907 u119 119) u128 128),Z3971⟩,⟨Z1126,(R Z2114 u97 97),Z3323,Z4136⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u96 Z1213 96),(R Z2191 u59 59),Z3467⟩,⟨(R u65 Z450 65),(R u96 Z1426 96),Z2374,Z3756⟩,⟨Z657,Z1779,(R (R Z2722 u55 55) u61 61),Z3901⟩,⟨(R u18 Z981 18),(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R Z2989 u50 50) u60 60),Z4039⟩⟩,⟨⟨(R Z193 u66 66),Z1247,Z2241,Z3577⟩,⟨Z521,(R (R Z1496 u95 95) u125 125),(R u63 Z2402 63),Z3792⟩,⟨(R u80 Z701 80),(R u98 Z1828 98),Z2767,Z3924⟩,⟨Z1038,Z2034,(R (R u123 Z3068 123) u124 124),Z4062⟩⟩,⟨⟨(R Z299 u66 66),(R u18 Z1290 18),Z2307,Z3632⟩,⟨Z557,Z1536,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3830⟩,⟨(R u96 (R u80 Z820 80) 96),(R Z1877 u33 33),Z2871,Z3952⟩,⟨(R Z1075 u81 81),Z2070,(R Z3228 u125 125),Z4120⟩⟩,⟨⟨Z353,(R Z1363 u59 59),Z2342,Z3703⟩,⟨Z625,(R u96 (R u80 Z1646 80) 96),(R u123 Z2634 123),Z3874⟩,⟨(R Z940 u17 17),(R u34 Z1922 34),Z2920,Z3977⟩,⟨(R Z1151 u55 55),(R u34 Z2119 34),Z3331,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u96 Z1217 96),Z2198,Z3496⟩,⟨Z460,Z1447,Z2379,Z3761⟩,⟨Z663,Z1790,Z2733,Z3908⟩,⟨(R u82 Z998 82),Z2013,Z3001,Z4045⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1262,Z2254,Z3586⟩,⟨Z529,Z1507,(R Z2458 u16 16),Z3803⟩,⟨(R u7 Z735 7),(R u98 Z1838 98),Z2782,Z3931⟩,⟨Z1051,Z2042,(R Z3198 u61 61),Z4104⟩⟩,⟨⟨(R u7 Z305 7),(R u18 Z1303 18),(R (R Z2323 u111 111) u125 125),Z3639⟩,⟨Z562,(R u96 Z1541 96),Z2594,Z3837⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1892,(R Z2882 u55 55),Z3958⟩,⟨(R u18 Z1089 18),(R Z2086 u33 33),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4124⟩⟩,⟨⟨Z406,Z1370,Z2354,Z3719⟩,⟨Z631,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2647,Z3879⟩,⟨Z951,(R u98 Z1938 98),(R (R Z2935 u59 59) u61 61),Z4018⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R u34 Z2131 34),Z3339,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u96 Z1225 96),(R u123 Z2210 123),Z3524⟩,⟨(R Z506 u66 66),(R Z1470 u61 61),(R u63 Z2388 63),Z3765⟩,⟨Z669,(R Z1796 u97 97),(R (R Z2750 u119 119) u125 125),Z3914⟩,⟨(R u82 Z1009 82),Z2021,(R (R Z3015 u114 114) u124 124),Z4049⟩⟩,⟨⟨(R u65 Z227 65),Z1274,(R Z2274 u124 124),Z3594⟩,⟨Z544,Z1520,(R u80 Z2474 80),Z3809⟩,⟨(R u96 (R u80 Z806 80) 96),Z1850,Z2793,(R (R Z3938 u60 60) u124 124)⟩,⟨Z1063,Z2046,Z3220,Z4110⟩⟩,⟨⟨(R u7 Z309 7),(R u82 Z1322 82),(R (R Z2328 u111 111) u125 125),Z3651⟩,⟨(R Z586 u16 16),(R u63 Z1566 63),(R (R Z2615 u55 55) u59 59),Z3847⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1900 u97 97),Z2898,Z3964⟩,⟨(R u82 Z1113 82),Z2097,Z3317,Z4130⟩⟩,⟨⟨(R u1 Z424 1),(R u123 Z1387 123),Z2361,Z3726⟩,⟨Z643,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2679,Z3883⟩,⟨Z962,(R u98 Z1950 98),(R u123 Z2942 123),Z4025⟩,⟨Z1185,(R u98 Z2151 98),Z3439,Z4161⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
