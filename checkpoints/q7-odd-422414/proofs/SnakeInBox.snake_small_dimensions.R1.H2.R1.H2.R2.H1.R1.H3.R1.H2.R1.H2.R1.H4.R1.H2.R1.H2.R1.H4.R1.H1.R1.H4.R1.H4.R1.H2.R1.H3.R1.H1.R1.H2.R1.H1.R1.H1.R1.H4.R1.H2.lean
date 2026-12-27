import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 12685090997) (lf 139103053717661) (lf 3342697)) (node (lf 48932092846101) (lf 516151) (lf 136904835915977) (lf 10201374744)) (node (lf 352291) (lf 7315529805) (lf 66528305946681) (lf 123157785346106)) (node (lf 15906218155) (lf 14564368533) (lf 3244331) (lf 16644964472))) (node (node (lf 1269903) (lf 1515577) (lf 12986944728738600517664) (lf 3277173)) (node (lf 120409073885339) (lf 1679561) (lf 129758144512170) (lf 10469810204)) (node (lf 30239724199943) (lf 12322848423038629232654) (lf 1711436585663037532) (lf 16241279043)) (node (lf 96768768688294) (lf 66526963769417) (lf 3440955) (lf 96768768688294))) (node (node (lf 13892722831) (lf 833265998702641304) (lf 133056343867619) (lf 3383707)) (node (lf 8117288054694580748428) (lf 5973352521) (lf 16175145169) (lf 16241279011)) (node (lf 12416524455) (lf 123709085573321) (lf 2040033) (lf 128657491050586)) (node (lf 132503030833297) (lf 12765570287955625001034) (lf 3342661) (lf 132503030833297))) (node (node (lf 3422740499) (lf 4094124085) (lf 1612345298024710182) (lf 9664503824)) (node (lf 2214830097) (lf 58829979639883) (lf 133605831098546) (lf 138550143057966)) (node (lf 129205167038635) (lf 133605361361107) (lf 3490065) (lf 15705350250)) (node (lf 133602945179827) (lf 68725987057749) (lf 3244381) (lf 133602945179827)))) (node (node (node (lf 4764852231) (lf 1499191) (lf 9298167940976811344028) (lf 3457387)) (node (lf 7969714099905612644488) (lf 4228309039) (lf 9150666052578913616040) (lf 16107372568)) (node (lf 10773348927599370633250) (lf 14027432139) (lf 1693419988130136120) (lf 128655343566906)) (node (lf 15906218125) (lf 14564352199) (lf 3506479) (lf 138555109113976))) (node (node (lf 1663131) (lf 8120639543) (lf 15101305041) (lf 3375481)) (node (lf 14698373275) (lf 1876181) (lf 129207784521898) (lf 16107405340)) (node (lf 100617059377319) (lf 114363102478478) (lf 16980549853) (lf 123159127523406)) (node (lf 1450033) (lf 12691900403601361141784) (lf 3375425) (lf 1450033))) (node (node (lf 1695887) (lf 33539064422427) (lf 860261) (lf 3506559)) (node (lf 10805797015) (lf 14027399367) (lf 1990771) (lf 102266258800686)) (node (lf 12416524425) (lf 123709085573265) (lf 3187075) (lf 138553095848026)) (node (lf 1080961228892078224) (lf 121510733439179) (lf 3457359) (lf 1080961228892078224))) (node (node (lf 15944596496403) (lf 68723570860085) (lf 127558852821158) (lf 133050571571216)) (node (lf 6509830169) (lf 129207314784459) (lf 68727597867093) (lf 119858981978166)) (node (lf 15772115115) (lf 7852433491) (lf 3375389) (lf 16242221170)) (node (lf 133053122248883) (lf 123709890978005) (lf 3440993) (lf 133053122248883)))) (node (node (node (lf 110511187435657) (lf 11437260579666835849238) (lf 6510338139) (lf 3309933)) (node (lf 50031738724379) (lf 1441185969646010400) (lf 59930564976683) (lf 10469269532)) (node (lf 1482925) (lf 15906513101) (lf 136905641238745) (lf 138550948364346)) (node (lf 26941189316623) (lf 14497235142) (lf 3277107) (lf 26941189316623))) (node (node (lf 13758603405) (lf 3825541145) (lf 1013430876934635680) (lf 3539321)) (node (lf 85837127663781805736280076) (lf 12027736542807803314182) (lf 13429720636300764741676) (lf 11677319203)) (node (lf 126455515512999) (lf 53331750412365) (lf 16980353213) (lf 16107814990)) (node (lf 3288702993) (lf 15101272265) (lf 3506497) (lf 3288702993))) (node (node (lf 44533509398541) (lf 11584834533905444192282) (lf 1908965) (lf 9663963152)) (node (lf 87971266216078) (lf 14564335817) (lf 1666395641519685682) (lf 123156980039726)) (node (lf 58827026571307) (lf 8855378520966094717072) (lf 3293443) (lf 128657893703776)) (node (lf 63225878454323) (lf 120960977551514) (lf 3277139) (lf 63225878454323))) (node (node (lf 116560313417877) (lf 8389107741) (lf 1908841) (lf 10200834072)) (node (lf 15100813469) (lf 15772278987) (lf 136905641320661) (lf 128655075131446)) (node (lf 3020251149) (lf 7852499029) (lf 3178789) (lf 16913309820)) (node (lf 7852171315) (lf 139103053766869) (lf 3162467) (lf 7852171315)))) (node (node (node (lf 1171597) (lf 101167352135846) (lf 53332555800657) (lf 3359091)) (node (lf 12550643867) (lf 614467) (lf 1630361895557480490) (lf 10469531676)) (node (lf 1368103) (lf 44535523139655) (lf 2072701) (lf 1876035)) (node (lf 11142112670088899641358) (lf 1777753) (lf 3473719) (lf 11142112670088899641358))) (node (node (lf 43433863553039) (lf 136901614297269) (lf 106994141352965631956762658) (lf 3391869)) (node (lf 121506840682637) (lf 126457663258823) (lf 132507057873069) (lf 15033172003)) (node (lf 3825606697) (lf 53331750363153) (lf 2072825) (lf 123159932829786)) (node (lf 132503030849709) (lf 14564270233) (lf 3195205) (lf 132503030849709))) (node (node (lf 7674566190327676371080) (lf 103366643826842) (lf 57731273482311) (lf 9664225296)) (node (lf 10335993998) (lf 1663051) (lf 133605898215603) (lf 128654538260526)) (node (lf 10994736874783114616866) (lf 12470404363979179180050) (lf 3514795) (lf 138553498501216)) (node (lf 63225610002451) (lf 53332555817037) (lf 3440987) (lf 63225610002451))) (node (node (lf 1253527) (lf 139100906021037) (lf 13282196222757233557544) (lf 10201096216)) (node (lf 88521223381137) (lf 5436448843) (lf 9298262528114529304756) (lf 138550679928886)) (node (lf 7315365933) (lf 16443416787) (lf 3309861) (lf 16108044394)) (node (lf 12416622771) (lf 139103053766813) (lf 3424615) (lf 12416622771))))) (node (node (node (node (lf 2617319431) (lf 16443187381) (lf 139103053652125) (lf 3359083)) (node (lf 101715631349911) (lf 516143) (lf 136904835915945) (lf 15369175064)) (node (lf 417827) (lf 5436448781) (lf 66527500640313) (lf 12483076154)) (node (lf 12685025453) (lf 16443482325) (lf 3359023) (lf 16913399932))) (node (node (lf 1400975) (lf 3825655861) (lf 12986944728738600452128) (lf 3309941)) (node (lf 1532059) (lf 1745097) (lf 1062978719843958954) (lf 15369207836)) (node (lf 56628540203047) (lf 114912858300615) (lf 1711436585663037500) (lf 16643981379)) (node (lf 96768768688270) (lf 53332287234073) (lf 3473723) (lf 96768768688270))) (node (node (lf 11745239183) (lf 1116994424494424216) (lf 133056612303075) (lf 3408255)) (node (lf 8117414157133615939732) (lf 7047094345) (lf 132506789224625) (lf 16643981347)) (node (lf 11342766217) (lf 132505178595529) (lf 1974497) (lf 16107913306)) (node (lf 132503030800529) (lf 12765570287955625000986) (lf 3211591) (lf 132503030800529))) (node (node (lf 3422773267) (lf 4094124077) (lf 128108608643271) (lf 126453501706256)) (node (lf 6509830173) (lf 12175328519691929477186) (lf 2007157) (lf 102266795671606)) (node (lf 12550791339) (lf 16309248211) (lf 3277077) (lf 1966181)) (node (lf 133603213615283) (lf 68725987057741) (lf 3318163) (lf 133603213615283)))) (node (node (node (lf 2617434119) (lf 31339772796967) (lf 9298167940976811278492) (lf 3539307)) (node (lf 7969822190145161576596) (lf 4094107697) (lf 1925227) (lf 133051108442136)) (node (lf 1417385) (lf 14832738507) (lf 1693419987324829752) (lf 16107651130)) (node (lf 1433647) (lf 14564352151) (lf 3522863) (lf 1433647))) (node (node (lf 1663147) (lf 66524279136281) (lf 15101304993) (lf 3408249)) (node (lf 1286173) (lf 125358554317000) (lf 1941613) (lf 133051376877596)) (node (lf 127005875314855) (lf 114363102445710) (lf 16980549821) (lf 15369617486)) (node (lf 3288719405) (lf 15101272277) (lf 3408193) (lf 3288719405))) (node (node (lf 13892968591) (lf 11584834534455804051498) (lf 893029) (lf 3539327)) (node (lf 10805797007) (lf 14564270279) (lf 64329148424243) (lf 11677491246)) (node (lf 8560118009301034123400) (lf 132505178595473) (lf 3219847) (lf 15033213024)) (node (lf 1466419) (lf 121510733439131) (lf 3490127) (lf 1466419))) (node (node (lf 29139004497941) (lf 68723570860061) (lf 1044962122311188646) (lf 136349106503696)) (node (lf 6509830161) (lf 14698520779) (lf 112434528969722038816768052) (lf 123157516910646)) (node (lf 1417261) (lf 6241853525) (lf 3391773) (lf 16643981413)) (node (lf 133053390684339) (lf 123709890977997) (lf 3490145) (lf 133053390684339)))) (node (node (node (lf 109961364504713) (lf 11437260579116744491030) (lf 6510338127) (lf 3342701)) (node (lf 1270046982634954770) (lf 1441185969645944864) (lf 1630362445917470794) (lf 95667980976156)) (node (lf 1876141) (lf 15906611405) (lf 136905641107641) (lf 13825065027)) (node (lf 25841409253391) (lf 14497235094) (lf 3359031) (lf 25841409253391))) (node (node (lf 918828892453732493) (lf 8120639529) (lf 1859683) (lf 3187075)) (node (lf 121506840682651) (lf 13893181639) (lf 13429788191944442740780) (lf 12214255651)) (node (lf 126456052383911) (lf 53331750412361) (lf 139104664395965) (lf 133054732320846)) (node (lf 3288670225) (lf 16711950553) (lf 3522881) (lf 3288670225))) (node (node (lf 82209907429036952849072140) (lf 103916399648923) (lf 1941733) (lf 95667175669776)) (node (lf 10738679958) (lf 15638077641) (lf 1666395090623021106) (lf 11677769774)) (node (lf 58827831877675) (lf 8855446076609772716176) (lf 3350935) (lf 16107962464)) (node (lf 63225475784723) (lf 120410617757850) (lf 3211609) (lf 63225475784723))) (node (node (lf 1237015) (lf 103916399665309) (lf 66527500755017) (lf 95667712540696)) (node (lf 10805780625) (lf 15772377291) (lf 136905641320629) (lf 16107618358)) (node (lf 4094042157) (lf 7852433429) (lf 3195173) (lf 16108011622)) (node (lf 3825639445) (lf 121510733455517) (lf 3309923) (lf 3825639445)))) (node (node (node (lf 1269901) (lf 101167352135830) (lf 53332555735073) (lf 3391859)) (node (lf 14698127515) (lf 680003) (lf 130307900334283) (lf 113260167282716)) (node (lf 30239724216359) (lf 12322848423588720623686) (lf 68727329366077) (lf 15435874371)) (node (lf 11142112669538808283150) (lf 66526963769429) (lf 3522871) (lf 11142112669538808283150))) (node (node (lf 43433863536647) (lf 101717107875993) (lf 106994141370980030466244642) (lf 3416479)) (node (lf 121508719763613) (lf 1646665) (lf 9298240007367613317292) (lf 1876003)) (node (lf 7046832169) (lf 123709085573325) (lf 2072817) (lf 14630559834)) (node (lf 97318524493969) (lf 16711884953) (lf 3227973) (lf 97318524493969))) (node (node (lf 7674638247921714299016) (lf 103366643761306) (lf 1612345848116297798) (lf 113259361976336)) (node (lf 1318945) (lf 50033081294923) (lf 134156727894226) (lf 16107552814)) (node (lf 102816082665643) (lf 12470512450370236071954) (lf 3547567) (lf 15435874405)) (node (lf 92487031301390908245950482) (lf 68725987057755) (lf 3473755) (lf 92487031301390908245950482))) (node (node (lf 12282175639) (lf 139100906021021) (lf 136905372803303) (lf 113259898847256)) (node (lf 123705863905425) (lf 6241755211) (lf 9298276040562678857908) (lf 12482797626)) (node (lf 7315234829) (lf 14295916693) (lf 3326245) (lf 136355146301546)) (node (lf 12685058227) (lf 123709890928797) (lf 3457383) (lf 12685058227))))) (node (node (node (node (lf 1543626759) (lf 12685058197) (lf 9298167940976811344076) (lf 3391851)) (node (lf 119307817394325) (lf 4228341815) (lf 128108608430249) (lf 126454038577176)) (node (lf 811043) (lf 7315628109) (lf 1693419988130267224) (lf 15369453626)) (node (lf 15906250925) (lf 14832803989) (lf 3408175) (lf 136355683172466))) (node (node (lf 1663119) (lf 3825655849) (lf 12986944728738332016672) (lf 3342709)) (node (lf 1794203) (lf 1745101) (lf 129758144315562) (lf 126454307012636)) (node (lf 56628003266567) (lf 114912858267791) (lf 1711436585662906428) (lf 16912449603)) (node (lf 96768768655502) (lf 66526963769369) (lf 3506491) (lf 96768768655502))) (node (node (lf 13892722831) (lf 1531963) (lf 1876069) (lf 3441023)) (node (lf 8117414157133615939724) (lf 7047159881) (lf 16174948529) (lf 16912449571)) (node (lf 15637749927) (lf 114912858284177) (lf 138555110064352) (lf 133055537627226)) (node (lf 1080961229026328720) (lf 12765570287955624935450) (lf 3244363) (lf 1080961229026328720))) (node (node (lf 5570256915) (lf 4094124061) (lf 127008828350631) (lf 128652524994576)) (node (lf 2214797329) (lf 129206509478091) (lf 68727597867123) (lf 12214362166)) (node (lf 129205167055019) (lf 133055538430163) (lf 3162395) (lf 1966309)) (node (lf 133603213631667) (lf 68725987057693) (lf 3375457) (lf 133603213631667)))) (node (node (node (lf 4764917767) (lf 11437260579666835947558) (lf 9298154428528259072156) (lf 3178861)) (node (lf 7969822186296669536392) (lf 4094107681) (lf 59930565173323) (lf 136349643374616)) (node (lf 1482921) (lf 15906480331) (lf 16712114393) (lf 133053390143546)) (node (lf 26941189349415) (lf 14564253847) (lf 3211569) (lf 26941189349415))) (node (node (lf 909820593553129612) (lf 3825639449) (lf 15101272225) (lf 3424633)) (node (lf 33537319477275) (lf 1630279) (lf 68726792478797) (lf 136349911810076)) (node (lf 127005875364007) (lf 113813011087502) (lf 16980484317) (lf 126457662455886)) (node (lf 3288719401) (lf 16711885013) (lf 3440961) (lf 3288719401))) (node (node (lf 13892968591) (lf 11584834534455804051482) (lf 958565) (lf 83572547584016)) (node (lf 10805764239) (lf 15638012103) (lf 1666395641519816786) (lf 113261375242286)) (node (lf 1400875) (lf 123709085556881) (lf 3227907) (lf 15369764960)) (node (lf 32439284441139) (lf 120960977617098) (lf 3539279) (lf 32439284441139))) (node (node (lf 10182981059645284720658) (lf 8389107765) (lf 127558852591782) (lf 138548129792016)) (node (lf 10805813401) (lf 129207314800843) (lf 112434676557187076642734132) (lf 12214640694)) (node (lf 3288703019) (lf 7852466261) (lf 3490077) (lf 16644874360)) (node (lf 3825639475) (lf 139103322218715) (lf 3514795) (lf 3825639475)))) (node (node (node (lf 109962438246537) (lf 101717107957927) (lf 6376087631) (lf 3285391)) (node (lf 1270064574820999186) (lf 1441185969377509408) (lf 1630362445917470762) (lf 100066027552796)) (node (lf 1876149) (lf 14832738445) (lf 16711884985) (lf 14630469699)) (node (lf 11142112670088899674150) (lf 14497136790) (lf 3408183) (lf 11142112670088899674150))) (node (node (lf 1171471) (lf 8120639513) (lf 63229100089443) (lf 3219847)) (node (lf 121508719730843) (lf 15503794375) (lf 139104396091627) (lf 12482723875)) (node (lf 3288670247) (lf 53331750412305) (lf 778303) (lf 136353267253326)) (node (lf 11215841098488869093392) (lf 15101272217) (lf 3547567) (lf 11215841098488869093392))) (node (node (lf 82209907429036952849072136) (lf 846779546229620890) (lf 2007269) (lf 100065222246416)) (node (lf 10738679950) (lf 15638143177) (lf 134706483716307) (lf 15369355310)) (node (lf 58827831894059) (lf 1728595) (lf 3449251) (lf 133055940280416)) (node (lf 32439284424723) (lf 1810525) (lf 3359067) (lf 32439284424723))) (node (node (lf 30238247673875) (lf 139100906021045) (lf 66527500754985) (lf 100065759117336)) (node (lf 15100813465) (lf 1053962173398221003) (lf 139104664576213) (lf 133053121708086)) (node (lf 3288702989) (lf 14564368595) (lf 3227941) (lf 136354877866086)) (node (lf 7852204085) (lf 139103053766861) (lf 3342691) (lf 7852204085)))) (node (node (node (lf 1400973) (lf 101167352037526) (lf 53332287299617) (lf 3424627)) (node (lf 12550643867) (lf 811075) (lf 129207851638955) (lf 119857237147676)) (node (lf 56628003282983) (lf 12322848423588720623630) (lf 68727329235005) (lf 15704342595)) (node (lf 97318524477583) (lf 53332287332377) (lf 3359035) (lf 97318524477583))) (node (node (lf 1187983) (lf 136901614297257) (lf 133606435250403) (lf 3441021)) (node (lf 121508719730837) (lf 5436416071) (lf 16175177937) (lf 15435874339)) (node (lf 7046897705) (lf 132505178595533) (lf 2072801) (lf 15369715802)) (node (lf 132503030849705) (lf 9150593986187708924056) (lf 3260741) (lf 132503030849705))) (node (node (lf 5570207763) (lf 102816283967642) (lf 1612345848116297766) (lf 119856431841296)) (node (lf 2214830105) (lf 58829174317131) (lf 134156727894194) (lf 133052584837166)) (node (lf 11745468587) (lf 14698586323) (lf 3383707) (lf 15436914790)) (node (lf 92487031319405306755432466) (lf 53332555816989) (lf 3490139) (lf 92487031319405306755432466))) (node (node (lf 1499287) (lf 1135011022027194524) (lf 132506789404873) (lf 119856968712216)) (node (lf 1008894837687255184) (lf 7315497035) (lf 2039929) (lf 113262180548666)) (node (lf 11879686315) (lf 14832836821) (lf 3162407) (lf 138554169589866)) (node (lf 12148170901) (lf 123709890863261) (lf 3211625) (lf 12148170901))))) (node (node (node (node (lf 2617368583) (lf 16443220149) (lf 8265136760400524181660) (lf 3441003)) (node (lf 119309428072601) (lf 4228341807) (lf 8855486620552901755048) (lf 128653061865496)) (node (lf 434221) (lf 7315496973) (lf 1693419988130267192) (lf 126456320278586)) (node (lf 15906349229) (lf 16443416725) (lf 3457327) (lf 138554706460786))) (node (node (lf 1400987) (lf 3825655833) (lf 15101305049) (lf 3252619)) (node (lf 14698373275) (lf 1876173) (lf 1062978719843958954) (lf 128653330300956)) (node (lf 88859811084653856798556166) (lf 114363102478534) (lf 1711436585126035516) (lf 119860592590926)) (node (lf 96218677297294) (lf 66526426767385) (lf 3522875) (lf 96218677297294))) (node (node (lf 1433743) (lf 33539064487979) (lf 827491) (lf 3473791)) (node (lf 8117414155484147122316) (lf 5973286921) (lf 1085497268139327664) (lf 100067235512366)) (node (lf 12416589993) (lf 132506252353743) (lf 3162371) (lf 136354072559706)) (node (lf 1080961229026295952) (lf 12765570287405265141786) (lf 3359055) (lf 1080961229026295952))) (node (node (lf 5570453523) (lf 8389107771) (lf 127558852821190) (lf 16107307024)) (node (lf 53328528744465) (lf 13893214411) (lf 66528306159669) (lf 113261912113206)) (node (lf 15772016811) (lf 1744981) (lf 3244315) (lf 16241279077)) (node (lf 102266796671155) (lf 105181121517887267174711324) (lf 3408225) (lf 102266796671155)))) (node (node (node (lf 9740205152083657170950) (lf 11437260579666835947542) (lf 9298167940976408625308) (lf 3244397)) (node (lf 1269787) (lf 1441185969646010416) (lf 59930565173291) (lf 138548666662936)) (node (lf 1876137) (lf 14832771277) (lf 16712114361) (lf 136351925076026)) (node (lf 26941189349391) (lf 14161600663) (lf 3162419) (lf 26941189349391))) (node (node (lf 13758505101) (lf 8120639541) (lf 15101206689) (lf 3449251)) (node (lf 85837127663781805736280084) (lf 56630151012359) (lf 68726792478765) (lf 138548935098396)) (node (lf 100067236446375) (lf 1712209) (lf 16980484285) (lf 128656685744206)) (node (lf 3288719377) (lf 14564368537) (lf 3473729) (lf 3288719377))) (node (node (lf 44532435656719) (lf 11584834534455803985946) (lf 1876195) (lf 85771570872336)) (node (lf 87971266216078) (lf 13490512009) (lf 1666395641519816754) (lf 119858445107246)) (node (lf 32438747504683) (lf 123709085524113) (lf 3285391) (lf 126458870415456)) (node (lf 63225610018867) (lf 120960977617050) (lf 3162451) (lf 63225610018867))) (node (node (lf 116560313385109) (lf 8389107757) (lf 127008761233574) (lf 85772107743256)) (node (lf 10805813393) (lf 14698537163) (lf 139104933028083) (lf 15369420854)) (node (lf 4094009387) (lf 5973385237) (lf 3522845) (lf 16912449637)) (node (lf 4094074931) (lf 123709890977949) (lf 3539297) (lf 4094074931)))) (node (node (node (lf 109962438312073) (lf 100617327796375) (lf 1843297) (lf 3482023)) (node (lf 1286299) (lf 581699) (lf 1630362445917274154) (lf 102265050841116)) (node (lf 125356406571176) (lf 1695823) (lf 1121530463204868280) (lf 15033172035)) (node (lf 11142112670088899674126) (lf 14094483606) (lf 3424567) (lf 11142112670088899674126))) (node (node (lf 43431850270727) (lf 101717107974297) (lf 106993846205060452603936802) (lf 3375485)) (node (lf 103914654638221) (lf 15503843527) (lf 132507057873101) (lf 14630469667)) (node (lf 7046766631) (lf 53331750395921) (lf 25636356158) (lf 138552290541646)) (node (lf 97318524526737) (lf 16711885001) (lf 3178821) (lf 97318524526737))) (node (node (lf 114910844690577) (lf 103366643826858) (lf 1892455) (lf 102264245534736)) (node (lf 10738647182) (lf 8560262142083443769480) (lf 134706483716275) (lf 126455514972206)) (node (lf 10994520702001000833058) (lf 63227623530515) (lf 3482023) (lf 136354475212896)) (node (lf 63225878470707) (lf 53332555817045) (lf 3391835) (lf 63225878470707))) (node (node (lf 12282175639) (lf 103916399599773) (lf 13282128667113555558440) (lf 102264782405656)) (node (lf 15100813457) (lf 1679437) (lf 134706483601589) (lf 136351656640566)) (node (lf 7315267629) (lf 14832804051) (lf 3260709) (lf 138553901154406)) (node (lf 7852236853) (lf 121510733389981) (lf 3408231) (lf 7852236853)))) (node (node (node (lf 1663117) (lf 100617260679318) (lf 12986944728738600517712) (lf 3539315)) (node (lf 14698127515) (lf 11953940565911115726914) (lf 129758144512202) (lf 123155772080156)) (node (lf 56628540153895) (lf 12322848423588720590862) (lf 68726792364093) (lf 1966147)) (node (lf 792729753094504590) (lf 66526426865689) (lf 3391803) (lf 792729753094504590))) (node (node (lf 11745239183) (lf 136901614182553) (lf 128658297356515) (lf 3359103)) (node (lf 6936696433977169445004) (lf 7047028807) (lf 16175177905) (lf 1966115)) (node (lf 11879653543) (lf 114912858316945) (lf 2040049) (lf 126458467762266)) (node (lf 132503030849681) (lf 1794139) (lf 3293509) (lf 132503030849681))) (node (node (lf 1812127763) (lf 1548349) (lf 1612345848116068390) (lf 123154966773776)) (node (lf 53328528777241) (lf 58829979623499) (lf 134156727763122) (lf 136351119769646)) (node (lf 12550774955) (lf 16309199059) (lf 3293449) (lf 15704342629)) (node (lf 102816619602099) (lf 68725718605853) (lf 3539291) (lf 102816619602099))) (node (node (lf 1253401) (lf 516155) (lf 132506789404841) (lf 123155503644696)) (node (lf 319523) (lf 6241787981) (lf 66528306077785) (lf 119859250413626)) (node (lf 12684992683) (lf 16443449557) (lf 3162411) (lf 16242311282)) (node (lf 16443154611) (lf 139103322218653) (lf 3309929) (lf 16443154611))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaaa3c5c3630721 0xb24194478d85a2 0xe94342478f865a 0x1e4632085a88d0b) (w 0x1e043a983a50d11 0x1e5601183288f27 0x1d3a2d9c55b0b65 0x18b2342c7750d0a)) (q (w 0x1e662d687978c5e 0x160a3cdc3b90555 0xa04363479d8c82 0x18bc2f4479f8506) (w 0x1e8e21287a18c5a 0x192429b47a58a12 0x14da3d3c5590c93 0x18a43d4c55d0c7e))) (q (q (w 0x1eb632086288f57 0x18fa3d7c6410bc9 0x1ec629b85e50c82 0x19042ce47b3884a) (w 0x16fc2f185788f6b 0x1ee614f87b78212 0x17ea3d5c7ab0a11 0x1ef623087bb8aae)) (q (w 0x160a3dfc1410435 0x1eb42c945838f22 0x1f0617683cc8f5b 0x12223e1c2210435) (w 0xd8c1e647c5828a 0x1e36184878c8f8f 0x9419547c98656 0xcfc1a282aa8f97)))) (q (q (q (w 0xd162f68560867f 0x1aa22b0c1230329 0x1aa23e6c74307ba 0xa0437147cf84ca) (w 0x1f2419647d184fe 0x1dcc09586f28f93 0x1f560aa81968fa7 0x1f5e141827f0d91)) (q (w 0x35a3ecc2b70e7d 0x18cc2c747db81ee 0x76e08481db0ae2 0x8322c7c07d01b1) (w 0x99c14747dd8452 0x80e10184fa8fbf 0x1f8616482d10729 0xae43f1c33d0555))) (q (q (w 0x7e40f347e58592 0x155c2c381988fcf 0x1fae09684688fd3 0x179a3f6c53b0eb1) (w 0xea23f7c6390c76 0x34a1d4c54b0ba6 0x1e406b454b80f2 0x1fc607a854a8ba7)) (q (w 0x1b823f9c0470d8d 0x157431b47f5808e 0x1fe613f82928fef 0x16c43fdc5ed0bd5) (w 0x17223ffc4230ffb 0x17b42e545c98c2e 0x165a2c4c5890b97 0x18ec2d545978aaa))))) (q (q (q (q (w 0x19042ea48018c72 0x1692402c5e51007 0x18ec2cf45598ab2 0x15662ac85dc900f) (w 0xa4a404c0ed0a95 0x18542bb480b8ffe 0x1b603681090ac6 0x14da2b1c2b7064d)) (q (w 0xebc3cd46458c8a 0x1b3c02687268f37 0x203e0248726901b 0x16ba408c5570b0d) (w 0x12439445af8fd2 0x204e19d82aa8fd3 0x20563a684110e79 0x205e3ac84110e91))) (q (q (w 0x142240cc6410b25 0x20642d447998f32 0x191a40ec2111037 0x161e29b85870c2e) (w 0x156c2c5481f8332 0x2086096821e8b17 0x18e21fac3f50555 0x167412648238c76)) (q (w 0x1fe42cec5a90aba 0x1bac1148756904b 0x20a602680d8904f 0x28c415c04901a9) (w 0x20be02681a2905b 0x15dc0ee854f0b21 0x153e2db829e83bb 0x15ea2c8c771022d)))) (q (q (q (w 0x1eda2a9c1090aa6 0xf422bdc29f03e6 0x11c06a47b785de 0x20ce22a84dc9063) (w 0xe3c1964835889e 0x95a41cc3d3106f 0x108a41dc259004e 0x8c12e483d8f62)) (q (w 0x21063fe8292907f 0x362421c1630da1 0x211e0518845808e 0x1282424c1650949) (w 0x16bc149484b887a 0x171e32085c6909b 0x18ec2eb484f8bca 0xa7c1d485b88baf))) (q (q (w 0xe1405e80708753 0x9419340bd840a 0x4b40d348518656 0x99c13286ae90a7) (w 0xa4c3c8863e90ab 0x10d43a847918a6e 0x1c60fe807090af 0x2166227845509b5)) (q (w 0x12c42dc1630345 0x1d641ef873890bb 0x61c252485f8d3e 0xc4425d486182fe) (w 0xa941a9486388a6 0x139428448658546 0x180e320860290cf 0x21a61358155049d)))))) (q (q (q (q (q (w 0xa52435c1af0529 0x16be29a81af0b5e 0x186230ec62f0c39 0x3b406946418c82) (w 0x187e2ad861e90db 0x11409185af0cb9 0x104c2088727101a 0x2ec13e480d806a)) (q (w 0x2006400829090df 0x21ce13888718a4a 0xaaa2d7c1230b5d 0x1fdc30c487586ba) (w 0x142a3fbc5250c33 0x155431e48778c52 0x9622aac62d0a4a 0x18aa43cc1f90402))) (q (q (w 0x1674148487b9046 0x1ca420a87388b3b 0x15c4319854690fb 0x54443fc1090002) (w 0x220e23885069103 0x186a442c3a50a11 0x5540cd461b8c76 0x65c2c18292910f)) (q (w 0x15242a380008b07 0x152640385f68a8f 0x142a2fbc4e509a1 0x16123d6c2110f5a) (w 0x103a2c2c59f0c76 0x8a4346488986ee 0x55436f488b844e 0x8a4363488d8e1e)))) (q (q (q (w 0x1d542098732911f 0x1bac20986e69123 0x1d5c20987349127 0x1cdc2098758912b) (w 0x226605383ce912f 0x21f420884130e4d 0x226e091821090fb 0x94244ec3430555)) (q (w 0x66a44fc53503ae 0x156c2d348a18246 0x169e176849e8ab7 0x1182442c22b1109) (w 0x113c22048a38246 0x22963da86368883 0x155c2cc48a7849a 0x75c12e87008aaf))) (q (q (w 0xa425448a98396 0x229c29248ab804e 0x22b625584a0914f 0x8c457c0250951) (w 0x22ce11482949163 0x167629a82650b39 0xfc41fa48b583ae 0xfd605283d287e3)) (q (w 0x83a450c5351141 0x182245bc2911036 0x60c0d146098c2e 0x4fc0d1461782fe) (w 0x155e2ab85fa9173 0x15262308549113d 0x18122fdc1d70499 0x10d424c46058c76))))) (q (q (q (q (w 0x22ee2ad824a913f 0x1c0245ec0491125 0x203a45fc6fd0826 0x21f418b87e90822) (w 0x1bfc2088700901f 0x1d3c208873e9183 0x1d3c209872c9187 0x231611488948e5b)) (q (w 0x16dc2e7c6330b9d 0x231e27287368b6f 0x1b6c464c1af0ccd 0xacc1d582aa9197) (w 0xf4a466c3970726 0x18bc2fc48cf86c6 0x1efe3df81308bf3 0xf42468c2b70659))) (q (q (w 0x8419448d387d6 0x235e1f582aa91ab 0xaaa46cc3eb0799 0x13419448db86fa) (w 0x166c30f84d291bb 0xc9a30fc213086a 0xc2c1e748df8566 0x238e08881c891c3)) (q (w 0x23961d583b10555 0x90a473c1cb043d 0xfa446b48e98216 0x23ae21580d291af) (w 0x7160e3810b0389 0x9720e3c049106d 0x10ac06a48378396 0x9ac3fb84d091db)))) (q (q (q (w 0x9447647f783ae 0x352477c0a507a6 0xa419448f1885e 0x69a47ac8ed11e7) (w 0xd0440948f782ce 0x23e6026832c9027 0x87a47dc1410261 0x18dc29348fd8f7e)) (q (w 0x75443f455d8aba 0x81c27d48ff839a 0xf406a49018a66 0x19ec20a867c9207) (w 0x241e0f2821e920b 0x352484c1e504b9 0x10fa485c03d01ee 0x104c3a8443f889e))) (q (q (w 0x104c368472f8e5e 0x2104210490d8d9a 0x1024152840a9083 0x102e02480d68813) (w 0x45a487c363079d 0x87c10081610282 0x79412c825d0436 0x244e1b183929223)) (q (w 0xf3c48ac38309b5 0x994412491786c2 0x83c40d8294904b 0x7760ee81089233) (w 0x246e0d481a31195 0xdcc183817b0f71 0x1494293822f0466 0x18dc14880af0162))))))) (q (q (q (q (q (q (w 0xf4a0bdc5a90ad2 0x794270430791c2 0x2386232844086e7 0x108248ec4e50f55) (w 0x175c32147b18f62 0xf6c48fc5370782 0xb2423649218822 0xa41e6492385a6)) (q (w 0xa42493c3cf124b 0x1e64148492984e2 0xf042ae85d48f33 0x52416780168abb) (w 0x10841468508802f 0x7fc10382568bab 0x1d6429c87569257 0x24be15b8396925b))) (q (q (w 0x69a498c3db0789 0x14f413e48b99172 0x235601488d49267 0x20161e188050841) (w 0x35a00ac1490029 0x79426e414981e6 0x24de04d80d4926b 0x13c408b84b90911)) (q (w 0x3cc067493989ee 0x213c18d40cf807a 0x97c12d493b884a 0x24fe1ee87b0927b) (w 0x37c4a0c0970d25 0x250e0b4890881bf 0x2516095847f08d1 0x10824a3c3330849)))) (q (q (q (w 0x12d436d4949874a 0x252e3d883db0dc2 0x1ec24a6c6430a6d 0x9ec349494f87ca) (w 0x25461ed83dd0dc2 0x190a4a9c3db0f61 0x190e29b86390c76 0x1b6a2e0c5c1053d)) (q (w 0x150c36d4955897a 0xe4a4acc6d112af 0x1e9c2ee495b80fa 0x1244aa83288f4f) (w 0x257e03d867292bb 0x43428b853f090d 0x19ca4b0c1e70fce 0x2596442896380f2))) (q (q (w 0x3622c9c7af0b25 0x191c29b49678092 0x258e1d289628c8f 0x252a4b4c2670d91) (w 0x19cc20a879f01d2 0x23941d786d100fa 0x1b541cb83910732 0x36c069494b854a)) (q (w 0x18fc3d7841e92d7 0x9442ad864a8c7f 0xae44a542518a6e 0x1ebe367895d0d9a) (w 0x1eba452c8a50a4d 0xbc415c47af87ea 0x136c1bf894b8722 0x24a23d7c7af0936))))) (q (q (q (q (w 0x166a4aec5ef0b66 0x83c325859b8b6a 0x3a43d8496d8a6e 0x25c6135824c92df) (w 0x11a409589650d8d 0x1b6c25c811708fe 0x148431c863b0c56 0x18ae25586d507b6)) (q (w 0x24e42348217025d 0x150c25d4639887a 0x18ac36886390216 0x138c36a82a50726) (w 0x1b7c270837f09ee 0x136c27a86e109e2 0x13de36787af087a 0xe0c27b8925122d))) (q (q (w 0x13de3d7843d09b6 0x18ae19480230951 0x194a31cc2b90721 0x12dc36d47af808a) (w 0x13de36a84f70556 0x86248bc3990725 0xd7c15549258262 0x2b406186929273)) (q (w 0x2b606d825f011e 0x1b5436d84b71271 0xae41ca40c389ee 0x11a24b2c07d09ef) (w 0xa7a4b9c4830256 0x1f1423745bb8b76 0x18ec4a647c588ce 0x25d6127859f8b3e)))) (q (q (q (w 0x86a4bbc0eb0ca5 0xba446c45138a26 0x25e6013830691b3 0x12922dfc5bf053d) (w 0x7fc27d47958f2a 0x1b6a4bdc4db09c2 0x3ac3d7497d8a7e 0x1e5619e87948f5f)) (q (w 0x1b5415580c305ca 0x18fc29b497f8db6 0x38c4a0854a8c7f 0x28c488494181b6) (w 0x1ec43cf87d700ee 0x18e41cc83bd1282 0xf6c4bf86d10daa 0x150c4be86d10822))) (q (q (w 0x14ec37049118db6 0x244636d891112ff 0x213e18e884f0845 0xba406189790949) (w 0x244436786d50556 0x16de2db829e9223 0x12940b4807d12c1 0x1b541d683931296)) (q (w 0x25e610786c692c3 0x25822eec5ed0bb9 0x244427884df0186 0x258605483d289e3) (w 0x260648683ab0c71 0x260e3eb81e50f3d 0x127a4aec95d0841 0x261e25089858056)))))) (q (q (q (q (q (w 0x108449880ad0a49 0xf6c2f485d90c7a 0x167e2cf824c815b 0x92a2ecc07d0f3d) (w 0x17b42d2898304ce 0x19cc1d2841f0bd6 0x1b24194832f00f2 0x12940a681690046)) (q (w 0x30c31c83931296 0x255c36884f10dbe 0x254a2f5c4df0396 0x1e6c339898301d2) (w 0x1b5426f85eb0732 0x1b441ed8911054a 0x8d44af45eb92ae 0x1ebc194463d911e))) (q (q (w 0x107c21082d9065e 0x18b431785e9015a 0xe4c4b1863d0a12 0xdfc1c383830c72) (w 0x1b441ed85eb09c6 0x13c436f891112ae 0xe1e29d86da815b 0x2b605684f18dc2)) (q (w 0x18e41be82f30799 0x17a648880ad0d9e 0x17a41fac2ed07e9 0xca2056c0ad0d9e) (w 0x1294013802311e2 0x17a64c083ab1296 0x1b4420883f50d9d 0x30c05689810bd2)))) (q (q (q (w 0xadc1c840ad9222 0x212c21e898487eb 0x2b606180ad0bd3 0xc7a2f5c02101ad) (w 0x115427c462d855a 0x80e22a820289f3 0x121a27dc45509f5 0x1144244448788a2)) (q (w 0x12ee22984ba8913 0x562317c3831201 0x112423b41598202 0xac614b82b088ef) (w 0x11e2171c29905c5 0x113427644798892 0x13ae22684ea89db 0x12c2259c44b0965))) (q (q (w 0xa6c1ac44b18896 0xd6e14d835a86b3 0x49a0abc10102ad 0x41421c412781fe) (w 0x10de08284368873 0x23da21dc1050875 0x104449847af808e 0x1f7e13f87de91e3)) (q (w 0x76a3eec2810fb9 0x12447a41db8206 0x2206080888091eb 0x254a47bc4131275) (w 0x104440249018822 0x15462a88000900b 0x422000c54d0001 0x15cc084454d8ae2))))) (q (q (q (q (w 0x15ce2ba81088ae3 0x4222bac5770211 0x16e414f41098af2 0xa7e2de829e8aef) (w 0x15aa29bc64b0a6d 0x17b42b6456b8c76 0x15be2da856e8adb 0x15922bcc6330be1)) (q (w 0x18cc2be45658c66 0x15fe319857e8afb 0x15da2b8c6350ae1 0x189c00045778c6a) (w 0x15ce31385728003 0x15d22dac6270b75 0x185414f45758c2a 0x157e2f1855e853f))) (q (q (w 0x16fa2a8c5e30aa1 0xa7421c45b98bc6 0x10de14e84368873 0x10e221dc29d0875) (w 0x111c21b4439888e 0x10ee223843a886f 0x18ba221c44f0885 0xa1c43445bb88aa)) (q (w 0x2b436a8938850f 0x16fe04889708b7b 0x1ee22f1c2650521 0x16a22f6c47308ea) (w 0x46410e45f18f52 0x189e17583d08c2b 0x1382317c3771229 0x154a1bcc4dd06f2)))) (q (q (q (w 0xadc428463384de 0x314102806e8c6b 0x17c414a40c18182 0x18ee1aa84de840b) (w 0x8cc0ed464b8396 0x1f0e0e587c290d3 0x1a4c13380a10d91 0xf3a488c9290522)) (q (w 0xc7a48ac08f06aa 0xa42157c037055e 0x17c414849318b66 0x24ee2e483209273) (w 0x14942df84cb0785 0x252e31a86cc8997 0x9c42aac5550a11 0x18424a9c4e507be))) (q (q (w 0x5e44afc4b10b72 0x15c42fe847692c7 0x260603b821a92e3 0x16a44888221111e) (w 0x3d42e9488f8f52 0x261603980d69223 0x132a4c4c3550725 0x45a265c3df0122)) (q (w 0xb8448f498b8daa 0xac600482b0923f 0x1eac282813d08ed 0x263e03c8392931b) (w 0x264620084030555 0x247c4c9c355131d 0x127c16c83c0932b 0x265e056843d06aa)))))))) (q (q (q (q (q (q (q (w 0xac2309c5530c25 0x15dc18e831b0b86 0xa4220cc3a10832 0x208c290499981d2) (w 0x3a44a086729337 0xe424cfc425133b 0xf0415689a186aa 0x26961b283909347)) (q (w 0x148429281790961 0x12c630784b082f3 0x1484292833112c5 0x1b844a084e50846) (w 0x1b6c36586d30a76 0xe6c1d0894d1046 0x250636f83a50ce6 0x11f615a847d08cd))) (q (q (w 0xe9433989951281 0x1b7c32487fb0732 0x13942ea85249283 0x208c4a0853b0dc2) (w 0x19144a687fb0f2e 0x175636d86df0c92 0x25fa4a0c07b025d 0x175636d85d507b6)) (q (w 0x11f24d3c2b508cd 0x1941ad447d887a 0x26ae03c83949353 0xf024d6c47d0185) (w 0xc6a478c8f11352 0x116a158c31d0562 0x17cc478843b0632 0xcc414f85b90ba2)))) (q (q (q (w 0x1fec290842309fe 0x19242fc85d71046 0x26b436b8645129a 0x1b7436586d30956) (w 0xe9433989950db2 0x26a61cc83a10736 0x140c26381a90529 0xc6618c845b08e2)) (q (w 0x265c21186d7065e 0x16cc2fc85d70ff6 0x19144a686491242 0x10ec05683550a6e) (w 0xaac17b85b90be6 0x1b4c36a80ad06be 0x265436c86dd0d96 0xe841cd83a50ce6))) (q (q (w 0x23c2281c9a90732 0xcc414f85d10632 0x175c3fd8423065e 0x253432485b30bf2) (w 0x1b5c21985370c8a 0x26a4281847d130e 0x1b2c36989950db2 0xe6c1d083990dba)) (q (w 0x1b844ce83a50ce6 0x175436f86db0a76 0xc664ce87b0853f 0xf6c278429f853e) (w 0xd7c26d429f853e 0x1ec1ca44f589ea 0x19143cb898c8a07 0xf422eac5770bfa))))) (q (q (q (q (w 0x263606a88f1804a 0xf9e2da85e107cd 0x133c266806706b1 0x12dc174849e86b3) (w 0x265604f83d08bc3 0x13942ea8333133d 0x19243fd86cb0da6 0xd8c49345d588ae)) (q (w 0x1b7c2ea86dd132f 0xf8c14f86cf07aa 0x5dc14945d587c2 0x8bc084826f0a46) (w 0x106e35886d30836 0x116421a82e30635 0x17142e7841b06b2 0x11cc2da85b90a9e))) (q (q (w 0x2474272850508ea 0x14dc2d986cb0da6 0x208c32287970c3a 0xf8c32485cb129a) (w 0xf544cb42e387c2 0x175417186d68837 0x1b3c20d86dd0dbe 0xb8e36d897f053e)) (q (w 0x1b4c20c82d91329 0x10661ea839b0d96 0x1b6422cc2f31329 0x1b3c1ea8419086a) (w 0xd641f2869307c6 0x1914324861d0b96 0xf8c272854f0b9e 0xe6c1d086cb0da6)))) (q (q (q (w 0xa7c36f82e309e2 0xc1417d849285c7 0x265c17186dc8833 0xb8e14f86cf07aa) (w 0xe42278c5530c01 0xb8c18c45c5856a 0x14943f784208633 0xa443fe84208bab)) (q (w 0x9ac0eb88a68d63 0x27c05486930d92 0xbcc36383d3011e 0x19cc1cc839300f6) (w 0xd623f7c4e5074a 0x173c21b81790c32 0x16e42a785f30c22 0xaac15a89aa82f3))) (q (q (w 0x1fbc1ae817905ee 0x1b2c36986d50916 0x1b3c1cd83a10732 0x115c27283a50ce6) (w 0x17ce1cc898e82f3 0x25a2308c3a50ce6 0x13440e5888f04b2 0xe94339861106aa)) (q (w 0x97c322861d09ca 0xd6424682b1083a 0x15dc2a785c30b9e 0x172c2908525095a) (w 0x2534324861d1046 0x115c0bc86d90c8a 0xe8436786cb0da6 0x5e636e84e50736)))))) (q (q (q (q (q (w 0x148425582f3093d 0x16dc1ac42b189ca 0x1b6421a84ad083b 0x187441185210562) (w 0x1b5c2208645129a 0x1b4c36e84e502f2 0xe6c1d086cf0d96 0xac60e5896c82f3)) (q (w 0xb8c0bc83630c21 0x1b7c18c829f0d9e 0x2674211417992fe 0x5e60bc86da853f) (w 0x232171c2f307a1 0xb34234407180e2 0x14cc12c431988de 0x7ec0f4457789be))) (q (q (w 0x184612e85c384b6 0x83a3f7c1cb041d 0x96a447c6c70456 0x27412d48a78056) (w 0xa524bfc16912d3 0x17c43fc49958b52 0x1404292499784ce 0x5e60bc8958933f)) (q (w 0x26924acc6430a49 0x20ea4d4c2a3056a 0x79410c49ad83ca 0x26c62a98624935f) (w 0xaaa4d9c3e30b81 0x5621fbc3f707e6 0x5e20acc5730b02 0x29417141798a7e)))) (q (q (q (w 0x5e60bc86da85c7 0x19cc01e80e70ca5 0x160606d854b01aa 0x26d604d80ef1319) (w 0x7aa4dbc12f08d1 0x26e610f821d03f2 0x3641ca80350c59 0x1e361ba878c8c5b)) (q (w 0xede1db83ad0555 0xa42240c481134d 0x99c3fc49a784ce 0x15342bf81569377) (w 0x191430e84cc82af 0x13e610384f88aff 0x34a420c2671081 0x144c26e49bd811e))) (q (q (w 0x26fe18782aa8a27 0x137a4e0c1e504b1 0x24924e1c4f303c6 0x10f4240492583ca) (w 0x132e13584ca8903 0x271602280ef01a9 0x16024e3c2b708cd 0xdd43e040df81be)) (q (w 0x6d42b8858c8b03 0xcb401184a2836b 0xe441aa83c105b2 0x128c191849e8947) (w 0x1b3421185e51006 0x266a191c32f02f2 0x108c19185e70956 0x1f2c2b14323865e))))) (q (q (q (q (w 0x1636197883c8947 0x18aa103c20704b1 0x1394191462b85e2 0x16061be85808647) (w 0x21924a5c1791295 0x10615b89a50082 0x1b3402083990c7d 0x1b444a5832f02f2)) (q (w 0x10417888d08083 0x1b32020c1790d9a 0x266e22081790c56 0x1fec4cd832f053d) (w 0x10636880410c92 0xa7e4ce858d1295 0x1ec41cc83230c55 0x2674370829f0882))) (q (q (w 0x1b3436780410a76 0x1b7c36e86d102f2 0x16041fa404192fa 0xcf41a182ab06ba) (w 0xbb436a85630db6 0xa7e0bc86cd0082 0x110424f89550c55 0x1b3402082ed053e)) (q (w 0x23541e8404182f2 0x2504339429f85da 0xc8e1cc83a5072a 0x14922c0c2ef0ac5) (w 0xb4c3e2462b89ca 0xadc4e386350982 0x1e8421049418daa 0x5e44a086cc8f43)))) (q (q (q (w 0x2506020844312fa 0x99c0e5883b0d91 0x139429284cf04be 0x18dc36d853b0dc2) (w 0x10d4322861d0f52 0x10436c89410dae 0x10636e897d0dbe 0x11724a0c2a3080d)) (q (w 0x76a08fc475023e 0x4c410e41ed83da 0x252e15980ac88eb 0x259a22dc2ad08b5) (w 0x188c275495580fa 0xc2c46d46238b72 0x26964d884ea9337 0x26c60fb836d0c45))) (q (q (w 0x14824e4c2f10651 0x241a4d8c5271362 0xe423dfc1e50f7e 0x124194494b9296) (w 0xe2419349cb85ce 0xc9a056c2e5015a 0xcf444e49cd85ca 0x272e19e89ca913b)) (q (w 0x1b5406187950555 0x237a061c94b06be 0x25f436f47958686 0x252e173856291bf) (w 0x10fc4bd838910a1 0xa8415280ad1296 0x5e436680410daa 0x1ec2056c8df09fa))))))) (q (q (q (q (q (q (w 0x2b43cd867301be 0x2b61cc86d10daa 0x24bc039807d111d 0x136c26f843f0396) (w 0x19cc1af837f0b36 0x1e6c15585bd0bde 0xcbc19e8343083e 0x10436886d5015a)) (q (w 0x237c0bc86cd0db6 0xa406a40ad8732 0xd7c44e40df865a 0xdfe36a83f50c6a) (w 0x16f21c4c2b310a1 0xe22061c0c305ca 0x30e06188518686 0x1ec31e81cb12f1))) (q (q (w 0x18f61c984e100e6 0x18f41af89cb0555 0x1b5421083a50ce6 0x17943228597087e) (w 0x1b341bf80c30f52 0x1b34428899d02f2 0x10436880ad02f2 0x1b6c29d88df0db6)) (q (w 0x2b60e584dc8083 0x1e8a061c47b138d 0xc8a1bfc505065e 0xadc4e3846f08fe) (w 0xcf41a188748647 0xf5436a829f0f82 0x1b4402083db0d9e 0xdfa14fc1790d9a)))) (q (q (q (w 0x11c436f863509ca 0x16da1a1c9c70186 0x139428283590586 0x186c212853f0dbe) (w 0x1ea44a685e50c52 0x1b4c1a186d7086a 0xf6c1f183e10d96 0x1b6437086d10082)) (q (w 0x1b7a1a1c1790d9a 0x1072061c0c30646 0x14fc36f84e50742 0x1b5c21a894d0c36) (w 0x1b2c36983430186 0x1041ed83e307c2 0x1b840bc86cd0da2 0x1b6c14f84430db2))) (q (q (w 0x22da061c6e10dba 0x106c061429f83ae 0x10437083db0d9e 0xdd41b240c38da2) (w 0x30e1c380c28647 0xd0e23382d50f89 0x4ba1bfc0210659 0xc441554387827e)) (q (w 0x10763cd89aa8837 0x1a4c2dbc0971389 0x1b34368804107ba 0x1b3c061897702f2) (w 0x26d434941798da2 0xf54061817901c6 0x1b444bb86d10082 0x93a020c9570186))))) (q (q (q (q (w 0xf942ea40c38ab2 0x156603b80d682f3 0xf0a2aac4e50aa9 0x25c06a463d8122) (w 0x1f4449f86e88da7 0x25c05180a50d2a 0x7ec09f81168f47 0x9740d381a30c2e)) (q (w 0x1e7c3e8816304b6 0x1a541f286f8827f 0x195437980ef0a76 0x4fc37387b3066a) (w 0xf4401282ef01aa 0x1f063d186ef07aa 0x1e8c377813f0f61 0x96c37148518f82))) (q (q (w 0xa0c3d8488f84be 0x1f063e088510fe6 0x1bbc14187f3027d 0x214629d86f2827f) (w 0x4fc48088df8df2 0x4fe3d187c10dd2 0x1e8e177883901b1 0x224c20886e9014a)) (q (w 0x68a3e0c417117a 0x210241cc4a5097e 0x1f0409f484187b6 0x24fe0b1825a827f) (w 0xdbc0f9805d00d9 0xf0c09c81750102 0xa443fc80b1015e 0x17942d9856f1006)))) (q (q (q (w 0xf0a036c2650bde 0xe9440186751326 0x14fc37c86f702f6 0x108c16086f30a76) (w 0xf7409f839900da 0x1b8c3e886e904ca 0x25c05180a50d2a 0x1bb435986e5011e)) (q (w 0xdbc2bd406d8f82 0x2bc09c81750606 0x14ec37c40818162 0x5ee01e86d282eb) (w 0x3ac07186550d2a 0x26ec447430381b6 0x5340cb436f8526 0xdbe2d9858b06de))) (q (q (w 0xf541ed83d10dd1 0x15ee1f2895c8adf 0x1bca3e0c2350ded 0x15bc211488f8a86) (w 0xc0c141836f0bde 0x15be03c867486df 0x22f401a836f11bd 0xcd40d78021004a)) (q (w 0x223c37580490dce 0xdbe3f9803d0caa 0x1ffe1ed87ff1375 0x15be37b83a50add) (w 0x12a2036c30300d9 0x223c3754303887a 0x9ac293406d80da 0x237e0b4825c917b)))))) (q (q (q (q (q (w 0x4fc2b7853f0de5 0x1b406a80db01b2 0x1b644786eb06de 0x4fe1d282350d61) (w 0xdbe117826d0521 0x9b414881f50a49 0x6ac0d6854c83eb 0xff41fd82aa8d63)) (q (w 0x9841168290911f 0x6ac0d68108845b 0x255e0fd825c9297 0x1bbc08b495d84b6) (w 0x25e627284cc92ef 0x20120cec19d070d 0x9ec12d438787ba 0x25f60df81a2900b))) (q (q (w 0x264e45c8133034d 0x19c0ed499d82ce 0x26ae07880d483b7 0x13419549b58132) (w 0x78c27984dc9397 0xb7616e849689e7 0xdfa143c091050d 0xfc41e7437f856e)) (q (w 0x18a411a8508892f 0x4643d649cf8c82 0x1eb6233846f08e2 0x1f8a2abc55708c1) (w 0x2092193c3270f2a 0x1e5606d85350352 0x21f23f1c2270cfd 0x9ac44b4825814a)))) (q (q (q (w 0x1d341fb83f10d3e 0x89c45b49d190fa 0x7ec13e48b78a6a 0x1d4a4eac18313a7) (w 0x99c44b89d78a76 0x35406d8073116e 0x1e433f807d1126 0x2766023882501b2)) (q (w 0x225c113826710e1 0xf3c271852907aa 0x75c3aa836309be 0x36c29a89d90396) (w 0x21f403e889301aa 0x209406c80790cfe 0x72c45b49d9808e 0x96c12e825f13b7))) (q (q (w 0x2764380884313bb 0x1e406d88930cfe 0x36406a807300fa 0x2766023818b104a) (w 0x210c33f89db04b9 0x32403e80790dd6 0x276e06d818b00e6 0x276c4efc0a301b1)) (q (w 0x1c024edc701008e 0x210c12d49df93be 0x11c0c589df0192 0x89c48c48438e02) (w 0x276c12f88429233 0x276e40e82949087 0x3524efc3230729 0x278e38089e18146))))) (q (q (q (q (w 0x26fa421c0471086 0xb241e983d106ee 0x136c0ff81e6937f 0x9c4c949e589c2) (w 0x23e43f2875293cf 0x276406c88d50052 0x23424f4c74d008e 0x131443249eb8052)) (q (w 0x9c4f481a300ae 0x35c06c89eb11aa 0xe524f4c04713b2 0x1d523c6c32b0f1a) (w 0x83c0e581d709c2 0x89c14a85a91032 0x36c15b838f087e 0x9c01580d511f2))) (q (q (w 0x6940d387af0352 0x1e433f80730a6a 0x210c4f4807d0dd6 0x1fb23d7c04713b2) (w 0x16a4148875304ce 0x36c11382111032 0x1cc29a809701aa 0x1f437580790cfe)) (q (w 0x464023884313d2 0x207414849eb8f5e 0x14d41328227103b 0x19fc03980db13db) (w 0x27a403e86eb00f2 0x27ac34f87af0232 0xadc4c947af9086 0x354014802711f2)))) (q (q (q (w 0x27a403e87af1087 0x3523d7c04713b2 0x27a643e89d9814a 0xb2c15c49eb808e) (w 0x13824f7c3970726 0x7fe1b184db03fe 0xd8c0ff81e709c1 0x27c60b1861083ff)) (q (w 0x19ec48cc5351231 0x9c06c807300f2 0x104c0d281a70352 0x11c4f580db0f5e) (w 0x27c24f9c89103ae 0x104c4f986fd014e 0x27ce104887d0f5e 0x233c012802b034d))) (q (q (w 0x219a4f9c87d13e6 0x26ea433c895118a 0x23140d482111036 0xc1c01583b70346) (w 0x1cac29a838b07a6 0x36c43e87af0826 0x1cc4f9811913d6 0x206e412804701b2)) (q (w 0x7fc3c58465087d 0x14fc46289a693eb 0x219a4fbc0db0a6a 0x27da433c895074a) (w 0x75c10988190b52 0x14d440d89f51122 0x46410489eb10fa 0x11c06c807313e6))))))))) (q (q (q (q (q (q (q (q (w 0x1ebc20986fd104a 0x206e3d784130e62 0x36c07789ed0d35 0xa540d481a293eb) (w 0xf4440c802b0b52 0x3f411383f90422 0x4644f580db0a6a 0x1e433d807313e6)) (q (w 0x104c412804701b2 0x206c39b887d0f5e 0x1e433d86fd13ea 0x46402380d900e6) (w 0x104c4f5882513e6 0x2e401943f98f5e 0xf440168313030a 0xbcc0b384a50346))) (q (q (w 0x21f437e89f507f2 0x1cc4f9811913d6 0x11c06c80790cf6 0xce3d78413104a) (w 0x19ec019816313b9 0x11c06c807300f2 0x36c3d78413104a 0x11c2c7403393d6)) (q (w 0xcc449882507f3 0x206e096821c8067 0x207629a888b1039 0x13406c838f07a5) (w 0x29401982ef11f2 0x13401480d893d7 0x72c3ca49f38066 0x1a7405186ff011e)))) (q (q (q (w 0x9c06b81a3012e 0x27ac019804d01b2 0x1d0a3cac7af0822 0x3f411b81170372) (w 0x68c02b87950436 0x25c01388b91326 0x27cc47c88dd056e 0x1cf402680d701b2)) (q (w 0xcc3d7841113d6 0xadc01589928f2b 0x1d124f9c32b0652 0x24640e581d709c2) (w 0x1ba403c867d00e6 0x59c21f81630dfe 0x264c01588f9071e 0x1e54019804d00fa))) (q (q (w 0x36c3d7841113d6 0x89c4ed49f58352 0xac0d3811913ef 0x6a44fa82b711f2) (w 0x19f4039804d0a6a 0x1e5403e86e900f2 0xcc3d7841113d6 0x155c10949f581b6)) (q (w 0x1d140eb8557886a 0x10fc08681e709c2 0x1f6415b838f0266 0xac3a088f9055a) (w 0x68c37f811902ce 0x14d44fa885d034a 0x1f43748073009a 0x1ebc20889eb0f2a))))) (q (q (q (q (w 0x1e5403e88430066 0x37a019c033009a 0x21f415b80df8092 0x11bc0a2812e8267) (w 0xd2c32e446788ce 0x35a3cac1af0e86 0x19f403c87af901e 0x27b434e4843844e)) (q (w 0x28c33e80970dfe 0x35c06a807300f2 0x3a433e480d901a 0x1ebc03c880d10bb) (w 0x1b3c39c81231086 0x203609988c30066 0x1ba23d7c07d0f5d 0x27b23d7c7af101a))) (q (q (w 0x25c091869f01ba 0x1e403e867f0dd6 0x35c06a89e300e6 0x1ebc20886d1101e) (w 0x4ce09988c30066 0x1ebe13280e10ff1 0x6bc3a9834b0cbd 0xc5c3f480d4901b)) (q (w 0x2462407c133014a 0x6bc07288911152 0x94011865f119e 0x1e4449867f007a) (w 0x2094069807300fa 0x1b44099880f13d2 0xc4c25d480f8066 0x16162c2824a9087)))) (q (q (q (w 0x72c0eb825d0df9 0x278e41280d29153 0x224445481af1231 0x8c32d88cf01ce) (w 0x1b433d803d004a 0x278c039807d00f2 0x4cc01986cd104a 0x11ba407c80f0826)) (q (w 0x124407446f856e 0xcb44df8328901f 0x26fe15a82aa9153 0x4ce40789d90265) (w 0x1522407c2b708cd 0x15260918155086a 0x4340a081eb0435 0xe5a0f5c9b90262))) (q (q (w 0x1e540ca49df93be 0x1b3c29a85a31022 0x93a3cac4110066 0x1d040aa879504ca) (w 0x1044367808f0a6a 0x12f43a147418066 0x48c3a08795894a 0x9c46a832d0fb2)) (q (w 0x25c34e86cf0052 0xcc05284110dfe 0x8842ce47d98146 0x46410f821d0396) (w 0x36c46a87950e82 0x1a740148027011e 0x1ba405186ff012e 0x4cc06480a50fb2)))))) (q (q (q (q (q (w 0x1d063a9859d8822 0xa401384bd0949 0x9ac452479591aa 0x1baa3ecc28707be) (w 0x23c3aa81eb0a92 0xcc36881330192 0x47443f45498e02 0x1a42f6845f024a)) (q (w 0x1eec2b680af00d6 0x12bc25687570cfe 0xeb41d785a30b4a 0xe4c143826b0fb2) (w 0x13d41af881710be 0x1e543a8843f0a92 0xcb43f282ad06ce 0x2344461874111aa))) (q (q (w 0x1b4439c869f0e02 0x167438b874b0d72 0x36c04b80290146 0x3240528815011e) (w 0x1332034c0330266 0x12ac252406b886a 0x49603480d8823b 0xca4159830f06a5)) (q (w 0x186c268430f865a 0xeb62c5819486cf 0xebe32f84110cb9 0x12b633f84110cf9) (w 0x152636884110d9d 0x1d722cec1d70419 0x1d062278451138e 0x1ba23cac0db13b9)))) (q (q (q (w 0x15223ecc6eb0822 0x1e3449745498066 0x1d0a3c6c2b711a2 0x21fa3f2c7530822) (w 0x11b240ac29d088e 0x48c461846d856e 0x27da43fc5490232 0x13041d7887f035e)) (q (w 0x4cc06d85350696 0x96c46043af8a92 0x48c40e825f04ce 0xca415b802b1186) (w 0x14fc40b83af0656 0x1cc03c84ad0a76 0x1f642a487e5024a 0x1a42c7813301b6))) (q (q (w 0x1d32034c0690f46 0x362092c72b0826 0x1e2a1d7c069104a 0x14241558399056a) (w 0x72c26f84e30706 0x14d444a88c5041e 0x1f44498073024a 0x1a443e8307079e)) (q (w 0x12b609983af0192 0xe0c26f87e70a2d 0x1e2c23182b50556 0x166c3cb84ad076e) (w 0x10fc24c860b0c0e 0x1f409281ff0866 0x91416c8307079e 0x1cbc019890d02aa))))) (q (q (q (q (w 0x4cc06483d305e6 0x12b6034887d075e 0x130633d84130cfd 0x201c125826b0d51) (w 0x14fc113820f0b2a 0xad424b83f7112e 0x324039887d0a6a 0x55403c84c10266)) (q (w 0x22440eb8033121a 0xe441d7807d1126 0x15260348125076e 0x152439681230aad) (w 0x14d41db8391055a 0x1cc0928033121a 0x1f4449889103ae 0x225a2a4c069075e))) (q (q (w 0x21f424b89d110ce 0xad42334497824a 0x10d439684970aaf 0x201c31484990496) (w 0x16642ca88190c12 0x75c2a488c5041e 0x55425688910886 0x1cc019890d0a6a)) (q (w 0x1e4260807d1126 0x1cbc16c8307079e 0x4cc06483d305e6 0x125e034887d075e) (w 0xac24b8795117d 0x324039887d07a6 0x130403e88930266 0x125e03483af00f2)))) (q (q (q (w 0x12b629a81230c3d 0x110c25684670e59 0x96c0b484ad8e5e 0x24340e581e903f6) (w 0x4cc06480730066 0xe3c1aa807d1126 0x125c1b18891075e 0xa420f4c06910fa)) (q (w 0x36c29a88190b52 0x45a2a4c25f0266 0x12161f88275090a 0x1394315887b0a0d) (w 0x11ac2388485112e 0x23142a482110232 0x49443e8535112a 0x13e2092c3d504be))) (q (q (w 0x226c396446b8a66 0x14d446281250a92 0x145a092c033121a 0x9f40868201090e) (w 0xa84092853f08ce 0x2ec2358531081e 0xac0af844307a2 0x7a412e825902d2)) (q (w 0x4cc06480730066 0xe3c1c5807d1126 0xd8c448835d075e 0x496034887d092e) (w 0x24341e882f30959 0x4cc06480730066 0x22fc0eb838f06aa 0x125c1b18891024a))))))) (q (q (q (q (q (q (w 0xebc03e889310fa 0x62401641e980d2 0x10d439741898302 0x14b4233849f0e5a) (w 0x134c2728433112e 0x83c2ca861b09a2 0xcc29a8895118a 0x75c1c7835500e6)) (q (w 0xd8c4488125117e 0xf241d7807d1126 0x1a443e849703d2 0x225c13388b683d3) (w 0x7a409980db0a72 0x224409288bf03ae 0x1cc43e849706c6 0x1e4260807d1126))) (q (q (w 0x1cc2034c069075e 0x2252092c7530826 0x139410e83930a2a 0x134c267811906aa) (w 0x1684408861d0336 0xd429a824b0b46 0x5540998069019a 0x7a61338033121a)) (q (w 0xcc0f481cb11f9 0x10d40998069019a 0x75c2c241e98e5a 0x99c0f488931142) (w 0x1a401a853502aa 0x7a63968033121a 0x18ac44a853f0249 0x32c01283d107aa)))) (q (q (q (w 0x21f444b80690266 0x22fc065825b04be 0x190431b889703d2 0x3344f7835509a6) (w 0x1cb421a80690266 0xebe03480231122 0xebc1e4c1cb107d 0x32c44881e9117e)) (q (w 0x7a644b813300d2 0x1a409980cb0791 0xf260118068875f 0x190431b88ad0a45) (w 0x22441aa84e509a2 0x97c1d788970882 0x7a439783c904b6 0x21f406689ef06c6))) (q (q (w 0xebe09980690196 0xba41e88313094d 0x12840c384ba88d7 0xebc44a853f08d6) (w 0x110406583c904b6 0x27bc1b181e90e5e 0x21f40348133019a 0x7a4457872e875f)) (q (w 0x21f44f783630882 0x7a60998069019a 0x7a40a685850335 0x7ac449812303ae) (w 0x225c1d788bf04ce 0xcc48680350a6a 0x27bc1b188910e5a 0x21f40348133019a))))) (q (q (q (q (w 0x7a429d812483d3 0x197c209865a83d3 0x26ec12d88be875f 0x36c29a829304be) (w 0x6bc01181330196 0xcc486803d075e 0xd540e585f68793 0x11ec4b0825d112a)) (q (w 0x4640aa8469117e 0x1e743208199032e 0xebc0d783c90b52 0x8c46788910886) (w 0xd429a803d004a 0x225c019890d0196 0x1a443e81e90a76 0x1482019c72f0266))) (q (q (w 0xf54255882309ca 0xf4425285ab1122 0x9401183c9119e 0x225c019853f112a) (w 0x4cc03480cb0a76 0xe52019c12510fa 0x99c14941258732 0x1240194133835e)) (q (w 0x48c3a7403380d2 0x734134824a80d3 0x46447341e9850a 0x128418684a884d3) (w 0x1a603486ea850b 0x234a186c2710d3d 0xd8c26d43af85d2 0x11ae04c80d28793)))) (q (q (q (w 0x11ee16882d30a2d 0x99c242c8bb0a6d 0x125e3828116890f 0x68a253c0a704b9) (w 0x28c12d44ad8042 0x13e6256825a8983 0x14561e5837706c9 0x80a299c1b90959)) (q (w 0x18aa101c4dd06f2 0x1e8428445498c32 0xcd4170884e8b0b 0x171c31645958a6a) (w 0x95a2ccc4230bca 0x5040d045a18402 0x185c12d45a3828e 0xf44367415b82b6))) (q (q (w 0x942cc83d507ba 0x1a4c32986d1066a 0x3b407980f5010e 0x1b3429a80d301b6) (w 0x36442282830092 0x1666140806c810f 0x1dc04187f301a9 0x20e1408283010e)) (q (w 0x67a043c1f90b41 0x1cc22d0c1470282 0xf743574607866a 0x28c380460b87b6) (w 0x187e07a80d68c33 0x85412b827f0e15 0x68c0d386170372 0x1f5a396c0470b32)))))) (q (q (q (q (q (w 0x1cb6041872d0146 0x8dc11d80a3092d 0x1664041827f0e5a 0x125a041c083004e) (w 0x16c38781b70472 0x105c1c380fd074a 0x1a5c041867701b6 0x12b42a181c880b7)) (q (w 0x3dc2a082430222 0xae4164805b0c32 0x23c0418395002e 0x35c00d8097004e) (w 0x27bc1aa81410042 0x1bfc03e87d7025a 0x186200bc0a504fe 0x5c1cc8387085a))) (q (q (w 0xd5413f86970dfe 0x29404b808f13de 0x1f401080d701b6 0x3f200bc7d7025a) (w 0x23542568057085e 0x9c04187d7002e 0x1f401080d7012e 0x1ab41d2866e802f)) (q (w 0x1d1c1d2867c8037 0x5c0d387d680b7 0x1f5c1fc8021004e 0x6de13f8496802f) (w 0xe1e38083dd0d2d 0xc6a216c5c70639 0x5c3e8449785c2 0x7e41008254802f)))) (q (q (q (w 0x176a2d0c5a10482 0x176e1e082ad1276 0x27840c582810fe5 0x1cb60b180168c33) (w 0x28c023858f0b41 0x168604180170e5a 0x972396c2831315 0x5c10a872f8146)) (q (w 0x3f210ac5a10f3e 0x8f439682770a82 0x15523cac79f0106 0x1b7436883a512a2) (w 0x1b7c33986e10d9e 0xa0c12f80830442 0x155604180fd04f6 0x42c2aa80f11265))) (q (q (w 0x241c01e87950486 0x94c06c80d303f2 0x1f4041821f002e 0x24ca2aac5a10f3e) (w 0x3c42a082430216 0x1e7c041821f03f2 0x3f405d88f08487 0xf406985550486)) (q (w 0x1f410f825301b2 0x16843cf80170106 0x90e05180d28107 0x96a129c0a30b1d) (w 0x20c2604555814e 0x94a041c017042a 0x190426842158046 0x1f401180d88f2b))))) (q (q (q (q (w 0x1e7c10a80828f43 0x1d2200bc0170b42 0x20e305869d07ca 0x96a10ac8c70e65) (w 0x168605180d50046 0x1e7a305c025119d 0xa044bb46198c32 0x1f6614086948f47)) (q (w 0x18ea3f2c1650951 0xa8c206463b89c6 0x20c42f47e78542 0x205e01f81a28fe7) (w 0xd361a6834f0555 0x95c12e81830959 0xb1c001800e8307 0xc2af81088007))) (q (q (w 0xe029805502e2 0x25ba007c0350345 0x14e20b80330502 0xf3a02ac2e10789) (w 0xcc42041718142 0x62c23342c7882e 0x157e1768328869f 0x207607482270409)) (q (w 0x1ef621a87bd0c8d 0xd42244c2d30911 0x1df21a8c2a3054a 0xb3431c482585c2) (w 0x8c0d048418722 0x217e02589f2909f 0x68a427c84f0349 0x131646a8027098a)))) (q (q (q (w 0x1fca42dc04710b5 0x1292433c3d5079e 0xfac47243118622 0x21f621488f490f7) (w 0x2052116c27f0459 0x21644bd4105820a 0x188e2268622902b 0x1ffa099c2830265)) (q (w 0xa0c2c147ff8822 0x21fe13f89968b07 0x121a448c28113ed 0x11242f6448784fe) (w 0x2076140881c8bdb 0x4fa449c415123d 0x9943c8413f81d2 0xde427d84dc912b))) (q (q (w 0x225e2a1870a89f7 0x19b244dc43508b9 0x1a6a450c737066a 0x86a452c64f066a) (w 0x7ec10d48ad802e 0x22be229898683f7 0x12b20bcc53502f1 0x11c36944ad804e)) (q (w 0x22ee26c8440916f 0x7aa45fc07701a5 0x23542c748c180fa 0x128414284ba9187) (w 0x12ee3b68116850b 0x1262462c07d1035 0x268c18d48c785c2 0x80e0f2820291a7)))))))) (q (q (q (q (q (q (q (w 0x1dc2473c3fd11c9 0x23d63b6876909ca 0x113c08b4907822e 0x247e0ef8116921b) (w 0x24ee3c184e50efd 0x96a0abc16f02ad 0x9dc48f416f8052 0x26ca4a8c25d04b6)) (q (w 0xb2c46d497b8aa6 0x128246dc393072e 0x862142c285030a 0xac194498b825a) (w 0x4ac48f49978046 0x18aa4d1c21b043a 0x18ec29246438c86 0x1ea42ee86370786))) (q (q (w 0x75c107463b8c92 0x21c2d1890c9367 0x8e411e890c8b47 0x8f613a82588473) (w 0xca103c2071269 0x172c19049d18a86 0xac46749dd8c92 0x21f401949e3804e)) (q (w 0x276e29a89da93d3 0x9c44f5c88b10e1 0x27ce214803293db 0xf2c019838f11d5) (w 0x27b2475c9e9120a 0x3844f549ed81b6 0x19dc4f685a104be 0x14d434684e50fee)))) (q (q (q (w 0x19d4485864d0a82 0x1a2c475839500fa 0x19bc1aa83cb06c6 0x23941f6868f07de) (w 0xcc341890507d6 0x241447783d513d2 0x45a3fbc03313d2 0x1f5c02048eb8d06)) (q (w 0x1ca4170873891df 0x4640a681a0920b 0x19dc1d287b08343 0x16724f4c0330e02) (w 0x1f406b459d84fe 0x27b63a6811693d7 0xc724fac75d022d 0x14da2c4c1970b12))) (q (q (w 0x48c3ba43ad875a 0x236c1e749f78dee 0x1e2a4fcc363060e 0x1e2a166c2cd05aa) (w 0x2102164c2c905a2 0x18bc3c5846305de 0x233c16682ab1336 0xb361b183cf060e)) (q (w 0x972168c27f0b3d 0x2a40b484a91176 0x143c49a42d592c2 0xba4252450f8406) (w 0x128425f828485d3 0x8161148204850b 0x23a225fc04312f9 0x30c1e241118222))))) (q (q (q (q (w 0x167e1ea80c48187 0x16e2420c59b0fb9 0x8d44cc48bb87c2 0x18ce136863291d3) (w 0x12ac28f858d098d 0xf842e0451f93a2 0x138c056458d87c6 0x13ec0b4892a815b)) (q (w 0x251a4bec93503ca 0xf8c45d49478742 0x2e00581269177 0x1682093c1630305) (w 0x10c06a418381e2 0x27ee0b381a29337 0x182424a49fd9162 0xb5617982d493ff))) (q (q (w 0x1ea431b899f0f61 0xa444a385530b1a 0x16a43d485e506de 0x220c28f499f8f52) (w 0x27443d486290a36 0x12c62b984b08a3f 0xba22b9c1a90fbd 0x12441e242e9896e)) (q (w 0x22ec08444918a4e 0x28061ee863c9107 0x1532276c36909d9 0x9fc2fd457d8afa) (w 0x9fc1ee883c8bf7 0x281619984789407 0x117423082bf08f1 0x9fc0aa8484940f)))) (q (q (q (w 0x28262d4828e890b 0x13b626784ed09a5 0x154c2bc8625086e 0x53c0ca44378a9a) (w 0x282e45d894a8c4b 0x7c44af81550495 0xc041b68623020e 0x1ed441185270a4a)) (q (w 0xb1c2d485ab0582 0x99c13f87f90ffe 0x18c0f6410787b6 0x18e13f824f0496) (w 0x134a0f6c12d109d 0x184c25941f1886a 0x283613f87a88c27 0x1aba30fc0770c3d))) (q (q (w 0x1a52507c6ab09ca 0x6bc4594a118452 0x284e0b189689167 0x149a4a8c09d12a1) (w 0x88c4a585b90602 0x285e0d98294942b 0x199a50cc3db0a49 0xcd439346078c0e)) (q (w 0x108421283db1437 0x25661ed8958943b 0x19d644587c10ce9 0x27b23e0c2830ce5) (w 0x207a4f6c27904ea 0x70c08b481f8246 0x21643b441c18382 0x6bc01c85828387)))))) (q (q (q (q (q (w 0x19ac11486548b07 0x287e1498291035e 0x1972510c2f30949 0x1e0a511c66d07b6) (w 0x1c72512c6a904e2 0x289e14d87151126 0xb42514c2330c65 0x11242824a2b8396)) (q (w 0x98c0844a2d889a 0x1e442dc822f0466 0x872517c33910d6 0x66414a81190442) (w 0x28ce0a6819a9463 0x1484292830112c5 0x175c17c83c492c7 0x28d61ec894d107a))) (q (q (w 0x97251bca250521 0x247c11e4a3983be 0x22343bd423d822e 0x8dc0f08980911b) (w 0x28ee0eb82d0846f 0x19400085670125 0x24e039896c8003 0x3ac32745678396)) (q (w 0x10cc2304a3d81c6 0xa0c0758790947f 0x284650886ac9483 0x12ee4bb82290975) (w 0x232a4bbc2290f11 0xa0c4264a43819e 0x291604b80ce909b 0x1ee244ac0e31129)))) (q (q (q (w 0x291e39d86b70e2a 0x1afc3b1871f0f71 0x50e0a181308f73 0x45a0c3c1870941) (w 0x48c44d417d82fa 0x1c3c0aa877a9493 0x1ab414387469497 0xa1e387877b0f12)) (q (w 0x293638581550ef1 0x1c603d80711301 0x1a220a5c1190295 0x1d9408b4a4f81d2) (w 0x19ec1d2873494a3 0x295639e811694a7 0x193252bc3a50e1d 0x294c19a866b074a))) (q (q (w 0x1e2252cc4210846 0x19da52dc68f074a 0xf943564a5794ae 0x10841ed88a094bb) (w 0xf943544a5f884a 0xf6c52d4a618f06 0x29743c44a6394b2 0x297e5318a5e94bb)) (q (w 0x298e20b87930841 0x2fc062838500dd 0xe164a1843e817f 0x12924bec43d12f9) (w 0x16c50e4a6590c6 0x296452f8a230e92 0x1d041a18394943b 0x5543be4a5f856e))))) (q (q (q (q (w 0x16044d44a678e22 0x271c1a187c50912 0xd0e22b82b70e82 0x10b2244c45714bd) (w 0xe52216c5e5066a 0x1ea443b4581856e 0x21de15b87c88f8b 0x22921c3c3870dfd)) (q (w 0x1ecc4d4c8a107ca 0x25c4154a5f8f62 0x29a604b80d29057 0x2762535c0491391) (w 0xf44f549d9807a 0x29be024878c94db 0xd8c052885913f1 0x17ae2f580d294e3))) (q (q (w 0xe439a4a7380fa 0x1f44564a758cd6 0xb3622882cc915b 0x93a126c27f0499) (w 0x9fc125424f84fe 0x16fe13f85be8497 0x125a3eac27f0fa9 0x10445004497882a)) (q (w 0x5ee077817a9403 0x251a103c1df040d 0xa0c43544138826 0xb1e13f82c690d7) (w 0x55a0fdc20103f5 0x112c4af41578202 0x30e13f80c2928f 0x22ca258c44b0961)))) (q (q (q (w 0xa2440f48b38506 0x184e2258612903f 0x812128c27f04a1 0x40c47f42058502) (w 0x257e13f897491ff 0x2772265c27f0995 0x4040014975882a 0x131602584c48007)) (q (w 0x1524d9c27f1365 0x10444ac4055882a 0x15ee071857a8823 0x94a4acc3350639) (w 0x60408b40cb8196 0x9560e582548303 0x190a4eec0910d5d 0x1d5c3aa87590fe6))) (q (q (w 0x29e6023825294ef 0x18f253dc01b0d3d 0x1ed4401824d0c96 0x11bc0a283428c97) (w 0x162c3ea4343938e 0x17162e282aa94fb 0x20524c4c3991311 0x29fe1b189270c5e)) (q (w 0x1182540c15504a1 0xd5415684d304d2 0x152134c393072a 0x29944e44a838122) (w 0x10d41344a6585e2 0x4a6094884e84d3 0x19da4fdc03f13f5 0x81c27d4a8581d2))))))) (q (q (q (q (q (q (w 0x2a1e0f28943087e 0x1c2c344826711d1 0x6144314a898f06 0x12c0d184a50652) (w 0x211a0c2c16705e2 0x11c06b486380ee 0x1b6a545c0db00ee 0x252c3c84a8d8506)) (q (w 0x1ec42c688bb0c66 0x9a603d8268951f 0x522548c09d150d 0x99c3864a938086) (w 0x2a5628084e50522 0x22b254bc4170a89 0x9e411e4a9983ca 0x6ec0cf4a9b84b6))) (q (q (w 0x2a6c13d821701fa 0x11c49f825d01aa 0x211c3b281630146 0x1c2c14186db10c6) (w 0x67e54b841704fe 0x8f20ddc03d01b1 0x3f211eca9b02be 0x34c01e8023100a)) (q (w 0x18541d6480581b2 0x201230ac25b029a 0x201654b841700fa 0x199c30a825f1481) (w 0x67c02080cf1486 0x2a5c3b2823d0476 0x33e051880500f6 0x19ba30ac4c903d5)))) (q (q (q (w 0x28ba402c09700ee 0xf5c0bd86671192 0x1ecc3d882ff0f9a 0x16a43b1871f0d7e) (w 0x1aa2431c7430f52 0x1dc52180ed112a 0x28be20b87930a96 0xf541e880250b1d)) (q (w 0x28bc3d888631483 0x33c0cf870b0082 0xa440f9894a945f 0x99444a80af0b72) (w 0x1aa43e6839b0742 0x1c7c35f809710c6 0x1ea42b485a90ec6 0x1040478743146a))) (q (q (w 0x67c51780a50e16 0x5ec33340cf819e 0x33c07180eb0d52 0x284a431c3f9019f) (w 0x1440584a2f84f6 0x1ea444a8a030ad2 0x1dc549866704ca 0x1f34132813f0d12)) (q (w 0x29438586a90e86 0x218c04780a3012e 0x17b2028c0cf033e 0x23a411687c504c6) (w 0x2c63d485a9046a 0x4607c801100b1 0x33c0288a8b149d 0x26241e140518f02))))) (q (q (q (q (w 0x16632485dd0f62 0x21aa067c0ed117d 0x13da07cc2830be2 0x27bc1b282a306ea) (w 0x1f402487bf033f 0x1e1a116c58f07f2 0x14ec3bb47bf8a76 0x6e60dc811690c7)) (q (w 0xa1645882850345 0x14141198473151d 0x1e5c272891d06de 0x11ce3d485a90c8a) (w 0x230245fc53b0e91 0x33c34348e9845a 0x280e29d87109313 0x23a250bc233142d))) (q (q (w 0x8bc4a54a3587f2 0x240450180509487 0x33c3474a8b8fae 0x1c94058c7f30162) (w 0xf641eb84170d8a 0x24043d88a8b0a76 0x2a2e11687d700a2 0x252c3c88a290529)) (q (w 0x248416f85c10b72 0x280c3d485a906de 0x1c0c37d86b50e12 0x296a16fc3a10736) (w 0x12142438855019e 0x26243534a9782aa 0x19242ee8a01152e 0xd540e582df0a76)))) (q (q (q (w 0xe9403e891711fa 0x8b43eb88ef00a2 0x2404545886285bf 0x8b43eb805105be) (w 0x240450142df87f2 0x14044a5829490c7 0x20f417c89630b72 0x16a41ed836f1242)) (q (w 0xe841cd87a90c6e 0x1f448b83551406 0x1c0c37d86b510c6 0x1f5c47780510916) (w 0x218e0d6806285f3 0x1364254814d090d 0x248416c88fd0396 0x240403e891706aa))) (q (q (w 0x28d43eb82df05f2 0xf640584963845a 0x1b1420b87b107ae 0x33c35740b18e4a) (w 0x1f448b83551402 0x19242ee80b114b6 0xb7c17c87d70eee 0x14429d8963045a)) (q (w 0x4a60de81288163 0x2c2142c1670509 0x14ec02840b187f2 0x148c0bb85ec85bf) (w 0x99c43f836f0a0a 0x18a42d483e109ca 0x1ec417f87a90c6e 0x282a17cc27f0f66)))))) (q (q (q (q (q (w 0x21fc1b786430742 0x1ea42d4826708e6 0x8cc523447384fe 0x5dc1cd83a107c6) (w 0xdbc32182910a46 0x1394133887f05f2 0x18dc2d486b70e2a 0x14445f827f0f52)) (q (w 0x2c437f87450e7e 0xaf422f4233845a 0x1adc38a85ed148e 0x6ac0d68063031a) (w 0x21fc1b783e10522 0x1ea42d4873b04ce 0x14dc2ad86450bf2 0x9fc3d887b305fe))) (q (q (w 0x1cfc2648209117e 0x140445d852480c7 0x21fc1b782911296 0x1ea431b85a904ce) (w 0x1d2215ec3a104fe 0x23bc03182bd05be 0x1bfc35b873b0e2a 0x8cc1fc806380a2)) (q (w 0x1332058c22d0162 0x33c1aa87c1139e 0x175434983d502e2 0x1b5c21a84e502f2) (w 0xa0c36e86d90dc2 0x1c84360899e82f3 0x2a3a10ac4e5042a 0x134416187210d82)))) (q (q (q (w 0x18743d982150a0a 0x6ac3148a2d0c8a 0xa441178791035a 0x24f210ac7a90b52) (w 0x29e42c781790046 0x7c43be41798162 0x72c10a87770f0e 0xac12d825d04be)) (q (w 0xf3c1e8835505de 0x1ec432283d50c3a 0x7c60bc80b10082 0x940d181a90f21) (w 0x1ec41ea83d102c6 0x5e40f8893f04be 0x5e605882d50162 0x8741ae814300e1))) (q (q (w 0x5c03e80cf131e 0x96a038c3990f82 0x267c39941f18f42 0x72c26887210d82) (w 0xd54177802b04ba 0xf5422583cf07a2 0x187431b85250a46 0x296a10ac7a90c8a)) (q (w 0x1ddc3c3877d04d2 0x6ac0d68501042a 0x7c412f87910522 0x19142d485f90c3a) (w 0x2c403880410f52 0xfe40bc83a50732 0x14429d80b105aa 0x26ec1b78a0a80e3))))) (q (q (q (q (w 0x5e635e87070eee 0x1c43eb8a410f61 0x1ac38441f18162 0x149413387070e1a) (w 0x13fc22d406b952a 0x10d403d857f072a 0x1ddc3c3877d0d1e 0xf441aa83d500d6)) (q (w 0x18dc2d4839907a6 0x191430e85f90f52 0x10d42398708842b 0x1334081829d088e) (w 0x1b0415e42338bee 0x9a638687670e42 0x8cc14e844702f1 0x2a540358269099a))) (q (q (w 0x1ea431b85a90742 0x1df2035c6450c3a 0x1ddc3c38a67113e 0x190c1338a5682f3) (w 0xf3c48b83d500f6 0x5e4134806b06aa 0x2534302821505b2 0xbcc1e9406b874a)) (q (w 0x16a454a852082f3 0x4445042158c6e 0x20f419782150d1e 0xf5420788a90556) (w 0x22c400e84530956 0x105c254849f07a2 0xbcc3d485e1074a 0x7c4035817906ba)))) (w 0x1c43eb88ef0882 0x14ec1fc80510162 0x1180a2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25087645988448757000396806),(1,24846642993039092099235815724867576661325478240270),(5,10847144907794660253719),(7,96768768688143),(8,5030636814204615218984994315419680),(10,109963579097225),(11,1515583),(13,9150287705671201398812),(25,1835103),(32,95663820357678),(40,1117024661264932958),(41,436899747295846425),(42,12765628834750780792858),(44,371411331705142004282277756954),(45,9150566928848098377817),(49,2765623197298171326415852266484452074959093792),(52,8486511180284925698087),(54,1490998),(64,212523165492200682788326650029407069528578917757329434),(65,1135026963334570077),(67,102816753819818),(73,5571340082713876422706),(86,133605830336563),(88,5030607100016894911014509212319776),(94,14832607381),(95,56826155070416369027842188),(96,66498742218954119836795020),(97,232760536037143348928926007322),(101,102816619438235),(103,100615851294873),(111,13893157024),(124,423369154452783121),(130,3652689537967054798854),(131,170161124192848317613737095552941628448800),(132,14905419600110310195234),(136,136351858401432),(142,129206173646957),(143,13208413748962376736809),(146,13288783961),(147,102816284008621),(148,132503433502889),(153,11806479189566281744401),(159,36573585135081778856820761),(161,126455515504777),(164,84122707042446),(165,8560118009301033877543),(171,30225396254380090710122536),(172,262473513392659557448776220706),(173,842269349196808334),(183,111613048217770),(184,990912328639144093),(186,132503365976118),(189,1286289),(190,1026919682966642856),(192,1067478468093370536),(193,123707676123293),(194,1135039063264977071),(195,1058470169930997930),(196,1067464173972308110),(206,100067437764751),(207,1089997568292274326),(208,96768767647783),(218,247603725700719154157431570448),(219,837768498281513023),(220,8892357563210970554536),(221,10335994001),(224,1085492866602901649),(225,15369650290),(226,131953275027600),(227,116012369920151),(237,282280555164959807612756787240),(238,2312442300355490579888528234397714),(244,11585118260682304167978),(245,8929260061856581927062),(246,127005875372207),(250,114859759342597480827494432),(253,103916131229846),(255,1094498968963334326),(257,76171477315281164759933111),(258,544987235649716256),(259,8966135536155247419546),(278,1035947773613498522),(283,133602945179801),(284,1121521114201645228),(286,9335079424828693086362),(289,12550668438),(293,1414163272303001642),(294,1414163272303001626),(295,1414163272302936090),(296,423370803921633306),(297,12550856846),(298,846779545692618803),(322,138554237534383),(323,6369300612288459218998474782474287),(335,284744949599716521992184397846),(343,100949106390483070995275783),(344,6604357750841611313174),(355,37782510941183409924735008),(356,133605361328329),(358,133606300934298),(360,423371354281492506),(362,129208053096635),(366,13355929156954645700650),(369,15772385499),(372,1085496717511073962),(385,1094503917571096746),(387,120410617782426),(390,1008892086827352125),(391,72543814313632103021019278),(392,1058460825156141226),(396,127008761258150),(401,133055538471123),(403,8892357580805170086086),(415,1026937277300465809),(417,9150675063626660593871),(418,3514641),(422,1026944424327389329),(423,1040455772025569327),(424,1080981022584717456),(428,111838108835827811588194388),(429,1522279351851835410),(435,1878064824006098994),(439,11806479223652149010464),(441,1094498968359362743),(444,133605831123122),(447,127007486197915),(450,8966153572544257908890),(451,8265123232005697019962),(452,13960339657),(468,297135835857880420980431011864),(470,3468267135425726201894),(471,1058469622188712090),(475,136904500256972),(484,134156727894235),(499,2515266406971510306941989988876316),(504,1139536064883155144),(506,127008090243279),(507,1026942225773822109),(508,12282355866),(516,1135030266232520860),(517,13892845718),(520,4612208489316584243260),(521,12987052816778052313120),(524,1630361895557636173),(525,1067478470241165512),(526,125358017396889),(534,106691282672723124969152526),(539,4125806661722910743014263376384913609589063714),(540,194621209362531),(541,194621209395299),(543,15705358563),(544,16242229475),(545,16242262243),(556,129207382007965),(563,1040455772025569454),(565,102815075901590),(566,127558852665510),(567,127008761307302),(570,8486331036854822174870),(571,1621353597059530792),(572,1621361843598065704),(573,1121530461661241528),(574,1094507216374653129),(576,1121529913650503881),(578,3948026603128125538351),(579,563001634427650090),(580,9150666051479267827862),(584,63145347823023719496319548222385512474),(587,12322906976431257542726),(593,127007553347782),(595,120409074057386),(598,11812593819),(600,32947139636544433371283490),(601,1639378441399271468),(605,9150404814659709632569),(607,132502896590993),(608,12617998506),(610,132505044115611),(613,7708172398800109287982643586490397),(629,13724918087124272185396),(630,921139219441970303187357696050),(632,13318999609771288756258),(633,1121529913046163637),(634,139104530219221),(635,1035946675377078422),(636,846779546095444138),(637,9298276039463032750258),(641,118760544854169),(647,9298253512116429856951),(649,75264598406563314047271062),(650,133055739748507),(655,40046563386632417214437304985979387936),(665,1085463729074946203),(667,28991799358),(675,1751936541212688390),(676,13688047119174080364604),(677,10738679961),(678,14315123789751604543522),(679,14315123807345938333762),(680,1823994135250616326),(681,15089887040847405711394),(682,120409141239978),(683,1040455772226896046),(684,100616052613262),(685,3547451),(686,309517654286876930768894509116),(687,1058466322915647630),(688,91277699689437103546294314),(689,127007553347786),(690,3186971),(691,6604614473612960137271),(693,3416349),(694,3514653),(695,9150404798711757217846),(696,14499591230488700059682),(697,1441249195926708280),(698,14794739135668052885538),(699,76473524203656097062863002),(700,3187043),(701,37782510954694209008238621),(702,10884029392041627942946),(703,4280162592940142247998),(704,127008090218646),(705,2914855805465093472273),(706,299616551934922590019721297952),(707,20334755902),(708,1906744597028558015456429025345550),(709,3547439),(710,123315045737123898500644930),(711,12282183822),(712,1135006073687965820),(713,2892087),(714,2170458015767001613512579800506382),(715,3449143),(716,1491007),(717,3547447),(718,11437499272096421175334),(719,6936696433977169379421),(720,12617998496),(721,8375664084311025746090),(723,1062978719844098255),(727,255044362147287244147764895758),(729,3547457),(730,14647165200672710262850),(731,13892821137),(732,14942313105852063088706),(733,136355885326525),(734,8966176077898883383342),(735,11585118278274758623261),(736,15052993570294320398402),(737,8929066404873313271962),(738,8523422701530337919180),(739,3383631),(740,3481935),(741,3514703),(743,3187027),(745,10738671758),(747,3416411),(748,11678179391),(749,492728548786953075409384194062),(750,3514715),(752,1085496717980950733),(753,11806195462790361382941),(756,133606502392039),(757,1310870),(758,2454431560583041301546289728946210),(760,21542715454),(761,14094114905),(763,13651153631026661179442),(764,3449191),(765,11585073225236054728730),(769,3383659),(770,3416427),(771,1080977169931051089),(772,3481963),(773,133605360877711),(776,1089973926376063130),(777,37480722140563735033741346),(778,8486340044054076768371),(779,103915594293390),(780,102816552321087),(781,3416435),(782,3449203),(783,123707340300430),(785,297140974714950986839901093940),(786,91276187042908412123127846),(787,120960977576090),(789,14020088512500852293692),(790,100953275624898190910292047),(791,133605831188693),(793,15089999657227509891106),(794,15503851727),(796,1035946675645563080),(797,4929066278123741773621262914387994),(798,104575551798932480008347677),(799,3579091739248066953278),(800,3383667),(801,37783396492988639789695036),(802,28186492990),(803,28454928446),(804,28723363902),(805,68626344792006845190309010120823250970),(826,136351656902713),(834,9150621011629736509529),(856,14315123789751940145186),(873,10738704526),(918,810743601982406719),(919,12550815914),(928,15369625702),(965,133605361385670),(966,1040456872140914830),(967,113813011112078),(968,423372453860212768),(969,1117024664016846937),(970,1860050425496617010),(971,3449209),(972,36574286084318489246892064),(973,125358889861273),(974,3383599),(975,12215238719),(976,12282323098),(977,819754099772031039),(978,299616551934922587820161171488),(979,23287545918),(980,27716730942),(981,4464634535077439062072),(982,4685796227187585439156907138277398),(983,1441184319573041169),(984,3579091739248066805792),(985,3579091737048506679328),(986,3383611),(987,120960977592474),(988,72538648572195291275821096),(989,3481959),(990,34760565381074805980643366),(991,133057081213042),(993,100615380738099),(994,4464580491881910616120),(995,133605428519114),(996,8412692695292820635790),(997,114363102486726),(998,1080983767806124125),(999,131951864815675),(1000,12483739711),(1001,1080956830509482038),(1002,11142315338119512449038),(1003,12483674175),(1004,100066027626524),(1005,123705125642382),(1006,1396182408629731366),(1007,1441220604195176496),(1008,14027399318),(1009,1008889885857620023),(1010,1058470170803527855),(1011,1135028616763613340),(1012,123154899664974),(1013,1044962122311065775),(1014,132506184548448),(1015,11437787504121840328726),(1016,15100756121),(1017,1135030266030686301),(1018,138548062683182),(1019,121506236194840),(1020,1441184870067208224),(1021,3514721),(1022,2892097),(1023,37782510941179011878223904),(1024,1715905546915610656),(1025,3383643),(1026,824243954093621272),(1027,3416379),(1028,10537353369),(1029,240188780772685948737670217760),(1030,8265082711149895884847),(1031,1040455772629549230),(1032,3481903),(1033,1026944424327389391),(1034,9298276039463033012434),(1035,96768768688273),(1036,3383607),(1037,1040432681274695830),(1038,436900844592824345),(1039,3800452647788931833870),(1040,1040432131183337622),(1041,3416445),(1042,9298212923638247186507),(1043,1117015865104793657),(1044,113811198787734),(1045,13892845725),(1046,13893066912),(1047,113811266068650),(1048,11745362074),(1049,133606032556210),(1050,16309330098),(1051,102815746965555),(1052,8892389100502855794830),(1053,12617998514),(1054,3579091739247529934880),(1055,102816283836559),(1056,1950125162796302374),(1057,1135039063399309484),(1058,11745312918),(1059,12550791318),(1060,1062978718233223343),(1061,1094504467595583658),(1062,2213825487468333629454),(1063,11812593830),(1064,16980033590),(1065,1040432130981970062),(1066,138548934582331),(1067,8634085096041432768608),(1068,16309330130),(1069,12550799535),(1070,981868288160776225),(1071,114363102314671),(1072,129206173802669),(1073,427413596380028176164827685574127175172138),(1074,1080987070167130256),(1075,9298167934925336166493),(1076,2454453842596057850413397265711122),(1077,1441182670238515217),(1078,86321998798998),(1079,9298154412583192723617),(1080,37783211921947516931080224),(1081,37783211921947516662448157),(1082,1026941125725356232),(1083,8523422702080093708430),(1084,102816753819802),(1085,1026944424931451097),(1086,15101305039),(1087,563001634427633696),(1088,2170465435547780508135207559380998),(1089,20771215915288153484462606280588328994),(1090,13872496542762679066649),(1091,91277847263391892178780174),(1092,9298167940976341516444),(1093,136349642858551),(1094,9150639005139001606187),(1095,1026944424931295389),(1096,2029358041783033077782),(1097,3948017612972844769342),(1098,3579091722753446117405),(1099,15101018170),(1100,120960977617083),(1101,13208386729564038815782),(1102,1085492868750647503),(1104,9298086833846011830353),(1105,13208332681418425950255),(1106,7600761199081552486428),(1107,111613048217754),(1109,15772434587),(1110,12282380351),(1111,15772459234),(1112,15772434575),(1113,11806461172968749006865),(1114,284754923200821343185275166746),(1115,11745362077),(1116,96218677321870),(1117,122408351372412926619615298),(1118,14020088505352482938909),(1120,1089997566144602286),(1121,114363102322830),(1122,127005942538415),(1123,13355924648408021327914),(1124,131951059410991),(1125,131953073455153),(1126,8412728722990328021142),(1127,133605361270938),(1128,127007486197902),(1129,7018540732095183262166413256286282),(1130,13960339611),(1131,1026944424931451080),(1132,1058469622188753101),(1133,1026942225169875094),(1134,114363102478511),(1135,129205167079578),(1136,133056142303399),(1137,1080963428250878096),(1138,125359426838732),(1139,1026944424931434653),(1140,8929260079448767971482),(1141,810742502202212376),(1142,123709890445454),(1143,102266259095598),(1144,120960977158287),(1145,114363102093454),(1146,1135043461781430389),(1147,29319698112943136233275424),(1148,113813011087535),(1149,126456253759655),(1150,1035928531555958934),(1151,247607957310063223078939590662),(1152,4612122917624927993888),(1153,10738679953),(1154,8265123242997524987979),(1155,76171477310752275358351477),(1156,1094477526070542490),(1157,15100756113),(1158,124806650757288),(1159,133605428519066),(1160,15100747918),(1161,133605361385622),(1162,120960976576539),(1163,14094090329),(1164,28714017582901922745229334),(1165,1080957378722119729),(1166,37783396492988639521259576),(1167,8412557571359201657000),(1168,4612122917624525439038),(1169,127007620407462),(1170,73450729886136926427529384),(1171,14765744338),(1172,11806479191216153165853),(1173,134702725243050),(1174,123153624793184),(1175,127007687565462),(1176,1950092727538876448),(1177,1013413832088191132),(1178,1099011914909311159),(1179,120407261945998),(1180,423372453860278304),(1181,1135040163111444597),(1183,103366643802266),(1184,8265136760399987286172),(1185,1094503914618151066),(1186,1085494518957400233),(1187,32947139672586426409041964),(1188,106389936675054052161355801),(1189,14905419600110645796898),(1190,27918057534),(1191,37782510954694209008042013),(1192,8412557571358597644445),(1193,37783396492986990253768733),(1194,13893034138),(1195,851283146058317978),(1196,100948885029553636389298190),(1197,14497235127),(1198,102816485294234),(1199,423371354281426970),(1200,120410617757883),(1202,1035946675377078455),(1203,13892796566),(1204,103366643761309),(1205,10335993889),(1206,3468267139824309649430),(1207,3579091739248066805785),(1208,259998239548003133278107533346),(1209,1121523315976364201),(1210,3357663246472329019406),(1211,1135043453861175351),(1212,13651153631026661310546),(1213,170157800778040556971716553478144728039458),(1214,76171477315286115515064503),(1215,129205234262173),(1216,101167352135833),(1217,133602676686911),(1218,10738581527),(1219,15839617250),(1221,1040432681274720431),(1222,120960977207450),(1223,14497235097),(1224,1139536064882999453),(1225,1035927981598785678),(1226,1855517135095595040),(1227,13960339627),(1228,11806353090426855424025),(1229,96218006110353),(1230,1058472368484507790),(1231,11419330872861255715732745375888058031412900806688),(1232,14497136723),(1233,69823878640316744065187990),(1234,2434178864865468816020628893401122),(1235,11806479191216354689056),(1236,76169927396920719559073873),(1237,123705595478158),(1238,133603280773303),(1239,1094477526137757862),(1240,517249969341432039186687935647780430217282),(1241,11437499272096421175318),(1242,123707608768654),(1243,8560329705972183711912),(1244,1089973376687325334),(1245,1441220604195110944),(1246,10738647067),(1247,1040456872476901575),(1248,1094478076094898330),(1249,1121529911972421813),(1250,113809990828177),(1251,127558852821199),(1252,129206576603278),(1253,114363102445743),(1254,1058460275534569670),(1256,1974367),(1257,1135011021960085660),(1258,1135011021960126620),(1259,16980377696),(1260,14698152081),(1261,28714054498908068703895574),(1262,9297861642867312123931),(1263,133055538315414),(1264,12550668430),(1265,16309248171),(1266,1094498968359354550),(1267,1035927981598662798),(1268,554653358258817627955743113248),(1269,12282232974),(1270,9335061411529963667552),(1271,126457931743382),(1272,1089973926376104090),(1273,14832771167),(1274,1035926881885814886),(1275,9150620988537844391975),(1276,1094500068474699926),(1277,129204428857489),(1278,129207784308911),(1279,1914089222441812010),(1280,12765583798204147130397),(1282,108807751456825608640258088),(1283,108816532174561988472799270),(1284,1855517135364096048),(1286,27716730939),(1287,9298248970029465772060),(1288,1116992773615460380),(1289,103366643802269),(1290,284361177655804617240852458975203653532041354454360098),(1291,11806461176816637050897),(1292,14020088509750865256508),(1293,8043708210992957235217),(1294,58491143595840572172175143682689450016),(1295,792356585258722878209776803872),(1296,129758144454826),(1297,9298140877039728304144),(1298,138554572505149),(1299,8634058061797673951294),(1300,123617277286604795088936994),(1301,806196014372839450),(1303,139100771704989),(1304,6491118844266153455190125421264910),(1305,11142603570144864419854),(1307,96723363809133160227602464),(1308,842273747780321434),(1309,4243174508307478405146),(1310,85771571437601),(1311,1612413468081176614),(1313,122105972343534686463975458),(1314,86321931665553),(1315,539769061058762446553242501160),(1316,108203104088588605979025455),(1317,9150639005135377129515),(1318,1080992565912002603),(1319,131951596675105),(1320,131953476337832),(1321,9150512885652569923662),(1322,981883686357368922),(1323,9150422813660022513722),(1324,7140022261010161706769271583637536),(1325,9298275989428407902297),(1326,9298275991627162722397),(1327,5111677298569826587672578735194144),(1328,1135039057962475613),(1329,871584749912845576394383261728),(1330,76171182131336742020923534),(1332,10738704534),(1333,15772287183),(1334,12282232977),(1335,127008895525014),(1336,16309248150),(1337,1499296),(1338,9150512881256066572303),(1339,41875712504037242514240564064210632764),(1340,12550856879),(1341,9150593952648576835612),(1342,15975362285431414972430),(1343,1135043461848514779),(1344,3948026602577765720090),(1345,104576031414278396255363101),(1346,837753100084658209),(1347,76171477315283363783172250),(1348,792357796324554006055726358590),(1350,16107552831),(1352,76171477315283363783172253),(1353,96217536315537),(1356,133603213631551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae16582cf0119 0x1c6058890f0021 0x1ec41cc836312b5 0x1c41ea80b10022) (w 0xfe40088a870fae 0x28c008c0510a76 0x23603e891680e3 0x67a038c0711181)) (q (w 0x1c426280b180fa 0x2352038c0510022 0x5e63d98a5f065e 0x1c600880a500e1) (w 0x13ea0f8ca1b0cb9 0x24d4013892b0a76 0x1c4008805103ca 0x2a043534215887e))) (q (q (w 0x23f404b81cb070e 0xf74477808f00fa 0x44047807d00b2 0x1c403187d7082e) (w 0x7844564063842a 0x25c0bc41b7836e 0x164411b8a5a82f3 0x1661ed80588467)) (q (w 0x1f402c887f0dfd 0x6a40db81790466 0x4a425f81a30a66 0x440478021004e) (w 0x14403880630a76 0x14ec53f4059842a 0x1c421f805900a2 0x434043892480b3)))) (q (q (q (w 0x27441d886104fa 0x79429d8029004e 0x21e0778a6c80c7 0x4a63d881790106) (w 0x23403e84d911f9 0x129425a81291156 0x18c3eb8029004e 0x44038805900a2)) (q (w 0x84013883880c7 0x14400880630052 0x12f42af406380b2 0x103c151837d0c72) (w 0x12d425b8363079a 0x84013809f094a 0x14400884170052 0x46031807100b2))) (q (q (w 0x16607580e90c99 0x34c06d80771206 0x1c6008806381b6 0x35c07180e91009) (w 0x1c400880db0042 0x1c631784048023 0x41c046c53b0f11 0x23a4264822d0e1e)) (q (w 0x1c8c028866b035e 0x1b7c3a380630ed6 0xf42c7409f8022 0x27e1fc809f020f) (w 0x1c3c36f81330119 0x4a63d08554811b 0x1e440d781070cd5 0x1b7c141812904be))))) (q (q (q (q (w 0x41c046866a82f3 0x5e43878a0d0b52 0x4404f806300a2 0x1f0c126406387f2) (w 0x2362d885a50522 0x163a04fc53d0065 0x10543984107814e 0x2944b341798e86)) (q (w 0x8560b1825c836f 0xcc04f854114fd 0x2364472895a845b 0x2164019822d087e) (w 0xe2c40a422d86c6 0x2332119c3b30756 0x9a619d881306be 0xca15ec0491185))) (q (q (w 0x35c15e82cb885e 0x8b40bc807d0092 0xaf605287b6845b 0xb3e05288f101b1) (w 0x44423a42df80fa 0x23f409489d30216 0x3d407883f903d6 0xcc03e80a501a6)) (q (w 0xcc2a0809f045a 0x7ac21788dc85f3 0x163c12980d70052 0x8b4019807d0092) (w 0x7ae11682f90162 0x7aa116c23512a5 0x189a0f5c0330a86 0x2a41e842f9814a)))) (q (q (q (w 0x26321f0c2eb079b 0x18d40f54415814a 0x34c21582de83d7 0x116e019807d014a) (w 0x94c0f280a3107d 0x7ac22d817888e7 0xfd20f5c0330a86 0x1d0440988e506be)) (q (w 0x10bc0f5445b88ae 0x7ae019807d0bd6 0x148a14fc535053d 0x249a23ac5351002) (w 0xd543ca44b586aa 0x239428488d90c52 0x17da25bc0330732 0x16a41c9864106aa))) (q (q (w 0x36c14f829100e6 0x75c13384b70862 0x8a427280330a6a 0x8a409189da853f) (w 0x12f63b288e4896f 0x1b7c13889f71099 0x13360f587890d5a 0x1e62268c4270065)) (q (w 0x36c29a893b144a 0x193227fc03301e2 0xbe425e450581c2 0x150c0bc44bd8066) (w 0x150c25e81798066 0x113c45744bd8066 0x12f626884bc8a67 0x13460f5822900d9)))))) (q (q (q (q (q (w 0x2940e582150e15 0x4dc36d87dd0b3a 0x10d424784770b06 0x16e42e785ff06b2) (w 0x141c23a83050a9e 0x1de4333893b0c56 0x1dfc398871f0ec6 0x19044118797077e)) (q (w 0x16a42d585ad1032 0x1e0c29a892904e2 0x36c27f839f074e 0x3d4344803301ee) (w 0x3241e741378066 0x4dc1b18913060b 0x150c03680f10d52 0x13440f580330862))) (q (q (w 0xf2c0694137897a 0x1a0c03c898f06b3 0x23d443880db01ba 0x1dc435183c904e2) (w 0xfbc155844f08aa 0x4dc1ea83eb07d2 0x12f426880330a6a 0x1e0209bc0330a7a)) (q (w 0x4de09b80330a86 0x29c1d78875079d 0x1d943bf829f0e16 0xc141c9429f8066) (w 0x7ac14f806c860b 0xa7e09b80330a86 0x23c05388b50e21 0x1e1c35782ab075e)))) (q (q (q (w 0x1b4268829f0ee2 0xd7407880db03d6 0x4dc0198431060a 0x10c41828363097a) (w 0xaaa053c4bd0066 0x29c1f583e90a66 0xaaa053c1370066 0x10c4182835d05f2)) (q (w 0x1db446b876d0066 0x12f4019809f014e 0x1e454940a782f2 0x263c28a80d2826f) (w 0x48c3b9429f80f2 0x39432742f98fba 0x8cc205439f81ba 0x8ce0198563087e))) (q (q (w 0x36c07a86751251 0xe9e0f580330a6a 0x21c21d7c2f90de5 0xf2e29a893b144a) (w 0x1b6a1f5c1eb10bd 0x13740e582f910be 0x21c42d484e31032 0x28943a183a707be)) (q (w 0x14f429a86a90f06 0x222c07880db0a86 0x10fc0f5806d01ea 0x150c3c080330c6a) (w 0xf2a17cc0a70066 0x1aa43c1874307be 0xcc29e8543074f 0x222c17c87810797))))) (q (q (q (q (w 0x150c06d80f101ea 0xbe601981eb00da 0x102e019887d0861 0x102c47282e70465) (w 0xbe4019853d014e 0x199c07083a68467 0xe7c1e543a78d52 0xf2e0f5806d0452)) (q (w 0x1e02205c8f301a9 0x1fdc20580450796 0xbe4218888f053e 0x8cc0198543014e) (w 0xf2e282866e853f 0x150c29e893b0a11 0x394344440b8066 0x232c14a84758cce))) (q (q (w 0x11de01985430a6a 0xeac06b838d0f91 0x16cc23b438d8066 0x1b4445840b0c62) (w 0x3942d7440b83d6 0x1a3433587750dbe 0xe3401a80450816 0xe641da83eb1116)) (q (w 0x8cc2218343053e 0x7ac0368543014e 0x150c3b282f90066 0x8ce0538a6b0066) (w 0xcc11988d70579 0xcc2a18765014e 0x8ce0bc8389014f 0x1bdc36f89f713b5)))) (q (q (q (w 0x24ec292429f83d6 0x16ac4118783144a 0xbe629a8295057b 0xa7c36d84b70ee5) (w 0x276c08c8319034e 0x3341e8802b1236 0x3dc06d80730192 0x1b42a180f50cea)) (q (w 0x110c019842b03d6 0x10ac1828363059e 0x10ac17180330762 0x32601980a70466) (w 0xe3c23382f90999 0x1aa446583d301ba 0x110c4ec8047004a 0x29447680350c16))) (q (q (w 0x150c03c86750fee 0xcc1f783d503d6 0xa7e1ac8392819b 0xe7c14a82bd0f01) (w 0xbcc41888cf1196 0x19d43fb80a513b2 0xfbc14f8079019a 0x324218854307aa)) (q (w 0xcc29a83b1013e 0x27e11980a703d6 0x1e2a053c3af0db5 0x150404f40c9937e) (w 0x14d4439409f8066 0x8ce4f9809e819b 0x1e4488802101a5 0xd1c1d38780853f))))))) (q (q (q (q (q (q (w 0x27c01981790692 0x27c19d845a857b 0xb2c04f42cf8066 0x35405189e48597) (w 0xe4419282cb03d6 0xcec40988e506be 0xb3c21f8033013e 0x5e41a3876502f2)) (q (w 0xaf217cc09f0066 0x1fc33a803301e2 0x20ac15e430583d6 0x19d418282bd82f2) (w 0xc1603f82f903d6 0x5e41a380f50d11 0xaf218cc09f0066 0x5e41a387810452))) (q (q (w 0xc64036809f0066 0x14f40f582f9060a 0x58c4c942bd8066 0xcc2a082bc85f3) (w 0xd8c46b8926857b 0xaf404f80330592 0x199c07080cc860b 0xfa41f7834d0d52)) (q (w 0x105404f803307aa 0x1bcc3c082291276 0xaf418281eb13a2 0x150c3b240cd8596) (w 0x33601980cd057b 0x14f406689d10f05 0x279c06a40cd8066 0x15040664305809a)))) (q (q (q (w 0xbcc3e340cd8066 0xcc21784148633 0x5e61198179013e 0x1292119c0a31215) (w 0x1c6c47f432582d2 0x48408d875b0e0e 0xe7c48c88910246 0x1cc532816b0d12)) (q (w 0x1b4c2de88cb004e 0x1240c280d501ae 0xcec0f5806d085e 0xcc1a08349068e) (w 0x5e416780cd013e 0x234422088aa8237 0x33402482f101aa 0x5e404f8033085e))) (q (q (w 0xb2c0bc882d0236 0xcc07a829e813f 0xce019853d013e 0x1a5a04fc39f0795) (w 0x1d22066c67701ba 0xc2c17a411b93ba 0x175c1e187428243 0x4e42ba416b8066)) (q (w 0x7d40b6844d0ba2 0x14941b4835b1376 0x93408080670522 0x201c42a824f02d6) (w 0x222c14840679046 0x108a0b5c2670de6 0x108a0bcc03301b6 0x616019875901d6))))) (q (q (q (q (w 0x7ae39480eb0cb5 0x1992165c0eb0cb9 0x9fc4d342cf81d6 0x24413580c28677) (w 0x1a1a1a0c2e10066 0x12bc4d2434381d2 0x4e435f876306d2 0x7d419d8a190a4e)) (q (w 0xf04163827f04ce 0x200c2f785b305c2 0x10842f388230bca 0x291432b42c78066) (w 0xd2654280eb00f2 0xcc13f8a2b0c75 0xc4c317840c86b3 0xd021adc5e9087a))) (q (q (w 0xcc43f434182aa 0xa8415184048713 0xe3603c8a688547 0x4fc33d83a781da) (w 0x1ca4133853f0e6a 0x150c204827f07aa 0xb3c3a843af8066 0xe42168422859f)) (q (w 0x224a1d8c033066a 0x17c419d43cb86aa 0xfae019827f0cea 0x102e05980ed07f2) (w 0xfaa20ac38d0811 0x1024205841514e6 0x1024076841487d7 0x14fc2a183ea8817)))) (q (q (q (w 0x19644cf866a87d7 0x9fc32f86510cc2 0x6ac0bd803304ce 0x23bc1c481af035a) (w 0x150c204824507d6 0xebe019853f075e 0x16433f80e50cbd 0x1621f5c17b00b3)) (q (w 0xe360bd80db071a 0xebe2a18409075e 0x1d6445081850cd9 0xf5432487fb02f6) (w 0xebc2a1840904fe 0x161c0cd41858066 0x1c21d7c0330246 0x1c62f4843d0626))) (q (q (w 0xcc419981f50c45 0x20f42d9882306da 0x14dc4a684111202 0x231450844158066) (w 0xcec46580910442 0x16cc4a6887f00ce 0x19e019827f0a6e 0x5aa216c26706b1)) (q (w 0x3c446280d300f2 0x88443f80671196 0x9fc29b85b30676 0xf406840678066) (w 0x19d4220c07902d7 0xcec03380f714da 0x23c29b85b30992 0xf540c2827f085a)))))) (q (q (q (q (q (w 0x152c23a40678066 0x23c033817b01b6 0x61421680910d52 0x21642e2406787aa) (w 0x11de170877888b7 0x25342eb83c10e62 0x123e019827f07aa 0x29a225bc7e712c9)) (q (w 0x1f425b84bd81e2 0x9340568524896f 0x20541aa848e815b 0x614033843f0c5e) (w 0x123e11a833a80cf 0x19e0c280670e85 0xd543a9898f149d 0x19c2a244cd9126))) (q (q (w 0x2441ac4067830a 0xc04469435984d6 0x1f7c0bb894705fa 0x17a425b86f30452) (w 0x149415d84ab09d2 0x1aa4133888f0a4e 0x1cc424587650e3e 0x16cc1ea835900ce)) (q (w 0x253441185d70a6e 0x9fc0c286490b96 0xc060c287810066 0x1d4c544807909ed) (w 0x14dc2d9824504fe 0x1c43c0803304fe 0x19c0c283010546 0x45422784fa80cf)))) (q (q (q (w 0x19c0c287428603 0x1de4266841480cf 0x9fc13384c90ea6 0xf543988a270a82) (w 0x19c27e818504fe 0x1c4229888e86b3 0xd642f4848106b6 0x1f8c19d435b80ce)) (q (w 0x16cc06d80ed082a 0x1056019827f0a6e 0x1cc2240c02301a9 0x1b42528481082a) (w 0xf0416c829909fa 0xd541e1808f12ca 0x9fc4a685d70c72 0x101418982670066))) (q (q (w 0x13241ea863906ee 0x1504151840906b2 0x1d0c0c2806706b6 0x19e0c28783030a) (w 0x19a0c2c7a70c79 0xe9c1de4359884e 0x19c1be82a30812 0x25bc344435b86b2)) (q (w 0x12de0198753082b 0x1d4c3bc8a4f058d 0xeec29f87310e86 0xf54038835b09fa) (w 0xd6403383990992 0x10b407689bc858f 0x2b4047816a885b 0x201c41180db0596))))) (q (q (q (q (w 0x1ce4133894d0f62 0x10fc40a838b085a 0xcc1de839904fe 0x129401180d6815b) (w 0xef4056807901da 0xc4c151840907aa 0x19c1be84050616 0x12da056c2c706b2)) (q (w 0xeec1cc827f07aa 0x19c1ac80ad0a7e 0x1a3c13f896e815b 0xd6c1cc83d50776) (w 0x2b41ac80670eb2 0x18f435340678066 0x2b6019827f1126 0xb1e1c9807d13c9))) (q (q (w 0x9fc4a685d70159 0x14f403340ad8066 0x1dec4a486868597 0x192444987fb0ea2) (w 0x16c3d843598066 0x19ea1adc0330e72 0xf541ac43bd92de 0x19f402d896e86b3)) (q (w 0x1d42216c0330e72 0xd6444983438686 0x19921acc3d5085a 0x23c19a80d1007a) (w 0x1fec3a883c30846 0x253432488930bae 0xb3a216c03307aa 0x224c1e1808f02d6)))) (q (q (q (w 0x19a0b5c03307aa 0x2a0c34f42cf8a76 0x175c3fd8a630ea2 0xcc13f894d0c92) (w 0x263c1aa80ac896f 0x12de3a18731096e 0x175c02a80910d51 0x1336019827f129a)) (q (w 0x13341aa898f0685 0x38c39c40ad815a 0x1cc425b80ad0d3a 0x2b616782cb07aa) (w 0xad420e8a530779 0xf54394872b1322 0x1de21a1c0330806 0xd541ea83bd9126))) (q (q (w 0xd0c201840108b6 0x21741ad434384fe 0x1ce44c882b5083a 0x9fc1ea83430e7a) (w 0x2b420182cf0596 0x2024531434380ce 0x110433d44018066 0x100406d81eb01d2)) (q (w 0x175c3fd83c3011e 0xf54394894d0c92 0x5aa0f5c03304fe 0xcc4a6842d0bae) (w 0x7ac1ac80ed00f2 0x2b416782cb04fe 0xd0c21f82c706aa 0x2b61678743048a)))))))) (q (q (q (q (q (q (q (w 0x21a20b5c52d0bd1 0xa440f9805d0452 0x16cc0b680af0c7a 0x257c3c8856b0bae) (w 0x9944a6853705a2 0x1d2c3ab869f0122 0x9fc26483d50596 0xffc4eb405d8066)) (q (w 0x17602e8067015f 0x10f418984f5080d 0x14f439c41eb8bd2 0x176033805d03e7) (w 0x175c31e853b0d51 0xf5431c8355129a 0x2502163c03304fe 0x14ec3a142a18542))) (q (q (w 0x2b40f582a1058e 0x174163c41700ce 0x14ec0bd86068597 0x9fc01983d5107a) (w 0x17603382cb00ba 0xcc13f81850d3d 0xf5431c83550a7a 0x61429e82a0830b)) (q (w 0x2bc056806702d6 0x2b603381f300ce 0x105c1c640af858e 0x14e402e80ad015e) (w 0xf2c3b0405d80ce 0x1aa2056c72b10b2 0x2be01987b101c6 0xe6413f83d50ea6)))) (q (q (q (w 0x5ae02e8427059e 0x5ac1ff82cf0ea5 0x1e6c527418580ce 0xcc1cc80ad0f62) (w 0xcc1cc841483e7 0xb1c3b2879a858f 0x17413f83d5030a 0x19c0b58403059e)) (q (w 0x19e33a829480bb 0x5ae01980910c95 0x24e20c2c5430811 0x1932163c0330cea) (w 0x8ce06e80e10466 0x19bc051890b073d 0x97c2d042338466 0x1c2c5398619058e))) (q (q (w 0x1024215805d030a 0x61438584090466 0x1e4121423380ba 0x174385823301ea) (w 0xc920c2c1850812 0x90e18982338616 0x612163c837041d 0xb20c2c4090a82)) (q (w 0x1f444f442cb808e 0xb2c0b183f90e1e 0xb841d842cb8a7e 0x1c2447786570e02) (w 0x362167c0330dfa 0x72c44580230126 0x96c12c806d0f3e 0xb2c16784730a7e))))) (q (q (q (q (w 0xa0c1ad40938066 0x24c16586cf0a7e 0x1741ea80ed01de 0x2cc05d80db0242) (w 0x24e0c285430172 0xf0402a80370001 0x17942e38803063a 0xcc17083350846)) (q (w 0xde0bd86568003 0x1bec35a80ab0002 0x1c242a1870107aa 0x3ac09b86568003) (w 0x1bf43808001150a 0x602e81850a86 0x168a055c0991061 0x1ec101811102c6))) (q (q (w 0x794096821f135e 0x24c05580008167 0x2ac37f4001830a 0x24c0c2805d0002) (w 0xf542a182ce8003 0x8c158825c8173 0x1e4036879f1116 0x354069847300e6)) (q (w 0x2e429f80330132 0x4049818500ba 0xe541aa85da8173 0x2e2088c0330726) (w 0x291a05cc18502f6 0xcc441185a903ea 0x6b40d5839b0742 0x1ec441e894d0f52)))) (q (q (q (w 0x1d1c14186e9040a 0x1b3c37f84730066 0x1d242a187390a7e 0x1741ea80b90e4e) (w 0xd2438040018002 0x34c03c80588173 0x42a1809902f6 0x150c05c81850126)) (q (w 0x60c2800100ba 0x24e05580bb1425 0x25940f2807d0a25 0x48604c88088173) (w 0xfec1fe88e708b5 0x80e1de873083eb 0x116c158c35507aa 0x2cc21584270c32))) (q (q (w 0xac2059c3fd07f6 0xad41ca807d0f3e 0x113c473888f03ea 0x155c44741f58166) (w 0x2ce3b281f50166 0x2cc49a85bb1359 0x4385854503ea 0x1c2a059c05d030a)) (q (w 0x614000805d0126 0x7d601c86668127 0xa542d4879d032e 0x2fc0bd80db1192) (w 0x135c28b8221047e 0x243404e883b003a 0x5343cf80411386 0x26b44b4815f0066)))))) (q (q (q (q (q (w 0x1c2c1c884630e62 0x17400081850126 0x231c3bc423f8166 0x1d4c21085e50c06) (w 0x96c05f814d01b6 0xcc1cc8433013a 0xcc23b8320817f 0xf5405f87308563)) (q (w 0xc541dd89c30a82 0x1c2c11f844f076e 0x17400081850166 0x136404e8258817f) (w 0x40c2870b017e 0x16cc14740bf80ba 0xab411082b10b9a 0x136426b83910a2e))) (q (q (w 0x8c0bd825d1192 0xcc02080d5006a 0x1c2c39884830f3e 0x4ac10c423f80ba) (w 0x8fc10cc1e50472 0x18fa11cc05d0e16 0x1d4c019817b0c0e 0x2d412f82390732)) (q (w 0x243410c879f0176 0x1c2c05f827704e6 0x17400081850a82 0x2d604980b307aa) (w 0xa540ca82210295 0x5e42f785b30b16 0x45c24187530c0e 0x2324009814d02be)))) (q (q (q (w 0x3bc12d80db038a 0x10404c81210b42 0x150438584f30066 0x26b43cf82a707aa) (w 0xcc40540138e16 0x23243a9860700b2 0xcc020812102f6 0x45a05fc25f0f3e)) (q (w 0x9dc27980bf12e6 0x150438582a70026 0x2d4317840507aa 0x2cc2a082a30126) (w 0x1d0c000818500ba 0x186410140138002 0xf5405d85bb126a 0x10fc317881506aa))) (q (q (w 0x4009870b0306 0x1512059c18500ba 0x43a180b30002 0xef205ac5410167) (w 0x52e31c80bf86aa 0x52c28680bf09b5 0x1cc4049879f087e 0x2d415180b307aa)) (q (w 0x1c2c05c80010026 0xa8c02e80010166 0x1d0c009843f016a 0x102c4f440018002) (w 0x1c3c0c283d50692 0x4e3e8805d0e02 0x4c008c0330021 0x42a180710e02))))) (q (q (q (q (w 0x174385805d0e1e 0xddc1be86388027 0x6a412f84f88127 0x10ac05540b38522) (w 0xc2c42440ab830a 0x24c20240b58626 0x2ac1518071016a 0xb1a055c0130002)) (q (w 0x34c445848100e6 0x10ac04c812100da 0x61400986450b2e 0x2ae01980ab0f3e) (w 0x614055897d1521 0x1012055c0130002 0xa8c00980930486 0x4e00080ab00e2))) (q (q (w 0x14fc38540ab8a82 0x1bca009c01300ba 0x4a05ac7730246 0x10141858313064a) (w 0xa8c00080710126 0x4e29e80018156 0x174000853b0e15 0x1c6056873c80bb)) (q (w 0x13842cd80730fdd 0x224c1aa853711b6 0x2055c03307aa 0x17cc53140ad8a76) (w 0x1ea43a985e5015e 0x1de4019889306aa 0x159c06940af87aa 0x175c02a808f0aee)))) (q (q (q (w 0xf544498355129a 0x38c3a840558066 0x2bc06d80550d4e 0x43c087430452) (w 0x2b4009805d0e62 0x1562cc800110a2 0x2b6000853d03d5 0xa52057c0790291)) (q (w 0x38c3a940b38166 0x8cc20340b98d52 0x2b400982a10126 0x17402a80010a5a) (w 0x224c0f989a08027 0x1de202ac7430ef2 0x10fc11487430156 0x1d4c02a87308127))) (q (q (w 0xf540388991056a 0x14b42f483ff0806 0x15600980010a76 0x14ec39880930f01) (w 0x4201805500e2 0x1bc2038c3d50026 0x1cc403886e91126 0xf5421f84db06aa)) (q (w 0x15400085290a76 0x4c02e827b12fe 0x284c3cf40558002 0x4009827b00aa) (w 0x4e000853900ba 0x1740f285311075 0x1d4a000c0130002 0x1612009c03300a2))))))) (q (q (q (q (q (q (w 0xcc21240558066 0x1c6019842080bb 0xf0a049c0330789 0xcc1e040ab8066) (w 0x2fe0198422815b 0xf1a0a4c033083d 0xcc18e414b8066 0x60e019831e82f3)) (q (w 0xc820c2c0330635 0xcc2ae41958066 0x7ae01987b0838b 0x25b20f9c0331239) (w 0xcc3d442038066 0x8ce01987aa8433 0x191211cc0330a6d 0xcc4a6423f8066))) (q (q (w 0x9ce01986488487 0x94213dc0330c8d 0xcc26542518066 0xa8601982ae852b) (w 0x2832151c0330c59 0xcc09f42af8066 0x1060198040827f 0x121a158c0330f65)) (q (w 0xcc3de42c78066 0xb3e019857e8597 0x2072185c0330f49 0xcc41e43138066) (w 0xc6e0198588862b 0x190a18ec03311dd 0xcc168431f8066 0x30e01980c285a3)))) (q (q (q (w 0x1242102c0330409 0xcc24243218066 0xd0e0198790864b 0x207a1a4c0330759) (w 0xcc2bd43598066 0xe7e019895e86b7 0x298a1d6c03314b1 0xcc44a43b18066)) (q (w 0xf060198a3a877b 0x25621e1c03314ed 0xcc50e43c58066 0xf2e01987c4878f) (w 0x3e21ffc033129d 0xcc02840f98066 0xce019806280a3 0x30a031c5dd04e5))) (q (q (w 0x14fc3bf40c38122 0xe741d185c08803 0xb840aa831a873b 0xe8e3fe805c8637) (w 0x2fa201c5430efd 0x23421ecc33107b2 0xe8c43544058056 0x26407780d28747)) (q (w 0x16cc2c58a30880f 0x3ac52286688813 0x3a434580e30d56 0x102e074868b00f2) (w 0x1d5220ac0a311bd 0x90a205c40b0806 0x86450444179046 0x10860b288b8883f))))) (q (q (q (q (w 0xe040fe808500dd 0x96400e80c7018a 0x942042c09d04b6 0x3cc2ac40c582aa) (w 0x96629d877e83fb 0x2b21c0c0f108d5 0x22e408b442387b6 0xd4a212c16302b6)) (q (w 0x29cc30c435380ae 0x10ae4ea81a2884f 0x19aa216c08f0155 0x8644ca445b835e) (w 0x8f6051823c88c7 0x11ae38085e30d3d 0x3e223bc79f0081 0x187411f448181ca))) (q (q (w 0x12160b280b28907 0x8e21b3c3670485 0xbb41e944879262 0xd461a880c085db) (w 0x772248c60904f5 0x7bc0ee44b780c2 0x24e1ee809283bb 0x281a265c13b12e1)) (q (w 0x172c13944cd8416 0x6760ce832a89a3 0xc5226bc0450655 0x105c29344db87b6) (w 0x13a621789ea882f 0x24a279c3e50629 0x9941a140938122 0x99c20b44f581c2)))) (q (q (q (w 0x9d413c8a50882f 0x1246248849884eb 0x170a24cc2290e1d 0x94227bc41502d2) (w 0x124c38e425183ae 0x1302249c299053a 0x89c10844f982d2 0xf4444483d289ff)) (q (w 0x143642b874e8a0b 0x9ca188c3090621 0xf7418a45138506 0x149e30387528a2b) (w 0x14a6054809d0fe5 0x11bc46882f10885 0x14ce138864e8a63 0x1a7a0b2c1650941))) (q (q (w 0x1d443ac87290682 0xd063f987010e72 0x45a29ac0f714d9 0x1b2229bc14110f2) (w 0x1b1a2a7c27f0146 0xa04366854f12aa 0x2354414454f8506 0x134274455780fa)) (q (w 0x13a62a785990aae 0x1422abc07d0b31 0xe4c3cd83bb067a 0x179440180ab06aa) (w 0xe1c07e832f017e 0x29404b88d50dfe 0x23c13f87050e02 0x13406b80db1052)))))) (q (q (q (q (q (w 0x153c2cc8557108e 0x15c46a433d89d2 0x1f441480d7095a 0x16642a7804d067a) (w 0x15c53c86fc80af 0x15e13f854f0b32 0xc2619683090655 0x243434d82771359)) (q (w 0x15c110823b06b6 0x1c9c1b18170867b 0x97c09f83d507b6 0x8d41ad869b135a) (w 0x492274c057074a 0x13ec10f833d08ca 0x19ec11b898100f6 0x1cdc39a801109d2))) (q (q (w 0x14ec2a181e50e52 0x1f2c19341258a7e 0x8c2024327913a 0x974014837e867b) (w 0x97219ec1e5067a 0xde21bfc99711aa 0xdfc44e80a3070a 0x14ec0f28301067a)) (q (w 0x20ea092c1250a7e 0x79426e850f0a56 0x49609287308603 0xac18088d1087d) (w 0x1cbc4d781690046 0xe3c1b9430183ca 0x45a19ec32d087e 0x119426e820708aa)))) (q (q (q (w 0xac196833d0256 0x24244a1817f0046 0x26b40f283010146 0x14dc4868832840f) (w 0x5040f2890902fe 0x14ac287417f8402 0x23ea180c1e509ba 0xc04232890d024e)) (q (w 0x5fc0148021065a 0x87c10d81410402 0x4940f289ad040e 0x87c0bf89c08043) (w 0x602092c1e50436 0xa242b0412788a6 0x60613f85e282ff 0xef2100c59500ad))) (q (q (w 0x9fc18d420784fe 0x56608081588603 0x132a18dc27f09e9 0x9fc20b432d8892) (w 0x4a60518128867b 0x287a1b9c0a30849 0xa0c51b43798506 0x23613f808c86ff)) (q (w 0x28521c2c2830811 0x13f400843bd8516 0xa2614483ae8023 0x21b21b9c04706e5) (w 0x2a410a43af8136 0x10160d5832c842b 0xca202ac22b00a9 0x1a7a204c78f0836))))) (q (q (q (q (w 0x23c2cf44178122 0x197a20dc14b015a 0x26a40f54425835e 0xd5405544cb8562) (w 0x1a3c44286f88157 0x8ca274c7590f12 0xf7409f422b8456 0x143e412874889eb)) (q (w 0x1e0224cc4990dc5 0x14de379852b8452 0xec42a7c7fb04e5 0x155e114833a8763) (w 0x215434b82710e21 0x157e2f6832c8abb 0x2fa0dcc1bd0371 0xd414441bd8b26))) (q (q (w 0x12a42048041029a 0xb94152849f0fca 0x127c09384a885cb 0x1a7c070865e824f) (w 0x3b449b4409947a 0x12a64658342893f 0x1c402e83330b19 0x92c0b681588ac3)) (q (w 0x88403e821a82b3 0x206160808082db 0x128a2b1c59b0471 0xadc1fa83771026) (w 0x159e2d481808947 0xe7a2b5c2270cf9 0x7c22bbc09104ca 0x7ac15888a507ba)))) (q (q (q (w 0x1ac4312854c83e3 0x26622bdc223044a 0x1f7a2bfc68d1116 0xc941a485a90416) (w 0x160e13381550432 0x161633780e30cfd 0x264a2c3c0dd0d3d 0x5540bf4589809a)) (q (w 0x163646a896682ff 0x12fe4cd8027097d 0xac22c9c2f111f1 0x222073c33501ce) (w 0x9c4352408986ea 0x232c23145958eee 0x5340d483488b3f 0x2261bd80888b47))) (q (q (w 0x20a025c04b05f1 0x174a17cc3d507a2 0x10242c285a5807a 0x1aa22d5c0db01d2) (w 0x28e41b945ad8a7e 0xa0c3ec86970d26 0xac01486a304fe 0x43608688e28b5f)) (q (w 0x58c051895d06e5 0xc0c297816e8b77 0x16ec349416f9096 0x26b42ae43038d2e) (w 0x22ec521452f84be 0x1a5c15d8389090e 0x214c48482ab0082 0x942d782eb06c2))))))))) (q (q (q (q (q (q (q (q (w 0x2941e888670056 0x1a8435183d50106 0x4435786990d22 0x16b435685430d3e) (w 0xbae354853b0a5e 0x121c257880710c5 0x55419e82430712 0x242435380410d2e)) (q (w 0x942d782f310a6 0x82435786a10056 0x1ab42a1869f0022 0x14ec29784c90b5a) (w 0x233c05282eb0d52 0x14042084361814a 0x1abc257c48703d6 0x16b435685430d3e))) (q (q (w 0xbac354853b0a5e 0xc0a175c3610d3a 0xc0e351827f0506 0x14ec13e807d03f5) (w 0x14a429041fb8d52 0x190412d84ab0c6e 0x110c2678169094a 0x72c48f89450866)) (q (w 0x1aac35781fb1076 0x14ec18182eb141e 0x1ab42a1869f0022 0x7ee35186a90b5a) (w 0x130213ec4b90949 0xbe20fdc1fb02be 0x7ec12f862b0a52 0x14ec35782190c6e)))) (q (q (q (w 0x1ab435485430d3e 0xc0c17586ab0b5a 0x20c05282f883f7 0x1aa429d85430d3e) (w 0x1abc2d686ad063e 0x157418182eb0d56 0x7ee354853b03f6 0x1aa429d831f0d5d)) (q (w 0xbae18185ad0d5a 0x1aac1b084af0d39 0x1a7c29d86af05d6 0x1aa42d686ad0a86) (w 0x96c2ae42eb8606 0x104c44142f984be 0x17940d681ab045e 0x1a6c10c8343090e))) (q (q (w 0xbe4175808305de 0xac01288530082 0x1a8400881fb0052 0x16b435686990d22) (w 0x14ec35785430d3e 0x121a0fdc3030d52 0x16b40fd8a110606 0x14a4453850485d7)) (q (w 0xbac12f855d07c2 0x1a7c29d83d50106 0x1a6a175c6a90a86 0xca428f85b905ba) (w 0x181419781a91296 0xe841218315040a 0x10435381eb0736 0x58c011802b02d2))))) (q (q (q (q (w 0x1a6434886a1029a 0xc0c2a1869f0d5a 0x16b40fd8a110d2a 0x1574357826d05d6) (w 0x97c26086a90a76 0x121c354853b0aba 0xc0c2d681fb1422 0x1aa42a1869f0b56)) (q (w 0xb761c2823883f7 0xbae233838f13c9 0x24fc1b9816312ad 0xc0e047896a85f3) (w 0x271c23784c30339 0xc24155419d856e 0x17942e3818486c3 0x38c0b5856686e7))) (q (q (w 0x113c024887682d7 0xadc3a0836087c3 0x1b7a1b0c3f506be 0x8b63498673045a) (w 0xa0c3eb8a990db9 0x129600b88c488df 0x247a257c59908de 0x105427c8169030e)) (q (w 0x8b20c3c6d50256 0x1b441cc83b3076a 0x15c17082010222 0x36c141869307be) (w 0x1b62088c7d7084e 0xf43298111030e 0x1f410e8253006a 0xa0c25287d7002e)))) (q (q (q (w 0x23844ef4111895e 0xefc00b807d043a 0x166425784c90222 0x42c0af89508223) (w 0x1f5c00b807d1346 0x44414184a50daa 0x29e42cc41118b32 0x61e13f889702bf)) (q (w 0x14fc100c0110e1d 0x4440c3870104fe 0x9fc0af870b0fa2 0x61e2a1870082bf) (w 0x15c18b83bf033d 0x57c2ec422d8992 0x11da088c111045a 0x444116c28308de))) (q (q (w 0xc5c058411182be 0x1324141847700ae 0x10f445540b1845a 0x8b60a6881682bf) (w 0x266c13f80db0685 0x23c335822d0352 0x8b6446870f0492 0x1ab407589ab0ead)) (q (w 0x11c13f831b0686 0x11c0d142538352 0x22340a6822d04a6 0x8b63878249011e) (w 0x1b741408a790de9 0x92613f870d0506 0xf44f042538472 0x109e04d8808882b)))))) (q (q (q (q (q (w 0x157a237c2490a9d 0x7dc0b983710586 0x121c23182330796 0x11bc038805d05fe) (w 0x3a412487210d82 0x5ce34583a5046a 0x5ce0b984010f09 0xac41eb83330b81)) (q (w 0x1fec1ec839d03d6 0x8c423141f784e6 0x150c3aa4231835a 0x5ce3bf81730667) (w 0x27621cec32d0a0d 0x11be0b983d781e6 0x1c3435580ed0b41 0x5cc12f826704e2))) (q (q (w 0xe24090870c895f 0x1b740bd8669035e 0xd0a25cc1730816 0x13062058249095e) (w 0x6bc14985b304a5 0x1b74124846f0cd2 0x202129c4af0816 0xffc27984870ada)) (q (w 0x244237c3e504e6 0x19a407984150e1a 0x94c3a284c1035e 0x1b0425784b90d56) (w 0x1b7412487670e42 0x5cc201840b0eaa 0x118a0b9c77f0f7e 0x3b445b4253844e)))) (q (q (q (w 0x1da417c440382e6 0x121a20ac0a302e6 0x7e441044af844e 0x12e6071851483f3) (w 0x18cc260c229090d 0xe94201868a8a0b 0x13cc35584010f0a 0x92415882590f0e)) (q (w 0x206c00844018816 0x1054386440380f6 0x8642d487871376 0x105629c840b0492) (w 0x8d437a84030d15 0x5cc20a8785040a 0x102c12484630442 0xb0e161832c8807))) (q (q (w 0x7aa01fc03f02e5 0x42445d85b90736 0x285c0d88339066e 0x105610c85a906de) (w 0x101a28ac12d0021 0x844355870d00e6 0x1bd411489290676 0xfc0d281190a2a)) (q (w 0x5cc0d4823f0b2e 0x105433482190b52 0x9643c3853f0f0a 0x92420584010806) (w 0x1dfc36087210ece 0x6e201fc77f0666 0x5ce4c581ed03c2 0x134a0f0c8c90fa9))))) (q (q (q (q (w 0x151c2da81d306ae 0x12cc309860d0c1e 0xafc00481770276 0x162c44d819b0692) (w 0x186c13d87bb0472 0x10d424882fd0486 0x7b6135831e83a7 0x322124c4d1092d)) (q (w 0x966251800107d2 0xa8c06d83850b99 0x1a2217ec07d01a6 0x68412543338a86) (w 0x75c2cd855b0b3a 0x5261b981488343 0xcfc15582b309ad 0x1640bd8584867f))) (q (q (w 0x16740c6824a86af 0x24541b3437383ae 0x60a1f4c1d704a2 0x138401f44018b9a) (w 0x102e0c5880e8807 0xfa164c2c9007d 0x137401f441589f6 0x128e48b8070892f)) (q (w 0x562259c1110e21 0x56609c81d70446 0xfa0fac1f50e61 0xd8c01f44d19096) (w 0x78e0f1803e86c7 0xfa26ec4df007d 0x1324221443d887a 0x136626c803e8887)))) (q (q (q (w 0xd9226ac4d5007d 0x13bc01f43658992 0xd7e1af803e89bf 0xfa0f2c1e5007d) (w 0x205401f44e1919e 0x13ee4c1803e89df 0xfa23ec47d007d 0x7fc01f45158c5e)) (q (w 0x147e26489b883ff 0xfa290c4c913e1 0x132448343c98792 0x14be49a803e8a53) (w 0xfa2a7c9e5007d 0x244c01f455f93c6 0xb36166803e8acf 0xfa2c2c9f9007d))) (q (q (w 0x13241e14237846e 0x1666538803e8787 0x67a134c269007d 0x11cc01f419f8992) (w 0x6000803e88e7 0xfa2d5c9ad007d 0x242401f40c98192 0x13de26484f68b5b)) (q (w 0xfa010c021007d 0x13243084125824a 0xc8e26483228b5f 0xfa264c4c90a61) (w 0xc6401f4531906a 0x5be0b7803e8633 0xfa0b5c16b007d 0xbac01f415f82be))))))) (q (q (q (q (q (q (w 0xd861b0803e85d7 0xfa0b9c173007d 0x1f3c385403f84b2 0x16d606d846284b3) (w 0x1d622dcc04d0f19 0xf0e1e187390222 0x143c33683c50eb1 0xa0426043c58e6e)) (q (w 0xd8c0e182f88983 0x143e05183f90a42 0x56c486816f0509 0x148402384211326) (w 0xbd20adc16312ba 0x113c15381c9033a 0x16ec42d89931172 0x5ec1fc815b0a1e))) (q (q (w 0x96c05b802d04ee 0x58c02380a31062 0x96c12e80470856 0x23aa016c0a302c6) (w 0xa044f68a5509ea 0x7ec45c82f90eda 0x9e429c806d1266 0x143c12f802d145e)) (q (w 0x11c0b1825b12ba 0x211c03c80a307f2 0x9ac190824e805b 0x267205bc09107be) (w 0x25c422415b808e 0x67606e81fa82df 0x20ba135c5630b39 0x9de02688d10056)))) (q (q (q (w 0x211403985630421 0xa0423181a9095a 0x9ac06642798232 0x36c06b88b700f2) (w 0xa04023802d04f2 0x16d441840cd8232 0x213c0d381a9004e 0x3361408047019a)) (q (w 0x19d206bc67508c5 0x1e41fc826b8a72 0x99c1a14279908a 0x36c3e882790d1e) (w 0x89c33b83f91062 0x3344228079005a 0x213c0d381a9004e 0x75c2b182130232))) (q (q (w 0x1cc1138677008e 0xb403e87d100f2 0x10d44ff4027819a 0x210411c40cd84f6) (w 0x10408886ce84f3 0x12cc37f42a78dc2 0x280435642f584fe 0xe1c0f542f98eae)) (q (w 0x188427643218e02 0xf7e016879e870f 0x92a0f6c3e503d9 0xcbc263422d845a) (w 0xbe43a34421830a 0x5760ae882e85f3 0x188430084cd09d9 0x88c11285750aa6))))) (q (q (q (q (w 0x12b6413846a8857 0x1d1a20bc4170e71 0x832259c6ad0122 0x161a005c20f0016) (w 0x263a107c35701d2 0x15cc0d04357876a 0x9fc10c82390b52 0x15242fb41a184ce)) (q (w 0x10de1318436899b 0x3e218dc1af0635 0x19fc375865f044e 0x8a414844ed80b2) (w 0x1ba42b5821089eb 0x1be427f868e8a1f 0x1cb453c870489ff 0x454087827f0f46))) (q (q (w 0x72c16845218226 0x114c22785a68a93 0x113c22a83c88ac7 0x41e01a81068ad7) (w 0x26dc4fa812304f1 0x43c228844f0082 0x1bbc2908113022a 0x7ac146831e84f3)) (q (w 0x12822b9c3d503e6 0x133c21a876102d2 0x114c227823f0c3a 0x43c08981150a52) (w 0x15ca2c3c1cb0a42 0xd9c1aa8927122e 0x161c3ae8469042e 0x1d34228844f0396)))) (q (q (q (w 0xaf429f876d0a52 0x44c08785910ad6 0x1a0a2b9c521022a 0x88411a821b00f6) (w 0x9722c3c52103e6 0x204405481071466 0x87c08c852104f6 0x161c1d2868300f6)) (q (w 0x1043b682bd0e9a 0x15ac29f85730a42 0x454089810f0b22 0x133c0e5821480f7) (w 0x1d8421a823f0c3a 0x1ec3f5816513ea 0x1144227853f0a52 0x43c2b5852108a6))) (q (q (w 0x1caa03dc1150226 0x158c2d182d90842 0xb2c3b084a1024e 0x8440398395055a) (w 0x48c2cb85c90732 0x27d411f827b03e6 0x12ec0168041136e 0x114c228844f0eda)) (q (w 0x15ac03d86ef0a42 0x454089810f0b22 0x484351407b8a7e 0xc7c1d282710d06) (w 0x1d341ed852103e6 0x1cf429f876d057a 0x44c087859100f6 0x115c0084107822a)))))) (q (q (q (q (q (w 0x20ec10b84a2824f 0xc7c2f2825f051a 0x49c3ae84690432 0x14fc3b684bb06ca) (w 0x43c22882a9089e 0x1cf41ed8113022a 0x41c29082bd0e9a 0x44c087859100f6)) (q (w 0x271c0254107822a 0x5943b088930e56 0xd5429f876d04f2 0x14c40e1852f0396) (w 0x1ec39e83db020e 0x114c2288455089e 0x164415e874d0a42 0x1ee08a8113021e))) (q (q (w 0x454298801103cd 0x115c03d82bd0e9a 0x1bba083c53f0eda 0xf5422b83e90022) (w 0x1484208873d063e 0x49e15e874d04ce 0x1d8421a84b5059d 0x1cf4093814d0942)) (q (w 0x14a418f841107aa 0x1484229844f020e 0x1c1413382bd0e9a 0x44c087859100f6) (w 0x41e29f876d022a 0x7441cd83a112f5 0x6ac24b8587063e 0xc941a481cb035a)))) (q (q (q (w 0x1aec2228455089e 0xaf43a685210e32 0x26dc3b0815504ce 0x14842298041130e) (w 0x43c2c8807b0e0a 0x14fc3b681150226 0x41c3ae84690232 0x14c2093c44f08a2)) (q (w 0x12ec0d0811503ce 0x1d7409387eb0dde 0x1144227853f020e 0x43c2c8807b0e0a) (w 0x1d9429d81150226 0x1e0a083c32700f7 0x248c1b0410f8a72 0xc4a089c4570992))) (q (q (w 0xe3c19541158352 0xe3c21780de824f 0x37e1c780de82cb 0x49e0b28049024d) (w 0x91c27381b302ad 0xb3c06b84870406 0x1d2c28680f90922 0x1bac3a8867f044e)) (q (w 0x9c23340d78eae 0x110c32f853f01ae 0x41c195835f0696 0xe3c3f482f10ea6) (w 0x1cc18b80570dd6 0xb6403e812706aa 0xf74063801a804f 0x17405f825f00b6))))) (q (q (q (q (w 0x8642d485e50522 0xddc1ae8029003e 0x15c197889d06f6 0xe3c3e5807b062e) (w 0x19d200dc0270a7e 0x6e03e801b0a7e 0x19d4490853909fd 0xd5403982110a1e)) (q (w 0x8fc2cb86f3016a 0x1744c9804080bb 0x12403e831700ae 0x9dc1a9883080bb) (w 0x35e4e3880f05a6 0x222c1ea81bd0421 0x1bc30b847b018e 0x72407e806d0482))) (q (q (w 0x9dc45c8831021a 0xcbc024831700ae 0x11ec033410786be 0x232410c81410b52) (w 0xcfc0838041025e 0x110c26a835f06c2 0x18d4089811901ae 0xc5c02b805d08ae)) (q (w 0xe2c03e812700e6 0x7c015807b0092 0xbbc178802905ce 0x6e00d802705b2) (w 0x6a00fc2f90e1d 0x37a00dc1c700f2 0x200dc01b01b6 0x1ec155402786ca)))) (q (q (q (w 0x17603d879a8053 0x2392033c07b07e1 0x1ec08b40d780f6 0x41e03d83b681bf) (w 0x1072089c07b07ed 0x1ec1a6411780f6 0x4be03d891e824f 0x16120a0c07b1345)) (q (w 0x1ec537415780f6 0x68603d826882cb 0x3220dec07b0381 0x1ec47340c980f6) (w 0x70e03d823c8383 0x6e20bec07b02f9 0x1ec17241b980f6 0xfe03d803e838f))) (q (q (w 0x16e20b9c07b02e5 0x1ec43d41c980f6 0x74608c846c80f7 0x79e14d829d12f1) (w 0xa6418e81550921 0x85637d827f053a 0x85e1fa801b0b01 0x172c0a6800f0329)) (q (w 0xa6414b82730922 0x14fc391400f853a 0x9a629d8724847b 0x8f2007c281001d) (w 0x6540c2804f040a 0xa6414b82730b96 0x6a40df86590502 0x36c4c2400f801e)))))))) (q (q (q (q (q (q (q (w 0x1c8c11482050422 0xd40c781930a7e 0x12442e5859b032a 0xa6414b85130472) (w 0x82423b8281053a 0x1f72007c713001e 0xa0411c859b03a2 0x11fc29f8723009f)) (q (w 0x5720c2c1cb001e 0x146c283415d8372 0x13c0c68471051e 0x1c8c3ee84930452) (w 0x16a4314859b0c0a 0x8e412184910a7e 0x122c14e82990432 0x82423b800f0502))) (q (q (w 0x6361cc8216809f 0x61406f815d009d 0x72c0f1853b0e4a 0x41c10b404f801e) (w 0x1c54490871682bb 0x129c0c2c5430e4a 0xa64248814d0a76 0x13c140829b053a)) (q (w 0x18a40c68508809f 0x8a427281e70c82 0x14fc29d87230e4a 0x2242027c04f001e) (w 0x16423686790232 0x130c0398079068e 0x7244e581a9037e 0x13c10a82b704ee)))) (q (q (q (w 0x99c27a400f801e 0xa41c18318809f 0x10f423e85e10792 0x14ec3cf8184831b) (w 0xa6c14c802d031a 0x616007871d0412 0x5340278303049d 0x134403c85b30ab6)) (q (w 0x2b425586790bbe 0x99c1ed81c5027e 0x14ec39187170e4a 0xa6c14c853f0a86) (w 0x10f40ff871504fe 0x1bec104800f0e3a 0x1394167400f830a 0xa043918725015b))) (q (q (w 0xa74007853f0a76 0xa74056400f8536 0x248438a40ad8536 0xa6c14c80790ace) (w 0x19e41cc853b0e4a 0x1c8c2a18717074a 0xa6421141858a7e 0xcd432c418d8536)) (q (w 0x25742638149037a 0x13bc24e849b0e26 0xb3427082ed0592 0x2841ea811307e6) (w 0xd8c14c829702e2 0x26c40486788143 0x1bec133848701d2 0xa6449087150142))))) (q (q (q (q (w 0x1c941ad86990536 0x150c38b853f030a 0x145449340a18a76 0x248438a836309de) (w 0xa6c14c80a1087e 0x1c942a187170a7e 0x1c9411480ad0a76 0x14fc29d82810e46)) (q (w 0x134a007c71f001e 0x150c38f40a18906 0x44e03e8598815b 0x6320a4c00f0dca) (w 0x14ec392811100c6 0x150c38b81490e2a 0x6bc17e40638e3e 0x23dc1cc83f90d96))) (q (q (w 0x36c0778659066a 0xa5c2c780d3006a 0x3c372807d0532 0x6bc16e4111812e) (w 0x15c389804d0d96 0x36c2c780350222 0x25c06980ef0cb2 0x1c5c00786e500fa)) (q (w 0x1bec53c86ca8223 0x3c372827f0506 0xa6c14e80a08293 0x18e0a481cb00c6) (w 0x121c13882690e3d 0x1f4031821b0442 0x44434c80e30292 0x2b438b800f0dca)))) (q (q (q (w 0x18e15a8028801f 0xcb2050ca790e15 0x2b6285850909ce 0x812071c3a503d5) (w 0x1e04379866701d6 0x6ac0f7855281d7 0x7dc10184870462 0x3c07482270626)) (q (w 0x44606e818081d3 0x5260f583dd0e85 0x1bcc3c0804f0e15 0x22ac06c404f8f06) (w 0x121a0b8c43d1162 0x151a0c2c2830a6e 0x1c2a01dc00f0076 0x6360a6824704ae))) (q (q (w 0x7bc358803b0336 0x83410281cb00c2 0x2d43c085370422 0x1cc43b186bf0de6) (w 0x9ec408823f0b2e 0x6320c9c18504be 0x151a0c6c1cb04be 0x1dcc0c68289000a)) (q (w 0x2d429b821100c2 0x165c05381ef0d62 0x8143b18185047e 0x1afc3c086f30316) (w 0x2845464005801e 0x10fc0ff406184fe 0x67c05288448143 0x1b8c02b831700fa)))))) (q (q (q (q (q (w 0x15e3eb828104fe 0x15c089853905e9 0x804140827f0dc6 0xa0413f86e30e02) (w 0x15c2a1806080af 0x1294140827f0dc6 0x1f5c140827f0dc6 0x14fc26686de80af)) (q (w 0x97c1aa83d500c2 0x940948961079a 0x70c2c782a70dc2 0x72c27d810b0196) (w 0x29cc456802d0282 0x18602b828300fa 0xee43f0806b05ad 0x274c1f6806701fa))) (q (q (w 0x42c0a280bd0176 0xf409882df0252 0x32c0a1858f0162 0x29cc456802d043a) (w 0x5c030805700fa 0x18648588ca802f 0x5e02b801707bd 0x5c490405784e6)) (q (w 0x97c07785a080cf 0x89c02984870f9a 0x14e3798399002e 0x14c33385270745) (w 0x1d4c3448a4f044e 0xc5c02086f30732 0x2e40a44053802e 0x1d4c02981210d52)))) (q (q (q (w 0x121a029c0170732 0x23f2035c01704b2 0xeec2b340a78316 0x16a424280408163) (w 0x2f600b82190326 0x94a065c017095d 0x862098c0171192 0x1140684141802e)) (q (w 0x5c0f540d181e6 0x516077899a8287 0x1e0a0c6c7c305a1 0x5c0cc41b98a7a) (w 0x65e00b81968333 0xa4a0cdc0170335 0x5c10841bd802e 0x70e00b8290837f))) (q (q (w 0x84a0e2c0170419 0x3c44041c9802e 0x78e00b81f283a3 0x80a0f3c0171201) (w 0x5c11941eb802e 0x7ce00b823883df 0x90a0fbc017047d 0x5c13d4201802e)) (q (w 0x83600b88928407 0xf9a108c00f0aa1 0x3c2e04213801e 0x8660078546842b) (w 0x21c2119c00f1361 0x5c09f4239802e 0x10600b8040827f 0xac211ec01706dd))))) (q (q (q (q (w 0x3c2f6423f802e 0x91e00b87ac8487 0xc52127c0170595 0x3c45d4253802e) (w 0x9a600b89e884af 0x25d2139c017063d 0x5c1a14277802e 0x9ee00b834884f3)) (q (w 0xef213fc0170821 0x5c1e54281801e 0xa3600b83fe8507 0x118a059c0170165) (w 0x5c235428f802e 0xa4e00b8a168523 0x124214bc00f0751 0x5c2794299802e))) (q (q (w 0xa7600b84ca8537 0x7c2153c01706cd 0x5c1d841f1802e 0xaae00b84a88553) (w 0x202158c017090d 0x5c1154081801e 0xaf600785608457 0x15ea0e3c017038d)) (q (w 0x5c11842c9802e 0xb2e00b859e8463 0x160a167c0170afd 0x5c07342d3802e) (w 0x3c00b846e81cf 0xb7600b84b885af 0x3e007801703a5 0x14120e9c0170491)))) (q (q (q (w 0x5c0f64249802e 0xb7e00b84f483db 0x136a172c0170641 0x5c06642e7802e) (w 0xbb600b8886819b 0x2a178c017083d 0x5c071400b802e 0xbd600b84ac81c7)) (q (w 0x522074c01701d1 0x5c0274149802e 0x64e00b8192809f 0x43a002c0170009) (w 0x166c0df401783ce 0x1bcc02080b503e6 0x1bcc113802d021f 0xdfc26f819285f3))) (q (q (w 0x101c24b86a901ba 0x118433381cb0866 0x10405a8481038a 0x1cc1ca82ad005a) (w 0x1bcc3b9822705f2 0x7cc2cd81410b52 0x55a17cc1f70bf2 0x90428b41578152)) (q (w 0x3244e983830216 0x1e0408781070a72 0x97c05d8227027e 0x129c2aa895d0d12) (w 0x1d4c016807901aa 0x55c03982cd060e 0xf3c1ea83d3004a 0x157c2d686f306c6))))))) (q (q (q (w 0xfc17c40a98152 0xc1c344807b05de 0x28c03c889912c2 0x55c054836300fa) (w 0x11d420386a8807f 0x18203dc68901ba 0x8d4147802d0146 0x1ec34483b30f02)) (q (w 0x5042d44061876a 0x168203dc1630166 0xac4098825f01ee 0x2a634486f3044e) (w 0x1bcc113807b0082 0xdfa059c68908e6 0x14f401780fb0836 0x17742d9825f0082))) (q (q (w 0x7cc158807b1196 0x1bcc29b820500ae 0x9d420a402f8f02 0x87c2d587d308ca) (w 0xbc10481e5046e 0x1de401482e10a82 0x1d0c22b8171056a 0xe4c1af8355072a)) (w 0xfc39880b300c2 0x5f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,121510666289266),(1,24846642993039092099235815724867576661325478240270),(2,9150666050926557913120),(5,767611684168065468537604784168),(7,168799163856272483143475468774585410043938),(8,126456119107681),(9,136355549806775),(10,109963579097225),(11,9187559465950347198496),(13,14161666199),(15,856729468851422489244722987090),(16,102816619053134),(19,995415378645115086),(20,14228750536),(22,1532079),(23,594281042625027954293359919136),(25,1117019163707261025),(27,102265117949968),(29,14351922699557398528015),(31,131956093706354),(32,1425454),(37,1035941726299537583),(39,96723363845208145057464352),(40,136355549470817),(41,594278926746638751258419511375),(42,299616551934913580619228512281),(43,428),(44,123155504037921),(45,9150566928848098377817),(46,14564294809),(48,1080987620191199382),(49,127007821758663),(51,563003285842837578),(52,8486511180284925698087),(53,1080966175619743776),(54,1490998),(56,1585320401323098144),(64,3166841946426044148029137236295895989476368410),(65,1135026963334570077),(66,990911227651121309),(67,12282208401),(68,7859263322892843270280),(70,129361814882669232803545114),(73,12765583798203610259485),(79,85772108693537),(80,8634112174819372351602),(83,1035928531555762223),(84,72543851053984115857940512),(85,1558361475721682970),(86,62476170258210127769589112657001414690),(87,10268844174),(88,1121516714007380082),(89,8855450568111281815584),(90,1080990366620311591),(91,940939013525403961419945697309),(92,131956428996641),(94,5030631863957349580148580096081952),(95,1585320401323032608),(96,66498742218954119836795020),(97,27808651491857247890653213),(98,481917599077490714),(101,32989040082969),(102,517973337956999210),(103,100615851294873),(104,932329795529916561),(107,15101272268),(111,12081004712),(113,544988887400054809),(115,436897547668365329),(116,2028481148238765635688335702958102),(117,9150666024535729119280),(124,30789479956497),(130,3652689537967054798854),(132,14905419600110310195234),(134,131953543487632),(135,8855473083362115518486),(136,1441184320109912089),(137,14698340466),(138,97313289068569),(139,13691830425),(141,9298140883638609731611),(142,129206173646957),(143,13208413748962376736809),(144,12550643865),(146,842273745968218226),(147,123709286916241),(148,120409141239991),(151,842273747646120104),(153,11806479189566281744401),(155,11745304721),(160,413),(161,53332488683552),(162,96217804783761),(164,8855418993431571333149),(165,1558295504352788506),(172,52174531574135881641439197620817240110),(173,129208052793519),(174,136904701501644),(175,129208119681138),(178,15503843478),(181,4949190222939810386570681757663261),(182,12282380345),(183,11745337494),(184,129208119640178),(185,8892371076209278574706),(186,132503365976118),(188,1504246261309063182),(189,1286289),(190,98967926169768),(191,91277847448039477437923375),(192,1441184320109936669),(193,1504246261309030414),(194,9150666024530091565088),(195,132503634182202),(196,1067464173972308110),(198,6752183903911110189082),(201,74962256289203565623631904),(202,1504245711217672206),(203,1360113478899417102),(204,1360113478899384334),(205,1360112928808026126),(206,10469253145),(207,1035947774888296563),(208,1013424829016227954),(218,247603725700719154157431570448),(219,14698537110),(220,16107970684),(221,10335994001),(222,175925887369248),(223,1396146674501730326),(224,123709890961565),(225,175925887434784),(226,1396146674501828646),(227,71032730763038616089059383),(228,1396146124410372118),(232,264949393471234821048244518918),(233,481935193277063238),(237,282280555164959807612756787240),(238,2312442301262406305528384630046738),(240,91282754466637057448337422),(241,563016481593032760),(243,563003285842886688),(244,11585118260682304167978),(245,30790016974870),(246,4612231017210728374301),(247,66528238829624),(248,65894057930196371574030368),(249,432),(250,1080977169930641423),(251,420),(252,8523229028602338467990),(253,1277980),(254,100615582785678),(255,1017933924792713330),(256,416),(257,424),(258,66524144861216),(259,53330273763357),(262,481935743771099215),(263,123155772538913),(264,222653386473478),(265,307039356319764441765379637276),(266,1837523629186318408),(267,15503917263),(268,213857293451270),(277,544999332492271641),(278,6369290704535133238451958136061979),(280,25841274978329),(281,63140865398124028221031242144504447048),(284,4612208486565724749856),(286,1441220608355901472),(287,53332220182560),(289,299613227610234533879222730786),(291,571996609764109550677930729494),(292,1012672735531866478068896120864),(293,1414163272303001642),(294,1414163272303001626),(295,517972787932479526),(296,517946396431958042),(297,53332488618016),(298,846779545692618803),(299,14942425704640249831496),(300,131953878859837),(308,67706708771828323725033504),(309,139100435972153),(313,563016481593065532),(315,409871001766641678),(316,4026925088),(317,26391433527334),(318,1085496716369961130),(319,563013731606028348),(320,4237311745521495003116912528462460427499331618),(321,66527433523256),(322,138554237534383),(323,6369300612288459218998474782474287),(324,463901001343385614),(326,563003285641101341),(327,3758489632),(328,96722330548270654896406560),(329,1441218403963764753),(330,940939013525403965817992208413),(331,36271464338120168576712728),(332,58830449360938),(333,563003285104230429),(334,76169927396920719559032864),(335,15100805273),(336,12322888955985366491143),(337,12323397903429954830415),(339,63779392602162),(340,9150666008039900545056),(341,1080959577744703520),(343,3383355),(344,4026990624),(350,1010265462141132823407404638240),(353,31738066265495212992593954),(355,68723436568618),(356,7870322672225898957079418149060642),(357,1080959577744670752),(359,96723215838844014482128951),(360,32989308665882),(361,4612167936026800947247),(362,129208053096635),(363,2535548817782980834687064454963226),(366,53332421509149),(367,1441218405239021600),(369,15772385499),(370,67707889516590669651984416),(371,563003285842821152),(372,1085496717511073962),(373,69823804848835749483831410),(374,11142315338119445266446),(376,4026990640),(378,792356586808438597562869219360),(384,264946674421302480245042307086),(386,1035941725963935904),(388,113813212414094),(389,36574286124865180886564896),(390,1008892086827352125),(391,72543814313632103021019278),(392,129206643695786),(393,53330005327897),(397,32438747373585),(401,119861331779699),(402,481918149437308975),(409,15100739608),(413,1441220604195176480),(414,68726725247035),(416,5111746643766496111482519551737903),(418,3514641),(423,1040455772025569327),(424,39881302521181481559271841915175305356),(427,15101214873),(428,463901001410535438),(431,14295916658),(433,14698569842),(441,6369444173129812637842476311650351),(444,96723215973965194959642656),(447,96723363809133159824875552),(448,123707608768662),(450,130872972157180921396854798),(451,990463861641951598581708652594),(452,68723436552224),(454,15033671713),(462,62476170260686007257792003055032827938),(463,32989308600346),(467,1286297),(470,871584748658467005220858331168),(471,120407060586646),(480,517946946456313882),(481,623996741465770981068261556284),(482,6774948800129883323955737816694798),(483,7140032177226632345236223594078240),(491,14698094737),(492,12986944727088460570656),(496,1040456323056697551),(501,123155839647777),(508,12282355866),(512,1945599024791339022),(513,124258908258418),(514,31738066224962816346284066),(515,102814874517649),(516,123155772473377),(517,1040455772629549103),(521,12987052816778052313120),(523,8265123215508995792923),(524,1630361895557636173),(530,1008885487811043375),(531,14698127513),(533,4126125166683064173639764228620411048397471778),(534,1558330689396105298),(539,33798608172834084806772845579677294219875745857570),(540,194621209362531),(541,194621209395299),(542,129208120270962),(543,15705358563),(544,87971266240657),(545,15705333875),(556,129207382007965),(557,1116971880478548015),(566,127558852665510),(569,12550856818),(570,131951597060129),(572,1621361843598065704),(576,30789479899153),(580,9150666051479267827862),(583,11806479223651947511833),(588,1116994974383554617),(591,120407060586638),(595,120409074057386),(600,32947139636544433371283490),(601,9150566931048664883227),(603,2312442300355490579888528234397719),(606,15100780694),(607,132502896509073),(608,66524480462880),(610,132505044115611),(618,134705409843314),(619,114363102445713),(620,124808731189362),(622,134154512908402),(628,931007081019835655304376189044),(629,13724918087124272185396),(630,8264961083726608728111),(632,13318999609771288756258),(635,1058448728984338547),(636,15772123323),(641,118760544854169),(646,8634112177563386011744),(649,3506223),(655,837770147146154099),(659,1080987069696835665),(661,136355548438583),(665,702640715096104976),(666,15100993681),(667,136355549462585),(676,98410317701146),(677,10738679961),(678,14315123789751604543522),(679,1017928976990388338),(681,15089887040847405711394),(682,120409141239978),(683,11806479223651947700256),(684,100616052613262),(685,3547451),(686,138550948626493),(687,14698242162),(690,3186971),(694,3514653),(695,9150404798711757217846),(696,14499591230488700059682),(698,14794739135668052885538),(699,50031738830877),(700,3187043),(702,10884029392041627942946),(708,1035941725963935914),(709,3547439),(710,13960339606),(711,12282183822),(713,129206509420719),(714,1135033560404377661),(715,3449143),(716,14698070130),(717,3547447),(718,11437499272096421175334),(722,10738671761),(727,842273197286178931),(729,3547457),(731,13892821137),(735,11585118278274758623261),(740,3481935),(741,3514703),(750,3514715),(757,1310870),(763,13651153631026661179442),(764,3449191),(765,11585073225236054728730),(770,3416427),(778,8486340044054076768371),(782,3449203),(783,123707340300430),(789,14020088512500852293692),(826,136351656902713),(834,9150621011629736509529),(856,14315123789751940145186),(873,10738704526),(969,1117024664016846937),(983,1441184319573041169),(986,3383611),(988,72538648572195291275821096),(989,3481959),(998,1080983767806124125),(1005,123705125642382),(1006,1396182408629731366),(1007,1441220604195176496),(1008,14027399318),(1014,132506184548448),(1016,15100756121),(1017,1135030266030686301),(1018,138548062683182),(1020,1441184870067208224),(1021,3514721),(1023,37782510941179011878223904),(1025,3383643),(1027,3416379),(1028,10537353369),(1030,8265082711149895884847),(1032,3481903),(1037,1040432681274695830),(1041,3416445),(1043,1117015865104793657),(1044,113811198787734),(1045,13892845725),(1046,13893066912),(1047,113811266068650),(1053,12617998514),(1057,1135039063399309484),(1058,11745312918),(1062,2213825487468333629454),(1063,11812593830),(1071,114363102314671),(1072,129206173802669),(1074,1080987070167130256),(1079,9298154412583192723617),(1084,102816753819802),(1086,15101305039),(1093,136349642858551),(1104,9298086833846011830353),(1105,13208332681418425950255),(1112,15772434575),(1113,11806461172968749006865),(1115,11745362077),(1118,14020088505352482938909),(1124,131951059410991),(1153,10738679953),(1154,8265123242997524987979),(1157,15100756113),(1163,14094090329),(1165,1080957378722119729),(1174,123153624793184),(1175,127007687565462),(1189,14905419600110645796898),(1194,13893034138),(1203,13892796566),(1211,1135043453861175351),(1215,129205234262173),(1222,120960977207450),(1227,13960339627),(1241,11437499272096421175318),(1242,123707608768654),(1245,1441220604195110944),(1250,113809990828177),(1252,129206576603278),(1254,1058460275534569670),(1260,14698152081),(1271,126457931743382),(1275,9150620988537844391975),(1277,129204428857489),(1278,129207784308911),(1282,108807751456825608640258088),(1283,108816532174561988472799270),(1289,103366643802269),(1296,129758144454826),(1297,9298140877039728304144),(1298,138554572505149),(1300,123617277286604795088936994),(1303,139100771704989),(1311,1612413468081176614),(1316,108203104088588605979025455),(1317,9150639005135377129515),(1318,1080992565912002603),(1319,131951596675105),(1323,9150422813660022513722),(1325,9298275989428407902297),(1326,9298275991627162722397),(1328,1135039057962475613),(1333,15772287183),(1334,12282232977),(1337,1499296),(1338,9150512881256066572303),(1341,9150593952648576835612),(1342,15975362285431414972430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xae43f080f50861 0xe5401f8001005e 0x12017c0b300c2 0x8402580410a82) (w 0x1840178317042e 0x1040d481a4805f 0xe0407086a880f7 0x36c21881270cce)) (q (w 0x2cc43e80008167 0x1841c9835f005e 0x484527402f807e 0x8ca030c7530172) (w 0x1e0c1ed8067091a 0x13f400b8539058a 0x10cc0e38779000a 0x17e405a846108be))) (q (q (w 0x8040fb80411046 0xa4379804b05ee 0x85c15980210ee6 0xfc3a18763062e) (w 0x2ce15680610ea6 0x74c3e684070a4d 0xae40b88779041a 0xab43a9803f0e86)) (q (w 0xd541af80b30e62 0x2e61c9802f072a 0x1de450987cd0419 0xb7c05e804104be) (w 0x1bcc29b81930b66 0x1d0c3c0805103e6 0x5a408e40bd8e62 0xb6416d87790466)))) (q (q (q (w 0x804033820d1046 0xf6c27e83550ec6 0x2f400b85390f06 0x1d0c05c82bb056a) (w 0x2cc39880610ea6 0xe541c9835506be 0x14a033c03f005e 0x1e0c04e8a2f024a)) (q (w 0x1d0c0a481e70d52 0xbc0308753007e 0x14e39880670732 0x1224497835f07c1) (w 0x140258040813b 0x14c18b8021013a 0x1d0c0338399002e 0xbc0308753007e))) (q (q (w 0xc5c010804a800b 0x100c1568a3e802f 0x7241dd81cb0722 0x14dc2cb85f90d12) (w 0x43c05a81f7044e 0x1cc3b980170082 0x8437980050036 0x1e40024017862e)) (q (w 0x8ac2888780805f 0x137408c84e308da 0x7ac2cb81cb037e 0x89c10b839903ee) (w 0x6c039802f0d12 0xc5c01086f3000a 0x242c23a4017802e 0x1403c80a30152))))) (q (q (q (q (w 0x1a22017c02d0082 0xbc3a980e900f2 0xfc3a186bf0ec6 0x104379800500e6) (w 0x1f400b8731005a 0x6c1e94005800a 0x5e17780a5036e 0x8e200dc1af0711)) (q (w 0x54045402f87ca 0x561ba837b0112 0x1bc438485570ef5 0xe40cb403f8efa) (w 0x25c2ae404b835e 0x187421540538146 0xa3c21a82630f76 0xe2413c820303ee))) (q (q (w 0x1afc3b18779040a 0x19e09b804080c3 0x332044c43d0a9d 0xb5c13c400f801e) (w 0x59c510408b84e2 0x6242968842813b 0x27417980a5008e 0xb0414b409d85c6)) (q (w 0x2ce0fc881a8153 0x1c3c52b80550ced 0x5e417d825280ab 0x2e602b85cb0662) (w 0x30205ec123037d 0x6fa060c3ab0382 0x1cc0df40c980d2 0x37612b8108819b)))) (q (q (q (w 0x1d443808a7d03e5 0xe54191839681c3 0x69c0a3817c81d3 0x276404f40f5834a) (w 0x263207dc0db0a96 0x36c05280fb07de 0x36c4ec805881f7 0x102202cc0fb084e)) (q (w 0x36c02c820f0882 0x102202cc0a501f6 0x3ee06d820f0b4a 0x540144107871a) (w 0x36c08b83930566 0x27a00ac05d00f2 0xa6206837706ae 0x2084c0e50cad))) (q (q (w 0x19b4133882b04e6 0x36c1ea80e50cd6 0x5401340018212 0xfec000833306ae) (w 0x35c2a084310052 0x302000c0db0a7a 0x10c41da80970062 0x27a00ac0db07fa)) (q (w 0xa606d8027853e 0x601480150001 0x10a4404854306a1 0x25c41586d30032) (w 0x36c013800101b6 0xcca000c10700b2 0x41c000817b033a 0x5403c87da802b)))))) (q (q (q (q (q (w 0x6000803d020e 0x95200ac85f0081 0x1cc17881eb04be 0x4069807d00da) (w 0x1f4036822701b6 0x1e419980db01a6 0x35406988c90046 0x10406d80a31216)) (q (w 0x662a18001005a 0x4841f5402781f6 0x60008019004e 0x1e0038009049d) (w 0x6fa004c2670195 0xa2c0ac40198232 0xa621b81bc804f 0x16a41c480270675))) (q (q (w 0xc610088070282 0x16608080ff0335 0x2a04fc0f51035 0x68c020400b8afa) (w 0x4b4059809e8183 0x2ce11a8110813f 0x14ec110855d0561 0x9bc1ce40d782e6)) (q (w 0x1e2413385fa81b7 0x155c39b40e58dee 0x3d637e87350dce 0x1c3c24c81e30e21) (w 0x40613382b081f7 0x102083c53d009d 0xf8c05f409f813e 0xf9413941098662)))) (q (q (q (w 0x42e38886970aba 0x4461c482050df1 0x18a41d0826d01b5 0x1ad40a080fb0562) (w 0x1c3c38884e50932 0x36e38086e3040a 0x104c10a839b0579 0x99406141178212)) (q (w 0x5dc24a40c387ba 0xa14020411d82a6 0x49e4fd80408243 0x2722098c36313dd) (w 0x112c291413f8342 0xc43be4147889a 0xb1c3bb41498ebe 0xe541ae806282af))) (q (q (w 0x117202ec05d0726 0x149a031c449088e 0x4de1548253026e 0x1d0c3c180b70d51) (w 0x156c02b85dd0e16 0x2de0a0863703e6 0x22f20acca5705c9 0x295c073416387ca)) (q (w 0x5ce33b86570dfa 0x193c53d80e70d35 0xf941d640e78cde 0x39e14e80e714b6) (w 0x1c3c3c482950e8d 0x59e0b3804082ef 0x1020bcc1a50081 0x11c020412d825a))))) (q (q (q (q (w 0x10e0218040808f 0x1852026c04d0081 0x213c020417d8316 0x67641480408313) (w 0x1020d1c4c50081 0xfe402041a593fa 0x6de4228040834f 0xaaa0e0c82f0081)) (q (w 0x62c16541c78316 0x78e0c582ea83a7 0x1020f2c5890081 0x22dc02041f9897e) (w 0x83e2c98040841b 0x1020adc15b0081 0x5bc020402d805a 0x5160a2804082df))) (q (q (w 0x102087c18b021d 0x4dc020409d813a 0x35e06b8040826f 0x1ea020c3050081) (w 0x166c2ce828f0232 0x3b4415407b83e6 0x56e104815a8317 0x74c10ac17b00d5)) (q (w 0x40ad82290457 0x6a40e042338f02 0x14ec11941c1829a 0x67211bc5450467) (w 0x4640df8073012e 0x6a42cd855d02f2 0x8cc10281f30562 0x228a11cc04d0452)))) (q (q (q (w 0x167415685f50876 0x17e4130832b0aa6 0x1140d581ad0b36 0x7cc0fb82b10696) (w 0x3e4091866d040a 0x1c44362876f0eee 0x5ec2ae42418452 0x40407c86570562)) (q (w 0x8cc24582390482 0xda11bc229046e 0x157408b82490366 0x8140a082b10bca) (w 0x1ad438187110dfa 0x1fd403d41b38452 0x5ec33142398452 0x9260bd866c8483))) (q (q (w 0x3e4158855d04ce 0x8a411981b302b6 0x4043ac41b3846e 0x8cc11481b30e02) (w 0x20405f41018002 0x6c419c80dc8367 0x3761c4823f0286 0x1d1c3358043093d)) (q (w 0xa340f380dd0d5a 0x60a06ec76b0d86 0x3439a845f140a 0x63c039810501a2) (w 0xb1c0e4808f00be 0x281c21d81d70782 0x6ac2bc85710bfa 0xde411282230592))))))) (q (q (q (q (q (q (w 0x1b0c10482b10712 0x5042d482670ed6 0x172c0f9859b0b16 0x40fb85f900ae) (w 0x27dc0a085a9059e 0x1e243ba826702b6 0x8cc080870f0eae 0x13c2a1848b0412)) (q (w 0x8cc10481410b52 0x41629c81018002 0x60e2268447099d 0x18740c180310f05) (w 0x414245823383ee 0x34211bc70b03ae 0xf043448073011e 0x99c00481c9038e))) (q (q (w 0x4141048783016a 0x7cc2cd870b03ae 0x58c1ed809481a3 0x1594258805f067a) (w 0xf040d581ad0446 0xcec16481c90212 0x2d439882670712 0x60c06887830d7e)) (q (w 0x18dc2c5859b0c3a 0x7dc0eb85a90bca 0x1d4c385814103e6 0x4142458209046e) (w 0x17e08085410002 0x2434480790161 0x1c2c02f81050f06 0xb04140405f8202)))) (q (q (q (w 0xb9c0f383db06da 0x1afc3b1874304fe 0x1e0c13383890676 0x2560a086370b52) (w 0x252058c4b10679 0x56c3a9870b00be 0x40808541020a 0x7e202fc1010a7e)) (q (w 0xadc107409581e6 0xe9c3c940d180be 0x5ec2938753047e 0x149c3e682528203) (w 0x19c33a807a820b 0x40417a81050086 0x1c2c04e82af0b52 0x83203dc0d10412))) (q (q (w 0x14ac158409d81e2 0x1ec29e809d0aba 0x4d407f800a80f7 0xa3c2ce826304c2) (w 0x60c0f9859b0562 0x2e0eb81f70c3a 0x88c01386c30051 0xc40058229044a)) (q (w 0x16a42ad861d0306 0x75c15781f303ee 0xa6000807a804f 0xcd437f80170df9) (w 0x295c02a830b07b6 0x1c040bd8657074e 0xc610484990e1e 0xc42ae802f0d2d))))) (q (q (q (q (w 0x126429d871109ca 0xa410487010e1e 0x16c43fd83c6805f 0x122c013802e8063) (w 0x150c000805f08ae 0x232407540278052 0x8a410482150ea6 0x41a014c781004e)) (q (w 0x1c2c10482af0b52 0xdcc3ef40298052 0x99c2d9859b0ab6 0xa60008028805f) (w 0x82429d80db0e1d 0x157202ac05f08ae 0x155c459807b8492 0x9c29d80d185be))) (q (q (w 0x36e02a82af0b52 0x1e425982e900b9 0x19ac167814d02f6 0x3940998267058e) (w 0x36c3ab853b0f12 0xabc0f985a90ab6 0x17c104805503ae 0xa2013c029004e)) (q (w 0x135a013c0270a86 0x401340298696 0xe3c3c98246804f 0x1cc03c80890cea) (w 0x9c21e820902e2 0x454346405580be 0x1e40d28055125a 0x10f429e853b02e2)))) (q (q (q (w 0x15628c802700be 0x17621e81e302e1 0x9c104805f00aa 0x22621e812080ab) (w 0x82402f805500ba 0x15629c8027804e 0x8ca06dc0a507a1 0x122c38580e583ae)) (q (w 0xcbc53540eb80aa 0x15438886ff05ce 0x1aa40bd81c681e3 0x1d0c3c185bf04ce) (w 0x3c40eb81f30ab6 0x3c600080550ea6 0x53c0d682230161 0xe2401783db0d7e))) (q (q (w 0x1d0c3c183d9058e 0x1d4c38581d70e62 0x17940f980550916 0x392017c0f10282) (w 0xf5c34440b18916 0x99c0588009038e 0x15602a870b0f06 0x14fc02a802f01d5)) (q (w 0x9c2a08001004e 0xbc29c8088805f 0xbc02e805f004e 0x9aa013c20900be) (w 0x67403989b300f2 0x7940a68251011e 0xbe0f9859b0412 0x139c209811d0f71)))))) (q (q (q (q (q (w 0x1e040308731023e 0x5042f281370832 0xda410086050bf2 0x1dcc21a84cf09a6) (w 0x1d4c0eb81f70c3a 0x5ec29340558ef2 0xbc29c805480bb 0xa82017c70b004e)) (q (w 0x6d410c82bd0582 0x154c1b480650f72 0xf0411182250a9a 0x47408484d3099e) (w 0x1cc421a82670676 0x1afc3b9878300c2 0x172c0a085e50b52 0x60c100860500ae))) (q (q (w 0x5c0a481f70c3a 0x1c2c013802f03ae 0x43403740558ea6 0x5e4432830f018e) (w 0x46400a802b003a 0x62c0a280730392 0x23c12f855d033a 0x7940a682510496)) (q (w 0x156c2cd8209009a 0xbc38581d703e6 0x2dc02e82e6802b 0x540a487830e86) (w 0x1c2c013802f00aa 0x14f400ac0010ea6 0xbe2a0804e803b 0x16a416f822d0781)))) (q (q (q (w 0x9c0f9855b0282 0x74017404f83ae 0x540a085a90412 0x7641c340158002) (w 0x1de200ec1d10aea 0xa2c2ce402f804e 0x75c192812302fe 0x1c2c017877300ab)) (q (w 0x540f9859b0b16 0x55402a8156802b 0xe9c356402f83ae 0x8a4027888b04ca) (w 0x14e4005c4570016 0x5600080150e16 0x11c0d4814d0181 0x75c3c18389058e))) (q (q (w 0x56000870b002a 0x1e04102817b1191 0x8240c282650d52 0x15638580150a72) (w 0x1de40aa82c70f05 0x5438581d700aa 0x13aa00ac001004e 0xc240ae405586da)) (q (w 0xf8410b405d856e 0xa941f0840a80bf 0x90a030c15d042e 0x62032c2ff06e2) (w 0x6a40b7818900e6 0x7cc102806b0b36 0x8ac10485370f02 0x400cc2090a6e))))) (q (q (q (q (w 0x2261dd821680df 0x1e0c058c53900dd 0xcdc1b687b8816f 0xa6c29281b10582) (w 0x1aa45308667051a 0x824020818b01e6 0x88c1c482670c6e 0x5042d4833b044a)) (q (w 0x2c405b80090d12 0x149c17340418e16 0x1040ff80670e86 0x10fc05b80090d12) (w 0x9c38580150412 0x10404486888083 0x1c2c05b800900de 0x166417387428083))) (q (q (w 0x10403380790a4e 0x2dc00a80090d12 0x35200ac7530e16 0x1a2401a808f01e6) (w 0x24144839f038e 0x1dcc3c18a4d04ce 0x9c00a80b10e16 0xec04487308083)) (q (w 0x754105819b0d62 0xac42c58689039a 0x1afc0f98009058e 0x293416982670ec6) (w 0x1c2c02087830ef2 0x9c00a806f0162 0x400c85410002 0x5601d82ec8013)))) (q (q (q (w 0x5200cc2090141 0xc9435881d50416 0x88c0f9858b04f2 0xee29d8008802b) (w 0x42a020c4f108f1 0x3ec3808a57074e 0x19e01d82090e1e 0x13c13382390f11)) (q (w 0x42a033c03b00ce 0x1c3c38088b3006e 0xfc033802f0076 0x162c0a085a90412) (w 0x9c01d81f30b36 0x150c00080090a7e 0x14740f7402f8012 0x15741d38a5704d2))) (q (q (w 0x824387849905be 0xec38881410b52 0x2429f80378e02 0x1be2a1800880cf) (w 0x6b425b406780ce 0xa3c0e281bf04da 0x166c0a085a90386 0xbc00c408983e6)) (q (w 0x1940a14019804e 0x296c2748283047e 0x98c2ae8261074e 0x1ddc3c4822905be) (w 0x16a410486c50eb2 0x19c01d81410c52 0x9fc0ff874680cb 0x6c42ba862100aa)))))))) (q (q (q (q (q (q (q (w 0x89404a80dd0cd6 0x1b0c3ab82cf0446 0x51c2ab83890676 0x24104806504ce) (w 0x18dc2d4802f087e 0x14fc03380270282 0xb7a017c06f0012 0x16a43c488b300f6)) (q (w 0x196017803b0282 0x155c1bc817b050d 0x82400c806504ce 0x7cc2ad81410b52) (w 0xbc03380270076 0x6600080090a7e 0xbe0048543006d 0x296c11f82c30505))) (q (q (w 0x98c2ae8261074e 0x1e2411482df0222 0x115c10486c50eb2 0xec0a085a90032) (w 0xe9c52e4037805e 0x1960a086370a4a 0x19ac31081b10ae9 0x374032809500aa)) (q (w 0x1b0c1678223044a 0x155c1c4833b0eae 0x16a401b8267028e 0xec00481410c6e) (w 0x150c00c802f0016 0x22cc124400b8012 0x13c133855d0f12 0x2c01d81410b52)))) (q (q (q (w 0x16a40684037805e 0xa62027c03b0282 0x11421c832905b2 0x1ac407a85790696) (w 0xcec0f48379002a 0x1e2436182670712 0x55401b804f0ed6 0x156c00c8457005e)) (q (w 0x5042d4803f03e6 0x824013803b0012 0x2429f80010016 0x1b2005c6f30013) (w 0x1b2009c0090026 0x7041cf40158012 0x5bc047855d04f2 0x1c2c026807d0b1e))) (q (q (w 0x400580130a72 0x4a00cc5410027 0x187c34440278a7a 0x7ec1588177046a) (w 0x177431b80270aba 0x7cc02b81410ab6 0x13404e80170032 0x163200cc0150026)) (q (w 0x5400c807d0342 0x163a009c0010026 0x13400a80130346 0x2c03e817c8027) (w 0x1f409f40198026 0x6400580510ea6 0x72c06240198092 0x1f42c780a7011e))))) (q (q (q (q (w 0xd402281e0804f 0x1de4013870a805f 0xde00580130032 0x162c01b802f0e15) (w 0x4c00c877903e6 0xb7404080708033 0x81c0c083dd0122 0x15c3fd856d04ca)) (q (w 0x61a017c1410b52 0x5400c870f0022 0xee01786ac806f 0x1dac3618747012e) (w 0x272201fc0110066 0x14ec3ac89bb101a 0xfc0a085a90026 0x5401b8019002e))) (q (q (w 0x13602480190a86 0x1d42027c017007d 0x13c00c8543004e 0x4c00a804d006e) (w 0x15621280e0804f 0x292c33581af032d 0x1142a1805480cb 0xdc0278027006a)) (q (w 0x4c02680150032 0x1f40b240198002 0xde2ee808c804f 0x6600c80270029) (w 0x6cc03840278a72 0x6f43a987630d52 0x1ed42d486bf06fe 0x1fcc126856d0ff6)))) (q (q (q (w 0x25c02981cb011a 0x1f42c780a7011e 0x9c38580170092 0x172009c0130016) (w 0x14fc00c80130092 0x400c85410032 0x661b582128027 0x67c03e80a5036d)) (q (w 0x4c03e851f025a 0xe142004027802a 0x13602880148093 0xd401e88c90709) (w 0xbc354404f80fa 0x163c05280970e86 0x1d8c35f8015009e 0x1d4c01381f30e16))) (q (q (w 0x14e023809e80a3 0x27bc1aa842d034d 0x1f4098405580fa 0x86c110816a80cf) (w 0x136426a83db0d52 0x27bc3a1812102de 0x1e0c133807d0262 0x1f4029406f8a72)) (q (w 0x144009806f00e3 0x13400486f30e16 0x1794401805480df 0x24a02ac3db017e) (w 0x163c354808f006e 0x1542938043010e 0x14e4170878304ce 0x1cc403e81310e86)))))) (q (q (q (q (q (w 0x14400486f30e16 0x1bc3bc8013009a 0xde00486f300e2 0x149c46481f50601) (w 0xb8406186a9010e 0x5c43a18779149a 0x24379807d0226 0x10e00987310e16)) (q (w 0x4c29388c90ffd 0x2aa02ac0370e16 0x24404689ef0bba 0xf6c02a80870d52) (w 0x1e0c133807d0e86 0x24379804d0a72 0x1f4098870b0026 0x2437980510026))) (q (q (w 0x15605281ba809b 0x14401b80430099 0x10e2a080378ea6 0x994048818d0301) (w 0x1b2026c65d0c9e 0x146009800900ce 0x11c48d4067804e 0x9e40d4812702ce)) (q (w 0xdc29e809d0aba 0xb440a981da808f 0x2442bb822f0296 0x1de43fc813905c2) (w 0x1c2c39887430f02 0x964354806b0ec6 0x7cc2d98009013a 0x4c02380570bba)))) (q (q (q (w 0x10c01b802700ce 0xdc29a800a808f 0x1be1c481b880cf 0xdc03388c90e16) (w 0x8d40354047808e 0x1e0402980770d12 0x11c01b8015013a 0x1a22023c0370a82)) (q (w 0xf435485590166 0x1ba029c0f702f6 0x14c38580371192 0x1c2c01b81410b52) (w 0x10c00580470f02 0x95c4a5400b8002 0x8f4133862b006f 0x150c00540438712))) (q (q (w 0x1d64247867e808f 0x17941e387010eae 0x5d2029c0130b52 0x179431b84130086) (w 0x1b9c37b82af0b52 0x1b8c35986ed0dd6 0x10e009800b0012 0x66411f822f0005)) (q (w 0xcd407c82930096 0x1bf432b8039035e 0x144c1a280130e06 0x7cc2c581410b52) (w 0x196c18d869a8007 0x4c53a80648097 0x5cc04d80ce80cb 0x9a033c0130216))))) (q (q (q (q (w 0x1f402a40438086 0x104c00c406b8086 0xe243d7823f04a6 0xcd42d485e50172) (w 0x19541578039035e 0x1bb437586e70dee 0x2600980090dc6 0xd540e585f71141)) (q (w 0xac4052816d0546 0x15740258399122e 0x4c03b83af053a 0x187410185c900ce) (w 0x6bc332401983ee 0xd408c838505da 0x162c03e858f0a3e 0x39c1ea809b08b2))) (q (q (w 0x7cc2f28019075a 0x240098067055e 0x1f428f4019877e 0x99c0d7884d0232) (w 0x1c3c3c4866b14ea 0x2c29d80130032 0x9c03583bf0012 0x197c00d87588013)) (q (w 0x1ac29d80090e02 0x29b2004c0270016 0xba00cc15901e6 0x16c53d86710d02) (w 0x46c040401b874a 0x50c129876f0d8a 0x157410381ed0302 0x2c29d81fb0106)))) (q (q (q (w 0x640a085690b52 0xbe004804302f6 0x1dac361803b0e8d 0x5ec00c802f0077) (w 0xf0a017c0090086 0x1c0434f82650a76 0x24005817b005e 0x33c29d8052805f)) (q (w 0xbc021800b012e 0xa02dc0090282 0x122001c70f074a 0xab401c81af066a) (w 0x6c03b8503009a 0x12c1cc81410b52 0xe600981f10006 0x16c0f880030076))) (q (q (w 0x10c00480270026 0xe243f64003805e 0xc380865f035e 0x150c0058027005e) (w 0x2c29f80010016 0x29ca004c0510007 0x5ec0a0805301da 0x24013c00b0a76)) (q (w 0xe4032402f802a 0x6201cc1f30b16 0x4400f403b807e 0x7c41cc839306aa) (w 0x15c2ee80130076 0x15240b6401180fa 0x1a7c148841704ca 0x2401780110e02))))))) (q (q (q (q (q (q (w 0x150c00a81410b52 0xc08940098016 0x540138011802a 0x2400180d6803f) (w 0x9e00f80150016 0x10f40af88b10b1d 0x7f400d40038006 0xa1c0a18019007a)) (q (w 0x156c00183410072 0x7c3f9801303e6 0x5400580090a76 0x402380270022) (w 0x914001c00b0a7e 0x1600280028013 0xa005c2d50005 0x584001401183be))) (q (q (w 0x560b480028027 0xa00cc0a30005 0x96c001401b8132 0x9e12e8002803f) (w 0xa017c83b0005 0x26d4001403992fe 0xfe2aa80028077 0xa021c8790005)) (q (w 0x2140014047825e 0x12e27b80028093 0xa026c4f90005 0x49400140218042) (w 0x14e2d7800280a3 0xa02dc4730005 0x4a40014065894e 0xb6016800280cf)))) (q (q (q (w 0x772001c82d0005 0x24044406b8012 0x1e0c04586a88013 0x1be35f87630ea6) (w 0x1c63ac830d0785 0x1ee0e782230389 0xa2409d81510081 0x20440cb404186b2)) (q (w 0x3c12740818406 0xa3c09e801c801f 0x1874003818f040a 0x5440fb85f91492) (w 0x166c091807b001e 0x34108400783e6 0x8a43ee81bf03b2 0x1c0cc894b0082))) (q (q (w 0x7cc2cd858b00f6 0x7dc2fc8a49057e 0x37a003c123049e 0x9c021812b0026) (w 0xda006c21b043e 0x141c1458273028e 0x15c3fd8413080a 0x8f40a086370c52)) (q (w 0x3e27281f30b66 0xa3a009c25f0071 0x45c00782791452 0x240a007c0570ff6) (w 0x89c344401d8032 0x16cc1bf86f3004f 0xb401e80af03e6 0x20201bc17b0a72))))) (q (q (q (q (w 0x14c0a688c903ea 0x20201bc037005a 0x6c0374039829a 0x14e401b8041811e) (w 0x7cc027858e806f 0x10401680370087 0xe418840378a72 0xd402289cd1192)) (q (w 0xadc02e815d0886 0xe601b802d0816 0x9ea020c02706fd 0x10407788c9016a) (w 0xc0a680790de6 0x16cc016805312ce 0x14e401c803703e6 0x255401b40038032))) (q (q (w 0xe00080190006 0x7405680f30f25 0x104c14788c90356 0x115c3a985370f02) (w 0x15c3fd81930e62 0xc35f81410c52 0x102c087401d805a 0x1cc03c84430cea)) (q (w 0xc01689670096 0xb2001c019003a 0x400c80030086 0x1a1200ec53f0007) (w 0x1cc0a1856f017a 0x1baa01bc1f30b36 0x166c1a780370192 0x1cc03c81f30cea)))) (q (q (q (w 0x364221838f07aa 0x8c02583d301b6 0xae01680530056 0xbc12f84c1059d) (w 0x1e433a81eb0396 0x8c03680d900e6 0x740f985b300a6 0x64406680d8805f)) (q (w 0x241432f8195007a 0x1bac3a882051166 0xbc3948757104e 0x172c016834f055a) (w 0x7cc2cd85b300ae 0x12c221801d0056 0xde0bd830c8057 0x22cc16f80070cbe))) (q (q (w 0x1bac3a7850d0ea2 0xbc35c874b0eae 0x7cc2d9802d0056 0x21ba003c04b003a) (w 0x19c17982e310c2 0x1f4069800d0022 0x1c001853b0016 0x4629d80028017)) (q (w 0x88411d80310385 0x97c13e821d008e 0x54026802508ca 0x34074803d1162) (w 0xcc29d807d0b1e 0x2c00380030a7e 0x8d400982b0801b 0x14ec03880cf0cfe)))))) (q (q (q (q (q (w 0x14fc00687570016 0x2a2005c0070006 0x94c226836d0a02 0x3615382b1053a) (w 0x343ab82730eb1 0x3f417b807f0a7e 0xf5405d81cb081e 0x19412f835506ba)) (q (w 0x8c03383d301b6 0x163c0698055004a 0x1c001801100fa 0x19ac007865a801b) (w 0xf1402c81af0cc2 0x7cc2e5858b070a 0x241413b400f80ae 0x3c39487510e72))) (q (q (w 0x67c01e82ad08ae 0x7401a807d01d2 0x3429d802d0b1e 0x1e00180070016) (w 0x2e1a5899700a5 0x197c3268a2301c5 0x7433a80f90cd6 0x14ec005801700f2)) (q (w 0x259c0038003005a 0x1c4b3807d000e 0x8c02940038032 0xe0008002800f) (w 0x14cc336400b8a7a 0x1504001400d8562 0x3607c800c801f 0x7cc2d9854306fd)))) (q (q (q (w 0xb4001800f0cea 0x1c01d400b8016 0x71a003c0030016 0xf400f825f0a76) (w 0x116a005c58f0046 0x7cc0068385046a 0xd401e800b0a82 0xccc03e858f097a)) (q (w 0x1fc40168003000e 0xe00c80010006 0x1e29d8005800a 0x2e14781ab0011) (w 0x22007c5430009 0x1652004c0cb04de 0x18c03540118482 0x6fc0e280750206))) (q (q (w 0x32c0d580110246 0x89c18984810462 0x166c0008003005a 0x4e0fb85f903e6) (w 0x1a43ac82270011 0x1ae43a5867f0dd6 0x12004c003005a 0x157c01f40158a7e)) (q (w 0x50c1388a5a802f 0xf1c0bd808303f6 0x760a085e50002 0x7427680370eb1) (w 0x14ec158825f002e 0x5433a80010006 0x16c007802d000a 0x184016400f8006))))) (q (q (q (q (w 0xc00783170042 0x97c024800c802b 0x17c158802906fa 0x102c10b82b7000a) (w 0xc18b8021005a 0xc5c0108675000e 0x5600780150006 0x6c4e2802703a5)) (q (w 0x1b40a085a90082 0xb400183170042 0x5e29c853f001e 0x6140e985b71449) (w 0x19c4005868e8037 0x4400981230d02 0xac407c85430012 0x5c33a80070036))) (q (q (w 0xc18b8021002a 0x1a52004c00f005a 0xac432a82710b6e 0x1c00486f901f2) (w 0x8401680170cea 0x4001800f062e 0x2607985ea800f 0xde4006827112ed)) (q (w 0xb40a085a90012 0x1e41d381fb000e 0x14ec29f806d000e 0x142000c001000a) (w 0xc00080770032 0xe 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h56 h59 h61 h69 h79 h95 h96 h107 h123 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u15 := (R u79 Z724 79)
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
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u82 Z1325 82),Z2374,Z3800⟩,⟨Z581,(R u63 (R u32 Z1560 32) 63),Z2681,Z3932⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1917 34),Z3087,Z4056⟩,⟨(R u82 Z1109 82),(R u98 Z2158 98),Z3521,(R Z4163 u56 56)⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),Z1394,(R Z2458 u64 64),Z3847⟩,⟨Z654,(R u98 Z1735 98),(R (R Z2748 u119 119) u125 125),Z3953⟩,⟨Z934,(R Z1984 u55 55),(R (R Z3198 u61 61) u64 64),Z4097⟩,⟨(R (R Z1177 u95 95) u119 119),Z2240,Z3593,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u69 Z330 69),(R Z1441 u96 96),(R (R Z2538 u81 81) u97 97),Z3881⟩,⟨Z719,(R u34 Z1810 34),(R u128 Z2902 128),Z4011⟩,⟨(R u82 Z998 82),Z2042,(R u128 (R u127 Z3296 127) 128),Z4128⟩,⟨Z1224,(R Z2297 u61 61),Z3641,Z1224⟩⟩,⟨⟨(R u1 Z420 1),(R u32 Z1501 32),(R (R Z2620 u55 55) u59 59),Z3910⟩,⟨(R u32 Z791 32),Z1866,(R (R Z2964 u123 123) u125 125),Z4033⟩,⟨Z1058,Z2096,Z3397,Z4144⟩,⟨Z1265,Z2341,Z3745,Z1265⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1341,Z2378,Z3806⟩,⟨Z613,(R u63 Z1571 63),Z2699,(R Z3936 u56 56)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1932 98),(R (R Z3094 u59 59) u64 64),Z4060⟩,⟨(R u82 Z1121 82),(R u107 Z2198 107),Z3542,Z4167⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R u32 Z1401 32),(R u128 Z2475 128),Z3858⟩,⟨(R u69 Z664 69),(R u98 Z1742 98),(R (R Z2752 u119 119) u125 125),(R Z3957 u56 56)⟩,⟨Z948,(R (R Z2008 u111 111) u119 119),(R u128 Z3215 128),Z4105⟩,⟨Z1182,(R Z2247 u43 43),Z3614,Z1182⟩⟩,⟨⟨(R u79 (R u69 Z341 69) 79),Z1455,(R u34 (R u18 Z2557 18) 34),Z3885⟩,⟨(R u79 Z751 79),(R u98 Z1826 98),Z2912,Z4018⟩,⟨(R u82 Z1010 82),Z2046,Z3318,Z4132⟩,⟨(R Z1234 u96 96),Z2307,Z3684,(R Z1234 u96 96)⟩⟩,⟨⟨Z460,Z1507,(R (R Z2642 u119 119) u123 123),Z3915⟩,⟨(R u32 Z796 32),Z1886,Z2977,Z4040⟩,⟨(R u69 Z1069 69),(R u34 Z2125 34),Z3451,Z4148⟩,⟨(R (R Z1285 u73 73) u81 81),Z2356,Z3760,(R (R Z1285 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨Z185,(R Z1366 u59 59),(R u63 Z2385 63),Z3816⟩,⟨Z628,(R (R u32 Z1629 32) u64 64),Z2710,Z3941⟩,⟨(R u82 Z910 82),(R u98 Z1943 98),Z3111,Z4064⟩,⟨Z1135,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3559,Z1135⟩⟩,⟨⟨(R u69 Z282 69),(R u32 Z1411 32),(R Z2483 u111 111),Z3864⟩,⟨Z695,(R Z1770 u43 43),(R Z2776 u56 56),Z3981⟩,⟨(R (R Z966 u67 67) u81 81),Z2013,(R u128 Z3219 128),(R Z4110 u56 56)⟩,⟨(R u32 Z1196 32),(R u107 Z2254 107),Z3618,(R u32 Z1196 32)⟩⟩,⟨⟨Z369,(R Z1473 u61 61),(R u98 (R u82 Z2583 82) 98),Z3898⟩,⟨(R (R u79 Z772 79) u111 111),(R u98 Z1836 98),(R (R Z2935 u59 59) u61 61),Z4025⟩,⟨Z1027,Z2060,Z3325,Z4136⟩,⟨Z1242,(R (R Z2326 u111 111) u125 125),Z3703,Z1242⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u32 Z1516 32),Z2647,Z3920⟩,⟨(R u79 Z807 79),(R u69 Z1894 69),Z2994,Z4045⟩,⟨(R u18 Z1082 18),(R u34 Z2134 34),Z3488,Z4152⟩,⟨(R u18 Z1297 18),Z2361,Z3765,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R (R Z1389 u95 95) u123 123),Z2446,Z3833⟩,⟨(R u79 Z647 79),(R u34 (R u1 Z1666 1) 34),(R (R Z2726 u55 55) u61 61),Z3947⟩,⟨Z917,Z1959,Z3177,Z4088⟩,⟨(R Z1154 u55 55),Z2223,Z3577,(R Z1154 u55 55)⟩⟩,⟨⟨Z310,Z1424,Z2512,Z3874⟩,⟨Z712,(R (R Z1795 u67 67) u97 97),Z2783,Z3999⟩,⟨(R u18 Z981 18),Z2029,(R u128 (R u127 Z3291 127) 128),Z4124⟩,⟨Z1212,(R u107 Z2258 107),Z3633,Z1212⟩⟩,⟨⟨Z401,(R (R Z1496 u95 95) u125 125),Z2597,Z3904⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1852,Z2958,Z4029⟩,⟨(R Z1046 u5 5),(R Z2086 u43 43),Z3337,Z4140⟩,⟨Z1251,Z2331,Z3737,Z1251⟩⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z1535,(R Z2673 u56 56),Z3926⟩,⟨Z814,(R u34 Z1906 34),Z3016,Z4049⟩,⟨(R u18 Z1094 18),(R u98 Z2151 98),Z3495,(R Z4158 u56 56)⟩,⟨(R u82 Z1316 82),Z2365,Z3787,(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R u82 Z1329 82),Z2375,Z3801⟩,⟨Z597,(R u63 (R u32 Z1562 32) 63),Z2682,Z3933⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1918 34),Z3091,Z4057⟩,⟨(R u82 Z1113 82),(R u98 Z2160 98),Z3536,(R Z4164 u56 56)⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),(R u32 Z1395 32),(R Z2459 u64 64),Z3848⟩,⟨(R u79 (R u69 Z658 69) 79),(R u98 Z1736 98),(R Z2749 u119 119),Z3954⟩,⟨Z935,Z1985,(R (R Z3199 u61 61) u64 64),Z4099⟩,⟨(R (R Z1179 u95 95) u119 119),Z2241,Z3594,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1446 u96 96),(R (R Z2539 u81 81) u97 97),Z3882⟩,⟨Z720,(R u34 Z1811 34),Z2904,Z4013⟩,⟨(R u82 Z999 82),Z2043,(R u128 (R u127 Z3298 127) 128),(R Z4129 u56 56)⟩,⟨Z1227,(R Z2299 u61 61),Z3644,Z1227⟩⟩,⟨⟨(R u1 Z423 1),(R u32 Z1502 32),Z2623,Z3912⟩,⟨(R u32 Z793 32),(R Z1877 u5 5),Z2965,Z4034⟩,⟨(R u69 Z1063 69),(R u107 Z2102 107),Z3417,(R Z4145 u56 56)⟩,⟨Z1268,Z2343,Z3756,Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1343,Z2379,Z3809⟩,⟨Z614,(R u32 Z1617 32),Z2700,Z3937⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),(R (R Z3096 u59 59) u64 64),(R Z4061 u56 56)⟩,⟨Z1129,(R u107 Z2200 107),Z3543,Z1129⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1404,(R u128 Z2477 128),Z3859⟩,⟨Z671,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2753,Z3958⟩,⟨Z952,(R (R Z2009 u111 111) u119 119),(R u128 Z3216 128),Z4107⟩,⟨(R u32 Z1184 32),(R u107 Z2250 107),Z3615,(R u32 Z1184 32)⟩⟩,⟨⟨(R u69 Z342 69),(R Z1469 u61 61),(R u34 (R u18 Z2560 18) 34),Z3886⟩,⟨(R u79 Z752 79),(R u98 Z1827 98),Z2922,Z4020⟩,⟨Z1021,Z2047,Z3320,Z4133⟩,⟨Z1235,Z2309,Z3686,Z1235⟩⟩,⟨⟨Z471,Z1510,(R Z2644 u123 123),Z3916⟩,⟨(R u32 Z797 32),(R u69 Z1887 69),Z2989,Z4041⟩,⟨Z1076,(R u34 Z2128 34),Z3452,Z4149⟩,⟨(R (R Z1286 u73 73) u81 81),Z2357,Z3762,(R (R Z1286 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z1367 u59 59),(R u63 Z2390 63),Z3817⟩,⟨(R (R Z639 u5 5) u15 15),(R (R u32 Z1630 32) u64 64),(R (R Z2721 u55 55) u61 61),Z3943⟩,⟨(R u82 Z912 82),(R u98 Z1948 98),Z3113,Z4079⟩,⟨Z1141,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3572,Z1141⟩⟩,⟨⟨(R Z299 u66 66),(R u32 Z1412 32),Z2488,Z3866⟩,⟨Z701,(R u107 Z1777 107),(R Z2779 u56 56),Z3983⟩,⟨(R (R Z967 u67 67) u81 81),Z2016,Z3222,Z4111⟩,⟨(R u32 Z1199 32),(R u107 Z2255 107),Z3619,(R u32 Z1199 32)⟩⟩,⟨⟨Z377,Z1479,(R u98 (R u82 Z2586 82) 98),Z3900⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u98 Z1837 98),(R (R Z2938 u59 59) u61 61),Z4026⟩,⟨Z1032,Z2063,Z3328,(R Z4137 u56 56)⟩,⟨Z1245,(R (R Z2328 u111 111) u125 125),Z3726,Z1245⟩⟩,⟨⟨Z512,Z1532,Z2655,Z3922⟩,⟨(R u79 Z808 79),(R u69 Z1898 69),Z2995,(R Z4046 u56 56)⟩,⟨(R u18 Z1087 18),(R u34 Z2137 34),Z3489,(R Z4154 u56 56)⟩,⟨(R u18 Z1302 18),Z2362,Z3773,(R u18 Z1302 18)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R (R Z1390 u95 95) u123 123),Z2450,Z3835⟩,⟨(R u79 Z648 79),(R u34 (R u1 Z1668 1) 34),Z2732,Z3949⟩,⟨Z922,(R Z1979 u55 55),Z3195,Z4091⟩,⟨(R Z1155 u55 55),Z2235,Z3579,(R Z1155 u55 55)⟩⟩,⟨⟨Z319,Z1428,Z2513,Z3875⟩,⟨Z713,Z1799,Z2805,Z4002⟩,⟨(R u18 Z983 18),Z2039,(R u128 (R u127 Z3292 127) 128),Z4125⟩,⟨Z1214,(R u107 Z2259 107),Z3635,Z1214⟩⟩,⟨⟨Z402,(R (R Z1497 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3906⟩,⟨Z777,Z1854,(R (R Z2959 u123 123) u125 125),(R Z4030 u56 56)⟩,⟨Z1051,(R Z2088 u43 43),Z3339,Z4141⟩,⟨Z1259,Z2332,Z3738,Z1259⟩⟩,⟨⟨(R u107 Z548 107),Z1536,Z2678,Z3928⟩,⟨Z821,(R u34 Z1910 34),Z3017,Z4051⟩,⟨(R u18 Z1095 18),(R u98 Z2152 98),Z3496,Z4160⟩,⟨(R u82 Z1319 82),Z2368,Z3789,(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u82 Z1331 82),Z2376,Z3803⟩,⟨Z604,(R u63 Z1566 63),Z2683,Z3934⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1922 34),(R (R Z3092 u59 59) u64 64),Z4058⟩,⟨(R u82 Z1115 82),(R u98 Z2161 98),Z3538,Z4165⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R u32 Z1399 32),(R Z2460 u64 64),Z3849⟩,⟨(R u79 (R u69 Z659 69) 79),(R u98 Z1739 98),(R (R Z2750 u119 119) u125 125),Z3955⟩,⟨Z936,Z1991,(R (R Z3200 u61 61) u64 64),Z4101⟩,⟨(R (R Z1180 u95 95) u119 119),Z2242,Z3595,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z335 79),Z1447,Z2541,Z3883⟩,⟨Z721,(R u34 Z1813 34),(R u128 Z2905 128),Z4015⟩,⟨(R u82 Z1000 82),Z2044,(R u128 (R Z3316 u96 96) 128),Z4130⟩,⟨(R Z1232 u96 96),(R Z2300 u61 61),Z3665,(R Z1232 u96 96)⟩⟩,⟨⟨(R u1 Z424 1),(R u32 Z1503 32),Z2636,Z3913⟩,⟨(R u32 Z794 32),Z1881,Z2966,Z4036⟩,⟨Z1064,(R (R Z2115 u73 73) u97 97),Z3441,(R Z4146 u56 56)⟩,⟨Z1274,Z2345,Z3758,Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1363 u59 59),Z2380,Z3810⟩,⟨Z615,(R u32 Z1618 32),Z2706,Z3938⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),(R u128 Z3109 128),Z4062⟩,⟨Z1130,(R u107 Z2205 107),Z3546,Z1130⟩⟩,⟨⟨(R u69 Z244 69),(R u32 Z1406 32),(R u128 Z2480 128),Z3860⟩,⟨Z674,Z1746,Z2761,Z3959⟩,⟨Z961,(R (R Z2010 u111 111) u119 119),(R u128 Z3217 128),Z4108⟩,⟨(R u32 Z1187 32),(R u107 Z2252 107),Z3616,(R u32 Z1187 32)⟩⟩,⟨⟨(R u79 Z346 79),(R Z1470 u61 61),(R u34 (R u18 Z2561 18) 34),Z3895⟩,⟨(R u79 Z755 79),(R u98 Z1828 98),(R (R Z2933 u59 59) u61 61),Z4022⟩,⟨Z1023,Z2052,Z3321,Z4134⟩,⟨Z1236,(R (R Z2323 u111 111) u125 125),Z3688,Z1236⟩⟩,⟨⟨(R Z483 u2 2),(R u32 Z1513 32),(R (R Z2645 u119 119) u123 123),Z3917⟩,⟨(R u79 Z804 79),Z1892,Z2991,Z4042⟩,⟨(R u18 Z1077 18),(R u34 Z2131 34),Z3456,Z4150⟩,⟨(R u18 Z1290 18),Z2358,Z3763,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1369,(R u63 Z2396 63),Z3823⟩,⟨(R (R Z640 u5 5) u15 15),(R (R u32 Z1631 32) u64 64),(R (R Z2722 u55 55) u61 61),Z3944⟩,⟨(R u82 Z914 82),(R u98 Z1949 98),(R u128 Z3116 128),Z4083⟩,⟨(R Z1151 u55 55),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3574,(R Z1151 u55 55)⟩⟩,⟨⟨Z300,(R u32 Z1413 32),Z2499,Z3868⟩,⟨Z707,(R u107 Z1780 107),Z2781,Z3985⟩,⟨(R u18 Z971 18),Z2020,(R u63 Z3246 63),Z4112⟩,⟨(R Z1205 u56 56),(R u107 Z2256 107),Z3620,(R Z1205 u56 56)⟩⟩,⟨⟨Z378,(R Z1494 u95 95),(R u98 (R u82 Z2587 82) 98),Z3901⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u98 Z1839 98),Z2946,Z4027⟩,⟨Z1038,Z2064,Z3333,Z4138⟩,⟨Z1247,Z2329,Z3733,Z1247⟩⟩,⟨⟨Z515,Z1533,Z2656,Z3923⟩,⟨(R u79 Z810 79),(R Z1899 u97 97),Z2997,Z4047⟩,⟨(R u18 Z1088 18),(R u98 Z2145 98),Z3491,Z4156⟩,⟨(R u18 Z1303 18),Z2363,Z3774,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R (R Z1392 u95 95) u123 123),Z2453,Z3837⟩,⟨(R u69 Z652 69),(R u34 (R u1 Z1669 1) 34),Z2745,Z3951⟩,⟨Z924,(R Z1982 u55 55),Z3196,Z4093⟩,⟨Z1161,Z2236,Z3589,Z1161⟩⟩,⟨⟨(R u79 (R u69 Z328 69) 79),Z1429,Z2525,Z3876⟩,⟨Z716,(R u34 Z1800 34),(R u128 Z2899 128),Z4005⟩,⟨(R u18 Z985 18),Z2040,(R u128 (R u127 Z3293 127) 128),Z4126⟩,⟨Z1215,Z2275,Z3637,Z1215⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z1499 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3908⟩,⟨(R u32 Z789 32),Z1855,(R (R Z2960 u123 123) u125 125),Z4031⟩,⟨(R u69 Z1052 69),(R u107 Z2091 107),Z3341,Z4142⟩,⟨Z1260,Z2333,Z3739,Z1260⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),(R Z1552 u96 96),Z2679,Z3930⟩,⟨(R Z829 u96 96),(R u34 Z1911 34),Z3071,Z4053⟩,⟨(R u82 Z1103 82),(R u98 Z2154 98),Z3498,Z4161⟩,⟨(R u82 Z1322 82),Z2370,Z3794,(R u82 Z1322 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u82 Z1332 82),Z2377,Z3805⟩,⟨Z610,(R u63 Z1568 63),Z2696,Z3935⟩,⟨(R u18 Z894 18),(R u34 Z1924 34),(R (R Z3093 u59 59) u64 64),Z4059⟩,⟨(R u82 Z1120 82),(R u98 Z2163 98),Z3540,Z4166⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R u32 Z1400 32),(R u128 Z2473 128),Z3854⟩,⟨(R u79 Z660 79),(R u98 Z1740 98),(R Z2751 u125 125),Z3956⟩,⟨Z940,(R (R Z2005 u111 111) u119 119),(R (R Z3201 u61 61) u64 64),Z4104⟩,⟨(R (R Z1181 u95 95) u119 119),Z2243,Z3596,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u79 (R u69 Z340 69) 79),Z1452,(R u34 (R u18 Z2551 18) 34),Z3884⟩,⟨Z722,(R u34 Z1814 34),(R Z2908 u119 119),Z4017⟩,⟨(R u82 Z1007 82),Z2045,Z3317,Z4131⟩,⟨(R Z1233 u96 96),(R Z2302 u61 61),Z3680,(R Z1233 u96 96)⟩⟩,⟨⟨(R u1 Z426 1),(R u32 Z1504 32),(R (R Z2641 u119 119) u123 123),(R Z3914 u56 56)⟩,⟨Z795,(R u69 Z1882 69),Z2969,Z4038⟩,⟨(R u69 Z1065 69),Z2117,Z3445,Z4147⟩,⟨(R (R Z1282 u73 73) u81 81),Z2354,Z3759,(R (R Z1282 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z1364 u59 59),Z2381,Z3813⟩,⟨Z618,(R (R u32 Z1628 32) u64 64),Z2707,Z3939⟩,⟨(R u82 Z909 82),(R u98 Z1942 98),(R u128 Z3110 128),Z4063⟩,⟨Z1132,(R u107 Z2211 107),Z3553,Z1132⟩⟩,⟨⟨(R u69 Z277 69),(R u32 Z1407 32),(R u128 Z2481 128),Z3861⟩,⟨Z694,Z1765,Z2762,Z3960⟩,⟨(R (R Z964 u67 67) u81 81),Z2011,(R u128 Z3218 128),Z4109⟩,⟨(R u32 Z1190 32),(R u107 Z2253 107),Z3617,(R u32 Z1190 32)⟩⟩,⟨⟨Z362,(R Z1471 u61 61),(R u98 (R u82 Z2577 82) 98),Z3896⟩,⟨(R (R u79 Z771 79) u95 95),(R u98 Z1829 98),(R (R Z2934 u59 59) u61 61),Z4024⟩,⟨Z1025,Z2055,Z3324,Z4135⟩,⟨Z1239,(R (R Z2325 u111 111) u125 125),Z3697,Z1239⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u32 Z1515 32),(R (R Z2646 u119 119) u123 123),Z3918⟩,⟨(R u79 Z805 79),(R u69 Z1893 69),Z2992,Z4043⟩,⟨(R u18 Z1081 18),(R u34 Z2132 34),Z3458,Z4151⟩,⟨(R u18 Z1293 18),Z2359,Z3764,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1381,Z2435,Z3830⟩,⟨(R u79 (R u69 Z646 69) 79),(R u34 (R u1 Z1663 1) 34),(R (R Z2724 u55 55) u61 61),Z3945⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1958,(R Z3121 u123 123),Z4085⟩,⟨(R Z1153 u55 55),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3575,(R Z1153 u55 55)⟩⟩,⟨⟨Z307,Z1423,Z2511,Z3873⟩,⟨Z711,(R u107 Z1789 107),Z2782,Z3997⟩,⟨(R u18 Z974 18),Z2026,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4113⟩,⟨Z1211,(R u107 Z2257 107),Z3632,Z1211⟩⟩,⟨⟨Z399,(R (R Z1495 u95 95) u125 125),Z2594,Z3902⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1850,Z2947,Z4028⟩,⟨(R Z1044 u5 5),Z2074,Z3335,Z4139⟩,⟨Z1248,Z2330,Z3735,Z1248⟩⟩,⟨⟨(R u79 Z544 79),Z1534,(R Z2670 u56 56),Z3924⟩,⟨(R u79 Z812 79),Z1905,Z3001,Z4048⟩,⟨(R u18 Z1089 18),(R u98 Z2148 98),Z3493,Z4157⟩,⟨(R u18 Z1306 18),Z2364,Z3786,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R (R Z1393 u95 95) u123 123),(R Z2456 u64 64),Z3841⟩,⟨(R u69 Z653 69),(R u34 (R Z1729 u2 2) 34),(R (R Z2747 u119 119) u125 125),Z3952⟩,⟨Z926,(R Z1983 u55 55),Z3197,(R Z4095 u56 56)⟩,⟨(R Z1176 u95 95),Z2239,Z3591,(R Z1176 u95 95)⟩⟩,⟨⟨(R u69 Z329 69),Z1440,(R (R Z2537 u81 81) u97 97),Z3880⟩,⟨Z718,(R u34 Z1802 34),(R u128 Z2900 128),(R Z4009 u56 56)⟩,⟨(R u82 Z997 82),Z2041,(R u128 (R u127 Z3295 127) 128),Z4127⟩,⟨Z1218,Z2276,Z3639,Z1218⟩⟩,⟨⟨(R u1 Z417 1),Z1500,(R (R Z2619 u55 55) u59 59),Z3909⟩,⟨Z790,Z1860,(R (R Z2961 u123 123) u125 125),Z4032⟩,⟨(R u69 Z1057 69),(R u107 Z2093 107),Z3357,Z4143⟩,⟨Z1262,Z2339,Z3741,Z1262⟩⟩,⟨⟨Z565,(R u63 (R u32 Z1557 32) 63),Z2680,Z3931⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1916 34),Z3085,Z4055⟩,⟨(R u82 Z1107 82),(R u98 Z2157 98),Z3517,(R Z4162 u56 56)⟩,⟨(R u82 Z1323 82),Z2371,Z3799,(R u82 Z1323 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
