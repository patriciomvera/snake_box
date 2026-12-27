import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2577227 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1597536) (lf 90119) (lf 90119)) (lf 11879686285) (lf 62128917192783) (lf 139104664576181)) (node (node (lf 25840603750407) (lf 138555109113976) (lf 25840603750407) (lf 25840603750407)) (lf 1482931) (lf 53332287348761) (lf 8658067553)) (node (lf 48932092846089) (lf 1581229) (lf 958565) (lf 15369109520)) (node (lf 1368227) (lf 118211393151111) (lf 68727060930605) (lf 13825761358))) (node (node (node (lf 10134560903) (lf 126457662455886) (lf 10134560903) (lf 10134560903)) (lf 35737416622125) (lf 63227757764691) (lf 7986667575)) (node (lf 2951695242168969052168) (lf 101717107957911) (lf 1117012018828214424) (lf 3227941)) (node (lf 7969822190145161576584) (lf 4362592311) (lf 15504007367) (lf 10201333784)) (node (lf 56628003282983) (lf 15638077641) (lf 1974479) (lf 16912769148))) (node (node (node (lf 110511187435657) (lf 15435874400) (lf 110511187435657) (lf 110511187435657)) (lf 132503030849705) (lf 6241853525) (lf 1121530463204868280)) (node (lf 12013756563) (lf 66524279136297) (lf 68725718556701) (lf 3162439)) (node (lf 14832345229) (lf 581699) (lf 136905372803273) (lf 10469769244)) (node (lf 1384489) (lf 15772278987) (lf 16175177905) (lf 105565330604086))) (node (node (node (lf 7453250302387237781643) (lf 16912449637) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11289920812058490978322) (lf 4353854988144777773078) (lf 16980549853)) (node (lf 47832446984211) (lf 136901614297241) (lf 4722803383716721393744) (lf 3252619)) (node (lf 53330676293661) (lf 1876173) (lf 549498535348551722) (lf 14362001438)) (node (lf 1400875) (lf 14832738445) (lf 134156727894226) (lf 113262583201856)))) (node (node (node (node (lf 1204359) (lf 15704342595) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 53331750395921) (lf 9150688575524852891828)) (node (lf 96216999387275) (lf 12416622741) (lf 66526963769417) (lf 8658034753)) (node (lf 119307280507029) (lf 2072757) (lf 2007269) (lf 133050571571216)) (node (lf 10773348927599370633250) (lf 8486466154191170060422) (lf 139104127639757) (lf 1335392))) (node (node (node (lf 11208351879) (lf 136353267253326) (lf 11208351879) (lf 11208351879)) (lf 35737416622097) (lf 133605092925651) (lf 66527500640313)) (node (lf 7674638256168252850316) (lf 101167352135846) (lf 14161633435) (lf 3162411)) (node (lf 10537361555) (lf 4228309023) (lf 1044962122311188646) (lf 131951596797976)) (node (lf 96218610196615) (lf 15638012041) (lf 1925295) (lf 13087653934))) (node (node (node (lf 900812294652502150) (lf 16643981408) (lf 900812294652502150) (lf 900812294652502150)) (lf 132503030833297) (lf 14832804051) (lf 8389615723)) (node (lf 29139004497941) (lf 35737953443865) (lf 14832738461) (lf 3244363)) (node (lf 18144022470673) (lf 1630403) (lf 9150666052579048063176) (lf 131951865233436)) (node (lf 7046832169) (lf 1679437) (lf 1990771) (lf 117659958689846))) (node (node (node (lf 112711552835723) (lf 133056342933606) (lf 112711552835723) (lf 112711552835723)) (lf 12148170899) (lf 119311441649815) (lf 1056887)) (node (lf 118207768879251) (lf 106115288604825) (lf 4722803382616941264928) (lf 3219847)) (node (lf 53330676293649) (lf 47834058006599) (lf 130307900137643) (lf 15435874334)) (node (lf 11745468587) (lf 423382350740144142) (lf 133605831098546) (lf 15369502784)))) (node (node (node (node (lf 1335435) (lf 16241279043) (lf 1335435) (lf 1335435)) (lf 279249568330465294) (lf 132505178595529) (lf 8121147495)) (node (lf 113811198697611) (lf 16443154581) (lf 119311441764505) (lf 3162371)) (node (lf 119307280507017) (lf 12953493661) (lf 531481937547378726) (lf 10200793112)) (node (lf 1417385) (lf 7047028807) (lf 139104396091565) (lf 15704342563))) (node (node (node (lf 13356032135) (lf 126458199326806) (lf 13356032135) (lf 13356032135)) (lf 62126769446953) (lf 16309215443) (lf 4722911483302723125304)) (node (lf 5570453523) (lf 100617260679318) (lf 120960373571738) (lf 3326265)) (node (lf 1269907) (lf 576496490592534560) (lf 62129454243881) (lf 10469228572)) (node (lf 100617059360903) (lf 58829174300683) (lf 1080992568866095278) (lf 11677769774))) (node (node (node (lf 11476770955) (lf 15704342629) (lf 11476770955) (lf 11476770955)) (lf 132504104607889) (lf 16443449557) (lf 68727732084829)) (node (lf 117108525703317) (lf 106115288719541) (lf 6510338135) (lf 3309923)) (node (lf 35736342749209) (lf 11953940565911115726914) (lf 1925227) (lf 286750)) (node (lf 11342766217) (lf 14027432139) (lf 63228563054643) (lf 126456051843126))) (node (node (node (lf 918828892453732493) (lf 133056611369066) (lf 918828892453732493) (lf 918828892453732493)) (lf 133602945163411) (lf 118761685926038) (lf 1007711)) (node (lf 118209782145171) (lf 7084382990303170461848) (lf 106994141370980030466244642) (lf 10939924496)) (node (lf 106113677861009) (lf 98531217785703672605851654) (lf 129207851638955) (lf 16643981342)) (node (lf 15772016811) (lf 14027448523) (lf 68727329415221) (lf 133053792796736)))) (node (node (node (node (lf 873787397950750854) (lf 117661569302606) (lf 873787397950750854) (lf 873787397950750854)) (lf 11745452199) (lf 132505178546321) (lf 7986896983)) (node (lf 927837190414786694) (lf 4353710855362368126998) (lf 136903762026649) (lf 3326211)) (node (lf 6789122479188201341064) (lf 16980123805) (lf 128108608643271) (lf 105563317338136)) (node (lf 1876141) (lf 14564270279) (lf 9298226494919463764140) (lf 16241279011))) (node (node (node (lf 110510650499207) (lf 136353804124246) (lf 110510650499207) (lf 110510650499207)) (lf 97318524526737) (lf 8929188018558074372242) (lf 136904835801273)) (node (lf 14161191059) (lf 66524279136309) (lf 53332555767837) (lf 3227973)) (node (lf 10805813389) (lf 12953526449) (lf 108807751488355205353373736) (lf 105563585773596)) (node (lf 8486322024707362447522) (lf 113813212455051) (lf 576522881958805552) (lf 131953073193006))) (node (node (node (lf 13624270987) (lf 16241279077) (lf 13624270987) (lf 13624270987)) (lf 1466419) (lf 16443416725) (lf 576529479968391260)) (node (lf 47830836387863) (lf 106115288719513) (lf 6376054815) (lf 3244397)) (node (lf 53330676293663) (lf 1679561) (lf 59930564976683) (lf 12885426206)) (node (lf 12416524425) (lf 14832771277) (lf 4501537041969656250418) (lf 136351656640566))) (node (node (node (lf 43433863553039) (lf 136355548954736) (lf 43433863553039) (lf 43433863553039)) (lf 7852171315) (lf 53332287348821) (lf 778303)) (node (lf 963870386017198226) (lf 1400987) (lf 8929278099347788546210) (lf 13087408144)) (node (lf 319523) (lf 127008023060679) (lf 62129722712141) (lf 12215148598)) (node (lf 3288703019) (lf 1712209) (lf 139104933028083) (lf 13826023502))))) (node (node (node (node (node (lf 155659) (lf 1876163) (lf 155659) (lf 155659)) (lf 1417357) (lf 53331750412305) (lf 139104933028053)) (node (lf 43432789794823) (lf 12148170901) (lf 66526426882073) (lf 8658067521)) (node (lf 3246879176145877778452) (lf 1581213) (lf 1876195) (lf 126453501706256)) (node (lf 1400995) (lf 127008023044231) (lf 110016824868412175078228012) (lf 14362001443))) (node (node (node (lf 11208302727) (lf 128656685744206) (lf 11208302727) (lf 11208302727)) (lf 62125695688749) (lf 63227757748243) (lf 113038991888536552793096246)) (node (lf 6493974569610265067656) (lf 101717107859607) (lf 14832787659) (lf 3260709)) (node (lf 7969822190145161560200) (lf 4362592303) (lf 15504007335) (lf 15369175064)) (node (lf 56628540203047) (lf 14027399305) (lf 1974447) (lf 100067235512366))) (node (node (node (lf 110512261177481) (lf 15704342624) (lf 110512261177481) (lf 110512261177481)) (lf 106114751783057) (lf 7852499029) (lf 136904768684216)) (node (lf 14161240211) (lf 66524279136281) (lf 16980353237) (lf 3211591)) (node (lf 8117288054694580748428) (lf 614467) (lf 136905372803241) (lf 15369207836)) (node (lf 3825541159) (lf 13893197963) (lf 16175145169) (lf 12214362166))) (node (node (node (lf 1155085) (lf 16913309820) (lf 1155085) (lf 1155085)) (lf 12282405043) (lf 4353854988144777674774) (lf 16980484317)) (node (lf 47830836371463) (lf 106115288703129) (lf 4722803383716721393696) (lf 3277175)) (node (lf 35736342700049) (lf 1876181) (lf 549498535348355114) (lf 786462)) (node (lf 58827026571307) (lf 15906480269) (lf 134156727894194) (lf 117660629778496)))) (node (node (node (node (lf 1335431) (lf 15705071722) (lf 1335431) (lf 1335431)) (lf 26941189349415) (lf 62128917192777) (lf 9298262528114529304756)) (node (lf 113809185431691) (lf 16443187381) (lf 53332287234073) (lf 8657969249)) (node (lf 101715631349911) (lf 1417373) (lf 1892455) (lf 136349106503696)) (node (lf 1384611) (lf 1646665) (lf 139104127639725) (lf 1876131))) (node (node (node (lf 13355835527) (lf 138552290541646) (lf 13355835527) (lf 13355835527)) (lf 62126769446959) (lf 118211795902611) (lf 4722911483303528562776)) (node (lf 7674638256168252850312) (lf 101167352135830) (lf 14765670602) (lf 3244337)) (node (lf 10537361547) (lf 4228243487) (lf 1908841) (lf 133051108442136)) (node (lf 100616656707719) (lf 8560262142083443769480) (lf 1892559) (lf 113261375242286))) (node (node (node (lf 900812294652559497) (lf 16912449632) (lf 900812294652559497) (lf 900812294652559497)) (lf 106114751733905) (lf 16443416787) (lf 8255332459)) (node (lf 86321931657363) (lf 66524816023593) (lf 16980353181) (lf 3277139)) (node (lf 35736342749213) (lf 1663171) (lf 9150666052579048063144) (lf 133051376877596)) (node (lf 7046897705) (lf 6241755211) (lf 67627817787443) (lf 12214599734))) (node (node (node (lf 95118293082253) (lf 136354877866086) (lf 95118293082253) (lf 95118293082253)) (lf 16308936883) (lf 118211661586583) (lf 1056863)) (node (lf 100615582834823) (lf 136902151184553) (lf 1859683) (lf 83572547584016)) (node (lf 88521223381137) (lf 56630151028807) (lf 15772442827) (lf 15704342558)) (node (lf 11611234443) (lf 423382350740111374) (lf 2007157) (lf 126456722931776)))) (node (node (node (node (lf 1597579) (lf 16241942642) (lf 1597579) (lf 1597579)) (lf 279249018239107086) (lf 114912858284177) (lf 8121147479)) (node (lf 113811198697607) (lf 1499191) (lf 136903762043081) (lf 3195139)) (node (lf 119309428007061) (lf 16980123829) (lf 531481937547149350) (lf 10939990040)) (node (lf 1482921) (lf 4899528713) (lf 132507057627309) (lf 15704809578))) (node (node (node (lf 7305658333200028598407) (lf 128657222615126) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62126769446929) (lf 14430134419) (lf 136905641238745)) (node (lf 10134659219) (lf 1515577) (lf 14094516378) (lf 3350935)) (node (lf 1269899) (lf 576496490592469024) (lf 66528037642313) (lf 10940022812)) (node (lf 127005875364007) (lf 12175202411205714526218) (lf 1974385) (lf 15369355310))) (node (node (node (lf 13624254603) (lf 15705350250) (lf 13624254603) (lf 13624254603)) (lf 8855301943827497320616) (lf 14564368533) (lf 68727732019293)) (node (lf 954862087519248530) (lf 101717107974297) (lf 6510338127) (lf 3342691)) (node (lf 53328528793625) (lf 1646787) (lf 67627280851043) (lf 1335326)) (node (lf 15637749927) (lf 14832738507) (lf 4501537042520553046098) (lf 128655075131446))) (node (node (node (lf 1171471) (lf 136355146301546) (lf 1171471) (lf 1171471)) (lf 16308920467) (lf 118761685827734) (lf 1007679)) (node (lf 118209782145159) (lf 9150449853405299277976) (lf 133606435250403) (lf 95667175669776)) (node (lf 88521156264080) (lf 98531217821732469624815622) (lf 1062978719843958954) (lf 16912449566)) (node (lf 15771984011) (lf 14027448519) (lf 68727597867093) (lf 136352327729216)))) (node (node (node (node (lf 1105927) (lf 13825212494) (lf 1105927) (lf 1105927)) (lf 11745452175) (lf 1080978823360118984) (lf 7986896951)) (node (lf 927837190347636870) (lf 4353710855362368028694) (lf 136903761928345) (lf 3350935)) (node (lf 7969714099905612644488) (lf 16980025501) (lf 15638257863) (lf 13087473688)) (node (lf 1876149) (lf 15638012103) (lf 9298240007367613317292) (lf 16241680498))) (node (node (node (lf 92919001325703) (lf 138552827412566) (lf 92919001325703) (lf 92919001325703)) (lf 132503030849709) (lf 1744981) (lf 136905574121688)) (node (lf 10403111059) (lf 35737953558553) (lf 68725987057741) (lf 3260741)) (node (lf 14832378013) (lf 12953526433) (lf 136905372803303) (lf 13087506460)) (node (lf 8486285992611741450374) (lf 15772262603) (lf 576522881690370096) (lf 133052584837166))) (node (node (node (lf 11476885643) (lf 16242221170) (lf 11476885643) (lf 11476885643)) (lf 63225610018867) (lf 1761367) (lf 576529479968325724)) (node (lf 47832447000599) (lf 136902151184567) (lf 6375989279) (lf 3309933)) (node (lf 35736342732825) (lf 1745097) (lf 67627146567755) (lf 548894)) (node (lf 15637881001) (lf 15906513101) (lf 134706483716275) (lf 138550679928886))) (node (node (node (lf 25840603750411) (lf 138554572243056) (lf 25840603750411) (lf 25840603750411)) (lf 3825639445) (lf 48934106603545) (lf 576527830432333886)) (node (lf 963870386017198214) (lf 12013887643) (lf 827491) (lf 113259361976336)) (node (lf 352291) (lf 118210990497927) (lf 62129722712109) (lf 12885426211)) (node (lf 7315267629) (lf 53331750412365) (lf 136905641320661) (lf 14362001475))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15435874371) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1941677) (lf 62127843434513) (lf 139104933028021)) (node (lf 43433863536647) (lf 16443154611) (lf 66526963769429) (lf 8658034801)) (node (lf 3246879176145877778440) (lf 2072769) (lf 1908965) (lf 128652524994576)) (node (lf 1466531) (lf 7896134315035445444742) (lf 139104396091627) (lf 14362632278))) (node (node (node (lf 13355786375) (lf 131955220676686) (lf 13355786375) (lf 13355786375)) (lf 35737416622121) (lf 12470512450370236071954) (lf 2039929)) (node (lf 7674566190327676371080) (lf 100617327796375) (lf 14832787611) (lf 3309861)) (node (lf 1269787) (lf 4362592287) (lf 127008828350631) (lf 126454038577176)) (node (lf 56628003266567) (lf 15638143177) (lf 1925351) (lf 105564793733166))) (node (node (node (lf 110512261243017) (lf 16107044960) (lf 110512261243017) (lf 110512261243017)) (lf 106114751766673) (lf 6241820693) (lf 1121530463204868280)) (node (lf 14161436819) (lf 35737953542169) (lf 14832803997) (lf 3342663)) (node (lf 1318945) (lf 680003) (lf 132506789159081) (lf 126454307012636)) (node (lf 2751782921) (lf 15772246155) (lf 16175145137) (lf 13087719478))) (node (node (node (lf 86321394720907) (lf 128658296356966) (lf 86321394720907) (lf 86321394720907)) (lf 100617462112403) (lf 4353854987594686316566) (lf 139104597410012)) (node (lf 47832447049751) (lf 136902151184565) (lf 4722803383716721328160) (lf 3309943)) (node (lf 53328528744465) (lf 1026937276964864194) (lf 15906726115) (lf 827422)) (node (lf 58827026554891) (lf 1695823) (lf 134156727763122) (lf 12885688384)))) (node (node (node (node (lf 1597575) (lf 16107044931) (lf 1597575) (lf 1597575)) (lf 279249568330498086) (lf 62128917192721) (lf 9298276040562678857908)) (node (lf 96216999387271) (lf 1482901) (lf 66526963769369) (lf 8657969217)) (node (lf 119307817394327) (lf 2072749) (lf 57731273252903) (lf 138548129792016)) (node (lf 1417379) (lf 5436416071) (lf 130307900154029) (lf 15435874339))) (node (node (node (lf 11208417415) (lf 14362083414) (lf 11208417415) (lf 11208417415)) (lf 62125695688721) (lf 16309199059) (lf 4722911483303528562744)) (node (lf 7674638256168252833928) (lf 828762948696850582) (lf 14765670554) (lf 3277107)) (node (lf 10537361547) (lf 1581121) (lf 66528037642343) (lf 136349643374616)) (node (lf 127005875314855) (lf 1663051) (lf 1892527) (lf 117659421818926))) (node (node (node (lf 5033287691) (lf 15435874405) (lf 5033287691) (lf 5033287691)) (lf 132504104607913) (lf 14295916693) (lf 2072701)) (node (lf 117108257235091) (lf 66524816023577) (lf 139103053652125) (lf 3318163)) (node (lf 53328528793629) (lf 1728707) (lf 8855486620552901755048) (lf 136349911810076)) (node (lf 11879653543) (lf 6241787981) (lf 67627683438643) (lf 12214640694))) (node (node (node (lf 112710479126669) (lf 138553901154406) (lf 112710479126669) (lf 112710479126669)) (lf 12282388627) (lf 118761685926086) (lf 1056831)) (node (lf 118207768879239) (lf 136902151184537) (lf 63229100089443) (lf 85771570872336)) (node (lf 106113677893785) (lf 56630687948871) (lf 15772442795) (lf 16107044894)) (node (lf 15772000427) (lf 423381800648753166) (lf 68727597867123) (lf 128655746220096)))) (node (node (node (node (lf 1335443) (lf 16644595832) (lf 1335443) (lf 1335443)) (lf 11879702699) (lf 132505178595473) (lf 8121147447)) (node (lf 927820697673220230) (lf 65424767508519) (lf 119311441666201) (lf 3285391)) (node (lf 119309428072601) (lf 12953428125) (lf 531481387455791142) (lf 95667712540696)) (node (lf 1876137) (lf 7047159881) (lf 139104127393965) (lf 16107044899))) (node (node (node (lf 84122371432583) (lf 131955757547606) (lf 84122371432583) (lf 84122371432583)) (lf 91882494649641645356941328) (lf 133605092909203) (lf 136905641238713)) (node (lf 10403094675) (lf 35737953558581) (lf 1810525) (lf 3178821)) (node (lf 1286173) (lf 4722659250934043246624) (lf 108807456308923179341512744) (lf 95667980976156)) (node (lf 127005875298439) (lf 12175328511995280900106) (lf 576522881959002192) (lf 126455514972206))) (node (node (node (lf 10403045515) (lf 16107044965) (lf 10403045515) (lf 10403045515)) (lf 8855301943827497320592) (lf 16443482325) (lf 4722929499901061333084)) (node (lf 1237015) (lf 136901614297269) (lf 6510338079) (lf 3211625)) (node (lf 35736342749201) (lf 1679555) (lf 67627280851019) (lf 11677319198)) (node (lf 12416589993) (lf 15906480331) (lf 4501537042520553046066) (lf 131953610063926))) (node (node (node (lf 25840603766799) (lf 138554169589866) (lf 25840603766799) (lf 25840603766799)) (lf 8929043885775664726162) (lf 118211594469526) (lf 974943)) (node (lf 819738705199775878) (lf 1466539) (lf 8634112179769926238370) (lf 100065222246416)) (node (lf 105563922071704) (lf 118211393167559) (lf 1941613) (lf 11678277678)) (node (lf 8633859947400709554314) (lf 13893198023) (lf 68727597867061) (lf 138551351017536)))) (node (node (node (node (lf 4765048839) (lf 13825253454) (lf 4765048839) (lf 4765048839)) (lf 792729753094504590) (lf 941365585509941392) (lf 7986798679)) (node (lf 1187857) (lf 4353710854812276670486) (lf 1117012018962530504) (lf 3178789)) (node (lf 7969822190145161576596) (lf 16979959965) (lf 15638257831) (lf 113259898847256)) (node (lf 1026919682631073954) (lf 13490512009) (lf 1974507) (lf 16644333688))) (node (node (node (lf 110511187370119) (lf 827488) (lf 110511187370119) (lf 110511187370119)) (lf 106114751783081) (lf 6241820755) (lf 136905574121656)) (node (lf 12013723795) (lf 66524816023607) (lf 53332555702301) (lf 3293509)) (node (lf 10537312397) (lf 12953460897) (lf 136904835915977) (lf 113260167282716)) (node (lf 8486322021408760414342) (lf 13758980235) (lf 16175177961) (lf 136351119769646))) (node (node (node (lf 13624369291) (lf 16643981413) (lf 13624369291) (lf 13624369291)) (lf 63225475784723) (lf 65426915254343) (lf 139104664527069)) (node (lf 30238650327059) (lf 101717107875993) (lf 53332690018385) (lf 3285391)) (node (lf 53328528777241) (lf 1876169) (lf 67627146567723) (lf 1597470)) (node (lf 15637749897) (lf 14027432077) (lf 134706483585203) (lf 12885450816))) (node (node (node (lf 43432789794827) (lf 136355683172466) (lf 43432789794827) (lf 43432789794827)) (lf 7852204085) (lf 53332287348809) (lf 8658067577)) (node (lf 963870385950048390) (lf 11946770586) (lf 860261) (lf 117657408552976)) (node (lf 417827) (lf 127007083520135) (lf 68726792478765) (lf 12886237248)) (node (lf 1417387) (lf 62127843434573) (lf 136905641320629) (lf 14362894422))))) (node (node (node (node (node (lf 1138823) (lf 15436636262) (lf 1138823) (lf 1138823)) (lf 15906218125) (lf 62128917192781) (lf 136905641074869)) (node (lf 43433863667727) (lf 1515701) (lf 53332287332377) (lf 8658034785)) (node (lf 84122774184073) (lf 1482909) (lf 1941733) (lf 131951059927056)) (node (lf 1859747) (lf 8486430125394151096454) (lf 132507057873101) (lf 786467))) (node (node (node (lf 10134610055) (lf 133054732320846) (lf 10134610055) (lf 10134610055)) (lf 62125695688745) (lf 14430150867) (lf 66528306077785)) (node (lf 7674638247921714299016) (lf 828762948696850582) (lf 14832722075) (lf 3326245)) (node (lf 10537361555) (lf 4228309039) (lf 15503777959) (lf 128653061865496)) (node (lf 100617059377319) (lf 14564270217) (lf 1925327) (lf 11677491246))) (node (node (node (lf 900803498022609030) (lf 16241279072) (lf 900803498022609030) (lf 900803498022609030)) (lf 132504104607917) (lf 14564368595) (lf 8389615731)) (node (lf 7748434236364146507923) (lf 66524816023605) (lf 16980353229) (lf 3162443)) (node (lf 18144022470681) (lf 811075) (lf 136904835670185) (lf 128653330300956)) (node (lf 7046766631) (lf 8634004080183119200394) (lf 1085497268139327664) (lf 113261912113206))) (node (node (node (lf 112709673787531) (lf 131956831289446) (lf 112709673787531) (lf 112709673787531)) (lf 133602945179827) (lf 119311441748119) (lf 1056891)) (node (lf 100615582834835) (lf 136901614280857) (lf 4722803383716452892704) (lf 3187075)) (node (lf 53330676293657) (lf 1630279) (lf 15906726091) (lf 1875998)) (node (lf 10994736873683535806474) (lf 423382350740144198) (lf 1099011914909499570) (lf 12885729344)))) (node (node (node (node (lf 1204363) (lf 16107724912) (lf 1204363) (lf 1204363)) (lf 279249568330498062) (lf 114912858316945) (lf 8121147507)) (node (lf 113809185431687) (lf 2007221) (lf 136903762043093) (lf 8657838145)) (node (lf 101715094462601) (lf 2072733) (lf 531481937547378758) (lf 85772107743256)) (node (lf 1482915) (lf 5973286983) (lf 139104396091597) (lf 15436374118))) (node (node (node (lf 13355901063) (lf 15369683030) (lf 13355901063) (lf 13355901063)) (lf 62126769446957) (lf 14295916691) (lf 4722911483303528431672)) (node (lf 1204243) (lf 101167352037526) (lf 14765605018) (lf 3309875)) (node (lf 1286299) (lf 576496490592534576) (lf 62129454243913) (lf 138548666662936)) (node (lf 127004935774343) (lf 58829174317131) (lf 1695919) (lf 11677728814))) (node (node (node (lf 5033517067) (lf 15436914790) (lf 5033517067) (lf 5033517067)) (lf 132503030800529) (lf 14832836821) (lf 68727732084845)) (node (lf 99516339658901) (lf 94300641436780481642561560) (lf 1135028616360984732) (lf 3162467)) (node (lf 18144022437905) (lf 1859779) (lf 9150666052578913616040) (lf 138548935098396)) (node (lf 12416524455) (lf 7315628109) (lf 67627683307571) (lf 15369420854))) (node (node (node (lf 918828892453707914) (lf 131957099724906) (lf 918828892453707914) (lf 918828892453707914)) (lf 16308953267) (lf 972895731106496662) (lf 1007735)) (node (lf 118209782161559) (lf 136901614182553) (lf 106994141352965631956762658) (lf 9663922192)) (node (lf 106113677893777) (lf 98530627489893313900199942) (lf 15772246187) (lf 16241279006)) (node (lf 11745452171) (lf 114912858300615) (lf 68727329415253) (lf 131954281152576)))) (node (node (node (node (lf 1597587) (lf 16913031292) (lf 1597587) (lf 1597587)) (lf 11879702671) (lf 132505178579089) (lf 7986896999)) (node (lf 927837190414786698) (lf 4353710855362368127014) (lf 136903762043033) (lf 3293443)) (node (lf 119309428007049) (lf 16980123821) (lf 15638257891) (lf 100065759117336)) (node (lf 1482925) (lf 14027399367) (lf 8855504637150434525356) (lf 16107462768))) (node (node (node (lf 92918464454791) (lf 133055269191766) (lf 92918464454791) (lf 92918464454791)) (lf 106114751783085) (lf 16309182611) (lf 136905641107641)) (node (lf 12013707411) (lf 31339772813337) (lf 68725987057749) (lf 3195205)) (node (lf 414348759850500116) (lf 576496490189815840) (lf 108807751456828358694338600) (lf 100066027552796)) (node (lf 6715398561535624495238) (lf 13893214411) (lf 576522881959002160) (lf 128654538260526))) (node (node (node (lf 11476787339) (lf 16108003440) (lf 11476787339) (lf 11476787339)) (lf 8855301943827497287824) (lf 14832803989) (lf 576529479968391276)) (node (lf 30238650343447) (lf 106115288719529) (lf 6376054863) (lf 3309929)) (node (lf 53328528793617) (lf 1745091) (lf 67627280850987) (lf 12214255646)) (node (lf 15637815465) (lf 13758980237) (lf 4501537042520552914994) (lf 133053121708086))) (node (node (node (lf 43432789811215) (lf 133057014022256) (lf 43432789811215) (lf 43432789811215)) (lf 3825639475) (lf 1777753) (lf 974911)) (node (lf 963853893275631750) (lf 1466523) (lf 8929260084949279064226) (lf 105562780467216)) (node (lf 105563922071696) (lf 113812943986823) (lf 68727060930667) (lf 12214255651)) (node (lf 1417261) (lf 936862535504150670) (lf 112434676543674628493180980) (lf 13825065027)))) (node (node (node (node (lf 9597689991) (lf 15369617486) (lf 9597689991) (lf 9597689991)) (lf 1450033) (lf 1728595) (lf 7986798647)) (node (lf 2951695242168969052172) (lf 101717107957927) (lf 977398781112287384) (lf 3195173)) (node (lf 7969822186296669536392) (lf 1135012671294636188) (lf 128108608413863) (lf 117657945423896)) (node (lf 1368103) (lf 14564335817) (lf 1974503) (lf 16912449571))) (node (node (node (lf 92919001391241) (lf 1876064) (lf 92919001391241) (lf 92919001391241)) (lf 97318524493969) (lf 7852433491) (lf 136905573990584)) (node (lf 14161207443) (lf 31339772715033) (lf 68725987057693) (lf 3342661)) (node (lf 14832345237) (lf 106115221553312) (lf 136904835915945) (lf 117658213859356)) (node (lf 8486322024707295297670) (lf 129206375243915) (lf 16175177937) (lf 138550143057966))) (node (node (node (lf 13624500363) (lf 16644874360) (lf 13624500363) (lf 13624500363)) (lf 63225610002451) (lf 4353854988144777773126) (lf 16980549869)) (node (lf 47830836371475) (lf 136901614297257) (lf 53332555800609) (lf 3309941)) (node (lf 53328528777233) (lf 1745101) (lf 549498535348551754) (lf 13825064990)) (node (lf 8560118009301034123400) (lf 15906611405) (lf 133605898215603) (lf 13087801408))) (node (node (node (lf 43433863536651) (lf 138554706460786) (lf 43433863536651) (lf 43433863536651)) (lf 12416622771) (lf 66526963769431) (lf 8658067569)) (node (lf 1253401) (lf 1581237) (lf 893029) (lf 9664462864)) (node (lf 811043) (lf 127008023109831) (lf 68727060930637) (lf 1597603)) (node (lf 1450157) (lf 53331750412361) (lf 139104664576213) (lf 786499))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eba441c43108d9 0x160a442c6ff045a 0x8cc3d2488789fe 0x8ac37b4889845a) (w 0xf9a444c8890de6 0xd92445c40109a6 0x1844287488d873e 0x224603a820e911f)) (q (w 0x1452449c2290669 0x14b442448958346 0x123439248979082 0x211424687289133) (w 0x2264420489b90f2 0xe7c250489990d6 0x227e24a8364913b 0x228629686110c55))) (q (q (w 0x228e19183210f45 0x564452c4d509cd 0x219c2068702914f 0x22ae0e782aa9153) (w 0xa5a456c6110cf5 0x12aa457c321057a 0xf4444648b18782 0x103c20983649167)) (q (w 0x22de1b3845e916b 0x160c35c86e10db1 0x68c106458386a2 0x3ac0d882ae8db3) (w 0x22ee1fc84e69173 0x139a45ec22b0669 0x1d6245fc40d02ca 0x11ca460c7c10652)))) (q (q (q (w 0x184c41848c381da 0x187441c48c58c22 0x1eb2462c8c510d6 0x1f62463c7bd0c26) (w 0x1f22464c6130c42 0x232646488390c2a 0x232e30886150fa1 0x232c3ec861f10d5)) (q (w 0x5640aa86fe9197 0x18a631485ba919b 0x62467c33509ce 0x1832468c18504e6) (w 0x8ac10648d38516 0xe5c1cf8472841b 0x1844296851291ab 0x2366296863091af))) (q (q (w 0x190a293c52708e5 0x17e42f248db892e 0x237e192833291bb 0x672470c3030fe9) (w 0xc3c47048e385c6 0x23962a0863a91c3 0x239e3fe87850031 0x48a474c24d067d)) (q (w 0x1a3c3ac48eb8936 0x135427248ed8ec6 0x23c6341884a91df 0x23ce3d088170031) (w 0x1df63ef877d0031 0x23d63c488010031 0x1a9c1a8869b0d7d 0x238e17488e291ef))))) (q (q (q (q (w 0x23e626383b7095d 0x20b244fc491113d 0x1e9247dc4d309ae 0x206247ec7e10b5e) (w 0x23ee47d875f09b2 0x12aa3c5c78b0031 0x199247fc34b069a 0x1f1a480c5070a12)) (q (w 0x1f02481c8290c2a 0x1d82482c7e30c42 0x62483c7570c42 0x20e2484c7c50ef2) (w 0x242e3f187c9057a 0xd92486c6210fb5 0x11fc3ec490f898e 0x18fa488c7cb0f92))) (q (q (w 0x74c0ce4913892e 0x1f9415e8848922b 0x184c42449178f96 0xb841554919905a) (w 0xbfc11e819c9237 0x7fc3e787790f46 0x218c3d088e28ef3 0x672471c301060a)) (q (w 0x1e843df891d846e 0x191c32c491f90c6 0x98434a86ac9243 0x8f43df46958d46) (w 0x1e140ce46a3923e 0x1ad41a846ad905e 0x218c3d0819c8f0b 0x247e30a87708f43)))) (q (q (q (w 0x1a6c35349238eae 0xc843ab469b8312 0x24962fc863e8d4f 0x249e26c84d10ec5) (w 0x245248ec23d1239 0x18fc32185090bfa 0x14242f149158302 0x11c2495c5031253)) (q (w 0x614158492d8866 0xd3423a492f8302 0xc9c3d249318692 0x1fcc30787f09267) (w 0x1f0430a87f2926b 0x1f2c30a8848926f 0x1f8c30c87f09273 0x24f62fc85e29277))) (q (q (w 0x21ea49fc4d109c9 0x18ea4a0c86d0a76 0x14ec41849438bf2 0x19f44244945906a) (w 0x1a2c42449478d02 0x1a1c3f949498d0a 0x1a24424494b8fca 0xaa24a5c94b0d1e)) (q (w 0x34a4a6c181030a 0xa361468457027e 0xaa21c4c3490711 0x25340d9891d0502) (w 0x1eac26d875488af 0x25361e184aa923b 0x1dcc323826f0edd 0x2546323867a929f)))))) (q (q (q (q (q (w 0x254e3ac83230ea9 0x254c192832b0f49 0x2556192833492a7 0x255e23183eb1031) (w 0x25663ba87a90031 0x24be498892f0031 0x624adc4630fc5 0x1d823c0c7f90f02)) (q (w 0x2576493882d09aa 0x257e42084d50ed1 0x25863b784ed0ed5 0x211c4b1c4ed1085) (w 0x34a4b2c96109aa 0x135441f42838506 0x13543a949678ece 0x13240a147898f12))) (q (q (w 0x140c28485e092d3 0x25b6195821092d7 0x20da0ddc1810375 0x21e24b7c61d0c2e) (w 0x25264a488450d0e 0x25c628285090c79 0x39c4b9c26d0555 0x1eb423f87bc92eb)) (q (w 0x25e606d829a92ef 0x25ee33c866b1125 0x28a4bec4830c5d 0x15824bfc05100ae) (w 0x73c0dc49818aee 0x261625f89209307 0x18ba4c3c41f0ba5 0x15dc32a4989891a)))) (q (q (q (w 0x263621383649317 0xeaa4c7c2590ba9 0x141c2cc499183b6 0x264e0f082128b33) (w 0x265617e81fd03e9 0x1a74348c6e70d21 0x7944cbc189000a 0x17b43b8499983c6)) (q (w 0x114e22980d29337 0x267643982bd0fd9 0xa724cdc99b0ee5 0xb0c4c4499f84b2) (w 0x26862bb865a9313 0x133a4d1c2bb0535 0xaf439649a58892 0x6040dc49a78576))) (q (q (w 0x1e8c15e87a48373 0x26ae161862e9353 0x13da4d6c1a30425 0x195227bc1870a06) (w 0x8b42dd49af897e 0x26ce33589b1881a 0x1d7a4dac1a3052d 0x1d8a4dbc4d309aa)) (q (w 0x26de4db881b09b6 0x17ac33249b98782 0x26f62c286649377 0x26fe38884d50e41) (w 0x1d5a4e0c2bd0eb1 0x20524e1c7cb09aa 0x16e24e2c7df057a 0x221410749c78aea))))) (q (q (q (q (w 0x272e116820e9393 0x12ac487c4c3121d 0x19e44e487ae939b 0x4c421984b29393) (w 0x274633c89ac939f 0x6447a84d50eb9 0x114430447898f12 0x27560d1821093a7)) (q (w 0xb0c4ebc0d70531 0x174c2ba89ba93b3 0x1ebc26a875493b7 0x277e09884ac93bb) (w 0x1daa4f0c375121d 0x19924f1c84309aa 0xa3c30449e5851e 0x15d42af49e78cca))) (q (q (w 0x27ae20f85d893d3 0x27424f6c44b0871 0xd3425949d180e6 0x17ac31749ef8696) (w 0x27ce295888e93e3 0x1ad4363c6e70d8d 0x12ca4fac3510766 0x60c4ca49f78782)) (q (w 0x16e24fcc2fd132b 0x8a438349fb843e 0x82411589fd8f72 0x27f644489fc93ff) (w 0x280633a866b11b1 0x1fca501c1e105f9 0xdd42394a058586 0x282621884b2940f)))) (q (q (q (w 0x6ea505c5770b71 0x13543f248ab9156 0x14b43164a0d8eb2 0xb40188474941f) (w 0x284e22783649423 0x28561ec88d508e2 0x285e014803107ed 0xd9250cc39908e1)) (q (w 0x1f0250dc451074e 0x287615982c3055e 0xac250fc38108e9 0x6441794a2184b2) (w 0x28961e984ac9447 0x18ec321828b0c15 0x28a62f6862c944f 0x95612b819104a9))) (q (q (w 0xfda12bc1a30a21 0x276c2af4a2b876e 0xacc295864293b7 0x28be29685b6945b) (w 0x1532518c27f05e1 0x28ce31d863f03b6 0x16d251ac1d70c85 0x73c0dd4a378aee)) (q (w 0x28ee45582b09473 0x1c4e38d87130031 0x179238dc3f308d9 0xa1c19f49f193e2) (w 0x1434886b4947b 0x16a427a469186a2 0x14b412b46b58b5a 0x1984147860c947f))))))) (q (q (q (q (q (q (w 0x28fe33a8a3e9483 0xac20c5c18b0031 0x14b42dd4a4384de 0x1bf41168210948b) (w 0x292613782fc948f 0xcfa47bc8f70311 0x11443324a4b83fe 0x293e2fc8664949b)) (q (w 0xc7a528c5470c75 0x13d2529c661051e 0x10c1b244f58a06 0x1a3c3fa4a55832a) (w 0xe641c24a578d02 0x296620684e6870b 0x12ba52dc43108e1 0x230a52ec4c70776))) (q (q (w 0x11542f048c3913e 0x298621684ad14bf 0x298e33986670661 0x19c4333848109c5) (w 0x18ec0ed863e94cb 0x286650c847494cf 0x29a34ac6950311 0x1182534c3d907c2)) (q (w 0x138a535c6710cde 0x10c42558a6d896a 0x289651284b294df 0x17a24c4c6151311) (w 0x183c33d4a7184de 0x29d6340867a94e7 0x12b4255805d078d 0x29e6341833094ef)))) (q (q (q (w 0x29ee14285dd0c11 0x19ea53ec6890661 0x15c417e4a7f8d1a 0x2a0e20083e89503) (w 0x2a1632485770abd 0x2a1e012839d0091 0x100c2734a8983b2 0x14b424686309517)) (q (w 0x3642408462951b 0x2a400f8048951f 0x9bc2f1401f815a 0x14bc20585b48093) (w 0x2a4e20085b49523 0xfa254ac0db08c5 0x118a54bc0770806 0x2a6e3aa8a9981ca))) (q (q (w 0x139a54ec1f31491 0x12342714a9f87fe 0x2a8e125833e9543 0x118a552c1cd0375) (w 0x12fc2714aa786da 0x6ac16e82ae9553 0x1afe35f83509557 0x1e8a556c3290f45)) (q (w 0x22843dc4aaf9532 0x1ee4296888e9143 0xca44eb4ab18f6a 0x2ace0b3833093af) (w 0x143a55ac5650bc1 0x22843da4ab78a5a 0x2ae60a58a629143 0x2aee236802f08e1))))) (q (q (q (q (w 0x159c25584551569 0x2af601b80a6956b 0x2afe55d838708d9 0xaba560c5eb0ca9) (w 0x16e2561c031005e 0x11dc2704ac58802 0x2b2630e867a958f 0x138a565c52b0b69)) (q (w 0xb40dd4acd88ee 0x2b4615482ab159f 0x2b3a569c0d908c5 0x2b3e15482ab0326) (w 0x2b561778acb0c85 0x2b5e1ef83d50955 0x1ecc3d48ab506ca 0x2a4e3458a92956b))) (q (q (w 0x117a56cc36d08bd 0x2b540ce4adb89a2 0x120451987150bfa 0x10041b68adb08ee) (w 0x1ecc3ba85a70f56 0x187455a841f0aea 0x13923bac7b90f6a 0x1dd43d64ad5829a)) (q (w 0x1a042c3858d0862 0x10b41b285890f7e 0x1ebc3d987a9156a 0x2b6e2d387aa8eeb) (w 0x1dd43de852d1526 0x10b41b285870f72 0x15d43d487b30f5e 0x254a2c3c7b5156a)))) (q (q (q (w 0xb5c1544775860a 0x2b7620084e0956b 0x178a56fc0bf0555 0xd42570c5fd04ce) (w 0x16942c346b98d72 0x2b8e29d863a8b0f 0x2afa572c2db055d 0x2b1a573c401158e)) (q (w 0x59c2734ae98802 0x1382576c7a515d7 0x5742714aef896a 0x293c25a84cd0e6a) (w 0x1eac48e8ae6899b 0xeec25584b50b4e 0x1ee43d987a906ca 0x2bc630f867a95cf))) (q (q (w 0x139a573cae70f5d 0x1a2c3d74af3829a 0x1d540a6893e95eb 0x1cd42d387ab0802) (w 0xeec25584b50992 0x1ee43d987a906ca 0x15b42f4493f8f5a 0x2b9c49f87ae95ef)) (q (w 0x293a49fc7b915ea 0x74c2a64ae7921e 0xaba57cc64315eb 0x3bc2504afb95ea) (w 0xd4257ec46d08ea 0xeec25546bd8d7a 0x17a4142860c95ff 0xdb44474b018bc2)))))) (q (q (q (q (q (w 0x2c0e0ad8330911f 0x14b430886850c55 0x7ee0fd8582960b 0x143c28a81c70a71) (w 0x160e0ac8754838f 0x123423880e90e29 0x1dc1f44b0788ee 0x2c2e03b83ea9613)) (q (w 0x12aa49fc59d127d 0x16742b58a33089e 0x2c3e09984b2961b 0x2c32588c36d1115) (w 0x24fc2fd85e10f66 0x2c4e1b6850e961b 0x222c58ac59d0f71 0x2afc3d6836d162f))) (q (q (w 0x12ac1d683c10f56 0x115422887b50f52 0x16d258cc7af127e 0x15ac255457f8afe) (w 0x2c6449f844f0bc2 0x223e296888e927f 0x1eac55f87b90f5a 0x1ed43d485a70b3a)) (q (w 0x17842758b0d0f7a 0x138a49fc93f1632 0x2ab43aa4b0d82be 0x2c6634387ae955b) (w 0x1cd24d4c2a91351 0xdfc2364ad595aa 0x24fe2d2893e9637 0x29f258ec61d15b1)))) (q (q (q (w 0x22843de4b1f859a 0x2c8615d83349143 0x18fa564cac90f69 0xd3c27b4b2385b6) (w 0xa0e05b828289ef 0x6da27ac18709e9 0x6040df41b78302 0x18262848608837f)) (q (w 0x13e2305c5090c15 0x61413a44f9830e 0x7d60c181f484eb 0x6f221cc34d0871) (w 0xd241c341bd8302 0x234e28488d2870f 0x165a306c5090c19 0xd2c1e345978a0e))) (q (q (w 0x22ce1a588b2878f 0x15222a5c5050a95 0x14142a645498a0a 0x153e282854e8a9b) (w 0x27f22cdc5070b35 0x6044c149fd865a 0x286e2848a1a9307 0x274a4f6c34d13d9)) (q (w 0x61c35a49d38a12 0xe161a483848d6b 0x290253dc50914f5 0x13f429a4a4188aa) (w 0x17de28085f68a6b 0xdca592c68f114d 0xd0c1da43738682 0xece1a183b2876b))))) (q (q (q (q (w 0x14da0f3c17b03cd 0x13f429c453789fa 0x9860be82608a73 0xdc2212c3450849) (w 0xd041b743718682 0x13be0bf84ee86df 0x2622278c17f09e1 0x3ac55549898d0e)) (q (w 0x22fe34588be9557 0x115a52cc68b14b1 0x24c450a44578672 0x28761668a1c942b) (w 0xa624ccc17b1331 0x13442314b278652 0x2cae34784e29653 0x2a2a596c4d309cd))) (q (q (w 0x13545474a8b89b6 0x2cbe34585b4951f 0x2c2a54cc6211531 0x1a1c5464b0b89b6) (w 0x2a562408a94951b 0x233a598c6210cf5 0x28344ad48cf8d12 0x23ee47d895692b7)) (q (w 0x1234bc6970009 0x1a4c00246998d32 0x1a4e34e8188800b 0x62234ec69f0311) (w 0x1a940c4469f8d42 0x1a8635b83508313 0x188a1a8c6bb06a1 0x1b9431146a58dc6)))) (q (q (q (w 0x1ade37386ce8c47 0x1aa235dc6e70d81 0x1ba400246a98dce 0x1a76374869c800b) (w 0x1a7a350c6e90d41 0x1b8435c469f8dc2 0xd4636e83508d73 0x1af234bc6cd0d2d)) (q (w 0x1acc35846bd8d9a 0x1a6635986988d63 0x620c0c1810031 0x61c00c418f831e) (w 0x60e0c18018830f 0x620c2c1850031 0x1d4c00c418d831a 0x1b063c780188d67))) (q (q (w 0x62366c79b0031 0x1ccc00c46cf8f2e 0x1b863ce80188dbb 0x62371c7930031) (w 0x2c0ce40198de2 0x46008819c8017 0x67200ac0150339 0xd1c277419d8efe)) (q (w 0x13c61a384f089df 0x13c2277c4fb09dd 0x200c3c544f189f6 0x1b9e1a784f48dcb) (w 0x1ad227cc50309f1 0x112c53d46b58a06 0x1bc62848a408dd3 0x6720c3c34f030d)))))))) (q (q (q (q (q (q (q (w 0x1d74359419d9006 0x1b0640386c08d67 0x1b3a366c8130d99 0x1cec36e46cf901e) (w 0x1b8640a86e08dbb 0x62371c80b0dc5 0x185445740198df2 0x1cce2698a828df3)) (q (w 0x2a6239dc1571515 0x1844546475389b2 0x1e2e3108a948eff 0x6123c7c0230375) (w 0x28ea3c9c0110016 0x27e23cbc009017e 0x11823cdc00f0186 0x11823cec75501ca))) (q (q (w 0x112452f480381b6 0x178c22585e8915f 0x29060728b2692af 0xf9a52fc59f0f71) (w 0xb341984a7b86ce 0x1edc54287b89517 0x2a562d587aa951b 0x165a54cc3ef0955)) (q (w 0x192433d4b33840a 0x231e463867a966b 0xaba584c4051611 0x15c0fa4b37836a) (w 0x27ee4fd833e9673 0x4400a800b12b1 0x2cf61d683e89677 0x2cfe07880f312b1)))) (q (q (q (w 0xece2b0804f0765 0x29225a0c1cd0551 0x19ea4cac26f132a 0x11d25a1c0d914d6) (w 0x13b42e94b458706 0x2d2616c8714968f 0x2cea5a5c5a50f6d 0x2d363d982e505d6)) (q (w 0x11825a7c5750b69 0x19925a8c48301b2 0x17ac2e94b53969e 0x2d5e35e86d696ab) (w 0x2c125acc5a50f69 0x16ac3da4b5b8bda 0x2d7e2138abe96bb 0x1eaa5b0c41f08bd))) (q (q (w 0x192c33d4b638b42 0x2aec05d895896cb 0x12b402e8b6788e2 0x2dae2138b698956) (w 0x1ed25b6c2b30669 0x15dc32b4b6f8b3e 0x162c1438b3a96e3 0x180c533863f0cca)) (q (w 0xacc53c4b738f66 0x2dd6599866494f3 0x180c3324b778c06 0x107c1d684aa96f3) (w 0x2df62f5863e96f7 0x18223cbc0c50f2d 0xac23a4b7f851e 0x2dfe5bf86649703))))) (q (q (q (q (w 0x2caa59dc7b31675 0x2b743dc4b8382c2 0x2dfc2278a4c970b 0x2e1e1e486bc949b) (w 0x2e263d283190e69 0xaaa5c5c16702ba 0x9f42fb4b8d85a6 0x10a42f045f78c62)) (q (w 0x17dc3154b8f8bfe 0x2e461ea83c68bef 0x26f45bf845116d5 0x3b423a4b938b0a) (w 0x1341da4b958706 0x292026c3eb07ce 0x3cc5a24b9787ae 0x45408b80a4968b))) (q (q (w 0x29dc25082ad07ae 0xe6429286f31166 0x11d439d845109e6 0x1d5404d85e50bd2) (w 0x2d144ac80c101e2 0x12ac256805d16ce 0x1ed43d187bb0862 0x19ec30886150c1e)) (q (w 0x1ef41f287b30f52 0xdca08ac8c7096a 0xf3c0fd40018002 0x7ee29685b50b76) (w 0x2da2156c36708e5 0x29cc3dd4b458862 0x231c08a8477168a 0x133a08ac7bd096a)))) (q (q (q (w 0xcc2463ca09025a 0x18445b74b6982b2 0x1ef433d8115170a 0xd641ad88c6822b) (w 0x231e218893f078a 0x296a4c5c5ed1315 0x183c3d187bb01de 0x123438a867b0c2a)) (q (w 0x1ef408a847712ee 0x1cd45798754822b 0x2bce25a84ad025e 0x12ba5b7c1b50561) (w 0x2d2a5ccc133078a 0x4543dd8b4b8c96 0x2e762ce87b69737 0x2d845794b9f8c96))) (q (q (w 0x2e7c3dc840109c2 0x19bc5cd87b506da 0x4543dd89770f5a 0x4cc1e284b095e7) (w 0x2e86141811e9737 0x2e8e20081531149 0x26a25d2c40109cd 0x1e940d78a7d0566)) (q (w 0xc3418282f71676 0x1d540a686650c02 0x4c41ea89590e6a 0x12ac53b8133025e) (w 0x1efc1f287a9095a 0x7d24d4c7b70c92 0x1ef25d3c2fd061a 0x4542d28af31352)))))) (q (q (q (q (q (w 0x1e8c1378b6e9353 0x1d5453580d501ca 0x2dbe21b841f12b2 0x17c524879d0f45) (w 0x19bc5b78133095e 0x45420f89770f5a 0x2e123cecaf31352 0x12d44bb89a98b3e)) (q (w 0xeb458b479d8f3a 0x2abc3d48a7109ea 0xdb433784ab0eaa 0x25dc579879d0f6a) (w 0x2b3a557c1150f5a 0x1792567c60d11a6 0x13d258bc26f0de2 0x2dbe3d48a710b3a))) (q (q (w 0x2dbc3d1836d1535 0x1ed425a8add0f72 0x19bc3d689770f3a 0x2a6e08a8aaf15e6) (w 0x2a6a557c14d0ea9 0x1e743da836d16c2 0x25dc3d681150cde 0x1d540a68b2c8f3b)) (q (w 0x2a6e256812f0e6a 0x14b42008b4f16fd 0x1ef43dc8af38f6a 0x100454d84271696) (w 0x192c3db8b930f72 0x1e743dd86470f7e 0x29ec2374b4b822a 0x4c41d6895901da)))) (q (q (q (w 0x1ee420084ad0956 0x29ee3df8b991726 0x9d25a7c38308e5 0x2ea617e8b6f8502) (w 0x25640768b4f15e5 0x1c5453d8433084e 0x1ee45a58477091a 0x1efc3db8b991726)) (q (w 0x1ef43dd86470c96 0x2c5253dc79d022a 0x11dc54d8af38802 0x17a254dc431168a) (w 0x11d41c184f505ee 0xd641af84a101da 0x4c44ac8a9b14ee 0x2d1425684ab00ba))) (q (q (w 0xf943d48a7b0862 0x2e7c3dd4a7b8f3a 0xeb44454a9b822a 0x2bbe2008aee9697) (w 0x1ee42008aaf09c9 0x1efc26587351536 0x29ec25a87bb0c8e 0x234417e4a9b822a)) (q (w 0x19245ce4aaf86f6 0x2e2c2714b938f7e 0x12d423684950e2a 0x13d433085e09717) (w 0x2e76218859d06f2 0x2e7423684771715 0x1ecc3d48b93121e 0xb0c3bf4b8b8862))))) (q (q (q (q (w 0x11b424a87151727 0x2c042758ab106ce 0x24fc2d2835b0f6a 0x2c5c32487a30f6e) (w 0x10c43de87b30f7e 0x2b1c2364b9d8f72 0x1eda563c401096a 0xf1455885b50aa6)) (q (w 0x2c1c4ac81331412 0xde43da852d170a 0x243c563836706f6 0x2e2c3dc8401173a) (w 0x29ec25a8a9b0862 0x4543de87b30f52 0x9ac2f141158f3a 0x30c21c45538c02))) (q (q (w 0x3143cd479d895e 0x15fa53dc4390f37 0x107c2eb43fd87fa 0x163c5bf4a9b84b2) (w 0x2b1e1e384ae9563 0x29dc21c800f0186 0x2e1613782a8960f 0x34a5c5c2b30c61)) (q (w 0x2ce09081230166 0x1eba5cec30d1675 0x12fc2724115822a 0x2eae1ad8a26973f) (w 0x2eb626484c506c9 0x19ea5d7c251067d 0x13925d8c7b50c2e 0x16945d84bb38802)))) (q (q (q (w 0x1b1c3c24bb58f76 0xdec239404d809a 0x2d5e5ab8536976f 0x276a5dcc58f0cc9) (w 0x12b4257841f075a 0x2eee2008a5e93b7 0x11925dec4770c7d 0xd92211c42301be)) (q (w 0x2d3a5dfc493091e 0x12641b24b4f81e6 0xcfa5e1c49b1783 0x11545134bc585da) (w 0x113c1ec888c978f 0xd6c2a08a26911b 0x2f2e09f81229793 0x13145d6853d144d))) (q (q (w 0x1ecc3d4814d0e6a 0x18fa5e6c4b509ca 0x1e742554bcf8c16 0x2f461438b3a8f3b) (w 0x2b525e9c2ed0c85 0x2b5625a84cb15e6 0x16e41ca81c916ad 0x139c25b84bb0b6a)) (q (w 0x18943d387b109ca 0x4543df84010a16 0x11cc28f82ae8393 0xb845abc0ef0c86) (w 0x1e8c0e481530e2a 0x19ec30c87ad0c36 0x1eec08a859f0f72 0x1efc2cf87b90aee))))))) (q (q (q (q (q (q (w 0x1e9417689fa8393 0x5140a981590e2a 0x15dc2738401022a 0x11dc2cf87b90802) (w 0x2ec43df87b70392 0x2ed43aa87af0f76 0x73c15181b68393 0x6de2398529005a)) (q (w 0x15d433286051739 0x1ebc20081150b6a 0x27ee08a852b0a7e 0x18ec14582df1739) (w 0x167c3dc89fb0c86 0x185c30d87b50f46 0x72408a87bb0cf6 0x2c940a68b8893f7))) (q (q (w 0x2e26200847709ce 0x2d4e295863316a5 0x2f5630282d50c79 0x2ec42cf8b890f71) (w 0x1ebc3dd81c913f6 0x2eec5e641c98eaa 0x27ee3dd8bb1022a 0x2ec423b84b51351)) (q (w 0x190a4fdc7bb13f6 0x2efc29e8379036e 0x186430b87ad0f6a 0x27ec48784c70cf6) (w 0x1ea45da84f90392 0x1ebc3dd81150f66 0x1e2c3d141b78eaa 0x72617782df0e2a)))) (q (q (q (w 0x2dcc58883ad0f39 0x16743dc87ad0f6e 0x1ebc3db85a50f6a 0x15ca4fdc7bf022a) (w 0xeec52e858905f2 0x2d345b487a496e7 0xd942a386430566 0x2cec4fd8b6b16e6)) (q (w 0x1ecc3d4830d0612 0x1edc2d284f7022a 0x1eec32387bf0c96 0x72459d49fb8f5e) (w 0x1ebc56a89fa8393 0x1efc32587b70eaa 0x27ee3dd81b70c8e 0x2f0256ac0d91651))) (q (q (w 0x2b5438a849b16e6 0x16943da84f706da 0x4543d987a90f5a 0x169427b4b6988ee) (w 0x2efc5c4cb7316d7 0x4543d987a916d2 0x192c3df87b713f6 0x1d540db866f0c8e)) (q (w 0x289a0dbc7bb0f5e 0xac24fdc35b0742 0xb5431f4b6984da 0x182a5dac6071763) (w 0xb7c59d4bbb851e 0x2f3616f86429783 0xfc0904bd78a7e 0x15340c9860a97b3))))) (q (q (q (q (w 0x1ee42008a3697b7 0xc7459d4bdd8a76 0x18745ac431b8636 0x10c449f431d8f5a) (w 0x1ed430e87ad0926 0x2f7e08a81b70b4a 0x24fc5f0c39b08d9 0x2ec62fe8bb097c7)) (q (w 0x1e8a5f1c43117c5 0x11c43da8b3f0c3e 0x2d1421888c70b4a 0x2f9e21b85e897cb) (w 0x6dc5ef8be50639 0x1ea42c38ae697bf 0x18743da45878f66 0x124c18e4be58f5a))) (q (q (w 0x2f8c29e8be4863b 0x17e42c3831d0c76 0xc7608a81b717be 0x2cbe2008577165d) (w 0x171a5efc1671655 0x1e922c9c5930492 0x2cec39a831702c2 0x139418dc2870636)) (q (w 0x14ec27a4be58802 0x18cc59785e10f72 0x2fa63db87a90a56 0x2fae2f0859f09e9) (w 0x1bcc12785931675 0x2fb61fc84030b8e 0x1ee45f585fd09c2 0x2b5c23b8be915ba)))) (q (q (q (w 0x1ea43d98115177e 0x293a5f4c1b70862 0x2fa43df8bef898e 0x1ea42188bbf15ae) (w 0x2fa60db81150f66 0x18743da8ae914bd 0x1ebc18e8be90f5a 0x2fa620088a495d3)) (q (w 0x178427a853b0f72 0x54c23b87a90c66 0x22925f8c4970e2a 0x17f45f64bf388ee) (w 0x2fcc20087b917d6 0x1c543aa815317e2 0x10c45df849715ae 0x2b2a5f5c7b30f52))) (q (q (w 0x1edc2bb87af0802 0x9bc2f24acb863a 0x2cda5f8c1b717db 0x4a424f895901d6) (w 0x29dc2568359025a 0x2fc431b85fb0f52 0x1ed431087a307ca 0x1cd45f587ad0c3a)) (q (w 0xc7457484b5097e 0x2cde3d78115036e 0xb8416d8aed0e29 0x1eb431087a308ee) (w 0x100408a81b717d6 0x2922576c31d0f5e 0x256409684af00be 0x18f42ee82a9036a)))))) (q (q (q (q (q (w 0x1e8c59b843715da 0x1eb430e87b50c42 0x12d425f873517d6 0x1ebc08a81b715d2) (w 0x1ed452f8acb063a 0x1efc5f587ad0c3a 0xc743d78115036e 0x10c456b8bbe9597)) (q (w 0x1ee42008b5295af 0x2f0431e4aed8a76 0x1e8c3da8aed17aa 0x2b5c3d686210c3a) (w 0x2b2c2fc8a4f040a 0x1ecc3d48ae9096a 0x2b2e0db87af022a 0x14ac1cd8bdd157d))) (q (q (w 0x1efc3db83e50f52 0x2b0431d4ae988da 0x1efc2bb8b45096a 0x17a415087a29583) (w 0x167c3da84f50c3e 0x2ba456087b90c86 0x19bc3d4843108e2 0x12045754ac18f6e)) (q (w 0xb8416d87150f4a 0x4542958bdc95d3 0x2ba408a4aeb8f6a 0x1e8c57584010c86) (w 0x2b043d6861d0c42 0x1edc3df8115036e 0x1eb430e87b514be 0x297e08a81b71582)))) (q (q (q (w 0x2d142188be1121d 0x293a560c7b30f52 0x2cec4878ae9840a 0x1e8c3da8bb10a7a) (w 0x2b043d686210c3a 0x297c2fc863b14ce 0x1ecc3d4831d1596 0xc763d78115036e)) (q (w 0x24fc52fcb350f6d 0xc7408a84310926 0x2b543aa4ac1836e 0x11dc49f849b0e2a) (w 0x11dc18e87af16c2 0x4542d287b506da 0x2b0656087ad036e 0x2b2e2fe826b0bc9))) (q (q (w 0xc743df8ac114bd 0x162426687149583 0x1ecc3d48bbf092e 0x2b0408a84770f5e) (w 0xc7433d44cd836e 0x162c14381c895ab 0xdb427084b5149e 0x2bcc31e85a50f6a)) (q (w 0x13343d68587074a 0x4542fc84770f5e 0x2fba0e4c1b71582 0x1eba266cbbf15ae) (w 0x1c522c3c4771352 0x2cec3d282ef1566 0x18f41598287169a 0x12d4527820515da))))) (q (q (q (q (w 0x2b042fc87af0b0e 0x17822c3c115036e 0x1ed427a836d16c2 0x72426687ad0b0e) (w 0x1ea423b8ac10bf2 0xc7408a81b70f66 0xc761b68b588393 0x11f423c83fd0099)) (q (w 0x16943da836d15ba 0x1efc3d387b10802 0x1edc5f187ad0a56 0xff432985b487fb) (w 0x14ac2ce87b90802 0xff63df86490f6e 0x28242f48571155d 0x24fc2368b6711a2))) (q (q (w 0x2d1421888c71576 0x160c27245718f52 0x1c545e987a50802 0x15c43d68add0902) (w 0xff43df86490f6e 0x6dc0e487af15aa 0x19243db8b15022a 0x2d621fecad50f7e)) (q (w 0x1e9c3d8804d1522 0x12dc32984010f6e 0x2d143d6831d0976 0x19243db83fd096a) (w 0x1ebc0e48ad50f7e 0x19243db8b15036e 0x1eba026c7bf15aa 0x17e431f8a6717ca)))) (q (q (q (w 0x45402681b70392 0xff61438b9c863b 0x243c1b2858f149d 0x13d42f08571885a) (w 0x1ee429d85410b3a 0x18ec3d987a9063a 0x6dc0e4804d0bf2 0x8145e8431d822a)) (q (w 0x18fc18e84b5149e 0x72402685f914ce 0x2b42026c115036e 0x2bc43d1411584de) (w 0x72600380f4836f 0x153218ec04d15b5 0x54c3aa458783ae 0x13e02789f48ca7))) (q (q (w 0x1e72463c4471161 0x13b4287493f876e 0x181e303863e9353 0x27d61ad86031465) (w 0x2562557c44b06c9 0x6ea560c08f0116 0x2d7256ac5430a76 0x2b5e02687ab0c2e)) (q (w 0x200a54ac04d1529 0x2ddc1b248038902 0x24fe1af893e95b7 0x2b764878b7906c9) (w 0x1edc3258ad70cf5 0x1343d585a70f76 0xbc012811e95af 0x2eb42574aeb8712))))))))) (q (q (q (q (q (q (q (q (w 0x231e22788c695db 0x2482066c0cd018d 0x1a843614af18bda 0xc5c1898b3a95e7) (w 0x8bc118869a8627 0xe0401f81ba845f 0x3bc23982af0242 0x1c5424b814505c2)) (q (w 0x16ac3da81b70ca6 0x1edc324804d0f56 0x1eb42d58ac8836f 0x138420686f3036e) (w 0xc743db864909c6 0x1ebc02687ab0f7e 0xc6a0dbc7bd0f72 0x1c5424b863f14ce))) (q (q (w 0x6dc2fc84e30ca6 0x8c63d78ad70f7a 0x293a18dc3d31425 0x2b261db84a31666) (w 0x2b0456488b707ed 0x17842f1841f018a 0x2a543da84f50c3a 0x13841fc840d0de6)) (q (w 0x17e418e82310f5a 0x1eac3d487bd036e 0x1ee456b87af009a 0xf0c3298a6e836f) (w 0x1eac0778b3f0e2a 0xecc5464231809a 0x1e1435b86c709de 0x1954203840b0be6)))) (q (q (q (w 0x1edc324857709c2 0x1e9c3d8850b0b4a 0x1efc3dc85c9009a 0xece3d78ad7036e) (w 0x1844277c31d14bd 0x6dc3df83b30f6a 0x160c18287a4836f 0x6de3d781b709c6)) (q (w 0x11c21d9c1331539 0x17822c1c43501e2 0x1b1e21486538bf6 0x169c45bc9a10f6d) (w 0x12ca52fc7b90cde 0x13ba537c4370262 0x1343d587bf14be 0x18fc53383fc94bf))) (q (q (w 0x1ef452f83fd8bf2 0x2b060db847715ae 0x1ea444189e11689 0x18944bb8a5f0f66) (w 0x1eac0db84771582 0x6de56b87af009a 0x6dc4f0c04d16c5 0x297e13982fc836f)) (q (w 0x179c560c2f70959 0x1762564c5ff085a 0x2a440274b1584b2 0x1ec42768a8d0ac2) (w 0x15dc323804d0f4e 0xc745ae87b70f72 0x12ec25b804d0f56 0x1efc3dd87af036e))))) (q (q (q (q (w 0x185433d404f93c2 0x1ef450f80f30f46 0x4a43248bbf12b2 0x253425687b7076e) (w 0x2d1421885a70956 0x1cd425a87b30f52 0x13c02687ab097e 0x13e3d781b70f7e)) (q (w 0x2a543da861d09dd 0x13e3df804f0f5a 0x190a094c35f1561 0x1ec629f84ef85de) (w 0x17de35e86df0bed 0x14fc36fc2df0c79 0x17ac2fc88a093c3 0x119c57d863c9143))) (q (q (w 0x1e8a546ca6705be 0xdd423a82311312 0x2e3c2f084a10bd6 0x227c38a85ab09ea) (w 0x12ac45887bd076e 0x2d142188477099a 0x12d43d787b30f52 0x1eac0278ad7036e)) (q (w 0xff44bb4231809a 0xbdc47c43fd88ee 0x19942f182050b2e 0x1684450804d0f56) (w 0x2a541fe831d09ea 0x1ea40278ad70462 0x12d43d7804d0f56 0x231433d404d836e)))) (q (q (q (w 0x10c41ba846c809f 0x8c632e863a836f 0xc4a18ec6050c7d 0x181431e43fd8a86) (w 0x91c1268b4d1676 0x2d3432f863c9143 0xff445085c70b22 0x1a1c3de868f0f4a)) (q (w 0x1a043df868b0f72 0xd942238a769143 0x2d1a458c58f0b0a 0x1ed43db8977883e) (w 0x16743dd85eb0956 0x293c33283d10b3e 0xe7c44688b115ba 0x1ef43dc87bf1142))) (q (q (w 0x1ea4343868b0d02 0x13433486670f66 0x16843dc47a98f5e 0x1ea402687af0d16) (w 0x1efc34087ae8f53 0xbac32148a1809a 0xc4e1fe83131163 0x1e921fec98708d9)) (q (w 0x22843d4868f0626 0x1ebc026868b0f72 0xc4c58c87bc8627 0xbfc59d404d809a) (w 0x18e419f81d703fe 0xc0c55487348627 0x514026866d0f4b 0x1ebc3df83131143)))))) (q (q (q (q (q (w 0x5143d2431388ee 0x75c0ed833f0f4b 0x1efc026866d0a9e 0xc4c1d284770f5e) (w 0x2a46228860a8627 0xa3c31e4a958c7a 0x1cd425f8b0c9563 0x2b5e12586f30606)) (q (w 0x2cea450c8a10f7d 0x228419f81ff15ae 0x2ac423b87bf0cda 0x12fc32c48a1809a) (w 0x2b5e18187349563 0xc4e18988a10f5d 0xc4c450c3011699 0x1ed42008a448627))) (q (q (w 0x19b42d385a50f56 0x2bee026833f043e 0xc0c39a84bf0cb5 0x19b457d87b70aee) (w 0x19b43d2804d0ce6 0x1ef423b87af009a 0x19b431847a58f72 0xacc23b804d0cee)) (q (w 0x2c363368af095f7 0x14b43da85a5116d 0xc0c39a84bf15f6 0x1e9402686730cda) (w 0x1efc3dc83130f7a 0x2d243d143138f5e 0x2b5a3d2c32902a6 0x103427247b5897e)))) (q (q (q (w 0x92c0a686f38de6 0xbfc1818b3b0e6a 0xcfc0ff866d0eaa 0x22de3dc804d0f6a) (w 0x13456bc66d09c5 0x1efc3d788b7028a 0x1c540b886f295f7 0x1962379c7bd091a)) (q (w 0x134339866d16fa 0x1343368afb0de6 0xc4c45b81450f72 0x1efc3da87bf0f5e) (w 0x1e943aa43138f5e 0x1ed4026866d09c6 0x1c5416c8aac8de7 0x1bcc45087bd091a))) (q (q (w 0x1efc3d78313009a 0x1bce48b862c8627 0x1c5601680bf0301 0x12ba3d2c38108e5) (w 0x78410747b594da 0xfac22e84e69143 0x2bee25f8b2a916f 0x233a58cc2cd0fb1)) (q (w 0x7c417e48cf8456 0x120426884e69667 0x268632489a0966f 0xcc259fc22b0665) (w 0x8943494b45858e 0x8940c44b498442 0x7743214b4d8442 0xcca543ca871512))))) (q (q (q (q (w 0xa0417e4a898296 0x54008890896a7 0x17825acc00b0f9e 0x12aa5aec451088e) (w 0x2d625b0c4af0186 0xba419f4b598f9e 0x1a3c33d4b638496 0xc541888b5896cf)) (q (w 0x7741d4801e96ef 0x1a2c2704b79815a 0x22c48444e18ce2 0x23445f34b7d811e) (w 0x178a5cec7c51212 0x2d625d8c26b0bfa 0x2d625e0c30105fe 0x211a5e8c2e305d2))) (q (q (w 0x1e225eec64704de 0x266c4c44be180aa 0x27a45264be38ee2 0x19c42e484ed17c6) (w 0x26e44f184a7075a 0xedc44f89bf177e 0x1d744b3895d136e 0x17ac4c449e989aa)) (q (w 0x13d44f4876f0bc2 0x1dc425489b90a16 0xedc44f89bf177e 0x1d744b3895d136e) (w 0x16ac3b449e989aa 0x13544db89e917c7 0x45c0ec804a93d3 0x174c4dd87728097)))) (q (q (q (w 0x19c433a866b1416 0x26ee0af8730822f 0x285623a8a151531 0x109c255844f0e35) (w 0x25744db875d06ca 0x3cc4e1471b92ce 0x12b405d89e90f12 0xf0c1f7846d111a)) (q (w 0x1d8c4db8a150e36 0x1d744b38365084e 0x26dc207841312ba 0x2c1426e85b487df) (w 0x1dc4296866b1336 0x287c01383f689bb 0x4cc3c4471b8702 0x2a662598131142b))) (q (q (w 0x25744db83ef0e36 0x7844c0877297cb 0x19c099806111f2 0x169c1b289e312ca) (w 0x19c404583f706ea 0x16ac4af875d12ce 0x109c3b683ef136e 0x2fae4ae8be50862)) (q (w 0x2fbe1c0808f07ed 0x2f964ae843317c9 0x2f943c485a117d5 0xfbc4db895d17de) (w 0x2f962d089b687df 0x257a5f5c90f0959 0xb0c4db85ab1402 0x11dc5f2876d1403))))))) (q (q (q (q (q (q (w 0x25742368bbf0ee2 0x259c4db83ef076e 0x3cc3c44bf18eba 0x270a5f9c95d01e2) (w 0x12544df8bf317e2 0xfbc1e1846d08ea 0x2fc64ae89b706ea 0x276e338867513b5)) (q (w 0x276a5facbf31385 0x1dbc2d5895f12ca 0x2fc425484310946 0x26e44f189b712ba) (w 0x27a45fa49db87de 0xf0c4ae846d08ea 0x259455b49e9936e 0x19d428584f5171e))) (q (q (w 0xdfc3b44ab792ba 0x11c42478771156e 0xd9c1c087890176 0x243c21384ad13d2) (w 0x25744b389db06ca 0xedc4dc87630eba 0x1db44db83ef0786 0x13743b7448f97ca)) (q (w 0x30423885e9177e 0x1dcc2bb875d0176 0x259454244dd8866 0xd9426e8a6113b7) (w 0xdd44af84f50f12 0x25744b3837f0702 0xedc1d687630eba 0x123c3b989b70786)))) (q (q (q (w 0x26e44f18be50eda 0x17a43b744dd87de 0x2efc05e877116b6 0x10cc236847508ee) (w 0x29845804a858eba 0x12345ad876f0862 0x276a5f8c7730ee2 0x26fc5f88bbf1106)) (q (w 0x13d454287891186 0x1d744ae89670a16 0xf0c1db83ad0ec6 0xfbc4dc89e3136e) (w 0x123c3b98be50eda 0x16ac4db448f89ba 0x123c25489e889eb 0xfbc26e84f512be))) (q (q (w 0x2ec25943ef8ec6 0x13765e3863a891f 0x28ca274c47709d1 0x282a4edca2717b6) (w 0x19ac2d789dd045a 0xfbc377840d136e 0x1db44f187730ec6 0x169c4db4a8597ca)) (q (w 0x26dc2d38a84978f 0x2f6e330863a950b 0x14b43b88bf1977e 0x131c4d9875d0a56) (w 0x26cc4e381169367 0x10c43b7841f0cd6 0x18ea08bc22d081a 0x45c4ee49b396aa))))) (q (q (q (q (w 0x259c2d085af0eda 0xfbc3778763136e 0x2574218896513c6 0x12ba08bca85178e) (w 0x2adc3b849c78266 0xd9c1ba8adb06ca 0x12ac25683b713d2 0x1d8c4db895d12ce)) (q (w 0x45c3ae8a85178e 0x57c27449e98eda 0x132c1ba873108da 0x10344f484b5121e) (w 0x259c3358be50eda 0x1d8c3ae89b712ba 0x45c54283ef0dde 0xfbe11985ba822f))) (q (q (w 0x45e4db811717c5 0x2a62274c44f0959 0x257423a8a1f07ea 0x223455d49e9936e) (w 0x2ec09987890e36 0x26dc4ae8967094e 0x27a408b84d51002 0x212450089be8e37)) (q (w 0x11dc5df889f1403 0xfd45f9846d1386 0x259c51284b30786 0x1684422880112ba) (w 0x27a408b84d5136e 0x2a16045878887eb 0x280238dc71b07e9 0x2aec0768477177e)))) (q (q (q (w 0x2fcc3c483b71386 0x2ec38d894d0956 0x168442289e907ea 0x20044db895d12ce) (w 0x212a1fac11709aa 0x1c6e2ba8577149a 0xf6c5f788850b6d 0x212c5bf82050b2e)) (q (w 0x225c38d8b050bda 0x211c213866b1092 0x16cc23b811709aa 0x169c4f185af0952) (w 0x257c4ae83f50862 0x28322cbc9b70b56 0xa1c00582eb12f6 0x16dc295863d0566))) (q (q (w 0x2fbc37f8885029e 0x19942ba83db0b2a 0x16bc4ee84a90cd6 0x259c5df89b707ea) (w 0x26fc08b84d51002 0x2d544ae8597092e 0x211c20f86710cea 0xfd421885a712ca)) (q (w 0x13544db85ab12be 0x15822cac95d022e 0x19ac2db85110416 0x2774105c6710cea) (w 0x169c4b289e30b5e 0x257c4ae83f50862 0x15824bdc9b70b56 0x17bc35f869b03c6)))))) (q (q (q (q (q (w 0x14bc2ec85d304f2 0x212c2bb897b0a62 0x165c5df83c90b2a 0x1ffc4b386710cea) (w 0x107c3c3883d1002 0x277408b84d5108e 0x169c4b289e30b5e 0x257c4ae83f50862)) (q (w 0x10cc50a89b70b56 0x12ba13cc3f512ba 0x1c6c2af452f9372 0x12bc1d683b7177e) (w 0x278c27a895f12ca 0x259c33882790a5e 0x45c26a8801136e 0x9e61fa895d0862))) (q (q (w 0x9e427ac5a11089 0x9e608b84d5136e 0x270c51f89b31091 0x19d41d0813317e6) (w 0x10c4423841f0ce2 0x277408b84d507ea 0x25744db837508e6 0xfdc0138be08a5f)) (q (w 0xdd4239852f0a63 0x25741fa8433136e 0x26dc23585308a5f 0x14c64ae83f50866) (w 0x14c423983811429 0x9e44db84af0866 0x270a298c95d07ea 0x1d40998bf313aa)))) (q (q (q (w 0x103c23986ff110a 0x14bc1b2853107e6 0x21144af89dd12ca 0x16ac2d785a7095e) (w 0x26dc4b386790b42 0x10c408b84d51002 0x9e44ae83f5084e 0xfc64db83f107e7)) (q (w 0x257c4ee896504ad 0xeac2d585af0a56 0x2fcc01089c307e2 0xd943c4837508e6) (w 0xfcc4dc83b70786 0x26dc4b3867504f2 0x10c421384331002 0x45c26a895d07ea))) (q (q (w 0x10c42198ba884af 0xfd412b84a512ba 0x27441fb427983c2 0x20044b3890f06ea) (w 0x16bc4ee811709aa 0x128c4db85ab12be 0xfc64ae83f504ae 0x9e41f889811095)) (q (w 0x168442282930ce2 0x9e64db811709aa 0x26dc13c85a71085 0x225a13cc11709aa) (w 0x129447c852b17e2 0x95c400896707ea 0x1354422895d136e 0x19d428843f1822e))))) (q (q (q (q (w 0xfd42188bc712ca 0x17621f9c95f12ba 0x79434d800504ba 0x1ffc338867503c6) (w 0x211c20f8787107a 0x10c45e3896513c6 0x45c26a895d07ea 0x164af81a50342)) (q (w 0x10cc4db808f1509 0x144e4895d07ea 0x143c1b786c30d8a 0x27741f883f3034a) (w 0x16842d78073108a 0x243c1c5837507ee 0xf9449389670cea 0x13544008bc712ca))) (q (q (w 0x16ac4af8431022e 0xfd412b84a3136e 0x82c4f1400592ba 0xfd42188bc712ca) (w 0x7964ee895f12ba 0x19c433a8b150561 0x64c3058a8c8417 0x124c1058a170376)) (q (w 0x14ac44b84dd08ce 0x109c20f896703ca 0x259413c89c3108e 0x15dc2d9895f0862) (w 0x2f1c4f180051096 0x95c25189b70b56 0x45c26a83f512ba 0x45c26a89b709ea)))) (q (q (q (w 0x225a002c9b70b5e 0x19d433585bb1366 0xfe4423841f0ce2 0x211444283a1111a) (w 0x169c4b284130822 0xd942d5895f0862 0x109c12b800507b2 0x1354400896707ea)) (q (w 0x16bc4db895d022e 0xf4420e4005936e 0x7962748364822f 0x7fc105c281063d) (w 0x97615282fc84af 0x145213cc0bd0309 0xe641c3438b89da 0xfce23a847107e3))) (q (q (w 0x17a21fac4310bd1 0x104621885e1050a 0x79226ac1ef1751 0x6cc15741e5944a) (w 0x287c223847289d3 0x105437f44f58702 0x10561158229108a 0x14be17e82ff04e9)) (q (w 0x1452298c3df0b35 0xde41b2455f86ce 0x6940d089968b2b 0x17be4b8885e8b2f) (w 0xdbe1a08af306dd 0x144a335c22b1641 0x13b428845138346 0xe941cd84728ce3)))))))) (q (q (q (q (q (q (q (w 0x1c6e3308bba8d8b 0x11d4238802b07e1 0x12bc1ef857287e3 0x8142cd47878776) (w 0x11c41bc81e48f13 0x83a493c93108ea 0x60c17e495d8456 0x68c2af495f830a)) (q (w 0x25962d586e68abf 0x112425749678bc6 0x12ba4bdcb0f0872 0x120c5824981896a) (w 0x26ce2248438932f 0x2faa4dbc1a31081 0x28824dcc365085a 0xe6c1c449bf833e))) (q (q (w 0x27261cc83889387 0x1224e8c4ed0ba9 0xbd42b949dd8bf2 0x12ba4f1c6650946) (w 0x159c33189e985ee 0x17e42f185e113c6 0xfbe20283ee93c7 0x1bba500c4051615)) (q (w 0x1bea506c079010e 0x2836506875f00ea 0xfaa48ec91d0099 0x100437d4a1586da) (w 0x288652b85bb081a 0x13251fc4050b75 0x24cc3e04a4d800a 0xbd42f148a39146)))) (q (q (q (w 0xcac19387569267 0x26de4db87ca950b 0xd92546c68b1749 0xd345ae83a50f0e) (w 0x237a54cc5050bc2 0x1f9433f8ab78456 0x2bce42287631096 0x1182585c22b12d9)) (q (w 0x1bda58ac0e50c42 0x2d563f2875902ae 0x2f1e3af8a930ec5 0x24cc2f182f71531) (w 0x16340f685729267 0xeec24f82ef0f26 0xd8613f835906c2 0xbec40f8aef095d))) (q (q (w 0x2a6628385730b4e 0x100404380e511f5 0x16a448e876706da 0xc8454c83c1103e) (w 0x20fc3f4867f0c3e 0x218c42b884f105e 0x127c1b282ed0f9e 0xd34062836108ee)) (q (w 0x23ee23b8b1c86c3 0x1c9448ec6211005 0x2a6641888410fa2 0x169c40d88030e39) (w 0x200e3e388190c3e 0xc4a3d4c9b50f51 0x187c3d488a3064e 0x2a6440188fb0f92))))) (q (q (q (q (w 0xd8424d85a90b4e 0x107c12c89e30862 0x18f400282b316ba 0xd862f185e11266) (w 0x9fc18082eb0f25 0xd862d283608f53 0xd82401c1d50c79 0x2c443b143618b3a)) (q (w 0x1d843b687690ebe 0x2b44668b5491f7 0x22245104933828a 0x21ea4dac7ef0fca) (w 0x27f44aa86830d1a 0x1782499c933136a 0x24cc47d49b58862 0x1f8247dc027014e))) (q (q (w 0x1874588867b14c6 0x24ce54188191042 0x2094433836d07d9 0x2bcc52b8933106a) (w 0xcc08d8073028a 0xa0c00288a311f6 0xc2c0ff8005009a 0x1ea40c282f11146)) (q (w 0x14ac15983ad078a 0xd34282827f0f26 0x1f823d4c983018a 0x8142b948a38456) (w 0xe844da82030f52 0x28cc1ad839b0752 0x16742d485a70b4a 0x9fc282879303da)))) (q (q (q (w 0xd8431f8a670c76 0x1784062834d13c6 0x21c3ac427f8bc6 0x2c36643618fc2) (w 0x2a1d4c85b0022 0x1e4a3d4c23d046e 0x1f2a47dc23d046e 0x16b40de49338652)) (q (w 0x1d9c00841bd843a 0x1d9c0054a218d66 0x2d641948a219442 0x2a0c3b380149507) (w 0x29da541cb590652 0xc045414a998b5e 0x2bbe17482e305b2 0x1a9a542ca851559))) (q (q (w 0x2882353c8c1064a 0xbf2460c767002a 0x266c3164a218262 0x19dc336826f0ede) (w 0x19b43164aad8ee2 0x178c3b74af38cee 0x2ab457985eb1336 0xc34556c7710a5a)) (q (w 0x168c35a87690eda 0xacc3ae88c10b5a 0xb7417082d312a6 0x1df2579caef0d4e) (w 0x7bc0058b1d802a 0x283a5f0c7e903d2 0x2c725f1c6770cda 0x2c763f4800b0022)))))) (q (q (q (q (q (w 0xb745798325061a 0x2f9657786a705a6 0x2fc60d880eb0561 0x234e2f1895711a5) (w 0x1fc25f9c5a90fd9 0x2f8c2f585ed0092 0x168c35a87eb0fde 0x1fcc5f287f50b5a)) (q (w 0xb8457983250fbe 0x2bbc15989530d4e 0x2bce25f8b0c95df 0x1392514c52d1451) (w 0x16ac3f04b0d8806 0x1fac1b687e297cb 0x2fde102866497eb 0x8725fcc5ed17c5))) (q (q (w 0x20925fdc1d5039e 0x1fba5fec403081a 0x1ad42f14bff8efe 0xcc249804a9803) (w 0x16bc1f9404b88e6 0x10d41f94c038b5a 0x6f65fd81bc980b 0xf1e2598a25078d)) (q (w 0xac251bc405146d 0xbac0054c078362 0x12fc5504c0985ca 0x30362f688709817) (w 0x303e33b866d0c5d 0x1674608c59f0dcd 0x1f2419387ac9827 0x305e03c83ea982b)))) (q (q (q (w 0x2b5a60cc36d0f8d 0x13b43e84ad78cf2 0x2ac1ee806e9837 0x5745504c1d8146) (w 0xcfa60fc6790cda 0x1de638b8aef0ef2 0x3086577833f0d4d 0x8dc611c2ff1181)) (q (w 0x2a143888c21047a 0xca43bc4c218d4e 0x2a1410486a71842 0x308605f83c68ef3) (w 0x2ca256bc48115ad 0x24cc3b14c258902 0x1f54194876c9267 0x12344cd8c0e984f))) (q (q (w 0xcfa614c7710ede 0x23444694c2b85d6 0x30b600780170012 0x1f446168bf90fad) (w 0x168c2d686b5184e 0x1f6c3ec833f0566 0xc1400b8a850652 0xc0417f8a831856)) (q (w 0x2f8c3b44bf98d4e 0x266c2d185ad184e 0x1d5c3b882c30ede 0x19cc336865697c7) (w 0x10dc2f24c2f8aee 0x2f8c35a8c2c9863 0xc1400b8779150a 0xc0417f8a831856))))) (q (q (q (q (w 0x1a9c19f8bf90d4e 0x30b62bb876a97f3 0x8dc11e82ff1505 0x2a143538bf91867) (w 0x30d617f86a697f3 0x302e33c866d1815 0x30ac0a387d90f96 0x1de41818bc10e6e)) (q (w 0x1f6a5e0c3290d4e 0x1a9c5e08c37860a 0x8f45414bc18652 0x2a1461a8bc1046e) (w 0x30cc3534bc18d4e 0x2aec07a4c33950a 0x14b451b4c3588e2 0x16bc3b4876b0ebe))) (q (q (w 0x1dcc33685ad0b52 0x2243594c398ee2 0xbd45fd8c3b811a 0x30e437786b511a6) (w 0x30ac5f185a3184e 0xc0418282ff1182 0x2f043ae8c33067e 0x2a143bc86a717f2)) (q (w 0x28c032831e8ef3 0x64c044821d03a2 0x8725e0c23f0322 0x8fc0d48be3811a) (w 0x1acc19f8bc097f3 0x23025e0cbf9047e 0x1d8a11dc2410476 0xe9457a4c338d1e)))) (q (q (q (w 0x2be261cc63d0c7e 0x30e4305845106b6 0xf1409684ae95f3 0x10c42eb876e987b) (w 0x3bc155894f083e 0x30fe388864d0ec2 0x71a620c35f0839 0x8ac51741c786da)) (q (w 0x92412788c09887 0x311e020811a988b 0x2f7e3888bdf0eb1 0x192c30d8c330cf5) (w 0x1dbc3ac86a70eae 0x1dac2fc82eb05be 0x150c2ce8a670c86 0xbbc5ef4c33800a))) (q (q (w 0x1d8c00284b505d6 0x1a3c2734bdf88ee 0x1bbc3ac81690806 0x1684622824d0ebe) (w 0x2f7c31e865d0b8e 0x1d746198477111a 0x1d8c00285430ece 0x2ace3478ab297bf)) (q (w 0xb7c3ac86a70e22 0x18f415982eb05de 0x22ec2e34c338a86 0x1cc40b08333043e) (w 0x22ee3478005061e 0x31163ae85a1160d 0x3112624c9610ba9 0x1d742c2858f177e))))))) (q (q (q (q (q (q (w 0x11dc45d8bdf0ece 0x150c61985f90c06 0x2f7e2d189529177 0x1d6245dc32d1176) (w 0x22ee3b188bb060a 0xdb420f846d0ec1 0x68c28a85d306ce 0x1d543af876912c2)) (q (w 0x192c2d185a10b3e 0x1d5c3b7861b0ed6 0x190c2f585f905be 0x150c45d859d14ce) (w 0x2c823aac3091182 0x10641b248bb8d1e 0x311609784ac9867 0x153a625c6170a1d))) (q (q (w 0x313631c81db074a 0x1dc2627c8d30555 0x314623b847f0c86 0x2202629c67f16e1) (w 0x251e4a3884b0d0e 0x23c652b88f10fc9 0x22ea52bc2db0551 0xb6c32148bb82ce)) (q (w 0x20fc23f85ee98ab 0x11fc241872098af 0x1cb4240884898b3 0x123438f4c5998b2) (w 0xb5c19f4c5b905a 0x20e262fc23d18bb 0x239a62dcc5918b6 0x3c4359492f925e)))) (q (q (q (w 0x318e2d6876898c3 0x3196236839b157d 0x319e42184810e4d 0x31a63958481108d) (w 0x314415780ef0ec1 0xc4446081d7039a 0x314616c833f062a 0x31ae12682471181)) (q (w 0x31b634682330b71 0x31be236839b0c85 0x316a638c36d1651 0x1f8a639c4770c86) (w 0x12b263ac7c90642 0x5a43b14c77896a 0x1f1a466c8cd0dde 0x1ba63cc7d50802))) (q (q (w 0x1a2c2dd4c7b80a6 0x9141258b5898fb 0x320604387c698ff 0x320e1ac835f093d) (w 0x1ad227cc34f09f1 0xd3438a46b5869e 0x1c6e22a871a8e2b 0x2f4257ac50515e9)) (q (w 0x23345aa4bd185b2 0x2d560b88b62919b 0x164a18dc34b0635 0x19fc5054593882e) (w 0x1e4e00a87929417 0x2682578c67d15e1 0x136458a4c858cfe 0x301e0798c06962b))))) (q (q (q (q (w 0x108a5e4c35d1791 0x14189442389b2 0x2d1633e8b448627 0x310a5d9c68b1765) (w 0x124c6374c438d0a 0x230e00688c298df 0x2c0253bc8ff14ed 0x13443c54b0192d6)) (q (w 0x262e325898a8f17 0x15c24fac36313e9 0xc843354571869a 0x2576191895c8cd7) (w 0x2bea61cc9711871 0x16a454c4afb82c2 0x321e33e8a729533 0x2d42584c4db1611))) (q (q (w 0x1a0c32c4b5189b2 0x2a2e3438a8a8d07 0x83a564c4c31591 0xc845904c898646) (w 0x165e0bc85969643 0x2b4a4d0c68b1341 0x135c22f4ad389b2 0x323634384e69917)) (q (w 0x2a9a45dc3211175 0x23fc5834c8f89ae 0x7964f781e4960f 0x2d0a648c3231179) (w 0x19f432b44d989b2 0x25c00380989687 0x3e400480fa812f 0x3e60ce87928133)))) (q (q (q (w 0x108a07dc4d11239 0x134c5d944238c32 0x2476342898a8f27 0x1352269c4d31519) (w 0x1a3433544d5801e 0x262e3238c868cd7 0x2a2a546c681173d 0x185c1c54a8b82ce)) (q (w 0x2e7e30e8c8e8717 0x7ea5d9c68d1921 0x100c60b41fb8d0a 0x183260bc4d106da) (w 0x1d3a643c30505fe 0x178a647c84b029a 0x2e02648c9570c1a 0x168c3ea4b81804e))) (q (q (w 0x32562d787c69927 0x325e33c866d1551 0x326616b82d11675 0x21b2645c36d1915) (w 0xaba64dc82b06da 0x19b45584c9d804e 0x6cc61c4ab18ce6 0x328606185e8993f)) (q (w 0x2cb2651c46701ed 0x2e2c1534b2d8802 0x19e433b8aa69717 0x31c633b8c70954f) (w 0x2202652c02701ed 0x1daa653c86d0a5a 0x148c2f14ca98b52 0x32b629d863c9957)))))) (q (q (q (q (q (w 0x1fca657c4b515e1 0x101440d4cb18c86 0x9941544cb38dfe 0x18f414282aa84cb) (w 0x21a4296887c996b 0x21942968872996f 0x4400a86c09973 0x1ea611e82370f52)) (q (w 0x2c00880150dc1 0x282c3fa4cbb90be 0xf840384cbd8fda 0x303e2468c0e80e3) (w 0x3d265fc44b08e1 0x266c5584cc18176 0x1ba661c7630ede 0x11445dd4cc587c6))) (q (q (w 0x331e2a18c550c7a 0xa0413780f9060a 0x2a1418082db12e2 0x1e6c6514cc98b46) (w 0x182c609859d14e2 0x315431e8451021a 0xbfc16d8305067e 0x31ac1958b3a9947)) (q (w 0x9342cf81ba98d7 0xaa40168ad51946 0x2a1416d8cc90556 0xcac3594ca38b46) (w 0x3bc1554cc992b2 0x91c1268c6a9997 0x1cc2123c2ff0b46 0x1efa635c7731986)))) (q (q (q (w 0x2bce39a87af15e6 0x3264661c32b1181 0x2a1419f830105ae 0x91e12382ff0b46) (w 0x2cea64cc26f11a5 0x6b43734cc39986 0x9bc5c28ccd9922 0x196425f87ae999f)) (q (w 0x1efc39a87bb0bda 0x1cd6339866d0f7a 0x19b432c84bf0ec5 0x266c1958cd18ce6) (w 0xcac3b987310ede 0xc0c1828ca30e6a 0x167466747358b46 0xbfc6518a850e6a))) (q (q (w 0xc0466185a3060a 0x91a39ac2ff0b46 0x2a9a123c7350676 0x7345c247358906) (w 0x17b44314aa7822a 0xea2651c85f10b6 0x5437088f30bda 0x330e651800b0022)) (q (w 0x61a338c52d0ce1 0x140c0058011002a 0x335613180f899a7 0x4466bc0150301) (w 0x182a66cc2ff033a 0x17b443b4cdb8896 0x19cc4e84cdd90f6 0xca439b4cdf8cee))))) (q (q (q (q (w 0x16bc5424ce18e62 0x338e2d686e6950b 0x33963e383290ebd 0x2c4a673c45513b5) (w 0x19dc3b0876912c2 0x33a618186a69627 0x1e4a675c4311575 0x33844998ced897e)) (q (w 0x5145428ce519d2 0x1a9c1238c270ef2 0x2a1609784ae9267 0xcfc12582451845) (w 0x1d8461f84709847 0x2be43b8899b08fe 0x1d9c32686770b4a 0x98c12c847715de))) (q (q (w 0x24cc152826f0ede 0x309e38885b30ed6 0x182c4f684551735 0x1d8423f87710c7e) (w 0xabc07580ef0d66 0x19341378263184e 0x2bbc499897508ee 0x1d8c3888c850ed6)) (q (w 0x309e09982fc9737 0xaac07586b303e6 0x2bbc49989751736 0x2e6e3888c850ed6) (w 0x5140af8c230ddd 0x138c61fc1610eb2 0x33961e28b0e99c3 0x19e43368b9b19c1)))) (q (q (q (w 0x2e6e3888aef0ec6 0x1aca5efc24717bd 0x1db245cc9751172 0x1d7a5cdcb9b17be) (w 0xc2c66a4bdf8f26 0x1db46428ca899c3 0x5b46284ca98b46 0x1d8c4998ca912a6)) (q (w 0x31465cd87310e22 0x19e437788cd14b1 0xbf2654c76d0ec6 0x1d9c5e08ce199c2) (w 0x2f060f7812b001e 0x32a64a985a31951 0x254c654816b1781 0x24cc3268c510606))) (w 0x2e6c398871115de 0x2bbc45c89329783 0x45ccbc10e22 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12027736550504451858443),(2,95),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(15,515043509127709532471063355532),(36,134156727894199),(37,5050852365374812762992500056113287),(38,95663820357678),(39,74961887282221612415041598),(56,995390086119030925),(75,113261375783055),(76,117659959230615),(89,534854176828936409132123234440),(102,64383048328715367900954771),(124,1026919683100868776),(125,436896998114123801),(138,8966153548904489402536),(139,941365585442832528),(148,9335169527061703000269),(192,873790146729820294),(193,873792345753075846),(194,873796743799586950),(195,124804368777350),(196,14905419600110310195234),(197,873791246241448070),(198,873793445264703622),(199,873797843311214726),(206,107214464712872),(219,1094493471136932041),(220,1035927981531660455),(221,1035923583082487942),(222,55919534564749182701256838),(223,1035927981531652230),(227,59817693991661355475900838904668479560),(228,819738705199775883),(242,1026940026146586778),(243,1342130966025822218),(250,1053937981860438154),(253,168800160858396484364908356664655144878146),(261,1135012671227527324),(262,4169256928722152669222),(279,123616834470152191827386402),(280,9335174027911947329752),(285,1085466478122491934),(291,16174817343),(298,1080969475564880016),(299,1135012671227568284),(302,824252201505603735),(304,1378164161628233746),(306,828762948898177171),(314,1089971177462849682),(316,873796744135131270),(319,9187577560622870315190),(321,116560246309013),(326,14832279698),(342,118761685434439),(393,1135039060446134318),(397,1026942225639629000),(398,1139547609419415733),(424,14794739153262386675778),(432,927847080649941007),(439,247614002861602096447494873094),(440,12027736546106405347334),(441,12027736550504451858438),(450,977398780709625990),(451,1035941177416278150),(452,1035945575462789254),(453,517972787932479526),(468,8929034874177625145458),(473,133606434857099),(474,1486246156249423882),(483,1053957775351300234),(503,4722875446807444856849),(504,8486470663288824971407),(505,8486470663288824971398),(506,133605831139506),(510,534855084039548722297055371362),(520,133605831139509),(522,7711671320714378879023),(529,517961790601289747),(530,1522279351851835410),(540,1089988771796639890),(553,977380085656101010),(555,8523422688884007772335),(583,115462278144147),(614,76473745663674070997852354),(617,508960090113040416),(618,1089971177127100555),(620,316948316615754797159429693465),(622,76171514204269013838307544),(624,4538408002222931247184),(628,1040432681274695830),(631,1121523865060974745),(632,194621209395299),(634,968391031765778567),(635,16242229475),(636,16242262243),(649,4353900032386247614511),(659,1040450275608158358),(663,8929093426470473384082),(664,1135039063399309484),(666,13282160193960348811304),(667,13282196222757367775272),(668,13282196226605859799080),(676,1117024664621465800),(677,1117024664621465768),(678,1080992019110232232),(679,1117024664621220008),(681,139104530219189),(687,7342335622723857211439),(696,76473745663681218561597640),(703,4722929494952453472333),(705,1094493471136735379),(707,1080992019110232241),(713,1085495067303846033),(714,69823878766432928203858114),(715,2089335797133173826439968242941962),(716,1135037413930401964),(717,1135039063399170220),(759,15369437304),(763,1427416492866919709398011996156749585058431042),(771,1121515068766748853),(772,1117027414004367540),(773,1135041812513849524),(774,1135043461982617780),(785,122105935535646271603392566),(788,38690090848689662831566896),(809,1121529913046376658),(821,4169256924873861890073),(824,36574359992920014725111846),(833,563017031415988289),(840,2028448957264014187361744988487686),(841,14315123789751604543522),(842,282280554021248159845097685010),(843,14942159955973048975366),(844,15089733908562725388294),(845,15089887040847405711394),(846,14499591230488700059682),(847,14647165183078376472610),(848,14499591248083033849922),(849,9298028306845622304814),(850,120897009716031642428686390),(851,12886392895),(852,3186987),(854,963869287847886934),(856,3350841),(857,80273610948638),(858,1859759),(859,3187043),(860,14647165200672710262850),(861,3187015),(862,14942313105852063088706),(863,15052993570294320398402),(864,1035908187906162790),(866,128107534688406),(867,1121529913046393045),(870,1089951383434608754),(871,1080944184179867760),(876,3800308532600855978026),(878,702641815480746012),(879,1121530463204597929),(880,1116972981198831736),(881,1053922586415644778),(882,125903880405126),(883,15705358563),(884,136355885244595),(888,16645005533),(889,5030513005691547555113410560327776),(892,544971292731129894),(905,684627416971264024),(906,116009685147786),(909,16443654365),(921,508960089509019662),(922,36573806464478319221088278),(925,4722803380417313628177),(937,396364600662482975),(938,1139547611097038878),(954,16979968063),(956,12215124031),(958,864771402066083904),(959,4464621029226963206169),(960,927821796849270862),(962,14315123807345938333762),(963,1058470171004715162),(964,138554573168844),(965,436896997308817433),(967,1035923583082487945),(969,508960090381475872),(971,1035943925054292115),(973,128657021845651),(974,1089992070465749194),(976,1135006073687965820),(978,972895730904776839),(980,69521647212432485109850214),(984,1121523315305160857),(986,61056436064227560790884384),(1025,1121530463204548777),(1089,133605160050886),(1090,783705507583754289),(1091,13429788191944845393964),(1092,864786795631353905),(1093,508960089509019718),(1094,1026942225639678146),(1095,4464621029227030569039),(1096,2287612463763440263185),(1097,38688024583651682209234961),(1098,4353895526037841174575),(1099,1117019159009239136),(1100,1117019161626460249),(1101,1117024659184681049),(1102,1117012018828288152),(1103,8412692696941886718105),(1104,770149624362426382),(1105,7600923311624432263215),(1106,4722803380417380745247),(1107,4722803380417381015583),(1108,8855473062466563088465),(1109,69519986937908557633470598),(1110,4722915988551550877758),(1111,133605831188693),(1112,1121523865061171369),(1113,1026940026280878283),(1114,8412670175645416308881),(1115,2596443088316683240168442386710542),(1116,6456923426333527359512),(1117,436884901674221593),(1118,38689795484596856347287584),(1119,4169401061505165893649),(1120,98967590600734),(1121,8412683683694915035271),(1122,136354878636151),(1123,129207180632271),(1124,136353804632183),(1125,136354878374007),(1126,12886081569),(1127,2454451365810650091104067968688160),(1128,1094481374092542086),(1129,9298276039463032791218),(1130,118211527385238),(1131,544997684231585830),(1132,38690090871220856651710520),(1133,1121523864993988761),(1134,1139547611231568050),(1135,576496489652813855),(1136,10537107520),(1137,106115288473724),(1138,1121530463808848073),(1139,963850593868234838),(1140,1085473625417785504),(1141,75263048690878600000471176),(1142,12885958686),(1143,4722803382616404000799),(1144,16913006721),(1145,1134987379708313724),(1146,80273610948704),(1147,2028448957264014187371642338213922),(1148,139102114128026),(1149,564559297937638673671957897362),(1150,105558351282222),(1151,1802435),(1152,16980418780),(1153,1117005969500332110),(1154,963875885588340800),(1155,117659958960158),(1156,819735405792378934),(1157,9150548936445525671993),(1158,1135007169977966679),(1159,1139536064882999490),(1160,1117010367546597430),(1161,1121530462063755417),(1162,9187573042176412975271),(1163,1116998272918749241),(1164,136353804116064),(1165,1121496924475826326),(1166,4612231017211802509404),(1167,136347428249630),(1168,576529479565729884),(1169,136351656632350),(1170,1139547611231617208),(1171,8523422700980447428758),(1172,133606032556210),(1173,16309330098),(1174,118761685434515),(1175,6752183951195412414550),(1176,14430003350),(1177,12214837311),(1178,1117025761380720704),(1179,1116998272918937664),(1180,136351656632416),(1181,1089988770453708864),(1182,1139547611231699122),(1183,1089992070465708237),(1184,9298280537558256320614),(1185,1139547611231748312),(1186,9187528005075795230806),(1187,16913465473),(1188,16644964481),(1189,16644571265),(1190,120960373612683),(1191,1135007723424800798),(1192,4722929497701970853950),(1193,12886327359),(1194,4722659247634971361311),(1195,133605831123122),(1196,783706608773414958),(1197,64684615430580104554086422),(1198,508942495175229454),(1199,873782999904239750),(1200,1089999759597133854),(1201,1053905541636317280),(1202,15705333967),(1203,1099011915446345906),(1204,7563885732483294199948),(1205,16309330130),(1206,216198623187427342),(1207,133055269232743),(1208,16711983288),(1209,101167351906451),(1210,101167351931027),(1211,63775338521714209518870631),(1212,35666521691354353029660697),(1213,8929188013056690634891),(1214,38690090871222504845148185),(1215,6494024117452704669832),(1216,13557252189),(1217,1035929631336022183),(1218,4722929496602459250717),(1219,7785075503138941591650),(1220,544999333096251417),(1221,563016481593081918),(1222,8412683687543608770754),(1223,6604483882421530288226),(1224,65289669010057027776749704),(1225,770149624295243790),(1226,8966171562752638926986),(1227,4464634545523806363673),(1228,2170465435547780508135207559380998),(1229,1135043453391888414),(1230,9150639008432972570679),(1231,6604465837232600956950),(1232,563012083009724508),(1233,35665710034614558912618518),(1234,1135028616293875868),(1235,1116976274834137143),(1236,4353949574183454040134),(1237,38690090871222504912248857),(1238,3800308532600788828174),(1239,38690238463189494440665117),(1240,4722875446808652668945),(1241,1089992620221554834),(1242,134156727894231),(1243,1035927976296177703),(1244,76473524235177996792119450),(1245,702614870398582801),(1246,1139544862318485724),(1247,100615380688935),(1248,864757652734271518),(1249,1049465171377447046),(1250,1116999922856960055),(1251,14765605003),(1252,1035947225669755014),(1253,4169243409676597600270),(1254,9335079437474352136386),(1255,14430060691),(1256,36876591452328371157786674),(1257,1117027414004408500),(1258,3800308532600855977998),(1259,4353683833214512390169),(1260,36574359754197344811474969),(1261,5111783787408652626005325860470984),(1262,1139547611231699127),(1263,14765670547),(1264,1121530463137489065),(1265,1139547611231772898),(1266,139104060407989),(1267,76473708765686722736128212),(1268,14765605043),(1269,7785075503138874343474),(1270,1103514963975757970),(1271,1597594),(1272,601702334265841999153923293240),(1273,1049405240543821894),(1274,9335174029561080512725),(1275,129206710821018),(1276,1053940181017772170),(1277,76171514204266814009647305),(1278,1080959577744744497),(1279,1080943079768596527),(1280,508950193300037649),(1281,11946639403),(1282,9150449786876590481433),(1283,972895730905194646),(1284,133605092835482),(1285,563012083009585200),(1286,113259361722383),(1287,38690090871222506590363704),(1288,118211594215559),(1289,8412710712439907877058),(1290,3800452665383265624078),(1291,936862535503896711),(1292,118211594494102),(1293,1103501219409182857),(1294,7084297404314104045593),(1295,968389382498336903),(1296,11946770579),(1297,9150449853405299318936),(1298,14094540954),(1299,76171514204269013838266580),(1300,316950433453563861359129321528),(1301,936862535705477262),(1302,136903694032953),(1303,4722911480554212614192),(1304,7084382990303103352984),(1305,75264635363109006095352008),(1306,1121515066820534441),(1307,38690238422652149723422737),(1308,1035929630799093894),(1309,8486326530506415587462),(1310,106115020226720),(1311,4722875446807444717585),(1312,4353823445353052389407),(1313,133602945056918),(1314,4722911480553876881456),(1315,529881862313000388621442007054),(1316,133602945089690),(1317,106115221528736),(1318,11677450286),(1319,1139547611231781084),(1320,1121530462131003561),(1321,1103503417626951836),(1322,7822338328240803946633),(1323,1121502422369714342),(1324,4169401061505165950993),(1325,133605160050838),(1326,139103993176218),(1327,133602072543379),(1328,133605831123098),(1329,67624327643168),(1330,4538335941879778246681),(1331,136905573990569),(1332,8154384215269987958920),(1333,553991138517336086),(1334,8154037394664548139040),(1335,16309108883),(1336,133605831098551),(1337,4722915988552356184126),(1338,4612235522459623473214),(1339,1053963273178300620),(1340,833234654902861856),(1341,8929278091650200658094),(1342,544971293200941088),(1343,4501537040869876047934),(1344,1058470720626376858),(1345,819754099772031039),(1346,14765605021),(1347,1121515067826962569),(1348,4722659250933506236445),(1349,544988885588361241),(1350,4612122919273658318877),(1351,4353868498392762802201),(1352,1135041812513890484),(1353,508966138500882511),(1354,76171514204269013099806900),(1355,3579091732100301447185),(1356,990907380434223279),(1357,7785332210516859191411),(1358,1094503914349478027),(1359,38689205319405182030258208),(1360,38690090776634818377809945),(1361,869295894494970001),(1362,1035925232752582790),(1363,8966153548904489427118),(1364,38690238350587407785787421),(1365,100616656593031),(1366,5111781306690767320971970326495262),(1367,9039931532844889342146),(1368,563013731605798941),(1369,436884902144049177),(1370,869295345343209638),(1371,4722875425364820361247),(1372,553978492052824093),(1373,118761685926023),(1374,62870636635062723996123271),(1375,69521204589670402503540930),(1376,14765670579),(1377,109413756493959),(1378,4722875449007676186672),(1379,8634067131677480796298),(1380,139104530219221),(1381,136905506832565),(1382,8006463442074871758880),(1383,623996742240588306150480822446),(1384,8486331036855090659496),(1385,4353827965996116467737),(1386,9187564044322335940742),(1387,3579082729298355027993),(1388,35667112131297494145056847),(1389,5132066196407620016681475903127746),(1390,76473745632148872733720770),(1391,950360688727310483),(1392,1121529913046130869),(1393,1121530463808970968),(1394,1121502422369616022),(1395,76473745663678469782438082),(1396,1139547611231649965),(1397,569517707961641409315949715604),(1398,8412625134700467560602),(1399,12416393279),(1400,68727597850716),(1401,76168746805287358971764782),(1402,1080992019110232231),(1403,1094503916161613995),(1404,5111783787408652626005323712725159),(1405,4612122919274195460125),(1406,74961333870937287085834423),(1407,129207381934285),(1408,9298276039463033012434),(1409,4722659250934043090969),(1410,544999334170386520),(1411,73148646153821141134328012),(1412,508950193568473105),(1413,4169256920475211390990),(1414,38689205319407381053177873),(1415,14094516363),(1416,4169428084752130891850),(1417,599233709661037610264454225950),(1418,396364601467789343),(1419,1117026313083437239),(1420,9150404751430072582169),(1421,1040450275608510671),(1422,864790096045736000),(1423,544971293200744473),(1424,4722659247085215547417),(1425,1121530462130938039),(1426,436897547735801887),(1427,4353683833214512390166),(1428,4353868498943659786262),(1429,3579091739248066830368),(1430,4722875442959758254112),(1431,4612194984016132972623),(1432,4722915973707069898807),(1433,129204563075226),(1434,4722929497701433983038),(1435,4722803379867624931353),(1436,1053937981860438159),(1437,810743601982406702),(1438,914282406772072462),(1439,4722875425365827117088),(1440,828762948696940713),(1441,563017031751729260),(1442,4612230989720588820512),(1443,36876591452328371157786706),(1444,117269494144196338226946082),(1445,914292853273387078),(1446,122105197422654854925770786),(1447,1040450275608289415),(1448,4464643538428000198681),(1449,12148097178),(1450,106114214731921),(1451,75264155639668449299849369),(1452,819754099772031030),(1453,4612231017211802476632),(1454,133605831155925),(1455,69521204589672051770982594),(1456,14765605011),(1457,869287647553724561),(1458,4722897970854774947902),(1459,4501537032073783025726),(1460,100616455241875),(1461,16242270435),(1462,6825871803763126566944),(1463,133053122240658),(1464,4722929499901061374059),(1465,139103993348301),(1466,9335151511563212128460),(1467,869294794916208694),(1468,70427603630808318149271692),(1469,14764630091),(1470,7637771781922016583734),(1471,9335169527061367455956),(1472,118211594018951),(1473,3579091739248066830365),(1474,133603012305062),(1475,14942785992609566883906),(1476,139104463184077),(1477,3712121714298197396716715365957720),(1478,824258249557745814),(1479,1139544311555875029),(1480,1067481768373346442),(1481,4464621029226963197977),(1482,1040449725516685447),(1483,62871706699349633019265160),(1484,15772385419),(1485,4612100384229735768088),(1486,8966135533403448066102),(1487,463919145969901590),(1488,534854176828931903333271257224),(1489,38689795628726339617677337),(1490,38689795628729638756933664),(1491,9335106441478050889866),(1492,1089971176791556242),(1493,76171514204269013838266569),(1494,1026942224498704541),(1495,1085473625417711761),(1496,136905506963637),(1497,508942495779250208),(1498,1121515068766740661),(1499,972895730502123655),(1500,1139544862318362829),(1501,138554908754132),(1502,136905573728345),(1503,9187505488733838868674),(1505,9187505488733100589209),(1506,1121502421899804825),(1507,927803652893900830),(1508,9298280542513911234761),(1509,66801121355898407332552840),(1510,1121523865061089449),(1511,76171514204260216671240372),(1512,869296444452053046),(1513,1121523865061171353),(1514,1139547610493149365),(1515,1121523315305275561),(1516,65288783422205408773849233),(1517,1139547610493460696),(1518,824257146489102432),(1519,7600567518458716356638),(1520,7084360468456138932288),(1521,6494042137350181625991),(1522,127006478549056),(1523,133605830836371),(1524,38689795628726339617685535),(1525,9335079437474217869466),(1526,134156727763127),(1527,7933036814230610911367),(1528,824256600088977543),(1529,105564861186112),(1530,8486466149785069477952),(1531,139104597278893),(1532,788223404620783751),(1533,833262149740863630),(1534,1080977166776803345),(1535,594269251760900024081905549337),(1536,1099011912761753775),(1537,968389380350853254),(1538,73450730012249808406995078),(1539,968374537145409671),(1540,9187505475537685807239),(1541,37783396411906800039993369),(1542,8929278042715825545322),(1543,4464634536725028732953),(1544,16175153379),(1545,1974499),(1546,963870387493060671),(1547,3800466176182080364561),(1548,7600878270131204579382),(1549,8486321992267675230262),(1550,435806883542358030672054009992),(1551,4464548965583329402905),(1552,8634004052691838460042),(1553,869295893890867230),(1554,4353868498392762753046),(1555,11946770571),(1556,623996742129308781035642929177),(1557,1121502421899878560),(1558,1053911039865626654),(1559,563013732679901247),(1560,134156727500947),(1561,72846193301957052991029393),(1562,7969961829223346929810),(1563,106115086909494),(1564,9187577558973266985127),(1565,788210208870621214),(1566,129207381500043),(1567,828715659964956701),(1568,959381633421082768),(1569,4464621031976145002543),(1570,14765670557),(1571,65289410570967669760229521),(1572,4908922516898681252892258490269726),(1573,517971138665267270),(1574,131957033476281),(1575,76171477315281164491440278),(1577,563017031416160363),(1578,1121523865061171383),(1579,125906430140503),(1580,136349643120727),(1581,136353804386393),(1582,869295345208991904),(1583,869295345141883040),(1584,7932924193449306013726),(1585,11744886814),(1586,70428415467721786926940354),(1587,1053925882802675799),(1588,1089954680358510679),(1589,9298276038908578357278),(1590,508966136890007569),(1591,1121514518809747640),(1592,31133418919791602168225814),(1593,1044952773643403353),(1594,963875885588070463),(1595,14094123101),(1596,8855364996965891448886),(1597,918845935957803149),(1598,508963939007725616),(1599,7121262966551994310710),(1600,7600878243190485016591),(1601,119311374590104),(1602,68727060914268),(1603,136355885252801),(1604,292760367212609550),(1605,4353895520541424107599),(1606,4464548966684519170080),(1607,1134992876326101023),(1608,9298276039463032750258),(1609,100067303096374),(1610,100067302817846),(1611,4612122915973982584861),(1612,9298276039463032791223),(1613,9298194954321929101383),(1614,828762947891355783),(1615,75264635363083714307678375),(1616,1094498966211616915),(1617,1135043461781430389),(1618,963853893275631759),(1619,9298276032309361516649),(1621,1099011915244781735),(1622,1121530463808970936),(1623,121504424468595),(1624,8560262133286209257536),(1625,927820695659610193),(1626,9187523484988258820246),(1627,9150675058121249792105),(1628,9150639029324163661929),(1629,1116991675178483832),(1630,76170960576701390307983408),(1631,1103500670391722134),(1632,819740354534367366),(1633,76171477310752275358351477),(1634,1067447680156934282),(1635,623997044361412274516124950697),(1636,783706608773414975),(1637,968375087236792473),(1638,5111781311830583937523975525310631),(1639,623996742166819328860989325481),(1640,563013729323827229),(1641,124806650757288),(1642,1026921332368310440),(1643,564559297457987292910505246854),(1644,8412584586908913688710),(1645,1135041812513841332),(1646,9298249016208954138736),(1647,4280162597888548397106),(1648,8412539549813128274074),(1649,15705333935),(1650,15772303499),(1651,41875732793879927379801613684080050376),(1653,133605160050823),(1654,4612194978516896579613)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577227,get4 s2577227 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577227 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22e45e0c30312a5 0x15ca45ccb9b0e62 0x92c66a4b6b96d6 0x2b5c3b04b9b848a) (w 0x314615780f315af 0x1d9c1808cd50356 0x1d8c398815d1266 0x2f064a98bc11172)) (q (w 0x2f0415982db1851 0x1d8c499864d04de 0xaa25e0c9531172 0xc0400582d70356) (w 0x1acc3b3893305fe 0x2f064a986b31782 0x3dc2b983bf177d 0x14fc5c282af09ee))) (q (q (w 0x1c31f863d03a6 0x17ac5584c298026 0x1dac60f87711852 0x1db43b385750aee) (w 0xbfc46082d7048e 0x3fc4a989330602 0x2f04339866d0cb6 0x2f0645c87630e62)) (q (w 0x2f02550caa10ee1 0x2b5a5e0c9530606 0x230416b82ab01e2 0x1cc40ae82ff0602) (w 0x24cc5e0826d0606 0x2b5e4a988b90ec6 0x3c43b08481192d 0x23040ae82d70556)))) (q (q (q (w 0xc0c17f83010e62 0x1d8c499826d12a6 0xc0c3984bc19172 0x30a64a9815d183f) (w 0x254c1238c850ed9 0xb41554ca98ed6 0xaaa674c26f170a 0x33be01681ab19aa)) (q (w 0x7cc0f686b318a2 0x30a43b389331952 0x1d8c45c8ad71782 0x2b5c16d8aa095af) (w 0x19e433689531852 0x19e645c87631266 0xaa245cc22f0d7d 0x1d9c4608cd505aa))) (q (q (w 0x87c3368a3e9543 0x254a56bc2390dde 0x254a11dc2470476 0x28fc3774bc18602) (w 0x16bc56b875e9853 0xa843628b1295af 0x1543594b138a56 0xac417e80270176)) (q (w 0x18fc0248b1318a3 0x2b5c10e85a90d6a 0x16b43af854d074a 0x14ac5e081e90b5e) (w 0x1bba56bc1910eda 0x25842b043ef87de 0x15863b585770ce6 0x284a550c2df1541))))) (q (q (q (q (w 0x11c423a89310732 0x2c4e18088c09427 0x234c2b04bc185a2 0x7a410c8cd51542) (w 0x16a4326876703c2 0x1da42d1876d0d6a 0x15865e089530b5a 0x1daa469cc510439)) (q (w 0x168c3b685a9185e 0x3146617876c9543 0x1d8a654caa112a5 0x2b5c31d8477192e) (w 0x2bbc388815b053e 0x4c43594c978eb2 0xbf446981b10266 0xc2c0ff8731192e))) (q (q (w 0x2ab44608ca90bd6 0x1db43b48561050e 0xacc2d186b50b5a 0x15863268bc112a6) (w 0xa1c556c30d1181 0x1d822b0c5610ee6 0x27ac1f84bc18e6a 0x1dbc4b0888f0ec2)) (q (w 0x87412c826f0542 0x73c33b867311a6 0x16bc3af85a903aa 0xb7c3b885ad0ed2) (w 0xb5c4a985a30eda 0x301c63043f18ac2 0xbd415880d51782 0x1da43af83f103de)))) (q (q (q (w 0x254c3b885ad0b5e 0x15840e782d705be 0x2e021f8caef0e22 0x1ad44da45618862) (w 0x1a9c19d877891a7 0xc143b943f187e2 0x32725e0c6a71266 0xe7c3214c618052)) (q (w 0x16b43ba4c978742 0x1acc04483ee993b 0x8742d780270ebe 0x1d64336852b03ae) (w 0x2f43aa876d060a 0x1dd40d382a9055e 0x2f04184830d1182 0x16a462443ef87e2))) (q (q (w 0x2e143b786770ce6 0x1dd40d382a904b2 0x1da4184830d1182 0xfbc31e85eb193a) (w 0x307a1f7cbc107e2 0x254c3b18679097e 0x307e1f787730cf3 0x312613782630c15)) (q (w 0xfbc2f58aa10ee5 0x32761f88c1f0c7a 0x6d461c824712a5 0x8ec2c34ca98362) (w 0x98c33c85ad043a 0xfc46308ca90552 0x18cc1f787731782 0x1bba11dcc9d074a)))))) (q (q (q (q (q (w 0x16a4044876b146e 0x19b42a681d7043a 0x28de3b683a50a56 0x2b5c51b853f1181) (w 0x1dcc2d7875f0b46 0x1acc64e863307de 0xfc415482630476 0xfbc3b986791782)) (q (w 0xfc42d18c9e8477 0x2f0464e8c1f0c66 0x17ac550423b8476 0xfbc3b983f10c7e) (w 0x112c25646798476 0xaa430582f70e36 0x64c0e98b85146f 0x315459183ef07e2))) (q (q (w 0x8ec5e0867912a6 0xfbe09986b28477 0x8ec550c2ff1625 0x230211dc67912a6) (w 0xc0417f8af9035a 0x2f041f88767048e 0x2b5e05d82fc8cf3 0x8ec1368b138556)) (q (w 0x2c4a11dcbc107e2 0x2c4e5e0826d07e2 0xfba60fcaf10ee5 0x2f0415482ab005a) (w 0x327617e8b1307e2 0x8cc10e80890ddd 0x2246144ca9843e 0x8fc6144cf18cda)))) (q (q (q (w 0x1d7c3368cf1043a 0x2f040d38ca90b5e 0x32a607787109853 0x14b41828c290eb1) (w 0x30a611d87710ed2 0x1d843af8961111d 0x1acc07985af0b52 0x8ec3b887691852)) (q (w 0x69c1f882af1626 0x168c3b685ad1782 0x9bc3b3830d19aa 0x1daa447cc9d1782) (w 0x16b42d4876919be 0x1dbc447899b04b2 0x8ec5e08c9d04de 0x28fe1168a3e911f))) (q (q (w 0x1dd4181823b18d5 0x3274137888f12a6 0x91c628423b9782 0x17b4617488f8bda) (w 0x30a62d489529627 0x1dbc33c888f0ee1 0x17ac668488f8ee6 0x1dac373888f0bc6)) (q (w 0xaac01686b303e6 0xc0c39887750ee6 0x254c17f88c1035a 0xaa411d81fd0432) (w 0x1dc2447c3f11782 0x29c43af86790e6a 0x1c443b0856d0b4e 0x25d407880bf03ea))))) (q (q (q (q (w 0x6b43b4888f001e 0x254c3ba82ff1182 0xaac10c80d503fa 0x8ec5e083f10552) (w 0xaaa11dc23b05ea 0x107c63b43f181e2 0xabc0d68cd48cf3 0x2bdc0fa47358556)) (q (w 0x119c53847758e2a 0x7cc07b86e7111f 0x4345488775001e 0x6ac1828c550c7a) (w 0xaac0d681d3034e 0x230416b81cd067e 0x2c3a57bc30105fe 0x1dbc4b0899b130e))) (q (q (w 0x17c3b58ccf0c92 0x1dc4308877303e6 0x265a4c3c1ad0ed2 0x1d84388876d1336) (w 0xfc4073859d0ede 0x261c35981f50eea 0x6b43b481a70356 0x2bdc3b882ab1182)) (q (w 0xbfc46082d7060a 0x2ec1f747758602 0xb5c155877505fa 0xc0417f88c10356) (w 0xbfc46082d70552 0x2a5462a43ef8602 0x19642f58b228eeb 0x1dc434084e308ee)))) (q (q (q (w 0x30fc3b7877315e2 0xc0417f88c105ae 0x1dcc25f826f129e 0x1d8c1818731060a) (w 0x1c421f7c3ef000a 0x1cc40ae8c3f05d2 0xc0417f88c10606 0x265e1b6875e930f)) (q (w 0x1da43b5861f1669 0x1d5c11d859f0b3a 0x1d8c340800507de 0x19ea4cdc3050ee6) (w 0x2f7a57bc6810476 0x2bdc324876b0b4e 0x1d8c25f8005130e 0xc0c39883050ee6))) (q (q (w 0x1d5c30f899b0eda 0x1daa1f7c76907de 0xfbc25f85a5190a 0x1cc43b1899b0eda) (w 0xfbe18287730606 0x261e31e8a910c85 0x195a4cdc2eb0a7e 0x2bde2bb867f0bda)) (q (w 0x2aea4bcc2c312f1 0x2f7e548860b0896 0x2822617c28f0091 0x1c4a02dc05b00be) (w 0x2c3918011002a 0x2c37147238e46 0x30fe42980150022 0x314600a800b0305))))))) (q (q (q (q (q (q (w 0xb6c16b8cd31921 0x44005878098d7 0x1f1a64ec81f002a 0x211a668c8210346) (w 0x14333864b09c6 0x33ce03a896c99e3 0x2a3a67ac5f90c79 0x168453b4cf786da)) (q (w 0x33ee30f886899f3 0x33f607280d70e3d 0x23d267fc6870cf5 0x340600880150016) (w 0x33f438b80d90f91 0x53c0a986fe99fb 0x340e0088018829f 0x1b02680c83f1a01))) (q (q (w 0x213c00880150016 0xea600a83a89a0b 0x21aa683c1a312d9 0x19ea684c7d90346) (w 0x284c2564d0b800a 0x220a686c431144a 0x220a687c39b074a 0x3192688c397073e)) (q (w 0x146405e81850786 0x22bc67588830bca 0x343c1b2831b08aa 0x28944f78d0d1412) (w 0xfb218dc431095a 0x21c1f64d0f89b6 0x39414d4d1386da 0x345e115832e9a2b)))) (q (q (q (w 0x3466043836d1a1d 0x25e268dc1a31a29 0x87c46f4d1d8346 0x34860a583309a3f) (w 0xaec691c1510661 0x1f2c079882c9a4b 0x22c2693c61f0c3a 0x21c40d4d298a7e)) (q (w 0x34b6043896c9a57 0x2552697c00512a1 0xc9411d4d318452 0x34d6195823a9a67) (w 0x34de30d8621106d 0x18ea69cc5eb1779 0x1fba69dc5090a0a 0x94a444c9ff1112))) (q (q (w 0xd5c580425383aa 0x32724ffc34f069a 0x7d269ec2e705de 0x288a69fc6b50ada) (w 0x24f441d4a23832e 0x350e03a87609a83 0x15fa6a2c4b70d79 0x12dc35f457f880e)) (q (w 0x122454f4d478976 0x351625d8d44953f 0x1afa6a4c0eb055d 0xe5427345338a66) (w 0x19d633a840b0b6a 0xae616082b90d35 0x277a6a5c0d51485 0xf045b04d4d886e))))) (q (q (q (q (w 0x321425f873e96c3 0x12fc4d04d4f8606 0x35462d188349343 0x1ab26a9c5a51065) (w 0xb9431f4d5585d2 0xacc5934d578bfa 0x356e06580fc9ab3 0xcd26aec68f0665)) (q (w 0x10346364d5f8d1a 0xbbc2a1864498db 0x358e3428a0e9ac3 0x2062000c0010769) (w 0x151c32243b58b5e 0x359e2cf88349acb 0x144428a83910a71 0x35a627989e28a73))) (q (q (w 0x1ee040807b0d2d 0x14a2040ccfd0ec1 0x272a6b5c5a509f2 0xd4435249cb80ea) (w 0x30ce20b8c328d4b 0xa1661c828515f1 0x239a6b6c60f106d 0xe942c34d6f81ce)) (q (w 0x342a2c3c92519ea 0x12d43c94d71918a 0xa0414382a89ae7 0x2f9e1388be68503) (w 0x32226bac9ed0cc9 0xaf41984c8980f2 0x35e615e87369aef 0x35ee309861910f9)))) (q (q (q (w 0x33826bec1e919a9 0x4bc6704d7f8256 0xbf40fe831e9b03 0x361609981809b07) (w 0xd161a0834508c9 0x2d326c3c22911bd 0x191c4384d89856a 0xdb444a4d8b8c92)) (q (w 0x363e01f811e9b1b 0x9fe2ee85df04fd 0x190a6c8c6211481 0x2ca26c9c3650a8e) (w 0x29aa1b4c36908fa 0x4cc4794d95883e 0x1bec20087069b2f 0xca43ed4bfd97fa))) (q (q (w 0x1b32499c9331782 0x11fc43c4bc18c8e 0x366627284e3081a 0x1f6a6cdc6491085) (w 0x11546244d9d8c92 0x368633f88449b3f 0x368e310861d0fa1 0x127a6d2c2bb14c5)) (q (w 0x18fc31e844f074a 0x36a626987d49b4f 0x32043ab4dab8f8e 0x269c58c87169903) (w 0x269c50287189633 0x33f406d8710934f 0x14ec3214a0588b6 0x6740088c509b5b)))))) (q (q (q (q (q (w 0xfc177811e98a3 0xc341848d009b5f 0x290615e8a409b63 0x926124824f01f1) (w 0x36ce38385850e09 0x216a6dac2bd1179 0x192c413496b92d6 0x216c1d44db79046)) (q (w 0x36e61158ac48753 0x32226ddcbfd09cd 0x15a45c84c898452 0x192c43b456980be) (w 0x36f60c082a89723 0x214a6dfc00b0022 0x11640694dc18c96 0x12e435f40b5816a))) (q (q (w 0x35dc3b84459897a 0x1a3c3f14dc38eae 0x192c67f4dc5905a 0x372615986429b8f) (w 0x1d2a289c36d0a25 0x11642714dcb8c32 0x2a7c19882c70d36 0x140427e862a953f)) (q (w 0x373e0d68b849b9b 0x255268dc2b31a35 0x33826e8c1590d1e 0x33545684dd383d6) (w 0x375e18480109bab 0x376609981310f01 0x340e00580151a05 0xcc26edc4bf0e95)))) (q (q (q (w 0x37760ac868f064a 0x377e26280d10285 0x36f26dfc0f91b7d 0x7441574dbd830a) (w 0x378e159832e9bc3 0xcd414ac2951a59 0x68c6964de5864a 0x37a62a188da9bcf)) (q (w 0x209a6f5cd091a59 0xb745ec4ded8c1e 0x36266c4833097b3 0x29026dac6891b69) (w 0x9f432b4a418c26 0x37be03280a484fb 0x462624cc490c7d 0x68c37c4df1807e))) (q (q (w 0x192c3b74df38ed2 0x37de1f080a49beb 0x35b66bd8d6d1071 0x61a6fcc0e70d65) (w 0x18fa6fdc6e7036a 0x21ba6fec2e70bfa 0x36326ffc87b0c92 0x5c3604d8d8c42)) (q (w 0x1adc5a44e018026 0x2ef61708bbc9693 0x380e18583071181 0x381641185771049) (w 0x20a26bccd790e99 0x20ea703c7c7057a 0x187c3e4490d921a 0x1b72704cda31062))))) (q (q (q (q (w 0x382e008800b002a 0x3836177853f0c79 0x21a26aec1611ab9 0x25be4b788310c32) (w 0xcca6e5cdcb0e7d 0x18443b44e0f8646 0x543674e118ee2 0x1e3a709c0110016)) (q (w 0x19c051478f83a2 0x33d2033c1111786 0x37840904e158a86 0x364e4fa8d929bc3) (w 0x1a422fec5fd0c79 0xebc1ff81a50842 0x108c1c5845f0762 0xdb423f8d13142a))) (q (q (w 0x176c31e41a58c22 0xebe0a687388717 0x1b32210c12b0ef9 0x2c00880150c36) (w 0x186c3ab442396b2 0x185c3e846918ede 0x33ec3eb4d138c36 0x192c4194cfb9a26)) (q (w 0x192c43a4e17906e 0x11fc1b687529c33 0x38764c5882a9c37 0x21ca70fc30510e9) (w 0x283e432886f141e 0x2ca61b6847f1651 0x38860a681570dd9 0x21ea711c28f0bc5)))) (q (q (q (w 0x1dca712c68b0d02 0x2cd44194e27991e 0x18544404b359076 0x19243b94e298fb6) (w 0x546df4e2b8ed6 0x2e846654dbf833a 0x5c45d74ba181de 0x38844dd86ee975f)) (q (w 0x38862008a0a9377 0x1cfc716cced1031 0x38be07788351076 0x1d02718c61710c9) (w 0x184c4144e338292 0xd2c1e2818a9c6b 0x5640a987189c6f 0x5640b387109c73))) (q (q (w 0x1f5430a88789c77 0x1c5c30f87249c7b 0x54c0a6870e9c7f 0x1c440ae87309c83) (w 0x215c7094e439c82 0x20645d288349c27 0x391e1b688669c8b 0x20a2724cba515a6)) (q (w 0x1daa725c71d091a 0x2e9443c4df59bea 0xb5418e4e4d98b6 0x340e3808d029c9f) (w 0x3946397848d1101 0x20aa729c4bf0e99 0x1d2272ac73d097e 0x39545d2887b097e)))))))) (q (q (q (q (q (q (q (w 0x120441d4e5789c6 0x394c4404e598e5e 0x1c3c67687289ca7 0x397630986ac9cb7) (w 0x397e125816f1855 0x1dd2730c16f067d 0x64c0e681d7170a 0xa141574e6385ae)) (q (w 0x35b46e788c49ccb 0x392c200889a9ccf 0x1c42734c4e309ca 0x1baa0b2c15702ca) (w 0x5960b286ef02a6 0x2062735c2d711d1 0x38144154e359c6a 0x39b64c583a89c0b))) (q (q (w 0x39be41a861310f1 0x3936462859f1c99 0x3da738c59f10ed 0x2b4415482ab036a) (w 0x39d669a867a9ce7 0xea273bc5ef01f1 0x16ac4624e798622 0x167c64d4e7b88b6)) (q (w 0x20ac5d28ad310f6 0x3e449e4e7d82a6 0x209c5d288769cff 0x38d2740c48102a6) (w 0x151c24f4e359c9a 0x393667a892516ba 0x39cc2918ae10029 0x9bc5c281150602)))) (q (q (q (w 0x3a02739c2db12e2 0x824739896f0b3e 0x38d430c845b01fe 0x184c22d815301fe) (w 0x39cc2d5896e9c6b 0x38d422d80ff0412 0x265271ace351cf6 0x2ec52f8a710ada)) (q (w 0x15b607b800f0f2e 0x2e1467482ab035a 0xc144cd4e7b84de 0xb5c7338e7b12de) (w 0x3fc1048e350326 0xdb45694e3588b6 0x12040a98e489ccf 0xf3422185f69c93))) (q (q (w 0x3262221cb050816 0x3a0e2cf81151826 0xb44742c3011939 0x3a0c2d281151c92) (w 0x2e946ff4e878412 0x19ec3248e871046 0x3a0c24081531cfa 0x9c5214e838412)) (q (w 0xbfc4b28c909d0f 0x38d469a8e830b4e 0x3fc22d8e7304de 0x25447404e838412) (w 0x209c73388689d03 0x3a042cf867b0c8e 0x21fa73ec4811cfa 0x19ec70ccd8b1c32))))) (q (q (q (q (w 0x39f4744c5a71d03 0x3a0c71a8d351cfb 0x82473d4e83860a 0x3a0c16b845b01fe) (w 0xc1471a8d351cfa 0x11d401883f29c6b 0x12d47344e7d855e 0x148c2f44e838956)) (q (w 0xe2a746ca571d17 0x146c441438b8a2e 0x11a4294451b98aa 0x26d428d8633054a) (w 0xe2e2188e8d0716 0x2c0228dce8b0551 0x2b344414b5d96ba 0x3a0c25a8c6f070e))) (q (q (w 0x3cc0788e370956 0xb5c21885a51cfa 0x14962928474959b 0x21e2637cc130bd1) (w 0x139c52c88a90c22 0x3a2e1af84a09d07 0x33360c98ccd1569 0x39ea635c2d118d5)) (q (w 0x169c2d28115159a 0x9bc1808c6b0b3a 0x39cc1c58ad0959b 0x334a1c5c26f05b6) (w 0xe2c739cc910602 0x1b9a1c5c26f05fe 0x290c16d8c990a46 0x2b341c5826f0556)))) (q (q (q (w 0x29c42188e7a8717 0xb5c55a81ad0dce 0x8241378acd0716 0x1d1a1c5c15301fe) (w 0x39b465d4ab599da 0x18444344e6d8f42 0x376c43f4e8d8c1e 0x29cc42d4e8f89c6)) (q (w 0x18443854a738bde 0x19ec2738e831152 0x3a0e30b887c9153 0x3a4641384030e11) (w 0x3a4e43d898b10ed 0x138c27384011ca9 0x3a547498e529d2b 0x38744134e9789c6))) (q (q (w 0x3a661ea84ae9c3b 0xb6c4b883011ba9 0x21f430b89509bab 0x29ca74dc86b1102) (w 0x33541d487a10c8e 0x82456882630602 0xb441808e6c94e7 0x29ce1048dd514e6)) (q (w 0x29ca74ec59d1c31 0x29ce1c5859f1a6a 0x3a0e7468e8310d5 0x1dd274fc30119a9) (w 0x295c16d82ff0a3a 0x3a8616d89711d3e 0x20a2751c79310ed 0x3a4c43c4e1d9c3a)))))) (q (q (q (q (q (w 0x3a9670e8ba51d27 0xe2c5398ea11a6a 0x295a753c5ab02a6 0x3aa616d89711d3e) (w 0x3aa470e8be91d25 0x391407981bb02a6 0xe2c71a81531a6a 0x2fa61048a731d4e)) (q (w 0xb6c4b88e6515a1 0xe2c0a98d351d4a 0x2fa41048a731d4e 0xd6c1d28bce97d3) (w 0x2b4413187750a9a 0x3a0c33d4bcf85b6 0x169c70c8bcf1c3b 0x29cc7538be90412))) (q (q (w 0x331a5f4c38b1a6a 0x167c70e8cc785ae 0x21e271acd351d3a 0x399643b8e458c1e) (w 0x39926f6cded1051 0x34d4181867b1d2a 0x266c2d28e190b56 0x185c4334ea58326)) (q (w 0x209a754c8771d4f 0x3aa2755c8210c2e 0x254443b4ead9d2a 0x3a567568e9510f6) (w 0x185c4368aa90e89 0x169c70c867b1d1e 0x3a9469a83031d2a 0x3a0c7444e8f9c6a)))) (q (q (q (w 0xe2c7478be89d13 0x398474b4be982a6 0x3a3e69a8dbb0496 0x394c0978b3d095d) (w 0x10040438793096a 0x3a8443c8e4b167b 0x12341c5815301fe 0x11ca725ca7317d2)) (q (w 0x16ac725437f86fe 0x21f474189509c97 0x392c5e78e959ca2 0x3fc69a820914e6) (w 0x29ce5f4848d0716 0x38d6539838b1c69 0x21e459e85ab1051 0x21b259ec4771a52))) (q (q (w 0x2be451b4e4b8c2e 0x6540c984770c7e 0x38d459e8e9505ae 0xe2c5f4848d14e6) (w 0xe2e0a980ff1a6a 0x28de07c800b1475 0x440ce800b19ad 0xe2e182838a94e7)) (q (w 0x11c423a83990941 0x2cf6732867a8943 0x274e4e98cbf0c11 0x138a5f4c4b51731) (w 0x14b43088c8d0886 0xe2e1c583ee8887 0x375265fc3031c85 0x60452b4cd7998e))))) (q (q (q (q (w 0x3e40058e35802a 0xc4418a8011033a 0xbc23483849d2b 0x3a5e5d78704870b) (w 0x26c2750c53b18a9 0xc40dd49b18a5a 0x21bc66e89d09d4b 0x15dc6064ead90ee)) (q (w 0x3abe2f68b70981b 0x219c436886910ca 0x2d5e24b8b569d63 0x3a0a759c24b1c15) (w 0x100445b4eb58b3e 0x186443b8827010e 0x138c69c8654916f 0x15dc181870f097e))) (q (q (w 0x1c9c324859f0e52 0xb6c1c5872f0b4a 0x1b9c44789149a73 0x2b3418082ab1cf6) (w 0xb6c1378b85022a 0x169c6428726911f 0x396c387871d097e 0x223c66b87290606)) (q (w 0x824397872d1a72 0x4438a488f8716 0x17bc18082ff0a36 0x2e140d6826f0556) (w 0x20ec71688348a37 0x2d5c1818dcb116e 0x386473a85ab05b2 0x64474f48b78b4a)))) (q (q (q (w 0x3bc5abcccb0e6a 0x19ec16c85ef1ada 0x169470c859f116e 0x223c16c851b1a6a) (w 0x33341d986e0916f 0x74c19f810d18aa 0x45455389750556 0x8241378b8519d2)) (q (w 0x34e644782d9116e 0x18fc4f68d9f0959 0xabc17b810d01de 0x398c57c833f14ae) (w 0x335c4ba8bcf0326 0x3a6c16c820912e2 0x22dc4478d351a72 0x22de1818e40911f))) (q (q (w 0xbfc1808e631c15 0xb641818971178a 0x2f3c181874c979f 0x223c0a2814d116e) (w 0xc046668722911f 0x1caa5e7c26f05fe 0x2b345e74cd795e2 0xc0c38784bf19ae)) (q (w 0xe2c39786250412 0x32421c5c8b7111e 0x9bc5c282ff0a46 0x216c7178b56916f) (w 0xc0c30786131ada 0x167c31282d9116e 0x149c59a4acd8b56 0x11dc23f8e2f055e))))))) (q (q (q (q (q (q (w 0x167c2d58acd1cae 0xe2c16c83031a6a 0x39d2293c5a5111e 0xbfc7394acd9c32) (w 0x2cd613785a5199a 0x38645cc89b319c9 0x38bc23f8dba96af 0xcfc2d3859d02e2)) (q (w 0x45455382ab199a 0x223c312820904de 0xe2c16c83030a4e 0xea44a887a0979f) (w 0x82456882630602 0x223c31285271d06 0x34d41c582d9179e 0x34d474e867a99af))) (q (q (w 0x18942938bcf1d06 0x1e1c2cd4d39911e 0xaac17a82f70ae6 0x11fc7474dbb8322) (w 0x169c71b8dbb1c5e 0x13dc181888f0c4a 0xb644ba8527179e 0x34e41c58cd71556)) (q (w 0x189469a8e8899af 0x335c2d88bcf111e 0x149e69c85270412 0x1e82447c1711545) (w 0x1d0c7054aa38c8e 0x335e323883a979f 0x26ea69ccea508e5 0x3aca6ddc5270606)))) (q (q (q (w 0x1d0c19f82ff0602 0x36ec0a68dcb8606 0xe2c16c8527028a 0x36f21c5c3ef060a) (w 0x20d2293c34b0786 0x20ca6ddc7290902 0x187441a4c6798ce 0x8242d84e0b90ce)) (q (w 0x1c3452c887a9c5b 0x38de25f8af09c5f 0x2d2103c2071989 0x82444440b58522) (w 0xc6e282831a8523 0x1ea2444c2931409 0x135c50a47a9909e 0x281616a8cb489af))) (q (q (w 0x25f250ac6211a29 0x64c4cd497d8c26 0x32d61908d249337 0x15fa45ec68d1179) (w 0x1a044d7457f8cfe 0x28be3428a2e935f 0x331a449c3231125 0x1a144d84cc5860a)) (q (w 0x2d5e0078b569363 0x25e24fdc35d13f5 0x1a2c33a49798c2a 0x275619389d48ceb) (w 0x34c2663c1551b0d 0xc9c6da4d1582aa 0x34c60b88dca9a4b 0x18ba576c9ef15d9))))) (q (q (q (q (w 0xc8c1974d878d0e 0x136e26d867a9b6b 0xa72268c4d11b31 0x18443184d99864e) (w 0x1dd616d87749b97 0x333a57cc97115f1 0x25c41424ccf8326 0x19e0098066850b)) (q (w 0x3ac2720c6111d59 0x8ec6e14e5b9c32 0x39ce3468b3e9b87 0x28522fbcdcd0bed) (w 0xe7c4fd4a158652 0x36e63468db893f7 0x136a289c61d0a25 0x192457b4e898656))) (q (q (w 0x19e08680669d1f 0x39ca720cdff1c81 0x1644bd4e738646 0x31061ad8c409d37) (w 0x330c5e78577135d 0x386461f8e130f42 0x21e47208866935f 0x11241af8ac69c83)) (q (w 0x31aa563c3c70872 0x3ac61378ead8602 0x32ea293c527095d 0x92c62e4e5d9cba) (w 0x3ace2bb884298bb 0xe2c4258951108d 0x2b4a4a8cd351ada 0x209a569c72f1936)))) (q (q (q (w 0x39ec5684eb78b4e 0x210c18085a518d6 0x19ec425864917ba 0x254448c8d350412) (w 0x22144b64eb98716 0xaa42ce819f108a 0x19ec3248bdd1086 0xb640b886ff00ea)) (q (w 0x24643b1884b1d72 0x246669a838b0412 0x1c124cbc9970ed1 0x246275cc70d0c92) (w 0xdb45004919860a 0x212c3238e749d77 0x3af61c58e75908e 0x1e426b4ebf860a))) (q (q (w 0x24540868e7a9d83 0x146c56882ab0602 0xb6c312826f170a 0x39ee48c8ebf0412) (w 0x210431282db0a35 0x39ec30c861d108e 0x146e48c838b105a 0x28ba48cc34d0bc1)) (q (w 0x34bc4254e7b8aee 0x18c44c58ca69d7f 0x1dcc0a3874e9d87 0xc0417f8cba9d8b) (w 0xc0417f83a89d8f 0x2c0088e349d93 0xbfc731819d1cee 0x7fc16d89710c4a)))))) (q (q (q (q (q (w 0x25440cec2db067e 0x135a4a8c3050a36 0x22dc5534e35880a 0x22de10489510672) (w 0xcfa1a2c3450ff5 0x254428d88b71d62 0x8f4189451b860a 0x5c474d8094916f)) (q (w 0x16bc10e8c6101ee 0xabc13682f505ee 0x22dc18981a70552 0x1efa04ac2d70a36) (w 0x1343de87b71626 0x6123dbc7bb0f72 0x337c42747b984da 0x96466a8ca310b6))) (q (q (w 0x330c6078722916f 0x335445b885292a3 0x18c47618cb6916f 0x1e84558867a954f) (w 0xc046808bcf1986 0x38646b6830305fe 0x25428d83130b52 0x1e845b88e12812b)) (q (w 0xbfc1808c3f1986 0xc0459d4ab19c32 0x2bcc0264b1385fe 0x146c2d187bd0f76) (w 0x340204ac303012a 0x16a45584af392a2 0x25447364ab1847a 0xacc16b8d011976)))) (q (q (q (w 0x2ac451e833f0602 0x16a44d78d0092a3 0xcfc180823d05fe 0xc0c189895105b2) (w 0x1d8a4a8c51b012a 0x26be4dd86ff1c66 0x30fa558c47f1609 0x87c3d485a91cf6)) (q (w 0x7fc17f823d1c26 0x2a9e5538e928f53 0x254473585a31625 0x324204ac51b012a) (w 0xc4c35a895185fe 0x11fc41d4b1384de 0x394c6424b3b9096 0x2124440887910e6))) (q (q (w 0x25428d8b1296e3 0x168c6668ad08a37 0x1674373826f1932 0x303e123867a9627) (w 0x167c04a8b130a35 0x3abc42140958a36 0x386442388451096 0x2b367418acc8a37)) (q (w 0xdbe288801d06dd 0x3e2651ce191c39 0x191c43d4cc38602 0x220266fc877199b) (w 0x3a0c73a4d6d8c8e 0x51c3a04e1d8716 0x394e3238e889c67 0x254270ece1d0625))))) (q (q (q (q (w 0x602731c26f0dce 0x33a45c283f10766 0x27fc731830118d6 0x31ae04a8e1d04de) (w 0x2bf61a4835715f9 0x1b744798c0b0e25 0x69c10e8bf90112 0x22de13688b705ea)) (q (w 0x1e843918c0b179d 0x146c45b82a9034e 0x5cc5b8830305fe 0x31ac180833d0606) (w 0x2604642433d828a 0x22de4f58b0e8a37 0x8f435187a91d8d 0x82419e833f05fe))) (q (q (w 0xc04579433d98d6 0x3b1c16b82d10566 0x872168c33d05ae 0xb4433d433d8112) (w 0x2542168ce831c32 0x16a437382d104de 0x2b343db42d198d6 0xb4416c8ccb04de)) (q (w 0x19c442746a3812a 0x30fc1d48e1319aa 0x1a8c18081a71976 0x3bc157819f04c6) (w 0xb64665826f1d06 0xc4a338c09505a2 0x3a0c33885a91d7a 0xb4416c8ccb04de)))) (q (q (q (w 0x16bc4144095812a 0xb661c5884885a3 0xe2c423860f1ce9 0x19c604a85ad0626) (w 0x19c2351c4310955 0x2802338c095166a 0xb643de47a986ce 0x25604a85ad0ce2)) (q (w 0x2547418e9d181d 0x25216cc0950b3e 0x2542cf82d91626 0x2d045684095860a) (w 0x32ec23f8d0085b3 0x11fc42246718d5a 0x210a3dbc879106a 0x8f419f495188fe))) (q (q (w 0x17644df85149303 0x11c4239841f06ce 0x26fe13683f08a2b 0x27ae1a9834d15f9) (w 0xfc228ac4ed0a29 0x28a439543f184e2 0x123444c8e511136 0x128244cce83154e)) (q (w 0x9c407885e508a2 0x24b2500c4350b06 0x100426b492d81e2 0x2b3604a89529453) (w 0x1c4c579c2cd1765 0xaba57ec77d0d9e 0x1c4a589caa501ee 0x2a9e553877d059a))))))))) (q (q (q (q (q (q (q (q (w 0x2cd671c8e3b0eb1 0x2cd45a0ca6d13bd 0x2c4c13682a7017e 0x2c4e62d8095154a) (w 0x38bc4548b571781 0x1940ba48a998b6 0x3a6a5abc0ab014e 0x7440dd4b7180aa)) (q (w 0x1fd45ad87f09783 0x2d5c5e082ae9817 0x323407b83f916e2 0x13458988a915fa) (w 0x2cd404a8c5b12a6 0x2ff464648a9812a 0xbf40fe81f50b4e 0x29a5b8c00f0262))) (q (q (w 0x395c5e080ab0272 0x2fc1e082a70136 0x4c44ef84af0f36 0x323427183f9096a) (w 0x9b45b8800f1626 0x2d0209cc8a918b6 0x2cd409c48a9817e 0x302c3f74139812a)) (q (w 0x2d6c3954b138fd6 0x1ca439787251683 0x22625b8cb13059a 0x4e609c82b3159a) (w 0x25411d83251625 0x1cba607cc5b1817 0xb3472d8e411682 0x2c4c44c83c504b2)))) (q (q (q (w 0x316c0f7897b05fa 0x2d0662d88c5154e 0x23145a08133154d 0x7c47404aa798b6) (w 0x9b409888c505fa 0x4e404a8c0f154e 0x30041478c908273 0x2a9e4ff826f0d6a)) (q (w 0x2a743738c2f1921 0x22ac5214b4184de 0x2a9c2b688ab84de 0xf0c2d841398272) (w 0x12345ad456d878a 0x1fac3f787f50fe2 0x25411d83250e32 0x22665b88898981f))) (q (q (w 0x7cc5b587870f11 0x2dc627b81330ada 0x31ae13680f11475 0x29fa65dcb711c31) (w 0x226c39587190c8e 0x25444c848d1ca2 0x2d0244ccc0f1d06 0x13457e889b8266)) (q (w 0x2cd45538a0112a6 0x4e609c80951132 0x312a44ccd330fdd 0x11cc29684ed06ce) (w 0x1fac3f887ed01de 0x16a411d83250fc6 0x11dc23f89531132 0x2bf609c80951816))))) (q (q (q (q (w 0x1b343608b5b11e5 0x25d451c8b6896b7 0x32ec7418a7e9473 0x28e60738a389817) (w 0x2bf45898c0b16b5 0x2d6e09c8a39012a 0x12d4095856d095d 0x15b655484e30e92)) (q (w 0x15b4605c1590ed9 0x28e45ad86cf10f6 0x15b604a8b130272 0x2bf42b685a91945) (w 0x11c454d8a3a8adb 0x1f8c2f68a9b81de 0x11dc53f87f50fe2 0x3bc4974b1388fe))) (q (q (w 0x28e45b888e7125f 0x3a0c5894b5b9c32 0x2a6c3db4b13812a 0x2d6c5898cdd10ee) (w 0x11dc57e8e830272 0x1fb254dc56d08fe 0x2bde3fa87f115ee 0x204443488b9145d)) (q (w 0x17b4606857f0f32 0x122424285010c4e 0x189e2bb8b428a03 0x189c43848b99066) (w 0x8bc6a3891c8c4f 0x332c1598335141e 0x5fc1a384fb04b2 0x107c31385d30bae)))) (q (q (q (w 0x140445c80ef08e2 0x122423f8477168a 0x3bc28a44fb9d06 0x21b443f8b3b10ea) (w 0x2542d48af709f6 0x386227dce8308ee 0x17d428045158b52 0x2bdc0ac87730cb2)) (q (w 0x145427d85a909be 0x25dc43744fb812a 0x1edc2d480ef08e2 0x13ec4338cdd10ee) (w 0x15b423b8a9b0a2a 0x13ee09c8e8315fa 0x5345a0812b0e71 0x2d02280c7590efa))) (q (q (w 0x56435987310256 0x36f2280c50102c2 0x14564ff81871932 0x13ec5538a391136) (w 0x12d459541398272 0x15b65d287e089f7 0x1242ebc661095d 0x2a7417e86e700be)) (q (w 0x226e2d7856c8c4f 0x226a45cc30d1bad 0x2f8244dc095166a 0x247609882fd0612) (w 0x3bc3f18c7111f9 0x25de3f5820901aa 0x1fa44ffc1a71171 0x69c48e4a0f855e)))))) (q (q (q (q (q (w 0x283c3be826d054e 0x25444d8aef12ee 0x25d44ff81849137 0x3bc57782ab055e) (w 0x11fc24687e30e32 0x25444d87df0fd2 0x24760f78c269137 0x4e45668d331135)) (q (w 0x15b244cc0951132 0x189a44dc97b0786 0x25de44d862784de 0x11ac487841307ed) (w 0x27fe1e184b3095e 0x192c3c98be90fd9 0x27fa507c67b0fc2 0x1fa450789ff8116))) (q (q (w 0x296437b86110fbe 0x1f9c3ee864d0886 0x12343be80f70266 0x27dc3f04a0f8e32) (w 0x2fc5d387e31c92 0x3c13680f10176 0x1fac3088759141e 0x22c5ab4a0f8e32)) (q (w 0x1f841fc8aa51782 0x23645d28c8d143a 0x1fac52c86f70c22 0x283c3be8719091a) (w 0x4c42d38ba691b3 0x3c1368ba50fc2 0x236638c848d11b2 0x574507c30f0e71)))) (q (q (q (w 0x1bda46cc71911b2 0x4cc4bb49b19362 0x25de07780e70efa 0x12bc44f828d023d) (w 0x15b4517c3c311f2 0x226c45c82dd007e 0x25dc3ef87e90efa 0x22ac51c8a590dee)) (q (w 0x4c43be456d92ee 0x1322b6c56d0266 0xb746c7489b9362 0x2f640b58ba092ef) (w 0x109c45c82dd007e 0x3bc238877d1136 0x11dc23f87e31472 0x15b63f587e90ada))) (q (q (w 0x226e3ac814d141d 0x53439c81270841 0x226c2b644218eb2 0x226409c809511b2) (w 0x226e00989fe8adb 0x22640268b3f0ad9 0xdd447c836491b3 0x27fe5968db69363)) (q (w 0x2e82507cdc110b5 0x5da54dc2dd008a 0x25de16e8de112ee 0x1cc2552c0ef1add) (w 0x5640b08139061e 0x1ca22b6c56d11b2 0x2543f788991516 0x192c59e48d98ada))))) (q (q (q (q (w 0x21dc4bd83c510de 0x2b3600780ef0c4e 0x21bc41280870349 0x20d44bd83c50786) (w 0x3c42a880d0f2a 0x192c43741a590ee 0x383c1108a9e95ef 0xc3c3a48a2f104a)) (q (w 0x4c42a880d0f2a 0xabc5e081c1001e 0x13443388ab034a 0x28be42b88b905ba) (w 0x47c213830f0505 0x28bc51d847708e2 0x1db40d282af1782 0x236416e8acd1156))) (q (q (w 0x4e444c804d1172 0x219c42b80950fde 0x28e439441a58ada 0x22640d286cf1516) (w 0x6962b680950fde 0x236609981310d9d 0x1fbc605856d034a 0x4620d2c0950ada)) (q (w 0x1d6208cc0cb02d6 0x22b443343af875e 0x16a46e387ec8adb 0x7bc17e826f0fe2) (w 0xabc07786ea945f 0x8cc10e80891d36 0xcc419982b3043e 0xbf4137800f1516)))) (q (q (q (w 0x283c45c81a703de 0x3a0c517867b0b52 0x2540f782fd04de 0x28be0d288990272) (w 0x28ba214c4290bc9 0x3c45b44a2f8266 0x24be4978712953f 0xfc45008113018d)) (q (w 0x3a3413884350b06 0x1b0402780f10cf6 0x13e5178899115a 0x28060f8826d05f9) (w 0x1b8a4afc9ef12bd 0x3fc1794acd8b52 0x24bc6de818b031e 0x3142497c45b13d6))) (q (q (w 0x2fc2848b69034e 0x1fc24f5ca710092 0x2e2a57ec7ed0c96 0x69c23f826d1152) (w 0x27ac70b8a0f18a2 0xbf418486e7061a 0x14b4337826d1402 0x31444f58a0e9153)) (q (w 0xc24373830d034e 0x9b45008b6905fa 0x27ac4344b1381e2 0x1b9c432830d0c96) (w 0x9b450082fd0612 0x13c4af8b131152 0x13e51781a50272 0x2d9a454c8ad0d81))))))) (q (q (q (q (q (q (w 0x226445687eb118a 0x2ec0618c03012a 0x28bc0d288991152 0x352c53548a9809e) (w 0x29c41a6841f0302 0x192c56648ad830e 0x239c23f88ad0d9a 0x13c4548131125e)) (q (w 0x13e0d28095145e 0xebc0b081590e61 0x1d7a454c30f075f 0x12b2517c7e102b2) (w 0x5643b44acd8996 0x5643594b3d8fd6 0x108621081271687 0x10825a1cb430ef9))) (q (q (w 0x22a40274421825a 0x15b4027c139012a 0x16a457b456d9132 0x7bc17e826f10ee) (w 0x21bc4f58b909133 0xc2418682fd0dce 0x2264367826d1402 0x13c0d281390ada)) (q (w 0x383a027c04f11b2 0x21e43de81398456 0x69602780950fe6 0x19ec2b6c3250ee1) (w 0x226602780950fe6 0x7bc44c8a491d05 0x69c00a4899834a 0x297c521828703d2)))) (q (q (q (w 0x231474180f1137e 0x2264370856d0cf6 0x13c04a87f310be 0x9f419841a5834a) (w 0x15b620088ee84fb 0x69c144811305e5 0xfc42c182b1018e 0x31e0788271086a)) (q (w 0x21ca089c6271681 0x21f44bd864b078a 0x1ef2089c00f0226 0xc244f543f1967e) (w 0x1924325888110fa 0xfc450086e710e6 0x19cc13682fd03fa 0x1fcc0d281130dc2))) (q (q (w 0x44e0278879012a 0x21f432585a710e5 0x21f21f8c3c31412 0x12b443984310c96) (w 0xfc44148d731732 0x2c4c0638e1887e3 0xfc43708c6b1402 0x13c43c81a50226)) (q (w 0x4cc37040c7812a 0x31e063804f0262 0x31c089c1590ee1 0x13e04a804f0fe6) (w 0x1e5c2f440c78b3a 0x254c33d41a584e2 0x13c2d180951d06 0x160e0628ade87e3))))) (q (q (q (q (w 0x1f8228acb410a29 0x10dc28a47bd97ea 0x22a61f884ad1133 0xfc428a8437162d) (w 0x189c5d345159152 0x22a6027826f0b3a 0x13c2d183f10a2a 0xfc474e804e87e3)) (q (w 0x2e9c136895e8a2b 0x1c9c325872a92bf 0x385c23880ef13d7 0x13ec23b847f091a) (w 0x254256859d15fa 0x219227dc3f1009e 0x385a56fc8690c96 0x2b6620f866f15b2))) (q (q (w 0x2bde3b58cc71b65 0x192c3b78cc70e11 0x119c1d58a5515ee 0x227c4bb4b1388d6) (w 0x192c74884e692ef 0x25dc0ba80a915ee 0x16fc2de85c11626 0x2b6421383650506)) (q (w 0x2bf448089ef0b66 0x25dc4f54ad99b6e 0xa0c2df85bd1626 0x123470b842706ca) (w 0x199456f8ad908fe 0x22e418782fd0dd2 0x16402f80530786 0x16cc04a8afd12be)))) (q (q (q (w 0x13ec339804d13de 0x13c4808129095e 0x13c2ce83f10a2a 0x123454d89ea809b) (w 0x25ec45c8a6d08ee 0x283c4af879b121e 0x130c26583f113de 0x13ec02684a30a2a)) (q (w 0x13c2d1804f0b3a 0x1b9c44c8b00809b 0x151452a83aa87e3 0x298445483f089f7) (w 0x13c2d186e7009a 0x1ce2026c04f0b3a 0x37721f8c7f5097e 0x24bc47345158566))) (q (q (w 0x1b8c6998b648a8b 0x4cc2ce86cd0efa 0x3a0c02680950262 0x30465045bf809e) (w 0x11fc456867a9133 0x25409989530a8a 0x151646285bf009a 0x22642a2843114e1)) (q (w 0x168c02685bf0dce 0x1baa026c0c7009e 0xe22063c16902ce 0x10841d74545873a) (w 0x28e418785008b7f 0x2382280c3af166a 0x19ee21c8c45195e 0x125444f83bd15d9)))))) (q (q (q (q (q (w 0x374c51b48a98026 0x28ec13188a917b2 0x1fc433d88a981de 0x19ee0328ddf0fd2) (w 0x311418784b5183d 0x1d9c454876f0872 0x1946ef867b02b2 0x51459a88cd1686)) (q (w 0x19ee04a804d075e 0x13433d8a391669 0x2540268501012a 0x13404a83af0842) (w 0x1fa2026c04f0b46 0x343a210c76702b2 0x3c46864501875a 0x22a664c8ce88cf7))) (q (q (w 0x22b63b68af30e21 0x16360f6858d16d5 0x10a2470c9fd16d9 0x169c37344298bfe) (w 0x4c41368ba6925f 0x25de4f68b7492bf 0x27f6007813312f5 0x11b251cc3bd0955)) (q (w 0x1e72536c34d0692 0x271a1eac35f07aa 0x10cc4ef49c7877a 0x28e651c8a769537) (w 0x27f256cc4ed1895 0x22240404af78786 0x15ee2bd88f68103 0x29da444cce71465)))) (q (q (q (w 0x321441d4b01888e 0x2c5e100806e9627 0x165259fc0a50156 0x178a2cac88314da) (w 0x28c631f8a671462 0x66c0ca82f112e1 0x20cc58988349683 0x215c40783649627)) (q (w 0x48414480d2968b 0x18543e94b578236 0x2d964d387c096b7 0x2d9e342867d10f5) (w 0xae015802708e5 0x2da633e867f10f1 0x2dc641486111041 0x2e2e3e0861f0fd5))) (q (q (w 0x594390814f0ec5 0x596517881a829f 0x28be42181590fd9 0x1daa272c00509c9) (w 0x51c3ac4b91945e 0x1c3a5d0c7390e32 0x14271470f82a2 0x2d6e5ad887289c7)) (q (w 0x342a5d2c1590f25 0x145864bc18c3e 0x1c840b186fe961b 0x93461540c7818e) (w 0x28f651e8d0082c7 0x29d2606c25913ad 0x150c5e64a75800a 0x1fcc30887ea981f))))) (q (q (q (q (w 0x312e11689d4983f 0x31c6410861f0f8d 0x3286432861f0fa5 0x1782519cd3b1465) (w 0x1e4a28cc63b0a32 0x30b43b64ca382a6 0x219c30f87d4985b 0xbac51a8c2a995f)) (q (w 0x2d9e5b38880946b 0xc545aa83110f41 0x1c3e0a5870e9977 0x219a66eceb31089) (w 0x8f46154ce78c22 0x1404a89389a97 0x260617489809adf 0x230a6b9c61f0fb5))) (q (q (w 0x147344d8f86f6 0x1d040a587629b67 0x21e21d7c3af0fca 0x3a408d4ce799ce) (w 0x10043b64dc18196 0x3cc5db4dc78ebe 0x1a2c34787ee976f 0x375e30f87ca9ba7)) (q (w 0x377640d86871051 0x1cc26efc24b1855 0x2e84387871102b6 0x1c3e5b48b6682b7) (w 0x2d9e62a85431ba9 0x2da638181a30de9 0xd843f589ad0f81 0x1454b49ad9a6a)))) (q (q (q (w 0x2e8646889f8952f 0xd843f589d50f81 0x375e6eb88409bc3 0x387640d86811055) (w 0x212a717c2b31765 0x7bc0c14cdd99ba 0x11242278abe9c77 0x219c0d187d4957f)) (q (w 0x38946d0884a9c83 0x389611989549b43 0x211267fc00519fd 0x2122724c74902c2) (w 0x5643ab41138226 0x106c0534e578f96 0x398e11e80f89cb7 0x39fa2c3c1d50b0d))) (q (q (w 0x186c43e4e6999a6 0x183c3ec4e6b8c2a 0x117a736ce6b0fae 0x14273445f800a) (w 0x22fe00288be89cf 0x1192231c00508c5 0x142304465800a 0xfa600283e888c3)) (q (w 0xf9a1f5c00507d5 0x141f643e7800a 0x2cae0028b2a87db 0x262a52cc00514b1) (w 0x14598498b800a 0x2a360028a8c9663 0x323257dc00515f5 0x145c14c8d800a)))))))) (q (q (q (q (q (q (q (w 0x29fe0028a7e9707 0xe2a221c0050885 0x14554438b800a 0xd1600283449553) (w 0x13204ac0050129 0x14027404d800a 0x233e00288ce809f 0x21fa002c0050f69)) (q (w 0xea23dac681060a 0x180c533863f050e 0x216c2c7859106ca 0x150c4584e759026) (w 0x181e17286069163 0x150c1758a951161 0x246254ac3050326 0x163c1b28919869e))) (q (q (w 0x39ee4808a4f0bf2 0x20667e80810ead 0x118a67ec41f08bd 0x68c6cc4e7f81b6) (w 0x17e44728e7a9d03 0x3a362d18a4c91cb 0x11921f3c3ad07cd 0x36443e84e9386da)) (q (w 0xfa2757c8310ed2 0xbfc00a4eb1875a 0xaac52b8cef01ee 0xc04662897119aa) (w 0x350c37e4eb385b6 0x3af603b84d69a87 0x3b0e14985ab19f5 0x1a44761856d104d)))) (q (q (q (w 0x5141498669108e 0x15642d288709d97 0x1fc2766c20f0b72 0x3b3e10f822b178a) (w 0x18fc525828f0845 0xa4c67d87b105da 0x3b467358d37092e 0x1a4442381591bc9)) (q (w 0x3b3c76188270cd2 0x167c43b85ad0f76 0x1fc4735829319f6 0x1fc2767c85b1da2) (w 0x125c5e986431c5e 0x167c43b8e6b1a6e 0x16b43dd8ecf028a 0x2eca768c29319f6))) (q (q (w 0x1c2214ac22b052a 0xa543f88171147e 0x5143488ed10a56 0x16b443b87bb1d9e) (w 0xa4c67d86690b3e 0x211a51fcec3104e 0x19a42dd4ecf8802 0x3b4e25a84e49da3)) (q (w 0x237a76ac0650285 0x16b467d4ed78466 0xa547384ed98526 0x3b0c413829319f6) (w 0x39c651f872b02a2 0x39c476dc5ad1499 0xa4c67d86770d22 0x121c24586be9ce3))))) (q (q (q (q (w 0xa4c2cf8cfa9dbb 0x289c1af841a9dbf 0x3b0c20d4a2793f6 0x1b0c0004ee19dbe) (w 0x122c35c86a10d92 0xfa43c984e7096e 0x54c3348b2f07d6 0x5bc6ed8eca8003)) (q (w 0x1b260438eda8d73 0x3b841e488470002 0xfe44fd8a270a56 0x19dc408885910b6) (w 0x3b0c41386210c3e 0x3b7c43b8a3f0e56 0xa4c67d8e6b0d22 0x2de45d5400190fe))) (q (q (w 0x2eec31f401f803e 0x80c21182e50c0e 0x34a451f885b003e 0x7e1498cfb1cd6) (w 0x80e321852b1da1 0x87c122842305ca 0x39ac694885b003e 0x21dc767829319f6)) (q (w 0x1c2476188271dbe 0x1ae4423401f8fe2 0x21dc43f8001003e 0x1c2473887f11dbe) (w 0x2a4c2ac88868003 0x84c11382230a6e 0x7476d86771a5a 0x1b5c36d86c306e6)))) (q (q (q (w 0x121c24586bd0d42 0xfa43c984e70796 0x1b24423815307d6 0x2164000864d1d9e) (w 0x187c33b86691022 0x209c67d86210c2a 0x21dc51f872b1d86 0x614986911dbe)) (q (w 0x423b8ba3108d 0x1cac76188270cd2 0x1a4476f8877147e 0x8b476640018526) (w 0x10141f48ed90f76 0x3b7c43b800100ee 0x209c67d86770cd2 0x614986911d86))) (q (q (w 0x3b6a00ec793108d 0x4e476d401f845a 0x15660cf8d2c8847 0x1fc2303c5ad1d05) (w 0x1f5c334838b0456 0x35f2348c8470002 0x301c157821d05be 0x5d235cc0f30362)) (q (w 0x80a364c0a700d6 0x21dc2068677003e 0x43eb82e11b5a 0x7e4b78709108e) (w 0x1fc43a58c5d1d29 0x216c0a28159029a 0x80e00087d7108e 0xe2c5e284571499)))))) (q (q (q (q (q (w 0x108c43b445782e2 0x1fc410182e11b5a 0x43eb884708ae 0x7c42d86690cee) (w 0x116c4b7876f08ee 0x16e200fcd7b18d2 0x80e20384e5079e 0x1fc21e7c0f30f49)) (q (w 0x1f5c334838b0272 0x56422bc8470002 0x1f5c334838b0fe2 0x1b6e423876f0002) (w 0x190c31f8541155d 0x27ee04383ea910f 0x289e33b86690665 0xe2c3f88a3f82b2))) (q (q (w 0x1f5c423876f0cd2 0x19a45b64aaf8002 0xc5c1d44b6d8cee 0x2eae2d6896e862f) (w 0x211c334838b1db5 0x43eb87f10cee 0xa3c18b8a9098bb 0x25bc249854d0c7a)) (q (w 0x1fc416d85b318ba 0x319218bc0010fae 0x204c1828cdb0b5e 0x211c334838b149a) (w 0x1f5c62a8b230cee 0xe2c52685ad0002 0x1f5c33b88470cd2 0x1fc4591828f0002)))) (q (q (q (w 0x29345d580010fae 0x19dc42386690716 0x2eae00087d70fe2 0x9e417a833d02e5) (w 0xaa4086830301e6 0x8f4615896f055e 0x2eac18b8c5d034e 0xe2c526881305b6)) (q (w 0x43eb86690fe2 0x29343038677108e 0x1f5c33487f10716 0xc5e33b88470002) (w 0x293418b85a310ed 0x19dc33487f10716 0xc5e42380010fae 0x139a19ec0f10d99))) (q (q (w 0x8cc71280a10202 0x22404887091d22 0xc5c423866900e6 0x4cc12e821c8143) (w 0x1b34050810183de 0x3c43b7872b166a 0xcb442380ef01e6 0x1f5c2d6896f062e)) (q (w 0x2862d188770002 0x168c42d88b90509 0xabc0d385ad0556 0x2eae00087d70142) (w 0x2eac0c085831805 0x204c2d6896f0362 0x43eb80a1055e 0xcf6079833c8143))))) (q (q (q (q (w 0x28fa453c401114d 0xc5c3b780a1043e 0x10041f540a1908e 0x1b16362854c947f) (w 0x2aca119c2330e11 0xacc18b88470cee 0x1f5c05082e10e56 0x3da050c6070002)) (q (w 0x1dba303c007001e 0xc5c4238ab382b2 0x10042d588269757 0x167c4b74c0389ce) (w 0x211c00f8c0298bb 0x317443b86691756 0x1eea601c83712de 0x139a557c0a1155e))) (q (q (w 0x1b6c3dd4c5d8cd2 0x168443b46db8142 0x21c41386db18d3 0x1b6e3b780a10f76) (w 0x122c352c4870d49 0x139c27283cb091a 0x1a926bdc66907d2 0x2a2c311448d891a)) (q (w 0x1cac2858677062e 0x300c22d87d701de 0x36b2311c001108e 0xb3443e8acd08ce) (w 0x1d2c081812d0566 0x351425c844510fe 0x123427186230d7a 0x10041ff83fb10ee)))) (q (q (q (w 0x142c2d588271af6 0x211c334881110b2 0x1cac19e845b062e 0x43eb8c0301de) (w 0x12365d580d50db6 0xef4596888710ed 0x226c2578467104e 0x21fc0968acd0566)) (q (w 0x111425b874b0206 0xcf4409885b0972 0x1f5c60180ef0e56 0x12d42468e830002) (w 0x211c06a866909c6 0x2d3446f412d9756 0x21641988445858a 0x1eec18b86690f32))) (q (q (w 0x300c077872b0142 0x1dbc5d580010fae 0x31a441344b78cee 0x12dc35e83ff0816) (w 0x139c27183cd025a 0x211c334881110b2 0x351c32c412d9756 0xf241b2860310fe)) (q (w 0x1a6c35e85410bd6 0xb1422286430c7e 0x2164409885b0566 0x19bc33487991022) (w 0x121c24584771756 0xc5c1108225108e 0x4b4557869110ee 0x1f5c60180ef0e56))))))) (q (q (q (q (q (w 0x2843dd876f0002 0x19a4198848d1d06 0x4b65d583170cee 0x1c2418b8229155d) (w 0x4b605087bb025a 0x1f5a222cc5d108d 0x121e0968001055e 0xea45df8bb506c9)) (q (w 0xa4053806b00da 0x204c42d81bb0046 0x25bc05080010fae 0x216c1028a368917) (w 0x43eb8a050142 0x18e4156448d825a 0x122c1d6848707da 0x171c2a0854315da))) (q (q (w 0x167c4b7812d10b6 0xb7c24642ad843e 0x195c2f585bd0c7a 0x2aa43a582ad0aea) (w 0x19a400087d70cde 0x303a156c59f108e 0x163c246848b977e 0x1f5c409885b0b8e)) (q (w 0x12362cf896f0002 0x18d43198d39090d 0x4b405085bd0cca 0x121e2a1859f12de) (w 0x9f66a3827d0d35 0x2aa4156812f0e95 0x138c25a848710fe 0xea2156c8470cd2)))) (q (q (q (w 0x21fc2c8858f0916 0x171c2ba8a0504fa 0x3ad42cf896f055a 0x87c112822109c6) (w 0x204442c881310b6 0x19bc33b86690f32 0x4b418b80010fae 0x1eec0438e9107f2)) (q (w 0x111441383ff0142 0x289c18b427d908e 0x9f63b785a104fa 0x1232156c6c90155) (w 0xac1c38bc90a82 0xb841d48a87055a 0x11cc75282af05aa 0x3a0c607812d065a))) (q (q (w 0x1c2410f80010fae 0xc5c05087bb0452 0x11dc2d0801f106e 0x62cf8aaf04fa) (w 0x4b4239836713f5 0x1eec00f883708ee 0x209c1fc876f0142 0x6000827d0b42)) (q (w 0x7e004879707e5 0x1eea096c677119d 0x443b80a108ae 0x642383171566) (w 0x28617482e30751 0x92c73c427d867e 0x1c243a5831504fa 0x54c0ab814d0e56))))) (q (q (q (q (w 0x2acc3f881450ede 0x46c44680ac84fb 0xc5e1ed8b6a855b 0x211a222c08b1bdd) (w 0x16ac65b445784fa 0x102c20388270bee 0x440884e70802 0xbf2243c87d08ae)) (q (w 0x16a4526448b8ade 0x12de1918a7e891b 0x343a2dec5010955 0x18d61d68623810e) (w 0x2daa31cc4570665 0xeb42aa88711142 0x474485750656 0x139a2aac3e90b72))) (q (q (w 0x9f4348c4010d1a 0x231c56d848684fb 0xd6c326881310b6 0x1a342d9843b06be) (w 0x11dc227827d104e 0x111c67c427d908e 0x113c13e8877137a 0x272a13ec35f08a2)) (q (w 0xc241d4443b9a6a 0x1fac71a87ee890f 0x23f2352c5ad0b46 0x3643f58d35173e) (w 0x3663ac8aef0e32 0x1fbc11c8ebb0ded 0x2f842d188fd043a 0x1fcc16a82df163a)))) (q (q (q (w 0x34d43ac80d90906 0x2bbc38c86a712a6 0x107c5f640d98fd6 0x1b6e1368ad68d93) (w 0x3602408c5ad17e9 0x16bc4a9485b97c2 0x9b417d8ac6910f 0x22860988c209137)) (q (w 0x7bc443889b0551 0x1a9c4a981a7170a 0x11dc2418cb0919f 0x87438c81d712b6) (w 0x69c33b802701d6 0x221c3f088110fc6 0x204606a89530d4e 0x256e37b80770d49))) (q (w 0x4cc74d821d047e 0x1d6436d88110efa 0x1f843f181a7170a 0x254c35388cf110e) (w 0x1a9c4a981a7055e 0x221e20283ea9023 0x20464a985a91021 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16241320050),(2,7453178230496528367648),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,8928737604161524850720),(15,69521167655635012883234963),(21,118761685377159),(36,134156727894199),(37,5050852365374812762992500056113287),(38,74961887142613322904313953),(39,74962256289190918019350625),(45,133605092581515),(51,5050884557557899726109563908374667),(56,995390086119030925),(61,122406174417886809864421391),(64,117659959230487),(74,136352395354240),(75,113261375783055),(76,117659959230615),(80,8929093428119875035250),(89,534854176828936409132123234440),(90,134700644655253),(99,83572547919905),(102,64383048328715367900954771),(108,569510453336659411535825207359),(124,1026919683100868776),(125,436896998114123801),(128,6752301060729515131019),(137,136347495440417),(138,8966153548904489402536),(139,941365585442832528),(140,55616380669045303061651592),(148,9335169527061703000269),(150,299617459219596615550576746528),(156,576522879072854048),(167,10201727009),(173,105563586494497),(177,1121528811319795872),(178,113262583201825),(192,873790146729820294),(193,873792345753075846),(194,873796743799586950),(195,124804368777350),(196,14905419600110310195234),(197,873791246241448070),(198,873793445264703622),(199,873797843311214726),(206,1135044008248533152),(210,8966153571994233585811),(219,1094493471136932041),(220,1035927981531660455),(221,1035923583082487942),(222,55919534564749182701256838),(223,1035927981531652230),(227,59817693991661355475900838904668479560),(228,819738705199775883),(242,1026940026146586778),(243,1342130966025822218),(250,1053937981860438154),(253,168800160858396484364908356664655144878146),(257,4722875442959019802656),(259,130302598029450),(261,1135012671227527324),(262,4169256928722152669222),(279,123616834470152191827386402),(280,9335174027911947329752),(281,8928872712701510950961),(285,516126),(291,16174817343),(292,8892357563211104788625),(297,8855301948225745174700),(298,1080969475564880016),(299,1135012671227568284),(302,824252201505603735),(304,1378164161628233746),(306,828762948898177171),(314,1089971177462849682),(316,873796744135131270),(318,9335142491718163513409),(319,9187573052623585460403),(320,12282405030),(321,116560246309013),(322,623997044361407791257462661287),(326,14832279698),(328,1080969473349263407),(330,294663884419202946561789394975),(342,310374242490502703344517289643383903584392),(348,123617129618052973334986786),(360,136351186878542),(364,8486331036855090684078),(393,1135039060446134318),(395,8929282592500579123370),(397,133606300901530),(398,1139547609419415733),(414,8929192506210756149362),(418,117655663566870),(424,14794739153262386675778),(432,927847080649941007),(436,4353868498393367126038),(439,160630559239963965466895492805472524238919),(440,12027736546106405347334),(441,12027736550504451858438),(447,1040450275608486038),(450,119310837670039),(451,1035941177416278150),(452,1035945575462789254),(453,869295341987176495),(468,1089970077414260850),(471,12886179873),(473,133606434857099),(474,117659488927822),(483,1053957775351300234),(487,972895730905047175),(490,1090001416717254861),(499,111605799575622),(500,43985767317518),(501,43985767284750),(502,43435675926542),(503,1581086),(504,9298023790046486437952),(505,8486470663288824971398),(506,133605831139506),(510,534855084039548722297055371362),(520,133605831139509),(522,7711671320714378879023),(528,125906967076897),(529,8522972284932885823520),(530,1522279351851835410),(532,1139544310817661106),(540,1089988771796639890),(541,508932599234945041),(545,174245177351909006016041879820547385737248),(546,62871780292669494613074056),(553,977380085656101010),(555,16241279009),(556,123314123386407213708361757),(559,531473140380483654),(560,531473140380483606),(561,531473140380385302),(562,531472590289027094),(579,1139543758175797362),(581,129206240821402),(582,15771090990),(583,115462278144147),(592,9150553451042148909206),(603,549504033309073455),(614,76473745663674070997852354),(616,614090799757528876717321748497),(617,508960090113040416),(618,1089971177127100555),(619,463918595744325646),(620,316948316615754797159429693465),(621,4722915986900672561183),(622,76171514204269013838307544),(624,4538408002222931247184),(625,576514084792107040),(626,576514084792041504),(627,576514084523606048),(628,1040432681274695830),(631,1121523865060974745),(632,194621209395299),(634,968391031765778567),(635,16242229475),(636,16242262243),(637,40047374898444427758836872034806734993),(640,914274159763382286),(649,3837386685927263756335),(650,101711335661599),(652,75264635376620353927921863),(653,909811795513712747),(658,8523418197380820164758),(659,66498557859614067449282694),(663,8929093426470473384082),(664,1135039063399309484),(665,1010195646232350740450671951938),(666,13282160193960348811304),(667,13282196222757367775272),(668,891353100413998297987756130342),(674,1035945575395172486),(676,1117024664621465800),(677,1117024664621465768),(678,1080992019110232232),(679,1117024664621220008),(681,139104530219189),(682,40211743303207456632460107328354770958),(684,752144571701780511),(687,7342335622723857211439),(688,133605092352135),(692,130305953980587),(694,38689795628728538640941087),(696,76473745663681218561597640),(701,153825742750172195953045889649568328777762),(703,563012082808397901),(705,116010826260627),(707,76473745663680668939722921),(710,1090000316198895789),(713,1085495067303846033),(714,73450766964290252902662348),(715,2089335797133173826439968242941962),(716,1135037413930401964),(717,1135039063399170220),(734,8117513191789357686798),(735,864776349599670305),(747,139104664240282),(759,15369437304),(763,174245177351918909838624457204208132227138),(766,1121529913448792245),(771,117657945956491),(772,1117027414004367540),(773,1135041812513849524),(774,1135043461982617780),(785,355825057190502431),(787,9335147002462603526283),(788,38690090848689662831566896),(794,914274159763513375),(796,8928800655104251772976),(809,1121529913046376658),(821,4169256924873861890073),(824,9150548929847785488473),(826,4390834055680904208416),(828,10335526995),(829,8966144558747664728211),(833,563017031415988289),(840,4169401058206027358240),(841,14315123789751604543522),(842,282280554021248159845097685010),(843,14942159955973048975366),(844,15089733908562725388294),(845,15089887040847405711394),(846,14499591230488700059682),(847,14647165183078376472610),(848,14499591248083033849922),(849,133605428486346),(850,58034896093784601314598926),(851,12886392895),(852,3186987),(854,963869287847886934),(856,3350841),(857,80273610948638),(858,1859759),(859,3187043),(860,616563056268761617958406570119),(861,3187015),(862,14942313105852063088706),(863,15052993570294320398402),(864,1035908187906162790),(866,8855486620552029077654),(867,1121529913046393045),(868,134156727541843),(870,1089951383434608754),(871,1080944184179867760),(876,3800308532600855978026),(877,100616723685523),(878,702641815480746012),(879,1121530463204597929),(880,1116972981198831736),(881,1053922586415644778),(882,125903880405126),(883,15705358563),(884,136355885244595),(888,16645005533),(889,5030513005691547555113410560327776),(892,544971292731129894),(903,138555110064257),(905,684627416971264024),(906,116009685147786),(909,16443654365),(913,810742502202212376),(921,508960089509019662),(922,8523422683936205406358),(925,4722803380417313628177),(937,396364600662482975),(938,1139547611097038878),(954,76171514204269011489185972),(956,12215124031),(958,864771402066083904),(959,4464621029226963206169),(960,927821796849270862),(962,14315123807345938333762),(963,1058470171004715162),(964,138554573168844),(965,436896997308817433),(967,126455515504777),(969,508960090381475872),(971,1035943925054292115),(973,128657021845651),(974,1089992070465749194),(976,1135006073687965820),(978,972895730904776839),(980,896278453555552273),(984,1121523315305160857),(986,1089977221353717857),(987,1117024663345430617),(988,873798945037435014),(990,8486466157489234174016),(1025,1121530463204548777),(1032,7896071255842554904639),(1069,564558693105793982683552129088),(1089,133605160050886),(1090,783705507583754289),(1091,508950193299922958),(1092,5111783787408652626005326196048072),(1093,508960089509019718),(1094,1026942225639678146),(1095,869295894494912657),(1096,2287612463763440263185),(1097,4722659247634904252433),(1098,4353895526037841174575),(1099,1117019159009239136),(1100,133605830647955),(1101,599233709070705814546150678666),(1102,1117012018828288152),(1103,8412692696941886718105),(1104,1053955572636999818),(1105,7600923311624432263215),(1106,4722803380417380745247),(1107,38689795628726339617955871),(1108,9298276039463032774791),(1109,8966153548354129412230),(1110,72541157532047450380173342),(1111,133605831188693),(1112,1121528812863496361),(1113,1026940026280878283),(1114,8412670175645416308881),(1115,61055882634895298021572658),(1116,139103523111051),(1117,436884901674221593),(1118,4169256928722756689952),(1119,508960090112598033),(1120,98967590600734),(1121,8412683683694915035271),(1122,136354878636151),(1123,129207180632271),(1124,136353804632183),(1125,136354878374007),(1126,12886081569),(1128,1094481374092542086),(1129,134156727804079),(1130,118211527385238),(1131,544997684231585830),(1132,131951798304880),(1133,1121523864993988761),(1134,1139547611231568050),(1135,576496489652813855),(1136,594267138096255234921281863712),(1137,106115288473724),(1138,76473745663681218024767700),(1139,963850593868234838),(1140,1085473625417785504),(1141,75263048690878600000471176),(1142,12885958686),(1143,4722803382616404000799),(1144,16913006721),(1145,1134987379708313724),(1146,80273610948704),(1147,2028448957264014187371642338213922),(1148,139102114128026),(1149,564559297937638673671957897362),(1150,105558351282222),(1151,1802435),(1152,16980418780),(1153,1117005969500332110),(1154,963875885588340800),(1155,117659958960158),(1156,819735405792378934),(1157,9150548936445525671993),(1158,1135024766056366199),(1159,1139536064882999490),(1160,1117010367546597430),(1161,1121530462063755417),(1162,9187573042176412975271),(1163,1116998272918749241),(1164,16376553667),(1165,1121496924475826326),(1166,11946811531),(1167,136347428249630),(1168,576529479565729884),(1169,136351656632350),(1170,1139547611231617208),(1171,8523422700980447428758),(1172,133606032556210),(1173,16309330098),(1174,118761685704851),(1175,15436898511),(1176,14430003350),(1177,16912924735),(1178,1117025761380720704),(1179,1116998272918937664),(1180,136351656632416),(1181,1089988770453708864),(1182,1139547611231699122),(1183,1089992070465708237),(1184,9298280537558256320614),(1185,1139547611231748312),(1186,9187528005075795230806),(1187,16913465473),(1188,16644964481),(1189,16644571265),(1190,120960373612683),(1191,1135007723424800798),(1192,1053908840372445271),(1193,12886327359),(1194,4722659247634971361311),(1195,133605831123122),(1196,783706608773414958),(1197,58034896350494179128246303),(1198,508942495175229454),(1199,9335106444226829901962),(1200,1089999759597133854),(1201,1053905541636317280),(1202,15705333967),(1203,1099011915446345906),(1204,7563885732483294199948),(1205,15369650290),(1206,216198623187427342),(1207,133056343752823),(1208,16711983288),(1209,101167351906451),(1210,101167351931027),(1211,5132048865247069985325532231336082),(1212,4464503913093844484121),(1213,8929188013056690634891),(1214,4722911482202070384665),(1215,6494024117452704669832),(1216,869290946692645017),(1217,1035929631336022183),(1218,4722929496602459250717),(1219,9298280542513306992820),(1220,544999333096251417),(1221,68727597850686),(1222,8412683687543608770754),(1223,6604483882421530288226),(1224,65289669010057027776749704),(1225,770149624295243790),(1226,8966171562752638926986),(1227,1035941169831927838),(1228,2170465435547780508135207559380998),(1229,9298280542513239957673),(1230,9150639008432972570679),(1231,6604465837232600956950),(1232,563012083009724445),(1233,35665710034614558912618518),(1234,1135028616293875868),(1235,1116998270905163831),(1236,4353949574183454040134),(1237,38690090871222504912248857),(1238,69520835551190734189486122),(1239,10470162465),(1240,626466576583175281590834577562),(1241,1089992620221554834),(1242,134156727894231),(1243,1035927976296177703),(1244,76473524235177996792119450),(1245,85771571437601),(1247,118209849516179),(1248,864757652734271518),(1249,1049465171377447046),(1250,1116999922856960055),(1251,14765629579),(1252,1035947225669755014),(1254,9335079437474352136386),(1255,14430060691),(1256,36876591452328371157786674),(1257,9150688575523980214422),(1258,463901001410535438),(1259,4353683833214512390169),(1260,36574359754197344811474969),(1261,5111783787408652626005325860470984),(1262,1139547611231699127),(1263,14765670547),(1264,1121530463137489065),(1265,1139547611231772898),(1266,139104060407989),(1267,76473708765686722736128212),(1268,14765605043),(1269,1089999762885664792),(1270,1103514963975757970),(1271,1597594),(1272,601702334265841999153923293240),(1273,1049405240543821894),(1274,9335174029561080512725),(1275,129206710821018),(1276,1053940181017772170),(1277,360331405596942367),(1278,133055269912715),(1279,4908922542286492431205042827755552),(1280,1058446529491320979),(1281,11946639403),(1283,972895730905194646),(1284,133605092835482),(1285,563012083009585200),(1286,113259361722383),(1287,133056612311163),(1288,118211594215559),(1289,8412710711340798935190),(1290,391843957598109727),(1291,936862535503896711),(1292,118211594494102),(1293,1103501219409182857),(1294,7084297404314104045593),(1295,968389382498336903),(1296,11946770579),(1297,1116998273120706712),(1298,14094540954),(1300,4169428084752130891790),(1301,936862535705477262),(1302,136903694032953),(1303,1053947873034772511),(1304,616567893005251421378190950552),(1305,9187577558973267247304),(1306,1121515067424448672),(1308,1053963273178300555),(1309,8486326530506415587462),(1310,7121235940555579719776),(1311,508960089508986894),(1312,4464503914743112024095),(1313,133602945056918),(1314,4722911480553876881456),(1315,529881862313000388621442007054),(1316,133602945089690),(1317,106115221528736),(1318,11677450286),(1319,1139547611231781084),(1320,1121530462131003561),(1321,1103503417626951836),(1322,7822338328240803946633),(1323,1121502422369714342),(1324,508960090112655377),(1325,133605160050838),(1326,139103993176218),(1327,133602072543379),(1328,133605831123098),(1329,67624327643168),(1330,4538335941879778246681),(1331,136905573990569),(1332,8154384215269987958920),(1333,553991138517336086),(1334,14497276099),(1335,16309108883),(1336,133605831098551),(1337,1026919682631073959),(1338,563017031550246974),(1339,1053963273178300620),(1340,833234654902861856),(1341,8929278091650200658094),(1342,544971293200941088),(1344,1058470720626376858),(1345,819754099772031039),(1346,14765605021),(1348,4722659250933506236445),(1349,544988885588361241),(1350,563003285104230429),(1351,4353868498392762802201),(1352,1135041812513890484),(1353,508966138500882511),(1354,1121529364297031849),(1355,436892599530545169),(1356,990907380434223279),(1357,14765711507),(1358,1094503914349478027),(1359,118209782268051),(1360,12953387038),(1361,9297969755651815989363),(1362,6752197464743073595478),(1363,1135043461848162479),(1364,4722929486155286315037),(1365,100616656593031),(1366,139100301885470),(1368,4464634545523806445655),(1370,579403091104717922656510926880),(1371,4722875425364820361247),(1372,553978492052824093),(1373,118761685926023),(1374,62870636635062723996123271),(1375,69521389057112788866498754),(1376,14765670579),(1377,109413756493959),(1378,4722875449007676186672),(1379,73148646126795141430788234),(1380,139104530219221),(1381,136905506832565),(1382,139102315061402),(1383,623996742240588306150480822446),(1384,8486331036855090659496),(1385,5111736734803580300624202008551455),(1386,9187564044322335940742),(1388,517972787999858758),(1389,5132066196407620016681475903127746),(1390,76473745632148872733720770),(1391,1089999768120156262),(1392,1121529913046130869),(1393,1121530463808970968),(1394,1121502422369616022),(1395,76473745663678469782438082),(1396,1139547611231649965),(1397,569517707961641409315949715604),(1398,1026931779137937562),(1399,12416393279),(1400,68727597850716),(1401,4464621008332886638617),(1402,1080992019110232231),(1403,133055269953675),(1404,623997044361407791257462669479),(1405,563003285641371677),(1406,1089999765570019392),(1407,129207381934285),(1408,8634067137725399154892),(1409,4722659250934043090969),(1410,544999334170386520),(1411,73148646153821141134328012),(1412,508950193568473105),(1413,4169256920475211390990),(1414,4722803382616336891921),(1415,14094516363),(1416,4169428084752130891850),(1417,9298240005717405433942),(1418,396364601467789343),(1419,918831641232777354),(1420,1116992773347090489),(1421,1040450275608510671),(1422,864790096045736000),(1423,544971293200744473),(1424,4722659247085215547417),(1425,1121530462130938039),(1426,436897547735801887),(1427,4353683833214512390166),(1428,36574359938868021761269782),(1429,436899747295928352),(1430,4722875442959758254112),(1431,4612194984016132972623),(1432,576527828351696951),(1433,129204563075226),(1434,105563317608481),(1435,4722803379867624931353),(1436,1053937981860438159),(1437,1135024762164027481),(1438,1035933474257379361),(1439,515044717463179285298995609736),(1440,1121522214183026840),(1441,7084207325725359611937),(1442,1080980472493310064),(1443,36876591452328371157786706),(1444,107295856132375647535620130),(1445,914292853273387078),(1446,122105197422654854925770786),(1447,1040450275608289415),(1448,4464643538428000198681),(1449,12148097178),(1450,106114214731921),(1451,534854175943384603354314457224),(1452,819754099772031030),(1453,1117021362663121002),(1454,9298276039463033053394),(1455,69521204589672051770982594),(1456,129207381909651),(1457,869287647553724561),(1458,9150449851754151936057),(1459,75264524637600868633862318),(1460,8486322008206566809616),(1461,1090000867967975594),(1462,833231356367863840),(1463,133053122240658),(1464,1117019165250478158),(1465,139103993348301),(1466,9335151511563212128460),(1467,869294794916208694),(1468,70427603630808318149271692),(1469,14764630091),(1470,7637771781922016583734),(1471,9335169527061367455956),(1472,118211594018951),(1473,436899747295928349),(1474,133603012305062),(1475,14942785992609566883906),(1476,139104463184077),(1477,1035933479626268736),(1478,824258249557745814),(1479,1139544311555875029),(1480,128655746220065),(1481,4464621029226963197977),(1482,1040449725516685447),(1483,62871706699349633019265160),(1484,15772385419),(1485,8412584592956965920913),(1486,8966135533403448066102),(1488,73450877491609213990944902),(1489,38689795628726339617677337),(1490,4169401060405050613791),(1491,9335106441478050889866),(1492,1089971176791556242),(1494,1026942224498704541),(1495,1085473625417654417),(1496,136905506963637),(1497,508942495779250208),(1499,972895730502393991),(1500,1139544862318362829),(1501,138554908754132),(1502,1121530459916017753),(1503,9187505488733838868674),(1504,576527829425438775),(1505,9187505488733100589209),(1506,1121502421899804825),(1507,927803652893900830),(1509,66801121355898407332552840),(1510,1121523865061089449),(1511,810742502202245148),(1512,869296444452053046),(1513,1121523865061171353),(1514,1139547610493149365),(1515,1121523315305275561),(1516,65288746528717261354746001),(1517,1139547610493460696),(1518,824257146489102432),(1519,9298262528113656627335),(1521,6494042137350181625991),(1522,127006478549056),(1523,133605830877331),(1524,15771721821),(1525,9335079437474217869466),(1526,134156727763127),(1527,7933036814230610911367),(1528,824256600088977543),(1529,105564861186112),(1531,139104597278893),(1532,788223404620783751),(1533,833262149740863630),(1534,1080977169931051089),(1535,594269251760900024081905549337),(1536,1099011912761753775),(1538,73450730012249808406995078),(1539,968374537145409671),(1540,9187505475537685807239),(1541,1080925489730166817),(1542,6604465833934066016281),(1543,1121528812863414441),(1544,16175153379),(1545,1974499),(1546,963870387493060671),(1547,3800466176182080364561),(1548,7600878270131204579382),(1549,8486321992267675230262),(1550,435806883542358030672054009992),(1551,1117019164310954048),(1553,869295893890867230),(1554,4353868498392762753046),(1555,11946770571),(1556,15772155967),(1557,1121502421899878560),(1558,1080992561818869790),(1559,133605830877365),(1560,134156727500947),(1561,8892357580805304238225),(1562,7969961829223346929810),(1563,106115086909494),(1564,9187577558973266985127),(1565,788210208870621214),(1566,129207381500043),(1567,1053941280395296874),(1568,117112015798416),(1569,4464621031976145002543),(1570,14765670557),(1571,65289410570967669760229521),(1572,76171514087164425457295539),(1573,4169428061659701846030),(1574,131957033476281),(1575,76171477315281164491440278),(1576,1026919682631098536),(1577,563017031416160363),(1578,1121523865061171383),(1579,125906430140503),(1580,136349643120727),(1581,136353804386393),(1583,869295345141883040),(1584,101167351849095),(1585,11744886814),(1586,70428415467721786926940354),(1587,1053959970750283865),(1589,8486470648443270488198),(1590,508966138030858257),(1591,133606837731506),(1592,1035941176207663182),(1593,1044952773643403353),(1594,963875885588070463),(1595,14094123101),(1596,8855364996965891448886),(1597,918845935957803149),(1598,508963939007725616),(1599,7121262966551994310710),(1600,927841582420713487),(1601,119311374590104),(1602,68727060914268),(1603,136355885252801),(1604,355820107844632593),(1605,4353895520541424107599),(1606,544988887132012576),(1607,1134992876326101023),(1608,9298276039463032750258),(1609,100067303096374),(1610,100067302817846),(1611,136903225057464),(1612,9298276039463032791223),(1613,9298194954321929101383),(1614,927840490828922958),(1615,75264635363083714307678375),(1616,1053968768856678506),(1617,4169401060405050335257),(1618,963853893275631759),(1619,9298276032309361516649),(1620,968374535332282392),(1621,1099011915244781735),(1622,1121530463808970936),(1623,1080990366620901488),(1625,927820695659610193),(1626,576496490122567705),(1628,9150639029324163661929),(1629,9298028294199628144764),(1630,76170960576701390307983408),(1631,106113073422369),(1632,819740354534367366),(1633,1026926829993615528),(1634,9187568552321285021865),(1635,576496489585696785),(1636,783706608773414975),(1637,968375087236792473),(1638,1135039055748030576),(1639,76171477315285562605101225),(1640,8486430115490425069607),(1641,124806650757288),(1642,1026921332368310440),(1643,1135024762096869462),(1644,8412584586908913688710),(1645,1135041812513841332),(1646,1135039063197065312),(1647,1135040163111460976),(1648,8412539549813128274074),(1649,15705333935),(1650,15772303499),(1651,1117024664419229808),(1652,133603012305031),(1653,133605160050823),(1654,4612194978516896579613),(1655,8412544060559849742471),(1656,8928778133259636375584),(1657,216198623187427345),(1658,1139547611231748280),(1659,35667112144807742734065689),(1661,133056343490679),(1662,950324398467506246),(1663,549505682912321598),(1664,98967590600800),(1665,810742502202146832),(1666,1035926881885814886),(1667,3800277003555106447374),(1668,9150620988537844391975),(1669,70376932425790),(1670,1094500068206264470),(1671,355825057190371342),(1672,133605092892873),(1673,126456051982451),(1674,4722659247634904244241),(1675,4722875425365827190831),(1676,3800421135787424604191),(1677,458073481647690459713630494751),(1678,299617156619161784526542594073),(1679,797207507151093791),(1680,4722659250934043107357),(1681,4722659250934043107353),(1682,4464621008333423632416),(1683,680117768754618464),(1684,1121523315305357481),(1685,927794302950825999),(1686,355810761995763743),(1687,576529479699947582),(1688,869295893421105180),(1689,532543),(1690,516143),(1691,133055269232695),(1692,69521204589650608743833750),(1693,16711983320),(1694,9187406391946964574286),(1695,124806113878154),(1696,75264598406561664443842646),(1697,963849490866233359),(1698,122408351372412926619615298),(1699,123315045737123898500644930),(1700,828762947891437703),(1701,1121502421832769696),(1702,16309256339),(1703,64684652355607195743428694),(1704,117659489140822),(1705,127007955173462),(1706,64684652625860011387723862),(1707,1121529912375124149),(1708,6825826762268489277462),(1709,64684246671374755394920582),(1710,436884902143983645),(1711,4169256928722756698144),(1712,9187577559522083152025),(1713,4464643554372999766072),(1714,9187577545777181294761),(1715,127007955222614),(1716,1139547611231772903),(1717,1089998668676251814),(1718,1135043453794582643),(1719,1116998819050872928),(1720,9150621006130567921726),(1721,1135007169977966695),(1722,76473487377727443424665746),(1723,4722911454162846146592),(1724,9150404801458388541468),(1727,8412539549813128274059),(1728,1026921331764297885),(1729,9298023803246062305434),(1730,873790147333865606),(1731,4464643554371925901368),(1732,67128610183175174184745304556914884640),(1733,133056611459195),(1734,3800470679781707800623),(1735,8412683683695116361863),(1736,391843957598208031),(1737,42041886280970014250817021570335572137),(1738,950327147246575638),(1739,1134992328047509628),(1740,4353679326865904680982),(1741,128651250065504),(1742,1135007169910759478),(1743,1135041811104325811),(1744,16913399937),(1745,126456051982423),(1746,553978491985723417),(1747,9187577548526832779416),(1748,72542264228618128427761696),(1749,72543150055144583219036192),(1750,1121528813870317752),(1751,75263602025642968384438417),(1752,16979918944),(1753,614090802635468669987398058016),(1754,576496490189815855),(1755,1089999766509543502),(1756,4169450602749730758703),(1757,8855401009271242760281),(1758,7158165463545855164550),(1759,8412544060560386654376),(1760,65289927079803932852248712),(1761,9150404786065225547806),(1762,117660630130774),(1763,1080977166776803358),(1764,136904768684089),(1765,4722911475606074622008),(1766,576527280676577368),(1767,1094501715393568937),(1768,436884901741330463),(1769,131954281291873),(1770,9187514482736806346920),(1771,126456051982432),(1772,113260100632654),(1774,136353267327054),(1775,1121502421430042769),(1776,69520835551190734189494319),(1777,833236304170303536),(1778,2596443082875446996613553537155103),(1779,3800385093794521276447),(1780,9187564034427402395801),(1781,614087779435331775747003375647),(1782,1117025762320244814),(1783,62870046285209169762017416),(1784,55616823422429918951276689),(1785,69517699032671230961770526),(1786,133056611442718),(1787,66800826302568819349110920),(1788,6752197464743073595422),(1789,8634098644228005576842),(1790,1121529912375025817),(1791,1135039063197180016),(1792,126456924520550),(1793,11275575326),(1794,9298240005716868702286),(1795,9150512902143969075257),(1796,126458199982199),(1797,1080990368768385136),(1798,1121530463137374361),(1799,576496489652936736),(1800,136354877857822),(1801,1080962878159519856),(1802,9335174031211085889705),(1803,1089999767046414422),(1804,138554707361915),(1805,36573806509518714615291935),(1806,138552290582606),(1807,128655813476458),(1808,4612194984015663063088),(1809,133605830860978),(1811,138548935098401),(1812,1135043457754038391),(1813,138554169581598),(1814,1080992568866095151),(1815,833228057832972320),(1816,1053968764628787306),(1817,702614320642777113),(1818,4169428079254035374094),(1819,563016481593106461),(1820,864774697848676383),(1821,873794546454118534),(1822,1117024661198004336),(1823,1035927980054863896),(1824,8855473083357954695207),(1825,85772108308513),(1826,1117024656970113136),(1827,8855473044873370263623),(1828,1080949679992610849),(1829,1135033558257033331),(1830,626472924476808980763803721880),(1831,1139547609419407541),(1832,9298275989428407902297),(1833,38690238445174544228802591),(1834,9298086840441269624910),(1835,100059920646177),(1836,9298122867041077305433),(1837,4868288397835182769109429019312264),(1838,9150548929847785488503),(1839,1121502421430018193),(1840,869295894964707473),(1841,68915892971992665942253740),(1842,1117025764601946224),(1843,35667112104275346087731225),(1844,76473745663674068514472104),(1846,136355683680375),(1847,1117024663345487984),(1849,62126769430560),(1850,626472924439983059257326633074),(1851,6789212565475876470904),(1853,76473745663681218024734920),(1854,69521167673662056447795350),(1855,4353827965996116664345),(1856,4353895502396998934550),(1857,136355684073591),(1858,927847638191374414),(1859,1094475325906215047),(1860,4722915986900672438303),(1861,1117012018358452376),(1862,16173744174),(1863,563016481593237611),(1865,4353895519991332724758),(1867,72846414577303797266989072),(1868,130306893521050),(1869,8929187986667874672779),(1870,138554707419259),(1871,1026926830194942120),(1872,9187564043225643098295),(1873,73148867037304135663345696),(1875,1080990362393010288),(1876,1090003066655006832),(1877,1089997567486255182),(1878,9298253493974353764530),(1879,8486466144289054720050),(1880,111605799575566),(1881,75264561580627512442413208),(1883,133056678477902),(1884,1135035758622498832),(1886,3800421136337515831313),(1887,9297735538780821782590),(1888,3800421136337515962385),(1890,1134992876326101017),(1891,136352395231352),(1892,133053860348018),(1897,995365892903272480),(1898,66496823744058005491163275),(1899,4722875425363813720081),(1901,15502655534),(1902,123314123386405014953541657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577227 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12bc030814100e1 0x10141f483ad0266 0x85c11f86f700ee 0x16bc3f081910eb2) (w 0x254c0f785a30fde 0x19dc33988b680e3 0x1642d687eb09da 0x1fb40f78071043a)) (q (w 0x9644df877d1852 0x3cc5c287f10552 0x20444a981a7055e 0x16428d40718d4e) (w 0x95c2d1821d0fde 0xbf445c82a50fea 0x1a9c3f481331b02 0x2fcc4a981ef00e2))) (q (q (w 0x327c10e414192a6 0x39f43f98e9b0b46 0x175420f85eb0bda 0x16a43f684ed0bb2) (w 0x22e467087f504ae 0xf9433b86730266 0x96427487eb001e 0x7bc3f881410556)) (q (w 0x1c43f486a712a6 0x85e1378c268283 0x1a9c4a981ef0282 0x29c450086e68283) (w 0x1df40d987150176 0x1df2202cce9170a 0x1a9a274c9bf01e6 0x25cc3be451b855e)))) (q (q (q (w 0x254c0a0851b0362 0x2804450451b8d4e 0x8e44ad48118262 0x1fa466a889b043a) (w 0x9c2d487e30eb2 0xf94408877d0362 0x6c415489530d4e 0x101427488110efa)) (q (w 0x254c1f281410a36 0x34d447e80710d4e 0x50602687f280e3 0xaac0d8826d0301) (w 0x8644a94405855e 0xac40d881811442 0x13a635389530fbe 0x1f8437b86a512a5))) (q (q (w 0x3640398093011a 0x614038829f12a6 0x16b4353826d0fbe 0x216a049c95309d2) (w 0xbd45fd451b8fd2 0x1c4577826305e6 0xbce35384e912a6 0x8e437b87a90095)) (q (w 0xb7c35c87ef0016 0x1d6417985a311fa 0x9b43ef81851a6a 0x1c42748263053e) (w 0x1f8c3f489530d4e 0x22fc3f7404b8126 0x1c644a985a30fca 0xbce23b807115de))))) (q (q (q (q (w 0x12c015808d0dee 0x9b40c280930fc6 0x1a9c4a987df09d2 0x16b402687e48097) (w 0x254c00386a70cda 0x1372046c7f30096 0x3a6c25786c505e6 0x16400785a30b5a)) (q (w 0xb7c45c80890dee 0x254c0f78a49011a 0x1543f486a700e2 0x95c10e408d8096) (w 0x146c45c82fd053e 0x2fec35387e90266 0x12c0f78287011a 0x362025c07112a6))) (q (q (w 0xa8c577845b194a 0x16b403886a70096 0x24743be408d92a6 0xa841518a9f01e6) (w 0x254c03886a70096 0x181c408808c8127 0x12c2d780930fc6 0x254c353807115de)) (q (w 0x1c609d84ae8097 0x134a046c627063e 0x17ac36440938902 0x95e16f82aa81b3) (w 0x29a14fc7550ee1 0xf9c2554025804a 0x2c743478d0085e7 0x211434687e487cf)))) (q (q (q (w 0x13a62d084dd9ba6 0x66c0ca819907cd 0x200434787de8a37 0x1a9618683e68c4f) (w 0x150c35cc8f10612 0x210434787ea8d93 0xbbc1738c508f53 0x210c34787ec85cf)) (q (w 0x1f2c34787c08fbf 0x2fdc14383e69023 0x1fc242dca670c7e 0x206a45bc8470d1e) (w 0x22fe27487e10d1e 0x233e41e868f0fcd 0x256e0fa805f13f9 0x25ce2fc865d160d))) (q (q (w 0x13742ce8663160d 0x17824dec8f109d2 0x19a44b989bd19fa 0x252c23b84e911e2) (w 0x37141b68c130b3a 0x22fc26e859f0f52 0x252c40186b892e7 0x17e43308b068d73)) (q (w 0x252c27488f10d72 0x25cc2e384dd0b3a 0xd641ad83a50926 0x2662401c4dd1296) (w 0x7044b9c20f0036 0x4c41f383610efa 0x243c4e389f903fe 0x189c28d84e90fba)))))) (q (q (q (q (q (w 0x29342ce87df119e 0x23c426e866d0b46 0x28344b949bd843e 0x4c40e0824f0316) (w 0x243c4e389f91b62 0x96c4de868f0ffe 0x189c28d84e904be 0x23c42ce87df119e)) (q (w 0x13742d18a4d043e 0xb6440885d50cda 0x13b42d186690cce 0x16743ef859f0f52) (w 0x13b42e3898f09ba 0x18dc1b288b70b1e 0x181430185f90c66 0x23c433486670bd6))) (q (q (w 0x1ea4313851b1296 0x13742ce87df0b3e 0x171435c425b9006 0x1b242e346b989ba) (w 0x2c02364c4dd1296 0x1b242c78365089e 0x23c4401825b0d72 0x1674313851b09d2)) (q (w 0x167453b425b89ba 0x13a46198417088e 0x189c12d888d09ba 0x17ac5a3444f8a36) (w 0x12ac33287df083e 0x45c33486670b3a 0x39ec45b841d07b6 0x23c426e84e91882)))) (q (q (q (w 0x167c3d481179296 0x189c44684dd089e 0x96e12d839f0a36 0x36e38c80db0f81) (w 0x289220ecb1916c9 0x145c373444f85ee 0x1b2653687fc8d73 0x200e5718c650c75)) (q (w 0x16162c7858514ed 0x171a467cb470fbd 0x167c0ff87a9022e 0x23c41ac84c70b26) (w 0x164e2ce880a822f 0x1a3e37f868f0ded 0x19b447680871d19 0x8c42e3497389ba))) (q (q (w 0xd942a08bda8463 0x189c28d84c70986 0x23c412d84dd1296 0x3af41fe8dc48a37) (w 0x167c3ef87a909da 0x23b433486670b3a 0xe5c4788943116e 0x1064347863b0bd6)) (q (w 0x252c26e854107f2 0x167458343fd84b6 0x13a41ac835b11ca 0x96c4a5851b11e2) (w 0x45c1b2462789ba 0x18ec1f386030b22 0x146c48088ff17aa 0x96c4a58c0f11e2))))) (q (q (q (q (w 0x2dec1f6411789ba 0x1f7a1f6c0e508ca 0x15c445b859d1352 0x189c08b852b0b7a) (w 0x1ea41b683ed1022 0x1374334845b0b3e 0x146c48089731296 0x1a92313c8ed11e2)) (q (w 0x109c1b2858f13ca 0x13a408b853b18ca 0x303c28d890111fe 0x23c44a584dd04b6) (w 0x7fc1fe85c6822f 0x15045ea83e70b22 0x137412d8c0f022e 0x189c6e288f11296))) (q (q (w 0x13b42ce87de822f 0x23c21fec59f0f52 0x137229dc25b10b6 0x277c61a43fd87fa) (w 0xf9c2e982ef083e 0x19a4333830d07fa 0x18142f5825b022e 0x371429d85f9116e)) (q (w 0x252c478851b0c4e 0x167420f88ce822f 0x190c6d68c650f52 0x137427486690cce) (w 0x22dc2f5825b11fe 0x189c6e2853b0bf2 0x45c4a588f10a36 0x4840168d5a822f)))) (q (q (q (w 0xfc46d81df0246 0x150c607824f05de 0x45e08b88be84b7 0x1b8c1f3c64b1a15) (w 0xff635381170d9a 0x12a26ec61d1a15 0x45c68544e99a66 0x211c32588428a37)) (q (w 0x174e1868c9c8a77 0x189e2d08c0f1c9e 0x1f843e383211a15 0x16842cf862718e2) (w 0xc3469e4321822e 0x189c49285f91462 0x16743738db70b42 0xc862cf85a10642))) (q (q (w 0x250c5d881db0ba5 0x76e3738db7124a 0xacc2d48d170f55 0x32742a386430ce6) (w 0xc8441287e1022e 0x207c3fc8add0612 0x174e18681db16e6 0x3272313c1511641)) (q (w 0x162c32f830914ce 0x345a0edc1db0ba6 0xacc33987e1022e 0x162c35a87aa8b17) (w 0x20940ed84f7124a 0xc2464e41db8642 0x14fc29e890f17ee 0x1fe46db89430bf2))))))) (q (q (q (q (q (q (w 0x76e0ed85a5103e 0xcd22c5ce070fc1 0x52c39e45d38c52 0x342a314c30b0662) (w 0x1a9608b868f89d2 0xba438f815d1059 0x5643b046a78e7e 0xc0c35347a9905a)) (q (w 0xbfc356824b067e 0x1f8a353c1450602 0x1cfa353c6a70f52 0x5a43f1815f0606) (w 0x5a6353882d0dfa 0x2b2353cbb30fc5 0xeaa3d4c06d082e 0x362446f47df805e))) (q (q (w 0x20cc31087d29023 0x15dc186883a90b7 0x22fe3348de4916f 0x12d42ba8a4f1075) (w 0x10043c98db91416 0x20d42d5885b1032 0x38240b4859f0b4a 0x20b43e48d371192)) (q (w 0x239620684e4919f 0x22dc41d83090d59 0x25142db88b78aee 0x3b6a2dbc52b0a7e) (w 0x233e7048677119e 0x20b22fec2e50bf9 0x16ac2bb8819158a 0x33d4486859f106a)))) (q (q (q (w 0x233c3f1866905d6 0x382446487c91a6e 0x20b445b8ac4919f 0x2064334859f106a) (w 0x22de4678e090b56 0x233e17f83010d59 0x382433485b7116d 0x354c3e4861f1192)) (q (w 0x2cb441645b79c12 0x30ac0b88c73116f 0x20643f186fd05d6 0x20d42d5822b045a) (w 0x19a40b48a4d0b3e 0x14fc2db821f0cee 0x38242d68e091192 0x23b62d68e088dfb))) (q (q (w 0x16dc11588cf0fc5 0x19dc4768a4d0dfa 0x342a2dbce091ace 0x1bf641d86778c92) (w 0xbfc184811718ea 0x16dc5d884f31066 0x1ab418686fc91db 0x64418081171066)) (q (w 0x23c63248c528dfb 0xc1431e883b0bd6 0x4e43f1490185d6 0x1ab429f8901022e) (w 0x1eb42d288330dfa 0x16dc0b485ad182a 0x2f0c6d346fd91da 0x16dc68548ed924a))))) (q (q (q (q (w 0x1bf441c86851203 0x20ec49988330c92 0x16e42ab843a928b 0x25124a5c22d1a16) (w 0x2ecc3d64945860a 0x242c3f181690b5a 0x1bf62d286fd128a 0x189a0dfc029037d)) (q (w 0xc1441d46278456 0x25ce12588ce928b 0x169c4c7ce171a15 0x1a2c09c49a98b92) (w 0x26f63d681690fc6 0x20cc37386491a81 0xcfa4e5c8370b4e 0x97c4e5497392e6))) (q (q (w 0x374685829d04b2 0x26a4130829c81bb 0x20e406e807b0d5e 0x1fec3c182c3056e) (w 0x21c40c81a30a16 0xa6c4b981710e3e 0x26f44b981710102 0x16dc34587611a86)) (q (w 0x1eb43e481a3182a 0x8ac4ea407b905a 0x3763d687c90fc6 0x20e465189cb1031) (w 0xb0c12c84bf0c8e 0xc1414d829d1076 0x1cfc38f80811a16 0x5bc0b8868b0ec2)))) (q (q (q (w 0x16dc06e8973105a 0x1f240d1850b182a 0x1ec523807b0f5a 0x1eb460a87c90346) (w 0x1a2c2d2898e80f7 0x20c437e8c150b6e 0x2eca03dc82d00f6 0x231c31f40dd82d2)) (q (w 0xd7c1ad860315b6 0x31413a425f8986 0xacc06e87ac84c3 0xc143f140dd80f6) (w 0xb8c6aa40dd81ba 0x1f24040829a8d5f 0x1abc1598c150b6e 0x20da357c07b0602))) (q (q (w 0x68c41886fd1316 0x233c61588390d5e 0x30543e483390676 0x37441d807b0f5a) (w 0x1eb403d82b30d4e 0x11dc45b407b82d2 0x16a403d40dd82d2 0x1ec06e83b48673)) (q (w 0x20ec6a7882c80f7 0x37619c8833060a 0x1cfc41d84bf1625 0x31d408b89008677) (w 0x1ec49243b581ba 0x37408b82b31216 0x192470b883b0662 0x31d408b8169076a)))))) (q (q (q (q (q (w 0x1ee2a880dd0fc6 0x20ca06ec2f71d31 0x354403dc07b0672 0x32b45488dac8673) (w 0x1a9e15e8a7c876b 0x20d42db859d131d 0xce619c8c1500f6 0x2514357c6811059)) (q (w 0x242a19cc339022e 0x1ec41a82b31c2a 0x1ab419883050672 0x20d40b48c130aa6) (w 0x31d408b833900f6 0xce618683050fc6 0x168c4198c150ced 0x20ec35785b70b3a))) (q (q (w 0x1ee03d88350672 0xce61358c131c45 0x16de23c847d0d7d 0x9d6219843104e9) (w 0x1f6c33bc6811551 0x1afe09986ce8d5f 0x1bf6184830d1c25 0xa1c155471f834e)) (q (w 0x69c42b8cd51c26 0x52c53c82aa8e7f 0x21ec17b876d09d2 0x1d2418087ef0e3e) (w 0x342a3c1c73f0616 0x13a466f87ad9d52 0x7f408b87831492 0x1c7c0d9873f0602)))) (q (q (q (w 0x45c16d870e8e3f 0x1cfe38f82ae8e1f 0x55410e80890e0d 0x45c1978331043e) (w 0xb6c04a47838fde 0x1e0e15987830f93 0x1c3e08b83050e1d 0x1c7c38787830ed9)) (q (w 0x13a23fdc73f03de 0x1cfc3fd866d0f92 0xb5c1808e128e7f 0x203c20284e9050e) (w 0x252404a473f8e7e 0x20c638f8ae50ff7 0x192c3d6c5ad0f59 0x1cfc521887710de))) (q (q (w 0x16a438f8831022e 0xb4c16e8e128e3f 0x20c616b86a48e7f 0x20d241bc05505f9) (w 0x17a41fa841f16a2 0x339c418864b10ee 0x21bc43c85ad0d6a 0x1c7c150876d0b52)) (q (w 0xa1c39f8e130e52 0xb5416f8e128e7f 0x13a4691473f8e7e 0x1fbc08b82b30eda) (w 0x20c6170872905b6 0x13a407587830d9d 0x1db438783011446 0x1cfc0f486db1062))))) (q (q (q (q (w 0xaa4151c71f0546 0x1c3c0d886be8e1f 0x1afe38f86db05fa 0x21bc3258e650d49) (w 0x9bc3fd88770b52 0x1b9c53846bf8d7e 0x7c45c281b30e2a 0x3cc563470f83de)) (q (w 0xaa4136827905f6 0x7bc38785af0432 0x1c7c40786bf03e2 0x1b6c36742198546) (w 0xa8c38f8ce90e1e 0x1afc1f388768d7f 0x3cc367473f90de 0x13a439f478381e2))) (q (q (w 0x20d430c85a9022e 0x1afc43b871f0f06 0x327c1478e128d7f 0x9e415481a70e7f) (w 0x864180871f101e 0xbd410e47fb8546 0xaa4131883191f6 0x1fec004802d004e)) (q (w 0xa8c38f8857101e 0x192c4e8402d8d7e 0x219c75485a910de 0x17ac154825910ee) (w 0x5ca35fc2a3170a 0x1a941818c2b021a 0x75c325821d0112 0x16a431f863d10de)))) (q (q (q (w 0x1c7c2d68ea90d7e 0x2e1443b802d03de 0x1eb235fc2a30432 0x337c180811709d2) (w 0x215c35f88b919aa 0xa8c1548b85005a 0xb40f788368d7f 0x1eb635f871f054a)) (q (w 0x1eb438f81010059 0xc1c5448748805b 0xb410f81ff1c26 0x45c35f81a70eda) (w 0x1cfa016c4e90fde 0x1afc0d3802d0602 0x1d62016c2a30432 0x8662748117066a))) (q (q (w 0x1f5c3f88d2510f9 0x1afe71c87e48547 0x342a38fc43119f5 0x1bc4256473f9272) (w 0x1fee6c887628f5b 0x241bc4831cfd 0x1d462548b78c2e 0x233e23f84e2918f)) (q (w 0xd9452a839f014d 0x242e07284649203 0x268a4a2c3290475 0xf445cb497381ae) (w 0x4c43cd83c6931f 0x11fc26949a3801e 0x26f62658a849353 0x16e24e5c16b188d)))))))) (q (q (q (q (q (q (q (w 0x2e408f49d18456 0xbbc46d8439017e 0xd6c1ac80451786 0x3b408f40b98a8e) (w 0x28161ac8d8e9403 0x155633380870aa9 0x1a62513c0eb1549 0xaec4eb40af815e)) (q (w 0x28de33381389463 0x25ce337867312e5 0x134a523c6671125 0xeec5b54a5588ee) (w 0x12ca103c20700de 0x3b5a4d2c4af134a 0x222253cc68d02aa 0x25ec25784b308ce))) (q (q (w 0x29e43fa87750a8e 0x1dcc04480590e1a 0x205c05e802704f2 0x87417b826f10f6) (w 0x168c137898703ae 0x25c407c81a7055e 0x1fac76b87028eeb 0x2f1a444cd0b116e)) (q (w 0x362c4668889185a 0x23d2444c4e90cfe 0x1e043be86b3114e 0x9c33f88890112) (w 0x2cbc47a488988ee 0x5cc04487810dc6 0x222462f8303021a 0xb42d4853f0a56)))) (q (q (q (w 0x74c15780270a86 0x31dc32c4089930e 0x210232cc02d0cfe 0xcac1c58d0b116e) (w 0x368433fc3ef0626 0x222432c87749113 0x166c02c8b6b1c32 0xbdc1ab835f04f2)) (q (w 0xc144ed8cdb05ea 0x6446628bd70a8e 0x25c4013826304de 0x2c8c2f58c550542) (w 0xa844b882631986 0xa844b88e9e8cb3 0x229e182899a9113 0x19fc1c58bdd1095))) (q (q (w 0xc1433fcda10626 0x9bc44488a7198a 0x1dd42d7808892f7 0x229c4bd830505ea) (w 0x9bc32c88890322 0x226150826304da 0x196636088b71a15 0x261c105854715d9)) (q (w 0x15402c82a104c6 0x6540c8826f0112 0xd6c1d28c488eeb 0x98c13789870a9a) (w 0x16b42d182a10a9b 0x192c34747758eea 0x142c32c468f822e 0x16ac2d6809a8cb3))))) (q (q (q (q (w 0x13a408b86591c02 0x9b40c2826f0112 0x169c2d4809a8cb3 0x1b3432c864b0dc6) (w 0x205a32cc26d04de 0x23d41c58681060a 0x45c6648d0a9113 0x9b40c289591112)) (q (w 0x229e17d89ee9113 0xc04731497b830a 0x1b8c4bd821d0d1e 0xa9413188890b52) (w 0x9b4372826f0d9a 0x16fc3c946598cb2 0x256436787810716 0x16a42ce85a711ea))) (q (q (w 0x23fc25986e3096a 0xd3436686670c96 0x2e8c47a45bf8696 0x1c4c23b86cf0f02) (w 0x2a94364859f0b56 0x19a445b86191c02 0x1b3435985bf0cb2 0x16fe136818504de)) (q (w 0x1daa32cccc51ba9 0x45c4b7876f07ce 0x2e6c19f468f89d2 0x1d8c0a886be8dcb) (w 0x1b94444cb350e42 0x20ea372c145029e 0x212c3b98e5915a6 0x258c420495987ca)))) (q (q (q (w 0x25ee6cf8da692c7 0x206c42586191ca5 0x276e3b18847105a 0x342c00086190675) (w 0x16945638e19025e 0x111c31f433b8b56 0x16ea53fccdb0872 0x81c051829117fa)) (q (w 0x342c70c8cdf0b4e 0x15340c881d702ea 0x36841c5833b12de 0x14ac69a802118c2) (w 0x12b417d8c45130e 0x9bc136826314fe 0x16fc07580f312f6 0x386428d42078542))) (q (q (w 0x167c2ce8eb312de 0x34d4079826f040e 0x36da103c5bf01d6 0x2b7c70b89eb19ee) (w 0x25bc08b868f1a16 0x16842cf859d1d66 0x299425a8ac08677 0x10e46858e1713d6)) (q (w 0x34d410485b104be 0x97e08b896f12e2 0x12bc4f685670cc9 0x19846d3451b895a) (w 0x2b1a28dc2f70a36 0xc1412f85ab05ee 0x1b94103833b0a36 0x34136826f12e2)))))) (q (q (q (q (q (w 0x34d407980eb0542 0x19e423042078b7e 0x8ac505425f89c6 0x1cbc323872a8677) (w 0x1b9630c80008cf3 0x3afa20ac4151415 0x9bc42386191a6a 0x16fc08b80f3105a)) (q (w 0xf9c421497b840e 0x9b408b897b0a36 0x18640758d350542 0x81c416826f108e) (w 0x34ba1f3c5bf01e6 0x3acc182884b1b42 0x211c416861907ce 0x3ac1378d35040e))) (q (q (w 0x872103c5bf01e6 0x16a447d85af1136 0xf9e131826d04de 0xf9c28dc3050625) (w 0xa941378eb312e2 0x3ac1508c61001a 0xf9e10385bf01e6 0x36dc1b68a8f0a75)) (q (w 0x342c56f8e1713d6 0x16bc2d6896f0d1e 0x45c07980eb04de 0xf9c2748a4d0b52) (w 0x342a103c5bf040e 0xf5c63d43e78dca 0xc5e1e883168a77 0x16fe3b6822b0eb1)))) (q (q (q (w 0x2efc1b58b870311 0x17c420f81a108da 0x1a3c3af8387087e 0x17542ec850f0a22) (w 0x29342ce89610b42 0x22dc0fb83010b46 0x15042a1876901f2 0xed44a787730a56)) (q (w 0x1c1318259130e 0xa844b882070026 0x8ec3b2875b0ea2 0x22e20c4c26f0ede) (w 0x6243aa836b8322 0x6261508971040e 0x1c0a1b5c97106d5 0xfe420185c7049e))) (q (q (w 0x163c2d08eab164a 0x25bc3f58bbf1082 0x11dc2a18305116e 0xccc57e443f981e) (w 0x23322eac1171a16 0x87c12785d5060a 0x171a2ecc30509d2 0x286c023858f082e)) (q (w 0x11e0ef83a70222 0x18f4023843f0bb1 0xdac07c8543181e 0x1c152826304de) (w 0xa844b882070026 0x11e2ce859f0312 0x4465df8bc301ed 0x3aac3818b0d1081))))) (q (q (q (q (w 0x2de463b8d0b116e 0x1c07b817508ce 0x6261d784e9022e 0x29fc4ed8c7709c5) (w 0xc2c1d7818901de 0x167470c811705ee 0xed432c84e9149a 0x150c07c806908ee)) (q (w 0x4442e285c30b42 0x1c4b885a30026 0x11c4c3826d040e 0x1a613182a104de) (w 0x21b442089850e89 0x45c35288b70002 0x17ac2ce8e190cb2 0x7ac0348d7f0c7e))) (q (q (w 0xed44c3854301f2 0x168c1378263008e 0x11e10382a112e2 0x342c034c3230095) (w 0x36ec4224189822e 0x19842338a5083d7 0x12bc58788b9121e 0x4cc00980590eea)) (q (w 0x1c6c4e3436b840e 0x75c321863d0222 0xdac08081ff01f2 0x1c131826d04de) (w 0xa844b882070026 0x9b4103800701ee 0x254c02383128203 0x29344a98305149a)))) (q (q (q (w 0x20c428d41018202 0xa94131826d0112 0x25c402382070026 0x75c2a6436b8542) (w 0x261c3ba85ad043a 0xa94150826304de 0xed610381ef008e 0x18f408889ed089d)) (q (w 0x9b413781d70c86 0x4040778013000e 0x81c15089711172 0xdac2748a4d076a) (w 0xed474d821c876b 0xa94136826f05ee 0x81c0f7810101de 0x4061b584e9149a))) (q (q (w 0x1fd21b5c467161d 0x20921dac87b0456 0xdac4fe44179146 0x1c6c31f811107a6) (w 0xdae4b88013000e 0x2f5c31f88b919b5 0x2e6425685b10222 0x25c40098007138e)) (q (w 0xefe1df8b6a887f 0x45c59681390fc9 0xdac131843e889f 0x11c080820905ee) (w 0x9bc13682a1040e 0x23340958ed48203 0x1da21b5c145075e 0x108441f443f810e))))))) (q (q (q (q (q (q (w 0x7740eb80a28843 0x23340958ce100ca 0x4ae2828145075e 0x146e5fe8cb31089) (w 0x261c466808b0255 0x81c150826304de 0xeba095c2f50202 0x4ae09585c3861e)) (q (w 0x4ac0cec3050339 0x266c33f412b828a 0x11c31283011cee 0x4c4b880891062) (w 0x9bc13682a5040e 0x22618282630542 0xa9600381330a4d 0xfda234c4690711))) (q (q (w 0xee4234806107ba 0x4c003811106b2 0x1da466387028773 0xa92234c1170fd6) (w 0x16ac1dc863f0e36 0x40417a82f712e2 0x9bc13682a1040e 0x11a445b85d48543)) (q (w 0x293414885a70b56 0x9bc150808b0122 0x4ac0808047040e 0x261a023c08909d2) (w 0xa12044c2df0a86 0xb7c04482af0e6a 0x11c131826f01f2 0xc4c1238a4c8113)))) (q (q (q (w 0x4ae1338b8c8123 0x36fa103c45d07d5 0xa8631282db0bde 0xee637f888519e5) (w 0x1dca1f5c3051c39 0xb7c6e7445d8d02 0x73c1438c5088d3 0x17162cf87d48a4f)) (q (w 0xe361c683910b69 0x32722eac5c915ed 0x1eac0d3830105fe 0x176611d84e90656) (w 0x13a4123832b0625 0x13a418285af0476 0x295c04a42478bb2 0x2522ecc4e90cda))) (q (q (w 0x1966274866d008e 0x91e32c82470bb1 0xca41238c950f45 0x1e8a123c23b0656) (w 0x1f1c194832b0b5e 0x33522ecc23b0652 0xabc1558301034e 0x16bc40f87c90cb3)) (q (w 0x19b427485d9048e 0x91c1828090848f 0x24611d84e90656 0x97a123c5eb18a5) (w 0x25b43b145d98c3a 0x2bd233fc845110a 0x355c2fe8a57074a 0x251c04a426784ce))))) (q (q (q (q (w 0xaa41238c388bfb 0x25c42d583010112 0x192442285fd05b6 0xe2c42585a71086) (w 0xe2c40d8da1149a 0xc146d08091149a 0x69c0d88cd8848f 0xc04044868f8552)) (q (w 0x17f416d8971048e 0x11c3474247860a 0xb6c4b883010cb2 0x1a3e02382ae8cb3) (w 0x1762372c2db14ae 0x376440c881b07d6 0x167c538882108ce 0x6740a285a11826))) (q (q (w 0x22415580d519de 0x245423b8971060a 0xb6c12383010dca 0xfac6628cd887d7) (w 0x25c4372830119de 0x20aa1f5c24705b6 0x16846ee45d98b42 0x91e12383eb012a)) (q (w 0x19241858e550d05 0x1674411830d1056 0x91c2d087e11036 0x9bc60985e30bd6) (w 0x303c233825687d7 0x208430e8b711032 0x376412f88188d07 0x303c06a846718e6)))) (q (q (q (w 0x20a467482ab0a86 0x2441988a8b0566 0xfac64e8683022e 0x167c6098a710672) (w 0x1f840b380ff04de 0x97e2d0881b048e 0x17c37d808d0145 0x29246638b3900a2)) (q (w 0x36f40e881330ebe 0xb745558b8505b2 0xfac64e825f0e3a 0xce40d287f90fc2) (w 0x167c2d08c13149a 0x45c048859d0b46 0x290a0d2c26f048e 0x3a1a0e8c031005e))) (q (q (w 0x7f436d425f8052 0xfae50587ec8673 0x149c341ccd31251 0x73c1378a4903fa) (w 0xd345384527850e 0x1c6237dc183030e 0x45c19887f312fa 0xce469f8a708e6b)) (q (w 0x1dd600786db017e 0x9bc15585270561 0x1ad429188aa8a4f 0x1dd415885271132) (w 0x36d23bac26f0012 0x1e8e41287e10456 0x148c52686e70b4e 0x91c08b80910d6a)))))) (q (q (q (q (q (w 0xac415582b3034a 0x120457d47ab84de 0x383c65e87ee8f93 0xfdc1fc88b50522) (w 0x12a42b9815b0b62 0xc2c10288a905c2 0x149c08b82f9061a 0x2934538834d12ae)) (q (w 0x2c0da825f03a2 0x73c2f1828b0a12 0x361413782b10556 0x1dd40d282470122) (w 0x29c41a682b10a4e 0x3762145c26f0f56 0x149c14581b10b5e 0x33a2145c26f0562))) (q (q (w 0x1d7c3148dd90566 0x360c08b80910fc2 0x65c186826f0616 0xfac3f74629848e) (w 0x1d821f5c11712aa 0x1cc43b187110f92 0xfae0ad83eb0eb2 0xfac3fa89550ee5)) (q (w 0xfdc1fc88b50522 0x74412f80f30952 0xd341378957022e 0xfae0ad86e714e2) (w 0xb841f581330319 0x29c464c82b3069a 0x16ac52686e715a2 0x24431485af0b4e)))) (q (q (q (w 0x360c0cc81910eea 0x65c186826f0616 0x32ac0dd43eb848e 0xa3c14089191802) (w 0x2bcc41442818326 0x8ac0a588de8c53 0x16bc0978a4d0dba 0x1df436786b30f02)) (q (w 0x1dd412381170122 0x1bda398c1a50266 0x53c19987591122 0x11ac1fb88b50522) (w 0x48a3d5c11701ee 0x294c14684c90222 0x2e14152878f0de2 0x31443d582dd011a))) (q (q (w 0x29c42f189570a12 0x7bc3738a4d0b62 0x15c02f8013153a 0x1cc452481e10df6) (w 0xfac3ba82470122 0x9bc14081a50516 0x6b46f18b84811b 0x20943f08c9d0456)) (q (w 0x2342d685ab149a 0x91c08b80910502 0x69414583eb04de 0x36606c8b50811b) (w 0xacc12381170f45 0x29f423088388223 0x1c6426c87e28e63 0x231462d87310eb2))))) (q (q (q (q (w 0x4bc005815b05be 0x29c42f1841f0a12 0x169c2d586e7132a 0x45c0488a4d0222) (w 0xacc003826f048e 0x29f4414411199d2 0x1d7c38e82df02a2 0x8242d788fd193a)) (q (w 0x3cc15982870222 0xfac0468ce901d6 0x3540d282470122 0x52c3b5408d8516) (w 0x36dc22b8ea28223 0xea438d86de834b 0xfae70c8bd5061a 0x12d41f585410349))) (q (q (w 0x283c4238365160e 0x21dc51b8afc834b 0x16bc2d08247149a 0x19cc22b81a507ca) (w 0xfae3378e66834b 0x25cc26cc3050fe1 0x1cc61828e188dbf 0x68c398897315f9)) (q (w 0x29346fa89eb0fae 0x112c58347318ce6 0x33c23d1c12914ee 0x27cc0ef47ab88ee) (w 0x1cac2ad82dd0076 0x37d404383eb1a1e 0x156e4388db706da 0x1e6c02f8b6f174d)))) (q (q (q (w 0x211a3cdc4ad095e 0x1f2625a8cf108fe 0x271c1578cef0d99 0x303c16f8bbf08ce) (w 0x204c507830d0752 0xc242d185a11346 0x2ea2418c4ad1c32 0x268c70c88310f36)) (q (w 0xea23cdc5a30b42 0x3b4384830d1b5e 0x8443958229092e 0x19cc3eb81a312e6) (w 0x20e618683a89063 0xa9a442c309181e 0x18dc18682f719de 0xcf44428bbf1772))) (q (q (w 0x4cc06986cd1062 0x283c184879b025e 0x268c2cf8adf1026 0x16846db8df5010e) (w 0x2bf433985a3149a 0x1b32153ce19060a 0x1c6c31d433d8266 0x131c4878bbf0a82)) (q (w 0x38644098a0f054e 0xd6c13e8b5e854f 0x16842cf8813054e 0xa9e70c830515fa) (w 0x243c73a8d750b79 0x346c3eb46379026 0xd6c2a081a50c86 0x283c337863706b2))))))))) (q (q (q (q (q (q (q (q (w 0x21c4d18e191026 0x19cc2d18a4d1bea 0x36dc1538e1706da 0x18de2cf8adf0b42) (w 0x1cac5e184c70b79 0x11dc13e83eb14f6 0xa9c70b836d0c6e 0x283c70c830515fa)) (q (w 0x21c2cf8adf1026 0x29342d08db71bea 0x2c1a13ec6730b46 0x21c41ac835b0f92) (w 0x9f443e85a108ae 0x6ac2ad42a79c2e 0xea4423847f009a 0x1f5c184830d0b82))) (q (q (w 0x243c3d183ed0cca 0x199c70b836d054e 0x38644098a0f0cde 0x37d4043859f15be) (w 0x168c52685a11b6e 0xa9e13e887d0ce6 0x243c094898d14ed 0x18de0ba80ac8ab7)) (q (w 0x7640378033012e 0x2aac0d582af061e 0x121a04bc0070322 0x168404b85c70b22) (w 0x279c25a87aa812f 0x23541d280970b82 0x21c4079837b176e 0xd6c1ac85a308ae)))) (q (q (q (w 0x204c2d082a70ab6 0x9f404a8e19141e 0x167c333804d0cce 0x25e13e884710fa) (w 0x19cc09989931751 0x1b7c4f54487810e 0x121c366837b1186 0xd6404b87d70346)) (q (w 0x37d413e82a70ab6 0x168456f8db71346 0x19cc2d18a4d0b3e 0x25e4098a0f1c32) (w 0x9f64b6822b09b1 0x3943958d8f00f5 0xa9e149835901ae 0x14a429e83050545))) (q (q (w 0x25c43b8e1909f2 0x2b7c1be829308ae 0x21dc13e819f0346 0x83213ece19012e) (w 0x5c42888afd0aba 0x126c32181230a56 0x17ac05a8ab110fa 0x9644fc84a716ea)) (q (w 0x19cc14d829d0566 0x21dc4388e190cde 0x8241ac8007012e 0xc3c42381a30072) (w 0x82415382930e62 0x16ac56f83f71c32 0x283c03a8709116a 0x36dc1bb835b1026))))) (q (q (q (q (w 0x2d613e8073010e 0x363c4f5862709b1 0x386433380b500f6 0xd6404b8877141e) (w 0x32d457e40b58526 0x363c18289eb0cce 0x1ec1ac8a0f1c32 0x15b4423427d8526)) (q (w 0x16bc54c8db7096a 0x25c43b88130cce 0x2d4526835908ae 0x9f422d84390ce6) (w 0x21c205ac35b0012 0x21f470b84570f92 0xd6c4098359034a 0x310a13ec0b50fae))) (q (q (w 0x6d41068adf0aae 0x21dc4388673033e 0x35243954293812e 0x2ecc43e82b3059a) (w 0x21f4149809710ee 0xa8e2d78a4c8527 0x2bf413e8b070526 0x19cc33381a5012a)) (q (w 0xd6c1ac84571026 0x2b7a0d2c0b50fae 0x25c43b85ad0efe 0x9f45798a4c84fb) (w 0x2544238afd059a 0x2edc4f58bbf10fa 0x2d43eb81a51b1e 0x204c50786730cce)))) (q (q (q (w 0xd6422b809710ee 0x35dc57e40958ede 0x199c56d887d060a 0x243c22b80970ce6) (w 0x204c70c8a0f012a 0x2fe41d440b58fae 0xc240d2c30d05f2 0xeb46fa8b090e12)) (q (w 0x24fc3ce8db7158e 0x25c43b80b506be 0x2544878009000e 0x2d64098e19141e) (w 0xc1457e8ab71be9 0x115c04b88770cce 0xa4e526827d9c32 0xa4a05ac673016a))) (q (q (w 0x2af438442938ce6 0x86c10a873300ee 0xeb418483a9108e 0x2ea40f483d707a2) (w 0x23e46db8df50012 0x243c04b8877095e 0x204c70c8a0f012a 0xc2470c421b8526)) (q (w 0x6941198638854f 0x21dc3398667054e 0x86c1498e19012e 0x86e70c830515fa) (w 0x86c1b284271531 0x25448780b50526 0x2d64098e19141e 0xd7c48780dd16fd)))))) (q (q (q (q (q (w 0x20e206ecc071026 0x101413180dd05be 0x25400380f3180e 0x2d44098e19141e) (w 0x1c244f281a481bb 0x1e741d68df51612 0xd7c06e8ac707aa 0x24003809710ee)) (q (w 0x38645078095121e 0x3762d78db71026 0xd9453b842712ed 0x2544878009012e) (w 0x16bc4098e19141e 0xe2c423409581ba 0x25452680b50cce 0x28dc43b40b58ce6))) (q (q (w 0x2545268457012e 0x25605a8afd0ce6 0x2b6a05ac1310679 0x268a06ec90f138e) (w 0x12d400e41a58b56 0x2dd200ec45710ee 0x2fec15781010dd2 0x28e44e384af00b2)) (q (w 0x69c2d78db7003a 0x13540f788b905fa 0x2d404b8a0f1c32 0x19cc13e8a4d012a) (w 0xdb44858df4803b 0x107c33785ad15be 0x95c3eb8a9b1c2e 0xc3418483a9017e)))) (q (q (q (w 0x19cc13e8a4d1c32 0x36dc36684ad018a 0x182404a80b5003a 0x1b342568309085e) (w 0x25405a8e19003a 0x211c07d89ea8203 0x40447c83650172 0x283c30482570fae)) (q (w 0x2fc217841f1026 0xc241d48a9b1c2e 0x1b3425680c5061a 0x386404a80b5003a) (w 0x2dd41ea8664816b 0x2a6c04b8e19016a 0x7604a801d0d9a 0x21dc2d787931b6d))) (q (q (w 0x9f45268457012e 0x7442384b50ce6 0x25625a88ce803b 0x2b7c23b87b118cd) (w 0x116c33384d709ce 0x25e00e864b1086 0x36f205ac68f0551 0x3c4af4101854a)) (q (w 0x271c5df89ec8437 0x86c6de82a51472 0x74c321863d0e36 0xb7c05a81a719de) (w 0xc3461f880b141e 0x3864184801d0c96 0x167c211886e83a7 0x19cc3338843009a))))) (q (q (q (q (w 0x44400381d310e6 0x74325830f0e8e 0x8ce70c830515fa 0x2bf212bcb1f13d5) (w 0xc3c3a383050222 0x9f600e864b1c32 0xa4e1ad842717d5 0x8cc55589750315)) (q (w 0xc3461f82dd1016 0x3864184801d0c96 0x2bf4339827d04ae 0x74c4398e19060a) (w 0x2c0a0e9c01d0c96 0x2bf433986670576 0x38641878747060a 0x7432581d30fa6))) (q (q (w 0xaf40888a7c8467 0xc1457e867310e6 0x1f4c70c830f0e8e 0x95e00e864b03a6) (w 0x2a6c37180d31401 0x151c0ee871b01ba 0x16b448985a313ea 0xc3c405849711b6)) (q (w 0xc241868c3f05de 0x21bc2d789fe84fb 0x1d1c0b086670b46 0x192c1828afd061e) (w 0x33f2152ce19003a 0x347c2e342a786da 0x197c3ce83d11bea 0x18f45e184990e36)))) (q (q (q (w 0x2bf450786670c86 0x150c46d880b060a 0xc241868c3f05de 0x192c11987271c32) (w 0x58412b833d803a 0xc1457e830f0e8e 0x95e00e864b1c32 0x293412b813910dd)) (q (w 0x19cc3338161054a 0xc3c3a3830515fa 0x210c00e864b1c32 0xfb209cc01d0c96) (w 0x35da12bc66f06da 0x101c2db42a58cce 0x21442d1886f045e 0x21ba1bec8090f22))) (q (q (w 0x25c22c8321045e 0xcc415a837d09ca 0x9f470b847d11be 0x214450786730cce) (w 0xc1457e88090f22 0x1d1c184830d187e 0x74c3e98e19061e 0x4e423b82330e4e)) (q (w 0x25e00e864b1086 0x25c190cd7710e5 0xc1457e86730cce 0x7432581d30fa6) (w 0x16bc41140979c32 0x16da1bec01d0c96 0xd7c1e48439015e 0x243c56d840105e6))))))) (q (q (q (q (q (q (w 0x13bc2a1854710de 0x283c13e8e1706da 0x202c404879110a2 0x3864184830d187e) (w 0x4e423b82330e4e 0x25c1be807d0106 0x2b7c190801d0c96 0xc1457e86730cce)) (q (w 0x7432581d30fa6 0x192c42185ad1c32 0x1d1a03ecdf5003a 0xa943e940838222) (w 0x2bf4041867303a6 0x74325830f060a 0x3b46d740979c32 0x2a6c371817701a6))) (q (q (w 0x77438d80b301ba 0x244c19e89f50a8e 0x2bf4041880b11b6 0xbbc507830f060a) (w 0x30fc04b88730f62 0x1c9c70c8309061a 0x11dc00e864b0466 0xa0c51040af8272)) (q (w 0x358456d40dd81a6 0xd6c1af84c30c06 0x36bc0bb811c8223 0x1af4408411d85de) (w 0xd941e48df503bb 0x20243c888510cce 0x11f43398a4d0fa6 0x4444218e1708f2)))) (q (q (q (w 0x1f404b8873015e 0x4e423b8afd0106 0x30fc0e982330e4e 0xc141878309061a) (w 0x283c00e864b1016 0x1f7c1fe427d9c32 0x277c0bb83c3116a 0x2cc38d879d160e)) (q (w 0x151c05c80450c8a 0x37408e827d06b2 0xbbc057895b0222 0x202c337809710e6) (w 0x11dc041807d03a6 0x30fc11987270272 0xc1457e8309061a 0x283c00e864b061e))) (q (q (w 0x2efc5db401d9c32 0xb7c05a407d86ca 0x114c09040838356 0x29c01a8174812f) (w 0x33a414040a98152 0x3da057c01d050e 0x37600e80b38862 0x30fc0d68b8505ba)) (q (w 0x7417c852703fa 0x23aa088c00f000e 0x4ec06e82df008a 0x294c378813f175a) (w 0x44437385e3095e 0x74293880b10a6 0x1c0fe80af187e 0xbe44fc805f001e))))) (q (q (q (q (w 0x11a437884b0808b 0x1145f68a710dce 0xbe44fc805f003a 0x11605781fd187e) (w 0x199c022838b1085 0x3ab2022c673149a 0xacc55c87ed060a 0x1d1c371876b19d2)) (q (w 0x292409781330262 0x1b8a022c01d008a 0xaac36d81118266 0x47617c801d19d2) (w 0x2fec10e81ff187d 0x4c4371825f0362 0x7417c811d0266 0x1c9a08ec045015e))) (q (q (w 0xb743b587ed1a46 0x1c3c61f82b305ae 0x4742938a4903d2 0x743398667008a) (w 0xce40fa4045815e 0x1b9c0c381b30db6 0x2be00e871514e2 0x178c617850918a1)) (q (w 0x7f45c281ad0a46 0xe2c425411d803a 0x19cc5268667060a 0x2eb424d8bca8273) (w 0x2b3c06e84af0276 0x7f40078013063e 0x6546178a710f1e 0x178c4ab81150272)))) (q (q (q (w 0x7bc02f811d0dce 0x33a417c8b85015e 0x114324801d0556 0x47437385e30bae) (w 0xaac05782f900be 0x85c00e8ce9170a 0x33a45c282ab015e 0x34843be40af803a)) (q (w 0x23cc35986dd060a 0x19cc333812f0266 0x1cd406c87f281bb 0x2c7438c87e305be) (w 0x1d6206cc2b30662 0xc340ad80d90662 0x1fd206cc2b3060a 0x1cbc0a383311d5a))) (q (q (w 0x199c06c8e2b0e9e 0x192400e866f0ce6 0x4bc05782b3008a 0x1b6c06e80f301d6) (w 0x192400e8a49050e 0x36605782b3008a 0x7d43d082df154d 0xbe406c40dd800e)) (q (w 0x1f9453e8848823b 0x56c0168c5b09a6 0xc3c49e85a3011a 0x7f406e86b5060a) (w 0x3ac08e828713f2 0x74339800701e6 0x2bc15980450c92 0x1dd437d40dd81b2)))))) (q (q (q (q (q (w 0x36400e80dd03de 0x27e402d860681bb 0x7406c82f901ba 0x4763418c5081bb) (w 0x7f408e82dd01b9 0x2bc00e80d9050e 0x2ce21b80b281b3 0xfd417089590515)) (q (w 0x6040da86e7189e 0x19bc40b81330262 0x290c05780450c92 0x11600e80d90a4e) (w 0x361a06ecbb30ed9 0xc34005411d88fe 0x154c1a685090302 0x4c46fd8a710bc6))) (q (q (w 0x290c0e785270266 0x114057801d01b2 0x2be20f89f0808b 0xfd421885250dcd) (w 0x4e623b846081b3 0x117a09fcacd075d 0xc141d741b38cde 0x38aa0e9c30f036b)) (q (w 0x30fc1748727028e 0x3b1439741478e8e 0x51a10bc30311c6 0xbfc0e982170c92) (w 0x210a0a3c3030602 0x30fc125870502be 0x57c42542178e8e 0x1d3c3d0824b0e1a)))) (q (q (q (w 0x51c19f82170c92 0x51417f83010606 0x564425414783a6 0x74c3fa8e2b02bf) (w 0x28bc7154217828e 0x51c10b864903a6 0x1b8c32488f2828f 0x8ce0af87f4842f)) (q (w 0x45a13eca2f0c92 0x3ac6fc42818f6a 0xa2e2fc85e08507 0x35ba152c00918d5) (w 0xc9c36c42d78cd2 0xbe634588e485e7 0x28e2026c6870099 0x1a2c1014321929a))) (q (q (w 0xce600788a08407 0x291a106c3230419 0x1884485415582aa 0xa4e1b182928647) (w 0x83a19eca6d18c9 0xcac10943638656 0xea61a489b086fb 0xa6a1eacea116cd)) (q (w 0xd6c55f43298652 0xcae195889087db 0x33fa0a0c1170281 0x1a3431343fd8c26) (w 0x2e60ca80b8880b 0x2912211c6850c61 0xd6c27d44398d0a 0x96e0b5825a88a7))))) (q (q (q (q (w 0x342a22cc1951201 0x45c19944698d12 0xc961928479865a 0xabc29483851799) (w 0x14fc0d685ab05be 0x136312804c870b 0xfb21aec35d1409 0xd4c05c43ed86ae)) (q (w 0x106620c84528173 0x33aa00fc0f1003d 0x19dc4214453892e 0x3b6a243c47708fb) (w 0x19cc6d68dff0456 0xa8e11582a28933 0xdb441185a11bfe 0x21942f4841f08ca))) (q (q (w 0x39424384990dce 0xaf4439845300f6 0x1c9c19983310566 0x21d43a387d3196a) (w 0x19bc33986670fda 0x4bc0a38045003a 0x12660998131042e 0xed4253c5af0f7d)) (q (w 0x107c2328c9b0b42 0x7433786e70bd2 0x126432487db01ca 0x167c1da44b1808a) (w 0x19cc25885ad149a 0x20aa258c4990c92 0x130e1b180870b56 0x114c03d84b10665)))) (q (q (q (w 0x1fd40a386730cce 0x85c02284990c92 0x12c600e81330262 0x199c2588cb50e5d) (w 0x126432487db0fea 0x35dc44044b1808a 0x19243fa87db0962 0x11433986670932)) (q (w 0x116c59d4499828e 0x134c1b844b19102 0x2c414e850d0a6a 0x1b5c36586bb084a) (w 0x10f435e83510f0a 0x2c61c884e3097a 0x18ac31781cb1096 0x118c20f85e50bd6))) (q (q (w 0x199c44084b108c2 0x51c00e85c90ce6 0x4c410b83450036 0x116c33780e50266) (w 0xd46430812f0e9e 0x23da1b8c59f10f5 0x10f40e283930192 0x29940828103097a)) (q (w 0x39640fb878b01f6 0xd141768c090e5e 0x1e7c431845b0cde 0x29546ff40c990c2) (w 0x16ac2cf8d291056 0x17a456586e719a6 0x129a07dc01d028e 0x14fc4368c9b0346)))))))) (q (q (q (q (q (w 0x11dc6ab86430f42 0x3ec20f8b1508ca 0x19bc50a80c90602 0x4c410b80e5028e) (w 0x74097874f0266 0x326425849906a2 0x1c34526840d1295 0x37fc64d81710b5e)) (q (w 0x1e84458853f146a 0x11dc72c8d570c86 0x3ec20f8b1508ca 0x212c06482b30602) (w 0x19cc333887506a2 0x116c24c801d0cde 0x11ec16740c981ca 0x1b4436986bd0d62))) (q (q (w 0xa74288827709e2 0x16bc52681a3142a 0x21941e4836d1046 0x17ec0e0853f06ca) (w 0x18fc61f852b0a8e 0x11dc1c78d570c86 0x17243398b1508ca 0x3941a2832d001a)) (q (w 0x2144429845b0cde 0x210a07dc01d0c4a 0x208c6ff847709a6 0x334c2d5859f1a52) (w 0x107c2f48acb0dce 0x85c0a3830101f6 0x32432481330262 0x19da07dc499003a)))) (q (q (q (w 0x3ec176884318ce 0x1d1c22d8499028e 0x3ee09780c90c92 0x40e17482e30015) (w 0x11f4082c95110e5 0x324324874701f6 0x1f4a064c12f028e 0x1eb42f240fb9b3a)) (q (w 0x2cec58a41c5803a 0x22040e2841f08b6 0x71602280fb0192 0x25fa0fbc5ad13f1) (w 0xbf40fb805f00e2 0x1c40218aec80e3 0x1c617e81f700be 0x11640b88359093d))) (q (q (w 0x360c1758d29067e 0x205c43187a100e2 0x1124028805703fa 0x7dc02f84b3095e) (w 0x28dc3fa407185fa 0x167c6ff807105fe 0x19cc0fb81ef149a 0xbf40e2845b028e)) (q (w 0x1c602280fb0192 0x2934195822d06e1 0xd460f086730b5a 0x1c321b8ca791bfd) (w 0x32417e807106a2 0x1fd2038c04501f6 0x19cc33382ff0666 0xdc43864351843e))))) (q (q (q (w 0x8f411f82410fea 0x19cc2618a4c8483 0x3ec06482fd03c2 0xdc6038821f008a) (w 0x7f41a882410f41 0xbf40a3807106e2 0x1c602280fb0192 0x3ec064821505f9)) (q (w 0x92c3fa4215808a 0x29341958e0f0e1a 0x19cc333821f042a 0x2ec43d081e1028e) (w 0x740e280710dce 0x3ec06482fd03fa 0x151405341c5808a 0x20ac38688b507ee))) (q (w 0x17c1be808700ea 0x2ce40d1800700a2 0x116c3398a4d13f2 0x7840fe881710c6) (w 0x1b9c530886d05fa 0x11407d80c900e2 0xe2c1c5003a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16241320050),(2,7453178230496528367648),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,16242262139),(15,8486470661088258408595),(18,62871485216815312027091079),(21,118761685377159),(22,131953677688944),(34,128655142830203),(35,136901480046743),(36,134156727894199),(37,12885426239),(38,1035928528602734689),(39,74962256289190918019350625),(45,133605092581515),(51,5050884557557899726109563908374667),(52,12885418031),(56,623992510483476585321339740191),(61,14362787926),(62,616563056268892237742038507655),(64,117659959230487),(65,136901479964807),(68,9298280534813437223084),(70,16308953166),(72,639039),(73,4169401057656271274009),(74,8154037407858888990752),(75,3732409073848838952774638649884808),(76,117659959230615),(80,8929093428119875035250),(84,515041091276016251770177159303),(87,601692661014579147900898140216),(88,52662072117213344473935242832796909510203176365123337921417625606),(89,1094490718129545350),(90,136901547188390),(92,9187568535829147361433),(99,83572547919905),(100,623992508528018130164525752351),(102,64383048328715367900954771),(108,8966171580345093513366),(109,7084369463005371957271),(110,8854729920145843814430),(124,1026919683100868776),(125,1135035761172635702),(128,66498557904650615424958598),(129,8412584594056007590023),(130,1117021357562601559),(136,1053927534754840682),(137,136347495440417),(138,8966153548904489402536),(139,1572993),(140,55616380669045303061651592),(142,4464643554371925893176),(148,9335169527061703000269),(149,1094475326912929942),(150,299617459219596615550576746528),(156,977345996164579350),(159,1139526167331815457),(160,74961887183172657987985472),(163,15704481825),(167,10201727009),(170,4538191806897808728081),(173,105563586494497),(175,1134975280180633631),(177,1121528811319795872),(178,113262583201825),(180,14362001441),(192,873790146729820294),(193,873792345753075846),(194,873796743799586950),(195,124804368777350),(196,105561304514607),(197,873791246241448070),(198,873793445264703622),(199,873797843311214726),(206,136902151168160),(210,128658364022931),(217,553991138517336134),(218,16979820577),(219,1094493471136932041),(220,1035927981531660455),(221,1035923583082487942),(222,55919534564749182701256838),(223,1035927981531652239),(226,623992508528103699109617786911),(227,59817693991661355475900838904668479560),(228,819738705199775883),(232,133604018937991),(233,2072609),(237,76473745542064784752468046),(238,11693128250254654288678755067568504286642702647327),(242,1026940026146586778),(243,1342130966025822218),(245,1080981568514555993),(250,1053937981860438154),(251,1053969318344343690),(253,168800160858396484364908356664655144878146),(257,508960089374588960),(259,4390725957743834423310),(261,1135012671227527324),(262,508942495175229478),(267,9298212935736029659259),(268,864721918002200606),(269,1139539360867532947),(279,123616834470152191827386402),(280,626472924403049029917168238768),(281,1135012667535400991),(285,516126),(291,12953509966),(292,8892357563211104788625),(297,8855301948225745174700),(298,1080969475564880016),(299,544730795554941606588886278158),(301,75264524574524632911257745),(302,824252201505603735),(303,133602944868487),(304,1089987120515678387),(306,828762948898177171),(307,75264598469620856327168181),(314,968389930576674995),(316,873796744135131270),(318,9298212961023789637663),(319,9187573052623585460403),(320,133049564938337),(321,824242854582894622),(322,623997044361407791257462661287),(325,1139547611231699154),(326,14832279698),(328,1080969473349263407),(329,1139528917520498842),(330,294663884419202946561789394975),(335,1139543208419590174),(336,9187347844052834156712),(337,932307249635246129),(338,1035946124077547667),(339,7785057480492215623759),(342,310374242490502703344517289643383903584392),(348,123617129618052973334986786),(360,136351186878542),(363,136352394829920),(364,8486331036855090684078),(371,9187505471138766872729),(377,463901001410535466),(380,508960090381090833),(393,1135039060446134318),(395,1090000316467355818),(397,133606300901530),(398,1139547609419415733),(400,128657626120331),(401,391858252256043039),(402,35737349390367),(404,4353683833213707083798),(405,216198623455862801),(412,128656686112915),(413,4612194984014522097711),(414,8597218685024632193230),(418,117655663566870),(430,118210990121095),(432,927847080649941007),(433,216198623455862798),(436,4353868498393367126038),(437,990897481071026209),(439,160630559239963965466895492805472524238919),(441,12027736550504451858438),(446,211692274780987406),(447,1040450275608486038),(450,1121523315976364201),(451,1035941177416278150),(452,1035945575462789254),(453,869295341987176495),(454,576522881958748231),(468,76472970774313388866068634),(471,12886179873),(473,133606434857099),(474,9298239982621621100591),(476,52593586324489135056011295),(479,8929287110393857392779),(483,1053957775351300234),(487,972895730905047175),(490,9187564034977762304174),(499,1089941486755831870),(500,43985767317518),(501,37178269378793632556113945),(502,1035949424760234190),(503,1581086),(504,9298023790046486437952),(505,8486470663288824971398),(506,133605831139506),(510,549505681502953534),(514,4169256924873861881881),(520,133605831139509),(522,4239536152122564575094545880457263),(523,8855365002462174257199),(524,596752388456989396940082192529),(526,1116998272919207993),(528,15369502753),(529,4464643552723128221752),(532,1139544310817661106),(540,544997684231667760),(541,508932599234945041),(543,1035883994690215951),(545,174245177351909006016041879820547385737248),(546,62871780292669494613074056),(551,7084058679446174294048),(553,1121529912307687559),(555,16241279009),(558,138547122937886),(559,531473140380483654),(560,531473140380483606),(562,531472590289027094),(564,549505682912059454),(572,35738289045536),(579,8634053576341800091677),(581,129206240821402),(582,15771090990),(583,115462278144147),(592,9150553451042148909206),(603,549504033309073455),(614,76473745663674070997852354),(616,614090799757528876717321748497),(617,508960090113040416),(619,463918595744325646),(621,4722915986900672561183),(622,576527829425643582),(624,4538408002222931247184),(625,576514084792107040),(626,576514084792041504),(627,576514084523606048),(628,1572927),(632,194621209395299),(634,968391031765778567),(635,16242229475),(636,16242262243),(640,914274159763382286),(649,3837386685927263756335),(650,101711335661599),(652,75264635376620353927921863),(653,131955220938833),(659,133602944958614),(663,8929093426470473384082),(664,1135039063399309484),(665,1010195646232350740450671951938),(667,13282196222757367775272),(668,891353100413998297987756130342),(669,111611974221965),(676,1117024664621465800),(677,1117024664621465768),(678,623997044287575753677516202152),(679,1117024664621220008),(681,139104530219189),(682,4908647691791923629651853954113567),(684,752144571701780511),(687,7342335622723857211439),(688,133605092352135),(692,130305953980587),(696,76473745663681218561597640),(701,153825742750172195953045889649568328777762),(703,563012082808397901),(705,116010826260627),(706,9335137999114122969294),(707,76473745663680668939722921),(709,9150512907648506642489),(710,1090000316198895789),(713,16174833770),(714,73450766964290252902662348),(715,2089335797133173826439968242941962),(716,1135037413930401964),(717,1135039063399170220),(731,123314123386405015691821122),(734,8117513191789357686798),(735,1080969466973904926),(737,16980115489),(738,127005807738934),(745,2596448044912359161173876716994592),(746,117661636845683),(748,138554639351886),(759,15369437304),(763,174245177351918909838624457204208132227138),(766,138555109679287),(771,117657945956491),(773,1135041812513849524),(774,1135043461982617780),(785,355825057190502431),(788,614080523334574246919038828569),(794,914274159763513375),(795,515041091276016255618669183112),(809,1121529913046376658),(812,136902151168175),(821,4169256924873861890073),(824,9150548929847785488473),(826,4390834055680904208416),(827,563003285641101341),(828,1135040157205880856),(829,8966144558747664728211),(831,72541969292386527460245518),(840,4169401058206027358240),(841,14315123789751604543522),(842,282280554021248159845097685010),(843,14942159955973048975366),(844,15089733908562725388294),(845,15089887040847405711394),(846,14499591230488700059682),(847,14647165183078376472610),(848,14499591248083033849922),(849,133605428486346),(850,12885901430),(851,544971293200932896),(852,3186987),(854,963869287847886934),(855,76169041687462014273978397),(856,3350841),(857,80273610948638),(858,1859759),(859,3187043),(860,15705383139),(862,14942313105852063088706),(863,864774695634083871),(864,1035908187906162790),(866,8855486620552029077654),(867,1121529913046393045),(868,14497112150),(871,1080944184179867760),(877,100616723685523),(878,702641815480746012),(880,1116972981198831736),(882,136902151168166),(883,15705358563),(888,16645005533),(889,5030513005691547555113410560327776),(892,544971292731129894),(893,8965941872572694085766),(894,139104328417392),(903,8965946382771337650327),(905,684627416971264024),(909,16443654365),(911,1035946125956661367),(913,810742502202212376),(921,508960089509019662),(922,614076293533222782347747196960),(925,4722803380417313628177),(927,9150404786069051277374),(937,396364600662482975),(938,1139547611097038878),(954,16308953235),(956,12215124031),(958,864771402066083904),(959,4464621029226963206169),(960,927821796849270862),(961,8855405529915917942896),(962,14315123807345938333762),(963,1058470171004715162),(964,138554573168844),(965,436896997308817433),(967,126455515504777),(969,508960090381475872),(971,1035943925054292115),(976,1135006073687965820),(978,972895730904776839),(980,72845344589573134576918664),(987,1117024663345430617),(988,873798945037435014),(990,8486466157489234174016),(1021,432393396741922866),(1025,616567892931419408538531381442),(1051,4464643538427195088921),(1069,1053959972763656298),(1089,133605160050886),(1091,508950193299922958),(1092,12886147105),(1093,508960089509019718),(1094,1026942225639678146),(1095,869295894494912657),(1097,4722659247634904252433),(1098,4353895526037841174575),(1099,1117019159009239136),(1102,1117012018828288152),(1103,8412692696941886718105),(1106,4722803380417380745247),(1107,13087695019),(1109,8966153548354129412230),(1110,72541157532047450380173342),(1111,133605831188693),(1112,1121528812863496361),(1113,1026940026280878283),(1114,8412670175645416308881),(1115,16241320039),(1116,139103523111051),(1117,436884901674221593),(1118,4169256928722756689952),(1119,294653608033182348305372545055),(1120,98967590600734),(1121,8412683683694915035271),(1122,136354878636151),(1123,4169428061659701960721),(1124,136353804632183),(1125,136354878374007),(1126,12886081569),(1127,4722911471757045719072),(1128,1094481374092542086),(1129,134156727804079),(1130,118211527385238),(1131,544997684231585830),(1132,131951798304880),(1133,1121523864993988761),(1134,1139547611231568050),(1136,594267138096255234921281863712),(1139,963850593868234838),(1140,1085473625417785504),(1142,42041886290877463574036334810712522936),(1143,4722803382616404000799),(1144,68727262290027),(1145,1134987379708313724),(1146,80273610948704),(1148,139102114128026),(1151,1802435),(1153,1117005969500332110),(1154,963875885588340800),(1155,117659958960158),(1156,819735405792378934),(1157,4353823459647710224415),(1158,1135024766056366199),(1159,1139536064882999490),(1160,1117010367546597430),(1162,9187573042176412975271),(1163,1116998272918749241),(1165,1121496924475826326),(1166,11946811531),(1167,136347428249630),(1168,576529479565729884),(1169,136351656632350),(1170,1139547611231617208),(1171,8523422700980447428758),(1173,16309330098),(1174,118761685704851),(1175,15436898511),(1176,14430003350),(1177,16912924735),(1178,1117025761380720704),(1179,1116998272918937664),(1180,136351656632416),(1181,1089988770453708864),(1182,1139547611231699122),(1184,9298280537558256320614),(1185,1139547611231748312),(1186,516151),(1187,16913465473),(1188,16644964481),(1189,2596440617272787531677230591893521),(1194,4722659247634971361311),(1198,508942495175229454),(1201,1053968764360220768),(1202,15705333967),(1203,1099011915446345906),(1204,7563885732483294199948),(1205,15369650290),(1206,216198623187427342),(1207,133056343752823),(1208,16711983288),(1210,101167351931027),(1212,4464503913093844484121),(1215,6494024117452704669832),(1216,869290946692645017),(1217,1035929631336022183),(1220,544999333096251417),(1221,68727597850686),(1223,7564079388915934544008),(1224,65289669010057027776749704),(1225,770149624295243790),(1227,1035941169831927838),(1228,2170465435547780508135207559380998),(1229,9298280542513239957673),(1230,9150639008432972570679),(1231,6604465837232600956950),(1232,563012083009724445),(1233,128656686301331),(1234,1135019269840666778),(1235,1116998270905163831),(1236,4464621025927757422624),(1237,38690090871222504912248857),(1238,69520835551190734189486122),(1239,10470162465),(1241,1089992620221554834),(1242,134156727894231),(1243,1035927976296177703),(1244,76473524235177996792119450),(1245,85771571437601),(1246,16980197533),(1247,118209849516179),(1248,864757652734271518),(1249,1049465171377447046),(1250,1116999922856960055),(1251,14765629579),(1252,1035947225669755014),(1253,65289410557456870878118033),(1254,9335079437474352136386),(1255,14430060691),(1256,4722875449006535221295),(1257,9150688575523980214422),(1258,463901001410535438),(1259,4353683833214512390169),(1260,36574359754197344811474969),(1262,1139547611231699127),(1263,14765670547),(1264,1121530463137489065),(1265,1139547611231772898),(1268,14765605043),(1270,1103514963975757970),(1271,1597594),(1274,9335174029561080512725),(1275,129206710821018),(1276,1053940181017772170),(1277,360331405596942367),(1281,11946639403),(1283,972895730905194646),(1284,133605092835482),(1285,563012083009585200),(1286,113259361722383),(1288,118211594215559),(1289,8412710711340798935190),(1290,391843957598109727),(1291,936862535503896711),(1292,118211594494102),(1294,7084297404314104045593),(1295,968389382498336903),(1297,1116998273120706712),(1298,14094540954),(1299,824242854582894678),(1300,4169428084752130891790),(1301,936862535705477262),(1302,136903694032953),(1303,1053947873034772511),(1304,4353724365611158724633),(1305,9187577558973267247304),(1307,554004880936001568),(1309,8486326530506415587462),(1310,7121235940555579719776),(1311,508960089508986894),(1312,4464503914743112024095),(1313,133602945056918),(1316,133602945089690),(1317,106115221528736),(1318,11677450286),(1319,1139547611231781084),(1320,1121530462131003561),(1322,977343248056573984),(1323,1121502422369714342),(1324,508960090112655377),(1325,133605160050838),(1326,139103993176218),(1327,133602072543379),(1328,133605831123098),(1329,67624327643168),(1330,4538335941879778246681),(1331,136905573990569),(1332,8154384215269987958920),(1333,553991138517336086),(1334,14497276099),(1335,16309108883),(1336,133605831098551),(1337,1026919682631073959),(1338,563017031550246974),(1339,1053963273178300620),(1342,544971293200941088),(1344,1058470720626376858),(1345,819754099772031039),(1346,14765605021),(1350,563003285104230429),(1353,508966138500882511),(1354,1121529364297031849),(1355,436892599530545169),(1357,14765711507),(1360,12953387038),(1361,9297969755651815989363),(1365,100616656593031),(1366,139100301885470),(1368,4464634545523806445655),(1370,579403091104717922656510926880),(1373,118761685926023),(1376,14765670579),(1377,109413756493959),(1380,139104530219221),(1381,136905506832565),(1382,139102315061402),(1384,8486331036855090659496),(1386,9187564044322335940742),(1388,517972787999858758),(1389,5132066196407620016681475903127746),(1390,76473745632148872733720770),(1392,1121529913046130869),(1395,76473745663678469782438082),(1396,1139547611231649965),(1397,569517707961641409315949715604),(1398,1026931779137937562),(1400,68727597850716),(1401,4464621008332886638617),(1402,1080992019110232231),(1404,623997044361407791257462669479),(1405,563003285641371677),(1407,129207381934285),(1410,544999334170386520),(1413,4169256920475211390990),(1414,4722803382616336891921),(1415,14094516363),(1416,4169428084752130891850),(1418,396364601467789343),(1419,918831641232777354),(1421,1040450275608510671),(1422,864790096045736000),(1424,4722659247085215547417),(1427,4353683833214512390166),(1428,36574359938868021761269782),(1429,436899747295928352),(1431,4612194984016132972623),(1432,576527828351696951),(1433,129204563075226),(1435,4722803379867624931353),(1438,1035933474257379361),(1439,515044717463179285298995609736),(1440,1121522214183026840),(1441,7084207325725359611937),(1442,1080980472493310064),(1444,107295856132375647535620130),(1445,914292853273387078),(1446,122105197422654854925770786),(1447,1040450275608289415),(1449,12148097178),(1450,106114214731921),(1451,534854175943384603354314457224),(1452,819754099772031030),(1453,1117021362663121002),(1454,9298276039463033053394),(1456,129207381909651),(1457,869287647553724561),(1460,8486322008206566809616),(1461,1090000867967975594),(1462,833231356367863840),(1465,139103993348301),(1466,9335151511563212128460),(1467,869294794916208694),(1469,14764630091),(1470,7637771781922016583734),(1472,118211594018951),(1473,436899747295928349),(1474,133603012305062),(1476,139104463184077),(1477,1035933479626268736),(1479,1139544311555875029),(1480,128655746220065),(1481,4464621029226963197977),(1482,1040449725516685447),(1484,15772385419),(1486,8966135533403448066102),(1488,73450877491609213990944902),(1490,4169401060405050613791),(1492,1089971176791556242),(1494,1026942224498704541),(1495,1085473625417654417),(1496,136905506963637),(1497,508942495779250208),(1499,972895730502393991),(1501,138554908754132),(1502,1121530459916017753),(1503,9187505488733838868674),(1504,576527829425438775),(1505,9187505488733100589209),(1506,1121502421899804825),(1511,810742502202245148),(1512,869296444452053046),(1513,1121523865061171353),(1516,65288746528717261354746001),(1518,824257146489102432),(1519,9298262528113656627335),(1521,6494042137350181625991),(1522,127006478549056),(1523,133605830877331),(1524,15771721821),(1525,9335079437474217869466),(1527,7933036814230610911367),(1528,824256600088977543),(1532,788223404620783751),(1534,1080977169931051089),(1535,594269251760900024081905549337),(1538,73450730012249808406995078),(1539,968374537145409671),(1541,1080925489730166817),(1542,6604465833934066016281),(1544,16175153379),(1545,1974499),(1547,3800466176182080364561),(1548,7600878270131204579382),(1549,8486321992267675230262),(1550,435806883542358030672054009992),(1551,1117019164310954048),(1553,869295893890867230),(1554,4353868498392762753046),(1558,1080992561818869790),(1560,134156727500947),(1561,8892357580805304238225),(1562,7969961829223346929810),(1563,106115086909494),(1564,9187577558973266985127),(1565,788210208870621214),(1566,129207381500043),(1567,1053941280395296874),(1570,14765670557),(1573,4169428061659701846030),(1574,131957033476281),(1576,1026919682631098536),(1579,125906430140503),(1580,136349643120727),(1581,136353804386393),(1585,11744886814),(1587,1053959970750283865),(1590,508966138030858257),(1591,133606837731506),(1592,1035941176207663182),(1596,8855364996965891448886),(1598,508963939007725616),(1599,7121262966551994310710),(1600,927841582420713487),(1601,119311374590104),(1602,68727060914268),(1603,136355885252801),(1604,355820107844632593),(1605,4353895520541424107599),(1606,544988887132012576),(1607,1134992876326101023),(1608,9298276039463032750258),(1609,100067303096374),(1610,100067302817846),(1611,136903225057464),(1613,9298194954321929101383),(1614,927840490828922958),(1616,1053968768856678506),(1617,4169401060405050335257),(1619,9298276032309361516649),(1620,968374535332282392),(1621,1099011915244781735),(1623,1080990366620901488),(1625,927820695659610193),(1626,576496490122567705),(1628,9150639029324163661929),(1629,9298028294199628144764),(1631,106113073422369),(1632,819740354534367366),(1637,968375087236792473),(1638,1135039055748030576),(1639,76171477315285562605101225),(1640,8486430115490425069607),(1641,124806650757288),(1642,1026921332368310440),(1643,1135024762096869462),(1645,1135041812513841332),(1646,1135039063197065312),(1649,15705333935),(1650,15772303499),(1651,1117024664419229808),(1652,133603012305031),(1653,133605160050823),(1654,4612194978516896579613),(1655,8412544060559849742471),(1658,1139547611231748280),(1659,35667112144807742734065689),(1664,98967590600800),(1665,810742502202146832),(1666,1035926881885814886),(1667,3800277003555106447374),(1668,9150620988537844391975),(1669,70376932425790),(1670,1094500068206264470),(1671,355825057190371342),(1672,133605092892873),(1673,126456051982451),(1674,4722659247634904244241),(1676,3800421135787424604191),(1678,299617156619161784526542594073),(1682,4464621008333423632416),(1683,680117768754618464),(1684,1121523315305357481),(1685,927794302950825999),(1686,355810761995763743),(1688,869295893421105180),(1692,69521204589650608743833750),(1693,16711983320),(1698,122408351372412926619615298),(1699,123315045737123898500644930),(1701,1121502421832769696),(1702,16309256339),(1707,1121529912375124149),(1708,6825826762268489277462),(1710,436884902143983645),(1711,4169256928722756698144),(1713,4464643554372999766072),(1714,9187577545777181294761),(1716,1139547611231772903),(1717,1089998668676251814),(1718,1135043453794582643),(1720,9150621006130567921726),(1721,1135007169977966695),(1724,9150404801458388541468),(1728,1026921331764297885),(1729,9298023803246062305434),(1734,3800470679781707800623),(1736,391843957598208031),(1737,42041886280970014250817021570335572137),(1738,950327147246575638),(1739,1134992328047509628),(1740,4353679326865904680982),(1741,128651250065504),(1744,16913399937),(1745,126456051982423),(1746,553978491985723417),(1747,9187577548526832779416),(1748,72542264228618128427761696),(1749,72543150055144583219036192),(1750,1121528813870317752),(1751,75263602025642968384438417),(1752,16979918944),(1753,614090802635468669987398058016),(1756,4169450602749730758703),(1758,7158165463545855164550),(1760,65289927079803932852248712),(1761,9150404786065225547806),(1763,1080977166776803358),(1764,136904768684089),(1765,4722911475606074622008),(1766,576527280676577368),(1768,436884901741330463),(1771,126456051982432),(1772,113260100632654),(1775,1121502421430042769),(1776,69520835551190734189494319),(1779,3800385093794521276447),(1780,9187564034427402395801),(1781,614087779435331775747003375647),(1782,1117025762320244814),(1783,62870046285209169762017416),(1784,55616823422429918951276689),(1785,69517699032671230961770526),(1787,66800826302568819349110920),(1790,1121529912375025817),(1791,1135039063197180016),(1793,11275575326),(1794,9298240005716868702286),(1795,9150512902143969075257),(1796,126458199982199),(1797,1080990368768385136),(1798,1121530463137374361),(1799,576496489652936736),(1800,136354877857822),(1801,1080962878159519856),(1805,36573806509518714615291935),(1806,138552290582606),(1807,128655813476458),(1808,4612194984015663063088),(1811,138548935098401),(1812,1135043457754038391),(1813,138554169581598),(1814,1080992568866095151),(1815,833228057832972320),(1816,1053968764628787306),(1817,702614320642777113),(1818,4169428079254035374094),(1819,563016481593106461),(1821,873794546454118534),(1822,1117024661198004336),(1823,1035927980054863896),(1824,8855473083357954695207),(1825,85772108308513),(1826,1117024656970113136),(1827,8855473044873370263623),(1828,1080949679992610849),(1829,1135033558257033331),(1830,626472924476808980763803721880),(1831,1139547609419407541),(1832,9298275989428407902297),(1834,9298086840441269624910),(1835,100059920646177),(1836,9298122867041077305433),(1837,4868288397835182769109429019312264),(1838,9150548929847785488503),(1839,1121502421430018193),(1840,869295894964707473),(1844,76473745663674068514472104),(1846,136355683680375),(1847,1117024663345487984),(1849,62126769430560),(1851,6789212565475876470904),(1854,69521167673662056447795350),(1856,4353895502396998934550),(1857,136355684073591),(1858,927847638191374414),(1860,4722915986900672438303),(1861,1117012018358452376),(1862,16173744174),(1863,563016481593237611),(1865,4353895519991332724758),(1867,72846414577303797266989072),(1870,138554707419259),(1875,1080990362393010288),(1877,1089997567486255182),(1879,8486466144289054720050),(1880,111605799575566),(1883,133056678477902),(1884,1135035758622498832),(1886,3800421136337515831313),(1888,3800421136337515962385),(1891,136352395231352),(1892,133053860348018),(1897,995365892903272480),(1901,15502655534),(1902,123314123386405014953541657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577227 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x71423285af1935 0x1c437385e9083e 0x3ec00e80e50cde 0x8a41954071808a) (w 0x51c3338e0e838b 0x9062cf8864842b 0x208c043837d0346 0x32417e81e10b42)) (q (w 0x1c4324804501f6 0x1fb410a822b1bfe 0x12ca10ac0710c92 0x412195c461083e) (w 0x219419584771a52 0x416072837d0346 0x29c1fb80430711 0x12cc2d5842d116a))) (q (q (w 0x92c08280871046 0x15c028805f0022 0xc0417f81e1000e 0x19bc10a82fd13f2) (w 0x3ec064845b003a 0x19244058853008a 0x37fa021c20900e2 0xdf421d81a30482)) (q (w 0x1924021870500ea 0x280c02280fb00e2 0x10e02280fb0192 0x208a028c6731db6) (w 0x107c33785af1d26 0x1b9c432801d0bd2 0x1c432480e500a2 0x10c526804501f6)))) (q (q (q (w 0x338c1fa40438ce6 0x17c4fc4051803a 0x14400e8a0905fa 0x85c2438cea80a3) (w 0x4cc09781310e8e 0x10c03d814700a2 0x1c643a801d008a 0x32633786671355)) (q (w 0x167c42584d31bfd 0x33ac23b85ab1056 0x1440998131042e 0xfd437380710c92) (w 0x51c00e804300f6 0x366c4254043808a 0x21cc324888080a3 0x10e0218e2a80e3))) (q (q (w 0x10a082c53f0dcd 0xc246694215860a 0x17e45338241861a 0xcae021801d127a) (w 0x107c2d68e9310d5 0x21e2168c2d101ca 0x29342d08351946e 0x1f6410a87f305a2)) (q (w 0x19bc0a38771008a 0xdc623b832b0ce6 0xdb4435859f06a1 0x1f643f9841f0646) (w 0x20a21c7c673149a 0x1f64168838f06e2 0x19bc23b832b0ee2 0xb4610a8147008a))))) (q (q (q (q (w 0x1143b88b150fb1 0x1f52195c2d1083e 0xe3e58a8371946e 0xe3e1c78b150f81) (w 0x29aa1c8c53f0481 0x33d412082ef0102 0xcac49e86e70722 0x11400e841f05a2)) (q (w 0x77a168c45b0086 0x87c15985170076 0xccc19881af0e5a 0x35340c38241196a) (w 0x51c33986670642 0x1fcc02287d90ee2 0x243c2f486e7042a 0xb4446e885f102a))) (q (q (w 0x2122195c01d0086 0x21e453b84b5174a 0x237410a87f30ee2 0xd6400e82d10086) (w 0x17a460983e50656 0x17a2195c01d05a2 0xcac414801d12ca 0x7402182d111ba)) (q (w 0x2ff465987b685a3 0x77c15983e90c5e 0xf9450686250076 0xcae20e862e8077) (w 0x116c12a803b18b2 0x1cd201dca4d0c4a 0x1fba12ac625083a 0x1f92199ca7d089e)))) (q (q (q (w 0x116c23f87b7146e 0x1e540ee43918c4a 0x10f46e387d50fde 0x138c27384d31b9a) (w 0x3541b4834508c2 0xccc1598917023e 0xec01b82550722 0x34c0c383ad0482)) (q (w 0x31142558321149a 0x304c2918517034a 0x19bc33986670d6a 0x17ac10a8147008a) (w 0xf94300849d0dce 0x10c2ff83650792 0x189422d85e50a12 0x742f4834f05a2))) (q (q (w 0x47e4e087568077 0xf9401d835914ed 0x199c46789168077 0xcc43f241a58c4a) (w 0xec25a81a5023a 0x19cc33385e50bd6 0x51c022801d0cde 0x1f9201dc2d1042a)) (q (w 0x394337846108fe 0xb4410a814714c6 0x244208ec03b083e 0x696312845f08b6) (w 0x167c2d6838f1499 0x189422d89110ce6 0x4740d2836d0fa2 0x8540a380450cde)))))) (q (q (q (q (q (w 0x47601d841f05a2 0x1d620d2c14714c5 0x8540a3811d14c6 0x1f441b681b2823b) (w 0x1f2c6d4841f0b3e 0x47415e803b028e 0xaf4488804505a2 0xb4408e862508b6)) (q (w 0x11fc48b41b3808a 0x47c0d987c1162a 0x11401d841f023a 0xee1688625042a) (w 0x18bc31582c10161 0x1ce43be87530036 0x179462283210bd6 0x19bc3398667083e))) (q (q (w 0x1f9c3ee81470b92 0x11fc02287c101ca 0x7410a8d4d05a2 0x11fc02287c1162a) (w 0x25416882150fca 0xb440a386670fca 0x245c0d28095842a 0x1894022847f042a)) (q (w 0x381c53140b185a2 0xb443128147008a 0x2c5208ec0950076 0x743378667015e) (w 0x17da057c0b105a2 0x139c1e684b90816 0x199c3e8852d119e 0x51c00e85c90cde)))) (q (q (q (w 0x10c1878d790c9a 0x1143ea87c30c4a 0x2c42d582d1057a 0x720d2c095023a) (w 0x69431741b392ce 0x17ac058866f0cce 0x168408e82d10366 0xaf405740b1823a)) (q (w 0x2c43e5809505a2 0x3745264095808a 0x47c3af85af0b42 0x19cc01d80950eb2) (w 0xb4410a8147008a 0x17ac21885e48077 0xec03d866f0c5e 0x256333801d008a))) (q (q (w 0x27341de80bb030d 0x1b9c1bc859517d6 0x33ac4418a6d08e2 0x10c214843107ea) (w 0x11401d807b1256 0x25423b80af803a 0x2a6c5ca8186812b 0x125444f890f138e)) (q (w 0x10c41fa80af0dce 0x10c20e82bd0f8a 0x11401d807b1256 0x2541968625003a) (w 0x17942148c86812b 0x11401d807b0862 0xcaa058c043003a 0x14843be847501da))))) (q (q (q (q (w 0x199c33083211536 0xfd437380430cde 0x17942f580af08ee 0x7401d807b0862) (w 0x25402286250162 0x167c1a88a4c812b 0x1b9c05887f30b5a 0x19cc21883f511ba)) (q (w 0xec03d8043028e 0x10e04a801d008a 0xdf2022c3050bf9 0x67c05a409583c2) (w 0x2c61508044815f 0x38d206ec3051b41 0xbfc058411d80f2 0x190a0d2c301028f))) (q (q (w 0x15ac24741b38a3a 0x160c5f382ab0dce 0x6ac57c88f504e2 0x11416d83050326) (w 0x7742a68ad083bb 0xc4c1c5804505b6 0x3a220eec0dd060a 0x2f7413c87631a4e)) (q (w 0x21040ee8a57055e 0x200402282db048e 0x374189838b1096 0x1b9402241dd860a) (w 0x8540d681a4842b 0x2c20eec1dd034b 0x69c02282670602 0x2c60ee85ad042a)))) (q (q (q (w 0x2be412ac28f1871 0x8540ee85ad0162 0x2c602282db060a 0x7762738a751cb1) (w 0x51e18081a7028d 0x16c210ac6590089 0x6ec0c98af90766 0x1c182824707ca)) (q (w 0x11416d80b50162 0x11416d80b5028e 0xb642e340b1834a 0xd6464b859f0b32) (w 0x114058830505b6 0x119c6378bba828f 0x18f42288147093e 0x8541ea8ad5021a))) (q (q (w 0x33bc2ce80890556 0x17bc05a8301033a 0x11418282db0c4a 0x18743b040458162) (w 0x17ec28c40898ed2 0x390c71987208163 0x1141828932828f 0x21c1be419d89d2)) (q (w 0x10d413985e8834b 0x91e06b8328842b 0x11743b142678346 0xa866b9886c84e3) (w 0x24f4527820501f1 0x212444b86f28583 0xb464658949108a 0x1dc216cc1130fe5))))))) (q (q (q (q (q (q (w 0xaf443c411f823e 0x1c6216dc7d50fde 0x1f943f587f317fe 0xcae5d988448627) (w 0x20a442484d310f1 0xd1645687708667 0x370208cc0e90231 0x47c6af4351913e)) (q (w 0x1d8a1b4c75909d2 0x18a438e438b9a56 0x8ac1b4438f904a 0x1f1c335871c86d3) (w 0x1db404388248723 0xf361398c308727 0xf5625789b30965 0x2092205c311135d))) (q (q (w 0x3943b444259c8e 0x167400e44298fa2 0x10ee2d3801c886b 0x1f8221ec5a50039) (w 0x17a2227c7ef0802 0x12b413c80bb030e 0x10c455d83c508e2 0x30446e44598d46)) (q (w 0x306421440c38186 0x265c230845f162a 0x14b4211442988be 0x139c1ff8d468847) (w 0xb343b8445d89c6 0xacc665845f8e22 0x8e411f88c088c7 0xc14187815a88f7)))) (q (q (q (w 0x121e2d48e2a88fb 0x121c0a289810b85 0x18c223ec48708fa 0x12ec26f822f0a66) (w 0x17d42f98c85065e 0x1d6c11d876b11e2 0x1d6408b87650ea2 0x248c2d185a90eda)) (q (w 0xacc17782dd0ee2 0x1374631422f8ee6 0x8ec11781190ec2 0xebc3b18117007e) (w 0x48a11dc1451302 0xf7420d813d073e 0x8ec61d80ab0146 0x11f411785a30b5e))) (q (q (w 0xebc3b1803f03a6 0x4f60a2847b1302 0x74e3b18cbf1111 0x2a82117c01d1a15) (w 0x5140e983af1302 0x74c0c9813c8477 0x743078d0a827b 0x4f4701823a83a7)) (q (w 0x484144811a827b 0xa262fc8a668477 0xcbe6c882590085 0x1c4223dc2891cd1) (w 0x143a23ec7710906 0x24602436f86de 0x7413580428907 0x72c0e1851084d7))))) (q (q (q (q (w 0x34ec1438e68890f 0x1952247c9250512 0x306c3e944998d02 0x129e3fd87ca893f) (w 0x275a258c4031d79 0x45c4c48d0b0b96 0x1f043f987190096 0x3b43be404b883a)) (q (w 0x5043f244c381d2 0x135649287f28283 0xacc27188cf08ee 0x1df226cc1171b22) (w 0x1a8c21880591702 0x13be560804289bf 0x2c5423b847f09a9 0x9643ac8d910566))) (q (q (w 0x1f043f686490fea 0x9cc26f87e304de 0x13bc3f28043083e 0x1d641d784d889ab) (w 0x135425a87e50996 0x28243fa87c10fc6 0x10c324825904de 0x15602a80590fda)) (q (w 0x1a54354800303cd 0x187464540038d26 0x135619187c083cf 0x23b2247cae9091d) (w 0x16ac3f544d98bf2 0x137e02287e30c3a 0x8ba277c0451111 0xf9404884fb8b4e)))) (q (q (q (w 0x137e02284df022e 0x137c286c3e50119 0x143e23f8c8c89bf 0x2340228117045d) (w 0x145e2d383e50122 0xbc28cca17055d 0x25bc28b451d87ee 0x148e1f2808d0b56)) (q (w 0x146628e80270a31 0x1c0228ec2b30169 0xedc1b28b45081a 0x13d400683f90a32) (w 0x148c1e7849301e6 0x11408b84e70b42 0x238429183cf08ee 0x11408b83e50122))) (q (q (w 0x2d1228cc5a10412 0x139c11583f91456 0x124c1f28091066a 0x3cc1c084f508ee) (w 0x16840228117079e 0xacc2918519011e 0xa1228cc97109eb 0x2d45688cef061a)) (q (w 0x16842d5808319d2 0xa1610484f50a32 0xf9404888b709f5 0x287c2188045022e) (w 0xa142d5884101e6 0xf9404885af149a 0x2fbc37b42858a46 0x139c1db83f9081a)))))) (q (q (q (q (q (w 0x1f942d087ef022e 0x1fa41e78bbf08ee 0xa1426f800d008a 0x148c24b83ce850b) (w 0xeaa142c28509de 0x31f201ec377007a 0x143421d43ab8456 0x45c3408e1e89bf)) (q (w 0x1a42e98c8c89df 0x2aea034c22b065a 0x1bc44da44f596ba 0x11b2286c431095a) (w 0x2c65df83650162 0x1f2c39089791091 0x148e1618c0c8a33 0x72292c30509d1))) (q (q (w 0x10d4685453393ee 0x12fc3c98eb6886b 0x21fc00e8457108e 0x43428d0b060a) (w 0x10d222bc87d033a 0x19f421ac19d0002 0x115c43b830510fe 0x115e181874b10fa)) (q (w 0xc04050888f1d91 0xbe454a88768143 0xc14764887f097e 0x1c24423876f0292) (w 0x115c18180a10e96 0x89c13b80028143 0xdf414e829b0446 0x442c879912da)))) (q (q (q (w 0x10f44344003833a 0x742a880030346 0x67400080d71a16 0x1dbc39580450fae) (w 0xe3dd80a110ee 0xc050c281108d 0x67400084fa8007 0x1dbc04388270142)) (q (w 0xe21a87bb0006 0x5260ce8001045d 0xca2001c0a10005 0x45c0a440a18346) (w 0x1552117c59d0006 0x1fc411588470802 0x209a21ac7bb0006 0x468584350876))) (q (q (w 0x60018117033a 0x12aa001ceb10965 0x10d61f483ad1da6 0x6000822f10ed) (w 0x27441ca81cb0af5 0x43b7422f8b76 0x2964220822e8003 0x8a4206820305f2)) (q (w 0xa040a442039126 0x27da000c0010b52 0x52600e84df04c2 0x8be19681171969) (w 0x1df2000c001108d 0xa0602280f301e2 0x20e9c1d30001 0xcb40c4440d9412))))) (q (q (q (q (w 0x10f64f180008877 0x13242628bbf0b29 0xfd61fa800088af 0x131634083050e5d) (w 0x252438584d11091 0x1bfc760881a89a3 0x13ee28d87af1082 0x109228cc9b70a31)) (q (w 0x134c2e2453589a6 0x1bfc03a867e8a7f 0x13bc4214545936e 0x340434087a089df) (w 0xc140b182ff0a9b 0x251a0b1c1170602 0x45c0b18555860a 0x45a0b1c11701ba))) (q (q (w 0x8b4683455b81ba 0x157603a887b10da 0x27408b830302e5 0x14e20b1c0ff02c6) (w 0x1a04436417389da 0x1a0441e44ed9082 0x167c4db456d90c2 0x11433686690536)) (q (w 0xa9c03d457b822e 0x96446d84770bd2 0x387414e85431162 0x1b9c42089b70a9a) (w 0x19a42cf82ff0b42 0xc0418280450cda 0xa9e08b855b05da 0xa7436a82770d39)))) (q (q (q (w 0x258c4db84870a72 0xa9c000859f1082 0x19b433487210af6 0x13bc0f1817b008a) (w 0xc142b686250b66 0x1ea153c1170ab6 0x38742a18c1711b6 0xbfc2d0886d0a9a)) (q (w 0x131417683010b3e 0x11418282a70d02 0x58c2aa81170ab6 0xc1408b4163822e) (w 0x68c2cf84ec854f 0xbfc08b44878ab6 0x8d46968e1c898b 0x70434f86ab0b42))) (q (q (w 0xa7413b84c50a9a 0x19a418084870536 0x5ec08b832d0cda 0x15b42d984ef03c6) (w 0x58e2ad8163054e 0x1143e58681186d 0x2b640004235822e 0x9de2a683671762)) (q (w 0x150c4a084730dce 0x125c180859f0a56 0x45c39782ed11b6 0x13b2243c9470b66) (w 0x150c23986e704ee 0x125c180859f0a56 0x1a0439082ed11b6 0xc1408b8947090e)))))))) (q (q (q (q (q (q (q (w 0x39403d80d701aa 0x13bc2ad823502c6 0xc141388117008a 0x1a043ed4163822e) (w 0x8d608b80450f96 0x9c404385a11c39 0x167c27681a306fa 0x58e138823502c6)) (q (w 0x211ac4d700f5 0xa9c0b142718bd2 0x13ac2e8827082c7 0x1ae467a4277883e) (w 0x156a153c001127a 0x343a0b1c59d02c6 0x2efc6c9448786ce 0x58c06e44c592e2))) (q (q (w 0x3763368e8d022e 0x208bcbbf0639 0x3742ad41639922 0x47608e882a81bb) (w 0x342a18ec99f0085 0x234400e44ed81ba 0x13be00780090086 0x229cca5f0001)) (q (w 0x192439744838906 0x192441145438e4e 0x1924432454d9056 0x15341b68c9b0aab) (w 0x1afc18a81468ab7 0x15ee06e8b308adb 0x16ea26ec0dd09b9 0x5e46cc458381ba)))) (q (q (q (w 0x374744417d82fa 0x166665c886e8b23 0x35c22d8c0dd1619 0x21c3fc45b381ba) (w 0x10c400045bb8eba 0x17062f080008863 0x22e8c5e50001 0x13cc00045d38bce)) (q (w 0x175e2e4860a89e7 0x13e22f0c8d10001 0x176c00044f98b92 0x177e2ef80008bb7) (w 0xcda19ac0dd0669 0x374273433781ba 0x138e06e84e289cf 0x18ba2f1c5f90001))) (q (q (w 0x37431645e581ba 0x10b621680008bcf 0x221bc4370001 0x3742dc45dd8bba) (w 0x16d606e85b48b73 0x195a2f4c0dd0cb5 0x37427245ef81ba 0x9be137800089cb)) (q (w 0xcc2139c2730001 0x374477433181ba 0x17d606e89208be7 0x24ea2fbc9150001) (w 0x172449a45f98b92 0x17f606e89548bf7 0x13da2ffc5c913d9 0x29c400044f78b92))))) (q (q (q (q (w 0x180e53080008c03 0x2304c0dd0e75 0x290c000460b949e 0x18a606e88a48c4f) (w 0x2315cb8f0001 0x1b1c000462d915e 0x18c644180008c5f 0x2e22266c4cd0001)) (q (w 0x15c400046398b92 0x45608a80008ae3 0x4a2322ca6f0001 0x6dc00041298b92) (w 0x19565648000836f 0x2208c4110001 0x374590465793ba 0x196e5d880008cb3))) (q (q (w 0x14ba333c9b90001 0x2e74000452f8b92 0x19b62e4871a8cd3 0x233ec93d0001) (w 0x26d4000467f99d6 0x1a0e67480008d03 0x2024c0490001 0x333c0004685970a)) (q (w 0x1a262e48bde8d0f 0x2345c5c91335 0x2b2c000468d99ea 0x16e02d80008d1f) (w 0x2349cae70001 0x3444000431b8636 0x1a7e68680008d2b 0x2daa2a9c5530001)))) (q (q (q (w 0x249400046a98b92 0x1ad657080008d57 0x235ccd690001 0x37426d46bb9a9a) (w 0x1afe06e8dc289b7 0x36ca363c0dd1a29 0x37470746cb81ba 0x1b662e4896e8d9b)) (q (w 0x110a36fc0dd1b95 0x172474e444381ba 0x1b962e48e828dc7 0x3aaa374c5c913a5) (w 0x17246f646f38b92 0x1bfe65580008def 0x2380ce4d0001 0x37402747099156))) (q (q (w 0x1c565f38000809f 0x2002c0dd0009 0x17242c6467b8cf6 0x1c6e2e48e6c8b1b) (w 0x2351c6a30001 0x9fc00045958b2a 0x1cae5d0800084ff 0x35aa2c3c5870001)) (q (w 0x2924000472d8b92 0xa2e14580008e63 0x239ac9430001 0x172466d47399aae) (w 0x1c3e38780008e77 0x2cda3a5c0dd1295 0x172405c476f81ba 0x1e6606e88ce8173)))))) (q (q (q (q (q (w 0xf9e2e480dd07cd 0xe32046c08d0001 0x3740ee438d81ba 0x1bee37d800083bb) (w 0xc5a293c5270001 0x17241df43178b92 0x1e6e2e48ba8877f 0x7206cc0d90001)) (q (w 0x114c000401d8b92 0x19e62e4867888a7 0x23bac7750001 0x97c00040b38166) (w 0x1e76495800084bf 0x20e8c1d10001 0x17241ea46538ca6 0x30e061800087ab))) (q (q (w 0x223dc47b0001 0xb04000445988b2 0x1cfe06e873e8583 0x1172144c2890001) (w 0x854000445d81ba 0xf361e68000842b 0x2f0226cc4d90001 0x2c4000479f81ba)) (q (w 0x15602a80008163 0x2034c0dd00d1 0xecc000448f891e 0x1e8e52d80008767) (w 0x2742101c0dd0405 0x172413047ab81ba 0x13d627a800084c3 0x2299c5c90a65)))) (q (q (q (w 0x1584000450d8a1a 0x10d606e84348ac3 0x74a0a4c5c90291 0x206ec5c901ba) (w 0x115c00041d391a6 0x17266fe800088af 0x25a2000c12b0001 0x3944425412b82d6)) (q (w 0x1ebe30d84ec8f5b 0xf1a3d8cd1309d9 0x11dc33b47b58862 0x8fc11c80108f77) (w 0x1f261fc84e48f7f 0x1daa3ebc4b509c5 0x138a3eec747029a 0x262c3ed47df82ba))) (q (q (w 0x1c5c3ef87ca8fd3 0x11dc27147df892e 0x11dc25a87de8fe3 0x11dc3eb47df8e6e) (w 0xc143e047fb8f96 0x1f2c3fd81611013 0x1cdc3ef87d90fd2 0x1fee27187ca8fbf)) (q (w 0x51423b86770f95 0x1cdc29287db0ef2 0x15d62ba85ee8a4b 0x1f6429283050fd1) (w 0x1f64292898a8bdf 0x11dc2698c948ef3 0x20462d4801c8fd3 0x1c6c2f787c108d2))))) (q (q (q (q (w 0x1fa22f7c5250fb2 0x1f2c3ab8497028e 0x722f7cc930bde 0x16ac68947e98c72) (w 0x1f5434884b70f8e 0x6bc396458f8b1e 0x199431987b10706 0x1f041868b590b1e)) (q (w 0x2a6c4e38909060a 0xc243e58a4d08ee 0x1f3c3e28bbf0fd2 0x57429285ef0fbe) (w 0x1cdc24b87170f96 0x1c5c3e5815d0d5e 0x57639b8477092e 0x134c0d7c5ab0f8d))) (q (q (w 0x169406e458f8b8a 0x18ce0ae87d90a4a 0x30dc3ec8e370e6d 0x167400e84688d23) (w 0x227c38b8af30faa 0x1c6c3ec87c50f9e 0x169c06e46af8f82 0x14b463e84010f8e)) (q (w 0x1abc09487d50456 0x1f040b087790fb6 0x18cc3e887cb0d22 0x17bc526815d0fb2) (w 0x4a629287370fbe 0x3a2a0aec59d1b55 0x167406e45ef86b2 0x13b2319c5250fb2)))) (q (q (q (w 0x1abe2d38691803a 0x4a403d86190a4a 0x1f4424f81c68e5b 0x1ec30c87cd0b3e) (w 0x1f1c31287d50252 0x1f1c1ff86bd0dae 0x12f43e187cd0e5a 0x1f54319859d0972)) (q (w 0x71e39b847709ce 0x71c26986af0f8d 0x1ec30c852508ee 0x5343ab41298252) (w 0x4a639b8129038f 0x1cdc23b81c709c5 0x1f6a094c7cb0252 0x4a60948647061e))) (q (q (w 0x13921ffc7f10f95 0x167420d449f896a 0x1a5421883d114ee 0x71c3e543d18d46) (w 0x2d545bb41c78e6e 0x12e60e38e570f82 0x1bd43e581570ead 0xc0c3e044b98972)) (q (w 0x12e438b87cb02ce 0x2442764167838e 0xeec54241c787ca 0x89c0d082108973) (w 0x149632784ec897b 0x2332319c59d0039 0x2d0c400440b8816 0xd42327c00d0026))))))) (q (q (q (q (q (q (w 0xd40914351802e 0xba400846af8206 0x53436e472d85c6 0x55c00c46dd91ea) (w 0x3b447a477991ea 0x204e72187628fbf 0x1a043e28bbf0de1 0x12b451286e70f9e)) (q (w 0x92405348158862 0x100420187d50dea 0x1f2c0b384e50f9e 0xe743e3805900a6) (w 0x19fc31881b71212 0xd9425a8695102a 0x180c256840d144a 0x9cc20884310f8a))) (q (q (w 0x14e3e786e707ea 0x12b40dbc2f707e9 0x339402946038862 0x2efc33f85951212) (w 0x9cc21887c5144a 0x19fa029c7cf07ea 0x59c099866907fe 0x14c28643ff896a)) (q (w 0x14e30183ff0c5a 0x11dc35183c102b9 0x5760b387cb0cfe 0x1f2c0ae858f0dcd) (w 0x14c0b3867f08ee 0xedc290838682bb 0x17441cc845106ca 0x2ec06084750f46)))) (q (q (q (w 0x12b402e815d1212 0x10c43e787c50d46 0x59c3fd405d80a6 0x2ee02e84b508ee) (w 0x14c2188b1b125d 0x1e4c3e540bb8176 0x2ec3e38c130faa 0x59c029805d096a)) (q (w 0x1762d087d480a7 0x11dc3e581670a7d 0x10042e240bb835e 0x2ec689415d8f8e) (w 0x2ee0ce812909da 0x213a094c4d30e51 0x21c3b341af8b5a 0x29342008d0509ae))) (q (q (w 0x16a440f85a50d5a 0x140c55185a70d02 0x6640cd81950a12 0xe1e42b883f09d2) (w 0x2c741878d5d0e85 0x13a40cc819b032a 0x16a4526822b107e 0x6640cd8195163a)) (q (w 0xe1e1c3885709d2 0x11dc25a8b830e85 0x141439a860b061e 0x6640ca8b1d0a0e) (w 0x218c0cd801d107e 0xe661c388530c92 0xc3c3a181610d4d 0x1924431883f09d2))))) (q (q (q (q (w 0x2c7442f87cf10a6 0x740cd83990092 0x66428183870a12 0x3943b34387832a) (w 0x68c34086ad053a 0x1242d187cf149a 0x167c682866f09d2 0x9640cd81950332)) (q (w 0xe1c31985030f3a 0xacc62b43878a12 0x207c0d18c8b052e 0x167c2d08a4d1a0a) (w 0x1f3c35686210b46 0x1243408259083e 0x140c0cd879d12d6 0x13a40cc8509032a))) (q (q (w 0xe1e1c386a4852f 0xa5c2cf8d050c2e 0xa5e0cd8199032a 0xe6669d84971681) (w 0x20ba0d7c617035d 0xe6442f43ff8d02 0x1f3c3108615105e 0x114617088da8733)) (q (w 0x14142848e2f0c81 0x6640cd8195163a 0x108452a829710ae 0x217c42785ab103e) (w 0x140c024860f0c2e 0xa5c42b883f0a12 0xa5e2748a4d0732 0xa5c0d780490731)))) (q (q (q (w 0x1261c385090a06 0x194427041af860a 0x207c6828401160a 0x169c42f86710b4a) (w 0x25ac429827f04ea 0x11455186490f3a 0x6540d787a10092 0x215c276819b0332)) (q (w 0x1240228a8284ff 0xa5e0cd8199032a 0x140c30d862107fd 0x12402287cf0a12) (w 0xe1c14b827e870f 0xa5e32484ec84ff 0x6bc3d0859d10a6 0x6642cf8d050c3e))) (q (q (w 0x1ecc193819b032a 0x1143e7827f0b46 0x23d2024c83f0092 0x233404581959686) (w 0xa0c142847c8333 0x1754046419b8d66 0x9fe14181af87ca 0x9fc303819b08c1)) (q (w 0x1d8405f841f01aa 0x109c0cdc5ab0112 0x244151876c84ff 0x1aca151c75907ca) (w 0x2fc23383cf0786 0xb1410143278336 0x1bbc2d3876b0432 0x1d643a8875b0eca)))))) (q (q (q (q (q (w 0x3bc44487631952 0x1142d082a30eda 0x2440cd85af149a 0x22d41fb420387ca) (w 0xc9c10182198116 0xf3c23586b304fe 0x2fc1a6819b08ce 0x10543f2419b8092)) (q (w 0x13c4258843108a 0x112c2248a3316ea 0x103c20985a7149a 0x16ac2d783f9116a) (w 0xf9404885a107ee 0x1241e78045069a 0x13b430b808c809f 0x22c2d586c10407))) (q (q (w 0x2fc1f28091009e 0x13e23383cf09be 0x119c1e780ef0165 0x1fac28e85fc8167) (w 0x67c30b85ab0dca 0xf94048896d09da 0x2cc46684df008a 0x16842d78a4d0522)) (q (w 0x13c02283e50122 0x1b1a059c0730336 0x1df400c8dbd0566 0xd340804019808a) (w 0x18c03084a5079e 0x1d40e281e1013e 0x64022829107f2 0xacc063834d079e)))) (q (q (q (w 0x190c57a80b48033 0x1bac166870b192e 0xcd42d582b30032 0x2fc1f28091018e) (w 0xa4407784670336 0x80c3f54019808a 0x16ac2d78a4d0032 0x13c05985a107ee)) (q (w 0x137c02283e50122 0x293445e87828033 0x1c4c0a885af0b42 0x2fc1f280910efa) (w 0x119c1e7819b008a 0x641e182b301de 0x36f41e18018809f 0xd3423383cf009e))) (q (q (w 0xa142d94019817e 0x2fc1f2809101ee 0x145a027c01909be 0x3ac51386c10c3a) (w 0x13e2d580bf009e 0x13a030c0490431 0x6ba00cc019035e 0x1192027c01908d6)) (q (w 0x634473818b1cba 0xb846de4063831e 0xd9c20f834d00c6 0x11ac01780f7009e) (w 0x6606a80bf0032 0x71a027c6910859 0x13b2031c01d1c12 0x157438640759c56))))) (q (q (q (q (w 0x13b404fc0fb0c92 0x2194463886e8167 0x2cc063c7d30e0a 0x13b2059ca4d00ea) (w 0xc0c4d741018086 0x22d20cdc8cd0317 0x13e1f28091009e 0x94a0d7c049069a)) (q (w 0x11340e2c1230d5e 0x712101c049088e 0x35409c81c58092 0x840a2807b083e) (w 0x86605f80fd0132 0x75e00581d70079 0xd9410c80cf0212 0xedc58b82010406))) (q (q (w 0x6bc1fb80a50156 0x2641a681450336 0xbc2d38021000e 0x168405f80fd004e) (w 0x642d58e090b5e 0x33c0eb42038092 0xedc58b820106ca 0x22d41fb80a50156)) (q (w 0x1c1a6844d0212 0x1240138021005e 0x2ac10081c48213 0x4240d78139014a) (w 0x26403d841f01aa 0x3f401385a70042 0x38242d085af017e 0x82a084c0190b56)))) (q (q (q (w 0x18fc01e854b0322 0x10b42ee836516ea 0x1241a6801d0086 0xfdc25183b709da) (w 0xf9404885a10b4e 0x5ac02785ab1c12 0x4240b8810d0216 0xbc2d38099069a)) (q (w 0x382405f80fd004e 0xf602480190b56 0x13e2ee8043038d 0x10c2ee8b750165) (w 0x128c1f2809109da 0x4262d085af0b56 0x10c2ee849f16e9 0xfdc1fc80b309da))) (q (q (w 0x151470485a70212 0x2442d78a4d0b56 0x1992084c5a107ca 0xf6c1ec80b3009e) (w 0x18c08483b707ee 0x16bc2d383e50122 0x13e2d58e090b42 0x1da40d1831d09d9)) (q (w 0x80c01e804f0eae 0x16bc2d58a4d1c12 0x3541f280910b4e 0x2fc07e8027005e) (w 0x1de4359402f8032 0x2442d587b0807b 0x10c400e801907ca 0x1cba00cc02f0b4e))))))))) (q (q (q (q (q (q (q (q (w 0xbe3ed87f50cb2 0x19242a1866b0fd9 0x3822027cdff01f6 0x1afc3ac40638e3e) (w 0x2fe17488e88123 0x22ca084c04906c9 0x12444f410b8092 0x4e6024890e821b)) (q (w 0x520d7c0491185 0x12400840158092 0x2e024800a8023 0x2efa0e2c04915b9) (w 0x12456d41c78092 0x80602484cc83af 0x15c2101c0491119 0x1245d6420b8092))) (q (q (w 0x9fe0248bc28433 0x199a07cc04901f1 0x1240f242a38092 0xb3602489cc83cb) (w 0x335218ec049124d 0x12467743278092 0xe1e0248a1286cb 0x1a7a1ccc0490d25)) (q (w 0x12462843cf8092 0x19e024806687b7 0x22e21ffc04915d9 0x12433d440f8092) (w 0xea602483a88827 0x1652124c0490491 0x12417344158092 0x10860248c3285cf)))) (q (q (q (w 0x3602156c0490559 0x12445a44478092 0x11360248a728897 0x1f2081c0490205) (w 0x12423d407d8092 0xb0602482c088c3 0x2c2235c04909b1 0x12422b40b18092)) (q (w 0x45e024811688af 0xd4223dc0490f7d 0x12439643518092 0x11f62f585c08093) (w 0x2514276830500a1 0x1142d68dd70f96 0x133648b8d90893f 0x2d226cc2bb048d))) (q (q (w 0x13860cb82d506ca 0xdfe58d801906fd 0x1e9a281c6f10ba1 0xd0431145058c46) (w 0x1e9a283c7f70686 0xd1c1a085a3112a 0x14262cf88050c3e 0xd1e1a383411129)) (q (w 0x1fdc286c88b0ffd 0xd041a388050b56 0x1e9c284880d0686 0xd0c1a0850c868f) (w 0x20142d5850d8fee 0x142440683470c3e 0x147601b800a868f 0x14fe1a183411115))))) (q (q (q (q (w 0x1426284850d1019 0xd1e28485af068d 0xd1c3e1853f0119 0x1684284c80d0ffe) (w 0x21c2d187a68a1b 0x14241a183411a1e 0x142628687f70eb6 0x1422286c0f30c4d)) (q (w 0x137c3fb85051022 0x1f0c3ad83430682 0x201430b84ed068e 0x1f0c02284e90a12) (w 0x141c2d58341868e 0x16b43d343438eb6 0x721a0c3410686 0x5c45e243438b4a))) (q (q (w 0x138404183da868f 0x14162678a7689d3 0x2f8a283c0830015 0x7cc3cd45098472) (w 0x254297453f8266 0x19e404384050fea 0x1f6c47980ed0ee6 0x18d204acccd0c8e)) (q (w 0x11b4259877306ce 0x169c41580950866 0x16a452681a308ee 0xd0c4368673003a) (w 0x11c204ac6470fb6 0x264c3c3452f88ee 0x21c239837b0212 0x109c23b88170ee6)))) (q (q (q (w 0x16a452681a30a5e 0x21b4339801d09ee 0x152e32387db0686 0x23cc2a587a51055) (w 0x11dc04a852f0866 0xac01240958c8e 0xc5c38683e308e6 0x78410f822d0ae6)) (q (w 0x7433982130422 0x21b40d184f708ee 0x422012c6470686 0x11c4239842706f6) (w 0x333423b8817004a 0x191c2d3882b010e 0x19cc00e85a9149a 0x12a4243846e804b))) (q (q (w 0x21c23b8025075a 0x16a452685a71056 0x191c3b98673003a 0x14ac6e48ca6804b) (w 0xa742e685110652 0x23cc3b9802501aa 0x29340d180950262 0x19bc3398ccd0b52)) (q (w 0xd0c4368477003a 0x9631986470fb6 0x14fa04ac1330f35 0x9600e8025001e) (w 0x16743c387890ae5 0x1eb2116c1f3078a 0x1634005850705ba 0x2b0c08482870776)))))) (q (q (q (q (q (w 0x2edc55d8473084e 0x7411688f301e6 0xd0c27b8647102e 0xa1e23b8025125a) (w 0xacc31983b50669 0x20442398a4d1586 0x23cc3b9814b01e6 0xa1c09781330e9e)) (q (w 0x94022892d0fea 0x96323867308ee 0x1fd4366859d0769 0x52e00e8647008a) (w 0x7c21980f10639 0x1fd40af814a81e3 0x191c3b98647008a 0x52e00e8673091a))) (q (q (w 0x2f413083871535 0x52c17e8b530f36 0x33320afc01d0776 0x212c71384d30dc6) (w 0x741e0882b004a 0x57e0af812f0c8e 0x252064c5cb0191 0x2560af89cf0296)) (q (w 0x1fd437183010b35 0xd7433c8773045e 0x23cc55d84270212 0x52c3ed8817012a) (w 0x273c00e86a90c8e 0x3244ec409582be 0x191c33786730ee6 0x4340e386791ada)))) (q (q (q (w 0x1f6c0128817012a 0x134a04ac6470296 0x169c415884b1c4e 0x16741ef8ccd0972) (w 0x743548647004a 0x21b2012c09502be 0x84a04ac1a30b4a 0x21c3b940c98ce6)) (q (w 0x7c452681e10192 0x191c339801d004a 0x19cc0f88a4d012a 0x52c3ed8025003a) (w 0x169c41540258c8e 0x743238025012b 0x3262518386804b 0x76c1bd80870d65))) (q (q (w 0x1ba40e381c508e6 0xc1454d83090cca 0x16a40648a4d0ace 0xeec1a580250ce6) (w 0x5d2064c01d0782 0x1cc5068b3f060a 0x57e21f8cd08297 0x7161c780870689)) (q (w 0x6bc44e8175167d 0x42421382cc83e3 0xd7401c814a850f 0x18e41438a0d11aa) (w 0x16a4526800d0b4e 0x3244de8673003a 0x169c3c04287804a 0x293414386b3010e))))) (q (q (q (q (w 0x19cc06489cf0b52 0x122c4e740c9803a 0x16ec3c08dd904f2 0x122a143c5a7010e) (w 0x1acc09889cf017a 0x19cc2d48a4d050e 0x52a143c0c9003a 0x12d40da838b0f92)) (q (w 0x1e6c2b789bd095e 0x293407680210012 0x3cc2d386730b52 0x7431c80c9050e) (w 0x190c0e24317804a 0x28c1d0839f04a6 0x1cc0a581750836 0x56c1b0806f141a))) (q (q (w 0xc5c097830d060a 0x84012859d0c72 0x19cc2d48a4d01da 0x7406482870b4e) (w 0x16241dd86a88043 0x198c35440c9803a 0x52e1e281f31732 0x86012801d0042)) (q (w 0x10d420085931689 0xd5c1aa85a70f02 0x56e0068353069a 0x3320e2c39306f9) (w 0x176c15440cd8856 0xb7c1c281ad13c2 0xaa600b864e850f 0x41638081050d19)))) (q (q (q (w 0xa6412c85a50085 0x4cc0c243178c2a 0xf3c23a80c10706 0x30649880430862) (w 0x1ea19ac8cb0875 0xa3c37f43458126 0xd5625a8c84851f 0x13721abc4e10a0d)) (q (w 0x67427643df833a 0x106e0ce857a87c7 0x674276820709cd 0xa5e0ce8296840f) (w 0x211422d81eb0009 0xa660ce829883d7 0x2112215c3090015 0x97221fc4b50f32))) (q (q (w 0x9763c1813303e6 0x54434282b30661 0x1ca402287ef0eda 0x33320a8c19d01de) (w 0x9740a8446f8296 0x10a0a8c78308de 0x284212ec01d04de 0xb43138a3b0862)) (q (w 0x9740a885a504de 0xd9c280876c890f 0x203c50c8475059a 0x1bc31b448d904a) (w 0x94c1f4830f17fa 0xd7451183a7108a 0x42403e88d5176e 0x209402283ad0776))))))) (q (q (q (q (q (q (w 0x84666815109be 0x11bc40787b9005a 0x109c4f4848704ba 0x5446668021091a) (w 0x94e24384df04ba 0x2edc1ae84930d95 0x132c09c88451c92 0x1143f7880f096a)) (q (w 0x54426f82af04a6 0x11bc40787b9199a 0x3e2129c48704ba 0x98c12981ab061a) (w 0x11bc666880f0f72 0x7c20d5c48704ba 0x1c1c0f080c900fa 0x11cc3b681550426))) (q (q (w 0x28440188029084e 0x1143f7880f0046 0xb4526846f0042 0xac40cf8ccd061e) (w 0x121c0d582ab0566 0x8e0ce825d02a2 0x8c0c0813101e1 0x11bc01681ab0562)) (q (w 0x137c12e8151090e 0x5344224023901e 0xc72014c7490eda 0xc641a84330f06) (w 0x382c6578ea70825 0xc43ea40c98262 0x4c4007861b0c32 0xb44fc40318192)))) (q (q (q (w 0x20d42d587b481e3 0x13cc07887d50c42 0xc42f0843704e2 0x4c400780170012) (w 0x54c42240318192 0xc427640c98eda 0x5462d2886681e3 0x242f08a8104e1)) (q (w 0x4c421b84b3002e 0x7dc3734181801e 0x242f0818104e2 0x3c0988437002e) (w 0x6ae0ce83e68303 0x7c63f782db0661 0x219c72086d502e5 0x15f42f8868b0d3a))) (q (q (w 0x2bc42f485f510f2 0x21543ca8e130382 0x674437887b149a 0x27dc0c080310602) (w 0x12d418285af0262 0x9a40a4826d13be 0x5ce0c080c50262 0x5cc2d781891499)) (q (w 0x9a40c080310292 0x3c20a4c19d0262 0x9fc6d740f1833a 0x3694353872910f2) (w 0x33343ea830d1c26 0x21140b08a25033a 0x333456687490fde 0x1fbc0b085b10e0e))))) (q (q (q (q (w 0x2b341828749108a 0x52441280f1199a 0x277c1368269096a 0x2405b8279018a) (w 0x604098800f002e 0x5c24584ee816f 0x52605b81310966 0x1a9c3ea85a50099)) (q (w 0x2e40f54161833a 0x586251816110f2 0x12bc5b085690cc9 0x20d40c0800902c2) (w 0x5c21781090866 0x384c422813114ba 0x2dc17e830903da 0x4c40a483050fde))) (q (q (w 0x604666801709de 0xc3c72487ee8293 0x6046668149060a 0xc42d381008293) (w 0xf8a062c19d018a 0x3140c080310a66 0x3a41c340c58262 0x52433684ac8203)) (q (w 0x3c6098818101e2 0x12bc1d68d1902a1 0x6745998a4d106a 0x13bc0a4866d0eda) (w 0x20940c08131002e 0x13b40788433018a 0xc605b819d0062 0x347205bcea707c5)))) (q (q (q (w 0x6740f840c5833a 0x526074847081e3 0x83a0a8c19d0421 0x6741094161833a) (w 0x6060ce847882e7 0xcc20e0c19d0535 0x67414e41eb833a 0x7de1a0899883e3)) (q (w 0x1a5a107c19d1315 0xd0434c42118682 0x7ee1a081fa8427 0x1e12129c3410d79) (w 0xd0435042638682 0x9e60ce8a4c84db 0x25e214dc3410b2d 0xd046a2429d833a))) (q (q (w 0xc761a08d468563 0x110a198c19d09b5 0x67423443878682 0xf9e0ce83fc874f) (w 0x1d2a1f4c3411db9 0xd042db43fd833a 0x10be0ce8a748827 0x1cfa0eec19d03b9)) (q (w 0xd0422e4443833a 0x11760ce879e8683 0x372234c19d0a31 0x67425e40dd833a) (w 0x1d60ce807488df 0x1492059c19d0165 0x6743d74479833a 0x6760ce8316890f)))))) (q (q (q (q (q (w 0x37fa18bc12f0e61 0x2c3a245c3e3060a 0x42421883bd877a 0x6141bc85210c5e) (w 0x123640782730706 0x123471e85a50915 0x119c1de448b808a 0xbf21dec80f021a)) (q (w 0x11b446c805b0916 0x3c07a83bd0862 0xc436743bd808a 0x133a1dec3bd08cf) (w 0x289418283c307da 0x10c446c8b0f095a 0xef61de84670606 0xef41f6c8d9079d))) (q (q (w 0x122e1ec8df6877b 0x11dc33b830510f5 0xa442283bd0cfe 0xa62014c12f0e92) (w 0x324271448d84b2 0x3b425a8729108a 0x19fc1e784ad08ee 0xa61de80290862)) (q (w 0x11dc21887d70959 0x384a064c1590cfe 0x9e411c823f0822 0xeec1c980a90dce) (w 0xb3438385bd07ae 0x21ec30484c707a2 0x2bec41283670706 0x3b40868a1f08ea)))) (q (q (q (w 0x1d24117872906ba 0x1fbc40780c9025e 0x11dc2b088450052 0x284428687d50cfe) (w 0x1bc2014c76d0862 0x11ec0de81d311b6 0xd9c311827916a6 0x2a5c086870708da)) (q (w 0x1cc4412876d01ea 0x16c1d680590786 0x12cc2568a250636 0xa446c83ed0d9e) (w 0xc4218880f108a 0x211460587ee8053 0x2a62d7827880b7 0x204a064c04518fd))) (q (q (w 0x18446b14147828e 0x74e3098836837b 0x2ca2117c62103e1 0x54c3b742398c22) (w 0x31630880c48707 0xfaa1decda30851 0x1c6c02543d18902 0xf5e0d588348097)) (q (w 0xf8a1f5c3e50119 0x321472543ed8db2 0xf8a214c0b707c6 0xf8a214c4291c62) (w 0x137c21444bd8dca 0x8b42d085ab096a 0xf0c25785ab09ee 0x12f2116c3eb0266))))) (q (q (q (q (w 0xea42d58473038e 0x2c3c47c82930032 0xf0c00985d50266 0x8b611683eb09be) (w 0x16bc11685ab0165 0x3ec1f140b38c42 0x12cc059806307d7 0x169c11683c30b56)) (q (w 0x10a600e83e28167 0x16ac20684db9a26 0x8b41e180b300f6 0x23541fb40b38b4e) (w 0x12cc22480190752 0x316400243a9895e 0x1cd45ab84dd88d2 0x27244e1839d09db))) (q (q (w 0x12bc26584b30892 0x13b2279c3d500f6 0xfdc1cf83a30742 0xea403d83d509e6) (w 0x1124265813902ee 0x12cc25785ab0032 0x3c00980070166 0x16bc13c822d0786)) (q (w 0x344c1f140b3919a 0x2ce2d080b282ef 0x18c1d0c5a70851 0xf0c259822d0b56) (w 0x272410183f68747 0x9e42a287628753 0x28cc1cd863a8893 0x1e641fc84d107ee)))) (q (q (q (w 0xf8c01d85dd09ca 0x10c403d83a90892 0x169c2d780070746 0x18c25784b50b42) (w 0x12cc11680130b56 0x2ce059818b0786 0xd6422584451349 0x10340038389073a)) (q (w 0x12cc21680610b56 0x4c1e180b30746 0xf8c027802e8737 0x5bc0b580a7043e) (w 0x51403d8da300ca 0x168413c839b099e 0x12bc11685af0b4e 0xe241ce83590896))) (q (q (w 0x1842d5840d000e 0x2cc1d184b3085a 0x2caa017c0130786 0x3943e087cb1222) (w 0x368c20f809108ca 0x1372027c36700f6 0x12cc279804f02e2 0x10341c4807b096a)) (q (w 0x2d5c0a3404f895e 0x132c39a804f028a 0xe244e1839d005e 0x6421683a900c2) (w 0x103425984af0b56 0x4c00380b30746 0x9e411683c3001e 0xc0c0cc402f8b5e)))))))) (q (q (q (q (q (q (q (w 0x22c4d7800f000e 0x27c1f1404f805e 0x169c26d4061818e 0x8b41e1840d0b56) (w 0x1db417c86ee813f 0x2da46368e408167 0xf8c4b6855700aa 0xa4403980c706c6)) (q (w 0x16ac22480630166 0x16bc13c83050b42 0x8b4027802f0116 0x12d404f800f07aa) (w 0x13e1e184b3095e 0xbc04585a100c1 0xf0c2598063009e 0x16ac2d78279045a))) (q (q (w 0xbc4838074805f 0x169c04f822d009e 0x10c4256402f8266 0x15630b83e2809f) (w 0x1fd2030c035131d 0x1cbc71381591976 0x212c0ab870d02a6 0x114119408b8ee6)) (q (w 0x1140f587f4813f 0x16a413c40b38566 0x5be15981ea818f 0x1a0c15586db1b2d) (w 0xc2c0fe8d830166 0x65e022826f032e 0x1a140d6828f0f41 0x21c2ec419984de)))) (q (q (q (w 0x784366837d076a 0x6ec0c9831f062e 0x1a143418199033e 0x1143fa81970166) (w 0x2474479419784f2 0x1a0c155870f0db6 0x1dcc059819704de 0x2cc04f87728167)) (q (w 0x20ec2588772813f 0x14dc12986d68167 0x66646283e2832f 0x9e20ddc2b3066d) (w 0x5643fa422d8b46 0x9fc09142338ee6 0x191c1ef412385de 0xbe607281f0851f))) (q (q (w 0x1b242a78c4d0169 0xd241a985290b3e 0xd4c0cf817286a7 0x740d585ab0b76) (w 0x1bec0f0819103da 0x61c0c185ad04f2 0x16b42d281f486a7 0x27146c841f586a6)) (q (w 0xe26200843486a7 0x1b3c36e839b810e 0x167c4de878104f2 0x23d435985ab0b5a) (w 0xe8e0c1834b069a 0xea610b84871211 0xea413882fb078d 0x7d41d185ab0b4a))))) (q (q (q (q (w 0x7d60c1834d030e 0x61c1a688a704e1 0x56c47a42fb8306 0x4bc40b85bb036a) (w 0x7432385a713de 0x60c1f182790c96 0x7d436082fb0c2e 0x56c2d4842882b7)) (q (w 0x7d436082fb0c2e 0x60e32383e282b7 0xf8a0dace0907c5 0x186c2c841f58de6) (w 0xe8e0cf815085f7 0x8ea1d4c0e90fbd 0xb6211dc0ed006a 0x375c1f143c395e2))) (q (q (w 0x32fc2d4849e878f 0x51418a8a3c888b 0x144221444b997e 0x398417580450632) (w 0x70218cc44b197e 0xb5c02285a5136e 0xc6473082b305d6 0x59c3b180d70896)) (q (w 0x9e465f8721008a 0xc446804319888a 0x32fc18c82450496 0x9e20a7c14f028e) (w 0x2d8c0a742458b5a 0x5346804319828a 0xf8a221cbcf1182 0xc642214445804a)))) (q (q (q (w 0x112e3ee88428633 0xbfc18183010631 0x4401e43198316 0x55c3b9403d8016) (w 0xfd2265c84b0e1a 0x58a268c187030a 0x28a0b1c187030a 0x302051c0ab07ba)) (q (w 0x18408640c18b4a 0x5143518889119a 0x158433f800d0632 0x86424a888880c3) (w 0xc641d7867f00c2 0xd7410c4061801a 0x3418c8889075e 0x137609783ae87bb))) (q (q (w 0x3a3c04544ed8632 0x12e4187805b1722 0x2c1278319075e 0x13b409580cf03fe) (w 0x43416c806d015a 0x1840068145092e 0x233401a83af07ba 0x2642030c3191112)) (q (w 0x1ac084800b06f6 0x292035c00d00da 0x484068806b0056 0xd4030823b0236) (w 0x22241d788cd01da 0x2102030c319028a 0xd4444406b967a 0x2a045c3190336)))))) (q (q (q (q (q (w 0x8ec09081d503fe 0xac1ae81090146 0x22c076811b01a2 0x233400683af1112) (w 0xeba045c1450632 0x12440858203150a 0x18400688890116 0x3a3c5c840618632)) (q (w 0x212a045c3af187a 0x87413c40a38466 0x46e46583e28217 0x120a00cc01908d9) (w 0x275413c412b81d2 0x29410f847b00e6 0x1940678107015a 0x2b40ea812080e7))) (q (q (w 0x1646f740ad807e 0x8640ca80410d2a 0x13c2068a250202 0x1840a2812f0862) (w 0xaa446683af1112 0xc2c1d740418632 0x93c3d440cf8632 0x125c10782d88203)) (q (w 0xc3c05188890082 0xefa083c319075e 0x17b47478b910aea 0x66c53382d88337) (w 0xfc080805b0082 0x233406780111112 0x40618c8145075e 0x4020cdc0ef17b1)))) (q (q (q (w 0x94051835f0bae 0xdaa080c3190082 0x222433685d701a2 0xf0a107c3af061e) (w 0x5141b58123096a 0x2334444803f0552 0x2b4039806a8433 0x4240b3839706f2)) (q (w 0x28c0cd821901a2 0x4418781070202 0xc1c4668041019e 0xaa40a28889075e) (w 0x22c02040738632 0x3592045c31900b6 0x106404582d905de 0x344146810900e6))) (q (q (w 0x41c080820f0432 0xaa4466830f0146 0xc1c008800f0082 0x33c18c8889075e) (w 0xc3c50580a2801f 0x87c12783f900b6 0x15c4bf8b91014a 0x4401f800f03e6)) (q (w 0xebc4448145060e 0x3e0678319119a 0xfc08c81d50559 0x32c1838143002a) (w 0x3c0ca812701d2 0xebc4448061028a 0x33c18c82a9119a 0x5413480cc801f))))) (q (q (q (q (w 0x32c4e5803f0212 0x4341a8812701d2 0x3c032806d032a 0xebc46682a9019e) (w 0x18418c81451112 0x1060c78162801f 0x30fa030c2bb0381 0x1c9c18a831116aa)) (q (w 0x112c0ab81530e0a 0x179a032cb910ed6 0x11e418e85810572 0x166424481fb0b6a) (w 0x2194428879110e6 0x2ad2036c44110de 0x208c4378a4b02da 0xdfc6d68c3f10ea))) (q (q (w 0xbb469485c90d56 0x328442d8b5b092e 0x1143e980650c36 0x1c1403b843480e7) (w 0x100452581710862 0x36b461f882310de 0x1dac0328d2906fe 0x22e24b82ed0b92)) (q (w 0x114c18d82150221 0x125c5e9808b0dce 0x21ca045c0730852 0x13a052c08b01ba) (w 0x12d43a380ad825e 0x21d403284e30cee 0x33603983e28197 0x5c418080bf187d)))) (q (q (q (w 0x21c21a84030e0a 0x104413c85a11046 0x1dac03285a30862 0x287a067c6e7014a) (w 0xbc2f080d181da 0xe6c41140e98862 0x202c021843101d2 0x121412940e980ca)) (q (w 0x21d4065857f0912 0x144427883050da2 0x1143e988510346 0x21bc052887300e6) (w 0x22c067859910ca 0x100403687928203 0x98c35b84f106de 0x32c2bf8489090a))) (q (q (w 0x1f4c032885110ea 0x1664437887308b6 0x7ec3c9406d90ca 0x122424288230802) (w 0x1b432683870b5e 0x21cc022806510a2 0x40413c886510de 0x22c06780a500e6)) (q (w 0x1dac074824480db 0x294036859f10de 0x74066406d819a 0xb3c13d81368117) (w 0x3946c881f10386 0x102474b886e814b 0x19427140cb880e 0x12fc1818746819f))))))) (q (q (w 0x1ac420940e99c3e 0x4942f980a50196 0x10c12c85dd095a 0x21441818747019a) (w 0x1cc07f832d00ca 0x3a43b580450fa6 0x21cc176808b0c7e 0x11dc036883308fe)) (w 0x32e074806509c6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,824258247879999602),(1,945840589512499214),(2,909811793634459680),(5,98967590600839),(7,1761313),(8,98967590600843),(10,98967590600851),(12,972895730905170071),(14,15704481907),(15,8486470661088258408595),(16,118205755318287),(17,1080982120350834800),(18,138552894513267),(20,131955824672880),(21,118761685377159),(22,131953677688944),(23,1695883),(24,16107331696),(29,128654806835287),(30,6641602578040122114081),(32,76171477094560799264915570),(33,15704932475),(34,1581239),(35,136901480046743),(36,869296444452053131),(37,614076294640189571752417296415),(38,1035928528602734689),(39,120960708722802),(40,138554169581664),(41,118209714733110),(42,8188223591),(45,131954281152545),(46,113811668205622),(48,4353724365610353369110),(49,126457998655607),(50,128649974784033),(51,616559730283776518244101374091),(52,36574175444396339576037408),(53,126456722931745),(54,8634044606529095417953),(56,1135043461243691128),(57,8633945505344779010145),(58,138554169540638),(61,14362787926),(62,75263565325837645441851527),(64,117659959230487),(65,136901479964807),(68,126458199466014),(69,8633945505344510574689),(70,12281856078),(72,1116998272918224926),(73,4169401057656271274009),(74,138554236698702),(75,3732409073848838952774638649884808),(76,117659959230615),(79,138550747037810),(80,35667111960142563678347286),(81,138551351017505),(82,28500620133293083815722936135613780073321372794904),(84,1695790),(86,120960708747378),(87,136901547188263),(88,616563962963247941515067539570),(89,76170222400688170847559697),(90,136901547188390),(91,1080990362594336880),(92,9187428918740993122419),(93,119309226369078),(95,1085473624411078809),(96,1040449721489907826),(97,1139547605325471858),(98,4464575984431777832985),(99,1925166),(100,869293696008462390),(101,8634067124527232270433),(102,8633945505344980336737),(103,1053900593431281752),(104,968389382498361479),(108,8634044598283698094194),(109,7084369463005371957271),(110,15704465523),(116,1053948422791110749),(120,9150666030035837517856),(124,98968060395688),(125,1135035761172635702),(129,869296444452053127),(130,626472924144713527747822157938),(132,116561924391106),(133,792727004046802990),(134,977399330331181209),(137,136347495440417),(138,8486331036854822174834),(139,76473745537560085748187317),(141,136354878374010),(142,623984044054843305620205330449),(143,1116998272918429726),(145,616555801939017619895204610184),(148,72541157423973705854484504),(149,8486470661086244921458),(150,299617459219596615550576746528),(156,139103053611202),(158,96216998486046),(159,1139526167331815457),(160,9150620994039631102016),(163,10470228001),(164,972895731106128019),(165,139103992635507),(167,12953255969),(168,26391433494542),(170,4538191806897808728081),(173,94018043199622),(174,8523323603639119519798),(175,69520835506110756309753871),(176,26391433527310),(177,623996740358795194363834056818),(178,113262583201825),(179,12214255649),(180,14362001441),(183,12415672352),(185,25841342136334),(187,126456052007027),(190,531454995753885718),(192,4362469408),(193,8389574771),(194,873796743799586950),(195,124804368777350),(196,105561304514607),(197,12953190433),(198,873793445264703622),(203,297137347494842347175700660264),(204,136354878636154),(206,8522949771332191445014),(210,355810211904405535),(213,8188223575),(215,968386083359498375),(217,1121523315305283751),(218,126458199982202),(219,124259243614322),(220,1035927981531660455),(221,101709188038688),(222,544999334170386488),(223,1035927981531652239),(224,531455546046595094),(226,72543149739865118425268255),(227,1121515618656944322),(228,819738705199775883),(232,109413688991858),(233,544983388365709337),(235,626472924366164548418442690754),(237,76473745542064784752468046),(238,623986462939540743649944535072),(242,119311106113690),(243,463919145969926223),(245,4362534944),(248,531454995955236886),(250,1035941172181098574),(251,264949393471234821048244518918),(256,9335174016915689980018),(257,121510599205058),(259,36875816558453642829758478),(261,9335174030109561127026),(262,508942495175229478),(264,1823976541990764550),(265,1841990940500246534),(266,124259243548786),(267,9298212935736029659259),(269,1139539360867532947),(278,1974318),(279,391843407506751510),(280,626472924403049029917168238768),(282,7896026175310087708686),(284,4464575989931483717654),(288,16980402344),(290,1892398),(291,4353683833213707083801),(292,1085466478256726161),(298,9187559539074112331943),(299,544730795554941606588886278158),(301,75264524574524632911257745),(302,15704973435),(303,100614911615090),(304,950359589014364275),(306,828762948898177171),(307,35667111960142563678347289),(309,15704957051),(310,1769969634775760968),(311,12282388594),(312,124258908258418),(313,12013690994),(314,968389930576674995),(315,97863179329587),(316,1425454),(318,9298212961023789637663),(319,1121515617918664857),(320,968374535333167168),(321,824242854582894622),(322,136903090692231),(323,1121523313090568306),(324,1139547609419292786),(325,1139547610090717298),(326,14832279698),(327,68727195099223),(328,1080969473349263407),(329,1139528917520498842),(330,294663884419202946561789394975),(331,8389574763),(332,531455546046693398),(333,255045873156951779398740230154),(334,544983387358937113),(335,1139543208419590174),(336,1135033562149388407),(337,9334971345585199857778),(338,1035946124077547667),(339,9335174026259458310258),(344,14942425704640249831496),(352,76473745587108476802629746),(358,1139526168003281090),(360,74962256289195869042802784),(363,136352394829920),(364,136352327729185),(365,9150666030035837517881),(371,1121498023584948377),(377,463901001410535466),(380,4353823444802960932895),(381,4501523511376678871071),(393,74962256289195867029110840),(395,100616723734642),(400,128657626120331),(401,391858252256043039),(402,35737349390367),(403,100617327837352),(404,4353683833213707083798),(405,8854869536682698727456),(407,8633630217082751082527),(408,67078128787487),(409,9150666037728257966112),(410,9150620988537978757167),(411,35737886392352),(412,128656686112915),(413,4612194984014522097711),(414,8597218685024632193230),(416,123315045737123898165157920),(417,15503155315),(418,64684246473185580632244249),(419,1121502421899747473),(425,74960595911034716459253791),(426,121504424403051),(427,136901479989383),(430,118210990121095),(432,927847080649941007),(433,216198623455862798),(434,828762948294205575),(436,614076294640013903875803447326),(440,72542264345699072677896224),(441,12027736550504451858438),(446,211692274780987406),(447,127008090284239),(449,436896997979709465),(450,1121523315976364201),(452,7748141471047520354318),(453,113256140496911),(454,62129655324743),(455,614090802635468642497459511328),(456,510086307918688286936800813088),(457,1080977167783157775),(460,9335174027360043810930),(461,63472774930821287749353503),(464,13892501619),(465,91812442529806),(467,67078330433601),(468,968358042658750560),(469,4169432588351288385583),(471,12886179873),(473,129204898324594),(474,9298239982621621100591),(476,52593586324489135056011295),(478,8486430115491096485970),(483,126456052007008),(486,16375767154),(487,118207835979890),(488,37178269419326029202448409),(490,963881381267652723),(491,1080981566501314672),(493,98967590625448),(495,8188125271),(497,999542),(499,67078330261591),(500,15052993577442018426905),(501,1135035761172594742),(502,126458199490675),(503,1581086),(504,9298023790046486437952),(505,8486470663288824971398),(506,124259243802738),(510,35667481124721362760622097),(511,111064097464474),(514,4169256924873861881881),(517,12147884065),(518,118211057238130),(519,16979918987),(520,124259243827314),(521,15052993577442018517068),(522,8523368657785053610098),(523,8855365002462174257199),(525,8187994167),(526,1116998272919207993),(528,1085484072456175761),(529,4464643552723061112888),(530,8855473096552094556231),(532,15704440947),(533,139099765014663),(534,14295916658),(535,68727664984161),(536,14430134386),(538,7748069404107633590286),(539,14161174642),(540,544997684231667760),(541,67078128672815),(542,1139547610694828146),(543,8855432517426204041248),(545,810742502202245153),(546,138552894472307),(547,100616723824797),(548,8855473083362116239456),(550,98967590600871),(551,8855365002463449587776),(552,1121523864993980569),(553,1121514514984001650),(555,75264155662186448107577458),(556,8670960625323196563570),(558,8188125239),(559,1116976274834137118),(560,9335174016363585175666),(561,74961333740315296645193758),(562,531472590289027094),(563,131950657454192),(564,74961887138119616733831215),(565,626472923665098192828168077426),(567,508963385896149006),(574,124258907758706),(579,8188223543),(581,8154384206473894936712),(582,806209208243904534),(583,1139547609688113266),(588,4612235521360850067548),(591,128655813894240),(592,9150553451042148909206),(595,819707914578493490),(600,3800466176182080233489),(603,549504033309073455),(604,129207381893277),(606,136354877882483),(609,7932964726946336424000),(610,5132066196407472384173294306656425),(613,138548129792033),(614,614076294639937354777303072799),(616,7932973730296428019826),(617,508960090113040416),(618,58035154348203282918801439),(619,463918595744325646),(620,4353724365610353418265),(621,128658296979571),(622,12886171681),(623,13893034107),(624,136901480063111),(625,53332488683552),(626,53332488618016),(627,53332220182560),(628,1121496924073320583),(631,128655880773755),(632,194621209395299),(634,76171477238713925323776114),(635,15436898419),(636,15705333875),(637,72544035606988847290515543),(641,1117014217717071986),(642,76170960666826717626204316),(644,6457139642003507781767),(647,544988887064903712),(649,3837386685927263756335),(650,101711335661599),(651,13893034102),(653,131955220938833),(654,810742500658585735),(657,6604479378817808588825),(659,100615649935474),(664,1135039063399309484),(666,4868347819557730951542097322762272),(667,13282196222757367775272),(668,93468824330354),(669,111611974221965),(673,1135035759159369752),(676,1117024664621465800),(678,1135035762783248462),(681,139103388999794),(682,1053968765031506022),(684,752144571701780511),(685,76170960747889306324623431),(687,7342335622723857211439),(688,118207097659506),(694,779206302714044447),(705,62129386946608),(706,9335137999114122969294),(707,76473745650164368942637170),(709,9150512907648506642489),(710,1058458625931321459),(712,549504031027224607),(732,62129655382064),(733,113262784274447),(735,1080969466973904926),(736,134155586912370),(737,16980115489),(740,1121515066619011186),(745,1099002567986659442),(750,134704335839346),(751,124808731189362),(752,873796743262683250),(753,139104933027954),(754,545000433883217976),(759,136354006147224),(761,436899746758787103),(763,9187451427393482580082),(764,963875881360449600),(765,1116998268691046464),(766,292764765326147615),(767,1103499570611110003),(768,124258908299378),(773,1139547610761887858),(774,1135043461982617780),(785,355825057190502431),(787,100616455241842),(788,436897547735531551),(789,1139534964968824946),(790,124259646742642),(792,118761685827698),(793,16174243955),(795,515041091276016255618669183112),(802,13557194866),(809,1121520566325100658),(810,139103389261938),(811,1139547610090496114),(813,136904365744242),(821,4169256924873861890073),(822,16443482227),(826,4390834055680904208416),(827,563003285641101341),(828,1134990677236408344),(830,1139547610090455154),(831,118761685311602),(832,134155586953330),(833,101167351783538),(834,101167352037490),(835,76171477274725678100848754),(836,9298262513267900473459),(839,136903292002418),(845,15089887040847405711394),(849,120960709116018),(852,1062978718233084019),(853,1139547609419415666),(856,3350841),(857,80273610948638),(858,1121520564311597170),(860,1139547610694869106),(861,14765154418),(864,1035908187906162790),(866,8855486620552029077654),(870,35737349513248),(871,1080944184179867760),(876,126458199466099),(878,5756041752418271371295),(879,544992736429408312),(880,1116972981198831736),(882,136354877857907),(883,15705358563),(889,1035941171979771982),(891,1117005965272440910),(892,544971292731129894),(893,6752278526787587194994),(894,139104328417392),(900,8486326528305781588082),(906,124257096065138),(913,810742502202212376),(917,70729318567867412846264434),(920,100616723710066),(921,508960089509019662),(922,1139547610493419634),(924,1121515067424546930),(925,1135041810433212531),(937,396364600662482975),(938,1139547611097038878),(954,12282126450),(958,864771402066083904),(959,4464621029226963206169),(960,927821796849270862),(965,436896997308817433),(967,126455515504777),(969,508960090381475872),(971,1035943925054292115),(972,544988887400505376),(973,819748601005752435),(976,1135006073687965820),(977,118761685434482),(981,508966136890007599),(986,8634044613675988369522),(987,1117024663345430617),(989,977349845125955613),(990,8486466157489234174016),(1012,139101979238515),(1016,119303521927200),(1025,616567892931419408538531381442),(1028,139100435251254),(1032,11745058931),(1069,1053959972763656298),(1091,508950193299922958),(1092,12886147105),(1098,4353895526037841174575),(1099,1117019159009239136),(1117,436884901674221593),(1119,294653608033182348305372545055),(1120,98967590600734),(1122,136354878636151),(1123,4169428061659701960721),(1124,136353804632183),(1125,136354878374007),(1126,12886081569),(1131,544997684231585830),(1146,80273610948704),(1148,139102114128026),(1151,1802435),(1153,1117005969500332110),(1154,963875885588340800),(1155,117659958960158),(1157,4353823459647710224415),(1158,1135024766056366199),(1160,1117010367546597430),(1163,1116998272918749241),(1165,1121496924475826326),(1166,11946811531),(1167,136347428249630),(1169,136351656632350),(1179,1116998272918937664),(1180,136351656632416),(1198,508942495175229454),(1202,15705333967),(1206,216198623187427342),(1210,101167351931027),(1215,6494024117452704669832),(1217,1035929631336022183),(1227,1035941169831927838),(1230,9150639008432972570679),(1232,563012083009724445),(1233,128656686301331),(1234,1135019269840666778),(1235,1116998270905163831),(1236,4464621025927757422624),(1238,69520835551190734189486122),(1243,1035927976296177703),(1245,85771571437601),(1246,16980197533),(1247,118209849516179),(1250,1116999922856960055),(1251,14765629579),(1255,14430060691),(1258,463901001410535438),(1263,14765670547),(1274,9335174029561080512725),(1277,360331405596942367),(1283,972895730905194646),(1285,563012083009585200),(1286,113259361722383),(1290,391843957598109727),(1291,936862535503896711),(1294,7084297404314104045593),(1295,968389382498336903),(1298,14094540954),(1300,4169428084752130891790),(1302,136903694032953),(1303,1053947873034772511),(1304,4353724365611158724633),(1305,9187577558973267247304),(1307,554004880936001568),(1311,508960089508986894),(1312,4464503914743112024095),(1320,1121530462131003561),(1322,977343248056573984),(1324,508960090112655377),(1326,139103993176218),(1330,4538335941879778246681),(1331,136905573990569),(1332,8154384215269987958920),(1333,553991138517336086),(1346,14765605021),(1350,563003285104230429),(1353,508966138500882511),(1357,14765711507),(1365,100616656593031),(1366,139100301885470),(1368,4464634545523806445655),(1373,118761685926023),(1397,569517707961641409315949715604),(1407,129207381934285),(1413,4169256920475211390990),(1415,14094516363),(1416,4169428084752130891850),(1422,864790096045736000),(1427,4353683833214512390166),(1431,4612194984016132972623),(1444,107295856132375647535620130),(1445,914292853273387078),(1446,122105197422654854925770786),(1447,1040450275608289415),(1449,12148097178),(1450,106114214731921),(1453,1117021362663121002),(1462,833231356367863840),(1465,139103993348301),(1466,9335151511563212128460),(1469,14764630091),(1470,7637771781922016583734),(1472,118211594018951),(1477,1035933479626268736),(1481,4464621029226963197977),(1482,1040449725516685447),(1484,15772385419),(1495,1085473625417654417),(1497,508942495779250208),(1502,1121530459916017753),(1506,1121502421899804825),(1512,869296444452053046),(1522,127006478549056),(1524,15771721821),(1528,824256600088977543),(1532,788223404620783751),(1539,968374537145409671),(1544,16175153379),(1545,1974499),(1550,435806883542358030672054009992),(1551,1117019164310954048),(1553,869295893890867230),(1554,4353868498392762753046),(1558,1080992561818869790),(1562,7969961829223346929810),(1567,1053941280395296874),(1573,4169428061659701846030),(1581,136353804386393),(1587,1053959970750283865),(1592,1035941176207663182),(1596,8855364996965891448886),(1600,927841582420713487),(1601,119311374590104),(1602,68727060914268),(1604,355820107844632593),(1607,1134992876326101023),(1613,9298194954321929101383),(1614,927840490828922958),(1616,1053968768856678506),(1617,4169401060405050335257),(1619,9298276032309361516649),(1632,819740354534367366),(1638,1135039055748030576),(1640,8486430115490425069607),(1641,124806650757288),(1643,1135024762096869462),(1646,1135039063197065312),(1650,15772303499),(1651,1117024664419229808),(1654,4612194978516896579613),(1659,35667112144807742734065689),(1664,98967590600800),(1665,810742502202146832),(1666,1035926881885814886),(1668,9150620988537844391975),(1671,355825057190371342),(1673,126456051982451),(1676,3800421135787424604191),(1682,4464621008333423632416),(1684,1121523315305357481),(1686,355810761995763743),(1688,869295893421105180),(1692,69521204589650608743833750),(1701,1121502421832769696),(1708,6825826762268489277462),(1718,1135043453794582643),(1734,3800470679781707800623),(1736,391843957598208031),(1738,950327147246575638),(1747,9187577548526832779416),(1752,16979918944),(1756,4169450602749730758703),(1758,7158165463545855164550),(1763,1080977166776803358),(1768,436884901741330463),(1771,126456051982432),(1775,1121502421430042769),(1776,69520835551190734189494319),(1779,3800385093794521276447),(1780,9187564034427402395801),(1781,614087779435331775747003375647),(1784,55616823422429918951276689),(1785,69517699032671230961770526),(1791,1135039063197180016),(1793,11275575326),(1794,9298240005716868702286),(1796,126458199982199),(1798,1121530463137374361),(1800,136354877857822),(1801,1080962878159519856),(1805,36573806509518714615291935),(1808,4612194984015663063088),(1811,138548935098401),(1812,1135043457754038391),(1813,138554169581598),(1814,1080992568866095151),(1821,873794546454118534),(1822,1117024661198004336),(1823,1035927980054863896),(1824,8855473083357954695207),(1826,1117024656970113136),(1831,1139547609419407541),(1834,9298086840441269624910),(1837,4868288397835182769109429019312264),(1839,1121502421430018193),(1840,869295894964707473),(1847,1117024663345487984),(1849,62126769430560),(1851,6789212565475876470904),(1854,69521167673662056447795350),(1856,4353895502396998934550),(1858,927847638191374414),(1863,563016481593237611),(1865,4353895519991332724758),(1879,8486466144289054720050),(1884,1135035758622498832),(1891,136352395231352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577227 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x292067c0e9019d 0x17743588a25024a 0xf24021841304b2 0xc0c3a384cf019a) (w 0x1f4c196806510a2 0x1cc3b580ff008a 0x18fc22a86ab01d2 0x20cc23f887305da)) (q (w 0x33c23b808b00da 0x1234021406d8196 0x319c13a8c3480e7 0x9ac021804508ee) (w 0x1d1a045c80b09de 0xc1443a83030cee 0x22e03680650116 0x1ce46948301187d))) (q (q (w 0x1143e9861b1942 0x22c067847707c6 0x1f4c06b876a8117 0x2960368727008a) (w 0xf8c039c2c300e5 0x22c4398b5b014a 0x1143e9806d0e4e 0x22e00e848680db)) (q (w 0xf8a052c01d00a9 0x7a413c40cb8a9a 0x1cd429e8138819b 0x96413b40cf891e) (w 0x3a60d18d8d03e2 0x12e3f2804b0eb1 0x67207fcbb30fa9 0xdb40e941018586)))) (q (q (q (w 0x4461828542820f 0x219a08cc42d0ca5 0x8445a6412589a6 0x5ec0bc8172824f) (w 0x5600a803c826f 0xf63c987991051 0xe620a1c47f0ea5 0x55e24d827f0b12)) (q (w 0x1de2018077040d 0x143a0b6c3df00d5 0x1dc37a41798806 0x106c03d40778c42) (w 0x188403b87c682f7 0x13c410986d280ef 0xfec25d84e4831f 0x66e1f48340832b))) (q (q (w 0x70e0ca82c50d36 0x2a4a0e9c5a50851 0x14a0eac4fd09fe 0x10a20f4c8c90c2a) (w 0x2cc38641fb8b3a 0x83e079804c8167 0x8460728e931051 0x612109cc790a1d)) (q (w 0x11620c2c2710642 0x134c3c98477096a 0x11fc11c81248433 0x4345038108824b) (w 0x8ce0078198843b 0x105211dc477091d 0x93e1ac835b0926 0x4e424985410461))))) (q (q (q (q (w 0x94e33f81848463 0x17cc31484b508ee 0x1b9c12942638862 0x1e4c10c8477096a) (w 0x200a129c43109a6 0x9a621885e30402 0x178c100833d0c75 0x127c13c42718862)) (q (w 0x8dc205801484ef 0x51419f823d0486 0x1960328842802b 0x1c8a036c06d1085) (w 0xbb417582e50ada 0x63a00ac015065a 0xf9c0b4417f82fe 0x6410e418f801e))) (q (q (w 0x660848375021a 0x312a0a4c4330291 0x1d24376874500f2 0xadc34d40798e7a) (w 0x8de2908630843b 0x9e211ec4251129 0x8240dc41a7834e 0x6c60d882788373)) (q (w 0x9e20d4c1a904f1 0x82404d41ef83de 0x8fe11f82788137 0x1e5a121c2091305) (w 0x82408a427b8412 0xaa65fc8278822b 0x9e2156cbf104f1 0x82438442b9980e)))) (q (q (q (w 0xa9610482a48587 0x1caa162c2090f1d 0x82400f42cf8412 0xb60168278803f) (w 0x268a0dfc209037d 0x247413c42e58412 0xc4610483b8860f 0x9e210dc2090435)) (q (w 0x82469c413d827a 0xc6610484fa862b 0x9e218dce3b04f1 0x204413c431d8a12) (w 0x8261048448865b 0x9e200ac01504f1 0x3c0b442799a96 0xcf622e876882d3))) (q (q (w 0x219a1a0c4c51639 0x73c226423d847a 0x52624b8148839f 0x75e09c88f903ad) (w 0x1db21a8c49706fd 0xf8a1adc7591ce6 0x1543f5435f920a 0xdae0d5816880ab)) (q (w 0x1e4a0b6c16d02d1 0x10c41c4436f87e2 0x2ecc516858286eb 0x186425b43798456) (w 0xe1e72283e286f7 0xe5e3e3891109a5 0x19f2196c32d07c5 0x6c4157439984b2)))))) (q (q (q (q (q (w 0xc5415743b981d6 0xabe17084971bd2 0x23d20cac1950335 0x19dc415419b809a) (w 0x21b218ac81b0e7a 0x344c19640b38166 0x26ec0a6813c865b 0x560a98014827b)) (q (w 0x5361d684b51509 0x54e32482bd0fe9 0x38ac038855b0285 0x19f20a1c0fb00a2) (w 0x13d40b142f585ea 0x58e21882150822 0x20a40de83050b15 0x9dc16841bd9042))) (q (q (w 0x9c42f581bd04a6 0x1b9c01482150d02 0x2a419680c7036a 0x94e3308320837b) (w 0x1a0412982f70f69 0x2a419686e70862 0x94e06381bd0086 0xdb45888b7b1215)) (q (w 0xf409284b510d6 0x3946c882db0b16 0x4961cb87d4807b 0x1dc408f847f0845) (w 0xf4168c76d0ed2 0x10c12c866f024a 0x245c253403d80f6 0x1ec0218259007a)))) (q (q (q (w 0x118423b83bc807b 0x1b9c145841f061a 0x94c03d8305007a 0xcb406381bd04d6) (w 0x18b4190403d8152 0x1a0421881630c1a 0xe7409141bd8822 0xc2c09d863101f2)) (q (w 0xa3428281c70212 0x13c512800701ea 0x3d621887b5079e 0x48e1e384d30629) (w 0x1534715840104c5 0x19fc23b812300a2 0x3d409781330bc2 0xfd420881bd0232))) (q (q (w 0x31c3738029042a 0x48e01e80a9065a 0x2d2c255413b836a 0x242c2f9841f096a) (w 0x1534715855b0802 0x4ec07d8dff00a2 0xf4091807b1c12 0x4f201ec0c70152)) (q (w 0x19240c74123826a 0xc0c0918e270e9a 0x48e0328277060a 0xc3c05186490465) (w 0x31c0328123075e 0x6a40ef4123807a 0x19141ff815b0a8e 0xfc2bb8563075a))))) (q (q (q (q (w 0x192409782e7047e 0xebc44488cd00b6 0xf6c17a82790146 0x5140f080cd03de) (w 0x9da09ac65b00ca 0x48200ac3ef002a 0x178407e89c704fe 0xbbc01f82a9096a)) (q (w 0x14e418580f9190a 0x4bc18780a305fa 0xebc44488cd00b6 0x48c32d8135002a) (w 0xf40a2800f00ca 0x5606386e7065a 0x12f201ec30d0855 0xfd40cc406584ba))) (q (q (w 0x974373806504de 0x2d2032c0c7002a 0x992091c2df034e 0xc6c1ed82d504aa) (w 0x19409180cd09d2 0x14546de40cd802a 0x4d602286b30efa 0xf418e851b03b9)) (q (w 0xd5c0d882b9055a 0x1b0201ec123026a 0xf436c86170572 0x97417e83070262) (w 0x19406680a9018e 0x9741f1403d802a 0x4ee00a80c7026b 0x1d141868ced10d9)))) (q (q (q (w 0xc9c09d86170de6 0x48c223802d007a 0x5403280cd0152 0x206c30b8330805b) (w 0x97401687631082 0xb600a80a9018e 0x7fc0d8825f0215 0x1ad4183831f031a)) (q (w 0xb413786570e2a 0x19409180cd088e 0x5402280c70dce 0xee40f7815a805b) (w 0x48c170844712ea 0xb444483af00ca 0x561168015008a 0x11fc3b8821110d5))) (q (q (w 0x232c03d83bd1222 0x212c059882a805b 0x1960cd86e0807b 0x1d5a054c1d51039) (w 0x150c1f140b3867a 0x42e32487f4819b 0x19f2091c1531339 0x4cc360413b85ee)) (q (w 0x91400a413d8262 0x54e26687ca802b 0x1aea0c6c0d5164d 0x1f2a0c7c4370a06) (w 0xf8c310890700ee 0x21b408e870c80ef 0x9466b8647199a 0x29a208ecd1307c6))))))) (q (q (q (q (q (q (w 0x269425785ef0056 0x56c181803707aa 0x2d54125856f03e6 0x5418285a7023a) (w 0x11a20ccc1ed07b6 0x273c03d8c5b000a 0x2d540cc8303028e 0x169c2b783db023a)) (q (w 0x136c182801503da 0x2ec17d8314828f 0x369c519802508ee 0x2694257873b06b2) (w 0x5141f7856f0966 0x47472f8b551bbe 0x7b41ed82eb0b4e 0x10a40a38305002a))) (q (q (w 0x41c415411d9a26 0x191c33c87db10da 0x344c5aa83e31ada 0xbf405e83f300f6) (w 0xc142d3879b0012 0x20ac64d8886820f 0xf8c3238ccd0e1a 0xfcc03d8107141a)) (q (w 0x3e40048261017a 0xc043cd82fd0b4e 0x4741828d13002a 0xba40b88df08013) (w 0x344c0048428817b 0x299c2a381e48013 0xbac4ef866d0c7a 0x1e6c17e80f904c2)))) (q (q (q (w 0x2608e80090602 0x3e600a85a71359 0x56a083c1890029 0x54a08ec3d506ba) (w 0x51e048807b005a 0x12c1958793071d 0x51c4e7811d083a 0x12bc20f84b50272)) (q (w 0x7cc2d3856f0966 0x51e00a830f075e 0xc8a025c95d0095 0x24451b87c10f7a) (w 0x474025409180f6 0x4e40488021139e 0x51c2b785cf095e 0x344c08381f30b4e))) (q (q (w 0x540f0830f075e 0x12e18783af01e2 0x24600a833501f1 0x1d62025c0090095) (w 0x3c603d87bd09aa 0x7407ccd130311 0x2400a804b020f 0x329c289882a8097)) (q (w 0x191c66687db10da 0x57a08ec02519ae 0x8ac106816105e6 0x169c08e80908273) (w 0x136c0f08009002a 0xd9c51f404b8096 0x35408684730fca 0x144c194871900f6))))) (q (q (q (q (w 0x543e081a3048e 0x98417e40918a5a 0x1f843f28389028f 0x5400485a706c2) (w 0x349400a41538096 0x3424696882882b7 0x5411585a702b6 0x31e43e5415b82a6)) (q (w 0x1f443ec852d0b06 0x54c11585a702b6 0x240a98369002a 0xc43cd4153802a) (w 0x54083804b02a6 0x51c09f41078012 0x12e0258009020e 0x5dc00e85a70239))) (q (q (w 0x3e2025c0150096 0x2c72083c0150012 0x11c4084830d0172 0x1c6403d827f0526) (w 0x297406a80d701ca 0xd0205cc7c1003a 0x7c42e780f1061a 0x169c05c83290566)) (q (w 0x1d643f587c10346 0x12c0048d13002a 0xc92025c01d14ba 0x39cc00a40b98456) (w 0x12e083804b023b 0x1db40f085a70389 0x1e6c02580151c82 0x344c214804b0062)))) (q (q (q (w 0x21b46f3882a8063 0x169c3ed83b50ee6 0xc426d80f90c8e 0x28a018c009002a) (w 0xc40bb86470b86 0x93468140098012 0xc6180833f04a2 0x26004863302ed)) (q (w 0x1b12025c6470145 0xacc31d81c101aa 0x18140c98117038e 0x41e184886c81f3) (w 0x7400a8d2d0129 0x275400a40958c8e 0x162c13f81da822f 0x101438e881b1ba2))) (q (q (w 0x169c18288250fc2 0x25452e8117010e 0x25600a81a3003a 0x18cc04a83090ee5) (w 0x240bb8647020e 0x7840d2882a812b 0x191c00e8b530b4e 0x191c08381a30612)) (q (w 0x41e00a800902ee 0x1dcc182859d0b7d 0x7400a8095020e 0x1f0204ac1770c8e) (w 0x1f6c00a83050d9a 0x8ac40441078c8e 0x1f6c2ce87d5020e 0x5dc00e8647012a)))))) (q (q (q (q (q (w 0x12c0bb4095802a 0xc2404a800905fe 0x377c74240098012 0xc8c2e781f08097) (w 0x1f6c64d81a301ca 0x9466b85a710da 0x344c00a81770c8e 0x2540c18772812b)) (q (w 0x3a423240959a26 0xe4c739836081d3 0x45e0d789a6820f 0x544338a370fd5) (w 0x2540bb859d060a 0x105c2e68d8c827f 0x4fc0d1815103e2 0xc142d38d13002a))) (q (q (w 0x39404a81770b3a 0xc142d38015020e 0x396a083c0950b3a 0x43401a835d0056) (w 0x1fbc36784d90e52 0xae00a8291043e 0x12a4528865f0ae5 0x3e455d81090016)) (q (w 0x167468981c713ea 0x3e618684f716e6 0x235c0488367022d 0x8ac3be80f90fe6) (w 0x784186806f0056 0x68c0a88173082e 0x41c03d8021027e 0x169c182859d16e6)))) (q (q (q (w 0x5dc09781310266 0x2468984f7002a 0xc1404a402b812a 0x39cc2ce876c8123) (w 0xac048875901f3 0xdc400a402b802a 0x16740bb83050f82 0x344c21480950056)) (q (w 0x1f52048c59f0057 0x22c0488809023a 0x1aa2045c02b0b4a 0xfa2048c3c503e6) (w 0x328c26987330796 0x41e0c187f4812b 0x5ca025c2ff0095 0xd0c243411783ee))) (q (q (w 0x2a1439b413f8056 0x1e4c25f83ad096a 0x1f540a3c7c70e66 0x32042cf87db0f96) (w 0x22c09f802b002a 0x22c0c187da82a7 0x54c1bf807b0c32 0xae09f80bb0056)) (q (w 0x14c2045c6f7096d 0x2465cc8091040a 0x2ecc15983a30169 0xb7c0d680b48177) (w 0x54e5b689be827f 0x1f43c98be90ef9 0x16443f48435084e 0xd843f2844f0c2e))))) (q (q (q (q (w 0x1143f587ef0fc2 0xac00a85a5054a 0x5451b802282b7 0x5de30b859082bf) (w 0x13120ccc7810d82 0x1f40cc840f05be 0x13dc5b981c713ea 0x56c0af8015054a)) (q (w 0x1f8203ec02b0b4a 0x16320adc7eb02ee 0x1b1431d81c70776 0x13841ab80f30d12) (w 0xa9404881990106 0x169403e8025002a 0xd9450e40258056 0xd7418987190566))) (q (q (w 0x83c1c484270212 0x1f843f987e5009a 0xc343f48a37008a 0xac01280150042) (w 0x9437283e30b4a 0x8c1f140218b4a 0x94372802b0042 0x9437284450b4a)) (q (w 0x2ef438c40218b4a 0x33dc269827b0bfe 0xd843f287e30712 0x1143f587ef0fc2) (w 0x28dc00a40238db2 0xc341ab8467004b 0x8400a814b0046 0x28a2011c5a50056)))) (q (q (q (w 0x20ac425883b010e 0x191c011886d10f6 0x842d2801507da 0x1f944d487e28047) (w 0x943f787e10fe6 0x10fc5bd4025808a 0x7aa026cd1903ce 0x134433407d858e)) (q (w 0x209443c88350f6e 0x16940158015004a 0x1b641f180230042 0x1dc2010c5a50042) (w 0x134c21c847706f2 0x8ac2d287690ebe 0xac02287590eda 0x1d8c0108dc7002a))) (q (q (w 0x2d3c3be40218042 0x134c23b821b081e 0x17e41f14023808a 0x8c09f85fa804b) (w 0x1f94012859102b6 0x8e00e80450fc2 0x11dc15981b30169 0x36c4026c4d31766)) (q (w 0x5471684f9070a 0x24618683568107 0xf8c0a9840f0f02 0x13e41c2822b003a) (w 0x8c04180151c5a 0x20e01080150056 0xf8c30c804d1059 0x1341bd8818809b)))))))) (q (q (q (q (q (q (q (w 0x8c00e8e2d0106 0x13600a802b0042 0x15e40e58395032d 0x13943d585830882) (w 0x21242008bb309ce 0xf8c307887310ba 0x22c285822b003a 0x13425e801d0107)) (q (w 0x7400a802b0046 0xe1437e40238042 0xac27c80151c5a 0x8c1c380230042) (w 0x1df2011c021003a 0x2a6c542844700be 0x2d3c3c984b507e2 0x1143f284d308ee))) (q (q (w 0x8ac04380ba809b 0x20ea026c13f009a 0x1864419882d1c42 0x134012822b07c6) (w 0x1f82012c01d008a 0x9400a80451ce6 0x8c01080150056 0x94739815a804b)) (q (w 0x7400a802b008a 0x17ec2c840258042 0x7402280830fc2 0x540158025097a) (w 0x1fba012c021003a 0x11ca026c04503d6 0x125c22880ef0a3e 0x17c0e1872880bf)))) (q (q (q (w 0x89402682b3016a 0x1e5442a80150442 0x1143f7887b104a 0x1143f78181108a) (w 0x17e00e83d6809b 0x13600e804d016d 0x17c02680dd10f1 0x840158023004a)) (q (w 0x11dc7278aac8047 0xac09f876d09a6 0x9419d8772804b 0x1d8c6e380690ee2) (w 0x1d64010876b0ebe 0x8c3b6802b008a 0x2943b44025802a 0x860108023004a))) (q (q (w 0x11402a40238b3e 0x2bc0b94025803a 0xbf420781e105be 0xa9407980470d82) (w 0xd5c02c809a808f 0x8c418680ab095e 0x109c187842102ea 0x11405a8e7d058a)) (q (w 0x3412026c015055e 0x15616f82d5061a 0x15400a80470099 0x8a438186d9010e) (w 0x940fd8617043e 0x8c01580210b3a 0x24409e4047802a 0x840fd8617008e))))) (q (q (q (q (w 0x2d2023c02b0046 0x9402381bb0ab2 0xac010859d0046 0x167400e81f5002a) (w 0x7aa023c0230042 0x13611082250386 0x3bc02ac7250302 0x15202cc84d0f1a)) (q (w 0x21b44208059055e 0x1b6430b878d109a 0x7401281f503f6 0x5401180470b3a) (w 0x82012c0210056 0x1b94010c4290b3a 0x82012c0250046 0x9401187690c2e))) (q (q (w 0x8e01585170043 0x82012c5ab0041 0x5415286c1005e 0x8401582850c2e) (w 0x8e01180250db2 0x8426f80250979 0x502010c0230056 0x170c0104023808a)) (q (w 0xc0c1808442804b 0x18640e9402b85fe 0x323a023c02102d2 0xc140b486190306) (w 0x840238009025e 0x2426e802080ab 0x41a004c055008e 0x9401081690c32)))) (q (q (q (w 0x28ba023c009008a 0x4fc0898e8f0b4a 0x8ac0b081e1088e 0xebc42280a30716) (w 0x940238159008a 0x5400480450042 0x15617080b4808f 0x5a430c81fb008d)) (q (w 0xa3c05140478042 0x94022816900d6 0x11c00480450042 0x5146ef802a8013) (w 0x5a430c83a08057 0x62a004c0090042 0x943b9402b8056 0x82012c0090c8e))) (q (q (w 0x6aa012c02506d6 0x5a418287730c8e 0x2601280210012 0x1ef438c80db1849) (w 0x2eca010c45b0fca 0x18438e4025922e 0xdb4074404799a2 0x4617f801080b3)) (q (w 0xbf202fc3c1139d 0x61c0f98ce50bbe 0x242f1843d079a 0xd6c14883248107) (w 0x61a045c0151112 0x10f404180c30266 0xe7c31b40838012 0x904230806f0b0e)))))) (q (q (q (q (q (w 0xe4184830d061e 0x1c0048a5d0546 0x1f2c1e887168073 0x18da048cb271d5e) (w 0x1594037860b0406 0x11842c380371906 0x1a3c186830f0482 0x1ec010808b087a)) (q (w 0x2435c82711c12 0x29aa01bc083000e 0xe425283e30476 0x22c0418037083e) (w 0x382403d80810042 0x2435c843d04e2 0xd5c07b82c28043 0x1694186877504e2))) (q (q (w 0x8201bc009002a 0xc4a010c0370b3a 0x2401485a51766 0x544448021083a) (w 0x1f547208a14806f 0x10741898bb30eda 0xdc03d85a51112 0xde2ce8021002a)) (q (w 0x1d643e082670fd5 0xacc34140398e32 0x52011c0230626 0xc9422f406f9766) (w 0x1be00a822b00de 0x20d44338ce719ed 0xa43b688450e52 0x234444802300de)))) (q (q (q (w 0xdc2ce85a50012 0x113c1c140218042 0x1f1a011c7e50e32 0x1f5201bc71d0576) (w 0x17f41158879033a 0xe2037c0150b22 0xe63e087eb0c3e 0x222400a85a51766)) (q (w 0xfc2041c0090052 0x1c6465184b5015a 0xa43ac87e50fc2 0x8644db408b8012) (w 0x26e00480151a5a 0x2401480150456 0xaec3ab40a3806e 0x22c05180a58e22))) (q (q (w 0x22242d280210106 0x7e434d81948107 0xadc0d18de106fa 0xd843f58039057e) (w 0x1f043f087190fea 0x1d643bd87e70fca 0x134436408b9112 0x26dc0d18725109a)) (q (w 0x1f6a051c5fd0652 0x1f343e58717009a 0x38fc426804c815b 0x28c30f82a11bae) (w 0x21c2fe8137015a 0x20e2ce80828147 0x5415d80590e49 0x1c5c1e887d0815b))))) (q (q (q (q (w 0x542c880ad0f96 0x7ac01b80a5015b 0x20c03d80811c12 0x8400a88890116) (w 0x74423a40838b4a 0xecc21882810efa 0x23467b87e3003e 0x7e3f580150012)) (q (w 0x16743f182190051 0x1c643f5801f0c3a 0x2404687590fca 0x7e44480830b4a) (w 0xc7c0b981e1062d 0x1a140c98191033e 0x5bc00a8009022a 0x240468087014b))) (q (q (w 0xa2057c5a5002a 0x2bc07c40b59766 0x20c00a8889003e 0x80420e401f8042) (w 0x96413a8299186a 0x1644021826b09de 0x18c2010c009002a 0x27ec273836708ee)) (q (w 0x24dc134844f0107 0x35c00f80090042 0x1c643f087c10eb2 0x167c01140af802a) (w 0x1d643f280af00f6 0x20c00a40af9112 0x167c22740838012 0x19241f189050106)))) (q (q (q (w 0x1fb43f280af0fea 0x22243f08759003e 0x10741cc81f0815f 0xe4045861f0346) (w 0x35c05786e70fd6 0x543ac87c10e32 0xa201cc01f0012 0x5400482691ce6)) (q (w 0x9640c680528117 0xf8c057c0430182 0x2de004808b083a 0x3fa039c073074d) (w 0x90416040bb9b22 0x178c0828da70187 0xacc2cf80ba81b7 0x1ec004801501b6))) (q (q (w 0x10742cf806e8177 0xec13582590176 0x2ee03d80150b22 0xdc5d9859f1049) (w 0x7c05b80810176 0x2de01c8889002a 0x24e43ec8c790259 0xa400a808b052a)) (q (w 0x5401483910012 0x81a05dc59f0012 0x32043e387cb02ba 0x19bc05d807b0c42) (w 0xe44448015016e 0x150c15d80ae816f 0x2be00483e301f6 0x1f6c3e58c791415))))))) (q (q (q (q (q (q (w 0xa411582950fa6 0x2bc2cf80150012 0x1ed419c81c8815f 0x19ac01440bb879e) (w 0xe44448009002a 0x2bc2cf87c70e3a 0x2dc01c8889003e 0x150c12c8a30815f)) (q (w 0x36e2c880fb0076 0x5406d854d0875 0xb240f181c281b7 0x1f2c02685fd06c6) (w 0x1f3464087c70e2e 0x243442d86210eee 0x2dc057807b01b6 0xe44448015003e))) (q (q (w 0x35421884a0815f 0x2bc373862b0042 0xe40458009003e 0x8600480531112) (w 0x1f1c6688037048d 0xe400a80210e3a 0x22c4654021815e 0x2bc01c88890042)) (q (w 0x164415d85428043 0x35c06640378146 0xde1f58015006e 0x14c15d80d70145) (w 0x2400a80371c7e 0x22e63880ca806f 0x222400f8021006e 0x242010c0af0072)))) (q (q (q (w 0x1644056803b04b2 0x3824040807b002a 0xdc02387c6806f 0x2bc01080811c12) (w 0x8601c801f002a 0x2400a859f0169 0xe43ab82bb1112 0x22ea01bc0210e22)) (q (w 0x1d943a88773009a 0x11e03087108077 0x10c13a82710941 0x2437385530c56) (w 0x68c02380d507c6 0x7c01d80370ed2 0x1d8c3af8889002a 0x8438880390eae))) (q (q (w 0x54134835a806f 0x36e401440478012 0x1860048015185a 0x1da402387730b3e) (w 0x7c01b89230c3e 0x1d5c3b1875f1112 0xa7a01bc0210072 0xec3b6830d00e6)) (q (w 0xdc04089071766 0x1d7c3b187570576 0x222401c80210e22 0x1fd2010c015003e) (w 0xe63f68037852e 0x8201dce2b0835 0x307a039c01f026a 0x20c227859f04d2))))) (q (q (q (q (w 0x1faa048c009011a 0x1f8c30e80230b3e 0x843f280910047 0x1a12048c0731112) (w 0x2ecc0a882b3033e 0x28e00480150456 0xa4056cc1307e9 0x902057c00904de)) (q (w 0x9bc32b82a705be 0x2de2cf8e6e816b 0x28c05780b5118a 0x5400f80870122) (w 0x22240048021011a 0x167c3b6409180e6 0x118c70880af9766 0x841378015008e))) (q (q (w 0x1d6403988890012 0x167c1ad40478122 0x5404880470112 0xfd2023c0731112) (w 0x20c2278c1104de 0x24046801f0fca 0x292041c0211112 0x5404380918b3e)) (q (w 0x28c0148009011a 0x5404380470106 0x844448009011a 0x20c01180728107) (w 0x215402683248047 0x11c04f8729108a 0x21c01180a3026e 0x844448009011a)))) (q (q (q (w 0x21c0238091002a 0x2224004808d002a 0x232011c0230042 0x2b2026c00900c2) (w 0x27c3b1804d04de 0x36e43b6404d8012 0x134044859f185a 0x27c01187590ec6)) (q (w 0x7c00a8073008e 0x7e0048021011a 0x23400a80870145 0x188425b40218012) (w 0x1e2a011c7cb00a2 0x1dfc3f940478ab6 0x1862d3801e809b 0x1ca443c8e410539))) (q (q (w 0x3143f940738faa 0x2ecc38c87c10fd6 0x7a041c07b083a 0x11743f540898b56) (w 0x7c1f2808d0f82 0x178c34040918012 0x2403080890dce 0x1f9402687ea813f)) (q (w 0xf94046841d0e32 0x545d98009003e 0x7c1f2808d083a 0xa4044809f0012) (w 0x13600f85a10012 0x11dc04780050411 0xbc40ec82890066 0x2dd423584a30486)))))) (q (q (q (q (q (w 0x178447c81d706ee 0x19f4145802f0276 0x26400a83090bc6 0x23404480610dce) (w 0x134004801f07ca 0x140418072800b 0x13403d80150112 0x2400f83e5011a)) (q (w 0x142d0801e800b 0x37fc21d40059112 0x188400a82bb1766 0x1a8a026c621019a) (w 0x15841db83f70406 0x30d42f081c70702 0x234218821507ea 0x1ce017800907ca))) (q (q (w 0x143f6810b0121 0x1f5407d84b68107 0x1ec7048083009a 0x5403086e700e6) (w 0x2400f83e5011a 0x7c2d08089000a 0x22405087ea809b 0x1c643e0893701ae)) (q (w 0x13420e80150eb2 0x2400f83e5011a 0x23e49180748107 0x1403086e70379) (w 0x246004804d0112 0x232c00a832f0875 0xfac00483e5011a 0x14048807b00c2)))) (q (q (q (w 0x2244658083083a 0x7c1f2808d009a 0x287c35940618012 0x38ac017843100be) (w 0x70406a808107c6 0x1843ab87690346 0x13420e80891196 0x7c1f2808d002a)) (q (w 0x1644480050012 0x1da4410839b1081 0xc14002401f802a 0x1c740948720809b) (w 0x10342b5821480bf 0x1e8c33f8c351982 0x242188005008a 0xc0428e80a680c3))) (q (q (w 0x23d40a88b81043e 0x14271838b0622 0x1d8a041c0150346 0x1674014875f0432) (w 0xe6c38e40898012 0x20c04440918e42 0xf841ec8131096a 0x124c0e381e515fe)) (q (w 0x339400f806108ee 0xa42d284310d1e 0x872030c0090b3a 0x2540be846f0446) (w 0x54043809b048e 0x184029408381ae 0x1860048005008a 0x14b444b80831051))))) (q (q (q (q (w 0x68c465851109fa 0x58c2758091002a 0x1142188ce5003e 0xa400a85a5009a) (w 0x18400480050b3a 0x1dc45c987628107 0x169404187110ed2 0x184004859d0052)) (q (w 0x14022800900a6 0x120429a878a80c3 0x20c02c88408107 0xc0c72a4083802a) (w 0x1ec041881b14ca 0x140228e0907c6 0x1e4c25a82568107 0x1ca43928721010e))) (q (q (w 0x1ec00a80830e3a 0x140228e0907c6 0x265c61287628107 0x33dc3e540898e22) (w 0x20c3e387170fa2 0x1ec026859d0112 0x1140308e090102 0x52030c5a5000a)) (q (w 0xdd4028405980b2 0xeb41aa86a28107 0x5404380091a1e 0x9b42608c848113) (w 0x2241c683730d86 0x20f44258cdd0036 0xe243a088f50792 0x10c409781330162)))) (q (q (q (w 0x11405d82e5049e 0xa422d806d0a16 0x18400a80870b3e 0x6e0048005009a) (w 0x16e436b82270a6d 0x100459786750562 0x2262bb8ca30152 0x16446ff809300a1)) (q (w 0x5400d807b0c42 0x167c030804d008a 0x1eec39e401b800a 0xb94218812f186a) (w 0x11400480150176 0x1344158061000a 0x14022881b02f6 0x6c030804d0a9a))) (q (q (w 0x21c00483748037 0x1140bd8091802a 0x150c3948721000a 0x184026801b0e3a) (w 0x295461a401b8b3e 0x1402282e50862 0x1d7c0308009002a 0x1c440028045068a)) (q (w 0x167c3b687630ebe 0xe0c029807a8127 0x1f543e580090802 0x24c00d87c70e2e) (w 0x6e00280450b3e 0x24e02281b70175 0x18400d86e70012 0x11c0284095800a))))))))) (q (q (q (q (q (q (q (q (w 0x1ec70485910222 0x1340028045012a 0x11e00a801b00c2 0x1b9c00480930009) (w 0x2562aa886c8127 0x1402280470115 0x11e00d8061009a 0x11c07d80930369)) (q (w 0x1400d804d008a 0x114059404780c2 0x6c0238e2b000a 0x22200dc061009a) (w 0x164416b8e290c2a 0x2443904047808a 0x142c0148083008e 0x1403680090b3e))) (q (q (w 0xcca023c015010e 0x316c2c8805f0202 0x5402380811192 0x6c030804d008a) (w 0x32a023c0050b3e 0x1402280471206 0x11e00d8061009a 0x1f6407d81e90b21)) (q (w 0x13402280470f8e 0x1400d801500c2 0x14022808f0012 0x11e00d8061009a) (w 0x1c402185230a85 0x1402288cb07c6 0x17c07d859080bf 0x232c00a8061009a)))) (q (q (q (w 0x14022801b008e 0x232c030804d0196 0x14022801b008e 0x6c02388cb00ea) (w 0x14022804d00c2 0x7c2023c5ab0037 0x17e46580151a12 0x9642ee8d590c7d)) (q (w 0x964740809480c3 0x38ac021854301ae 0x13402380150cde 0xf8c040c01b0b4e) (w 0x1ce0398e088107 0x169c37380450106 0xfac02380050036 0x1400d85a7008a))) (q (q (w 0x169c3738073009a 0x11c00d8005008a 0x114023811b00e7 0x2a040c081000a) (w 0x169c07d408385fe 0x11402680810036 0x1cc46583e3000a 0x6e0028045008e)) (q (w 0x6a023c25903e1 0x902002c005029e 0x10f40ab80090512 0x1e0200dc0050012) (w 0x1361d484b50f26 0xa42d3845919ca 0x125c21887a30292 0x1ce004800508a6))))) (q (q (q (q (w 0x26dc1c58b0b1089 0x1f82040c7630fca 0xad45a4408986de 0x8f450a896d09e2) (w 0xe4c3ca8e4110aa 0xe22045c76d0fde 0xd843f080f1083e 0x54739808f802a)) (q (w 0x1cc00a80810b4a 0x2404540918b4a 0x132425c408b802a 0x1544048808a8127) (w 0x16940398e0900f6 0x1f54640814680e7 0x5403987cb0fb6 0x36f200dc5a70036))) (q (q (w 0xb841d9877501d6 0x24002826f1236 0x52467284d080e7 0x2400284530862) (w 0x1cc2ce801a8123 0x19fc02684588037 0x10c467280050f46 0x157c23a404d8012)) (q (w 0x58c02084eb01da 0x12541dd82cd00e7 0x339400f804d021a 0x2421880290256) (w 0x5400d88cb000a 0xaf46f540998b4a 0x23c1158dd10b16 0x1d8a040c0150102)))) (q (q (q (w 0x1ec045808105a2 0x169446585510132 0x31e411a40818036 0x14c3e387d11902) (w 0x2400a80810f96 0x2062ce85a70b4a 0x7ac3f2836f0fdd 0x149c005812f061a)) (q (w 0x3ac55582b305a6 0x1dd42ce80650d06 0x6c040808d0766 0x6e00280090b4a) (w 0x135a032c0890fdd 0x1f1c3e88c8118f2 0x10ec00a40818f96 0x16607280588113))) (q (q (w 0x28a2045c2bd1a11 0x5a400a816506c2 0x16942d3806b0fca 0x167402d406b8036) (w 0x1ae00d806b011f 0x169c00a838b02a1 0x1ac0ac89b70456 0x23c00a801b0b4a)) (q (w 0x78409c406b8036 0x1694097801505fa 0x1da40d1822f04b2 0x3632047c5a5002a) (w 0x21404780e102fe 0x16c6e384d700fe 0x1da43ac81690aa2 0xebc00a81670b4a)))))) (q (q (q (q (q (w 0x230202dc0090036 0x16c185825b0b92 0x24c2d3827f02ca 0x233400483af000a) (w 0x16e03587630036 0x17ac20f84eb0ba5 0x542f283bd1b1a 0x1be412c86210012)) (q (w 0x68c3ac85a702ca 0x540b385a50ed2 0x16c16c847f023e 0x1ac3b1801b02d2) (w 0x39c07586fa80b7 0x73a035c0050012 0x1ac31382ab0002 0x9bc18b81f303da))) (q (q (w 0xebc02d80050012 0x131c06140018036 0x33c2f1827f1c1a 0x6e00280090612) (w 0x1924032835106bd 0x1fb4002801b0fea 0x13a02dc59f0002 0x196097800908ae)) (q (w 0x43f6801b006d 0x1f9402d8065120a 0x16e24d8060806f 0x96403d80e5045d) (w 0x242f1867d0d02 0x1fac0d180010dce 0x19242174061802a 0x43f680610fea)))) (q (q (q (w 0x126c10540619716 0x14186828b08c2 0x1ea03fc0090cb6 0x21606a80e5079e) (w 0xde3f2803700c1 0x20aa030c39b0029 0x1844118e55190a 0x241a884310052)) (q (w 0x37fa047c01b000a 0xf8c00d80150172 0x23e047807b0c42 0x22fc03d83511035) (w 0x211425b822b0046 0x5400d808f00a2 0x1cca047c59f000a 0x24e0438793029a))) (q (q (w 0x37fc04985ab0a99 0x188421d801b002a 0x8c4224093802a 0x1ec00a801b0126) (w 0x8e2cf808f00ca 0x75a032ce2d0029 0x194004800500b6 0xa2c09d8063010a)) (q (w 0x16e37380090cfa 0x61458783d3099d 0x114c218821700c7 0x13bc0048119000a) (w 0x19417c807a80cb 0x10c04a82590346 0x16c00a86e70cde 0x18c2f040658046))))) (q (q (q (q (w 0x114c218814907ea 0x18e0048119000a 0x16c3738065036a 0x126441540658046) (w 0x188c40d8e050a9a 0x17ac25a83ad0032 0x13c2068a2506ce 0x125c21886310d02)) (q (w 0x1b9c08c8015000a 0x39cc6ff40198012 0x6470483e3002a 0x8c02d8065025e) (w 0x178401780f48033 0x5241fa8063025e 0x46432d800508a6 0x1532027c0090dce))) (q (q (w 0x16841f1809500b2 0x1fc027807b1c12 0xdc01186e70032 0x2e400a40198002) (w 0x8e3e0859f0faa 0xde3ea811d0f81 0x382401b807f07d5 0x6402980230dce)) (q (w 0x1d7a00cc0010012 0x30b448383511b72 0x6c7158773096e 0x1d6400a80050eda) (w 0x167c00080190ec6 0x8e1ad80148037 0x8c03a830d0ea9 0x1d5c00d87690c3e)))) (q (q (q (w 0x1f8200cc0010032 0x10c42618061005e 0x6e00280090182 0x1ec23f84d317c9) (w 0xf8c3f787f30036 0x162a00dc7e5126e 0x18419b85e1005e 0x304218822b01da)) (q (w 0x1400480150052 0x209416d806e8047 0x39433780150172 0x10c011807b0b56) (w 0x8c01288448047 0x240a011c01b002a 0x22471e85ab052a 0x6400a801b0046))) (q (q (w 0x16ac109401b8002 0x1f64004805300f6 0x167c00d80190f96 0x8e09180708037) (w 0x7c4012c2f70109 0x1fac0d182590012 0x22c5934037802a 0x96400a88cb03e2)) (q (w 0x4373800907ea 0x1b9c00483f5004a 0x241fa80370002 0x400c88cb0dce) (w 0x11c02140258036 0x543f583e30346 0x39402f403781ca 0x964520804304b2))))))) (q (q (q (q (q (q (w 0xdc46583e30086 0x232c000802500f6 0xa6a012c0190036 0x343c11083b100fa) (w 0x1f4c3e087cd066e 0x8e406f836d1902 0x643ec87cb0f8e 0x1ec00a801b0fa2)) (q (w 0x4004802500a6 0xd8c1d88126806f 0xdc16381f71a1e 0x1f043e687770342) (w 0x38c1b68c810fa6 0x1f2c3e3823901be 0x6c3e880190fb2 0x94029807b002a))) (q (q (w 0x170201bc0010012 0x10842e385850cba 0x1bd420f852b0492 0x1f040aa802d0dbe) (w 0x1f4448887d90f96 0x1ec00c80810caa 0x1b9c00a802500a6 0x10c13580090036)) (q (w 0xb1c08b402d8002 0x1f3401b802d0596 0x320400087d30f82 0x1f1c11c80df01c6) (w 0x1f4400c87d90f96 0x14c03d80150036 0x1f441ef8009004a 0x24029807b0036)))) (q (q (q (w 0x11f4558402d804a 0x5ac29d40378012 0x7340c880a70156 0xd400a81b9142e) (w 0x365401b4047800a 0x2bac18780d2806f 0x14004842d093a 0xedc32a8108809f)) (q (w 0xcc1bb804f059a 0xd4023803701aa 0xacc1fc86f516fa 0x14b45d983ab14b2) (w 0x1f2c3738005002a 0x244403d87d10fb2 0x1784277826b00a6 0x17401780090086))) (q (q (w 0x643e080010036 0x232c1f1802d004a 0x1232012c0190036 0x10ec07280430046) (w 0x1ec1f580150072 0x1b9c0048025037a 0x6400d88cb0002 0x37cc05780148037)) (q (w 0x1d5c00a804304b2 0x247c3ac8001074e 0x6c3b8811f0eae 0x4cc39840198032) (w 0xdf46de81e10037 0xb8402a80eb033e 0x21c13780051236 0x8e004808d002a))))) (q (q (q (q (w 0x1407780d90c4d 0x1f8a012c00904de 0x2da016c7f30c26 0x94462802d0042) (w 0x6241f282e50046 0x54004808d04ba 0x17da010c0190002 0x1b34377821f00ce)) (q (w 0x78402b81fd1912 0x6c00a80050012 0x246c17080550506 0x24046826f000a) (w 0xe9c3b8401b8eb2 0x1db46e380688047 0x8c2cf8e10804b 0x2341f28771004a))) (q (q (w 0x6c12e80150012 0x6401087590ec6 0xc3c13e40198002 0x6e00c8001075e) (w 0x622010c5c30031 0x59c31080150036 0xea00dc01902d2 0x40b3801b0042)) (q (w 0x1aa00dc01902d2 0x189c342810f12fe 0x5cc0b0819f043e 0x7840028009002a) (w 0xa1c16e86868047 0x9740b680050012 0x8400c80010036 0x8c0438e028003)))) (q (q (q (w 0x6c04683170002 0x640a283af119a 0xc14000c009002a 0x125c11b80628033) (w 0x400280090606 0xbfc669401b8032 0x140008b550602 0x6400d81bd0043)) (q (w 0x10c20d40238012 0x377c1808e770192 0x189417682ff178a 0x96002800102e2) (w 0x102008c0110001 0x2d5418080110106 0xb600280010012 0xfc05e8303012d))) (q (q (w 0xbfc18080110092 0x11400480fd0082 0x46002800102e2 0x8c03d80250059) (w 0x16941728019008a 0x3ae2011c001002a 0x19bc7158dff07fa 0x6403b8025802a)) (q (w 0x11403d851b00da 0x1694015801b0002 0x6e000859f0046 0x941f180031205) (w 0x6f45ca81870266 0x6402280050862 0x28342d282e500da 0x167c011851b002a)))))) (q (q (q (q (q (w 0xe00d80090002 0x14403881791d71 0x1ec00c83e30a9a 0x9600080451192) (w 0x232401282970995 0x1b4011801b0006 0x6400080450b4a 0x32402c8d048007)) (q (w 0xc04611807b1c12 0xd1c6ef804b05fe 0xc02282ed0122 0x6e002800102e2) (w 0xd4086848b15fd 0xa4020804d0ac2 0x10c4095859d19ca 0xc00c8009001e))) (q (q (w 0x6c002800102e2 0x24139818e8047 0x4841d28548804b 0x540df802703be) (w 0x9e0008045000a 0x92c0138e611839 0x1c01a81030016 0x1e002800102e2)) (q (w 0xbfc00380250021 0x6c01180010602 0x3402005c0190006 0x3b1c64e8d051c36) (w 0xc041718bd107de 0xc0058baf017e 0x1ec00d800502e2 0x2e00080450046)))) (q (q (q (w 0xbb417f80311c59 0x460008005002a 0x6400080450285 0x6f403d88cb07c6) (w 0x140b880110037 0x2400186e7013a 0x402280190016 0x4654680788017)) (q (w 0x1f1c37a84b10fa1 0x1ec10480110eae 0x1674048803d0a36 0x402283030056) (w 0x5400580030032 0x3394039801e8047 0x14c218812b0052 0x640028009001e))) (q (q (w 0xc01188cb002a 0x42007c001008a 0x2c18c851b0606 0x4940018001002a) (w 0xc640118019007a 0x54005800f00f6 0x62c0018001008a 0x3e2ce80010016)) (q (w 0x18c01e8e09052d 0x2c00c80450606 0x3c03680030dce 0xc373801b0002) (w 0x11400c800f0012 0x8403140038002 0x2e00c80010606 0x169c005896502c5))))) (q (q (q (q (w 0xc01780190012 0x34044d087a08017 0xc04698806d1c26 0xbb42d38ddf05fe) (w 0x40b880030032 0x16ac001400f800a 0x6e2d380028023 0x9ac10b8301000d)) (q (w 0x641f1800109de 0x3c4648003005e 0x6c0058001008a 0x4c40c340078022) (w 0x542f082cf07ea 0x10c42d380d10012 0x1601780050012 0x2546ff88c701f5))) (q (q (w 0x11400a8eb91c56 0x16ac70483e30002 0x1400380190b4e 0x600080450006) (w 0x600085a10005 0x340004003869e 0x1e1a68000800b 0x2004c3490001)) (q (w 0x5c000400b8026 0x3e1a58000801b 0x4bc40086dd0711 0x3400280070966) (w 0x16ec00780010016 0x343ae86cf0ff2 0x46000800b000a 0x18043e24013848a)))) (q (q (q (w 0x1c30b861f002b 0x17ca00bc0010006 0x23fc4de84b50dba 0x440080c7042e) (w 0x3c005800d000a 0x1fe4400840107c6 0x4c40380170d9e 0x2c00080110eba)) (q (w 0x18c2007c00d000a 0x1674008c01d0fe2 0x200400788ff096a 0x400487fd02d2) (w 0xa6418289c48027 0xa2c337801301ca 0x9743e28217003a 0x3c2ce804304b2))) (q (q (w 0x3400380010eba 0x4e001800b000a 0x431086190029 0x201a00ac003000e) (w 0x400780170b3e 0x42007c01307c6 0x5a447f85a7096a 0x3c00488010ffa)) (q (w 0x169c00740098002 0x5c2d588068023 0x4007800907c6 0xa2c12c83528013) (w 0x85c00e8043060a 0x426f80110f8a 0x2c0038003000a 0x1d741f1800f001a)))))))) (w 0x8009002a 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h79 h93 h94 h95 h109 h111 h112 h123 h125 h128 h143
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577227 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4086 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1114 82),Z2019,Z2998⟩,⟨⟨Z317,Z4167,Z317,Z317⟩,(R u94 (R u82 Z1319 82) 94),Z2230,(R u63 Z3267 63)⟩,⟨Z585,(R u94 (R u93 Z1528 93) 94),(R u34 (R u18 Z2561 18) 34),Z3911⟩,⟨(R u82 (R u65 Z859 65) 82),Z1790,Z2768,Z3994⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4108,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1184,Z2067,(R u63 Z3037 63)⟩,⟨(R Z378 u136 136),Z1370,(R Z2275 u112 112),Z3491⟩,⟨Z616,(R u63 Z1560 63),(R u119 Z2632 119),(R Z3931 u112 112)⟩,⟨Z924,(R u98 Z1837 98),(R u127 (R u119 Z2840 119) 127),Z4016⟩⟩,⟨⟨⟨Z185,(R Z4135 u112 112),Z185,Z185⟩,Z1215,(R u34 Z2128 34),(R Z3121 u123 123)⟩,⟨(R u65 Z449 65),Z1403,Z2348,Z3642⟩,⟨(R u94 Z717 94),(R u34 (R u1 Z1663 1) 34),Z2690,(R Z3952 u112 112)⟩,⟨Z970,(R u109 Z1892 109),(R u119 Z2889 119),Z4035⟩⟩,⟨⟨⟨Z244,Z4151,Z244,Z244⟩,(R Z1260 u29 29),(R Z2193 u171 171),(R u94 Z3222 94)⟩,⟨Z528,Z1430,(R Z2456 u176 176),Z3854⟩,⟨Z793,(R u98 Z1740 98),(R (R Z2722 u55 55) u181 181),(R Z3970 u79 79)⟩,⟨Z1023,(R u98 Z1949 98),(R (R Z2959 u123 123) u125 125),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4093,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,Z2026,Z3015⟩,⟨Z329,(R u82 Z1328 82),Z2240,(R u63 Z3271 63)⟩,⟨Z595,(R u94 (R u93 Z1533 93) 94),(R u98 (R u82 Z2587 82) 98),Z3915⟩,⟨(R u18 (R Z900 u2 2) 18),Z1796,Z2787,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4112,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1190,Z2093,Z3091⟩,⟨Z403,(R (R Z1389 u95 95) u123 123),(R u109 Z2320 109),Z3517⟩,⟨(R u109 Z651 109),(R u63 Z1572 63),(R Z2644 u123 123),Z3936⟩,⟨Z949,(R u98 Z1841 98),(R u127 (R u119 Z2847 119) 127),Z4021⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4139 u112 112),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1224,(R u98 Z2148 98),(R u63 Z3126 63)⟩,⟨Z471,Z1411,(R u109 Z2364 109),Z3665⟩,⟨Z779,(R u98 (R u65 Z1689 65) 98),Z2694,Z3957⟩,⟨(R u18 Z983 18),Z1905,Z2912,Z4039⟩⟩,⟨⟨⟨Z283,Z4155,Z283,Z283⟩,(R u93 Z1267 93),Z2205,(R u63 Z3233 63)⟩,⟨Z542,Z1437,(R Z2461 u176 176),Z3868⟩,⟨Z797,Z1751,Z2736,(R Z3975 u79 79)⟩,⟨(R u93 Z1051 93),(R (R Z1982 u55 55) u167 167),(R (R Z2964 u123 123) u125 125),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4097,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1154 u55 55) u151 151),Z2043,(R u63 Z3023 63)⟩,⟨Z342,(R u82 Z1334 82),Z2253,Z3317⟩,⟨Z600,(R u94 Z1538 94),(R (R Z2616 u55 55) u179 179),(R Z3919 u79 79)⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),Z2794,Z4007⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4118,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1200,(R u109 Z2102 109),(R Z3096 u188 188)⟩,⟨(R u1 Z426 1),(R (R Z1393 u95 95) u123 123),(R (R u109 Z2327 109) u125 125),Z3587⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z1629 u30 30) u160 160),Z2654,(R Z3940 u79 79)⟩,⟨Z960,Z1868,(R u119 Z2855 119),Z4026⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4143,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1228,(R u98 Z2157 98),Z3183⟩,⟨Z498,Z1421,(R u63 Z2388 63),Z3773⟩,⟨Z783,(R u34 (R Z1729 u2 2) 34),Z2700,(R Z3961 u79 79)⟩,⟨(R u82 Z999 82),(R u98 Z1932 98),Z2932,Z4044⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4159,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1277,(R (R Z2219 u111 111) u123 123),(R u63 Z3239 63)⟩,⟨Z554,Z1441,Z2513,Z3899⟩,⟨Z820,Z1769,Z2745,(R Z3979 u79 79)⟩,⟨(R u93 Z1064 93),(R u119 Z1987 119),Z2972,Z4076⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4103,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u119 Z1168 119),Z2056,(R u63 Z3030 63)⟩,⟨(R Z351 u79 79),(R Z1364 u155 155),Z2265,Z3327⟩,⟨Z612,(R u94 Z1542 94),Z2623,Z3925⟩,⟨(R u82 Z912 82),(R u98 Z1827 98),Z2804,Z4011⟩⟩,⟨⟨⟨Z174,Z4122,Z174,Z174⟩,Z1211,Z2114,Z3117⟩,⟨(R u65 Z441 65),Z1398,Z2342,Z3635⟩,⟨(R u94 Z711 94),(R u94 Z1643 94),Z2673,Z3946⟩,⟨Z965,Z1882,(R (R Z2883 u55 55) u184 184),Z4030⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4147,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1235,(R u98 Z2163 98),(R (R Z3200 u30 30) u190 190)⟩,⟨Z519,Z1426,(R u63 Z2401 63),Z3813⟩,⟨Z787,(R u98 Z1735 98),Z2710,(R Z3966 u79 79)⟩,⟨(R u82 Z1010 82),(R u98 Z1942 98),(R Z2938 u185 185),Z4048⟩⟩,⟨⟨⟨Z310,Z4163,Z310,Z310⟩,(R u18 Z1297 18),Z2224,(R u63 Z3246 63)⟩,⟨(R Z561 u79 79),(R u94 (R u93 Z1481 93) 94),Z2539,Z3905⟩,⟨(R u18 (R u1 Z833 1) 18),Z1780,Z2756,Z3984⟩,⟨(R u18 Z1077 18),Z2011,Z2992,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4090,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u94 (R u82 Z1119 82) 94),Z2020,Z3003⟩,⟨Z318,(R u82 Z1322 82),Z2233,(R u63 Z3268 63)⟩,⟨(R Z588 u140 140),(R u94 (R u93 Z1529 93) 94),(R u98 (R u82 Z2577 82) 98),Z3912⟩,⟨(R u82 (R u65 Z862 65) 82),Z1792,Z2778,Z3995⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4109,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1186,Z2080,Z3042⟩,⟨Z400,Z1375,(R u109 Z2307 109),Z3493⟩,⟨Z617,(R u63 Z1562 63),(R u119 Z2633 119),Z3933⟩,⟨Z935,(R u98 Z1838 98),(R u127 (R u119 Z2841 119) 127),Z4017⟩⟩,⟨⟨⟨Z186,(R Z4136 u112 112),Z186,Z186⟩,Z1216,(R u34 Z2134 34),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u65 Z450 65),Z1404,(R u109 Z2361 109),Z3644⟩,⟨Z719,(R u34 (R u1 Z1666 1) 34),Z2691,Z3954⟩,⟨(R u18 Z972 18),(R u109 Z1893 109),(R u119 Z2891 119),Z4036⟩⟩,⟨⟨⟨Z247,Z4152,Z247,Z247⟩,(R u93 Z1262 93),(R Z2195 u171 171),(R u94 Z3223 94)⟩,⟨Z530,Z1432,(R Z2458 u176 176),Z3855⟩,⟨Z794,(R u98 Z1742 98),(R (R Z2724 u55 55) u181 181),(R (R Z3972 u79 79) u112 112)⟩,⟨Z1027,(R u98 Z1950 98),(R (R Z2960 u123 123) u125 125),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4094,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1130,Z2028,Z3016⟩,⟨Z330,(R u82 Z1329 82),Z2241,(R u63 Z3272 63)⟩,⟨Z597,(R u94 (R u93 Z1534 93) 94),Z2594,Z3916⟩,⟨(R u82 Z901 82),Z1799,Z2788,Z4004⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4113,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1191,Z2094,(R Z3092 u188 188)⟩,⟨Z404,(R (R Z1390 u95 95) u123 123),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3547⟩,⟨(R u93 Z652 93),(R u63 Z1573 63),Z2647,Z3937⟩,⟨Z951,Z1850,(R u127 (R u119 Z2849 119) 127),Z4022⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4140 u112 112),(R Z193 u66 66),(R Z193 u66 66)⟩,Z1225,(R u98 Z2151 98),(R u63 Z3135 63)⟩,⟨Z486,Z1412,(R u109 Z2365 109),Z3703⟩,⟨Z780,(R u98 (R u65 Z1692 65) 98),Z2695,Z3958⟩,⟨(R u18 Z985 18),(R u34 Z1910 34),Z2919,(R Z4041 u112 112)⟩⟩,⟨⟨⟨Z287,Z4156,Z287,Z287⟩,(R u93 Z1268 93),Z2211,(R u63 Z3235 63)⟩,⟨Z546,Z1438,Z2488,Z3895⟩,⟨Z814,Z1752,(R u119 Z2738 119),(R Z3976 u79 79)⟩,⟨(R u93 Z1057 93),(R (R Z1983 u55 55) u167 167),Z2965,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4098,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1155 u55 55) u151 151),Z2044,(R u63 Z3024 63)⟩,⟨Z345,Z1341,Z2257,Z3319⟩,⟨Z607,(R u94 Z1539 94),(R (R Z2619 u55 55) u179 179),Z3921⟩,⟨(R u82 Z907 82),(R u34 Z1803 34),Z2795,Z4008⟩⟩,⟨⟨⟨Z139,Z4119,Z139,Z139⟩,Z1202,(R u109 Z2103 109),Z3111⟩,⟨(R u65 Z434 65),Z1394,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3613⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z1630 u30 30) u160 160),Z2664,Z3942⟩,⟨Z961,(R Z1874 u45 45),Z2859,Z4027⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4144,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1230,(R u98 Z2158 98),Z3185⟩,⟨(R Z510 u66 66),Z1423,(R u63 Z2390 63),Z3774⟩,⟨Z784,(R u98 Z1730 98),Z2705,(R Z3962 u79 79)⟩,⟨(R u82 Z1000 82),(R u98 Z1936 98),(R Z2933 u185 185),Z4045⟩⟩,⟨⟨⟨Z300,Z4160,Z300,Z300⟩,(R u93 Z1280 93),(R (R Z2221 u111 111) u123 123),(R u63 Z3240 63)⟩,⟨Z558,Z1446,Z2525,Z3900⟩,⟨(R (R Z825 u79 79) u112 112),Z1770,(R Z2751 u125 125),(R Z3980 u79 79)⟩,⟨(R u93 Z1069 93),(R u119 Z1990 119),Z2977,Z4077⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4105 u112 112),Z88,Z88⟩,(R u119 Z1171 119),(R Z2058 u112 112),(R u63 Z3031 63)⟩,⟨(R Z352 u79 79),(R Z1366 u155 155),Z2269,Z3328⟩,⟨Z613,(R u94 Z1545 94),(R u119 Z2626 119),Z3927⟩,⟨(R u82 Z914 82),(R u98 Z1828 98),Z2805,Z4012⟩⟩,⟨⟨⟨Z175,Z4123,Z175,Z175⟩,Z1212,Z2117,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u65 Z443 65),Z1400,Z2343,Z3637⟩,⟨(R u94 Z713 94),(R u94 Z1644 94),Z2678,Z3948⟩,⟨Z966,(R u109 Z1886 109),(R (R Z2884 u55 55) u184 184),Z4031⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4148,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1239,Z2170,(R (R Z3201 u30 30) u190 190)⟩,⟨Z522,Z1427,(R u63 Z2402 63),Z3816⟩,⟨Z789,(R u98 Z1736 98),Z2717,(R Z3967 u79 79)⟩,⟨(R u82 Z1011 82),(R u98 Z1943 98),Z2947,Z4049⟩⟩,⟨⟨⟨Z314,Z4164,Z314,Z314⟩,(R u18 Z1302 18),Z2227,(R (R u63 (R Z3247 u55 55) 63) u191 191)⟩,⟨(R Z563 u79 79),(R u93 Z1490 93),(R u34 (R u18 Z2551 18) 34),Z3906⟩,⟨(R u18 (R u1 Z836 1) 18),Z1781,Z2757,Z3987⟩,⟨(R u18 Z1089 18),Z2013,Z2994,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4091,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u94 (R u82 Z1120 82) 94),Z2021,Z3004⟩,⟨Z319,(R u82 Z1323 82),Z2235,(R u63 Z3269 63)⟩,⟨(R Z590 u140 140),(R u94 (R u93 Z1530 93) 94),(R u98 (R u82 Z2583 82) 98),Z3913⟩,⟨(R u82 (R u65 Z864 65) 82),Z1794,Z2781,Z3996⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4110,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1187,(R Z2089 u45 45),Z3071⟩,⟨Z401,Z1381,(R u109 Z2309 109),Z3495⟩,⟨Z618,(R u63 Z1563 63),Z2636,Z3934⟩,⟨Z936,(R u98 Z1839 98),(R u127 (R u119 Z2843 119) 127),Z4019⟩⟩,⟨⟨⟨Z187,(R Z4137 u112 112),Z187,Z187⟩,Z1222,(R u34 Z2135 34),(R Z3123 u128 128)⟩,⟨(R u65 Z452 65),Z1406,(R u109 Z2362 109),Z3651⟩,⟨Z777,(R u34 (R u1 Z1668 1) 34),Z2692,Z3955⟩,⟨(R u18 Z973 18),(R u109 Z1898 109),(R u119 Z2892 119),Z4037⟩⟩,⟨⟨⟨Z275,Z4153,Z275,Z275⟩,Z1264,(R Z2196 u171 171),(R (R Z3224 u125 125) u128 128)⟩,⟨Z531,Z1433,(R Z2459 u176 176),Z3856⟩,⟨Z795,(R u98 (R Z1745 u66 66) 98),(R u119 Z2727 119),(R Z3973 u79 79)⟩,⟨Z1039,Z1958,(R (R Z2961 u123 123) u125 125),(R Z4070 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4095,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1151 u55 55) u151 151),Z2031,Z3017⟩,⟨Z332,(R u94 (R u82 Z1331 82) 94),Z2242,(R u63 Z3273 63)⟩,⟨Z598,(R u94 (R u93 Z1535 93) 94),Z2604,Z3917⟩,⟨(R u82 Z902 82),(R u34 Z1800 34),Z2789,Z4005⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4115 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1192,(R u109 Z2096 109),(R Z3093 u188 188)⟩,⟨Z405,(R Z1391 u123 123),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3559⟩,⟨(R u109 Z653 109),Z1606,Z2652,Z3938⟩,⟨Z952,Z1852,(R u127 (R u119 Z2850 119) 127),Z4023⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4141,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1226,(R u98 Z2152 98),Z3177⟩,⟨Z489,Z1413,Z2375,Z3756⟩,⟨Z781,(R u98 (R u65 Z1694 65) 98),Z2696,Z3959⟩,⟨(R u82 Z997 82),(R u34 Z1916 34),Z2930,Z4042⟩⟩,⟨⟨⟨Z288,Z4157,Z288,Z288⟩,(R u93 Z1273 93),(R (R Z2217 u111 111) u123 123),(R u63 Z3236 63)⟩,⟨Z547,Z1439,Z2499,Z3896⟩,⟨Z815,Z1763,(R u119 Z2739 119),(R Z3977 u79 79)⟩,⟨(R u93 Z1058 93),(R (R Z1984 u55 55) u167 167),Z2966,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4100,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u119 Z1159 119),Z2047,(R u63 Z3025 63)⟩,⟨(R Z348 u79 79),Z1350,Z2258,Z3324⟩,⟨Z610,(R u94 Z1540 94),(R (R Z2620 u55 55) u179 179),Z3922⟩,⟨(R u82 Z909 82),(R u34 Z1813 34),Z2799,Z4009⟩⟩,⟨⟨⟨Z172,Z4120,Z172,Z172⟩,Z1208,Z2106,Z3112⟩,⟨(R u65 Z437 65),Z1395,Z2329,Z3632⟩,⟨Z671,(R Z1631 u160 160),Z2670,Z3943⟩,⟨Z963,(R Z1877 u45 45),(R (R Z2880 u55 55) u184 184),Z4028⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4145,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1232,(R u98 Z2160 98),(R Z3198 u190 190)⟩,⟨Z512,Z1424,(R u63 Z2392 63),Z3794⟩,⟨Z785,(R u98 Z1731 98),Z2708,(R Z3963 u79 79)⟩,⟨(R u82 Z1007 82),(R u98 Z1937 98),(R Z2934 u185 185),Z4046⟩⟩,⟨⟨⟨Z308,Z4161,Z308,Z308⟩,Z1285,(R (R Z2222 u111 111) u123 123),(R u63 Z3242 63)⟩,⟨(R Z559 u79 79),(R u94 (R u93 Z1478 93) 94),Z2537,Z3901⟩,⟨(R (R Z826 u79 79) u112 112),Z1777,Z2753,Z3982⟩,⟨Z1072,(R u119 Z1996 119),Z2978,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4106,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1176 u95 95),(R Z2059 u112 112),(R u63 Z3035 63)⟩,⟨Z353,(R Z1367 u155 155),(R Z2270 u112 112),Z3488⟩,⟨Z614,(R u94 Z1546 94),(R u119 Z2627 119),Z3928⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1829 98),(R u127 (R u119 Z2834 119) 127),Z4014⟩⟩,⟨⟨⟨Z176,(R Z4133 u112 112),Z176,Z176⟩,Z1213,(R u34 Z2122 34),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u65 Z446 65),Z1401,Z2344,Z3639⟩,⟨(R u94 Z714 94),(R u94 Z1646 94),Z2681,Z3949⟩,⟨Z967,(R u109 Z1887 109),(R u119 Z2886 119),Z4032⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4149,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1245,Z2178,Z3220⟩,⟨Z524,Z1428,Z2440,Z3823⟩,⟨Z790,(R u98 Z1737 98),Z2718,(R Z3968 u79 79)⟩,⟨(R u82 Z1012 82),(R u98 Z1944 98),Z2948,Z4065⟩⟩,⟨⟨⟨Z315,Z4165,Z315,Z315⟩,(R u18 Z1303 18),Z2228,(R u63 Z3265 63)⟩,⟨(R Z564 u79 79),(R (R (R u93 Z1499 93) u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3907⟩,⟨(R u18 (R u1 Z838 1) 18),Z1782,Z2762,Z3988⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2014,Z2995,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4092,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1121 82),Z2025,Z3007⟩,⟨Z320,(R u94 (R u82 Z1325 82) 94),Z2236,(R u63 Z3270 63)⟩,⟨Z593,(R u94 (R u93 Z1532 93) 94),(R u98 (R u82 Z2586 82) 98),Z3914⟩,⟨(R u82 (R u65 Z866 65) 82),Z1795,Z2782,(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4111,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1189,(R u109 Z2091 109),Z3085⟩,⟨Z402,(R Z1388 u95 95),(R u109 Z2311 109),Z3496⟩,⟨(R u93 Z650 93),(R u63 Z1571 63),(R u119 Z2639 119),Z3935⟩,⟨Z948,(R u98 Z1840 98),(R u127 (R u119 Z2846 119) 127),Z4020⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4138 u112 112),(R Z189 u66 66),(R Z189 u66 66)⟩,Z1223,(R u98 Z2145 98),(R u63 Z3125 63)⟩,⟨Z455,Z1407,(R u109 Z2363 109),Z3661⟩,⟨Z778,(R u34 (R u1 Z1669 1) 34),Z2693,Z3956⟩,⟨(R u18 Z974 18),Z1901,(R Z2911 u128 128),Z4038⟩⟩,⟨⟨⟨Z277,Z4154,Z277,Z277⟩,Z1265,Z2200,(R u63 Z3232 63)⟩,⟨Z541,Z1436,(R Z2460 u176 176),Z3866⟩,⟨Z796,Z1746,(R u119 Z2729 119),(R Z3974 u79 79)⟩,⟨(R Z1048 u29 29),(R (R Z1979 u55 55) u167 167),(R Z2963 u125 125),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4096,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1153 u55 55) u151 151),Z2041,(R u63 Z3019 63)⟩,⟨Z333,(R u94 (R u82 Z1332 82) 94),Z2252,(R u63 Z3274 63)⟩,⟨Z599,(R u94 (R u93 Z1536 93) 94),(R (R Z2615 u55 55) u179 179),Z3918⟩,⟨(R u82 Z903 82),(R u34 Z1801 34),Z2793,Z4006⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4117,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1197,(R u109 Z2097 109),(R Z3094 u188 188)⟩,⟨Z406,(R (R Z1392 u95 95) u123 123),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3560⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z1628 u30 30) u160 160),Z2653,Z3939⟩,⟨Z953,Z1855,(R u127 (R u119 Z2852 119) 127),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4142,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1227,(R u98 Z2154 98),Z3182⟩,⟨Z497,Z1420,(R Z2381 u112 112),Z3765⟩,⟨Z782,(R u98 (R u65 Z1695 65) 98),Z2699,Z3960⟩,⟨(R u82 Z998 82),(R u34 Z1922 34),Z2931,Z4043⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4158,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u93 Z1274 93),(R Z2218 u111 111),(R u63 Z3237 63)⟩,⟨Z548,Z1440,Z2512,(R Z3897 u79 79)⟩,⟨Z817,Z1768,(R u119 Z2742 119),(R Z3978 u79 79)⟩,⟨(R u93 Z1063 93),Z1985,Z2971,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4102,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u119 Z1165 119),Z2053,(R u63 Z3029 63)⟩,⟨(R Z350 u79 79),(R Z1363 u155 155),Z2259,Z3325⟩,⟨Z611,(R u94 Z1541 94),(R u119 Z2621 119),Z3923⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),Z2802,Z4010⟩⟩,⟨⟨⟨Z173,Z4121,Z173,Z173⟩,Z1210,(R u109 Z2109 109),Z3113⟩,⟨(R u65 Z440 65),Z1397,Z2341,Z3633⟩,⟨(R (R Z694 u30 30) u142 142),(R (R Z1632 u30 30) u160 160),Z2671,Z3944⟩,⟨Z964,(R u109 Z1880 109),(R (R Z2881 u55 55) u184 184),Z4029⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4146,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1233,(R u98 Z2161 98),(R (R Z3199 u30 30) u190 190)⟩,⟨Z518,Z1425,(R u63 Z2399 63),Z3799⟩,⟨Z786,(R u98 Z1732 98),Z2709,(R Z3964 u79 79)⟩,⟨(R u82 Z1009 82),(R u98 Z1938 98),(R Z2935 u185 185),Z4047⟩⟩,⟨⟨⟨Z309,Z4162,Z309,Z309⟩,(R u18 Z1290 18),Z2223,(R u63 Z3243 63)⟩,⟨(R Z560 u79 79),(R u94 (R u93 Z1479 93) 94),Z2538,Z3903⟩,⟨(R (R Z827 u79 79) u112 112),Z1779,Z2755,Z3983⟩,⟨Z1076,(R Z2006 u111 111),Z2990,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4107,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1182,Z2064,(R u63 Z3036 63)⟩,⟨(R Z377 u136 136),Z1369,(R Z2271 u112 112),Z3489⟩,⟨Z615,(R u94 Z1552 94),Z2630,Z3929⟩,⟨Z917,(R u98 Z1836 98),(R u127 (R u119 Z2837 119) 127),Z4015⟩⟩,⟨⟨⟨Z184,(R Z4134 u112 112),Z184,Z184⟩,Z1214,(R u34 Z2125 34),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u65 Z447 65),Z1402,Z2345,Z3641⟩,⟨(R u94 Z716 94),(R (R Z1657 u95 95) u128 128),Z2682,Z3950⟩,⟨Z969,Z1888,(R u119 Z2888 119),Z4033⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4150,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1251,(R Z2191 u171 171),(R u94 Z3221 94)⟩,⟨Z525,Z1429,Z2448,Z3848⟩,⟨Z792,(R u98 Z1739 98),(R (R Z2721 u55 55) u181 181),(R Z3969 u79 79)⟩,⟨Z1021,(R u98 Z1948 98),Z2958,Z4066⟩⟩,⟨⟨⟨Z316,Z4166,Z316,Z316⟩,(R u82 Z1316 82),Z2229,(R u63 Z3266 63)⟩,⟨Z565,(R u94 (R u93 Z1527 93) 94),(R u34 (R u18 Z2560 18) 34),(R Z3909 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1789,Z2767,Z3992⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2016,Z2997,(R Z4085 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
