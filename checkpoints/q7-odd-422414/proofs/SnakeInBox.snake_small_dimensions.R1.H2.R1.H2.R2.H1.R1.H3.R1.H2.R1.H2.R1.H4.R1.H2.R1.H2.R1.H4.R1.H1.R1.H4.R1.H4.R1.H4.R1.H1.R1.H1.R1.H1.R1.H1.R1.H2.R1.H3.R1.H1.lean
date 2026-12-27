import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2526919 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 131956025983066) (lf 141838208024582) (lf 141838208024582)) (lf 62125695639569) (lf 118761685827734) (lf 1925339)) (node (lf 114908697059465) (lf 66524279136297) (lf 105181121517887267174711324) (lf 3326259)) (node (lf 10404368996933625331722) (lf 127008023060679) (lf 1908841) (lf 3391851)) (node (lf 1035927981531652230) (lf 7583965201) (lf 132506789224625) (lf 126454038577176))) (node (node (node (lf 13355901063) (lf 136355146301546) (lf 13355901063) (lf 13355901063)) (lf 63225610002451) (lf 123709622509781) (lf 139104664395965)) (node (lf 10403111059) (lf 33539064422427) (lf 9298167940976811278492) (lf 3547567)) (node (lf 51131384602653) (lf 14027399305) (lf 136905372803241) (lf 3359091)) (node (lf 32438747488267) (lf 63227757764691) (lf 134706483716307) (lf 138548935098396))) (node (node (lf 13624270987) (lf 4094107701) (lf 9150593986187843240136) (lf 3326211)) (node (lf 47832446984211) (lf 68723570860085) (lf 106390194929471084095471648) (lf 3359063)) (node (lf 10335993998) (lf 128656552321162) (lf 15772442795) (lf 3219847)) (node (lf 1417261) (lf 1089988771796639890) (lf 139104933028083) (lf 136351656640566))) (node (node (lf 3154255887) (lf 11437260579666835947542) (lf 120410684874907) (lf 3178789)) (node (lf 1253401) (lf 4228309039) (lf 16242262243) (lf 3440993)) (node (lf 30239724199943) (lf 15906480269) (lf 139104396091597) (lf 117657408552976)) (node (lf 11142112670088899674150) (lf 14832803989) (lf 136905641238745) (lf 1917034)))) (node (node (node (node (lf 9799024774) (lf 126458870415456) (lf 9799024774) (lf 9799024774)) (lf 97318524493969) (lf 48934106603545) (lf 2072701)) (node (lf 936845489248256136) (lf 101717107974297) (lf 123709890977949) (lf 3473719)) (node (lf 14698127515) (lf 126457260597382) (lf 66527500755017) (lf 3539307)) (node (lf 7046832169) (lf 62128917192721) (lf 132506990543024) (lf 136349643374616))) (node (node (node (lf 900812294115631238) (lf 138554572243056) (lf 900812294115631238) (lf 900812294115631238)) (lf 100617462112403) (lf 136904298930391) (lf 778303)) (node (lf 14161240211) (lf 11584834534455803985946) (lf 794719) (lf 3293509)) (node (lf 846763051944411276) (lf 1663051) (lf 1117024664621220008) (lf 3506547)) (node (lf 10994520702001000833034) (lf 50033618214931) (lf 16309182643) (lf 126455514972206))) (node (node (lf 7453250302387237781643) (lf 16443154611) (lf 1794139) (lf 3514795)) (node (lf 10268893319) (lf 68723570810909) (lf 15101296856) (lf 3490135)) (node (lf 53328528744465) (lf 6241755211) (lf 62129722712141) (lf 3359103)) (node (lf 7315365933) (lf 6241820755) (lf 139104933028021) (lf 119859250413626))) (node (node (lf 96216999387275) (lf 101717107957911) (lf 1810525) (lf 3309861)) (node (lf 119309428007061) (lf 1679561) (lf 56631493189671) (lf 3309923)) (node (lf 10846928735012546469894) (lf 1504253957957566478) (lf 1080994218401956012) (lf 128652524994576)) (node (lf 97318524510375) (lf 48934106488855) (lf 136905574121688) (lf 2064508)))) (node (node (node (node (lf 2617434119) (lf 136354475212896) (lf 2617434119) (lf 2617434119)) (lf 797232803100295312) (lf 48934106505241) (lf 68726792364093)) (node (lf 3422740499) (lf 136901614297241) (lf 139103322218701) (lf 3359035)) (node (lf 12550627467) (lf 5973352521) (lf 13282196222757367775272) (lf 3342701)) (node (lf 15637749927) (lf 132506252353737) (lf 64329148555347) (lf 1277980))) (node (node (lf 5033287691) (lf 133603213631667) (lf 136903762043033) (lf 8658067553)) (node (lf 99516339658901) (lf 12685107371) (lf 1843297) (lf 3342667)) (node (lf 8117414155484147122316) (lf 7181393995) (lf 1630362445917470794) (lf 3309941)) (node (lf 102815948431499) (lf 12470512453668838203410) (lf 66528306159701) (lf 1490998))) (node (node (lf 112710479093899) (lf 12685058197) (lf 50033349713947) (lf 3375377)) (node (lf 12282159251) (lf 103916399599773) (lf 1859683) (lf 3440987)) (node (lf 1417385) (lf 7315628109) (lf 68727060930637) (lf 3473791)) (node (lf 12685025453) (lf 14564368595) (lf 1135041812513849524) (lf 131953878499386))) (node (node (lf 11745222791) (lf 101167352135846) (lf 53332555816989) (lf 3359023)) (node (lf 972878684850667668) (lf 1630279) (lf 1612345298024710182) (lf 3424615)) (node (lf 127005875314855) (lf 6510223437) (lf 62129722695761) (lf 138548129792016)) (node (lf 96768768688294) (lf 12617996333166656798742) (lf 1121530463204868280) (lf 128657222615126)))) (node (node (node (node (lf 10134610055) (lf 133056342933606) (lf 10134610055) (lf 10134610055)) (lf 63225878454323) (lf 66526963769417) (lf 14020102025498287898684)) (node (lf 10134659219) (lf 1116994424628740248) (lf 139103053652125) (lf 3522875)) (node (lf 1286173) (lf 14564270279) (lf 132506789404841) (lf 3441009)) (node (lf 15637881001) (lf 1008921229187940496) (lf 1666395641519816754) (lf 126454307012636))) (node (node (lf 10403029131) (lf 1089973376486105234) (lf 136904298930377) (lf 3162371)) (node (lf 1237015) (lf 12550758555) (lf 53332555735073) (lf 3457359)) (node (lf 10335993998) (lf 129207314784459) (lf 15906726115) (lf 3424633)) (node (lf 1053944579064430763) (lf 133605361377491) (lf 68727597867093) (lf 126456051843126))) (node (node (lf 918828891648401546) (lf 34638441930803) (lf 12765570287405265141786) (lf 3211553)) (node (lf 14429642887) (lf 1135011022429913244) (lf 194621209395299) (lf 3244381)) (node (lf 1368103) (lf 14832771277) (lf 13429788193594314162220) (lf 85771570872336)) (node (lf 15906349229) (lf 14832836821) (lf 13872528070710125199448) (lf 1753174))) (node (node (lf 44532435656719) (lf 1515577) (lf 68725987057741) (lf 3506479)) (node (lf 32437539397643) (lf 5839052807) (lf 127558852821190) (lf 3211625)) (node (lf 127005875298439) (lf 7583965257) (lf 13577380161132188794928) (lf 1245208)) (node (lf 1450033) (lf 119311441649815) (lf 2072763) (lf 138552827412566))))) (node (node (node (node (node (lf 1138823) (lf 133055537627226) (lf 1138823) (lf 1138823)) (lf 11216124826914795126824) (lf 118211594469526) (lf 1925307)) (node (lf 792713258540826760) (lf 66524279136281) (lf 123709890978005) (lf 3359031)) (node (lf 10537361555) (lf 118210990497927) (lf 66528037642343) (lf 3441003)) (node (lf 3825541159) (lf 62128917192781) (lf 132506990739664) (lf 128653061865496))) (node (node (node (lf 13356032135) (lf 138554169589866) (lf 13356032135) (lf 13356032135)) (lf 63225878437907) (lf 136903762043093) (lf 1139544861982818492)) (node (lf 12013723795) (lf 32439015923739) (lf 9298154428528259072156) (lf 3178821)) (node (lf 51131384569869) (lf 15638143177) (lf 136904835670185) (lf 3391859)) (node (lf 58827831894059) (lf 63228026200147) (lf 134706483585203) (lf 100067235512366))) (node (node (lf 11476885643) (lf 7852204085) (lf 8265118743802991411352) (lf 3350935)) (node (lf 47832446984199) (lf 33539064438813) (lf 106390194929471083827036192) (lf 3408215)) (node (lf 18143888220177) (lf 128657491845258) (lf 1062978719843958954) (lf 3375485)) (node (lf 7315234859) (lf 1089990970819895442) (lf 136905641320661) (lf 138550679928886))) (node (node (lf 3154239499) (lf 11437260579666835849238) (lf 14698569883) (lf 3195173)) (node (lf 48929945346069) (lf 630857) (lf 1892455) (lf 3490145)) (node (lf 56628540203047) (lf 5436432399) (lf 139104396091565) (lf 119856431841296)) (node (lf 11142112670088899674126) (lf 16443416725) (lf 136905641238713) (lf 1966192)))) (node (node (node (node (lf 1105927) (lf 128657893703776) (lf 1105927) (lf 1105927)) (lf 132503030849705) (lf 53332287348809) (lf 68727329366109)) (node (lf 936845489248239752) (lf 136901614297269) (lf 139103053766813) (lf 3506487)) (node (lf 102814874558603) (lf 5436416071) (lf 66527500754985) (lf 3178861)) (node (lf 7046897705) (lf 132506252353741) (lf 132506722107568) (lf 138548666662936))) (node (node (node (lf 900812294652502150) (lf 136355683172466) (lf 900812294652502150) (lf 900812294652502150)) (lf 133602945179827) (lf 123709622509721) (lf 210015311609918)) (node (lf 14161436819) (lf 11584834533905444192282) (lf 6376087639) (lf 3342661)) (node (lf 990878240020267148) (lf 6107537483) (lf 1925227) (lf 3178869)) (node (lf 102816082665643) (lf 63227757748243) (lf 1099011914909499570) (lf 133052584837166))) (node (node (lf 95117487743115) (lf 12685090997) (lf 51133398278219) (lf 3547567)) (node (lf 12282175639) (lf 68723570745373) (lf 15101296848) (lf 3178841)) (node (lf 1297054836503805968) (lf 7315497035) (lf 62129722712109) (lf 3383707)) (node (lf 11879686315) (lf 7852433491) (lf 136905641074869) (lf 123157785346106))) (node (node (lf 9731956871) (lf 101717107859607) (lf 53332555817045) (lf 3326245)) (node (lf 119309428007049) (lf 1745097) (lf 1612345848116297798) (lf 3342691)) (node (lf 100617059377319) (lf 1504253957957533710) (lf 1135037413930401964) (lf 131951059927056)) (node (lf 97318524510351) (lf 47834326425623) (lf 136905574121656) (lf 119861129461846)))) (node (node (node (node (lf 4765048839) (lf 138553498501216) (lf 4765048839) (lf 4765048839)) (lf 1080961228892078224) (lf 66526426882073) (lf 14020102025498824900700)) (node (lf 5570224147) (lf 136901614280857) (lf 123709890863261) (lf 3391803)) (node (lf 14698111115) (lf 7047094345) (lf 13282196226605859799080) (lf 3285391)) (node (lf 12416589993) (lf 123709085524113) (lf 64329148424243) (lf 117658213859356))) (node (node (lf 2885902347) (lf 133602945163411) (lf 136904298930389) (lf 8658034801)) (node (lf 954862087250813074) (lf 12685107355) (lf 53332555800657) (lf 3359055)) (node (lf 990895282651824268) (lf 6107521035) (lf 1630362445917470762) (lf 3342709)) (node (lf 102816082649227) (lf 120410953392339) (lf 66528306159669) (lf 117659958689846))) (node (node (lf 95118293082253) (lf 16443220149) (lf 12765570287955625001034) (lf 3162395)) (node (lf 14429642899) (lf 139100906021037) (lf 63229100089443) (lf 3473755)) (node (lf 1482921) (lf 14027432139) (lf 68727060930605) (lf 3506559)) (node (lf 11879686285) (lf 14832804051) (lf 1135043461982617780) (lf 133053390143546))) (node (node (lf 783705509597364358) (lf 101167352135830) (lf 68725718605909) (lf 3408175)) (node (lf 972878684850667656) (lf 5839069255) (lf 128108608643271) (lf 3457383)) (node (lf 100617059360903) (lf 7583965261) (lf 62129722695729) (lf 85772107743256)) (node (lf 96768768688270) (lf 12617996332616565440534) (lf 2072819) (lf 131955757547606)))) (node (node (node (node (lf 11208351879) (lf 136354877866086) (lf 11208351879) (lf 11208351879)) (lf 63225475784723) (lf 53332287234073) (lf 16980549869)) (node (lf 10403094675) (lf 1116994424628641944) (lf 9298167940976811344076) (lf 3244349)) (node (lf 33537319477275) (lf 15638012103) (lf 136904835915977) (lf 3457393)) (node (lf 1400875) (lf 1080978823225868432) (lf 1666395641519685682) (lf 128653330300956))) (node (node (lf 11476770955) (lf 1482805) (lf 123709622395033) (lf 3187075)) (node (lf 30238247673875) (lf 846779546229620890) (lf 53332287299617) (lf 3490127)) (node (lf 1261718) (lf 120410282221707) (lf 130307900334251) (lf 3449251)) (node (lf 1053937981860438154) (lf 120410953375891) (lf 68727597867061) (lf 128655075131446))) (node (node (lf 1171471) (lf 31339772796951) (lf 14832853203) (lf 3244321)) (node (lf 14429905047) (lf 1135011022429847708) (lf 133606435250403) (lf 3318163)) (node (lf 30239724216359) (lf 15906513101) (lf 139104396091627) (lf 100065222246416)) (node (lf 8707709976289488486540) (lf 16443449557) (lf 13872528070710125199416) (lf 1785946))) (node (node (lf 44533509529617) (lf 31339772813337) (lf 68725987057693) (lf 3522863)) (node (lf 50031738724379) (lf 6912794631) (lf 127558852821158) (lf 3309929)) (node (lf 819750800968704134) (lf 5436416017) (lf 13577380161131920359472) (lf 117657945423896)) (node (lf 62125695688749) (lf 118761685926086) (lf 1990891) (lf 123159932829786))))) (node (node (node (node (node (lf 1204359) (lf 136354072559706) (lf 1204359) (lf 1204359)) (lf 97318524526737) (lf 1777753) (lf 1794235)) (node (lf 936828446616682632) (lf 66524279119897) (lf 123709890977997) (lf 3408183)) (node (lf 10537361547) (lf 127008023044231) (lf 62129454243913) (lf 3457387)) (node (lf 7046766631) (lf 53331750395921) (lf 132506990739632) (lf 131951596797976))) (node (node (node (lf 13745036271623) (lf 133057014022256) (lf 13745036271623) (lf 13745036271623)) (lf 11289668611578937106450) (lf 119311441764505) (lf 1056863)) (node (lf 14161207443) (lf 11584834534455804051498) (lf 6510338139) (lf 3227973)) (node (lf 85837127663781805736280084) (lf 14564270217) (lf 1080992019110232232) (lf 3424627)) (node (lf 58827026554891) (lf 63227623530515) (lf 16309313747) (lf 1425454))) (node (node (lf 13624369291) (lf 7852236853) (lf 9150562459341049888920) (lf 3449251)) (node (lf 10268893331) (lf 68723570860077) (lf 123709890961617) (lf 3424599)) (node (lf 53328528777241) (lf 1679437) (lf 1941613) (lf 3391869)) (node (lf 4094042157) (lf 1089990970954113170) (lf 136905641320629) (lf 1523770))) (node (node (lf 3154239495) (lf 11437260579116744491030) (lf 14698504347) (lf 3227941)) (node (lf 48930482233367) (lf 696393) (lf 57731273482279) (lf 3514795)) (node (lf 56628003266567) (lf 5033746447) (lf 132507057627309) (lf 123154966773776)) (node (lf 11142112670088899641358) (lf 1761367) (lf 136905641107641) (lf 1982578)))) (node (node (node (node (lf 1543626759) (lf 131956428636256) (lf 1543626759) (lf 1543626759)) (lf 132503030849681) (lf 66526963769431) (lf 68727329366077)) (node (lf 1204243) (lf 101717107875993) (lf 139103322218709) (lf 3522871)) (node (lf 12550627475) (lf 5973286983) (lf 66528037642313) (lf 3244397)) (node (lf 11879653543) (lf 123709085556881) (lf 1085497268139327664) (lf 100066027552796))) (node (node (node (lf 1138699) (lf 138554706460786) (lf 1138699) (lf 1138699)) (lf 102816485367955) (lf 136903762043081) (lf 8658067577)) (node (lf 7748434236364146507923) (lf 12685107379) (lf 778331) (lf 3162439)) (node (lf 990895282651873428) (lf 7181279307) (lf 59930565173323) (lf 3228021)) (node (lf 96218878664843) (lf 63228026183699) (lf 2007157) (lf 136351119769646))) (node (node (lf 112709673787531) (lf 12416622741) (lf 51133398278171) (lf 3383707)) (node (lf 14429659287) (lf 11658900734476825231388) (lf 15101264080) (lf 3359067)) (node (lf 368681) (lf 6241787981) (lf 68726792478797) (lf 3408255)) (node (lf 12684992683) (lf 6241853525) (lf 1135043461982863572) (lf 126456320278586))) (node (node (lf 11745239183) (lf 100617327796375) (lf 53332555817037) (lf 3326247)) (node (lf 828746454143238280) (lf 1745101) (lf 1612345848116297766) (lf 3359079)) (node (lf 127005338443943) (lf 1504253957554880526) (lf 1135039063399170220) (lf 133050571571216)) (node (lf 97318524477583) (lf 12617996333166656897094) (lf 136905573990584) (lf 123159664394326)))) (node (node (node (node (lf 79187223900077411688054791) (lf 128658296356966) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1466419) (lf 66526963769429) (lf 14020102025498824900668)) (node (lf 3422773267) (lf 833265998702641304) (lf 139103322218653) (lf 3440955)) (node (lf 14698373275) (lf 7047159881) (lf 136905372803303) (lf 3375473)) (node (lf 11879653513) (lf 132505178546321) (lf 63228563054643) (lf 119857237147676))) (node (node (lf 5033385995) (lf 837769598330101906) (lf 123709622493337) (lf 8658034785)) (node (lf 954862087519248530) (lf 12550824107) (lf 53332555800609) (lf 3408207)) (node (lf 10403111055) (lf 7181262859) (lf 1630362445917274154) (lf 3252619)) (node (lf 129205167055019) (lf 133605092925651) (lf 68727329415253) (lf 119858981978166))) (node (node (lf 112711552868493) (lf 9002857885867424759956) (lf 12765570287955625000986) (lf 3522845)) (node (lf 118209782145171) (lf 139100905971869) (lf 194620672491619) (lf 3490139)) (node (lf 1482925) (lf 14832738507) (lf 13429734148749316948012) (lf 3539327)) (node (lf 15906250925) (lf 16443416787) (lf 2039929) (lf 136351925076026))) (node (node (lf 1187857) (lf 101167352037526) (lf 68725718605853) (lf 3440943)) (node (lf 1269787) (lf 6912811079) (lf 128108608413863) (lf 3506535)) (node (lf 127005875364007) (lf 5436448785) (lf 13577380161132188991568) (lf 100065759117336)) (node (lf 96768768655502) (lf 119311441748167) (lf 2072811) (lf 133055269191766)))) (node (node (node (node (lf 13355835527) (lf 138553901154406) (lf 13355835527) (lf 13355835527)) (lf 32439284424723) (lf 66526963769369) (lf 16980549853)) (node (lf 12013707411) (lf 1116994424494424216) (lf 8265136760400524181660) (lf 3309885)) (node (lf 51129505521691) (lf 14564335817) (lf 136904835915945) (lf 3482023)) (node (lf 32438747504683) (lf 1728595) (lf 1666395090623021106) (lf 131951865233436))) (node (node (lf 10403045515) (lf 4094074931) (lf 136904298930329) (lf 3260675)) (node (lf 47830433718279) (lf 1548349) (lf 106390194929471084095537232) (lf 3539279)) (node (lf 1261710) (lf 128657491853515) (lf 15906726059) (lf 3506553)) (node (lf 1053944578930204810) (lf 133605092909203) (lf 13724918087124272185396) (lf 131953610063926))) (node (node (lf 1140973579) (lf 30239992635415) (lf 121510733439131) (lf 3277089)) (node (lf 118209782145159) (lf 4228341815) (lf 15705358563) (lf 3375457)) (node (lf 56628003282983) (lf 14027432077) (lf 132507057873101) (lf 102264245534736)) (node (lf 1433647) (lf 14564368533) (lf 13872528070710125068344) (lf 1835104))) (node (node (lf 82208726765350394861289480) (lf 66524279136309) (lf 68725718556701) (lf 3211569)) (node (lf 50031738707987) (lf 56630687883271) (lf 127558852591782) (lf 3342697)) (node (lf 1035923583082487942) (lf 7584096337) (lf 132507057856721) (lf 119856968712216)) (node (lf 62125695688745) (lf 118761685926038) (lf 1990875) (lf 126458467762266))))) (node (node (node (node (node (lf 1204363) (lf 138553095848026) (lf 1204363) (lf 1204363)) (lf 132503030849709) (lf 53332287348821) (lf 1135040162709586106)) (node (lf 936845489248256140) (lf 11511308765289616048152) (lf 139103322218715) (lf 3424567)) (node (lf 12550643867) (lf 117661167575174) (lf 62129454243881) (lf 3506539)) (node (lf 3825606697) (lf 62128917192777) (lf 1085497268139327664) (lf 133051108442136))) (node (node (node (lf 22541666230281) (lf 136355548954736) (lf 22541666230281) (lf 22541666230281)) (lf 102816619602099) (lf 123709622509769) (lf 1056831)) (node (lf 12013756563) (lf 11584834534455804051482) (lf 6510338135) (lf 3260741)) (node (lf 121506572230805) (lf 15638012041) (lf 1117020816129196200) (lf 3473779)) (node (lf 58827831861259) (lf 63228026216531) (lf 16309313715) (lf 119858445107246))) (node (node (lf 13624500363) (lf 12416622771) (lf 9150593986187708924056) (lf 3482023)) (node (lf 100615582834835) (lf 68723570860061) (lf 123709823844560) (lf 3473751)) (node (lf 53328528777233) (lf 5436448843) (lf 68727060930667) (lf 3416479)) (node (lf 7315267629) (lf 1744981) (lf 139104933028053) (lf 117660227125306))) (node (node (lf 9731956875) (lf 101717107957927) (lf 990912328639266970) (lf 3260709)) (node (lf 119307280507029) (lf 178126521466952) (lf 57731273252903) (lf 3162467)) (node (lf 56628540137479) (lf 1504253957957566534) (lf 1135039063399415980) (lf 126453501706256)) (node (lf 11142112669538808283150) (lf 48934106587159) (lf 136904835801273) (lf 2031736)))) (node (node (node (node (lf 4764852231) (lf 133055940280416) (lf 4764852231) (lf 4764852231)) (lf 132503030833297) (lf 53332287348761) (lf 68727329235005)) (node (lf 1812127763) (lf 136901614297257) (lf 123709890928797) (lf 3211577)) (node (lf 14698111123) (lf 7047028807) (lf 66528037642281) (lf 3309933)) (node (lf 12416524455) (lf 132505178579089) (lf 1990771) (lf 102265050841116))) (node (node (node (lf 1812062219) (lf 138555109113976) (lf 1812062219) (lf 1812062219)) (lf 102816619585683) (lf 119311441666201) (lf 8658067569)) (node (lf 86321931657363) (lf 103916399583387) (lf 778327) (lf 3162443)) (node (lf 990895282651873420) (lf 58829979623499) (lf 59930564976683) (lf 3277173)) (node (lf 129204361732267) (lf 12470512451469814947858) (lf 68727597867123) (lf 102266795671606))) (node (node (lf 95118293049483) (lf 16443187381) (lf 51133398212635) (lf 3522823)) (node (lf 118209782161559) (lf 103916399665309) (lf 123709823844560) (lf 3391835)) (node (lf 160532187676712) (lf 7315529805) (lf 68726792478765) (lf 3441023)) (node (lf 15906218155) (lf 7852499029) (lf 1117027414004367540) (lf 128655343566906))) (node (node (lf 11745222795) (lf 828762948696850582) (lf 68725987057755) (lf 3309867)) (node (lf 972861642219094152) (lf 14228750536) (lf 1612345848116068390) (lf 3408231)) (node (lf 100616656707719) (lf 1712209) (lf 1974385) (lf 136349106503696)) (node (lf 96218744414351) (lf 12617996333166656897046) (lf 136904768684216) (lf 126458199326806)))) (node (node (node (node (lf 9597689991) (lf 131956831289446) (lf 9597689991) (lf 9597689991)) (lf 32439284441139) (lf 53332287332377) (lf 14020102025498824769596)) (node (lf 5570256915) (lf 1116994424628740264) (lf 139103053717661) (lf 3506491)) (node (lf 8043618171440365453450) (lf 14027399367) (lf 132506789404873) (lf 3408241)) (node (lf 15637815465) (lf 132506252353681) (lf 1666395641519816786) (lf 123155772080156))) (node (node (lf 9597722763) (lf 1089971177462849682) (lf 136903762026649) (lf 8657969249)) (node (lf 954862087519273109) (lf 12550824091) (lf 70925010313297) (lf 3440975)) (node (lf 10335993998) (lf 12175328519691929477130) (lf 1630361895557480490) (lf 3375481)) (node (lf 129204361715851) (lf 118211795902611) (lf 68727329415221) (lf 123157516910646))) (node (node (lf 112711552966797) (lf 1499191) (lf 12765570287955624935450) (lf 3178785)) (node (lf 12282159239) (lf 139100905906333) (lf 194621209362531) (lf 3539291)) (node (lf 12081004712) (lf 15906480331) (lf 13429788191944845393964) (lf 83572547584016)) (node (lf 12684992653) (lf 14295916693) (lf 66528306077785) (lf 138550948364346))) (node (node (lf 26940249612303) (lf 100617260679318) (lf 68725987057749) (lf 3457327)) (node (lf 32437539397651) (lf 6912925767) (lf 127008828350631) (lf 3539303)) (node (lf 127005338427527) (lf 6510223433) (lf 13577380161132188991536) (lf 102264782405656)) (node (lf 96218677297294) (lf 119311441748119) (lf 2072795) (lf 136353804124246)))) (node (node (node (node (lf 11208417415) (lf 131957099724906) (lf 11208417415) (lf 11208417415)) (lf 63225878470707) (lf 103972048137830297449857048) (lf 16980484317)) (node (lf 14161191059) (lf 1531963) (lf 9298167940976811344028) (lf 3350935)) (node (lf 51131384569883) (lf 15638077641) (lf 136905372803273) (lf 3506545)) (node (lf 58827831877675) (lf 50033618231379) (lf 16443662547) (lf 136349911810076))) (node (node (lf 11476787339) (lf 7852171315) (lf 136903761928345) (lf 3293443)) (node (lf 47832447000599) (lf 33539064504349) (lf 106390194929471084095537184) (lf 3162451)) (node (lf 1228942) (lf 119860459298954) (lf 130307900137643) (lf 3187075)) (node (lf 1053944579064422538) (lf 1089990970954121427) (lf 13724936103172250435636) (lf 133053121708086))) (node (node (lf 1140973575) (lf 11437260579666835947558) (lf 14698569931) (lf 3293473)) (node (lf 7896026202252887867526) (lf 4228341807) (lf 16242229475) (lf 3408225)) (node (lf 56628540153895) (lf 15906611405) (lf 132507057873069) (lf 1179664)) (node (lf 26941189316623) (lf 16443482325) (lf 13872528070709319761976) (lf 1884262))) (node (node (lf 114908697059469) (lf 31339772715033) (lf 68725718491165) (lf 3162419)) (node (lf 50031738707979) (lf 12027736550504451858438) (lf 127008761233574) (lf 3359083)) (node (lf 1035927981128999046) (lf 6510223377) (lf 132507057856689) (lf 123155503644696)) (node (lf 62125695688721) (lf 972895731106496662) (lf 1990843) (lf 128657491050586))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e92418c3b907f5 0xbba419c75f03fe 0x1d2c3764835863a 0x19d639d8674906f) (w 0x1e1241cc41d0f01 0x20ee413880d083a 0x20e640d88391011 0x1c6241ec73b0e71)) (q (w 0x15ec38cc7390e76 0x210626d84f8907f 0x19c2421c42f05dd 0x1cec37046718e96) (w 0x17742618739108b 0x211e28185d88e73 0x212632687490c55 0x1b72425c74b0e6d))) (q (q (w 0x1d2c3a4484d8e96 0x214631586dd109f 0x1d2c34848538986 0x1bce32386f290ab) (w 0x213c39b485789e2 0x1a0a42cc62b109f 0x9e413946839096 0x216e0c885289097)) (q (w 0x1c5242ec3531069 0x21863a4885f8e96 0x1c3239ec6490e79 0xb9c2ab86a50e6a) (w 0x6d60da81f68aaf 0x211a431c16303c1 0x19c438a483f907e 0x21963a9862a8ce3)))) (q (q (q (w 0x219e315864b0ea9 0x21a61c481490985 0x78a435c2df0f49 0x1cfc33f486d8346) (w 0x21be06d81408cff 0x13d618d84f50a4d 0x18522e9c24f0ba5 0x21c631685bb0582)) (q (w 0x21ce2c5835b0b09 0x21d60fe850f0aed 0x21de18b831d0801 0x13bc2ba885f0dd9) (w 0x1bb631685470a06 0x8d243cc3170611 0x121c3f44235848e 0x160a43dc7db0fba))) (q (q (w 0x14542c2487d8ab6 0x22060ba84fa90ff 0x4fa441c43b0999 0x33409d4885819a) (w 0x22260378008910f 0x19343a1488b8f46 0x223e37286e2911b 0x133235cc71d0d71)) (q (w 0x1b9435d48918722 0x1a1a33cc6790d77 0x1d2c36648938c8a 0x1a5a44ac6dd0d9b) (w 0x1d1c34948978c92 0x225e44b86d49133 0x2244dc6cd0e85 0x227e081889d820a))))) (q (q (q (q (w 0x19ac17386430d55 0x1d3e3a7862a9143 0xbba433c8670d19 0x210a451c491091a) (w 0x191c33b4843884a 0x229e0898008914b 0x1cf42ee48a9821e 0x1926324868a8e7b)) (q (w 0x1b02345c73b0d89 0x22b639b88ab8e96 0x18ac33b871d0ea1 0x19ea457c1e50cef) (w 0x1cf4364467b8c96 0x22c634586b68e7b 0x1b72459c17504ed 0x1d1c3a248b59156))) (q (q (w 0x22e621885ec916f 0x115400481130fb5 0x198a45dc39d0152 0x1a3e0a7868f0e82) (w 0xb9a45ec48305dd 0x190c33548bf8d46 0x1b041f84643829e 0x1b06037813c8cd7)) (q (w 0xb8408888c18f4a 0x230e3e287b10012 0x434462c0c50275 0x230e3e288c3118f) (w 0x23263e288c70011 0xff2465c1150281 0x43400448cd8776 0x502468c111119f)))) (q (q (q (w 0x235608888d380de 0x1a1246bc2e10f49 0x99415388d99132 0x2376087813a91b7) (w 0x1b7446fc74b0d65 0x228a471c36b11c3 0x1d1c36748e58722 0x1154473c6c30d9f)) (q (w 0x23ae31687e691d3 0x17a2476c6f109dd 0x18cc3f348ef8b82 0x228c1c584ca91e3) (w 0x23b2479c7e305de 0x14543f746458c8a 0x18b440848ed8fe6 0x18d43f348f58c62))) (q (q (w 0x1bcc36348f78fba 0x1a1a47cc3f109de 0x1cec35b46758cea 0x23ee0ba84fc8d0f) (w 0x1ff247ec17503ed 0x240640c88ff874e 0x240e3ed83a70fc9 0x240a482c6050bfe)) (q (w 0x13ba483c6010bf6 0x49c05a49098a06 0x202a05ac09b07c2 0xb5c098490b89a6) (w 0xedc1fe490d8932 0x161418f8526921f 0x1b943a949118b12 0x244e11782728ea7)))))) (q (q (q (q (q (w 0x245618e83230b15 0x1fea323c6470e35 0x1c6e3cb881308ea 0x1bfa3cbc35b0ad9) (w 0x1c642ef46ff8e96 0xb1c0d182a88e33 0xa6c0a98298922f 0xa6e39d87248533)) (q (w 0x1d2c39046958d2a 0x246e0c982109233 0x247639187470d09 0x166430b888d0e41) (w 0x2236312821f058e 0x177a48fc1030275 0x34c00449218e6e 0x97a492c0d91247))) (q (q (w 0x87c0d181e70cea 0x1cfc31c46758c52 0x53c0008661124f 0x24ae3a387229253) (w 0x13c2496c1a303cd 0x1d1c377492f82b2 0xc9401447238e46 0x24ce10a826e9263)) (q (w 0x18e631d86390001 0x166a31dc8b70e2d 0x43c00449358b5e 0x98c34185de926f) (w 0x24ee0e581bc9273 0x502325c64b0d31 0x58c27846998172 0x215642a8742927b)))) (q (q (q (w 0x15ea359c85f0d65 0x236412f47198e32 0x10c01f813c90bf 0x24fe1ed85ce91b3) (w 0x7ca4a0c71d0e09 0x7ca4a1c1cd03a2 0x87c1534945831a 0x25260d18534928f)) (q (w 0x1a14380c7470e01 0x1c9439d87029297 0xa92392c5970a62 0x145c2c1494d8c96) (w 0x19c633881e2929f 0x1afe351873f0d7d 0x1aba4a8c50109d5 0x151c30c46af8e7e))) (q (q (w 0x255628085e892a7 0x1f624abc2830fcd 0xc641844959895e 0x4ea4aec3fd12b7) (w 0x12b43ed80db1152 0x11840a0495f92b2 0x1f6c231814092c3 0x7c0118403095a)) (q (w 0x15e24b1c9590036 0x258c4af49658a8e 0x1cee39d86f092bf 0x1e424b1c48505dd) (w 0x10c09e4967858e 0x7c011840292d3 0x25b61ec82ee92d7 0x25be1ac887707fa))))) (q (q (q (q (w 0x1a244b8c4d310ad 0xbc418082650fbe 0x109c1fe83fb0172 0x1ec44ac81590c52) (w 0x1f1410f88bd12be 0x180430284850fc2 0x22a42fe84670fca 0x12b43ee87db12d6)) (q (w 0x257c3d889590952 0x25ce25687da917b 0x19d44bac06f0f49 0x16c00d82830012) (w 0x10a40a087790fce 0x25640ac83f70856 0xeec264895f0f62 0x18043f0845b08c6))) (q (q (w 0xee43f286050f8a 0x19d64b98959117a 0x19d445ec4a90fb9 0x25de45481408ceb) (w 0x25140bf49798046 0x1f9a4bec18112f7 0x25fe2d685af0bd2 0xc0417784830991)) (q (w 0xfe4023833b12fa 0x1f743ed8979124a 0x257c4ac84a9095a 0x25724afc0230cea) (w 0x8c02080090776 0xbbc1aa84ca92f3 0xc041fe842110ba 0x1f6c49283bb12f2)))) (q (q (q (w 0x2425484ad0fba 0x2564011895f0082 0x34c201485d8cea 0x25cc42e89590776) (w 0x117c1fd495f8012 0x12b43ee87db084e 0x256433a885d0952 0xecc21083fa92f3)) (q (w 0x12b43ed833b05de 0x1f744bc885d12b2 0x217633a895f0952 0x19d44ac896112d5) (w 0x1f6c42e801f0036 0x65c2934675895a 0xbba42ec5830b12 0x11941a1495f87b6))) (q (q (w 0xce44b94343808a 0x108421382ee8673 0x1f743ec83fd08cb 0xcfc25484af08c2) (w 0xce61a18339008a 0x9e414182750f61 0xce619c81408687 0xa72230c43905dd)) (q (w 0x117c201496182a2 0x12bc3ec84ad0fb6 0x87c13b87b088bf 0xd4c2654979842a) (w 0xeec1fe846506aa 0x10422f801d0012 0x1f6c25487dd0672 0xce625787d9095a))))))) (q (q (q (q (q (q (w 0x134c32687210b2d 0x13fc2ee87df0e6e 0x1fa43f084e10b5e 0x18941a185f70c02) (w 0x1f121aac7e50cea 0xe741aa445f8346 0x10a43f38779080a 0x100c1dc84010856)) (q (w 0xd564b988bd12b2 0x1742390c3d305dd 0x25f62f485ef049e 0xa9a4c0c3f512b1) (w 0x1cdc326869112f2 0x1fa42d782c70bba 0x1de43f383430fca 0x10ac21485fd0bee))) (q (q (w 0x18a431283fd080a 0xfd426346258cea 0x4543e280f50c4a 0xd543ed81090f22) (w 0x258a326c4af0fb2 0xc0c32686758906 0xd5425787d91152 0x116c1fe43038fb6)) (q (w 0x121417783550632 0x19363ed89590906 0x19342338981098d 0xd5419c87db0606) (w 0x104c2ee4303895a 0x1e4423186248c9b 0x3d408a81090f8a 0x12bc3ec84ad0fb6)))) (q (q (q (w 0x119c1fa84c88c4b 0x12bc3ed87d90c4a 0xce61aa8339095a 0xd64177848312e5) (w 0xd5418183170672 0x134c3f04303917a 0x134c44643398fbe 0x180430287e10f8a)) (q (w 0x21ec23487e512fe 0x12243c884b10892 0xc6c18087df0bfa 0x36c3d8845b07f6) (w 0x120c24282ef08ca 0xc0a1aac8bd0606 0x119426443f5924a 0xd5445e84670676))) (q (q (w 0xfd61fa811307ea 0xfdc1aa84c91179 0x17a2181c3f50606 0xfd628083558b5a) (w 0x17a42f681990a49 0x116e0db81f687ef 0x14d2181c30312e5 0xc0c4ac46259282)) (q (w 0x1a460c7817c8607 0x22f613b888d84e6 0x34409d8959814e 0x449386a292c7) (w 0x87449446a385ce 0xe441774927842e 0x25e6033813c92e7 0x13224c0c23104ed))))) (q (q (q (q (w 0x4fa4c1c4cd06b2 0x53a4c2c13d0142 0xc7426448a19142 0x18c43f449878996) (w 0x262e18c83069313 0x127e24f82ed0941 0x1c7a250c3890985 0x6642f6471f8dca)) (q (w 0x8a4139498d8bd2 0x26461c684ca931f 0x213e315884f0bb9 0x214425f49938b5e) (w 0x265e367874c932b 0x11bc4ccc62b08a6 0x1a8a4cdc4a50c62 0x13f24cec32b0666))) (q (q (w 0xff24cfc31f062e 0xd7c2b549a18852 0x14dc151859c9347 0x269e2a38530934b) (w 0x130a4d4c5150b15 0x1a8a45ac3f1116a 0xbba1d4c3a9073e 0x162a21dc43b086a)) (q (w 0x10cc23049ab8a02 0x25ce1c5897288c3 0x162c2c181d51345 0x1c1438e86d2935b) (w 0x1c16198853708a6 0x24542c2856505dd 0x26be23784568e3b 0x12fa4a2c94503ed)))) (q (q (q (w 0x1ca24d8c455112a 0x26ce36a85970dca 0x4f2371c71f0dc5 0xdf4260471f8212) (w 0x219e4338260936b 0x1b224dbc067026d 0x26e613086498c92 0x12fa3a8c7510c55)) (q (w 0x15d2362c6c5108a 0xddc261484586fa 0x18ac3a986c89377 0x26f63a6862a8ea7) (w 0x19aa4dfc47b1329 0x11bc4ca466b8e96 0x1d143a3874c8e97 0x1d3630987458c56))) (q (q (w 0x1852355c6ab05cd 0x15f42f449c18e86 0x1d2442684bc9387 0x1b2637286c88e93) (w 0x18ac155864b0ea9 0x271618483fa909b 0x219a346c6a10d19 0xff24e3c0bf0506)) (q (w 0x17b24e4c3fb0042 0xb1c15349cb8522 0x27164e489c4939b 0xfda4e4c28f0bdd) (w 0x10a426349cf8852 0x216642c884693a3 0xfb244ac8950981 0x218431549d385ee)))))) (q (q (q (q (q (w 0x275628184ea90c3 0x9ca4ebc19304e9 0x63c2f749d9814a 0x13ea4edc51d09f6) (w 0x1a9417349dd82e2 0x13ec01183068d4b 0x13fa4f0c4f913bf 0x26f242dc4f910b6)) (q (w 0xaa4349c6930e8e 0x278e28a85e88e8f 0x14924f2c4291389 0x33c22349e78322) (w 0xb9a4f4c3fb0806 0x71c2ab46a98d52 0x13c40c285128aaf 0x1d2431549eb89d6))) (q (q (w 0xda447084c08e93 0x1afe35f82e691c3 0x1b52471c8e30985 0x1a4c15346d58dca) (w 0x1a1e34386f08d27 0x1152372c8510981 0x1332378c62b132e 0xd9a4cbc4cb07b2)) (q (w 0x14542c149ed85ee 0x27c607a813a93df 0x4ec4f9c03d027d 0x27de367845293eb) (w 0x211a4fcc2f106d5 0x15c48648478c66 0x116e037845a80af 0x21a2486c4a5135d)))) (q (q (q (w 0x18cc43a48698c6e 0x128631b84a090eb 0x22d246dc2dd11b5 0x12943a548b5894e) (w 0x26be25289b08e97 0x245dc3031175 0x1904000463f8c7e 0x631e80008c83)) (q (w 0x53a00ac64f0029 0x198c0a7463d8cc2 0x1986332814e8c9f 0x53a331c667029d) (w 0x1a9c173414f8cd2 0x18ae3aa862a85cf 0x5232ac6a10ca9 0x1cfc37340158d42))) (q (q (w 0x199e39f86ac8ccb 0x193a329c73f0ca5 0x1cd4396464f8e82 0x198639a86608cd3) (w 0x2350c7350d49 0x1c4c33140018e26 0xb9e38982e68cc7 0x18fa32fc6db0cbd)) (q (w 0x1b6c354463f8db6 0x19b634f866c8d4b 0x1902340c69f0d01 0x64427a46418d3e) (w 0x1a7e16f891689eb 0x22ea353c6310e95 0xcc44f646a981ea 0x1b6e36786b48d5b))))) (q (q (q (q (w 0x7540a885270b15 0x2732373c85d0ad6 0x9a411a471381f6 0x1cd600e83088e5b) (w 0x116239fc4690995 0x1b3c4de47418662 0x1d5619889988e97 0x228245dc3111141)) (q (w 0x22f248bc5090a16 0x15e24ccc005014a 0x22b41f749b190c2 0x22c41b648ad8bba) (w 0x27b62b0885c939b 0x4f24fdc8e708b1 0x15aa4fec05b01ea 0x27fe2c1858b03aa))) (q (q (w 0x1864500c89b08ad 0x280e163847501f6 0x22502c5c313c5 0x282606b8a0781a2) (w 0x2ca505c8610ae9 0x4ac097809904a2 0x124c4c842518276 0x283e36d8458941b)) (q (w 0x1404508c15909f9 0x3d434c4a1385e2 0x285600281168d33 0x115a50bc05b027d) (w 0x3441394a198e96 0x14544d64a1b8466 0x280e1988a02943b 0x26c250fc7010a61)))) (q (q (q (w 0xc1420149b18a8e 0x288e2198a049443 0x28962cb829b0d6d 0x289e02f82fb06d5) (w 0x22b244dc89b08a9 0x1b5437a48ad817e 0xcc417b84eb08a6 0x3ec44d86169453)) (q (w 0x14b4309489b858e 0x28ae45b84530b2e 0x185c389859308a9 0x28be2af8588945b) (w 0x22518c0bf07dd 0xa0c4564a338036 0xbe4179899c915b 0x28de35286fa946b))) (q (q (w 0x7242aa86a50e1d 0x14c44a086c68aab 0xcc417b84d307da 0xe6c263470f874e) (w 0x28ee035813e9473 0x4fa51ec0a10011 0x11d444d4a3f81ae 0x290605c813e9137)) (q (w 0x15444504a4380b6 0x2e409d4a458aa6 0x29262a38574948f 0xff2525c51513c1) (w 0x157c2c24a4d873a 0x294621984c8949f 0x28b623a80fb1459 0x1b424ccc0ab1331)))))))) (q (q (q (q (q (q (q (w 0x26cc2294a538536 0x295600e84029367 0xfea52bc5010b05 0xbe43514a59873a) (w 0xebe35f83ae94b7 0x1d2217fc00f05fd 0x3341fe4a5d86fa 0x125c24c82ee94bf)) (q (w 0x3d402d813894c3 0x100439a813e94c7 0x190c3884735819a 0x29962a386128e23) (w 0x296622982f114b1 0x10041fd80a50785 0x29a628b84f894cf 0xc0427c4a6b8602))) (q (q (w 0xc6c18b858294db 0x162418f858494df 0xda417f836694e3 0xd341a4836685ff) (w 0xc4006864094e7 0xec253ac36b06ce 0xec61f683f10126 0x12021a0c3570681)) (q (w 0x1352240c6a10db2 0xc419b46d98dd2 0x288253bc36b06ce 0xd442ab4a2181ba) (w 0x155e28185750af6 0x299253cc2f10801 0x45409d4a658b5e 0x13fc18d84fa94f7)))) (q (q (q (w 0x295e52b84ea94fb 0x9ca53fc3050801 0x25cc2654a81814e 0x15462a885749507) (w 0x2a1654184210991 0x2a1e175831714cd 0x2a26175830114cd 0x2a2e174851713fd)) (q (w 0x29fa546c39d0b35 0x1abc45f4a7f81b2 0x16c09e46af94ee 0x13e4011817a94ef) (w 0x91c11c4a8f89f6 0x5e4548c27704ea 0x10b42004a9381ae 0x10142f64a958602))) (q (q (w 0x27e254cc279152f 0x27e60a0840100b6 0xbba54dc51f05dd 0x29b254ec42d0846) (w 0x101c25e4a6d8a36 0xc644f04a9f88ee 0x10dc177431989f2 0xf7c4be443f887e)) (q (w 0x2a8e28a89e31543 0x20d61ec83591069 0x2a96175851f12f9 0x24ca553c55d0b05) (w 0xa2c2f5493384f2 0xc7c4be4aa98b92 0xa6c2cb4aab85d6 0x2abe2698aad8e9e))))) (q (q (q (q (w 0x9da558c50109f1 0x94c2e84ab3845e 0x16140c985ee956b 0x132255bc55b0a42) (w 0xdbc2c54ab99146 0x2af602d86989577 0x274a55fc0c11339 0x25cc55349d3874e)) (q (w 0x1d4e3a989d2954f 0x2a3a560c36f0b11 0x83c2c64ac393b6 0x2b1e18e8a8a958b) (w 0x29b2524c37d1491 0xb1c5164ac989b6 0x15762ae82ee945b 0x5f2565c3d505dd))) (q (q (w 0x16fa566c5210a2a 0x2b3e2cb859d047e 0x17c2518c40f1461 0x16bc30b45f18b5a) (w 0x1276175849c95a3 0x2b4e285815f09d9 0x16f256ac01b02f5 0x13f22dec6a50e62)) (q (w 0x3541fe4ad78a02 0xd5c2c14ad9877a 0x2b6e1de83fc86af 0x110256ec1930b15) (w 0x4f2220c2e905da 0xd5c4ff4adf808a 0x2b8617883f086af 0xf0a571c40d0985)))) (q (q (q (w 0xc8c42d4ae587a2 0x1b8c2bd485b89f2 0xfba250c3890942 0xe9c1f646e3874e) (w 0x2ba6068813a95cf 0x22b62d783a71159 0x2bae22988e707e5 0x1aaa44bc8970551)) (q (w 0x17b2340c2250d02 0xf7c1774aed8b92 0x132c21c88a295df 0x1aec3834af1899a) (w 0xbbc1af858295e7 0x2bde28a84f895eb 0x174257cc5e10b05 0x34411c4afb87b6))) (q (q (w 0x4fa57ec27104ea 0x140c41f4aff8196 0xe9412c8224907f 0x19fc26a85970b32) (w 0x2914321863d0dd6 0x16ec2dc8a44844b 0x143c286822484b3 0x211c16582c9058e)) (q (w 0x299430985dd0bb2 0x246431385af0c2e 0x20f436f88b70dba 0x3ec22a42258dc2) (w 0x7c05280088593 0xb2e0818008814b 0x1ca286c42b0801 0x237c1b5450f83ba)))))) (q (q (q (q (q (w 0x19fe02180088bbb 0x115a370c2c70c31 0xdfc26048478662 0x124c24782ee948b) (w 0x26ba581c4c71603 0x8340f949af88e2 0x2c1e10381f2960b 0x2c2608780c50281)) (q (w 0x23a2585c46f0979 0x7da474cae7074e 0x7c2586c1f51276 0x2a9c2304b0f837a) (w 0x5b427d4aa78866 0x2c4e29e85889623 0x14da58ac1070279 0x27344e94b178662))) (q (q (w 0x27ec4e949cd85ee 0x239c1f649fb874e 0x26c0994b1988b2 0x175c3094b1b825e) (w 0x2c7e1968534963b 0x2c8609f801d0801 0x1622591c16d03e1 0x75c02c4b2583a2)) (q (w 0x111202cc12b025a 0x75e1ec8ac7143a 0x1b43de83810eb5 0x1ee426684cb03ae) (w 0xda43d982f706de 0x12b406980c506da 0x16c00c888b0662 0x7da0ebc7bb0f46)))) (q (q (q (w 0x21544a9475b82b2 0x295a3d1c2c70d3e 0x1cec276488b8de6 0x2a842f44a578e06) (w 0x1c8e39185969543 0x15142bc4ac789e2 0x165c48e8262964f 0x17a42f785ad04f2)) (q (w 0xfec0528400923b 0x54410389109653 0x295e0ac8a569657 0x19c64b281a30ce1) (w 0x100246ec0d311b9 0x3640044b2d95ca 0x2cc60518008965f 0x2cce0fb80431619))) (q (q (w 0x100a59ac54f0c29 0x2cde1dd895d92ba 0x5ea59cc17504e9 0x2cee27c84ff0322) (w 0xa9a59ec0d9027d 0x34c09d485f90be 0x63c11c8272967f 0x2d06548817d02a6)) (q (w 0x5760b2815d1251 0x166a5a1c21f0b35 0x19ec0f04b459256 0x2d2610f825e968f) (w 0x2d2e191831b0801 0x256a310c6211569 0x2d3620183fd003a 0x2d3e5a0801b1521))))) (q (q (q (q (w 0x13fa53cc40514f1 0x176a5a8c01b003a 0xf641fe4b538b5e 0x1c06f4b55876e) (w 0x35c5984b578006 0x13ea5acc27504e2 0xdbc4d54b5b8a2a 0x85c16082a49357)) (q (w 0x24542ae4b5d85ba 0x2d7e0ed81568abb 0x160a5b0c4d30b31 0xbdc1b54b638a3e) (w 0x2d9e1c0857a96cb 0x1ec233bc67703cd 0x58c45748d791ae 0x2da635387da915f))) (q (q (w 0x1e725b5c3810ec9 0x21125b6c829137e 0x253431548458c6e 0x11c444a8456929b) (w 0x19ba44ac6290c4e 0x4fa0d4c1a90c7e 0x2dbe064866f80e2 0xda25b8c10f1189)) (q (w 0x2dce31484570db6 0x7cc0f8803d1465 0xaec2ff82369467 0x11741e983c2846f) (w 0xcc4500895288bb 0x55a500c6290c4e 0x81c5194b758356 0x2de6038800896ef)))) (q (q (q (w 0x162c5bdc35b0ad5 0x18143ed4b7d8b0a 0x314086814096ff 0x2e0e19887da9703) (w 0x2256198837f1129 0x1f145c2c2b903ed 0x50446b87b105ba 0x7dc0d980090192)) (q (w 0x235c3d882dd0f8a 0x2e260378b78970f 0x1f1446388d7170e 0x24425c3c7b105ba) (w 0x1f8c10381f1039e 0x246439b85db0a06 0x1f942d784d30b32 0x9e431382150466))) (q (q (w 0xa3414481570fbe 0x9dc5c382910fce 0x2acc3e282df0f4a 0x226a48ccb870196) (w 0x226e3f283a70b5e 0x2de25c5c0cb04ed 0x81c0f881f5035a 0x2e365c4814096f3)) (q (w 0x4fa5c7c0cb0275 0x2e4e3d28b919712 0x11d42cc8a5308ad 0x1e442d784d30662) (w 0x45408387e50fb6 0x1e9416f87c51302 0x4fc07a86291712 0x24645c58215171e))))))) (q (q (q (q (q (q (w 0x2e1c14880cb0fce 0x2a45c449198fbe 0x1e945c3c13b027e 0x16ac2ff87c505be) (w 0x1f942d680cb04ce 0x17fc3e24b8b8b5e 0x1f945c587b105ba 0x246429584dd0b5e)) (q (w 0x235c5b7817e9717 0x2e5e48c818f172b 0x2b1e17b83a7158d 0x250454289a70fc5) (w 0x11a423787270fba 0x2e6631489b30b2e 0x25ac4adc95b14bd 0x1f645cc839d0806))) (q (q (w 0x5643ef84d3158e 0x256c2014ac78662 0xf6c01480ee92b7 0x16ac04d85d305d6) (w 0x4fc5c38b8900da 0xb7c3d281730276 0x2b1c3f285ff0f8a 0x99c06585d5031e)) (q (w 0x13745c58919172e 0x1e92563c6090a56 0x2416f8b8b82e6 0x50408a81130f8a) (w 0x2e225ccc0cb1612 0x2e6400d817d16e2 0x63c5cb8ac70fb6 0xa445ca4ac79232)))) (q (q (q (w 0x24640c78ac70fce 0x5dc16e88c29233 0x1f12563c8d70f62 0x5e43d288d105be) (w 0x23443e24b7182ea 0x235c3d8817705ba 0x2b1c48c4b7196e2 0xdfc19888e0958f)) (q (w 0x2b1a470c6290c4e 0x2b1e48c8b71171e 0x13825cac86b0f89 0x2e2427f82770466) (w 0xb7416f87b10f4a 0x2e6653e8306972f 0x745cdc8d10275 0x14ac4c084e109fe))) (q (q (w 0x230a48cc919158e 0x1f1448c88d700e2 0x9dc0538ae89187 0x1ec43d28b891233) (w 0x2b1c46182dd05be 0x2e765c488d69187 0x230e46180cb018a 0x7dc16e81b30f89)) (q (w 0x31446b87b10012 0x230c09f80cb0192 0x180c3e248c3958e 0x1f843d282df158f) (w 0xbdc3ec4b9f9186 0xb745634ba18fbe 0x17ec44d4ac78f62 0x189c2718b4d0fb2))))) (q (q (q (q (w 0x2dc43ef489b8c52 0xa443f382771136 0x1e443ed82dd0f62 0x40c054810f1192) (w 0x1c40378b89014e 0x1f845cf813b027e 0x32c563489b9186 0x226e46187e11136)) (q (w 0x230e0c9818f03e1 0x226c563c5f50fd1 0x2e8e17884fe973f 0x2e365c48b331719) (w 0x2ba41b680f5141d 0x283e3148331074e 0x283a5d2c8570da5 0x2e1c4ad87d905ee))) (q (q (w 0x1f7c09f805b1712 0x2e7c3f0817502e6 0x256e16f87a50196 0x1e944ad89191719) (w 0x1f143f287db05be 0x32c2fc85f30bee 0x256e5cf889b0fd2 0x27de35a83a713ed)) (q (w 0xb74507c5f90f89 0x226c3f4895b0f62 0x7dc0d78b0c9137 0x2cae2b18b2a92b7) (w 0x1e825c6c0710281 0x1f225cfc46f08e2 0x1f3c3ae878f112a 0x3d40888113112b)))) (q (q (q (w 0x4340878894974f 0x22565d3800901ea 0x7d2510ca211699 0xee408b4ba780e2) (w 0x2eae1be84c29753 0x2d325d6c0db027d 0x2a413b8bad16e2 0x2ebe06d8009014e)) (q (w 0x55a4d7c627135d 0xbb41cc4bb18516 0x201420e877c9767 0x2ede0ba895c976b) (w 0x27ce06d89f3175d 0x238a5d7c9730b15 0x238e314862706fe 0x4ea5dcc5f50fc1))) (q (q (w 0x9da4f9c0db13e6 0x2e5414e8173048e 0x2e9c5ca4bbb9136 0x2eec5d3c193031e) (w 0x55a5dec0db13e6 0x2e540b9807112b6 0xc5d38bbd0516 0xb743d849f393e6)) (q (w 0x1e3a5d3c7c505bb 0x135a5dec7cb08e2 0xd9a5dfc6430dd6 0x40c59f4bc18662) (w 0x2f161de895c9787 0x2cfa4f9c9f3174d 0x8c5964b3f821a 0x3645c64bc792d6)))))) (q (q (q (q (q (w 0x2f2e23788e09793 0x130a5e6c17304ed 0x2f2c3f44bcf86fe 0x3644684bcb8fb6) (w 0x2cfc5c4813f027a 0x2f4e088813a97a3 0x4ea5eacbd113e5 0x2f1c00442b38566)) (q (w 0x2cfc15982bb0222 0x2f5446b826701b6 0xace4f985ff0c0a 0x2f1e033806b0011) (w 0x2400e8b2d1441 0x260409d8111022a 0x235c06d82b31566 0x21ba5ebc9f317aa))) (q (q (w 0x9dc4f98bd7056e 0xacc5ea88d701b6 0x2f5e59f89f28567 0x6c5ecc2b504ed) (w 0x36c0a0803f0012 0x27cc5ea88d70566 0x27cc15982b917ae 0x36400e81408567)) (q (w 0x1e5423d880693e7 0x260c2514795973e 0x189c4564b9f8992 0x8da456c4130c52) (w 0x1b8a5ebc2bb0146 0x134c3dc46c58d8a 0xccc19583a897b7 0x235c5b787788667)))) (q (q (q (w 0x2f7e468813c97bb 0x245f0c1110279 0x231c5ce4be39702 0x51c4704b9d97c6) (w 0x2f745ce877891c3 0x2f76086813c973b 0x4ea5f1cb890279 0x2f8c46b40df81be)) (q (w 0x4fc00f8b8497c7 0x235c5c488d711a2 0x1c40fb4be397c6 0x2f765ee8be297cb) (w 0x16c5e5c1491795 0xcc44fb81d697cf 0x75e3d987b50f7e 0x146c1b784051605))) (q (q (w 0x1a2c27c83690dc6 0x1b4c36887df0d72 0x114c3f382f105ee 0x241419888ad15d6) (w 0x75c3ec87db0fca 0x7743148be70fba 0x1d7c02d8b3f173a 0x182446b8bdd00da)) (q (w 0x17fc27087e10c0a 0x43409d80b90c06 0x2f2c3ee47bf97c6 0x4ac02c835d0996) (w 0x1f8404c87bf08d2 0x182430186050276 0x2f8c0868007173a 0x2f74036875f00b6))))) (q (q (q (q (w 0x17e43f447bf91ae 0xbac25147bf8f7e 0xe043f144a385d2 0x1ae427c83690a2a) (w 0xbc417b86d30fbe 0x22b457584530fce 0x75c3ec87e5120a 0xcc423a88e10fba)) (q (w 0x1f843ed84e10172 0x180c30285ff0276 0x1efc3c885f90fd2 0x4345ce81dd0c52) (w 0x1d7c02d8be3167e 0x75e46b8bdd00da 0x261a38dc7950e35 0x5dc0fa47bf8946))) (q (q (w 0x138427d48ad96a2 0xbba470c6030bfe 0x7d24fbc38d0726 0x137a575c019003e) (w 0x279a581c5430bf6 0x279e2f585ed0646 0x61c120834d1175 0x18543098575038a)) (q (w 0x2eca0c3c62f0aee 0xfc0de424185d6 0x63c0a888c303ea 0x22c41b348bb8326) (w 0x25cc5454b9d87da 0x25cc2634a8b85d6 0x188c12585ea9767 0x1b3c4234bcb8b92)))) (q (q (q (w 0xe541774bdd937a 0x13241ef8b9e97c7 0x1c8e39184ea97cf 0xf0c53380050611) (w 0x18bc2a38a0a97d3 0x66419185289417 0x68c2994beb8bce 0x147628e84fa97db)) (q (w 0xb6a5f7c67903c9 0x20ba16cc2d902aa 0xb6e47a88130c6a 0x188a47ac9890fb9) (w 0x1d425f8ca6105ae 0x286242bc4d310ae 0x3c216fc2df01f6 0x104c3ba4a199136))) (q (q (w 0x8c5944bf38f82 0x1034209877e9653 0x1e24207881097eb 0x10743bd4bf597ea) (w 0x260c177477b8fda 0x17b44e485c30a46 0x104c20787e70fba 0x34406d82390fb2)) (q (w 0x54c202827504e2 0x1f6420987e68a47 0x5ac2918bd5051e 0x246606889188a47) (w 0x35c00481ad03ed 0x2fde48c8b89027e 0x1af405e80250029 0xbdc5b9836b133a))))))))) (q (q (q (q (q (q (q (q (w 0x43c046875f0fb6 0x16c5c4806d01ea 0x9ac3ef813f0276 0x11a45fb815902ea) (w 0x55c26684c906de 0x10443f387dd0516 0x1f642098409081e 0x56314840517aa)) (q (w 0x260c264831f15dd 0x2e1c1fe4025899a 0x942f7440981b6 0x1f9c3ee84118bda) (w 0x10243ec8413081e 0x10143bc8523002a 0x8e200ac2dd053e 0x102612485a30156))) (q (q (w 0x134c291c9070fc1 0x1af617b84ee8b47 0xbb41cd4aef906e 0x25f42638b7385d6) (w 0x11d45004b879542 0x17ec3ed87e101f6 0x1f8c5c382c70bfa 0x16c2ee4a018fd2)) (q (w 0x18540f982f70e86 0x16141b78545039e 0xb1c50082070b16 0x1f6431486270fd2) (w 0xc222eec5ad0fbe 0x1dec3fb4a0185d6 0xcc4411477b97ea 0x2e1e12482708fef)))) (q (q (q (w 0x119a5eac7150ae9 0x271219dc4850676 0x1e0a5fbc3fb0636 0x203a5fcc80b081e) (w 0x7c25fdc787081e 0x15a43114bfd807e 0x10022b4c2ed091a 0x545ca4bff8612)) (q (w 0x2744444015853e 0x9cc0b98a19027e 0x10145d380cb04ea 0x5414f8b951136) (w 0x22265fe81f4802b 0x2866174843b1121 0x2df42f583db0ab9 0x6440fa455d8bde))) (q (q (w 0x23444374191832e 0x30062908b7c97fb 0x1dea489c0d11225 0x1162601c4050bde) (w 0x18a419884d3174a 0x301623284cc974b 0x1172310c3df0c41 0x18bc4b2445d8152)) (q (w 0x2b463168ad092cb 0x1b8a4a9c62f12a5 0x32451d46e38956 0x30260d78b06980f) (w 0x1ab25e6c0dd1799 0x129c54f46ad895a 0x2a1e18e8a86953f 0x26d24e9c4ad13a5))))) (q (q (q (q (w 0x1454949b58c6e 0x292631b8a489527 0x1e8a3a9c4ad0ea5 0x6451047a38c5e) (w 0x30060a88c009443 0x264a42cc63310b1 0x12b438249938c5a 0x297631b8a5c8e0b)) (q (w 0x2c624fdc4ad13f5 0x12bc5ce4b198956 0x28a62578a28973b 0x28c254fc631153d) (w 0x12ac5734a31894e 0x26d625489b495cf 0x2972532c63314c9 0x12b43aa4a5d8952))) (q (q (w 0x23a625588e88eab 0x1c3a4e6c4af1399 0x18bc338470f895e 0x155e31985568ce3) (w 0xbdc1bf806106d5 0x6452a4c0b894e 0x30360b98a9094ab 0x1cf657385af0e79)) (q (w 0x277a4d7c3a7135d 0x13b2420c84109b6 0xc50a49df89a6 0x1dc2607c141142b) (w 0xdfc3ac4c1186fe 0x30560e781bc9827 0x305260bc39d08cd 0x1f6a60ac1f11112)))) (q (q (q (w 0x24542934c198bee 0x162c5788c1b899a 0x162460a816b02ea 0xa7c5ca82dd06de) (w 0x6f401d8086983b 0x1d7c03681f30077 0x158c60e87dd06fe 0xa7c5ca836f0b12)) (q (w 0x7cc0e7803a983b 0x25a40f9403b80da 0xa2c1394c1f80de 0x55c17482290a4e) (w 0x11842664c218ad6 0x2e540b581750a4e 0x1332611c2dd053e 0x30842b28c230646))) (q (q (w 0x1f7460f800901a2 0x5cc01d875f06fe 0x162460a817502d6 0x2e541b782dd0b16) (w 0x1d7a01dcc1d053e 0xc9c0444c1d86fe 0xdfc3af806d0a4e 0xc9e1b7817502d6)) (q (w 0xc9c0fa806d1839 0xdbc58981f0864f 0x149e01d829f172a 0x149c0ba816b1835) (w 0xdbc16e83270fba 0x263a193c29f172a 0x6dc004452781a2 0x2e240fa81f302e6)))))) (q (q (q (q (q (w 0x28be51781569837 0x1c2938b5902d6 0x307c2af8bb0983f 0x2aec19385210b12) (w 0xdbc5ca803b1836 0x307a01dc2dd053e 0x157c2c585211762 0x1af43ef43278b12)) (q (w 0x20dc13b815902ea 0x28bc3ec87370452 0x9e415981990bbe 0x34400a8627183e) (w 0xc9c3f3858b0a02 0xc9e16e829f172a 0x28be02d815903e9 0x55c0cc853d0b09))) (q (q (w 0x2d6413b81af048e 0x1c14f8b9503e2 0x293a55dc2dd01a2 0xa2c27781570a02) (w 0x1cf436387e70de6 0x54314862707da 0x5d43ef816b02b2 0x9e414f8b9505ba)) (q (w 0x1f9417b82b30fb2 0x18042fd89070fb6 0xacc3ec85f50fd2 0x2e5416e81750fbe) (w 0xd4c19f4a4f853e 0x157c0d786011606 0x5ac527852702ae 0xa7c5ca8abb02ea)))) (q (q (q (w 0xc9e19382dd000e 0x1ab219fc3311399 0x140427686f50d76 0x16143ed87df0fc2) (w 0x7d40ac87e109a6 0x2a40a043538fbe 0x16142f185278b56 0x286c119889b053a)) (q (w 0x25dc1a94a4f81a2 0x5540e78a4f0fca 0x5d40b581bd09ba 0x2e5401d81f503e6) (w 0x3440038005053e 0x16121a9c32705ba 0x13ac0ac8501182a 0xc9c3f084d309e2))) (q (q (w 0x16c1b586b70e76 0x2e541a982f70076 0x1f72527c629053e 0x170c2f18baf1616) (w 0x17f414e87e90fb6 0x226c45d824f0be6 0x1f9450d82330b56 0x1b741f6839d149e)) (q (w 0xdac35b88df0d16 0x189c3ef84dd05ee 0xec16e80150c52 0x2e541a9805b064e) (w 0x138453e4a4f853e 0x2e5c13b83070466 0xf941a98a4f02ea 0x344002829f172a))))) (q (q (q (q (w 0x2eda193c32705ba 0xacc1398b590156 0x1c06883270fb2 0xa7c5ca82dd000a) (w 0x14042fb8b7c864f 0x1bcc35684ef0fb6 0x2e41f886c70d72 0x5431482f70282)) (q (w 0x56460d87e10076 0x1f640d681750fbe 0x5cc004804310de 0x2e2416e81f303ea) (w 0xee14f8b95064e 0x2572193c26b027d 0xacc13980090156 0x293e1ce895c86a7))) (q (q (w 0x244255dc2f71039 0x9d2585c17502d6 0x40c5744b978032 0x279e0ba89e69763) (w 0x242e281ad02ad 0x7cc0b5817313ce 0x2ede50d8b8903ea 0xec14f8b95064e)) (q (w 0x247c3c8432785ba 0x1b7443487dd0bba 0xbdc1c0836b11be 0x16c0368b890ebe) (w 0x5d413587df064e 0x1de43f180150c52 0x55c15987d91136 0x178c2e0828f0516)))) (q (q (q (w 0xa7c5ca8bb70bca 0x9da193c2dd0076 0x17765c480d10466 0x13442d545e383ea) (w 0x1cec1f684f1073a 0xe041b586b70d16 0x16c036875f05ee 0xa7c5ca80150c52)) (q (w 0x1374293800890d3 0x21a40f981af035a 0x55c133826b064e 0xacc145828f0fb2) (w 0x56401d87e3176e 0x178c0ba87df02e6 0xc9e16e829f172a 0x8cc0ab81ad0011))) (q (q (w 0x168c27845278456 0x1adc345873b07da 0x1f7c3ec82f706d6 0x9cc0ac81750566) (w 0x16c00a862904ee 0xe0416e8b8901a2 0xa7c5ca806d0ebe 0x29c57482dc8b47)) (q (w 0x1f8c19387e50b46 0xa7c5ca8b890076 0x178e0d781568b47 0x2e9413987e10516) (w 0x243ed80a7074e 0x50407a80431152 0xbdc0b9816b02b2 0x2e5416e81750fbe))))))) (q (q (q (q (q (q (w 0x25c43f04869853e 0x3441f88c1b0d8e 0x18a417b88690172 0x7cc19387e5002a) (w 0x7d40ba87df02b2 0xa7c5ca82dd0b46 0x21bc0218352864f 0x7cc19387d901b6)) (q (w 0x168c0fa817302ea 0xc9e14f8b9505ba 0x28ca2d1c9e704e9 0x29c0b988698cfe) (w 0x247e159827304ea 0x7d40f981730cfd 0x1cda4b8c0a71712 0x1f7c28185df15de))) (q (q (w 0x9cc0ac8b7104f2 0x1f9c00a862704ee 0x1f8c48f87d912e2 0xa7c5ca83270076) (w 0xca458c491f85ba 0x2bbe0a2879092e3 0x247c06b80d110d1 0x21a614f8b9505ba)) (q (w 0x140c17b862911f1 0x7d40ac81750fbe 0x36c06887d91712 0x2e5416e80150172) (w 0xec3f187e7053e 0xee434813b064e 0x14a2193c54109c1 0x23ea294c4fb14fa)))) (q (q (q (w 0x20ba434c50105e2 0x2ba247cc81d0a06 0x4f248fc0d11502 0x2ede0378a81820a) (w 0x1d8a60dc06d027d 0x22a44374c1f88e2 0xd4c1e8806f0786 0x5cc06d895d0802)) (q (w 0xf4c51c4c2182ea 0x17aa51cc2eb05da 0x5cc0044c238a2a 0x35c5dd4c2596b2) (w 0x225ddc2dd053e 0x4fc4c28c2781ae 0x2e240f68918930b 0x21ac01d82dd130a))) (q (q (w 0x30a619284cc930b 0x1d7c10480850056 0x4fc01c80cb0702 0x1bc001836f027a) (w 0x30b61c0875e9857 0xec16e8c2b0fb9 0x26164c2886b06fa 0x9ca615c3a71631)) (q (w 0x2b42124c5eb0492 0x140c4154c2f858e 0x189c41f482b9032 0x261401d81f9002a) (w 0x543138718907f 0x1c664c2803b03f2 0xa7c004817312b5 0x30c64358b8905ba))))) (q (q (q (q (w 0x11d416489530a45 0x44c3c887db058e 0x22dc38a86cd020a 0x9ac0fb45238e2e) (w 0x21ac16e81410e2f 0x17cc4e987e49867 0x44c29187db0fd2 0x18a438a88ab1866)) (q (w 0x23f43ef8c31002a 0x55c43581cb1712 0xec0c982dd0516 0x2e92291c2b30fb2) (w 0x1f6c3f083a705ee 0x30cc07a81130bea 0x1f6447e87df1862 0x72c0fb81590566))) (q (q (w 0x17cc3f2886b1712 0x64c16e828b02ae 0x1140a04ba58076 0x1fa44b287e11606) (w 0x7544c281f9174a 0x72c5c488fd1862 0xb74145815710d6 0x1c5c291803b0326)) (q (w 0x55c0e5886b1712 0xec0c982dd0516 0x148e4b287e8808b 0x11238bcb9909fd) (w 0x148a5ccc2dd1232 0x237c3f287150be6 0x5419886ad1856 0xbdc4c2803b03f2)))) (q (q (q (w 0x2c0c48389708a47 0x5417b85230fc2 0x50407a810f0fb6 0x2e640f681750fbe) (w 0x72c0ea804501a2 0x1f9c3ec828b02ae 0xec16e82b30326 0x17042d1404590d6)) (q (w 0xfc44b280b90fd2 0xe9c34587150fca 0x1ab45ce86b711be 0xb7400a862905ee) (w 0x15bc435803b03f2 0x279a291c331130a 0x9d40b9895d0812 0xb7414f80db04e6))) (q (q (w 0x2d622d1c56f10d6 0x2c9a2e0c1e9036e 0xca436385430c8e 0x241c26f8b9d07da) (w 0x148c3f085c10bf6 0x138c2d187d905ee 0xb7400a86290c4e 0x2614435803b03f2)) (q (w 0x2b8447d44df8fb6 0x149c38181970d16 0x1c5c26884e10a6e 0xec00a86290662) (w 0x1f6443582dd02ea 0x116c47e819b0fc2 0x2e406b80db00de 0x5d459c827116b2)))))) (q (q (q (q (q (w 0xb743ed84df0fbe 0x25a449d44df90d6 0xec435829f03d6 0xd9c29684f08a47) (w 0x191c35c86f30af2 0x56405c83f10d8e 0x1bc08981f70282 0x7e400a86290c4e)) (q (w 0xbdc4c2886b0076 0x22a406881408a87 0x168e5ac800903da 0x168e2d180051849) (w 0x148c47e85430fbd 0x1bc089886f0fb2 0xb7401d84df0b46 0x137c30087e110d6))) (q (q (w 0x4f2022c0450fce 0x1b8c3f644df8226 0x150e40785238ff6 0x168e2d585fb09b9) (w 0xb7413a81ed027d 0x1f7a2e0c86b0076 0x91c281827702ea 0x226c0c9829d0e32)) (q (w 0xec16e85c104f2 0x170602285d510d6 0x7dc109804312f1 0x64c14e826b02aa) (w 0x1142ea856f0076 0x244358b890196 0xb742e080d101ae 0x149c27085288e33)))) (q (q (q (w 0x8e42d384fa920f 0xa7c4838153032e 0x1c64138856f0076 0x2e2402285d503ee) (w 0x34406b800908b6 0x1c6643582dd0b82 0x15ec17b866b0e29 0x189c38c87df0a06)) (q (w 0xec0fc80150c52 0x1f6402280b9130a 0x19ae16e85c101b6 0x164426885ab0fc9) (w 0x20dc1f784ed073a 0x16b42bd87151156 0x9b43ef883f0a06 0x1f64335815902ea))) (q (q (w 0x7e400a86290c4e 0x1144c2886b0076 0xb742e080db0172 0x164617b8818808b) (w 0xa2c13b8bbb140d 0x55c16e8b59048e 0x1143f1820b040e 0x23ea2e0c03b10d6)) (q (w 0x5d42c0899f060e 0x14cc2a2894e8cd7 0xc1c1f886c71282 0x1f8c00a862905e2) (w 0xb7443787d9008a 0x1f6c37f8b168e33 0x14042ef85fd0e6e 0x54313871911f6))))) (q (q (q (q (w 0x13440cd845b0fc2 0xa2c3f382790e2e 0x91c13b866b0172 0x21bc105820702ae) (w 0xc03781f70086 0x1143f181750b82 0x9c416e803b10d6 0x21bc38b84e10456)) (q (w 0x1bc22d81f70086 0x82c0ab85c10006 0xb740ba87e3040e 0x19ae022886b0076) (w 0x9ca373c36f0dcd 0x93c2d146ff8566 0x1f822d1c2291436 0x23a41988475158e))) (q (q (w 0x168a38cc0151856 0xbdc38c87e50152 0x40c3ec87db0f22 0xb740048353021e) (w 0x81c0ab866b0fbe 0x21ac02287e30416 0x168e09e80f50076 0xcc42d5839d1631)) (q (w 0xbdc2fd87e109ba 0x9cc37f824f0fb2 0x1f7c16e80150456 0x82c10381570cd6) (w 0xec43580450fc6 0xf0c5008c20906f 0xf1643582dd078a 0x1f6241fc2f70e31)))) (q (q (q (w 0x1f941e2883f12ba 0x7dc3ed8791106e 0x1c0218113020a 0x19ac3ef886b0b46) (w 0x16aa1e2c13d01ea 0x11d430b86a90b5a 0x13442f987e9058e 0x1bcc36788b709e2)) (q (w 0x1b0c0ac826d0fca 0x1f6c3c887190d8e 0x41417b83f103ee 0x28243ec80430226) (w 0x3d41e280b901b6 0x543148627027a 0x21ac33587df05ba 0x3441148276802b))) (q (q (w 0xb7400a8b8903da 0x1f8c105820702ae 0x5601d886b008a 0x170201dc46f0fd1) (w 0xb7400a800302e6 0xf541fe401590d6 0xb760678272808b 0x25921e2c49308c9)) (q (w 0xf542e845a38702 0x20a42d788248b83 0x19ae2d787c08c53 0x2592354cbf30f65) (w 0xaea31dc9530c76 0x12fa38cc2cf044e 0x104c3714225844a 0x20de00d8b968f67)))))))) (q (q (q (q (q (q (q (w 0x20fe11882270ba1 0x9ca38cc10b0e31 0x5d4138486b81aa 0x24ee0b88716920f) (w 0x1d16316874515a1 0x17ac4b8cafb0bdd 0x104c05f89388bd7 0x87c13049398506)) (q (w 0x2616114827084c3 0x1f1a4f3c515151d 0x1f4c3e687c9067e 0x134c3fe433f8f9e) (w 0x5417087ae9403 0x2fb44a5825e95c3 0x87c17084d302c6 0xd2c1e58a369297))) (q (q (w 0x166418781890a26 0x13b427885370b3a 0x134c0d1894b03c2 0x1a244a086f3114a) (w 0x87c12f86851256 0xff2342c2e102c6 0xd641cc46898172 0x28de31a86e49297)) (q (w 0x2c660a381450ead 0x2d22593c63510a5 0xc5944b49802a 0x2e5e2568bc09653) (w 0x2e660f1867906d1 0x20c25a3cb470c55 0x1d42418c317063a 0x1a4a5d2c0150c5e)))) (q (q (q (w 0xf6c2e94693802a 0x2f0600c813a9777 0x2d0a5f9c21d04c9 0x10f42084b43874e) (w 0x2a5e2d68a968823 0xa619080810051 0x20601f803716bd 0xda417b83311029)) (q (w 0x20cc3f14b5f86d6 0x1eec0b188149843 0x2f9a615c1e510da 0x2fb25f3c4c90c3a) (w 0x1b45824c318a8e 0x25860aa89609867 0x30d631783811361 0x1a9244bc89708ad))) (q (q (w 0xe0c2a84c3788ee 0x11e423b86aa8aa3 0x26ee20c89ba9873 0x2bf261bc479186d) (w 0xc5c4f04c3b8b1e 0x6743214c3d89f2 0x2c7658e84bc987f 0x3106140827d0c85)) (q (w 0x40c46245538aa6 0x310e036813c918b 0x29f427f8b51060d 0x31164a0853294fb) (w 0x2122623c10512f1 0xdf44294c49802a 0x14760b6851c9897 0x2df2626c50109f5))))) (q (q (q (q (w 0x2e92627c87f039e 0x27da628c547188a 0x314e26684c9091e 0x14be30c852f08ad) (w 0xb2262aca2312e5 0xf2c2df4c5788e2 0x2a362d68a8c98b3 0x2a0a5d7c51f175d)) (q (w 0xf740994a5194a2 0x251e00a894698b7 0x1324265843513ed 0x317e10f869298bb) (w 0x1b92630c2c30c79 0x278a631c01508e2 0x144a632c5ad080a 0x319e27684f1061e))) (q (q (w 0x2454634c35f05dd 0x56c12f4c6b8b12 0x56c4934c6d8502 0x31be0ce81a102c2) (w 0x253600a81a31299 0x224242fc01510bd 0x124c2304c7188c2 0x1672639c4cb099a)) (q (w 0x253a62cc59918b2 0xc4c288494f933e 0x7140e485790aee 0x14461cb84ca8627) (w 0x2a6a2bcc3d918d5 0x15962c4858b0aca 0x15944cfc38f17c5 0x2f8e0d182a49537)))) (q (q (q (w 0xcdc17a837706cd 0x2cc219bc6b10d56 0x2ce4138888915d6 0x134c2ce46b182ea) (w 0x2c3e4448b0e98d7 0x31d623482bd0c45 0x138263bc77b1895 0x6644ee4c798be6)) (q (w 0x1c46388855893bb 0x145e28b83950b15 0x2bf24a4c3311291 0x11842644c7b82d6) (w 0x31fe265838d18fb 0x2bc463f83931145 0x123c4b98c729903 0x321614884109907))) (q (q (w 0x4ea441c3931105 0x15742c24c878212 0x2da65b487e88abb 0x3226417846f1009) (w 0x1e92645c9b5104d 0x5640ef8c8d83ea 0x21fa0efc1f900b6 0x22d2647c1d903a2)) (q (w 0xbce179840b06ee 0x291425f840d0edd 0x1e7c6098ae2948b 0x20bc6088ae29923) (w 0x29165228c9108f6 0x2b8e1bf837d0ed5 0x20fa648c37f0ecd 0x18842f64c9387be)))))) (q (q (q (q (q (w 0x325610281f28c43 0x255c3bc4c978356 0x32661bf876292af 0x214a64dc6a710a6) (w 0x2a3a64dcc9b1822 0xbdc42b4c9d831a 0x1843b64c9f82c6 0x11c29f83408edb)) (q (w 0xd061be87e2808f 0x1ea229fc0610ebd 0x1e9e3d387ab13a6 0x1d8a3d4c46f0ea9) (w 0x1c2a3d5c77108de 0x25c31c4ca18c72 0x18c1b1845708a6 0x2fbc5b2436380ca))) (q (q (w 0x1a545a1445782c6 0x14542f74695928e 0x185c1a7855497df 0x2c407645558c26) (w 0x328e00183088c27 0x3296144822b05b9 0x4da35ec1630d79 0x25442f7413780d6)) (q (w 0x4ae41a812a92a3 0x1672653c105136d 0x1ffa654c21f074e 0x308a655c82308de) (w 0x3fc31f4cad8b8a 0x2ac44224caf81fa 0x1a3c143484585e2 0x1a3e10a885e850f)))) (q (q (q (w 0x1e4242fc3a10d45 0x15844f74ab188e2 0x32ce0e581569963 0x213a65ac16313bd) (w 0x68c40f4cb7881a 0x10743ea4cb98fa2 0x1dbc20e87569977 0x32f625f84c106fe)) (q (w 0x304a576c28b15d9 0x1d6260fc37f183e 0x1d6658c87730292 0x2c663c5841d105d) (w 0x304265dccbb0eed 0x32fe26184bf08de 0x11bc58c485190a2 0x103c3fc4cc1997a))) (q (q (w 0x330465f4cc38f16 0x1df4237878a997f 0x2b8c3a487ab0292 0x1e723a4c4b10ef6) (w 0x330652e8785028a 0x4a409783e10165 0x1d342b885d8998b 0x2f3a2b8c74f107a)) (q (w 0x32f465f87ab176a 0x20a44c988248f57 0x1f5c0d18822976b 0x2a440118b40979f) (w 0x2ed44134cbd9332 0x24864248920976b 0x2ef43e44cbf8a06 0x24fc02285ce977b))))) (q (q (q (q (w 0x21243058bd4808b 0xdf4281885914ba 0x331e28c8b7c97ab 0x219444785710979) (w 0x841fc898a8ae3 0x16bc23785709317 0x1e243c287870efa 0x31c4c745718f16)) (q (w 0x33265718b26931f 0x21860ff886116cd 0x140c1c481ff0af5 0x12860ff84a09997) (w 0x212436e8bab16d9 0x1d362a3874c96db 0x2eae0b8819709f5 0x3046608847b1825))) (q (q (w 0x304e3c2840f0fe5 0x214a666cbf90fe1 0x1e4a3a4cae30e92 0x223c9c773081e) (w 0x4fc0828837906e 0x309e50d8c270276 0x2d62667c06709bd 0x2b7a668c00902f2)) (q (w 0x35c51d4adf80ce 0x33562d7885899a7 0x26525e3cbc71759 0xf40394cc19982) (w 0x33660878ae899af 0x20c04383210055 0xc8600a86a68107 0x4fa66dc1050275)))) (q (q (q (w 0x335e06d813b19ae 0x1bfa014c0170051 0x77461046ff81b6 0xa9e00a82a69843) (w 0xaaa154c0150551 0x5415242ab802a 0x1c4e00a8712854b 0x2d92436c01510d9)) (q (w 0x129462b4b65895e 0x926145824898af 0x26ea2a8c62f0aa1 0x18cc66549bb8952) (w 0xd4e06d83529997 0x19c251cc3d11471 0x5444b4671802a 0x2ebe1758bae912f))) (q (q (w 0x2132457c2e1115d 0x18d439c484d802a 0x30ae00a8c2a8e73 0xc4a255c4ab16bd) (w 0x543a3414d829a 0x129625286c48627 0x28b2257c4af193d 0x5444a46c5802a)) (q (w 0x129e2538a448e8f 0xd8a44ac6351639 0x541304363895a 0x26ee31a89ba84c3) (w 0x211a516c2e118d9 0x545f144ad895a 0x291618e8aaa908f 0x26c239ec62d0e79))))))) (q (q (q (q (q (q (w 0x83c54d49b18c5e 0x12be17084ae9537 0xcda22bc2e108ad 0xdfc1b443378952) (w 0x2aae1bf8b648953 0x2c7652a801d1659 0x1622596c1cf02ad 0x29dc4364b5f8ac6)) (q (w 0x12825f1c67b01ea 0x303c4ae44a18a06 0x3ec3cd4c0f969a 0x327e4a6869318db) (w 0x4fc01e891f106d 0x28aa41bc0db0276 0x21b2515c6cf1256 0x14042c64cdd80c2))) (q (q (w 0x2d9266fc1f906de 0x3342670c57b0d66 0x311c0044cd1923e 0x13344cb844499c7) (w 0x33964b287ce888b 0x339e3e484750f1d 0x23e2674c3d108cd 0x132247cc9211326)) (q (w 0x1d1262dc48f18b6 0x204440788130e36 0x10d621a8a82901f 0xbdc3fe48138992) (w 0x2efa675c3f10dc6 0x151c618887510e2 0x21d61c08b6490e3 0x1ffa338c3810ce1)))) (q (q (q (w 0x12b25dfc94d193e 0x3ec3fe4c3181ea 0x8bc0044c9f8f32 0x1f1c20687ca99db) (w 0x248447c882a8f8f 0x1fbc20987809057 0x61e0c385da8fdf 0x208c40e8abb10ad)) (q (w 0x2ed247cc82d0ff2 0x169c138482b9056 0x1bc5fe45a782ea 0x8bc13a8c2502e6) (w 0x2ed606d86ff0566 0x31ea37fc22b0dfd 0x7fc3384bfd82a6 0x145d48a548ce3))) (q (q (w 0x2eec2d54ba9807a 0x2b64119840309ee 0x2ea400483bd1232 0x36c09d813f007a) (w 0x101452644f7906e 0x30be23a8c2e9753 0x213263dc6d50959 0x10344064cef8346)) (q (w 0x1d723f9c8270fe6 0x56448448e391c6 0x5644ef4cf185e2 0x33d61988b9899e7) (w 0x89267bc22f10d5 0xacc41b422588f6 0x33e65c48a808567 0x222267dc8a90279))))) (q (q (q (q (w 0x8cc4354cfd82d6 0x1e1c2818b5299ff 0x20e458c883b0e6e 0x1e1e4158849083a) (w 0x2d92415c0d51199 0x311c5b6483986fa 0x233603380089077 0x1f7c3f184a10ebd)) (q (w 0x8943c844a18f4a 0x311c3f187e90fca 0x19c3af42258942 0x8940a484a1827a) (w 0x89600487790222 0x2d4e258877b1991 0x2db63f48cd50fc9 0x8945a9883b0011))) (q (q (w 0x1d7a41dc4b10ef6 0x15c44668b538292 0x89441d860517be 0x15c648984b10ef6) (w 0x1f8a41dc10d15d1 0x2e545b6c7df16da 0x8940688ab29993 0x15c413c87870d22)) (q (w 0x896258877b1992 0x2f822b8c2d10575 0x20ec004869180de 0x1f12112c2250f0f) (w 0x2db4112883b802a 0x2db2112c4b10ef6 0x26025f0c7c5002a 0x892664c231111a)))) (q (q (q (w 0x312c3f14cd58bfe 0x12c43bd8cd51076 0x1dec033874899ab 0x1e5466047498962) (w 0x12c43bd87491502 0x22660c5fd0e93 0x1f1400a8cc112c6 0x1d22660c2250bfe)) (q (w 0x1d6226fc06f09be 0x3445d8813f00da 0x5466084df0012 0x89466a85ff0f8a) (w 0x137e4fa8008844b 0x1d26112896301b6 0x4ec5c480a91699 0x8943a480db027e))) (q (q (w 0x1d2620e8778844b 0x226c5e989130011 0x2db4489c2250196 0x16bc2a3818693eb) (w 0x1fa43f287e10a06 0x1c5420a86030fbe 0x61e42487430e6e 0xff440f839d155d)) (q (w 0x20943f98603019e 0x10140c388170c52 0x894258891313ea 0x56449941878bfe) (w 0x24242d7859b0bb6 0x1f7c3f487e50a06 0x1fce0c38be08c53 0x205e13b80ab1521)))))) (q (q (q (q (q (w 0x1cdc495873b0c51 0xe7442489bd0e9e 0x10141fe840105e2 0x20ec20687d9019e) (w 0x1f8c0c387f3044a 0x1f7c5ea87e88c53 0x1fce3f181871076 0x5643768c1b15c5)) (q (w 0x1f342fd82750f9e 0x2e5444d87d70fa2 0x33c20082f1002a 0x1f6c3d487e08ddb) (w 0xee41ce85fb0fd2 0x1f6437680cf07fa 0x18a43f98405081a 0x2aca0c3c225030e))) (q (q (w 0x1f82112c22f111a 0x11c425246298662 0x1de444d82dc894b 0x1bb6206841d0fb2) (w 0x1f143d4c5f9030d 0x23444db47d1802a 0x1c5466584a08fe7 0x12863d287df1092)) (q (w 0x25e440fcb530ef1 0x1f442504825971e 0x128457480088943 0x1f6456c80088943) (w 0x155a446c405081a 0x115425985750a5a 0x106420a850308b2 0x1f6c1dc8b408967)))) (q (q (q (w 0xbc41ce84eb0966 0x1de4067840107fa 0x1014206841d0fb2 0x1c5436a873b1896) (w 0x182442488650e9e 0x3d400387df0a06 0x10341fe87d88967 0x2a4625852d880a)) (q (w 0x12ce25980090142 0x1e4406581450ef1 0x51601e8105027e 0xe9c62b44b38966) (w 0x20dc3c887e50fb2 0x1f6c3e281031436 0x219449086d504f2 0x284054852d021e))) (q (q (w 0x1f7c28184b30012 0x61c3e887a90942 0x32c63b44a18fc6 0x12c4037814110de) (w 0x1f62259c4a10fa2 0xf4625840d175a 0x205a259c4b30fa2 0x2b64296840119e2)) (q (w 0x101420687d901aa 0x1d3c39d80091896 0x1f440c385f90fbe 0x2ac43ed41878966) (w 0x222abc9950967 0x1ea62508ae90d82 0x1d063f087410fb5 0x1d64078893101d9))))) (q (q (q (q (w 0x9bc09f816b00da 0x29c050809b1762 0x103465f82790012 0x12840c387a9028a) (w 0x2ec4607409b8fa2 0x282400489370152 0x26c3ef47d18fb2 0x1ea40a287870fa2)) (q (w 0x26e3f184a1030e 0x11520c3c06f10dd 0x219436a89951752 0x934074829c8943) (w 0x2b6413b80ad02d6 0x35411983bd19fe 0x1b6e36d8b968f0f 0x2eea344c4050d11))) (q (q (w 0x1f9a3d4c5ab0be6 0x302c3d3409b8136 0x235446f88ab0ebe 0x12fc05c86dd0fe6) (w 0x1f943ef8471094a 0xcc45ce44a58fb6 0x1f641d38ba106fe 0x180c3f08c470ebe)) (q (w 0x1f6420684a50f22 0x4c2252c7e50fb6 0x17fc25247a787c6 0xbac1e88bfe894b) (w 0x33245a683c38786 0x1c437818701b6 0x1a458244a5894a 0x12fc51586de8fa3)))) (q (q (q (w 0x1fa437683a70b5e 0x1b7e3f287d90fc2 0x89600480d10449 0x167418585b30d01) (w 0xe9c1f6808d155a 0x20b440e800909a6 0x11ac2368cab0ff2 0x1b244ca8b270d4e)) (q (w 0x1a063a7829b10ca 0x892376c3a718d5 0x15543724225894a 0x11bc36f47f388de) (w 0x17e400487e9045e 0x8961128bb5094a 0x17e4340840d0fb1 0xa7c2528603044a))) (q (q (w 0x264c3f4429f84ae 0x215c3f046818fca 0xbc436fc7df0fca 0x56434084050802) (w 0x33dc13c80d51566 0x89414f80090bf2 0x1f6c2ff84a50c06 0xa7e3608b94844b)) (q (w 0x1b244168abb15cd 0x1b8c2c883f0894b 0x1c2c8cb410172 0x1f6420688650d92) (w 0x1fa2416c225053e 0x36c5a048ab8d4e 0x20b6112882d000e 0xfbc17e830b0751)))))))))) (q (q (q (q (w 0x2356371881907e2 0x36c1e1c3c312b9 0x235405c88d29227 0x265459386c908da) (w 0x1f64206802d10ca 0x20b4112829f030e 0x1a9c2f987e8853f 0x1f64206882d972a)) (q (w 0x24c6112882c91ab 0x36c29685a91179 0x24c4112829f11aa 0x27b417748d5853e) (w 0xc8619087e89263 0x61c3ec4933881a 0x23542f987c51266 0x33f214fc29f044a))) (q (q (w 0x26644ae48d58416 0x164249bc0d51267 0x219436487d915d2 0x222c8c225172a) (w 0x164614f8591126e 0x36c2008cbd0a59 0x1644202840d0fb2 0x8944168591844a)) (q (w 0x26643d48ad8905b 0x8ce0048cff0466 0x164414f888d1059 0x219435384a48b23) (w 0x16c19f44a5881a 0x5400480d10282 0x1f943a987de867f 0xa7c3ec840d067e)))) (q (q (w 0x20ec252433f844a 0xcfc2fa82250fb2 0x20b641d88aa867f 0xe7419889a50e81) (w 0x3543f084d312ba 0x1d3c14d88650daa 0x1f9400a89bd0e02 0x20b43e285f50fbe)) (q (w 0x89414f833f0012 0x81c2af8586905b 0x215c14487cf02ae 0x1f4c65d835310f2) (w 0x1a9c2f10f9a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(10,516155),(18,134705812611288),(20,114910240563337),(29,138544975421531),(34,9150688575523980214422),(35,15906463915),(43,9334975834338937225364),(44,66498447057536491931697290),(64,71333560143779537324466315),(65,53198934853679317580349574),(77,614090803521052000414520320094),(82,116009685147786),(90,121508115734677),(111,7896026203352466604166),(149,8006828266634064593036),(155,84672462856327),(162,824243953288880161),(166,911232676960712175905661231149),(167,222104838832168),(174,31131758528153741401669642),(195,968374536943911051),(200,128104850071694),(212,17531121683048928624328710),(218,1058448728514674830),(235,12550848575),(239,3288653839),(274,313096002823412253829670445140625117134880),(281,5030639290086280484489550432911494),(282,837771247731761298),(283,56826413423925238221193362),(288,123159598211216),(292,1121523862846480534),(296,8117522241875204046988),(300,37783396502006285545832488),(304,11437499272096421175318),(323,4427475311459307946008),(332,136351858475160),(333,3449203),(335,2564882454464190958463495273136394712168226848),(338,1414163272303001642),(339,1414163272303001626),(340,1414163272302936090),(341,1414162721943142426),(345,14429904959),(356,104575551798932480008347677),(357,86322065784966),(364,138551150198940),(365,138555109933185),(366,968375087236792473),(367,316941063208429071974319644701),(371,220457719136328),(377,4722803379867155169302),(383,827042477460491792596444201032),(385,95),(393,4722789854223926640666),(396,1044962122311344342),(400,9297595912347154079776),(403,16242204843),(409,3357699280217485934598),(411,8276050094276458852959615952977930),(412,128658296430691),(413,8302021236950171861131),(415,22107777147089522175499879846191423022083995295776),(416,16106922065),(417,747680009636225049),(425,56093474927052569587461374675154821085215952314088094765167748514400107446310),(426,136904768684149),(427,9298244509318241714379),(433,117580801518802893183246351),(468,27506272503542194532073478),(471,34457559077345613054541842),(472,6937420966373282454330931436748870),(481,73148498570861897797746822),(482,1013431426757615773),(506,136903694131305),(507,9187577558973267247304),(516,134704335896755),(520,136904298659993),(538,1085491220020142233),(541,123709622419609),(543,136903761952921),(544,1117015867454570701),(546,9150598488137800417432),(555,255044061059643067450268180494),(557,129204361674891),(558,133055739748507),(559,102261762416683),(560,136904298930380),(562,123709622509772),(576,37480131907821365445066780),(590,8265136760399987286172),(591,1135030266232520860),(592,35726045065102131811438679019443453978),(593,1135028616763613340),(594,343044839668449622939763334394268587900960),(595,7140032177224344669734709418975264),(596,12322861942083848118286),(597,100953940049925980071526414),(598,1558304301117038618),(599,38689869460746877603864623),(601,119857237205085),(623,10067525766),(634,136355079839911),(635,623996742166805835104738795676),(646,1013428126947156118),(647,648596970684858415),(648,132506252443793),(651,1085494517279621265),(654,1121523315976298665),(657,846818694760842776950768074774),(659,73448995856160252103032966),(660,9150666051479267508390),(662,945838393240854617),(663,517286689427102108695301729244003095109658),(671,9664061455),(673,846824135148410040490903928854),(680,13577366650333038387277),(681,123617277286611945135743031),(682,63140926257732844179407098236942032968),(683,539789009958194154110284447776),(686,76171514199765411257778348),(690,9187564032779745624237),(692,626471413208890032881357258924),(696,6899884019420209848474),(700,1085489020795486384),(712,2564882454464596643793769485106281904167673888),(721,13577366650333239312401),(723,8966158076143683952815),(734,36272091640008665385730100),(736,1135041812513841332),(745,1135043461982617785),(750,1094475326510383247),(753,1058444880224018600),(757,9298280542513306992820),(760,1121523865061097589),(777,6789217056979600720008),(784,9187568541327712297144),(786,1914089222441615402),(788,15704219723),(789,237503102304318),(796,213856219643910),(797,37783101309053563100954672),(798,213308745809960),(799,222652312666118),(800,224851335921670),(801,224853617901608),(802,1896072624640409638),(803,3481969),(804,2810167),(805,3547451),(806,113643749955257344492765209),(807,216057524879400),(809,3186971),(810,3547421),(815,3318049),(816,218256548134952),(817,220455571390504),(818,3187043),(819,3187015),(820,3252597),(821,9150404784419448447030),(822,3350823),(823,11745280135),(824,37783101309035418944151566),(826,123709890977992),(827,38689094494803009225408526),(828,2744623),(829,3547439),(831,94018647244934),(832,76171255404840551293894712),(833,3088695),(834,2434173912501107104681488659439663),(835,2941263),(836,118211593576471),(837,3449175),(838,3547447),(839,54101644302786668746031130),(840,12550791307),(841,4722789854223926706202),(842,287236849089221411937397956634),(844,9529679895),(847,94905289007684416478355482),(848,218258695880776),(849,3099395317538511470598),(850,222656742391880),(851,4612122917624927993888),(852,9150548930945954291766),(853,224306009833544),(854,12322906983029065572432),(855,6774587279321063975440068133847110),(856,1040432681274704047),(857,3023183),(860,3481935),(861,3514703),(862,13208337187767973240879),(863,186372858675272),(864,11745312907),(866,63145348290971402350547985950191345693),(868,3514711),(870,3383643),(871,3416411),(874,3514715),(876,222108463186019),(877,1562807900677210182),(879,599233709660650295198338236454),(880,114852675792881974466011165),(881,12618090910408166268950),(882,38689205319407381120532512),(883,623996742093032377856328007761),(886,111829881547431942942285874),(888,38689094629935189986885658),(889,3481959),(895,1094492919233421375),(896,3416427),(898,3948044635120968810538),(903,34760602292582301121052759),(904,37480832969660159670714408),(905,11585118278274758623261),(907,1040455773099180166),(908,6899906541816393212043),(909,1135030266030686301),(910,8892375597952793968813),(911,14698127502),(912,121510196510920),(913,35063091988392191936053318),(914,35063092006408789468790858),(918,837771247530205330),(922,1035946675981058201),(924,299616551934922587820161171488),(925,3449191),(926,309521584070549424160954171448),(927,15101198429),(928,12766200861172890746906),(930,37783396492988639789695036),(931,579403092211662194060695167008),(932,83571004678233),(933,190773858123838),(934,316950433269073898224575283262),(935,230906032537662),(936,233105055793214),(937,38689869442725882091987006),(938,4722848418613416312894),(940,702645114417979425),(941,96218677100583),(950,1089950282311655439),(957,1117015867252736089),(963,74962366902101368617779347),(969,7895909108658951888924),(970,1135026963334570077),(971,1135039063399211180),(977,309519165923766777377276010522),(979,74054823978158554413744268),(980,74962366951659658565591218),(981,58491143595840570179890746128945889312),(985,103367622207080622914215958),(991,1135030815786868892),(995,8265105217604838694970),(1000,1085463728873414795),(1015,8486466127797655748697),(1017,34712091304462109805519034292060691644959003492384),(1019,1135035757280059467),(1031,41875712504037242514240564064210632764),(1033,132506252443801),(1035,8929174493463661822102),(1039,83572548182049),(1042,824243403533066273),(1045,986407080079843475),(1046,22107777147084370828776815376066971337242935230496),(1048,1094495120404390089),(1049,95667176218673),(1050,14832836817),(1051,14429913271),(1052,12322934004627232448526),(1053,1523775),(1054,3449209),(1055,9298262511619103187123),(1056,8966176093294126874824),(1057,119311441690777),(1058,111229698818183583327068231),(1059,11585037196439035723823),(1060,227057741840446),(1061,100617260548153),(1062,4722789853673566847002),(1063,38690090862203211029659704),(1064,5111523785540740455760710173442080),(1065,38689205319405182097276960),(1066,3121467),(1067,316947410622438425180156444710),(1068,36574286196931022201487422),(1069,9150666051479267909830),(1070,9150670557827942711496),(1071,284752506234715910802440798214),(1072,38689795660254834403434513),(1073,91277699689437103546294314),(1074,235304079048766),(1075,38689094494807957900247062),(1076,1040432130981437511),(1077,968375087236792467),(1078,11142315338119512449038),(1079,118209782169742),(1080,4237642543515028428393852329292736487647207468),(1081,132506722082992),(1082,12322934004626560786446),(1083,118211527385238),(1085,121504357154906),(1086,1139543212648366288),(1087,1121528814205984944),(1088,1044962122311065775),(1089,123708548259985),(1090,14429659278),(1091,14429667481),(1092,96768768655499),(1093,128457260727661745998151750),(1095,3514721),(1096,132506252411081),(1097,3449143),(1098,63145469517485573163278127267844948048),(1099,232760536037143348928926007322),(1100,3416379),(1101,12416393279),(1102,86322065850502),(1103,10537361542),(1104,3099395317540793450536),(1105,139103322218696),(1106,3481903),(1107,120406926311558),(1108,14698111110),(1110,1040455770549117063),(1111,38689426680315922522431502),(1112,2810191),(1113,1040432131183337622),(1114,316941969755201819257287737366),(1115,3416445),(1116,1121530462063755417),(1117,1053944579802652841),(1118,8486326530506415587462),(1119,213310893555784),(1120,10335903790),(1121,101716571013289),(1122,10537345171),(1123,12550611091),(1124,84121901645882),(1125,120409073827982),(1126,80274080784518),(1127,102814740201606),(1128,12550627462),(1129,96217603424395),(1130,1085468127255666827),(1131,12215238719),(1132,1400971),(1133,18136064257745605194104854),(1134,14698602643),(1135,3383631),(1136,127558852501670),(1137,3772884742330222956271702479470606),(1138,1139543211977187537),(1139,2842967),(1140,34760011924706101771681818),(1141,16644055165),(1142,9187528005075795230806),(1143,1139547611231748312),(1144,16644055153),(1145,1139534415011577968),(1146,16913268865),(1147,16644833409),(1148,41875590789774393216681319939998990374),(1149,1044962120432017583),(1150,1040432130981970062),(1151,8486484121853924925523),(1152,8929260079443331440723),(1153,133055537406035),(1154,12550070355),(1155,1040432681274720431),(1156,13208413754460270542886),(1157,8634085096041432768608),(1158,12765709902292852490266),(1159,972895731307430035),(1160,9150670557827942449320),(1161,73148498570861900012339334),(1162,132505715417264),(1163,36573880323514957748928556),(1164,12282282131),(1165,833263249520951440),(1166,41376927422658410936198717563786805270),(1167,12349530259),(1168,38690090808160015501213752),(1169,118207634555014),(1170,14429642890),(1171,17833685210871661313736710),(1172,1918659564040838266886),(1173,3416435),(1174,91277847263391892178780174),(1175,1612380482732572742),(1176,76473708761179823500034248),(1177,69521167552047272040751238),(1178,13651153631026661179442),(1180,316949223900415307494430392345),(1181,8523413693229625057414),(1182,13208332681418425950255),(1183,1117027414004408500),(1184,3481963),(1185,103915594293390),(1186,96218677321870),(1187,11585073225236054728730),(1188,13355929156955450859567),(1189,1008927826593251472),(1190,38689574254271261716135983),(1191,1085497268072161446),(1192,108208048306936699987705926),(1193,14020088508102268911676),(1194,136905573990505),(1195,136349642858551),(1196,69519986919883712622649478),(1197,6862977020473640075402),(1198,1035946125889290374),(1199,134704738697416),(1200,136351858401432),(1201,1035928531287302278),(1202,13577366650333239574576),(1203,85770296074299),(1204,11476779147),(1205,118211594215559),(1206,121510599164104),(1207,995413729243439254),(1208,76171514217785310546690228),(1209,132506252378321),(1210,9597706286),(1211,120406590734470),(1212,10335953035),(1213,69519950030907412308934790),(1214,9298280542513307254996),(1215,1044953869195321459),(1216,1094477526070509718),(1217,15101264077),(1218,828762948898177171),(1219,15101296841),(1220,16912490593),(1221,14564253847),(1222,136905573990569),(1223,828762948898070675),(1224,123709823754385),(1225,37783396492988639521259576),(1226,38689205319407381657403424),(1227,15101239504),(1229,4612122917624525439038),(1230,3357685765020355543046),(1231,132505379938449),(1232,1121520016703504534),(1233,1135037413930541228),(1234,7505387856700126030729720984199195),(1235,13356005721448725102666),(1236,1121528813870252208),(1237,132502963167313),(1238,9298244509318241820880),(1239,2332717292293872877564855278870554),(1240,37783101309054662612598832),(1241,287236849347507371761057022026),(1242,1585329197751697440),(1243,84672462856331),(1244,12654745688531666354198),(1245,1585333595798052896),(1246,228707009282110),(1247,316950432568012044583183843357),(1248,15200693646216236204092),(1249,9187577559523492823249),(1250,1035946675981140168),(1251,316949223531480426020239458329),(1252,1121523865061089449),(1253,1121530462130856089),(1254,34760417753075723381850126),(1255,75264635363109005894017224),(1256,1121520017039089872),(1257,12618090917005437370455),(1258,13208413754460270772294),(1259,824256049930616982),(1260,950360688727310483),(1261,1121523315976634537),(1262,1040455771153162409),(1263,13208386729564038815782),(1264,1044962122311319752),(1265,1121530463808970968),(1266,9187514500331140169928),(1267,75264524642109965081100456),(1268,614085967264501865862003212471),(1269,891425031574052344718489616454),(1271,1121528814205984976),(1272,1228827),(1273,118210855911559),(1275,123709286916241),(1276,100953275899619970961358928),(1277,34760417753075723381850138),(1278,221199),(1279,9298244509318241714380),(1280,8486484121854260568154),(1281,316950432973898964300431056925),(1282,9187573055923462799573),(1283,100615448510598),(1284,12282159242),(1285,37783101309060161110409278),(1286,123708816728209),(1287,2072634),(1288,127558852591655),(1289,127000640020519),(1290,981886983818403975),(1291,1228815),(1292,132506252288153),(1294,76171514199766513923891408),(1295,1878060425422848074),(1296,968389380887666823),(1297,9187573055923462873301),(1298,1508769654561849426),(1299,12322888963682014994439),(1300,264950604278852041718247383122),(1302,11437526291494759424041),(1303,96768767614991),(1304,12618009843415447429145),(1305,792729753094414482),(1306,3357699280767241740306),(1307,36573585135081780064796704),(1308,1080987619922960528),(1309,10067517575),(1310,85222285721734),(1311,12282085511),(1312,1163287),(1313,188431),(1314,1135044011537080521),(1315,1261591),(1316,13577366650333239771233),(1317,9187564043226314358984),(1318,118761685434451),(1319,1035946121862627411),(1320,136905372737756),(1321,3039579),(1322,118211594018951),(1323,1634898480936575074),(1324,856719797112265680849350508615),(1325,26297235971935726618165258),(1326,508960090381549630),(1327,118761685926041),(1328,139103053611165),(1329,10066550799),(1330,114852565094406983399596124),(1331,8929206035155875692742),(1332,1085494518957547718),(1333,1085494518957662409),(1334,1121523315976626377),(1335,132506990485703),(1336,132506990485680),(1337,1504253958830006342),(1338,123624987904019421229932562),(1339,1261583),(1340,118207567044679),(1341,14698373270),(1342,1040455773099180175),(1343,127008090284167),(1344,10537255051),(1345,132506252443860),(1346,132506252443863),(1347,1089990971021205705),(1348,8929264583050610270409),(1349,9298244509318174744777),(1350,1666466566462398514),(1351,8560329705972183711912),(1352,8929061901822569136274),(1353,1089998115900416135),(1354,1121523315238314134),(1355,136901546647641),(1356,136905572950073),(1357,1121528812594897041),(1358,136903762043084),(1359,12987070831177098764368),(1360,9298280542513307295960),(1361,76171514204273961841959128),(1362,9298280542513911234761),(1363,9187564045425740357849),(1364,1139547610493149365),(1365,12322888965331752198158),(1366,38689906390261073732845630),(1370,1135041812513849533),(1371,9335174030111171870889),(1372,139103322177736),(1374,1812127759),(1375,225331384385906642157557702662),(1376,132506990280785),(1377,75264192600716640590938286),(1378,8892393620597372199057),(1379,1925244),(1380,9187573052624927908041),(1381,134704336044232),(1382,9187564044322335940742),(1383,921139219441970303187357958226),(1384,14020088512500852293692),(1385,13208413748962376736809),(1386,819750800968704143),(1387,127006881923177),(1388,1094493471136735379),(1389,1094493471136465043),(1390,1085495067505270953),(1391,13624287371),(1392,102266795712559),(1393,131951059804241),(1394,1089990971155439762),(1395,12618090910408166268998),(1396,12282183827),(1397,96768768532615),(1398,1139547609419407541),(1399,85768416796697),(1400,139104932864208),(1401,2974031),(1402,8892375600151817486536),(1403,1121528813870399686),(1404,9187582063123053093072),(1405,1135041812513890484),(1406,8929061902373466046630),(1407,12282175630),(1408,123709890822301),(1409,1062978720112394410),(1411,1085463729074946190),(1412,120406792102030),(1413,74962293209700666021634215),(1414,8633913992245169733770),(1415,8633913992795529773222),(1416,1044962122311000233),(1417,1085496716772638891),(1418,12550643854),(1419,1630361895557619754),(1420,9298275989428407902297),(1421,990895282651816076),(1422,73148055835457595490033799),(1423,1630362445917298730),(1424,118761685434503),(1425,1040428282691272873),(1426,1085497266528559277),(1427,36573585135079581041541152),(1428,118761685573767),(1429,9335169526511208620205),(1430,130304208887976),(1431,118207634620554),(1432,98416425255046),(1433,8633913992245169840270),(1434,114852675792886373519163437),(1435,8486488680432355401862),(1436,1040432681274695830),(1437,8523413684433464967302),(1438,14429569159),(1439,14429937811),(1440,599232499111764944048062873734),(1441,111829918476942290041921591),(1442,1878064824006098994),(1443,38689094494803559316799526),(1444,11437499272096421175334),(1445,128107534688406),(1446,1035946125889290383),(1447,599232499111764944048062873743),(1448,127008760782983),(1449,79171347030041),(1450,995413729444282515),(1451,963870386017198219),(1452,101167352037514),(1453,1121528813870399654),(1454,11585118260682304167978),(1455,1139543210835968173),(1456,13651113095330943262770),(1457,1121528814205796553),(1458,1504258906229702670),(1459,13577380161131920097297),(1460,9298140851200600817696),(1461,1008885488952279121),(1463,11745304711),(1464,127004801458239),(1465,131955691233424),(1466,842272098110234792),(1467,8892118868581959295122),(1468,1085463729074913426),(1469,1135037413930442924),(1470,9298244509318241452204),(1471,1531994),(1472,102814606057614),(1473,14630608971),(1474,842269348727054478),(1475,1103483076057931942),(1476,11745247375),(1477,100616522227758),(1478,96217603424391),(1479,12282183833),(1480,11745280146),(1481,10067525678),(1482,12483674175),(1483,1504261105521393734),(1484,232756908632441156741873614862),(1485,12550586502),(1486,3247018815225808371782),(1487,9298172442927037055132),(1488,15436791879),(1489,127008760971335),(1490,1909594969065898043),(1491,12483739711),(1493,1040455771018895529),(1495,1121528813467541680),(1496,12282208403),(1497,1085491220020134100),(1499,11745337483),(1500,2072682),(1502,8265123232005697019962),(1503,4746623636264449059828274559336495),(1504,10335936647),(1505,14429692051),(1506,8966153565944704819334),(1507,118209782104209),(1508,118209245298823),(1509,9335174027362191507637),(1510,968374537145409671),(1511,9298212957725321977899),(1512,14429937839),(1515,56826413423925238221193367),(1516,842273747109200022),(1517,8486321992267675230262),(1518,38689574254288856049762330),(1519,12550520966),(1521,15975362285431414972443),(1522,96218677297287),(1523,1103505618395398300),(1524,599232500292505206097327055048),(1525,131957033476281),(1526,13355929156955920621615),(1527,1121528813870317752),(1528,9335151509361906786461),(1529,93694038682141518159069203),(1530,1117015863091470423),(1531,1049465171511795922),(1532,8634085116382599127127),(1533,8929233021562488823895),(1534,8929061902373466005673),(1536,9298280541963685331113),(1537,8560298174177856389209),(1538,123709488234700),(1539,10268844167),(1540,1085496714558021774),(1541,12322888965331752443921),(1542,73146875099735434166681735),(1544,9297861653862831333457),(1545,8855401009271242760281),(1546,8744810635517526139046),(1547,990912328102002771),(1548,2072666),(1549,11745280145),(1550,9664471121),(1551,8043483056850581823569),(1552,131951059410991),(1553,1121530463808970936),(1554,828762948495360138),(1555,1094475876802994314),(1556,123709018415241),(1557,747786514375139103323181146126),(1558,9664602193),(1559,114852565094406981922807837),(1560,1558330690402746459),(1561,132502896590993),(1562,37783101309054661404524561),(1563,1824026575072108616),(1564,1837537373954220104),(1565,6863017558368784269427),(1566,1044962122311319761),(1567,15089702393262884872232),(1568,1842038771873669164),(1569,11745312913),(1570,1914089222441812010),(1571,10537279627),(1572,227057741840443),(1573,38689795628729638756794400),(1574,127008760971369),(1575,623997044324487282614945054891),(1576,37783101309056862575353898),(1577,123709554925713),(1578,9187573055923462873297),(1579,12765583798204147130397),(1580,921139219441970303187357696050),(1581,1013427026764472460),(1582,123709823328401),(1583,38689869402176441069002778),(1584,14314948153214964662301),(1585,316941969976580762539573641245),(1586,1121528813869506649),(1587,891425031574052344718489354278),(1588,130306960687304),(1590,8633778846318163615771),(1591,2176963526717933445159),(1592,1121528813467566281),(1593,136904298856605),(1594,1139544861981777981),(1596,16980459747),(1597,1932103070188789786),(1598,136904298954956),(1599,136904298954897),(1600,139104932864145),(1601,1121528813467705501),(1602,136904298651801),(1603,14698127510),(1604,9298276025712023183453),(1605,106394622792077815088644128),(1606,96768164479022),(1607,1121528813870096557),(1608,1035907085978312785),(1609,9298262516566905512115),(1610,788225053955334286),(1611,842269349196734606),(1612,981863890114265169),(1613,5111707005503401682144930084405280),(1614,70126220951324129169359015),(1615,8486484144393913065499),(1616,200662080110598),(1617,126457260597387),(1618,1094492919233421465),(1619,86321730297995),(1620,111829881506892948957519927),(1622,9187573055923462537397),(1623,1824007880823758854),(1624,9335174030110903369933),(1625,98967926169768),(1626,108203104088588605979025455),(1627,316949224343182218854067060792),(1628,8855491099955487432747),(1629,9150422813660022513722),(1631,316949224232528776009641082936),(1633,9298122867041077305433),(1634,56826155056903920744022156),(1635,76171219020334484220641449),(1638,8634085150470546735193),(1639,14698029195),(1640,127005942538378),(1641,12282110087),(1643,968374536876720262),(1644,14698340499),(1645,10537320587),(1646,11142315338119512449041),(1647,1085497259615461425),(1648,316946806048848149575692058638),(1649,86321461862534),(1650,911194597937239145633626406960),(1651,8043618171438351753274),(1652,8117553800061904306330),(1653,846820508149126330986011484182),(1654,842273747645841542),(1655,38689574254270711356317722),(1657,13208620921142909927527),(1658,2170450587824128541388212506279950),(1660,96217804718219),(1661,14698004614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526919,get4 s2526919 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526919 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fca43cc0150dbd 0x175c3f488490e86 0x1cec20c841509de 0x14ac3ef80150e9e) (w 0x1004178856f10f2 0x1fce04d80d5080a 0x543f985f50dbd 0x5640b584f506a6)) (q (w 0x2ac40b82f110d6 0x20b4202852d0802 0x89419f800901aa 0xcfe04d8591053e) (w 0x16c03682f711c5 0x1f6435380d10282 0x1f3400487d70f0e 0x17cc19043538be6))) (q (q (w 0xa7c2c8833f06a6 0x1e1c0044225844a 0x1f6420682248643 0xa7c2c8833f0642) (w 0x82c0b581f0844b 0x89611287da853f 0x226c379892f04e9 0x134c2cb8aad0e4e)) (q (w 0x892190c7df0fc2 0xd5c233433f8c0a 0x2ab42ec839d0a02 0x134c39b846906de) (w 0x1f84424899510a6 0x1f1400a87df0c02 0xc821a9c7e90b5e 0x10041ce82f10c02)))) (q (q (q (w 0x1f643bc80cf0a5a 0xd4c202840d083a 0xc863f287e90b5e 0xc82055c0ab13b1) (w 0xc8604d8225067e 0x17f419085f70449 0x4444678225844a 0x36c3ec4321844a)) (q (w 0x244a19fc40d0a5a 0x103419f87d90152 0x8941908b9516d2 0x20ec35388f8867f) (w 0x56419087db06a7 0x10c19f803d03ee 0xcfe0038913044a 0xd5e20689130fb1))) (q (q (w 0xd4a19fc007067e 0x1a0413c826f02b2 0x2405080a71076 0x9be1128321067e) (w 0x1a04137827910d5 0x20ec00480a70fb6 0x9be19f8321044a 0x2451e80a90a59)) (q (w 0x89419f826f06a7 0x1fa423d879084df 0x894454826e867f 0x21422c8c60304df) (w 0x12943ed46818fa2 0x244c2c8883b0fb2 0x40c38d44a5800e 0x2441d84b1132a))))) (q (q (q (q (w 0xd4c1128591094a 0x9bc3008225094a 0xd4e3e8874684df 0x45c2ab8043172a) (w 0x2274190809b044a 0x1e3a1abc357044a 0x543e987c9135e 0x2572252c7d90aae)) (q (w 0x40c25280a90142 0x284054852d01ea 0x17d4190822506ae 0x9be13785f704de) (w 0xd5e00481050f29 0x4145de8cef0f35 0x17cc1ab44a5842a 0x1f642068b95132a))) (q (q (w 0x16b44258cb686af 0x29c05080a90b56 0x1f6426e8b9506ae 0x414021835286af) (w 0x10c34043538012 0x1b9a1a9c3530012 0x174c39c82eb05da 0x16ac13985ad04f2)) (q (w 0xd4c05380a10152 0x1f6420683570be6 0x9bc112809b0fb6 0x22f21a9c32109ba) (w 0x3d406d8233094a 0x128423887a509ba 0xd4c11280f501b6 0x9bc3ed8b950962)))) (q (q (q (w 0x1bfc0ab42338642 0x55c6528b188643 0x1f6c23784a086af 0xc8464d835701b6) (w 0x10c46a87d116ee 0xd4c11280f50012 0x26c13782330be6 0x2b643d4886a8467)) (q (w 0xd4c11980a70152 0x17f426e826f044a 0x89613785fb04de 0x2712119c0a912b9) (w 0x2094004426f87b2 0x22190c22515d2 0x8940a28a0912b2 0x134c58b43538642))) (q (q (w 0x1e440a3875e86af 0x40c09f806d0943 0xc840a280090142 0x1f9c0a2c353044a) (w 0xc861d5885e844b 0x9da1a9c40507f9 0x118c43742b7856e 0x1458e446392d6)) (q (w 0x14b62e189ce894b 0x2cda059c0b30261 0x29141cd413181aa 0x164630e85e88aaf) (w 0x2ce22e9c03d0011 0x2f1c66b468197d6 0x1a0e34182608dcf 0x1f5441380610ce1)))))) (q (q (q (q (q (w 0x20bc410876f0f5a 0x1bfe06c8a3a8ce3 0x2b6a393c6750995 0x8d42d5473981a6) (w 0x8d62e183b50bda 0xc6e533831b0b21 0x30023a3c5150631 0x145427d8787831a)) (q (w 0x167c1fd479593ce 0x1ea618f83170bd2 0x27923d6c1591691 0xed62148a05076a) (w 0x16ae1e983df0b55 0x228a3e8c0d91641 0x34c5aa47d3950e 0x4fa3f9cb9f022e))) (q (q (w 0x21dc1774825965e 0x123c0818825026a 0x1a3a09ac3590fe6 0x1ec416c8255058e) (w 0x1f143c887e90532 0x25140fb815702b2 0x41400380f516ee 0xc4a347c03d0086)) (q (w 0x1f9c16381a30c5a 0xc0c3c887e10fd2 0x20b61818848904b 0x2efc4498c6f04c5) (w 0x20ee181874f0626 0x201c5e7806119e9 0x212e18188230ee2 0x1f243e786db0959)))) (q (q (q (w 0x1a3c41287a48db7 0x1ec2347c10501ea 0x1a3e347882592ae 0x1fa43f182c70c75) (w 0x28cc0fc87910fc2 0x209c3d1879e8c77 0x1ef2413c821105e 0x1f0c3dd878d0f46)) (q (w 0x18cc31688288f1b 0x214616289268f7b 0x217e41184ad100d 0x219c131815b10a1) (w 0x543a788931076 0x1e8c3b9483b8606 0x20ec14187830f0a 0x1ae442f836b00ca))) (q (q (w 0x1ef44de87510d9e 0x18ec3d288270f1a 0xbc436d80150d1e 0xf8405c80db07f6) (w 0x2f9c09f888507a6 0x414021803d173e 0x11a409a8007005a 0x3d42ff85fb0be6)) (q (w 0x4d618184cd06de 0xfec27980db0469 0x14b42f4800712de 0x2f9c3f983d3076a) (w 0x4d43d48b0105de 0x17fc2f984cd06b2 0x4d4492813a826b 0x18b407d8bdc846b))))) (q (q (q (q (w 0x1f6c3c887e10fd2 0xc0c5d387e70f8a 0xe6c06d83b509e7 0x13344c1813b173e) (w 0x17ec2f984690946 0x4d411a89790bfe 0x30ac6728cb8876b 0x2294610884b03c6)) (q (w 0x19c43de87510c8e 0x1ea418187a515c2 0xc5c1fd85a509f2 0x36c4b9839b063e) (w 0x4ec360805b06de 0x123c5408493099a 0x4d411a8979076a 0x4d62ff85fb0be6))) (q (q (w 0x8d600e80190801 0x1fa42a3862f1405 0x1f8c3c887db0fc2 0x13d413b431f8606) (w 0x36c1fe84010b52 0x100411a8308876b 0x2272247c0db10de 0x4fc09d83bd046a)) (q (w 0x248211ac0cd14be 0x1f9c3bc87dd083a 0x8d611a8303104a 0x140400a849f076a) (w 0x17cc47a85fb135a 0x29458644f5826a 0x8445c48cf9027e 0x2ca400440a582aa)))) (q (q (q (w 0x36c2478277020a 0x14b439a82948a5b 0x17b41af8589014a 0xf4c2d4859f0936) (w 0x148428f8bf7077a 0x127c2ff84f5143a 0x17ec2f989ad026a 0xb6c00a8234814b)) (q (w 0x8d628083b50be6 0x28745fb83bd0011 0x26b40528c47046a 0x17cc09a849f0bf6) (w 0x248c1fe40a58fa2 0x126c12083d3188e 0x127c3e880a506b2 0x2e5a052c5f3026a))) (q (q (w 0xcc446f86cd14b2 0x1b0441942358606 0x1f8c0048965020a 0x1f843e882350e2a) (w 0x338c3ee8ae30fb6 0x17ec23487390fa2 0x4d42f980a5093e 0x17fc3e285f30fd2)) (q (w 0xda44fe84ac814b 0xc0c19888df0d9a 0x217427b84f2826b 0x26b42bc8b010afe) (w 0x11a42628429084e 0x2942ff85fb0be6 0x2c0418f42358fba 0x17ec05285f3084e))))))) (q (q (q (q (q (q (w 0x1d2a11ac2350fba 0xb1c44b42db8606 0xed6198830301f6 0x14d425682a112a5) (w 0x21244a086d50e86 0x18bc00a8ba510ca 0xa8619883030a8e 0x19cc36784ad0fb5)) (q (w 0x2e243d287e110da 0x4ec02d80f50206 0x1e921dec0cd027e 0x34c02d8b891856) (w 0x1f82279c13b027a 0x13cc07a87db095a 0x219431586d50cf6 0x111c50e85e7106e))) (q (q (w 0x127c00a8469077a 0xd644d6898905d2 0xc0c1ec84b10936 0xd642fd857903f2) (w 0x2941ec84b10936 0x1b721dec5f3046a 0x1f8c1be84bd026a 0x10143ed87e10606)) (q (w 0x2942fd8469077a 0x2962f982351312 0x1f1209ac0611731 0x2c02052c5ff014a) (w 0x58c33b42359122 0x14844e443bd8606 0x126e1c984cc888f 0xb7224fc0a30e59)))) (q (q (q (w 0x18bc3f142dd8522 0x13d61818c4889e7 0x252227bc3030dc9 0xdf4400452d8a8e) (w 0x169647887e28b3f 0xc0c41288670f61 0x45c65184008b53 0x145a247c48f01b6)) (q (w 0xba424e4517841a 0x18ee31b87e2893b 0x228a338c81f0fb9 0x23ac3f44673884e) (w 0xcc41c081348cef 0x30843f087e30ebe 0x54466341358606 0x1b3608388868d1f))) (q (q (w 0x1fa236dc42b0999 0x6cc00444f389e6 0x9be1e9826e8dcb 0x1d3a1fbc3df07ed) (w 0x20b436e472d8606 0x1bc618186f08e6b 0x2944e2826f17d1 0x30bc42a87128e97)) (q (w 0x2f3406a80088e9f 0xc0c1f6478384ee 0x130e18184c287db 0x115225fc303097d) (w 0xc0c22944558606 0x130618184c088a7 0xfc225ec3030979 0xc0c1f943f18606))))) (q (q (q (q (w 0xfbe18183ee87e7 0xda222cc30308b1 0xc0c1b543698606 0xd9e181836686d7) (w 0x26521b6c30306d9 0xc0c4c947858606 0x1e8e18188668f1b 0x213a3d4c303138d)) (q (w 0xc0c31547bd8606 0x1f4618189bc8c57 0x1d423f9c30310c9 0xc0c4d947518606) (w 0xbfe18182fe9003 0x213240fc30314e9 0xc0c1d848278606 0x1b1618186c48763))) (q (q (w 0x29ca41bc303144d 0xc0c4fc483b8606 0x1abe18186ae9093 0xb7a425c30310a5) (w 0xc0c16442df8606 0x21361818a0a8593 0x2ab2427c30310ad 0xc0c42c48518606)) (q (w 0x21561818b9890a7 0x1a4a3a2c3030e89 0xc0c61a46938606 0x21661818b2690af) (w 0x2e9242ec303146d 0xc0c628485f8606 0x14be181852e90cb 0x26c2433c3031299)))) (q (q (q (w 0xc0c44a48798606 0x22561818c62911b 0x22ba44bc303168d 0xc0c22b489b8606) (w 0xc4e181831288af 0x32fa44ec30318bd 0xc0c3a648ab8606 0x218618188608e9b)) (q (w 0x33aa407c303101d 0xc0c25448af8606 0x1eae18187aa8953 0x26fa467c3031241) (w 0xc0c0a248d58606 0x1b7e18186de828b 0x26a3a0c3030e81 0xc0c625409b8606))) (q (q (w 0x896181822491bf 0x308c28a856312e1 0x17c1d4430390fe 0x1ab41b6837500ba) (w 0x1d2a02ec2f70662 0xdd6551805f8cea 0x16c03081f30f49 0x238e36483f08753)) (q (w 0x23ae31389b907dd 0x236a478c6b906d9 0x170c63448db858e 0x211a47cc5e90b06) (w 0x1f843c887c5058e 0x16c3ad49138fd2 0x1ae4379836d09de 0x2e8419884ad0da6)))))) (q (q (q (q (q (w 0xed40cd81a30f4a 0x1f843c887c501f6 0x1404369c7df0fd2 0x17ec2ff88f9143a) (w 0x294423487e51602 0x8d4251475b8fb6 0x1b4a3adca510eb6 0x14043ed85fb0bfe)) (q (w 0x1f942348b010b06 0x11841af89ef0872 0x1f94052875b14a2 0x29c08b435f94a2) (w 0x127c09f813b0102 0x16ac2ff824705b2 0x270c2c085fb09ba 0x288c2f4898d0bda))) (q (q (w 0x13144b98b010b86 0x29443f2835f0722 0x64c0ea815685b3 0x17141c88baf16c6) (w 0x10e428f85e90bde 0x29443f282d90cea 0xd7e05f88ea85b3 0x1fc224fc01b02fd)) (q (w 0x1faa255c3310956 0x1ed2262c7fd16ca 0x13763fe87eb0d7a 0x12922d5c621098d) (w 0x93c2e044a58032 0x2a1a310c9e317de 0x106c35546d3890e 0x93c14a4417882e)))) (q (q (q (w 0x13f4178836a8837 0xcc40d188548eb7 0x180c3c388e08fd7 0xe2c65847878a2a) (w 0x21ae114886a90ab 0x2b2a475c0d5121d 0x23e62f785ed0a3e 0x11b61b8846d0981)) (q (w 0x14921fcc3f90bdd 0x64c5fe45259696 0xa2c5c38c229243 0x24be1be84c29247) (w 0x278a49bc5631649 0x7544d449458b8e 0x1449941d593de 0x25362af887e9267))) (q (q (w 0x18d420687350979 0x25660378b068e6b 0x2d626480b501dd 0x209a4b5c5450c45) (w 0x29dc1b6496f8346 0x3d419886c70d72 0xfcc36186cf0e82 0x25c6295844905ee)) (q (w 0x1ad436789f10e81 0x2e4520805b06da 0xbdc29583310892 0x180c3f0497192e2) (w 0x264e2ff87e49313 0x55a4cac6e30fb5 0x1f1438c810b0ae2 0x294c22c410b802a))))) (q (q (q (q (w 0x37400445718b3a 0x1f6c4b887e08e33 0x1f143028603120a 0x25c44c44999802a) (w 0x25c600a87c5074e 0x1f7a4d7c5af0fd1 0xcc4229497192e2 0x75a4d8c6c30d9e)) (q (w 0x26ce00a87c501a2 0x26e600a81d70f89 0x42c22984750f21 0x1c5c361826d0d9e) (w 0x1b8c19887e91276 0x1f6c2fc89050fbe 0xfc3f284e11332 0xf9409e85ff0c0a))) (q (q (w 0x35c00488d10172 0x26e430187e11366 0x17b24dec0150f8a 0x1f9c3ee810b17ce) (w 0x104c207826b04da 0x26f449d8717080a 0x138430289990fbe 0xf9409e85ff007e)) (q (w 0x543e288d10c06 0x1de44d980d70012 0x1c5a085c9b90196 0x2dfc3e245ff83de) (w 0x22c44e9493b802a 0x5d427f48b196ca 0x24ee4b8893a9333 0x4ea4b8cb850281)))) (q (q (q (w 0x1f1409f8b89021a 0x2e6a4d9c10b002a 0x42c00a87c516a2 0xefc05b80ac9373) (w 0x180c27089b8815b 0x163c00a87c51276 0x5045b882b6816f 0x26cc46b893b016e)) (q (w 0x264c08580150f8a 0x193205bc0150f8a 0xacc0eb410b8b5e 0x543e280b70fb2) (w 0xace1d386f0816f 0x28a215bc3ff0fb1 0x32842ac464d89a6 0xb24639879091af))) (q (q (w 0x1b3c30187c50e7e 0xe9c3ef89d30d86 0x180455387db0a2a 0x10a43ec840505b2) (w 0x13cc33b84610716 0x1d1c5d049b391ea 0x26cc270840507da 0x10a43ec83a70b1e)) (q (w 0x23d433b84f305b2 0x11841c5873f1362 0x1f641d389b30fc2 0x19dc27982d90852) (w 0x1c9c3ed473f91ea 0x11841c584390e7e 0x1c9e47a84f30cee 0x38c3d889cb0ef1)))))))) (q (q (q (q (q (q (q (w 0x1a2c092894707e6 0x1b5c36886550c96 0x3ec16482c711d2 0xe9c39387e90f22) (w 0x23d433b84f305b2 0x133447a40e38fb6 0x163c55041258e4e 0x1c9c33b82d90cab)) (q (w 0x1b4626484f311ea 0x1e9236bc8f50e4e 0x3943bc473f83ca 0xf7c1f080e301de) (w 0x2e426484691602 0x22c430183f30f8a 0x1a2c30087db074e 0xa417b8b650d6e))) (q (q (w 0x1b5c28a85210fbe 0x1c9c33b82d900b6 0x25cc1c8836f0fb2 0xa647a84f3024a) (w 0x1a2c22a869907e5 0x38e35a86b70d9e 0x5fc50a8aeb0281 0x30240fa81570516)) (q (w 0x38c5b2853f0f4a 0x2a844c685ed0b02 0xa41cb836f0c06 0x25cc1ef8b0108d2) (w 0x163c55187df05ee 0x19d43ed83a70e4e 0xb643ec81250722 0x132447a867709e6)))) (q (q (q (w 0x1f7a014c8f50e4e 0x38e17882f715ee 0x3963ec867709e6 0x134c27585010da1) (w 0x1adc39d87e10e4e 0xa427080e506d6 0x14fc33b82d90b1e 0xdbc47a84f3072e)) (q (w 0x9ac4bb417f824a 0x5645a487b102e6 0x16c30281f50f8a 0x1aec5cb836b0fb6) (w 0x13ac37b86f50d1a 0x1e9436b85010b02 0x3941b7827902fe 0x138452587df09a6))) (q (q (w 0x1f8409283910b1e 0x19dc27982d90052 0x30943d8417f91ea 0x119c10f81ad021e) (w 0xca43e287a502ae 0x1664302853f0752 0x24ac3ed836b06ce 0x1bd437783a70d76)) (q (w 0xf7c2e584eb0e46 0x140429085810b5a 0x5fc2f788f90bda 0x39452587df09a6) (w 0xe2c1b787d90e4e 0xe5c3af89730722 0xb642c784e1024a 0x1f8447a867709e6))))) (q (q (q (q (w 0x5740d440298052 0x70c04a823f05f6 0x13ac27689a50066 0x2c5c29885970b3a) (w 0x1c04495873b08b2 0x134c35a86b70d9e 0x2a8c13740958662 0xa45528973150a)) (q (w 0x1c9c47a82d90b1e 0x131a072c4f30cee 0xa455280e506ea 0x19dc16c858f0e4e) (w 0x1f72014c8f509e6 0x1a143d840e58c76 0x4963ef87e10fca 0x17e4014415d8f4a))) (q (q (w 0x158c0e6862282ff 0x24dc12581568353 0x22ec0ae423f8052 0x3920aec2790f8a) (w 0xa2135c5a50872 0x211c636426f8be6 0x222c36342d98ffe 0xbdc38789d30a8a)) (q (w 0xdec3b2437589a6 0x11641e484b70d42 0x8ec62c82a3095a 0x834103866902ae) (w 0x68c2ac87a50e1a 0x24ac5cb8b17033e 0x1bbc35d86d50e02 0xa430484eb0dea)))) (q (q (q (w 0x3942b788f70baa 0x15c21bdc4d30662 0x235a1d4c3ad0446 0x12b21e4c1a7033e) (w 0x1b541efc2a918ea 0x2c5c38487070c96 0xcc430483a90792 0xa6c1e78596896f)) (q (w 0x2c5c1d187030e0a 0x3f431c83c9117e 0xbd417d84b701fe 0x15bc014860906f6) (w 0x1c921e4c4d301ca 0xa6c2268acf079e 0xf7a25bc5310e06 0xea21efc0ff034e))) (q (q (w 0x12dc22943a981fa 0x1ccc35583a308b2 0xbd41ef83a90c82 0x1b5427684eb0026) (w 0x1c0c383864b0e76 0x14841e485310e12 0x16242c185010bc2 0x1f6454e83450ac2)) (q (w 0xa430484d306ea 0x23dc2ea80e5080a 0x17cc3f240138662 0xa43ed8013068b) (w 0xa43ef87e10bee 0xa450780290bea 0xea663c83188027 0x27bc43e8561153a)))))) (q (q (q (q (q (w 0x23dc01480130a2a 0x1fac3ed401381ca 0x189c2fa85f70fc2 0x5fc3e283c98052) (w 0xf7e00981f906de 0x1f7c3f288b10fb5 0xa443f85f30bee 0x12de1b780e511ee)) (q (w 0x1ad43808949141d 0xdbc3ed833106d2 0x151401485f50fc2 0x267c21187d9096e) (w 0x39420283df11ee 0x12de01485f70026 0x21ca279c5f70051 0x14da2b8c6230bc2))) (q (q (w 0xcc40d1836915e6 0x1f142fa87e109a6 0x13cc3ed85f90052 0xd6c3f2887f0fbe) (w 0xf7c25b83990be6 0xdbc07288f70052 0x2e721efc013063a 0x17cc3f283a701c6)) (q (w 0x108c3ec836f080a 0x17dc3ed833111ee 0x4c2fa87e1133e 0x1382071c0e50052) (w 0x38e2fa80e304de 0xf7e01483df0a7e 0x1382071c0e30051 0x81c0ab44238bea)))) (q (q (q (w 0x21fc28e8bcb096f 0x39447b80290a2a 0x82c5e581568b97 0x23dc0148581040e) (w 0x1a1c276463b81ca 0x7c402d815906d2 0x6a60d489430cd3 0x2222334c66903e5)) (q (w 0x66c0de8b1714ae 0x1f6c19881a90cd2 0x5fc3f085f709a6 0x161428085e10bea) (w 0x172c3ef863b0ae2 0x17cc1ad87e50846 0xf7c3d280e30732 0x4c1b78835063a))) (q (q (w 0x4e01488f701ca 0x1aec2768a2f06d1 0x2c5c38187070e76 0x19a2071c33109a6) (w 0xcc426980e30336 0x1f843f287db01c7 0xa42fa85f70be6 0x87c1af41a986de)) (q (w 0x2c2c3d88779104a 0xe9c5ce82f109fe 0xcc4232843b0fb2 0x1f7c28a87db0f8a) (w 0x6a427087e10fca 0x17e42fa85f70be6 0x101401485850a02 0x6a6009838b06de))))) (q (q (q (q (w 0xc645ce82f70fbd 0x1f9427083a70662 0x17dc2f987d90fb6 0xa42fa84650fc2) (w 0x4c1c5836f080a 0xea20d4c1a90b02 0xa42ad84650afa 0xd7e009838b0352)) (q (w 0x9bc3f2870f0fb1 0x17dc3ed835f0fbe 0x15142ad87e108ca 0xe2c20280290352) (w 0x19e40f341a98026 0x5640d1853f06d2 0x1f7c2fc84ff0f8a 0xe9c5ce82f105ee))) (q (q (w 0x17dc3ed83310fb2 0x10842fa87e109c2 0xe5c1b784050052 0x1f9431381a90f4a) (w 0x23cc01441a98026 0x6a4009856f0722 0x1ec20d4c0290be6 0x4a1afc779017e)) (q (w 0xaa21c5c1a9132e 0xc620e1c1c90386 0x72617784650646 0x7241ccc4910995) (w 0xa40d4838b0026 0x1f7c1ba87d88393 0x1f6c0e48931084e 0x17d42fb87e109c2)))) (q (q (q (w 0xe2c0d484050052 0xa457880130fca 0xa42f981a90026 0xdbc53b83688353) (w 0x10cc17784910996 0x4c0d4826b0b4a 0x1b3c22c80f50052 0xfbc36386c30d72)) (q (w 0x9bc3f283a7080a 0x169421487d90662 0x27ea0e4c1a90026 0xc621bac9cd14c6) (w 0xdd43ef835f0d02 0x1f9427081c90172 0x10a43ec840504de 0x6a400985a5087a))) (q (q (w 0x132a0e4c3310a56 0x5fc3e2437593ee 0x7243d281a302ff 0x189c1ba81348717) (w 0x169421982ef0922 0xa400981a904d6 0x7243d2852b0716 0xa2009c0291832)) (q (w 0x4c3f081358bea 0x6a624a84c88027 0x228c24680a50635 0x13cc07280130052) (w 0x39400984c90b4a 0x1ab42698a248393 0xfd404a426b874e 0x4d43f086ad04d6))))))) (q (q (q (q (q (q (w 0xe042d280130fbe 0x1f941d387e30ebe 0x13cc3ed81c90fb2 0x228c28d85908393) (w 0x3942d280130052 0x39400981c90992 0x2ae20e4c0290be6 0x3940e4826b8936)) (q (w 0x17a2072c0290026 0xc6e4f181c997ee 0x271428a85cb1585 0x186c30e8a6f1766) (w 0xfec014831b0b8e 0x224455c43758026 0x4c01488f70717 0x187401443a981ca))) (q (q (w 0xdd21efc0130636 0x36c01485f509c2 0xe9c1d487d907fa 0xe7407280130b1e) (w 0xea61a2802886eb 0x3064014437586ea 0x4c2c8437586ea 0x14fa1fac02911ee)) (q (w 0x1f842e387eb133e 0x17e42fa85e90f8a 0xdbc0fc863b0f4a 0x189c1fa85830b0a) (w 0x23dc07280130052 0xefa1fac4f30fb6 0xedc247442397d2 0xb5c3d287d9024a)))) (q (q (q (w 0x16040ab80e30d5a 0x9e411f824b06de 0xbb42e388f90c46 0x1f143f080950846) (w 0x15bc00985f90bea 0x13cc3ed85d506ea 0x1f7c290851f0a02 0x1f9407283f50a2a)) (q (w 0x38e01488f70be6 0x38c1e985f30845 0xa41fa851f0a2a 0x13cc47b80e50026) (w 0x116417d8cae81c7 0x1cec36a873109d6 0x1c9438187070b7e 0x9bc3f284d30a62))) (q (q (w 0xf1c11d85f90f8a 0x145417781570fbe 0x1824280851f0a42 0x23dc2ea80e50052) (w 0x1c92092c7e10662 0x1f9419884d306aa 0xa447b801311de 0xbbc18083be847f)) (q (w 0x8fc3ef894509f2 0x1f8409288ef09c2 0x15142b185610ab6 0x394009802901c6) (w 0x13cc3ed88f706ea 0x49630d89e281c7 0x1f6c3f087eb02fd 0x1e9429f81f906de))))) (q (q (q (q (w 0x17bc0c98157040e 0x21fc4f185c90a2a 0x4944f7899f0c4e 0xa447b894509e6) (w 0xa42fa80e50026 0xdec50f86ee824b 0xbdc514834d09d6 0x2fdc04a87d90d5a)) (q (w 0x160c2c487c50a02 0xdd400980290bf2 0x1f8426987db0662 0xea409287df026a) (w 0x5fe07284f301c6 0x2fdc04a86ad0fb1 0x2563ef80130a02 0x1e9454d853f0791))) (q (q (w 0x7e431d81570b8e 0x2542c28bcb0bd2 0x4c01485f90f8a 0x5fc1b788f701ca) (w 0x4d43f087db06ea 0x13cc07183a9024a 0x17e40ae85ee812b 0x23dc2ea80130052)) (q (w 0x4c04a8521088e 0x163c09281350ade 0x25607288f70752 0x1f642d689550c99) (w 0x25423483df1002 0x4d43f0833109a6 0x1f7c3ed83750026 0x23dc07183a9024a)))) (q (q (q (w 0x1f6204ac0e509e6 0x1cec27582f70636 0x14c428085ad0e06 0xcc4269823f0e4a) (w 0x2542a2855b0fc2 0x38c1d481250fbe 0xa447b84f30fb6 0x2561ba80e50026)) (q (w 0x27ba071c02f0c71 0xe2c04a412592e6 0x4e014801301ca 0x23bc4ed8ab709c1) (w 0x171c54d40298a42 0x3962b18bf1012b 0x502092c9450249 0x1403988bd014e))) (q (q (w 0x1eba039c0d1000e 0x29e61587cd1136 0xfca09ac3a708a9 0x35c548415d874e) (w 0xa6c396417f800a 0x191c3a8423f8b32 0xc060d78c9484df 0xda218dc6c907e5)) (q (w 0x2d143e8434d8956 0xdd635c875086ab 0x9421bdc6250ea1 0x2c0440943a996e6) (w 0x11bc25f43bf9432 0xf7e19884a88793 0xfd62f2824f052d 0x17ba03fc07f0255)))))) (q (q (q (q (q (w 0x1d42095c5e90836 0x20b44e0441b9282 0x21e221dc5470c5e 0x127c0f8448d86fa) (w 0x220c451448f83e6 0x18444d449f98ba 0x12ae009882c8953 0xcc458b859508b1)) (q (w 0x156e14187bc89e7 0x15c66118afb17dd 0x13da1bdc33106f5 0xb3c0ab457d88de) (w 0x240c3a042cf85a2 0x101c20586aa8b23 0x16961ba86ac8b2b 0x172e318847b09ed))) (q (q (w 0x1fca2f2c97b03ed 0x2cf230dc2f711c6 0xe4433a462580e2 0x13640b284f08723) (w 0x2744214805e82cb 0x18ee52684548c4f 0x84a326cb5111f9 0x1a644481f700d2)) (q (w 0x186c39d840512a1 0x19a617b84d30e5a 0x244220dc41b0a6d 0x209a33bc1510ac6) (w 0x18bc3f94679843e 0x3c4192896c8d03 0x20d42bc432581da 0xa7c25b81f08af3)))) (q (q (q (w 0x134c11f429f844e 0x1a164858808847f 0x17041e083d10bd9 0x1a1e207875687a3) (w 0x1a665808a0d18f9 0x1f620aec2f702b9 0x1ade3f286b5932a 0x33b2137c26f0af5)) (q (w 0x6cc14f46c381ae 0x200c5b087fe853f 0x324c3d3883e8d8f 0xb440278cc48da3) (w 0x1b0c08880cb045e 0x8c42f5852102ae 0x1e1236bc22704d2 0x1cb434585430eb2))) (q (q (w 0x181438d8979016e 0x36c08880cb0172 0x10cc377c2310026 0x1b5e36b84050d86) (w 0x1bd63b3861b0ec1 0x1f6430d890107dd 0x1bde05b872d0d16 0x4c17784430676)) (q (w 0x32c05c86d7080a 0x147c11783d10222 0x15c42f586c301b6 0x8be1188269044e) (w 0x19a41e8c9010b35 0xa6c3ec8bf917f6 0x1bbc05b80130e5a 0x16b406580b9042a))))) (q (q (q (q (w 0x180c11785ed0c0a 0x89c13482310ae2 0x1b42334c6c301b6 0xcf2368c2d1009e) (w 0x19c02580490c0a 0x89c0ab81b10222 0xfcc1d3876c8093 0xcf617b86c716ca)) (q (w 0xcf619e83d11031 0x23b43fa8b610fe1 0x1a2c14d86bb067a 0x2dc302872d0fe6) (w 0x19a426387a506de 0x20fc17686d10092 0x8bc2f685ad1926 0x14840ab80130c06))) (q (q (w 0x8c410a85eb0ae2 0xa7c2b780b9044e 0x44406d826d04d2 0x1fca024c5f90d86) (w 0x1f72117c013016e 0x304c406429f9986 0xf46471822e867b 0x1f72263c0130ded)) (q (w 0xcf4666829f1492 0x1c5460185f90a02 0x1c5c26380b7105a 0xc05c801309c2) (w 0x1b0c02480cb01b6 0x126118826904da 0x1f94009893b0c35 0xe9c363429f8fbe)))) (q (q (q (w 0x1b24457433d8b36 0x15c62fc85ea898f 0x1242b885e10049 0x96118822704d2) (w 0x942f68405053d 0x1c5c11880b904d2 0x1b0c06d84e10006 0x36c3ec823104da)) (q (w 0x2032012c6050c06 0x20a024cae316d6 0x1f82041c0030096 0x4c2ba87e90a8e) (w 0x308c21b8294844f 0x55454d85c3140a 0x31540ea423182a2 0x9b61c0836a84d3))) (q (q (w 0x110a14fc28b1959 0x26a41ed891512e6 0x80a1edcc2317de 0x15d2101c64f0cfa) (w 0xfc221bc30b061e 0x170e2078571817e 0x1f6a334c02504e9 0x1f7c3ec87e50dda)) (q (w 0x8fc3f2467d8fc2 0x8fe00987e10fbe 0x9c2361c40d097d 0x14842c542718cd2) (w 0x19a6144898e8b17 0x132a098c0050261 0x6b44ac46c7892a 0x1b461708862835b))))))))) (q (q (q (q (q (q (q (q (w 0x24ba1e4c6310791 0x18d40a246d78c6e 0xed623a83b4828b 0x1e1a085c62d0215) (w 0x544041462d8bf2 0x18d605b86de8107 0x1faa36fc00512c5 0x4c11246ef802a)) (q (w 0x18be317874c844b 0x8fa37bc63111a9 0x4c2d4423f816e 0x5162ea81448b53) (w 0x18d2319c6331155 0xb841de46358026 0xc0e0aa830285c3 0x24ca1dec63711bd))) (q (q (w 0x2dc2d440d581aa 0x26a41188b7a8b53 0x3245c6423190fe 0x29fc182885a8c6f) (w 0x16862d083fa8e07 0x1312382c2c51669 0xc9c27f434d869a 0x330c2e58792898b)) (q (w 0xdd443a47079096 0x212c60887848e13 0x24ac19e89008e1f 0x11bc3be433d86aa) (w 0x130c260840f1986 0x7c1ff43e587ca 0x1a3a391c30509fe 0x2c8a347c17b031a)))) (q (q (q (w 0x275a392cb11032e 0x1fdc4034727831a 0x1cce0bb8b0c8e63 0x12da01dc03b0fb5) (w 0xbdc1f644b78416 0xf6441a8af487db 0x128625087dc8e9b 0x162a1fbc3d907ed)) (q (w 0xd24357458b8416 0x6dc034434986ce 0x4c30d87de80d3 0x130c1bb8c388eb3) (w 0x30449444bf897e 0x1a623b0c2810186 0x1e8a1c9cc730726 0x261c4af46998172))) (q (q (w 0x26b23b3c4950352 0x2a8a30fc5830c3e 0x1d3a3b6c5150e9a 0x140c670474f843e) (w 0x1840ff84568f0f 0x9be009826e88af 0x29426684870fa5 0x1d423c9c4c9090e)) (q (w 0xcc41b447a791e2 0x3cc12680ee8fa7 0x3ce21e8bee81df 0x93600982db0b21) (w 0xcc43a889410a61 0xb6e00987db0fc2 0x1f8c3af8c210b45 0x1b8c47382c88b23))))) (q (q (q (q (w 0x145e242c9874e 0x1e1460f884a8b47 0x1fc62c78aa48fd7 0x1fd60d0806305c1) (w 0x14c23fbc0c117e5 0x13b21a3c347069e 0x26a20c1c18b0306 0x1f721a7c87f06b6)) (q (w 0x1eea1adc77915de 0x1034425453197b6 0x1b460d186d08f77 0x19fa3ffcb010995) (w 0x310c6198b6f018a 0x23444bc467f9836 0x4ea400c7c51192 0x2e843d3480381b6))) (q (q (w 0x55a3d3c0b70026 0xcc43d3480d8512 0x1a8a3d3c7db0fc2 0xe8c58b803305f6) (w 0xdb41a3830b075a 0x1f4c3aa84d3095a 0x1d444a086b90662 0x279a1d1c7f30daa)) (q (w 0x6365ad887f031a 0x310446783e904c5 0x1bcc27684d90dd6 0xeb6315868d0ea2) (w 0x2182165c2cb0275 0x1d7c276c0b70026 0x206658581f48d47 0x17ce2fe85f30075)))) (q (q (q (w 0x5261bf81491095 0x209e0848bc10e3d 0x20fe3f18c2112c9 0xfba19ec33d0fa1) (w 0x1460643ef8d92 0x184e1448612908f 0x218627d81990a51 0x218e1c080610fa5)) (q (w 0xbbc18b85a114d5 0x23bc1778ac913fe 0xd3c54e8a0513c6 0x2b742f745a18a2a) (w 0x2f6454845218a42 0x131438b80050042 0x25c45494327864e 0x266438b801d0042))) (q (q (w 0x262c09544c582ea 0x7b43ad44f989f2 0x1acc5b341ed80b6 0x15f6318857c8d67) (w 0xe4654283911809 0x1d9c62d80530ad1 0x12542658a0d13ee 0x11cc1cf87548ad3)) (q (w 0x5dc5f24473816e 0x286433a88128c63 0x121463886748eb7 0xddc355448594a2) (w 0x105c3c2884b08d6 0x11ae3f9888f08da 0x11b617b840d07e1 0x98a3b3c1e916f9)))))) (q (q (q (q (q (w 0x104c2b848138506 0x9ce14882728ae3 0x30f2225c44b06cd 0x2ce2439c1d50a2a) (w 0x145462748758196 0x21f6468880290f3 0x23f20f6c50103d9 0x220e45980d11712)) (q (w 0x22cc44181b71411 0x222e1ba826c9107 0x1d7c18b85870fc6 0x16c03682f1060e) (w 0x230c29d81f511f6 0xa744ee87270332 0x116c5988b59048e 0x2dc00985d51526))) (q (q (w 0x384301888302ea 0x1ae40f6857a8333 0xe0427a87510e2a 0x1f8c0f6c75f03f2) (w 0x7c425b829d840a 0xa3c0ab81af12b6 0x4c003822915fa 0x220c3e28175016e)) (q (w 0xc5e0cc87e70c06 0xa2c49180691849 0xc5c11c815302aa 0x220c0ba81990fce) (w 0x8140f640698c06 0x32cc0ab87e311fa 0x2dc0098229096e 0x180c49088830f8a)))) (q (q (q (w 0x32c54841998f4a 0x1a43bc81750332 0x178a0ccc7a50c06 0x1ac40f88247051a) (w 0x5d403487790332 0x2e22034c7a51106 0x66644181570452 0x23f40cc82070539)) (q (w 0x24843e280b70026 0x2a420ccc6030bf6 0x6dc65982290e32 0x180c0ba89210332) (w 0x27720ccc5fb1106 0x91c0d781570a82 0x1a40cc86b103e2 0x1e940ba88830bf6))) (q (q (w 0x66639e87da80d3 0x1d4435c8ac106d5 0x5d405b801310c2 0x138402d899905e2) (w 0x6be3d286b100d2 0x1c5c1b6882b1705 0xbc403487e102ea 0x1d4435c87a51332)) (q (w 0x2dc00981af0bce 0x13845a8805b1102 0x243d286b100d2 0x7ac01f8b51182a) (w 0x1e9403484e102ea 0x7ae4378716835f 0x6bc58680030086 0x1e9403484e102ea))))) (q (q (q (q (w 0x6643f441af856a 0x1de42fc86050826 0xa2c14487d90fce 0x9e40d98b750f06) (w 0x2406389608333 0xfc0f540c7837a 0x844ee8199018e 0xbc40d788b3120e)) (q (w 0x1f9403484e11332 0x1c5a01fc7a502ea 0xa2c65988890f06 0x2664459802102ea) (w 0x13840d7890713ba 0xfa0f5c7a500d2 0x6640f580c70086 0x22cc483802113ba))) (q (q (w 0xbc43f28175035e 0x1e9403484e11332 0xfc03788fc807f 0x13843268a070f4a) (w 0x31e3d2803f00d2 0x1f8c3af86b304d9 0x91c0ab84b7040a 0x7e40638b391166)) (q (w 0x23f40f8872500b6 0x266428082f1007e 0x5d400984e11102 0xfc201fc0690f4a) (w 0x177401f40c790d2 0x6be3d281750333 0xbc405b80131115 0x1f8c109819711f6)))) (q (q (q (w 0x7d447e81cb0ebe 0x65e3d28175035e 0x13442fe8b830835 0xc021886f0e2e) (w 0x66c3f080b70026 0x5d40d788fd00d2 0x22cc50487a5007e 0x65c10581570456)) (q (w 0x6bc47e81f50396 0x65e01f87a502ea 0x16c5868a091301 0x7ae0c9880c835f) (w 0x1b2420d836507e1 0x104c38b87f309a2 0x4c05c80cb0ef2 0xc0cd87e1016e))) (q (q (w 0x23f40ba803f035e 0x1a43d2819700b6 0x1c9c29341ed8fb2 0x7d447e803f1166) (w 0x84a114c7a502ea 0x169a123c157053e 0x1f9c1238bab0326 0x6bc001822903da)) (q (w 0x23f40e5803f00d2 0x5d40cb805b03ea 0x36c39340698f4a 0x6be0ba805b03ea) (w 0x7b611580db1165 0x72c03481af02ae 0x65c02d88fd03ea 0x1a601f87a502ea))))))) (q (q (q (q (q (q (w 0x8240ab81ed007d 0x65e03487a5040a 0x1fcc46786c9018d 0x1f9c0cb87d90826) (w 0x9e40f5828b0ef2 0x8ac45989070172 0x4c102820902ae 0x1a401f87a5016e)) (q (w 0x5d40cc81f4807f 0xf4201fc7a5007e 0x33ec3ed40698826 0x14fc62387910d8a) (w 0xc0d181e700b6 0x4c05b882d0e86 0x1f72063c7e902b2 0x1d544cd84690992))) (q (q (w 0x24143ed87e90662 0x2dc00986050bf2 0x291c35b4197880a 0xc46881970c0a) (w 0x8bc36487e10fb2 0x66607d8790832f 0x14fc3ed824d188e 0x56406381e70bee)) (q (w 0x13843f280030e2e 0x19ec11786d50fb2 0x2dc009862b0c96 0x65c3e287e10346) (w 0xe942ce40c7807e 0x1c3431c86a10436 0x15cc2ac87110e16 0xc400781c70312)))) (q (q (q (w 0x277c0f38897061e 0x1d44379862b0cf6 0x106c1a587d11256 0x2dc429400f89a6) (w 0x6be2fe87e4832f 0x10ea0e5c2c70e89 0xdd45cb41eb8b5e 0x86e00984a883db)) (q (w 0xe6a114c8310ce9 0x8ae1ac85570da6 0x1d1444e844d06a9 0xd9a123c5af043e) (w 0xfcc20584bb0666 0x1b2435d82f70c36 0xf9c22a42898fe6 0xbe41b5428d896a))) (q (q (w 0x12d4229899d00ca 0xa7620584bb080e 0xa741f9808f0519 0xa22047c2f707da) (w 0x12ec1f38b6500ca 0x1aec36486d5011e 0x112c25e408f8fe6 0xcc40b283328513)) (q (w 0x22fc332836306da 0xa241bb83710972 0x1d4436a888f0de6 0xe7c1d380b7045e) (w 0x17ec3f2416585ee 0xbdc1bf88b48513 0x1df42098804851b 0xa761f883f3074e))))) (q (q (q (q (w 0xa7e3bf80bf0a85 0xbe61c586731509 0x28641c588a30869 0xc5e1d387d8861f) (w 0xff21a5c3230c3d 0xdbc3e943598812 0xd962c7860686c7 0xa921cfc4e1151d)) (q (w 0x327427d43a5924e 0x10a437187d887a3 0xcd429b4409880a 0x4c30d4335834e) (w 0x10ee1c08456886b 0x1f8a225c5a30fc9 0x7ae3f487e103d6 0x1f121a6c05b0699))) (q (q (w 0x4c3f94455863e 0xda651a836888af 0xe7a254c0130d31 0xee43f2439f8bea) (w 0x8e62c782388773 0x1f9225bc5c50fc9 0x163c2e644bb89b6 0x149e2c785ce89b7)) (q (w 0x138229bc58f0ba1 0x4c26144e18b1e 0x14ee00985de8987 0x176a2a0c0130bb1) (w 0x163c1e045438026 0x155e00985748783 0x15da2acc0130c31 0x4c30a45758026)))) (q (q (q (w 0x130600984c08aef 0x185a25ec0130979 0x4c2bd45878026 0x168e2c7893e8af7) (w 0x1e122d3c58f12f9 0x4c3d145c58026 0x173e00987a88b9b 0x1f922e8c58f14cd)) (q (w 0x4c3de45d99446 0x1776009862a8bb7 0x1f422efc0130e59 0x4c3a845e38026) (w 0x17ee00987548bcf 0x2a8a2fec0130d89 0x163c54446078b1e 0x185e2c78a928c2b))) (q (q (w 0x2a1a30cc58f1489 0x2b643f2461b8b1e 0x193600987528c57 0x2d0227ac01309e9) (w 0x163c54846998b1e 0x1ac6009884a8d43 0x2d3a359c58f1569 0x163c22e46b78b1e)) (q (w 0xb7e00982de88bb 0x2142362c013109d 0x4c5b346d38026 0x1c3642087e48e17) (w 0x24e227bc01309ed 0x4c34947118026 0x14be009852e8d27 0x225238cc01310cd)))))) (q (q (q (q (q (w 0x4c0a647258026 0x1c9e0098896829b 0x1552396c0131135 0x4c18945558026) (w 0xbce00982f28627 0x12ba253c013094d 0x4c44e44af8026 0x1162c780448e7b)) (q (w 0x1f923a8c58f101d 0x4c3d54753984e 0x1e1600988ce8eab 0x2ff2370c0130dc1) (w 0x163c31a47a38b1e 0x26e009809a8c6b 0x205a252c58f0949 0x163c1e147a98b1e))) (q (q (w 0x29605287e48787 0x1bc2170c01305c1 0x1ce43f246f18026 0x18862c786208e73) (w 0xc0a0bfc58f02fd 0x4c15943038b1e 0x29e00980a68567 0x108a2d5c58f0b55)) (q (w 0x163c05644238b1e 0x17062c785c0815b 0x106a33cc0130cf1 0x4c1bd441b8026) (w 0x169600985a486f7 0x1bd2361c0130d85 0x4c1f246f58026 0x8c611887e487cb)))) (q (q (q (w 0x17aa33ec58f0cf9 0x163c11f45eb8b1e 0x9a613487e4847f 0x1c1a21bc013086d) (w 0x163c57247078026 0x1c3e009870e8f57 0x1c221aac01306a9 0x4c38247098026)) (q (w 0x1ef600987ea8e0b 0x1e1a126c58f0499 0x4c4b747878026 0x156e009855a8fa3) (w 0x1fd225fc013097d 0x163c3b647eb8026 0xe8e00983a28edb 0xcf22f9c5f30fc9))) (q (q (w 0x11aa19ec58f0026 0x163c423446b8026 0x13162c784c48fe7 0x1f923facc550fc9) (w 0x4c0a445a18b42 0xc9e2c783268293 0xeb2239c01308e5 0x4c3dd43ad8026)) (q (w 0x31e2c780c68f77 0x7b2007c013001d 0x8a43f241ed8026 0x8ae2c7822a8453) (w 0xdd2123c013048d 0x4c04743758026 0x5960098164811f 0xa7a009c0130519))))) (q (q (q (q (w 0x163c1cf428d8b1e 0xe7e419873e853f 0x99c051809d01e1 0x33c2188358813b) (w 0x28e14888b905ba 0x276576809d0471 0x1f6a067c8930bbd 0x12b211cc7df06ae)) (q (w 0x2dc3a842678966 0x11d463d845685bb 0x16bc2a14357816e 0x163e59f800886b3) (w 0x11d4163852f0551 0x2edc3c842a981f6 0x1d0c36a88990552 0x2e9c25584570bc6))) (q (q (w 0x14be3ed8bd10f8a 0x13e239fc7e10fd2 0x87c27085a90a2a 0x3343e281af0172) (w 0x310c10944f997a2 0x55439f88a909f2 0x55a39fc00302a6 0x13e2102c209040a)) (q (w 0x2e9c42b87e30416 0x14bc0fc87e117a2 0x1fa439f82050ebe 0x151c1bd42058fc2) (w 0x6bc2d087db0fc6 0x994131821f104a 0x66c0ac85df1126 0x33410281f303ea)))) (q (q (q (w 0x1f143f48ba70172 0x7ce03787e117a2 0x4143ed83570f21 0x7cc46980f50226) (w 0x1cca0f9c7e10fd2 0x13da102c0091712 0x2f0c3c8420986fe 0x1b5425587430552)) (q (w 0x1f142f1889908ae 0x23743ed44f997a2 0x1f840f9820509f2 0x7ce5e887e9174e) (w 0x223c4d083c90fb9 0x1d3c20286970fce 0x1e4410f83fd0e26 0x4ec08182890152))) (q (q (w 0x1f143f486010fb6 0x24945c8892517a2 0x1e44163873c840b 0x1f1446980f5020a) (w 0x18043ed44f997a2 0x3d446d87908a5f 0x13e405c86c1176e 0x2f443e287e9043e)) (q (w 0xa24102845b02b2 0x6dc2f241f383e6 0x234a037c00300de 0x33c5a44205820a) (w 0x2f244698008819f 0x168602186c089f3 0x3112193c175064d 0x14ca34bc5e709a6)))))))) (q (q (q (q (q (q (q (w 0x179c4a0837b1402 0x6f42d081b88d83 0x1fec20688048b43 0x151405b86c08e67) (w 0x61c5d346c18336 0x14cc26987de830f 0xf040c385e71282 0x1c021846705da)) (q (w 0x6f40dc89a30ad6 0x151436086050bee 0x11c0e7853d0336 0x11e21189c48087) (w 0x10e29e80430fc1 0x61e0ba8783064d 0x6e65ad81e910f1 0x14ea0f4c76709f5))) (q (q (w 0x7bc3f3871706a6 0x95404f80990282 0x22b415a8299104a 0x2e0204fc2b90562) (w 0x20f404f8bd10bfe 0x6e417684db0bbe 0x2428082b5030e 0x1464596857f115a)) (q (w 0x10c27081bb03d2 0x6f42fc856b0ace 0x75c0e7853d11b2 0x6f40dd82b5030e) (w 0x73c29e804311b2 0x1f841da87908087 0x264c0e785a0813f 0x1e7a021c53d0086)))) (q (q (q (w 0x1eba0c3c81118ae 0x6ee3e787cd196a 0x73e3d8821f047d 0x1ec20ebc6ff19c5) (w 0x7a63ef87e1196a 0x1102158c21f0fa1 0x3ec15942b58922 0xc9e23d81ca8573)) (q (w 0x221a9c4ab0db9 0x1c43d243b5999e 0xbbc1ae82508783 0x2d5c03f805886bb) (w 0xd74176842107ba 0x261c265813d0276 0x177a02cc1090912 0x188a03fc6e30d16))) (q (q (w 0xf8c29343dd95f2 0xbb41f0832487c7 0x110624480a487c3 0x14663e58bbd09ed) (w 0x1e9229dc36f0e69 0x86e0fc82070436 0x176a1cac3951589 0x173410f87d50f8e)) (q (w 0x3d415987da8a7b 0x1284311812908d2 0x29c410781d103a6 0x1622094c7d90ac6) (w 0x2fc4250838f041e 0x158c0aa852705de 0x15ae10f83548acf 0x176c29e87c707ce))))) (q (q (q (q (w 0xe2c05b87d90fce 0x1e1420687dc8a7b 0x2dc3ec85850a02 0x12843f38563041e) (w 0x16b41c5856317e2 0x23fc2fd457f8a7a 0x1cb44a788150ffa 0x49c09e805b15aa)) (q (w 0x12843d2862308d2 0x7e4107820703a2 0x16b42bf8a710252 0x158c0a8838b0a7a) (w 0x2dc2fb82570fb2 0xc7430f8622824f 0x158c5f882d70646 0xbba094c1550b46))) (q (q (w 0x20d41ec82b50696 0x16142808784856b 0x1f9c15a862303a2 0x55409384050b46) (w 0x17e42fa80b70ac6 0xf5c52f4127868a 0x267c066884301e2 0x1284592838f06b6)) (q (w 0x55414b82d70ac6 0x3c612b82f902a2 0x174214bc2f9024d 0xad624b8a6114de) (w 0xad431183e30265 0x74c25085f50252 0x158c1a28155041e 0x240408082856b)))) (q (q (q (w 0x5440aa8a5f01a6 0x11439182410103 0x55431185a307aa 0x1c8c04083fc808b) (w 0x125c2bc83d30942 0x19dc2708567008a 0xad45af85f514e2 0xa5c022c563068a)) (q (w 0x2062fb812701e2 0xb22022c2f90089 0x20040a583450966 0x12840708075194e) (w 0x1d8432d8cdb0fb6 0xa0413e840d0cc2 0x704004802d0fce 0x17dc02287d912ae))) (q (q (w 0xb7a041c0810fba 0x1f843c884b30662 0x6fc0ed80530fb6 0x83c33f85f50f4a) (w 0x1f1400385f70ac6 0x14e0408957118e 0x40c02b83250259 0x9e402984a1015e)) (q (w 0x14e04087dd12ae 0x188c2d686950689 0xdfc39a40578ac6 0x32bc166805708d2) (w 0x1f14330814f0d36 0x51c2fc828104fa 0x18243af87e70fb6 0x1143ec80b70382)))))) (q (q (q (q (q (w 0x20400587dd0bee 0x255c0298083180e 0x25a40ed40538102 0x158c10780670096) (w 0x29844a787588097 0x414027812f081a 0x5ec02584a10fce 0x3240628009035a)) (q (w 0x158c0a880530172 0x1143ec8957016e 0x95c04087dd0bee 0x1160408957061e) (w 0x1f7459284b30a75 0x17dc2b1830f0fce 0x2044ab80b705ae 0x11602280f10fb2))) (q (q (w 0x1f7c62b808f02c9 0x13e05b87db0f22 0x1cf42fa871905b1 0x192c3e28345043e) (w 0x128461987a50bba 0xb5c15e80b70bee 0x2bc2029c2d3039a 0x14c02bca5111ca)) (q (w 0x301c0044053808a 0x1d2a041c8c70103 0x1f7402787d91086 0x254311404f893a) (w 0x6fc0ed8055009e 0x12c3d280830f8a 0x1b3c2f386b90cfe 0x21fc1ad80b70bc6)))) (q (q (q (w 0x14c250820f0bea 0x12e2b185f7008a 0x158c072851f0729 0x20e5b787a4809f) (w 0x3d408287d10012 0x1f62047cb1b025e 0x17d42c6833d0c36 0x16b428f834510fe)) (q (w 0xd5430a8316812b 0x16b404a821b0fbe 0x298421f851f0bd2 0x1de43af87db0932) (w 0x17e43e2821f16a6 0x17dc05b804b009e 0x2560228563068a 0x73c04781d310fd))) (q (q (w 0x188c2fa85ad0fc2 0x1f143bc821f012a 0x158c1a2825716a6 0x14c025804f0bf2) (w 0x11402b87dd008a 0x25cc1ee8bb2808b 0x158c24a86230b8e 0x1b44404404b85ae)) (q (w 0x1ac433d87cb1016 0x81c3d2829f0bba 0xf7438e836f03f2 0x54412b84050bc2) (w 0x188c2e380b7008a 0x13e2b183450bf2 0x1f32029c61b008d 0x87c3e787c90b4a))))) (q (q (q (q (w 0xdbc02987d9067a 0x21fc10389e680a7 0x2d0c0dd405782a2 0x14043ec87a509ba) (w 0x1cec14d8047040e 0x177c5b185890b06 0x1384027805700a6 0x188c2fa85ad0b8e)) (q (w 0xd1405b82570bf2 0x12c2fb82d70ac6 0x158c5b18a60808f 0x17443ec404f808e) (w 0x20240f686ad05e2 0x13dc35c87fb1016 0x11a41a285f50bce 0x18744f14053892e))) (q (q (w 0x17dc027836f00a6 0x11c02580b7008a 0x1714345828c809f 0x2a7421f87d90bbe) (w 0x11a424c804f080a 0xd1405b804b008e 0x4a2023c0450bee 0x29a2025c0470bea)) (q (w 0x17d42708a6114de 0x297c4ab404f8ac6 0x2e410f80b70b9a 0x1f12029c3fd0f8a) (w 0x2dc2fc83a70ad6 0xb5c02786230b5a 0x23e2fb87db0ac6 0x17e404780530fb1)))) (q (q (q (w 0x55429383d50096 0xb5c0278623008e 0xe9c1aa404b8ac6 0x1f1436887de809f) (w 0x7e42ee867b0fc2 0x12c59586770f4a 0x11c2fc85f5016e 0x61c4024047868a)) (q (w 0x1f1407d82b08097 0x81c3d287db0f22 0xbc40f687da80a7 0x4ea047c15909fe) (w 0x33a04ac0b70952 0x66c10381f102b2 0x3d415882ab0f4a 0x17d43f080b7012a))) (q (q (w 0x178a04ac345043e 0x209405b80951132 0xbe43ec409584ae 0x140428c808f0e22) (w 0x19dc2c4858506de 0x138405b856300a6 0x11c1a285f50fc2 0x1ddc3ea85f7008a)) (q (w 0x1f72029c5f9012a 0x1f6c3c8830f0e4a 0x14c02380450bee 0x2f8c2ee4045941e) (w 0x7e410387a50562 0xdbc0224053816e 0x158c50780530b12 0x1162fa87e1068a))))))) (q (q (w 0x2dc2f389410471 0x17dc0a8848f0336 0xd14270804500ae 0x158c5dc82570bea) (w 0x327c39d8cb480a7 0x14c3d282b10bbe 0x11c2fb85850a02 0x13840228057016e)) (q (w 0x95c2b185f5068a 0x58c39340539772 0x1e9415881a3193e 0x17dc02981f9040e) (w 0x11402b80b7008e 0x158c2fa834509c2 0x17e43e28bb904ae 0x8b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(7,20605366681673887102344423472401563686),(9,31133418919791599013773329),(10,516155),(18,1121499123834839191),(20,9335174030110903435433),(29,138553095626845),(31,15503646766),(33,1941675),(34,139104395567159),(36,131956428898385),(37,856729468851422472749632340027),(39,4280162589091381624882),(43,75264524664630714949877933),(44,8302021240796919079064),(46,826976288808747869547623153681),(47,8486515705333084250312),(52,544983388365463574),(55,1058472368484507787),(57,1035928531287302288),(63,4243161012903638188054),(64,84122438606986),(65,10268762158),(77,9150666050926625734753),(78,5132066189152294008878099034480755),(79,8633778856763524079658),(81,1121514517198987417),(82,121510666362994),(83,747786514375157185341655736334),(85,116010826260627),(86,296761785104262134830914751935056557793395),(89,4462655056206179551408873255616652),(90,68010047157495888950247560),(91,63),(99,8634116675670018973811),(106,1035946124077547667),(111,7896026203352466604166),(113,1751915099662180358),(119,972877035583225992),(121,9187564043226247004313),(133,113643639274792352479641625),(146,76473745654671270729228504),(149,9187523502580377649304),(152,1035948325248360595),(154,12765664863547799822362),(155,84672462856327),(162,1035928528602734689),(164,436897546527514641),(166,111234457600773039487164461),(167,222104838832168),(174,12618090917005437362198),(191,837770147146031219),(193,1612345298024603689),(198,75264524664630714949877934),(200,128104850071694),(203,544999334170386520),(204,85768014356507),(212,139103322177693),(214,132502896615563),(215,1794162),(218,1058448728514674830),(220,623997044324487282064853688491),(225,1414190210337841178),(228,9187577553474769576146),(229,37783396492987538264776733),(231,8634112154473709068347),(234,1121528813870252205),(235,118208037273745),(239,3288653839),(244,108207494967663784778072111),(245,76171182126785859567468604),(246,481935193276989502),(249,76170849999857679006621728),(257,4132304886632685076520),(258,96217804750987),(260,436899745550827537),(274,1117019163707097185),(275,13577938674006771957840),(276,8302030249097900466290),(277,616566683415326501548720259187),(279,428),(280,5111783787106199814651092227203186),(281,8486470633048497086598),(282,1085491220087242909),(283,56826413423925238221193362),(284,13356478657134496407594),(287,1053968764427460658),(288,123159598211216),(291,309521584070549409865490980919),(292,1121523862846480534),(294,8634058074442594500634),(296,8117522241875204046988),(300,37783396502006285545832488),(304,11437499272096421175318),(307,104580126879701933228777498),(308,9187564043226246914162),(309,139103322177681),(310,1504264402646474766),(311,508963937866727472),(312,1121499123901980838),(313,1121496924475826326),(323,4427475311459307946008),(324,1925234),(332,136351858475160),(333,3449203),(334,846825948315481241548315213846),(336,4612194984015327617083),(338,1414163272303001642),(339,1414163272303001626),(340,940939013525403961419945697309),(341,1414162721943142426),(344,4243233054552609906714),(345,4243165518152533000218),(347,972892981521727574),(348,34760011924705550338056221),(357,86321730240646),(359,103916399558813),(365,1053962166820683838),(366,623996741465770981068261556284),(367,3394610777814538248221),(368,463901001343385614),(371,220457719136328),(377,436896997509955606),(380,139104395993303),(383,100957333674372041076719688),(384,1058442131310518414),(385,75264524642086874934255731),(391,139104395993241),(393,32989308600346),(396,1044962122311344342),(397,1932092074401251350),(399,9298240005717674393659),(400,34759827421229969580310534),(403,37783396492990287043846173),(409,3357699280217485934598),(410,1630361895557357579),(411,8276050094276458852959615952977930),(412,128658296430691),(413,8302021236950171861131),(415,138548934877277),(416,16106922065),(417,747680009636225049),(418,2072690),(419,1630361895557537869),(420,826975986208353579167042306118),(422,100953940049995807583232080),(423,1121528813870227632),(425,2891838),(426,522480784197009458),(427,563008783400542234),(428,13872514559911175979064),(429,123155772538913),(430,66498742439654141279289496),(431,100065759387671),(433,1504317181688242190),(434,1135035763589070963),(435,183623811153990),(436,826971452515142071625730637838),(437,183623811121166),(438,183623408467982),(442,2744382),(445,486447589735514154),(456,1085491219953017036),(457,136904298438801),(460,139103322112205),(463,91280319496422626523660302),(465,34760565381073707878301710),(466,6368825186185023938097789209231366),(468,594277717488507509180875276428),(470,164715609238867092015760521618361269190694),(471,34457559077345613054541842),(472,846853145309220565352855535686),(474,120406322323590),(476,120410953375858),(478,508960090112901152),(479,132506251927705),(480,9597673518),(481,69521278376613707965841523),(482,1013431426757615773),(484,12987070831177367224352),(488,8560329705972183736494),(493,75264524642103368145567896),(495,12322906979730530115598),(496,995412627986522262),(498,871585958027008451779867836448),(502,1540287703315832914),(503,1932092624492707862),(504,1540279456911376406),(505,1540278906820018198),(506,1103501218134016168),(507,9187559539076595622088),(508,9187523502031762817175),(516,103372345069028722682322966),(520,136904298659993),(523,1837521980254421017),(525,481939041164967978),(529,69521278381151396816289907),(538,463919145969762326),(539,1657386792527667271),(541,4169428079252425007121),(543,136903761952921),(544,1013431426622922866),(546,9150598488137800417432),(547,1121528812863414441),(549,1035946121862733938),(553,1558296054712647754),(554,9298240005717674639516),(555,3506238),(556,1558295504352788506),(557,129204361674891),(558,121510196109427),(559,102261762416683),(560,136904298930380),(561,8080642278821190549639),(562,123709622509772),(565,15052980063342789132313),(566,12618117938603604238358),(569,563008783401017429),(576,37480131907821365445066780),(578,136905372737755),(582,4612194984015662923824),(583,8486322025807343861928),(589,123709555286161),(591,139103321661585),(592,123155772473377),(593,1135028616763613340),(594,981902925864427635),(595,871585959133831136440144814112),(597,3383358),(598,1558304301117038618),(599,4243233078744013266991),(601,119857237205085),(603,136905640812658),(605,129208120270962),(606,1585320401323098192),(607,15054128499941815549984),(608,1585320401323032608),(609,1585320401054597152),(610,8523413693229625106547),(611,129665780637790831972638742),(621,1135043461982617715),(623,10067525766),(624,15705333875),(630,62129386676241),(633,896373164769245056595105497114),(634,3383355),(635,436899746759032864),(636,968370137488081042),(646,1013428126947156118),(647,648596970684858415),(648,132506252443793),(651,1085494517279613073),(654,1121523315976298665),(656,1121528812863619241),(657,846818694760842776950768074774),(658,8855486620552029077654),(660,9150666051479267508390),(662,109412398870107955571154991),(663,1925210),(664,8634112154473641828406),(667,1135041810500321395),(671,9664061455),(672,1693419988130267224),(673,1693419988130267192),(680,13577366650333038387277),(681,123617277286611945135743031),(682,7707625169460437423097580949741640),(683,1657386792527921232),(684,1711436585126035516),(685,4464634531777159290905),(686,76171514199765411257778348),(690,9187564032779745624237),(692,76473413581746696365514897),(696,12618117929805699014681),(698,1657386792527921200),(699,1711436585663037500),(701,1657386792259289136),(702,4612122917624391122976),(707,1711436585662906428),(709,1121528812326477993),(711,118210050474118),(712,13577884581334025592879),(714,1837521980254511180),(719,1080983763846643793),(722,3948067152569081397310),(723,9298280537014675341427),(724,1116992773346967574),(725,75263934278735716830085235),(734,36272091640008665385730100),(736,1135041810433212531),(737,12618009843414642122777),(738,436899747295903776),(741,4612122911575868964893),(742,279253966913945622),(743,4464503913093844582425),(745,85221950218374),(748,9187564043226247241842),(749,544999332492329016),(750,3539006),(751,3440702),(753,3407934),(754,8486322025257252274310),(755,3473470),(757,9298280537012527595635),(760,1121523865061097589),(761,7651205213),(765,481935743771099198),(766,940939013525403965817992208413),(771,76171514199764863985320051),(777,6752323568832181616776),(779,1040433780785995891),(780,1135044009322422387),(781,981902930294153331),(784,76171514199764863649734771),(786,14429839495),(787,9187514500331140153544),(788,15704219723),(789,972895729294139506),(790,1121528813870080169),(791,4612208498113751253054),(792,127005338452103),(793,4464621029226359275576),(794,1053968764359983142),(795,96217603448967),(796,213856219643910),(797,104580053358461655569883162),(798,213308745809960),(799,222652312666118),(800,224851335921670),(801,224853617901608),(802,1896072624640409638),(803,3481969),(804,2810167),(805,3547451),(806,4243215057748501389374),(807,216057524879400),(809,3186971),(810,9298280537015010918515),(815,3318049),(816,218256548134952),(817,220455571390504),(818,3187043),(819,3187015),(820,100617461899411),(821,9150404784419448447030),(822,3350823),(823,11745280135),(824,123155504037921),(825,1139534415615697111),(826,123709890977992),(828,517946396431958042),(829,3547439),(830,111834272426527470155358258),(831,132502896451729),(832,235303877877822),(833,13909362977973501091862),(834,8634112177563386011744),(835,5608458770086332391440),(836,118211593576471),(837,3449175),(838,3547447),(839,623994626214580098034163835014),(840,12550791307),(841,32989308665882),(843,4243237584543737692202),(844,569508639874179046496250413171),(847,94905289007684416478355482),(848,6863013045421294633075),(849,79172421353519),(850,222656742391880),(851,4612122917624927993888),(852,9150548930945954291766),(853,224306009833544),(855,826975986097646090927729082438),(856,436897547735777312),(857,1135041810500395123),(858,12618554848791562485782),(859,569508639874179046496250486899),(860,3481935),(861,3514703),(862,13208337187767973240879),(863,186372858675272),(865,12987052816778924843040),(866,4243233078742872473638),(867,139103322112157),(868,3514711),(870,118210050629785),(872,91277847448039477437923375),(873,522480785270915134),(874,3514715),(875,1585329197751664672),(876,222108463186019),(877,123709488234649),(879,126456119541907),(880,14020088505352482938909),(882,842269349062525062),(883,968374536876736646),(886,111829881547431942942285874),(887,32342123342433154566053902),(888,414381199000584218),(889,3481959),(890,69521130482871454247600144),(891,4612122915973915475997),(895,14429593735),(896,3416427),(897,9150666051479267893383),(898,14020088509751536082989),(899,623986463087249792682428973088),(900,4169428079252894523406),(901,1657386792259026961),(902,8671014676764995158130),(903,76168082668444313947979808),(905,11585118278274758623261),(907,1040455773099180166),(908,481918149437308975),(909,1135030266030686301),(911,14698127502),(912,121510196510920),(914,3579078221850168524829),(915,279249568330498086),(918,463901001410535438),(920,1135035763588563019),(921,9150593986729276547159),(922,4464548965584940433470),(924,118761685409906),(925,3449191),(926,517946946456313882),(928,1558374128561045530),(930,4612231017210392854588),(931,9187564043226314383574),(932,83571004678233),(934,1085495068377948360),(935,37783396492986988307603485),(937,828762947287335026),(938,871585959134110364018242494496),(941,132506252435609),(950,76171514199764863985188979),(957,1117015867252736089),(962,544992735422562360),(963,36574175471421786637598734),(966,4612231017210124419128),(969,139103322177751),(970,623997044324487282064853745838),(971,1135039063399211180),(977,6863017558368448749683),(979,1053968771273375758),(980,7785363769252576936051),(981,981904029939548275),(982,11437733490063571353655),(985,103367622207080622914215958),(989,4464548962835691454496),(990,65892213201719965962977312),(991,1135030815786868892),(1000,481917599077490714),(1001,1504261105521393678),(1013,463903200903553035),(1015,8486466127797655748697),(1016,9298280541962477576307),(1017,6863013050369096867955),(1018,9187564043226247209074),(1019,93694961032858202682998803),(1023,123709018407069),(1025,14429905050),(1033,93696215411453014768295958),(1036,74962293209700666021634190),(1039,15090940898555117887506),(1042,136351656902713),(1043,14698127495),(1049,95667176218673),(1050,14832836817),(1051,1504258905759424519),(1052,12322934004627232448526),(1053,183624683593798),(1054,3449209),(1055,111230030490288337657135151),(1057,119311441690777),(1058,111229698818183583327068231),(1060,12323397936965328486480),(1062,4612194984016132833342),(1066,9335174030110903509197),(1067,4612194984013313998865),(1068,4464548963385447268384),(1069,9150666051479267909830),(1070,4464548965584470523936),(1071,233104854622267),(1073,12322934006825852723217),(1074,4612194984015730008106),(1077,968375087236817043),(1078,11142315338119512449038),(1079,118209782169742),(1080,4237642543515028428393852329292736487647207468),(1081,9187564043226314358957),(1082,1040432681274695833),(1083,118211527385238),(1085,121504357154906),(1086,118210050842758),(1087,1121528814205984944),(1090,14429659278),(1091,14429667481),(1094,7708187196958688130282974519984208),(1095,3514721),(1097,3449143),(1100,3416379),(1103,10537361542),(1104,3099395317540793450536),(1105,139103322218696),(1106,3481903),(1107,120406926311558),(1108,14698111110),(1111,103371644061172647422779414),(1115,3416445),(1118,8486326530506415587462),(1119,213310893555784),(1120,10335903790),(1122,10537345171),(1123,12550611091),(1125,120409073827982),(1126,80274080784518),(1128,12550627462),(1129,96217603424395),(1134,14698602643),(1136,127558852501670),(1141,972895731307700371),(1150,1040432130981970062),(1154,12550070355),(1156,13208413754460270542886),(1158,12765709902292852490266),(1159,972895731307430035),(1161,94909975052706117683920943),(1163,36573880323514957748928556),(1164,12282282131),(1165,833263249520951440),(1166,41376927422658410936198717563786805270),(1167,12349530259),(1170,14429642890),(1171,17833685210871661313736710),(1172,1918659564040838266886),(1173,3416435),(1174,91277847263391892178780174),(1178,13651153631026661179442),(1182,13208332681418425950255),(1184,3481963),(1185,103915594293390),(1189,1008927826593251472),(1190,9187564045425672847533),(1193,14020088508102268911676),(1198,1035946125889290374),(1202,13577366650333239574576),(1203,85770296074299),(1205,1139544860908814445),(1209,132506252378321),(1210,9597706286),(1212,10335953035),(1215,1044953869195321459),(1217,15101264077),(1218,828762948898177171),(1219,15101296841),(1220,1532010),(1224,123709823754385),(1225,1532018),(1229,4612122917624525439038),(1230,3357685765020355543046),(1232,1121520016703504534),(1235,13356005721448725102666),(1236,1121528813870252208),(1237,132502963167313),(1239,138546586230899),(1242,1585329197751697440),(1243,84672462856331),(1245,1585333595798052896),(1250,1035946675981140168),(1253,1121530462130856089),(1256,1121520017039089872),(1258,13208413754460270772294),(1264,1044962122311319752),(1265,1121530463808970968),(1267,75264524642109965081100456),(1268,614085967264501865862003212471),(1269,891425031574052344718489616454),(1271,1121528814205984976),(1273,118210855911559),(1275,123709286916241),(1284,12282159242),(1288,127558852591655),(1289,127000640020519),(1290,981886983818403975),(1291,1228815),(1294,76171514199766513923891408),(1296,968389380887666823),(1302,11437526291494759424041),(1304,12618009843415447429145),(1305,792729753094414482),(1308,1080987619922960528),(1311,12282085511),(1313,188431),(1315,1261591),(1316,13577366650333239771233),(1317,9187564043226314358984),(1319,1035946121862627411),(1320,136905372737756),(1322,118211594018951),(1325,26297235971935726618165258),(1326,508960090381549630),(1327,118761685926041),(1328,139103053611165),(1330,114852565094406983399596124),(1334,1121523315976626377),(1340,118207567044679),(1341,14698373270),(1342,1040455773099180175),(1343,127008090284167),(1344,10537255051),(1345,132506252443860),(1346,132506252443863),(1349,9298244509318174744777),(1350,1666466566462398514),(1354,1121523315238314134),(1355,136901546647641),(1356,136905572950073),(1358,136903762043084),(1359,12987070831177098764368),(1363,9187564045425740357849),(1364,1139547610493149365),(1365,12322888965331752198158),(1372,139103322177736),(1374,1812127759),(1375,225331384385906642157557702662),(1379,1925244),(1382,9187564044322335940742),(1384,14020088512500852293692),(1385,13208413748962376736809),(1387,127006881923177),(1391,13624287371),(1395,12618090910408166268998),(1396,12282183827),(1397,96768768532615),(1403,1121528813870399686),(1407,12282175630),(1408,123709890822301),(1409,1062978720112394410),(1412,120406792102030),(1414,8633913992245169733770),(1415,8633913992795529773222),(1416,1044962122311000233),(1417,1085496716772638891),(1418,12550643854),(1423,1630362445917298730),(1429,9335169526511208620205),(1433,8633913992245169840270),(1437,8523413684433464967302),(1439,14429937811),(1441,111829918476942290041921591),(1444,11437499272096421175334),(1445,128107534688406),(1446,1035946125889290383),(1448,127008760782983),(1449,79171347030041),(1453,1121528813870399654),(1454,11585118260682304167978),(1458,1504258906229702670),(1460,9298140851200600817696),(1463,11745304711),(1465,131955691233424),(1468,1085463729074913426),(1470,9298244509318241452204),(1472,102814606057614),(1476,11745247375),(1477,100616522227758),(1479,12282183833),(1481,10067525678),(1485,12550586502),(1487,9298172442927037055132),(1488,15436791879),(1489,127008760971335),(1496,12282208403),(1497,1085491220020134100),(1499,11745337483),(1500,2072682),(1505,14429692051),(1507,118209782104209),(1508,118209245298823),(1512,14429937839),(1515,56826413423925238221193367),(1519,12550520966),(1526,13355929156955920621615),(1527,1121528813870317752),(1530,1117015863091470423),(1531,1049465171511795922),(1538,123709488234700),(1539,10268844167),(1541,12322888965331752443921),(1547,990912328102002771),(1548,2072666),(1549,11745280145),(1550,9664471121),(1552,131951059410991),(1553,1121530463808970936),(1554,828762948495360138),(1556,123709018415241),(1558,9664602193),(1559,114852565094406981922807837),(1560,1558330690402746459),(1561,132502896590993),(1563,1824026575072108616),(1564,1837537373954220104),(1565,6863017558368784269427),(1566,1044962122311319761),(1567,15089702393262884872232),(1568,1842038771873669164),(1569,11745312913),(1571,10537279627),(1574,127008760971369),(1577,123709554925713),(1580,921139219441970303187357696050),(1584,14314948153214964662301),(1586,1121528813869506649),(1587,891425031574052344718489354278),(1593,136904298856605),(1596,16980459747),(1599,136904298954897),(1600,139104932864145),(1601,1121528813467705501),(1602,136904298651801),(1603,14698127510),(1604,9298276025712023183453),(1605,106394622792077815088644128),(1606,96768164479022),(1607,1121528813870096557),(1608,1035907085978312785),(1611,842269349196734606),(1612,981863890114265169),(1620,111829881506892948957519927),(1623,1824007880823758854),(1625,98967926169768),(1629,9150422813660022513722),(1633,9298122867041077305433),(1639,14698029195),(1640,127005942538378),(1641,12282110087),(1644,14698340499),(1645,10537320587),(1646,11142315338119512449041),(1647,1085497259615461425),(1649,86321461862534),(1651,8043618171438351753274),(1652,8117553800061904306330),(1657,13208620921142909927527),(1661,14698004614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526919 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1302023c1990fb5 0x14fc3d34053911e 0x2561c184bc811f 0x2ee2057c07910d9) (w 0xe9c3ed80cf8bf6 0x1f643e280150fb6 0x562fc84690916 0x2d4c072cbc303ad)) (q (w 0x1254078c7790fba 0x2dc0674015802a 0x11943ec8469074e 0x21ec0a1875f0936) (w 0x18243c887791146 0x541ad84910962 0x33e2158a5e802b 0x2060ee80811065))) (q (q (w 0x9b427384fd0fbd 0x19ec35d8501073e 0x2dc2ee845704de 0xe043d2856f1842) (w 0x6c00e805b0ebe 0x31a081c06b1712 0x1f6438487df0c06 0x31e05b887d1326)) (q (w 0x14041cf815911c1 0x2dc2ee826f0cf6 0xe043d2856f1842 0x40c00480670ebe) (w 0x1f7a093c05b1712 0x31c3d881270e5a 0x24033875f1842 0x15bc5c487a50206)))) (q (q (q (w 0x11cc52d40c780b6 0x2cfc3d287d9034a 0xdcc29a875f00da 0x151c1b6838106f2) (w 0x23402d83310fa6 0x250422b86bb018e 0x1fa44c480b70bce 0x1b4a081c7db0bf2)) (q (w 0x16fa093c3a1079e 0x3f42cd8693048a 0x2f0c00441298446 0x2014141878c825f) (w 0x51e05f807f100e 0x16bc3c6825b06a9 0x1e2c3c483a700fe 0xae20b2c7750efa))) (q (q (w 0x1dfc3be877708e2 0x5dc5bc417b8ee6 0x13820c3c00502ae 0x14c3944199836a) (w 0x696343876480a7 0x2fbc4f1824f02ad 0x28c20dac20b040e 0x322440841bb874e)) (q (w 0x40e08187e2837f 0x1c438b860309c1 0xaec1168b88839b 0x75e0f7807111a2) (w 0x92c1298c230205 0x11d43a241038c0a 0x76e3f487db0f22 0x181405b81030fce))))) (q (q (q (q (w 0x55c0eb82bd059e 0x40e2fc81cd02da 0x5b64128b810011 0x4f4157863111a1) (w 0x75e0f587e6839b 0x224c2a182630f81 0x278428085df107a 0x9542d684db05d6)) (q (w 0x2e0411680990532 0x4fc0b680b90012 0x56430184e1016e 0xa7204cc69102ee) (w 0x177c34586051746 0x3245ef416d8fb2 0x180c27080b702da 0x26604c813f0172))) (q (q (w 0x2640ab81911621 0x40c0e6860309c2 0x8460d40998bf2 0x2d6c38b84ff0426) (w 0x86270851d03ea 0x5b652587470fe1 0x180c010817717bd 0x1312010c1030132)) (q (w 0x40c01081750332 0x259c3f440218f4a 0x4d623a81348207 0x1cf4159860f06a9) (w 0x1fca0c8c21f074e 0xc6c22b40dd81ba 0x1f743dd87e68333 0x40e08187c4839b)))) (q (q (q (w 0x1a63bc80690fcd 0x1ec2025c04b0fa9 0x59605b8165028e 0xbb41748b011505) (w 0x18e415f8c6083d7 0x87c07c80f70e32 0x84e0ad81610562 0xc4a10dc0bf1025)) (q (w 0xda41b5422d8336 0x93e06d82768497 0x173403f85ad1531 0xce420d407f86aa) (w 0x338a129c52b016e 0x13a4496425599a6 0xd12137c53f06da 0x9de19881a304a6))) (q (q (w 0x9bc12acbb104a9 0x177420d86bb0cf6 0x9dc3f4809f045e 0x68c3ef852b016e) (w 0x624494426f8662 0x3943ec86bd0fee 0x1fac295809f16ba 0x1a3417080650a7e)) (q (w 0x177c39d85dd0c96 0x58c393837b038e 0x1f7c13787b10346 0xd143f441c7816e) (w 0xcc412981c704df 0x27c13741c78346 0x1f6204fc52b0346 0x10742e2424d849a)))))) (q (q (q (q (q (w 0xa364c8846484ef 0x18e03280630c71 0x8f611e8245009d 0x30f418c8655099d) (w 0xa5e5e887a4848b 0x5a214cca090281 0x27ac2838011157e 0x1bec26c84eb09e2)) (q (w 0x1aac352866d0dd2 0x5a6195833105ee 0x1b2a14fc0b706e9 0x107c1b6845901c6) (w 0x2dc1a940e3933a 0x1c3c1bf81a4855f 0x177215ac0b70e0e 0x2dc25542c9816e))) (q (q (w 0xb5e20784c285a7 0x30ea16cc0b70d61 0x2dc4cd42eb930a 0xc660ee88bc862f) (w 0x1732157c2af0d85 0x2dc2e5431b816e 0x1b1412e83f2863b 0x7e4045425d816e)) (q (w 0x2dc159408b86de 0x2dc0b1821a8567 0xc961cc8c048647 0x78a0f2c0b703c9) (w 0x2dc0f041e3816e 0x79e05b81e683c3 0x97a131c0b704c5 0x2dc132425f816e)))) (q (q (q (w 0xcf605b85c484cb 0x1a9a1a5c0b70f19 0x2dc2e74353816e 0xdce05b85da86d3) (w 0x177a1bac0b714b9 0x2dc2f14379816e 0xe0e05b85e686f7 0x19321c5c0b70bf5)) (q (w 0x2dc48e438f816e 0xe6605b884c872b 0x1b4a1e7c0b70d89 0x2dc27b43d3816e) (w 0xf5e05b874487ab 0x21621ecc0b710ad 0x2dc42e43dd816e 0xfce05b872687c7))) (q (q (w 0x18ba20fc0b70c65 0x2dc3c24457816e 0x11c605b86f688b3 0x2da21dec0b70779) (w 0x2dc3784473816e 0x124605b87348917 0x106a21ac0b70869 0x2dc340441b816e)) (q (w 0x126605b85a4892f 0x1c1a24ec0b70de9 0x2dc38744a9816e 0xd5605b83548957) (w 0x1ef2262c0b70e11 0x2dc16d44d9816e 0x136e05b855a85b7 0xe8a26ec0b70fed))))) (q (q (q (q (w 0x2dc23543a3816e 0x52605b814888d7 0x12321d6c0b70759 0x2dc123448d816e) (w 0x3e05b800e848f 0xe7a0f6c0b703d9 0x2dc3dd439f816e 0x76e05b81da89d3)) (q (w 0xc9a0e6c0b70399 0x2dc1044327816e 0x72e05b81ca8413 0x15f20ccc0b70331) (w 0x2dc15c44f1816e 0x5ee05b817a8573 0x24b227bc0b70d2d 0x2dc0eb44ff816e))) (q (q (w 0x51e05b814683af 0x49a0c8c0b70321 0x2dc10d4127816e 0x1fe05b807e8437) (w 0x9da126c0b70499 0x2dc0274277816e 0x2de05b823c809f 0x60211ecc8314a1)) (q (w 0x95c0f941818d1e 0x2665e8809883e7 0xfe20bcc1790d41 0x1ec21fcc2490516) (w 0x33a2283c7c50e7a 0xdbc1ea4519906a 0x14ee33d82c88a4f 0x17bc175850119e5)))) (q (q (q (w 0x14f61de882885d7 0x156e20f8a791211 0x4a2b3cb0d0f49 0x2fc2b5c7f91986) (w 0x1cc22bcc7f90f16 0x314004806f0226 0x1e945b7813f027a 0x2d941b3805b1816)) (q (w 0xbdc271837f053e 0x15e62bc82570ff2 0x16c46586030e61 0xdfc14f8b6506ce) (w 0x30922bec7f905ee 0x5041488b090226 0x13a416c882f1986 0x7da2bfc7f90e62))) (q (q (w 0x240818173045a 0x3d408781130212 0x4a2087c7d70282 0x207c17381690e5e) (w 0xa6c205840707ce 0x13a416c85950de6 0x201c195838306f2 0xd9c3d2805b021e)) (q (w 0x1f5c14f8c0b16ca 0xbdc1bf80b90afa 0x43e2bc87c30ff2 0x16c357852b0afd) (w 0xd9c41d83330f4a 0x6646058b65106e 0x32c203829f07aa 0x43c2b582f30026))))))) (q (q (q (q (q (q (w 0x1fe417b85790f86 0x20ec2ca401386fe 0x43e06083e9103e 0xc6c117859307dd) (w 0x4a614180bf09b6 0xfcc38a84e50ae9 0x7e40f2416985a6 0xa9401982a682e7)) (q (w 0xa7e22f87e0845b 0x572165cb6f0595 0x101c4ce42e78172 0xc6e272859885e7) (w 0xcae1a78a9d13c5 0xc0e28a83030ab9 0x1e92155c4f30555 0x11bc1eb43018602))) (q (q (w 0xf9e4bc80088667 0xa3613586730519 0x94621083c504a1 0xfa63b581430f39) (w 0xc4c0ce81a1124d 0x686164864b054e 0xa9e3b881430f41 0x1dba189c0a50995)) (q (w 0x1e421f7c79f0286 0x186c22044218e9e 0x1a2413044419602 0x564132445f8696) (w 0x2d621580b489b7 0xe743ed803b0915 0x4ec07a8a550fba 0x1ac25080d9190e)))) (q (q (q (w 0xe7414487408077 0x8bc36a84a514aa 0x1ac05a84a1190e 0x36409d80f5002e) (w 0x4cc1b08622816b 0xb5453080ed07ea 0x128401d80b10c26 0x3bc21788430856)) (q (w 0x1ac06c80b502a6 0xf7c3f04017802e 0x1f6c3ee875f0512 0x1eac201403b80b6) (w 0x5c09f40b18802 0x11643f3401781b2 0x13f42148501104a 0x4fc035801b0ce2))) (q (q (w 0xc1453f8405002e 0x181430b40b581b2 0x36400280b1016a 0x31c1f440b5860a) (w 0x2940838779150a 0x1bfc09f813b0ce2 0x3b600b80d9000a 0x1f6c3f083810ddd)) (q (w 0x16c3e2875f0fc6 0x1c454287a51842 0x1bfc09f8671014a 0xa24076801701b2) (w 0xc1420183b901db 0x4ea05ac0b501b2 0x3641ff84c908ba 0xb5630084a481df))))) (q (q (q (q (w 0x36405387a91441 0x1c43d2801b00b6 0x19d45428c2114f6 0xb2433d842701b2) (w 0x3bc03887a505aa 0x5c0358671003a 0x1e4200bc4a5016a 0x4fa00dc75f0286)) (q (w 0x3b400bc0d9002e 0x32ca00bc017035e 0x1c60fa81f70326 0x16624480590991) (w 0x8ac15383d707dd 0x120c1c8822913ee 0x13244c184cd08d2 0xcec00440a78ef2))) (q (q (w 0x237400b80a708ca 0x33406d80590bee 0x36c02c81030276 0x22a42fb813b019a) (w 0x5c4544059802e 0x50c667875e814f 0x1e4400488870ef2 0x1ffa05ac8dd002e)) (q (w 0x221c244898706ba 0x3be0668c8681db 0xecc05380ed0169 0x5c004405980b2) (w 0x333c33840a791ba 0x29e02c80a701de 0x128406688cd0271 0x237400b80a706b6)))) (q (q (q (w 0x16600b88a900b2 0xac439e8bb90205 0x792053c7a501ea 0x1aec33d836b0116) (w 0x55c02a822f0592 0x5640b880eb05e2 0x246448f86df13d2 0x1f1405387b10cd2)) (q (w 0x16c0668c1b0f4a 0x10bc42184250862 0x16408b80a914be 0xdb202ac35b0942) (w 0xbc411786bb0c52 0x16c02a82890806 0x45c054835b019a 0x1f8202ac0590fb6))) (q (q (w 0x40c39e408b813e 0x33402a813e814f 0xd6c066813b06b6 0x154033813e80ab) (w 0x1561ad80cd0942 0x65401540b581ca 0x4ba015c085010e 0x33466d8085802e)) (q (w 0x15602a80b50ce2 0x21e23284410991 0x33406788770e41 0x3ae00d8778816b) (w 0x11942648087016a 0x4140288250816b 0x2f0c26780090856 0x3aa028c0170926)))))) (q (q (q (q (q (w 0x3012076c4cd0856 0xea2028c0ed00a2 0x2d2076c887150a 0x2a0401b80ed0926) (w 0x1460288085020a 0xf408b80a9019d 0x3ac06688850276 0x14602a805900a2)) (q (w 0x1fa2042cc330f49 0x1f143c887e70396 0x132c23483c50153 0x13341898429064a) (w 0x24069890e816b 0xe34232801713ee 0x14402a8059016a 0x11c2838288816b))) (q (q (w 0xe5c02c84550f8a 0x1c5e38c470206 0x2d41c6846504d6 0xaa02cc05500a2) (w 0x13342138465009a 0x16403380170db6 0x13602a8051016a 0x1e92028c5af0a81)) (q (w 0xf844fb4055841a 0x4f406387e280b3 0x2d60268b3f0222 0x33e00b858f0099) (w 0x21c60240b5816a 0x33407581eb0c0a 0x33c08889790276 0x2e6a043c04d016a)))) (q (q (q (w 0x13400b835b019a 0x1b340784017810e 0x5e0268087002e 0xdaa026c0630c79) (w 0x1f741a083bd14f2 0x18e11786bb002e 0x21e1d6864506f1 0x53c25c81c50ab1)) (q (w 0x96435285570aea 0x155a05ac5b90aa2 0x2d41c384910c16 0x1cdc140827d0a82) (w 0xb4c22c88b70e2a 0x116205ac40d06f6 0x45a067c15915ae 0x34c1fe40ed818a))) (q (q (w 0x26ac22c40d38776 0xd420d40ef85b2 0x2a2c4f040338066 0x45e10387a481e3) (w 0x1ee20a1c1ab0f49 0x1f7a0c9c7b5071e 0x5641314195886a 0xddc35f83b08357)) (q (w 0x1a2c35c883b08ee 0xde41c1833d05b2 0x1fa42378374838b 0x1a2c45741f58fc6) (w 0x64e0c98379017e 0x1ad2103c58b0f49 0xe3c64c42298d16 0x9461c382d88457))))) (q (q (q (q (w 0x21d205ac5030169 0x190c2ca42598522 0xdc423c84c0854f 0xc16495837a85ab) (w 0x121c43d810315a1 0x12c422484690912 0xc963618c8a8627 0x20ea19dc595097d)) (q (w 0x12fa1a8c351108a 0xb544dd86ab082a 0xdb640c87a486c3 0x2ac0ac82790ab5) (w 0x3744ae83c30f52 0x105420c85548157 0x1d0c23784f106a6 0x153c299437185a6))) (q (q (w 0x8243af4375833e 0x88e1118640870f 0xe3640d815d1009 0x26a45f781b51235) (w 0x145461e88730e8e 0xea62e382ee8723 0xeb63e484f10fad 0x16221d8c28b10d5)) (q (w 0x17041fe43b98086 0xcae1a7832b153a 0x1e8a1a7c42d0fe1 0x158c0ab43bb851e) (w 0x145c386823087bf 0x19d2106c515041a 0x167a118c4c90936 0x1f821e4c4c30792)))) (q (q (q (w 0x284c13643e190da 0x19d21f4c1e50e16 0x8c61188c7f0872 0xe6e26589870735) (w 0x1f62128c41904a1 0x1c6205ac017016a 0xdd210cc2190582 0x5743e442c189ae)) (q (w 0x3c49e43ef8f9a 0x14d42d6896a801f 0x11a4226844f06aa 0xdc21fac37b0e02) (w 0x32bc36c43718b5e 0xd221ffc1911952 0x101c1be89b505ee 0x10341de43498816))) (q (q (w 0x8ce119813a86fb 0x14f2201c37f09e1 0xc940df840d0792 0x1bac620845e837f) (w 0xb141ce87d909aa 0x91c49a804f0b32 0x1a3410f84e30b5e 0x91e1bc829b0592)) (q (w 0x2fb2192c5031491 0x13427f400f801e 0x84c15f82c301ee 0x19ec10f87190562) (w 0x190c1b0404d8592 0x7161a981c481ef 0x1b8215fc41d0291 0x101e2a383c988f6)))))))) (q (q (q (q (q (q (q (w 0x161a20cc39d0391 0x11ec1638471152e 0x201a212c2d30e86 0x5220ddc78b0376) (w 0x5263bb875d1976 0x1d743c7837f0639 0xc6c2a1431d8fae 0xc6e10f85af1692)) (q (w 0xfba02ec05d0edd 0x8d2213c777017e 0xfea11aca85078a 0x5ac3d243c590b6) (w 0x6de0db87a482d7 0x1e920bbc1770f49 0x82c3d241f183e2 0x8460ee82108417))) (q (q (w 0x1e920fbc1f70f49 0x5d43d241b38366 0x1b603687a482eb 0x5f20f7c1ef0f49) (w 0x250c3d2417d83ba 0x10ae22d87a487f7 0x2cea216c1dd0d31 0x77435b442f83ba)) (q (w 0x110659587a48873 0x1e92224ca330f49 0x30943d2444d9712 0x11760ee8acc88b7) (w 0x1e9222fcaeb0f49 0x306c3d2446591fa 0x11de0ee89e688e3 0x1b7a241cc970f49)))) (q (q (q (w 0x774373448b83ba 0x126e46987a48927 0x1e92252c1dd0f29 0x310c3d244b98a3a) (w 0x3560ee80d4897f 0x1e92039c1dd00e5 0x123c3d241ad835a 0x130e31b87a4891f)) (q (w 0x6320c0c1dd0301 0x19fc3d2418d83ba 0x13562f287a4899f 0x1e92272cbb70f49) (w 0x7741e844f39792 0x7760ee839e87a3 0x1e921cfc6e50f49 0x6d43d244f989f2))) (q (q (w 0x6e60dc87a4836b 0x1e920f9c1f30f49 0x61c3d2406f80de 0x13f631887a4830f) (w 0x1e9204cc0990f49 0x2ccc3d24205840a 0x147658787a48a2f 0x1e9212cc2590f49)) (q (w 0x1c43d242cb8596 0x14f633787a480e3 0x1e922a1c6250f49 0x2ac3d243bb8776) (w 0x83610687a48157 0x1f6206ec0dd0f49 0x1e40f24551802e 0x3245fa407980f6))))) (q (q (q (q (w 0x2e40508009086a 0x2d9402d813d027e 0x155611786bb0aa2 0x1a4a03fc3a700fd) (w 0x17b208ec121023a 0x1c62090c51b0752 0x254a08dc7d10236 0x2ba1d4c871058a)) (q (w 0x103c0a340af80f6 0x134465484ba828f 0x33e17880ce8977 0x2a1228dc5710436) (w 0x7ec0f040a5814a 0xb24043867b033a 0xc6a043c1630a06 0x30e42ab82890aa6))) (q (q (w 0x191c39b868d0536 0xb241bc825107c6 0x1fa4281885f05a6 0x1f7c3ee87e30682) (w 0x1fa2128c5f50f8a 0x1f7c3ee87e3016a 0x2d63f385f504a2 0x15bc29583710a5d)) (q (w 0x17d43f487dd016a 0x24942258b92816b 0x10340e2425180de 0x2d412887d91742) (w 0x17d43f487dd04ae 0xb842858c3e816b 0x190417d800d09de 0x97c1318091042e)))) (q (q (q (w 0xde439d82c90d1a 0x1902006c7eb02c6 0xb841528065043a 0x34620819d058a) (w 0x192c1b080b50fd6 0x1fa416982c90dba 0x17d43e287df0fba 0xdfc238875e801b)) (q (w 0x1bc21a85550172 0x1963ef855104ae 0xa8c09c805b05c1 0xe140a5409181ea) (w 0x245c327888d0cb2 0xb14163860d0c1e 0x2e406180910342 0x97c28585b90b76))) (q (q (w 0x103422c837304c6 0xb4c3a186dd02c6 0x1544164868d0646 0x183c48b85408123) (w 0x1e42488a9f08f2 0xb1c32786590296 0x1b742a8840d058a 0xb2433d82d30e6e)) (q (w 0x24a40ce82a480f3 0x10d43f580c304b6 0x244140827d00f2 0x1a34325832309ba) (w 0x1fa403281630592 0x10342fa87c50fbe 0x1282006c00d0aa2 0x343ee4065918a)))))) (q (q (q (q (q (w 0x314004400d8fce 0x2203cc0830596 0x104c3ec85430e72 0x24620280790ef2) (w 0xb4c39b831b0511 0xde414d82c90d1a 0x1fa409cc7c5016b 0x1f6c2108288833b)) (q (w 0x209430080790343 0x1f143ef87e9033a 0x6762fa825700de 0x2e41f58405056d) (w 0x24d41328197073a 0xb24346821f0b5e 0x1cec48482f10536 0x334286419786f2))) (q (q (w 0x20940cb80870fb2 0x58c48482f1016a 0x95c3e287df0fd2 0x1cec2fa800d0a56) (w 0x1f62043c19d06f2 0x2d611a83bf06be 0x4e63f481390fbd 0x20941df875b0341)) (q (w 0x95c3e287e90272 0x17d404387e3001a 0x2a345fb400d8fce 0x992043c5ef0bda) (w 0x87c0b188391486 0x1f143ef87dd0fc6 0x8bc35d82c90d1a 0x21ec15c87908273)))) (q (q (q (w 0x10f426481a908d2 0x182412b826106be 0x10a404341978962 0xd5428085f0810f) (w 0xff4178839d09de 0x1a3413280b90802 0x6761bc873b0592 0x1f6427980d30011)) (q (w 0xcfc3ed83490212 0xef44da84f1080a 0x1f743f187e90682 0x1aec16986dd0fbe) (w 0x1bc2fa852b045e 0x6743ec41a184ae 0x2d24202834904f2 0xd040b183bd09e2))) (q (q (w 0x87c3ef87e30fd2 0xb2434682d30dba 0x1f743e2822f0d76 0x17d4006852b0342) (w 0x1e430080ec8343 0x16c3bc813f027a 0x1aec36488390b86 0x1f8c3f48ba1092e)) (q (w 0x1bc2fa87df0fba 0x31422640ed84ae 0x154400b80ec838b 0x4e42a840ed8342) (w 0x169a076c0ed0342 0x268451c84231696 0x10a4492860108e2 0x1e4403c835e8273))))) (q (q (q (q (w 0x18043ed85fd02ba 0x95c03781390fb2 0x1b5436487c501da 0x1fa43ef87e3092e) (w 0x192c16987430bea 0x133209cc00d0592 0x10f4264875f00b2 0x21c3ec835f0876)) (q (w 0x2d2413282790172 0x87c3ef87e302c6 0x1a3407682570f8a 0x4e41bc829b0592) (w 0x14144504059801a 0x16602c828881db 0x1fa41a084f10fb5 0x321c238831c8273))) (q (q (w 0x15458980848343 0xeb41b7837f0eba 0x16430085f50f96 0x4fc22f889e842f) (w 0x1d7c25f805500da 0x11bc2fe82090f22 0x1d0c3ee87db0fd2 0x1b54164864b05a6)) (q (w 0x18042fa8217045e 0x1e4250421780b2 0x2e842e18779099e 0x1b242a880170fba) (w 0x95c0378217045e 0xcea037c28900b2 0xb5426e80c30c82 0x10143008472842f)))) (q (q (q (w 0x9e410b87d9033a 0x58c3f582651692 0x1f7c3ee87e9043e 0x1a3416986dd0f8a) (w 0x1bc2fa800d0592 0xb943898336833b 0x1974289814b05c6 0x30c32080010dfa)) (q (w 0x2d2413284dd0316 0x1fac60586bd0b86 0x1fa45d0821f02c6 0x1a343e287df0fba) (w 0x1b2435d82c90c96 0x5c1bc873b045e 0x14ac2fa819d0aa2 0x1bc02c856f0baa))) (q (q (w 0x3232000c289001a 0xedc4bf844d0b02 0x2d245d9835502b2 0x9e402f8627073a) (w 0x21c1a789c50fd2 0x402c84290bea 0xb2434687c5043e 0x1be00683790536)) (q (w 0x17f40ae80b50f21 0x17d43f486010fb6 0x1b2436a806f0fb2 0xb2411787430c96) (w 0x95c3e287df05a6 0x2942037c00100b2 0x10a42fa834f00be 0x38c2da858680bf))))))) (q (q (q (q (q (q (w 0xefc18a810319ce 0xe3c05f80c30182 0x1f241f78427074e 0x1f6435e82f7090a) (w 0x17543e6805f0fae 0x1642fa80010962 0x1b2435d82d30e86 0xde439d822f0daa)) (q (w 0xd7a02cc00d00de 0x9e404387d90822 0x1f7c0b18b4904ca 0xb24346800104ae) (w 0x87c00683790536 0x6144806f00b2 0x1de4006c4e500f1 0x107402fc79100b3))) (q (q (w 0xd043ed83bd0e4a 0x1be3f387dd0fc6 0x1e62a184e5025d 0x1f9c3ee837d0fc5) (w 0x4be041889e810f 0x1de41af86830215 0x1f643ed875b104a 0x1e443f481f30e9e)) (q (w 0x91c297418b84ae 0x1f9c29585f50fd2 0x9920cec0010f8a 0xa2210bc0c302c2) (w 0x4842f7419d833a 0x101419e4121887e 0x1f1425d87da848f 0x4e43ee42518002)))) (q (q (q (w 0x16212dc5f50273 0x6441d380471462 0x6463ee87e90fb6 0x1f142a8822f0d92) (w 0xa8e30085f504b6 0xade3f483ff0fb5 0xde4346829b042e 0x1f1410f85510592)) (q (w 0x138c29582a304b6 0xa8e30085f50002 0x2fbc0ab82930255 0xd4c1b784050a42) (w 0x14543ee87db09e2 0x6740008257158e 0x942095c2a30c02 0x5c2a8816d060a))) (q (q (w 0x430082a30256 0x14a095c5f5033a 0x1fa43ed825108de 0x180412d40538fba) (w 0x10c402987d884a3 0x169c29b8c23052a 0x15c10782410c02 0x7542af894d06de)) (q (w 0x67412b82510a2a 0x5440aa85f50002 0x3a461140538256 0x90409985370b4e) (w 0x74c3b686710942 0x25346478619041e 0x14c151851503aa 0x40ce812b02aa))))) (q (q (q (q (w 0x30c03f40538bea 0x1f6402bc7db056e 0x138c29581f30c02 0x3a61bc829b043e) (w 0x15ec0f28a1306d5 0xe4c1b78c210a7e 0x1f6c389879118e6 0x192c35d80e90c02)) (q (w 0xb2411787150cf6 0x1fa43f1821f05a6 0x14c2fa80010f8a 0x10a43ec40e9833a) (w 0x2a9c32a8a508257 0x17d400080e90a2a 0x15a029c19d00a6 0x18041bc829b043e))) (q (q (w 0x1f142a884e30a56 0x40ce85f500a6 0x101420c40018512 0x19f436b859d0b5a) (w 0x1bc3f18339039e 0xa6c16986dd0fba 0x412b85f706f2 0x29a029c7c5043e)) (q (w 0x136a02bc0f50212 0x11a460b40a78172 0x269c4da859d0652 0x1fa43f187e10672) (w 0xa6c16986dd0fba 0x15c1bd870106f2 0x14c3e2821f0002 0x19f2029c0530272)))) (q (q (q (w 0x87c00b83790536 0x4ec0e2867081d3 0x15c099c4bf027a 0x14c3e280e90bee) (w 0x80407640538002 0xe041ec832d0732 0xdd44d385b70b6a 0x1f8419c81cf0ebe)) (q (w 0x1c043ef87e90fc6 0x17dc02b84bf06f6 0x3a600082570f8a 0x2282076c4290391) (w 0x275456985b305ea 0xe741e580ed0fce 0x16742d6854b0a92 0xce40e782db0cfa))) (q (q (w 0x95c3ef87e30fc2 0xde414d821f0e76 0x1f1407480530002 0x6140b3892880a7) (w 0x16dc1e784eb0756 0x2e841ba83350b3a 0x1fa43f08339039e 0x1c0439d82570fbe)) (q (w 0xde414d821f06f6 0x1b442b98bec81d3 0x1f8c3f0833903d2 0x19ec3e282570fbe) (w 0x1c041bc873b0592 0x14e029800106f6 0x22a4066849b0011 0x1074381877901a6)))))) (q (q (q (q (q (w 0x1bc36b87d9080a 0x1b743f187dd010e 0xf12037c7e705a6 0xd9c3a082f1073a) (w 0x1d7c19880fb0702 0xa343c88c190bee 0x1e63f187e100f2 0x17dc069c0470499)) (q (w 0x1f641b48779001a 0x13843f3806f00f2 0x1aec3e2821f00a6 0x1be000822f0daa) (w 0x1e618681ed1831 0x138c17f83311831 0x43c03f8c1881f7 0x1e445f866701f6))) (q (q (w 0x1b5c4da83cd06a2 0x1b7410f87dd0682 0x8bc35d82d30e2a 0xd7c03f40fb8fc6) (w 0x29b42148ab8821f 0x1044087418581f6 0x43e0cb82791832 0x1bc07d81850fb2)) (q (w 0x87c02984e104ae 0x1f84164868d0f8a 0xae460c406f8002 0x1de40068791023a) (w 0x1f1410f87e706d2 0x2af43e940fb8aa2 0x17dc3ed824d00fe 0x1aec10f87dd0682)))) (q (q (q (w 0x154400b87e1045e 0x1bc2a880fb021e 0x1f1410f82c90d1a 0x19c2037c00104ae) (w 0x196036844d00ca 0xd0400682d70ef1 0x1f743ec84070f22 0x1fa43f181f30fc2)) (q (w 0x1d0c36e806f00a6 0x1fe3e2800105a6 0x75c1b480590205 0x16603780010fce) (w 0xe041cc85010489 0xd9402b84bf0ebe 0x7cc3f087d900b2 0x427087e90fc6))) (q (q (w 0x1f1410f806f00a6 0x14041cc405980fe 0x1fe639836f187a 0x19409e80570321) (w 0x8bc36485510f8a 0x4ec0538a7c81f7 0x87c1b28057027a 0x5c02984e10f8a)) (q (w 0x15e00082c90d1a 0x2c7a02cc06f00b2 0xfd408f84810a92 0x1b5c4da8079079a) (w 0xb4c36e87dd0682 0x1f8c304837b0e02 0x1c6415e82b10346 0x1f1410f80010fc2))))) (q (q (q (q (w 0x39c1ae406f80b2 0x2dcc4c3812d0276 0x1b1c24a81a90ad2 0x1f9c516804d0f22) (w 0xac407a82c90d1a 0x87c3f08719057a 0x218c2b4875e809b 0x1bc2fb87db008e)) (q (w 0x1f841588719057a 0x16411786bb0fc6 0x1be3e2821f0002 0x1f8c3af8389107d) (w 0x1b5c0fe82a680f3 0x3943ec848d05aa 0x1c5436e87dd00f2 0xb24325891305a6))) (q (q (w 0x87c38c82c50432 0x1f843f1806f0fd2 0x29e02c80010f8a 0x113c1ce84670fb5) (w 0x3d4532893508d2 0xe4c2c840e78652 0x14d405380e70fce 0x244c0d182b10a8e)) (q (w 0x1c543f187e10fd2 0xb2432582d30e86 0xdec38083790536 0x1f1410f800100b2) (w 0xc2c45f406f80de 0x124404a86390b62 0xfd407e8b4315ce 0x10342fb87db01fe)))) (q (q (q (w 0x8bc36482d30dba 0x29e10f83790536 0x1a7437d814d0599 0x182460c8caf016e) (w 0x29c02687dc816f 0x85c15e80b70baa 0x68c15887190236 0x1f143f187e1043e)) (q (w 0xb4c38a805309c6 0x402c82c90d1a 0xe2a026c06f0aa2 0x197c0a54053874e) (w 0x15c03740598b86 0x15e1a2804d809a 0x1be05c81ab0a2d 0x3372053c0b908d9))) (q (q (w 0xc943f340b783fe 0x1f843ef87e90fba 0x15c16987150fc6 0x7cc3ec40e78002) (w 0x43e02b80e7010e 0x1fa43f385f30751 0x1f8c3f080e709c6 0xdec38a87430e02)) (q (w 0x13408787dd05a6 0x39e00080570f8a 0x19409f806f0279 0x6bc0fa87da80df) (w 0x15443ee87e7081a 0x1be000806e821f 0x39c02b804d021d 0x1340d7813881cf))))))))) (q (q (q (q (q (q (q (q (w 0x103c0ca410f80ae 0x1544006877906be 0xb4c3a184070f22 0x1f843e28257021e) (w 0x15c3f487dd0002 0x5dc004411b8fc6 0x4f409f85670142 0x1e4408d806509ca)) (q (w 0x43c1698743080e 0x43f087e30f8a 0x46e3ee80570fd2 0x24a40a782fd00b1) (w 0x137401881fd03f6 0x15440b182e102d2 0x8bc36482c90d1a 0x2541e585bc80b3))) (q (q (w 0x170c21b8c3708ae 0x197c0a5840f1462 0x1d402c84d70dd2 0x1e42038b5d0a6a) (w 0x1d0c32586c90e02 0xdec43286dd0e2a 0x154416982c9045e 0x151c08d81a3021e)) (q (w 0x1f8c3f087e90fba 0x402b87c5009a 0xc7a02cc0e70baa 0x134000800d035e) (w 0x139404840758f8a 0x6bc3ed82a90f22 0x1f7c03a8825083e 0x1f843f187c5009a)))) (q (q (q (w 0xb4c3a187e70fd2 0x8bc36a82c90c96 0x1f6a03ac00104ae 0x1e441548079835e) (w 0x39e3f0800d012b 0x86c20980cf0ae1 0x33e0738779104a 0x1b5403a81f30fb2)) (q (w 0x1d0c346864b0d92 0x1f9c16982c9045e 0x43e2804d04ae 0x1f62073c0570fd2) (w 0x13241b784290932 0xc7c150846918e6 0x1f143ef81af0fb6 0x15c3f487e10fc6))) (q (q (w 0x402c80e7009a 0xb6c268807e821f 0x43c0f981af063e 0x15c3f485470f8a) (w 0x13400087e10fc6 0x1e203fc05901ce 0x1c0402687e90a5a 0x15c3f087e306f6)) (q (w 0x1fc3e2800101cf 0x1a3432580ce80ff 0xb2436486d50e86 0x1d43f3822f05a6) (w 0x1f1402682570fd2 0x402b807f0aa2 0x13602681ae80eb 0x1d7c4b280770fa5))))) (q (q (q (q (w 0xc7c639839306de 0x1c5435d804d0fb6 0x1f843f482d3045e 0x1fc02c87c50fc6) (w 0x13603a800100ae 0x402680e70f89 0x147441287ac809b 0x412b8055099e)) (q (w 0xa9202bc04d0f8a 0x1e4402cc19f0586 0xa0413e800d0406 0x14740ac8b49104a) (w 0x1f842b7825703f2 0x87c02687e70002 0x1d6325868d0f8a 0xdfc1ea85f70965))) (q (q (w 0xb2434680570ebe 0x1de203bc04d008a 0x1d7c03b800d057e 0x114164868d00ae) (w 0x1ad203bc04d0fce 0x7c67d82650c92 0x103405c851702b2 0x1544032813f027a)) (q (w 0x410f8077002e 0xd143ee87e70f8a 0x11c17c824c803f 0x1f203bc75b077e) (w 0x18e402d863d004e 0x48c0cd81a703ee 0x1cf433c84ad0586 0x8ec2fb87db008e)))) (q (q (q (w 0x1e4428e820b02ae 0x4405d81590aa2 0x16a45a48369016a 0x1d436a80570ebe) (w 0xb2411786510d1a 0x1f9c3f0804509ea 0x1de412b8825043e 0x1343e2801f00ee)) (q (w 0x1f6a008c3450002 0x1f642fb86c307ea 0x8bc44781a3110e 0xaf415880f50fce) (w 0x443e2821f0e32 0x1aaa00fc0010fc2 0x1244320830b065e 0x3fc57384530b62))) (q (q (w 0xe9c5a183f501fa 0x103410b85f70fb6 0x68c3f3801f0aa2 0x1a3411786d50d92) (w 0xac41bc829b0592 0x1f1410f8719057a 0x7e00087e10022 0x58c22c8c4d0fbd)) (q (w 0x1de45a4841d02b2 0x95c270801f104a 0xb2434687e70f8a 0x1f6a00fc0010022) (w 0x7c1a24027813e 0x84c3c8401f8fba 0x95c1308b49016a 0xd1402bc2c90d1a)))))) (q (q (q (q (q (w 0x4400f830f104a 0x412b87c50fc2 0x133c2504011809a 0x48454e83da803f) (w 0xf442b08029031e 0x145427d818d08ee 0x1f645a685668053 0x56405c835f040a)) (q (w 0x412b8b4904c2 0x25c0804075801a 0x94c33c84510066 0x1cbc3298663033e) (w 0x9ec13f8c590e56 0x464006877900ea 0xb2434685d50c12 0xce42ce839d0fc2))) (q (q (w 0xde414d821f0002 0x1cac62c40338022 0x55c19a823b0c72 0x59c049851d0416) (w 0x18245a4826102b2 0xb2434685d5008a 0x43f0837b0e02 0xde414d821f0b3a)) (q (w 0x198a03ac011009a 0x60c62c872f00b2 0xcc3c880750486 0x1f8411f87df0672) (w 0x192c2ea86090002 0xa6c10f873b0592 0xd143e2801106f2 0x2d2413c8c228067)))) (q (q (q (w 0x13ec0ab81590b92 0x145402284e10972 0x1a340008033068a 0x4402687c50592) (w 0x68c0b1800e8067 0x1cec3f087df0672 0x3e1bc837b0e02 0xcc3e286090002)) (q (w 0x31e40144045868a 0x412b8033008a 0x8fa008c011009a 0x87c019c7e7135e) (w 0x11600080110f8a 0x57c04983351251 0xdd45a4826102ce 0x400887e10fd2))) (q (q (w 0x8b404b863e80b3 0x1d610f82570a0e 0xcf42608347082d 0x319c0b380750c1e) (w 0x53c32786430df2 0x167402c8183050e 0xce43f485b706ea 0x1f843ee823f0fbe)) (q (w 0x1a3416986dd0ade 0x1c0439d82c90c96 0xa6c10f85d506f6 0x4402287c506f2) (w 0x2fb2022c001009a 0xce400787190c1a 0xdec38087e1047e 0x3ec022400f843e))))) (q (q (q (q (w 0x43e2800f0022 0x3b407487d8801f 0xe7412b81cf0b5a 0xce410f859d0066) (w 0xde414d800f0f8a 0x1592007c0010022 0xee42474045822e 0xaa402f4059840e)) (q (w 0x1fa423987db083a 0x1d0c00781af00bf 0x1b54164864b05a6 0x43f087c5045e) (w 0x1541c340758022 0x17cc1ea836f00b2 0x95c3ee80750fce 0x6ba02cc04d001e))) (q (q (w 0x24421a4075801e 0x2d411a84e50fb2 0x1d43ed82a90f22 0x1f7c3f0804d04ae) (w 0xb4c3a182c90c96 0x4411786d50fd2 0x25203bc001001e 0x1fa403b87e7047a)) (q (w 0xb4c3a1800f0fc2 0x8bc36a82c90c96 0x1de02680010022 0x1f6a02cc7c500b2) (w 0x1f143f08075038e 0x22202cc00100b2 0x14443ed86751852 0x16c29f81c7072e)))) (q (q (q (w 0x17cc61887da80eb 0x1b5403281af027a 0x16400087e1045e 0x1e202cc00f0fba) (w 0x3c3e28059038e 0x1f12007c0010fc2 0x1d202cc00f00ee 0x68c36882e103f2)) (q (w 0x1343e287e10fbe 0x3c00082c90cf6 0x12fc3af400f80b2 0x1b0c19f810906fe) (w 0x1b743ee81cd00be 0xb2432582d30e86 0x1663f3822f0daa 0x87c05a800d0b51))) (q (q (w 0x33c3f382570316 0x1f9c0f987d900b2 0x1d0c00787c50fd2 0x1b24164864b0d1a) (w 0xb4c3f0822f0daa 0x95c0008011009a 0x28b438280f680bf 0x1d0c36e821f0b5e)) (q (w 0x68c5ae868d05a6 0x1fa43e282c90c96 0x25c25640758022 0x1054206838b075e) (w 0x6bc3ed847308de 0x1b7403a82d51376 0x1fa411786d505a6 0xefc48940758022))))))) (q (q (q (q (q (q (w 0x95c02b821f104a 0x1f1402680010022 0x87429f824a80af 0x16a41b78397078e) (w 0xefc3ff82ef0fb2 0x27c0f58235016a 0x2a2c02b81af0fb6 0x1f143f380750fba)) (q (w 0x1aec164864b001e 0x4402687e1045e 0x17e02f82570002 0x1bc412800d003d) (w 0x1f6a00fc04d04ae 0xda402787790eb6 0x7c067821f0b5e 0x95c3e287e90fce))) (q (q (w 0x1a341698743001e 0x1b5436482c90c96 0x4008804d045e 0x124200fc05f0aa2) (w 0xf840a5861100f6 0xd4017865f0a6a 0x85c3828929029e 0x4a404b8719145a)) (q (w 0x87c2d78935064e 0x19ec16987430562 0x1c041bc829b0d1a 0x1f840d18b5d06f6) (w 0x4164864b003e 0x103400887e90f8a 0x17c2a887e70fba 0x11640c483f2805f)))) (q (q (q (w 0x198201ac28102b6 0x195c32d86650582 0x30c18583f0809f 0xe942dc814f0d4a) (w 0x12442c3854f0a9a 0x11ec34f83c901f2 0x1b241698743058e 0xb243258b5d045e)) (q (w 0x1be0d1840d006a 0xb2434682830a35 0x124203ac22f0d92 0x1d40a580af0be6) (w 0xbc01a804f00de 0x3c27187dd081a 0x15441bd87010cf6 0x68c5ae87e700be))) (q (q (w 0xb24325801f0fc2 0x443f487c50002 0x1de42098074805f 0x6bc3ed809f077e) (w 0x1f843f3802f00ae 0xb24325800f0f8a 0x17c2a88001009a 0x307416c401f803e)) (q (w 0x2fbc181840500aa 0x2d6c0ac8b4904f2 0xbe164868d09c2 0x151416c8c650aed) (w 0x1d0c4d4887f06de 0x6bc239403585a6 0x1fa401a81b5080a 0x7cc00740358fba))))) (q (q (q (q (w 0x103c239404f8022 0x340d780578ef2 0xd4081804f0fb2 0x1f14007801f005e) (w 0x1f740008011009a 0xbc00880fa805f 0x12840068670806b 0xbc00b8035041a)) (q (w 0x3c008804d04ae 0xd7c095402f803e 0x99413c80f317de 0x87c5ad81591692) (w 0x98a01ac25709c2 0xfc413c82f11422 0x1f6425b835f1846 0x27440ab8405087a))) (q (q (w 0x25cc10581b5143a 0xd413485d916fa 0x7c28a8257005e 0x1b24164868d001e) (w 0x4402687c5045e 0x16542a8402f8002 0xe9430883d5097a 0xc40ad81610c86)) (q (w 0x7e43ee886d03c2 0x27bc43f836f0fea 0x2fb420d85450a9a 0x13442708b5d06ea) (w 0x1c0401784a50346 0xdec36e867b0c96 0x1f843f482d30592 0x4402682570f8a)))) (q (q (q (w 0x600f800f0002 0x103c35a400f8f62 0x2e2c06b86a08023 0x11c43b8401f800a) (w 0x20743c580130196 0x4c445484f88027 0x32c238402f81b6 0x5d401783c28063)) (q (w 0xbe06e80db0d42 0x3c06d8a1700c5 0x4e4643833e806b 0x32c1398275013a) (w 0x101420787790522 0xd041de808707aa 0xd601a87d9001e 0x1f8a026c439027d))) (q (q (w 0x2201ac7dd006a 0xa2c038404f92ea 0x2422d8b8b0782 0x6bc1a2813880bf) (w 0x29fc2494035806a 0x1bba031c4050c56 0x27c12a8c210a7e 0x1be00087b10f8a)) (q (w 0x26da038c2890fc1 0x4c401740758226 0x15ec0ef84ee80ef 0xe0426287150de6) (w 0x2e8427a83830a06 0x1f143ef87e70ebe 0x3c03b80798fb2 0x35c06888a680f7)))))) (q (q (q (q (q (w 0x1ec03ec471097e 0x2ac3f3407b801e 0x1bcc00780db0fbe 0x11c203fc07b0706) (w 0x1f7c03c87db05ce 0x21e3ec822f0d92 0x22ba044ca170989 0xa7417b838d0fde)) (q (w 0x1ec03f80868123 0x25d409f407b8fc6 0x1dc3d8407f8012 0x2e40cc40938002) (w 0x16c19681410642 0xe04262883706ce 0x141445484bf0ebe 0x56419a84eb02fe))) (q (q (w 0x2e843f086350672 0x250437986b90fb2 0xbb41ae40958706 0xe6c4c384cb171e) (w 0x25204bc4890212 0x24c3e2800f0c02 0x5743ed40938fbe 0x2e406d87d9012b)) (q (w 0x2ae11786c908e2 0x23ac29287930b4d 0xeec214802f01b6 0x1d7c05c8088816b) (w 0x13940044089812a 0x2243ec40959762 0x1b2400780ab016a 0x24c01a807b045e)))) (q (q (q (w 0x6bc03dc7e30fbe 0x113451f80088113 0x2ec4055c4e50127 0x2d41a28454816b) (w 0x33e06b853c8177 0x22400782890175 0x139c136407b80f6 0x334c004408983ba)) (q (w 0x1a8c073ccd9199e 0x1f8c3ef87e70a06 0x14fc04484ec81d3 0x1f7c07380898ebe) (w 0xe0c45286b90fc6 0xe3a076c00f00f6 0xa3413587d9080a 0x3ce3e285fd0fd2))) (q (q (w 0x1d7c12a87910512 0x1f8436a8899116e 0x71c117837b09da 0x1f7c3f387db0a06) (w 0x1a8207bc7c50fc6 0x35405883c30046 0x3dc01a402381b6 0x3ee076800f00f6)) (q (w 0x1e440e380f300e1 0x1b543e287df0fb6 0xdec45b8899045e 0x3b403d80350726) (w 0x2243ef40ed81f6 0x1ae407680898fc6 0x1ee03d8383114a 0x252076c00f007e))))) (q (q (q (q (w 0x3a079c17502fe 0xa3412640fb807e 0x30bc07ec7e90bea 0x39c3c880470fb6) (w 0x3fe3f387c504aa 0x4063af853f07d1 0xd407f810f9842 0x8bc35d807b001e)) (q (w 0x22dc1c188a50c8e 0x22a089c0ed06f6 0x95407387db0512 0x1d7c05b80708117) (w 0xe0c45281130116 0x1f8c3e280ed001e 0x1f6c2fe80fc80e3 0xe4c0738791008e))) (q (q (w 0xd408780fd8f8a 0x1b5435d807b001e 0xe0c4528647045e 0x1c41bd88b71132) (w 0x39c013407b81da 0x1f8405b875f0726 0xd43e2807b0512 0x3b40388383114a)) (q (w 0x1ba013c7e3001e 0x1d7c3ed87e10702 0x334c04d87dc806b 0x1e1a037c0010f62) (w 0x41402d80650102 0x1245d88b8f15fe 0x128433887e70fbe 0x401387b10aa2)))) (q (q (q (w 0xba4015404980de 0x2c0c2fa856d0f2e 0x282456f81b70072 0x12fc2388cd30602) (w 0x21a015c06d0062 0x43d8801700fa 0xac07380bb004e 0x3da015c0010f62)) (q (w 0xac00087b101d2 0x5c03c402b8092 0xd6a015c0270056 0x334c01884bf113e) (w 0x1f6c25982b28063 0x245d88cd90fba 0x2e3c57f80f5007a 0x9c2a880010f62))) (q (q (w 0x1265d88ce28073 0xa243f0853b09fd 0x2448c81590072 0x2e3c57f805b007a) (w 0x1243e2803106b6 0x401387b119a6 0x282421585168063 0x11c425f817500da)) (q (w 0xdec45b80fe8073 0x43d8803100cb 0xe404587c48063 0x1ec401580310073) (w 0x1ae408040318002 0xe0c323806f914a 0x1ec4015803f1842 0xd2015c0310002)))))))) (q (q (q (q (q (q (w 0x1de400d8289012e 0x6e00080270f62 0x174a015c02b0fc5 0xa445c78aff123e) (w 0xc412a835a8063 0x334421c403599a6 0x32c57f845b0ea6 0x2ec45c781050522)) (q (w 0x1ec401a84a10ce2 0x22dc07e40718002 0x8bc1bd86d51132 0x1e603880010f62) (w 0x320403c828908a9 0xac03882310726 0x139402f4079804e 0x17e00087b11762))) (q (q (w 0x1ae445280790111 0x17e015805f0706 0x13d41c1871500dd 0x1f143f180f31842) (w 0x17c00087b100f2 0x17c00d80aa80bf 0x1c464287e31762 0x1e400087b10056)) (q (w 0x1e464280eb004e 0x9c3d8802b00e2 0x147c32a401b8002 0x25cc5d98627090e) (w 0x9e214801b0766 0x118422383df0249 0xae28a8aa910aa 0x20943ba841d01dd)))) (q (q (q (w 0x6c00087b70f82 0x6c021836c80bf 0x6c042806d00aa 0x6c267805500be) (w 0x1b7425387dc8087 0x321c3ec805f85a6 0x1be00780cb00ee 0x89203cc12f171d)) (q (w 0xb743ec807b81ba 0x1bc03c810300be 0x1d543ee405f801e 0x1804169806f8dba) (w 0x17e02185f500be 0x20843b4837f09d1 0x206c02e804a80fb 0x1f4206840b0e66))) (q (q (w 0x1ae426c807b0fb2 0x12e11786d50706 0x2e2c1e081bd03ed 0x8943ee405d8006) (w 0x3c00d844100ba 0x1640a4407b80be 0x1b74253807d00f2 0x3c03b87d905a6)) (q (w 0x12c16e40598fba 0x16403780790206 0x3c02f82d300f6 0x334c0a240438086) (w 0xcd4111404b8fce 0xce401987e106c2 0xe0c4a087c50fd2 0x1f9c0a285f70016))))) (q (q (q (q (w 0x1804117888f0fba 0x12c007400b801e 0x13a41158c908067 0x1f7401987e7081a) (w 0x3c00580230fb2 0xce07d800b8086 0x10e3ee833f0151 0x32c03a8cd90011)) (q (w 0x17dc02480428097 0x166005800f0c2e 0xdfc5c7874907b9 0x3c3f3875f1152) (w 0x2c02c800f0c2e 0x17d431440598fba 0x1f6c021879105be 0x124021c7c50966))) (q (q (w 0xcc02c800f0c2e 0x2122024c7dd0016 0x1f64202810501b6 0x7341ee86b90012) (w 0x10c1bf83831762 0x16401987e70ebe 0x124005800f0c2e 0x1943d8400b8fba)) (q (w 0x1462019c00b0002 0x132441380090082 0x2ec438f84cb1506 0x10e00d80418212) (w 0x245c19080f90385 0x15dc23f82850a12 0x16bc0e5834b0a82 0xe842fb87e90206)))) (q (q (q (w 0x104c21a83ed017a 0x3ec03b87df0fb2 0x1cdc00d875b0ef2 0x8bc36482c90c96) (w 0x1d0c18980430f22 0x1263f387c509ea 0x10b421c84630d41 0x704108405981b6)) (q (w 0x140448b858d02de 0xdbc1428343085a 0x2d9408580b90a82 0x1f645d080690826) (w 0x6c3ef807300b2 0x1f1427a87370ef2 0x1d7c03083830d72 0x1c5a02fc7e70b5e))) (q (q (w 0x79c10a8159049e 0x1804270829f1226 0x15dc2a2805f0c2e 0x40c2d7847f08fa) (w 0x1842fb87e90152 0xc4c02187910092 0xb243a1867b0c96 0x1f143f3875f09ea)) (q (w 0x6c3ad800f0066 0x122402040438016 0x36c52740418036 0x17d402e824d0e82) (w 0x11c61787e90882 0x6c3e287db0f22 0x8bc36a80b500bb 0x10c00782d30e86)))))) (q (q (q (w 0x196209838e80bf 0x1f9c007803f00bd 0x1f7c032877880bf 0x6c1df80658fb6) (w 0x2c00780230fb2 0x2b1a034c04300be 0x1f6c3c8808f185e 0xcc01180690f8a)) (q (w 0xb4c3a1800f00be 0x1ecc3bc40338086 0x4ec05c80698fb6 0x2ec43ec8009020a) (w 0x1b2400d83bf046a 0x3c0198617045e 0x1f82005c00b0086 0x1fa42fa829f0556))) (q (w 0x1f6c3c88047185e 0x250436a800b0f8a 0xe0c11787430c96 0x10c02f82d30592) (w 0xb8fce 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523767),(5,136351925035040),(6,10537345070),(7,1523894),(8,846816881224093536158010777622),(9,5111736737222575637974482659049496),(10,1139532211961094177),(11,1761313),(13,1966266),(15,837770145065492526),(16,8523359635189950996526),(17,69521278376633501658013743),(18,1121499123834839191),(19,616563661100768457776663314547),(20,76473745654668521614262319),(21,9335174030110903509175),(23,7932937721840910884910),(24,136901479833734),(26,1121519464799674401),(28,1040433780786077810),(29,12323433967410943746162),(31,15503646766),(32,1013430325165351069),(34,9187564032779745599534),(35,119857236893723),(36,74961702837330763387396142),(37,986388933976924294),(38,69520097640877802478526511),(39,80273946492974),(40,13872514559911175979096),(41,517972787194454103),(42,132503030603822),(43,9298140881437774766112),(44,569518614692836549241823191087),(46,517286691861251262092838215054228533960750),(49,8523364136586662584367),(50,8486484142196165337175),(52,103371201042080603333910550),(54,9731956782),(56,136904231567393),(63,82473171075118),(65,10268762158),(66,132502560841774),(71,8634112174271495274543),(72,6937198172229635205717515674771478),(73,100615112966190),(74,100615851130926),(76,74961924054142260064706606),(78,5132066189152294008878099034480755),(79,5755897620184879816751),(81,1121514517198987417),(82,1085491219885908082),(83,12618253056488432738391),(86,296761785104262134830914751935056557793395),(87,91277847348960285098778641),(88,8043748798918967836787),(89,4462655056206179551408873255616652),(90,12282208302),(99,102814136262769),(103,12282028078),(105,8634058128873051021371),(106,1035946124077326383),(111,7896026203352466604166),(113,31608697295080418924138855075098418329493780447238),(114,14429692049),(117,85772108693537),(120,623994626214584628575316222166),(125,15503671342),(129,138550948626493),(139,132503030833198),(147,517967839459205205),(153,123155637452833),(154,104576695600647841765367834),(155,84672462856327),(156,1135039062526869536),(161,102815948431406),(162,1035928528602734689),(163,623996741243946148984655372313),(174,12618090917005437362198),(178,623996741244247920398138277975),(181,100616656707630),(182,76171514199764864320847987),(185,1360184397399375886),(186,127005875298350),(188,69822329095781459772366963),(189,554663030919910800977254080536),(190,1035920284480225327),(192,76171219020307545581469743),(195,8892371074009248358446),(201,69521278227975674916429849),(204,47834259308566),(208,623987975351319948190739185696),(210,8264825971336050040848),(214,132502762119214),(215,1794162),(217,102815813951534),(220,623997044324487282064853655598),(221,6937208072120736654353789046415415),(223,7140032177227444083076540836536352),(234,1121528813870252205),(235,9298276037814301646908),(237,9298140883638408863804),(241,1360113478899417102),(244,108207494967663784778072111),(246,58829979648070),(247,94019452526638),(248,96768433111086),(251,93469629595694),(260,53332488224785),(274,1117019163707097185),(275,13577938674006771957840),(276,15533140412437671641110),(279,428),(280,136904298946705),(281,1035946121862733958),(282,132506252402845),(283,56826413423925238221193362),(284,13356478657134496407594),(286,136905372737693),(288,123159598211216),(291,119303521927200),(292,1121523862846480534),(294,1053962173934362650),(298,12282208401),(300,1121523313090437166),(302,6936868843000473018281953585455155),(303,1396146674501828646),(306,1396146124410372118),(307,104580126879701933228777498),(311,1015922),(312,1121499123901980838),(313,1121496924475826326),(315,544988887400054809),(324,1925234),(331,14429937710),(332,100615649869962),(333,3449203),(335,128655343083563),(343,544988887400505376),(345,517964540790104090),(346,5111721881941108215357835066400800),(356,432),(359,103916399558813),(361,413),(363,12986944724889504055321),(373,59488003666212613389503346504907972711),(377,240187873967672305668554113030),(395,563003285842837578),(396,8486326530504804843567),(405,5111783787106089062127956420378739),(409,4612231017210728636476),(412,128658296430691),(415,138548934877277),(418,2072690),(422,100953940049995807583232080),(427,563008783400542234),(428,13872514559911175979064),(429,123155772538913),(431,100065759387671),(433,1504317181688242190),(440,309521584070644009649404862496),(444,420),(449,424),(453,58830046847058),(455,517970588104065111),(456,9187564043226314358928),(458,5050894460773731803735194545209366),(463,842267148361449518),(465,4243233078744349106190),(472,1121514516997644435),(474,120406322323590),(476,132505111232683),(477,9187316318854703898670),(479,132506251927705),(480,9597673518),(481,69521278376613707965841523),(489,63779392733266),(490,53332488618016),(491,563016481593065532),(492,563012083009323025),(498,871585958027008451779867836448),(499,84672194420870),(507,9187559539076595622088),(508,9187523502031762809013),(509,103915459821614),(513,563003285842427921),(516,103372345069028722682322966),(520,136904298659993),(530,75262421235833074935398429),(534,569508639874070957905364803631),(535,8523413684433464639535),(546,9150598488137800417432),(548,792727003308638254),(553,1558296054712647754),(556,66527433523256),(557,828762946549137454),(558,9187564044321865908271),(562,1040432130646196270),(565,1837521980388278297),(569,1135026959375073312),(577,842268247806033966),(578,136905372737755),(581,126456119320623),(589,84672462807086),(590,8486466123397393989648),(591,139103321661585),(592,123155772473377),(593,1135028616763613340),(594,623997044324487282064853745711),(596,76170222544830296958304288),(597,9297861653862831292448),(599,4243233078744013266991),(601,119857237205085),(609,84672664100910),(611,129665780637790831972638742),(615,132501419991086),(618,8486322022506594091054),(620,8043483056850581782560),(623,10067525766),(624,15705333875),(635,517973337956999210),(638,127005002620974),(639,11142315338119445266446),(647,648596970684858415),(648,132506252443793),(657,846818694760842776950768074774),(659,114905475416096),(660,9150666051479267508390),(664,8634112154473641828406),(670,10067435566),(671,9664061455),(680,704545),(707,1711436585662906428),(712,13577884581334025592879),(723,9298280537014675341427),(725,75263934278735716830085235),(757,9298280537012527595635),(761,7651205213),(771,76171514199764863985320051),(779,1040433780785995891),(780,1135044009322422387),(784,76171514199764863649734771),(790,1121528813870080169),(794,1053968764359983142),(797,104580053358461655569883162),(800,224851335921670),(810,9298280537015010918515),(821,9150404784419448447030),(824,123155504037921),(829,3547439),(830,111834272426527470155358258),(834,8634112177563386011744),(837,3449175),(838,3547447),(848,6863013045421294633075),(852,9150548930945954291766),(857,1135041810500395123),(860,3481935),(861,3514703),(868,3514711),(874,3514715),(886,111829881547431942942285874),(889,3481959),(907,1040455773099180166),(909,1135030266030686301),(921,9150593986729276547159),(925,3449191),(934,1085495068377948360),(938,871585959134110364018242494496),(941,132506252435609),(957,1117015867252736089),(979,1053968771273375758),(991,1135030815786868892),(1001,1504261105521393678),(1016,9298280541962477576307),(1023,123709018407069),(1025,14429905050),(1042,136351656902713),(1043,14698127495),(1079,118209782169742),(1086,118210050842758),(1091,14429667481),(1095,3514721),(1097,3449143),(1108,14698111110),(1120,10335903790),(1123,12550611091),(1128,12550627462),(1141,972895731307700371),(1154,12550070355),(1158,12765709902292852490266),(1164,12282282131),(1167,12349530259),(1178,13651153631026661179442),(1182,13208332681418425950255),(1184,3481963),(1189,1008927826593251472),(1209,132506252378321),(1210,9597706286),(1212,10335953035),(1225,1532018),(1232,1121520016703504534),(1250,1035946675981140168),(1253,1121530462130856089),(1256,1121520017039089872),(1264,1044962122311319752),(1271,1121528814205984976),(1273,118210855911559),(1284,12282159242),(1290,981886983818403975),(1315,1261591),(1317,9187564043226314358984),(1320,136905372737756),(1342,1040455773099180175),(1349,9298244509318174744777),(1354,1121523315238314134),(1365,12322888965331752198158),(1396,12282183827),(1403,1121528813870399686),(1407,12282175630),(1418,12550643854),(1439,14429937811),(1448,127008760782983),(1453,1121528813870399654),(1458,1504258906229702670),(1465,131955691233424),(1479,12282183833),(1487,9298172442927037055132),(1488,15436791879),(1496,12282208403),(1515,56826413423925238221193367),(1539,10268844167),(1541,12322888965331752443921),(1552,131951059410991),(1558,9664602193),(1571,10537279627),(1577,123709554925713),(1607,1121528813870096557),(1641,12282110087),(1644,14698340499),(1647,1085497259615461425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526919 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xce00080b50f61 0x1d0c36a804900b9 0x514169822f0fba 0x1ec406787e701f6) (w 0x19c2019c0330002 0x209c4548041171e 0x10600087b104aa 0x1f7c0bc81050a1d)) (q (w 0x302c0658b8f15fe 0x2ec42a887dd0ce2 0x43d882550ebe 0x2e430b84de8087) (w 0x10c1df806900ca 0x8bc35d86c90082 0x2ec42a8801b0fce 0x400587b10066))) (q (q (w 0x1ec40bc80088083 0x122c00440438002 0x2bfc01e84a119a6 0x43d8835b171e) (w 0x1c6c15987da8093 0x56427f87e10bea 0x1544021804b1232 0x3d406584a119a6)) (q (w 0x2e3c57f803d00b6 0x19ec00087b106b6 0x2c3e280330592 0xcc00580490082) (w 0xf5c40340438082 0x127c23481030566 0x3d401e850f0a22 0x6c3ad8b8f15fe)))) (q (q (q (w 0x400587b10aa2 0xce02180410066 0x11143df8cd90769 0x5c2888397002a) (w 0x3ac00d80010f62 0x10c020800b0066 0x28543ad80ea802b 0x6c06b8cd30276)) (q (w 0x1f9a019c0010f62 0x1040218033002a 0x7c04a400b8016 0x2aac3c04015801e) (w 0x5743c040338eae 0x131c117403d8efa 0x9044a580b28083 0xdc0ab81d5191e))) (q (q (w 0x2a540b881410492 0x10b435081050a2a 0x6c07280db0012 0x69424e40379762) (w 0xdfc16b80328087 0x24623804300c2 0xe0c35c82d30dba 0x10b405c87dd0fb2)) (q (w 0x169a019c0371762 0x27bc30c82410886 0xe4427085390bea 0xcc28a8009188e) (w 0x8f40388031006e 0x3c5d8800b0036 0x35c0264033802a 0x3c5d880330c2e))))) (q (q (q (q (w 0xbac3cd4015802a 0x109420280090f32 0x68400984ab0936 0x7c2fb86011152) (w 0x1c406584cf01c2 0xe0c37982910822 0x3c12c801b0146 0x4a019c00b002a)) (q (w 0x16b438d81030b0e 0x136420289cb013a 0x38416987430066 0x32c1398275099e) (w 0x104412c80a300e2 0x5400782910036 0xa4420887dd0016 0xba009c00b001e))) (q (q (w 0x7e00f80db0466 0xdbc04280550771 0x103c16b84d90067 0x1b74258801b02f6) (w 0xcc15a403785a6 0x6c01b85f70952 0x1c400f87d90962 0x2c00a800f0962)) (q (w 0x112009c7dd0026 0xec4475815712e6 0xeec00d802f0852 0x6a00fc00b001e) (w 0xbe009800b090a 0x1f6c02381350fd1 0x54019c7c50f22 0x7c11786d50fb2)))) (q (q (q (w 0x1f1201bc02f0026 0xdc021c5f501a6 0x4c00f802f002a 0xcc3ec401381f6) (w 0x1b542fa86010046 0x35402c401f845e 0x160c19f8526805f 0x2e8427585010bee)) (q (w 0x14cc11c8545005e 0x1f7c14f83390fc2 0x2504379801b0fba 0x4c00a801f0706) (w 0x9c4d0401f801e 0x9e007800b01b6 0x2d940f1854519bd 0x14fc5d084f709d6))) (q (q (w 0x1f7c14f83390fc2 0x1ae4164867b0036 0x9c3ec83830de6 0x2c00f82310c02) (w 0x10c019401f8026 0x7c01180278fb2 0x4c00a822f0daa 0x1b54013401f801e)) (q (w 0x1c42428023845e 0x6c005801f002e 0x16c0b9401f802a 0x36c33d886f0656) (w 0xb240ac88a907f2 0x13845ad8af702da 0x145400986010bee 0x6c00f800b0c2e)))))) (q (q (q (q (q (w 0x12cc123863a8027 0x1f143ee87db008e 0x4c06d822f0daa 0x1882013c015001e) (w 0x9c01589a10852 0x4c00d802301b6 0x2c00a801f001e 0x181c251874c8027)) (q (w 0x1c4528802b090a 0x7c28a80130f62 0x6c000800b002a 0x4fa009c1af0017) (w 0x1f740a28cd30076 0xe0c35c80130fce 0x36c00ac00b001e 0x29c00a401f801e))) (q (q (w 0x1b243f387dd0fbe 0x5600f87d9045e 0x2d412a80a5011d 0x4c00d80150512) (w 0x9ba00ac00f0016 0x1e4402387e106ae 0x7e14487c50fb6 0x560058013002a)) (q (w 0x1f9c3ee833f055d 0x1fa4201875e8047 0xd1412a87dd0fb6 0x9e007800b0026) (w 0xae007803f0029 0x11cc01180630fb1 0x5400583450fba 0xac0138013001e)))) (q (q (q (w 0x1aec1b187fe8047 0x1f8429f822f013e 0x1f1401c80fb0fb6 0xa241a28a8b035e) (w 0x5400d8023001e 0x2bc3e940158016 0x8bc16486bb0cf6 0x1f6c3f0875f0a7e)) (q (w 0x4c05a82550f8a 0x400a87b10512 0x4c00f40018016 0x11a000c0010016) (w 0x1b543af890d04aa 0x17cc3e2822f0412 0x1f6c19883450fd2 0x3c14487e1035e))) (q (q (w 0x403887dd0016 0x8f4005801e801f 0x6bc00d8001001e 0x2e2fc80018016) (w 0x2007c6050001 0x45400040138c06 0x6e0888000802b 0x200fc1070001)) (q (w 0xaec0004023821a 0xae4c98000804f 0x2017c1430001 0xab400040338366) (w 0xe60d88000806f 0x201dc2d10001 0x2344000403f918e 0x11648280008087))))) (q (q (q (q (w 0x2023cb150001 0x8dc000404997ae 0x13659f80008097 0x202ac4830001) (w 0xb3c00040598c5a 0x17e138800080bb 0x2012c0250001 0xe7c000406190fa)) (q (w 0x19614b800080c7 0x2034c0990001 0x31c00040218042 0xa3c0b5805e8003) (w 0x1f0c335859680df 0x88432040718a62 0x55c145805e80e7 0x1be037802f03de))) (q (q (w 0x1d641083711045 0xc5c38d800d0375 0x1c403a83310716 0x6fc2b787db074e) (w 0x1b7434587d90016 0x4c1bc829b05a6 0xe9c12e400d80ca 0x202c03bc2f70dda)) (q (w 0x343db88090ff6 0x1f641bc868b0536 0x36032800f0026 0x2e4041803f00fd) (w 0x1ec40a380410ef2 0x14a03cc0650fb2 0x2c03c8733096a 0x4c00687e10fb2)))) (q (q (q (w 0x1fea006c00f00ca 0xa6c006880900ee 0x1f843d883790d16 0x1943ec800f0026) (w 0xf040a0400d8056 0x24a029c22501ae 0x14e029801b0046 0xe3c27585d707a5)) (q (w 0xac26986f3074e 0xbdc3fd880b0706 0x4c03bc7ed1012 0x19400780531022) (w 0x103c0c9400d801a 0x18c02784d480a7 0x4ec05c803d018a 0x8bc36487d900a6))) (q (q (w 0x13e015800f00ca 0xac01ec0530079 0xf0426181410172 0x1f64117804f0d92) (w 0xf2027c00f00ca 0x1d8a031c0b90192 0xacc1bf877d180e 0x10c005871b07aa)) (q (w 0x3d400787d900a6 0xac032804f003e 0xc4409380e2809f 0x1b5406180bf0182) (w 0x6640f6838b0d76 0xe3c405822f0d0a 0x1fec3db8013074e 0xac03cc80905ee))))))) (q (q (q (q (q (q (w 0x342ea800f009e 0x14f2027c0650fb2 0x1b24099804300c6 0x1f642ea8079045e) (w 0x13c007802b00ca 0x1bc14c404f801a 0x247c22d40338066 0xa4402b87d880df)) (q (w 0x15e007806500de 0x7dc0ac8ba10c69 0x1f72037c06512ea 0x2c019806f00ae) (w 0x3402780130056 0x194009824c8067 0xcc015805781ea 0xc43384033801e))) (q (q (w 0x13c0198035019e 0xdbc1a6400d801a 0x1aec03284cd027a 0x102018c013045e) (w 0x15c0188405148e 0x19400787d9001a 0xd5c3f4400d8056 0xc63f087db0f22)) (q (w 0x1f8c3f483d90ebd 0xccc3ed40338fc2 0x24d201ac7e90fba 0x1122022c7e9008a) (w 0x292c19580490142 0x75464781170c32 0x13840dc805902ae 0x34009800b0056)))) (q (q (q (w 0x15e034802a809f 0x15a02cc00d005e 0x12409d406982aa 0x97c3d8405d80ba) (w 0x12c10a803f104a 0x5640eb82bd004e 0x13841bc88930a52 0x8400581510026)) (q (w 0xac006805900ca 0x2202cc00d00d2 0x6c006802f09fa 0x16402b801b8046) (w 0x1b402a4023801a 0x15e007813880ab 0x1665b984330b55 0x17b405c84090fb5))) (q (q (w 0xa5402c86b3015a 0xfec4ba8009007e 0x8bc364800f006e 0x2c27e805700ba) (w 0xbc00d80550046 0x194010815502a2 0xd7c1324023801a 0x12c10a803f0f62)) (q (w 0x5644498023004e 0x4c270871706f2 0xbc00d84fd0fb2 0x34032802102aa) (w 0xec01f80ea8047 0x4ec46080490012 0x6c27e80550046 0x340108155005e))))) (q (q (q (q (w 0xd2011c02b00ca 0x8540224035857a 0xa6c0058035004e 0x76a01ac7d906f2) (w 0x116201bc2bd0076 0x278412f85010d52 0x209401b8027042a 0x1a3401a8a8b007e)) (q (w 0x3c270800b0592 0x7c40ac87e70026 0x194010802f022e 0x6c02781870012) (w 0x840aa8151035a 0xac0118065001a 0x4c2708a7c8037 0x194010802f08ca))) (q (q (w 0xac006801b02ea 0x5f40a985ea801b 0x1fa200dc05f08ba 0x143a010c7e700a2) (w 0x8e09e813b0032 0x202a017c00b00ad 0x1ac09e4035895e 0x11600087e2806f)) (q (w 0x63f180010279 0x154400b80110fb9 0x1b24000803f0ef2 0x3c09d80b9045e) (w 0x301c0214001805e 0x4600f84a106b6 0xe52000c02f0002 0xce40f481630a02)))) (q (q (q (w 0x1292017c7b10fbe 0x11aa014c00d0052 0x1de413282fb00e6 0x1f7c19c8163127a) (w 0xb241bc868d0e76 0x3343ee87b10fb6 0x138401483c30172 0x34004802d0026)) (q (w 0x23a016c00f0002 0x25e400984e10722 0x34007802d0012 0xbcc229402d8002) (w 0xddc1c783a708de 0x1e043be878b0186 0x14c01e83e50eea 0x8bc44786d50d92))) (q (q (w 0x1edc01a8808807b 0x1384014800b007a 0x1343ec800f0026 0x34016808d007e) (w 0x9dc3bc402d8002 0x1d54072871b0fce 0x2c443822f111e 0xd63ee802d001e)) (q (w 0xf600581810e2d 0x1c418b84af1039 0x1f6c1d380750662 0xf43ee83790536) (w 0x138401a87d90016 0x15bc006800f0026 0x2c2016c02d0002 0xd600280d913e6)))))) (q (q (q (q (q (w 0x10e3ec877b02c9 0xc0218c070045 0xd600780348093 0x8bc36480630275) (w 0x3c27080010052 0xb400980350fb2 0x2c00780350092 0x502014c02d001a)) (q (w 0x5b45a880430192 0xd43ec84af1012 0x1384405800b001e 0xb401487b70026) (w 0x1d52014c001001a 0x1dc408402d971e 0x10e4018028806b 0x1c6c2c485270fb9))) (q (q (w 0x9c01d81d103b2 0x9450481570072 0xc6410a867c804b 0xa3c1bc829b004a) (w 0x340b6801b0516 0x4c007800b09c2 0x6e02180010052 0x2429189790ea9)) (q (w 0x2e406580d10ef6 0x4ec117888f0d92 0x3c00580430036 0x5b43d3401b8052) (w 0x223c016402589c2 0x945a88035045e 0x50402d801d0162 0x6c00280d7026e)))) (q (q (q (w 0x4c270800f0016 0x1f82002c0010052 0x1b543ee87db04ce 0x7c07a8013045e) (w 0x19c2002c005002a 0x200dc00900ce 0x138409d8019007a 0x1400b813d0026)) (q (w 0x2e3c00d4001801a 0x4f400c800115d2 0x3c3d380050276 0x5c09e805b0026) (w 0x60028011000a 0x2742002c4050451 0x10a432a85a716e6 0x1f8c61682268023))) (q (q (w 0x4428082d30e2a 0x2e401740118002 0xde4200839d0e76 0x2d6c3f88309138a) (w 0x421480110302 0xf9c006801309c2 0x16443f440118016 0xd643f340178fc2)) (q (w 0x13ec3ef40198fd2 0x6423a85010746 0x1fa429f87e10fb6 0x5c0c0800f0f22) (w 0x209416987150e6e 0x4c27083e70022 0x112008c00b001a 0x40088047046a))))) (q (q (q (w 0xe5c1fb401181be 0x10142668b9f0992 0xc1c21780910082 0x1f6411786c90f7e) (w 0x5c0028c52802f 0x138409d80b90016 0x40268379001e 0x440038023001a)) (q (w 0xca002c00d0026 0x3c04740079842 0x1384003816d0023 0x25e40034017801a) (w 0x14040788010800f 0x1f643f384130042 0xb4c39b84e10ef2 0x25e40058017000e))) (q (q (w 0x4c00280610012 0x14574800d0002 0xc011800c8003 0xf9a000c001006e) (w 0xe01f813b0192 0x3c022803d011d 0x32400984e1019a 0x2e3c09e803f0276)) (w 0x60008003001a 0x7c00a80f50061 0xac00980010016 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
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
  intro h32 h39 h55 h59 h61 h79 h80 h95 h96 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2526919 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4129,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1201,(R (R Z2221 u111 111) u123 123),(R u127 (R u125 Z3164 125) 127)⟩,⟨Z386,Z1403,Z2354,Z3561⟩,⟨(R Z640 u15 15),Z1780,Z2647,Z3803⟩,⟨(R Z969 u81 81),(R u39 Z2021 39),Z2904,Z3934⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4160,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1251,Z2250,Z3222⟩,⟨(R u65 Z443 65),Z1455,Z2379,Z3620⟩,⟨Z687,(R u98 Z1838 98),Z2691,Z3833⟩,⟨Z1037,Z2067,Z2946,Z3960⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1299 18),Z2270,Z3327⟩,⟨Z528,Z1507,Z2459,Z3716⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R Z1901 u97 97) u103 103),(R u125 Z2744 125),Z3868⟩,⟨Z1076,(R Z2114 u97 97),Z2992,Z4048⟩⟩,⟨⟨(R u39 Z310 39),(R Z1364 u59 59),Z2320,Z3488⟩,⟨Z565,(R u63 Z1571 63),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3760⟩,⟨Z934,(R u98 Z1950 98),Z2793,Z3907⟩,⟨(R Z1151 u55 55),(R u98 Z2161 98),Z3111,(R (R Z4074 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4135,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1214,Z2227,Z3177⟩,⟨(R Z404 u80 80),Z1423,Z2359,Z3577⟩,⟨(R u79 Z648 79),(R (R Z1795 u97 97) u103 103),Z2655,Z3809⟩,⟨(R u18 Z983 18),Z2031,(R (R Z2909 u119 119) u128 128),Z3938⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4164,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1264,Z2255,(R u63 Z3246 63)⟩,⟨(R u65 Z450 65),(R Z1471 u61 61),(R u63 (R u39 Z2390 39) 63),Z3639⟩,⟨(R Z718 u80 80),Z1852,(R Z2699 u114 114),Z3840⟩,⟨(R Z1044 u17 17),Z2077,(R u125 Z2957 125),Z4028⟩⟩,⟨⟨Z244,(R u82 Z1323 82),Z2276,Z3337⟩,⟨(R u79 Z543 79),Z1519,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3722⟩,⟨Z795,(R u34 Z1910 34),Z2756,Z3880⟩,⟨(R u18 Z1094 18),(R u34 Z2122 34),Z3004,Z4055⟩⟩,⟨⟨Z329,Z1370,Z2329,Z3495⟩,⟨Z607,(R u98 Z1735 98),Z2610,Z3773⟩,⟨(R Z938 u17 17),(R (R u39 Z1982 39) u55 55),(R Z2802 u114 114),Z3913⟩,⟨Z1156,Z2179,(R (R Z3118 u123 123) u128 128),(R (R Z4078 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4139,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1229 u96 96),Z2232,Z3197⟩,⟨(R u1 Z420 1),Z1430,Z2369,Z3589⟩,⟨(R u79 Z658 79),(R u34 Z1810 34),(R Z2671 u50 50),Z3817⟩,⟨(R u82 Z1000 82),Z2054,Z2920,(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z207 1),Z1274,Z2259,(R u63 Z3267 63)⟩,⟨Z497,(R u125 Z1482 125),Z2435,Z3670⟩,⟨Z722,(R u39 Z1866 39),(R (R Z2721 u55 55) u61 61),Z3848⟩,⟨Z1057,(R Z2089 u33 33),Z2968,(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨Z282,(R u82 Z1331 82),Z2294,Z3392⟩,⟨(R u79 Z550 79),Z1534,Z2488,Z3737⟩,⟨(R u82 Z906 82),(R u34 Z1922 34),Z2767,Z3884⟩,⟨(R u82 Z1113 82),(R u98 Z2145 98),(R Z3016 u114 114),Z4061⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1389 u95 95) u123 123),Z2333,Z3536⟩,⟨(R Z614 u80 80),Z1746,(R (R Z2620 u55 55) u59 59),Z3787⟩,⟨Z952,(R u39 Z2013 39),Z2871,Z3917⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2195 u59 59),(R Z3123 u128 128),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4155,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1242,Z2240,(R Z3201 u61 61)⟩,⟨(R u65 Z434 65),(R Z1443 u96 96),Z2375,Z3596⟩,⟨Z671,(R u98 Z1827 98),Z2680,Z3828⟩,⟨(R u82 Z1011 82),(R Z2059 u103 103),(R (R Z2934 u59 59) u61 61),Z3955⟩⟩,⟨⟨(R u65 Z225 65),(R Z1286 u81 81),Z2266,Z3317⟩,⟨Z512,(R u125 Z1493 125),Z2450,Z3684⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1886,(R u125 Z2731 125),Z3860⟩,⟨(R Z1071 u81 81),Z2102,Z2977,Z4044⟩⟩,⟨⟨(R Z296 u66 66),Z1342,(R Z2302 u61 61),Z3470⟩,⟨(R u79 Z556 79),(R Z1549 u96 96),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3745⟩,⟨Z917,(R u98 Z1942 98),(R Z2779 u50 50),Z3896⟩,⟨(R u82 Z1120 82),(R u98 Z2154 98),(R Z3092 u59 59),(R (R Z4068 u32 32) u96 96)⟩⟩,⟨⟨Z362,Z1394,Z2343,Z3542⟩,⟨Z626,(R u39 Z1764 39),(R (R Z2641 u119 119) u123 123),Z3794⟩,⟨Z963,(R u39 Z2017 39),(R Z2883 u55 55),(R (R Z3925 u32 32) u96 96)⟩,⟨Z1182,Z2205,(R u127 (R u125 Z3154 125) 127),Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4130,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1204 u32 32),(R (R Z2222 u111 111) u123 123),(R u127 (R u125 Z3165 125) 127)⟩,⟨(R Z400 u80 80),Z1404,Z2356,Z3572⟩,⟨(R u79 Z645 79),Z1781,Z2652,Z3805⟩,⟨(R u18 Z972 18),Z2025,(R (R Z2906 u119 119) u128 128),Z3935⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4161,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1254,Z2252,(R Z3229 u128 128)⟩,⟨(R u65 Z446 65),Z1464,Z2380,Z3632⟩,⟨Z691,(R u98 Z1839 98),Z2693,Z3835⟩,⟨Z1038,Z2070,Z2948,Z4017⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1303 18),Z2271,Z3328⟩,⟨Z532,Z1508,Z2460,Z3718⟩,⟨Z788,(R (R Z1904 u97 97) u103 103),(R Z2749 u119 119),Z3873⟩,⟨(R u18 Z1083 18),(R Z2115 u97 97),Z2994,Z4049⟩⟩,⟨⟨(R u39 Z316 39),(R Z1366 u59 59),(R u125 Z2321 125),Z3489⟩,⟨Z569,(R u34 Z1719 34),Z2594,Z3762⟩,⟨Z935,(R u39 Z1962 39),Z2794,Z3908⟩,⟨(R Z1153 u55 55),(R u98 Z2163 98),Z3112,(R (R Z4075 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4136,Z88,Z88⟩,Z1215,Z2228,Z3194⟩,⟨(R Z405 u80 80),Z1424,Z2365,Z3578⟩,⟨Z652,(R u34 Z1800 34),Z2656,Z3810⟩,⟨(R u18 Z985 18),Z2051,(R (R Z2910 u119 119) u128 128),Z3939⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4165,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1265,Z2256,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R u65 Z452 65),(R Z1473 u61 61),(R u63 Z2394 63),Z3641⟩,⟨(R Z719 u80 80),(R u39 Z1854 39),Z2700,Z3842⟩,⟨Z1051,Z2080,(R Z2962 u123 123),Z4031⟩⟩,⟨⟨Z276,(R u82 Z1325 82),Z2281,Z3339⟩,⟨(R u79 Z544 79),Z1520,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3725⟩,⟨(R (R Z798 u15 15) u32 32),(R u34 Z1911 34),Z2757,Z3881⟩,⟨(R u82 Z1103 82),(R u34 Z2125 34),Z3007,Z4056⟩⟩,⟨⟨(R u79 Z331 79),Z1375,Z2330,Z3496⟩,⟨Z611,(R u98 Z1736 98),(R (R Z2615 u55 55) u59 59),Z3774⟩,⟨Z948,(R (R u39 Z1983 39) u55 55),(R Z2804 u114 114),Z3914⟩,⟨Z1158,Z2185,(R (R Z3119 u123 123) u128 128),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4140,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1234 u96 96),Z2233,(R Z3198 u61 61)⟩,⟨(R u1 Z421 1),Z1436,Z2370,Z3591⟩,⟨(R u79 Z659 79),(R u34 Z1811 34),(R Z2673 u50 50),Z3823⟩,⟨(R u82 Z1007 82),Z2055,Z2922,Z3950⟩⟩,⟨⟨(R u1 Z211 1),Z1277,Z2261,(R u63 Z3269 63)⟩,⟨(R Z509 u66 66),(R u125 Z1483 125),Z2446,Z3680⟩,⟨(R Z723 u80 80),(R u39 Z1867 39),(R (R Z2722 u55 55) u61 61),Z3849⟩,⟨Z1063,Z2091,Z2969,Z4039⟩⟩,⟨⟨Z287,(R u82 Z1332 82),(R Z2297 u61 61),Z3441⟩,⟨(R u79 Z551 79),Z1535,Z2499,Z3738⟩,⟨(R u82 Z907 82),(R u98 Z1932 98),Z2768,Z3885⟩,⟨(R u82 Z1114 82),(R u98 Z2148 98),(R Z3017 u114 114),Z4062⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z1390 u95 95) u123 123),Z2335,Z3538⟩,⟨(R Z616 u80 80),(R u39 Z1751 39),Z2623,Z3789⟩,⟨Z960,(R u39 Z2014 39),Z2872,Z3918⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2196 u59 59),(R u127 (R u125 Z3151 125) 127),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4156,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1245,Z2241,(R u125 Z3208 125)⟩,⟨(R u65 Z437 65),(R Z1445 u96 96),Z2376,Z3601⟩,⟨Z674,(R u98 Z1828 98),Z2681,Z3829⟩,⟨Z1023,(R Z2060 u103 103),(R (R Z2935 u59 59) u61 61),Z3956⟩⟩,⟨⟨(R u65 Z226 65),Z1288,Z2267,Z3318⟩,⟨Z515,(R Z1494 u95 95),Z2453,Z3686⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1887,Z2733,Z3861⟩,⟨(R Z1072 u81 81),Z2103,Z2978,Z4045⟩⟩,⟨⟨Z300,Z1344,(R u125 Z2308 125),Z3471⟩,⟨(R u79 Z557 79),(R Z1550 u96 96),Z2525,Z3756⟩,⟨Z922,(R u98 Z1943 98),Z2781,Z3901⟩,⟨Z1126,(R u98 Z2157 98),(R Z3093 u59 59),(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨Z373,Z1397,Z2345,Z3543⟩,⟨Z628,(R u39 Z1765 39),(R (R Z2642 u119 119) u123 123),Z3799⟩,⟨(R Z964 u81 81),(R u39 Z2018 39),(R Z2884 u55 55),Z3929⟩,⟨Z1186,(R (R Z2217 u111 111) u123 123),(R u127 (R u125 Z3161 125) 127),Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4131,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1211,Z2223,(R u127 (R u125 Z3166 125) 127)⟩,⟨(R Z401 u80 80),Z1410,Z2357,Z3574⟩,⟨(R u79 Z646 79),Z1792,Z2653,Z3806⟩,⟨(R u18 Z974 18),Z2026,(R (R Z2907 u119 119) u128 128),Z3936⟩⟩,⟨⟨⟨Z146,Z4162,Z146,Z146⟩,(R Z1256 u17 17),Z2253,(R u63 Z3235 63)⟩,⟨(R u65 Z447 65),(R Z1469 u61 61),(R u63 Z2385 63),Z3635⟩,⟨Z694,(R u98 Z1840 98),(R Z2696 u114 114),Z3837⟩,⟨Z1039,Z2074,(R u125 Z2955 125),(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1306 18),Z2273,Z3333⟩,⟨(R u79 Z539 79),Z1509,Z2472,Z3719⟩,⟨Z790,Z1905,Z2753,Z3874⟩,⟨(R u18 Z1087 18),(R Z2116 u97 97),Z2995,(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨(R u39 Z319 39),(R Z1367 u59 59),(R u125 Z2322 125),Z3491⟩,⟨Z572,(R u34 Z1720 34),Z2598,Z3763⟩,⟨Z936,(R u39 Z1971 39),Z2795,Z3909⟩,⟨(R Z1154 u55 55),Z2170,Z3113,(R (R Z4076 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4137,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1218,Z2229,Z3195⟩,⟨Z406,Z1428,Z2367,Z3579⟩,⟨(R u79 Z656 79),(R u34 Z1801 34),Z2664,Z3813⟩,⟨(R u82 Z997 82),Z2052,(R Z2911 u128 128),Z3944⟩⟩,⟨⟨⟨Z194,Z4166,Z194,Z194⟩,Z1267,Z2257,(R u63 Z3265 63)⟩,⟨Z455,(R u125 Z1480 125),(R u63 (R u39 Z2396 39) 63),Z3642⟩,⟨(R Z720 u80 80),(R u39 Z1855 39),Z2706,Z3845⟩,⟨Z1052,Z2083,Z2965,Z4032⟩⟩,⟨⟨Z277,(R u82 Z1328 82),Z2283,Z3341⟩,⟨(R u79 Z545 79),(R Z1526 u32 32),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3733⟩,⟨(R u18 Z890 18),(R u34 Z1916 34),Z2761,Z3882⟩,⟨(R u82 Z1107 82),(R u34 Z2128 34),(R Z3012 u114 114),Z4059⟩⟩,⟨⟨(R u79 Z334 79),Z1381,Z2331,Z3506⟩,⟨(R Z612 u80 80),(R u98 Z1739 98),(R (R Z2616 u55 55) u59 59),Z3784⟩,⟨Z950,(R (R u39 Z1984 39) u55 55),(R Z2805 u114 114),Z3915⟩,⟨Z1161,(R Z2191 u59 59),(R (R Z3120 u123 123) u128 128),Z4115⟩⟩⟩,⟨⟨⟨⟨Z113,Z4153,Z113,Z113⟩,Z1235,Z2235,(R Z3199 u61 61)⟩,⟨(R u1 Z423 1),(R Z1441 u96 96),Z2371,Z3593⟩,⟨(R u79 Z660 79),(R u34 Z1813 34),Z2678,Z3826⟩,⟨(R u82 Z1008 82),Z2056,Z2932,Z3951⟩⟩,⟨⟨(R u1 Z212 1),(R Z1282 u81 81),Z2262,(R u63 Z3270 63)⟩,⟨(R Z510 u66 66),(R u125 Z1491 125),Z2448,Z3682⟩,⟨(R u79 Z761 79),(R u39 Z1868 39),(R (R Z2724 u55 55) u61 61),Z3854⟩,⟨Z1064,Z2093,Z2971,Z4040⟩⟩,⟨⟨Z289,Z1337,(R Z2299 u61 61),Z3458⟩,⟨Z554,Z1545,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3739⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),(R Z2776 u50 50),Z3886⟩,⟨(R u82 Z1115 82),(R u98 Z2151 98),Z3071,Z4063⟩⟩,⟨⟨Z353,(R (R Z1392 u95 95) u123 123),Z2339,Z3539⟩,⟨Z618,(R u39 Z1752 39),Z2630,Z3791⟩,⟨Z961,(R u39 Z2015 39),(R Z2880 u55 55),Z3923⟩,⟨(R (R Z1180 u95 95) u119 119),Z2198,(R u127 (R u125 Z3152 125) 127),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4157,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1247,Z2242,(R u125 Z3209 125)⟩,⟨(R u65 Z440 65),(R Z1446 u96 96),Z2377,Z3603⟩,⟨Z675,(R u98 Z1836 98),Z2682,Z3830⟩,⟨Z1025,Z2064,(R (R Z2938 u59 59) u61 61),Z3957⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1293 18),Z2268,Z3323⟩,⟨Z521,Z1500,Z2456,Z3688⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R Z1899 u97 97) u103 103),(R u125 Z2735 125),Z3863⟩,⟨(R Z1074 u81 81),Z2106,(R Z2989 u50 50),Z4046⟩⟩,⟨⟨(R u39 Z304 39),Z1355,Z2309,Z3472⟩,⟨Z558,(R u63 Z1566 63),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3758⟩,⟨Z924,(R u98 Z1944 98),Z2782,Z3902⟩,⟨Z1129,(R u98 Z2158 98),(R Z3094 u59 59),(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨Z374,Z1398,Z2348,Z3546⟩,⟨Z637,Z1766,(R (R Z2645 u119 119) u123 123),Z3800⟩,⟨(R Z966 u81 81),(R u39 Z2019 39),Z2897,Z3930⟩,⟨Z1189,(R (R Z2219 u111 111) u123 123),(R u127 (R u125 Z3162 125) 127),Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4132,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1212,Z2224,(R u125 Z3175 125)⟩,⟨(R Z403 u80 80),(R Z1420 u32 32),Z2358,Z3575⟩,⟨(R u79 Z647 79),(R (R Z1794 u97 97) u103 103),Z2654,Z3808⟩,⟨(R u18 Z981 18),Z2028,(R Z2908 u119 119),Z3937⟩⟩,⟨⟨⟨Z158,Z4163,Z158,Z158⟩,Z1262,Z2254,(R u63 Z3236 63)⟩,⟨(R u65 Z449 65),(R Z1470 u61 61),(R u63 Z2388 63),Z3637⟩,⟨Z704,(R u98 Z1841 98),(R Z2697 u114 114),Z3839⟩,⟨Z1043,Z2076,(R u125 Z2956 125),Z4024⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1316 82),Z2275,Z3335⟩,⟨Z541,Z1510,(R (R Z2482 u111 111) u128 128),Z3721⟩,⟨Z792,(R u34 Z1906 34),Z2755,Z3875⟩,⟨(R u18 Z1089 18),Z2117,Z3003,Z4054⟩⟩,⟨⟨(R u79 Z328 79),Z1369,(R Z2324 u111 111),Z3493⟩,⟨Z595,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2604,Z3765⟩,⟨Z937,(R (R u39 Z1979 39) u55 55),(R Z2801 u114 114),Z3912⟩,⟨(R Z1155 u55 55),Z2174,Z3117,(R (R Z4077 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4138,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1224,Z2230,Z3196⟩,⟨(R u1 Z417 1),Z1429,Z2368,Z3582⟩,⟨(R u79 Z657 79),(R u34 Z1802 34),Z2665,Z3816⟩,⟨(R u82 Z998 82),Z2053,Z2912,Z3945⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4167,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1273,Z2258,(R u63 Z3266 63)⟩,⟨Z486,Z1481,(R u63 (R u39 Z2399 39) 63),Z3661⟩,⟨(R Z721 u80 80),Z1860,Z2710,Z3847⟩,⟨Z1053,(R Z2088 u33 33),Z2966,Z4034⟩⟩,⟨⟨Z281,(R u82 Z1329 82),Z2285,Z3349⟩,⟨Z548,Z1532,(R (R Z2487 u80 80) u128 128),Z3735⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1917 34),Z2762,Z3883⟩,⟨(R u82 Z1109 82),(R u34 Z2134 34),(R Z3015 u114 114),Z4060⟩⟩,⟨⟨(R u79 Z340 79),(R Z1388 u95 95),Z2332,Z3524⟩,⟨(R Z613 u80 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2619 u55 55) u59 59),Z3786⟩,⟨Z951,Z2011,Z2859,Z3916⟩,⟨Z1167,(R Z2193 u59 59),(R (R Z3122 u123 123) u128 128),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4154,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1236,Z2236,(R Z3200 u61 61)⟩,⟨(R u1 Z424 1),(R Z1442 u96 96),Z2374,Z3595⟩,⟨Z669,(R u98 Z1826 98),Z2679,Z3827⟩,⟨(R u82 Z1009 82),Z2057,(R (R Z2933 u59 59) u61 61),Z3952⟩⟩,⟨⟨(R u65 Z221 65),(R Z1285 u81 81),Z2265,(R u63 Z3272 63)⟩,⟨(R Z511 u66 66),(R u125 Z1492 125),Z2449,Z3683⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R Z1877 u33 33),(R (R Z2726 u55 55) u61 61),Z3858⟩,⟨Z1065,Z2094,Z2972,Z4041⟩⟩,⟨⟨Z293,Z1341,(R Z2300 u61 61),Z3469⟩,⟨(R u79 Z555 79),Z1546,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3741⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1937 98),(R Z2778 u50 50),Z3895⟩,⟨(R u82 Z1119 82),(R u98 Z2152 98),Z3085,Z4064⟩⟩,⟨⟨Z361,(R (R Z1393 u95 95) u123 123),Z2341,Z3540⟩,⟨Z624,(R u39 Z1763 39),Z2636,Z3792⟩,⟨Z962,(R u39 Z2016 39),(R Z2881 u55 55),Z3924⟩,⟨(R (R Z1181 u95 95) u119 119),Z2200,(R u127 (R u125 Z3153 125) 127),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4158,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1248,Z2249,(R u125 Z3211 125)⟩,⟨(R u65 Z441 65),Z1447,Z2378,Z3613⟩,⟨Z681,(R u98 Z1837 98),Z2690,Z3831⟩,⟨Z1032,Z2065,(R u125 Z2944 125),Z3959⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1297 18),Z2269,Z3325⟩,⟨Z522,Z1506,Z2458,Z3697⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R Z1900 u97 97) u103 103),Z2736,Z3866⟩,⟨(R Z1075 u81 81),(R Z2111 u97 97),(R Z2991 u50 50),Z4047⟩⟩,⟨⟨(R u39 Z307 39),(R Z1363 u59 59),(R u125 Z2319 125),Z3473⟩,⟨Z562,(R u63 Z1568 63),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3759⟩,⟨Z926,(R u98 Z1948 98),Z2783,(R (R Z3903 u32 32) u96 96)⟩,⟨Z1135,(R u98 Z2160 98),(R Z3096 u59 59),(R (R Z4073 u32 32) u96 96)⟩⟩,⟨⟨Z383,Z1402,Z2349,Z3553⟩,⟨Z638,(R Z1770 u33 33),(R (R Z2646 u119 119) u123 123),Z3801⟩,⟨(R Z967 u81 81),(R u39 Z2020 39),Z2898,Z3931⟩,⟨Z1192,(R Z2220 u123 123),(R u127 (R u125 Z3163 125) 127),Z4128⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
