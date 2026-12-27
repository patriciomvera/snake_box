import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2209581 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14362001466) (lf 155655) (lf 155655)) (lf 7046766631) (lf 133604958691475) (lf 14020102025498824769596)) (node (lf 112710479126669) (lf 63225610018867) (lf 136903761928345) (lf 3506487)) (node (lf 5838659603) (lf 68723570860061) (lf 1612345848116297766) (lf 3441003)) (node (lf 2214813711) (lf 7181279307) (lf 64329148424243) (lf 133051108442136))) (node (node (node (lf 79187223900077411688054791) (lf 14362124374) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 58827831877675) (lf 16443416787) (lf 3227907)) (node (lf 9664848006) (lf 4094107701) (lf 14698496154) (lf 3293509)) (node (lf 101715094462613) (lf 12685090993) (lf 15638257865) (lf 3252619)) (node (lf 18143888220177) (lf 7315529805) (lf 66528306159701) (lf 138548935098396))) (node (node (node (lf 110511187435657) (lf 133055940280416) (lf 110511187435657) (lf 110511187435657)) (lf 7315267629) (lf 118761685926086) (lf 3391773)) (node (lf 1812127763) (lf 31339772698647) (lf 1843297) (lf 3473751)) (node (lf 3959644179) (lf 1630279) (lf 130307900334283) (lf 3473791)) (node (lf 811043) (lf 183623408467982) (lf 139104664330421) (lf 15704342563))) (node (node (node (lf 13624254603) (lf 138554706460786) (lf 13624254603) (lf 13624254603)) (lf 1360113478899417102) (lf 103972048106303450790821912) (lf 3162411)) (node (lf 1220629) (lf 16711622809) (lf 63229100089443) (lf 3514795)) (node (lf 85837127663781805736280084) (lf 5973286983) (lf 139104127639725) (lf 133050571571216)) (node (lf 56628003282983) (lf 1728595) (lf 136905641238713) (lf 15704342574)))) (node (node (node (node (lf 1335431) (lf 15435874362) (lf 1335431) (lf 1335431)) (lf 11879653543) (lf 133605361344659) (lf 16980541676)) (node (lf 25839664226315) (lf 63225610002451) (lf 9150593986187708924056) (lf 3440955)) (node (lf 47832446984199) (lf 12684992669) (lf 127558852821190) (lf 3244397)) (node (lf 1288047087359016974) (lf 99740291233316286277107722) (lf 1666395090623021106) (lf 10940022812))) (node (node (node (lf 10134610055) (lf 136353804124246) (lf 10134610055) (lf 10134610055)) (lf 58827831861259) (lf 16443416725) (lf 3350935)) (node (lf 82209907429036952849072140) (lf 12685058227) (lf 53332555817037) (lf 3342667)) (node (lf 119309428007061) (lf 581699) (lf 16712016073) (lf 3449251)) (node (lf 10805813401) (lf 15906480331) (lf 68727597867093) (lf 1335350))) (node (node (node (lf 1138699) (lf 15704342629) (lf 1138699) (lf 1138699)) (lf 11611234445) (lf 118211594469526) (lf 3440927)) (node (lf 5570256915) (lf 1396146674501730326) (lf 53332287299617) (lf 3359067)) (node (lf 6107389979) (lf 5839052807) (lf 129758144315562) (lf 85771570872336)) (node (lf 1859747) (lf 5436416017) (lf 1135041812513849524) (lf 16643981347))) (node (node (lf 11476885643) (lf 26941189365777) (lf 123709622509769) (lf 3440943)) (node (lf 117108525703317) (lf 33539064487963) (lf 133606435250403) (lf 3309923)) (node (lf 86322065875085) (lf 7047159881) (lf 1135037413930401964) (lf 10200834072)) (node (lf 56628003266567) (lf 63228026216531) (lf 136905574121656) (lf 475190)))) (node (node (node (node (lf 89070240874630) (lf 16912449594) (lf 89070240874630) (lf 89070240874630)) (lf 11879653513) (lf 1744981) (lf 139104597409980)) (node (lf 3154239499) (lf 98968060313746) (lf 50033349713947) (lf 3277117)) (node (lf 83573018345606) (lf 139100905906333) (lf 127558852591782) (lf 3482023)) (node (lf 157231907782670) (lf 129207314768011) (lf 133605898215603) (lf 117658213859356))) (node (node (node (lf 13356032135) (lf 126458467762266) (lf 13356032135) (lf 13356032135)) (lf 129204227498123) (lf 48934106488855) (lf 3547567)) (node (lf 114910844559501) (lf 12416622741) (lf 68725718605901) (lf 3490127)) (node (lf 7969822186296669536392) (lf 630857) (lf 1117020816129196200) (lf 3375485)) (node (lf 15100813469) (lf 15906480269) (lf 136905641320661) (lf 14362001443))) (node (node (node (lf 5033287691) (lf 128658296356966) (lf 5033287691) (lf 5033287691)) (lf 12684992653) (lf 66526963769431) (lf 3178789)) (node (lf 12013707411) (lf 66524279136309) (lf 12987084341976047943712) (lf 3539291)) (node (lf 120407060603027) (lf 127008023060679) (lf 68726792478765) (lf 9664118800)) (node (lf 1384611) (lf 15101206733) (lf 66528306077785) (lf 442414))) (node (node (lf 1155085) (lf 1450157) (lf 119311441666201) (lf 3178801)) (node (lf 1237015) (lf 1414163272303001626) (lf 827491) (lf 3457383)) (node (lf 103914386137229) (lf 13490512009) (lf 15638077617) (lf 10201022488)) (node (lf 88859811120682653817520134) (lf 102157552558725185994768402) (lf 2072701) (lf 15033172022)))) (node (node (node (node (lf 2617368583) (lf 16643981379) (lf 2617368583) (lf 2617368583)) (lf 8560118009301034123400) (lf 6241853525) (lf 8658034785)) (node (lf 122887) (lf 1482805) (lf 1558295504352788506) (lf 3178821)) (node (lf 1253401) (lf 1548449) (lf 66527500754985) (lf 3506547)) (node (lf 6509830173) (lf 5436448843) (lf 1099011914909499570) (lf 126454307012636))) (node (node (node (lf 110510650499207) (lf 138553095848026) (lf 110510650499207) (lf 110510650499207)) (lf 1417261) (lf 1540278906820018198) (lf 3457297)) (node (lf 7674638247921714299016) (lf 16443154581) (lf 68725987057741) (lf 3293523)) (node (lf 3959660571) (lf 1679561) (lf 1630362445917470794) (lf 3359103)) (node (lf 15100813457) (lf 5436399631) (lf 134706483601589) (lf 15033172003))) (node (node (node (lf 80396297311661228071944203) (lf 133056611369066) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 26941189349415) (lf 53332287332377) (lf 3309861)) (node (lf 14161207443) (lf 12416622745) (lf 15101198496) (lf 3375457)) (node (lf 119857237680266) (lf 117661167575174) (lf 16980484331) (lf 123154966773776)) (node (lf 1482925) (lf 123709085524113) (lf 13872528070710125068344) (lf 14630469678))) (node (node (lf 95117487743115) (lf 11879653521) (lf 136903762026649) (lf 3359031)) (node (lf 3691192343) (lf 33539064504349) (lf 1892455) (lf 3211625)) (node (lf 846764701413228684) (lf 15638012041) (lf 15570960560) (lf 123155503644696)) (node (lf 126455045701766) (lf 133605092925651) (lf 68727329235005) (lf 16241279030))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14630469690) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825606697) (lf 133605361377491) (lf 14020102025498287898684)) (node (lf 112711552966797) (lf 63225878454323) (lf 9150593986187843240136) (lf 3522871)) (node (lf 3691175943) (lf 11658900734476825231388) (lf 1612345848116068390) (lf 3457387)) (node (lf 2214780943) (lf 7181393995) (lf 1666395641519816786) (lf 136349643374616))) (node (node (node (lf 9597689991) (lf 126458199326806) (lf 9597689991) (lf 9597689991)) (lf 32438747488267) (lf 14295916693) (lf 3260675)) (node (lf 9597698182) (lf 7852204085) (lf 120410617757850) (lf 3342661)) (node (lf 101715094462601) (lf 12685025441) (lf 15638257833) (lf 3375481)) (node (lf 53328528777241) (lf 5436448781) (lf 66528306159669) (lf 376867))) (node (node (node (lf 110512261243017) (lf 136354475212896) (lf 110512261243017) (lf 110512261243017)) (lf 7315365933) (lf 972895731106496662) (lf 3490077)) (node (lf 3422740499) (lf 30239992635415) (lf 53332555800657) (lf 3490135)) (node (lf 6107127827) (lf 5839069255) (lf 129758144512202) (lf 3506559)) (node (lf 1368227) (lf 1712209) (lf 1135043461982863572) (lf 15704809578))) (node (node (node (lf 10403045515) (lf 138555109113976) (lf 10403045515) (lf 10403045515)) (lf 1360113478899384334) (lf 123709622509781) (lf 3244331)) (node (lf 86321931657363) (lf 136901614182553) (lf 106993846205060452603936802) (lf 3539297)) (node (lf 85837127663781805736280076) (lf 7047028807) (lf 16980484301) (lf 136349106503696)) (node (lf 56628540153895) (lf 50033618231379) (lf 136905641107641) (lf 16241279022)))) (node (node (node (node (lf 1204363) (lf 15704342586) (lf 1204363) (lf 1204363)) (lf 12416524455) (lf 981902380739747986) (lf 139104597409980)) (node (lf 3154255887) (lf 92487031301390908245950482) (lf 1794139) (lf 3473723)) (node (lf 84023517546404981246148614) (lf 16980091053) (lf 127558852821158) (lf 3309933)) (node (lf 157232310468630) (lf 129207314784459) (lf 134706483716307) (lf 10469359644))) (node (node (node (lf 13355835527) (lf 138552827412566) (lf 13355835527) (lf 13355835527)) (lf 90067113590792198824411146) (lf 1098997070630109332) (lf 3449251)) (node (lf 79724190736521) (lf 12148170901) (lf 68725987057755) (lf 3359055)) (node (lf 6789122479188201341064) (lf 614467) (lf 16712016041) (lf 3539321)) (node (lf 123705863938201) (lf 13758980237) (lf 68727597867061) (lf 475171))) (node (node (node (lf 1006739467) (lf 16241279077) (lf 1006739467) (lf 1006739467)) (lf 15906218155) (lf 1777753) (lf 3473695)) (node (lf 5570453523) (lf 1396146124410372118) (lf 12987084341976316444752) (lf 3391835)) (node (lf 50031738707987) (lf 6912794631) (lf 129207784521898) (lf 9663963152)) (node (lf 434217) (lf 6510223377) (lf 1135043461982617780) (lf 16644333688))) (node (node (lf 13624369291) (lf 26941189333009) (lf 136904298930391) (lf 3457327)) (node (lf 117110136348821) (lf 33539064422427) (lf 128658297348258) (lf 3342691)) (node (lf 103914386186389) (lf 14027399367) (lf 15906709713) (lf 10939990040)) (node (lf 56628540137479) (lf 50033618214931) (lf 136905573990584) (lf 548918)))) (node (node (node (node (lf 1105927) (lf 14362001475) (lf 1105927) (lf 1105927)) (lf 15637815465) (lf 5973385299) (lf 3129472)) (node (lf 122891) (lf 133052988022946) (lf 1558296054712647754) (lf 3309885)) (node (lf 117657945956498) (lf 1135011022027194524) (lf 127008761233574) (lf 3359091)) (node (lf 1318945) (lf 119860459298954) (lf 134156727894226) (lf 119857237147676))) (node (node (node (lf 7305658333200028598407) (lf 128657491050586) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 94569476931722) (lf 1540279456911474758) (lf 3383707)) (node (lf 114910844690577) (lf 16443187381) (lf 68725718605853) (lf 3539279)) (node (lf 7969822190145161576584) (lf 696393) (lf 1925227) (lf 3391869)) (node (lf 10805780625) (lf 1062963875027697804) (lf 136905641320629) (lf 14362632278))) (node (node (node (lf 2885902347) (lf 133056342933606) (lf 2885902347) (lf 2885902347)) (lf 15906349229) (lf 53332287348761) (lf 3195173)) (node (lf 14161191059) (lf 66524279136297) (lf 123709622460577) (lf 3244381)) (node (lf 120407060603019) (lf 118210990497927) (lf 59930564993069) (lf 9664151568)) (node (lf 1417379) (lf 123709085556881) (lf 70926620893241) (lf 475182))) (node (node (lf 15944059559947) (lf 11879686289) (lf 136903762043033) (lf 3244337)) (node (lf 1677910035) (lf 1414163272302936090) (lf 860261) (lf 3506535)) (node (lf 6936696433977169445004) (lf 14564335817) (lf 15839592656) (lf 10201096216)) (node (lf 127004935774343) (lf 102158438002440724053245970) (lf 70926889558077) (lf 827446)))) (node (node (node (node (lf 4764852231) (lf 16912449603) (lf 4764852231) (lf 4764852231)) (lf 1400875) (lf 5973385237) (lf 3162371)) (node (lf 3154239495) (lf 3825639475) (lf 120410684874907) (lf 3195205)) (node (lf 31338296188951) (lf 1515697) (lf 13282128667113555558440) (lf 3178869)) (node (lf 2214797329) (lf 6241755211) (lf 133605831098546) (lf 128653330300956))) (node (node (node (lf 92919001325703) (lf 15033213024) (lf 92919001325703) (lf 92919001325703)) (lf 3288703019) (lf 119311441748167) (lf 3490065)) (node (lf 7674638256168252850312) (lf 9002857885867424759956) (lf 53332555702301) (lf 3342675)) (node (lf 6107144219) (lf 1745097) (lf 1630362445917470762) (lf 3383707)) (node (lf 319523) (lf 183623811153990) (lf 139104933028053) (lf 15033720928))) (node (node (node (lf 9597722763) (lf 136355146301546) (lf 9597722763) (lf 9597722763)) (lf 26941189316623) (lf 66526963769417) (lf 3326245)) (node (lf 12013756563) (lf 16711622837) (lf 123709555343520) (lf 3408225)) (node (lf 119857170497674) (lf 126457260597382) (lf 15906726093) (lf 9664503824)) (node (lf 98967590600866) (lf 14027399313) (lf 13872496542763149099064) (lf 15033172014))) (node (node (lf 95118293049483) (lf 1450129) (lf 136904298930377) (lf 3408183)) (node (lf 5838675991) (lf 68723570860085) (lf 57731273482311) (lf 3309929)) (node (lf 846763051944411276) (lf 8560262142083443769480) (lf 129757943038128) (lf 10201374744)) (node (lf 1384489) (lf 118211795902611) (lf 68726792364093) (lf 16643981366))))) (node (node (node (node (node (lf 1138823) (lf 15033172026) (lf 1138823) (lf 1138823)) (lf 7046832169) (lf 120410953375891) (lf 14020088509751603462204)) (node (lf 918828891648401546) (lf 32439284424723) (lf 8265118743802991411352) (lf 3359035)) (node (lf 5838659591) (lf 12685058205) (lf 1612345298024710182) (lf 3506539)) (node (lf 1812127759) (lf 6107521035) (lf 1666395641519816754) (lf 138548666662936))) (node (node (node (lf 10134560903) (lf 128657222615126) (lf 10134560903) (lf 10134560903)) (lf 58827831894059) (lf 16443449557) (lf 3293443)) (node (lf 1187857) (lf 7852236853) (lf 120410617757850) (lf 3211591)) (node (lf 101715094446217) (lf 12416589985) (lf 136904835915977) (lf 3408249)) (node (lf 53328528744465) (lf 7315628109) (lf 68727329415253) (lf 1335342))) (node (node (node (lf 900812294115631238) (lf 138553498501216) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879686315) (lf 118761685926038) (lf 3359007)) (node (lf 5570224147) (lf 1396146674501828646) (lf 53332555800609) (lf 3539287)) (node (lf 3959644171) (lf 6912811079) (lf 129758144512170) (lf 3539327)) (node (lf 1400995) (lf 6510223437) (lf 1135043461982863540) (lf 16241279011))) (node (node (lf 11476787339) (lf 1360112928808026126) (lf 136903762043093) (lf 3309867)) (node (lf 117108257235091) (lf 1116994424494424216) (lf 106994141352965631956762658) (lf 3162467)) (node (lf 88521223397525) (lf 5973352521) (lf 16980484269) (lf 138548129792016)) (node (lf 30239724199943) (lf 63227757764691) (lf 136904835801273) (lf 16643981358)))) (node (node (node (node (lf 1335435) (lf 16241279034) (lf 1335435) (lf 1335435)) (lf 15637749927) (lf 1089988771796639890) (lf 16980541628)) (node (lf 139279) (lf 92487031319405306755432466) (lf 51133398278219) (lf 3506491)) (node (lf 118207768879251) (lf 16980091037) (lf 1044962122311188646) (lf 3342701)) (node (lf 157232310468622) (lf 120410282221707) (lf 134706483716275) (lf 10469425180))) (node (node (node (lf 11208417415) (lf 123159932829786) (lf 11208417415) (lf 11208417415)) (lf 90068884478223274941366282) (lf 1761367) (lf 3482023)) (node (lf 97316511015053) (lf 16443154611) (lf 53332555816989) (lf 3408207)) (node (lf 7969714099905612644488) (lf 680003) (lf 15638012073) (lf 3187075)) (node (lf 10805813393) (lf 15906513101) (lf 112434676543674628493180980) (lf 1335354))) (node (node (node (lf 1812062219) (lf 16643981413) (lf 1812062219) (lf 1812062219)) (lf 12685025453) (lf 53332287348821) (lf 3490079)) (node (lf 10134659219) (lf 1515577) (lf 12987084341976316444704) (lf 3440987)) (node (lf 50031738707979) (lf 56630687883271) (lf 1941613) (lf 10939924496)) (node (lf 434221) (lf 53331750395921) (lf 2039929) (lf 16912449571))) (node (node (lf 13624500363) (lf 1369121227708629008) (lf 123709622509721) (lf 3506479)) (node (lf 954862087250813074) (lf 32439015923739) (lf 133056343859362) (lf 3408231)) (node (lf 103914386186381) (lf 14564270279) (lf 15906709681) (lf 10200924184)) (node (lf 88858040197222780681601030) (lf 63227757748243) (lf 136904768684216) (lf 14362001462)))) (node (node (node (node (lf 4764803079) (lf 15704342595) (lf 4764803079) (lf 4764803079)) (lf 15637881001) (lf 6241820755) (lf 8658067577)) (node (lf 3154239499) (lf 1089970077883973778) (lf 1558296054712647706) (lf 3350935)) (node (lf 117657945956486) (lf 1548473) (lf 1908841) (lf 3391859)) (node (lf 2214830105) (lf 128656552321162) (lf 134156727894194) (lf 123155772080156))) (node (node (node (lf 13745036271623) (lf 133055537627226) (lf 13745036271623) (lf 13745036271623)) (lf 128654404575394) (lf 1540279456911474710) (lf 3424519)) (node (lf 6493974569610265067656) (lf 12685058197) (lf 68725987057749) (lf 3162451)) (node (lf 7969822190145161560200) (lf 696397) (lf 59930565173323) (lf 3416479)) (node (lf 123705863905425) (lf 5436432455) (lf 139104664576213) (lf 14630469667))) (node (node (node (lf 5033385995) (lf 136354877866086) (lf 5033385995) (lf 5033385995)) (lf 15906218125) (lf 66526426882073) (lf 3227941)) (node (lf 10403111059) (lf 66524279136281) (lf 15101264080) (lf 3342685)) (node (lf 85772310036618) (lf 127008023044231) (lf 13429720636300764741676) (lf 117657408552976)) (node (lf 1417385) (lf 14027432081) (lf 13872528070710125199448) (lf 548910))) (node (node (lf 24740957921293) (lf 11879653521) (lf 136904298930389) (lf 3162419)) (node (lf 47830433718291) (lf 1414162721943142426) (lf 893029) (lf 3539303)) (node (lf 720662262378037388) (lf 15638077641) (lf 15839592624) (lf 117657945423896)) (node (lf 92370185240710) (lf 102158438020455122562727954) (lf 68727329366109) (lf 15435874358)))) (node (node (node (node (lf 2617434119) (lf 119861129461846) (lf 2617434119) (lf 2617434119)) (lf 32438747504683) (lf 7852499029) (lf 3187075)) (node (lf 385039) (lf 4094074931) (lf 14698561738) (lf 3227973)) (node (lf 88520954929301) (lf 1515681) (lf 13282196222757233557544) (lf 3277173)) (node (lf 6509830169) (lf 7315497035) (lf 2007157) (lf 133051376877596))) (node (node (node (lf 110511187370119) (lf 126458870415456) (lf 110511187370119) (lf 110511187370119)) (lf 7315234859) (lf 119311441748119) (lf 3211543)) (node (lf 7674638256168252833928) (lf 31339772796967) (lf 68725987057693) (lf 3359063)) (node (lf 32437539397651) (lf 1745101) (lf 1630362445917274154) (lf 3408255)) (node (lf 352291) (lf 183623811153934) (lf 139104933028021) (lf 1335397))) (node (node (node (lf 10403029131) (lf 138554169589866) (lf 10403029131) (lf 10403029131)) (lf 25841409253391) (lf 53332287234073) (lf 3211559)) (node (lf 14161240211) (lf 12416524441) (lf 123709555343520) (lf 3440993)) (node (lf 1286173) (lf 1646665) (lf 15906726061) (lf 126453501706256)) (node (lf 1368103) (lf 15101206673) (lf 13872528070709319761976) (lf 827438))) (node (node (lf 112710479093899) (lf 1466419) (lf 123709622395033) (lf 3424567)) (node (lf 47832447000599) (lf 33539064438813) (lf 57731273482279) (lf 3342697)) (node (lf 846764701413179532) (lf 1663051) (lf 1990771) (lf 126454038577176)) (node (lf 3288670247) (lf 133605361361107) (lf 14020102025498824900700) (lf 16912449590))))) (node (node (node (node (node (lf 1204359) (lf 827450) (lf 1204359) (lf 1204359)) (lf 7046897705) (lf 133605092909203) (lf 139104664527037)) (node (lf 1171471) (lf 63225878470707) (lf 9150562459341049888920) (lf 3391803)) (node (lf 5838921751) (lf 16980091061) (lf 128108608643271) (lf 3539307)) (node (lf 1288047087359016974) (lf 7181262859) (lf 1666395641519685682) (lf 10469269532))) (node (node (node (lf 13355786375) (lf 133055269191766) (lf 13355786375) (lf 13355786375)) (lf 58827026554891) (lf 14564368533) (lf 3326211)) (node (lf 82208726765350394861289480) (lf 12416622771) (lf 53332555817045) (lf 3244363)) (node (lf 119307280490633) (lf 103366442483872) (lf 136904835915945) (lf 3424633)) (node (lf 88521223381137) (lf 14027432139) (lf 68727329415221) (lf 442403))) (node (node (node (lf 900812294652559497) (lf 15435874405) (lf 900812294652559497) (lf 900812294652559497)) (lf 12684992683) (lf 118761685827734) (lf 3408159)) (node (lf 3422773267) (lf 1396146674501828630) (lf 53332555735073) (lf 3211609)) (node (lf 6107127819) (lf 6912925767) (lf 1062978719843958954) (lf 83572547584016)) (node (lf 1466531) (lf 6510223433) (lf 1117027414004367540) (lf 16241680498))) (node (node (lf 13624270987) (lf 1450033) (lf 119311441764505) (lf 3408175)) (node (lf 99516339658901) (lf 33539064487979) (lf 106994141370980030466244642) (lf 3260771)) (node (lf 103914654638235) (lf 7047094345) (lf 15906480301) (lf 85772107743256)) (node (lf 56628540203047) (lf 63228026200147) (lf 136905574121688) (lf 16912449582)))) (node (node (node (node (lf 1335443) (lf 16643981370) (lf 1335443) (lf 1335443)) (lf 12416589993) (lf 1089990970819895442) (lf 16980476092)) (node (lf 3154255887) (lf 133602810945683) (lf 51133398278171) (lf 3522875)) (node (lf 118207768879239) (lf 139100905971869) (lf 1044962122311188646) (lf 3285391)) (node (lf 157232310435854) (lf 129206375243915) (lf 134706483585203) (lf 10469457948))) (node (node (node (lf 13355901063) (lf 14630559834) (lf 13355901063) (lf 13355901063)) (lf 90068884532266470469812234) (lf 48934106587207) (lf 3514795)) (node (lf 97316510998665) (lf 12685090997) (lf 51133398294557) (lf 3457359)) (node (lf 7969822190145161576596) (lf 811075) (lf 136904835670185) (lf 3219847)) (node (lf 123705863938193) (lf 14027432077) (lf 139104933028083) (lf 1335363))) (node (node (node (lf 2885804043) (lf 16912449637) (lf 2885804043) (lf 2885804043)) (lf 15906250925) (lf 53332287348809) (lf 3522847)) (node (lf 10403094675) (lf 31339772813337) (lf 12987084341976316379168) (lf 3490139)) (node (lf 85232590957988797898440714) (lf 98531217821732469624815622) (lf 68726792478797) (lf 9664053264)) (node (lf 10773348927599370633250) (lf 53331750363153) (lf 70926621122617) (lf 16912769148))) (node (node (lf 7453250302387237781643) (lf 11879686289) (lf 136903762043081) (lf 3522863)) (node (lf 954862087519248530) (lf 1414163272303001642) (lf 133056612294818) (lf 3424615)) (node (lf 103914654638221) (lf 15638012103) (lf 15906513073) (lf 10200989720)) (node (lf 88859811084653856798556166) (lf 63228026183699) (lf 1121530463204868280) (lf 14630469686)))) (node (node (node (node (lf 1543626759) (lf 16241279043) (lf 1543626759) (lf 1543626759)) (lf 15637749897) (lf 7852433491) (lf 8658067553)) (node (lf 3154239495) (lf 133052920774802) (lf 1558296054712582170) (lf 3547567)) (node (lf 117657878806662) (lf 1548465) (lf 66527500755017) (lf 3424627)) (node (lf 2214830097) (lf 1679437) (lf 134156727763122) (lf 10469810204))) (node (node (node (lf 84122371432583) (lf 136354072559706) (lf 84122371432583) (lf 84122371432583)) (lf 128654337392778) (lf 1540279456911376406) (lf 3391755)) (node (lf 7674566190327676371080) (lf 16443220149) (lf 53332555767837) (lf 3277139)) (node (lf 1269787) (lf 11953940565911115726914) (lf 59930564976683) (lf 3441021)) (node (lf 15100813465) (lf 5436432399) (lf 139104664576181) (lf 14631067738))) (node (node (node (lf 5033517067) (lf 138553901154406) (lf 5033517067) (lf 5033517067)) (lf 8707709976289488486540) (lf 66526963769429) (lf 3260709)) (node (lf 12013723795) (lf 66524279021593) (lf 15101264032) (lf 3318163)) (node (lf 119857237680274) (lf 126458200129735) (lf 13429788191944442740780) (lf 119856431841296)) (node (lf 1482921) (lf 15101206729) (lf 13872528070710125199416) (lf 14362001454))) (node (node (lf 86321394720907) (lf 1450153) (lf 123709622493337) (lf 3309875)) (node (lf 1677910023) (lf 1548349) (lf 958565) (lf 3178857)) (node (lf 846764701413228692) (lf 15638143177) (lf 15839396016) (lf 119856968712216)) (node (lf 126455112851618) (lf 120410953392339) (lf 68727329366077) (lf 15704342582)))) (node (node (node (node (lf 4764917767) (lf 123159664394326) (lf 4764917767) (lf 4764917767)) (lf 58827026571307) (lf 14564368595) (lf 3195139)) (node (lf 9664848010) (lf 7852171315) (lf 14698561690) (lf 3260741)) (node (lf 84122774184073) (lf 1450145) (lf 16712016103) (lf 3309941)) (node (lf 6509830161) (lf 6241787981) (lf 68727597867123) (lf 136349911810076))) (node (node (node (lf 92919001391241) (lf 128657893703776) (lf 92919001391241) (lf 92919001391241)) (lf 4094042157) (lf 118211661586583) (lf 3244315)) (node (lf 1204243) (lf 31339772796951) (lf 105181121517887267174711324) (lf 3424599)) (node (lf 50031738724379) (lf 14228750536) (lf 1630361895557480490) (lf 3441023)) (node (lf 417827) (lf 183623811121166) (lf 136905641074869) (lf 15436374118))) (node (node (node (lf 11476770955) (lf 136355683172466) (lf 11476770955) (lf 11476770955)) (lf 1360113478899417126) (lf 66526963769369) (lf 3309863)) (node (lf 14161436819) (lf 16711622825) (lf 1859683) (lf 3490145)) (node (lf 33537319477275) (lf 5436416071) (lf 139104127639757) (lf 128652524994576)) (node (lf 30239724216359) (lf 1008921229187940496) (lf 136905641238745) (lf 15435874350))) (node (node (lf 95118293082253) (lf 32439284441139) (lf 136904298930329) (lf 3473719)) (node (lf 3691175955) (lf 68723570860077) (lf 1612345848116297798) (lf 3391851)) (node (lf 2214813719) (lf 6107537483) (lf 64329148555347) (lf 128653061865496)) (node (lf 3825541159) (lf 120410819158163) (lf 14020102025498824900668) (lf 548922))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcfa432c4030881 0x1cec322486786e6 0x21a639486688c8b 0x5240c5486b8dde) (w 0x1c9e394872690db 0x1422437c1491009 0x11c419f487189d2 0x20c40a4880888e3)) (q (w 0x21d632286d890e7 0x21de31987390c25 0x1ce243cc73b0db1 0x21f636c887b8e76) (w 0x2206268887f8c26 0x1bc2342c73b0d09 0x221628288838c5a 0x219a43dc87b0e45))) (q (q (w 0x18c43274867874e 0x18ee370863a910f 0x184a444c1e704bd 0x18c43a2488b8e86) (w 0x192a446c64f0c26 0x10ca447c66b0e22 0x43c22348918682 0x22560a4818c9127)) (q (w 0x19d244bc22504c1 0x73c14586510e5a 0x226615985ca8ceb 0x18542d582fb0bfd) (w 0xdac1b984469137 0x227e447818c913b 0x22860ce80f9031d 0x15ca451c2a70521)))) (q (q (q (w 0xc340bc48a58ab2 0x22a620f8866914f 0x128424f84d709b2 0x22b623985ec9157) (w 0x42457c30d1021 0x18cc39848b18f66 0x22ce37086de8c67 0x1ac245ac7110d5d)) (q (w 0x22de33686b18dc2 0x133a315c62b0cf9 0x1cec36448b990ea 0x22ee317868c8d93) (w 0x191c45ec7350d0d 0x22ee45d86ce917f 0x1cc23dbc7b70021 0x1f3c00848c18d92))) (q (q (w 0x1eee3dd80109187 0x1a8a3d6c7ad0021 0x231632d83370c52 0x11c2463c73f0c25) (w 0x18b4335447188ce 0x56400581568c5b 0x56613e82f082af 0xb24464c62f0d01)) (q (w 0x1ca435f48cb8c9a 0x10dc467c649119b 0x234e39d86bc91a3 0x4246ac62b0c91) (w 0x1c443a047a98f52 0x98c335c6130cd6 0x19be318866e91af 0x1fc43f684510ff5))))) (q (q (q (q (w 0x236e46986d891b3 0x193246ec7350e65 0x11cc2f5462f8c5e 0x626468818891bf) (w 0xcda3d9c7b303b5 0x1f3c0ed48e18d32 0x73c314865a8f9f 0x196e06c849e8c53)) (q (w 0x19ea471c5af0bd5 0xb2c17888e5917a 0x23a62d7859491cf 0x1aaa475c4e90a89) (w 0x23be36c88ed8e76 0x61a478c7350d95 0x16bc2f3418791aa 0x23d645a864a91e7))) (q (q (w 0x147c41148f7877e 0x185c30a884291f3 0x23f62b1857691f7 0x23fe3f886190ff5) (w 0x19f2480c8830d81 0x23dc0c7467d90d2 0x240e468818e90d3 0x1e9400849058fae)) (q (w 0xaae15580ee920f 0x242641e861910a9 0x242e131888f031d 0x1112486c5670ae5) (w 0x15e21fdc46707f6 0x14c2487c209041a 0x24462bb857506ea 0x244e40481390f31)))) (q (q (q (w 0x19343a1c6e10e85 0x2456446818e8c9b 0x245e1b983770af1 0x2466035854909dd) (w 0x246e3eb84510fc9 0x1e5442284b31059 0x91c1298548923b 0xc0411282f2923f)) (q (w 0x7540ec82e49243 0x1c5e39487169247 0x19405a49258d12 0x15342ba492780be) (w 0x24ae1fb84429253 0x24b63f781e71061 0x1c4a497c3f7067d 0x237439246338c66))) (q (q (w 0xb12389c5d70bfa 0x24c613287258cfa 0x186a33ec67d04c9 0xc32889338e5a) (w 0x87c1138935839e 0x24de28a85d6844f 0x1c5249cc45f0bb1 0x894132493b8e6a)) (q (w 0x187430d8002927b 0x187645e86ec8c37 0x161a376c59d0bfd 0x1cd4333493f8b3e) (w 0x7da343c6871283 0x8943f241f78386 0xa1c17a4943901e 0x18c6318868e928b)))))) (q (q (q (q (q (w 0x24e24a3c4df0a85 0x79c282493985aa 0x13b60e484ec9293 0xbc4342c6850e61) (w 0xdd41ef494b8c02 0x152a4a6c5750aee 0x1512032c06500ce 0x16742c240678ab2)) (q (w 0x25462ce8608929f 0x254e2ce82f70c19 0x18224aac8e50589 0x10942e349578ab2) (w 0x3e40c382c692b3 0x434221418785aa 0x250438a444388e2 0x160c2a689508e2b))) (q (q (w 0x256e2ce860c92a3 0x1c0a4aec8e505dd 0xadc30447038e22 0xa1c178495f8c1e) (w 0x258e112853c92c3 0x19ec4b2c7350dfd 0x25a613a80b492cf 0xbba4b5c54d0c1d)) (q (w 0x774286496d8c62 0x1bfe4a086fe8a1b 0x15ca4a0c54d0a71 0x79c392496f8a9a) (w 0x1ad639686b48e4b 0x100c25249718d32 0x25d639486ee92e7 0x25de01680310891)))) (q (q (q (w 0xd6c4bcc36d0889 0x15dc109853092f7 0x109419f497d8ae6 0x118c234833e92ff) (w 0x260e24d84449303 0xcfa4c2c47b067d 0xacc2e4498786da 0x14e24c4c5e70bda)) (q (w 0x16742f3495192a2 0x1dac008498b8a2a 0xc49986988ed7 0xa1449a4699866e) (w 0x744008493384fe 0x26361eb833e83a3 0xce419e848709ad 0x264628a85e8931f))) (q (q (w 0x135a462c8c5039d 0x18224c9c4d906e6 0xdb41ac4995884a 0x26662018444932f) (w 0x224a4cdc38b0941 0xff424f499d88e2 0x179c10a85ea933f 0x25e64bc84489343)) (q (w 0x268e3e8808b0ea1 0x191a4d2c0fb0315 0x22fc0c649a78e6a 0xf4c26c49a985e2) (w 0x66c0c549ab8372 0x21ec2ec49ad8292 0x26c62cf89af8c26 0x1cf24d9c87f0999))))) (q (q (q (q (w 0x184c24989b591e2 0x26e630b84ab136f 0x26ee1bf83850d31 0x26f61ba836b0a21) (w 0xbca4dfc4e90b25 0x1ac1ca49c1917e 0x63a4e1c49f093a 0x16224e2c2c711aa)) (q (w 0x17524e3c53f05da 0x14242c985150b3a 0x272e13b85749393 0x1b2a4e6c51f0af1) (w 0xf8c34c49a7934e 0x10dc2198101139f 0x273e1f589ce93a3 0xcfa4e9c7410c25))) (q (q (w 0x15e24eac47d08ee 0x11d44c249d78a2a 0x26361e8898c930b 0x27661c1813b092d) (w 0x245c2ba8567067d 0x63443a84d093b7 0x277604683cb10eb 0xe4a4efc1390315)) (q (w 0x1d9a4f0c33f07ee 0x125a4f1c747032e 0x19340c649e58956 0x157c2a1464d8c26) (w 0x27a62ae81da93cf 0x23bc1dd49eb8b72 0x232436149ed89a2 0x3a43c548c9858e)))) (q (q (q (w 0x27c646a82c693df 0x15643f349f38316 0x268415389e893eb 0x3f43b649f78bd6) (w 0x27ee30a89f493f3 0x27f621a88cf031d 0x142a468c8d10315 0xf1c26849ff8a46)) (q (w 0x280e0ce876c9403 0x1d0e30987430d85 0x22344364a05886e 0x282639e8612940f) (w 0x26ca505c4bd1365 0x1cd439e4a0d8956 0x17f4399c6130e66 0x1a8e3518336941f))) (q (q (w 0x27d2508c12f0ed9 0x27fa4fac4cd0956 0x27aa509c1db03e6 0x16e450989eb83aa) (w 0x27a2509c4e90b26 0x228c2f549e99342 0x133443c8678942b 0x19e607c819d058e)) (q (w 0x44243cc56b0bcd 0x1094233859701ae 0x10da50bc4490882 0x179c225847913f2) (w 0x1afc37784ff0a2a 0x1f44309873f0e52 0x16c43ef834713f3 0x1f6c23a89f69433))))))) (q (q (q (q (q (q (w 0x164c26f8a1893ef 0x1b843614a198b62 0x286e0838a048d87 0x246c50ec3470fa2) (w 0x28743ef4a1f8fae 0xd6c50b8a1d8fae 0x288e0db84d69443 0x1db24f7c9ef0855)) (q (w 0x112c511c4551446 0x1f6c3f28a21144b 0x285c3eb8a19143e 0xeea50bc7df06b6) (w 0x41c4344a198786 0x6d41e1874f011a 0x288626b84d50326 0xbd4513c6310e89))) (q (q (w 0xd6c2204a298c26 0x1a0e34b86829457 0x28b630982c70e8a 0x1112517c0fd05aa) (w 0x19e2017c441005e 0x119c3b687d105aa 0x1f6c25584650fca 0x165c13e833d1302)) (q (w 0xbc225802f084a 0x285c3ec8a1d0cf3 0x16c43d28a14943b 0x1c48d85b10b2e) (w 0x28c62258a170cf2 0x112c2d88a230fc9 0x1154510876c9447 0x165c1a38a150fca)))) (q (q (q (w 0x1c3d287d11446 0x1f7c50b86790fae 0x19e651887db0896 0x287250ac2cd0bad) (w 0xa4233cc7d90cf2 0x1c3d2860d0552 0x1f9c50b85b50b2e 0xc0417846798cf2)) (q (w 0x19e624e8678943b 0x166c2dc87a50521 0x1c33c85410b26 0x64c26c4679942e) (w 0x111406b8290942f 0x166c21285b90f4a 0x288633c84e90b26 0xb2a511c3590a11))) (q (q (w 0x148c5114a318d06 0x284c51089eb03b6 0x13a42c985b90f4a 0x185c4fb45b98cf2) (w 0x16c42cb85590fce 0x1e942dc89fb0fca 0x19e60178a2a8b73 0x16e44f5c55b067d)) (q (w 0x27de23584d48b73 0x27a208dc11b1421 0x27a63d285eb05b6 0x4dc0af81770f15) (w 0x180c24a819305ee 0x1b6439886cd13ea 0x1af435f873b0e52 0x27a448d83470866))))) (q (q (q (q (w 0x108c20f84210fae 0xcfc30b84ab07f2 0x15342ac855b0fce 0x1f6c3ef85b907c2) (w 0x27a61a3843282bf 0x27aa4fac1070315 0x16e40af87d907fa 0x28463a1843282bf)) (q (w 0x1352509c44b068e 0xcfc4c2842110f2 0x28860af85b90ab6 0x1c44357808d077d) (w 0xd1c3a786130e82 0x13541e18a2387ba 0xcfc1fc841f0fae 0x28843f289fb0ab6))) (q (q (w 0x57e3ef85b902be 0x1262510c8cd0869 0x4044dd83c1030a 0x1afc3578439020a) (w 0x1cd439487110d96 0x28ae39e873f0e82 0x149c285820b0bd9 0x28d6119854a9467)) (q (w 0x132a34ec69d066d 0xc41ac487f90fe 0x28e62848a378a16 0x179a51dc44b09a9) (w 0xe4c51a4a3d8a3e 0xd640fa8512946b 0x28e42918a35000a 0xcfc1fe83f909d2)))) (q (q (q (w 0x16e43d2855d0ab6 0x6dc3b6415f82be 0xbd22dcc7d105aa 0x16bc3044a358292) (w 0x440868a02947f 0xdf42a44a418f4a 0x1272522c21b1487 0x29263ec8a478716)) (q (w 0x125a525c46b0cf1 0x4144e889bb028e 0x10cc21b83eb07c6 0x1afc39e87350d96) (w 0x13fa365c73f0e52 0x3ec3b6473d89be 0x112c23f843713a3 0x293e0a48496949b))) (q (q (w 0x236e21b88db0995 0x1772528c6a1066d 0xb5443dc61310f6 0x295626f859294a7) (w 0x164c2cd82ad0b95 0x1db40ce89b294af 0x185c33c844b08e6 0xf1c3654a598956)) (q (w 0x1f743d187d50996 0x1cec36c84ab0c2e 0x80428e46cb8e72 0x139c52dc4ff0a0a) (w 0x1a8436b86e90df6 0x1b2c227844d066e 0x184c39f87290dde 0x185c52c87d7068e)))))) (q (q (q (q (q (w 0x15f43ee87a30faa 0x1f7c2e683970a66 0x91411946a1867e 0x1b2e2a18545071e) (w 0x1b0418f8a4d09b5 0x137c27f86f10e22 0x292c3eb83470d96 0xf442b985770a2a)) (q (w 0x57c3d286a10fb6 0x1db2350c33f0fbe 0x112c22f8445021a 0x25f41e1887e8d97) (w 0x57c33c844b0de3 0x246c3784a4d8fb6 0x1f6c2558a4d0de3 0x1a843f2861502be))) (q (q (w 0x29341e8897c949b 0x1a8619f815f0d42 0x1a5c347814905e5 0xbdc3e986130e8a) (w 0x1f6c307821b0c32 0x25f41d3898d0a92 0x1a843f38a3f0fca 0x133a350c33f02be)) (q (w 0x293604683bd11de 0x26ea52cc1490fa5 0x145c00e83eb07c6 0x13fc28283bb0866) (w 0x1cec37986ab0d7a 0x236c36f86d90dc2 0x1af61a386190996 0x292236fc971066d)))) (q (q (q (w 0x19e2350c33f0d42 0x9ec3a746f388ca 0x1f4a524c19f12e3 0x297613e821b146a) (w 0x1b3a52fc4790bd5 0xc7426b46cf8dc2 0x1f6c4c28a618bd6 0x1f5c1a389f90c2e)) (q (w 0x1bce19e87df0de6 0x1f4a4fcca270c25 0x129410d81371452 0x1f9a513c27d0a92) (w 0x137c0af8a3f0de6 0x1bce35085b10b26 0xb1a531c51509fd 0x19e43784a65820e))) (q (q (w 0x12ac21286f302be 0x1bc635085b50fce 0x10dc16680f10235 0x1c4439186c10bb2) (w 0x1aac35781930e76 0x25f41e183bb13da 0x19e43eb891b068e 0x1bc43ec849d06fa)) (q (w 0x1f7c37987e502be 0x1a8421484250b3a 0x19e451187d68237 0x46c3ed84d50786) (w 0x46e35084250fbe 0x1344378c3c312f9 0x184c39c873b0db2 0x11c43ed876d033a))))) (q (q (q (q (w 0x112c379833d08c6 0x1f4239cc15f0d42 0x12ac35e4a23945e 0x25f423b83c30fb6) (w 0x1e8c3ea8a230eda 0x1f7c22587e50fba 0xf0c35783ba945f 0x184c3a0897d0e22)) (q (w 0x28bc3ec849d06fa 0x1f9c39c87d7068e 0x1bcc350815f0c12 0x9f42c984df0fbe) (w 0x290a39cc11b0b2e 0x1a3c35783bb14ba 0x25f434b87110786 0xd1c30987450e82))) (q (q (w 0x3a4215468f8fbe 0x1bcc0af868e945f 0x1a3e3eb811b0b2e 0x1a3a4fcc9f905e1) (w 0x552347c7390cf2 0x127c068839102ca 0x596215849d09ae 0x1b6426584bd13dd)) (q (w 0x674355876d0e76 0x25f41e189ed0776 0x1f7c1a38a2706fa 0x5943ed891b0fae) (w 0x1aae30487e682cb 0x1a3c3ec867902ca 0x1bcc350815f0e72 0xe4a08dc11b0b2e)))) (q (q (q (w 0x5962a2854300da 0x1f9c347c5b50c11 0x12ac35547398c2a 0x1e8c3ea86bd0d57) (w 0x41c3e846bd8fba 0x184c43e84ce8e77 0x46a4f7c4ab10fb 0x1a8437987e50e72)) (q (w 0x26d424a411b82be 0x14542ba46a18c26 0x1ce61a383ba8de7 0xa424dac2470465) (w 0x1e941c9849f01b6 0x166c156833d00da 0x14542ea4a278b26 0x290e3f28a391236))) (q (q (w 0x295c52ec51f0ae5 0x289c19f83a70c1e 0x150c3d2806d136a 0x57c08d84e911d6) (w 0x1e9604689148237 0x6324dac1b90e9d 0x299e09d8a27811a 0x1a5c32781b10f16)) (q (w 0x64c309874f0e8a 0x193e26a84d707a6 0x111c3578341077d 0x24543a080f10e22) (w 0x1f4a34bc08d0c26 0x23dc0c646af85e6 0x16440b24741811a 0x29a6046874e8b23)))))))) (q (q (q (q (q (q (q (w 0x164608d815f0b21 0x10cc27f83691455 0x1cfc39486bf0dde 0x1e8c3ea83470c26) (w 0x1f5c1f087df0fba 0x1f6426f833f0822 0xcfc21085910b2a 0x34415545918236)) (q (w 0x13ae0e484ea8557 0x7d214ac1c70529 0x70c0fc41f58386 0x13be0e484ee83f3) (w 0x8d2119c1c50465 0x71c14b4235838a 0xa4e0e38292852f 0x8da148c1c70521))) (q (q (w 0x71c4514237838a 0x8b60de822c8d7f 0x16b228dc4f30a35 0xca41a745ad89ee) (w 0xe261958388869f 0x1472117c1bd045d 0x6fc146451d89e6 0xa2e0df828a851b)) (q (w 0x155a0f6c1bb03d9 0x13d42aa455789ea 0xfd619683f48aab 0xfca1f8c32d07e1) (w 0x6f411543f3865a 0x7c60dd81f08457 0x13920f7c1bb03dd 0x70427144e58382)))) (q (q (q (w 0x139e0e084e689c7 0x24e21fdc10d07f5 0x6fc33a46ef8c32 0x1cfe0e489188ceb) (w 0x26ea113c1bd044d 0xcb44e748a38656 0x189631280029233 0xa313c6270005)) (q (w 0x1884001461f8c3e 0xe31180028c43 0x162010c6350041 0x19440e740598c6e) (w 0x18d632981ce8c47 0x73a31bc655039d 0x19640e746518cae 0x194e34d8336839f))) (q (q (w 0x184a19bc69f066d 0x1cd432046138e8a 0x16639a80588c83 0x18e2010c7290041) (w 0x1b8432146398e22 0x195639686e48c87 0x187a32bc72d0cc1 0x1cbc31a461f8e5e)) (q (w 0x194e39786528c6b 0x18da310c7210c41 0x1c8434e46378e42 0x198638786e68cb3) (w 0x1942001c70f0005 0x1c3c19b46518e1e 0x1a6e36b86b8866f 0x2942312c6d70c49))))) (q (q (q (q (w 0x1a54313469d8dae 0x70e0e180108c4f 0x420e4c1c90021 0x71c00841c5838a) (w 0x74e0e98010838f 0x4234ac7af0021 0x1efc008469f8f7a 0x1b5e3e380108d73)) (q (w 0x42370c7890021 0x1f0c00846e58f96 0x463a680108dcf 0x76a004c00903b5) (w 0x3c0ed400d801a 0x76e19784e4801f 0x139a271c32f09c5 0x13c40ed44e5865e))) (q (q (w 0x138e27884e283b7 0x1cfa272c4f109c9 0x67c4ee44e780d2 0x1c4630b8a0c8e1f) (w 0x13fa390c61713dd 0x3f421c87299202 0x1db43e8834709be 0x17ac28a82e102ca)) (q (w 0x164430a87e50bce 0x1f5c1fe841f07c2 0x18243f387df07f2 0x57c08d833f0842) (w 0x9c415d800e8b23 0x1352396c3170636 0x15dc109872d0bbe 0x37c1e8897d0ae6)))) (q (q (q (w 0x46c0af840b01a6 0x1d3a396c591067a 0xc7c26d472f8d2e 0x15dc4be846b0e6b) (w 0x16440af872d07a2 0x1cfe13882328e5b 0x152403483d10aee 0x57c396838b0942)) (q (w 0xff41c945918b22 0x15da396c06d067e 0xe9c26c8745863e 0x150c08d88eb0e5a) (w 0x16462c8815f09d2 0x22d4396c3830e71 0xf0c396473993a6 0x75429885788e9b))) (q (q (w 0x28723c4c569049e 0x13ac2c947af827e 0x22d43a647bd8b22 0x1f643eb87bf93a6) (w 0x13543f386150fbe 0x16d42d887e50cf2 0x1f8419f87bd084a 0x1efc3f047c38b22)) (q (w 0xcfc1fc87d70b22 0xc6430647bf8fbe 0x1e2a3e3c6150fce 0x124c25987cb8362) (w 0x1ab43f3838311e2 0x1f9443c874d0c12 0x135426b87bf0f8e 0x16443f087d90fbe)))))) (q (q (q (q (q (w 0x1f5c210841f07c2 0x1efe19f87c307f2 0x1efc3e1c3fd1385 0x71a3dfc591067e) (w 0x269243cc00d0012 0x64c0d5876d0292 0x24e61e884d89203 0x28b24ddc3d109a9)) (q (w 0x1f442dc89cf81f2 0x27be1c1849893bb 0x11b43b6827d13b9 0x37c20589391376) (w 0xcf42c884eb0b2a 0x1e2a49cc7bd0f7e 0x24e43f249dd827e 0x24043a684d89273))) (q (q (w 0x18bc45e87af0f16 0x274c4458a09116a 0x1ebe1c189b68e9b 0x1652480c9bb0f7d) (w 0x11ac4dbc40b01be 0x24e43de89bb9202 0x16443df833d09d6 0x24e62b186088f7b)) (q (w 0x1f92506c6150fce 0x1ef42c98a0d1376 0x16443df833d09d6 0x193e32787be8f7b) (w 0x175428a83230af5 0x158c30788770e46 0x13ac52b83d109b2 0x16742c887bf067a)))) (q (q (q (w 0x1ef4327844b0fca 0x1464462464f8fb2 0x1ce43eb48c58a2e 0x1f7c26a83c30cf2) (w 0x1ce62c887e10fb2 0x11ac3eb874d0fa5 0x13ac2cd827d0e72 0x16443f087d90fbe)) (q (w 0x1ef432785af0fce 0x1c8c2dc85d88c9f 0x13643f2844b10ee 0x1ef42ce87bf07a2) (w 0x3ec21a47399202 0x26ee44586c30e9b 0x11ac23f87d70eda 0xf84480844b0e72))) (q (q (w 0x2344d4464f8c9e 0x9f417b87d30292 0x166c307874f0326 0x158c4d583d109b2) (w 0x13ac3f286150fce 0x181239cc5910f7e 0x237417984970a6e 0xc0432388bd11e2)) (q (w 0x1e2c0a489a50966 0x64c0db81b10eda 0x1f4c4fb84d90fae 0x1ce42d787e707a2) (w 0x16743df85910fc2 0x12644d3818c8a6f 0x1f4c0a48383011a 0x13644d581930e9e))))) (q (q (q (q (w 0x189433b460587a2 0x14dc1f086048e73 0x16443f087bd0c9e 0x55229bc7d90f7e) (w 0x36c52b860f02ce 0x18bc4d241678b36 0x11fc3eb876d1116 0x13540c9816713ee)) (q (w 0xe341d483a709b2 0x13ac24f849d026e 0xe342504605867a 0x1ef609c82f08c9f) (w 0x128409b83470e81 0xf0c1e983a70e9e 0x1f7c26b84d50326 0xf8420187d71426))) (q (q (w 0x14dc2c887df0c0a 0xe340b346058f7e 0x121c201849f093a 0x158c26c84d5036e) (w 0x1f9430a87e707a2 0x14dc19e859109d6 0x220b3c6050f7e 0x71c2bd827104ee)) (q (w 0x16cc2ef838d0752 0x164c2cd849d01b6 0x2340c74605893e 0x3f44d5874f1203) (w 0xf4426c87d10326 0xf844f486c5110e 0x11fc3eb876d0c0a 0xf4426a89f70896)))) (q (q (q (w 0x164427587df02ce 0x24620b3c7bf0a6e 0x158c4be4537809a 0x1654210859a8c0b) (w 0x1f9c30a87e48f7f 0x6324d3c5b50b62 0x26a61e088f591ea 0x1d3c3c5808d0276)) (q (w 0x28360c981b90362 0x1264115c14b0455 0x238448c86650c36 0x15442a7804f0d3a) (w 0x14e429f83490686 0x1c0c36783bb077a 0x1f744e9888b116a 0xe0c26f87a30faa))) (q (q (w 0xbc08e81109427 0x47606884d7088a 0x1f9c38189410c11 0x4743eb8a1313a6) (w 0x104426a842b0786 0x4762cb838309be 0x1f5c3b68a230fc9 0x4742318477130a)) (q (w 0xef208ec59704fa 0x22d44a0c3dd14d2 0x284e26a83c313a6 0x1f641c1811d084a) (w 0x164419f87e11386 0x15e41278568823b 0x1c0c4e94a1d8ae6 0x1f641c18a129447))))))) (q (q (q (q (q (q (w 0x4742c984251386 0x4762c887e1067e 0x2384332822b0c35 0xd0c11e83a50d3a) (w 0x124c24c804f0692 0xef41dd85390a7e 0x222c45a87030d9e 0x1e8c3ea87dd13a6)) (q (w 0x50c312422b8706 0x12643748349009a 0x1b3c0ed83bd0776 0x274c445822b116a) (w 0x15f41c187a30faa 0x1f5c20884f90fc2 0x107c3ec84d50786 0x4741f083fd07f2))) (q (q (w 0x4762c88167067e 0x414115c1010c4d 0x16c451e4a13831e 0xd241a186989457) (w 0x25061e1894094a3 0x26d24ecc4b313b1 0x1f2a4dac18d011a 0xef435688f113b2)) (q (w 0xf0c1e9874f011a 0x1f2e1c184d709aa 0x472535c4df0a71 0x1f2e2c887e10f96) (w 0x1baa536c0d90815 0x1362537c1db0c4e 0x29ce1e98a71835e 0x224253ac08d0779)))) (q (q (q (w 0x22340c5489187c2 0x29e60db84d894ef 0x47419e848707a2 0x15e418f84d894f7) (w 0x59c53d851f14fb 0x15e253dc11d07a2 0x14544d68a7f92e2 0x3e44458a530c5e)) (q (w 0x26b61e887d10fa6 0x1db2529c6270d75 0x11ac23687e5135a 0x4743e5844b14f6) (w 0x3c00489068f97 0xf842cb49ad801a 0x2a060ee851094f7 0x222c1c186b114e9))) (q (q (w 0x29d61e183d30e9e 0x1f82541c7e109aa 0x2a0c2438a7914ea 0x29d608e8591067a) (w 0xeb453cc31909b1 0x29d42d78a3f0c1a 0x29d608e87cb0fce 0x296404688f50779)) (q (w 0x1d3c26b819311eb 0x2a1616a89ae9507 0x1f4247ac1a111e9 0x112c236876d150a) (w 0x18242ce83831506 0x1f841e183d3075a 0x1f9c53a87e50b22 0x183a541c11d0f96))))) (q (q (q (q (w 0x13642b18a878632 0x4743e587e71506 0x28fc1d689f69507 0x1f2c3f38a751506) (w 0x4ec4d247cb823a 0x6dc0d8876d0f16 0x11545104a758326 0x1cec21a4a218c92)) (q (w 0x222c3618a251507 0x12741f084030fae 0x4743e587d9074e 0xea43a24a258fca) (w 0x121c201849d1513 0x135426c833d036e 0x11241aa89069517 0x1f2c54587d8951b))) (q (q (w 0x2a0a512ca25023a 0x1db2545c4d70896 0x2a2c0c981b7134a 0x184c44588870d86) (w 0x127425083e1026e 0xc7c2bc4a8b874e 0x2a4607d87a4951f 0x2a4e0c981b70eda)) (q (w 0x26ac3a78a8b09b2 0x2a561f0849e9517 0x27dc20183a70939 0x2a5c54587d6952f) (w 0x4743e587d9144a 0x65c13e8186823b 0x1d3c2cb876d011a 0x11dc3e88a590f16)))) (q (q (q (w 0x183418683dd083e 0x18543e387e709ae 0x11d45154187934e 0x61c3e384d88f97) (w 0xcfc4d387cb0fca 0x1f620c3c167023a 0x164419f81870f86 0x1f9c2b18744830f)) (q (w 0x147c54745918c2a 0x59c26c85910fca 0x47608e818707a2 0x125c2c8c3ef1145) (w 0xd041dd47c7892a 0x28963998600934f 0x1252545c54d0bf9 0xb7c4d648c19182))) (q (q (w 0x23043004a8f85b6 0x15da460c301027e 0x16043004a998aba 0x3e414389f29537) (w 0x1db43e885b90fa6 0x111a2dcc193036e 0x3ec51049f381e2 0x6dc3b683e914ea)) (q (w 0xb5414388c89443 0x1cec3e887d3086a 0xfa423b876d0896 0x1f8c19f84630fae) (w 0x16742c14a9d823a 0x1a7437d4a9f89be 0x3ec0cd89fc9543 0x189c37e4aa388aa)))))) (q (q (q (q (q (w 0x1f9454e84d6954b 0x1e2c09d85b8953b 0x1be428d4aa78362 0x2a9c3f14aa98c6a) (w 0x1c0c3604aa7823a 0xd1c27084330a72 0x2a72555c3e90706 0x62254ec7e5154e)) (q (w 0x241a0c4c347011a 0x2a9e222802f01aa 0x2ab624e849f00d6 0xa1c3e84aaf87ee) (w 0x2502559c7d31563 0x2340c6864b116a 0x1d3c26b81931283 0xdf409b84d507ba))) (q (q (w 0x2a8a55ac49d093e 0x6dc55bc76d011a 0x2aee4468a269573 0x2ad455ec3e11571) (w 0x13541ee874f09ae 0xf744a0874e956b 0x2afe55787d69283 0x1f643f2833f156a)) (q (w 0xf0c26c4ab5953a 0x221c0cd89a49583 0x1f4416a85d90e56 0x1cae09b83dd0e9e) (w 0x4dc39585b909b1 0x270c4ab87e70b3e 0x1f5c2dcc76d093e 0x118c20f8477084a)))) (q (q (q (w 0x2a743ec8ab50896 0x4743f187e5067e 0x269609c8a268e57 0x6e40d8874f0f16) (w 0x184c4438a9d8326 0x230625988c0956b 0x3d61a180f51145 0x1cac561c47509ad)) (q (w 0x2a743e94ac5867e 0x2b2609b84a0958f 0x2b1e3098887158d 0xc742f54ac5958a) (w 0x1f42566c4211597 0xdf424e49f593ea 0x1112568c3e1159f 0x12cc24a4ad387c2))) (q (q (w 0x299c3a74ad58276 0x6ac55b874e94cf 0xadc2e34ab7835e 0x5e406780ec95af) (w 0xac2244ad982fa 0x175428a857295b7 0x1b36366872715bb 0x136456fc3d11589)) (q (w 0x1b36366849295c3 0x2b5e3048ad70c1d 0x1e2a571c6a5069d 0x12b43068ae5861a) (w 0x2ba61f0844095cf 0x183a575c4930682 0x2bb62568ae595ca 0x15ca577c5630fb2))))) (q (q (q (q (w 0x158c57784cb0786 0x146a577c88b1166 0x164c37c84eb09f2 0xd9c1e283e10ca6) (w 0x16d457384cb0926 0x81c577833f0822 0x23c445985d50a2a 0x282444589af0e4e)) (q (w 0x1f743f08383118e 0x2b9e3f187d90faa 0x162c18882330a89 0x12b4355860f0f16) (w 0xdf41d386cc95df 0x25f41e186bc8d9b 0x137c274858b0fbe 0x1af608d815f0fca))) (q (q (w 0x150c1c78aef0d99 0x46c1f086bd02ca 0x1f643f28ae702be 0x294235ec7d70fc6) (w 0xf8417884330296 0x137c3df859304fa 0x14f429c833f0452 0x15342b187d305ee)) (q (w 0x12a420e86ab0c1a 0x16743d187d50fba 0x8f42ab414b8706 0x1c24573c53f0a72) (w 0xf142c9865909be 0x132c1f083e3078e 0x2594459814b0926 0x222c31888cd11e2)))) (q (q (q (w 0xe0c30988c71412 0x16743f387d50fba 0x52c4ab87e08297 0x1f643eb86bd0b3a) (w 0x183a35ec7e30fce 0x2bce2b18af1861a 0x29aa57ac4ad0f16 0xfe435585930a9a)) (q (w 0x2bde57a833f0b6a 0xcfc26f85b50b25 0x15cc2a685630a72 0x124c26583e10786) (w 0x22cc2ea851515ee 0x222c39388f112ca 0x2bde1c188c71412 0x16d457cc30d0c19))) (q (q (w 0x1e2c57a8afb867e 0xc1c4d64afd895a 0x1b2457583ba95ff 0x23b626586d911da) (w 0x15dc291824d1359 0x182c47683c30ae6 0x2bae36f83f291db 0x132c06483c7078a)) (q (w 0x1b3c4598493092e 0x2c062a685390e0a 0x150a57bcaf70fc5 0x1aac577858b071e) (w 0x2c0e2c5895695df 0x2bbc58186cd0a85 0x46c1f083f9067e 0x1f9457b87e102be))))))))) (q (q (q (q (q (q (q (q (w 0xaa447646cd8fc6 0x13ac1c18b010c16 0x164c2cb87e109be 0xcfc20883f90236) (w 0x1b342ce8afd1272 0x1f543ee86bd085a 0x1af63f187e70fb2 0x126402980c10c4d)) (q (w 0x132a366c3830a7a 0x22cc2198493076a 0x282444588cd11e2 0x6c1a748ed918e) (w 0x2bde04c869895df 0xeec1e083c7009e 0x175428a85090682 0x296424c83ef0afe))) (q (q (w 0x14e429e84e10fbe 0x1e8c3ea87dd0a9a 0x15f429984ef0706 0x2c0e2ac87e11603) (w 0x23c44b286b115da 0x231c504888b0e4e 0x1f6c25384a90fca 0x1754103851a960b)) (q (w 0x15fc584c9af160f 0x15fe463872709c2 0x196437c870915ce 0xe0c3d783e70ca6) (w 0x15da573ca0912ca 0x2c362ac8b0b84f6 0xf2c3a78ae70fc2 0x132c1e183c7078a)))) (q (q (q (w 0x1f543ee888b1166 0x1f6c58287e50fce 0x138429c4b058fce 0x15342ac87e10706) (w 0x2c461f488ec961f 0x1f643ed8b050d79 0xeec2708aee8d7b 0x1f841c18539077a)) (q (w 0x1ac4576854d0ab2 0x1a94504888b12ca 0x1f7425484c30ca6 0x115c228845b0faa) (w 0x6645724b058fca 0x2c5652c84969627 0x2c5e2ac87e10706 0xf0c1e589710aed))) (q (q (w 0x2c4c58dc4cf1633 0x22cc50488f1162e 0x2c163ec8b051116 0x125c1de8181099d) (w 0x222c47886b11166 0x133a58bc3831412 0x2c7644588b31626 0x2c7e2a1837d0925)) (q (w 0x2c8608d84e907c2 0x14e438286cf1629 0x16d41fc859309be 0x158c3f0833f0706) (w 0x2c6a58ac54d02be 0x222c58e88b30992 0x1f8c48d87d9162a 0x28ba58ac7e7160a))))) (q (q (q (q (w 0xcfa517c5b507f2 0x12b43c58a2f15ea 0x1db458287e3162a 0x1f6c35e891b08be) (w 0x1af63f387d90fca 0x2c0257ac6290e19 0x1c9c4b284cb078a 0x282435886cf1166)) (q (w 0x1f84208888b118e 0x1f9c2b18559067e 0x132a580c7e50896 0x2c1644588b31632) (w 0x2c0622587db1602 0x28244b28a550a71 0x6742664a558706 0x16d420f8a54962b))) (q (q (w 0x57c2b187e1067e 0x2c844be4b1d8a9a 0x2c9658989b29647 0x9e4593c2731359) (w 0x2c742258b249653 0x1f9c3ed8b010fc6 0x2c0a580c7d90d7a 0x1ac4367872712ca)) (q (w 0x2c0e44588c71412 0x2c0c58ec99515ad 0x2c0e22587e50afa 0x1f9c3f1856315f5) (w 0x12b43c58b0315e2 0x1af458084a9094e 0x1af63f387d90fb6 0x2bba4e3c9c70931)))) (q (q (q (w 0x194c1de83bb0d4a 0x2b9a57dc45b0986 0x2b9e26583c7078a 0x111c22080d9081d) (w 0x13b4581c3511603 0x156419c833b02ca 0x112c26087e70d7a 0x145450a4b259236)) (q (w 0xbdc5248575064e 0x167c2fe86010a9a 0x231c393857d164a 0x28563f28a0911ba) (w 0x1552592c5591635 0x15562fe86010486 0x1c2459287e70b3e 0x285426783c50cb2))) (q (q (w 0x282446e87d50fba 0x1f843f2845708b6 0x63400b87c6942b 0x69c3c5813b14ee) (w 0x64c26783cb0e9e 0x1422592c7a30fba 0x2cb61a88b2b8a42 0x51c1e080990c4d)) (q (w 0x1e8c3ea84410682 0x1b3c1c184970d62 0x1ebc1f783e11116 0x285458b83c50d46) (w 0x115c22f876d164a 0x1f74225891b08b6 0x1b3c317848b0faa 0x28563f2888b1166)))))) (q (q (q (q (q (w 0x2c163f385591609 0x17542fe851512dd 0x231c3938b050b3e 0x132c1e18a0911ba) (w 0x73a582c88b1166 0x180415082070aa2 0x26c434e85d50bfa 0x1ebc57383e70b3e)) (q (w 0xf1c1e28b050fc2 0x1c9c46e8a150996 0x222c4638a091166 0x1f943d187d50fba) (w 0x2b9e19d8b02942b 0x1612581c0f10889 0xe0c57d4b0589c6 0x1f742ac8b0f0fc2))) (q (q (w 0x1f9c25384a90faa 0x1f9a592c4510956 0x259459284ab15da 0x1f944458a090d62) (w 0x2cb435e4aed942a 0x156458784ef0fbe 0x1f9c2be848b0982 0x1af419d8ad6961f)) (q (w 0x2c3c3f384c10d7b 0x1f82587c57d0916 0x1f542a685590d9a 0xd0c35186bd0f46) (w 0xfa421a84330692 0x1b3c4b28b0f0fae 0x1f744458a090d86 0x15f424584c10faa)))) (q (q (q (w 0x12ac3f384a70952 0x142235ecaed142a 0x296424a46cd86a2 0xd442234a1587c2) (w 0x2bb619c816494b3 0xcdc0a186b707e5 0x2c5c47883c5092e 0x1f741c187af1412)) (q (w 0x13a45964b0f8faa 0xb7416c89ac962f 0x2c960c98a49064e 0x2794597c0c907e5) (w 0x139427f83b51372 0xcdc34e86b70dd2 0xbdc59284cf078a 0x22cc2fe86030ba2))) (q (q (w 0x222c4ba88f111ba 0x1f543ee88c71412 0x15643f3855d0a9a 0x1f840af8b170fbe) (w 0x115c22f876d161e 0x2c963f1845b08a2 0x2cc61b7836b0ae5 0xf54599c19f0e9d)) (q (w 0x46c59183f9067e 0x15dc1ba8574966b 0x2c6c59a8a49166f 0x282444588f11166) (w 0x115c58787e10fc6 0x246c592845b08a2 0x57a587c7e50d7a 0x2cbc2494b1b962e))))) (q (q (q (q (w 0x2bbc1dd4b2593ca 0xd544494aef877a 0x13a45768b209127 0x9ec2bc4aed8916) (w 0x13fc597c5151643 0x1ba459284e5076a 0xcdc34e874f0d6e 0x16a41e183c50796)) (q (w 0x237445985fd0996 0x2824445897511e2 0x1f9c3ef835d118e 0x14cc2ac8b1b02be) (w 0x10b43f187d50fba 0x158c3f34b258a9a 0x104420b833f0bfa 0x6041e04b358a9a))) (q (q (w 0x175459687df09f6 0xf145758417166a 0x132c06484df078e 0x1ac445984970a72) (w 0x1c9c478896511ba 0x231c504888b1366 0x2c943f083830f5e 0x10b43ea87dd0a9a)) (q (w 0x132c1e18b22964b 0x282444588f11166 0x1f8c3f28b0f164a 0x9ec59b4b238d7a) (w 0x22cc26583cb0e9e 0x2c3c5928b231116 0x2b72591c7e50d7a 0xf1c1e28aeb082e)))) (q (q (q (w 0x125c26580c90786 0x222c39388f11166 0xe0c3d788c71412 0x10b45928b230fc2) (w 0x1af43f287d50fba 0x13a452b4add961e 0x125c02683c09647 0x141400e88a30c36)) (q (w 0x238437484e5086e 0x22cc26583c50d3a 0x23344ba88f10d62 0xfac4638a091116) (w 0x2c961a388ed07c6 0xd745918b358fbe 0x14cc2ac815f0676 0x1f8c3d187d50fba))) (q (q (w 0x1f5c47683e10d7a 0xf0259ccb0f15ba 0x2cee1a48437002e 0x14c1e383c51232) (w 0x22cc24b853d0996 0x233447889650d62 0xe0c4638a091116 0x1f742a68b390fc2)) (q (w 0x2b743eb88ed0f46 0x13a43ef4b39961e 0xce41ae8165164a 0x1f543ee85330236) (w 0xf843f1848b0f46 0xd1c0ed4b2591da 0x14c59ec3c10a7e 0x1ba459d861b009a))))))) (q (q (q (q (q (q (w 0xf1c1e2869d11c2 0x1ac445984970996 0x222c46688f112ca 0x1f841c188c71412) (w 0xfac1f18b39164a 0x1f7456e87d711da 0x2c3c35e87a30faa 0x123c0628a7695bb)) (q (w 0x2c3c0a18498961f 0xef41a5804f0c4e 0x1ac429e8afb0776 0x282444588f112ca) (w 0x15342ac87e10706 0x114425587e70f46 0x116c35184c3098a 0x129c25487d50fba))) (q (q (w 0x2c962748542961f 0x12b43c58b0f15e1 0x2b743f284ab0fce 0x177415185ac961f) (w 0x2cfe1fc85929673 0x14e426f8b2d15f9 0x153458d87e10706 0x259457884ab0fce)) (q (w 0x1f9c256878b1412 0x2b7435e87e30956 0x2c6e2da8b3e95fb 0x2be259ccb390ba9) (w 0x1f9c4d78b3f8b3a 0x9ec18683269683 0x1d3c5a082cd035a 0x2ce427d83bb0796)))) (q (q (q (w 0xcfc1ae83370e3a 0x13ac1c185391636 0x15342ac85630fc2 0x12a43f187d50fba) (w 0x1f9c256878b094e 0x259446387270956 0x1f7c44586b11412 0x1e2c3f28afd15e2)) (q (w 0x2b7425587e7095a 0x290a57ecb0f0d7a 0x1ba434e835d0296 0xe0c29c84df03b6) (w 0x1f742a685590fc2 0x1f9c25384a90faa 0x1f5c3ef87e30956 0x1af456e8b0f15fa))) (q (q (w 0x28244b288c70e4e 0x1f9c256878b15e2 0x1f820a5cadd0956 0x1af62a685590a7a) (w 0x1af430782f70d5d 0xf041e38919009e 0x12342478b3b0776 0x23344b286b10866)) (q (w 0x231c504888b0c62 0x1f5c0a583470c26 0x12a43d187dd15fa 0x2c3c56e84ab0fce) (w 0x12362db85948297 0x1564247c5631385 0x2b7639d84368d5f 0x2bf61cf839b0775))))) (q (q (q (q (w 0x15cc2ba8b2907bd 0x145456b833b067a 0x18242ce82b70baa 0x189a587c7e50c1e) (w 0xefc1dd8051002e 0x81c2d689ae9653 0x1c7c59c851b0396 0x1c9c329869d0df2)) (q (w 0x29ac28441cb918e 0x29ae2908341076a 0x26b42ce83070c19 0x15e428a85230baa) (w 0x14225a0c74f04f6 0x10cc2908b438682 0x2d162088415067e 0x1c9c3ef85651681))) (q (q (w 0x21c25a0c3c3118e 0x148450e8b231122 0xfd2448c3390676 0x2d1e2198437018a) (w 0x57c3f08539076a 0x1f7c3f181db1122 0x26c2448c3c30a9a 0x1ad4448859f160e)) (q (w 0x1a7447086f90dd2 0x2d043f384b50ca6 0x1f741e383c50796 0x1f5c0a587e50faa) (w 0x1c9c4668a1f1236 0x22465048965118e 0xd7419f83fd0d5d 0x17c43ea87dd0396)))) (q (q (q (w 0x1892357c7e30ac6 0x1bec29c83870202 0x81c284851b09be 0x1754290801f0682) (w 0xcfc21a8433135e 0x10441998415083a 0x1f7c3d187d50d5e 0x25944638727119a)) (q (w 0x1f842b1854d1412 0xfb459443338ab2 0x19641a18433086e 0x2d1425f86d30daa) (w 0x1f74199857d09de 0x1f7c3ec87a30faa 0x17c435888c7119a 0x13440cc85630ab2))) (q (q (w 0x2ce2199c88b1166 0x1954284871b0a2a 0x146e26f87df03b6 0x15fe1f68aa50afd) (w 0x146c2bf81830869 0x1af429c8341009e 0xe6c57e83bd1676 0x1f841998331066a)) (q (w 0x1e8c3ea85f10ab2 0x25944638727119a 0x13442a686b11412 0x1aea198c88b1166) (w 0x10dc06283f51652 0x2b3c29c43338866 0xf844e484e90fc2 0x28244b288c70e4e)))))) (q (q (q (q (q (w 0xcd61a087e30fb2 0x15fe0af852110e1 0x15fc3f083870a71 0xcd421a81010c4e) (w 0x1a7435186e903b6 0xccc1a083430692 0x1e8c3ea87dd0fc6 0x259446388cd0fbe)) (q (w 0x153444586b11412 0xbdc52483268d5f 0x167c4d885ff059a 0x1f9c25c84b50d5e) (w 0x224426881930662 0x246c3eb814b0fca 0x22cc50488dd143e 0x1f82198c54d1116))) (q (q (w 0xd041da857f0a72 0x1ba435a81db168e 0x1f741e3869d11c2 0x1f8c2a687df0faa) (w 0xf1c1a183328d5f 0x231c3938b088d7b 0x1f841c3822a8dab 0x60c1de837d164a)) (q (w 0x1b542fa8335086a 0x2d1c1a48b1909a2 0x1be437486b503b6 0x1a7435188e10396) (w 0x22cc3ef87dd0ca6 0x222c35886bd0fc6 0x1f543d188c7119a 0x146c19a84348457)))) (q (q (q (w 0x13441de83410306 0xe941cf839b15fa 0x23343ef822b0972 0x22cc35888c70e4e) (w 0x1be436a422b9116 0x60c1df43358ca6 0xf1c1a184d1086e 0x1f9c25c859f066a)) (q (w 0x1f74115857d161e 0x52c26087e50faa 0x233450f891b0fae 0x22cc35888c70e4e) (w 0x26b2115c3311116 0xc4418785110412 0x183c1a085150aea 0x1e2c3f384330baa))) (q (q (w 0x12dc25a8415083a 0x233439383310456 0x246c3eb87e5118e 0x21c2115ca1f0fbe) (w 0x26b419f85231662 0x91c15b85b50716 0x183c30488eb164a 0xe4425043318ab2)) (q (w 0x2d1a28dc153074b 0xd7419b46bd8dbe 0x2d1c1f086b70236 0x1f8c3ea87dd0866) (w 0xcfc1fe811a8df3 0xf0c52484d08e37 0x12fa448c5730aea 0x164a25fc6590da6))))) (q (q (q (q (w 0x137c28446d387c2 0x32c1f849c98b06 0x46a50fc5850b06 0x2a9a552c403162e) (w 0x127c1c8838b08e2 0xe2c2a14b07893a 0x25dc2884b178ab6 0xe440a8890706aa)) (q (w 0x2aba4bbc49d093e 0x15644ab8ad7084a 0x25dc2ad892e9683 0x54c48348919122) (w 0x24be24e84a1080a 0x24ba4bbc3050019 0x2244277850906aa 0x14541b183bb06fa))) (q (q (w 0xcd42ea835d078e 0x1f543ee857d0b3e 0x22cc35888c70e4e 0x112219ac4f91116) (w 0x12241aa8891821e 0xe340a88aa7120e 0x127424f8339067a 0x1f8c2018aa51386)) (q (w 0x8ac26087e5066a 0x12d425c814b0fb2 0x29fa19ac4bd0f16 0xe2253fc3c30796) (w 0x2d161df83bb00a2 0x29fc50f84fb09c2 0x196447086a70d6a 0x167c2ea85150a2e)))) (q (q (q (w 0x1c9c38b87d50fba 0x12e444586b1118e 0xeac05b44fb896a 0x9c3b681a708e2) (w 0x3c4313844901e6 0x6340c580870126 0xf0c1e384c70d46 0x12e43d187d50fba)) (q (w 0x4c25e878b096a 0xd04448876c8a2f 0x145c26883bb033a 0x241c553870f0e9e) (w 0xdf409b806b02a2 0x1e2c201849d093e 0x13ec3ef4517897a 0x1f8c21687e5066a))) (q (q (w 0x222c35888b30a2e 0x1f641158613110e 0xedc0c643358296 0x12fc09b819909a2) (w 0x16841be83810942 0x1f7c27085830a72 0xfdc19f835d165a 0x1f8427789c307c2)) (q (w 0x2c3c2a685590ac6 0x13043f287d50fba 0x1c5c30988870456 0x28244b288c70e4e) (w 0xcd43f3888b1166 0x13ee2be814b0fb2 0x270c2b1827b0af5 0x1c7c59c8515114a)))))))) (q (q (q (q (q (q (q (w 0x1f643ea87dd0d3a 0x69c05b471f8fce 0xeac2248489004e 0x270c04380f10672) (w 0x241c452818d0316 0x1e2c2ea81510a2a 0x1c7c20884b7083a 0xf141e584c70e9e)) (q (w 0x13043f283c3078e 0x12740358aa7026e 0x1f8c20187e7093e 0x43c501471f8fb2) (w 0xd0422488919482 0x1ac38f84d10776 0x100c24e849f06fa 0x22cc19a84fb0fc6))) (q (q (w 0x222c44387270d62 0x1f641158613118e 0x224c49743358296 0x1f743ef8afb06fa) (w 0x1db422b842d0faa 0x241a27dc44b08be 0xe2c583899d080a 0x43c497471f8722)) (q (w 0x2d141a084470e3e 0x130c27d84e10fc2 0x1f543ee86590d4e 0x117c3b6845b08ae) (w 0x1e2c25c87d90896 0x1c5c3588a1f097a 0x238435a88c71116 0x1f543ee84b90b3e)))) (q (q (q (w 0x13ee22b845b085a 0x13bc2b18b2d067d 0x62a449cb4115ae 0x2abc4494a0381e2) (w 0x1f9c22587df1483 0x15f43f2833509f6 0x29fe0a587d90456 0x151412383910465)) (q (w 0x1f9c2ac860f0a86 0x111a57dc4f909da 0x174450184ff0682 0xf842508583026e) (w 0x158c29c89c306fa 0x1f945578ad70a9a 0x1f84270857d0896 0x25d430988870fb2))) (q (q (w 0x28244b288c70e2e 0x13ec3f38a7f15f6 0x52c3ec822b0afa 0x13ee3f28335098a) (w 0x1f8a501c4031559 0xcd42258a0309f6 0x8ae0a587d90456 0xbdc19ac27b064d)) (q (w 0x167c27dc601059a 0x8a43e94a7f9362 0x1f543ee86a30c4e 0x14844e44aad8f46) (w 0x2ab420885a1067e 0xed43ef853d0202 0x10d41a083470692 0x1f844e183e10866))))) (q (q (q (q (w 0x2c3c2a685590ac6 0xf2c3a78a7f0fce 0x64c26583c7078a 0x1c9c4b288dd1166) (w 0x222c4d988cd0e2e 0x13043f288c71412 0x8ac3eb814b0fb2 0xd7455449c98afa)) (q (w 0x290c12182a1040e 0x17f430085d50bb2 0x1f7c3f287a30fba 0x2c941c5871a9487) (w 0x15fe438857f0a42 0x290c1a085a90df1 0x1f643f284e90afe 0x15fe3ef87e30fae))) (q (q (w 0x1bf42a882a10c51 0x17f430085d5040e 0x231c39389af0daa 0x2c2a36aca0911ba) (w 0x1f8436a85a90d5e 0x1f943d187dd0afe 0x23344e487d70296 0x23744b288c70e4e)) (q (w 0xf141e383c31412 0x22cc26583cb0e9e 0x26ba2bfc22b1116 0x64c50488dd09f6) (w 0x13ec2d486bc89f7 0x1f543ee857f068e 0x27243eb814b0fca 0xf1c46388cd1366)))) (q (q (q (w 0x132c1e5874f078a 0x15fe115888b1166 0x231c3938b2f0ba9 0xcfc2a68a6a8b53) (w 0x105c49c86090866 0x10443f085a90b3a 0x1f743ef81cb0662 0x231c46687e30faa)) (q (w 0xf1c1e18a0912ca 0x132c1e5874f078a 0x72e3f3888b1166 0x60c198cacf0781) (w 0xd1c219843707c2 0x231c46689b30396 0x27242bf888b0d62 0x52c3ec87e50fae))) (q (q (w 0x224454641838456 0x127424f838d01b6 0x100c55281cb9386 0x674583876c8aff) (w 0x164c2cb857f09d6 0x16742cf87e30806 0x2aba27dc9b309f6 0x6743b6889308ce)) (q (w 0x123e2478b0e8aff 0x123c1f08ab30b11 0x1f84270857d0982 0x15f42bf87df161a) (w 0x123e46387270e2e 0x164c2cb81cb09d5 0x100c2d4859d161a 0x13ec3f3848f0fc6)))))) (q (q (q (q (q (w 0x132c1e183cb0e9e 0x1f9444589b31166 0x52c3ec81830456 0xc04143894a8307) (w 0x4dc0a9878b0fa6 0x241c1c887d1094a 0x167c22586cb005e 0x15543198a1e8397)) (q (w 0x1ba438586b509c6 0x2cca247c69d11c2 0x22cc1bd84cf07b6 0x160c0fa87190086) (w 0x148426f899d0a22 0xf1419f8b2d06a2 0xf841fb848f072e 0x1f543ee85330396))) (q (q (w 0x115c228845b0896 0x167c22f876d0fb2 0x2c64577437b89f2 0x1a9435a8a1f0a6a) (w 0x15342a7865311c2 0x1c5c46e86b10bfa 0x1f844638a091116 0x1f543ee84f906f6)) (q (w 0x167c22b845108b6 0xd4c38f437b8fc6 0x72c20289e1120e 0xe441c5845f0eda) (w 0x167c2fe854d0a86 0x153c36f8a1e8397 0x17f40e587e109c2 0x231c504871711ba)))) (q (q (q (w 0x167c1bd87df09da 0x1f643ea87dd0fc6 0x280c22b845108b6 0x1f6448d844b0456) (w 0x72e3f281830296 0x161450f80cb14a5 0x1242e881eb0b06 0x241c3e884ff0a0a)) (q (w 0x1b2c220802f0682 0x114422587a30faa 0x154c29c40cb88ae 0x186c35186230702) (w 0xa240f180490c4e 0x111c08787d1120e 0x13fc28083410696 0x160c2c485d10b46))) (q (q (w 0x1f7406583e1080a 0x116c22587a30faa 0x117c3b687d908ae 0x259452087df09c2) (w 0x231c50489750e2e 0x112c3f18b410fc2 0x1f643f281831236 0x32e0e587e70296)) (q (w 0x32a0e5c9710af5 0x1f6448d844b1406 0xef2065c1830296 0x16742ca414b86fa) (w 0x144c1b7850a8307 0xdee19d85ca8457 0x11221c0c0930d31 0xd54223448f81e2))))) (q (q (q (q (w 0x13ee45c818a894b 0x154e1b983771149 0x15fe25080dd0819 0x16a619e838b148e) (w 0x1354225847d0b71 0x1f943eb833b131a 0x16e606587db0e56 0x22ac0dc8ab90e9d)) (q (w 0x32c3ed87d70fca 0x18ce1f0840d01ba 0x1cac19d85c30b72 0x1f8c06587db0b52) (w 0x1f6c0d88ae08b73 0x263426c45c38196 0x2adc4c985c28d97 0x1f6c3eb87d907d2))) (q (q (w 0x23043c587e50196 0x1f641f487e70b3e 0x1f8c2dc87e50fae 0xcf455a86ca8b73) (w 0x18ca2e1c0cb0fb6 0x170c39589c30676 0x12622e1c0cb0fb6 0xfa4319c3830292)) (q (w 0x282447885c30fb2 0x1f8c3eb85b90fc2 0x2a743ed45b98fa6 0x4dc0ac45c38196) (w 0x264a36ac49f0b2e 0x47430988870b86 0x16e43e980cb0fb6 0x170e08288a28b73)))) (q (q (q (w 0x170a36fc3e10865 0x125421c84930286 0x6e4548874e8b87 0x1cae32a81da8e3f) (w 0x135a449c8710fbd 0x2b7a460c6cb08c6 0x287248dc4d507ae 0x2b4a4a5c3390a42)) (q (w 0xf842c3497181e2 0x2302520c49f1393 0x32c3ed85b9158e 0x290e1be84a08b73) (w 0x2b141d6833d15ad 0x1f6c2dc899309b2 0x18bc4da4a538196 0xea4250888b026e))) (q (q (w 0x32c3ed85b915ae 0x16e619e8a530326 0x299a4dac56315ad 0x18bc0d8878b0372) (w 0x2b142dc87d91116 0x294c0c980cb0fb6 0x299e549874e8b73 0x1f6c52984d507b2)) (q (w 0x1282535c5b90196 0x103400580dd072a 0x1c7c3ed4a7f9386 0x1c7e3b681930196) (w 0x32c3ed8a6b08fa 0x29ae3eb85b914a6 0xf0c52981930d2d 0x11a426a83d90e9e))))))) (w 0x32c3ed85b914d6 0xb73 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(16,127242025229758921382625287),(23,118761685926023),(44,126033247002113479417102347),(50,129207784038539),(51,139103993348266),(101,136348032573486),(122,16617195862012337758505627821839409158),(141,1094503916161794094),(142,133605763907630),(165,183632065593358),(171,14631010459),(172,1414228693312036890),(175,1094505017351143470),(178,1062978719844090060),(179,1094501168389357614),(193,133605830836341),(195,1094498418201002030),(196,31133086873864435642056721),(225,91819019944070),(226,94018043199622),(227,98416089710726),(228,124804368777350),(229,1062977069367279632),(231,14905419600110310195234),(232,92918531571846),(233,95117554827398),(237,194621209362531),(246,10846928735012546469894),(247,10847144907794660253702),(248,10847144912192706764806),(250,11275657350),(251,15436415143),(252,15436406918),(275,2170465435547780508135207559380998),(277,127008761258150),(278,10994736874783114616842),(279,10994736881380184383498),(281,11544125578),(282,15704883371),(283,15704875146),(325,11289920813158069854226),(326,11289920815357093109778),(328,12081062034),(329,16241819827),(330,133052988022930),(331,16241811602),(341,116560246309013),(408,1504322686158422030),(409,465561775529085388878530137027915274534946),(410,103366442352785),(411,14794739153262386675778),(423,12027736550504451858438),(445,1135043461982527668),(448,2028448957264014187361744988528646),(452,12175328519691929477130),(466,129207314366603),(504,12470404365078758055954),(505,12470512451469814947858),(506,12470512453668838203410),(509,118211795427475),(545,7933045819780329840787),(568,119311441690777),(582,1139544311555596466),(583,118211594469399),(594,1040450275608019079),(607,2515266406971510306941989988876316),(625,194620672491619),(626,194621209395299),(627,1090000867430719627),(629,15705358563),(630,16242229475),(631,16242262243),(637,38689205310393581574504470),(646,1044962122311188519),(651,3925385819708426063824624989416094934047064110),(653,129207314391179),(654,1621361843598065704),(667,16617195862012035563948715911726358534),(681,139103993274569),(682,940944446829403436780087902284),(683,1639378441399271468),(703,8929210537655790100682),(712,2332724719933960997886116241883142),(724,1090000317138518221),(726,13724936101522781667380),(732,136355683237934),(737,471007622343867407425545154851793451663394),(770,9335169520462418518216),(777,3539072),(781,14351864145614343323654),(782,2941243),(783,14499438098204019736582),(784,14647012050793696149510),(785,14315123789751604543522),(786,14942159955973048975366),(787,15089733908562725388294),(788,15089887040847405711394),(789,3449143),(790,3481903),(791,3514655),(792,3547451),(793,1558304301049856059),(794,14499591230488700059682),(795,14647165183078376472610),(796,3481873),(797,3514641),(800,3416349),(801,3514653),(802,3383583),(806,70370891874318),(807,120410281820299),(808,14794739135668052885538),(809,14499591248083033849922),(810,3187043),(811,3186987),(812,14647165200672710262850),(813,120406859243667),(816,3285347),(821,2482304),(823,3547439),(826,282280554095039643588122443794),(828,1035946675981140168),(830,1400645325454360590),(833,3547447),(834,3121467),(835,2580783),(839,139104530301141),(842,80273610948675),(843,7969961784136524103697),(844,2028448957264014187361744988487686),(845,3318099),(846,14942313105852063088706),(847,80273610948709),(848,576511335945879578),(849,15052993570294320398402),(853,9003074010814876442670),(855,33070288294647254669951137506668240446890135093294),(856,3514703),(858,3187027),(860,1035908187906162790),(862,465525221475247569240901896396297158049858),(863,12416606354),(865,3514711),(868,3383643),(869,15101231264),(870,1044962122311327945),(871,3514715),(873,134156727894099),(874,94909679945351480543248443),(875,1089951383434608754),(879,1540347076943732806),(880,702641815480746012),(882,1116972981198831736),(883,1053922586415644778),(886,14020628948305098670140),(887,13872496542762679066649),(888,1117022465396637777),(889,15839133801),(892,56829263468339544744214227589519687726),(895,2973999),(897,3481963),(903,576514084523163665),(904,563003285842886688),(905,316950433453554850310979813432),(906,3039535),(907,3449203),(909,8966176086145489240110),(911,9150310223671418609710),(912,563003285842821152),(914,11179190810219624415279),(915,3449209),(916,1544791853705740358),(917,213862662848611),(918,12322906983029065572432),(919,65289927007730390995943456),(921,3121280),(922,123709555343537),(924,11326598117525976858630),(925,5838848023),(926,1612413468148555846),(927,11879669898),(928,360326455244308497),(929,2809984),(930,15839396001),(934,1540279456911474713),(949,684627416971264024),(964,623996741945458425266920063176),(978,70370891841553),(980,80273610948662),(982,80273610948666),(983,576519582350270546),(985,963869287847886934),(987,981864992377716826),(989,1008886590141939808),(990,1414163272303001629),(991,133605831123122),(993,1094503367010066636),(995,57491443542417847953801364110403911686),(997,1121529913382019285),(999,1135006073687965820),(1074,1094495120471548102),(1075,119311240405195),(1076,360326455244275726),(1077,2941231),(1078,1288079525166710806),(1079,123151745507355),(1080,1094503917638443206),(1081,126458467762203),(1082,38689205292379183065022478),(1083,3383424),(1084,810746350761476242),(1085,576527279736946744),(1086,576514084792041504),(1087,576514084792107088),(1088,576514084523606048),(1089,3481959),(1090,1914086473058533414),(1091,3547423),(1092,11142297321521979711530),(1093,3506304),(1094,2351232),(1095,2482463),(1096,7932780071111652392993),(1097,8966176093291911364654),(1098,1288079525166710798),(1099,11142315338119512449038),(1100,1135043461982617785),(1101,14020088512500382261301),(1102,118211527385238),(1103,166578159304718),(1104,1288082823433101326),(1105,247615514018863101733507317766),(1106,139103993397456),(1107,1139498677192310924),(1108,119311173296331),(1109,123709756276890),(1110,1121523864993988761),(1111,103914385932346),(1112,963850593868234838),(1113,3514721),(1114,3481935),(1115,2744623),(1116,10589007612394074669088),(1117,2842939),(1118,3416379),(1119,2580767),(1120,15101255840),(1121,1134987379708313724),(1122,20106703344301110340738612848971055138),(1123,3440768),(1124,1544765462205054998),(1125,1292563883072208918),(1126,3449175),(1127,2810143),(1128,3247018808625516986390),(1129,3383639),(1130,2547999),(1131,576487143736918030),(1132,1117015867252219958),(1133,316941969902780279295553617942),(1134,3416445),(1135,1121530462063755417),(1136,14315123807345938333762),(1137,1139547611231617208),(1138,2580791),(1139,18136064257745605194104854),(1140,1139547611231699122),(1141,1094504467595583658),(1142,38689205310399632647053394),(1143,2892111),(1144,3416411),(1145,1139547611231748312),(1146,27506014208576270392041489),(1147,157785287868430),(1148,1121524414682021974),(1149,136354475286653),(1150,139102181236912),(1151,136354475286582),(1152,157232310435857),(1153,3247018808625516953614),(1154,64680778291616898558902286),(1155,80273610948654),(1156,1117019166458519654),(1157,1771099121151471960078),(1158,127557309145261),(1159,13960028327),(1160,1117022465396441256),(1161,126454307012635),(1162,70370891841550),(1163,14564270256),(1164,2028466291749516060052333485178886),(1165,123709554688046),(1166,9298167939323382202461),(1167,129206173802669),(1168,94905289007684416478355482),(1169,136351858401432),(1170,3039547),(1171,6494024117452704669832),(1172,15570698349),(1173,8080646800016091431062),(1174,1035947767102824487),(1175,8080642289265879859246),(1176,16926990841658739207225358),(1177,16616688732438838669006218255830958086),(1178,2028404384168011861222355525255174),(1179,13873000952519625441336),(1180,16980541645),(1181,3416435),(1182,11142315338119445266446),(1183,13651153631026661179442),(1184,8301976126176436158490),(1185,136347495784491),(1186,11585073224686030372890),(1187,129758144315491),(1188,13208332681418425950255),(1189,1135035764461666505),(1190,1062972671053398160),(1191,1666466560019808306),(1192,916185046192427001450292985930),(1193,16979501117),(1194,1418664672638681126),(1195,16980541675),(1196,1117027414004408500),(1197,16980082805),(1198,1400652473420890154),(1199,16980476085),(1200,11585073225236054728730),(1201,13355929156954310008879),(1202,3416427),(1203,2974007),(1204,6235720152578331345032),(1205,16980082797),(1206,1950091627960090666),(1207,15570960493),(1208,118761684885527),(1209,1094495120404332698),(1210,3449191),(1211,851274898848587915),(1212,118211594494102),(1213,8486470663288355209350),(1214,1117022465396703432),(1215,134704738697416),(1216,123709622509772),(1217,8080646800015419990166),(1218,136904298930380),(1219,119311240364231),(1220,9298280542513307254996),(1221,136903694131305),(1222,15101231313),(1223,9150598488137598763160),(1224,136905573728361),(1225,15101141152),(1226,139104060383445),(1227,119311374540934),(1228,1094495120471548054),(1229,129207314784410),(1230,968386083359498375),(1231,133605361361050),(1232,136905573990569),(1233,9664118799),(1234,1288061931168702481),(1235,183631797157962),(1236,333304857480085518),(1237,15101173905),(1238,98967590600750),(1239,576527280542253112),(1240,4722929499351238246456),(1241,576514084792107040),(1242,1139547061408661709),(1243,73753441132045579415355603),(1244,563003285842837578),(1245,576509136654188569),(1246,127007620407462),(1247,1099011915513651410),(1248,1292566082363932698),(1249,128657559011532),(1250,2066283061724913516558),(1251,61484137894018148777336250832507191355),(1252,1666447868389384242),(1253,15839592617),(1254,136904701509808),(1255,576491542320398361),(1256,83568722558999),(1257,3473536),(1258,123709622419609),(1259,13960085609),(1260,1558314197728321565),(1261,1044954424790089901),(1262,702611573608661019),(1263,1288061931168702486),(1264,7933050323380293140618),(1265,702645114417455128),(1266,12765709902292852490266),(1267,1139539913509281994),(1268,1540287703315832914),(1269,130307900211400),(1270,38689205292379185883955232),(1271,1558304301049856026),(1272,1292563883072307222),(1273,118761685827607),(1274,1288077325271040026),(1275,136904298914000),(1276,576493741612089370),(1277,1067482312961105966),(1278,3247018815222586720270),(1279,127008760996006),(1280,12987084341976047886368),(1281,1094495120471547950),(1282,576509136654090262),(1283,576510784042172438),(1284,3408000),(1285,4722929486155286315037),(1286,8301759962742050570286),(1287,576529479565672540),(1288,576509136654188614),(1289,1012721393541574235948188811274),(1290,1558361475721682990),(1291,15101198369),(1292,183632468197446),(1293,576509136654090295),(1294,1135035764528775372),(1295,916177787583101432530488442964),(1296,68008017749913408490889262),(1297,2973824),(1298,576529479565541436),(1299,157232310468625),(1300,576493191252230170),(1301,1121529913381945557),(1302,576491542320398358),(1303,76473524181140849449738393),(1304,1950088878576943126),(1305,1121523315976634537),(1306,1414180314733232170),(1307,8560329705974331408583),(1308,1044962122311319752),(1309,15101198425),(1310,136905574113496),(1311,139104933011692),(1312,13651576987533643243570),(1313,14698102859),(1314,129758143275051),(1315,129207314825421),(1316,97313288994849),(1317,9187514500331140169928),(1318,38689205310393584393125905),(1319,1558296054712582203),(1320,2028456387322249135360833805762570),(1322,73753441059938500239777883),(1323,9298276039463033012434),(1324,1040450275608436886),(1325,891425031574011810672575840326),(1326,136905037242576),(1327,1121530461929537689),(1328,136905574064344),(1329,1612416766616289350),(1330,1396163716999209010),(1331,8301759991882732724270),(1332,9664053263),(1334,981902380739747991),(1335,282281160218219458583758716934),(1336,123709018054801),(1337,123708816728209),(1338,10552551008594815541294),(1339,70370891874326),(1340,15101198525),(1341,134156727500883),(1342,15571099856),(1343,8929278094399113953484),(1344,127558852591655),(1345,1540279456911474734),(1346,4722911482202137485337),(1347,16980476065),(1348,114362968268961),(1349,14020592919508079771740),(1351,136901614207022),(1354,14698102867),(1355,9187573047126564462797),(1356,129206576349357),(1357,940873120095320660024565923891),(1359,1666466567536140370),(1360,13318999627365622546498),(1361,4464503924086947323918),(1363,7969961829221534875694),(1365,34760602292582301121052759),(1367,986407080080089134),(1368,63225878437934),(1372,68008017749898014723784721),(1373,70370891874321),(1374,68009862604468062806982673),(1375,986407079944831022),(1376,15100805201),(1377,136904298897568),(1378,1013422079767216174),(1380,14698496027),(1381,136905573990561),(1382,1121515068766970017),(1384,14697521227),(1386,1558314196654506013),(1387,1139547061408858324),(1388,64080005226082965445083276),(1389,968389378673074311),(1390,1540279456911376430),(1393,14462706768234112671750),(1394,139104058982428),(1395,8929264583050610270409),(1396,118761685827667),(1397,2312442308819152052944432278290450),(1398,856727958136946414655665561646),(1400,16980476061),(1401,16980222109),(1402,13466573562360965169186),(1403,2028448957264014187361744988528650),(1404,16980541597),(1406,183624683593798),(1407,1139514621117661230),(1408,8929206035155875692742),(1409,118761685925911),(1410,111838699131638170830815282),(1412,931039717589282765552942252104),(1413,15839395985),(1414,139103993200785),(1416,38689869415704834284912727),(1417,1139540454606749729),(1418,12987084341976316444697),(1419,129207784661197),(1421,1139544311555875029),(1422,1139547061408858329),(1423,104580791318338377941213266),(1424,15570960529),(1425,76171477315286115515269330),(1426,1094504467595583690),(1427,810745250981224494),(1428,1012735900393173226457181380626),(1429,127008761258182),(1430,127008761372873),(1432,15839338695),(1434,172118126096472547528149121206851792287071798636691490),(1435,15839338672),(1437,12619077197077225750535),(1438,7343108839019231020106869262073870),(1439,16979828853),(1441,127558852821063),(1442,100957481266341228285886534),(1443,846853145309220565352855535686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2209581,get4 s2209581 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2209581 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f6c2dc89930239 0x14844524a538196 0x4d406680ee94d7 0x299c3eb40cd8266) (w 0x135450183d914cf 0x1f6c52985b9023a 0x1c7c3eb4a8d8196 0x474546846908fa)) (q (w 0x294c06587db0b72 0x222c3178a748e3f 0x294c38f87d9151b 0x1cba548c0cb0fb6) (w 0x1f5c26a83c307b2 0x1f6c2dc811d1522 0x2a4652981930196 0x2a442348a8d0fad))) (q (q (w 0x1f6c08e871f0fb2 0x32e52985b90196 0x17a22dcc46f067d 0x14a44e5471f8b3a) (w 0xe2c123833f135a 0x150c2a285bb0b7a 0x294e2ac89570c1e 0x7d22fac5f50a71)) (q (w 0xdf44a84a8d8062 0x254624f84a107c2 0x2a362858a8d0a11 0x111a548c2e10ed9) (w 0x2622549c35108de 0x241c20283ff132e 0x2a76284850b0062 0x147c51e84211311)))) (q (q (q (w 0x15042b988a9154b 0x127c2508391153a 0x28cc54648a98a3e 0x12741c5833e953b) (w 0x265c1b6843b08ca 0x14242858031153a 0x83c59383de8063 0x15044cbc5750ae6)) (q (w 0xcec19e85bf093a 0x28f44c485ed154a 0x15d2552c51f0062 0x15ca554c54104f6) (w 0x1032556c55b07aa 0x127406e841f0b72 0x1c3c3a78aad1552 0x2a9401881370896))) (q (q (w 0x1f6c065851f1152 0xfb408084388063 0x12d42d28554881b 0x189430d870b11c2) (w 0xf140498099081a 0xd1c1dd83c1078e 0xdf41c88aa70fae 0x1f543ee849d093e)) (q (w 0x10e22aac5330f46 0x1f7c3eb83470e76 0x14a419f45b987c2 0x2abc454c9890e17) (w 0x1f9c3f185550b72 0x15562768b170fbe 0xf941e383c50701 0x103421983bb0782))))) (q (q (q (q (w 0xcfa1c0c3471676 0x10ca2dcc46f08ca 0x1f5c1a3838115a2 0x2c5c2aa844b0b72) (w 0x1f8c3d187d50fba 0x22d401884ed0fbe 0x28244e988cd11ba 0x1f643ed80cb118e)) (q (w 0x155603482328063 0x132a292c5250d99 0x28e2366c4b5089a 0xcfa552c50906da) (w 0x2bda553c48108f2 0xe041e0844d0126 0xf141e38347081a 0x2aa654785e88703))) (q (q (w 0x2ab619d85291311 0x26b2559c55b0ae5 0x17b41268ab5841e 0x147c30785750b7a) (w 0x127255bc55912ae 0x2adc065457f8afe 0x9344e589ac956f 0x147c30785750b7a)) (q (w 0x2b1e065855912ae 0x294a567c2e10bd9 0x1f640658ac709da 0x9c44d640318062) (w 0x2a72529cb37041e 0x54424f4ad18a3e 0xe34483840515a7 0x2b440654907925e)))) (q (q (q (w 0x241e483878a925f 0xd543f389b3097a 0x32c277851f0a12 0x16e4239876d033a) (w 0x112c065851f154a 0x270a497c4ef125e 0x26242f3833d0842 0x31c049861a95bf)) (q (w 0x241a570c91514ee 0x2b844488199000a 0x16241cb85a511c2 0xf8419f80f10b06) (w 0x1f5c2208aaf088e 0xd041a3834b068a 0x2ab456f851509fe 0x32c3d187d50fba))) (q (q (w 0x1c5c4ba84e10fce 0x1f6c49787df118e 0x287a2d2c7e10fc6 0x296c1a383b50bea) (w 0x238437d86b50beb 0xf1c1e284b50d3a 0x1b6427084d11366 0x231c38b897510ee)) (q (w 0x2b72448ca0912ca 0x1db423987d7068e 0x16942258891033a 0x24bc3ef888b0d86) (w 0x17343ea87dd0fce 0x1f6c3ec87e30196 0xeea2d2c0310fc2 0xd1c36186b10702)))))) (q (q (q (q (q (w 0x128c09b89f48703 0x160c1f0838106fa 0x13fc28a85e70b3a 0x1e8c3ea87dd068e) (w 0x262c27f48918c5e 0x111c1f083410b06 0x4dc53b80f1088a 0x32c44887d712a2)) (q (w 0x231c38b89751116 0x22462708a0912ca 0x1db418682e1064d 0x6640ce8a490f16) (w 0x2b443ef88910326 0x82c0fa48918196 0x143e223850f005a 0x13bc3ed88910fc5))) (q (q (w 0x1f642d280310fc2 0x241e43385729123 0x16e4232849d0ac6 0x147c2848aa50876) (w 0x189432f492f8196 0xe1c100801d03da 0x14142068a1b086e 0x1f741a3838109fe)) (q (w 0x1b0c27087a30faa 0x189c20a86a2803b 0x3cc0498583078e 0x167426889b301ee) (w 0x18245898a77031a 0x1b643d187d50fba 0x1c5c445862f10ee 0x1db409b8563118e)))) (q (q (q (w 0x16e42398951072e 0x1c5c4b2801d0fae 0x222c4638a0912ea 0x112c49787df09c2) (w 0x1f8c06585a51122 0x1f8427787db0fb2 0xe2c4f3401d8062 0xcec1ba89888063)) (q (w 0x16a41e9872e81ef 0x13541e184d70326 0x135a0f6c01d0fb2 0x7b456283d914ce) (w 0x1d3c34b801d09aa 0x64c0f68ac507b2 0x7426a83c309ae 0x1d3c34b857e83db))) (q (q (w 0x64c19e83d3074e 0x1f6426a83c309ae 0x1c5c2c14201803a 0x143c3ef84e1118e) (w 0x29fc2f385ed0b3a 0xcec1ba836b07c2 0x13bc1008ac51386 0x1f8c26a81ed0fc2)) (q (w 0x7b63ec801d0196 0x10d4100c1371529 0x13640c980fb0316 0x11d4225857f10ce) (w 0x1b0c317847f0eda 0x11ac3eb87d91116 0x7600e80cb03da 0x12541a481431145))))) (q (q (q (q (w 0x26e436186cf0b86 0xfa43d187dd1116 0x12ac588844d089e 0x1f6c3f1801d0fce) (w 0xcf4545899683db 0x26242f6859d0b7e 0x2b9c3f3851f147a 0x7b43eb88770e62)) (q (w 0x122c3ed87e70956 0x19e21c0c0cb003a 0x1f9c2558aad142a 0x7444586cf0196) (w 0x1f6c0f687d70702 0xe0615b85c883db 0x183a206ca331359 0x16962b0850f8622))) (q (q (w 0x7b22e1ca8f0bd9 0x83c2f6465f956e 0x1a5e2ac852b0aea 0x26b2397c2df0bd9) (w 0x15dc4ab82450b7a 0x150c0b28545074e 0x122c27685590d2e 0x32c0f6865f003a)) (q (w 0xcf4562465f9236 0x263445246978676 0xc3c18889ac9123 0x246e28f80ca9147) (w 0x271c11483ef0c4d 0x12a425386a30fa6 0x14fc3d187d50fba 0x24bc57487ae925f)))) (q (q (q (w 0xd1c1a583450fae 0x1f7c27084ff0682 0x25d438b89651236 0x222c4638a090d9e) (w 0x197c3f083830fc6 0x254628a87db003a 0x269a206c5650819 0x15cc284898b8786)) (q (w 0x10362f385bd081a 0x179c2ce8ab10b09 0x10343ef84e10fa6 0x222c46386b10e2e) (w 0x1f841c184ef0fc6 0x32c0f6801d0cbe 0x29d426b41ed92a2 0x2c02206c1ed003a))) (q (q (w 0x10343eb89f71316 0x32c445862f0d62 0x197c3f083830916 0x7b60f68697003a) (w 0x2c82206c3e70b21 0x1c440d2874f07aa 0x147c2dc84730eda 0x1f8c0658b110fae)) (q (w 0x7425581ed0896 0x1e2c451860c8b23 0x2b1c3f3465f895a 0xf0c45245918b22) (w 0xeec1e185789147 0x142c54683410412 0x13bc44586b10a12 0x1f824a8c91b0b22))))))) (q (q (q (q (q (q (w 0x744a883830b22 0x156c58545918fb6 0xf2c2dc874f12a3 0x2c4426587d70786) (w 0x7b422580cb0956 0x7443b86d90fb6 0x1aac58a498b8fc6 0x16e4239855f0eda)) (q (w 0x21dc36c87db0896 0x262c3f385df003a 0x27a2355c0cb03da 0x24bc58a499787d2) (w 0x138427f834b068a 0x145435587e10706 0x1b3c43b86d90fb6 0x2594463871712ea))) (q (q (w 0x1f5c239876d1412 0x1f7c44586c3132e 0x1f8c00e844b0b22 0x2b92355c1ed0196) (w 0x157c45184d10346 0x1b643ed898b0fce 0x11cc3b685b910ee 0x222c36189970fae)) (q (w 0x7422585910fbe 0x1aac0f680cb0fc6 0x6941e181ca8d57 0x1b6458a87da834b) (w 0x1f5c239876d10ee 0x1f7c44586c3132e 0x1f8c00e844b0b22 0x24ba0e5c0cb03da)))) (q (q (q (w 0x13841c1834b068a 0xf1c00c892e9147 0x228c1dd83c10a0a 0x1f841c184e10396) (w 0x25d438b89650d56 0x231c50486b10d9e 0x1f6c2c887df1116 0x26ea0e5c7e3003a)) (q (w 0xfa423f876d0896 0x32c0e5846b0fae 0x7600e87e303da 0x46a0e5c98d1565) (w 0x13a41b68aa50876 0x9cc3a741ed90e2 0x16461e183cb0aee 0x28fa355c4e91539))) (q (q (w 0x94c30648a382be 0xabc18589ac925f 0x164c28f84ea9317 0x3e40c549a78bbe) (w 0x271e1d4849c9377 0x1c424f3c4030b72 0x32c239876d033a 0x14da4fac44b0fb6)) (q (w 0x27941e083c7078a 0xd1c1c184cb1676 0x1b6435886c30d9e 0x21dc44587df0fc2) (w 0x1f741bb851f0236 0xf8400e80cb0f46 0x12ac4fa87d711da 0x2cd229bc44b0fb6))))) (q (q (q (q (w 0x14cc08d81ed06ba 0x15f43d187d50fba 0x1f6c47683e1003a 0x1ba459e4a158896) (w 0x246434e8053009a 0x2cec4f283c7078a 0x1b0c36789650996 0x222c50486d90d62)) (q (w 0x28543f0838310ee 0x1f5c47683e30a6e 0x1f543ee84ab13ea 0x1f6c00e857d0f46) (w 0x69426545378896 0x1ac428b89b3134e 0x21dc44586d90c5e 0x11cc4f3811b0eda))) (q (q (w 0x1f6c065840308de 0x7429b87d90896 0x220c4a384fe834b 0x1f7c1a384330d82) (w 0x1c6c1f0838b164a 0x145e3ec811b02be 0x13ac1a386df0b25 0x1b0c28f86df8fbe)) (q (w 0xddc2ef85171116 0x14dc22580cb0a2a 0x145e0d287d7003a 0xf8408d848113a1) (w 0x1d0c2258433086e 0x32c0f687df068e 0x145c0d287d7003a 0xcf44e3890683db)))) (q (q (q (w 0x2a0a240c9c3093a 0x1f64225848107c2 0x1b3419944818fae 0x222c36184808667) (w 0x14dc0d2851703da 0x158454741a58fce 0x228c1bb85e9147e 0x740d280cb0b5e)) (q (w 0x12062d7893883db 0x145e00e81a50196 0x16e229bc2df0cbd 0x295228bc0cb0a2e) (w 0x132c1f083c312de 0x16bc22587db0f5e 0x1b6400e81a50196 0x246c0f687e110ee))) (q (q (w 0x1f6c48d85e90a6e 0x740d280cb0b5e 0x1b0c28b87d70dbe 0x32c2d7844b1116) (w 0x145e0f6801d034a 0x2aa229bc9e7147d 0x28fc30682530a3e 0x32c00e81a50b5e)) (q (w 0x164c1f08a108cbf 0x197c3ef84eb068e 0x145c3ec85370fae 0x112c0d285af03da) (w 0x25ba0d2c0cb003a 0x1cc426585fd0786 0x21dc0f6c4ab0db2 0x32c28f8a3d0b3a)))))) (q (q (q (q (q (w 0xeea28bc7db034a 0x32457583c706c2 0x1ebc2a789e50826 0x153457687e10706) (w 0x1b3c2f3859d0bfa 0x21dc44587310d62 0x742be87d50fba 0x1f6c25581a50196)) (q (w 0x1eba28bc91b0a2e 0x197e3f084eb0da6 0x9243e9817913b9 0x2a3c09b8549123e) (w 0x13fc1da84cf0326 0x124c1be854309be 0x46c0af83e1092a 0x742f585290cbe))) (q (q (w 0x1f6c25581a50196 0x222c36788770db2 0x145c3ef88c712ea 0x2c7a0afc5150fce) (w 0x46e08d83e10b16 0x1f843d783e10cf1 0x17f42a685290236 0x32c00e815f0b3a)) (q (w 0x1f5c3ed84ab034a 0x222c36788770e62 0x46a0afc7e70a2e 0x32c2d984ab14a6) (w 0xd845754249803a 0x145e26583bb0826 0x15ec3a7820f164d 0x145c107c3c30796)))) (q (q (q (w 0x1ebc2a789e50192 0x153412487e10706 0x17b42ce85b30bfa 0x1ac4367815f0bce) (w 0x21dc44586d90e62 0x742be87d50fba 0x1f9c25581a50196 0xdfc34e415f8fb6)) (q (w 0x10cc249844f089a 0x13942c986e907c2 0x124e26f857d0a66 0xf1402680190d31) (w 0xf041f183eb078e 0xe0c3d7872d13ca 0x222c36786b10956 0x14a408d43e3868e))) (q (q (w 0x124c2ce85fd0a9a 0x13fc28183e30fc2 0x1b0c3678975068e 0x222c46387df0e62) (w 0x1f7428a891b10ee 0x32c00e87a30faa 0x32a08dc7db0956 0x2a421f1c1a50bce)) (q (w 0x9242f643eb88a6 0x17f42a681a50196 0x1cc408d83e30b3a 0x1b3c3ed84ab10ee) (w 0x10bc50c42499116 0x17f42a681ed0ae6 0xe0c3d784ab0e62 0xf8c2ce82490fc2))))) (q (q (q (q (w 0x12ac43b888b0d62 0x1f9c0af811b0fb6 0x1f640d28a028237 0x2c5a0afc01d0236) (w 0x1f7c38d83470e7a 0x7b628a851f0a52 0x7408d87d90196 0x57c3eb88c712ea)) (q (w 0xf841f584328493 0x1f6c06585eb0b26 0xf8e1a3801d034a 0x153429a85910775) (w 0x16742d985fd135a 0x13ac1a384ff07c6 0x1f8428f852b0fbe 0x7406585150492))) (q (q (w 0x21dc39887e70fb6 0x25d444586c30d62 0x9260af87d7118e 0x10be1a083471125) (w 0x153410783eb0995 0x17b42ce85b30bfa 0x57c3eb82490bce 0x7443b86d90e62)) (q (w 0x1f9c0d287db0196 0xecc1ea8a6882bf 0x20c1dd83bf06fa 0x1f6c3f384bd0f16) (w 0xcfc2d989ad0ace 0x13ac1a383e30b62 0x1f7c463897503da 0x280c3eb852b0a3e)))) (q (q (q (w 0x222c35886c302be 0x740d2811b0fb2 0x1af20f6c0cb0a52 0xd1c0f683c70986) (w 0x1f543ee851f0fbe 0x12d444586c30afa 0x1f5c3ed87e70972 0x1f64065815f1406)) (q (w 0x7b60d2801d0236 0x1be4353844f0cb1 0x1f74299842f168a 0x1be2107c57d0faa) (w 0x15f4217820f0986 0x271c1d38572841f 0x2a342c5849d1386 0xd1c54787df03aa))) (q (q (w 0x15f43d187d50666 0x21dc36c83eb0fb2 0x7b410785ed0bce 0x12d425c8a030fae) (w 0x222c35886c30fce 0x32c0d287d902be 0x83e00e87db0236 0x2d1c1a386af0ae5)) (q (w 0xf1c26183370d6e 0x1f5c0f6820f0786 0x259425a84b91406 0x222c504815f0d86) (w 0x1f6c2be87d50fba 0x69408d87d90fce 0x1fc05a411b803a 0x15e42ae8ab482bf)))))))) (q (q (q (q (q (q (q (w 0x159430541ed8ae6 0x926547898b041f 0x922199c481067d 0x46c2d785eb1342) (w 0x46e065801d034a 0x136a0d2c9b70b25 0x13a429242498372 0x16cc0f68a1c8777)) (q (w 0x263429485e70bda 0x47423d83390d2e 0x7b6065811b003a 0x136a1f1c1b109ad) (w 0x16bc2f383751596 0x32c00e811d08f6 0x8ca00ec1ed0236 0x16fc2f540cb8496))) (q (q (w 0x9c454789ad0237 0xdd6210833e83db 0x6421f5c5bb067d 0x157c56b442f8292) (w 0x26542414453867e 0x1802240c5590aa6 0xc2c57f44938b3e 0x14640f185008a2f)) (q (w 0x1496083818e83c7 0x164a29ac5170c19 0xea42b9454f8b62 0x16fe28f86aa8b23) (w 0x15642a98995067d 0xce419e84828cb3 0x1a5e1d487888cbf 0x2872353c2a90521)))) (q (q (q (w 0x1a5c4be45918b22 0x1aae29189ca8d2f 0x103a357c40915a5 0x1b0c38c46bd883e) (w 0x1b4e19e89b48d9b 0x10ca36fc3e90869 0xfa44fe46f987d2 0xc140b9471981f6)) (q (w 0x1cb645d82f28e37 0x64c39ec0fb031d 0x14ac2ef85348e87 0x145c2de860c8a6b) (w 0x15e42b28277135a 0x1f9429ac5350ae6 0x1e2630b87e70c32 0x183c306856307d5))) (q (q (w 0x14a4295851707d7 0x26b42de85ee8fa7 0x15e42b28277151e 0x1e242f7c7d30ae6) (w 0x185c3f386190fca 0x183c4e585169127 0x2a3c21285e89147 0x228c2b18565067e)) (q (w 0x18643f283730fa6 0x224e44986170fce 0x26b445dc5bd0c15 0x15d44e582710a2e) (w 0x23b42b285c291db 0x1f9444985c38fa6 0x1f6c30b87e70c32 0x2340cd87189127))))) (q (q (q (q (w 0x11ac23f87d70eda 0x147c0b387e30896 0x1d3c30a87e50a52 0x1c6639a801d04f6) (w 0x156c3eb8aab0fc1 0x1f94225898508d6 0x15dc26a854d0c2a 0x1f7c0b387e30e32)) (q (w 0x18543f2851f0a52 0x224c3ec8a7d003a 0x1f1a0b3c01d0fce 0x191c1a5834511e2) (w 0x12cc09d8a270e82 0x1f740c981b10f16 0x1f7c26b83458f46 0x10441e187d90a3e))) (q (q (w 0x18543f2898d08ea 0x61c3f183dd0e9e 0x224c0b383d707a2 0x2a7238cc01d0fce) (w 0xd142ae87df09de 0x2a3c0f684d70aea 0x11d420885ed05be 0x1f8c00e86150fca)) (q (w 0xf5c0c3874f0e32 0xf0c4c683d107ba 0x224c3ec87e702ce 0x157c3044167803a) (w 0x17b20c3c9850bbe 0x3e44e241ed863a 0x1ca238cc287068b 0x1f841a3899709c2)))) (q (q (q (w 0x145428f81870fbe 0x158c3eb87e30ae6 0x11ec4c2846b023a 0x224c3ec84d50896) (w 0x1d400a80a6830f 0xb5c3528629069e 0xf242ed86530d46 0xef414c859d095e)) (q (w 0x28344d68611092e 0x23c43938639116a 0x84c138832309f2 0x1924325838304ce) (w 0x1f842bb897d0c8e 0x114c1cb8563144e 0x118c4c0808d0276 0x1f5c3b6878b0e9e))) (q (q (w 0x28840db81b10372 0x4743f184d90326 0x1f543ee851506ee 0x5622587e50f46) (w 0x1f8c03ac5b70c19 0x26b43eb84d91442 0x159413b89810a2e 0x542b985790ac6)) (q (w 0x16dc30540158fca 0x61c00a84d4814f 0x59c00e88930fb2 0x1e2c1c188f4802b) (w 0x183432c830d0fc2 0xf0c21284770eda 0xf743a7898d07a2 0x16ec2b58608830f)))))) (q (q (q (q (q (w 0x1ac438242d7931a 0x16ec16b85e68647 0x13b21a7c98d05af 0x59445185170a46) (w 0xe0c3f089fb0c1e 0x6c43c5813b1282 0x135c0c9834f0fca 0xf441eb811d030e)) (q (w 0x224c3ec8167002a 0x18c41794015803a 0x61e34182c882cf 0xd3e19f841f1385) (w 0x23b41e4c5630ab2 0x1f9c3c483730fa6 0x7430c86170fca 0x147c28443d7802a))) (q (q (w 0x24141a083470fbe 0x1d3c0c9808d01f6 0x16a43b686cb09de 0x11d408e89ab0fae) (w 0x11ec4c2846b08fe 0x145e22586150fca 0x5428b85350fcd 0x14d61eb87db003a)) (q (w 0xf2608e83c91639 0x154c4e18abd0fad 0x1d3c1e4833908d2 0x136429a87e50372) (w 0xf5c3ed85170fce 0x15fa234c015003a 0x26142358475074e 0x11a41b9811d0792)))) (q (q (q (w 0xf5c3ed85170fce 0x1f9a1e4c015003a 0x186430b87e50bde 0xf5c26a87da87af) (w 0x21a21ebc3c9003a 0x7b2234c0fb068e 0x11a43ef81ed8a3e 0x1db40468aaf0fae)) (q (w 0x1d3c26b8193036e 0x185c3ed898d07ba 0xf2400a801d0fce 0x170a234c3d70786) (w 0x52a234c4690792 0x192c28bc49d116a 0xf0c55c874307c2 0x135c04681b70eda))) (q (q (w 0xf743a783c9002a 0x1f9430c87db07ae 0x263455f801d08d2 0x11a43f286190fb6) (w 0xf2400a801d07ae 0x18242ef8572802b 0x10942e4401d8ac6 0x14021ebc5e90793)) (q (w 0xeac042446989be 0x154e09f84948a6b 0x16ee01680d90385 0x170e3118657045d) (w 0x125a2edc4e90a95 0xe0c3f745ef8706 0x5040a286268c23 0x50c0a386248caf))))) (q (q (q (q (w 0x1c161ea88fc8d4b 0x1ca6007800d0f51 0x1ca239ac3cb0ea1 0x107c2c947298012) (w 0x5243874741884a 0x1d3e27487408e87 0x1e2625080dd0939 0x26123c5c0fb1205)) (q (w 0x29b23d1c4750396 0xe0c29f47c7883e 0xc2418287288fa7 0x5e4067817c8fb3) (w 0x1f6e1bb833e819f 0x1f76274874f154a 0x2122e8c5d10bf9 0x9460ba817704a2))) (q (q (w 0x17f616c82dd0e51 0x16123efc13b0319 0x16ec22347e1850e 0xe9c1ef45bb8882) (w 0x1f9e06b81c68fcb 0x164c434c2ad0521 0x25ec22448938b36 0x23b6201859a9147)) (q (w 0x100c2c982ad0b35 0x23d4148859a91eb 0x8340fa48f58806 0xbc2106c5090a26) (w 0x1a1c17748fd92aa 0x152c06585428d0f 0x240e37f853c8197 0xd4419f490584c2)))) (q (q (q (w 0x7a40f08934920f 0x249649285869237 0x161a4a0c2870b0d 0xa1c16249479276) (w 0xcbc278893492ab 0x1a1e3438264865f 0xcfa4b7c1e71079 0x147c285497b933e)) (q (w 0x265e1e189d69317 0x269e13f82fb05dd 0x179a4dac91713d5 0x1afc2f549b794c6) (w 0x1afc3ed85e8938b 0x1d042ca859301be 0x15141d4854a8fb7 0x150c1c7823293a3))) (q (q (w 0x274414881d90ab6 0x16542c980df0fb6 0x275e04e89148fb7 0x10d24b7c96f0fe1) (w 0xd1c3c549dd820e 0x27d62ae854493cf 0x164c06f87db1389 0x25b430947db8b2a)) (q (w 0x3400486d692db 0x3400487ac938b 0x1efc44c49fb801e 0xeb42b449fd8b2a) (w 0xd62501c5750af2 0x13a42894a0d8456 0x2856274850a9423 0x1712497c92f0c11))))))) (q (q (q (q (q (q (w 0x12b43d045c58c1e 0x15744884a198956 0x292619e83de9443 0x15d2529c98d0af1) (w 0x1bac0ed4a558ab2 0xef2533c62914c7 0xebc0be4a698706 0x101c4514a6d89b2)) (q (w 0xb6c16f80089147 0x29f61d4898094eb 0x28643c984bd1071 0x2a0e27087f49433) (w 0xdfe1c2837f1231 0x247253dc59d14f5 0xbc088491d9432 0xf6419f4a19888a))) (q (q (w 0xcec52443d987a6 0x296e1a38a5a9493 0x243a545c74109a9 0x14b4285850906d6) (w 0x106020812c921f 0x252e19d898d1295 0x2a3e1058209064d 0x15d2548c7bf067d)) (q (w 0x1ac0aa4a9d8a3e 0x2aa638b8588954b 0x1352555c3c310f9 0x14ac3974aaf931a) (w 0x2ace16d85ea9563 0x17a255ac2770af1 0xf6c19f4ab785be 0x2af6112853a9573)))) (q (q (q (w 0x2afe1bb836d10e1 0x102a562c06d0465 0xa42563c359000e 0x8245464acb8016) (w 0x156c290833e95a3 0x2b5e003820c95a7 0x23ec422861910c5 0x138444289d291f7)) (q (w 0x203c22a8770910b 0x163c06f829495bb 0xd1c2814295855a 0x2b7e1c1885c8b1f) (w 0x2b86168827f1459 0x2b9601d810f0265 0x11142c980d710d1 0x21a63df874107f2))) (q (q (w 0x280c2f484251369 0x1b342c449b58bda 0x280a366c3e90dbe 0x6544dd4ae98a56) (w 0x3400786e69377 0x2bae16f82db14ea 0x192a576c3710089 0x1c40c680a90c72)) (q (w 0x67c0bb817d026e 0x18e623f87f10796 0x2bbe13b82710e51 0x268c3a8863901ce) (w 0xc5c18f826704f6 0x2bde2af860e8c73 0x89425e87f70ffa 0x18b436c8261099a))))) (q (q (q (q (w 0x112c0c6864b0c8a 0x27457dc1990272 0x158c45d8aee95ff 0x1e3457f86170ffa) (w 0x11fc55387f10c72 0x1fa43e8831704ce 0x1fc44f287fc8c73 0xe2c26c801d0fde)) (q (w 0x1fdc2ad854906fa 0x18b4130821b044a 0x634323864b11e2 0xc7c133827b1346) (w 0x6543f481390fa2 0x1f4245dc6390ede 0x156c2a449e5813a 0x12ac3f74aff8716))) (q (q (w 0x1ff430b84cd15fe 0x86c11287f715ee 0x191431686d904c2 0x5e2322c44b0c96) (w 0x4dc3f784a10756 0x674322818d112a 0x22ec3c684d90fe2 0xc5c18f826713ca)) (q (w 0x18e43b787e90fa2 0x112c4f387f48c8b 0x261a45dc7ed033a 0x147c2f48511084a) (w 0x1f4448581dd1176 0x3ec4c287f1033a 0x191404e85b90fda 0x1dbc3e8831b04ce)))) (q (q (q (w 0xf444c246398c72 0x1d440cf88748c8b 0x1e340bc827b026e 0x183c3fe861715f6) (w 0xc7c13383af075a 0x112c3f487d1062e 0x17a243ac7f10786 0x21d419f84250ae2)) (q (w 0x18e432283730636 0x191609c878c8c73 0x18e63e8809d0c71 0xc6c31c85710bd9) (w 0x4e40bc878c90eb 0x50448d48bb826e 0x98c0c68223043a 0x222c316862f04c2))) (q (q (w 0x67c3fe861713a6 0x1d4414c85bd0fea 0x9ec577851f1346 0x99c3f987a70fd6) (w 0x5dc3c649878fa2 0x279e0c681370272 0x4dc57bc09d0321 0x136c4c387f095f7)) (q (w 0x18e42f585ed10ea 0x18e63f4831b063e 0x2a40c680711175 0x1ca2038c63b0c5e) (w 0x1522054c26f04ea 0x136a31dc3a7075a 0x9402248759302 0x2c060738134930f)))))) (q (q (q (q (q (w 0x632583c09d031d 0x9ec3a84b0b813a 0x2c4626783cb161f 0x38413e859d0575) (w 0x23740b082f10c02 0x3861808641117a 0x261a320c88d0321 0x39c580812f04f6)) (q (w 0x1c3c3a8498783ae 0x2c4e09b84d90fe2 0x4dc0ce89e50c99 0x136447f87f10ede) (w 0x2bbc4c3831f0c72 0x1fba58ac31f0636 0x20425087510e86 0x5e4075833f0756))) (q (q (w 0x1dbc22f8b1502ee 0x1fa418b831b130e 0x23fc3f88aef0ff6 0x3ae31c831f09b2) (w 0x1d0e21380e70911 0x1d0c0bb827b1625 0x2bbc18b80eb0896 0x18e418f84d911fe)) (q (w 0x38436d8b1081d7 0xae430687fd097a 0x23fc57783170636 0x6643f481390c72) (w 0x38618f84d90fe2 0x2794445862f13cd 0x3ac3c6819901c2 0x23fc3f887e9062e)))) (q (q (q (w 0x3ae31c831f09b2 0x66409c8b0b0fa1 0x1fa418f84d90fe2 0xc7c26c88ff111a) (w 0x9ec04247438c72 0x5dc0be805d130f 0x76418b87430f1a 0x3ac19c831f15de)) (q (w 0x23fc3878b0e8e87 0x1dbc31c87fb08be 0x2bbc070878d01ce 0xc7c26c87f10e86) (w 0x1284030898688bf 0x4dc0a481790fde 0x1d0c070878d08be 0x1fa418b80eb0672))) (q (q (w 0x38618f8aef03b2 0x3ae26b84771319 0x67c0cd87f10ede 0x21222fc0e1063e) (w 0x22ec3f783af074a 0xe9632681370292 0x89413080710cd9 0x185422f83a50fee)) (q (w 0x1d442b7860f0ffa 0xc5c133809d04f6 0x18e43fd87e90fa2 0xf0c18f8aef03b2) (w 0xeb44bf407181c2 0x3861b9860f0c1a 0x14c41bb83790269 0x10f621e87c6874b))))) (q (q (q (q (w 0x21e2030c0610a69 0x1854249445f801e 0x14d62338a2e8927 0x2882197c1c1065d) (w 0x754574463983aa 0x1c3e30a89b08c9b 0x23123a1c1bb1235 0x1405047c789e6)) (q (w 0x1c08a409f813e 0x6643d040a18226 0x172c2ca4113908a 0xa456d41158f7e) (w 0x21c42748a3690f3 0x231627085009177 0x13922b4c3390ad1 0x1454501491b8dd6))) (q (q (w 0x261e1a3885692ff 0x150a2b4c5690a61 0x1cfa4d8c545158a 0x1cfe4758b2500da) (w 0x1cae311872b0a75 0x1b924f3c2b70bd1 0x2886004800d001e 0x20aa506ca0d0a25)) (q (w 0x1112517c8270b3e 0x17141074a378842 0x167c4e245c58aca 0x3400786e51186) (w 0x3c0e446e58012 0x70a562c009001a 0x10842e441c3801e 0x2ba61d3839495b7)))) (q (q (q (w 0xba587c59f0ff5 0x115436f4b118806 0x15a62b48a029627 0x1cce30a87330925) (w 0x29ee24a8a7b0c01 0x222c43b86cf0e62 0x17a41e485ec962b 0xb1a1e4c2df0a4e)) (q (w 0xb6c5624b19850e 0xf0255bc5e9156e 0x1dfa58fc88b0d62 0x3c3b54b278a96) (w 0xbd2597c009001a 0x127409b83e1124a 0x2437349258942 0x712599c00f001a))) (q (q (w 0x15d259ac00f0012 0x15e259cc5e90c0e 0x14ac59dc5ed01c2 0x158c3074b3d84ee) (w 0xfaa5a2c33f1683 0x2cee59d83eb8a52 0x2d26305856d0bd1 0x22545a5c1390f25)) (q (w 0x240c44b4b4d831a 0x2d2459d4903844a 0x2d3e28f8a8c9693 0x1c562c2871504bd) (w 0x2d3c35c84e103ce 0x2b141338071050e 0x1eb413889ad044a 0x27140e280671666))))))))) (q (q (q (q (q (q (q (q (w 0x2b14007800d0012 0x2d242ce85af0b7a 0x16f659d8271167a 0x14042c285150e3d) (w 0x13840f388830e2e 0xbbc35c868b0d12 0x26b41438225169e 0x27ec17b80671666)) (q (w 0x117c47489c5038a 0x3c0068009158a 0x1ca42de83070616 0x1c7e2de83070616) (w 0xbc411281390f35 0x2d3432388bd05de 0x2cf62d785e89677 0xcfa5a4c3831059))) (q (q (w 0x5245a54b5187aa 0x9dc2958b389697 0x15d22dec5bd0e3e 0x259c162471f8636) (w 0x16f24b3c1e7157a 0x26b21f5c3eb062a 0x16f416f82db0aca 0xa1c27089669673)) (q (w 0x2a3435c89fb12cf 0x23a436b83eb1672 0x117c00780091666 0x15943948ac5001a) (w 0xb6c166854d0ab2 0x2a821f5c5bd05be 0x81428e839d082e 0x14fc2c4858506c6)))) (q (q (q (w 0x259c12f85010a0a 0x220c31684e1044a 0x19ec49d867f0e06 0x259e0f38287058a) (w 0x27ec4b3806715d5 0x1a5435c88e9138a 0x17340e381c50d3e 0xb7c5628729059a)) (q (w 0xb6c00485bd05b6 0xb7c00685bd05be 0xb6c00785bd05b6 0x2b145a785bd05be) (w 0x26b42de82db05be 0x71e2de82df05b6 0x16f42ba85e1041d 0xfac0e3830b04e2))) (q (q (w 0x41c07c8774838f 0xb1c47282f4841f 0x1fa411287f687d7 0x3c00487ba8b7b) (w 0x17404245e1801a 0x1e3a042c17d02ee 0x3ec40046958276 0x3ec3f6469f8ee2)) (q (w 0x1fda107c20f0ede 0x6743ac48e594d2 0x3400849678336 0x3c00486b8935b) (w 0x3c4e246b9801a 0x2a860f3890a938b 0x22de13088b70779 0x2bae2a6837d0a79))))) (q (q (q (q (w 0x219259cc403093d 0xb225a9c36b06e6 0x4e44dd4b55820e 0x2d663f3844496af) (w 0x2d6e06082850595 0x13dc0ff82a3039d 0x1cbe293872e96bb 0x98a217c09d085d)) (q (w 0xfa44a04b5f83be 0x175c27e89549283 0x21dc30987230d06 0x1fdc0f3885089fb) (w 0x11125b0c263112e 0x10942434b6381ae 0xd1c1df4b65922e 0x1cb6396849696cf))) (q (q (w 0x5245b4c08b0319 0x2db625a869c96d7 0x4525b7c5f70bad 0x12d43514b71856e) (w 0x116c5004b738972 0x2db625c8b6c9403 0x299e2cf85ab14cd 0x2dd6284836b1471)) (q (w 0x18a22e8c5d10995 0x22c25bbc2d305a2 0x28bc3f048b18722 0x5241f847e1904e) (w 0x2dee381853a96f3 0x79c41184e913fd 0x104c1f949ff83ba 0x2df60a2861a87e7)))) (q (q (q (w 0x17aa5bfc51f0bd1 0xf742bb4b8188fe 0x59e0b386129707 0x1372494c5151251) (w 0x16741ec89af0896 0x135a5c2c5950f7e 0x28aa5c3ca7313aa 0x5244fc4b898896)) (q (w 0xed427f4b8b903a 0x23744788a7a971b 0x2e3e18487b294f7 0x1e445c8c1b11155) (w 0x2e3a5c9c1370272 0x22fc0c84b8f860a 0x2e4c40e4b9585e6 0x16cc5594b938292))) (q (q (w 0x2e5e081861a9567 0x185c0a484ab09f5 0x2e662918a5489f7 0x28b249bc59d126d) (w 0x128440e4b9b85d2 0x27525cec1370292 0x8142eb4b9f875a 0x135c07084d89743)) (q (w 0x24ec09b8a409747 0x29065c58a0913f2 0x183226ec3dd09b9 0x27225c5c2a9055a) (w 0x12c30d49c98b3a 0x277c0c680ff0206 0x2b0c365404b8272 0x5360a68a28974b)))))) (q (q (q (q (q (w 0x135c26c847707b1 0x2ea62d7860c974f 0x23825d5c30b0f65 0x106c02583a306ca) (w 0x5840b184cd099e 0x4e4321862f1166 0x17b421289da8097 0x23e454e8b7f136a)) (q (w 0x1f2c52941619046 0x1bb20b1c82311f2 0xe8e47587db0a9a 0x140428283630a39) (w 0xa145ad89f88837 0x78a28ec6130d06 0x189431186e909ca 0x13a41d146438c36))) (q (q (w 0x138c2d385848747 0x189c31286eb039e 0x2c640f281df0182 0x1a322d3c28712aa) (w 0x4e425e82f30096 0x2574162404b8c2e 0x6a402587908ddb 0x1ec441088130326)) (q (w 0x15b4546404b903e 0x2576274873f0adb 0xc9a4edc2d31269 0x16544fe8115056e) (w 0x99c0f3882309d2 0x984132804b04fa 0x190a025c82b05de 0x9fc17681910206)))) (q (q (q (w 0x40c16889da8c87 0x147432182cb058a 0x1a0c445862f03ce 0x88c46389750c26) (w 0x4c32b4643843a 0x131c5b9820d031a 0xf04301835f0682 0x23ac1be854d077a)) (q (w 0x190c41184e90bb6 0x22843ba804b0436 0x1ec44108813013a 0x18bc41487d70fda) (w 0x18c4337888b0d62 0x185c43b87310c26 0x14cc2be882b103e 0x45400386be8097))) (q (q (w 0x208c16c84e9141a 0x99c0ee81e7064e 0x1f5c3f6826104ca 0x77c16249db8352) (w 0x186c3118b5b85a6 0xb9c0c880ff0206 0x1dd44ed822305d6 0xbec3c8809d1142)) (q (w 0x12c17b830105fe 0x1fb43d888211026 0x222c31788290fae 0x185c30986830cde) (w 0x12e400882b103e 0xb3419383050229 0x6143aa82c9035a 0x97c13282670116))))) (q (q (q (q (w 0x276e41184eb03ce 0x188c0ed82411579 0x77c32b861b0dd6 0x27444b826503ca) (w 0x9f43c889db09f2 0xbbc0a08139028a 0x1ec4410881305e6 0x209411289a70afa)) (q (w 0x9f44fe49db9056 0x6b419382cd058a 0x994133808b0eaa 0x208c27581e704be) (w 0x67c5558576975b 0x2af4136854d0bf6 0x18dc375867303b6 0x99413381df0c52))) (q (q (w 0x19bc3d88821112e 0x8944d38a0912ca 0xbfc30b86130c62 0x2af41028b6e8bf7) (w 0x27f430d84df0c46 0xb34162827d050a 0x89412f8267064e 0x28a2555c2ff05ee)) (q (w 0x2aaa5b7c141050a 0x188c0d68aab83be 0x25c045861b0eaa 0x13e45b785fb0122) (w 0xc0417f8791175a 0x8944d389db05ee 0x204c2be804b104a 0x1f5c3f687b11042)))) (q (q (q (w 0x18c4341866f1052 0x259443b87230c26 0x20ac40f86171412 0x614165404b9002) (w 0x77c19745fb84ca 0x51417f85fb03ca 0x269c5b78a2905de 0x184c31886830cde)) (q (w 0x3fc081832e93b7 0x79c27e82cb05a6 0x13f614386130d06 0x2ddc31481df12a9) (w 0xbec27e84e30dd6 0x1ec441085331482 0x87411186130d06 0x209227ec28713b6))) (q (q (w 0xa1c4ed84fd044a 0x12c4138a2f0fc2 0x1fb441488c70e2e 0x207c30b88010fae) (w 0xb840b0404b9056 0x9943ba826703ce 0x276e04e88a104c2 0x188c27282050a01)) (q (w 0x25c313861b0dd6 0x79c12f82650122 0x9941618190975b 0x18bc4ed87d6975f) (w 0x185c309866f1116 0x2df24edc82b0fda 0x7ec5c74b7d8282 0x66449983270f22))))))) (q (q (q (q (q (q (w 0x6440c681030326 0x1ec4410881305da 0x139420d4b8f903e 0x189437b86e91763) (w 0xb1408182030c36 0x99c1708b8f0596 0x204c45082630eea 0x88c11285cd0f62)) (q (w 0x19bc445862f043a 0x231c4ba86130d06 0x207c30b81e70a3a 0x1fb41d18823013a) (w 0x894412821b0afa 0x207c30b88770e62 0x188c1338b5e8747 0x64c170861b064e))) (q (q (w 0x6343ba80ff0206 0x208440988a10322 0xbec175809d0f62 0x19bc1d188a185ee) (w 0x1fb444586130c5e 0x874111882b0c2e 0x1f5c400881f13b6 0x77c5be86228747)) (q (w 0x269c2fd82ff03ca 0x1a0c3378a2905de 0x29024d3c6130c62 0x40c5be86230546) (w 0x255416582630406 0x269c10e86830cde 0x204c41087b1050e 0x276e309863112c2)))) (q (q (q (w 0x18943758b5d1609 0x79c0f285a70cae 0x25840a0809d13b6 0x1c5c30986310d06) (w 0x89410e8223118e 0x1ec430b8287134e 0x87445088131042 0x18bc33789a70446)) (q (w 0x209c143888b0c26 0x207c30b804b0746 0x1fb43d888211026 0x12e400882b0fae) (w 0x59a1d1c7a30bd9 0x1854400804b1726 0x25722d3c82b1052 0x27f408a832703ae))) (q (q (w 0x14cc5d6882309d2 0x1f5c3d888211026 0xbec17f82f70afa 0x169c18087910362) (w 0x184c33787ed16de 0x28a413e88c712ea 0x2e4c41588290c2a 0x24ca450c8010096)) (q (w 0x2ebc04880971556 0x1c8c4b288a1104a 0x28a4317866f0d06 0x222c30988771412) (w 0x1fb43d888211026 0x20a430a8b930fae 0x1e440d882fb05fe 0x200441585a70602))))) (q (q (q (q (w 0x9ac3aa45a78096 0x13a45c2893304c6 0x40c15f82c30326 0x190c0c8818d1046) (w 0x15f43d888211026 0x894412821d0446 0x184c337888b0c5e 0x27430a89f904fa)) (q (w 0x2e5a321cb930fda 0x97416548a181fe 0x2d6c31188a10322 0x1a0c32182fb05ce) (w 0x204c44586130c5e 0x2e4c3f687b11042 0x169c10e82230c2a 0x12c41587d71052))) (q (q (w 0x79c0b145a79002 0x190e130826504ce 0x276e345862d013a 0x16cc10982710f65) (w 0xb845c08acf064e 0x18bc0c8820f08fe 0x2743f686430cda 0xbdc18087910362)) (q (w 0x2e4c3f689db05e6 0x276e27285008c87 0x1bf45d84a418dd2 0x9ac0b186290dd6) (w 0x1ec4410826304ce 0x24ca555c5cd0afa 0x87411181e503be 0x221c4508190960b)))) (q (q (q (w 0x2aac13586f50c46 0x98c3d888211026 0x156c4c282489557 0x2aac3aa83dd0aee) (w 0x9fc582826304ce 0x1fb43d888211026 0x209410e82231726 0x9c454c4249844a)) (q (w 0x16c429587b3131a 0xb845c08acf0b66 0x18bc0c8820f08fe 0x2a665c982f10d1a) (w 0x189428a8a4111f1 0x83c081847f159e 0x19b44ba862f0322 0xa1458282490cd2))) (q (q (w 0x1ec441088131532 0x88c5c9857d0fda 0x135a124c225104a 0x2a661078a4188fe) (w 0x208c0b189ff12b9 0x192431582cb03ce 0x1e440d88a990322 0x1fb4124830105ce)) (q (w 0x190c11288251726 0x2004415804b0b4e 0x58e3eb809d0fae 0x20844098615134d) (w 0x209c143882b0f62 0xb841078b188493 0x99c0f38161059a 0x18b4315826104ca)))))) (q (q (q (q (q (w 0x2743f6868b0d12 0x1fb41438b9305ea 0x1fb441382491052 0x13f438b87e082c3) (w 0x20ac30a8827118e 0x2e4c4fc4249945e 0x3a42e48b8089fb 0x11fc170812f01ce)) (q (w 0x6440d880f1041e 0x13f418082eb0f22 0xa1c415888b0c5e 0x290227ec7ed104e) (w 0x6440c6820f0326 0x135c4e889848b4f 0x1e442c281b109be 0x24ec17883010be6))) (q (q (w 0x2e4c2d38647117a 0x209c143882b09fa 0x86c1248829013a 0x58411288250fda) (w 0x200402581630fae 0x58622d84ca8097 0x78a0b1c22512d9 0xa1449986271236)) (q (w 0x25604a893283c7 0x13a42ca89370a15 0x1894111814c8493 0x16242d080c507e2) (w 0x1a6c504893b0b0a 0x1544b5853c829b 0x169e09c879089fb 0x6a42d345c9861a)))) (q (q (q (w 0x1dd42e48643864e 0x61416482cd05aa 0xbcc12f826504ce 0x2952415c1e70fc3) (w 0x98c28182670a2a 0x2952281c017003e 0x145400d826304ce 0x1bac27285010a0a)) (q (w 0x78c28182c916ee 0x20944158223043a 0x79c3d888211026 0x1f8611287e083c7) (w 0x87416885031269 0x2d6c16282cb0446 0x1ec4410881305de 0xa1c0f1450383ce))) (q (q (w 0x25d43f088250a06 0x147445e866f0d06 0x79c5048613118e 0x140e1838baa83c7) (w 0xb242e482cd0c85 0x99412f818504ce 0x1024458451d85e6 0x1264115881d03e6)) (q (w 0x15841be833f0f66 0xbb447585db13a2 0x1bbc3ba851d0436 0x16543df83e10b3a) (w 0x1b3c13e848d0b36 0x13a446387271116 0x22f433787e1104a 0x208c30986831412))))) (q (q (q (q (w 0x188a204c61903c6 0x1476168848d9142 0xb141658223043a 0x204c20482ef16b6) (w 0x282445e87b11042 0x102630c86130d06 0x1ba40ed896b1579 0x169c18684fd0c4a)) (q (w 0x2c1412482f3104a 0x204c13e8285057a 0x208c2be87b11042 0x19a2b0c1e503ba) (w 0x209410d85a789d2 0x10242b0816305de 0x259445e81e31046 0x186446387271412))) (q (q (w 0x255428e82ca8813 0x2d6c3d888211026 0x168c2c2451d850e 0x158637481cf09c6) (w 0x7942b081410c49 0x2d6c111821d0a3a 0xa1c4b0816305de 0x24ec3418409104e)) (q (w 0x78c5048613117a 0x20043d888211026 0x186402587d70fda 0x2d420f1c81f1052) (w 0x15642bb8b370d1e 0x102613382690eaa 0x147628a827714a9 0x140c3d98559014d)))) (q (q (q (w 0x1c742d6451d8a3a 0x177427284570cc2 0x16b630c85010bae 0x145428e827114a9) (w 0x1c9c4ba85ac8a3b 0x25404d87d68b5b 0x204c132825f0812 0x1fb440087b11042)) (q (w 0x78a04ac04b0fae 0x189204dc04b038e 0x73c0f1c0970122 0x97c11f8b768813) (w 0x1bac13f82e70b5a 0x25d40f3850109ca 0x8fc10e825e8b5b 0x14cc28e85ac8b93))) (q (q (w 0x15f42f887b11042 0x18640c185d68b5b 0x9b20c1c81f1052 0x18dc49986730112) (w 0xb2400b81830a32 0x79c3d888211026 0x22613f827d1052 0x208440982d30811)) (q (w 0x13ac04481838f62 0xb9c132825f0b5a 0x20a427c827f050a 0x79c2e48727103e) (w 0x14cc28e89da8113 0x61413244098afa 0x209411285199452 0xb2c5bb86eb0812)))))))) (q (q (q (q (q (q (w 0x25d42e48089058a 0x184c463866f0d06 0x1ec441088290c32 0x20045d481e7103e) (w 0x1fb404d82f70096 0x19bc28c40898fae 0x88c45044098c26 0x2d6c16886230812)) (q (w 0x17244aa84098596 0x1864309866f0d06 0x1ec441088131052 0x209c0e38519850e) (w 0x1fb440081e70112 0x26c40f804b0fae 0x175c10280948113 0x1c9c27485950b3a))) (q (q (w 0x1f5c12f827d118e 0x2e8204ac6130cde 0x14430589330b3a 0x147655e853f0a9a) (w 0x14740ed81e30dd1 0xb2400b8095104a 0xb9c132825f0306 0x2084409827f050a)) (q (w 0x28244b282f70f62 0x172446387270d06 0x20a430c86130cde 0x2244118519104e) (w 0x1fb43eb881f0136 0xb1204ac04b1002 0x204c2e480950812 0x1f5c3f687b11042)))) (q (q (q (w 0x184c341866f0136 0x200440f88290c32 0x2af40288a6e812b 0x8fc12188970a7a) (w 0x97e1ce85568307 0x1c340ed8abd0a7e 0x60c31186290caa 0xb9c15e8249104a)) (q (w 0x204c13e827f050a 0x208c2f887b11042 0x15f40ef81e503ba 0x10262da860c8493) (w 0x52440e8031067e 0x155a28cc4e90456 0xe7402a86270e1a 0x298c2f88abd0a7e))) (q (q (w 0xb1c06081830c4e 0xbdc27e87b11026 0x204c0a081828a3b 0x4f418141838f62) (w 0x188c328861b0d22 0x147416881830b5b 0x28a428c882509fa 0x17c43d888211026)) (q (w 0x28244b2882305ee 0x15f430986830cde 0x8942d388248307 0x208c12481830436) (w 0x184c3378a0912ca 0x7940ee88c70e4e 0x514312418383be 0x304130823f0ac2))))) (q (q (q (q (w 0x1ec44108813030a 0x184c3378a091276 0x92630c82871452 0x146611f809d04c1) (w 0x4fc09e85a107e1 0x138c18185850b12 0x194434d86eb0d22 0x2b8428c856116ee)) (q (w 0x208429982491736 0x282449d85f10f62 0xa1c51486130cde 0x115c5bc413d8c32) (w 0x188c15289af0b0e 0x189c30d823f0d76 0x2c640c280c1112e 0x24ec3d888211026))) (q (q (w 0x184c341866f1412 0x2e72060c2870c32 0x16b4121853d06fa 0x209427e80c105a2) (w 0x20844098a29027a 0x259417b85f10f62 0x209c14386191412 0x1bac2d186288183)) (q (w 0x53406284e30b0e 0x644504893b0ac2 0xbac12e85610c4a 0x3041128223043a) (w 0x77c0c18827050e 0x18bc49d809503ca 0x20a430c888b1412 0x20043d888211026)))) (q (q (q (w 0x207c02587d70fda 0x12c0e380890136 0x2562ac85768113 0xbca04dc3dd14e1) (w 0x30633388bd1726 0x156404a868f1319 0x140c05387b2827b 0x156409e827104ee)) (q (w 0x30404e8264814f 0x2745ca40c1844a 0x304161813d9726 0x209c0538825044a) (w 0x1b2a060c7ed050e 0x5360db860d0b6a 0x26ec0f186930605 0x18b431785c904ca))) (q (q (w 0x83c164867f0d02 0x1fb43d888130eea 0x60e17b814d0be2 0xcfc3d985211569) (w 0x158c2da85b7131a 0x208c307860d0aca 0xba4173818303ce 0xa1413f80c105ee)) (q (w 0x3063f68287104e 0x29c41282250279 0x60e15f8287104e 0x1dd40c182f70299) (w 0xa1c41380c105aa 0x12c3eb87ed1002 0xd62060c8290112 0x86428880270086)))))) (w 0x140c13b82dd0a46 0x208c163820f029a 0x1a240ee81e70c56 0x60e3f682ef0dda))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,46),(14,1139547609486721229),(16,127242025229758921382625287),(23,118761685926023),(24,1139539913509396685),(32,65289410570967669760229521),(37,16913186902),(44,126033247002113479417102347),(48,111611974123661),(50,129207784038539),(51,139103993348266),(56,1450038),(58,139104529907893),(66,61662153550824910076674192),(68,15034138710),(74,139103993200816),(77,15100780689),(79,1179791),(80,14362542231),(83,9335147005214201659478),(84,98967925956662),(96,136353803845683),(101,129207784521866),(102,534854176828936409132123234440),(103,846764701413171340),(112,139102785249468),(117,123709085188249),(122,16617195862012337758505627821839409158),(123,9298280542512233455817),(137,1135030261869674529),(138,9298276039463032750258),(141,1121515068766748853),(142,133605763907630),(158,557137698382880735459885269014),(165,183632065593358),(166,1139544311488544921),(171,14631010459),(172,1414228693312036890),(175,53199119357155448965939336),(176,106390195037559124419805257),(177,4722848401019082522671),(178,1062978719844090060),(179,576493741612023834),(193,344406135188433716997133540752733908623402),(195,1950089428668301334),(196,31133086873864435642056721),(210,9003105606939157643476),(225,6641602578041531351174),(226,94018043199622),(227,2072825),(228,124804368777350),(229,1058473470882119885),(231,14905419600110310195234),(232,92918531571846),(233,95117554827398),(237,194621209362531),(241,14942159963120948363279),(246,136904701575329),(247,10847144907794660253702),(248,10847144912192706764806),(250,11275657350),(251,15436415143),(252,15436406918),(256,14697521179),(262,127008761233542),(263,14362542103),(275,2170465435547780508135207559380998),(277,127008761258150),(278,10994736874783114616842),(279,10994736881380184383498),(281,11544125578),(282,15704883371),(283,15704875146),(296,61661120465599488792330378),(303,1639378441399263276),(325,11289920813158069854226),(326,11289920815357093109778),(328,12081062034),(329,16241819827),(330,16443400371),(331,16241811602),(341,116560246309013),(363,9335174021313803755729),(401,2974031),(407,29922832695026112912244742),(408,1504322686158422030),(409,1139547611231584456),(410,103366442352785),(411,14794739153262386675778),(418,2066283061724913541134),(423,1053962723892232392),(442,134704336044232),(445,1135043461982527668),(447,247615514129579596624601300998),(448,1135041812513849533),(452,12175328519691929477130),(465,1121525515402617016),(466,614088687900872197106937569428),(477,9187573052624927908041),(484,9298280542513239851177),(491,76171514204269013099806900),(492,123709286916241),(497,15101264029),(501,17833722122377505911554070),(504,12470404365078758055954),(505,12470512453119216607250),(506,12470512453668838203410),(509,118211795427475),(516,139104530112700),(518,284756435538809090376894529542),(525,108816532174561988472799270),(535,1288079525166833686),(542,119861331779735),(545,7933045819780329840787),(553,9335169527061300281544),(559,98968060395688),(564,1612413468148555814),(568,119311441690777),(576,9335169523212271427798),(582,2028404385075001391856204877324298),(583,118211594469399),(585,14020088512500852293692),(594,1040450275608019079),(607,2515266406971510306941989988876316),(622,123709554950289),(625,194620672491619),(626,194621209395299),(627,1090000867430719627),(629,15705358563),(630,16242229475),(631,16242262243),(637,37782510941179011878092822),(641,1139528366153859158),(646,1044962122311188519),(647,139104060022941),(651,1914150252249219086),(653,129207314391179),(658,1288077325875019790),(666,9335146994218279608473),(667,9335174031209609765079),(679,1121529913046376658),(681,12765561280206010277917),(682,11544125595),(683,1639378441399271468),(692,623996741945458425264772317352),(694,1067480120447869096),(703,1089991520709935306),(711,1612345848116207654),(712,1135035764528775371),(722,139103992914077),(724,1090000317138518221),(732,136903762043084),(733,972895730300936330),(734,128646484713515),(735,1121529913650503896),(737,2150183023526277184971203076702218),(738,9335169527058145902765),(744,63145469524914422804438884659992690768),(749,1094503917571096746),(752,1008905284121591904),(759,1558304301117038618),(762,152227352245898735853438927594917568786319055415146388936003821640),(765,767614100285683728870908674075),(766,101716369547318),(770,9335169520462418518216),(776,119853948690486),(777,3539072),(781,14351864145614343323654),(782,2941243),(783,14499438098204019736582),(784,14647012050793696149510),(785,14315123789751604543522),(786,14942159955973048975366),(787,15089733908562725388294),(788,15089887040847405711394),(789,3449143),(790,3481903),(791,3514655),(792,3547451),(793,1558304301049856059),(794,14499591230488700059682),(795,14647165183078376472610),(796,1117021915640627373),(797,129206643695786),(800,70370489188366),(802,85765866831899),(806,1135044010999939241),(807,120410281820299),(808,14794739135668052885538),(809,14499591248083033849922),(810,3187043),(811,15089733922307694616582),(812,139103993274572),(813,120406859243667),(815,1117015867454570701),(821,2482304),(823,3547439),(826,282280554095039643588122443794),(828,1035946675981140168),(830,1400645325454360590),(833,3547447),(834,3121467),(835,18136064235225958058344462),(839,139104530301141),(842,85768014348315),(843,76171477274750968546287816),(844,2028448957264014187361744988487686),(846,14942313105852063088706),(847,117657945194519),(848,576511335945879578),(849,15052993570294320398402),(850,14942272563556993163270),(851,12685041810),(853,15839584425),(855,133605360902291),(856,3514703),(858,3187027),(860,1035926881885814886),(862,1089990971155439762),(863,12416606354),(865,3514711),(868,3383643),(869,15101231264),(870,34760233285634986286137366),(871,3514715),(873,139104865894605),(874,94909679945351480543248443),(875,1089951383434608754),(879,12618090910408166268950),(880,702641815480746012),(882,76171477310752275358351477),(883,1053922586415644778),(888,1117022465396637777),(889,15839133801),(892,12618090910408166268998),(895,2973999),(897,3481963),(898,139101979672721),(901,136904835760332),(903,563016481593032760),(904,563003285842886688),(905,316950433453554850310979813432),(906,287236849347309189185243791398),(907,3449203),(908,34758794281953104350093326),(909,6678442016945235722380),(911,15839592633),(912,563003285842821152),(914,11179190810219624415279),(915,3449209),(916,98967590600758),(917,492747810991224017340240771176099479879714),(918,27808651491857247890653210),(919,136904701575337),(921,563016481593065532),(922,79171347423286),(924,11326598117525976858630),(925,5838848023),(926,1288077324331458574),(927,1094504467595583665),(928,133605831155925),(929,2089335797133173826439968242941962),(930,15839396001),(934,1540279456911474713),(935,1094503917571219669),(949,684627416971264024),(964,14698496147),(965,3247018808625516978190),(977,1121525515402617049),(978,70370891841553),(980,80273610948662),(982,80273610948666),(983,576519582350270546),(985,963869287847886934),(987,981864992377716826),(989,1008886590141939808),(990,1414163272303001629),(991,133605831123122),(993,1094503367010066636),(995,2454431560583041301546289728946210),(997,1121529913382019285),(999,1135006073687965820),(1001,1630361895557619754),(1004,103915124400182),(1005,1121530463943221474),(1006,8966176092743431536844),(1007,1288079523354746894),(1010,1008921229120831632),(1011,98416425255046),(1074,1094495120471548102),(1075,119311240405195),(1076,133605831139541),(1077,2941231),(1078,1288079525166710806),(1079,123151745507355),(1080,1094503917638443206),(1081,126458467762203),(1082,1013428127618662560),(1083,3383424),(1084,118211594018951),(1085,576527279736946744),(1086,576514084792041504),(1087,576514084792107088),(1088,576514084523606048),(1089,3481959),(1090,4722884455657577693222),(1091,3547423),(1092,11142297321521979711530),(1093,3506304),(1094,2351232),(1095,2482463),(1096,1139539913912099028),(1097,133605831098514),(1098,1288079525166710798),(1099,11142315338119512449038),(1100,1135043461982617785),(1101,14020088512500382261301),(1102,118211527385238),(1103,166578159304718),(1104,14351864157160289263626),(1105,8966153565944704819334),(1106,139103993397456),(1107,1139498677192310924),(1108,9298280542512233480396),(1109,123709756276890),(1110,1121523864993988761),(1111,103914385932346),(1113,3514721),(1114,3481935),(1115,2951812344557387202574),(1116,10589007612394074669088),(1117,8966176093294126874824),(1118,3416379),(1119,2580767),(1120,15101255840),(1121,1134987379708313724),(1122,13208386729564038815782),(1123,3440768),(1124,1544765462205054998),(1125,1292563883072208918),(1126,3449175),(1127,2810143),(1128,3247018808625516986390),(1129,3383639),(1130,2547999),(1131,576487143736918030),(1132,1117015867252219958),(1133,316941969902780279295553617942),(1134,3416445),(1135,1121530462063755417),(1136,14315123807345938333762),(1137,1139547611231617208),(1138,12323478933583933390862),(1139,18136064257745605194104854),(1140,1139547611231699122),(1141,1094504467595583658),(1142,1094498968963571890),(1143,2892111),(1144,3416411),(1145,1139547611231748312),(1146,1094498968963571858),(1147,157785287868430),(1148,1121524414682021974),(1149,138555109933185),(1150,18136064262251954405949466),(1151,136354475286582),(1152,157232310435857),(1153,32644945066125572801159182),(1154,32644945066119525420056590),(1155,1040449725651321031),(1156,1117019166458519654),(1157,1771099121151471960078),(1158,127557309145261),(1159,127008761258153),(1160,1117022465396441256),(1161,126454307012635),(1162,70370891841550),(1163,14564270256),(1164,2028466291749516060052333485178886),(1166,1135030266030686301),(1167,129206173802669),(1168,94905289007684416478355482),(1169,136351858401432),(1170,66196141630987508627423274),(1171,6494024117452704669832),(1172,11812053097),(1173,8080646800016091431062),(1174,1035947767102824487),(1175,16980541613),(1176,16926990841658739207225358),(1177,16616688732438838669006218255830958086),(1180,16980541645),(1181,3416435),(1182,11142315338119445266446),(1183,13651153631026661179442),(1184,111829918476942290041921591),(1185,136347495784491),(1186,11585073224686030372890),(1187,1878064824006098994),(1188,13208332681418425950255),(1189,1135035764461805769),(1190,1062972671053398160),(1191,1666466560019808306),(1192,129206576586897),(1193,16979501117),(1194,11437499272096421175334),(1195,16980541675),(1196,1117027414004408500),(1197,16980082805),(1199,16980476085),(1200,11585073225236054728730),(1201,13355929156954310008879),(1202,3416427),(1203,123154966257689),(1204,6235720152578331345032),(1207,1035951066040360999),(1208,118761684885527),(1209,1094495120404332698),(1210,3449191),(1211,851274898848587915),(1212,118211594494102),(1213,1094495119666118810),(1214,1117022465396703432),(1215,1135035760770383977),(1216,123709622509772),(1217,8080646800015419990166),(1218,136904298930380),(1219,1135033558256771143),(1220,9298280542513307254996),(1221,136904701657254),(1222,15101231313),(1223,9150598488137598763160),(1224,136905573728361),(1225,15101141152),(1226,139104060383445),(1227,11812020305),(1228,1094495120471548054),(1229,129207314784410),(1230,968386083359498375),(1231,133605361361050),(1232,136905573990569),(1233,9664118799),(1234,1288061931168702481),(1235,21270183481367067735327128900281384994),(1236,333304857480085518),(1237,15101173905),(1238,54408008319304680359378960),(1239,576527280542253112),(1240,129758144512172),(1241,576514084792107040),(1242,76171514181751012748296364),(1243,108208048433055081740124230),(1244,563003285842837578),(1245,1288059731944095769),(1246,127007620407462),(1247,1099011915513651410),(1248,1292566082363932698),(1249,128657559011532),(1250,1089970077414260850),(1251,130306826453197),(1252,1666466566462398514),(1253,15839592617),(1254,136904701509808),(1255,576491542320398361),(1256,129207784546474),(1257,3473536),(1258,123709622419609),(1259,70371898556438),(1260,1558314197728321565),(1262,1540279456911474743),(1263,1288061931168702486),(1264,7933050323380293140618),(1265,702645114417455128),(1266,442383),(1267,1121523863249158325),(1268,1540287703315832914),(1269,130307900211400),(1270,38689205292379185883955232),(1271,1558304301049856026),(1272,1292563883072307222),(1273,118761685827607),(1274,129207784284330),(1275,136904298914000),(1276,576493741612089370),(1277,98967590600762),(1278,9298276039463032791218),(1280,12987084355170791399456),(1281,1135035764528513196),(1282,576509136654090262),(1283,576510784042172438),(1284,3408000),(1285,4722929486155286315037),(1286,1040455773099180166),(1287,576529479565672540),(1288,1094503917571063974),(1289,1012721393541574235948188811274),(1290,1094503917638443174),(1291,15101198369),(1292,972895731106119826),(1293,576509136654090295),(1294,1135035764528775372),(1295,916177787583101432530488442964),(1296,1116991675178483832),(1297,2973824),(1298,576529479565541436),(1299,157232310468625),(1300,576493191252230170),(1301,1121529913381945557),(1302,576491542320398358),(1304,1950088878576943126),(1305,1121523315976634537),(1306,1414180314733232170),(1307,1103500670391722134),(1308,1044962122311319752),(1309,15101198425),(1310,136905574113496),(1311,139104933011692),(1313,14698102859),(1314,129758143275051),(1315,129207314825421),(1316,123159598211216),(1317,9187514500331140169928),(1318,38689205310393584393125905),(1319,1558296054712582203),(1320,2028456387322249135360833805762570),(1321,127558450053296),(1323,9298276039463033012434),(1324,1040450275608436886),(1325,891425031574011810672575963208),(1326,136905037242576),(1327,1121530461929537689),(1328,136905574064344),(1329,224308023312483),(1330,1396163716999209010),(1331,2535600817310809674953263623241762),(1332,1504261105521393678),(1333,1139539913844850889),(1334,8301958174457740894356),(1337,123708816728209),(1338,136901614207111),(1339,70370891874326),(1340,15101198525),(1341,8458366497383761163934009743867930),(1342,1067476821309317323),(1343,8929278094399113953484),(1344,127558852591655),(1345,1035891143395270710),(1346,4722911482202137485337),(1347,16980476065),(1348,114362968268961),(1349,1094498969366208720),(1350,127558852821160),(1351,103365435777184),(1352,1094498967956816050),(1353,1121523315238314134),(1354,14698102867),(1355,9187573047126564462797),(1357,940873120095320660024565923891),(1358,136905037242544),(1359,1666466567536140370),(1360,31131869213123432084062222),(1361,4464503924086947323918),(1362,111610900471954),(1363,136903761952921),(1364,1896078671618916402),(1366,1135044011537137865),(1367,15101264084),(1368,16711876777),(1369,136905506881717),(1371,1121530463204958380),(1372,116562259968145),(1373,70370891874321),(1374,13355929156955920621615),(1375,1094503917571219657),(1376,15100805201),(1377,136904298897568),(1378,124806650757288),(1379,8043744303020015943879),(1380,14698496027),(1381,12081062027),(1382,1121515068766970017),(1383,136904768684185),(1384,1044962122311016615),(1385,1067482319941329108),(1386,1558314196654506013),(1387,127008761233555),(1388,64080005226082965445083276),(1389,1135041812513841332),(1390,1116976276444995642),(1391,1135035757280059467),(1393,14462706768234112671750),(1394,65289927187896921448718471),(1395,8929264583050610270409),(1396,128656887865482),(1397,1630433370859986986),(1398,896308694488260742),(1399,12081045558),(1400,16980476061),(1401,16980222109),(1402,13466573562360965169186),(1403,157233317101590),(1404,16980541597),(1405,157240565030934),(1406,183624683593798),(1407,129207314784426),(1408,65288783476248604570755208),(1409,118761685925911),(1410,2028404386284037923464322595741730),(1411,157233317150742),(1412,931039717589282765552942252104),(1413,157233317150746),(1414,139103993200785),(1415,1116961434917298230),(1416,1094495120471548039),(1417,103367622207080622914215958),(1418,601692661014597148005957599258),(1419,129207784661197),(1420,11437499272096421175318),(1421,1139544311555875029),(1422,1139547061408858329),(1423,70373710807054),(1424,15570960529),(1425,76171477315286115515269330),(1426,1094504467595583690),(1427,8338838141910135947288),(1428,1012735900393173226457181380626),(1429,127008761258182),(1430,127008761372873),(1431,810742502202212376),(1432,15839338695),(1433,1053941280395296874),(1434,810742502403670154),(1435,15839338672),(1436,133605361377434),(1437,4746623636261940145002764738756622),(1438,1139547611231748280),(1439,16979828853),(1440,16980222140),(1441,127558852821063),(1442,139102449631420),(1443,846853145309220565352855535686),(1444,1008926170479853643),(1445,119857236893723),(1446,10552519480646496944142),(1447,136904701657256),(1449,1094495120404390089),(1450,1396163716999208998),(1451,1288061932712206361),(1452,7969961829223145488518),(1453,11437526291494759424041),(1454,14905496164052754554914),(1456,91282533492991351870316558),(1457,972895731106341011),(1458,9150688561780017725592),(1459,1504258906229702670),(1460,1288055334098911249),(1461,10551947470166701637649),(1462,122408351372412926619615298),(1464,76171477324297712480788658),(1465,123315045737123898500644930),(1466,1044962122311319761),(1469,1914089222441812010),(1470,14351864159359312551942),(1471,136905574113464),(1473,129757473013905),(1475,1013397887625928849),(1476,1121529913381920857),(1477,16980025523),(1478,13208337187768711651403),(1480,123709756252314),(1481,1013427569674379291),(1482,2213875024314650247182),(1484,1139539913844588713),(1487,1067476821309268121),(1489,139103321948320),(1490,16711950496),(1491,123705796796561),(1492,139104933011644),(1496,7302553929377092452838849038843942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2209581 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x60c11280a71049 0x27416082648307 0xbbc345862d027a 0x60c0538825044a) (w 0x83c1f5413d8fda 0x209411287ed1726 0x4f417b80a7029a 0xb540a68774814f)) (q (w 0x200409e82f7014e 0x22402587d70fda 0x142a053c0c11052 0x4f65cc852309de) (w 0xc9c16c85c50f65 0x4f60db813d0a06 0x88c10e82990919 0x9dc13882610f66))) (q (q (w 0x53604e813d04ce 0x18ac41182c7041e 0x7740f381df0c5a 0x258447e868b0d12) (w 0x1ec43f688271726 0x253a0c1c8131042 0x1564033860b09be 0xbd410d8225104a)) (q (w 0x208a124c8bd1276 0x7740f3820f029a 0x19ec5ad82c5058e 0x60c17b82490cce) (w 0x1ec441088131726 0x53641388290fda 0x136426b8b9f1639 0x5360a687d68307)))) (q (q (q (w 0x1904111821d0919 0x1ec441088131452 0x8741974285813a 0x1c5c13285850446) (w 0x1a2408180ff0c5a 0xa9617888e70d16 0x924133866704c5 0xa9615282f7064e)) (q (w 0x4f432383170491 0x79c16088230322 0xa142e782a503ba 0xb344138b93013a) (w 0x1dd40db82d305a2 0x29c0a6882905aa 0x1f5c3f688010182 0x27e2044c0890096))) (q (q (w 0x38426b40a7850e 0x12c0e380888183 0x22644782608097 0x564255814914f5) (w 0x1b1c23040e18292 0x159c385413d8ca6 0x2ae20a6c5770af2 0x9260a6815987aa)) (q (w 0x155a142c22505dd 0xf6c2bc42a595ea 0x27444a42bf8a42 0xcbe296833e85cf) (w 0x135a1acc38312c5 0x6d45d343db930a 0xfae03f817c836b 0x1e82230c9b50ae9))))) (q (q (q (q (w 0x1ce4146448d8b3e 0x218c2558836851b 0x140e1a0851089fb 0x53e310863f029d) (w 0x14660c7888f04c9 0x31e0df80c70519 0x18020bdc05f02f5 0xd1c4a4428d8956)) (q (w 0x94c1268a9c8a3b 0xde61bc80448aaf 0x2c1a2b0c4ab1449 0x3459a45a781f6) (w 0x17260f388d68b5b 0x161a2e7c55910b5 0x12ac3ab45dd92b6 0x10a4155460b8eca))) (q (q (w 0x12ec25b86a28557 0x18fe44387de8c43 0x1752321c27d13f1 0x17b2279c4f709e6) (w 0x86c13246538a3e 0x19ce31787de8cc3 0x21f44788399092d 0x5e233dc4a91412)) (q (w 0xfc05a468180fe 0x2400789ac8d13 0x1a6e156845e8d27 0x1b1e002800702b5) (w 0x5d2374c1490fd1 0x3a40ba46ed8102 0x1c2e073812a8ddf 0x42a386c94310b5)))) (q (q (q (w 0x19f4165410b8c7a 0x19f65a4883e8c7b 0x58238ec03f0255 0x103424a4161878e) (w 0x79c2c7440d892e 0x1ce607481348b1f 0x34004800f0dc1 0x15d41298a028dc3)) (q (w 0x217425588328f63 0x1f5e2d985e88f67 0x28d21f2c3e50d31 0xdc409947e1844a) (w 0x91612285ac86e3 0x6643c748138426 0x207e0f388c4903b 0x1b42410c30b0b89))) (q (q (w 0x71c42d463f8c7e 0x2dac3af482390ba 0x9c456248299016 0xc2c1838ac49057) (w 0x1d22458c527111f 0x248246bc199033e 0x218c3cf88e78272 0x67c3a948fd901e)) (q (w 0x18fe31f89d89237 0x277a343c2250d0d 0x19143f449358332 0x24de0cb87948c8b) (w 0x13ea414c8291065 0x243db44fb833e 0x1d9a3dbc00f001a 0x1aaa4a1c19d0332)))))) (q (q (q (q (q (w 0x52440749498ab2 0x92c592494f906e 0x6743a3495d8bb6 0x9bc1934963833e) (w 0xc144e2496b835a 0xc2418287b692db 0x26d622f88e8935b 0x26c2410c1d91041)) (q (w 0xc244b549db8ab2 0x1d5c0a4875292d7 0x27fe0c7818b0116 0x25da512c33d0911) (w 0x23f442d49778612 0x28be1e5876091fb 0x28d6408822510b9 0x70e00680090385))) (q (q (w 0x1114224836d0911 0x256451b85c68913 0x28de0d6817692b3 0x9dc520c5231405) (w 0x25dc1934a5583aa 0x4ec4014a6f8352 0x21b43c94a718f1e 0x227c1304a9993be)) (q (w 0x2aae0478762913f 0x208255ac1bb16b9 0x75c1e44821838e 0x58630c81608793) (w 0x299a2e2c1d90b89 0x6fc5824a678382 0x2b860d38b869573 0x24ca152c4f50549)))) (q (q (q (w 0x185c2b04933837e 0x174630c85d08ac3 0xa32500c6191401 0xdcc07b428d8c2e) (w 0x299e27b8a6681ef 0x382124c2730491 0x92c2d640e18c2e 0x9ce07d89de8497)) (q (w 0x1dda57acadd1001 0x1d22582c7570336 0x65c3ef4b358336 0x1d9441c87a10116) (w 0x2d260ca87a08fbf 0x2d4626c88670afd 0x277a5aec3050bc1 0x275426d4b5f832a))) (q (q (w 0x2dbe182832696d7 0x278e4f181951669 0x2cd626b84770d95 0x2dde445862f1699) (w 0x200640084511009 0x1d622b4c5691221 0x1e5246bc8d7126e 0xd044f94937832a)) (q (w 0x291c4c0867893e7 0x100c24e4b798806 0x1ef618087bc9703 0x2e161e9898109ad) (w 0x1e7440688e710b1 0x197400081f091cf 0x60df86350cea 0x427884f51579))))) (q (q (q (q (w 0x99411f829d03fa 0x89444b87e105e6 0x192c45e89650c5a 0x203a000c1490c8e) (w 0x417341f19002 0x9d41934001813a 0x2ec0b780b889eb 0x38c0d3812a8173)) (q (w 0x18d61fc859682df 0x2c0a33ac1a702e5 0x181419f47e18896 0x19c12385c48c0b) (w 0x91c4ed45c593b6 0x3742cd480180ce 0xfb41f24b0381b6 0xfb62da863487cb))) (q (q (w 0x18d619e83a90afd 0x12725c3c36f06b5 0x2c725c7c9c30722 0x2e4e2358981075a) (w 0x23020aac1b102a9 0xcf43e14b978e8a 0x219648388648f87 0x1fdc3c689210fd1)) (q (w 0x142c104864c9243 0x1102104cb4f0a3e 0x34c0764b4f86d6 0x2e6e54a893e9733) (w 0x111a07bc0f713c1 0x1d5a015c02b0052 0x2e765038915011a 0x1de25cfc1490929)))) (q (q (q (w 0x1cb24b1c96312ce 0x1cb61c1813f0602 0x190e09f86431629 0x99258ac5b31479) (w 0x52335c1e70cd6 0x67c43e4ba185ce 0xc043214ba78796 0x2eae06b86be8c87)) (q (w 0x164a070c8bd01c1 0x522f3c5e70a0e 0x2ebe0c88bad813a 0x425d9c1b109b1) (w 0xb9c4164bb5811e 0x26761a9899c976f 0x111444980d70b35 0x2eee465818a9773))) (q (q (w 0x2ef6071810d0259 0xbd25dfc559166d 0x2f065a58b4d117e 0x2f0e2f086191441) (w 0x20fa5e2c0f90a31 0x54112870d0c32 0x20dc30c882c978f 0x1594138857a9793)) (q (w 0x29361e58a4c9797 0x290250ccb631431 0x67c5264a4183aa 0x2d8e26f80ca949b) (w 0x1dc25e6c08d0ea5 0x4840b94bcf833a 0x3e44658b0697a3 0x91613b82449197))))))) (q (q (q (q (q (q (w 0x124a4dacac51369 0x222a249c2f10d0a 0x71c43046738ce6 0xc941d146858c2e) (w 0x147c284857909de 0x1e2c0c4834110a6 0x3ec0dc8761011a 0x4e451d81b70f02)) (q (w 0x27dc4134189901a 0xc940c98188864b 0x2ecc3ce418989b2 0x2b0c4c641898312) (w 0x11d416b43258362 0x46a16bc189131a 0x1574522411b85b6 0x22d447382f3077a))) (q (q (w 0x634323864b117a 0x271418081970272 0x2ac408d87e3101a 0xf743b083c30f3a) (w 0x624192898d08ea 0x1d8404682d710c2 0x289a0c4c18907ba 0x2ac216bc68d0c5e)) (q (w 0x75c29582df07ae 0x147c55b4325838e 0xe8e2b3855b09d6 0xe3c1d9805f0a91) (w 0x28401981c900bf 0x117c14781f7013e 0xd5c13d8271008e 0x29742b984eb0a56)))) (q (q (q (w 0x26344c283a30aee 0x11ec23585970b26 0x66c2d3403388fe 0xf041a3877d0eba) (w 0x98410d854906fa 0x1b043378887116a 0x11e04e84350d8a 0x23e43ba819b1541)) (q (w 0x83c02387550fda 0x112c13d811d013a 0x99c23f847b08d6 0x13ac3d1855b0aee) (w 0x2ada023c985131a 0x11c52e851f0ace 0xcc1f0898d130a 0x261454484d8808f))) (q (q (w 0x1b14443818a8143 0x4dc025820f086a 0x13640c980a10942 0xcc1f0847f0896) (w 0x26342358047034a 0x11e46484348067 0x1b2a050c1e70c79 0x11ec1998a03063e)) (q (w 0x261448680330bbe 0x1e8c01985df131a 0x532019c0330bbe 0xcc557411d84e2) (w 0x192c45a83bc8067 0x11d42d88a60829b 0x13aa019c1890066 0x11ac5a841898aba))))) (q (q (q (q (w 0xc6456183810bd6 0x18d419f41a5838e 0x7de19384d30aee 0x11ec0fb831f16a1) (w 0x136a0fbc47508d6 0x63a199c31f0ae2 0x1274107837d029a 0x108404e83c31496)) (q (w 0x64c0db8aaf09aa 0x17ac2f68333064e 0x71c0d281f7155a 0xcce019857d002a) (w 0x194a1abc31d1749 0xd5c0d2833303ee 0x5920d2c0330afa 0x1fba0fbc3d10ad6))) (q (q (w 0xc0432388bd12c2 0x1e4c41c877704e6 0x6dc0198b4b038e 0x9ce0d281930362) (w 0xcce0c5886d0d29 0xd0451e8a9f0a11 0x233436f84390896 0xccc32386491276)) (q (w 0x6dc216851f041e 0xcc1f481930362 0xd1c56a879886af 0x233421c83e9130e) (w 0xccc323864911e2 0xcc0e383e906ae 0x200a1abc1930362 0xd5a139c1a504e6)))) (q (q (q (w 0x6dc2168273041e 0x2aba1abc04b04e7 0xc7423585eb0842 0xd5e1ab846b088a) (w 0x10f406c8acd081d 0xd5c019857d034a 0x2ab40f6835a834b 0x15f40e3802f0882)) (q (w 0x7b6139804b0066 0x9cc0f6846b0095 0x27cc1df41a5834a 0x116422e86a283db) (w 0x221c583801484e7 0x89445b43578dc6 0x140c1df435b8706 0xfdc1d4833e8747))) (q (q (w 0x4dc41a849f0942 0xdd21ebc18d112a 0xdd62f685eb0a52 0x133a21ec09d077d) (w 0x63222cc3c50952 0x3cc313445d8272 0x2dcc02a862681e7 0x63a23ac4cf077a)) (q (w 0x11ee04580898112 0x273203cc07904ad 0x2a72127ca5d049e 0x114443f44db8aba) (w 0x25a44e245038c32 0x1a56184830502da 0x2d44b582751389 0x47e08f812101ce)))))) (q (q (q (q (q (w 0x2d401f812314dd 0x1e0403b806304f6 0xb644e247558ec2 0x1e6608f817c8eeb) (w 0xc9c3bac2dd0ee9 0x1a543cc807f04f6 0x1d5436b8029004a 0x1e743b0878101aa)) (q (w 0x1d5611e89328d2b 0xbcc24b860300a2 0x1b2446e819105e2 0x1b6436d88870c62) (w 0x52425584cb0dc6 0x120c20f849f106a 0x4d42258aa706e6 0x43c3fc80bb0786))) (q (q (w 0x205c4258013004a 0x9630b80f10982 0x180c028801b0ea9 0x64417882f3092e) (w 0x221c31886c911ba 0x236c37186d90db6 0x20d40a484ab0996 0x112c3fc849f104e)) (q (w 0x4d406c810d0786 0x9401f86d70176 0x271443081fb0c2e 0xbdc1828171061a) (w 0x205c4258327101a 0x1dd4040807701e2 0xc1451b401b80fe 0x6c13a89c501ce)))) (q (q (q (w 0x1a2200dc79d00fe 0xc2418289c504ea 0x1e7400d811f02e6 0x9607481588037) (w 0x190208fc0bd02ea 0x36424f88350292 0x185c08f805b0dae 0xc344e28861007e)) (q (w 0x3c4193880d060a 0x16e3ba8029010e 0x9d44e280e70e35 0x25aa02dc05b015a) (w 0x16c03f830917a2 0x1d843ce86950036 0x6740cf81990f02 0xc240bc401b8326))) (q (q (w 0x56405e405b80fe 0x271413a803f023f 0x120e02d80e901ce 0x4ac0b9803f12d9) (w 0x120e02d87750906 0x39c0b884f51389 0x2dbc4e244f58eea 0x13d4095803f015e)) (q (w 0x16e02d87750906 0x67c0cc87610f3a 0x4aa241c01b0326 0x5b40b48327015e) (w 0x494074811e89eb 0x25ac34ac17d0d13 0x1b5e137807f0612 0xc140b5871d1389))))) (q (q (q (q (w 0x39c0be46db8eea 0xc9c13a89c50dc7 0x1b5c3ba84f50db6 0x67c0cc87610f3a) (w 0x6e241801b0326 0x6e00d819d0f01 0x1362241c0b102f9 0x4dc0c844f587ba)) (q (w 0x21040c984f48daf 0x2ae416446db8036 0x1b6c0cd87608e37 0x285c42046db8f02) (w 0x21040c980eb0036 0x2f200dc6db0036 0x204075c175024e 0x1b6e1128a28824f))) (q (q (w 0x1a1630c868510bd 0x183a3aac3e90d41 0x148c30247618ab2 0xce419e83d10396) (w 0x181619788908397 0x18323ccc3e90931 0x23dc48047a3855e 0x235458c47e3811a)) (q (w 0x79c14387148fdb 0x90c11e82f28e2b 0x11e1438046847b 0x22d421a837f0779) (w 0x192c1a48343119a 0x2340c787e30c92 0x21b614382ca8487 0x1c5207dc0fb0fc5)))) (q (q (q (w 0x26342b9471589c2 0x14361a0850c90ff 0x3ea448c51f1471 0x159428740fb868e) (w 0x13541e183bc8a1f 0xe0c0c6864b116a 0x20242e487e8916f 0xccc40148c996c2)) (q (w 0xe9c0b248db9532 0x91c30748e78a86 0x1d32033c56500ce 0x12cc321445588aa) (w 0x1d364a38a088c87 0x23c60de81c10a7d 0x293247bc4ab0999 0x15e247cc4ab0706))) (q (q (w 0xf5405e490d8a46 0xabc4f349478102 0x1f5e16d87d692d3 0x26ac3e18993067d) (w 0x6ac59a496d8372 0x13a41b58a90930f 0xfa44f7499390e2 0x1e324e2c7ef0fee)) (q (w 0x6e40d88751134a 0x14434c49a58326 0x154c52780c50826 0x63400b86cf0cf6) (w 0x4e453b888b0c5e 0x5e43e89b306ca 0x146226844f0d45 0x23822a9c3471409)))))))) (q (q (q (q (q (q (q (w 0x10da1e6c3cd079e 0x2a9424f43cf8692 0xe74152467b893a 0x279e511853e854b) (w 0x163a4f7ca310c25 0xa1c51449f39106 0x1ef645f87bc9447 0x152245fc28716ae)) (q (w 0x13b42e24a298296 0x21841eb860e8b8b 0x8ac14289a705ee 0x209c13281dd0586) (w 0x19bc443863110a6 0x275c309866b020e 0x6c3e2884b102e 0x14cc2778225013a))) (q (q (w 0xc340d88ba28587 0x15341c3853c87af 0x77c0f2860f1266 0xbd413282f705fa) (w 0x22f44b2862d05e6 0x4e40c686470c96 0x212c40b83d70f3a 0x2104112809d0036)) (q (w 0x1fe400a82c30d0a 0x1854019885e87af 0x214c1eb886090a7 0x1fe416186851082) (w 0xc6426b42c3802a 0x71c2ac860f163a 0xdc21ebc2c310b2 0x6a4223833f0eea)))) (q (q (q (w 0x1e7423883f70b4a 0x4dc09c899b093e 0x209c173818d106a 0x3e408388870f02) (w 0x1a144eb861301e2 0x1fe400d83d71082 0xb0c42c8015013a 0x13441b084748587)) (q (w 0x6a402d8a2f087a 0x63409b81390f3a 0x1b6444386b10f02 0x3c407c80ff0206) (w 0x275c43b86131116 0x1f1442588170c2e 0x5404e87f90036 0x22aa02dc2c310c2))) (q (q (w 0x6dc41a8361826e 0x221c3c082e7031a 0x214c4eb861301f2 0xb0c430805b1082) (w 0x543fc801b013a 0x35432d401b901a 0xb0e07c8a0680b7 0x2292020c1a70081)) (q (w 0x267204ac0950426 0x22c44f42138672 0x11dc23e845286e3 0x2ce059848287af) (w 0x242a229c09d0781 0xe405b447d8116 0x2de0d980bc8073 0x120e41e819d0ef9))))) (q (q (q (q (w 0xf6e53981af07b5 0x1af42f58421081d 0x196e44688948b4b 0x1c345e386191009) (w 0x245c4c684848d0b 0x2dfc32989cd084a 0x1af63de89de890b 0x1d9c3c8808b0e79)) (q (w 0x18543e7473d8e92 0x117439e47499442 0x1d8a34fc18f0d3e 0xdc239ec7590c32) (w 0xcbc52943718272 0xcfc48b8aae865f 0x1e0622884cc8eeb 0x2c1a3c8c3f7093d))) (q (q (w 0x2e4c5a8479d81f2 0x1ef626b84d9084a 0x1f162da83fd0b2d 0x1fe613a82dd064d) (w 0x1fe2406c5af0b25 0x185c47b47f98366 0x1bb60d786ec902f 0x3ea259c4b30e59)) (q (w 0x11fc1eb40fb8336 0x1cb630b8a0a87af 0xf92093c1a7024d 0xe9c07b432d865a) (w 0xf9630b847481ef 0x11d616e82d90011 0x1102413cbad0a49 0x29f425048358b16)))) (q (q (q (w 0x1bfc1324841963a 0x19644e1484b8a7a 0x136436583d1083e 0x216610d851890a7) (w 0x1e7c41b89d910b5 0x159c2bb485f90c6 0x20dc30a883890c3 0x1d9430a8762911b)) (q (w 0x1d61838074912b 0x227e40786151021 0x179a452cbab0b2d 0x24dc3bc45e78b62) (w 0x2e2c22f48f79286 0x15dc4098572922f 0x204e4e8855b11ce 0x24de3bb80f90fdd))) (q (q (w 0x1de442182d5139d 0x55c02e817c933b 0x6cc022415782b6 0x1fc2098c131025e) (w 0x27045a6499d933a 0xb5441b49cf9696 0x282e565823293b3 0x28be5a68a710319)) (q (w 0x20e2518c06302b5 0x185c33e4a3995be 0x6041de467d9472 0x28ee0a4882c9473) (w 0xf7a00bc4ad002d 0x15e42b1815906d6 0x2741a24a458aea 0x222c3178b0a9497)))))) (q (q (q (q (q (w 0x298621285ca949b 0x28fe5d48253147d 0x14e4191c3230779 0x2a26086816e94fb) (w 0x5da548c4711779 0x92c2a5415782ae 0x2a9c567424b8a86 0x13a4519824a8a97)) (q (w 0x2a662d987da8497 0x2dca54fc5b1067d 0x133626684d1078e 0x21d2550c03702bd) (w 0x1c4a43aca7307ba 0x15e42bb85150a9a 0x29ce16c83268e27 0x2a9609982b10259))) (q (q (w 0x4ee09d81490f1d 0x1e6a538cb4b14e1 0x268255cc75f032e 0x289c3a84ac38b5e) (w 0x29dc44581070c5e 0x2b2e1128166944f 0x2502566c2771219 0x24ec45e896112a6)) (q (w 0x156434786049283 0x1ba637487ee8c0b 0x14123d1c2b30f45 0x228a0f5c34d03d6) (w 0x15f4556434d800e 0xe641d085389147 0x81c0ff85008733 0x2a741d689cc840f)))) (q (q (q (w 0x2b0c15789b492a7 0x2c0a4dacba911c6 0x119c2224aad89d2 0x16ec1154ac387f2) (w 0xd462748351157e 0xfe43df874116b1 0x204e58b88128b77 0x2022415ca551055)) (q (w 0x1fda56ac80b09c2 0x11444404a839506 0x2d2e332822e95bf 0x1a624daca3f1369) (w 0xf9c3e980530696 0xf041cc835f07de 0x29a43d784e10bde 0x274c38188b50706))) (q (q (w 0xde21a5c88b0d9e 0x2afc19f435f842e 0x12ac28143798e9e 0xf9e36184348733) (w 0xfbe30c86171045 0x11a281ca39092d 0x22c455b404787d2 0xdac41a8b2c87d3)) (q (w 0xcfc1dd8a1d067e 0x16e45158a3d11e6 0x262a1ddc51f12a6 0x17aa2f7c1c3158a) (w 0xfe42d88445114a 0x1ebe5a786788d33 0x20342ca84070d4d 0x3a3e9cba90b5e))))) (q (q (q (q (w 0x1102406c3050612 0x179e2dc833f0bce 0x208e22085071771 0x165c28380d70891) (w 0x177c41148358b26 0x6bc43a4823906a 0x21d616a88ca835f 0x3e44dd82d513e1)) (q (w 0x135c4d58984914b 0xfd620b83f49163 0x50c53b80c50931 0x3aa24cc88b0d9e) (w 0x86c04440eb834e 0x93c28f8b748113 0x3ce0798272834f 0x2402127c1b716d5))) (q (q (w 0x112c54242738336 0x62c100845491e7 0x222c0ca88870d86 0x23cc3f7878d0c26) (w 0x26042ad8b968403 0x1b52479c463131a 0x153443f46d58806 0x21fe2ea85ff0a2a)) (q (w 0x167c36ac6d50035 0x118c225887f0b3a 0x18c43b8846b0f06 0x21dc39887230c26) (w 0x1d9c0d886ca90ff 0x1dc4231887f0602 0x11ac59c884090ff 0x183c1d48b809083)))) (q (q (q (w 0x2b2c51182f70036 0x4dc3b7876d044a 0x260443f87851082 0x210647987710efe) (w 0x158c30783170aed 0x18543c2887f931a 0x1e0c23189811082 0x118c43f484188d6)) (q (w 0x23c31f487f9302 0x6c43a387670eda 0x23cc3bf89811356 0x21fc3c288410eee) (w 0x1cca31fc8c10326 0xfe43d748418602 0x6c43fc4d5155e 0x26ee0d284d691e7))) (q (q (w 0x19ce3a3808d0ce5 0x19ca4f8c63f09a9 0x1e1430a89f107ba 0x1d9a339c1930f06) (w 0x230431f867307c6 0x1daa339c63f1376 0x11140178b8f00b6 0x19cc3bb805b87ee)) (q (w 0x27c41e8898d0c7e 0x2abc1e8805a8ce7 0x2a1a02dc63f09aa 0x23445b877f0ab2) (w 0x135c0c983e30276 0x13541ee87470eee 0x16e31f867300b6 0x240209dc2870035))))))) (q (q (q (q (q (q (w 0x1f720f6c08d03da 0x6a339c4e9162e 0x12a447047679422 0xf1426544a7894e) (w 0x8944d344a98952 0x1bc10d89a68fbb 0x1dec3ee877f0722 0x231a1c8c7690ee6)) (q (w 0xe4403284df1552 0x1e1430b87dd0efe 0x6c1f08287114e 0x1dc0a98b39093e) (w 0x1dbc3bd87730ed2 0x16e2032c7710eda 0xf8449f87831336 0xe4605188790056))) (q (q (w 0x278243cc405093d 0x32c4cd80f70072 0x24fc2c4878309be 0x21e43b5849f07c2) (w 0x1dbc3b882870722 0xdd201cc7850036 0xcfc3c1846f14ea 0x1e141f083f7127e)) (q (w 0x127c3b8876f050e 0x3dc43c876a81ef 0x19401c807f0102 0x185c00d88c70e2e) (w 0xd0419840398f0a 0x27432080f10892 0x2d8c2c440f78eda 0x4dc07b83e10936)))) (q (q (q (w 0x231c35887170072 0x1dbc00d82871116 0x1e1430b80650ee2 0x1904176866a8073) (w 0x1124078809d0596 0x1df40f385050682 0x1c47a84df09d2 0x1a0c20187710ede)) (q (w 0x3de4e988830c26 0x185c07b86af0ed5 0x1943b680390f0a 0x14fc1be8b808073) (w 0xa1c00d88ed09be 0x274c3ee870304fa 0x23b400d4065844a 0x185c032877e81ef))) (q (q (w 0x1dcc3b487850072 0x1dc43b6876f0ef6 0x4dc511801a8073 0x14f41be84a11702) (w 0x1e0a032c9d30e06 0x192198c619038e 0x15643bf4065844a 0x183c2a6833100ca)) (q (w 0x23dc4b18039061a 0x1dbc3bc876d0ee2 0xcc43c240398326 0x38400d40658c2e) (w 0x196032877881c3 0xcc63b1819f1085 0x1a1215dc2db0575 0x6dc5b24391838e))))) (q (q (q (q (w 0x16d43658aaf063e 0xbdc00d860d1752 0x12c0a482f11282 0x174c386449b917a) (w 0x6c1f08ba913ba 0x138c0ae85850cf6 0x1a4437580bf0606 0x1944314859d0c4a)) (q (w 0xbdc150860d039e 0x2334323893b0be2 0xa8642481bd0c92 0x4e445581b10f35) (w 0x20cc15082f1026e 0x191c45e804b0936 0x894424821d1266 0xe4400a82230b7a))) (q (q (w 0xc0e2e983ce8543 0x23a4293888f0c19 0xc0c38685af167a 0x7ac5aa8851059a) (w 0x139431588cd12ea 0x18a40c886eb0c92 0xa1c13f82ed0036 0x6f4025810704fa)) (q (w 0x25c1128849043a 0x20ca0f5c01503ca 0x4dc0a481931156 0x7aa13fc191031e) (w 0xb2c5aa82630406 0x1924325862b0c5a 0x41c04b81e504fe 0xe4400a82250096)))) (q (q (q (w 0x2d54101826283d7 0x18b4324862b03be 0x205415043038c96 0x29940f38015044a) (w 0x88c10e89330596 0x5411288151092 0xa86324862b085a 0x54150809d0605)) (q (w 0xb5438d88a48543 0x2ea400d43038272 0x126e0d28ba4879f 0x9fa282c3ef107e) (w 0x27407c8b1911aa 0x9fe1f7883f0fee 0x9fa2e9c85309ad 0xc0a13fc7f705aa))) (q (q (w 0x2d5c07c86490c56 0x21243fb81b10f36 0xc0e1f7883f102a 0x5240f582a10321) (w 0x3f402587f7013a 0x23042e9804b1066 0xfbc41f87f70606 0x7ae0db8b348323)) (q (w 0x185451a81910efe 0x20fc40585050e1a 0x185c51a419187de 0x6441128391100a) (w 0xa845d2889e8543 0x71c181c191044a 0x1d4c0cd82428723 0x200c26c83c307ba)))))) (q (q (q (q (q (w 0x23042e9804b15ea 0x1dc407c83030722 0x16f440382a1166a 0x90e0c88225037a) (w 0x7941448281044d 0x89e16482c703be 0xa062f086170f9d 0x158c2da832f13f5)) (q (w 0x1d4307860d0aca 0x89c00d831f0632 0xb540c786490c56 0x1d4c386889f0116) (w 0x6dc0dc81a50ee2 0x89440387ff0542 0x89e12181930322 0xa2641e861710ad))) (q (q (w 0xb1e3c286150f05 0x1d62181c8fb036e 0x1dc21c8c7650c2e 0x89c07c82a1036e) (w 0x64411282430fd2 0x89e1f7883e8323 0x90e444886b103d 0xa863f886170ff9)) (q (w 0xa82121c9910485 0x3e403243ef820e 0xb2c1f7804b11be 0x22240f386690c56) (w 0xab45bf82890542 0x9f447d828105b6 0xab6138827704ce 0x14161388277122d)))) (q (q (q (w 0x23fa156c191055a 0x1c944444651820e 0x2b143a482090d72 0x64416682a715de) (w 0x9c413b826704fa 0x1ff430a87fa8d0b 0x225423d80f90d23 0x11ee0c981a50606)) (q (w 0x4dc0a488ab1119 0x98433388bd05ea 0x11ec44a889f0116 0x15c426c470d8322) (w 0x11ec38685e90e37 0xab434d85050d0a 0x64413b827b04e2 0xdc2156c26704fa))) (q (q (w 0xcbc34d4371832e 0x26342bb85650ac6 0xab4149860d0b6a 0x27405045059716) (w 0x1a6c083890f1212 0x2cdc4bc85650096 0x18342c685b5067e 0x71c47f82ad04fa)) (q (w 0x37c06b85050322 0x14165a08b8b0522 0x14162828b8b0525 0x1a42342c9a50fd1) (w 0x2254181808b068a 0x694386c1b90326 0x1d8e52582a08e4b 0x1d8c4b38a3711ed))))) (q (q (q (q (w 0xb8406d80d100ca 0x23ec13e82cd0d7e 0x163427747638a0a 0x11123b5c20916fe) (w 0x12c23988df052a 0x3c407c810700ca 0x1d8c3b582890142 0xa8447d827d0322)) (q (w 0x136214ac09d0a0a 0x2e0414b47638372 0x271c1d4848701be 0x6c45e0834f067a) (w 0x135426c8193036e 0x15dc44f827d1296 0x75c3c482908753 0x6c429886971782))) (q (q (w 0x135426c83770326 0x15e41d4889f04fa 0x36c12889e286ef 0x1afc4ea84270016) (w 0xea60c9832709ae 0xc9c49184270109 0x109e0d8898707c6 0x270c3e180df052d)) (q (w 0x26341d484271782 0x227c1bb83d107ba 0xa9c149429784fa 0x69401983270afa) (w 0x16c1074297852e 0x27414b437781f2 0x6441568505052a 0xa5e0cb89ce852b)))) (q (q (q (w 0xaa4019857d0525 0x6dc34f42ad852a 0x278c34f43a98326 0x14144ea812c8a0b) (w 0x8342c688350752 0xf4404e843d0682 0x2e0c2bb835f0786 0x22d431789110f62)) (q (w 0x344177868b0d1a 0x227c00380d701be 0x94c18486a70526 0xbdc13e81910e92) (w 0xea615682950552 0xcf43a084dd04a1 0x37c06881b114ae 0x1a9c189800b01b6))) (q (q (w 0x295427581d50552 0xa4c15683a9052a 0x1ae2128c2950552 0x1a6c019876b0486) (w 0x9dc57787491666 0x9441338321049a 0xce14a82a90322 0x29a2121c277001d)) (q (w 0x192c4058803116a 0x26044f18505139e 0x26342da842b08ee 0xf741e883c30322) (w 0xd342968486849b 0x135426c857b036e 0x13ac2c986070b6a 0x71c17b824d121a))))))))) (q (q (q (q (q (q (q (q (w 0x90c22f849f01a2 0x37c18680db01ae 0xcc18582930d4e 0xce04e82950552) (w 0x37e4028619101d 0x2cec59c85250095 0x644177868d0c5e 0x90e13e829505ee)) (q (w 0x23dc46b82dd0e39 0x34406f82430326 0x2f0c47f80d701b6 0xc2c0e386a70526) (w 0xcc14a82a9061a 0x155c14440d1813a 0xbdc343831303ce 0x2042121c2a111f6))) (q (q (w 0xa02126c8050c2e 0x79c184828914aa 0xa8412686870486 0xbdc13e809d01a2) (w 0xcc11382950552 0x8243eb84ee8067 0x2e2421b40d18a3e 0x14444de8341067e)) (q (w 0x17ec17a424383ba 0x94633786830c62 0x1c1c46289290a75 0x93414382510dea) (w 0x89c0c8801b09c2 0x19f2128c2a103ce 0x2d9c1de804b11da 0x4741c883c30116)))) (q (q (q (w 0x19342d982810492 0x23ec01985950f7e 0xe42149c4f909d6 0xa0413282490116) (w 0x193435985b30cde 0x64414985950f7e 0xa840f388fb0066 0x94612884f909d6)) (q (w 0xa563d086170f29 0x1944b180f91215 0x16cc38a801a855b 0xab407382bb0b3a) (w 0x22c1268371052a 0x9ec13883910502 0x79c128826704ee 0x23ec11380330322))) (q (q (w 0x90c5aa42518542 0x1c041668683119a 0x12c10784850e0e 0x15341dd854b0a76) (w 0x15e426f84ef12a6 0x824068882b0aea 0x145446242438a3e 0xc5c14987b10036)) (q (w 0x19b4358866912ea 0x79c128809d04ca 0x89c47d82430512 0x2f12121c1910542) (w 0x1a4444a81e70116 0x9460c981a50606 0xa1c00d8b710b29 0x99433388bd05de))))) (q (q (q (q (w 0x225444f81e70116 0xbdc01981910d22 0x9445d284f909d6 0x2152149c1910486) (w 0x90a156c8570c2a 0x65c16b42bb8936 0xc143cf88fd0272 0x135a16bc89f0e92)) (q (w 0xf44259888d069e 0x94c18485770f3e 0x227c44a819105ae 0xab4121894b14aa) (w 0xaec30a885b0526 0x4e407c8b9485af 0xc0c3cf83218116 0x64430a82d70362))) (q (q (w 0x227c44a869105ee 0x1e8216bc2430576 0x1a440d883030642 0x65c4e0845c8643) (w 0x1e841a6c08b0272 0xc243a4434f913e 0x295416b834f060a 0xa4c15d8895055a)) (q (w 0x1d8a149c2f70322 0x90c14982d787ba 0xea6531853a8527 0x1854427872b10b9) (w 0x64444f88fd050e 0x16222fc1bf0d22 0xa74039845f054a 0x1e84392893305d2)))) (q (q (q (w 0xb54427881b0642 0x22f44b288fd0c2a 0x63c0dd81e50c8e 0x9a413580f90a32) (w 0x22541288691113e 0x6e40d2830308f6 0x2740c881930362 0x97c02c41a58486)) (q (w 0x2594039870908be 0xbd432389330c6e 0x65c22e823f05f2 0x1e841a7813906e2) (w 0x23f430a884f1036 0x6ec44f809d0322 0x16634881df03ca 0x1f0c3ef861510bd))) (q (q (w 0x10f41a0851309de 0x1b3c12183c3131a 0x1a2c34688b50c5e 0x90c0d284d900b2) (w 0x109c44a81dd055a 0x13644c683d10526 0x12a02cc243034a 0x19a43158b551182)) (q (w 0x2740c8805904ca 0x1a441498327059a 0x90c0d284d907ba 0x24c44fe813a80b3) (w 0x16427c81e709d6 0xcc0c88691113e 0x69419382cd013a 0x90c0d28ba50526)))))) (q (q (q (q (q (w 0x217430a885a80b3 0xf0c5b3804a80e7 0x6a09dc4d91182 0x23c09d41a58b36) (w 0xab4444866d0d62 0x644121826708f6 0x16413d88950d22 0x2b041ad413b8576)) (q (w 0x1f0c2778a8c84bf 0x223426c86cb0ae2 0x11ec13b808f04be 0x9ec44a819104ce) (w 0xaec44f807300b2 0x183202cc2430276 0x2f0c19f83070b82 0x1ce0e385650ac6))) (q (q (w 0x71c355895f1785 0x90e46b8bc08277 0xbba09dc0730275 0x97e14388c50c3a) (w 0xa4e18583071785 0x79c17b825f01bd 0x1aac28a89090c1e 0x97e0e388ff1396)) (q (w 0x12c1be89731791 0x2d9c1de8a69026e 0x19b445e86b105e6 0x1cf404782650cce) (w 0x23fc0f383c302b2 0x15dc12f801b0f7e 0x242430782f701be 0xcc0c886ab09d6)))) (q (q (q (w 0x9dc1138059038e 0x163c4cb8b6684bf 0x1ac45e488ed0096 0x19a4336838312ea) (w 0x64404e82651096 0x153413b82270066 0x71c47f81e704be 0xa9627c84eb00b2)) (q (w 0xdf41c184a11791 0x27453e42bb838e 0x18c417981370576 0x165426f853b0e0e) (w 0x89c01981910c0e 0x24341e1825f0a9a 0xa9448480df04ee 0x14f215dc059038e))) (q (q (w 0x64c28c42f38646 0x774547804b0ca2 0x1f1419f89bd16a6 0x27417983831792) (w 0x153411380330322 0x24341e1825f0ac6 0x1640e382a51212 0xbdc15d42a584ee)) (q (w 0x14341df42a5854a 0x24341e1809d0d0e 0x14ec27089090a46 0xbbc34588b50e06) (w 0x23fc17b80df050e 0x128a15dc277038e 0x19421080f90dae 0x1acc3fc860d110e))))) (q (q (q (q (w 0xd0452283bf1492 0xbd613b81c711fe 0x138413286ff0a75 0xbd45e4430383ce) (w 0x71c179837d0706 0x148c48685090786 0xaec04e83031212 0x1534152801b09de)) (q (w 0x89c0c8827704be 0x97e02c81c711fe 0x6c06f82871249 0x23fc30680750b3a) (w 0xdf414985651786 0xf0c17983831792 0x97c0e382270322 0x71c149860f00b2))) (q (q (w 0x10e206fc05904be 0x16dc2cc83e10ca2 0x163c28a8bcb1786 0x2f24476804b068e) (w 0x19a41c188cd12ea 0xc0c132884b0036 0x644275890903ce 0x97c47f82270066)) (q (w 0xa9606f8059038e 0x259429d84df1519 0x15e413382610cce 0x97c11381910a42) (w 0x4ea15dc2a501be 0x97c02c857d1042 0x2d1209dc2a50576 0xa960e382930f7e)))) (q (q (q (w 0x98413380730aed 0x137c29d87070cde 0xaec09d801b054a 0x89c019819101be) (w 0x183a039c05904be 0x15340e380df8526 0x16412f809d00e6 0x174c0aa84a080e7)) (q (w 0x23c48183830f6e 0x3434989fb072a 0x1d409dcb33001e 0x15942a6826704f6) (w 0x164039860f0ac6 0x89e03a805882ab 0x89c56287bf0ee9 0x183c2b2856302aa))) (q (q (w 0xce02c80730066 0x28342b5898109a9 0x27418186b9151a 0x1ca459980090386) (w 0x13bc00d80730322 0x158c2b2854d0066 0x17043ba415580b2 0x1642b180730c1a)) (q (w 0x9fc3bf415582aa 0x89e02c81c70b9e 0x1fbc3bb8b050f39 0x18bc127822706b2) (w 0x984333866d12ca 0x6c0398191013a 0xcc02c85630a9a 0x55413d82670ade))))))) (q (q (q (q (q (q (w 0x26042e08a7e844f 0x241212fc60d09aa 0x200c3a98383011e 0x4ec12f82271016) (w 0x554133827b0ade 0x6442a685650ac6 0xce019807300b2 0x16209dc27b1705)) (q (w 0x2cba019c0330c1e 0x2e5434980f9036a 0x1ca404e8139069a 0xc2c18386e113f6) (w 0x64401982f7061a 0x2022019c07300b2 0x212c1e181e7159a 0x200c04e838305e6))) (q (q (w 0xcc0c8880b0fd2 0x13640c989ce82ab 0x97e55c89ce844f 0xe0c3ab82970f25) (w 0xf0c1ee825f05e6 0x6440aa809d044e 0x153418682f700e6 0x28ba113c0590c12)) (q (w 0x15da12fc66d0c5e 0x89c3038277131a 0x9fe03980590066 0x29c44e788b71015) (w 0x64c12f8265125a 0x27413f899509ae 0x64411386070d56 0xc3417b803300e6)))) (q (q (q (w 0x16c282422780b2 0xc642e9425f8f3a 0x89e02c8073044e 0x10841be849d0c21) (w 0x2d042a687750a7a 0x259413b860f0c1a 0x1fdc5d186850c8e 0xcc02c80730322)) (q (w 0x3042bc427f844e 0x30613b8327042a 0x6c538894502a9 0x183421085b51386) (w 0xcbc323854d117a 0x9dc12f860f1682 0x6e40d881b70326 0x27401982270182))) (q (q (w 0x9fc0c8805900e6 0x1663e1801a8067 0x22c2039c93305dd 0xc345d140c18372) (w 0x6461ee8b2082ab 0x89e17c828305e1 0x2d9c2c78267132d 0x19bc45a888304c6)) (q (w 0x97e0f386c50d82 0x9fe07c819b08f9 0x2252141c4df0a39 0x1a44133827b04fe) (w 0x165c1fc804a8527 0xa1c499801b0692 0xc9c16582a9056e 0xca4111884d0c56))))) (q (q (q (q (w 0x146443a8649059a 0x9a43ce88cb0fc6 0x225413f819b04d6 0xf0c1ee898d013a) (w 0x227c07c829309b2 0xa5e24d82c70d22 0xd242ed887f0095 0x8bc14389330036)) (q (w 0x1f8c1de837d00ae 0x1a4429983c309a6 0x22d410d81b9112a 0x8be0c9818f0c96) (w 0x8415683411421 0x4c01a850103ea 0xa1c499801b09ca 0x15e428a889f0446))) (q (q (w 0x18a433186eb045e 0xb5440c884d0c6e 0x18ac4ba82cb0592 0x9a428c8649037a) (w 0x3e4149818f04d6 0x6e444a827f0116 0x1a4416382970326 0xa6424d80330a66)) (q (w 0xc1c3b080328027 0x227a009c0130043 0x66c01ac6910e32 0xb1c34882d5045f) (w 0xa4e24d813b112a 0x13a44d842978036 0x79c1568297054b 0xcc0ec849b0d22)))) (q (q (q (w 0x223428b867e852f 0xf0c07e80471632 0x136420f804b0896 0xb5436588c109ae) (w 0x23c14b40478d22 0xa5e24d813b112a 0x126c04784f51129 0xaec0dc847a8577)) (q (w 0x227a12dc25d04b6 0x135c3a7801b008e 0xd400d40478d96 0x156c2b589930577) (w 0xaea179c27d0066 0x1c3417984d506f2 0x79c15680470326 0x126c163869105aa))) (q (q (w 0x96c01982970ab6 0x96e2b584d8808f 0x11e01080470025 0x13641ee822f1129) (w 0x1b3424e888c845f 0x135c025844b083e 0xb0415e86cb1182 0x2a3426f8541045e)) (q (w 0x1a440f382ad058e 0xcc24d80210026 0x1e7c45f889e845f 0xb1c11782978362) (w 0x11c01088630d22 0x644555422f8936 0x646023849b045e 0x1a440c8829704b5)))))) (q (q (q (q (q (w 0x840238863058e 0x2a2c56941918936 0x6c50a84e90ad6 0xab40ee80330322) (w 0x126c009869103ce 0xb0435e41918042 0x64c0d8870d0f3e 0xc9a117c8630d22)) (q (w 0x1e7c16683050e36 0x66c04588bf068a 0xb1c34882870936 0xa1c117849b10c6) (w 0xab4152801b113e 0x22540ec869103ce 0xa5e24d80330276 0x73c31280c905e1))) (q (q (w 0x161410e82230be6 0x18c449d82610b12 0xe8c35986ad0cde 0x6c44f828709be) (w 0x77414c8a8d0d22 0x218c0f281df0376 0xab4152884d1032 0x99c0ec869103ce)) (q (w 0x15cc55583c30aea 0x4ec0098021052e 0x11c24d80330322 0xcc56289da8027) (w 0x8418587608043 0x992010c0130066 0x86c1438293045e 0xdf44ae85490036)))) (q (q (q (w 0x192c31688b5077a 0x1a4419381930f3a 0xb9444f8639058e 0x9c42bb808f0786) (w 0x1d242ae813b112a 0x126c01080330026 0xdf40a6879c808f 0xb1c348891f13c6)) (q (w 0x157413885770786 0xc2444a808f0066 0x1d242ae813b008e 0x126c01980130042) (w 0x86c45a8a288027 0x66c48085190c96 0xab444a83c303ce 0x1aac09d8577013a))) (q (q (w 0x3e400982770066 0x8624d82c70d22 0x9a402b82870b85 0xb2c167884d0f92) (w 0x232c43a827f0a32 0x192431580330a66 0x2132023c0f9031e 0x11a02bc84f0c2a)) (q (w 0x21c4288801b03ba 0x22d41a082ad077a 0x12c32587e301f6 0x96c1e188c1031e) (w 0x136407c819b0116 0x1a440fd83190042 0x4c16b8895058e 0x27f2064c49b0066))))) (q (q (q (q (w 0x6c13e82ad09d2 0xb3401a834501f6 0x1a4426c83270786 0xd616b88950336) (w 0x6c1a08a81008d 0xf0c45d87e3077a 0xcec0fd890d0a46 0x22d4010855b065e)) (q (w 0x1a4407c818f0c96 0xb5c44a808b0336 0x126c163801304ee 0x22fc5d840478066) (w 0x1e7c44f86550dfa 0xb54311862910c6 0xb240de8269059e 0xab40f3825104fe))) (q (q (w 0x12c01a81b1008e 0x18ac02b81fb0a66 0x3e40c7864912ea 0x3240cd808b0d22) (w 0x9dc16b8895058e 0xd624d80330026 0x195437e82871761 0xb543118629113e)) (q (w 0xb2c13481bd059e 0x79c13f85190592 0x18ac02b80330a66 0x3e40c7864912ea) (w 0x11e0cd808b0d22 0x144406c81f30221 0x1f8c1a084470882 0xab448685230786)))) (q (q (q (w 0xcbc01a8463008e 0x8407c819b0ab6 0xb1c13b82d7112a 0x7ec019849b0d22) (w 0x252401940218026 0x171201ac0210026 0x8401a81cb0c0a 0x7ac019849b0026)) (q (w 0x2acc27689b08027 0x2a7c276402183b2 0x91c48f89f5074e 0xa041388577064e) (w 0x71c2f580130042 0xd63298ab10066 0x11e140811b067d 0x14a401a855d0ab6))) (q (q (w 0xcc00981c71562 0x10da01ac2e1159e 0x90a02bc34704be 0x15fc10d828702fa) (w 0x9ec39f863b0036 0xcc2ad8013064e 0x2adc15c8969075e 0x93415081d91362)) (q (w 0x147c00981c7013a 0x326019855b14ba 0x2a7406482450c75 0x15c1448a5d10ce) (w 0x2a9c083855b013a 0x11e402581c70542 0x4c01a844b08e6 0xa2201ac2e10066)))))))) (q (q (q (q (q (q (q (w 0x4e44a988d1068e 0x93414a83ef154e 0xc7c0c98013038e 0x12c22580350352) (w 0x27d402340c988e6 0x99426f821b13a2 0x192c4ba862d0a02 0x22c22e81e70c92)) (q (w 0x9341c882950512 0x2ac432985290542 0x3245678515038e 0xd40c981b30352) (w 0xd6019801305c2 0xa1c26f83750349 0xb2c28082cd04fa 0xa2428a81e71776))) (q (q (w 0x9c42ae8a9d0aea 0x18ac09c88f70066 0xa545af864912ea 0x71c15080f9049a) (w 0x11e009803500ca 0x71c559811b1151 0x220c23489f48193 0xb2c050867f0436)) (q (w 0x55a050c1e70066 0x100421183fd063a 0x6c2d885970bd6 0x274050827d050e) (w 0xc2419f82890a2a 0x11c59b8a9d0aea 0x32414082710aba 0x3e41268ab10066)))) (q (q (q (w 0xd403281c70542 0x21642a440478026 0x9241d3809d12ce 0x79c0108281023a) (w 0xa8407c8ab109f2 0x4c01a8065038e 0xcc023855b067a 0x16fc28f89888193)) (q (w 0x11c19e80c90512 0x11e0098033038e 0x79c16589f30cfd 0x2dfc2f482890a2a) (w 0xc94143828105b6 0xa8407c824d0036 0x4c01a8065038e 0x156c2dc804b0aba))) (q (q (w 0x15a064c033008e 0x3241bc8289013a 0x112c2ad85b90096 0xa8407c8033008e) (w 0x4c01a8065038e 0x64c19a896280af 0x3241248b5c8193 0x107c5838963033a)) (q (w 0xb2c14a827d0b2e 0x1bd4443868316ae 0x14542f2852b0a02 0x19407c824d008e) (w 0xa240f384df006a 0xa8401987db09d2 0x17a207dc013038e 0x274050411b8e3e))))) (q (q (q (q (w 0x13b400d89b1050e 0x145428f80fb0512 0x93401980570236 0x1940e382a101f2) (w 0x152202bc013006a 0x219c04e80c90112 0x15d42b98267062e 0x19415080f90066)) (q (w 0x144414440898026 0x27448581dd03ce 0x99c18b836d0192 0x15742ad8461067e) (w 0x178c21285df0112 0x71c15080f900ae 0xcc01a8065008e 0x252406f40358026))) (q (q (w 0x4c01a88fb0ab2 0x1d8447d40478066 0x20040198013006a 0x4c01a88fb0066) (w 0x23c330854880af 0x16d40ac873d0fca 0x140437a866f12ae 0x2544e58bbf0a2a)) (q (w 0x23ec2ac888f04ee 0x23fc48481e70066 0x13b426f8013006a 0x23ec3b0804700ae) (w 0x4e0198013006a 0xce11483870a7d 0x154c009c0130029 0x1a843988a9a806b)))) (q (q (q (w 0x11e009887713f2 0x293202bc3830a05 0x8c40ad40658026 0x226067825702f2) (w 0x21204ac01313ad 0xac4157817d075e 0x13a40fb88ba8143 0x289c29286e881bf)) (q (w 0x3ee009888b0c5e 0x6f40df81bb0c79 0x246404983bc8237 0x4ee1a4834306fe) (w 0x4c1e588b91201 0xa1c12e89ee829b 0x6a0c8c0131446 0x13a454c41bf91d6))) (q (q (w 0x776201801a8397 0x6a0f9c28f0035 0x164c00d42298b2a 0x90e2cb801a845f) (w 0x6a123c5990035 0x15f42e3424d89d2 0x96e2be84ee84a3 0x103a12ec58b0035)) (q (w 0x4c268425f8afa 0xa062d7801a84ff 0x1752144c0130bb1 0x4c2eb428f8026) (w 0xa561fc801a8527 0x6a14bc3fd0035 0x4c30142a1880e 0xabe00985fe855b)))))) (q (q (q (q (q (w 0x132a15dc013099d 0x4c30042bd8026 0xb3e2d8801a858f 0x139a16bc0131229) (w 0x15f427642e58afa 0xbd600989b285e7 0x6a17cc99f0035 0x4c4f6430394ae)) (q (w 0xc660098a2c862f 0x6a18ec0131435 0x2c8c00d431f952e 0xc8e3e5801a8643) (w 0x6a197cb1b0035 0x4c43b433590e2 0xd3600989ae868b 0x6a1a7c0131611))) (q (q (w 0x4c309435b8a6a 0xdc600988c686db 0x222a1bac0131411 0x4c4e943878026) (w 0xe56347801a8723 0x6a1d1c01314ed 0x15f457343dd964a 0xfe62be8a7e87df)) (q (w 0x15fa1fec5370035 0x15f42d444018afa 0x101e2be8b1c8807 0x6a207c57d0da5) (w 0x23d400d44218d5e 0x117e3ed801a884f 0x6a234c0131101 0x15f41c0447792f6)))) (q (q (q (w 0x11ee00988848703 0x6a23eca8b0035 0x22ec00d4115822a 0x126e588801a890b) (w 0x1b92251c01310f9 0x21a400d44b38afa 0xf262be83c88997 0x6a267c013141d)) (q (w 0x4c4fc44d19126 0x137659c801a89a7 0x60a273c013163d 0x4c0b141838afa) (w 0x13a6471801a82c7 0x6a276c73f0035 0x269a277c01314f6 0x4c55d45038026))) (q (q (w 0x13ce00984f28a0b 0x59a284c0130b91 0x4c3d241678026 0x29e00980a68a1b) (w 0x2dda288c57d12b1 0x26fc00d45178026 0x14765bc801a8a33 0x21ea292c57d1041)) (q (w 0xfb400d45318026 0x14d60098a0687db 0x2e4a29bc57d0c69 0x2c0c00d453d8afa) (w 0x154e009866a8a7f 0x6a2abcbb90035 0x2c5400d456b9702 0x15fe432801a8adf))))) (q (q (q (q (w 0x190a2c5c0130d41 0x2e722c6c01b0026 0x15f4192458f8026 0x11660098458864b) (w 0x23222c9c0130ea9 0x2acc00d45958026 0x16662be8ada8b2f 0x6a2cdc9930035)) (q (w 0x4c51145a992da 0xb0e00982c28b5f 0x279a2d8ca150035 0x4c00b45b38026) (w 0x16d60098780802f 0x28122dbc0130c81 0x15f42d245bf8026 0x17062be87bc8b4b))) (q (q (w 0x1d321ebc57d07ad 0x153c00d457d8026 0x170e51f801a8a9f 0x6a2e2c01311f1) (w 0x1d400d424b8496 0x171e54c801a80eb 0x1b6a2e4c0130e25 0x4c54245cf8026)) (q (w 0x175e009899c8bab 0x13322ecc0130cb5 0x1f4c00d44cd8026 0x1026204801a8bb7) (w 0x2b2a1a8c3510035 0x2ab400d45e38026 0xde61bc801a8bcb 0x2e9a1a5c0130695)))) (q (q (q (w 0x179c00d45e98026 0x17ce4da801a8bcf 0x6a2ffc6990035 0x266400d45bb8b76) (w 0x180e561801a8c03 0x6a1ddc3bb0035 0x4c24c46059046 0x181e0098ade8933)) (q (w 0x6a100c0130401 0x4c25446118ce6 0x4e00987dc8953 0x6a152c2a50035) (w 0x72c00d40df81be 0x5ee034817a8037 0x72e1c884e116f5 0x13864168451106d))) (q (q (w 0x11ee405847b1011 0x56e067815b02f1 0x1fa20dbc1b706ed 0x184e4058809103e) (w 0x1e6a30ac2870631 0xa1c2e746178332 0xc341f585fc8c33 0x22cc0b0840c87d7)) (q (w 0x164a0b0c3870d9e 0x66417a440d827e 0x18760d1872c8b27 0x6860d089ab0ea1) (w 0x18bc4d284630d95 0x2892231c7e9070e 0x1f1c5c646298672 0x287c29c82210b46))))))) (q (q (q (w 0x1e9c3fa8a830396 0x1c0c1b8871712ea 0x1fcc19b86b70722 0x96c59685330fd6) (w 0x112c234842d0a66 0x19643fb435d86ba 0x2b34541435d86ba 0x1ca432c87f70a72)) (q (w 0x24bc24e830706fa 0xcfc21283f70c1a 0x101c2a6862906ba 0x12ec25b83c30fde) (w 0x11a438187fd095a 0x1fec1c8861d05ea 0x68c08c87e90896 0x68e3c684630fe2))) (q (q (w 0x18741aec1c70ff9 0x1e3423187f10896 0x12f442041a38346 0x12f420787fc897b) (w 0x1dbc23884730ff6 0x1fa423187f10346 0x107c1fc41a38f1a 0x197c24084639386)) (w 0x12b43f784c10346 0x4818f1a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,282282671486287045049480241184),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(9,2535566149850446600698311792255010),(10,46),(11,247617327665806401165731299357),(13,1121525515335147634),(14,1139547609486721229),(16,9187541527427469213877),(18,941338644052091025),(21,118761685377159),(23,118761685926023),(24,1139539913509396685),(25,1630361895557357579),(26,56630755123222),(28,8265127751547974066200),(32,65289410557456870878118033),(35,37783175028475312430604314),(37,1753174),(40,123314123386405015691821122),(43,104584406303642405363646497),(44,128657559036018),(45,123709487775768),(47,1062978718636023947),(48,111611974123661),(50,3154378778),(51,139103993348269),(56,1450038),(57,427411269541433626037819477481425268195334),(58,16980025458),(60,71333560125763489681776779),(66,61662153550824910076674192),(68,4787230564173652286278411616493708),(74,3154378774),(77,15100780689),(79,1179791),(80,63173200185417748205248656),(83,517946946456313882),(84,98967925956662),(89,7711585796857854591121),(91,7674638252319962136712),(92,62871116281940435107168392),(96,16711950481),(99,282270278373146871828672757766),(100,1008909682973278241),(101,129207784521866),(102,534854176828936409132123234440),(103,846764701413171340),(104,1135044011000389813),(111,581901642232228209587264225394),(112,126035128894307208792604731),(117,537328847686436063783228153996),(121,16617317561419301641822431885672923142),(122,16617195862012337758505627821839409158),(123,1017933926738837618),(125,981863889442701326),(133,118477903405421912725274630),(137,1135030261869674529),(138,9298276030114096889970),(141,247723820377620494),(142,136903426441389),(143,7822212208757929246856),(147,537328848756432790100636803217),(152,534850550051423518200377278598),(157,6774572423133787501197755578638370),(158,2434136767347830231678982132613144),(165,183632065593358),(166,436899743537479697),(167,1825580289944514897476308764278790),(170,139103321718941),(171,8043627180838777684114),(172,14228791441),(173,8043627180838777618570),(175,53199119357155448965939336),(176,2454456318477612331858069003911174),(177,481918149437308975),(178,1062978719844090060),(179,32989308600346),(183,55616380669045303061651592),(189,846770748727132299),(193,9335169517710417797235),(195,1950089428668301334),(196,130307564789933),(200,34758794277445106273533967),(208,8301958100781937958937),(209,977399327109308470),(210,124258908258418),(211,1121523315976618157),(215,123709487816849),(218,15100747921),(219,123705863102487),(223,1062978720179241074),(225,98967590600871),(226,94018043199622),(227,2072825),(228,124804368777350),(229,517973337956999210),(231,14905419600110310195234),(232,92918531571846),(233,95117554827398),(237,194621209362531),(238,120410953375858),(241,14942159963120948363279),(245,1843353),(246,100955858448327420332474385),(247,10847144907794660253702),(248,1117015867252219962),(249,99517816004722),(250,11275657350),(251,8671019177616581804241),(252,15436406918),(256,537313129621454542722381848598),(259,1612345298024603689),(260,1135044011000389858),(262,127008761233542),(263,14362542103),(265,118210990121095),(275,11585073224685896048666),(276,134155586650226),(277,127008761258150),(278,10994736874783114616842),(279,134155586912370),(281,11544125578),(282,15704883371),(283,15704875146),(286,1414190210337841178),(289,134154512908402),(290,12081045675),(291,1099002567986659442),(292,136903426154641),(293,75264303281175584350568562),(294,129208120270962),(295,123709018439833),(296,1117027411990839411),(301,15705333875),(302,134705409843314),(303,981901281160478835),(313,157231840673809),(319,1585320401054597152),(320,139104933027954),(321,13208891130522139811887),(322,11585037196439035723823),(324,1693419988130136120),(325,11289920813158069854226),(326,14020088509750865256508),(327,1693419988130267224),(328,12081062034),(329,1693419988130267192),(330,118211795902578),(331,120410819158130),(336,118211661160562),(338,1062978720179257458),(341,134702188167317),(342,1711436585126035516),(343,1711436585663037500),(349,1585320401323032608),(350,1585320401323098192),(351,127007083331729),(353,409860005374984217),(355,1711436585662906428),(359,136905641074802),(363,2147663886),(370,1062974317032202355),(371,1288079525166833696),(377,15436898419),(378,53332488683552),(380,120410818691186),(385,9298276030116244635762),(395,3579064711052293357600),(396,30790016974870),(398,48384350666807),(399,9187491979034468393074),(400,76171477279255118197964914),(401,1121523315909501042),(402,16711491699),(406,2332724718724998253256490438705158),(407,1139534964968824946),(408,1117015862554853409),(409,1288115261442097174),(410,1058473471284658290),(411,14794739153262386675778),(418,413),(421,2332742054721878788405403396096014),(422,66528238829624),(423,113652309244507546731610184),(424,8671010164368401842290),(427,23689691158),(428,13355929156955450859567),(429,9335020892325443477618),(430,16711122998),(431,128102769434758),(432,123709756276763),(438,432),(440,420),(442,416),(443,123705259122711),(444,1058472920589369458),(445,1135043461982527668),(447,247615514129579596624601300998),(448,1135041810500395123),(451,428),(452,12175328519691929477130),(456,424),(458,139104060350578),(460,4612231007314721300560),(465,2147696662),(466,614088687900872197106937569428),(468,123323789556871279865020458),(477,1121523315238109298),(484,1135044010798555251),(486,117269494288329120636485649),(487,139104932561010),(491,9335110970919087186035),(492,123709286916241),(493,136904298438801),(494,1062978720179503218),(497,15101264029),(498,263428181326936634102202938887421365459705803424514054),(499,1932092624492707862),(500,76473745668179320563540140),(501,626453578601224848549413527606),(502,1139528917520367730),(503,8523377665534265466995),(504,12470404365078758055954),(505,12470512453119216607250),(506,12470525977662262501394),(508,8634062632476437217395),(509,118211795427475),(510,9335174018015335997554),(512,986405980367044723),(513,1058466323318284403),(515,1139547061006049395),(516,139102516641906),(518,4243165518152532975645),(519,139104865591411),(525,108816532174561988472799270),(528,120407060537458),(531,1017933926738575474),(535,1288079525166833686),(542,183623811121199),(545,7933045819780329840787),(553,183623408468015),(554,1540297598853333017),(556,1585320401255899168),(558,1288061931168702478),(559,1121530463406276722),(560,9298280537012527562924),(561,8634062634125838876787),(564,53332220182560),(568,119311441690777),(570,101716369547399),(571,986400482003206258),(573,8634112117636982063142),(574,1017937225139748978),(576,626472621285808078868032757814),(577,1035951069798907937),(578,8671014676764995158130),(580,74961665925842512922214550),(582,9297861641219789971484),(583,118211594469399),(585,309521584070553912365539541018),(588,50032745381907),(589,986407080079450226),(593,53332488618016),(594,1040450275608019079),(595,117269494288334069109948482),(596,1585320401255989325),(601,76171477031524700146016371),(606,4612231017210728374301),(607,2515266406971510306941989988876316),(613,124259244089458),(614,1010265462141132823407404531744),(615,68727262249052),(616,124258907996274),(617,32989308665882),(621,1121525515335106733),(622,120410952908914),(624,9150593986729276547159),(625,194620672491619),(626,194621209395299),(627,4966629390),(628,1139547609419415666),(629,15705358563),(630,1062978720179298418),(631,1032495794575179479632694444058),(633,206716307021912),(634,15100805265),(637,37782510941179011878010897),(638,9298276025712023183453),(641,2535548808413768866215935795871778),(642,2147696657),(644,463901001410535438),(646,2147663889),(647,16979959965),(648,9150688560678224183411),(651,981870484633419790),(652,1099007517198532722),(653,129207314391179),(654,71032878418063697519378546),(658,16979959923),(664,66527433523256),(666,50031738748950),(667,1067473522573025395),(670,9335065930524633210995),(671,124255217016946),(677,136904768585881),(679,1121520566325100658),(681,463901001343385614),(682,11544125595),(683,1017932277471658098),(688,563013731606028348),(692,76171477274750966398550184),(693,120410953302130),(694,1067480120447869096),(695,1121523315305259122),(702,63779392602162),(703,69823546729544850863652978),(709,50583642456090),(710,563012631691485213),(711,981863887563653142),(712,1135035764528775371),(713,53332488683549),(714,11142887389280432676878),(715,136903694655602),(716,1135041810433212531),(717,71032952232056091825291378),(722,9187460449436949430387),(723,1288077325338148889),(724,1053966022560850034),(726,98967590625448),(727,517946396431958042),(728,1058473471284396146),(729,58830449360938),(730,12987052816778924843040),(731,1745010702),(732,136903762043084),(733,8338896712343852466290),(734,128646484713515),(735,48384350666774),(736,9335156006915495166067),(737,139104932438130),(738,563008783803703313),(739,1121525514999603314),(740,62870636436891144507064376),(743,481917599077490714),(744,7708187196958688130282974519984208),(745,139103322202272),(746,544999332492271641),(747,1117015863091527730),(748,50031738748942),(749,1139547610090758258),(750,13651730128612604133426),(752,1008905284121591904),(753,481918149437284378),(754,1058472916428152946),(755,75264155635162102235725938),(756,6510313489),(759,1121523312889266344),(761,139104932790386),(762,152227352245898735853438927594917568786319055415146388936003821640),(765,767614100285683728870908674075),(766,101716369547318),(767,1121515068901204082),(768,986407080079573106),(769,968391028141899890),(770,75264229494198740293148786),(771,544988887064903712),(773,9298140877039728304144),(776,8671010166568499462258),(777,108207494967626950399967279),(778,517946396499173398),(779,1053928081825996833),(780,4243233054552609906714),(781,14351864145614343323654),(783,14499438098204019736582),(784,123314123386407213708361757),(785,14315123789751604543522),(786,14942159955973048975366),(787,15089733908562725388294),(789,3449143),(791,3514655),(792,3547451),(793,1558304301049856059),(799,1013429227599626264),(802,10469425179),(806,1135044010999939241),(807,120410281820299),(809,136904701575352),(811,15089733922307694616582),(812,139103993274572),(815,1117015867454570701),(823,3547439),(826,56825306493165181198278796),(828,1035946675981140168),(829,120410617381010),(832,6936754982421794078865),(833,3547447),(836,458091013175318998247556653196),(841,810742502202146832),(842,465521374084434736169473941644),(846,14942313105852063088706),(849,15052993570294320398402),(850,14942272563556993163270),(851,12685041810),(853,15839584425),(856,3514703),(858,3187027),(860,1035926881885814886),(863,12416606354),(865,3514711),(867,14631002247),(868,3383643),(869,15101231264),(871,3514715),(874,94909679837262884020650043),(875,157240564826126),(879,12618090910408166268950),(880,810742502202245148),(881,6936791011218813034636),(883,1053922586415644778),(884,14630174747),(886,8301958157414907936913),(887,7859033637662647066764),(888,1117022465396637777),(889,15839133801),(892,12618090910408166268998),(897,3481963),(898,139101979672721),(901,55617266144289887205113992),(903,563016481593032760),(904,563003285842886688),(907,3449203),(912,563003285842821152),(915,3449209),(916,98967590600758),(918,563003285641101341),(919,136904701575337),(921,563016481593065532),(922,79171347423286),(924,65289853400915678606860424),(925,5838848023),(929,2089335797133173826439968242941962),(930,15839396001),(944,16980467900),(947,1058472919313989746),(965,3247018808625516978190),(968,120410953392282),(972,12765664862997775466522),(974,1288059733152104473),(977,16980058293),(980,80273610948662),(982,80273610948666),(983,1035946675981140177),(984,1135035764528619696),(985,9298212975316300472413),(987,981883686357368922),(989,1008886590141939808),(999,1135006073687965820),(1004,103915124400182),(1008,118211593576471),(1011,98416425255046),(1014,10588949044705781800982),(1020,103365435662481),(1024,139103993348285),(1030,103915124400275),(1033,129207784546484),(1035,12987070831177367224352),(1038,85768417001505),(1043,157236001693728),(1044,86446830160536372779540512),(1045,9298212982471246905521),(1072,114362968047789),(1078,11437499272096353927190),(1079,123151745507355),(1081,126458467762203),(1091,3547423),(1096,1121523315976618184),(1099,11142315338119512449038),(1100,1135043461982617785),(1101,14020088512500382261301),(1102,118211527385238),(1104,14351864157160289263626),(1105,1135044009792184435),(1109,123709756276890),(1110,1121523864993988761),(1111,103914385932346),(1113,3514721),(1114,3481935),(1118,3416379),(1120,15101255840),(1121,1134987379708313724),(1126,3449175),(1127,2810143),(1129,3383639),(1131,123155772473377),(1132,1117015867252219958),(1133,1288149350664634390),(1134,3416445),(1135,1121530462063755417),(1136,14315123807345938333762),(1138,12323478933583933390862),(1139,1062978719844090065),(1143,2892111),(1144,199018785882147),(1145,1035951623850614898),(1147,123155772538913),(1155,1040449725651321031),(1159,127008761258153),(1160,1117022465396441256),(1161,126454307012635),(1164,2028466291749516060052333485178886),(1165,79171347234849),(1166,1135030266030686301),(1167,129206173802669),(1168,94909310618605151255388186),(1169,136351858401432),(1171,6494024117452704669832),(1173,8080646800016091431062),(1174,1035947767102824487),(1177,2028404386284037923462673126735878),(1178,1288082823701569558),(1179,119856968712215),(1180,16980541645),(1181,3416435),(1182,11142315338119445266446),(1183,13651153631026661179442),(1185,85772108308513),(1187,7563957791726800871560),(1188,139103993389225),(1189,1135035764461805769),(1190,1062972671053398160),(1191,136354072559643),(1192,129206576586897),(1194,11437499272096421175334),(1197,16980082805),(1200,11585073225236054728730),(1201,123155504037921),(1202,3416427),(1205,101166680875153),(1207,1035951066040360999),(1208,118761684885527),(1210,3449191),(1211,103915124400267),(1212,118211594494102),(1214,1117022465396703432),(1215,1135035760770383977),(1216,123709622509772),(1217,8080646800015419990166),(1218,136904298930380),(1219,15100780697),(1221,136904701657254),(1223,9150598488137598763160),(1229,129207314784410),(1232,136905573990569),(1233,9664118799),(1234,1288153199291097142),(1236,333304857480085518),(1237,15101173905),(1238,981888633891168346),(1240,129758144512172),(1243,108208048433055081740124230),(1244,563003285842837578),(1248,1292566082363932698),(1249,128657559011532),(1250,104580717454739866206519322),(1251,130306826453197),(1252,1666466566462398514),(1253,15839592617),(1254,136904701509808),(1256,129207784546474),(1258,123709622419609),(1260,9150566894760553275417),(1261,139103993348268),(1262,1540279456911474743),(1263,1288061931168702486),(1265,85772108693537),(1266,442383),(1268,1540287703315832914),(1269,130307900211400),(1275,136904298914000),(1277,98967590600762),(1279,10552519474048621871126),(1280,1585333595798052896),(1281,1135035764528513196),(1285,98968060395691),(1289,1012721393541574235948188811274),(1291,15101198369),(1292,972895731106341016),(1296,1116991675178483832),(1303,1288149350664634382),(1304,119857170497679),(1305,1121523315976634537),(1307,846763051944411281),(1309,1008926169741352987),(1312,1135035764461404329),(1313,14698102859),(1315,129207314825421),(1319,1558296054712582203),(1320,2028456387322249135360833805762570),(1321,127558450053296),(1322,138554170466473),(1324,1040450275608436886),(1325,891425031574011810672575963208),(1326,136905037242576),(1327,1121530461929537689),(1328,1135043461982658740),(1329,224308023312483),(1331,37783396502000237560561704),(1332,1504261105521393678),(1333,1139539913844850889),(1334,8301958174457740894356),(1335,6789194545029046280331),(1336,14631010331),(1337,846776247560437913),(1340,15101198525),(1345,1053968764360220726),(1348,64986551913254707258335368),(1350,127558852821160),(1352,64987289796530653948436616),(1353,1121523315238314134),(1354,14698102867),(1358,136905037242544),(1360,435807185773817442327222927495),(1361,4464503924086947323918),(1362,7969808679346279465096),(1363,136903761952921),(1367,15101264084),(1368,16711876777),(1370,1819518574713471015),(1374,13355929156955920621615),(1378,124806650757288),(1379,8043744303020015943879),(1380,14698496027),(1382,15503851689),(1383,136904768684185),(1384,1044962122311016615),(1385,1067482319941329108),(1386,1053968764360220730),(1387,127008761233555),(1388,64080005226082965445083276),(1390,1116976276444995642),(1392,123705595469969),(1393,14462706768234112671750),(1394,65289927187896921448718471),(1396,128656887865482),(1397,1630433370859986986),(1398,896308694488260742),(1400,16980476061),(1401,16980222109),(1403,157233317101590),(1404,16980541597),(1405,157240565030934),(1406,183624683593798),(1407,129207314784426),(1408,65288783476248604570755208),(1410,981868291314892833),(1411,157233317150742),(1413,157233317150746),(1414,139103993200785),(1415,1116961434917298230),(1417,103367622207080622914215958),(1419,129207784661197),(1420,11437499272096421175318),(1424,15570960529),(1427,8338838141910135947288),(1428,1012735900393173226457181380626),(1429,127008761258182),(1430,127008761372873),(1431,810742502202212376),(1432,15839338695),(1433,1053941280395296874),(1435,15839338672),(1439,16979828853),(1441,127558852821063),(1443,846853145309220565352855535686),(1444,1134992876326101017),(1445,14905446625006609326090),(1453,11437526291494759424041),(1454,8264992619920727711840),(1455,1288061930967343126),(1460,1288055334098911249),(1462,122408351372412926619615298),(1470,14351864159359312551942),(1474,1013428127685410961),(1475,128108541304966),(1480,123709756252314),(1484,954879131560116373),(1485,111833718681880553656836146),(1487,1558296054712647739),(1488,157236270161952),(1490,16711950496),(1494,15),(1495,19193348118),(1497,15101198493),(1498,5387097863744825712655),(1499,86446461225628507155324960),(1503,139103993143472),(1510,9664151567),(1511,83569393745953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2209581 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29743fa8a8314b5 0x118c1b8853712ea 0x17340d1804b0fe6 0x168e00e86588a73) (w 0xf1c34e86fb0a71 0x12dc25d87eb0fe6 0x9fc1e184810b46 0x1e3425687ef0896)) (q (w 0x12041a286d88903 0x164a240c78d0332 0x1206240878d0896 0x1dba25bc1b50ea1) (w 0x7c3d387f301ea 0xf5c4e240f58096 0x4fc257879901ea 0x1b7c37c87e9081a))) (q (q (w 0x1fbc1c386c30d9e 0x68c025878d0896 0x100207ac4810fe2 0x83a09fc49d083e) (w 0x12043f883d788fe 0x275410744018346 0x3d420084070a6e 0x10060d184810fe2)) (q (w 0xe1c3178b5f0fd1 0x101c29b89d50ede 0x12043f880f50f1a 0x1fd2203c4010346) (w 0xd42ef85bf1686 0x14dc201860904b6 0x3d42008407130a 0x12c22584810fe2)))) (q (q (q (w 0x4dc1d140f58346 0x68421a83e1093e 0x1fbc4c2847f0ede 0x112c1c386c30dbe) (w 0x6863c681a30096 0x10063f881990e59 0x1ff43c6844b0342 0x112c20041a181ea)) (q (w 0x6841eb87fd0f1a 0x83a0d0c1a301ea 0x10060d183d783d6 0x1ff43c684bd0fd1) (w 0x101e0d087fb01ea 0x1fec58782010edd 0x1fc420086df0342 0x1ff41c386c3080e))) (q (q (w 0x68c025844b01ea 0x3d620387f103d6 0x272a0d0c071064d 0xbdc3ec82af0a9a) (w 0x14540d881a38342 0xb343918731051e 0x112c2cf870f068a 0x9cc3a8420181ea)) (q (w 0x1dbc1c3862f07b6 0x1fec235847f041e 0xb5a100c0f50402 0x66c07a83db1346) (w 0x11ac1ed820f0ea2 0x2be2200c76f01ea 0x4dc1d181930b82 0x1b7c1f087ef093e))))) (q (q (q (q (w 0x83c1c386c308aa 0x1fec3b7844b0096 0x3d410087fd0802 0x100429e8bb28803) (w 0x100607a82010ffa 0x100423f81ab0305 0x60e07a82010ffa 0x80636f88cd06e1)) (q (w 0x6743b782e10341 0xb344ad834c8803 0x101e225830d0342 0xa3c16685150345) (w 0x101c3fe8b0f0e1e 0x1c8c3fd80f50896 0x15da0d1c3450e62 0x60c3f884690786))) (q (q (w 0x251c55344078896 0xb8419387d9007e 0x12842b087ee881b 0x3a405b833f074e) (w 0x14bc2ce816b02e2 0x10342f689a1026a 0xc343ec87fd007e 0xc9c17b81990f1a)) (q (w 0x1d42206c19305c2 0x18fc1e9847f8336 0x64c26b898108da 0xcfc090889c87a7) (w 0x183c19383ad07d6 0xc3403a835b0152 0xfac214825086b7 0x10040d0860d05b2)))) (q (q (q (w 0x1dbc3a8830d06b6 0x6640ce819f0f1a 0x9460c983d30fe2 0x1fc21adc1950f19) (w 0x6640cb83d3896e 0x167446c834c8903 0x1fc05b860d04a2 0xfac2fe80a9024a)) (q (w 0x6843fd82cd05b2 0x1fc40c9830d0802 0x12043c640b7836a 0xd6c3b740b7816e) (w 0x5543f84251816e 0x2dc3b78251033a 0x4a453640b78326 0x1fc426b81a113aa))) (q (q (w 0x66c0cf830d0ede 0x55605b87510326 0x1d440aa81970f19 0xf4c3b740b7816e) (w 0x1e340ca8199032e 0x68607380a882ab 0x9460c9827b0175 0x5540c98171064d)) (q (w 0xc9c0b6849e86b7 0xcfc1cc841f0fde 0x2a9c1b9804b0ff6 0x1fc41ad813508e2) (w 0xf0c05b87fd0326 0x2c60588155075e 0x2c44ea873907b1 0x2c60aa8193075e)))))) (q (q (q (q (q (w 0x2cc1e9c3050151 0x2c405a81a102aa 0x2ce0aa819304a2 0x1ea2128c02502a9) (w 0xfae03180d50052 0x2c412881750256 0x2c605981550326 0x19d2128c6ed13a9)) (q (w 0x5540c980bd07a6 0x1006070837487a7 0x2dc3fe81930346 0x1fa424f87ef081a) (w 0xf4c056832705ee 0x36406a82510fe2 0x4d405881550f52 0x2cc0c9812b0052))) (q (q (w 0x1dc0318174815b 0x2cc0aa8193015a 0x64c1ad80bc815b 0x552058c0ad0162) (w 0x2b605680b10342 0x64c16e87d902f9 0x17f403f812902aa 0x17f2058c0ad02aa)) (q (w 0x2ce056815500fe 0x1f6405a83eb02e5 0x64c16c82dd0152 0x2cc056812102aa) (w 0x2a94054811e815b 0x2b409680e90166 0x2b60aa80b10326 0x2b401f87d902a9)))) (q (q (q (w 0x2ce443836c8163 0xc9a08fc09d0b6d 0x64c07381250152 0x17f419340a982aa) (w 0x2a40be807f015e 0x5540c980ad0162 0x67c4c387f08153 0x2a6054875102aa)) (q (w 0x135a056c66f06d9 0x9f412140b18326 0x15c258813a8343 0x14643fb85a90fde) (w 0x115401a84370fea 0x1ac436186cf041e 0x1ff43d387f3070e 0x112c054876f016e))) (q (q (w 0x107c21283c30306 0x12c1ed87fb07b2 0x11fc50b8155035e 0x2c605880a90ede) (w 0x1dbc058819d0fe1 0x169c00a40a98152 0xe1c317876f0152 0x2c657081af0096)) (q (w 0x2de05485d90fd1 0x4ee02580a90f15 0x1fba0aac08f0fa1 0x2c43a88155016e) (w 0x1fd45238378816f 0x4ec551834707c2 0x4ee0c1844b0096 0x4ec4c0838b0ad5))))) (q (q (q (q (w 0x2cc0c6413b8306 0x2a40ee849f026e 0xf844e140b38306 0x12c2438aa30672) (w 0x1dbc09d80590166 0xb5a059c1830ff6 0x2cc05b413b841e 0x1d440aa80b10ea2)) (q (w 0x60c26b40b38162 0x261c09d40b78362 0x4ee05889a30152 0x11ac557832311e5) (w 0x2ca09dc0b70276 0x2ce09d83e308da 0x3ee282836101f5 0x1d444d180b30096))) (q (q (w 0x2ce05481b10162 0x268c3a880a901f5 0x83c28640fb8162 0x2a421680fb0356) (w 0x29a058c0b10ea2 0x4e405340fb826e 0x556143857c8277 0x6ae18585650c1d)) (q (w 0x2ea128cb311655 0xdc09a43238146 0xb74006435b88ea 0x67c008436185b2) (w 0x6442db40118f76 0xf4e341836c8323 0xf663c981991059 0xf6e2718ab50b09)))) (q (q (q (w 0xaac07780d30349 0x1372077c4290572 0xc5a155c4270a7e 0x15043f885b90de2) (w 0xd54275851d0716 0x2a4224834106a6 0x15ac1be82ab03ba 0xe8a15cc49b0896)) (q (w 0x4dc15c80f10152 0x26a215cc1dd093e 0x354224834113ca 0x4dc03582b90f52) (w 0x2a42b5849f06fa 0x16740d0406b83ba 0xae659087508343 0x1ca218bc8b50721))) (q (q (w 0x262c0d386530416 0x233c0c641a78ade 0x189c35a8093168e 0x41435188e10cae) (w 0x29ac3fe43eb8202 0xfac20884b5067e 0x280413f839f0786 0x1fac3d387f30b6a)) (q (w 0x1ac025848b0152 0xcfa206c24d162e 0x2c5c2ac839504a2 0xcec2424251849a) (w 0x94414783030a2a 0x10cc1f085190b3a 0x1b6436e88d30e4e 0x69c3fd88d9081a))))))) (q (q (q (q (q (q (w 0x1ac025824d0c22 0xf141f541a78982 0x1fec46c86071402 0x2a43f587a70fe6) (w 0x1304035804b0916 0x26da128c3871166 0x11e42a782cf09be 0x83c208829704a2)) (q (w 0xc0e1b8897500d6 0xf0c1ea89a3077d 0x137c27f85150ae6 0x27a21cacb170ab6) (w 0x236412885b5082a 0x1ac02580a90ff6 0xe1c45986c30982 0x944294854a84a3))) (q (q (w 0x25d41818395067e 0x83c1c383710d62 0x1fa403581a70fea 0x1fc403583d6834f) (w 0x2b5c26841a7834e 0x2c5c290833f052e 0xd1c3fa824d066a 0x1ac02581a70682)) (q (w 0x94637d834e834f 0x1c9c14783670d3a 0xdc4234839f096a 0x8243fd8b0f05ea) (w 0x2a43f587f309f2 0x17c40c187f10896 0xf0c234430384b6 0x60c3f8844b0152)))) (q (q (q (w 0x1fd4107803486cf 0x27321cac44b0096 0x16e41b3839504f6 0x11a41e58751154e) (w 0x60c3f8844b0152 0x7600e840e86cf 0xf0c00e83030ff9 0x60c3f880a908d2)) (q (w 0x2c3c128401d8896 0x1fec3f587f316da 0xcfc596846284a3 0xd9c12884bf0822) (w 0x1fcc27c825b003a 0x3d40ae87ef0fd6 0xbd41cf83710e4e 0x1fc422580a908d2))) (q (q (w 0x6b439a401d8306 0xd9c0d1c0f50346 0x112c0c187f108d2 0x7454143678152) (w 0x160c26f80310916 0x1fcc25f841d082a 0x3d41cb815d0fd6 0xbd43fe848b06ce)) (q (w 0x2a422581830fe2 0x11a41e383710e2e 0x60c3f880a90896 0x112c0d18468803b) (w 0xc60c187f10152 0x23c13f88ef11c9 0x23e3e880a90796 0x1ff4047855f15e1))))) (q (q (q (q (w 0x1ca413c8406811f 0x143c2b1860f061e 0x1d441b380f50152 0x743f7844b011e) (w 0x1fc41b387fd01ea 0xc0c541401d8306 0x1fbc1b384df162e 0x740c187f10e22)) (q (w 0x1fd2047c0a90896 0x17343fb83030bea 0xdc438b89750062 0x1bec047837512ca) (w 0xf1c19b86b716da 0x12d43f984690e22 0x1fc4054844b05ea 0xd9c1cb801d0306))) (q (q (w 0x156c1d940318fd6 0x1d4404080310716 0x11a43f783c30796 0x3d4054844b0e22) (w 0x741b381830fe2 0xc61e982ca803b 0x210a01dc03b0255 0x1454149408f89fa)) (q (w 0x23741ba40f58e4e 0x21c07886d682bb 0x9e60d481748347 0x9fe48e8a710929) (w 0xb5a181c19d0eed 0x1d7441e819f0116 0x1d4c5cf8756861f 0x3b6076817a866f)))) (q (q (q (w 0x215a0bdc1490b6d 0x20c4404875d09f6 0x246c4024367907a 0x79c16582870717) (w 0x18bc18789ff0152 0xc3e1b8862b070e 0x1ba1cac11f0029 0x1be28d838d046a)) (q (w 0x16da11ac0a905ad 0x4dc2db439781e2 0xefe29588ac873f 0x86414a8043067d) (w 0x11c42cd81f90f5e 0x10c01f83de87af 0xcfc28d83ee8087 0x4d410c80e903f2))) (q (q (w 0x156c23883d70086 0x144e587b10af2 0x9dc193830d130e 0x4d2021c1a905ba) (w 0x11c419f86790846 0x8d42a9836683f3 0xecc2a483c30436 0x1f42ad838f0a36)) (q (w 0xc3c0a9806e8433 0x27410c84eb022a 0x7e403e8947013e 0x10c291852d042e) (w 0xa44193830d077e 0x75c0ea82dd04ee 0x1be4c380150352 0x2c04238807d02f9)))))) (q (q (q (q (q (w 0x1160738005008a 0x39c02283390109 0x29bc13d8271001a 0xe5a022c9770352) (w 0x1ec0b98137013a 0x25dc022812106c2 0x4440d4801500de 0x1160788005022e)) (q (w 0x1eb430a80f702ad 0x1ea40e482cd0d7e 0x3c408781a9062a 0x2532037c121008a) (w 0x5ca042c08304aa 0x2744c38085073e 0xa423a830902be 0x3c400a806f022e))) (q (q (w 0xc6c09181210352 0x21608781d280df 0x251a04fc1891221 0x15a207bc1ad04f6) (w 0x2182088c9110ab6 0x159c088417384e2 0xb8456c41119222 0x16b41848083064e)) (q (w 0x156c19e8021048a 0x245da85088043 0x626394800f0d72 0x540c4830502b5) (w 0x15dc08e826704f6 0x15241d5838f074e 0xcf4558802115fe 0x15540bc40218ab6)))) (q (q (q (w 0x15241d781d9060a 0x156c19c897d074e 0x111c099820e823b 0x2c0228219170e) (w 0x54119809d000a 0x75410b821515e6 0x47412289110aea 0x25f41ea83a70a92)) (q (w 0xf8c2ad83390042 0x545da84e68043 0xdf41d3857704f6 0x2428985470682) (w 0x340e1800f158a 0x4762ad86ab0b5a 0x1bc1ee84a50805 0xe9c044823103a6))) (q (q (w 0xc9c12b80cf15b2 0x9c4184808302e6 0x156c010833d023a 0xc9c1ea80a08113) (w 0x28618281d90aee 0x2a342a482e50465 0xe9c1d7857102f2 0xc140ec855b0d56)) (q (w 0x15241d5815a823b 0x17c2ad823315fe 0x47418281d90ab6 0x22405081d9054a) (w 0x8da010c55b0042 0x17e184817900d2 0x6a411b800b01d9 0x20c2b3825700be))))) (q (q (q (q (w 0x29544158ac50612 0x1a6275833d15e6 0x10da044c2c10525 0x125c1bf83b50212) (w 0x1b0c26383c70b16 0x20aa050c3870d9e 0x3461048a9d01a2 0x114a076c15102ed)) (q (w 0x1f541958329062e 0x17cc49c85b88213 0x1c268411d8502 0x7dc23e4189849a) (w 0x1d120e4c335049a 0xcfc1e888c115a6 0x6240e4840b06a2 0x160028007066a))) (q (q (w 0x16002824d0419 0x2b1a003c24d09a1 0x29e430741898876 0x726126855911ce) (w 0xc844fb85df0909 0x141268189045e 0xce40c4c4d50392 0x72612688e702ca)) (q (w 0x9340e4833d02c9 0x7de126847c8393 0xcec0fb84cb01bd 0xeb40c440df849a) (w 0x62606f81c9067e 0x8ac1b78ad114a5 0x62406f8005049a 0x24c0a3818c800b)))) (q (q (q (w 0x6260ac857681bf 0x7263bc80f90745 0x28a0c5c9c10315 0x93408a41f780ee) (w 0x8264d5898083f3 0x66c42281af0ec9 0x296210bcb49033a 0xa9210cc33f06f2)) (q (w 0x156c473855b02e6 0xde422481dd049a 0x26c20b9c4a506aa 0xcbc10c855f00ce) (w 0x16ec1904067849a 0x8ae126800b0542 0xde410c82950889 0x1b41ee855b0433))) (q (q (w 0x27440b9822b038a 0x92a036c24d0432 0x834268843b0b8e 0x8640b9800b071e) (w 0x836033806d049a 0x7cc0fa81d51415 0xa8430281a50b62 0x5cc036820d038a)) (q (w 0x19c126821913a2 0x19402988a080cf 0x109433c406d8212 0x7161c0833b07ee) (w 0x8a20f9c5f30f65 0x228425341f58b3a 0x18bc1e3820d81be 0x4241c3846905ea)))))))) (q (q (q (q (q (q (q (w 0x187c1e38ae28433 0x1ac408183bd0782 0x8ae084838705ae 0x692117c10914a1) (w 0x19c1268335087e 0xb41aa8766834b 0x19400a402d82e6 0x5360cf814c82e7)) (q (w 0x8c62df83b908d1 0xbba056c0ad112d 0xffc19f423585ee 0x83211bc49f0806) (w 0xa106ca010212 0x42431240038212 0x92e0848626848b 0x238212ac1091425))) (q (q (w 0x42435142a58212 0xb96084861a8583 0x2ca2187c1090c3d 0x42435243178212) (w 0xc8608486568637 0x140a194c1090e85 0x4240f1432b8212 0xcbe08488a083c7)) (q (w 0x2df219ac1091265 0x424310433d8212 0x53e084814e86a3 0xf92063c109018d) (w 0x42409e43558212 0x1460848050827b 0x5a1b3c1090799 0x42426640178212)))) (q (q (q (w 0xd2e084834a86df 0x129a039c10900e5 0x424079437f8212 0x4e084801281e7) (w 0x135a084c18706d9 0x68418c418788da 0x2c02241a1869a 0x5e0cc8016808b)) (q (w 0x1c2a1c0c2eb04c1 0x9d413787cf08ea 0x1d9401b8081016a 0x64c4228113033e) (w 0xe5e1ea8950871f 0x64c10b81870f09 0xfc40680ce873f 0x64c1c780b51186))) (q (q (w 0x1d94040819d0f0a 0xe3e0898845033e 0xe3c051802301ed 0x21140cf87650226) (w 0x67c3b2827b073e 0x230a011c39f108a 0x3a4069833f06a6 0x9c1fd88c28147)) (q (w 0x28c020812d067e 0x64c0898447088a 0x93a020c02308e2 0x8c0c98041170a) (w 0x2112020c2170f0a 0x65c0cf87a107c6 0x1e1423880410eca 0xf9a011c023042e))))) (q (q (q (q (w 0x175418c83870b02 0xb5a020c2d501fa 0x14c17840a38462 0x8f415640fd85de) (w 0x2841cc419785fe 0x85e17286228143 0xe14062810305a6 0x2e7c298889b032e)) (q (w 0x15340a48a4f085e 0x15e42bb8bcf0a2a 0xf2c3a3827b002a 0x18c439882bd0786) (w 0xd1431786cf1166 0x1da43bd838706da 0x1ddc25580a90f06 0x15b427640c58f0a))) (q (q (w 0xc440be4197849a 0x2a9c09a423180fe 0xd1c273423d85c6 0x18bc459820c849f) (w 0x83625587cd109e 0x128a171c1370b15 0x1ac41e283bd0736 0xc3c0854311870e)) (q (w 0xa9422b82f48217 0x86422b82a486a7 0xe1c31780df065e 0xe3e07c8094870b) (w 0x17fa10bc223042d 0x15da1cdcad908ca 0x136c2ae82f311ce 0x1dc40a486190efe)))) (q (q (q (w 0x1ddc054826f002a 0xe9e18280c8873f 0xc9459783ab85b6 0x9d416f8326875b) (w 0x258c1cf83ac8767 0x13041d58942873f 0x1dc420087848757 0xecc1d6c2f7061a)) (q (w 0x1ddc0c983ab165e 0xe44a1839f12c6 0xe6a1d5c4c1033a 0x764184839b80fe) (w 0xe40c9839f0756 0x6744a184c112c6 0xe7e491896a83b3 0x1ddc13a83ad064d))) (q (q (w 0xeac1d38b2e8757 0x7641cf81930072 0x674260894312c6 0xe4c12e8b26874f) (w 0x1dc24483590466 0x2b64078854d0102 0x10bc3d1860f0c1a 0x54204839f0eee)) (q (w 0x18bc3818771061a 0xe40c983870722 0x7644a184c112c6 0x90a119c3a7033a) (w 0xb8a12ec2b3054e 0xac412e817707c2 0x162c09b8176854f 0xace1f082951732)))))) (q (q (q (q (q (w 0x286433c837b0485 0x85410585b10566 0x15c3bf82a7165e 0x112c26486b10d9e) (w 0xe7c0c980c5070e 0xe9c4b1894303b2 0x1ddc11987850956 0xc54260819d0072)) (q (w 0x12ac2494057874e 0x1dc43c28149050e 0x1852062c2f7061a 0x1da43bd81610206) (w 0x3220b0c1490f06 0x2a44a180c50982 0x1e1425581608193 0x5430c877f0ec2))) (q (q (w 0x2a44a180c50292 0x1e0c02b80c9059a 0x130401c877703b2 0x1de201ccbcf033a) (w 0x88c19a405780b6 0x18c41788167043a 0x25bc164405b86da 0xa840ee8156818b)) (q (w 0xac4402861504ba 0x31612680c48193 0x18541b682290d06 0xc14064832682c3) (w 0x210c1cf82d50bc2 0x1782064c05701f2 0xb6c18a86150736 0x201402b80f9059a)))) (q (q (q (w 0x25ac5ae40c98192 0x64c0648167864e 0x1ca064c0a90072 0xcc130824105d2) (w 0x137c04e853b15ee 0xb244b781e50a16 0x19bc34186310e06 0xe1c1b683910c5e)) (q (w 0x20ec40282250bae 0x5441f805701f2 0xb3410a820b05be 0x2904275403383f6) (w 0x75c2eb827d022a 0xc3432685d7050e 0x64c0198327100a 0xce06480390152))) (q (q (w 0xa1c34180c50229 0x175c1b682d504fa 0x1182039c0f91086 0x167415740c58a2a) (w 0x7664d882290a9a 0x20f44b780c50a01 0x25d40ec84df049a 0x21141a283710e62)) (q (w 0x69629381a4818b 0x75413e82870189 0xc64b78030818b 0x19c0d280450fcd) (w 0x31401883c9005a 0x15c07c801500e6 0xbdc0eb80a90072 0x20140c98327061a))))) (q (q (q (q (w 0xb601980c90072 0x18542d8896f0211 0xb3410a820b100a 0x3e40648033005a) (w 0x5401c80570152 0x2a32016c27b035e 0x82426b4033849a 0xb601688f70326)) (q (w 0x64c01688c112c5 0xe60c98187005b 0x15e087804503a1 0x3aa039c32f0b6d) (w 0x4cc074817102b2 0x2a2402b812b02d6 0x9d43fc803f05ba 0xcfa02bc193005a))) (q (q (w 0x2d405d8081113a 0x55c07481250242 0x8c400740bb864e 0x7dc0bc40c581c6) (w 0x2ec094802b1462 0xc9c16c80c502ae 0x1fc3e740c5861a 0x326193817905b2)) (q (w 0x3ae18283090f9d 0x28c4031810d0045 0x1fc06780ba8047 0x32416c87cf0046) (w 0x15c06280eb064e 0x2ea011c193005a 0x5e40ad80cf00c6 0xb643db806380fe)))) (q (q (q (w 0x18a064c9ad064e 0x59c16c85e10612 0xe401180c90956 0x8e02b8193005a) (w 0x74c0be81290055 0x1fb40d1402b80fe 0x5a4238812d01e2 0xaac34a80810156)) (q (w 0xb340158ac513f6 0x54c0a8832705b2 0x32c238898280c7 0x1864373806f15fe) (w 0x27ec2d682ab002a 0xb640548ac508ea 0x54c0a88137005a 0x2ac55081d28157))) (q (q (w 0x2a40a8815300c6 0x64c193802300ae 0xdac1914063805a 0x48423a833f088e) (w 0x1dc0748129024a 0x5e451b808100fe 0x64c016832700c6 0xa1c259857c80c7)) (q (w 0x1de1f0859911be 0xc5403b80fb093d 0xc2456289fb0556 0x18c17b830d060a) (w 0x15c01680a90046 0x237c2f781c48047 0x1ccc510406385c2 0x3ac56282ab00c6))))))) (q (q (q (q (q (q (w 0xbdc18683050612 0x18e0118057005a 0xc642be844b12e1 0x27ec143859f069a) (w 0x1834037851080ef 0x288415580770f9e 0xb3402b80a9158a 0x18c19382d905c2)) (q (w 0x57a03bc02d0326 0xae0e980370056 0x1fc015815302f1 0x18c193802d00ee) (w 0x38c076402b8326 0x64c01680630056 0x3c03f815a8057 0x1a04562400b8016))) (q (q (w 0x31405d81151462 0x3a4094844504be 0x2c35f82e102ae 0x2c037832705b2) (w 0x64c016832705b2 0x11a005c02b00ae 0x191c5d740478292 0x524078804709de)) (q (w 0x7d4146404793f6 0x1b24318873112c2 0x5245628b9f0da2 0x1ccc123406393f6) (w 0x11142398a611442 0x1784023806307c2 0x26b435380eb158a 0xc341828309101a)))) (q (q (q (w 0x8c015800b05ee 0x15c01c802d0152 0x6642f0400b84f6 0xa8412140238dc2) (w 0x172c269827d050e 0xae09c85f10602 0xfec01581ab1089 0x9bc19382e10152)) (q (w 0x664402802d0326 0x20b40ee867a8057 0xc0426982870b1a 0x4e401581ab0226) (w 0x8c0548199100a 0xb401c800b0ff2 0x153449380788057 0x13142e88123010a))) (q (q (w 0xd3414986030992 0x64c121859d1132 0x1c8c36c85f1059a 0x2c62023c3450e62) (w 0x11a02bc70f0fc2 0x40c10b40478d7e 0x6841958b5b0b56 0x90c225827d069a)) (q (w 0xfec08685cb088a 0x2a402b8047017e 0xc9c17082cd0472 0x17c4016819304de) (w 0x552023c36d0d06 0x9fc1ec4057891a 0x11c1f0805703ba 0x2a42f883870d9e))))) (q (q (q (q (w 0x1e7c3cb87870f2a 0x54137832705c2 0x1fe401181930f1e 0xac0058039005a) (w 0x15e262834c808f 0x8c02381ab0f41 0x2c01c802d0ff2 0x394353402b8056)) (q (w 0x11e066813507da 0x18e4ed894905e5 0x201203bc617107d 0x29c403b8619103a) (w 0x4d407284230cf6 0x1c140318471019a 0xfc16e80150626 0x2a40c9802304ea))) (q (q (w 0xac01c800b005a 0x1e6009801480c7 0x20743c38797050e 0x2012042c0a90332) (w 0x214055c7950276 0x247a03bc0a900ee 0xe1c0c086b10296 0xf0c055881d014e)) (q (w 0x2a417b80770aee 0xe4089825304de 0xac031830b0016 0x1104283867880c7) (w 0x56423382950996 0x94c2ba8b370aee 0xb413d80630056 0x1c142388046810b)))) (q (q (q (w 0x8c189803f05ba 0xac031827b010a 0xe4005802d0326 0x15340ae82ac8047) (w 0xa5448e81590aee 0x1da015c24303ba 0x15dc2bc83a515a6 0x44c46f802b02b2)) (q (w 0xbdc15b82b50552 0xc1c01c800b03ae 0xb416c827b064e 0x10aa023c0230326) (w 0x1e7a031c91d07ee 0x18c39988430332 0x237c015804708ce 0xadc15a82a90226))) (q (q (w 0x9ec19382f7060e 0xb6401c800b0326 0x1ca005c02d0046 0x77c0f28623067a) (w 0x9841318223043a 0x22c011c36d0cde 0x1ee441d88050eb2 0x5413382990152)) (q (w 0x64c16c8305064e 0xb401c800b11ae 0x1d2c01187528057 0xa64054819f0eb6) (w 0x99c00a802b175a 0x2c46b8305064e 0x64c01682d90072 0x11d401d80088057)))))) (q (q (q (q (q (w 0x114008403b821e 0x2c46b802d021a 0x84419340478072 0x110a031c2dd0256) (w 0x3c0418a9115da 0x11c00880dd00c6 0x5dc0be805d0d8e 0x2c46b802d0326)) (q (w 0x15ea007c02b0072 0xe2a02ec3af0762 0x37406d8243014e 0x298402e8175026e) (w 0x844097847308e2 0xbdc054880d05ba 0xec1af8047061a 0x2c46b800f0612))) (q (q (w 0x64c016802b0072 0x22c08185b680bb 0x18e402875900b6 0x1d943ab80a701c1) (w 0x13cc031819f0ea6 0x4dc1a283750e46 0x11c4198807d02ea 0x7ec097844b08e6)) (q (w 0x174008897706c2 0xc3417b80150152 0x3c184803b008e 0xac01c800b11ae) (w 0x4aa02ec193005a 0xec023805d062a 0xb40c9800f0612 0xac01c800b11ae)))) (q (q (q (w 0x54c0a88010801f 0x184250405d91ae 0xc2401d805d04f2 0x2c46b802d0326) (w 0x186007802b0072 0xf4013892b067d 0xec0418471025a 0x5dc0be805d021e)) (q (w 0xb40c9800f00c2 0xac01c800b11ae 0x84c088833e801f 0xc9c16e8129094a) (w 0x112c1444027821e 0x2439b8ae50e4e 0xbdc1848315058e 0x3a40158193004e))) (q (q (w 0x2c46b802d001e 0xee2f885cd0072 0xb1c02180f50e6d 0x95a01ec2f712ee) (w 0xcfc010856700be 0x4a41b0807b113a 0x11c008803d064e 0xa4407485c90076)) (q (w 0xb400780e30326 0xac01c800b11ae 0x1a4c0cf85e08077 0x4201ec27704e2) (w 0x25fa004c009001a 0x1c8c0bf829302c2 0x20ec054834500c6 0xb7419382f7100a))))) (q (q (q (q (w 0xa4400a800903f6 0x172c0718193007a 0x235c016800f01d2 0xac2e680390016) (w 0xcbc25882a4801b 0xa4c2db882d06d2 0x1c8c20c813702a6 0x1ec1a2834d02f2)) (q (w 0xc2401380110092 0x20ec3ac808b001a 0x64c01d80570f72 0x5400780e301d2) (w 0x2c46b802b007a 0x2a42e6802d0072 0x28ec031400d8be2 0x8c318826b0daa))) (q (q (w 0x22c40287b906da 0x182a008c0150eb2 0x4412181dd033e 0x38c14880a90bf2) (w 0x2c46b802d001e 0x13dc2f8802b0072 0xaf42258020804f 0x15dc19f83c300d2)) (q (w 0x159c483403b966e 0x4a4562809f088e 0xbdc19382dd00de 0x45401d854d055a) (w 0x3a41a286d90e62 0x38c0c9803d0522 0x2c46b802d001e 0x17c42e6802b0072)))) (q (q (q (w 0x17dc19e805a8077 0x20fc49e8abd03ca 0x173427c8a6703f2 0xdb4337859f0be2) (w 0x16ac31183910e06 0xcba021c7b909ee 0x25bc2a982c90446 0x9a43118043107a)) (q (w 0xdb4011868304d6 0x1ee43ac88050116 0x167c2d580270076 0xa4400a800d09ee) (w 0x17c42e580a901c6 0x235c016800f01d2 0xac2e680390016 0x167c013803a801b))) (q (q (w 0xb400780e90b96 0x17c400682d10b9a 0xe400588d70056 0x1bcc14740278152) (w 0xb1c15784c50a9a 0xd143918731004e 0x34166832705ee 0xe4005802b007a)) (q (w 0x96416540278326 0x8c195868302fe 0x20ec3dc836d00c6 0xa1c3ac808b100a) (w 0x9c41d88050022 0xb4c168832705ee 0x17c42e5800d059a 0x540c9800f01d2))))))))) (q (q (q (q (q (q (q (q (w 0x2c46b802b007a 0x2a42e6802d0072 0xc9c16e8008801b 0x235c0c9830d0356) (w 0x67c3b24011807a 0xc240044023908a 0xcc417083bf064e 0xf40088023001a)) (q (w 0x3c071802b0326 0xe400588d7005a 0x2e30583368013 0x3641f80ad1009) (w 0x38c0b780d502e9 0x460148116801f 0x3c00880250255 0xfc00480b5017a))) (q (q (w 0xc1459982dd04ea 0x20ca007c1930612 0x8e24f82430402 0x2e41b9833f083e) (w 0x2402586a70022 0xc241828b3304ea 0x8a008c0f10896 0x298400880d701b2)) (q (w 0x4ac11e844b01e2 0x5c40b68081026a 0x2ccc16e803f001e 0x64c18683050612) (w 0x5da007c0090096 0xe1c078862f15f6 0xc9c05780150256 0x1fc59982d901ce)))) (q (q (q (w 0x4600787f90326 0x64c4b586e31665 0x8e008800f0ff2 0x3c008819302f9) (w 0xb64599826f0d12 0x3c3fc81930046 0x6743bf400f8022 0x67c3af400f801e)) (q (w 0x194a007c617001e 0x8e239801185c2 0x4f42098b9f1015 0x133c1b283a10d9e) (w 0x21243888721070e 0x20cc0f98119001e 0x217401184eb0556 0x11cc2e6842d09d2))) (q (q (w 0x9617088df0b3a 0x9e1d189710b15 0x277c37380450f35 0xa601780f1021a) (w 0xa1c2be83e1088a 0x941c3862f1016 0x11cc17088df0b3a 0x1b9a012c7f7001e)) (q (w 0x1114017810d008a 0x15f459f885c8057 0x24ec01583e1127e 0x1fdc405828706ea) (w 0x19945ad822c8057 0xbf419782450c46 0x16bc0538227009e 0x117409c810301fe))))) (q (q (q (q (w 0x1e6a016c287126a 0x1f04405802d0056 0x221c3fb800f1092 0x216c1b686310d06) (w 0x4dc093402b804a 0x1d7c032879b04f6 0xf0c1e58015005a 0x11a444386830c62)) (q (w 0x21243e0880b06da 0x9442d87f7001e 0xae01584710896 0x3c17a82ab0f65) (w 0xbe275802b005b 0x1fe4256830d0f35 0x2ccc15588291066 0xe1c17a862f00ea))) (q (q (w 0x3c01781ab002a 0x2ea017c4eb0056 0x17643cd8087061a 0x6cc13d82a1002e) (w 0xaac41485571066 0x3c42487c11016 0xe1c317802b002a 0x5e017844b09d6)) (q (w 0x20cc3d98149004d 0x112c00b880b0556 0x13ac015800f005e 0x14d422c8384802f) (w 0x2cca017c3450db2 0x123a01cc1ab00ea 0x4dc2c883a30a0e 0x1ecc0ee84dd0ad6)))) (q (q (q (w 0xf0c5668039005a 0xac007846905ea 0xa43004017802e 0x116c017883303ba) (w 0xe1c31780170896 0x1fdc00788490f82 0x202c015802510b6 0x9604a8014802f)) (q (w 0x5c4128029820e 0xc8200bc00f0fee 0xcec2bf402b8132 0xe3a016c5b90bce) (w 0x5c3bf87f7001e 0x50c1d14017802a 0x14c02a85b2805f 0x40421883168073))) (q (q (w 0xf600b883e8077 0x24c0c68055049d 0x2bf41e389e9065a 0x41444388cd116a) (w 0xdc41c882f508d2 0xd61a3803506da 0x20b201fc7110f09 0x5142db404390de)) (q (w 0x7bc32e830f0126 0xa1c58c82cb05a6 0x21b2022c36d0d06 0x6ec1324047820e) (w 0x29c457b4049837a 0x15608381a6809f 0x14202bc2a3055d 0x1baa02dc6b10076)))))) (q (q (q (q (q (w 0x25202ec4e50496 0x51c48c405f820e 0x128c1db849680c3 0x1fa4500838480c7) (w 0x22cc22c8807101e 0x8343fe4069870e 0xe8c031808f0956 0x18e1c3862f031a)) (q (w 0x2012037c44b03d9 0x6bc025407380d2 0x41c033804a80eb 0x36408b406781e2) (w 0x1de09a812f006e 0x1ee14581e30ced 0xddc58980750665 0x6fa03ac1b50ee2))) (q (q (w 0x12e415d407d8a9a 0x1ac40374081878a 0xdb41c38469110e 0xa5c2f2800680df) (w 0xf2c037400785f2 0xb0422b836e80df 0x63a040c0811402 0x137402540838206)) (q (w 0xb5c01583a2810b 0x40c07f824a8057 0xbb4165402b8056 0x4fc0a98ae8810f) (w 0x22e26c84d71156 0x18a047c0930319 0x18e1c386cf0292 0x24e11085510a75)))) (q (q (q (w 0x27e11082410a75 0x2e6a055c3771631 0x4dc2cf82af05d2 0x266c5df8476815b) (w 0x2160838084815f 0x12ac388844b004d 0x7744bc851c804f 0x93c2488438816b)) (q (w 0x15740e140b9868e 0x204c1bc81651466 0x147c00d824d0b62 0x20e04c80828037) (w 0x2660a281410651 0x204438883f31371 0x10da05dc42d023a 0x12c1a3810700a2))) (q (q (w 0xc12586b70176 0x126422c80df0106 0xe0c36c862f0d86 0x1fa44058345070e) (w 0xe40387ab1012 0x15fa05dc3fd0be5 0x2f619c833b08de 0xcfa05fc1530c9d)) (q (w 0x2c5c3c885b91146 0x20043b040c985e6 0xd602880348197 0x2762066c37d08a5) (w 0x11b431f80ab0586 0x236a055c3710c56 0x33e26b83e3036e 0x200c13980750ea5))))) (q (q (q (q (w 0x2ac31f8377101e 0x1b0c31780cf08da 0x6dc26b4075870e 0x1d4413804a8157) (w 0x135a03ac3870c5e 0x60c3f480d5934a 0x1d61c3862f00ea 0x11b431f879d0029)) (q (w 0x35e1c3862f019e 0x35c014c0290095 0x1fdc000801481af 0x1406b87ef0fd2) (w 0x1d627c80750003 0x92055c0ab0049 0x366055846d06ee 0xc3c32e809503dd))) (q (q (w 0x11c0dd801903fe 0xe8c315804d0282 0xa1c18c837105ae 0x2b7402040db820e) (w 0x2343a981b50ee2 0x36c407810705ae 0x10627c80d90096 0x1fa41c3862f01a9)) (q (w 0x106020808d8306 0x77424f813700c9 0x1d402080d9802a 0x10402f804a8083) (w 0x4e40324041802a 0x1043f480b30f1a 0x3044d14041802a 0x35c3f480b70a2e)))) (q (q (q (w 0x627c80010082 0xb60ee831f0059 0x167410d807d055d 0x93402a845f0316) (w 0x22f409c89210602 0x27422e864711ba 0x2c41ae87e90f1a 0x54016804b00be)) (q (w 0x2aa000c0010082 0x234014804108d6 0x170c1f440018002 0xb614085db079e) (w 0x1cbc4fd826f0775 0xd5c40b40418b2e 0x5343a980410896 0xb440888030956))) (q (q (w 0x1d4a02fc001100a 0x1dc42e284730082 0x17c03380f9007a 0x440288031022) (w 0x141c0774041805a 0x2b3c09888df12d6 0x1edc037800b05c2 0xf84319882d126e)) (q (w 0x1cbc22284a5088e 0x2a4c1c386cf0b2e 0xfc3bc400b81e2 0xfe2258473126e) (w 0x19c07c803d0016 0x40168041004a 0x2edc00a400b8052 0xac190808e8053))))))) (q (q (q (q (q (q (w 0x1ed441788390102 0xd1436c8063106e 0x312015c3870c5e 0x99c18681ad0ff2) (w 0x225c51789370eae 0xac00a809d05ce 0x19c014801700de 0x19bc1c3862f0206)) (q (w 0x94005800106da 0x1eac0398802802f 0x2c0008025002e 0x20b427080a2802f) (w 0x28c40240298a6a 0x12c083802903e2 0x2e000800b002e 0x2c00bc6e902e5))) (q (q (w 0x1e140a480268017 0x17ac17089370ef2 0x11141f085870b3a 0x3c41b88717007e) (w 0xe1c3178ba0804f 0x3e40e380268053 0x94083804b050e 0x1692013c00b0002)) (q (w 0x1114252813101a6 0x112c54982e10e5e 0x3e410c804b0ee2 0x200c01280f1020e) (w 0x9c40387ab100a 0x112013c00b0002 0x253c0a087b50032 0xe8c29a8b070596)))) (q (q (q (w 0x18ac1c3862f05ae 0xd3a00cc28706e2 0x1bf416084570b42 0x27403283110642) (w 0x20bc4168a01002a 0x40c01488370f6a 0x1b6400084f90032 0x9c00583450e46)) (q (w 0xb941bf83528017 0x20c06f8073005e 0x20144018a0108b2 0x2c40387ab101e) (w 0xe1c36c862f004e 0xae2005c001068a 0x661e183cb0a3e 0x20fa005c00b002d))) (q (q (w 0x11142388a4700f2 0x20ec3dc893f07c2 0xf842ee4027850e 0x4dc3ca849f061a) (w 0x5404e806508ba 0x41c0258027108a 0x9e402828701e2 0xe8c58381410089)) (q (w 0x18bc38b8083004e 0xa1c1c383710bae 0x13e442188050f72 0x9b2013c00b0002) (w 0x24f444b81df047e 0x19c4115838902c6 0xc8419e81450d52 0x27402480650622))))) (q (q (q (q (w 0x1bc3378029802a 0x122c27c828706da 0xae08180ff020e 0x2c8413285150111) (w 0xd5412583c300a6 0x1eac40380810b3e 0x290c229402d9402 0x103c238402f8682)) (q (w 0xb4408802f088e 0x5404e8065026e 0x1c8c358866f0ea6 0xe1c1b6806f0db2) (w 0x3c408180ff068a 0x12c0158771101e 0x3e40058027020e 0x111c1fb8906804f))) (q (q (w 0x9c012402b888a 0x9c06c800a804f 0x9e01281070096 0x11cc46f89c90889) (w 0x20143bc828705c2 0x13e41438028805b 0x20c1b6866f0916 0x12c03783870c5e)) (q (w 0xa401187708053 0x3fc07c804b005a 0x2c00080f1020e 0x9401383710e2e) (w 0x179c4e380d08047 0x12c0ee80bb017a 0x9c0058067020e 0x5404e82d70046)))) (q (q (q (w 0x5456480648047 0x111420287a9071a 0x3c400e84a50056 0x17f42118076804f) (w 0x2c340d983f91386 0x1ff43a8840f0a4a 0x16d412883c30796 0x12c46c820f0c0e)) (q (w 0x7400584f9004e 0xd1436c8a010e46 0x8c3fd80010fe2 0x2b240c64027804a) (w 0x27421e86b3110e 0x10143d4838d002a 0xac22384450682 0xb02014c019094a))) (q (q (w 0x113c218803b15fa 0x128c23486b1089a 0x3c4014804b070e 0x743d387f30016) (w 0x43f880270032 0xea200ec0250046 0x1942de854d0642 0x259439d80710aee)) (q (w 0x1fdc30383750786 0x1fc427c81a7020a 0x12c3d387e90002 0x8c00e806b0ff6) (w 0x1fc446c80a30016 0x74035804b0002 0x16a013c00b0046 0xe1c23480950622)))))) (q (q (q (q (q (w 0x9c00c8015013a 0x1e9c00e806b0096 0x2c01187f10fe6 0xb3c52f40018002) (w 0x16cc1258a628017 0xdd44b2822511e2 0x148448780328033 0x8e32f8378803b)) (q (w 0x3644b800f0019 0x99c12c8235064d 0x91437583da804f 0xbbc0a08321043a) (w 0xa1c053828501fa 0xdb431883710e2e 0xe02014c1e50376 0x9c01481910302))) (q (q (w 0xb340238015004f 0xc64315866f0c62 0x41c0c9837106da 0x2a414380090096) (w 0x26b453983028053 0x64c0a480430f6e 0x13e401480008057 0x7c454a89dc8053)) (q (w 0xafc361825b1122 0x1d4c57b813704f6 0xe1c3178107033e 0x5405480090096) (w 0xb60008029100a 0x108c377807f06b5 0x127c19f87ad083e 0xb428d8403046e)))) (q (q (q (w 0x41c0c98af7026e 0x9ec15f8bcf002a 0xe1c317819f0ea6 0x12c0148805103a) (w 0xb600080a90012 0x46225801103e1 0x41c01682011005 0x2f3c008804b0152)) (q (w 0x40048029100a 0x19bc0c98026805b 0xc64166836d0c62 0x18ac0238287020e) (w 0x2a4004804b06e2 0x1d4c04d878e804f 0x7ac3b8819b032a 0x4014802d005f))) (q (q (w 0x3e007883e8053 0x24f40f28a430031 0x4dc0c081450282 0x13e457b836d0cde) (w 0x3c00a8029020e 0x2402583870c5e 0x27a00cc0010152 0x19c4375826d03b6)) (q (w 0x7f40f2833d0642 0x46c006893d033e 0x3c08381810086 0xdd44b2836d0cde) (w 0x6457b80090096 0x41c27c83870c5e 0x4004804b0152 0x72006c0150052))))) (q (q (q (q (w 0x2c5c19f400f849a 0x592003c24d000e 0x29c401580210aba 0x148c0cb8af70326) (w 0x18bc00d84850046 0x9340078007070e 0x2a40838015001a 0xa400080090096)) (q (w 0x3dc01b87ac801b 0x164210833f017e 0x2bda00cc27b057e 0x12a41a1834900c2) (w 0x1b6431786c313ba 0x200c1a28387063a 0x2a408380110032 0x201c01480090096))) (q (q (w 0x1d4c5e7881d0f56 0x340008805033e 0x10441174019802a 0xc740a38143078a) (w 0xe5c0508399067e 0x1c401801b101e 0x9ec06582bf1022 0x12c00c824d0022)) (q (w 0x201c01480a90012 0x2f3c0cf87530f56 0x360068001100a 0x252c4c78059067d) (w 0x462e98ba503d6 0x18bc0838987009d 0x2a40258015070e 0x24014800d0022)))) (q (q (q (w 0x2c1200cc0010326 0x41c04d809d02f6 0x6402780090096 0x541c3862f0022) (w 0x12c05481070326 0x3401480010012 0x1400780068023 0xbc00680290022)) (q (w 0x11a000c001001a 0x12c054802703ce 0x2bac25040058012 0x105c1f8400795e2) (w 0x172006c5890b0a 0x15404a400f8382 0x46374806b0096 0x154a002c3d30009))) (q (q (w 0x47a00cc1e7010e 0x60400c401b820e 0x66004804b020e 0x244c009800710ad) (w 0x6ec49681e7108e 0xa1c09b81490bf6 0xdc431582250c32 0xdd44b2836d0cde)) (q (w 0x154c41840138002 0x7609b8185010a 0x8940098149012a 0x8600a80650002) (w 0x8e00a809d1279 0xdbc01a80f30215 0x1e3400387fd012a 0x5140a086e90642)))))))) (q (q (q (q (q (w 0x1e9c3f981370272 0x72c1ce83450db2 0xdd44b282250fea 0x8c0f480650002) (w 0x2a0c1b685b30cde 0x843fa8015044a 0x14423440238002 0xb1c25a84b906ce)) (q (w 0xcf417d8163053e 0x95413481050132 0x268c2ca82d7127a 0x1fcc3fa80150ea2) (w 0xd1439881450f4e 0xdb433783870c5e 0xbfc1458162804f 0x19c433b826d039a))) (q (q (w 0x24f419e824503c2 0x1fd40c281050b2a 0x12c0a081450f4e 0x1ff41b6866f00d6) (w 0x41ba8965000e 0x89409b81390f1a 0x9c0528b070dd2 0x18bc4b280070ffa)) (q (w 0x1ac025838706ea 0x4dc09c86e90f1a 0x8400a82250002 0x1ec0c640278046) (w 0xe8c31780c3053a 0x9c1c385cf0bc6 0x5401087a70046 0x105417a4021807a)))) (q (q (q (w 0xa8c2be83f10826 0x255410e8203039e 0x138c0f385530a12 0x1bac35d800d09e2) (w 0x6140248321048a 0x5140a482870206 0xdc438b862b0282 0x94083836d0cde)) (q (w 0x5403280150a66 0xb4420d400d8042 0x25d41628207039e 0x87437b83710c56) (w 0xcbc122800f05da 0x1ed4418882f003a 0x5240a28085125a 0x5cc08180ff026e))) (q (q (w 0x9400a85330002 0x150a006c021001a 0xc842a6801f019a 0xd2007c081015a) (w 0x1fec064804b04aa 0x27404a8311001e 0x1fcc09b81450dd2 0xd1439886d90f4e)) (q (w 0x18bc17980cb0ffa 0xdc438b83870d62 0x5403280150fea 0x3c0088014801f) (w 0x5cc0108001001a 0xf40098014801b 0x153402b400f8fe2 0x255410185450c46))))) (q (q (w 0x142410d82eb043a 0xcbc19587310c56 0x21141a28371013a 0x54065803112de) (w 0x20f43dc883b028a 0x1fc4143800105e6 0x59a008c00d001e 0xb340d4827b0ff2)) (q (w 0x2da44aa87950eb2 0x18bc31582f70602 0xe1c1b884d30392 0x54065896f108a) (w 0xbcc143800f0022 0x3e000800d0fe2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,231),(1,616564870210582570302819483680),(2,63225878405153),(3,109417121713999877736587306),(4,1761313),(5,1121513417552896114),(6,123151812354080),(7,123153020313632),(10,46),(11,14630174752),(12,93695551315155562946371611),(13,47832447180826),(18,262166),(28,58830448975883),(30,15705309290),(33,123159932829723),(37,1753174),(42,1058466316606431255),(44,128657559036018),(50,3154378778),(52,74956979894316762694680599),(54,117570065311063619559227415),(66,986372988440338455),(69,70730462468694952895553651),(73,13356005718149585920045),(74,3154378774),(77,15100780689),(84,442401),(87,9335110967617800847474),(89,15100780598),(90,71032878418063697518968946),(92,103366958016205375263653902),(99,34456525915544701768908806),(101,16980467938),(103,10552551039939285278752),(106,1288153202982084662),(138,9298276030114096889970),(141,247723820377620494),(167,222846737750257574251306500102),(185,262170),(193,123709621690422),(195,123709487841433),(196,129756600598673),(219,123705863102487),(236,940905462587521425004127207484),(237,194621209362531),(245,1843353),(268,247617327665905478158510194711),(290,1823976541990764550),(292,136903426154641),(293,1841990940500246534),(321,13208891130522139811887),(341,124259512541298),(343,1711436585663037500),(363,2147663886),(377,15436898419),(397,1824007879146037254),(398,48384350666807),(400,1842004685469474822),(402,16711491699),(414,1751932692922064902),(418,413),(421,284758551601791844287768707086),(423,113652309244507546731610184),(424,15052993577442286829597),(438,432),(440,420),(442,416),(443,123705259122711),(451,428),(458,213014),(465,2147696662),(489,311),(506,12470525977662262501394),(560,9298280537012527562924),(573,8634112117636982063142),(577,1035951069798907937),(629,15705358563),(634,15100805265),(644,463901001410535438),(681,463901001343385614),(711,981863887563653142),(731,1745010702),(748,50031738748942),(756,6510313489),(777,108207494967626950399967279),(789,3449143),(791,3514655),(802,10469425179),(806,1135044010999939241),(823,3547439),(833,3547447),(856,3514703),(865,3514711),(869,15101231264),(1038,85768417001505),(1081,126458467762203),(1111,103914385932346),(1120,15101255840),(1161,126454307012635),(1182,11142315338119445266446),(1202,3416427),(1205,101166680875153),(1210,3449191),(1219,15100780697),(1233,9664118799),(1240,129758144512172),(1265,85772108693537),(1269,130307900211400),(1277,98967590600762),(1281,1135035764528513196),(1332,1504261105521393678),(1336,14631010331),(1386,1053968764360220730),(1403,157233317101590),(1410,981868291314892833),(1413,157233317150746),(1445,14905446625006609326090),(1480,123709756252314),(1510,9664151567)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2209581 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x4dc02180850049 0x5cc007800d0fe2 0x340028014801b 0x9b40ed8092800b) (w 0xc8442b86710dd6 0x77c0f28007067a 0x98449e891310e6 0x4dc0c080190236)) (q (w 0x894054804b020e 0xdb433783710c56 0x4004837512ca 0x541c3862f15ee) (w 0x240258107007a 0x14006819f0152 0x62429489ea800f 0xb84005824908c2))) (q (q (w 0xfd41a7400b84f6 0xcf419086f70d76 0x5040a483490686 0x2154228831d086a) (w 0x1d7413d80af0016 0x18ac00c848310e6 0xdc408d87230d86 0x12c0838345070e)) (q (w 0x540cf80a90012 0x4dc00280070002 0x12a002c00d0302 0x1e05480090036) (w 0x160068015000a 0x2a400a83d30031 0x40068005107a 0x1e0038014800b)))) (q (q (q (w 0x31a002c00d000a 0x25c048800b8536 0xe8c16b82cb0592 0x1eac0018068801b) (w 0x41c02582ab1006 0x440284eb0fd2 0x20240f3800d000a 0x141b8862b0fd2)) (q (w 0x2c16440038002 0xe00180148017 0x8641a584c314d1 0x20143d58807013a) (w 0x1fa41c386b11016 0x1400080031012 0x9b41a885e8801b 0x8140a7824b0ce2))) (q (q (w 0x142401c821f00da 0x3404e80650aa6 0x79c309847b06c6 0x201440487ab100e) (w 0x2b541b889751016 0x3fc08180010006 0x9400a80050fd2 0x145430981148007)) (q (w 0xc344fd8a030c9a 0xb344b58327060a 0x79c16582c904fa 0x41c3a9801504f6) (w 0x24025819f103a 0x18ac4ba80030326 0x440484eb06e2 0xe00288050fd2))))) (q (q (q (q (w 0x79c04b800b0595 0xc6c5a5400b809a 0x142440180530476 0x4dc0c280850aa6) (w 0x1eac081801502e6 0x143f480011012 0x52006c0030a66 0xe8c16b862b0016)) (q (w 0x1fa4000880906e2 0x762005c00d000a 0xc9c17b88af0506 0xb2413e82cd12d6) (w 0x1cc431589750596 0x540f3834506e2 0x2074083875304f6 0x64c004804b033e))) (q (q (w 0x1fa400088090016 0x2e0018005100a 0x14c11d82451695 0x40c0c285530a12) (w 0x1eac585800d81fe 0x18bc00185331012 0x143f48001070e 0x192007c025002a)) (q (w 0x203a006c015001a 0xabc4fd859f064a 0x26c417b83050a9a 0xb24166896b064e) (w 0xd141b887310c56 0x32c13d81e71022 0x20740838753002a 0x64c004804b033e)))) (q (q (q (w 0xc00582f3001e 0x20143f480011012 0x14cc0064003800a 0x1fa400088090f56) (w 0x61c0254005804a 0xc0838377036e 0x2c0c180d48017 0xe1c31780050006)) (q (w 0x15405a804a800b 0x11b4067400d81e2 0xddc1c3804b0c5e 0x3400b8003020e) (w 0x940008003000a 0x16dc09b8b90800b 0x5427a809d13c6 0x41c0c9800303d6))) (q (q (w 0x1405480090096 0x2e400c8802801b 0x16dc361868310e6 0x5404e838706da) (w 0x12c0838001001a 0x1600280a90012 0x2e00a800b0129 0x2304365808b00b1)) (q (w 0x1600280030362 0x2741bb86450319 0x18bc0f58015012a 0x360028003070e) (w 0x340c984f513c5 0x1600181eb000a 0x3600181b70745 0x3e16b858f1799)))))) (q (q (w 0x12c0c080b910e5 0x3c58283950012 0xddc04d83870d86 0xc00080b3130e) (w 0x13d40014001800a 0x1fbc4d185d88013 0x24005800f8fd2 0x45388007000a)) (w 0x340074007800a 0x29c400381930372 0x180050002 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h39 h55 h59 h61 h95 h96 h97 h110 h114 h120
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2209581 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4054 u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z974 18),Z2100,(R Z3200 u61 61)⟩,⟨Z288,Z1239,Z2269,Z3578⟩,⟨(R u15 Z525 15),Z1510,(R (R Z2616 u55 55) u59 59),Z3805⟩,⟨(R u15 Z726 15),(R u39 Z1855 39),Z2922,Z3937⟩⟩,⟨⟨⟨Z113,Z4116,Z113,Z113⟩,Z1032,(R u98 Z2151 98),Z3321⟩,⟨(R (R (R Z351 u79 79) u87 87) u103 103),(R u18 Z1299 18),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3639⟩,⟨Z594,(R u96 Z1643 96),(R u120 Z2679 120),Z3854⟩,⟨Z788,(R u34 Z1917 34),Z2968,Z3960⟩⟩,⟨⟨⟨Z185,Z4138,Z185,Z185⟩,(R u18 Z1089 18),(R (R Z2217 u111 111) u123 123),Z3452⟩,⟨(R u1 Z417 1),Z1349,Z2435,Z3721⟩,⟨(R u15 Z630 15),Z1746,Z2732,Z3884⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3010,Z4007⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4166,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1153 u31 31) u55 55),Z2247,Z3517⟩,⟨Z459,(R u96 Z1439 96),Z2499,Z3763⟩,⟨Z694,(R u34 Z1801 34),Z2788,Z3915⟩,⟨Z924,Z2064,Z3112,(R Z4029 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4059 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z997 82),Z2109,(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨Z303,Z1251,Z2275,Z3593⟩,⟨Z532,(R u96 Z1540 96),(R (R Z2641 u119 119) u123 123),Z3813⟩,⟨(R (R u15 Z746 15) u47 47),Z1877,(R (R Z2938 u59 59) u61 61),Z3942⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4122,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1043,(R u98 Z2163 98),Z3328⟩,⟨Z377,(R u82 Z1319 82),Z2331,Z3670⟩,⟨Z607,(R u34 (R u1 Z1663 1) 34),(R u120 Z2690 120),Z3861⟩,⟨(R u96 Z815 96),(R u98 Z1937 98),Z2977,(R Z3984 u91 91)⟩⟩,⟨⟨⟨Z194,Z4143,Z194,Z194⟩,(R u82 Z1108 82),(R (R Z2222 u111 111) u123 123),Z3463⟩,⟨(R u1 Z424 1),(R (R Z1366 u31 31) u59 59),Z2453,Z3733⟩,⟨(R u15 Z634 15),(R u39 Z1764 39),(R (R Z2750 u119 119) u125 125),Z3896⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z2018 39),(R Z3016 u114 114),Z4013⟩⟩,⟨⟨(R u65 Z237 65),Z1185,Z2254,Z3539⟩,⟨Z498,Z1453,Z2525,Z3773⟩,⟨Z702,(R u34 Z1813 34),(R Z2804 u114 114),Z3920⟩,⟨Z936,Z2076,(R (R Z3119 u123 123) u128 128),(R (R Z4034 u91 91) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4064 u93 93),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1008 82),Z2117,(R (R Z3229 u110 110) u128 128)⟩,⟨(R u15 Z314 15),(R (R Z1282 u91 91) u93 93),Z2294,Z3602⟩,⟨(R (R Z559 u79 79) u91 91),Z1546,(R (R Z2645 u119 119) u123 123),Z3830⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1898,Z2958,Z3950⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4127,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1059,Z2179,Z3339⟩,⟨Z395,(R u82 Z1328 82),Z2337,Z3686⟩,⟨Z615,(R u34 Z1719 34),(R Z2697 u114 114),Z3873⟩,⟨(R u96 Z819 96),(R u98 Z1950 98),Z2994,Z3995⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4153,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1119 82),Z2229,Z3488⟩,⟨(R u65 Z440 65),Z1398,(R Z2460 u47 47),Z3741⟩,⟨Z651,Z1780,Z2762,(R Z3901 u91 91)⟩,⟨(R u82 Z901 82),(R u120 Z2051 120),Z3085,(R (R Z4017 u87 87) u91 91)⟩⟩,⟨⟨Z247,(R u120 (R u96 Z1223 96) 120),Z2258,Z3545⟩,⟨Z512,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3789⟩,⟨Z714,(R u98 Z1829 98),(R u120 Z2904 120),(R Z3924 u93 93)⟩,⟨Z941,Z2086,Z3177,(R Z4041 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4099,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1021,(R u34 Z2128 34),(R u63 Z3270 63)⟩,⟨(R u39 (R u15 Z318 15) 39),Z1288,(R (R Z2302 u47 47) u61 61),Z3632⟩,⟨Z565,(R u96 (R u95 Z1635 95) 96),Z2656,Z3840⟩,⟨(R u15 Z781 15),(R u34 Z1906 34),(R Z2963 u125 125),Z3955⟩⟩,⟨⟨⟨Z174,Z4132,Z174,Z174⟩,Z1076,(R (R Z2196 u47 47) u59 59),Z3395⟩,⟨Z402,(R u82 Z1334 82),Z2343,Z3704⟩,⟨(R u15 Z621 15),(R u98 Z1735 98),(R (R Z2721 u55 55) u61 61),Z3880⟩,⟨(R u96 Z823 96),(R u39 Z1965 39),Z3001,Z3999⟩⟩,⟨⟨⟨Z218,Z4159,Z218,Z218⟩,Z1130,Z2236,Z3495⟩,⟨(R u65 Z447 65),(R u96 Z1432 96),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3758⟩,⟨(R (R Z668 u79 79) u93 93),(R (R Z1794 u97 97) u103 103),(R u120 Z2781 120),Z3909⟩,⟨(R u82 Z910 82),Z2055,(R Z3094 u59 59),(R Z4024 u87 87)⟩⟩,⟨⟨Z276,(R u120 Z1227 120),Z2265,Z3572⟩,⟨(R u15 Z518 15),Z1506,Z2594,Z3794⟩,⟨(R Z721 u110 110),(R u98 Z1841 98),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z3931⟩,⟨(R (R Z969 u87 87) u91 91),Z2093,Z3196,(R Z4047 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4055 u93 93),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z981 18),Z2102,(R Z3201 u61 61)⟩,⟨Z293,Z1242,Z2270,Z3579⟩,⟨(R u15 Z529 15),(R Z1526 u32 32),(R (R Z2619 u55 55) u59 59),Z3806⟩,⟨(R u15 Z729 15),(R u39 Z1866 39),(R (R Z2933 u59 59) u61 61),Z3938⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4118,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1037,(R u98 Z2152 98),Z3323⟩,⟨(R (R (R Z352 u79 79) u87 87) u103 103),(R u18 Z1303 18),(R (R Z2327 u110 110) u125 125),Z3641⟩,⟨Z599,(R u96 Z1646 96),(R u120 Z2680 120),Z3858⟩,⟨Z790,(R u34 Z1918 34),Z2969,(R Z3981 u87 87)⟩⟩,⟨⟨⟨Z187,Z4139,Z187,Z187⟩,(R u18 Z1094 18),(R Z2218 u111 111),Z3456⟩,⟨(R u1 Z420 1),Z1355,Z2446,Z3722⟩,⟨(R u15 Z631 15),(R u39 Z1751 39),(R (R Z2747 u119 119) u125 125),Z3885⟩,⟨(R u82 (R u65 Z859 65) 82),Z2011,(R Z3012 u114 114),Z4008⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4167,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1154 u31 31) u55 55),Z2250,Z3521⟩,⟨Z486,Z1440,Z2511,Z3764⟩,⟨Z695,(R u34 Z1802 34),(R u120 Z2793 120),Z3916⟩,⟨Z926,Z2065,Z3113,(R Z4031 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4060 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z998 82),(R Z2112 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u15 Z308 15),Z1259,Z2276,Z3594⟩,⟨Z536,(R u96 Z1541 96),(R (R Z2642 u119 119) u123 123),Z3816⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1886,Z2946,(R Z3943 u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4123,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1044,(R Z2166 u110 110),Z3333⟩,⟨Z380,(R u82 Z1322 82),Z2332,Z3680⟩,⟨Z612,(R u34 (R u1 Z1666 1) 34),(R u120 Z2691 120),Z3864⟩,⟨Z816,(R u98 Z1938 98),Z2978,(R Z3985 u93 93)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4147,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1109 82),Z2223,Z3464⟩,⟨(R u1 Z426 1),(R (R Z1367 u31 31) u59 59),(R Z2456 u47 47),Z3735⟩,⟨Z637,(R u39 Z1765 39),(R (R Z2752 u119 119) u125 125),Z3898⟩,⟨(R u18 Z891 18),(R u39 Z2020 39),(R Z3017 u114 114),Z4014⟩⟩,⟨⟨(R u65 Z238 65),Z1188,Z2255,Z3540⟩,⟨Z504,Z1455,(R (R Z2537 u97 97) u114 114),Z3774⟩,⟨Z703,(R u98 Z1826 98),(R u120 Z2897 120),Z3921⟩,⟨Z937,Z2077,(R (R Z3120 u123 123) u128 128),(R Z4036 u91 91)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4081,Z88,Z88⟩,(R u82 Z1009 82),(R u34 Z2119 34),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨(R u39 (R u15 Z315 15) 39),(R (R Z1283 u91 91) u93 93),(R (R Z2297 u47 47) u61 61),Z3603⟩,⟨(R (R Z561 u79 79) u91 91),(R Z1551 u93 93),(R (R Z2646 u119 119) u123 123),Z3833⟩,⟨Z777,(R (R Z1900 u97 97) u103 103),(R (R Z2959 u123 123) u125 125),Z3951⟩⟩,⟨⟨⟨Z139,Z4128,Z139,Z139⟩,(R (R Z1070 u87 87) u93 93),(R (R Z2191 u47 47) u59 59),Z3341⟩,⟨Z399,(R u82 Z1329 82),Z2339,Z3688⟩,⟨Z616,(R u34 Z1720 34),Z2700,Z3874⟩,⟨(R u96 Z820 96),(R Z1955 u110 110),Z2995,Z3996⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4155,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1120 82),Z2230,Z3489⟩,⟨(R u65 Z441 65),Z1403,Z2479,Z3745⟩,⟨Z653,Z1781,Z2763,(R Z3902 u93 93)⟩,⟨(R u82 Z902 82),Z2052,Z3090,(R (R Z4018 u87 87) u93 93)⟩⟩,⟨⟨Z249,(R u120 Z1224 120),Z2259,Z3547⟩,⟨(R u15 Z513 15),(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3791⟩,⟨Z718,(R u98 Z1836 98),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3926⟩,⟨Z953,Z2088,Z3190,(R Z4042 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4101,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1023,(R u34 Z2132 34),Z3317⟩,⟨(R u39 Z319 39),(R u18 Z1290 18),Z2320,Z3633⟩,⟨Z571,(R u96 (R u95 Z1637 95) 96),(R Z2670 u56 56),Z3842⟩,⟨(R u15 Z782 15),(R u34 Z1910 34),(R (R Z2964 u123 123) u125 125),Z3956⟩⟩,⟨⟨⟨Z175,Z4133,Z175,Z175⟩,(R u18 Z1077 18),Z2198,Z3397⟩,⟨Z404,Z1337,Z2344,Z3706⟩,⟨(R u15 Z622 15),(R u98 Z1736 98),(R (R Z2722 u55 55) u61 61),Z3881⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3003,Z4000⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4160,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1135,Z2240,Z3496⟩,⟨(R u65 Z449 65),(R u96 Z1433 96),(R (R Z2486 u111 111) u128 128),Z3759⟩,⟨(R (R Z670 u79 79) u93 93),(R (R Z1795 u97 97) u103 103),(R u120 Z2782 120),Z3910⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u120 Z2056 120),(R Z3095 u59 59),(R Z4025 u87 87)⟩⟩,⟨⟨Z281,(R u120 (R u96 Z1228 96) 120),Z2266,Z3574⟩,⟨(R u15 Z519 15),Z1507,Z2597,Z3799⟩,⟨(R Z722 u110 110),Z1850,(R (R u120 Z2911 120) u128 128),Z3932⟩,⟨Z970,Z2094,Z3197,(R Z4048 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4056 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z983 18),Z2103,(R Z3202 u61 61)⟩,⟨(R Z296 u66 66),Z1247,Z2271,Z3589⟩,⟨(R u15 Z530 15),(R u96 Z1538 96),(R (R Z2620 u55 55) u59 59),Z3808⟩,⟨(R u15 Z735 15),(R u39 Z1867 39),(R (R Z2934 u59 59) u61 61),Z3939⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4119,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1038,(R u98 Z2157 98),Z3325⟩,⟨Z353,(R u18 Z1306 18),(R (R Z2328 u111 111) u125 125),Z3644⟩,⟨Z605,(R u96 Z1649 96),Z2681,Z3859⟩,⟨Z795,(R u34 Z1922 34),Z2971,(R Z3982 u87 87)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4140,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1103 82),(R (R Z2219 u111 111) u123 123),Z3460⟩,⟨(R u1 Z421 1),(R (R Z1363 u31 31) u59 59),Z2448,Z3724⟩,⟨(R u15 Z632 15),(R u39 Z1752 39),(R (R Z2748 u119 119) u125 125),Z3886⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z2013 39),(R Z3013 u114 114),Z4011⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1155 u31 31) u55 55),Z2252,Z3524⟩,⟨Z489,(R Z1444 u91 91),Z2512,Z3765⟩,⟨Z698,(R u34 Z1810 34),(R u120 Z2794 120),Z3917⟩,⟨Z934,Z2067,Z3117,(R Z4032 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4062 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1000 82),(R Z2114 u97 97),(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨(R u39 (R u15 Z309 15) 39),Z1260,Z2281,Z3595⟩,⟨Z542,(R u96 Z1542 96),(R Z2643 u119 119),Z3817⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1887,Z2947,(R Z3944 u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4124,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1046,Z2170,Z3335⟩,⟨Z382,(R u82 Z1323 82),Z2333,Z3682⟩,⟨Z613,(R u34 (R u1 Z1668 1) 34),(R u120 Z2692 120),Z3866⟩,⟨(R u96 Z817 96),(R u98 Z1943 98),Z2990,(R Z3986 u93 93)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4149,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1113 82),Z2224,Z3465⟩,⟨(R u65 Z434 65),Z1394,(R Z2458 u47 47),Z3737⟩,⟨Z638,Z1766,Z2753,Z3899⟩,⟨(R u18 Z894 18),Z2026,Z3071,Z4015⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1208 u32 32) u56 56),Z2256,Z3542⟩,⟨(R Z509 u66 66),Z1464,(R (R Z2538 u97 97) u114 114),Z3786⟩,⟨Z705,(R u98 Z1827 98),(R u120 Z2898 120),(R Z3922 u87 87)⟩,⟨Z938,Z2080,(R (R Z3122 u123 123) u128 128),(R Z4039 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4093,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1011 82),(R u34 Z2122 34),(R u63 Z3265 63)⟩,⟨(R u39 Z316 39),(R Z1286 u93 93),(R (R Z2299 u47 47) u61 61),Z3613⟩,⟨(R (R Z563 u79 79) u91 91),(R u96 (R u95 Z1633 95) 96),Z2647,Z3835⟩,⟨(R u15 Z778 15),(R (R Z1901 u97 97) u103 103),(R (R Z2960 u123 123) u125 125),Z3952⟩⟩,⟨⟨⟨Z146,Z4130,Z146,Z146⟩,(R (R Z1071 u87 87) u93 93),(R (R Z2193 u47 47) u59 59),Z3343⟩,⟨Z400,(R u82 Z1331 82),Z2341,Z3697⟩,⟨Z617,(R u34 Z1723 34),Z2706,Z3875⟩,⟨Z821,(R u39 Z1959 39),Z2997,Z3997⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4156,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1121 82),Z2233,Z3491⟩,⟨(R u65 Z443 65),Z1404,(R (R (R Z2482 u110 110) u111 111) u128 128),Z3749⟩,⟨(R (R Z665 u79 79) u93 93),Z1792,(R Z2776 u56 56),Z3907⟩,⟨(R u82 Z906 82),(R u120 Z2053 120),(R Z3092 u59 59),(R Z4020 u87 87)⟩⟩,⟨⟨Z261,(R u96 Z1225 96),Z2261,Z3553⟩,⟨Z516,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3792⟩,⟨(R Z719 u110 110),(R u98 Z1837 98),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z3929⟩,⟨(R (R Z964 u87 87) u91 91),Z2089,Z3194,(R Z4044 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4114,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1025,(R u34 Z2134 34),Z3318⟩,⟨(R u39 (R u15 Z320 15) 39),(R u18 Z1293 18),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3635⟩,⟨Z592,(R u96 (R u95 Z1638 95) 96),(R Z2673 u56 56),Z3847⟩,⟨(R u15 Z784 15),(R u34 Z1911 34),Z2965,Z3958⟩⟩,⟨⟨⟨Z176,Z4135,Z176,Z176⟩,(R u18 Z1083 18),Z2200,Z3424⟩,⟨Z405,Z1343,Z2345,Z3716⟩,⟨Z624,(R u98 Z1739 98),(R (R Z2724 u55 55) u61 61),Z3882⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3004,Z4003⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4161,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1141,Z2241,Z3500⟩,⟨(R u65 Z450 65),(R u96 Z1437 96),(R (R Z2487 u110 110) u128 128),Z3760⟩,⟨Z671,Z1799,(R u120 Z2783 120),Z3912⟩,⟨Z917,(R u120 Z2057 120),(R Z3096 u59 59),(R Z4026 u87 87)⟩⟩,⟨⟨Z282,Z1235,Z2267,Z3575⟩,⟨Z522,Z1508,Z2598,Z3800⟩,⟨(R Z723 u110 110),Z1852,Z2912,Z3934⟩,⟨(R u18 Z971 18),Z2096,(R Z3198 u61 61),(R Z4049 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4057 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z985 18),Z2106,Z3221⟩,⟨Z300,Z1248,Z2273,Z3591⟩,⟨(R u15 Z531 15),(R u96 Z1539 96),Z2623,Z3809⟩,⟨(R (R u15 Z745 15) u31 31),(R u39 Z1868 39),(R (R Z2935 u59 59) u61 61),Z3941⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4121,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1039,(R u98 Z2158 98),Z3327⟩,⟨Z374,(R u82 Z1316 82),Z2330,Z3665⟩,⟨Z606,(R (R u96 Z1658 96) u128 128),Z2682,Z3860⟩,⟨Z814,(R u98 Z1932 98),Z2972,(R Z3983 u91 91)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4141,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1107 82),(R (R Z2221 u111 111) u123 123),Z3462⟩,⟨(R u1 Z423 1),(R (R Z1364 u31 31) u59 59),Z2450,Z3726⟩,⟨(R u15 Z633 15),(R u39 Z1763 39),(R Z2749 u119 119),Z3895⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z2016 39),(R Z3015 u114 114),Z4012⟩⟩,⟨⟨(R u65 Z233 65),Z1182,Z2253,Z3538⟩,⟨Z497,Z1452,Z2513,Z3771⟩,⟨Z700,(R u34 Z1811 34),(R u120 Z2795 120),Z3918⟩,⟨Z935,Z2070,(R (R Z3118 u123 123) u128 128),(R Z4033 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4063 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1007 82),(R Z2115 u97 97),(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨(R u39 Z310 39),Z1271,Z2283,Z3596⟩,⟨Z547,Z1545,(R Z2644 u123 123),Z3823⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1888,Z2948,(R Z3945 u93 93)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4125,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1048,Z2172,Z3337⟩,⟨Z391,(R u82 Z1325 82),Z2336,Z3684⟩,⟨Z614,(R u34 (R u1 Z1669 1) 34),Z2693,Z3868⟩,⟨Z818,(R u98 Z1944 98),Z2992,Z3991⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4151,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1115 82),Z2228,Z3467⟩,⟨(R u65 Z437 65),Z1397,(R Z2459 u47 47),Z3739⟩,⟨Z643,Z1770,Z2761,(R Z3900 u87 87)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2029,Z3084,Z4016⟩⟩,⟨⟨Z244,(R u96 Z1222 96),Z2257,Z3543⟩,⟨(R Z510 u66 66),(R (R Z1469 u31 31) u61 61),(R (R Z2539 u97 97) u114 114),Z3787⟩,⟨Z711,(R u98 Z1828 98),(R u120 Z2901 120),(R Z3923 u91 91)⟩,⟨Z940,Z2083,(R Z3123 u128 128),(R Z4040 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4097,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1012 82),(R u34 Z2125 34),(R u63 Z3267 63)⟩,⟨(R u15 Z317 15),(R (R Z1287 u91 91) u93 93),(R (R Z2300 u47 47) u61 61),Z3620⟩,⟨(R (R Z564 u79 79) u91 91),(R u96 (R u95 Z1634 95) 96),Z2655,Z3837⟩,⟨(R u15 Z779 15),Z1905,(R (R Z2961 u123 123) u125 125),Z3953⟩⟩,⟨⟨⟨Z172,Z4131,Z172,Z172⟩,(R (R Z1075 u87 87) u93 93),(R (R Z2195 u47 47) u59 59),Z3363⟩,⟨Z401,(R u82 Z1332 82),Z2342,Z3703⟩,⟨Z618,(R u34 (R Z1729 u2 2) 34),Z2710,Z3876⟩,⟨(R u96 Z822 96),(R u39 Z1962 39),Z2998,Z3998⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4157,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1126,Z2235,Z3493⟩,⟨(R u65 Z446 65),Z1414,(R (R (R Z2484 u110 110) u111 111) u128 128),Z3756⟩,⟨(R (R Z667 u79 79) u93 93),(R (R Z1793 u97 97) u103 103),(R Z2779 u56 56),Z3908⟩,⟨(R u82 Z907 82),(R u120 Z2054 120),(R Z3093 u59 59),(R Z4023 u87 87)⟩⟩,⟨⟨Z275,(R u120 (R u96 Z1226 96) 120),Z2262,Z3560⟩,⟨(R u15 Z517 15),Z1500,(R u34 (R u18 Z2561 18) 34),Z3793⟩,⟨(R Z720 u110 110),(R u98 Z1839 98),(R (R u120 (R Z2909 u119 119) 120) u128 128),Z3930⟩,⟨(R (R Z965 u87 87) u91 91),Z2091,Z3195,(R Z4045 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4115,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1027,(R u98 Z2145 98),Z3319⟩,⟨(R (R (R Z350 u79 79) u87 87) u103 103),(R u18 Z1297 18),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3637⟩,⟨Z593,(R u96 (R u95 Z1640 95) 96),(R u120 Z2678 120),Z3848⟩,⟨(R u15 Z786 15),(R u34 Z1916 34),Z2966,Z3959⟩⟩,⟨⟨⟨Z184,Z4136,Z184,Z184⟩,(R u18 Z1087 18),Z2211,Z3445⟩,⟨Z406,Z1344,Z2354,Z3719⟩,⟨Z628,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2726 u55 55) u61 61),Z3883⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3007,Z4006⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4165,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1151 u31 31) u55 55),Z2242,Z3505⟩,⟨(R u65 Z452 65),(R u96 Z1438 96),Z2488,Z3762⟩,⟨Z674,(R u34 Z1800 34),Z2787,Z3913⟩,⟨Z922,(R Z2059 u103 103),Z3111,(R Z4028 u87 87)⟩⟩,⟨⟨Z287,Z1236,Z2268,Z3577⟩,⟨(R u15 Z524 15),Z1509,(R (R Z2615 u55 55) u59 59),Z3803⟩,⟨(R u15 Z725 15),(R u39 Z1854 39),Z2920,Z3935⟩,⟨(R u18 Z972 18),Z2097,(R Z3199 u61 61),(R Z4051 u93 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
