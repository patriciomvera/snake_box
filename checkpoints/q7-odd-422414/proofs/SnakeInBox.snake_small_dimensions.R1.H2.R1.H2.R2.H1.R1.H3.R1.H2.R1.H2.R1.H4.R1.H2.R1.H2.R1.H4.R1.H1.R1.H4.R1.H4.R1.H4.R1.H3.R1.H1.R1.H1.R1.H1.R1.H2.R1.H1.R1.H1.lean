import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138548666662936) (lf 155655) (lf 155655)) (lf 129205167038635) (lf 43435743043599) (lf 64329148555315)) (node (node (lf 10035389090457605750796) (lf 138553095848026) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 63225878470707) (lf 14295916693) (lf 2072817)) (node (lf 1269787) (lf 136901614297257) (lf 105181121517887267174711324) (lf 3350935)) (node (lf 15100780689) (lf 127007486173319) (lf 66528037642281) (lf 3342701))) (node (node (node (lf 13355901063) (lf 126454441230366) (lf 13355901063) (lf 13355901063)) (lf 11879686315) (lf 62128917192783) (lf 133605831098546)) (node (node (lf 12013723795) (lf 138554572243056) (lf 12013723795) (lf 12013723795)) (lf 837769598330101906) (lf 6510288981) (lf 3514795)) (node (lf 120407194837147) (lf 103916399648923) (lf 778331) (lf 3457359)) (node (lf 56628003266567) (lf 14564335817) (lf 1630362445917470762) (lf 3309941))) (node (node (node (lf 2885902347) (lf 138550679928886) (lf 2885902347) (lf 2885902347)) (lf 11142112670088899674150) (lf 123709085573265) (lf 134706483601589)) (node (lf 2080579607) (lf 16443187381) (lf 1117015867454554312) (lf 3408159)) (node (lf 1286173) (lf 139100906021045) (lf 1859683) (lf 3490139)) (node (lf 1035927981128999046) (lf 129207314784459) (lf 68727060930637) (lf 3359103))) (node (node (node (lf 17043571204107) (lf 2031736) (lf 17043571204107) (lf 17043571204107)) (lf 97318524526737) (lf 133604958691475) (lf 1711436585663037532)) (node (lf 100615985488007) (lf 828762948696850582) (lf 990912328639266970) (lf 3457325)) (node (lf 34636696838159) (lf 1679561) (lf 1612345848116068390) (lf 3408231)) (node (lf 12416524425) (lf 5436448781) (lf 62129722695729) (lf 128652524994576)))) (node (node (node (node (lf 1204363) (lf 113260167282716) (lf 1204363) (lf 1204363)) (lf 129205167022219) (lf 12322848423038629232654) (lf 1666395641519816754)) (node (node (lf 936845489248239752) (lf 133055940280416) (lf 936845489248239752) (lf 936845489248239752)) (lf 11289920813158069854226) (lf 16443416725) (lf 1974497)) (node (lf 50029859676187) (lf 1116994424628740264) (lf 123709890977949) (lf 3227973)) (node (lf 123155772539024) (lf 5436416071) (lf 132506789404841) (lf 3441009))) (node (node (node (lf 40133852274697) (lf 138549069316126) (lf 40133852274697) (lf 40133852274697)) (lf 12685025453) (lf 53331750395921) (lf 66528306159669)) (node (lf 14161436819) (lf 3825639475) (lf 8120967257) (lf 3326221)) (node (lf 120407060603019) (lf 103366643826858) (lf 778271) (lf 3162451)) (node (lf 100617059377319) (lf 8560262142083443769480) (lf 130307900137643) (lf 3408249))) (node (node (node (lf 13624254603) (lf 126456320278586) (lf 13624254603) (lf 13624254603)) (lf 97318524510375) (lf 1728595) (lf 66528306077785)) (node (lf 2080563219) (lf 31339772796951) (lf 50033349713947) (lf 3522847)) (node (lf 10478164980977407000588) (lf 1135011022429913260) (lf 194621209395299) (lf 3375457)) (node (lf 2751782921) (lf 129206509461643) (lf 13429788193594314162220) (lf 3473791))) (node (node (node (lf 43432789811215) (lf 126457662455886) (lf 43432789811215) (lf 43432789811215)) (lf 132503030849681) (lf 133055538421906) (lf 16980549869)) (node (lf 819742003801809030) (lf 101167352037526) (lf 53332555817037) (lf 3162419)) (node (lf 10551960982613777367054) (lf 1630279) (lf 128108608413863) (lf 3178857)) (node (lf 58827026571307) (lf 15906480331) (lf 1657386792527724592) (lf 85772107743256)))) (node (node (node (node (lf 1543626759) (lf 128653330300956) (lf 1543626759) (lf 1543626759)) (lf 1417261) (lf 13960339658) (lf 134706483716275)) (node (node (lf 1812127763) (lf 131956831289446) (lf 1812127763) (lf 1812127763)) (lf 133602945179827) (lf 5973270551) (lf 3195139)) (node (lf 50029859659795) (lf 33539064422427) (lf 121510733389981) (lf 3162439)) (node (lf 1482925) (lf 7047094345) (lf 132506789159081) (lf 3539313))) (node (node (node (lf 900812294115631238) (lf 1490998) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906349229) (lf 101553901350691461298487368) (lf 13724918087124272185396)) (node (lf 117110136316053) (lf 7852204085) (lf 8120901657) (lf 3490065)) (node (lf 102815008776331) (lf 102816283967642) (lf 12986944728738600517712) (lf 3424599)) (node (lf 127005875314855) (lf 58829979639883) (lf 129758144315562) (lf 3539321))) (node (node (node (lf 909820593553113227) (lf 138550948364346) (lf 909820593553113227) (lf 909820593553113227)) (lf 11812593830) (lf 63227623530515) (lf 1693419987324829752)) (node (lf 3691241495) (lf 11437260579666835947542) (lf 12765570287955624935450) (lf 3309861)) (node (lf 14832345243) (lf 4228341807) (lf 16242262243) (lf 3490145)) (node (lf 7046897705) (lf 1053962173263995018) (lf 139104127639757) (lf 85771570872336))) (node (node (node (lf 43433863536651) (lf 136353267253326) (lf 43433863536651) (lf 43433863536651)) (lf 1080961229026295952) (lf 7852433491) (lf 16980484285)) (node (lf 31337759301641) (lf 66524279136297) (lf 51133398294557) (lf 3424567)) (node (lf 10671595673) (lf 6912860231) (lf 127558852591782) (lf 3359083)) (node (lf 58827026554891) (lf 14027432077) (lf 132507057660081) (lf 1245208)))) (node (node (node (node (lf 4764917767) (lf 1294366) (lf 4764917767) (lf 4764917767)) (lf 4094042157) (lf 53331750412365) (lf 134156727894194)) (node (node (lf 5570256915) (lf 131957099724906) (lf 5570256915) (lf 5570256915)) (lf 102816619585683) (lf 1540282755513466902) (lf 3326211)) (node (lf 85232590957988797898440714) (lf 11584834534455803985946) (lf 6510338139) (lf 3342667)) (node (lf 56628003282983) (lf 14027399367) (lf 1925227) (lf 3473779))) (node (node (node (lf 1006739467) (lf 126456051843126) (lf 1006739467) (lf 1006739467)) (lf 26941189349391) (lf 123709085573321) (lf 136905641320661)) (node (lf 17044108140563) (lf 12685058227) (lf 66526963769369) (lf 3326235)) (node (lf 120409073868939) (lf 68723570860061) (lf 1585320401323098192) (lf 3359067)) (node (lf 127005338427527) (lf 12175328519691929477130) (lf 62129722712141) (lf 3391869))) (node (node (node (lf 918820095555379338) (lf 1884262) (lf 918820095555379338) (lf 918820095555379338)) (lf 62125695688749) (lf 63228026183699) (lf 2072701)) (node (lf 87421443301511) (lf 101717107957927) (lf 120410684874907) (lf 3326247)) (node (lf 1302559) (lf 4228243487) (lf 57731273252903) (lf 3260771)) (node (lf 15637749927) (lf 6241755211) (lf 1135037413930401964) (lf 113259361976336))) (node (node (node (lf 81605370723237347941498886) (lf 128657491050586) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 63225610018867) (lf 7852433429) (lf 1139544861982818492)) (node (lf 10330573028832560988168) (lf 11511025036863824265240) (lf 53332555767837) (lf 3391803)) (node (lf 15100797081) (lf 12027736546106405347334) (lf 62129454243913) (lf 3506539)) (node (lf 102816082665643) (lf 1695823) (lf 16174948529) (lf 126454038577176))))) (node (node (node (node (node (lf 141838208024582) (lf 100066027552796) (lf 141838208024582) (lf 141838208024582)) (lf 102816082649227) (lf 12322848423588720623686) (lf 64329148424243)) (node (node (lf 10035389090457605750792) (lf 126458870415456) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 63225610002451) (lf 14832836821) (lf 2072801)) (node (lf 17044376608787) (lf 136901614297241) (lf 123709890978005) (lf 3547567)) (node (lf 15100747921) (lf 113263121064070) (lf 13282160193960348811304) (lf 3285391))) (node (node (node (lf 13356032135) (lf 128653464518686) (lf 13356032135) (lf 13356032135)) (lf 12684992683) (lf 53331750412305) (lf 2007157)) (node (node (lf 14161207443) (lf 138554706460786) (lf 14161207443) (lf 14161207443)) (lf 1089971177462849682) (lf 8120901717) (lf 3547567)) (node (lf 102814874558611) (lf 103916399583387) (lf 6376087631) (lf 3490127)) (node (lf 56628540137479) (lf 15638077641) (lf 1630362445917274154) (lf 3342709))) (node (node (node (lf 5033385995) (lf 1523770) (lf 5033385995) (lf 5033385995)) (lf 11142112670088899674126) (lf 132505178595473) (lf 1117027414004367540)) (node (lf 1677910023) (lf 12685058197) (lf 1794139) (lf 3440927)) (node (lf 33537051025429) (lf 103916399599773) (lf 63229100089443) (lf 3539291)) (node (lf 1384489) (lf 120410282221707) (lf 68727060930605) (lf 3383707))) (node (node (node (lf 43431850270731) (lf 2064508) (lf 43431850270731) (lf 43431850270731)) (lf 132503030849709) (lf 133605361344659) (lf 1711436585663037500)) (node (lf 711652314142883974) (lf 101167352135846) (lf 120410617757850) (lf 3457327)) (node (lf 10551960965571011592206) (lf 1745097) (lf 1612345298024710182) (lf 3424615)) (node (lf 15637881001) (lf 7315628109) (lf 62129454063665) (lf 131951059927056)))) (node (node (node (node (lf 9799024774) (lf 119857237147676) (lf 9799024774) (lf 9799024774)) (lf 837765199746654346) (lf 114912858300615) (lf 1666395641519685682)) (node (node (lf 1204243) (lf 136354475212896) (lf 1204243) (lf 1204243)) (lf 11289920815357093109778) (lf 9003002018649834406036) (lf 138555110064352)) (node (lf 50029725442067) (lf 1116994424494424216) (lf 139103053766869) (lf 3260741)) (node (lf 160532187676712) (lf 5973286983) (lf 136904835915977) (lf 3457393))) (node (node (node (lf 9740205152083657170950) (lf 100067235512366) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11879686285) (lf 62128917192777) (lf 68727329415221)) (node (lf 7748434236364146507923) (lf 4094074931) (lf 6510288921) (lf 3162383)) (node (lf 120409073885339) (lf 103366643826842) (lf 6375989279) (lf 3342675)) (node (lf 96218610196615) (lf 1663051) (lf 129207851638955) (lf 3424633))) (node (node (node (lf 11476885643) (lf 128655343566906) (lf 11476885643) (lf 11476885643)) (lf 96768768688294) (lf 6107603027) (lf 1693419988130267224)) (node (lf 3691175955) (lf 30239992635415) (lf 12765570287955625001034) (lf 3178789)) (node (lf 10478164998020038606868) (lf 1135011022429913244) (lf 133606435250403) (lf 3408225)) (node (lf 7046766631) (lf 129207314768011) (lf 139104396091627) (lf 3506559))) (node (node (node (lf 43433863553039) (lf 128656685744206) (lf 43433863553039) (lf 43433863553039)) (lf 132503030833297) (lf 1744981) (lf 16980549853)) (node (lf 819742003734659206) (lf 100617260679318) (lf 68725987057755) (lf 3277107)) (node (lf 86441664369572064459407374) (lf 5302198343) (lf 127008828350631) (lf 3211625)) (node (lf 58827831877675) (lf 13758980237) (lf 1657386792259289136) (lf 86871619387416)))) (node (node (node (node (lf 2617368583) (lf 136349911810076) (lf 2617368583) (lf 2617368583)) (lf 3288703019) (lf 13960339654) (lf 134706483585203)) (node (node (lf 3422740499) (lf 133056342933606) (lf 3422740499) (lf 3422740499)) (lf 102816485367955) (lf 5570617367) (lf 3227907)) (node (lf 32437673615371) (lf 32439015923739) (lf 139103053766813) (lf 3342663)) (node (lf 12081004712) (lf 7047159881) (lf 1080992019110232232) (lf 3359091))) (node (node (node (lf 900812294652502150) (lf 113261912113206) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906218125) (lf 123709085573325) (lf 13724936101522781667380)) (node (lf 954862087250813074) (lf 7852236853) (lf 66526963769429) (lf 3522833)) (node (lf 120407194820747) (lf 1548349) (lf 1585320401457348696) (lf 3473751)) (node (lf 127004935774343) (lf 50033081278475) (lf 129207784521898) (lf 3187075))) (node (node (node (lf 9887797121271134789642) (lf 1687630) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11745444006) (lf 7718264915) (lf 16712114361)) (node (lf 3691175943) (lf 11437233557518980268054) (lf 12765570287405265141786) (lf 3326245)) (node (lf 14832345229) (lf 4228341791) (lf 1892455) (lf 3514795)) (node (lf 11879653543) (lf 1053962173398212746) (lf 139104127639725) (lf 100065222246416))) (node (node (node (lf 25840603750407) (lf 138552290541646) (lf 25840603750407) (lf 25840603750407)) (lf 1080961228892078224) (lf 6241853525) (lf 16980353213)) (node (lf 48929945346057) (lf 66524279136281) (lf 68725718605901) (lf 3522871)) (node (lf 10671595665) (lf 5302181895) (lf 127008761233574) (lf 3391851)) (node (lf 58827831861259) (lf 15906611405) (lf 16175145169) (lf 113259898847256)))) (node (node (node (node (lf 4765048839) (lf 113260301500446) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 44535523155985) (lf 134156727763122)) (node (node (lf 5570453523) (lf 136355146301546) (lf 5570453523) (lf 5570453523)) (lf 133603213631667) (lf 1540282755513368598) (lf 3350935)) (node (lf 87421711769747) (lf 11584825526706189451290) (lf 794719) (lf 3359055)) (node (lf 56628540153895) (lf 14564270279) (lf 59930565173323) (lf 3506547))) (node (node (node (lf 1812062219) (lf 128655075131446) (lf 1812062219) (lf 1812062219)) (lf 26941189316623) (lf 132505178595529) (lf 136905641320629)) (node (lf 1677910035) (lf 12148170901) (lf 66526426767385) (lf 3490077)) (node (lf 6862900449933387776138) (lf 68723570810909) (lf 15101305041) (lf 3391835)) (node (lf 127005875298439) (lf 120410416455883) (lf 62129722712109) (lf 3416479))) (node (node (node (lf 918828891648401546) (lf 1917034) (lf 918828891648401546) (lf 918828891648401546)) (lf 26941189333009) (lf 12470512453668838203410) (lf 68727329366109)) (node (lf 100615985504407) (lf 101717107957911) (lf 120960977617098) (lf 3162411)) (node (lf 17044242358287) (lf 11732412989545260630046) (lf 56631493189671) (lf 3309923)) (node (lf 12416589993) (lf 7315497035) (lf 1135039063399170220) (lf 119856431841296))) (node (node (node (lf 1187857) (lf 131956025983066) (lf 1187857) (lf 1187857)) (lf 63225878454323) (lf 14564368595) (lf 778303)) (node (lf 12416393367) (lf 101717107974297) (lf 68725987057741) (lf 3506491)) (node (lf 15100797073) (lf 127007486189767) (lf 62129454243881) (lf 3178861)) (node (lf 96218878664843) (lf 44535523139655) (lf 1085497268139327664) (lf 128653061865496))))) (node (node (node (node (node (lf 1138823) (lf 102265050841116) (lf 1138823) (lf 1138823)) (lf 129205167055019) (lf 12322848423588720623630) (lf 63228563054643)) (node (node (lf 11879456909) (lf 128657893703776) (lf 11879456909) (lf 11879456909)) (lf 63225878437907) (lf 16443449557) (lf 2040049)) (node (lf 17044376608779) (lf 136901614280857) (lf 123709890977997) (lf 3178821)) (node (lf 123155906789528) (lf 126457260597382) (lf 136905372803303) (lf 3375473))) (node (node (node (lf 891803995751907463) (lf 131951999451166) (lf 891803995751907463) (lf 891803995751907463)) (lf 11611234445) (lf 62127843434513) (lf 68727597867123)) (node (node (lf 12013756563) (lf 138555109113976) (lf 12013756563) (lf 12013756563)) (lf 1089973376486105234) (lf 5973385241) (lf 3383707)) (node (lf 120407060603027) (lf 102816351084699) (lf 6376087583) (lf 3539279)) (node (lf 10847144907794660253702) (lf 15638143177) (lf 13355929156955920744490) (lf 3252619))) (node (node (node (lf 5033517067) (lf 119859250413626) (lf 5033517067) (lf 5033517067)) (lf 11142112670088899641358) (lf 8855446076609906966728) (lf 1135043461982617780)) (node (lf 3691192343) (lf 16443220149) (lf 51133398278171) (lf 3473695)) (node (lf 51129237069837) (lf 139100906021037) (lf 194620672491619) (lf 3244381)) (node (lf 3288670247) (lf 129207314800843) (lf 13429734148749316948012) (lf 3408255))) (node (node (node (lf 43431850270727) (lf 119860592590926) (lf 43431850270727) (lf 43431850270727)) (lf 97318524493969) (lf 119860996235410) (lf 1711436585662906428)) (node (lf 819742003801809042) (lf 101167352135830) (lf 1810525) (lf 3506479)) (node (lf 10551960982613777399830) (lf 1745101) (lf 128108608643271) (lf 3457383)) (node (lf 1400875) (lf 14027432139) (lf 1657386792527921232) (lf 136349106503696)))) (node (node (node (node (lf 1105927) (lf 123155772080156) (lf 1105927) (lf 1105927)) (lf 1053937981860438154) (lf 114363102478534) (lf 1666395090623021106)) (node (node (lf 1543675923) (lf 138553498501216) (lf 1543675923) (lf 1543675923)) (lf 102816619602099) (lf 5973368903) (lf 3162371)) (node (lf 50031738724379) (lf 1531963) (lf 121510733455517) (lf 3293509)) (node (lf 1417385) (lf 7047028807) (lf 136904835915945) (lf 3482023))) (node (node (node (lf 84122371432583) (lf 1425454) (lf 84122371432583) (lf 84122371432583)) (lf 15906250925) (lf 53331750363153) (lf 68727597867093)) (node (lf 15944596496403) (lf 7852171315) (lf 8120901705) (lf 3244303)) (node (lf 102815008776339) (lf 103366643761306) (lf 1843297) (lf 3359063)) (node (lf 127005338443943) (lf 50033081294923) (lf 129758144512202) (lf 3449251))) (node (node (node (lf 13624369291) (lf 131953878499386) (lf 13624369291) (lf 13624369291)) (lf 96768768688294) (lf 7718215763) (lf 1693419988130267192)) (node (lf 30238650327047) (lf 34638307581975) (lf 104575551798932480008470554) (lf 3195173)) (node (lf 10478164998020038606860) (lf 1135011022027194524) (lf 15705358563) (lf 3440993)) (node (lf 3825606697) (lf 981897982156300426) (lf 132507057873101) (lf 3539327))) (node (node (node (lf 25840603750411) (lf 131955220676686) (lf 25840603750411) (lf 25840603750411)) (lf 132503030800529) (lf 5973385299) (lf 16980549821)) (node (lf 1253401) (lf 1515577) (lf 53332555816989) (lf 3309875)) (node (lf 10671579287) (lf 56630151028807) (lf 127558852821190) (lf 3309929)) (node (lf 32438747488267) (lf 14832771277) (lf 16175177937) (lf 100065759117336)))) (node (node (node (node (lf 4764852231) (lf 138548935098396) (lf 4764852231) (lf 4764852231)) (lf 4094009387) (lf 13893189830) (lf 133605898215603)) (node (node (lf 5570224147) (lf 136354877866086) (lf 5570224147) (lf 5570224147)) (lf 133603213615283) (lf 1540282755513466950) (lf 3260675)) (node (lf 50029859659787) (lf 11584834534455804051498) (lf 9298167940976811344076) (lf 3162443)) (node (lf 1368103) (lf 5973286921) (lf 1117020816129196200) (lf 3391859))) (node (node (node (lf 900812294652559497) (lf 119858981978166) (lf 900812294652559497) (lf 900812294652559497)) (lf 8707709976289488486540) (lf 132505178595533) (lf 13724936103172250435636)) (node (lf 954862087519248530) (lf 7852171285) (lf 66526426865689) (lf 3522841)) (node (lf 120409073901723) (lf 68723570860085) (lf 1585320401457348688) (lf 3490135)) (node (lf 100617059360903) (lf 58829979607051) (lf 1941613) (lf 3219847))) (node (node (node (lf 86321394720907) (lf 1785946) (lf 86321394720907) (lf 86321394720907)) (lf 1450033) (lf 6107586579) (lf 16712016057)) (node (lf 87421443301523) (lf 11437260579666835849238) (lf 121510733439179) (lf 3211559)) (node (lf 14832607389) (lf 4228309039) (lf 57731273482311) (lf 3539297)) (node (lf 12416524455) (lf 1679437) (lf 139104396091565) (lf 102264245534736))) (node (node (node (lf 43432789794823) (lf 123159932829786) (lf 43432789794823) (lf 43432789794823)) (lf 1466419) (lf 7852466261) (lf 139104664395965)) (node (lf 48932092846103) (lf 66524279119897) (lf 68725718605853) (lf 3211577)) (node (lf 15100797085) (lf 56630151012359) (lf 1908841) (lf 3441003)) (node (lf 10994520702001000833034) (lf 14832738445) (lf 16175145137) (lf 119856968712216)))) (node (node (node (node (lf 13355786375) (lf 119857371365406) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 53331750412361) (lf 1099011914909499570)) (node (node (lf 12013707411) (lf 138554169589866) (lf 12013707411) (lf 12013707411)) (lf 133602945163411) (lf 1540282755110715414) (lf 3449251)) (node (lf 87421711769739) (lf 11584834533905444192282) (lf 6510338127) (lf 3408207)) (node (lf 30239724199943) (lf 15638012103) (lf 59930564976683) (lf 3178869))) (node (node (node (lf 2885804043) (lf 131953610063926) (lf 2885804043) (lf 2885804043)) (lf 25841409253391) (lf 114912858284177) (lf 139104664576213)) (node (lf 17044108140551) (lf 16443154611) (lf 136903762026649) (lf 3522845)) (node (lf 8043492070650799079562) (lf 68723570745373) (lf 1843421) (lf 3440987)) (node (lf 819750800968704134) (lf 129206509478091) (lf 68726792478797) (lf 3441021))) (node (node (node (lf 918828892453707914) (lf 1966192) (lf 918828892453707914) (lf 918828892453707914)) (lf 62125695688745) (lf 133605361361107) (lf 68727329366077)) (node (lf 100615582834823) (lf 101717107859607) (lf 120960977617050) (lf 3309867)) (node (lf 34636696870935) (lf 630857) (lf 1612345848116297798) (lf 3342691)) (node (lf 11879653513) (lf 6241787981) (lf 1974385) (lf 123154966773776))) (node (node (node (lf 44531361898509) (lf 133055537627226) (lf 44531361898509) (lf 44531361898509)) (lf 63225475784723) (lf 14832804051) (lf 25636356158)) (node (lf 12416393353) (lf 136901614297269) (lf 53332555702301) (lf 3522875)) (node (lf 10537345169) (lf 113812943986823) (lf 66527500755017) (lf 3244397)) (node (lf 129204361732267) (lf 44535523139599) (lf 1990771) (lf 131951596797976))))) (node (node (node (node (node (lf 1204359) (lf 1277980) (lf 1204359) (lf 1204359)) (lf 129204361715851) (lf 12322848423588720590862) (lf 1666395641519816786)) (node (node (lf 14027202705) (lf 131956428636256) (lf 14027202705) (lf 14027202705)) (lf 11289668611578937106450) (lf 16443482325) (lf 2040033)) (node (lf 32437673631771) (lf 136901614182553) (lf 139103322218715) (lf 3195205)) (node (lf 123155906789520) (lf 1646665) (lf 132506789404873) (lf 3408241))) (node (node (node (lf 13745036271623) (lf 136350046027806) (lf 13745036271623) (lf 13745036271623)) (lf 15906218155) (lf 62128917192781) (lf 66528306159701)) (node (lf 14161240211) (lf 1482805) (lf 6510288969) (lf 3211529)) (node (lf 102814874558603) (lf 846779546229620890) (lf 778319) (lf 3211601)) (node (lf 10847144912192706764806) (lf 15638012041) (lf 1630361895557480490) (lf 3375481))) (node (node (node (lf 11476770955) (lf 123157785346106) (lf 11476770955) (lf 11476770955)) (lf 11142112669538808283150) (lf 8855446076609772716176) (lf 2039929)) (node (lf 30238650327059) (lf 1499191) (lf 51133398212635) (lf 3490079)) (node (lf 51131384569883) (lf 139100906021021) (lf 194621209362531) (lf 3318163)) (node (lf 3825541159) (lf 120410416439435) (lf 13429788191944845393964) (lf 3441023))) (node (node (node (lf 25840603766799) (lf 123159127523406) (lf 25840603766799) (lf 25840603766799)) (lf 132503030849705) (lf 133055135768722) (lf 1711436585126035516)) (node (lf 819738705199775878) (lf 828762948696850582) (lf 53332555817045) (lf 3522863)) (node (lf 10551960982613777399822) (lf 14228750536) (lf 128108608643239) (lf 3506535)) (node (lf 32438747504683) (lf 14832738507) (lf 1657386792527921200) (lf 138548129792016)))) (node (node (node (node (lf 2617319431) (lf 126454307012636) (lf 2617319431) (lf 2617319431)) (lf 1053944578930204810) (lf 114363102478534) (lf 134706483716307)) (node (node (lf 3422724115) (lf 128658296356966) (lf 3422724115) (lf 3422724115)) (lf 100617462112403) (lf 5973368855) (lf 3187075)) (node (lf 32437673615379) (lf 33539064487963) (lf 139103053766861) (lf 3342661)) (node (lf 1482921) (lf 5973352521) (lf 128108608430249) (lf 3506545))) (node (node (node (lf 92919001391241) (lf 102266795671606) (lf 92919001391241) (lf 92919001391241)) (lf 12684992653) (lf 62128917192721) (lf 68727597867061)) (node (lf 117108525703317) (lf 4094107701) (lf 5973286937) (lf 3408145)) (node (lf 120407194820755) (lf 846779546229620890) (lf 53332555800657) (lf 3408215)) (node (lf 100616656707719) (lf 58829979623499) (lf 129758144512170) (lf 3506553))) (node (node (node (lf 13624500363) (lf 136351925076026) (lf 13624500363) (lf 13624500363)) (lf 11812593834) (lf 63228026200147) (lf 1693419988130136120)) (node (lf 2080563207) (lf 11437260579666835947558) (lf 12765570287955625000986) (lf 3260709)) (node (lf 12684861595) (lf 4228341815) (lf 16242229475) (lf 3473761)) (node (lf 7046832169) (lf 1053955576194228362) (lf 132507057873069) (lf 83572547584016))) (node (node (node (lf 43432789794827) (lf 133054732320846) (lf 43432789794827) (lf 43432789794827)) (lf 1080961229026328720) (lf 6241820755) (lf 16980484317)) (node (lf 48929945346069) (lf 66524279136309) (lf 68725718605909) (lf 3326259)) (node (lf 10671571094) (lf 6912811079) (lf 127558852821158) (lf 3342697)) (node (lf 58827831894059) (lf 15906513101) (lf 16175177905) (lf 102264782405656)))) (node (node (node (node (lf 2617434119) (lf 100066161770526) (lf 2617434119) (lf 2617434119)) (lf 7315234859) (lf 1712209) (lf 134156727894226)) (node (node (lf 3422773267) (lf 138553901154406) (lf 3422773267) (lf 3422773267)) (lf 133602810945683) (lf 12617996333166321254422) (lf 3293443)) (node (lf 50031738740763) (lf 11584834534455804051482) (lf 9298167940976408625308) (lf 3244363)) (node (lf 30239724216359) (lf 7047028745) (lf 1117024664621220008) (lf 3424627))) (node (node (node (lf 1138699) (lf 123157516910646) (lf 1138699) (lf 1138699)) (lf 1433647) (lf 114912858316945) (lf 139104933028083)) (node (lf 1237015) (lf 12416622771) (lf 66526963769417) (lf 3244315)) (node (lf 120409073868947) (lf 68723570860077) (lf 1585320401457315920) (lf 3539287)) (node (lf 127005875364007) (lf 12175328513094859710474) (lf 68727060930667) (lf 3375485))) (node (node (node (lf 112710479093899) (lf 1835104) (lf 112710479093899) (lf 112710479093899)) (lf 26941189365777) (lf 7718199315) (lf 1121530463204868280)) (node (lf 100615582834835) (lf 11437260579116744491030) (lf 121510733373595) (lf 3309863)) (node (lf 8117414155484147122316) (lf 4228309023) (lf 57731273482279) (lf 3162467)) (node (lf 11342766217) (lf 5436448843) (lf 1080994218401956012) (lf 1179664))) (node (node (node (lf 43433863667727) (lf 126458467762266) (lf 43433863667727) (lf 43433863667727)) (lf 32439284441139) (lf 7852499029) (lf 139104127525053)) (node (lf 10330573028832560988180) (lf 66524279021593) (lf 68725987057749) (lf 3359035)) (node (lf 10671562897) (lf 6912794631) (lf 66528037642343) (lf 3457387)) (node (lf 10994736881380184383498) (lf 15906480269) (lf 132506789224625) (lf 123155503644696)))) (node (node (node (node (lf 11208417415) (lf 123155906297886) (lf 11208417415) (lf 11208417415)) (lf 90673421238059478307651596) (lf 44535523123217) (lf 1099011914909499570)) (node (node (lf 10403111059) (lf 136355548954736) (lf 10403111059) (lf 10403111059)) (lf 133603213598867) (lf 1777753) (lf 3482023)) (node (lf 102815008792731) (lf 103916399648939) (lf 6510338079) (lf 3440975)) (node (lf 56628540203047) (lf 13490512009) (lf 1630362445917470794) (lf 3277173))) (node (node (node (lf 5033287691) (lf 136351656640566) (lf 5033287691) (lf 5033287691)) (lf 34637770711055) (lf 132506252353743) (lf 139104664576181)) (node (lf 30238650343447) (lf 12685090997) (lf 136903761928345) (lf 3359007)) (node (lf 8043618171440365453450) (lf 103916399665309) (lf 1843409) (lf 3473755)) (node (lf 1035923583082487942) (lf 113813212455051) (lf 68726792478765) (lf 3506557))) (node (node (node (lf 918828892453732493) (lf 1982578) (lf 918828892453732493) (lf 918828892453732493)) (lf 62125695688721) (lf 120410819158163) (lf 68727329235005)) (node (lf 100615985488019) (lf 100617327796375) (lf 120960977551514) (lf 3326251)) (node (lf 34636696870927) (lf 178126521466952) (lf 1612345848116297766) (lf 3359079)) (node (lf 15637815465) (lf 7315529805) (lf 62129722695761) (lf 126453501706256))) (node (node (node (lf 44533509398543) (lf 136354072559706) (lf 44533509398543) (lf 44533509398543)) (lf 32439284424723) (lf 16443416787) (lf 2072825)) (node (lf 7969822186296669536392) (lf 101717107875993) (lf 68725987057693) (lf 3162431)) (node (lf 15100780697) (lf 127007083520135) (lf 66527500754985) (lf 3309933)) (node (lf 102815948431499) (lf 44535523106831) (lf 64329148555347) (lf 136349643374616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f5c453c25f1059 0x108428e84029153 0x22b61d083669157 0x22be20a83990821) (w 0x1d7a458c0670485 0x1f0c35f48b38f86 0x220c2bb888a8d7f 0x22de04f832a916b)) (q (w 0xcaa45cc4370821 0x1eb43d548bb8202 0x1eac3d68788917b 0x211a45fc5eb0f13) (w 0x152c2b648c1822e 0x23161d184129187 0x1eac463c7ad0e99 0x193c465c5371193))) (q (q (w 0x233e28f8536919b 0x1d22468c5770c95 0x23560b488d38d7e 0x1a8446bc7cb0cf9) (w 0x236e0b488d98d8e 0x237635287c10cf9 0x234c46748df8f4e 0x1d243e187c091c3)) (q (w 0x239629b88e38cfa 0x1574473c8b30f4d 0x1bda474c57711a2 0x23ae3a486f78f86) (w 0x62c38687470da1 0x237c32748ed86be 0x1d9634f876491df 0x75417248f18ac6)))) (q (q (q (w 0x64c0fe81be91e7 0x23d617582e503aa 0x15b2470c8e102c9 0x2342462c37b118a) (w 0xf1426d48f791be 0x23ee17682e491f3 0x1e1247ec1d90b2d 0x24063e088ff8f86)) (q (w 0x240e2bb867d0bd6 0x10dc482c43d06cd 0x1b2635186c8920f 0x16b431083c508c9) (w 0x104c1de89049213 0x1e943be4905882a 0x171e1af85c70e12 0x1e3c358c7530d61))) (q (q (w 0x243610282529217 0x67c120490f836a 0x22fe45f88d09223 0x16b2489c29b05c9) (w 0x19a41e284db0c1e 0xa6c19449158cd6 0x24661b48414922f 0xbaa48dc12d0655)) (q (w 0x247e2b1891d832a 0x20c4421834f0cf9 0x29c47a832b1243 0x242431080070146) (w 0xa7c49048f58b5e 0x10bc29b4909853a 0x241648287d71243 0x23d4484800b06fa))))) (q (q (q (q (w 0x1a9434e87c10e9a 0x216446887a70f56 0x217431f866d0c46 0x245442a85190d02) (w 0x16b41de83670792 0x12a431e885b0cd2 0x1a0c42b867f10c2 0x16b41de8367118a)) (q (w 0x231631e885b0cd2 0x23d634e874d1209 0x23d2482c3511059 0x234447487ab06d2) (w 0x12a42a085190c46 0x2154462854b10b2 0x216c42e8861122a 0x1a0c340867f10ae))) (q (q (w 0xd5c40c463d8c7a 0x1372474c831118b 0x45c0b348f5825e 0x15c40f182e29213) (w 0x7bc12149158362 0x249625485369247 0x2a493c1b90ae1 0x11042094929853e)) (q (w 0x1b2c3d986e89257 0x1652374c18b0512 0x1912496c39d0ad2 0xcd4331492f8582) (w 0x16042f349318c5e 0x23fc3af493384ba 0x19443c485e68ebf 0x24d62db857711ff)))) (q (q (q (w 0x7f449bc263049d 0x22ee19988ba9273 0x215a49dc2b70541 0x141c431493d82fe) (w 0x201a49fc85510ae 0x24f43f84941927a 0x250e0db856e927b 0x20b441888590b0a)) (q (w 0x210a4a2c86110ba 0x1d2a4a3c863068e 0x14d44a4c7b90f76 0x25361a3832a9297) (w 0x1c824a7c7530ea1 0x1d4c39147218f1a 0x1bc2372c6e50e47 0x234c29a46f18d3a))) (q (q (w 0x254e3e1873892a3 0x1a8437d49558e92 0x25663dd86f892af 0x255c3a0495b8d82) (w 0x48c093800a92af 0x257e4a987b692bb 0x2586282843906cd 0x214a3e3c7c70cf9)) (q (w 0x1a7c3714963878e 0x259e28d885692cb 0x214c4b4c43306cd 0x25b6294881892d7) (w 0x4bc4b7c1330015 0x25ce3d6873092e3 0x25d624d86c38d86 0x1e9c4bbc7c30e59)))))) (q (q (q (q (q (w 0x17ac351879092f3 0x25f61a9881892f7 0x19f4371878d0f91 0x1b9a4bfc2450dc7) (w 0x25cc38f49818d46 0x260e0fd824e8e3f 0xd9a4c2c1b705d5 0x12a441f450f8a1e)) (q (w 0x25dc3a44987906e 0x262e29a849b1313 0x1b1a4c6c7bb0f71 0xc0c17246a18d42) (w 0x26464ba8162931f 0x1b4a4c9c70506bd 0x126a34dc18b0d36 0x1c6c20346d38e5a))) (q (q (w 0x265e1e384de932b 0x2666195804b0651 0x5ba4cdc8e30a69 0x80c005499d826a) (w 0x4c4096800a933f 0x268e102824c9343 0x20b24d2c13102dd 0x1a944ca49a786aa)) (q (w 0x26a610285b0932b 0x5ba4cac9950e91 0x12c00549ab9342 0x26be2a585ae935b) (w 0x1c6a4d8c51b0a69 0x26d63a489b38f86 0x1cbc4dbc7bb0e75 0x18824ddc4cf1373)))) (q (q (q (w 0x1c8436249bd8a96 0x27063b28732937f 0x5a24e1c49b0ac2 0xf1c26d49c592ea) (w 0x27260db8570938f 0x13c4e5c1b704a5 0x27362098411070a 0x21724e7c20304a5)) (q (w 0x1a1c34488610aee 0x2154229885e93a3 0x20641ac882c93a7 0x275e2bb856093ab) (w 0x22124ecc5431045 0xaec05a49db8a86 0x2034084887493bb 0x2786101824e93bf))) (q (q (w 0x1b1c3e5c7530f95 0x278e14c82e48d8f 0x1a7c3c549e581ae 0x223427a88748d3f) (w 0x161c1d449e7901a 0x88c11885b08753 0x27ae1f785da93d3 0x27b61b18365088d)) (q (w 0x1e9c4f7c7c30ee1 0x1e263c4865093e3 0x1e5a4f9c3810825 0x1f0c3c947978f5a) (w 0x27d60b8834c8f27 0x27de0c681910611 0x1ef24fcc7a70ca1 0x1a763d586650d3a))))) (q (q (q (q (w 0xcaa3d5c4170825 0x1ea23dec2b7057e 0x88c10649fb931a 0x1a324fec32b0662) (w 0xc36589ff8f66 0x7a40f88a018316 0x2816313864e9407 0x91a3cac7bb0f29)) (q (w 0x6542b14a0783de 0x1a3c34680029413 0x1a3e1cc83848d1b 0x384505c0df0015) (w 0x1dc63b885a2941b 0x1dc2507c98d0f0d 0x8420947718d4a 0x284e312860a9423))) (q (q (w 0x1a3e20a868f0821 0x137250ac221041d 0x10ec1b34a17826a 0x1a8e35186fc9433) (w 0x5ba37ec6250cc9 0x67c2b14a1b816e 0x12c02685b2943b 0x28861e28414943f)) (q (w 0x14e629c88c90ca1 0x288e217825f0bd5 0x16ba512c5770ca1 0x8141274a278b96) (w 0x1e263c485ea9453 0x143a33bc6770b59 0x143e26d850b8a16 0x1dda515c13709b9)))) (q (q (q (w 0x8a41274a2d8f1a 0x93a518c223145f 0x1eec3b94a3383a6 0x28d623f84668ee7) (w 0x2a51bc43b0825 0x169a51cc0d901aa 0x1a8c18a4a3b8a86 0x28fe09a8330947b)) (q (w 0x1ca638287b30e51 0x14e621785770a71 0x258238ac7b30e29 0xf1427149618a06) (w 0x290e2db86669483 0x136c26f80a712dd 0x291620a885292df 0x14f426f4a478a4e))) (q (q (w 0x291c01189711493 0x148442a896d12ce 0x14f405188f4948f 0x292e4b8800b02de) (w 0x8c526c53f0825 0xf1c4b689671496 0x21542938853148e 0xbcc4304a478a42)) (q (w 0x293e00f816e9497 0x5ba528c97102dd 0x16dc2f44a5389b2 0x1d8e3d6876294ab) (w 0x10423d6c8f3037d 0x10e44b548f38a7e 0x295e208896b90a6 0x201a282c50506cd))))))) (q (q (q (q (q (q (w 0x120c1b34a598672 0x29762a1856294b7 0x218a52fc54311e1 0x8c20a4a618d06) (w 0x29961f384dc94c7 0x20c2533c19104e5 0x29a617682f305d2 0x229a535c52110a9)) (q (w 0x216449a825504a2 0x1fc41c084b114d2 0x217443187d70826 0x5ec29f817910c2) (w 0x259c34386890d06 0x216c4b68a4712e2 0x214a453ca6b078a 0x229e4538a478a4e))) (q (q (w 0x25b2535c57310b1 0xc2a453c8a702de 0x7bc4214a6d831a 0x229e453841094df) (w 0x291a282c5030a09 0x1a1c43048a7914e 0x210a538c625148f 0x12c43274a738656)) (q (w 0x9c40c6826e94eb 0x259c29f88a684df 0x21642a1885a84e3 0x29de3438856914f) (w 0x194253cc20704a5 0x5b413849f193e2 0x28b42d14a7b92da 0x29fe29e84dc94fb)))) (q (q (q (w 0x148442a896714f6 0x84526896694f7 0x28e453d80a301ce 0x149c42983c7141a) (w 0x9c44b6852110aa 0x25bc0108a449473 0x149c2908a3910aa 0x295a138c27112da)) (q (w 0x148442a82710a06 0x28e4293885312ce 0x10e621c896884e3 0x6fa373c97b0dcd) (w 0x1eb4175496783aa 0x1a943db866692d3 0xc4ff87048d4b 0xb14322496d86be))) (q (q (w 0xbaa4bdc67512df 0xa6c19849ff8536 0x19d4162834c9473 0x29ee3a9878e94af) (w 0x185a540c1d50325 0x2a0e22e84dd090e 0x1f4a542c3c50819 0x14ca543c82b00ce)) (q (w 0x2a2e0b28a8991a6 0x592532ca6509c5 0x1882546c5290182 0x15ac2a74a8f8536) (w 0x2a4e14782e49523 0x23ba54ac7bb0d81 0x238c2994a978c4a 0x2a6e4db87c49533))))) (q (q (q (q (w 0x13ac54ec67d0996 0xecc4b64a9f8a32 0xe642b843ad875a 0x152c30b4aa18746) (w 0x136c02683ce9547 0x184c3214aa589ba 0x4d41954613857a 0x169c189860c954f)) (q (w 0x132c35287389553 0x1ce62db859e8d4b 0xce00e839f0065 0xe7e24d89890a6d) (w 0x2aae08b835302c9 0x2aac39dca950e75 0x25b254ac11709a2 0x1342556c4550896))) (q (q (w 0x1cfa557c3b10212 0x169c26587770f1a 0x7ec0c947778762 0xb141944ab18016) (w 0x234c29b4ab3857a 0xd4c0838164956b 0x12e44658650956f 0x19fc44548cb8aee)) (q (w 0x13ac2684ab9911a 0x28ce51982529577 0x104255ec6830699 0x25542994abf809a) (w 0x59a561c4cf1583 0x16b2363c67d0d8e 0x2b1e1de8ac58ba2 0x186253dca7b0ea1)))) (q (q (q (w 0x10ac2f24ac98536 0x23640b24acb8af2 0x2b3603488da91b3 0x1cc639888c70a65) (w 0x231e24c86c302d1 0x2a62567c4210bc9 0x25d40b24ad189da 0x28e24bac35701a2)) (q (w 0x16242b74ad38412 0x107429b4ad58362 0x2b6625c853295af 0x157256dc1d3037d) (w 0x236256ec75b0a92 0x1f2c39a4adf822e 0x2b8624d87cb8cfa 0x1ee43dd874b0a65))) (q (q (w 0x2b963e2867c95c7 0x1b4a573c4ff1531 0xbfc17446d38f86 0x13ac54c4ae9835e) (w 0x1ee43dd87c495d7 0x1f1633087b98cfa 0x19f2387c70f06bd 0x1a1422347c98f92)) (q (w 0x1f0c3a4853495db 0x1d4c39a47c18f82 0x3441ab8ae08e6b 0x2bbe104892895c3) (w 0x2bc615080090415 0x1f32579c17901cd 0x2bd633e831d0d46 0x1bca57bc3c90015)))))) (q (q (q (q (q (w 0xb443e686f38e06 0x3141798af98cfa 0xda420b840c95f7 0x1d4c3df866695fb) (w 0xc5a3dfc5330ea2 0x10fc2084aff8672 0x2c0e21085349603 0x8c582c02105d1)) (q (w 0xb9400f81be960f 0x45c57a4b0985c6 0x2c3621785349617 0x199a587c9550a69) (w 0x1d3c29a494b9296 0x18ca3c5c78b0f1a 0x3440b24b118562 0x2406480867c9627))) (q (q (w 0xd7c3ab87b30e09 0x2c562bb855c8e0b 0x126258bc1db05d1 0xb9258cc74d12e6) (w 0x6c42b74b1b8146 0x186258fc58d163b 0xd7a590c63b0522 0x2b0426547098e12)) (q (w 0x15bc01183829583 0x15ca592c56d1647 0x23f42b94b278702 0x1eec57248fd8ada) (w 0x1eee18c86f98df2 0x2baa594c2c50655 0x45c18e4aeb8a32 0x2cb618182e89657)))) (q (q (q (w 0x1a5c2bc874715b9 0x11540088003155a 0x101c24a849b0766 0x1d9c38d872d1156) (w 0x1d443a487530f86 0x10841b8851b0a62 0x1c6e0ec85928af3 0x1342396c6230cc9)) (q (w 0x1c341af4751822e 0x1f0e292867c8e1b 0x185c31082bd0c89 0x171e10d85c695bb) (w 0x112e22a844b0759 0x14da394c72906bd 0x1d4c3a04995932a 0x2cbe09c84e28e83))) (q (q (w 0x122a598c0d105a1 0x1be418b40af815e 0x16b402783cc8917 0x1f043e146f98b5e) (w 0x2a6c26747c189d6 0x140c47c47c38cfa 0x2cce1b884029537 0x2a455c3711155)) (q (w 0x6542af4b358142 0x2ce64bc8494966f 0x277259dc06902cd 0x121c4bd49dd813a) (w 0x2aae2928aaa92f7 0x2aea574c0dd15d1 0xd5c5894abb8a32 0x2cf628d89249627))))) (q (q (q (q (w 0x262a1cfc51b073d 0x147c470498b8a36 0x2b0e28c8ac291c3 0xa3e0c51f0f81) (w 0x1a6400146978d2e 0x1a4634880028d33 0xa349c6930005 0x1b2c0c540038d2a)) (q (w 0x1b2e366818a8d2b 0x62a366c6cf0315 0x1b8410f418b8da2 0xd6e37f835a843f) (w 0xd7a367c70706bd 0x1f3433e435f8e16 0x87e3c6821e8cfb 0x1aca35dc7530d75))) (q (q (w 0x1c0c35a46b38e06 0x1af638186bc8d6b 0x1c42368c7b30ead 0x1ecc35546e18f66) (w 0x1b6e3d986da8d57 0x1a421adc7b306b5 0x1ed436546918f6a 0x1b3e3da86ce8d97)) (q (w 0x1c22349c7a50d25 0x1e0c3ac46ff8f4a 0xe3c180028e07 0xd7a366c7830d99) (w 0x1d1c34b435f8f06 0x1c1e3a3870c8d2f 0x1ae2354c7010d51 0x1c0436c46b98e02)))) (q (q (q (w 0x1b7e38086de8db3 0x1a62377c7010ddd 0x76449646998e02 0x184e23f86128e03) (w 0x2a52384c5291625 0x144e6470b8a4a 0x1c462948ae08e1b 0x134c24e815b0811)) (q (w 0x1f244db89730e42 0x23423a3cae50f8e 0x8c00547539672 0x1d661d88b328eaf) (w 0x2bfa3c1c9b70e39 0xec454e478d821a 0x119405486188f4b 0x1ed61c788ec8f67))) (q (q (w 0x1f362be857f11d9 0x24b600480a713f9 0x22ee33288bb099d 0x1bb24e6c9010bd1) (w 0x25e424c4a958d2e 0xeec2084a9d8c9e 0x187e224861e95c3 0x188257fc1090e11)) (q (w 0x1a62589c61908fe 0x2ce60678b338192 0x257c2684b3f82d2 0xdcc1b5896c9683) (w 0x240648085e49687 0x1882557c4f5155d 0x1a643954b458a82 0x2d26224861a968f)))))))) (q (q (q (q (q (q (q (w 0x2d2e14e80df05c9 0x13724e6c5b71399 0x1e0c2654b4d8892 0x2d464af84ce969f) (w 0x2d4e26789b90931 0x2d5622984b10182 0x2d5e3cd8741099d 0x199254ec0c51539)) (q (w 0x2d4619c810d16a2 0x132c303859b0cc1 0x1c842044b59931a 0x1e3430184ce96b7) (w 0x89c2ed4b5d8cca 0x16b45b0c5b316bf 0x2d96062849896c7 0x193a54ec2f31539))) (q (q (w 0x304463469d8d3a 0x1e5430348c78962 0x1714383877e96cf 0x1a436345c5843a) (w 0xdc403489908d8f 0x264626c84108eff 0x17925a8c4f516a1 0x1c4c1bc4b698b6e)) (q (w 0x40426f47138d32 0x2db61e28b6296d7 0x2d7627a810d16b9 0x2dbe08484f5099d) (w 0x160a5b8c7970e79 0x1a6c3c04b7383a2 0x2dd62db86608f03 0x16b25bbc54b15b9)))) (q (q (q (w 0x2c443284b798a96 0x18fc30c4b118c96 0xf741ec840296f7 0xfc008869896fb) (w 0x116a5bfc4070806 0x2e0624a849b012a 0x193a5c1c3e9079d 0xa1a5b9c64b16e6)) (q (w 0x1d142804b858592 0x108447245018dfe 0x2e1e3ad85448e8b 0x2e262e683c10b59) (w 0x101c201803f0771 0x17ac1f185c69717 0x167a2e3c5770bca 0x19925c6c3e307b2))) (q (q (w 0xf2c26f4b8f95c6 0x15ba5c9c1391723 0x8325cac573073a 0x14ca5cbc331068a) (w 0x4ac1954b199632 0x2e6e27f85329733 0xcb45cec2b90545 0x5925d0c331173f)) (q (w 0xa5430c495192a2 0x49c1964ba38c7e 0x119a5d3c209174b 0xb925d4c4df014e) (w 0xdc424a4bab814a 0x2ebe2248494975b 0x137a496c0a91259 0xa6c1714bb1879e))))) (q (q (q (q (w 0x2ed61a281929767 0xd9a4dfc9bf0809 0x2d7a288c5110a1a 0xfce2d685b307e6) (w 0x2d7e5c587151325 0x252e27f83391295 0x15bc2b680230379 0xba415b82a4976f)) (q (w 0x3840dd8bb985d6 0x115c064849c9777 0x2efe2e685ac977b 0x2c925e0c58b0ad9) (w 0xd9a592c56d0736 0x22b225fc4bf097a 0x136a456c48307da 0x3cc0b44ba99752))) (q (q (w 0x49426e40f38106 0x2b161e08ac49787 0xca419680a50545 0x2f1e060839e978b) (w 0x2f263e387970c0d 0xbaa5e5c5750ad9 0x25542684bcd8532 0x114c5d64bcf8a66)) (q (w 0x25b23e5c7cb175b 0x80419444f189e2 0x118c3104bd18536 0x2f5605f816497a7) (w 0xd9a5ebc94f0ef1 0xa6c1954bd987da 0x2da62108b6897b7 0x185a5eec1350659)))) (q (q (q (w 0xa6c58447b38f66 0x2d7619c8b5c97bf 0x2db41f983651751 0x2f8e23d88f897c3) (w 0xd9a5d4c3bb1751 0x89c1054be5877a 0xda42a1855c97cf 0x264c38a83b697d3)) (q (w 0x18341568634876f 0x11fc47c47158c0e 0x12ac5b2447f890e 0x2ea61b28ba896cb) (w 0x2cfe0b38105167d 0x3fa5f0c3c517c1 0x2fae1c28021003a 0x137a5f6ca7b0bd1))) (q (q (w 0x641bc4bef8a22 0x10421bcc499092a 0x120c5f14bf18792 0x2f8e1bd840c8907) (w 0x2efa5f9c6130cf1 0x264426f4bbf877a 0x14ca4c8c3c511f2 0x66c2af48c99192)) (q (w 0x3440b4419b8afe 0x2fde1d5841097eb 0x2fe638387a10c61 0x15c252dc3e714b5) (w 0x109c5fc4bfb8aea 0xacc23a8bf897fb 0x2fe609c8ad28567 0x19825ffc6390c2d)))))) (q (q (q (q (q (w 0x138a159c6670566 0x22e2600c463026e 0x10d450c48b9877a 0xd841b284c0886b) (w 0x28660688aaa8983 0xcc2601c3ab0829 0xda424d4c05853e 0x1bae3758286980f)) (q (w 0x1eaa604c7070f41 0xe0420a4c0b86d2 0x303e22f84dc981b 0x15c2608c4631785) (w 0x171a609c1bb0702 0x1cd43cd4c15896e 0x2f061bd8bc0982f 0x17aa60cc3ef06cd))) (q (q (w 0x306e217892114f6 0x126260ec37d0825 0x114c24a4c1f88a6 0x308e2bb85ea9843) (w 0x2a72612c9290655 0x127254ec62508a6 0x1c3a613c4cb1372 0x237c32846ef8dde)) (q (w 0xec45a7875891bf 0x2d9e5b3872e9853 0x1efa615c42f1295 0x2fb449047bf89fe) (w 0x13fc5c74bed885e 0x22fe2bb88be985b 0x16a34ec6250d39 0x434267405b87d6)))) (q (q (q (w 0x23f62a588fc87d7 0x19a432281910bb5 0x7c051800a8cd3 0x9440dc854c985f) (w 0x13fc37e4c31840a 0x16c42f7824e9867 0x30de101832c986b 0x16d42db85b11075)) (q (w 0x19fc34189869873 0x30f6102883a9877 0x16ca61fc2050661 0xce43334c418a96) (w 0x16dc61e8c389887 0x289441c482b9056 0x30e61048330944b 0x30f608781130d31))) (q (q (w 0x311608881150d2d 0x133629a89550999 0xcb44aac2b90661 0x31263128606988f) (w 0x2b0a625c12b0659 0x11ec30b4c4d89da 0x814196447b890a 0x11ee2a5847a890b)) (q (w 0x313e09780d502dd 0x314651981c104a5 0x26ee61084531375 0x94a467c989119d) (w 0x28541294c538046 0x29c26d4c5584a2 0x3044e24c5789be 0x31660d6856e938b))))) (q (q (q (q (w 0xf424fcc97713f1 0x26e424a4c5b87ca 0xfa41e649b989a6 0x2c4262ec5b30b5e) (w 0xa7c1954c099812 0x1944473856098bf 0x31860ec81c091cf 0x2d865bc854b16c1)) (q (w 0x318e14a863b0c31 0xca2632c1ad0499 0x59a633c32d014a 0xd9a634c1090a4a) (w 0x142c26e4c6b86f6 0x31be1e3841498db 0x90a638c3c70015 0x1b9c1224c739302))) (q (q (w 0x31d615c834c8dcf 0xb7c1984c778452 0x11f45ec4c7984a6 0xe645ecc4e309be) (w 0x185c15e82a08733 0x316c2094c7b8c42 0xc0c0c44c5b882a 0x2c417d80fe98fb)) (q (w 0x94c0258c548163 0x3206044818898ff 0x2e82641c5bf0cc5 0x283c5214c858406) (w 0x17e0a9805e941f 0x9ca0a9c1b705d1 0x7640de4c878d0a 0x1f72644c56d0ae6)))) (q (q (q (w 0x2f9c2d64c8b8886 0xe642084be78b66 0x28b42d34399882a 0x323e224860c991b) (w 0x2802648c5ed0b61 0x16c2649c1a10332 0xfb42234c958b6a 0x32663ca860a992f)) (q (w 0xb3a64dc9810481 0xfcc26f4c9d8502 0x328611885da993f 0x328e09780a302dd) (w 0xcaa652c0210ae5 0x79464a4b97972e 0x329e20b85e8992b 0x137a654c3c70731))) (q (q (w 0x32ae597846708fa 0x39a507ca0f14a9 0x2fda656c0050012 0x38459a4caf882e) (w 0x198a658c2e905c6 0x11f423349fb93f6 0x32d6051861a9967 0x15ba51bc37d146d)) (q (w 0x10ec1c24cb78b0a 0x9dc19a83149973 0x1c9c2184cbb869e 0xe741c244318d9e) (w 0x1a4436a81a6873b 0x94c19282ea8e4f 0x32fe2a18608997b 0x16ca660c6371591))))))) (q (q (q (q (q (q (w 0x101a661c5af07d2 0x10942f54cc586e2 0x1b8e3718246998f 0x236a4d3c9a71061) (w 0x67c4bf4cc980ee 0x332e575885492ff 0x16ba666c0d10931 0x10842024ccf8b9e)) (q (w 0x334e210885299a3 0x32841964cd58bca 0x195a650ccc30b5e 0x19f266bc3a10746) (w 0x1dc40c4a3d947a 0x8fc46e4cd990a6 0x26cc45984070ac2 0x2c3c2684cdb86e2))) (q (q (w 0x1b72587c67b09da 0x337e0fa8cdd8d2e 0x2b0a670c4a91585 0x4c41964ce388a6) (w 0xec45a08a4299cb 0x27ec3264b418cf6 0x339e0fc819293f7 0x339c19482d904a5)) (q (w 0x210c4ea82fb05fe 0x2752674c8e912fa 0x3741754ceb84a6 0x15dc4fd4ced836a) (w 0x2c4c49749fb8b6e 0x28bc6744cef8c32 0xbfc4218ce70326 0x25f44ea88e905f6)))) (q (q (q (w 0xd2e0b8834a945f 0x215a674c0db13fe 0x1e4c0bc87b71866 0xccc17582750c12) (w 0xd0c403862501b6 0x93441683511086 0x1964674885f0a86 0x8a4111886110b2)) (q (w 0x12a434e4c338326 0xccc1a1880709fe 0x217434488570696 0x216432c862513f6) (w 0x217c0c988610666 0xbfc61982d919de 0x153432c8a2f05da 0x27d21a5c2bf0b32))) (q (q (w 0x1964517834b13ee 0x28c40c9434b857e 0xd2c1818307134e 0x339c129434b857e) (w 0xd3c42189a70d3b 0x9444d349f59062 0x4b40b749f783b6 0x2c3a674c0d51867)) (q (w 0x217a678c3b10846 0x12a44dd8ac30c3e 0x3f442b802506d2 0x215440384f502f2) (w 0x19ec0808135023e 0x36416085990a9a 0x27d415b830510c2 0xd3c4218a2f13ee))))) (q (q (q (q (w 0x80c005832b1062 0x27dc4fa82b704a6 0x20c41a788430696 0x27d415b891b134e) (w 0x20c41a7884313ee 0x215a1a5c34b145e 0x36c175461f8d12 0x27d613182509237)) (q (w 0x201c30584f516ad 0x4d408f885f10aa 0x27de080867b13fe 0x21744fd817114b1) (w 0x27ee1a8882d13ea 0x210c4ff8cbf10bd 0x193c3d3879313f6 0x1f5a4fdc0db0952))) (q (q (w 0x5c40bb88071856 0x20b44fa885d0b6e 0x217c4ff884306a2 0x36c33d89fb0c4a) (w 0x4d44e989f693eb 0x27de51780db13fe 0x27d44fdc17910ad 0x64c430891b04ea)) (q (w 0xd2c17d830305fe 0xd2e42c8a2f05da 0x191c32c82d919dd 0x33ba48dc62510be) (w 0x217c48d8309056e 0x16642a686590c4a 0x246e323834b03aa 0x215462d8cf110a5)))) (q (q (q (w 0x4d440387d710ae 0x5c40bb81790202 0x364002859902de 0x7041a780231086) (w 0x75451789f59062 0x23243274b578696 0x215c27a84a91193 0x19ec0b88179100e)) (q (w 0x246e48d8a2f05da 0xd44615c1b51059 0x4d409988430016 0x215406d8c4f02de) (w 0xd2c5178b571236 0x218418189f49237 0x28bc1a581d51236 0xadc15f8a728697))) (q (q (w 0x246e4188309069e 0x75415b82d90611 0x26841a8884293eb 0x29ce0db81bb105a) (w 0x6e41a789a11085 0x29ce53989a71062 0x5ba5abc0a909c5 0x28bc1a58a7301f6)) (q (w 0xbac13a831a997f 0xce44a588310b3a 0xe044d08843069e 0xeac2088415082e) (w 0x1d2435189531576 0x5bc080867b0eaa 0x2414421431b90a6 0x268467acc5519e7)))))) (q (q (q (q (q (w 0x9267bc9f3157e 0x4cc0058cf98702 0x14d418d8855025e 0x214c0b78cf7082e) (w 0xc6e27f85990cf6 0x215409a813319e9 0x5bc2cc810119e2 0x201c0bb87d70636)) (q (w 0x3f40bc885702e2 0x32fc1a58a2f01f6 0xc6e5ca838281fb 0x27da1a5c62510bd) (w 0x18940b782eb04ea 0xd4442189ff10be 0x269c1818861105a 0x14c442b49f7945e))) (q (q (w 0x21743e683df0d12 0x15dc324862f0c5a 0x1edc2af86650cce 0x1cfc4a987650e92) (w 0x16bc1d5854109a2 0x844430867b13d2 0x13d442c82310666 0x4d408f8855100e)) (q (w 0xcc4194810114e6 0x28bc4fb819505b2 0xbec0c982010606 0x20b41a8884305fe) (w 0x18b607e885b134e 0x15ca317c4ff13f5 0xdc442c49f78a96 0x28c4196884293f7)))) (q (q (q (w 0x20c40c9834f03fa 0xc1e1818305060e 0x28ba65fc54b0add 0xbec4184cf582de) (w 0x33de4218193069e 0x94410281fd03b6 0x18bc2684cfb84a6 0x4bc3a0880710aa)) (q (w 0x157c00587670236 0x15dc2a083ab009a 0x8b442e85af0b62 0xbec0da819304c6) (w 0x40407e885b0cf6 0x29cc42c81d5032a 0x18b41248a2f19ea 0xafc19488428c5f))) (q (q (w 0x18bc4188309069e 0x21840ea862d0492 0x7f467b462f93ea 0x10bc2664cf7840a) (w 0x158c0bc88570926 0x1cfc379876505a6 0x9d427a84d10e86 0x15041d58855100e)) (q (w 0x16c409a811f0652 0x210c42e87d70b5e 0x28c41318261045a 0xc144188193069e) (w 0xbb433d862f0606 0x29cc42c81950202 0x33dc1278a2f19ea 0x3f442d8cfb03aa))))) (q (q (q (q (w 0xc1c48d42d38c5a 0x210c0ea89a1060f 0x269c418834f19f6 0x216c16980db01b2) (w 0xc1a07eca2f01fa 0x36c06c81c114e6 0x70667d81d5145e 0xc24169c2bf0651)) (q (w 0xd3c421867f13ea 0x33dc07e88631062 0x186a183ccfb03aa 0x134311800b014e) (w 0x22cc3d3816f0c9a 0x15dc2a0854f0abe 0x8b442e85af0b62 0x64c430885904c6))) (q (q (w 0xc0c0da82d9036e 0x93c0e0830705f6 0x33ec0ca81d519ee 0x9320e0ca2f05da) (w 0x64c183c1db03aa 0x1e5c229860c899b 0xeac27684d10e7a 0x16bc2d888570a82)) (q (w 0x2154403885f0d06 0x4d408f82750536 0xd1419683290202 0x210c0c982010ba6) (w 0x269c1a882fb05fe 0x28bc33d81c1105a 0x19e20e0c0fd10c6 0xf441b283e70c86)))) (q (q (q (w 0x214c1f884108c5b 0x9bc11a8cf100b2 0x201c31681770fae 0x4c409a811f10aa) (w 0xd1442d832d0202 0x16634188570d02 0x36c02c832502dd 0xbfc0c98303145e)) (q (w 0xa6c07e886305f6 0xbec16c869d0382 0x13b429c405985fe 0x215440384a90fae) (w 0x4d408f885902ee 0x164175832b14e6 0x1a0c340885710ba 0x218451780db05da))) (q (q (w 0x3f443183450606 0x16617d82ff0326 0x1e2a11ac3690ae5 0x215c21785e909da) (w 0x5dc34187d71152 0x47c1278855100e 0x8b442e832d026a 0x1642da85d5044e)) (q (w 0x3f4431867b068a 0xbec17f8193145e 0x9be459855e80b3 0x22cc3d384a90ca1) (w 0xfc62bb85430abe 0x1f5c4a7842f1249 0x188c32681770f5e 0x15dc1f8885f0c32))))))))) (q (q (q (q (q (q (q (q (w 0x6540db88590a9a 0x216c176867b05d6 0x218451780db0382 0x215c1a8882d0606) (w 0x218c340885d0d06 0x31fc0b743f181fa 0x36c0e083f105b2 0x210c1a8882d145e)) (q (w 0x114c670405980b2 0xd46478873e8383 0xcac43081010381 0x210c15b8305057e) (w 0x13b402c8831069e 0x5c4403817910ae 0x76c67343f1945e 0x2f1229cc25304a2))) (q (q (w 0x64c67385d5868a 0x269c1f8853903aa 0x164418834f1086 0xfc642f80fd10c6) (w 0x14e40ea867f0611 0x92461886188613 0x18be23e84648c5b 0x9440bb868104e5)) (q (w 0xca448d89a10c5a 0xadc1608305057e 0xfc4184818f0322 0x210c4d38a2f10aa) (w 0x218c02c8831069e 0xadc18443f181fa 0xcac15f83088c5b 0x3f443189a70c5a)))) (q (q (q (w 0x210c51783f1026a 0x16602c8831069e 0x3f612981fd18a9 0x7f4184c5d30b5d) (w 0x18b6211899487e3 0x190e0fc8a310659 0x21b2169c2b705a5 0x205234ec423085e)) (q (w 0x94a3c5c4eb09da 0x26844234815836a 0x265627a8a609237 0x27d643f84b90fe9) (w 0x218a316c67b0c59 0x31fe4308a2f8cfe 0xc2c0da82b705d5 0x64a670c05919e6))) (q (q (w 0xd3c4184cf581fa 0x1a6c3ae854699ef 0x33f61d8840299f7 0x33fe2718a65079d) (w 0x64a5adcb5b0e7d 0x1ef40c94d018602 0x19ec5a784089a07 0x202c27f8880969f)) (q (w 0x19ec54e4d058f16 0x19ec5a94a9d8962 0x341e1b8883296a7 0x20e2398c731183d) (w 0x2d6c2684d098a86 0x19ec58c4b5b8cf6 0x34361a083289a17 0x16ca62ec20518b9))))) (q (q (q (q (w 0x188c5a44d0f840a 0x344e30d885e9a23 0x208a4f3cd0513cd 0x6e41284d158b6e) (w 0x34660d582509a2f 0x64a68dc01f04a1 0x98c0c94d1d844e 0x333a690c2671a3f)) (q (w 0x64c2a78d2383fa 0x1ed2692c29d051e 0x8640e682af07ba 0x179c33186610bca) (w 0x16bc02785ac839b 0xe54007802a8f6b 0xae2bb85e6801f 0x1c7e24a871f0805))) (q (q (w 0x2e12625c3471895 0x4ea5c2c2a90126 0xec42684d27809a 0x34ae09584dc9a53) (w 0x1682480c5b71201 0x13ac40e4d2d83de 0xe941cd88c29a5f 0x34c62c6856e874b)) (q (w 0x7f4699c597176d 0x77c1284d35831a 0xd9a69bc1ad0ade 0x1c2324d399506) (w 0x1b9412243838706 0x34ee67782e48dcb 0xd9a69ec3650799 0x10422e6c5cd0b0e)))) (q (q (q (w 0x11c02e4d3f878a 0x150c47887c8808f 0x35062298c2691e3 0x1fbe42784b10fdd) (w 0x350e41f84b10fd9 0x1fda6a2c3a30b2d 0x222a6a3c4a90962 0x35266a387ff0956)) (q (w 0x1fca6a5c4650c41 0x12ac3fd4d4d8956 0x28415247fb910a 0x215a6a7c2e905c6) (w 0x21826a8c7f10956 0x354434387f10962 0x218438d86569aa3 0x5bc02584a9126e))) (q (q (w 0x64c00583630912 0x127c15d809d13ba 0x19944a489b0813b 0x188c27f8339085e) (w 0x1a1432b886310ba 0xe9c25488610cfe 0x201c04e80ff0062 0x5dc0b888570fae)) (q (w 0xb940d481b7036a 0x127c41880db05d2 0xd3c6a88cf300b2 0x20646a88179061a) (w 0x81c127403186a6 0x307c60b860c813b 0x764128434f88a6 0x17e4127448983be)))))) (q (q (q (q (q (w 0x22ba38dcabf0096 0xcaa4eec36107a2 0xdc41cf4c178526 0x150c1a884d29aa7) (w 0x12721a8c67b0762 0x150c22985631382 0x80c59a49c18cf6 0x279a6aac32b065a)) (q (w 0x20ca6abc4e509ba 0x1a626acc83d0842 0x16a6adc70f00da 0x724007405b8092) (w 0x7262928750801f 0x307a3a8c5291999 0x148c3ac4c1f8a42 0x2dbe2928b6e8eb3))) (q (q (w 0x2aba59dc52b1675 0x14944844aaf8a46 0x2eb62918bac9213 0x2fd25dec5291779) (w 0x14845aa4bf58a52 0x2eee0038bba96ab 0x1f2a5e3c4ab178d 0x148c3bb47cb8a46)) (q (w 0x231e29488c68eef 0x309a4dcc5211371 0x14a44e24c278a42 0x1c7e293871e938b) (w 0x1d1a3bfc5270efd 0x1c07447478a56 0x146c5b240e581ca 0xd4e1a9890881d3)))) (q (q (q (w 0x2fd2484c5211841 0x14746684b6586ae 0x2c0e28e8b0297eb 0x1e92610c0091909) (w 0x14844dd47a58a46 0x30a62938c289377 0x336a642c5211a81 0x1ac2034ccd8a4e)) (q (w 0x334628d83710846 0x336e34986ad00f1 0x135e02684d707a1 0x191658986450c31) (w 0x4ea6a0c1b51771 0x313209dc005000e 0x139426e4d5d88a6 0x230c2a58b229abf))) (q (q (w 0xc40868ce29647 0x35862a1855e99c7 0x3186011856918c1 0x1f9a3dfc67b0f7d) (w 0x20226b1c8730846 0x1efa3e8c7d10846 0x89c10747bf8672 0x104412785a9009e)) (q (w 0x8940b980469acb 0x16541d3808906c2 0x214c21187d7049e 0x6dc0d487010826) (w 0x33dc30f8251082e 0x11e1868cf312fa 0x2a112c0df1525 0x94412781b5040e))))) (q (q (q (q (w 0x5cc3df88068e03 0x215c42984230fae 0x1a242da8d6510c6 0x105c01885fb0d02) (w 0x1efe4be830d19e6 0x11e3df8685008d 0x1efe018867b0a6d 0x359606f80a702dd)) (q (w 0x344a6b3ccf712fa 0xc2c32782c10c4a 0x349417282ed00b2 0x33cc01881b70352) (w 0x33dc4be80df061a 0xd2c3274d2590c2 0x32c417582ed053a 0x1d3445e8d671a4a))) (q (q (w 0x215c43088630f7e 0xc434486850d02 0x33dc4be80df0012 0x13ac0e0434b808e) (w 0x215c43088630202 0x1a24342868102de 0x1a1418547bf90aa 0x1efa692cb4b00b2)) (q (w 0x644692885f14a2 0x94412781a9041e 0x24003830d19e6 0xd2c67b897d01be) (w 0xb94052816e8697 0x29460b7897c8f7f 0x1a24692c39f10ad 0xc41b88a51016e)))) (q (q (q (w 0x12c0db8859008e 0x93c12881b50016 0xc34679834b19ee 0x104465c8414808f) (w 0x2944023885294a3 0x6dc0da800b009e 0x33cc1a58251049e 0xb92023ccf7061a)) (q (w 0xdc444b434b8572 0x19ec6164d6790e6 0x15e61ed8578985b 0xbaa6b4c175100d) (w 0x1c026b5c0df053a 0x186c30c854d1aca 0x2a6b2c251036e 0xa7455841fb83f6))) (q (q (w 0x2d2c0fd4ab18522 0x359431d86530326 0x6a40da824f1562 0xc344be8cf304a2) (w 0x248453b41fb99ee 0x218c2db85a09acb 0x35be05b839e9adb 0x7f40c94d718062)) (q (w 0xd44172885b05fa 0x2c42a80a508a6 0x5bc080804b12e2 0x6d40d4819512fa) (w 0x33dc0db885906e2 0x216a1a8c30d19e6 0x126c380873314be 0xdc41a880b701be))))))) (q (q (q (q (q (q (w 0x217c4be80310cf6 0x21640ca824f03f6 0x33cc67b8251036e 0x27741c241fb861a) (w 0x64c0fe835198b6 0x2c05282e505fa 0x25f40b7804b12e2 0x33dc0da81a9036e)) (q (w 0x1a3a380c30d19e6 0x37c0058a5f809e 0x25f40fd88530e02 0x9440da81b7049e) (w 0x7ee1868cf319ee 0x93a380c4ed19c5 0x9440da89ad935a 0x14fc42b4ce3814a))) (q (q (w 0x104c20b8b3d1ae7 0x15841b4837110a6 0x1e9c3d788b3129e 0xbb442c85770ca2) (w 0xbac172819514e6 0x217467188610062 0xc3467981fb008e 0x93a3d7ccf712fa)) (q (w 0x37c4d64ce38096 0x25f467b87af01c2 0x270a3d7c30d19e6 0xdc452249ad8cf6) (w 0x15dc4d683691387 0x6540db804f10b2 0x37c0058251049e 0x33dc01880b701c2)))) (q (q (q (w 0x21841868cf312fa 0x5bc0fd804710ba 0x165a023c97d0f5e 0x27220fdc56f172a) (w 0x126a3d7c57506d2 0x19ec1b8857713f2 0x29162108d5293f3 0xbe636586f505f1)) (q (w 0x1bd644b85771149 0x82a6bac6150a9d 0x35de2d785ad009e 0x2a6bcc36f1559) (w 0x2f3a6bdccb1036a 0x21540868bcf89da 0x5cc4038d7b078e 0x33dc018867b044a))) (q (q (w 0x9840c9897d10a6 0xeac023890504ca 0x35f616e8252844b 0x104455f804f02de) (w 0xc340708ce09aff 0x217a670c97d19ee 0x29c42a861b0e02 0x5cc0b78807025e)) (q (w 0x35fc670800b01be 0x89417e82b70582 0x99413084110326 0x33dc4be87d710a6) (w 0x10bc2108905008e 0xf1462a4225882e 0x1c06005813f036a 0x6446bfc6870615))))) (q (q (q (q (w 0xb9417581d504e6 0x5e40ba8701014a 0x215c2088a0d02de 0xc343eb842510a6) (w 0x1774482804719ee 0x215a380c225082e 0x8943808d8182f6 0x6544e889ac8e03)) (q (w 0x272c12980b710b2 0x2afc1b4804f02de 0x109442984130822 0xc442b817b0fae) (w 0x2414112841719ee 0x109443342258e02 0x8459a47018fba 0x896112897c935b))) (q (q (w 0x176a6c1c28f05c5 0x22fa6c2c5af1986 0x89402382550062 0x9540188788917f) (w 0x3f23c4c225008e 0x33dc186800b036a 0x253c6b24d87920a 0x1f5c018867b0f1e)) (q (w 0xbf40c9890504c2 0x1e3e02381db19ee 0x216c2d8804d02dd 0x95433f886314aa) (w 0x8846c3822d044a 0x76c67b82fd0326 0x35f43c7897d008e 0xbf40c98221120a)))) (q (q (q (w 0x1e3e02381db19ee 0x31f218dc31b0ae5 0x37c0b7811b0d0e 0xbf40c982610f1e) (w 0x11c67b81db10c2 0x2eaa3c7c97d120a 0xf243474bab81be 0x28343df4c7d800a)) (q (w 0x19fc4f547bf9af6 0xf242d88411045a 0x218a6b2c00514be 0x335c2db81570cd6) (w 0x27b42238bed0166 0xc433d88570312 0x1efc00485dd04aa 0x33dc482816f01b6))) (q (q (w 0x11c04387d712fa 0x9cc0c882290a7e 0x1242ee8047010e 0x25f43df83bf009a) (w 0x29da66bccf7120a 0x335c2098369073e 0x1a3c026816f016e 0x297c5198d6510b6)) (q (w 0xc442987bf000a 0x1774482804719ee 0x28ba66bc97d044a 0x1d644d9878514aa) (w 0x3596112804704aa 0x22ac48485790bd1 0x1d3c4d989770d3e 0x218c27585310e92)))))) (q (q (q (q (q (w 0x19ec343867f10ae 0x89402382550062 0x81c658453186e2 0x359429845798492) (w 0x14c642a855319ae 0x77c4b98c071391 0x15442d38ab10eea 0xfe41d8831b0a82)) (q (w 0x6dc02380310cf6 0x79442d890519ee 0xda46b88a769157 0x13c4558853082a) (w 0x2dc0708a791396 0x6dc0a982e31962 0x33dc42a853110b2 0x14c64be8225120a))) (q (q (w 0x1efc455c1331951 0x18542714c0790a6 0x354c53b4cd78aa2 0x2dc66b831b10b2) (w 0x12c17482e3000a 0xc341248a15009e 0x301c1fc82250062 0x11c482897d0a62)) (q (w 0x166c2b14a1599ee 0x1c843b285e90806 0x2dc24d87330d3e 0x4cc129816f032a) (w 0x11c12a80310cf6 0xdc44be8225120a 0x335e06f816e8b37 0x35ea6b2c00b12e2)))) (q (q (q (w 0x21626becd65000e 0x301c50a89cb0b36 0x241467b85311afa 0x17a2cdc85b12fa) (w 0x137c115808507ea 0x166c1e5857900a2 0x21842988d7d0266 0x25f4482804719ee)) (q (w 0x307c43a405f8f1e 0xec426940859112 0x35ec02689c28457 0x275c1b4816f1756) (w 0x15dc2f587851166 0x54c1748859032a 0x2414023825519ee 0xfd602f897d044a))) (q (q (w 0x15dc17581b710b1 0x76c1858789056e 0x33dc1fa82ed00b2 0x17c3238905008e) (w 0x215c1b4839e87eb 0x21640bd89c90a63 0x6442ba857704e6 0xbb40ed830b0f12)) (q (w 0x8942ee80470062 0x36c02f8647016e 0x25f467b83f5120a 0x2ac42a881fa8af3) (w 0x1e2634188568b37 0x2954490878f90c6 0x1ccc4bb869f0e92 0x1f5c4e483690936))))) (q (q (q (q (w 0x19ec2cd826503be 0x177402382550062 0x15e417180b7044a 0x216c02f864704a6) (w 0x37c070800b14f2 0x241467b897d07ea 0xdc436987848af3 0x297c2bb88530bd6)) (q (w 0x19ec129857910b2 0x89402382550062 0x2c482805f016e 0x33dc1fa80df01c2) (w 0x187442f457992fa 0x157c22485ff0a82 0x1e144bb88b30932 0x22fc2bb86230bd6))) (q (q (w 0x6540db82df10b2 0x954018867b0af2 0x17c1128905008e 0x17e67b83f5016e) (w 0xbf41758ce11415 0x64c67b8cb1056e 0x17c42e826704c6 0x1042112c047120a)) (q (w 0x15bc1fac31b0bee 0xda46b888568af3 0x104420a8417087e 0x894129804f10ba) (w 0x241467b81b700be 0x139468588568b37 0x138c26f86890892 0x28b42d383b110aa)))) (q (q (q (w 0x19ec1b4849b0e66 0x214c02f885d0062 0x22fe1d885a68da7 0x216c36985f51391) (w 0x15e42a081e514f2 0xbac2cd80b7009e 0x99c1318193056e 0x89400282530096)) (q (w 0x241402f885d036e 0xa441718cf7008e 0x94c02785790aa2 0x64c112800514f2) (w 0x6dc42e826304ce 0x17c482804719ee 0x215c2118d528af3 0x9a43eb80310d12))) (q (q (w 0x11c482805f10ba 0x286c2bc88590b37 0x217452888530da7 0x214a4e1c57900be) (w 0x5bc05b83c90b36 0x34922cdc57910b2 0x21740188417087e 0xd8c6a54a1580be)) (q (w 0x270442f8a150e1a 0x1c3642a890519ee 0x112442f86410c39 0x1d244bb8499183e) (w 0x10fc21a88570a6e 0x1c341b48413082e 0x1b4c42983c710aa 0x1534129819505be)))))))) (q (q (q (q (q (q (q (w 0x28342cd804f10b6 0x270c0b780b701be 0x216467b80310cf6 0x99c13181930af2) (w 0x11c482805f10ba 0x215458788068b37 0x2c42b812f0236 0xeac0268417087e)) (q (w 0x17c42e84150826 0x32e230ec59b0202 0x187402f885d0af2 0x1b4e33d8bce8c3b) (w 0x46c42a88070c3e 0x104400583ab025e 0xc4429861d157e 0x166c080805f10ba))) (q (q (w 0x1c3634088628c3b 0x217401889bb09ea 0x1a240c4403180be 0x2d2c02c811b1383) (w 0x201c1b8803110be 0x2c097811b10aa 0x9a42bc885919ee 0x11c482805f10ba)) (q (w 0x270e30e859b0202 0xa4417280591381 0x98c0c9826919ee 0x241402f885d04ce) (w 0xdc40184047808e 0x2154403804710be 0x21644e18133023a 0x18742cd81010af2)))) (q (q (q (w 0x218a018c59b02da 0x6d4112404789d6 0x241467b8031000a 0x27c09e403192fa) (w 0x8961f485d880bf 0x15e60b183b1137d 0x23b22cdc1230655 0xa6c677461d85ee)) (q (w 0x42427a8b5491db 0x242e4858082920b 0x20fa4bec28d0325 0x15dc32649bf8c4a) (w 0x4dc5ab832a9383 0x285605386209387 0x294608281030d31 0x2c325aac12b09bd))) (q (q (w 0x2afc1984b0d8cf6 0x25f41a1832c96af 0x2f3e134824e9757 0xcc2603c9cb0a9d) (w 0xa341934bab9756 0x48c1934cb9867e 0x33de04f833099c3 0xa6c5d9801f05c9)) (q (w 0x6bc4be82e49a4b 0xc1c4ea4d4b803e 0x19ee33d8ad89aa7 0x2d0256cc42514a9) (w 0x12c460f4b4189ea 0x32e60938cb89ae3 0x2ed26beca310651 0x8b42d74bb58682))))) (q (q (q (q (w 0xeac2714d879b0a 0x362e0db82e29b13 0x10426c6c4491abd 0x6c44be4d8f809e) (w 0xc6a6c8c2e505d2 0x1ee437e4d938362 0x133c68886648f73 0x23743a087b71a23)) (q (w 0x15dc2af4d9591ae 0x14cc4a486fc9b2f 0x36661b8881a9293 0x13326cdc28105a1) (w 0xbf468044cd85a6 0x26b64d682e29a03 0x2b226cec3410655 0x1c8c2044b299652))) (q (q (w 0x6a41744d9f91ae 0x368e0fc8c669b43 0x3696434819f1065 0x369e43383b110e9) (w 0x36a641781ef1075 0x201264ec0311939 0x3043f64dab8212 0x326c33e4dad81a2)) (q (w 0x36be03383529937 0x2356581807711a9 0xb526d8c0310f91 0x41c5ea4db381a2) (w 0x122e018848a97ab 0x8242d98d750661 0xc22597cb2f0272 0x16ac54743098402)))) (q (q (q (w 0x4dc60084630662 0x23b43298ac89803 0x36d6329861a9aeb 0x36de2d785ef1b0d) (w 0xb926dcc27f05ad 0x32d26ddc29d196a 0xfdc2ed4cb5966a 0x71c158818a87ef)) (q (w 0x36fe03b81689b7b 0x2062042c7350109 0x22a442e4dc186b2 0x37162db8d2c9b87) (w 0x29b26e3c29b0c35 0x10944e64a6d8322 0x45c03381669b93 0x373627b87069b97))) (q (q (w 0x36126e7c29f17a5 0x13dc38742118422 0xf2c2d94dd189f6 0x2b5e25b8ad69ba7) (w 0x151a6e6c4fb1b99 0x6e45934dd58eb6 0x37661c8864a9baf 0x305a6edc58918b1)) (q (w 0x5c0d24c178246 0x377e24481fa9bbb 0xbbc34d4de18ade 0x80c6be4de385e2) (w 0x250c0db8dde9afb 0x3796091800a9bbf 0x28aa6f3c97d05c5 0x28b42d04de988c6)))))) (q (q (q (q (q (w 0x37b627585349bd7 0x2cba6f7c3c518ad 0x6d41284b2f8796 0x37ce169830a9be3) (w 0x2c026fac1130d19 0xc446e4df7878a 0x34c60d68d309bf3 0x37ee2db8deb1b61)) (q (w 0x37f63108b1308c9 0x1676333859d09a1 0x34464c689b71a21 0x37b26ffc43315c1) (w 0x3343464ded885e 0x441c7896c9c03 0xf8401c8479011a 0x59429985350cca))) (q (q (w 0x1edc0a6814b02ce 0x1bdc35d86a1129e 0x41c27f83170df6 0xe628f80310672) (w 0xc408b84eb12a1 0x11c431a408d8a3e 0x536140848a8297 0xf864578c970821)) (q (w 0x11c61788197059d 0x18d6123815b05ad 0x179a35dc10f1be9 0x1aec34a46f78b6e) (w 0xcdc0ce8197192f 0x2bd418a8cbb0c6a 0x19f435186f31302 0xbc45004df58062)))) (q (q (q (w 0x38060638e009c07 0x1992702c5490abd 0x7bc51e4e0789d6 0x52c3064a3d8062) (w 0x52e3d185450c12 0x1e8e039806d0d2d 0xc6a0a5c75d0295 0x12c1cc4e098a96)) (q (w 0x7f42d84e0b8b66 0x88411685b09c1b 0x38460f783149c1f 0xee41b6841d0805) (w 0x9421b6c7190e1e 0x150c3064e13836e 0x385e06b800a9c2b 0x2dea58ec1e31639))) (q (q (w 0x386e2a58e198522 0x103a3c0c7810b91 0x1dcc2d34e1d8756 0xb8a70fc54315ca) (w 0x2f4a710c2b9057e 0x6a46a74bd3853a 0x38965fb85a29c47 0xc42758a891b95)) (q (w 0x332e66588629513 0xa2a6e5caeb1069 0x13ac43f428b952a 0x80c5d24a95914a) (w 0x12a42118870974b 0xd32713c5330a6a 0x38a619583310446 0x1ade34986b70231))))) (q (q (q (q (w 0x1caa715c25504a1 0x26422d81190d72 0x1ae6128882c8233 0x38b612a81950476) (w 0x2872145c0970515 0xbc07f4e2f86e2 0xcb463a8330805f 0x10741cf4e31840a)) (q (w 0x236a719c36b094e 0x38d640c882d19b2 0x389c29984a90fc9 0x204c3e889249c4f) (w 0x22946b189248fa3 0x1f4671387d109fe 0x1a743ec84210fc5 0x1f660848a8a8d3b))) (q (q (w 0x1fc2492c58d0ae1 0x108c4324a8b8956 0x389e299853709d6 0x7e471bc261049d) (w 0x292e52587f09c73 0x1faa6e5cdcb1081 0x333a71dcdad018a 0x3046df4e3d8402)) (q (w 0x39060d482509c7f 0x123c2674e4384ca 0x2f942d64e458e82 0xf5c0398d5a9c8f) (w 0x1344634845908da 0x26dc1c786c9099e 0x2b944cd867d1532 0x1d2222cc10909da)))) (q (q (q (w 0x6cc5ca426f84de 0x9ac13681929ab7 0x9b62548ad084d7 0x2a6446b8e4511b1) (w 0x1f6627687d895a3 0x236439a84c50931 0x2e0a262c8d71532 0x1f5a5c1c04f0b52)) (q (w 0x2182722c85300d6 0x1f0442a4e498952 0x13ac3ed4e4b9032 0x34bc4144e4d8fce) (w 0x13f427c870e9a5f 0x2b4608b8ad089fb 0x1b960cf86e51989 0x353a245c2750915))) (q (q (w 0x34441a4e4f8362 0x394e088896c9ca3 0x171272ac6a118d1 0xf7e330866507be) (w 0x266c4db83d709a1 0x33e22e2c4e915ca 0x33e601680dd0376 0x395e00280070279)) (q (w 0x39660c9897d1b39 0x20ba15ec2bd0325 0x1b447024e5b822e 0x166e14c859a9c0b) (w 0x1e8c62280c911b1 0x15042b14e5d80e6 0x398619f81929cbf 0x398e43585b710d9))))))) (q (q (q (q (q (q (w 0x13a4732c4e70e1d 0x227427588789ccf 0xda45e58ace9cd3 0x2f2e4a38806959f) (w 0x17461b385d11c8d 0x25b2270c44909c1 0x7bc5854e47889a 0x2c2e13a829b1086)) (q (w 0x35e624c8d790935 0x1e84387857d1621 0x2a6472e869909ce 0x1b46bc80c915d6) (w 0x23743d384a900e6 0x2a623d0c7c712e6 0x1e8625487a109d2 0x201a588c1ef1655))) (q (q (w 0x4e41984b2b89da 0x4541da84d29cbb 0x257e4af86609cd7 0x3582736c2210325) (w 0x13243064e6f833e 0x21441a988289ce3 0x39d63db8a429ce7 0x131273bc7410391)) (q (w 0x2ad2262c4ab0182 0x224255ace3f0842 0x2ad44e28e7986e2 0x12e443849c580ee) (w 0x16043934ab58fe6 0x160612f85eb048a 0x108c3f284b90f9d 0x14d62998535156a)))) (q (q (q (w 0x3ce36486b301e5 0x2de23e7c1730fad 0x2292113cc41044e 0x2a623f2c8010972) (w 0x20a255ac52d13ce 0x21ca71fc8011c7e 0x358a73dc80909fe 0x39f629b853309d6)) (q (w 0x1f9629a84eb0fc9 0x39f273fc4ab1001 0x38fc43947e58fca 0x3a0625587f89c7f) (w 0x199a741ce6310e5 0x2f9a333c8731cc6 0x12ac4e24e85878a 0x22f423b8c08938b))) (q (q (w 0x15dc47b842b07ba 0x3a1e4728a990f8e 0x389a744c6c31555 0x1f94726888113ea) (w 0x39cc44045358a6a 0x214408b88808fcb 0x389e6a2841293eb 0x16ca727c18f1c9d)) (q (w 0x15dc46f4e738412 0x3a3612c818a9d17 0x108429b8ccd0e91 0x2a4e06b8a92999b) (w 0x288a2c0c0170b01 0x8c0df4a238aee 0x3a462db802a9d1f 0x914089810f0b01))))) (q (q (q (q (w 0x97c21788db02ce 0x288c46b86a100ce 0x237433e87851302 0x288e12f8c1a8b03) (w 0x202e55b8aab1015 0xeac60dc1ef1475 0x3a562db87c49d27 0x15ba35bc4570d6d)) (q (w 0x1ff274bc1b103be 0x104c34e47fd8956 0x12ac3f44e99882e 0x2c0dd8cb08fd3) (w 0x135e1f384d69d37 0x370a119c23307ed 0xcfc60b43f7846e 0x370e1638e3a982f))) (q (q (w 0xc6218bc031062d 0xc418e43198062 0xc560188314863b 0x1e321adc03106b5) (w 0xc4491478d8062 0x149e2938cc49247 0x39aa662c52319f9 0x28445b4cfd8a4a)) (q (w 0x2ca61468b28916f 0x2b5a5eac35717a9 0xa7c6004ad78a3a 0x32d60038cb49803) (w 0xd2a6f6c5191bd9 0x1464544434b857e 0x25d629489749513 0x2bd24bfc35512fd)))) (q (q (q (w 0x147c4a84af58062 0x235628e88d48a3f 0x33223ecc5190fb1 0xc43dd49518a56) (w 0x1cc628c87308f77 0x367a5aec03116b9 0x14ac3634cc98a46 0x14a62948b3e8a57)) (q (w 0x18d228dc51b0fa1 0x14846bc463586b2 0x116628c84588d8f 0x366a28cc3571b65) (w 0xd5423847d18062 0x2cc61ab8b3088e3 0x3842291c5231a51 0xc45884b3f8062))) (q (q (w 0xd3e290834e9623 0x2542290c35911a9 0xd5437248d586b2 0xdb628e836c8dcb) (w 0x2ec228ec5251615 0x33fc233847d06ca 0x14962bb8a2288fb 0x12524a8c5b71109)) (q (w 0x1e545ac4b0b96ce 0x36644104b59936e 0x2ec630285a696cf 0x34aa694c3691441) (w 0xdc443b4d798892 0x33ea6ccc49b183e 0x16dc6e289331262 0x33ee21285269267)))))) (q (q (q (q (q (w 0x268a6c2c2311b09 0xa6400549a38352 0x367e0db81fa9b37 0x1baa6d9c4a9108d) (w 0x12a444640038006 0x29543af85628dd7 0x104420a841706d2 0x15e608485788ebf)) (q (w 0xc5a708c18f1c45 0x69a711c339020e 0x1b2c37486d50002 0x91c10c82ab038a) (w 0x7bc4918b110632 0x1b04362895912ca 0x36cc4274001822e 0x1b2e276887e8433))) (q (q (w 0x1ba64108ab7101d 0x38c427c09f1aa9 0x217429287d69623 0x612292c82d10b2) (w 0x6fa6d9c08900aa 0xd0c19341bf83ae 0x38ee594864483af 0x39ae14d8ad30a9a)) (q (w 0x3a7614d87ad13fd 0x16c4208822d13d5 0x3a7e10383c9049e 0x2f32750c0db1355) (w 0x3a8e06b89e512ce 0x2b8e2758ae31c0d 0x2caa752c52d0d15 0x3a9e05b873102e6)))) (q (q (q (w 0x1eb614c87ad1799 0x32aa754c16f13a9 0x2c42a8a4512c6 0x3aa405b80df1d4e) (w 0x268442f88590a4a 0x137a292c4a913aa 0x13c5648dfd0cea 0x2b4c19583310a9a)) (q (w 0x37c00581310ceb 0x2754292829b1d3a 0x28cc4be45259d4a 0x80c6aa8331068a) (w 0x22cc59b82529d53 0x216c33d85430e92 0x201c42a85b309da 0x3aa40938139009a))) (q (q (w 0x94233dc5770406 0x6a41718b3783b6 0x27c6ce833119ce 0x19ee33d800b166a) (w 0x3aa619683451cb1 0x3aae4038d5d10a9 0x3aa408081270272 0x214a756c2031466)) (q (w 0xda420b84210826 0x65417688e71196 0x2c14c8bcd05ca 0x1fc42bb867b1d5a) (w 0x232e27687308cf7 0x28cc347804d1d51 0x2cdc17048e790a6 0x36746734b378352))))) (q (q (q (q (w 0x48c7554ead8662 0x3aae7568101026e 0x239a33dc67b10b1 0x35c0058a450406) (w 0x9ba473c859016e 0x13b442d85330a86 0x13440388550b66 0x6a475481270272)) (q (w 0x9be1748203032a 0xa6417081a91d55 0x2164473826f0016 0x166c005426f80b2) (w 0x19ea2cdc347174a 0x12a442c857704de 0x31e2137c54f10be 0x19ee10189a50262))) (q (q (w 0x19ec00580df1865 0x6a41838bb28cf7 0x245c1a083450326 0x19b465a4a458406) (w 0x18fc6e34b119622 0x2cdc756830b014e 0x29140058b111226 0xb9233dc29b0cf6)) (q (w 0xa6c33d805911ce 0x3a94292826f0952 0x9be42e80311086 0xf1c292c74510a5) (w 0x217c46588551956 0x19d614d86748cf7 0x2c0b988070cf6 0x239e05b89a101be)))) (q (q (q (w 0x4e440387d910a9 0x290442a47d9824e 0x2e5c4e284c510a6 0x2414c809f0146) (w 0x1f5c473881901c6 0x12e442c85771446 0x36ca473c82d0fe2 0x29a420b8adb037e)) (q (w 0x1f5c2968e8b11ca 0x12e442c85771446 0x2c4d5882d0fe2 0x116442a41bf91ce) (w 0x49c09c8459900e 0xf1433b8c56938b 0x215409b8b970656 0x214c4d58819098a))) (q (q (w 0x6fc0048299199a 0x20b44738e9d0a9e 0x1fc425c88590aee 0x19de0be8806837f) (w 0x1f6433a867b8cf6 0x1f6605b80d70016 0x189c5c6842b0e1d 0x23dc54c88e50ee6)) (q (w 0x31f442d854315ca 0x32406788530d32 0x288c3eb867b199a 0xdc42f88590aee) (w 0x1f6474e8ea30016 0x20642bb8a230fae 0x19ee42c882d1d42 0x2c09b812308b1)))))))))) (q (q (q (q (q (w 0x3a7442f867b138a 0x15dc51187d70fb2 0x20b4750881910b2 0xbe17f802e88b3) (w 0x19ee75481ff1cb1 0x3a940df84a908b1 0x2433a41bf84de 0x19d66cd832a88b3)) (q (w 0x3a1a0dfc1bf10b9 0x15dc51187d71d4e 0x265a3ecc82d10b2 0x2a64473c85309ca) (w 0x1f644cbc855199a 0x20b432c88590aee 0x9bc752852d1a92 0x265a3ecc00901c6))) (q (q (w 0x210c40c857715be 0x2c624cbc4a910b2 0x138c26f844909ca 0x1f6406d8996938b) (w 0x6fc137882d016e 0x265e2158e648fb3 0x2e429b85330d32 0x13b433b4a238972)) (q (w 0x288c3f884a90a66 0x1a843eb835300e6 0x235c2c085c50e92 0x215408b8adf11ba) (w 0xdc41688431032 0x1f64137816f058e 0x1d144734581837e 0x16043ecc4a91532)))) (q (q (q (w 0x335c005458184de 0x2b444cb853691cf 0x1cc03686990952 0x17143a486a106a6) (w 0x265e08b88dd11ae 0xeac1e28c1b10b5 0x14cc74384e509be 0x2b943b988dd0e92)) (q (w 0x265c42a84a90a4a 0x20b432c88e71032 0x2164005808b1086 0x16040df826f1d4a) (w 0x103c5f4885a8a4b 0x1d1420b885317e2 0x1d8c2bb88e51d0e 0x216432c84a90f8e))) (q (q (w 0x201a473c04d0b03 0x265c27688190236 0x3a4c42d49978116 0x265c42a88f918ae) (w 0x3a1c3a284e510a6 0x1dcc05386591532 0x239c00584a915ca 0x149442c8843105a)) (q (w 0x2174752826f037e 0x3a1c2098868837f 0x105c24d8c1f06d2 0x235c47287450e6a) (w 0x21545a684988a4b 0x2a64292873509ca 0x36c6a4865911ae 0x3a94296816f016e))))) (q (q (q (w 0x28cc0c9452584de 0xcb41a083450406 0x1aac4c948e78406 0x248403c842b09ce) (w 0x1d243a288e51532 0x442e284a911ba 0x210c56f8353022e 0x2152355c8d70d42)) (q (w 0xdc40c86ab0fb2 0x374a355c8e7046e 0x149435547d9840e 0x14960df826f1d4a) (w 0x13413785811d49 0x390c3eb45258a4a 0xa6475684a91242 0x160646e87490016))) (q (q (w 0x65407e8d830325 0x390c209836913ae 0xbb420b88530fae 0x3a2c47287451242) (w 0x1f1c3b188dd0e92 0x1aae42c800b0952 0x6fc1378ea50b02 0xa6419845818a4a)) (q (w 0x21524cbc20511cf 0x12a454c8a239656 0x149400581370246 0x9bc355858104de) (w 0xdfc525037e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,390663100894647685971235939760735902752782),(1,17531416866987303042629638),(7,1188999232510689289),(21,13577348635934797389872),(23,65288746528713412862705809),(24,516155),(25,109412682498185),(28,4612122900030191558685),(35,138544975421531),(44,12416393279),(45,111611974123661),(47,8043492070650799120522),(66,129666223386726824151810070),(70,37782510941179011878084630),(78,129204428857483),(87,73752592536779443454320793),(88,65289853396423623583121544),(114,100066162573463),(116,1540284404378034201),(121,71946372038738822674740844661039046670),(126,837765749569536138),(140,282277532887434866873424109578),(157,837756402579759239),(165,8276139231400080858977336694308914),(166,4243174508307478405146),(169,1040432681274695830),(197,222104838832168),(205,13208413748962376736809),(223,5030631862444457987391903245279326),(224,4464630033127347806234),(228,12765561280205473407007),(230,63145794036037720617211347521329856569),(235,6899884019420209848474),(253,9150666051479267508390),(264,9298240006267967193133),(268,1117015865373171770),(271,128452353101016640017219596),(274,1135037413930393772),(275,1094503917571096749),(277,104576031423285595711594522),(281,138554573168781),(282,127008760971335),(309,132503232192657),(310,4464548966684720349213),(312,95),(325,34456525915544701768908806),(345,7707625170669437038695704552898632),(350,134702188298408),(361,102816753819818),(380,2103172047373022330904),(387,101716571013289),(388,1139539913509134509),(394,1414163272303001642),(395,1414163272303001626),(396,1414163272302936090),(397,1040455772562309254),(398,1414162721943142426),(421,103916131229846),(423,4243192539750364233750),(424,8634112174271025463430),(425,1288079525166702606),(429,1751934893287653406),(431,220457719136328),(438,67797402372312750923445173886997069834),(444,846849518089057878094476066888),(449,8043735295270669844679),(460,120410416431258),(462,128108541304966),(463,436897547735842838),(466,1094503917571219657),(468,72846304000435343800713352),(470,27506161805062804009533446),(475,32039633624114613744893962),(495,7707625169460437423097580949741640),(496,8855446083207043825808),(501,104575551798932480008347677),(504,1139539913509036205),(505,9298240006267967611082),(506,596757527387959531282957123718),(507,131951059410991),(536,33853465102418673280843848),(538,132505379938511),(540,123709286916303),(549,3357681263619953197062),(556,76473524244175849056845963),(568,11437526291494759424041),(573,1094503917571219669),(574,73148646149313139567640714),(575,1103511116020621519),(577,1058466323519676623),(578,1058449279075868826),(580,15637799081),(581,806196014372839450),(607,136903761952921),(608,136354476007629),(610,3579091738696565907481),(614,842274846889312426),(619,128657693171867),(624,990912328102002771),(632,230284353173706338266110836742),(638,1837521980522823709),(640,37480131907821365445066780),(642,123709890977992),(645,139103053766856),(647,1139531116342493384),(648,121510733349021),(652,1396146674501730335),(653,106394770402106484743864417),(654,601694174053358496465805500447),(655,29319845686886377174810646),(656,34155733486838173420216342),(657,12765628834750780792858),(659,1504258905759932430),(660,15090724715874782257166),(661,355818457503318033),(664,1008915723844190230),(666,7140032177226632345236223594078302),(668,842274847224881318),(700,2170450587824128617940059114618894),(717,9334894775044410679430),(718,63145347823023719496319548222385512474),(738,3579091738697572794394),(739,61147003124512628533347499552801423432),(742,8892398125847945208020),(744,9335110971468507898056),(746,76473487157030168680571050),(777,136355885244595),(782,299606879753503323454850826265),(783,1974368),(790,29319698108434588064948238),(791,121510666330258),(794,6288294709540321106910483858055195),(798,1139545412208287850),(801,102816082665626),(802,9298276039463032750258),(819,940910601039015841510602686524),(820,9150688574425945243852),(826,6936818045460759527558),(827,10268844060),(829,9334894775043940892811),(830,28991799358),(838,213856219643910),(839,126457730384006),(840,216055242899462),(841,218254266155014),(842,213308745809960),(843,222652312666118),(844,224851335921670),(845,224853617901608),(846,1080977169931051089),(847,3481969),(848,3514655),(849,3547451),(850,309517654286876930768894509116),(852,3350797),(856,3514641),(857,3547409),(858,3547417),(859,284753412928999532792377327622),(860,11812519982),(861,1751932692720738310),(862,3547421),(863,3383583),(865,2810143),(867,846782120068758964697514983430),(868,3547423),(869,9150566911255912357917),(870,220455571390504),(871,216059672625224),(872,3187043),(873,29319808829433625991946266),(876,3350823),(877,3186987),(879,3350827),(880,3187015),(881,3468267134875634810894),(882,255044060801384146818707087374),(883,279805883901564223847603159054),(884,708171221535739103335334502422),(885,1135030259722166361),(887,168780672630856),(888,3449143),(889,3547447),(890,9298276032309361516649),(891,13577366650333239771184),(892,8707921672962785788108),(894,14020088512500852293692),(895,218258695880776),(896,8265069165717538734161),(897,3285347),(898,195168951697480),(899,222656742391880),(900,157233854013466),(901,3394610777814538117142),(902,1974396),(903,224306009833544),(904,48383209693215),(905,30830486416546749686562822),(906,921139219441970303187357958226),(909,1085481321395085451),(911,3246996296128092782662),(912,3481935),(913,3514703),(915,30829600828698431366184966),(916,186372858675272),(918,1711502556964552764),(920,4243188036700694315030),(922,3514711),(924,13356005721448725102666),(925,2842911),(928,3514715),(930,4169401061505166336062),(931,27506088018085959281655839),(936,1540279456575709215),(937,299616552525258933874585124934),(939,109412615340170),(940,12322906983029065515087),(943,4198958953514868380447751885160486),(945,3449191),(946,3481959),(952,1860046026913169450),(953,3416427),(955,32342381650910976496230442),(959,31133086837835088867278865),(960,37480832969660159670714408),(961,2842959),(964,2072672),(965,1134992874514653275),(966,11585118278274758623261),(967,1015904),(969,3383667),(970,3416435),(971,3449203),(976,20106885885986636880410150671594283023),(977,1823983689688825871),(978,3948017612972844769342),(981,13893156945),(982,69520134534379144305860742),(983,1040432130981437511),(985,1099011914909565140),(986,129758144512139),(988,37783396492988639789695036),(989,423371354281426970),(990,102816753819802),(991,828762948495466634),(992,4612122917624391122975),(993,3468402267056396288026),(994,4612208495364099768382),(995,28186492990),(996,28454928446),(997,4243215057748501323838),(998,36573880323514957748928556),(999,10671595536),(1000,11437499272096421175318),(1004,1058470171944280203),(1010,86447494243346119557873678),(1012,702645111263797276),(1015,1116994972370542650),(1021,1053965468308422745),(1022,1080947480969617497),(1029,86446239585475346231975958),(1034,100617059385479),(1045,500184299868538469886584078382),(1063,6936818041062511763590),(1107,128658296430691),(1108,95667176218673),(1109,120410416078987),(1110,14832836817),(1111,13893189833),(1112,91276186993368266130579473),(1113,3383655),(1114,9150621011627119288416),(1115,103366643605651),(1116,129206509478033),(1117,63145347976549743944811082590192361554),(1118,3449209),(1119,13355924648408021327914),(1120,8264979067335235330075),(1121,1094503917638443206),(1122,10603716663),(1123,4464481395094096912398),(1124,36574286124868480227016760),(1125,4243188036150736691222),(1126,36574286124868479958515768),(1127,1544788004408262687),(1128,13872496542763753201752),(1129,2892063),(1130,43433863667734),(1131,28723363902),(1132,423372451913875478),(1133,423372451913842702),(1134,27716730942),(1135,4464580491881910616120),(1136,29319698112933787498397718),(1137,23690199102),(1138,436900846807679038),(1139,842273747041992851),(1140,12215107647),(1141,2892091),(1142,76171477315281164759933111),(1143,4464634535077439062072),(1144,34760565381074805980643366),(1145,15101190346),(1146,990912328638914707),(1147,36574286196931022201487422),(1148,1058466873409683663),(1149,100617260548153),(1150,74962367014719950362837190),(1151,36574175493949131160223792),(1152,37783101309060161110409278),(1153,36574175471425634928410672),(1154,37783396492986986428342297),(1155,116562259992721),(1156,1540294300586934342),(1157,13614057440757258764296),(1158,129205167055014),(1159,1058448729051619463),(1160,91277699689437103546294314),(1161,1094477526137757846),(1162,1040440377856114857),(1163,1094478076094898346),(1164,13893189703),(1165,8264857502583775559738),(1166,100617260548135),(1167,108205613165563492789141574),(1168,12987016787982040104977),(1169,11142315338119512449038),(1170,1121523314097201318),(1171,1044962120431952007),(1172,1094477525801844870),(1173,123708951281809),(1174,1053958323832209555),(1175,1135043461982617785),(1176,14020088512500382261301),(1177,4237642543515028428393852329292736487647207468),(1178,309521583996834513706558095408),(1179,132502896615594),(1180,132506923163821),(1181,837771247731761298),(1182,10536878104),(1183,121504357154906),(1184,10268442652),(1185,1044962122311065775),(1186,8338468814851498491950),(1187,103914385932346),(1188,309521584070576449057588969532),(1189,37782916796577929243353117),(1190,1139513522008596634),(1191,3514721),(1192,8634085101539662078048),(1193,3383643),(1194,851283146058317978),(1195,2842939),(1196,3416379),(1197,2580767),(1198,102814874558598),(1199,1562817797959811164),(1200,1013431426891784399),(1201,120410147479630),(1202,3481903),(1203,1035929630799093894),(1204,8486326530506415587462),(1205,123709286916174),(1206,3099395317538511470598),(1207,1135043461982617789),(1208,120407194820742),(1209,3449175),(1210,396355253806817306),(1211,3383639),(1212,3088727),(1213,136355885326525),(1214,842273747646120104),(1215,3800452647788931833870),(1216,3547439),(1217,96768768712843),(1218,1040432131183337622),(1219,1117015865104736310),(1220,2892119),(1221,3579082729849252003862),(1222,3416445),(1223,1121496924475826326),(1224,1058466873409667279),(1225,213310893555784),(1226,123701299994653),(1227,8670811988390866796691),(1228,103366643826827),(1229,436900847076114494),(1230,120409073901718),(1231,842269349062525062),(1232,102815008776326),(1233,8670811988390934077609),(1234,102815008735371),(1235,12215238719),(1236,1062978718233223343),(1237,102815008735366),(1238,7342632904284292964490),(1239,1094504467595583658),(1240,193520556802128),(1241,3383631),(1242,2892111),(1243,3416411),(1244,3357703783267290365978),(1245,4243165518152600174618),(1246,1094503917571162290),(1247,9150404784419448447030),(1248,13872496542763753201720),(1249,986399381686542483),(1250,66196141802114401211973654),(1251,990912328639307915),(1252,1044962120432017583),(1253,127005875364010),(1254,37783101309054662612598832),(1255,102816082608267),(1256,15100354663),(1257,16242131027),(1258,11678236735),(1259,13208413754460270542886),(1260,8633787858466026315806),(1261,8634085096041432768608),(1262,1053962173465305226),(1263,8265123215508995563547),(1264,102816149790859),(1265,842274297670189203),(1266,842274297670213779),(1267,1135030266030686301),(1268,129206173802669),(1269,1135039063399211180),(1270,1080987070167130256),(1271,3383659),(1272,1634873192169013304),(1273,127007553347719),(1274,9298140900131283918875),(1275,1094503917571063974),(1276,299615645461891779186087362582),(1277,15435685959),(1278,8633918497494601515146),(1279,1094477526070509718),(1280,1918659564040838266886),(1281,32340684347767820887670790),(1282,13872496542212319518776),(1283,91277847263391892178780174),(1284,1612380482732572742),(1285,824246153117778054),(1286,100615985488010),(1287,37783101309053563100954672),(1288,114363102060679),(1289,13651153631026661179442),(1290,1094498966211616915),(1291,990912328639144095),(1292,1288079525166899231),(1293,10671570967),(1294,13208332681418425950255),(1295,129207784136843),(1296,129207314800838),(1297,119857237205085),(1298,931000429492393648415188647990),(1299,1139543212648317098),(1300,129205167063215),(1301,990912328639144083),(1302,3481963),(1303,2039932),(1304,12685009069),(1305,11745444009),(1306,134706416476306),(1307,132505044328583),(1308,1094477526070542490),(1309,13355960682153647882282),(1310,3948026603128125538351),(1311,986391134678106271),(1312,1058466323049865370),(1313,14020088508102268911676),(1315,1843320),(1316,123709756620954),(1317,136349642858551),(1318,15101190342),(1319,91819892490375),(1320,1841989291971141638),(1321,986404330495271062),(1322,13577366650333239574576),(1323,1103503417425625244),(1324,85770296074299),(1325,121510599155912),(1326,13208386729563971436582),(1327,1035941725225443462),(1328,1843324),(1329,113813010833543),(1330,120410617782426),(1331,1080963428250878096),(1333,124258102853734),(1334,136351858401432),(1335,102261762416683),(1336,123703447691379),(1337,1040423333815083071),(1338,1693419988129873945),(1339,2039904),(1340,129204361674891),(1341,3023201),(1342,1914089222441615402),(1343,123709756686490),(1344,101716906573991),(1345,1094498968963555482),(1346,1058466322915647686),(1347,6715398548333900587023),(1348,309514329630174494103362068497),(1349,10201342041),(1350,1288063580369010713),(1351,1094498968359362743),(1352,133056142303399),(1353,828762948898070675),(1354,9298276025712023183453),(1355,37783396492988639521259576),(1356,436900847076180030),(1357,8670983144970466771151),(1358,37783396492986988576038937),(1359,4612122917624525439038),(1360,127007620407462),(1361,1099011915513651410),(1362,8634067138824709456076),(1363,986391685037965471),(1364,7505387856700126030729720984199195),(1365,1288079525166702614),(1366,3357681261970483920902),(1367,104576695564619044209549341),(1368,73448995856160252103032966),(1369,134702725243050),(1370,76170370118752649863692350),(1371,10551960980964509982742),(1372,123153624793184),(1373,12765709902292852490266),(1374,1013413832088191132),(1375,114363102093451),(1376,29319919527921814285729866),(1377,3579082731499056414746),(1378,1139539913509396685),(1379,1139539913509298381),(1380,1099011914909311159),(1381,13577312604388663763017),(1382,3468343704314898989073),(1383,911193692718559914615343013959),(1384,29319919527921812540710943),(1385,8966176068551893532811),(1386,1085494518957400233),(1387,1585333595798102089),(1388,111225787599529898527817745),(1390,9298276039463033012434),(1391,3468397747512306556950),(1392,120410483581133),(1393,37783211944483109334614076),(1394,27918057534),(1395,4612122919274195435549),(1396,100616656593031),(1397,563003285842886718),(1398,9187487469936544645264),(1399,8966176068551625236614),(1400,56221766037669437796352171),(1401,8301854575722788700294),(1402,423370803921633306),(1403,1058459725509836934),(1404,3468267139824309649430),(1405,4464535438291236175897),(1406,113813010128967),(1407,1288079524898267165),(1408,132506252337354),(1409,1585329197751697487),(1410,896317493198766215),(1411,109413756493959),(1412,8486331036855090659496),(1413,35063091961365645698416710),(1414,12987016787981905682449),(1415,29319808793404828972982298),(1417,133605831123122),(1418,13208413754460270772294),(1419,824256049930616982),(1421,950360688727310483),(1422,1040455771153162409),(1423,1121523315976364201),(1424,1121529913046130869),(1425,8966176093294126809288),(1426,1044962122311344334),(1427,1040455772629418119),(1428,8966135536155247419546),(1430,1121496923670519958),(1431,1058472370967634059),(1432,1396146674501828639),(1433,1841989291568349190),(1434,98416425255046),(1436,224852208443402),(1437,10551893428619366842385),(1438,193522167455824),(1439,11585037196439035723823),(1440,2535581007247460636867288379924506),(1441,3099408830539973672970),(1442,133604757094499),(1443,186368428949510),(1444,134156727500883),(1445,1094475876803010707),(1446,120960977158227),(1447,227808473316528056540720521230),(1448,37783211930970660580843549),(1449,27808651554919737570050070),(1450,990912328102273181),(1451,7674777882602323132555),(1452,8458074324795659913752771180585042),(1453,227808473205825071900833038350),(1454,7708172398800109287982643586490397),(1455,55497418992198156086805039802011418694),(1456,76171292834334579537576138),(1457,9298240006267967471818),(1458,157233854013454),(1459,1035941174596657182),(1460,111225787599529900205940815),(1461,120960977551387),(1462,76171182131347190535807180),(1463,12765709898993713274909),(1464,3039579),(1465,931039717331005828323848421448),(1466,14020088509751939129436),(1467,76171477315286115515269330),(1468,1094504467595583690),(1469,1139544311555596466),(1470,12322848430735546228806),(1471,1012735900909727103666564030482),(1472,846853145309238580850943754310),(1473,130305953980587),(1474,1378133375638200343),(1475,222108463186019),(1476,1085496717980950733),(1477,6775141880085588885621298107613254),(1479,37783211944483109401722940),(1480,1058466873409224843),(1481,1058466873409495179),(1482,127008761258150),(1484,986391685037965469),(1485,12987070831177568550941),(1486,1089975025887764626),(1487,73146911988722182323912850),(1488,8929066404872709161106),(1489,1139544311555645621),(1490,846779546028187787),(1491,1058449279075721355),(1492,1089992070801252557),(1493,6899906535768945041562),(1494,12618090917005437370447),(1495,1540347077346394182),(1496,109412029908191688335450154),(1497,1094477526137757862),(1498,139100906021032),(1499,8560329705972183711912),(1500,8929061901822569136274),(1501,8929264565456209174663),(1502,1540294299177181203),(1503,1085496717980852429),(1504,1121523315976560841),(1505,990912328638898323),(1506,8929070911221921120426),(1507,436893149017923609),(1508,4280162592940142247998),(1509,103912170799132),(1510,842273746773524627),(1511,132502896590993),(1512,8966176069101918019757),(1513,1094498968963309715),(1514,86441664356074460052430873),(1515,2974049),(1516,986403230916870298),(1517,1094478076094898330),(1518,986391685037899935),(1519,73450729886136926427529384),(1520,76171255940846431783051471),(1521,1040445877025063113),(1522,1058462474557808840),(1523,8670987639222433071242),(1525,69521204522110359302250644),(1526,34156139337734042256015377),(1527,986399382491603098),(1528,129206576603275),(1529,76473708738656327737770163),(1530,12322934001327489499150),(1531,13960339531),(1532,8966176086144348250251),(1533,127006881923177),(1534,2434178864865948489930935166894132),(1535,1121529913046376658),(1536,8966176086144348250259),(1537,13893156939),(1538,1094477525197996179),(1539,1089995916675768490),(1540,7626493056676983223126425174900808),(1541,13892198471),(1542,127007486197895),(1543,990912328840200339),(1544,1094495670428213395),(1545,1044962121035997319),(1546,500916249596007452945182734355896176640080),(1547,102816485187731),(1548,130306356682952),(1550,114363102470279),(1551,1540294300586934294),(1552,8929066404873044705419),(1553,13577348635934461657136),(1554,8965964399367460831366),(1555,3394610782213591580694),(1556,32342566118351713591754831),(1557,100616522227758),(1558,37783211944479808920453149),(1559,116009685147786),(1560,8375664079363223412871),(1562,1085496716369977514),(1563,846779546028163211),(1564,1058448728715903115),(1565,139100435456054),(1566,1842004685268148230),(1567,1058448728716075162),(1568,1094503917571096746),(1569,14020088505352482938909),(1570,1824007878944710662),(1571,102816485294234),(1572,13651153631026661310546),(1573,1139531114798727325),(1574,3579078226249758515226),(1575,120407194804371),(1576,1035927981598785670),(1577,109413152407687),(1578,1053944579131490442),(1579,120960977551507),(1580,1044962122311000233),(1581,1053962173465280650),(1582,71032730812578761746538634),(1583,1094478076094660755),(1584,128106460790951),(1585,1121529913046163637),(1586,1040428282691272873),(1587,103366643761299),(1588,10551947471814895312910),(1589,1040448076048335047),(1590,1139531116342476954),(1591,120410416398475),(1592,986402131471908998),(1593,15975159617400802197518),(1594,1135011021960085660),(1595,1135011021960126620),(1596,6899906538517858304151),(1597,8966135548799832473746),(1598,129208052998283),(1599,1015928),(1600,67707520536673203482886280),(1601,14020088509751536091181),(1602,4243165518151660650518),(1603,1121493625538412688),(1604,8523413684433464967302),(1605,8892339564757392293904),(1606,1914088672081821738),(1607,1666447868322136114),(1608,1085496716839960746),(1609,31131758528153741401669642),(1610,129206173147179),(1611,17833574498879822037737478),(1612,1878064824006098994),(1613,3468267135425726201894),(1614,11437499272096421175334),(1615,76171182131347190535766170),(1616,76171182131347188388020378),(1617,120410684514451),(1618,1040455769877831815),(1619,1657439569421631536),(1620,120410416038027),(1621,73148092670419289255329931),(1622,100065759912075),(1623,13892198475),(1624,828762947891486858),(1625,133055739748498),(1626,1099011909875818634),(1627,1121528813870399654),(1628,6899906541816393212043),(1629,11585118260682304167978),(1630,6899906538517589876886),(1631,1094503917638443174),(1632,9335174031210079281335),(1633,129207784546474),(1634,12322906976431257542726),(1635,13577312602188029493265),(1636,3357663246472329019406),(1637,1135026959375073342),(1639,1085496717980573866),(1640,12322888965331215573009),(1641,113257281757265),(1642,13577731441903123890273),(1643,100615985512595),(1644,113260301246479),(1645,23575750664013640577925126),(1646,164378196393990),(1647,17531121683048928624328710),(1648,6936818042713054355603),(1649,96768768565387),(1650,846779545692659851),(1651,842272098110234792),(1652,102815008759955),(1653,93469629726783),(1654,824256600088977543),(1655,9298276039463032791218),(1656,264948488215860274008162517009),(1657,12483674175),(1658,6862999539571422969994),(1659,842270998262898835),(1660,8523328107792261324935),(1661,12322934004626023915534),(1662,12765628834200420605963),(1663,8634062630277010899082),(1664,136901614297260),(1665,842274846687953050),(1666,1135026963334570077),(1667,927841585709244470),(1668,8486321992267675230262),(1669,3579082729849386164246),(1670,1139513522210095274),(1671,1058470170803527855),(1672,8458366497383650343857979038072858),(1673,134154512908402),(1674,8633787863964255625246),(1675,127005405601927),(1676,96768768680071),(1677,96768768532615),(1678,130304208887976),(1679,1085466478122492072),(1680,132503232192687),(1681,1085496717980590253),(1682,1094477526137757831),(1683,7490215850328657715346),(1684,129207314800711),(1685,990912328639144093),(1686,13355929156955920621615),(1687,9298140884736309698590),(1688,1121523315976298665),(1689,614090803558139179633424580776),(1690,5030631863957386563715866889134251),(1691,127008761045161),(1692,8966135553748842905754),(1693,76171477315281164491440278),(1694,981901830581215370),(1695,129207314809039),(1696,73146875099735434166681735),(1697,1116992773347287094),(1698,1117024664621293736),(1699,123155503849561),(1700,136354475475033),(1701,6899911046515666509959),(1702,927825092632322126),(1703,8929061902373466046630),(1704,1245273),(1705,833259400894595135),(1706,6936818041062713122950),(1707,9298167934925336166493),(1708,8855364996965891448886),(1709,1040455772226789511),(1710,4243188036150736691226),(1711,120410617364573),(1712,13208386729564038815782),(1713,9298086833846011830353),(1714,986388934379520134),(1715,1135033563760001095),(1716,15100796956),(1717,1094475325906346131),(1718,13356577678601401155626),(1719,680096875953127494),(1720,12618117945200270843926),(1721,1712224),(1722,9298253512116429856951),(1723,8707921672960638042284),(1724,990912327095394387),(1725,6789226074074862731402),(1726,842270998598623371),(1727,1013411633064902808),(1728,10671497312),(1729,828762948898177171),(1730,76171182140359338062487722),(1731,9298240006267967250602),(1732,120410617364555),(1733,1040432681274720431),(1734,120406858768467),(1735,114363102224523),(1736,8523238036351483216022),(1737,8523413688831578546310),(1738,4929066278123741773621262914387994),(1739,13208413754460270772262),(1740,846820508149126330986011418646),(1741,842273747645841542),(1742,1139513522210095258),(1743,74962256293718160435437736),(1744,828762948495548566),(1745,846779546028318867),(1746,8486430115490425069607),(1747,8265123242997524987979),(1748,8633913996085943459883),(1749,6862891406993494630427),(1750,100065758928919),(1751,10551947470166701629457),(1752,28454928443),(1754,1121529911972405426),(1755,1135036313881682090),(1756,93694038682141518159069203),(1757,1099011912090706067),(1758,1819518574713471015),(1759,86441664446150301964296214),(1760,10603716655),(1761,86871619592215),(1762,109412398870107956040917039),(1763,1099011913835569335),(1764,309519165923775795572653817873),(1765,76170370235846239772459062),(1766,1824026575072108616),(1767,1094498968963342483),(1768,1837537373954220104),(1770,222109000056931),(1771,1040455772629491847),(1772,13872496542762075299913),(1773,1085494518957334697),(1774,10847144907794660253719),(1775,9150666051479267631279),(1776,9150666051479267565734),(1777,1842038771873669164),(1778,842259452384067718),(1779,6899911046515666518182),(1780,1094495670428459155),(1781,1914089222441812010),(1782,12987070839973862924305),(1783,1058466873409659027),(1784,100617126535303),(1785,9150427335406491336856),(1786,309513421755069538678564274207),(1787,1085496717913841871),(1788,27716730939),(1789,37783101309056862575353898),(1790,1094498968896159890),(1791,123709756661965),(1792,1751930493697449994),(1793,299598718729367594470465421318),(1794,117581244339748101895807014),(1795,14020088509750865256508),(1796,8966176092742692946054),(1797,8670987648569691422859),(1798,1062978718233125037),(1799,129206173704365),(1800,8929061902373466005673),(1801,127005875372207),(1802,13651108587333000773682),(1803,824242854582894726),(1804,1139544311555612853),(1805,9335147005214604058805),(1806,114363102445643),(1807,34760565381074806249078826),(1808,103916131229862),(1809,11585118260681968443421),(1810,13356379571894910541866),(1811,9150666052577504313512),(1812,9298001285247925452954),(1813,11745411121),(1814,3288653839),(1815,13208332681419029930031),(1816,76170997447705630625464474),(1817,53331616145430),(1818,7600842271571225067542),(1819,96218878656657),(1820,102816082665617),(1821,623996742166783301713237786778),(1822,1085496717980688557),(1823,5801393130689687138803477132066863),(1824,100617126535337),(1825,100617059377297),(1826,113259361722383),(1827,34759679815749979865169926),(1828,16643792985),(1829,8043492053604475994174),(1830,9298140877039728304144),(1831,8929264565456276480169),(1832,981884780364947479),(1833,225330477396380492665574211590),(1834,15827716276895827075086),(1835,981871590655615111),(1837,6863008500583537827867),(1838,986391134678106251),(1839,1612413468081176614),(1840,851283145454321821),(1841,8855491110951476633678),(1843,1837521980522979400),(1844,9298212975316300472413),(1845,623996742166801316111747072139),(1846,98967926169768),(1847,108203104088588605979025455),(1848,111829881506892948152139803),(1849,1058470170803527819),(1850,15200680128819680215100),(1851,15827720796441258975263),(1852,1080990361922953287),(1853,9298086840441269624910),(1854,871585957584250565214289485912),(1855,1134990677303369817),(1856,1035911484024823897),(1857,9298240005716868702286),(1858,71032730817082911062605962),(1859,2515318406800869481697668827381822),(1860,1544784703926820886),(1861,36574175471425635465281592),(1862,14905478146905801613352),(1863,1035937327380496551),(1864,111225787635561995961163824),(1866,37783212016547850399481918),(1867,1040455771018895529),(1868,1080972771884539985),(1869,8523224525001234464906),(1870,73450729886136376067539078),(1871,9298240006266692165771),(1873,69520134534379144507187334),(1878,9334894772295631700122)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19d2137c51309b9 0x8ac4294525868e 0x2172115c85b10aa 0xfc1db41bf837e) (w 0x6fe0df88608b03 0x232a355c4591cd5 0x286e42a885f1436 0x9d42758947064d)) (q (w 0x13c05b834f0e62 0x2916186868f02de 0x27ec21183b10e3d 0x21642a18a4510a6) (w 0x29160b987d708a6 0x251c1d584eb0d49 0x2e9c2d985b50666 0x29a618682090b5e))) (q (q (w 0x201c5348a4510b5 0x215422984a91436 0x39f250dc54f10be 0x291646e87490d02) (w 0x29a60b7804f18f1 0x286e40c86ab1435 0x201c25481091ab9 0x9b44034adb90be)) (q (w 0x2c463558ada84db 0x14cc34c836f1ccd 0x307c06780c91212 0x1cd442c885f0952) (w 0xdbc4b64b19929e 0x307c48480cf0192 0xdbc34088a286df 0x13a42738aeb0e6a)))) (q (q (q (w 0xdbe46b894f0a66 0x33c064838912d9 0xdbc4498c1f1212 0x13a427388e50e6a) (w 0x12a446b894f0a66 0xdbe0ac803713aa 0x150c431879b1891 0x216c2cd8b1908a6)) (q (w 0x6fc1b7885910be 0x38fa1b7c6ab006e 0x1a845758a4502fa 0x275441684a911ae) (w 0x99c127459b82b2 0x333c65c81930b36 0xdbc1048a2718fa 0x153c50d81bf1622))) (q (q (w 0x93a1b7c8550d56 0x2d643a5459b9b6e 0x12a422986250a66 0x1aae42f885b10c6) (w 0x275400580df0f59 0x218c2548aea8f37 0x286e2298e149127 0x1e6c13685251125)) (q (w 0x13ac355426d86de 0x14960df868110c6 0x1494355c9970015 0x216a136c26d06de) (w 0x149642c885f11e2 0x1e6e74e8a0b13a9 0x8142a686811c75 0x20a2449c29b0662))))) (q (q (q (q (w 0x12a45718801098a 0x32d475180df0c46 0x3a743cd86810016 0xa6c19583331126) (w 0x21541b781bf04da 0xdbe018884284db 0x39f23cdcaeb10c5 0x1e843f2489391c6)) (q (w 0xc457547a19052 0x1a0442184a910c6 0x16c2136c26d037e 0xf2404e84110be2) (w 0x99c72047e5840e 0x166e103859a91c7 0x9323cdc36f0f35 0x2152505c2670352))) (q (q (w 0x24655426d84da 0x2f7433a8a45809e 0x2c1b889629623 0x137c224892d1616) (w 0x2e3c40384e51a56 0x27545888333185a 0x258e42f885b0a86 0x3232585cc370ce9)) (q (w 0x181c505879903ca 0x137c22481930756 0x13946958343067e 0xccc6168b8f100e) (w 0x216c2a189631616 0x13946bc479990be 0x2b9c54c8bc9100e 0x216c2a1879912c7)))) (q (q (q (w 0x1e6642f8859037e 0x34ac5c98ca30015 0x30b45c7880709ca 0x2c464ea8b110666) (w 0x1aac58cc3cb1955 0x155424a4b2b932e 0x34ac32584490aab 0x201c27287a70e6a)) (q (w 0x2a6446e88d712c6 0x18945958b1115ce 0x2164136879910be 0x218c254885f0c4a) (w 0x245348caa8f33 0x1640ea830a92c7 0x29141964a698f7a 0x2458c4a458cea))) (q (q (w 0x6fc34087989623 0x11242aa8bc88f33 0x2a6432584e509ba 0x210c6fc87a70c4a) (w 0xc442c88d70e6a 0x217c25488631086 0x2c660548b1a8aab 0x1a0413687990aa9)) (q (w 0x39ac0054555837e 0x27ec63888528f33 0x2c6e46b8735092a 0x2c6a595c9fb10a5) (w 0x118c254879906de 0x155426e84df0892 0x25ec6e34b1b84da 0xa6c3cc832b08c6)))))) (q (q (q (q (q (w 0x2cde2548a988f33 0xdba5accb1b09ca 0x2c6c5ac826d0f32 0x9b60df86810aaa) (w 0x49c4ea8d05166d 0x275455a45558262 0x12a4005812d0246 0x1556136855504da)) (q (w 0x155467984a91995 0x206456d88548aab 0x113c1d787cc8f33 0x1344153864b067a) (w 0x201c31286fd1586 0x2154431885b0326 0x1d244a9885910be 0x1d3445e874b131a))) (q (q (w 0x238c49b8d050a66 0x9b4080804b024e 0x1e6219ec1bf0aaa 0x48e005812d0246) (w 0x1e6c254826d067a 0x2a19ec4a910aa 0x1bf609b85558272 0x1e6643184ff100d)) (q (w 0x4a41b7879b9532 0x2c092879a956b 0x1bf455a879b86de 0x20b45e781868dfb) (w 0xcf425486fc95b7 0x287c091433d84da 0x48e136854f067a 0x48c37ec1370015)))) (q (q (q (w 0xcf42a7826d143e 0x48c1b78cca8247 0x23ac18c4b1b8952 0x153c50f879a91d7) (w 0xcf40918b1b0952 0x134347412384da 0x6fc3408122867b 0x2acc34086448247)) (q (w 0x2b24053800b0096 0x9b40df829b151e 0x1e823cdc54d0246 0x2c6828897023a) (w 0x2bac2fe86810f43 0x215454c867d0d92 0x2ace2548cf3105a 0x2acc50ac0a51429))) (q (q (w 0xcf44494ab38a9a 0xdbc005804b179e 0x29404f8d3a9127 0x12a455986811126) (w 0x48c13681bf10aa 0x9b23cdc79b0a9a 0x2a2aac79b0aaa 0x155434084a9156a)) (q (w 0x28540df826d0f36 0x155613681230a9a 0xd340c782d317bd 0x12c093899913d2) (w 0xa6c340800b009a 0x2a6436487a08f37 0x172c42a8aeb0cfa 0x2c026804b0b62))))) (q (q (q (q (w 0x1e6c679882d0952 0x15540df85fd04da 0x23ec47747a18246 0x1eb467984a91127) (w 0x29c30d8623013e 0x48c13687a1014a 0x1340258c348f43 0x24e649c819291f7)) (q (w 0xbac30d82c10352 0x29404f80a705ca 0x9b43d088fb0016 0x1e860918555037e) (w 0x39ec26d89fb175d 0x1f1c54c897309ca 0x16c42e58c7d0952 0x2c026804b0252))) (q (q (w 0x6fc136879b19e6 0x172e3d081230aaa 0x186c25486231125 0x27c053813706de) (w 0x48c13685cb014a 0x105c2fd436f8f42 0x165413185cf119a 0x24bc0d483630326)) (q (w 0x12a431182ed0582 0x29c30d82e505d6 0x23ec00580a5013e 0x48c2aa836f0d02) (w 0x2fc2052c1bf04da 0x9bc43141238886 0xdbe2a188be84db 0x110c209455590a6)))) (q (q (q (w 0x1e6e05288608b97 0x172a3d0c4571c8d 0xf141cc45cb86d2 0x2f9c1c0854e9127) (w 0x233600283c51442 0x34924ccc1bb164d 0x1a0c5b648ed91da 0x2ad60da8c549567)) (q (w 0x20b258dc2030661 0x2cc0ab4b2784a6 0x2409c8caa8167 0x2a941e184da966f) (w 0x2a9658e8e4e8787 0x2cda3b8c1e50ee1 0x27cc0054b59878e 0x2e3e23188f4971b))) (q (q (w 0x31425c8c1331721 0xf4420a4b938406 0x2d365a68a12972f 0x16b25d3c3811441) (w 0x292c4184baf87de 0x2f7608b88549497 0x1cec1388117099d 0xccc73a4be99556)) (q (w 0xc42458d949837 0x1fc2245c10d04e2 0x108c3e74c2d82e2 0x9c40cf86e29867) (w 0x122e19c848a8dc7 0x148a61acded0fad 0x20924afc5b712be 0x9c44cd4c379a2a))))))) (q (q (q (q (q (q (w 0x25464a888869337 0x21ea54cc2711531 0x1ce2624c8650842 0x9c46fc4c798762) (w 0x292c57c8830991b 0x9a41284cab84e2 0x206c2108824999b 0x14ce138853299e7)) (q (w 0x1f5c1d8806b0811 0x3456138885310b6 0x35e64048b6f1035 0x1f7e3ef819f0fa5) (w 0x336442c86e31061 0xa546734d959b82 0x30965d28c249b67 0x36ce1968db30655))) (q (q (w 0x31e26dbc92913f9 0x30926e9c73f145a 0x16825d2cba51bca 0x3096439886b1cc6) (w 0x2232492c1ad1249 0x6c4171495192a2 0xcb26f2c29b1a02 0x198408087b70ee2)) (q (w 0x19862db83b112be 0x1dc64208aeb106d 0x9c44db898d1175 0x22440cf883c9177) (w 0x37e61d7896c92bf 0x1b9a3e3c2710f8d 0x1f5c1fb842500d6 0x9c446e46e790ba)))) (q (q (q (w 0x1f0a70ac74911bb 0x12c48b47c384e2 0xd145e84e3b97b6 0x391e17f81929c7f) (w 0x592464c2711191 0x9c40b4416584e2 0x1256138849482d3 0x59a29bc2710a6d)) (q (w 0x9c40b1416784e2 0x5ae138816a82c7 0x1342490c2711241 0x9c426744d184e2) (w 0x132e13884ca899f 0x127224dc2710935 0x9c424c449d84e2 0x134e13884d28933))) (q (q (w 0x101224bc271092d 0x9c4203440584e2 0x100e1388402880f 0x236a204c2710811) (w 0x9c435248db84e2 0x2a5e1388a968d4b 0x2be255bc271156d 0x9c457d4af984e2)) (q (w 0x2d461388b5095f7 0x23ba3a9c2710ea5 0x9c433e48ef84e2 0x2b961388ae48cfb) (w 0x1f2246bc27111ad 0x9c45c547c984e2 0x2dfe1388b7e9717 0x2e0257ac27115e9))))) (q (q (q (q (w 0x9c446c4b8184e2 0x2d761388b5c91b3 0x252a5bec27116f9 0x9c45af494b84e2) (w 0x2fb61388bec96bf 0x23921bcc27106f1 0x9c41f548e584e2 0x2406138890087d7)) (q (w 0x2f22478c27111e1 0x9c447b4bc984e2 0x1f1613887c491ef 0x2f523dcc2710f71) (w 0x9c46e44bd584e2 0x36c61388db09b93 0x16726fdc2711bf5 0x9c451e459d84e2))) (q (q (w 0x273613889cc947b 0x37d2688c2711a21 0x9c470f4df584e2 0x326e1388c9a9c3f) (w 0x25fa568c27115a1 0x9c4372497f84e2 0x38d61388e348dcb 0x1eea2e2c2710b89)) (q (w 0x9c456647bb84e2 0x3ce13880f2959b 0x532262c2710989 0x9c4743414d84e2) (w 0x39661388e8a9c9f 0x15e2731c2711d29 0x9c46cc457984e2 0x202e138880a9b33)))) (q (q (q (w 0x14d25cdc2711735 0x9c446f453584e2 0x2b9e1388ae691bf 0x2924a4c2711291) (w 0x9c429240a584e2 0x8ae138822a8a4b 0x6fa571c27115c5 0x9c43a241bf84e2)) (q (w 0x240e13889028e8b 0x36fa56fc27115bd 0x9c44e24dbf84e2 0x1ba613886e8938b) (w 0x1e6a560c2711581 0x404269427184e2 0x395672a88d68f37 0x2ab2732c74111ad))) (q (q (w 0x102420d806300ca 0x18e1b883b10eb2 0x205a3acc7350935 0x64a6d6cdad1b86) (w 0x2cfa31dc7b30c76 0x216c40388430672 0x1b0c24e4b3f90c6 0x399e1b8849c9b87)) (q (w 0x133a1f5c95707d5 0x35e2735c6c1136e 0x35e6439886508a6 0x36ae0b28aab1b55) (w 0x154273ac06902d1 0x25f40ed8b1d1346 0x6dc0a982eb14da 0x26c41f185e89cf7)))))) (q (q (q (q (q (w 0x39f621387490f0a 0x3a1e20c84e91361 0x9ca745c4e51485 0x41c0b34e93810e) (w 0x338614c8ce09d2b 0x3842750c12b1755 0x240714e1183b6 0x1d2429b4ea3800a)) (q (w 0x36fc21086bf1d4b 0x11bc04c896c9d4f 0x3aae4da89b09d53 0x5ac757c6c90cf9) (w 0x30e60988c389d63 0x2bd2759c98d15c9 0xe6c5424eb583de 0x370426243a18742))) (q (q (w 0x370412f88b0950b 0x1a1442e48b182b2 0x133c4a98749161a 0x4040bb87d708a6) (w 0x232a586c0db02de 0x4046ae4eb7816e 0x201c42b8eb702de 0x5e43f84eb79b82)) (q (w 0x201c27688569d73 0x1fc275dc17302f6 0x215c2558ebd82ee 0x3b0675d88189d7f) (w 0x1022761c173100d 0x5740b0822b0f06 0x57c115415d87f2 0x1cbc39089b70812)))) (q (q (q (w 0xfe40ae849d0e66 0xec46138ec102bb 0x57e2cc84c306e2 0x5d4403810b09e1) (w 0x108c20f806510ae 0x8ac01d815f0fae 0x26dc662840916fa 0x309c399872f0e42)) (q (w 0x57440c83f9093a 0xdc426185990762 0x1c8468a835a80cb 0x314257873f1326) (w 0x4043f8822b1372 0x2dc261816f02f2 0x26546b4415f9032 0x130c0ae881902c3))) (q (q (w 0x13c633f886086b7 0x218c38f87838952 0xd6c42b84eb0846 0xd6e1b885990762) (w 0x20641ad8ebb0fad 0x130c2cc83b102ba 0x5ec75f435b86e2 0x130c2cc815d1032)) (q (w 0x132c39e8973092a 0x1c7e1b883b106b6 0x5e40af84a50fe1 0x1f5c20d842310ae) (w 0x1cf44b984950e3e 0x1941ad84cb1852 0x16641d8815d1032 0x196261837107f2))))) (q (q (q (q (w 0x5245a7807d0805 0x127405d80ef075a 0x1cf435e872112e6 0x129426787430e7e) (w 0x112c08580ef895e 0x52625784a5075a 0x30e442f8275069d 0x29dc430415f95a6)) (q (w 0x57c1adc4b10956 0x36c3f880b70a82 0x2c5698b1110aa 0x57e07089a101be) (w 0x328220dc0db1aa1 0x8244d086890d06 0x57c06f80e10016 0x218c27584ca894b))) (q (q (w 0x1ed42d986710756 0x1cbc4db84a510ae 0x114c0af841b183e 0x217c1968b1110aa) (w 0x26840058ad30412 0x129605b80df01c2 0x1124257cdc710bd 0x12ac1608ac31aba)) (q (w 0x1640ea87f10326 0x80419282e505d6 0x201c2768101094a 0x1af609a8855023e) (w 0x218c42f8d110e95 0x12ac1a28d5d0a66 0xb4c0ea87f10326 0xb94175833300b2)))) (q (q (q (w 0x1fc238fc4ed0652 0x7042558861161a 0x1c7c14d885f1aba 0x201c2768101094a) (w 0x1af409a8855023e 0x25cc0778bac8383 0x1af622984cf0e7a 0x149c24a841f0895)) (q (w 0x158c3b387230e6a 0x52414d8dfd0a82 0x2cac35e8b5b10be 0x526429885910aa) (w 0x1fc43eb8a4d1c8a 0x8c0bc882d02f6 0x4040ca81b514e6 0x47c4038135025a))) (q (q (w 0x70442b89a1001a 0x216459586bc883f 0x3bc4dd46bd90a6 0x12c452340ef88a6) (w 0x7841468d7e8e3f 0x3144188e9b05d6 0xda4012871f16a6 0x62435e8a7301de)) (q (w 0x210c429800d01da 0x4f40b681010062 0x114c0a08007000a 0x3be03d885510be) (w 0x5e442b84231361 0x4f442980ef0fe2 0x1d240a08007000a 0x217c22984cf12a6)))))))) (q (q (q (q (q (q (q (w 0x3572077c8550202 0x5dc42b87f10956 0x217c07787d702f6 0x1409e88550202) (w 0x20c2077c141000e 0x38cc42d80c50382 0x2b0c369844b0762 0x5ec42a88570956)) (q (w 0x4040188843026a 0x371c1608538827b 0x15041fe85a483c3 0x218c6ba8a550b6e) (w 0x1a0c0f2825510ba 0x58c12982510d12 0x1ccc364869f145a 0x78422484990e6e))) (q (q (w 0x216c38f80311086 0x3040da8d25121a 0x20644ea88e9030a 0x210c00680ed027a) (w 0x4f60a081010062 0x1640bb8d2511d1 0xc4421813d0fe2 0x7860f08d24827b)) (q (w 0x10542da84d70cf1 0x15dc429886311fe 0x112e42d89f9126a 0x1e9c22489770931) (w 0x15d42a886511b8e 0x112c42c89c90ae6 0x2c06082eb0042 0x217443081370962)))) (q (q (q (w 0xbf416087bd057e 0x80c12a826912fa 0x38e41288e430a72 0x2434474881904a6) (w 0x1643f882ed13aa 0x2152225c0311086 0x25dc22584d7983e 0x194412887a704e6)) (q (w 0xbb44ea885d0aee 0x206402c87f10182 0x9c0478df88b4b 0x169c67e8a050052) (w 0x26dc3d380f901ee 0x1cbc4bb86b5145a 0x307c1a787370e66 0x25b2013c0c108a6))) (q (q (w 0x18401480ad07b6 0x3dc2d385a1140a 0x28b43d3816301f2 0x1ccc4bb86c90d6a) (w 0x17e420940298e6e 0x34014849b06d2 0x1dfc403800b10a6 0x1ef4080812b026e)) (q (w 0x9a43eb802710aa 0x94c12881e50406 0x2b2442f85430b4a 0x64417e82c110c2) (w 0xbb442d88e9031e 0x2754486854d10b2 0x1fc406080311086 0x210c29c881900b2))))) (q (q (q (q (w 0x14e2013c9d50062 0x9c258886105fa 0x23a44ea80311086 0x2172013c0590fe2) (w 0x9c442b40298d12 0x23e14c8cf680c3 0x2b61b489c913f5 0x384a1a7c109100d)) (q (w 0x2b64fd80ad03be 0x243442d83b102b9 0x114c2618819015a 0x27540d48bb310be) (w 0x2b6018884311d2 0xe120aeca3313a9 0x277462d8943160a 0x80c10285510912))) (q (q (w 0x130c056885302ba 0x23a44ea81a91766 0x23a2056c0311086 0xb8a0aec9d51b42) (w 0x6a44d645a5966a 0x80c0ae88e913aa 0x5764ea80311086 0x17ac52a857718fd)) (q (w 0xeac2d389ef0f0a 0x99c1cc841710ba 0x2c6f88a1104aa 0xb8c17480a1064a) (w 0x217c2a1820303ca 0x23a44ea81a91766 0x15cc42c80311086 0x216c056885502ba)))) (q (q (q (w 0x23a40d48bb30aa2 0x5764ea80311086 0x1af614c832508f9 0x1c7e09b80a319fd) (w 0x80c0ae86bd05c5 0x23a44ea81a91766 0x2b442a80311086 0x2b40d48252815b)) (q (w 0x210c48689d511d2 0x23a44ea81a90062 0xb7c63b824c815b 0xcc433d8bab1616) (w 0x210c101800511d2 0x1f5a0aec9d50062 0x1b245e7816300d2 0x2abc5a0874310ba))) (q (q (w 0xc442182031032 0x2ed4431416393aa 0xc4421833302c6 0x1a4212857882c7) (w 0x24dc130885d0fae 0xca416f897d0496 0x404093880702c6 0x80c474881902ba)) (q (w 0x2dc4ea80311086 0xb7c63b825082bb 0x3a84198867b1616 0x23a40ae88550272) (w 0x210c1018005015a 0x64a0b1c9d50062 0x210c65c812703ae 0x2ed419441d78062)))))) (q (q (q (q (q (w 0x94a2bcc0311086 0x287a39ec20305be 0x216c39e8331180e 0x210c10188e902c6) (w 0x2aba0b1c9d50062 0x2dc426947679ba6 0x150c1d884530c1a 0x13442a85b310b6)) (q (w 0x153c42c81010272 0x58c172827502a6 0xc4421820310be 0x21823bfc8e913aa) (w 0x28c458547b58d0a 0xb944be80050efe 0x2b447489d502c6 0x21520b1c0311086))) (q (q (w 0xa6c198813902ba 0x210c4ea820311d2 0x108442b415d8062 0x21742af85e913a2) (w 0x23ec2a085b504aa 0x216c2d989a919c6 0x34443b0878702ba 0x218c42c885509ea)) (q (w 0x40409c804d100e 0x75c2bc8195036e 0x2ecc198833305ca 0x80c0b18e3b0536) (w 0x23a44ea80311086 0x265c2a6415d815a 0x6dc617809f151e 0x58e6928bb30016)))) (q (q (q (w 0x216c3b0c45300c9 0x21642a7877f98ba 0x27540188843036e 0x130c0ae83f911d2) (w 0x1d84535478790be 0x243442d88ff8aa2 0x275401888430042 0x58c3c385a510be)) (q (w 0x23a44ea80311086 0xb9447445a582ba 0x1e1c17449358b4a 0x210c2d289350536) (w 0x23a22d2c8e90062 0x278c005478785d2 0x5743c38935836a 0x23a44ea80311086))) (q (q (w 0x4dc4cb871e8f0f 0x243435e8814932b 0xfe44ca800b036a 0xc442189d511d2) (w 0x265400581b505c6 0x169442a878702c6 0xc442183f902ba 0x215a0aec8e913aa)) (q (w 0x7e46f345a58a6e 0x23a405681b504a6 0x1e1e018884313aa 0x339c47482491b05) (w 0x2b4018884313aa 0x191c052861e932b 0x275470989978f6a 0xccc74549a991d2))))) (q (q (q (q (w 0x26e65228a2b135b 0x127430683770005 0x26e442a845319fa 0x25cc3cb87410f6e) (w 0x16843ba877913de 0x150c4d4885d0b6e 0xa9c4ca8e1310b2 0xd5c47481e519ce)) (q (w 0x22c42d885f1032 0x210c75688630016 0x23c4ea80ad0062 0x2c59a809f0146) (w 0x27540b180b70f0e 0x58e47480311086 0x81404788150015 0x2754018884302c6))) (q (q (w 0x1f9474f416391d2 0x217427a8a0e8eeb 0xccc38d8855082e 0xcc41948139157e) (w 0x27544f082550406 0x216c018884310a6 0x75c43188070eea 0x80c12982df0af2)) (q (w 0x2754018884302c6 0x57442980ad11d2 0x1dd60df885682c7 0x1d7c431867f0d06) (w 0x16bc026885b0a86 0x24dc116864310ba 0xb9442f854f12fa 0x95412981951226)))) (q (q (q (w 0x210c002820313c2 0x57442980ad0062 0x27540b1815310b2 0x24d417440ad91d2) (w 0xc44218163015a 0x2152056c8e913aa 0x4dc4038863120a 0x210c3de8c170d06)) (q (w 0x1643f888190062 0x2b447482fd10c2 0x2b24052885f10ae 0x153417e82c110c2) (w 0xc4421820519ce 0x6dc0d481b5015a 0x37ca0aec8e913aa 0x16401888430c8e))) (q (q (w 0xd0c6704163815a 0x2d4c2558a768ef3 0x2b402c87f10182 0x371a3c3c4f51032) (w 0x1e1c229885f0ca6 0x40409b80a710aa 0x64c3bc88070662 0x218c0b1886105fa)) (q (w 0x6a4005815d0af2 0xc442182eb036a 0x57605688e913aa 0x27520b1c97914e9) (w 0x57416c828d0a72 0x2b4018884311d2 0x210c261877e82bb 0x21723bcc8530062))))))) (q (q (q (q (q (q (w 0x1894431477f8e1a 0x1d9c3af88528f0f 0xc9c42f804d0a86 0x24dc518885d122e) (w 0x6544e588591032 0x75c403824f04aa 0x94c16c857910c6 0x80c056830711d2)) (q (w 0x2754018884302ba 0x75c169819283af 0x80c056830710aa 0x2754018884302ba) (w 0x23a412982d91cba 0x210c0ae8203015a 0x64a0ebc9d50062 0x243416982d91afa))) (q (q (w 0x80c18381d710b6 0x2754018884302ba 0x64a0aec0ad11d2 0xca46a9824d0452) (w 0xc4421820505a6 0x57416d82dd13aa 0x33aa0ebc0ad11d2 0x2b4474815d05ba)) (q (w 0x2b43de8ce685b3 0x27c4ea80311086 0x18940b1457982ba 0x25dc24d41639ae2) (w 0x112c232475f8f4e 0x1544139836303c2 0x15c42b985f50b2e 0xbf42bc800b0042)))) (q (q (q (w 0x94429c802703b6 0x75c16c81f90406 0xb744ea80311086 0x9e05688e902ba) (w 0x1de41a8820518a1 0x269c018884310b2 0x1bdc42e40ad90aa 0x15bc12a85750b0a)) (q (w 0x13d46b4415d84a2 0x142c43141d790ae 0x17fc2098665087a 0x263424d85a706d2) (w 0x1d243a5897713de 0x62425585331a16 0x1fc442f853d10ae 0x186c199815509ca))) (q (q (w 0x7e442d871f14ae 0x5541d581e5040a 0x28ac27183310656 0x2840968009016e) (w 0x37c06a89a70146 0x78601380311086 0x201c42b84ab1195 0x34c40c98c170d0e)) (q (w 0x1c42f8551015a 0xc442189a70012 0x12ac57142d990aa 0x18dc431868710ae) (w 0x215416c861b0c46 0x4b419881f9187e 0xc442189a7004e 0x214c5a288be85b3))))) (q (q (q (q (w 0x27bc24d836918b6 0x188c32787a712ee 0x218442d88550c36 0x218c69b8eac8897) (w 0x217c2a88163015a 0x218452584b10896 0x1c19881e505b2 0x30fc42a87f10012)) (q (w 0x210c013812d134e 0x75a056c3330062 0x2b4195416389d6 0x28405180d503c2) (w 0xc4421812d01be 0x572056c0b7004e 0x2164430873f0d3e 0x1d8454e85510996))) (q (q (w 0x216c1d885fd08a6 0x7942a0877682bb 0x19442c82530ae6 0x36cc60d885c83af) (w 0x22fc24485f513de 0x346c12981e50ae2 0x7c42d85410a9a 0x78601888430042)) (q (w 0xc7c133866110b9 0x190c68d82530326 0x58c00f816d134e 0x188c01380311086) (w 0x11243108617052a 0xc4421816303ae 0x269c00f8021004e 0x58c0ae885f03c2)))) (q (q (q (w 0x215442d816d1062 0x214c06c87f1003e 0x2b4005802118b6 0x193a0aec9a7004e) (w 0x218452584b10ebe 0x27ec30b86230c6e 0x1fc400f80b70ae6 0x8462d885301b2)) (q (w 0x218c01380ad0016 0x23fc42f41d782ba 0x112403241e190b6 0x216c2b981d710b2) (w 0x8462d885303c2 0x2b442a800b003e 0x292c6a489f083af 0x1a0c2d3857510c2))) (q (q (w 0x94c0f285710cfe 0x218c0eb85410a9a 0x316c42983b102ba 0x2c00f802101b2) (w 0x216c01380ad134e 0x190c0c9415d90aa 0xa540f0ca3303af 0x210c16cc2030662)) (q (w 0x269c0ae8c210062 0x9c018884302da 0x144451b8cfe82bb 0xcac15d815709aa) (w 0x210c0c98273067e 0x251a02dc05b0062 0x21741958bed0b6e 0x16c0c782670546)))))) (q (q (q (q (q (w 0x216c3218d1b04aa 0x210c0b68c210016 0x1f5c4d380270062 0x308400580d90312) (w 0x269c018884302da 0x119a0abc857004e 0x104c67f83cf06ca 0x271468d8157010e)) (q (w 0x8405b88570956 0x308400580d90fe2 0xc4421816d02ba 0x55e01380ad134e) (w 0x2c15dc53f1421 0xc4421816d1842 0x55c23e89a7004e 0x5b44d380ad1842))) (q (q (w 0xc4421815d004e 0x25ac22e8a1682af 0xc442180270a76 0x2954224826c879f) (w 0x25dc34f885d01d2 0x16c3a4874f04ce 0x215c0c484ab0a6e 0x105c0438255079e)) (q (w 0x28441cc86431a36 0x5b44d3883107f2 0xc4421815d10b6 0x2c06c87f102ae) (w 0x217202dc027015a 0x108c21087d704d2 0x25dc68d87490a6e 0x269c41884ab01d2)))) (q (q (q (w 0xf3e01380d90fe2 0x112e42b8a5514c1 0x25dc24e89271655 0x1094244844b0f0a) (w 0x954344885d04e6 0x269c05b86431a36 0x5ec3eb802110b6 0x33fc22483cf10ae)) (q (w 0x16c429815d02da 0xc442180ad0016 0x80c0f0405b804e 0x55c16c805a82bb) (w 0xc4421816d134e 0xa540c9405b804e 0x30fc3218a33173a 0x5b402d8205090a))) (q (q (w 0x9c0188843134e 0x55426f405b815a 0x153422c8dfd069a 0x160a0abcbdb0536) (w 0x1dac0c586330b86 0xd7c36787070f3e 0xad41cb83db08f2 0x169c2d086510c9e)) (q (w 0x28b43d380f701f2 0x1cdc39989770d6a 0x21842a084b10936 0x2ecc1768301163a) (w 0x154c48a81b106d2 0x2dc0c981c302ae 0x129442d80db0fe2 0x13c0f2829b0bfa))))) (q (q (q (q (w 0x28e411180ad0016 0x9c07089a117b6 0x55e02d80311086 0x2e6c42a8a4910ad) (w 0x25dc5168749117e 0x268405b84990e66 0x16c252885b01c2 0x78601380311086)) (q (w 0x127c258865710c1 0x1054224885303c2 0x15ac4038dc710c6 0xd0458485410ace) (w 0x1ef4594833f058a 0x13c0ab818f1c42 0x28e45ed81e50406 0xc442189a10536))) (q (q (w 0x1fc405680e10016 0x55e013805b01b6 0x786013841b00b5 0x2c3b08b3710a9) (w 0x129442d80ad01c2 0x9c018884300b6 0x26dc26542b590be 0x58c22983b10e5e)) (q (w 0x129442d80b7183e 0x9c018884300b6 0x218c6c9867a85b3 0x214c15a82d910b2) (w 0x12942a8885f1342 0x55c59b885503c2 0x9c02d80e10016 0xad60188843015a)))) (q (q (q (w 0xda420b839f1ae5 0x78415a84150822 0x1a0c75b41e1816e 0xcb45198947105a) (w 0x132c0b188630cf6 0x2dc60f872f136e 0xeac01888431342 0x38400581e1009e)) (q (w 0x114c056802700b6 0x1fc41ad815710be 0xad6013805b01b6 0x1d94204823f0ac5) (w 0xd6c24d87330e42 0xc6c42c8b2b0a86 0xcc4416885305be 0xad442a8963078e))) (q (q (w 0x15440f083ab009e 0x268405b815710be 0x1fc405680e10016 0x16c252885b01b6) (w 0x16e01380311086 0xb92056c1751579 0x267442a41578602 0x16c01380311086)) (q (w 0x2cf40b1878e83c3 0x26cc4db87490996 0x114c01384050e3a 0x187c42e423f83c2) (w 0x8fc15ac4250846 0x284c13a88ba847f 0x1a0c43181630c4a 0x210c0f08453004e))))))))) (q (q (q (q (q (q (q (q (w 0x1fc216cc7950062 0x201c1d681710176 0x9c0f084ed09ce 0x1bb45c2860a8177) (w 0xeb434b8a050c4e 0x133a1afc3b30062 0x307c1af80910176 0xdac1b98977117a)) (q (w 0x2cf431687490e9a 0x114c16c88570952 0x26dc11f82b503c2 0x3146b840bb8f2a) (w 0x2cf442b81790fe2 0x8fe0f080271062 0x189404180f114e9 0x218c42e8d711152))) (q (q (w 0x1a0c34487f11cf6 0x210c59e885702f2 0x78402d80270062 0x8fc03d86470bfa) (w 0x1c7439784071656 0x2ec3d4874b0d5e 0x15ca05dc3f9056a 0xdac1af40f1836e)) (q (w 0x25dc3c988bd1212 0x2b0429987490e9a 0x3574276810b0186 0x1fc46a388071196) (w 0x5ec0bb817310ae 0x30e0f08453004e 0x21642a789a50ef1 0x16c01380311086)))) (q (q (q (w 0x42e1fc85fd03c2 0x7ea11fc1b91355 0x15442b784890bea 0x42c11f890d04a2) (w 0x1f5c05d8e45105a 0xc442183f90186 0x191c2fe805b004e 0xe044868c5a8177)) (q (w 0x3132061c9a5047e 0xda43a9410b8952 0x27cc20984b110b2 0x26840bc853f0fe2) (w 0x9c42980311086 0x18940b7868910ba 0x114c02d868310c6 0x2ee05d802703c2))) (q (q (w 0x40408f810b100d 0x16c018884302de 0x2ec42b802703c2 0x9a05dc1e108a6) (w 0x2a2a085c05b02de 0x201c2768d5d161a 0x269c0858101023e 0x78401380311086)) (q (w 0xfe407742b590ae 0x26842fe81e10986 0xc4421811f100e 0x297442d40ef804e) (w 0x20c4642890d059a 0x2c341b480230756 0x105c3f884130822 0x21646ae89b10956))))) (q (q (q (q (w 0x1d2407788530186 0x133c39f89530eca 0x268408f880709da 0x9c01888430202) (w 0x78422984c300b6 0x9c0b782b510ae 0x3be05d886100b6 0x3ba15ac16310c5)) (q (w 0x2ee05d88610d0e 0x15340a48e3f0569 0x37f400687d71c8a 0x2684539880702f6) (w 0x5bc0ba8101025a 0x27fc0ca81e10986 0xa6c17280590fe2 0x9c02d80311086))) (q (q (w 0x7042a68dfc80b3 0x215c0b7812d14e6 0x55c17e819300b2 0x269c14d89ff05ca) (w 0x130c02d8027105a 0x166018884303c2 0x1d2462e88b31cbd 0x108c67889b110b6)) (q (w 0x201c276813d0fae 0xc44218101023e 0xfe40f084c3004e 0x21644fd816f000a) (w 0x16c0ca823f1356 0x3be0188843004e 0x13b4678813d0fad 0x42c080811f100e)))) (q (q (q (w 0x243442d802703c2 0x217c1fc805901de 0x26ac01888430176 0x16c01380311086) (w 0x194202cc68710ae 0x1e9c07c8063072e 0x1ccc4bb86b50e42 0xdc4032849b0e6e)) (q (w 0xd2031c4b103c2 0x15c40128489074e 0xda40b7823f1342 0x9c0188843198a) (w 0x218a01ac1e100b6 0x13440a186831486 0x1ad44db898d01ee 0x109401a87250e3a))) (q (q (w 0x18c42c868910ba 0x20c44d38a4b018a 0x5ec3eb81e10762 0x1fc42588175100e) (w 0xd6430802702f2 0x4c44d081b50419 0x75418587bd05a6 0xa6c4ff82e514da)) (q (w 0x18e0188843004e 0x5e403181610069 0x166401381e100b6 0x1ef40b0841e806b) (w 0x27fc17281d50616 0xc442181e10536 0x18e013805b02f2 0x152c42c89f90051)))))) (q (q (q (q (q (w 0x292c06289a518ba 0x12c40318831134e 0x5e401a87f110b6 0x784261805b004e) (w 0x21841fc80311086 0x210c077890c8053 0x29a201ac9a70062 0xa6c4ff82e50382)) (q (w 0xd40188843004e 0xd6014885700b6 0x40408f86d3100d 0x42c01380311086) (w 0x12a401a885b0762 0x164430802910ae 0xa605d885f03c2 0x8c12983251bf9))) (q (q (w 0x4c40968c5b0a9a 0x269c06180bb10be 0x130c4d0802910a6 0x210c013805b03c2) (w 0x293442b40358062 0x104c1d58417161e 0xd44868023082a 0x268408081e1134e)) (q (w 0x47c403802910a6 0xd601380311086 0x153452681c110ad 0x27fc6fe8a730046) (w 0x4b44d080350536 0xc442181e10986 0x217c013802910a6 0x9c0b7805b0176)))) (q (q (q (w 0xafc540402780b6 0x28e45ed82e50446 0x3282014c29b13fe 0x93a01ac5af0b9e) (w 0x114c3e1405998ee 0x18e17d82e480b7 0x2f2a032c1810fad 0x134a05dc1170212)) (q (w 0x150c44d40c388a6 0x3de39d84d281df 0xf3207cc065100d 0x914416410b87ce) (w 0x1c943648166827b 0x8340028a5e8287 0x5861a2832c8293 0x2bfa0e0c3ab0185))) (q (q (w 0x20620f0c10901ee 0x1b0c24c42b582f2 0x1fc40628830859b 0xd7e0c187d685b3) (w 0x59a0a1c1430809 0x114c267439780ce 0xece56f8854874f 0x266a1e7c4530939)) (q (w 0x277c46c43e7882e 0x36ac422441b9336 0x12ac472441f9016 0x11663cb87c68897) (w 0x13944d844798c12 0x133e34f87c8894b 0x14ee25880c10931 0x122a2b3c73511ad))))) (q (q (q (q (w 0x13d4688448b89ea 0x160e0fe8e368af3 0x198a2c2c5670939 0x1a840b3460b9d66) (w 0x18ce03b862d91ae 0x394a31bcc9915c9 0x13cc27784d319fa 0x1e941b9836b136e)) (q (w 0x114c1d8874715ca 0x5ac200849c86d7 0xda42b8437389a6 0x198639087c88ca3) (w 0x14ca33dca7d0f91 0x28b43e446af89d6 0x182e2db860a8d6b 0x1b0e2af87650f91))) (q (q (w 0x104420983bb18d5 0x2a415146cf920e 0x1c7621789b08da7 0x1342392c1831b59) (w 0x1814269472f89da 0x1cee0dc82528e67 0x23ba3a3c205144d 0x105c472474d85e6)) (q (w 0x1d7e24f88e48ea7 0x294233dc3b10cf5 0x1d860b38169019a 0x8aa3b3c4eb1335) (w 0xec4269422b93a6 0x20d4419883b08a6 0x27fc0af8d748ed7 0x134442a415f9766)))) (q (q (q (w 0x10423bbc3ab078a 0x1e4e013877987ce 0x1d243d4c4a90a65 0x1e643c9877712a6) (w 0x202e430816f0202 0xda4459cb1510b1 0x33bc52685410a96 0x1a1c430829d1696)) (q (w 0x27fa45dc68910ba 0x5bc09f8a4d0046 0x1d9445d800b01c2 0xf141e487770e7e) (w 0x22ee506816e8e7f 0x215427a873f0202 0x218c47983c50792 0xf245b0473f900e))) (q (q (w 0x2c45c8c7d0246 0x36c06f80e10312 0xc62091c73f02de 0x22f619c8c43192a) (w 0x210c4ff80231341 0x1d2c351898d117a 0x105c0b689b10eaa 0x22f60808411082a)) (q (w 0x8c20984171361 0x254c3a4815f1342 0x40440388bd0eee 0x1cfc42b87990246) (w 0x36d4405415f90c6 0xa7406f8b4b014e 0xf141e4815f027e 0x215c3cc8123117a))))))) (q (q (q (q (q (q (w 0x48e43188070e7e 0x1d244a987770ef1 0x215c3f884ab0a66 0x21540ba817102c6) (w 0x57e01381010242 0x2de411385ed13d5 0x2c63e8bf10792 0x57c0b780df01c2)) (q (w 0x1c3a091c8630246 0x20fa0afc4a1094e 0x13fc4cd4163944a 0x1cbe086872e8e7f) (w 0x235a3bbc62516a1 0x202e1b887798eb2 0x1f1245ec03111c9 0x10b44c947c58c4a))) (q (q (w 0xe6c52d44298852 0x13721cdc4110826 0x2f22216c4db1a4e 0xbec72348cb8a86) (w 0x30bc2a68a8e91e7 0x80c1028bb3036e 0x24160138ae491ff 0x244e44e84f51021)) (q (w 0x207235ac6b50b4d 0x24d6484849b1ca2 0x20c249bcc8510a9 0x8245cf494781a2) (w 0x189430449639872 0x26561408af492f3 0x31924adc95b1c45 0x11b422d49a784ce)))) (q (q (q (w 0xd4a4d4c49b093a 0x81c2d949ab9d5e 0xf1470549b98792 0x4dc4968cfe93a7) (w 0x144c5aa492d8012 0x277e1e288ae93ab 0x81412781d31219 0x27ae06e8e1693c7)) (q (w 0x10224f7c20919c9 0x370c5b249f180ee 0x236c40c49f981a2 0x347c12649fb816e) (w 0x11e2502c28d1416 0x10844e644798a86 0x21ac50d8868941f 0x220a437c86510de))) (q (q (w 0x1adc24c49db93b6 0x236c46c897300da 0x21d42558ae70f8e 0x1ade6e087f5103a) (w 0x206c4128b691051 0x1eac40d4a259046 0x2094255874511ca 0x12623f5cdc10fd6)) (q (w 0x1f1c4b98a991b1a 0x23640808a8b144f 0x37405b86850fd6 0x366c0708dc10042) (w 0x29543fd4a4590ae 0x17a44a88a271cfe 0x1f24508869f082e 0x217412a83250d7a))))) (q (q (q (q (w 0x1a146f8867f102a 0x2914013882d121a 0x37416f80b70536 0x16dc73f46bd9b36) (w 0x2c0c47285e91cd2 0x253c3e4869f0842 0x2ae2522c02711ae 0x222443a888506d6)) (q (w 0x1e5c4378a45103e 0x154412a85730f8e 0x243462d8df110ba 0x1a640af4889804e) (w 0x291e08886af148b 0x291a35bc6b710f9 0x1f0435787fd084e 0x235c4a788d90d6e))) (q (q (w 0x1ade01388db00da 0x228c4408e7f183d 0x9c3e389730d6e 0x222441688570fd6) (w 0x9d432386850cfe 0x3416f80b7061a 0xa6c35e802101ba 0xf3a35bcd9b01c2)) (q (w 0x135c42f43cf86e2 0x133e26785ea8d7b 0x38a35bc6870d6d 0x9c46b47c1897e) (w 0x1ff63fe88868fd7 0x219243ec7590fd5 0xd6c35e48899b32 0xa6c3f887eb0e6a)))) (q (q (q (w 0x1d12451c0db016e 0x1fc4429885706b6 0x202c4364a47804e 0xc6c52388910ffa) (w 0xb7c05b80270d0e 0x2d64002855101b6 0xa6c4518b110d0a 0x207a451c6b70262)) (q (w 0x23544294a499a5e 0x228c05b8a519032 0x9c05b88d894af 0x1cf435b4a5b9032) (w 0x27ee01389fa8e7b 0x1cf639e8a571059 0x221a52bc0271c69 0x206234ec69d0e02))) (q (q (w 0x215a380c10111b2 0x29a60138a5d9336 0xe72535ca491335 0x13c0c984150b1a) (w 0x1adc002828d03fe 0x3acc521428d8e7a 0x217442d8863073b 0x105c55f832d0666)) (q (w 0x279a521c02714ba 0x2d5252ec139024e 0x13943cc885518e2 0x290c431885709d6) (w 0x290e33f8687000a 0x39cc2a785650829 0xa6c1468a430792 0x1cf434286b70532)))))) (q (q (q (q (q (w 0x2dc380832c851b 0x142380c209004e 0x16c411987010642 0x1a1435b82090792) (w 0x8ce451867f0e7a 0x14402b8055088d 0x15634388af0822 0x15463a822f00a1)) (q (w 0x19fc342873d0d6e 0x16dc43d40518642 0x198c4a88e6909d6 0x195c3118eb30cca) (w 0x1441e383bf0f82 0x1416d82990666 0x218c14686870d6e 0x1cf433f80270466))) (q (q (w 0x2062028c6851146 0x2afc52e84170836 0x1560138139024e 0x15bc0028a5f0659) (w 0x8cc02a828d0aa2 0x228c39e86870cfe 0xa6c05b82df0d6e 0x15418f805080ab)) (q (w 0x82450f8ca080a3 0x15e05b88da80ab 0x18a117c2050b5d 0x10846a640638522) (w 0x3abc74a42338ffa 0xc860188ade851b 0x106e22984eb17d1 0x179443185b710b5)))) (q (q (q (w 0x1ade2758ad08ccb 0x18ea380c425080d 0x28c58c892f02ae 0x2b245478dfd1626) (w 0x75468141578536 0x1cf63a984128c77 0x1f060ac88c51d61 0x12ac3fec0c50935)) (q (w 0x31f410389ca9147 0xadc0c948c5941a 0x94407e82eb03b6 0x297e002833c9487) (w 0xcf602589cb0679 0x29ce6718087157d 0x104a53ace410325 0x2ada1f2c41507ca))) (q (q (w 0x3a3c209495b92b6 0x29f602882e894ef 0x27fa540c6851c91 0x2c4c1b4856b1ade) (w 0x13c20b8435082a 0x262a54ec29b1b1e 0xda42b589ff016e 0x105c21a84151626)) (q (w 0xcc455f8a5d009a 0x262e340829b153a 0xbb431188c910c1 0x29c1728d051b8e) (w 0xa6c04f813712ba 0x35c3f848c98016 0x55a52ec29b130a 0x29744fe8c010a96))))) (q (q (q (q (w 0x28e45ed82230536 0x1a044c5800b1192 0x1a141388a810d0a 0x262e6c78b5682af) (w 0xbaa0abc15710ad 0xa6c65a8dbb0c76 0x29765ed8a390446 0x21523a9c7531315)) (q (w 0x188c4bd8de915c6 0x23245ed8a5d0666 0x352443187530016 0x3b4342829b0d02) (w 0x29720abc85702ae 0x27ca3a9cdc7014e 0x6ec1c085710be6 0x8c01089fe8be7))) (q (q (w 0x288420b8e4a9193 0x6bc0da8a770246 0x2884665497b90c6 0x25ec4ff80dd1a92) (w 0x17cc46488ed0a9a 0x215c0ab86810d0a 0x55e013868910a6 0x15c455086550b2d)) (q (w 0x19b45ed45f3922a 0x2a3c30c8d7509b2 0x1414d83d10a9a 0x340434546559a4a) (w 0xcc402f83470686 0x28846fe85ab122e 0xf9420a85f30caa 0xa6c00f80e10826)))) (q (q (q (w 0x23246928007000a 0xd0c0918e568be7 0xcc416981931c7e 0x6bc69285ab122e) (w 0x232414d82eb1442 0x186431e8d74922b 0x105432a8599122a 0x17cc17581bb07ca)) (q (w 0x17ce4648d250536 0x17ce2f988c91499 0x214a32ac4b111bd 0x22da2f9c1570be6) (w 0x1692464c08f0446 0x112424b89770e92 0x3524345866d1b8e 0x388405b8ea3015a))) (q (q (w 0x391c5d98d011c76 0x88c027841506d2 0x2ecc14d898b082e 0x147a056ce3b1c42) (w 0x218c341885709da 0x201c0b286c10af2 0x4c409c881910aa 0xcc42d2c101024e)) (q (w 0x105c71d8333015a 0x2b605b829b1316 0x105c71d83330b49 0x169605b829b1316) (w 0x6c42b58b290325 0x88c02784150d1e 0x38ec05685a51472 0x28e4111863a815b)))))))) (q (q (q (q (q (q (w 0x18643368d748447 0x35f44b345a58536 0x10542d2856b0326 0x75415f8223009a) (w 0x38ec05682eb05ca 0x15ac5cb40ad8536 0x183c5188e9d137a 0x4dc0ea82c10326)) (q (w 0x24bc1b282eb0446 0x2c3a986530cda 0x88e056829b05ca 0x4dc74e856b18b5) (w 0x88c5ed8da317a2 0x2c3a982c10326 0xbac17281d5015a 0x285400542238536))) (q (q (w 0xb9411185a517b6 0x2a111c0ad0536 0x30bc5d9456b916e 0x1a3a2d2ca8f0b4a) (w 0x6c4106860f8b56 0x64c0478bb311fe 0x2c3a982c51192 0x2b4111856b0b4a)) (q (w 0x8342a5860e8ca7 0xb1432982dd0a72 0x2c3a9808f1192 0x2b4111856b0b4a) (w 0x55c01385f310a6 0x217c50d8854811f 0x387a056c85b10b2 0x11e442f41578756)))) (q (q (q (w 0x93a111c85b10b2 0x6442ea42dd8646 0x169625488d088f3 0xb8a2eac1b91729) (w 0x3840b745f394fa 0x175a329c1350c1f 0x7e4309867907d2 0xcb419584dd09be)) (q (w 0xb821f4c67f0d02 0x175e06e81af05fe 0x184e0d783010be5 0x226044802d0309) (w 0x15aa3a9c8b702dd 0xd1c5cc456b9c76 0x23260048cb4916f 0x36fa468c2fb1525))) (q (q (w 0xd5448848ff86b2 0x24560188e949223 0xf0a3d6c0070f59 0x2438f43c3938e) (w 0x149601385248e3f 0x2a124b3c03115a1 0x4c40ae497782b2 0xd5e1ab876082bb)) (q (w 0x88a3b0c00912c5 0xc40004223804e 0xc601386e68003 0x29228ec0270a39) (w 0xd5437140a58c8e 0xcf6002833c86ab 0x32aa371c3591d4d 0x81401a46e7804e))))) (q (q (q (q (w 0x258e06c816e806b 0x25ee3118b490931 0x389a4c5c1391635 0xe044938d1703be) (w 0x271e0688e66924f 0x29764578c190821 0x252a53ec3371905 0x1cfc3f44a818b6e)) (q (w 0x33ea3f4c8e51cfe 0x13ac3fa4a858cc2 0x14dc4d884ab1cfe 0x2a7635087ea9527) (w 0x3192557c3471749 0x2c5a55ccc5903be 0x23a45354ac383a6 0x22144a8867a91d3))) (q (q (w 0x266a535c87510ce 0xaa41454ad18846 0x2b4e3a2889e8517 0x2eca474c8e9103d) (w 0x268e0d489a303b6 0x2b7e43284eb10e5 0x138a571c3710929 0x2502582c4df1966)) (q (w 0xf5c1db4b0d89ea 0x12c458687f0876f 0x16b468e85b2961f 0x12ec17a861c9623) (w 0xd3c40c42f5896a 0x5e40bf8b0d09a2 0xbd42d687f10756 0x16dc2e085c310b6)))) (q (q (q (w 0x7321a7c52d0b6a 0x27041a787c509de 0x154c2a7862511ee 0x1edc3d3878510aa) (w 0x17f457289b711ba 0x29844308577004e 0x103c1b48560839b 0x105c488819f0bc6)) (q (w 0x103e21f8d8e869f 0x12d640381711515 0x12ee01388e50e7e 0x13be4b18c4f0015) (w 0x294a25dc4170975 0xfa2296c4111422 0x21c26a8189068e 0x346c62a8863082a))) (q (q (w 0x5bc52784bb0042 0x328c005852d10ae 0x13645318c5487d3 0x328c00583e9026a) (w 0x62425d826c87d3 0x21c50b896110ae 0x293c5088d1b18aa 0x9b60b784ef1482)) (q (w 0xa0425dc62110bd 0x1fc406282d704ea 0x1bc42a681951086 0x6d441881b90f8e) (w 0x9c136813518aa 0x23943c187988bc7 0x178c0bc88571362 0x104c46e84170e92)))))) (q (q (q (q (q (w 0x4d40138c550046 0x26c22f1c26d0242 0x215c19c81e511d6 0x13944b0886304a6) (w 0x22bc28784170046 0xf1469f8a2111f2 0x4d442181010bc6 0x9b61368121100e)) (q (w 0x178e42b84ab144d 0x1d6230ec97114fd 0x18742f1462186d2 0x5bc27780b70fe2) (w 0x9b6013826d12e2 0xfa22f1c9cd10c5 0x13bc0108a210a7e 0x328c005852d02de))) (q (q (w 0x153c55943e984da 0x37dc21c843308ba 0x2d43af8bea89df 0x27b4139818f03b6) (w 0x2d642b8417004e 0x10d42d6845d0a9d 0x13bc0c480b50be2 0x94462a80fd010e)) (q (w 0x22bc20a83810046 0x4cc13684d90a5a 0x4d4097812112e2 0x2d465483e8816b) (w 0x9b6275870c816b 0xfa6486812d0ead 0x28cc2d8822d04e5 0x7f4561827289df)))) (q (q (q (w 0x21b2277c08709de 0x344410452d9cf2 0x3143fc45f19072 0x187657184991072) (w 0x2d7a3abccd310b9 0x17c23acc40307b2 0x126424a87511a0e 0x37423afc49516ce)) (q (w 0x21b62998537083a 0x23ae13082650325 0x1b920b1cd4302c5 0x316a372c06b04be) (w 0x308c4304a4f800a 0x148a529c85d10b2 0xec42024a639cca 0xdc42a18b1494ff))) (q (q (w 0x2ace73581649517 0x1f4a115ce650455 0x34435088331676 0x1eea586c8d911ae) (w 0x396442c4b1783de 0x396c41a4b1b90ba 0xda447e8b2a966f 0x2d16068883e9683)) (q (w 0x21fc43c8a8b10ed 0x1f5c1fb8ad89693 0x2b4c4454ad990ba 0x1c41aa4ad390e2) (w 0x32c6dc407183da 0x7440e3855e8197 0xe5448585ea9697 0x152c50a43958726))))) (q (w 0x2d3e58e81fa9217 0x2d4642585431091 0x23925a9cd091075 0x8c5274b578952) (w 0x2442527c25318a2 0xe841b34b5b83de 0x3a18906 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,47688366808428672603897123629693132814),(1,17531416866987303042629638),(7,1188999232510689289),(19,63),(20,1094477526070411414),(21,13577348635934797389872),(23,65288746528713412862705809),(24,8855085730906832756774),(25,109412682498185),(26,76170997623352613364146330),(28,4612122900030191558685),(35,138544975421531),(40,1121499123834839191),(42,9298240006267967332491),(43,83017288900622),(44,9298010291897223168156),(45,517964540789899290),(47,8043492070650799120522),(48,1117019166458962054),(49,1094475326912929942),(50,15100780560),(56,3800385095994014294027),(66,129666223386726824151810070),(68,554660008236435892330417979527),(70,37782510941179011878084630),(71,133603213631566),(78,129204428857483),(82,1035928528602734689),(86,13651680614313189130290),(87,73752592536779443454320793),(88,65289853396423623583121544),(89,4462655056206179551408873255616652),(90,120410416210079),(93,851248505401106459),(97,1558308699096301594),(101,11437260581316103290899),(114,100066162573463),(116,1540284404378034201),(119,9150638968851158327395),(120,1040455772025577647),(121,8782503735888970096005641551355918),(123,1292583126337929242),(124,15099723792),(126,837765749569536138),(133,995415378242396298),(140,282277532887434866873424109578),(145,9298253517065574342815),(157,837756402579759239),(158,11142617080943813640206),(161,24181431311156688969744398),(164,8634112168221497196715),(165,8276139231400080858977336694308914),(166,517946946456313882),(169,1040432681274695830),(171,7489896066714010370090),(174,842272098110136459),(175,224306882355276),(176,1139513521673158810),(177,931005871429744086342015844406),(178,1288063580369010710),(179,1288063580369010702),(180,1288063580368977934),(181,10551816850382935736334),(197,222104838832168),(205,13208413748962376736809),(223,9150666050926625734753),(224,1558357079218675738),(228,12765561280205473407007),(230,9150598490330581835879),(235,842272098110210202),(240,3357676757270204243997),(253,9150666051479267508390),(264,9298240006267967193133),(268,1117015865373171770),(271,128452353101016640017219596),(273,1089999768120098866),(274,1135037413930393772),(275,1094503917571096749),(277,8929278093848820039706),(279,1062978719843836079),(281,72543814246047864993816657),(282,127008760971335),(287,8523238031402607042710),(309,132503232192657),(310,132497661468763),(311,1139531116342124698),(312,1117019163707097185),(325,34456525938062699905761286),(326,279255614570602510),(345,7707625170669437038695704552898632),(346,15100747806),(349,123708950896775),(350,134702188298408),(358,157785824837654),(361,102816753819818),(364,12215058455),(366,851283145722814619),(378,4464512927989814886425),(380,2103172047373022330904),(387,101716571013289),(388,1139539913509134509),(394,1414163272303001642),(395,1414163272303001626),(396,1414163272302936090),(397,1040455772562309254),(398,1414162721943142426),(400,50031738740758),(414,932345739924955275),(421,103916131229846),(423,59489078611643519304379446552884011050),(424,8634112174271025463430),(425,1288079525166702606),(426,463901001343385614),(427,15090724712026491559950),(429,729113),(431,15100747792),(437,37783175096029308116254751),(438,67797402372312750923445173886997069834),(439,109412029908202684592807978),(441,57496048109911268933630241918958125078),(444,103375185313602399072010312),(449,8043735295270669844679),(458,34155438284886500071055374),(459,10551816859179364335633),(460,120410416431258),(461,121510599196879),(462,4612194984015327379516),(463,436897547735842838),(464,1058466323519627468),(466,1094503917571219657),(467,1558308699163549722),(468,72846304000435343800713352),(470,27506161805062804009533446),(473,981818807586906134),(475,32039633637626512138633226),(481,1053963273782313099),(487,12618090917005437296662),(495,7707625169460437423097580949741640),(496,8855446083207043825808),(498,13893214406),(499,114905475416126),(500,71031734548770148672823434),(501,11621863147636018077725),(504,1139539913509036205),(505,9298240006267967611082),(506,596757527387959531282957123718),(507,131951059410991),(513,1504246261309063238),(514,1504246261309063182),(515,1504246261309030414),(516,1504245711217672206),(519,1085491219147350155),(525,37783175050993310500118550),(527,86446239720617420114878486),(532,1747449987371507729),(534,66499000698567076326113426),(536,33853465102418673280843848),(538,132505379938511),(540,123709286916303),(549,53331683164185),(556,3039294),(568,11437526291494759424041),(572,9335142475223409205418),(573,1094503917571219669),(574,73148646149313139567640714),(575,1103511116020621519),(578,1058449279075868826),(580,15637799081),(581,1094443435035156509),(586,188022394601542),(587,1540279456575832086),(588,188022394601494),(589,188022394503190),(590,188021991850006),(594,193528878342224),(599,1098993770350174322),(602,87417684697116),(605,124258908258418),(607,136903761952921),(608,136354476007629),(610,436899195795005465),(613,1558296054712647754),(614,842274846889312426),(615,508963937866727472),(616,1558296054712582170),(617,1558295504352788506),(619,1540350927046377494),(624,990912328102002771),(631,594282250960533741968108675222),(632,2072696),(638,1837521980522823709),(640,37480131907821365445066780),(642,123709890977992),(645,139103053766856),(647,1139531116342493384),(648,121510733349021),(652,1396146674501730335),(653,106394770402106484743864417),(654,73448995856122863337988127),(655,29319845686886377174810646),(656,34155733486838173420216342),(657,12765628834750780792858),(658,1089999768119722022),(659,1504258905759932430),(660,15090724715874782257166),(661,355818457503318033),(662,1080990368231456839),(664,1008915723844190230),(665,193520556802136),(666,871585959134110393705593700449),(667,193520556769360),(668,842274847224881318),(669,1540297598517370905),(682,109415387251655096578826282),(691,2809918),(693,8965964399369407094918),(700,1032515441575152628214060523546),(704,32039633624114613744893967),(705,129204361732241),(706,45084674867222),(717,1135036313881665675),(718,7708172341677700124820318760296474),(722,13872496542763753201761),(738,436899196801892378),(739,61147003124512628533347499552801423432),(741,132505043869767),(742,8892398125847945208020),(744,9335110971468507898056),(746,1040455772226838663),(747,824256599686324359),(753,9297667978736748183600),(760,1035927980457377815),(761,1121499123901980838),(773,4612208498113751007292),(775,100615985512583),(777,1121499123834757255),(782,103371643899063401802514511),(783,1974368),(784,235858599542806),(790,34086941048846),(791,121510666330258),(793,355818458577100826),(794,6288294709540321106910483858055195),(795,522480784197009458),(797,842274846687944858),(798,1139545412208287850),(801,102816082665626),(802,9298276039463032750258),(808,127558852329543),(809,986391135013560455),(810,544992733677682713),(816,2744382),(818,13577938674006771957840),(819,940910601039015841510602686524),(820,9150688574425945243852),(826,6936818045460759527558),(827,10268844060),(829,3984978655114472964138),(830,3539006),(838,213856219643910),(839,126457730384006),(840,216055242899462),(841,218254266155014),(842,213308745809960),(843,222652312666118),(844,224851335921670),(845,224853617901608),(846,1080987069696835665),(847,3481969),(848,3514655),(849,3547451),(850,37782916774058281973399612),(852,3350797),(853,71031291808897980798419078),(855,1585335794821455960),(856,3514641),(857,3547409),(858,481939041164967978),(859,4612122917623183138847),(860,11812519982),(861,1751932692720738310),(862,1540364128098123798),(863,3383583),(865,468430992672538662),(867,846782120068758964697514983430),(868,3547423),(869,9150566911255912357917),(870,220455571390504),(871,1040451924674601105),(872,3187043),(873,1089987120515678387),(876,3350823),(877,3186987),(879,3350827),(880,3187015),(881,34155733468823774910734358),(882,34155954793723862943391761),(883,1116992773346967574),(884,86446682316374402262327318),(885,1135030259722166361),(887,168780672630856),(888,3449143),(889,3547447),(890,9298276032309361516649),(891,13577366650333239771184),(892,8707921672962785788108),(894,986391133134340230),(895,218258695880776),(896,12322933991431280402446),(897,3285347),(898,195168951697480),(899,222656742391880),(900,157233854013466),(901,3394610777814538117142),(902,1974396),(903,224306009833544),(904,48383209693215),(905,30830486416546749686562822),(906,921139219441970303187357958226),(909,1085481321395085451),(910,1585329197751697425),(911,8634062628076712550547),(912,3481935),(913,3514703),(914,1013409982320877591),(915,30829600828698431366184966),(916,186372858675272),(918,1711502556964552764),(919,12765583798203610259485),(920,4243188036700694315030),(921,104576326593708772664172570),(922,3514711),(924,13356005721448725102666),(925,127005338452103),(926,932353981027123262),(927,563003285104476189),(928,3514715),(930,508960090113040446),(931,9335137998015013806255),(934,4464634531777159290905),(936,1540279456575709215),(937,846779544954421395),(939,131955220553809),(940,6774587279018832520536411041497158),(943,103371644007166290231492690),(944,73148682898672905106964619),(945,3449191),(946,3481959),(947,563003285842821182),(949,856725237389638863760793190426),(952,76170591596771825752195126),(953,3416427),(954,9150666050929377599622),(955,37783396492986989851140125),(956,48383209750550),(959,1015920),(960,37480832969660159670714408),(961,16979337305),(963,138546586230899),(964,2072672),(965,1134992874514653275),(966,11585118278274758623261),(967,1015904),(969,113813010260060),(970,3416435),(971,3449203),(972,138548934877277),(973,1558330689328922698),(976,4243124977508542398470),(977,1823983689688825871),(978,3948017612972844769342),(980,193522167455836),(981,13893156945),(982,8486344547653704138899),(983,1040432130981437511),(985,1099011914909565140),(986,1974392),(988,4612231017210392854588),(989,32989308600346),(990,102816753819802),(991,828762948495466634),(992,247715023680618510),(993,414381199000584218),(994,4612231017211466842174),(995,3440702),(996,3473470),(997,4243215057748501323838),(998,36573880323514957748928556),(999,10671595536),(1000,11437499272096421175318),(1004,1058470171944280203),(1007,8486322008206566809616),(1010,1085496716705521803),(1012,9297861658260877738046),(1013,428),(1015,1116994972370542650),(1021,1053965468308422745),(1022,1540279455770402841),(1029,463919145432891414),(1034,100617059385479),(1045,500184299868538469886584078382),(1063,6936818041062511763590),(1078,15054128499941815550031),(1079,916148777717380262761379512370),(1086,5906153494),(1092,846820508149536170097108516886),(1097,129207314800794),(1105,1540284403572727833),(1107,128658296430691),(1108,95667176218673),(1109,120410416078987),(1110,14832836817),(1111,13893189833),(1112,11142342353119804121105),(1113,13208904651218371756102),(1114,9150621011627119288416),(1115,1139531114798792861),(1116,129206509478033),(1117,100615985512586),(1118,53332220182587),(1119,13355924648408021327914),(1120,8264979067335235330075),(1121,1094503917638443206),(1122,8670902060383414247575),(1123,4464481395094096912398),(1124,134156727279763),(1125,4280162597888548552766),(1126,73148683042801838890270855),(1127,1544788004408262687),(1128,100617461899411),(1129,2892063),(1130,43433863667734),(1131,3506238),(1132,34086941048854),(1133,34086941016078),(1134,3383358),(1135,544992735422562360),(1136,29319698112933787498397718),(1137,132503433502889),(1138,53332220182590),(1139,842273747041992851),(1140,76170591758951444814364702),(1141,98967926202513),(1142,76171477315281164759916679),(1143,544999332492329016),(1144,4243233078742872473638),(1145,101717107900569),(1146,990912328638914707),(1147,4464634545523806371902),(1148,1058466873409683663),(1149,1085496714557874315),(1150,74962367014719950362837190),(1151,1288072927291629590),(1152,4612194984016132833342),(1153,4464621029225822404656),(1154,416),(1155,116562259992721),(1156,1540294300586934342),(1157,1094503917570711699),(1158,129205167055014),(1159,1058448729051619463),(1160,11142297321521979711530),(1161,9298212941231439978587),(1162,1288061931101593614),(1163,1094478076094898346),(1164,13893189703),(1165,8264857502583775559738),(1166,100617260548135),(1167,108205613165563492789141574),(1168,1585329197751664657),(1169,11142315338119512449038),(1170,1121523314097250473),(1171,9150666051477992497287),(1172,1094477525801844870),(1173,123708951281809),(1174,8634062628076712738963),(1175,1135043461982617785),(1176,14020088512500382261301),(1177,4237642543515028428393852329292736487647207468),(1178,103371201177208933120147526),(1179,8043298380677013618710),(1180,1085496714893582504),(1181,837771247731761298),(1182,10536878104),(1183,121504357154906),(1184,10268442652),(1185,1044962122311065775),(1186,8338468814851498491950),(1187,12214067223),(1188,37783396492990289057349692),(1189,4612172460518827057181),(1190,1139513522008596634),(1191,3514721),(1192,9298240005718076661856),(1193,3383643),(1194,851283146058317978),(1195,2842939),(1196,3416379),(1197,4611951758295274070038),(1198,102814874558598),(1199,8855473083357954695207),(1200,1013431426891784399),(1201,87421510426759),(1202,3481903),(1203,436899747497205791),(1204,8486326530506415587462),(1205,123709286916174),(1206,3099395317538511470598),(1207,1135043461982617789),(1208,120407194820742),(1209,3449175),(1210,396355253806817306),(1211,436899194788372505),(1212,13651153631026661310514),(1213,12618667418991171665942),(1214,842273747646120104),(1215,463901001410535438),(1216,3547439),(1217,96768768712843),(1218,1040432131183337622),(1219,1117015865104736310),(1220,2892119),(1221,986391134678147211),(1222,3416445),(1223,1121496924475826326),(1224,1058466873409667279),(1225,213310893555784),(1226,517946396431958042),(1227,132506587684998),(1228,1040455772629557383),(1229,53332488618046),(1230,120409073901718),(1231,842269349062525062),(1232,102815008776326),(1233,8966176068551893704873),(1234,102815008735371),(1235,1085494515534741673),(1236,103375628089504462335557650),(1237,409861654910853134),(1238,14020520895449146466411),(1239,1094504467595583658),(1240,193520556802128),(1241,3383631),(1242,2892111),(1243,3416411),(1244,1058470171138973835),(1245,4243165518152600174618),(1246,1094503917571162290),(1247,9150404784419448447030),(1248,13872496542763753201720),(1249,986399381686542483),(1250,8080583716078418067478),(1251,12618036862264231256095),(1252,1044962120432017583),(1253,127005875364010),(1254,4612194984014522073136),(1255,102816082608267),(1256,15100354663),(1257,1058470171944542347),(1258,1139531115805499549),(1259,13208413754460270542886),(1260,8633787858466026315806),(1261,8634112177563386011744),(1262,1053962173465305226),(1263,129207314800841),(1264,102816149790859),(1265,129205167055017),(1266,842274297670213779),(1267,1135030266030686301),(1268,129206173802669),(1269,100615582834826),(1270,1080987070167130256),(1271,1058449279075737739),(1272,12322780866295170981919),(1273,127007553347719),(1274,9298140900131283918875),(1275,1094503917571063974),(1276,369333656042594318),(1277,10604437518),(1278,8633918497494601515146),(1279,1094477526070509718),(1280,1918659564040838266886),(1281,32340684347767820887670790),(1282,72844680538322124993282214),(1283,91277847263391892178780174),(1284,1612380482732572742),(1285,1085468127255675049),(1286,100615985488010),(1287,37783101309056311812931632),(1288,114363102060679),(1289,13651153631026661179442),(1290,133605830647955),(1291,990912328639144095),(1292,1288079525166899231),(1293,13651108587333000847410),(1294,13208332681418425950255),(1295,129207784136843),(1296,129207314800838),(1297,119857237205085),(1298,7464550728467797728603775821422622),(1299,8080367511959618699286),(1300,129205167063215),(1301,990912328639144083),(1302,3481963),(1303,2039932),(1304,12685009069),(1305,11745444009),(1306,134706416476306),(1307,132505044328583),(1308,1094477526070542490),(1309,13355960682153647882282),(1310,481918149437308975),(1311,986391134678106271),(1312,1058466323049865370),(1313,56221876731642479375466634),(1314,3579069212449138884614),(1315,123159127982193),(1316,9298167939323516395550),(1317,136351656902713),(1318,15101190342),(1319,70730646931628243549544618),(1320,113260301246486),(1321,13577920662914648899632),(1322,13577366650333239574576),(1323,113261375897622),(1324,85770296074299),(1325,10604437530),(1326,130306356666570),(1327,126457729998987),(1328,1843324),(1329,3948017612972643303450),(1330,120410617782426),(1331,1080963428250878096),(1332,15033139280),(1333,5111761502069503500065462410526762),(1334,136351858401432),(1335,102261762416683),(1336,123703447691379),(1337,932341340536184971),(1338,824257699667894444),(1339,8486439136440018600103),(1340,129204361674891),(1341,3023201),(1342,14020088509751536082989),(1343,12322906976431257542670),(1344,37783101309056311880015901),(1345,1094498968963555482),(1346,4169428074854848012302),(1347,6715398548333900587023),(1348,309514329630174494103362068497),(1349,108203325485551235583762511),(1350,1288063580369010713),(1351,1094498968359362743),(1352,133056142303399),(1353,12987642854854590472272),(1354,9298276025712023183453),(1355,4612231017210124419128),(1356,53332488683582),(1357,8670983144970466771151),(1358,287),(1359,4612122917624525439038),(1360,127007620407462),(1361,1099011915513651410),(1362,8929264587446643253417),(1363,986391685037965471),(1364,7505387856700126030729720984199195),(1365,1288079525166702614),(1366,3357681261970483920902),(1367,9335146978822566682758),(1368,73448995856160252103032966),(1369,27808651527887142542065686),(1370,8633913996643820191879),(1371,1288061931101593622),(1372,1040455770481967273),(1373,12765709902292852490266),(1374,1013413832088191132),(1375,114363102093451),(1376,3579082731499056414794),(1377,100617193595030),(1378,1139539913509396685),(1379,1139539913509298381),(1380,1099011914909311159),(1381,13577312604388663763017),(1382,355818457503285265),(1383,911193692718559914615343013959),(1384,436899746691923985),(1385,74962256262181963698995262),(1386,1085494518957400233),(1387,1585333595798102089),(1388,111230030490288337657126959),(1389,8892339543313627709486),(1390,9298276039463033012434),(1391,9298140911124588765262),(1392,120410483581133),(1393,1540287703315791951),(1394,3407934),(1395,563003285641347101),(1396,100616656593031),(1397,563003285842886718),(1398,9187487469936544645264),(1399,8966176068551625236614),(1400,56221766037669437796352171),(1401,8301854575722788700294),(1402,32438948806682),(1403,1058459725509836934),(1404,279253966913945622),(1405,544969643463688217),(1406,113813010128967),(1407,1288079524898267165),(1408,132506252337354),(1409,1585329197751697487),(1410,1089991519904153746),(1411,109413756493959),(1412,8486331036855090659496),(1413,6936818045462168944774),(1414,7600878292669514899482),(1415,4612231006765099737177),(1416,1058470170803470504),(1417,133605831123122),(1418,13208413754460270772294),(1419,481918149437284378),(1420,116010826260627),(1421,8855473049821239558200),(1422,1040455771153162409),(1423,1121523315976364201),(1424,1121529913046130869),(1425,8966176093294126809288),(1426,1044962122311344334),(1427,11409866798),(1428,8966135536155247419546),(1429,15436726343),(1430,1121496923670519958),(1431,1058472370967634059),(1432,1396146674501828639),(1433,1841989291568349190),(1434,98416425255046),(1435,8043618185727237677083),(1436,224852208443402),(1437,10551893428619366842385),(1438,193522167455824),(1439,94909975052706117683920943),(1440,74962367014719948685115463),(1441,3099408830539973672970),(1442,1116992771199328279),(1443,186368428949510),(1444,7261716727097430491967127309467727),(1445,1612345298024603689),(1446,916142128071627735384957280306),(1447,74962256293718160569720998),(1448,8634112156672665083962),(1449,8634112154473641828406),(1450,990912328102273181),(1451,66526963695678),(1452,1089991520239968395),(1453,91277847448039477437923375),(1454,940939013525403965817992208413),(1456,76171292834334579537576138),(1457,9298240006267967471818),(1458,157233854013454),(1460,111225787599529900205940815),(1461,120960977551387),(1462,76171182131347190535807180),(1463,12765709898993713274909),(1465,931039717331005828323848421448),(1466,14020088509751939129436),(1467,76171477315286115515269330),(1468,1094504467595583690),(1469,1139544311555596466),(1470,1504253408134668358),(1471,123624987840968476690931730),(1472,103375628089504463544025158),(1473,130305953980587),(1475,222108463186019),(1476,1085496717980950733),(1477,827043686533867342118183862342),(1478,1040445877024604298),(1479,1094495670428229779),(1480,1058466873409265803),(1481,8486344547104015343750),(1482,127008761258150),(1485,1585335794821431325),(1488,8929066404872709161106),(1489,1139544311555645621),(1491,1058472920723611783),(1492,1089992070801252557),(1493,6899906535768945041562),(1495,1058470171273437386),(1496,109412029908191688335450154),(1497,1094477526137757862),(1498,139100906021032),(1499,8560329705972183711912),(1500,8929061901822569136274),(1501,8929264565456209174663),(1502,1540294299177181203),(1503,1085496717980852429),(1504,1121523315976560841),(1505,990912328638898323),(1506,8929070911221921120426),(1507,436893149017923609),(1508,522480785270915134),(1510,842273746773524627),(1512,8966176069101918019757),(1513,1094498968963309715),(1514,10551803352778528759833),(1515,2974049),(1516,986403230916870298),(1517,1094478076094898330),(1518,119850727104539),(1519,73450729886136926427529384),(1520,76171255940846431783051471),(1521,1040445877025063113),(1522,1058462474557808840),(1523,8670987639222433071242),(1526,4169450602750334599185),(1527,986399382491603098),(1528,129206576603275),(1529,76473708738656327737770163),(1530,12322934001327489499150),(1531,13960339531),(1532,8966176086144348250251),(1533,127006881923177),(1534,2434178864865948489930935166894132),(1535,1121529913046376658),(1536,8966176086144348250259),(1537,13893156939),(1538,1094477525197996179),(1540,7626493056676983223126425174900808),(1541,13892198471),(1542,127007486197895),(1543,990912328840200339),(1544,1094495670428213395),(1545,1044962121035997319),(1546,500916249596007452945182734355896176640080),(1547,102816485187731),(1550,114363102470279),(1551,1540294300586934294),(1552,8929066404873044705419),(1554,896344759624742151614636867626),(1557,100616522227758),(1558,10671595544),(1559,116009685147786),(1560,8375664079363223412871),(1561,716158658924912719),(1562,12987156414964926521435),(1563,8855491084563197567006),(1564,1058448728715944075),(1565,139100435456054),(1566,1842004685268148230),(1567,1058448728716075162),(1568,1094503917571096746),(1569,14020088505352482938909),(1570,1824007878944710662),(1571,102816485294234),(1572,8855419053355559501905),(1573,1139531114798727325),(1575,120407194804371),(1576,1035927981598785670),(1577,109413152407687),(1578,1053944579131490442),(1579,120960977551507),(1580,1044962122311000233),(1581,1053962173465280650),(1582,71032730812578761746538634),(1583,1094478076094660755),(1584,128106460790951),(1585,1121529913046163637),(1587,103366643761299),(1588,10551947471814895312910),(1589,1040448076048335047),(1590,1139531116342476954),(1591,120410416398475),(1592,986402131471908998),(1593,15975159617400802197518),(1596,109412398870107956041179215),(1597,8966135548799832473746),(1598,129208052998283),(1600,67707520536673203482886280),(1603,1121493625538412688),(1604,8523413684433464967302),(1605,8892339564757392293904),(1606,3383355),(1607,1666447868322136114),(1608,1085496716839960746),(1609,31131758528153741401669642),(1611,17833574498879822037737478),(1613,279249568330498086),(1614,11437499272096421175334),(1615,76171182131347190535766170),(1616,76171182131347188388020378),(1617,120410684514451),(1618,1040455769877831815),(1619,1657439569421631536),(1620,120410416038027),(1622,100065759912075),(1623,13892198475),(1624,828762947891486858),(1627,1121528813870399654),(1629,11585118260682304167978),(1630,6899906538517589876886),(1631,1094503917638443174),(1632,9335174031210079281335),(1633,129207784546474),(1634,12322906976431257542726),(1635,13577312602188029493265),(1636,3357663246472329019406),(1637,1135026959375073342),(1638,132502896558225),(1639,1085496717980573866),(1640,12322888965331215573009),(1642,13577731441903123890273),(1643,100615985512595),(1644,113260301246479),(1645,23575750664013640577925126),(1646,164378196393990),(1647,17531121683048928624328710),(1651,842272098110234792),(1652,102815008759955),(1654,824256600088977543),(1657,8855364983771751915550),(1658,6862999539571422969994),(1660,8523328107792261324935),(1662,12765628834200420605963),(1663,8634062630277010899082),(1664,136901614297260),(1670,1139513522210095274),(1671,1058470170803527855),(1673,134154512908402),(1675,127005405601927),(1676,96768768680071),(1677,96768768532615),(1678,130304208887976),(1680,132503232192687),(1681,1085496717980590253),(1682,1094477526137757831),(1684,129207314800711),(1685,990912328639144093),(1686,13355929156955920621615),(1687,9298140884736309698590),(1688,1121523315976298665),(1689,614090803558139179633424580776),(1690,5030631863957386563715866889134251),(1692,8966135553748842905754),(1693,76171477315281164491440278),(1694,981901830581215370),(1695,129207314809039),(1696,73146875099735434166681735),(1697,1116992773347287094),(1698,1117024664621293736),(1700,136354475475033),(1701,6899911046515666509959),(1702,927825092632322126),(1703,8929061902373466046630),(1706,6936818041062713122950),(1707,9298167934925336166493),(1708,8855364996965891448886),(1709,1040455772226789511),(1711,120410617364573),(1712,13208386729564038815782),(1713,9298086833846011830353),(1714,986388934379520134),(1715,1135033563760001095),(1716,15100796956),(1717,1094475325906346131),(1718,13356577678601401155626),(1720,12618117945200270843926),(1722,9298253512116429856951),(1723,8707921672960638042284),(1724,856730677555827116400691798094),(1725,6789226074074862731402),(1728,10671497312),(1730,76171182140359338062487722),(1731,9298240006267967250602),(1732,120410617364555),(1733,1040432681274720431),(1735,114363102224523),(1736,8523238036351483216022),(1738,8486430115495793778730),(1739,13208413754460270772262),(1741,842273747645841542),(1742,1139513522210095258),(1743,74962256293718160435437736),(1746,8486430115490425069607),(1747,8265123242997524987979),(1748,8633913996085943459883),(1750,100066162573335),(1751,10551947470166701629457),(1752,3473467),(1753,8965964399368870363290),(1755,73450877460084016599351430),(1758,1819518574713471015),(1761,157785422086166),(1762,109412398870107956040917039),(1763,1099011913835569335),(1764,37783101309046415067316241),(1765,76170370235846239772459062),(1766,1824026575072108616),(1767,1094498968963342483),(1768,1837537373954220104),(1770,222109000056931),(1771,1040455772629491847),(1772,13872496542762075299913),(1773,1085494518957334697),(1774,10847144907794660253719),(1775,9150666051479267631279),(1776,9150666051479267565734),(1777,1842038771873669164),(1778,75264598429064819509657769),(1780,1094495670428459155),(1781,1914089222441812010),(1782,12987070839973862924305),(1783,1058466873409659027),(1784,100617126535303),(1786,37781108826483329887191071),(1789,4612194984015730008106),(1790,1094498968896159890),(1791,123709756661965),(1792,1751930493697449994),(1793,299598718729367594470465421318),(1794,117581244339748101895807014),(1795,14020088509750865256508),(1796,8966176092742692946054),(1798,1062978718233125037),(1799,129206173704365),(1800,8929061901823307538601),(1801,127005875372207),(1802,2891838),(1804,1139544311555612853),(1805,9335147005214604058805),(1806,114363102445643),(1807,4243233078743140909098),(1808,103916131229862),(1810,13356379571894910541866),(1812,9298001285247925452954),(1813,11745411121),(1814,3288653839),(1815,13208332681419029930031),(1816,76170997447705630625464474),(1820,102816082665617),(1822,1085496717980688557),(1823,9335147005211651268781),(1825,100617059377297),(1826,113259361722383),(1828,16643792985),(1830,9298140877039728304144),(1831,307045703955184262902547415102),(1832,981884780364947479),(1834,409861653031788558),(1835,981871590655615111),(1836,4464621029226359275576),(1840,851283145454321821),(1841,4612208498113751253054),(1844,9298212975316300472413),(1846,98967926169768),(1847,108203104088588605979025455),(1848,111829881506892948152139803),(1849,1058470170803527819),(1850,10551893428619366809617),(1851,15827720796441258975263),(1854,1855545175393804336),(1856,1035911484024823897),(1857,9298240005716868702286),(1858,71032730817082911062605962),(1859,1585320401255915597),(1860,1544784703926820886),(1862,14905478146905801613352),(1864,111225787635561995961163824),(1865,1080978821413699752),(1867,1040455771018895529),(1868,1080972771884539985),(1871,9298240006266692165771),(1872,8080516178031825715357),(1873,86871620378763),(1874,226505905602640),(1876,28110587807869520008265734),(1877,184174707966032),(1879,2351166),(1882,481917599077490714),(1884,15100796952),(1886,10671497240),(1889,10671497244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x332a241c0270cf9 0x1c8c2044b5f804e 0x2dc636e81f696cf 0x20c25c2c2fb0325) (w 0x9c14649f993f2 0x110421f83f6851b 0x2e662bb8e6e972f 0xd9a5cec89310a9)) (q (w 0x266a1d2c47b074a 0x9c472447b804e 0x21845d2c4a9173f 0x1a245d6c857082e) (w 0x14445e14bcb8d0a 0x9c3b34bcf88be 0x2f0e5e1879897d3 0x1cfa5f5c4171749))) (q (q (w 0x108c4724c07804e 0x12ac5eb85369833 0xeac0f788570b4e 0x315441684170882) (w 0x23c4f984151086 0x1fc42b9854107f2 0x6ec4fb885b19f2 0x112c3f845a78702)) (q (w 0x2f5e42b802701ba 0x218c2f0867f14a5 0x65439c859f0abe 0xb442c80250a86) (w 0x28b422587f119f2 0x23743e487850eca 0x2f5c42b83ab004e 0x5f45114bd790ba)))) (q (q (q (w 0x235c3f887410996 0xf1442a8453098a 0xeac0138bd710b6 0x110c220885f10ae) (w 0x2c20a8413082e 0x30405887f097af 0x1cd424a849d093e 0xd9c42a845311ae)) (q (w 0x217c01388b91a7e 0x1cd45de8a028163 0x149470f88d70332 0x9c15380b110b6) (w 0x17ea058c85910be 0x167c2ba85b504d6 0x1f243b28a2d0aba 0x19dc3f841998a86))) (q (q (w 0x127426980c10212 0x114c46b87350e82 0x216c69f826b90aa 0x333441680b10332) (w 0x3422184110756 0x2c6013885910be 0x104469f83ab04d5 0x2e120ccc85f004e)) (q (w 0x12042e980ff005e 0x2f841d0850f0b5a 0x2cb4430402f86ce 0x159c48440ff8952) (w 0x1fc4017885501fe 0x11042058857178e 0x217c45c8199082e 0x8405880270a9e))))) (q (q (q (q (w 0xe041be8023003a 0xd6c24d402f86d2 0xba418187f10182 0x1cd43b28b1510c2) (w 0x216c2a188d70f92 0x2164058885d005e 0xdf4011801d0042 0x9c5eb83690702)) (q (w 0x104200ec85f0016 0x216c20b81ef02ae 0x20b44218e8511ca 0x217c01380b5026a) (w 0x215451189ba805f 0xe0442c854f005e 0x12ac080885f06d2 0x12ac39e81770fe2))) (q (q (w 0x5bc0bd87f110ae 0x2064070817302ee 0x760058027003a 0x34e2017c181100d) (w 0x206428e88551bfe 0x20b475a810102de 0x210c2cc8c550a9a 0xbac13a83f9011e)) (q (w 0x235c5878e768163 0x218c43088df1032 0x1a1c4e8817b10aa 0x2c442d83c50d06) (w 0xdf401082e905da 0x9c20884130756 0x21641fc808f1086 0x2c642b844113e6)))) (q (q (q (w 0x2c40da81af14ed 0x2c642b844113e6 0x55e08082751d69 0x666070816f05d6) (w 0x195a135cec31031 0x12a443083030c72 0x2ba42c98537093e 0x1d242d3844b0fe2)) (q (w 0x10f420b802711ba 0x143a1d0c443120e 0x5bc09f83c508ba 0x2c07081730246) (w 0x23e221ec3f9011e 0xe84005444b8a22 0x21843868b1a8743 0x1d0407f83031576))) (q (q (w 0x45c26288d70fe2 0x34fc21e88551032 0x10441d5808f1086 0xfe401389f306fa) (w 0x8401182e905da 0x2c05883a10826 0x40475a40ff803a 0xf4462a8a83105a)) (q (w 0xd9407f885b0a9a 0x27cc1fc808f1086 0x8c17582750822 0x2c41d084130042) (w 0x9aa07fc00b003a 0x20b43a0851d0e5e 0x216c62a885511ae 0x3fc1b383bd0776)))))) (q (q (q (q (q (w 0xdf4011802105d6 0xe8420884130756 0x7404788430162 0x7600583f9004e) (w 0x224c22e844b0275 0x28bc52940b186c6 0x2f2c42e83f714aa 0xfdc52a40ff882e)) (q (w 0x66440c413b90ba 0x9c3e489651162 0x325a135c85b03de 0x218c51e8eb5066a) (w 0x95c175868104ea 0x19c491825b00ae 0x9ac42e81991032 0x210c3e48965001a))) (q (q (w 0x29da0ccc85b004e 0x6640dd81af01fe 0x9c11b88dd0f0a 0x20b207fc85b0fae) (w 0x3fe00580ff156a 0x40408b860f1031 0x217c31e86788333 0x134c55d845310c6)) (q (w 0x1abc490877e835f 0x12ac0d789530e92 0x5d40a887f110ae 0x5bc09f8171029e) (w 0xeac2cc87d701c2 0x6640da82530b52 0x2c42183c510aa 0xb8417d8e6c827f)))) (q (q (q (w 0x1fc413a80dd0bae 0x1b243518a8d063a 0x20640a8c67d03ca 0xf1442a8199027e) (w 0x94c1288843004e 0x4fe07f800b036a 0x944421802702a1 0x54600581b504a6)) (q (w 0x3842088bcb09dd 0x6be00581b504a2 0x3fc0d781511031 0x6645ce413f827e) (w 0x210c005813f0202 0x48c40c413f81fe 0x294c0f2867f1162 0x16d460985b10a9e))) (q (q (w 0x25942f585e90aea 0xfdc46e87c90f0a 0x104420b8bcb10ba 0x20b43eb8e85078a) (w 0x36bc40c4151804e 0x1f5c529867f0246 0x6be1fb88551086 0x179c587865b11ed)) (q (w 0x2744268886110c6 0x215c1d586870d06 0x6bc20b842f0822 0x6643eb802710b2) (w 0x21741fb884310aa 0x6ec1c089f6835f 0x845dc41af835e 0x134c1d584150046))))) (q (q (q (q (w 0x1d040d7885f08a6 0x237446b87850d42 0x210c42a8199004e 0x95e5e58410835f) (w 0x235c3a084d30756 0x114c4218199004e 0x2f2c4f9419990be 0x20642548a8884b7)) (q (w 0x1a24091886110ae 0x66434086850e1a 0x20b442187d7035e 0x3fc09f815110aa) (w 0xfdc26740ff8016 0x96c2ba841710ba 0x4fe0138c1313e6 0x10bc42b86870399))) (q (q (w 0x215c3b3886282a3 0x54452986870cfe 0x1e1442c88550fae 0xfdc42e802711ba) (w 0x5461fc808f10be 0x2a7c279838f0861 0xda443184cb1212 0x104420986810756)) (q (w 0x1d0439a8453082e 0x17741fc802711ae 0x187c136899a8333 0x2efc1b3846b0332) (w 0x4fc2a78151146e 0x9c416808f10be 0x7407f800b07f2 0x19c316413f90aa)))) (q (q (q (w 0x2c1408081351032 0x20b409f83c5011e 0x2c1fc8027121e 0x4fe00e80ff0fae) (w 0x40409a83971031 0x18ac49f41518fae 0x123c47885331926 0x23743a488db0926)) (q (w 0x9c40c84e508ae 0x183c40c80670986 0x11240f481f109ba 0xeac30682231c3e) (w 0x5444fe8b0504ea 0x1e543f586a10fae 0x266442c854315ca 0x23c42f800b0aa2))) (q (q (w 0x7407f8027105a 0x54609f885b07f2 0x201c51184f50f1d 0x183c080811f00b6) (w 0x215401380671032 0x6661fc808f10be 0x2c041fb891d0489 0x134c51183ab10ae)) (q (w 0x183c080811f00b6 0x2154229802701c2 0x6be1fc808f10be 0xc04b80c902d5) (w 0x6640d7881919fa 0x9d42298bc9055a 0x150c0a880ad10aa 0x26043ca899910b2))))))) (q (q (q (q (q (q (w 0x19f457286a10e82 0x23c42f85510fd6 0xb1c1fc8027105a 0xc343eb800b001a) (w 0x4fc42d801d01fe 0x24c48c849c82a3 0xeac1da87350006 0x266442c8e1f11ae)) (q (w 0xb1c013885f0aa2 0x215442d830d001a 0x7941fc808f055a 0x23a0b5c1b504a6) (w 0x1164056419987f2 0x5ac0cc85511332 0x232c42c416b804e 0x9c42f85511332))) (q (q (w 0x217c229816b10b6 0x14e20b5c8550332 0x2a3417087f105f6 0x105408083250042) (w 0x235c1d586a1160a 0x15444cc88591c3e 0x2d4047881910be 0x6d412981e502d6)) (q (w 0x3fc09f885b02a2 0xfe4013800b003a 0x1f8c033882481ff 0x235c472808482a3) (w 0xbac0f1897c810b 0xbec170416b85d2 0xbaa0ccce6d12fa 0x1c07f41af81c2)))) (q (q (q (w 0xef45f341cd800a 0x9ae39a849884b7 0x2172136c0071a81 0xcd642b87d71242) (w 0xa21d0c0051569 0x2a3c6fe80a70146 0x4dc47343b58536 0x27c52043bd8016)) (q (w 0x145c944318146 0x7e4131824c887b 0x63c533424d836a 0x19c4026832c8897) (w 0x15ba22cc9af1882 0x12060dc82510bea 0x185c26e866b15b9 0x123e50a84631506))) (q (q (w 0x3782249c01f1949 0x2d3c17444c58372 0x78c0fd44ef8376 0x32f40b744f38ade) (w 0x374136451d836a 0x175e6c285ae8b4f 0x248c48887a31ba9 0xd542a3462d83de)) (q (w 0x1a540c586d10f46 0x3714316825904ba 0x80c4aa462d83de 0x1a2a31ecd5502ba) (w 0x3a04441465b82ea 0x8428e8bba8cd7 0x19de0db80f10636 0xbac56182b71cd9))))) (q (q (q (q (w 0x12ac56046d19af6 0x1cf61488dfc8e5f 0x219a368c2490da1 0x28a23b3c88514c6) (w 0x14723bfc2051b0e 0x12a45cd451d81c2 0x1a9e34886a68f1f 0x38923f1c9d31d09)) (q (w 0x134a465c7c9145a 0x1d0408888d9012a 0x3aac20248e791ae 0x138c26e83ab09ca) (w 0x1d2425284da921f 0x59c0a186bf0756 0x24320a1c90f0202 0xbcc16a44a5803e))) (q (q (w 0x1cfe210873e921f 0x33723fec4b10ff9 0x3241b949198126 0x1244203437388aa) (w 0x2612203c7450842 0x13c62d4455856e 0x13c4ee491d882a 0x2f321c2c3850d1e)) (q (w 0x6dc0524953836e 0x31842094955836a 0x2a442d949bb84a2 0x74c2b849d1882a) (w 0x6dc48641d383be 0xc6c2d584e293a7 0x27c05181b71482 0x26144e582070016)))) (q (q (q (w 0x215474486bc93bb 0x27743f884b11032 0xbf416088611546 0x35c12881db0326) (w 0x81c0058a0d0146 0x210c0db89cb03fa 0x362c4c280b713a6 0x340432a886083fb)) (q (w 0x3f42b887f10aea 0x7f4002802101ba 0x9c4c28d8b05da 0x237a0fec9d3036e) (w 0x1a402b4655804e 0x15e01382690fae 0x179c18a821d0d29 0x2bd43c286a30d76))) (q (q (w 0x15c42e8c8d0cfa 0x7942ba865505ee 0x205442982550ae2 0xa9c0068d1b0042) (w 0xa945dc800b027e 0x9d442181b7004e 0x94202bc9d303fa 0x353c09fc30b1586)) (q (w 0x274c0db828f0142 0x15a050c0ed03fa 0x5640508bb91d46 0x191c07689d3036e) (w 0x286330870080af 0x2cd465882b7027d 0x15c40c8bbb14f2 0x274c0fe81b70c8e)))))) (q (q (q (q (q (w 0xc0467a405781da 0x6dc004828f1a9e 0x15c43089d303fa 0xc5432e860881db) (w 0x1a8c3ca814b0bce 0x19f45728c3d0f0a 0x15d42a08af5191a 0x20642b8857303ca)) (q (w 0x35ec0068021102a 0x217453c82550016 0xa9c17e86851c26 0x218407682a51772) (w 0x6dc2a9802700ae 0x7f413a88430b32 0x15e1ad89d310be 0x7f41478e6d1395))) (q (q (w 0x3b641689d31c22 0x6dc0768a790015 0x274c02b87f10b4e 0x15e4168e13105a) (w 0x39b40c9822d135d 0x32fc1488e1303be 0x20b402b81fd036e 0x3b60db831a80af)) (q (w 0x1e142f584170821 0x191c4a280ed11ba 0x15d42a98027058e 0x95402b85511286) (w 0x1441681b704a2 0x3b41fa81fa81db 0x94462a8005009e 0x15444a181b7154a)))) (q (q (q (w 0x346a076c82d00ae 0x25f40b58d551d2e 0x3b40fc831f064a 0x15c2a88943036e) (w 0x388442740ed905a 0x4fe1018ce70016 0x83c00580d714d9 0x94402783f48297)) (q (w 0x4fc4a184f30296 0x26146c58021163a 0x15c2a880f101da 0x942078c82d036e) (w 0x2c740db82fd1cda 0x15c2a880ed1b16 0x20b44e580f1105a 0x3c63d7849a81db))) (q (q (w 0x362c70982911a41 0xda401380a0827f 0x127c2db8bec8143 0x218433f865710c6) (w 0x9c42b842f16ae 0x105c2f1414b8fae 0x214c0a58d8f0d06 0x2c1c59a86110142)) (q (w 0x77c0ed89c91b16 0x21741398e971586 0x3b402b885b004e 0x9544e582210fae) (w 0x28641681b704a2 0x105420784170a61 0x2dc3f884b10822 0x108c5ab416b809e))))) (q (q (q (q (w 0x214c30f81fd804e 0x1a1443087d702d6 0xa444c2813f05f6 0x88405082670326) (w 0x3b40db82511396 0x1124463420f905a 0x31545068dc71032 0x261443087f1041e)) (q (w 0xa4434282c105f6 0x28409f82670326 0x9c4e582510442 0x3b402b882d036e) (w 0x3fc03488528143 0x1ef4506809f1032 0x31545d989ff0a72 0x83e0ed8b84827f))) (q (q (w 0x9d457a839917b9 0x1a4429820f1b16 0x8840f2881901c6 0x12c004800504a2) (w 0x4fc1018843009e 0x272c0db80ed0fae 0x1a602b882d0142 0x77c4e4862111ad)) (q (w 0x3b40138d8b1562 0x20b40db82511396 0x1ad4200849a843b 0xc6c46b85410e6a) (w 0x76c139816b10a6 0x36c3f884b1043a 0x216c01380b700d2 0x14128822103ca)))) (q (q (q (w 0x6dc07687d7027e 0x15c41680a11396 0x26145618ab080d3 0x6dc12889cb01da) (w 0x1a1c0a5416b905a 0x76c42e8d8b0c22 0x321c74b88e303be 0x140b5806910c2)) (q (w 0x3b402b885b027e 0x9544e582210fae 0x20b40db80a104a2 0x237c39a80f080d3) (w 0x1fc443084b111ae 0x2dc176820f05fa 0x64c14889851b16 0x20b4013826104ca))) (q (q (w 0x20b4709806901da 0x38c5ab8d8080d3 0x105c0048005004e 0x23bc39a897a8143) (w 0x2dc01384b10fd6 0x218416d82ed0fe2 0x4fe01388da81e3 0x27c30d848709b9)) (q (w 0x7204fc45d053a 0xecc367809f1d46 0x27ec66c80670fae 0x2dc03480271032) (w 0x6c40788bb31086 0x27e0508bf0803b 0x253c0bd87a910ad 0x3ad451e87eb028e)))))))) (q (q (q (q (q (q (q (w 0x1a404f80a190b6 0x27e0b988071086 0x27c70480a11085 0x6c40348173100e) (w 0x264393409f81c2 0x126c24c82470036 0x1fac33e87351302 0x391442d81ef1d6a)) (q (w 0x154c01382c71c12 0x210c0d881c300d2 0xeac2a086b48143 0x126c1b484150ae6) (w 0x52e0f787eb0e6a 0x35dc1f78683088d 0x2fc40918bcb0b1e 0x52c42d8cbf0a96))) (q (q (w 0x8dc013809f0142 0x6c40c680b700d2 0x12c401b80e11086 0x32c417182750fe2) (w 0x21840788bb3003a 0x37ec42e401d8362 0x19fc43185410d0a 0x2c7c2a5885b03de)) (q (w 0x63400e8de51086 0x2adc403401d80d2 0x286258887c813f 0x2aa2078c10d100d) (w 0x26b419641238756 0x16841d581e509be 0x18320a5c5b70e72 0x1a3437f827d08a2)))) (q (q (q (w 0x17243c0877b0efa 0x5410d81cf0bc2 0x91c64d838d007e 0x1d9433e89811ac2) (w 0xf6c57287950f92 0x1ee20b5c5430d6a 0x189430541cf8672 0x8763308cc4841f)) (q (w 0x217a110c54318f1 0x13a44c9427d93ee 0x7bc6fa428f89ce 0x9dc13f862c85b7) (w 0xb6c4c08a2d0502 0x21fa13bc67d0f92 0x127422987f50962 0x2fc3f8427f8936))) (q (q (w 0xbb61b48e1c85c7 0x12ea17bc50709b9 0xc2e22485410c0a 0x217a18ac44904d5) (w 0x186442f438d8c8a 0xf6e21286e48767 0x81462389e303ad 0xfbe602885e83af)) (q (w 0x2c4c62f866d12dd 0xfd614f8a150c32 0x218c42d820f10b9 0x114c3128bc8841f) (w 0xdce0888372881f 0x2a8a228c8b310b9 0x3692273cb770c82 0x217a279c7df00d6))))) (q (q (q (q (w 0x17f41524507935e 0xa46148885e854b 0x217a14ac29510bd 0x18fc42f4297852e) (w 0x163e30b885e8a63 0x217a2a5c54b10bd 0x17f42a845a79252 0x1726308885e8aa3)) (q (w 0xa8a2f1c61510bd 0x117442f42a38bfa 0x1186230885e88bb 0x11a2233c5fd08cd) (w 0x118c42f44698bfa 0xa6e14d885e88c7 0x217a302c63910bd 0xa7442f429f853e))) (q (q (w 0x18462fe8a34853b 0x217a2a7c5fd0a9d 0x2a0c42f4615951e 0x186656e885e8c2f) (w 0x217a30dcaef10bd 0x2ddc42f462193fe 0x18e6461885e8c5b 0x217a31fcb1310bd)) (q (w 0x17f45dd464196f2 0x19763d9885e8c8b 0x217a330cbdf10bd 0x304442f46bd91fa) (w 0x1bfe660885e8dcb 0x217a3bdcb6110bd 0x17f4610477d98c6 0x1e5662f885e8f03)))) (q (q (q (w 0x217a3d7cb2310bd 0x2b2442f47b39a4a 0x213e48b885e902b 0x217a459cbb310bd) (w 0x31ec42f48c396f6 0x237e594885e918f 0x217a47ecbd110bd 0x35d442f49179746)) (q (w 0x250e600885e9253 0x217a4a2cdcf10bd 0x2c8442f48c99192 0x26b670d885e92f7) (w 0x217a4d7ce1910bd 0x310442f49c99bfa 0x277669d885e93a7 0x2f124fbcde910bd))) (q (q (w 0x89c42f49fb8bfa 0x27fe551885e844f 0x217a292c5fd0a49 0x17f44664a3597a6) (w 0x23b6476885e919b 0x2d62533c5fd1549 0x285442f4a778bfa 0x2a0e6d9885e942b)) (q (w 0x217a544ce3f10bd 0x36dc42f448b8916 0x2a3e5c7885e951b 0x11f251cca3910bd) (w 0x32fc42f447d8bfa 0x2a8e5ed885e9523 0x2ea23b0c5fd0ec1 0x23c42f4aa58bfa)))))) (q (q (q (q (q (w 0x2b62fe80ac811f 0x88a437c5fd10dd 0x15e442f42238bfa 0xa6014885e8af3) (w 0x2e822b5c56b10bd 0x17f423c4ab18bfa 0x2ad65ff885e88f3 0x8aa560c5fd1609)) (q (w 0x2abc42f422b8bfa 0x2b0e5a0885e955f 0x217a4d1c9a310bd 0x1cf442f445988b2) (w 0x242e485885e8e7b 0x9b21d2c3a510bd 0x17f433b426d8bfa 0x2b265fc885e8cef))) (q (q (w 0x217a369c5fd0da5 0x2c442f43b5876a 0x2162fe80848163 0x217a247c48f10bd) (w 0x17f44e84add9ad6 0x3b62fe80ec93a3 0x217a00ec01d10bd 0xfd442f45fd937a)) (q (w 0x18e031885e87eb 0x4f2273c4e710bd 0x1b2c445413d9152 0x21642aa88548d97) (w 0x1e544cf832c8aab 0x9c27a8a628f2b 0x23743a4833490bf 0xce42ce83189153)))) (q (q (q (w 0x1e32086c10d09ea 0x81c62843eb87d6 0x2b44429459d800a 0x298e5ae8806937b) (w 0x20ca08ec11d02dd 0x150c6f54ad18cf6 0x21a44358ae58f92 0x12a443f4aef804e)) (q (w 0x2b4441d4b0590ea 0x2dc4c28e5095a3 0x2c1e2bb8d60930b 0x212c4248e6f105d) (w 0x20c414082229093 0x216c7378830961f 0xa0475a4b1390b2 0x2c6e3a2883c962b))) (q (q (w 0x292a0e7c4ff039d 0x159c60f4b1d82f2 0x2c8e01f80c29643 0x344a1a4c2290691) (w 0x152c3bf4b2984ea 0x26ec11285fa965b 0x25fa112c4430822 0x1b2c40949bb80ce)) (q (w 0x93a365c99b16ae 0x3c442a4b4183f2 0xb446ee82ce81e3 0x63c04e81bc85a3) (w 0x15c442c409d8016 0x15d409e87010ab2 0x235c26789810e46 0x17741fb80270cfa))))) (q (q (q (q (w 0x6f63eb8425105a 0x592166c2cd02d1 0x188c5944165804e 0x15663b68b72899f) (w 0x15622b8c45306f1 0x1db641f8dcd137e 0x1c02594c68d051d 0x12240c94b4f86d2)) (q (w 0x9c4cd8a6a96b3 0x29aa5b0c9e70d3a 0x8cc54c4b77804e 0x2c6c41b499b9336) (w 0xbcc54b4b1b9066 0x314590888110fe 0x2a5c164863696f3 0x1ffc2298b210c4a))) (q (q (w 0xb263f687f51002 0x15423f6c1310f01 0x262429b4b7b921a 0x279c4cd8a6a971f) (w 0x114c07488569337 0x114c0744a6b90aa 0x2a5654a888a9727 0x6dc33f8b7b1bbd)) (q (w 0x1cec0054b9b8d02 0x1a045bd8de0973b 0x1d4a5d0c82d0cfe 0x6e4005812d176a) (w 0x2e6c3f68ba1035a 0x4b43a94b9b905a 0x2d44f389369743 0x5cc04384110756)))) (q (q (q (w 0x2dc2fa827302f6 0x77c1b4812d02de 0x9442b785730016 0x17d62a88dd7139e) (w 0x17420582491901 0x28fc553853d02aa 0x2447a8a6509c6 0x28c0d68ce90066)) (q (w 0x1612019c12d02de 0x2cd4019885508a6 0x24096816f016e 0xda42a88dd7004e) (w 0xcc3f6800a8067 0xce2fa85511bae 0x27842fb80870895 0x1fa442b45f58826))) (q (q (w 0x328c5158503179e 0x17d40058c5b19d2 0x2d641d1841706ce 0xcc2b6841307ca) (w 0xce01385511bae 0x2c0c9812d188d 0x8144f187ed0e76 0x254c4cf40338066)) (q (w 0x7344e589cf141a 0x1ee2019c033036e 0x218c42a880709ea 0x17d6651847c8747) (w 0x4d44c58a17187e 0x1ee427284f510aa 0x17de4318861100e 0x4b409883231739))))))) (q (q (q (q (q (q (w 0xcfc15c85f68647 0xae601980270666 0x278c2a88ddb1151 0x5cc0b881931a92) (w 0x9c15c834d02ea 0x83e10788608573 0x8144f78ba11739 0x22a65d0800a8bef)) (q (w 0x146c41b49378372 0x2374378874905ae 0x5e40bb82750f8e 0x32b419380b702e2) (w 0x24dc10189a50262 0x2a193c027032a 0x1de249bcce901b2 0x24dc6a48235846a))) (q (q (w 0x80c2fb8551004e 0x5b4195493784a6 0x8d46a18af904ea 0x9c49b81791496) (w 0x8aa11ac5f70aa2 0x24de0b78101026a 0x9c49b80b70469 0xcc15c83270bee)) (q (w 0x4d44cd42359736 0x5dc0b9817b02de 0x15cc0f282730042 0x94c1288cb70636) (w 0x154469880270066 0x32b40bb8c868573 0x5dc4cd432793c2 0x794343833f16c2)))) (q (q (q (w 0x9c4d08c471152 0x26846178cff0d0a 0xae40dc823f064e 0xcc2a88d310326) (w 0x64c1918c46847f 0x8fc10289e30bee 0x19da11fcb9b046a 0xcc11f81b716f6)) (q (w 0x218a019c82d1736 0x13d41d3423f94b2 0x16c32f86368573 0xc8e1408453029a) (w 0x34aa193c5b715c9 0xeac54f45f78a12 0x19de12f89ba8cbf 0xfe40478a7708d1))) (q (q (w 0x12a42b384989153 0x45c07b4567904e 0x3de42a88431556 0x27ac05181cd01c5) (w 0x24de06e800a81c7 0x1544550845d06cd 0x15cc5108a1107ca 0x2dc1d580f692a7)) (q (w 0x38c45488190892 0x38c63784150146 0x9c5b588d881c7 0x266e013858481ef) (w 0x26ee05b83690892 0x5fc20f40e381c6 0x28c15d80ea883f 0xd8c57642bb81c6))))) (q (q (q (q (w 0xf9415d8a1108ce 0x38c05180eb0042 0x1226244859293c3 0x195c62a83050a71) (w 0xa8a182c0050912 0x2ac44fe820d0322 0x3ee07d86568913 0x1ba444c895f1ac1)) (q (w 0x15d4424817d0cca 0xc14416848901f6 0x1f1c35087850ec6 0x110c33f88d711ba) (w 0x119c308836313c2 0x7c00280b7004e 0x136450884171442 0xf9407284bf082a))) (q (q (w 0x38c05180eb0042 0x5444e687e681f7 0x546757816900ce 0x1f8444786771131) (w 0xfdc40c81511076 0x273442e4151905a 0x105c00f80271c56 0x10d40a8885b10c6)) (q (w 0x3ec22e867f120e 0x105c51080b7004e 0x28c07580211422 0x1bac45240fb81c6) (w 0x215c5ab886082a3 0x2842182c02702fb 0x38c05180eb175a 0x346a07dc2bb01f6)))) (q (q (q (w 0x8fc42142bb8bf2 0xaee15d8a10847f 0x8400f895301f5 0x3ee07180a301d6) (w 0x2dc01384a5083d 0x20b45cb8a52883f 0x1e143508687083e 0x105c40c88dd11ae)) (q (w 0xf4400f827d1422 0x84002841506ca 0x28c234846501d6 0x9c07180e501f6) (w 0x7c2238a10803f 0xd941b180e301d6 0x7e05180fb08ca 0x1d243ee8e4d1361))) (q (q (w 0x105c46d88dd00ce 0x9c15d882d1422 0x7c3408689016e 0x38c05180eb01f6) (w 0x9c32f84148577 0xaec40f881d1052 0x112400f86890d02 0x3ec07180eb0042)) (q (w 0x19fc2b3401f8146 0x207c40e8a9f1052 0x233c24c42bb816e 0x444522441f8952) (w 0x132c26984e9022a 0x235c39a87410932 0xeac15d800d016e 0x7c0c18021082a)))))) (q (q (q (q (q (w 0x112407180eb01ca 0x110e05180fb004e 0x107e43f841f10e9 0x19fc20f844310ad) (w 0x10541d582bb016e 0x60c50884170042 0x3ac07d80e5003e 0x9c22480e30146)) (q (w 0x215454f88628577 0x8420a83ab004e 0x60c22482bb10ae 0x3ac07280fb003e) (w 0x94a00fc0e30146 0x2bca071c82d123a 0x14fc00f80a31422 0x1fc4050886081cb))) (q (q (w 0x1a1c20983690143 0x7c07280db016e 0x32a423240e58a7e 0x210c540886281d7) (w 0x105c42b885b10ba 0x3ec33f817c81f7 0x22a420b8027100e 0x7c07281730146)) (q (w 0x26b400e8d1c81f7 0x11a44e9877b0c82 0x3ec44983c918fa 0x7c06d84370146) (w 0x3aa00ec01f02da 0x744f684650266 0x7600f80e50146 0x74075ca0d003d)))) (q (q (q (w 0x14dc4c48496803b 0x104c1b4858481f7 0x740138449016e 0x1a04023872e803b) (w 0x11241d583c710aa 0x105c1b480fa808f 0x12ac0238411082a 0x112405b80eb0fe2)) (q (w 0x215c00e801f01b6 0x1354317401d81ca 0x3ae0728856808f 0x3a45088417171d) (w 0x1fc441880e70956 0x3ac00e80a30892 0x3ae628882c803b 0x3ee52a8a7b1bd9))) (q (q (w 0x1b2a05ac0b51059 0xf9c4f3852f0cfe 0x1cd41b484990826 0x9c46b858510ae) (w 0x39405b81710892 0x364638801f003a 0x7600f801d0146 0x7600e89bb0829)) (q (w 0x31ca00fc42f01f5 0x39664d867d09e6 0xb245bc8dcb106d 0x31448740fb804e) (w 0x5f62318cfe82db 0x5ba15dc5411bf5 0x2d1c22d42c9985e 0x202c2c2846d0132))))) (q (q (q (q (w 0x236401d807506e2 0x352c2f943e791b6 0x14a20fc19105fa 0x1a840408167028a) (w 0x1c3c35488d70d62 0x11cc2f485bb0b72 0x3a029c25f072a 0x20c00b80910d4e)) (q (w 0x3cc122816902ce 0x1e444c086c90d66 0x97c49089b100a6 0x27ca007c3591c2a) (w 0x9f2029cd170bf2 0x152c3f140818366 0xc2455c81928107 0x152c5968205122e))) (q (q (w 0x7459a85fc8123 0x152c6eb89b902de 0x5162e78e0c81e7 0x5160a28a0b0325) (w 0x1aaa1acc26704a1 0xe560da87d90dfa 0x107e20f86130325 0x1af41b184650c59)) (q (w 0x1a0c00386890d0e 0x1dec20983cc886f 0x166c2cb8d4506c2 0x76434486870d06) (w 0x152c644827d0c72 0xd8c3164443886e 0x333c2e986870d7a 0x152c2c784bb057a)))) (q (q (q (w 0x141c13e863903b2 0x1a1c66786bc857b 0x152c1b1873d0326 0x110c13e863903b2) (w 0xaf600482bd08ca 0x17342cb83610ef5 0xa444bd89af0c7e 0xaf402786411622)) (q (w 0x9f431c81d90a96 0x1a0c1c642bd8886 0x2c105829d0322 0x6dc21b854b076a) (w 0x1a1c15e827d0886 0x18fc14e800a8417 0x1734334865c88b7 0x1a1c10585071986))) (q (q (w 0x10dc22182bd08b6 0x18b2105c54b0c72 0x2423286830d0e 0x274c1b3837b079a) (w 0xaf6105854b1986 0x8c00583c90f5d 0x176c0c681fb0b2e 0x274c28386890a96)) (q (w 0xaf41b1820b1986 0x34ca1e6c6870a96 0x176c6c3824f031a 0x141c1e6829d0d12) (w 0xaf431f83631986 0xaf634186870a96 0x18b21e6c37b17c9 0xd841c1c6870706))))))))) (q (q (q (q (q (q (q (q (w 0x82c2a583cd0df2 0x31621e6c6410d06 0x34d4578819316b2 0x2c343829d052e) (w 0x1be434483810c36 0xf341b183650c7e 0x82c2a58641009e 0x1a243bd4297857a)) (q (w 0x16a43418365079b 0x82a1b2c2bd052e 0x82e1b286830706 0x16a434183610799) (w 0x82a1b0c2bd052e 0xa5c2d4836114ba 0x59a105c365057a 0xd6214bc06f022a))) (q (q (w 0x398454142bd835a 0x9c45386b486b3 0x9c31943618b32 0x53e0a7884e86cb) (w 0x1a2130c2610495 0x2ebc69f4383846e 0x2a1e6cb6d078a 0x10de10482011a96)) (q (w 0x110e20289b31d49 0xa2a22dcea90931 0x2d9416b85190076 0x119636486f30e12) (w 0x5ba233c3690e21 0xe32234c0df0236 0x5438944898a96 0x1614253803b0222)))) (q (q (q (w 0x114c59088db11b2 0x15741c5864a892f 0xda44eb44bf8afa 0x139c29889fe89ab) (w 0x13a60b8851a89cf 0x25b2279c1770d39 0x132c269803b16fa 0x12b425183ad1992)) (q (w 0x38521d6c02708a6 0x181468944a3804e 0x134e01386c2895b 0x2372283c4a91179) (w 0x12ac29b4531804e 0xa3a2b3c4230a73 0x107414b857d9c02 0x235c4728a990d42))) (q (q (w 0xe2c10e4585804e 0x14be013852f051e 0x99c2fd86810bb1 0x4040eb458f831a) (w 0x25f468645938e12 0x13465045978326 0x16a610489d30a96 0x9d44c6872d1a25)) (q (w 0x34455b895b0d82 0x234c3d445cd8672 0x176e25187a88bb3 0x23922fcc02715f1) (w 0x1846013877907fe 0x9c47882cb0939 0x12760138a988597 0x5b2309c1b715b9))))) (q (q (q (q (w 0x236230dc027033e 0xa744c7462f804e 0x9c122463381ae 0x90e0138242848b) (w 0x91a120c0270481 0x9c0b44247804e 0x59e013816682d3 0xb3a16ac02705a9)) (q (w 0x9c16b42cf804e 0x19060138a9e85af 0x2baa32ec027152d 0x9c57d465f804e) (w 0x19a601388e08ccb 0x1f1a33ec02711dd 0x9c3e446a7804e 0x1ac601387a48d53))) (q (q (w 0x1f2a359c0271675 0x9c63446bd804e 0x1b0e01389008d83 0x2f22374c02711e1) (w 0x9c28f46eb804e 0x1be601388f68a3f 0x372237ec0270f71 0x9c664472d804e)) (q (w 0x1de601389cc8e5f 0x387a295c0270a55 0x9c64d477b804e 0x171601385c48f23) (w 0x2b32294c0270a51 0x9c72747a5804e 0x1f1e0138e588f73 0x2b9a3e4c0271cc5)))) (q (q (q (w 0x9c3a247cb804e 0x212601389028e8b 0x16a3e1c0270f85 0x9c73a405b804e) (w 0x1f1601387c49153 0xdaa405c0271015 0x9c72a436b804e 0x182e013860a917b)) (q (w 0x19ea35ac0270d69 0x9c513467b804e 0x1ade01386b6919f 0x18da3f4c0270fd1) (w 0x9c5424637804e 0x235e0138ad291a7 0x1d3246cc0271619 0x9c559474d804e))) (q (q (w 0x32e01380ca91b7 0x1d9a46ec0271355 0x9c1cb4767804e 0x23860138c18872f) (w 0x232a042c0270109 0x9c0a148cb804e 0x239601388e68287 0x9da39fc0270e7d)) (q (w 0x9c5074277804e 0x5ae013816a91cf 0x103a10ec0270439 0x9c09e440f804e) (w 0x101e0138406827b 0xe8a1b9c02706e5 0x9c36543a3804e 0x39601380e48d97)))))) (q (q (q (q (q (w 0x26f20e7c027039d 0x9c19348ef804e 0x23c60138b20864f 0x2b921cec0270739) (w 0x9c50348f7804e 0x240e0138ad09203 0xb42107c027041d 0x9c58d42d1804e)) (q (w 0xc8e0138322921f 0x5b2166c0270599 0x9c1f3416d804e 0xa5e013829687cf) (w 0x1192115c0270455 0x9c3b84465804e 0x9e01384968ee3 0x18f224bc4e50939))) (q (q (w 0x53c51c463d8262 0x254e080862e829f 0x133e33e84cf0bf1 0xd222cc20908b1) (w 0xfa40eb403587e2 0x18f6002863c87d3 0xb9a4c4c0730d31 0x35140c781e3054a)) (q (w 0x215c033800e83c7 0x10e43eb885b1032 0x274c20886cf082e 0x217402583c7006e) (w 0xcf441688ab08ba 0x10d4208400f94be 0x3e22e83c7001e 0xa36421828d100d)))) (q (q (q (w 0x215a152c3c7115d 0xc5c37d894f1362 0x141427281011086 0x9d420b850f047e) (w 0xfb41b384871a26 0x10b415283c70822 0xfe404780090252 0x3e654800f1156)) (q (w 0x149212bc3c704ad 0x94c1b48e9f032a 0x3c1e384151396 0x17a2152c04b04ae) (w 0x24542da84170472 0x216c35085b11a7e 0x1eec58b87eb0d3e 0x210c40c88071b62))) (q (q (w 0xf1c152882d10ba 0x12c080823f04ae 0x32a212bcca90266 0x32a212bc2570252) (w 0x2b0212bc2570272 0x3e00783c70012 0x105c33f86830609 0x3e0078abf04ae)) (q (w 0x4a42088907030d 0x27b212bc3c70266 0x1c6c208825714e6 0xf1c208853f078e) (w 0x3446e1870884af 0xb9e068899a854b 0x95e1e382570731 0x125218bc41708f5))))) (q (q (q (q (w 0x34409f433d930e 0xf1c002868e885b 0x1f8458a87d48a7f 0x1a840b38397150e) (w 0x59a1cbc82d0fd6 0x1bee35080d1150e 0x206238dc28305ad 0x18ba3eacca90266)) (q (w 0x95c36787eb0df6 0x3c654853f0202 0x173440846fb8faa 0x173675a883b113a) (w 0x173410c849d108d 0x344c13a893b0cae 0x139428288ad090e 0x143c46383c30aca))) (q (q (w 0x20b400486fb08ba 0x4e4094810104ae 0x3c2088415115e 0x12c1e389d30faa) (w 0xcf21e1c53f1952 0x1fac22087350cfe 0x143c22482a5072e 0x1044457810104ae)) (q (w 0xf1c3ea841506d2 0x32a409c83c3001e 0x210419c87ba867b 0x20b46d48803105e) (w 0xe5e068862e8673 0x40412b833d0672 0x32a43ea81390252 0xa044ad4339801e)))) (q (q (q (w 0x147c4068847111a 0x143c47c8a9b09ca 0x40406882a50892 0xda445781390252) (w 0x1f542088417082a 0x12c2d88a5d0786 0xcf665483c70672 0x11045438a9d02cd)) (q (w 0x210461d8b9e8787 0x20bc1e188371296 0x16c42da833d1006 0x104420b87d50672) (w 0x40402581290272 0xf1c00782571952 0x3c6f7800a801f 0x4a603786988097))) (q (q (w 0x337a12bc7451141 0xec445f859f042e 0x1ae0358442842f 0xa6c3d9856b05c9) (w 0x1fac301826a8673 0xbcc062874d0bf2 0xe241ee8ea884d7 0xf0e39a87ea867b)) (q (w 0x1e443c285570bcd 0x5fc3f844438a62 0x76c0c944878182 0x290a29fc25105d2) (w 0x243417481b5000a 0x22a407c4565836a 0x3fc4298819156e 0x1b2400380051086))))))) (q (q (q (q (q (q (w 0x159407080b70906 0x247a07cc1b5121a 0x282412941b58a82 0x1596103859b0a82) (w 0x2c14e81b513b9 0x29bc42d41b58aca 0x17362a588c68acb 0xe9a301c1011329)) (q (w 0x50a18cc31912ae 0x5ac47b41438842 0xdc45b387ea82d7 0x155e2ab86088df7) (w 0x15f222ac45502a5 0x1a844a7829715ae 0x1d36215828e8afb 0x106420283d908f5))) (q (q (w 0x1a5a1ecc7eb0e46 0xdd420440b98172 0xe8c43047bb80ea 0x215408b88428fab) (w 0x541c58b289023 0x4442638403080a 0x12cc4c94403852e 0x1a8414b8e010b0a)) (q (w 0xadc68944058fd6 0x249c41642b78582 0x79c0f68a008583 0x7b60ca82d683cf) (w 0x39b2263cc551059 0x76e128825303b6 0x20b20a6c23f0299 0x335442b424b8496)))) (q (q (q (w 0x9a441642518aee 0x1a4c38b83b884a7 0xee6202862e84d3 0xb5a202c4e50f51) (w 0x40446745858026 0x228603a8c3c8e2f 0x1ba2455c1110c5d 0x1ad2456c013002a)) (q (w 0xb5a457c0410086 0x12445bf48bf8502 0x98c41644918192 0x7e60fc882c918f) (w 0x19aa126c24d1059 0x190c416491f86e2 0x249e4f1882c8c87 0xc2a492c9251059))) (q (q (w 0x67c71782d704ea 0x20d435e88388617 0x184409f493b9066 0x1316262882c8c23) (w 0xc563f58315099d 0x2a0a0ebc1d71059 0x20b21acc3590686 0xf7422d40918122)) (q (w 0x1cd41c480150076 0x21f4317813f093a 0x23c404288750fd6 0x127419e8b9e810b) (w 0x18bc09f803b002a 0xcf63f587350932 0x117455a445b90fa 0x219c19e849a899f))))) (q (q (q (q (w 0xcf63f5880b0e6a 0xcf443486111105 0x15c4370828e867b 0x2e7c39a89090712) (w 0x20721c4c7eb093a 0x15c6410881b0d7a 0x13dc20e87291701 0x2e7c4b9872116fa)) (q (w 0x1ca635386a9093a 0x3144b988f11111 0x1bea43ec93b0d4e 0x1e8403781670086) (w 0x1c845be841d15c6 0x2e7c06786c912e6 0x120c35386a9093a 0x20b2405c3711016))) (q (q (w 0x1a5c36b48899a1e 0x230443a4909834a 0x1bc08987c09183 0xbc40d286d50d22) (w 0x1bcc14087d105ae 0x25cc26b41a58906 0x1a465338d9e85e3 0x214236ac0d1117d)) (q (w 0x1f0642282190cbe 0x5c4251c4a30a35 0x12a432f48bf82ee 0x171459c815e9277) (w 0x13824a5c389004e 0x98c5a044e189ca 0x21dc2f8802684c7 0x1d1444849579042)))) (q (q (q (w 0x1c1c6de489190d2 0x1e8673e87a08e0f 0x6f24adc42b173d 0x1c8c42e87d7169e) (w 0xfdc12281950fd6 0x6f62418981105a 0x22044208a1910a1 0x20ec1b588349357)) (q (w 0x21042c989aa86d7 0x252c59188dc8b27 0x1d0441b882f166e 0x9c460482f8fd6) (w 0x1a8441780d10e12 0x114c3bb482f8fd6 0x1dae384876a935b 0x1ee20a9c1db02a5))) (q (q (w 0x176450c49af8952 0x1ee441f45d989d6 0x1ea443849b39072 0x1e943eb49bb9606) (w 0x152434c875c8f4b 0x93e127882c8a93 0x54e0db845502a5 0xff623d83fd09a1)) (q (w 0x54e31780b702a5 0x210222ace010a5d 0xff454a84eb0afa 0x1fac35081670c5e) (w 0x864357457d90ae 0x866460811713ea 0x15f2460c7eb129e 0x24144db821902a6)))))) (q (q (q (q (q (w 0x15f634087eb129e 0x15f4416821906c9 0x215434087eb129e 0x5fc40342198d12) (w 0x322c208457d8fe2 0x19c06183ab1296 0x241446e89b700da 0x214a4dec1170aa6)) (q (w 0x23040a949cb8432 0x20b44de88429183 0x1a044e582191182 0x5fc3f748c18d12) (w 0x2dbc3a88a19100a 0x20bc22989ab1062 0x1fac4db86a10e6a 0x154c34088c1120a))) (q (q (w 0x1e8c37642198432 0x89c0c942898512 0x152c00483c90e7a 0xdec2c38638844f) (w 0x2c14e863f06ce 0x2b544cc8bbf044e 0x41a942278a96 0x60c06087f08003)) (q (w 0x1adc42b832106a7 0x403388630fae 0x210c1c1882d10b6 0x272c11382c70aa6) (w 0x215a000c2190d02 0x20c443188610bb2 0x210c00086810d12 0x86627286fc8003)))) (q (q (q (w 0x20b2000c00110a9 0x1a52113c36502a6 0x1b44a543839c02 0x154c46e8153105a) (w 0x104208bc11707f2 0x60c42b41538382 0x20c406883208383 0xc143a689668bb3)) (q (w 0x1fc4346818310ae 0x1b406080c90fae 0x2374190806700e6 0x2174421885500d2) (w 0x215442185d90002 0x106427d89b08003 0x15666e685588833 0x1d2461e841902bd))) (q (q (w 0x1844298862f00ea 0x18941ef45d9827e 0x127423d88630966 0x137c56b84e50a26) (w 0x323408087490f6e 0x56466c8365051a 0x214c43088430b32 0x12a4068845a8ddb)) (q (w 0x1bb422dc0ed1062 0x177442b88610002 0x189c22686ea8ddb 0x30f43ae870f0a8a) (w 0x1c8c56b89f10032 0xf6464687eb0e92 0x56466c836511aa 0x1bb41d5845b10a6))))) (q (q (q (q (w 0x218442185990aa6 0x13dc5a1444d90ae 0x12743948113021e 0x56466c836507b2) (w 0x251c308445b90a6 0x218c254845b00d2 0x4261844d0d02 0x214c42b88611086)) (q (w 0x189e3ab8304889b 0x113622686ed90ae 0x3fc25484971bdd 0x1134007885710c2) (w 0x2bf44ba44978002 0x3444e281010cd2 0x218424b88310952 0x422683c510ae))) (q (q (w 0xfcc023862c889b 0x1732023c54b0a06 0x152c30b845d1216 0x14144b08be287e7) (w 0x37bc34481e2892f 0x304c47c801d1322 0xf1424b804b0376 0x2354243828c83c7)) (q (w 0x214c226815919b2 0x14161af87f0851b 0x4fc08780750349 0x3b441880d10c5e) (w 0x21844218553051a 0x41c2be41a590a6 0x210c46a82270182 0xa36429844d00d2)))) (q (q (q (w 0x2b0c3ec85d50015 0x1124231899b14ae 0x1a2406886830c5a 0x152c146883107e6) (w 0x564000844d034a 0x20c406880f6834b 0x3c24b8c5701fe 0x422681a5078a)) (q (w 0x6961bf83a881ef 0xa363d489bb113d 0x5e0e280170e4d 0xdfe1f18acf16f9) (w 0x43c49180171201 0x89c66c88d50226 0x154c0ac82c701da 0x5e241898110a6))) (q (q (w 0x2b5c38784b310d9 0x72c16843a98832 0x1b646f1864d193a 0x189453e82db0752) (w 0x20c438681cb8502 0x1edc35386f1002e 0x214c29887490f4e 0x3dc421886110b6)) (q (w 0x1bc70042d18aa6 0x14044c98915156e 0x1d1458184b306fe 0x20c40e582d110ba) (w 0x130c2a98ad7002e 0x218442185510002 0x1d24429885710b6 0x14c43db87a70f0a)))))))) (q (q (q (q (q (q (w 0x1bc43f587230d42 0x69a00bc0f70d4e 0x37643b641a78dae 0x1b3c23585008397) (w 0xeac5d88eb485a3 0x7bc636850f0202 0x12542248bc30892 0x1014209836906f6)) (q (w 0x1cd43b98417093a 0x24145d284a90e92 0x266400585310fd6 0x210c007855101da) (w 0x119c20940ed90b6 0x5c18284a9082e 0x3b4418885710c2 0x3dc4308001002e))) (q (q (w 0x13e44b6401790ae 0x40c08280cf083a 0x23545d2849d07b2 0x5a2076c077044e) (w 0x15041d94103819a 0x29f42df86230b42 0x1c5c317410583d6 0xdfe06884a905b7)) (q (w 0x14043b4847716e5 0x127406787a70d76 0xf641b2841d08b6 0x12a407686110a62) (w 0x130c2a985dd060a 0x218442180170002 0x56466c885310ae 0x3b642b862700d2)))) (q (q (q (w 0x253c1d5840518ad 0x28d42a087eb0d6a 0x7bc076800f01fe 0x210c000801700d2) (w 0x215c07b885b10c2 0x4fc450862e802f 0x334063869881db 0xdfc43043d981da)) (q (w 0x20c4202c85706ff 0x1a2400bc001002e 0x11363418016883b 0x90c34b81c5034d) (w 0x44c08780cf1202 0x120c11388d51302 0x1a442981ef19b2 0x154c0ac884310b6))) (q (q (w 0x1920d3c2c701ee 0x83c0f7823f1162 0x120c4c0884310b6 0x1074348885d105a) (w 0x3dc2a88017089a 0x7bc15d8a34838b 0x1a407f885d10c6 0x1074226884310b6)) (q (w 0x7140d3800f01ee 0xb8c37341a78002 0x2f543598504838b 0xb8c3d24227820e) (w 0x89c403817f0302 0x20c44298843002e 0x89e0d387eb0d42 0x1c220e2c1c51061))))) (q (q (q (q (w 0xaee4218807020e 0x344350817f013d 0xa0400b87eb038a 0x27e0d388311086) (w 0x2c39c85411bad 0xe6428486e50756 0x28b435081010576 0x36c43f5862f105a)) (q (w 0x218c344885d04ee 0x20c404f80d10d06 0x89c007884310b6 0x69c00b80f70002) (w 0x5e3b388748003 0x48a04fc26d1059 0x12cc60a41238892 0x12cc2e341a78f0a))) (q (q (w 0x10843a28b0315ae 0x89e5f58d3e838b 0xdc1d588e519b5 0xfe411b8c5b082a) (w 0x12cc25b83de84db 0x1edc2758be90cbe 0x16fc2d042bb8a62 0x2b2c6e841eb83d6)) (q (w 0x18bc1c182f885c7 0x23dc0228311042a 0x1a9c3b18b4b0b3e 0x137c40842f9855e) (w 0x2f405c43838202 0xc4410a862f0316 0x167c47b82f9008a 0xabc35387631696)))) (q (q (q (w 0xda45d68412808b 0x1a9c3b1886108a2 0x224c40840b990a6 0x1ccc57a40bd8202) (w 0xf140f288551022 0x210c2d685af0756 0x59a157c7eb0e82 0xda405e89d71c5a)) (q (w 0xac2f284170826 0x214c05c82af0b6a 0x15dc2a78857038a 0x1d2442c886110ba) (w 0x1fac35085310f0a 0x438686a70ec6 0xe0a05cca610b32 0x201c289826f0246))) (q (q (w 0x210c0808811020e 0x24143b986a70f2e 0x336c25b89208247 0x7bc0f9868d051e) (w 0x1d241b088e50392 0x300c3f587410a62 0x216c4218b2b07f2 0x229c2af801b06d2)) (q (w 0x1a9c3b188590aee 0x72660183608037 0x3c0e481ef098d 0x210c00d88551656) (w 0x157c0ca845106d2 0x1d8c42c885d0aee 0x216c09181670d4e 0x1fac3508863114e)))))) (q (q (q (q (q (w 0x218c38680b90f12 0x137200dc00110c2 0x1824224830f0432 0x1a9c3cb86250dd6) (w 0xc3c5a640b98202 0x18943e2866309ca 0x9c441841c98202 0xea434c83d9001a)) (q (w 0x7242da82af10a6 0x153c089810f0172 0x1d2400d88611086 0x1a9c3cb85310f6e) (w 0x4a443640b98002 0x25411384a910a6 0x14c43a486250dd6 0x12a432541298022))) (q (q (w 0x13ec27b83370f9a 0x210c3e286631262 0x14c43db87a70c4a 0x1bc142869883e7) (w 0x7944298af50752 0x7cc2da85af055e 0x18bc0b380110252 0x153c15d88550172)) (q (w 0x6c31288591086 0x1a84298874910c2 0x17742cc80010fd6 0x1e9c2d240b98c3e) (w 0x442c885d0a62 0x4a6430801b0c4a 0x17042e182f51279 0x204408388070392)))) (q (q (q (w 0x1e5c29887b71086 0x2d744a041c98d4e 0x14c43db884310aa 0x1fac24186a30e82) (w 0x89e359835e8433 0x10cc69f428590a6 0x1fc410c828516da 0x215c0e4862f01ea)) (q (w 0x217437c89c10252 0x196442c854f0172 0x1e9c430801b0c4a 0x43f586a10a62) (w 0x192c27b87cc8173 0x7cc2de84a90a66 0x29f43d3874910b2 0x9ec29887b70c4a))) (q (q (w 0x88c42d861f1086 0x218400d86250172 0x16dc02240f58002 0x3d442e820f1382) (w 0x1dcc05c88a710b6 0x210c29889050f4e 0x189432c800110b2 0x2c0a00dc8610036)) (q (w 0xba2022c4210806 0x56c1f340b992aa 0x25540ed40f58df6 0xa4417540b98172) (w 0x64a05cc9550172 0x20b2094c5831c86 0x105c4c841c98742 0x7ce3d48b3d09ca))))) (q (q (q (q (w 0x2941d4800d0d31 0x9ee6f8882c8433 0xdc441680f90369 0x2dc353876306ca) (w 0x10c13441b58c5e 0x33c293840907ae 0xa1615b819284d3 0xba414881a90325)) (q (w 0x1d041fe429185ca 0xabe42988dd0fd6 0x13ac0468caf0e15 0x215435b8842811b) (w 0x26ba174c70d0c3e 0x217442c88610036 0xbd642b800105d2 0x2c0c25b84b30b01))) (q (q (w 0xbd4275865f1576 0x204443088570b8a 0x215446e885d0b32 0x1d0429887491086) (w 0x201a174c2e90fd6 0x2154421848b090e 0xc84174868310c6 0xba642a88430036)) (q (w 0xbd642a86b710c5 0x196434089af10b9 0x218400d82f505f3 0xc3e000884310b2) (w 0x201c015807f00c9 0x218c08685b70d86 0x1a2442e85770d06 0x1d04351830f10ae)))) (q (q (q (w 0x1fac24187850f6e 0xba442d88dd0a62 0x2164430884310aa 0xf64418407f8002) (w 0x86643183a90432 0x210c089810f0d02 0x218a174c5310e92 0x20c434083d90752)) (q (w 0x2dc416806f0172 0xba4317836502ce 0x14c43f587490d42 0x6c00088611086) (w 0x11ea05cc85310ae 0x69e2988745034e 0x210c05c87570a0d 0x1a3a05cc85710c2))) (q (q (w 0x20c2058c3c50162 0x23e407f8449054a 0x10d448383e11bde 0x34fc08083690162) (w 0x3c1e288931442 0x400d80b902b2 0xeac07a40b980fe 0x41c403850909be)) (q (w 0x130c42180f58202 0x18bc0da8946854b 0x6c4298683054a 0x2e403f800110b2) (w 0x36b 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354945515551),(1,17531416866987303042629638),(7,14698537099),(11,70730425570698803507068954),(13,136351925035039),(14,14161666199),(15,37783101309056312618123281),(19,34760380886610822390079510),(20,842273745968218226),(21,13577348635934797389872),(23,15100682268),(24,8855085730906832756774),(25,8523238029752802369582),(26,8670987630975357657242),(28,4612122900030191558685),(34,58492806847479776270408966350062215195),(35,41875712499088807383029146213447516274),(37,1058466873409659014),(40,1121499123834839191),(41,1085494517682266247),(42,9298240006267967332491),(43,129208119910446),(44,9298010291897223168156),(45,63228093358106),(47,8043492070650799120522),(48,1117019166458962054),(49,824258247879999602),(50,15100780560),(52,15503646766),(53,29319698112943136233086993),(56,3800385095994014294027),(63,136354073100319),(64,8671010155020405497970),(65,71032915284523648158122098),(66,8265123192968470323222),(68,554660008236435892330417979527),(70,62566523287974682772627478),(71,102816619053134),(72,8855495628299160141870),(78,71031107332450595076456582),(79,6863013036624194723886),(80,136349642965014),(82,1035928528602734689),(86,13651644583316340760626),(87,73752592536779443454320793),(88,581901339779389855197484531826),(89,4462655056206179551408873255616652),(90,120410416078894),(92,1117021915238055967),(93,851248505401106459),(94,1058459724368044059),(97,1558308699096301594),(101,1396148323769171987),(113,8634058125027579314222),(114,69520835506133846121111594),(116,1540284404378034201),(117,1035927981262946350),(118,1842015682263506966),(119,9150638968851158327395),(120,119857236893723),(121,71032915230462858631528562),(122,4564084413017019135612054134841371),(123,1117021915707818015),(124,1058469619772547207),(125,623996741465770995364395901016),(126,837765749569536138),(127,113811735593098),(129,1288059732078215175),(130,940943844211168035737010921517),(133,995415378242396298),(134,940939013525403961419945697309),(139,571990866813037042330451271711),(140,282277532887434866873424109578),(142,87421711728779),(145,76471420797393502849982491),(148,1058446529827037329),(157,111230030490288337657135151),(158,11142617126028152455182),(159,2080555022),(161,66196436765371994835509262),(162,72846451511323793389117610),(164,8634112168221497196715),(165,7708211984171665776226566818062434),(166,76169189527141825707958298),(167,842273747042017394),(168,1135043460572610649),(169,12766083761536674521114),(171,806229552631603247),(174,842272098110136459),(175,224306882355276),(176,1139513521673158810),(177,931005871429744086342015844406),(178,157232243359766),(179,157232243359758),(180,157232243326990),(181,307043890308155370335036063782),(182,1396182408629633049),(190,70730241049186287003713650),(197,222104838832168),(204,3793263735438554786575352534868118),(205,13208413748962376736809),(210,72846304000435343800205447),(211,307045703918259249557736652879),(215,824256599485046919),(218,1117021914030096415),(222,1080959577744859150),(223,9150666050926625734753),(224,10268844128),(226,7464798281412636652810498506235983),(228,1053944579668107310),(229,281379258510763385941133587263205122780148179197894710),(230,13893034119),(231,4612231017210728374301),(233,127006882013353),(235,129205166882862),(237,101716906598566),(240,3357676757270204243997),(241,5030619483347846497848255376187507),(243,17833574512392270791196678),(245,13356005718149585920045),(246,1396207697397170198),(249,12987566294214372171873),(252,102815948431406),(253,9150666051479267508390),(254,66526963687441),(261,1058472921126355058),(263,9298276037814301646908),(264,9298240006267967193133),(267,60149737269758787654810196241998233606),(268,58491143551245410285056781453680066570),(270,481935193277063238),(271,128452353101016640017219596),(272,896306371617738378730550288463),(273,1053968764427460658),(274,5111763977948954719381432126767249),(275,10552551004195963265050),(277,1053962173397491738),(279,1062978719843836079),(281,72543814246047864993816657),(282,5030609566527761580877169369702446),(287,138550948626493),(288,1360113478899417126),(289,1360113478899417102),(290,1360113478899384334),(291,1360112928808026126),(293,96768433111086),(294,8892172917275247042606),(295,11812552750),(296,111229440473698957228081255),(297,132503030603822),(299,9298239945236414136399),(301,71032730763038616022532234),(304,788225053955506321),(305,132503701938349),(308,454634856566628979584445494274118706675726),(309,544998782736457753),(310,38884340954569409895577405374303690758),(311,1139531116342124698),(312,1117019163707097185),(315,37783101309035419481268255),(317,100617126207534),(318,1058472919313989746),(319,103372308143979643743551510),(322,945857638117474418),(324,282266651374322593258251894799),(325,34456525938062699905761286),(326,12987624852554332774492),(327,1747449987975569480),(328,6789226074075735179378),(330,102816485367922),(331,1288079526508879883),(333,102816619585650),(334,100617327632498),(335,102816350888050),(337,819754100241612915),(343,62263258792884899607207962),(345,7707625170669437038695704552898632),(346,15100747806),(347,115461137539186),(348,12765709912188456771610),(349,37783396497502135961526363),(350,132506654728361),(352,9150666051477992169518),(356,950351341267665034),(357,846785747436581176239911788595),(358,396361849265897486),(359,1396146674501828646),(360,38385900738543649946240151957885485084),(361,102816753819818),(362,1396146674501730326),(363,1396146124410372118),(364,12215058455),(365,986341650613919766),(366,851283145722814619),(369,1010270297844469834767580012637),(371,45084674809887),(374,114363101438023),(376,1896135297608646678),(378,1135026959374835743),(379,1139534415481421978),(380,1139477233829470305),(386,16644833360),(387,101716571013289),(388,1139539913509134509),(389,886458763679755531976452726806),(394,4464625524577501896726),(395,14026547292),(396,34760011924690706729615386),(397,1040455772562309254),(398,1414162721943142426),(401,4612203982416274448410),(403,4612203994514123972650),(410,1585399025263312984),(412,846779546632380530),(414,8486511193478528229398),(420,1135011022429913265),(421,103916131229846),(423,59489078611643519304379446552884011050),(424,8634112174271025463430),(425,123704789164055),(426,463901001343385614),(427,15090724712026491559950),(428,6899870505871676227698),(429,729113),(431,15100747792),(432,1035891143395065898),(434,43433863667738),(437,579421831557904821953730363423),(438,67797402372312750923445173886997069834),(439,109412029908202684592807978),(441,104584702257691367454269459),(444,103375185313602399072010312),(447,1117013110621134879),(450,70730646931628244690362502),(452,4243210557447610237006),(454,9298276030114096889970),(458,71032730817071915745009831),(459,3691241498),(460,120410416431258),(461,121510599196879),(462,563012083009683516),(463,436897547735842838),(465,9298140883638408863804),(466,1058472920589369458),(467,1558308699163549722),(468,15054128499943426236495),(470,57495885442121480643095486070796730374),(473,134155586650226),(474,1017933375104016498),(475,32039633637626512138633226),(476,2454411749915450809180565459427354),(478,8080516178031825469574),(481,343),(486,9298240006267967594703),(487,12618090917005437296662),(492,15089792469104259751946),(493,4169428074854378496017),(498,13893214406),(499,4206321569050722033686),(500,8670866033785418539146),(501,37782326473739374294351901),(503,842266599142613106),(504,1139539913509036205),(505,71032915284526946693070962),(506,1117016964952383602),(507,131951059410991),(514,1117015867587485727),(515,12322934001327489081358),(519,563016481593114715),(524,1585335794821357645),(525,37783175050993310500118550),(527,1121499123834781831),(532,1747449987371507729),(534,3691241486),(536,1058466322848080019),(538,132505379938511),(539,71031291813405979613388946),(540,123709286916303),(542,1035930730847658123),(545,34156139364758386114945066),(549,131953543487632),(552,13208949747138566045766),(554,17780392067639157665472765989098807306),(556,9335110974215608688754),(558,120410819158130),(560,117112149532786),(561,120410684416114),(562,1072090530547068366416735551494),(563,109407312994335),(564,100615985537171),(568,11437526291494759424041),(572,9334894774494520754291),(573,6510313552),(574,70730241049186286936604787),(575,1103511116020621519),(576,1085494518957334663),(577,432),(578,1058449279075868826),(580,76171477279255116050219122),(581,563012631691485213),(583,1117016967099867250),(584,123624987881501423697125399),(585,127008760848519),(586,188022394601542),(587,8523409193480704614602),(588,188022394601494),(589,188022394503190),(590,6510313560),(593,9298276019117369720929),(594,1058448728514551943),(598,1121513419297931378),(599,1098993770350174322),(602,87417684697116),(605,124258908258418),(607,113652235457531251960594505),(608,136354476007629),(610,9150666051479267237934),(611,1053944578527281198),(613,1558296054712647754),(614,842274846889312426),(615,1121520566727778418),(616,1558296054712582170),(617,57181517660198),(618,13208765039629923311654),(619,1540350927046377494),(624,986399379404070995),(627,9150643533480057020530),(628,871585959134056324671609110625),(631,74962256293718160435232903),(632,2072696),(633,8855446074957484990545),(638,1837521980522823709),(645,139103053766856),(648,121510733349021),(652,1396146674501730335),(653,106394770402106484743864417),(654,842273747377578119),(655,3579082725447916797974),(656,34155733486838173420216342),(657,12765628834750780792858),(658,1053968764359983142),(660,1842129479837917198),(661,43432789884945),(662,1080990368231456839),(663,117269752542751101043810383),(664,413),(666,871585959134110393705593700449),(667,193520556769360),(668,193520556703769),(669,1540297598517370905),(671,6752319075129434095766),(676,4206335084793312657414),(677,129208120270962),(679,15436898419),(680,15705333875),(682,109416273159295822887477290),(683,111829918476949987696984103),(684,62476251402708054973642869016728633416),(690,128655343083563),(691,1585320400450166801),(693,6936818045460558168178),(696,69521278336085707285266462),(700,1032495794575179479080858001434),(702,15099723800),(706,11437229051168694591495),(711,72846414752957380297089193),(713,708177873468824838309864767519),(715,9334894775044209459368),(717,1135036313881665675),(718,1058472368484507787),(722,13872496542763753201761),(723,842271545871089778),(724,76171182131349937166835826),(738,53332421484570),(739,61147003124512628533347499552801423432),(740,134705409581170),(741,132505043869767),(744,9335110971468507898056),(747,9298240006267967348906),(748,4612122911025911816214),(749,8120967260),(753,124808731189362),(760,1035927980457377815),(761,1121499123901980838),(762,579422134859635697650284707955),(763,1013430326775996573),(764,30790016974870),(766,1058472920119394418),(769,698121168120897578),(770,136905641074802),(773,563013732679901244),(775,100615985512583),(777,8523220017003560591474),(778,1017928977057505394),(779,1017933926604423282),(780,9298276030116244635762),(781,11437526317883374034969),(782,103371643899063401802514511),(783,1974368),(784,842273746773524594),(790,76171477279255118197964914),(791,2080587798),(793,1121496922798055538),(794,6288294709540321106910483858055195),(795,63779392602162),(796,1058473471284658290),(797,842274846687944858),(798,842269348257259659),(799,124259109585010),(800,563003285842837578),(801,102815948292142),(802,8523233532200489115763),(808,127558852329543),(809,986391135013560455),(810,66527433523256),(813,1135043461646639261),(814,563016481593032760),(815,68725987041368),(816,69520134538887693346340978),(818,66524144877593),(819,940910601039015841510602686524),(821,1035951069798907993),(826,6936818045460759527558),(827,4169428061659701960721),(829,486447589735653418),(830,66528238829624),(838,213856219643910),(839,126457730384006),(841,218254266155014),(842,213308745809960),(843,222652312666118),(844,224851335921670),(845,224853617901608),(846,1080987069696835665),(847,3481969),(848,3514655),(849,3547451),(850,37782916774058281973399612),(851,420),(852,424),(853,71031291808897980798419078),(855,1585335794821455960),(856,481935743771099215),(858,58830449360938),(860,11812519982),(861,1751932692720738310),(862,517970588104065103),(863,3383583),(864,1288079523287638030),(865,563012083009781840),(867,846782120068758964697514983430),(868,3547423),(869,9150593986733705797712),(870,220455571390504),(871,1040451924674601105),(872,453139555803097756709925568650),(873,950359589014364275),(874,11437499272096353927199),(877,3186987),(879,3350827),(880,3187015),(881,34155733468823774910734358),(883,1116992773346967574),(884,517972787932479526),(885,63779392733266),(886,136355549806798),(887,168780672630856),(888,3449143),(889,3547447),(890,9298276032309361516649),(891,13577366650333239771184),(894,563016481593065532),(895,9335174021861613166706),(896,12322933991431280402446),(897,3285347),(898,195168951697480),(899,35364179619045444489150503),(900,157233854013466),(902,1974396),(903,224306009833544),(904,48383209693215),(905,30830486416546749686562822),(906,921139219441970303187357958226),(909,11437499269896189689875),(910,1585329197751697425),(911,8634062628076712550547),(912,3481935),(913,3514703),(914,1013409982320877591),(916,37783138157504615271751750),(918,4612194984014454849553),(919,409871001766641678),(920,4243188036700694315030),(922,3514711),(924,13356005721448725102666),(925,127005338452103),(926,8338910206652945940594),(927,563012082338488349),(928,3514715),(930,62128917250127),(931,9335137998015013806255),(937,846779544954421395),(939,131955220553809),(940,6774587279018832520536411041497158),(943,103371644007166290231492690),(944,71031291804385585078034547),(945,3449191),(946,3481959),(949,7018421895296153359916521843056666),(952,9298167919527810760758),(953,3416427),(954,9150666050929377599622),(955,37783396492986989851140125),(956,563012083009585200),(957,517972787932512298),(958,1121520564580032626),(959,9298240006267967332527),(960,6899902034917157068915),(961,16979337305),(963,138546586230899),(965,1134992874514653275),(966,11585118278274758623261),(967,1585335796432117789),(968,26391433527334),(969,113813010260060),(970,6936818041062712983666),(971,3449203),(972,138548934877277),(973,1558330689328922698),(976,8356637517069257298431422878531590),(977,1823983689688825871),(978,79170139054102),(980,193522167455836),(981,13893156945),(982,8486344547653704138899),(983,8671014676764458287218),(985,842274297670066290),(986,1974392),(988,37481165033591828967596120),(989,12322888955435275247623),(990,102816753819802),(991,828762948495466634),(992,76171477229708373725552698),(993,50583642456090),(995,544997684231733304),(996,563013732679901276),(997,68725987016733),(999,10671595536),(1000,11437499272096421175318),(1002,9298276025714439249980),(1007,8486322008206566809616),(1009,8670987648569691291822),(1010,1085496716705521803),(1012,1134992878205673552),(1013,428),(1014,6899902034917492613235),(1021,1053965468308422745),(1022,1540297597712261145),(1029,4243215061047036207135),(1032,119859249930267),(1034,1099002566443196530),(1045,500184299868538469886584078382),(1060,544997684231667760),(1063,846779546565165170),(1071,4612167953620597448730),(1079,916146359718113031114648567858),(1086,69521278336098901424799769),(1092,1058470170803527726),(1096,8855473096551423549528),(1097,129207314800794),(1105,1540284403572727833),(1107,128658296430691),(1108,1288072926217814033),(1109,50029859618835),(1110,517972787932028935),(1111,58830448975883),(1112,11142342353119804121105),(1113,842274297670320242),(1114,9150621011627119288416),(1115,1139531114798792861),(1116,129206509478033),(1117,100615985512586),(1118,50029859676174),(1119,9298276019117571121249),(1121,1139534962686836850),(1122,8670902060383414247575),(1123,132503030833198),(1124,134150553231474),(1125,936862529195171882),(1126,71032472508611137922719859),(1127,986372987299758102),(1128,100617461899411),(1129,508963388043436046),(1130,43433863667734),(1131,9150666047629634240600),(1132,927841588460380186),(1133,3394610782210705539094),(1135,8338770595064497520754),(1136,53332220174353),(1137,132503433502889),(1138,50032745373715),(1139,4612194984015663063088),(1140,76170591758951444814364702),(1141,98967926202513),(1142,76171477238698530349047922),(1143,113256207974417),(1144,63228026224662),(1145,101717107900569),(1146,990912328638914707),(1147,517973337956999210),(1149,1085496714557874315),(1150,8670816494190054449266),(1151,1288072927291629590),(1153,70729761325728686972256298),(1154,416),(1156,30829305680793252013359110),(1157,1058472916428152946),(1158,129205167055014),(1159,8855446074959027961910),(1160,11142297321521979711530),(1161,9298212941231439978587),(1163,1139534963089514610),(1164,1346604327673872390),(1165,8264857502583775559738),(1166,1053962173465280683),(1167,8486511163791781781575),(1168,1585329197751664657),(1169,11142315338119512449038),(1170,1121523314097201198),(1171,129205167005742),(1172,9298176929482153582706),(1173,123708951281809),(1174,8634062628076712738963),(1175,1135043461982617785),(1177,4237642543515028428393852329292736487647207468),(1178,103371201177208933120147526),(1179,824242854582960266),(1180,1085496714893582504),(1181,68727597703259),(1182,10536878104),(1183,121504357154906),(1185,8670956105778502721650),(1186,1017933924859535474),(1187,12214067223),(1188,37783396492990289057349692),(1189,284757040223115857019531378698),(1190,1139513522008596634),(1191,3514721),(1192,9298240005718076661856),(1193,10402127894),(1194,824254950284402785),(1195,569518311243770398543784452174),(1196,3416379),(1197,62128917250121),(1198,102814874558598),(1199,8855473083357954695207),(1201,87421510426759),(1202,3481903),(1204,8486326530506415587462),(1205,123709286916174),(1207,1135043461982617789),(1208,120407194820742),(1209,3449175),(1211,436899194788372505),(1212,13651153631026661310514),(1213,1121520564311597170),(1214,842273747646120104),(1215,463901001410535438),(1216,3547439),(1217,96768768712843),(1218,69823509664897919183216663),(1219,1117015865104736310),(1220,15089648338520537948170),(1221,986391134678147211),(1222,3416445),(1223,1121496924475826326),(1225,213310893555784),(1226,517946396431958042),(1227,132506587684998),(1228,1040455772629557383),(1229,5503500310),(1230,120409073901718),(1231,842269349062525062),(1232,102815008776326),(1233,8670811988390866919538),(1234,102815008735371),(1235,1085494515534741673),(1236,103375628089504462335557650),(1238,4612231017210325721117),(1239,4575337528514627559521),(1240,193520556802128),(1241,5030607089134385638533765771493430),(1242,2892111),(1243,3416411),(1244,1058470171138973835),(1247,9150404784419448447030),(1248,13872496542763753201720),(1249,986399381686542483),(1251,12618036862264231256095),(1252,1017933374499733618),(1255,102816082608267),(1256,8670902070828439232627),(1258,1139531115805499549),(1259,13208413754460270542886),(1260,8633787858466026315806),(1261,8634112177563386011744),(1263,129207314800841),(1266,842274297670213779),(1267,1135030266030686301),(1268,129206173802669),(1271,1058449279075737739),(1273,127007553347719),(1275,990912327095312498),(1276,819700216856043534),(1277,6936818044912748806259),(1278,8633918497494601515146),(1279,1099007517198532722),(1280,1918659564040838266886),(1281,32340684347767820887670790),(1282,72844680538322124993282214),(1285,1085468127255675049),(1286,100615985488010),(1288,114363102060679),(1289,13651153631026661179442),(1290,124255217016946),(1291,990912328639144095),(1293,13651108587333000847410),(1294,13208332681418425950255),(1295,129207784136843),(1297,119857237205085),(1298,7464550728467797728603775821422622),(1300,129205167063215),(1301,990912328639144083),(1302,3481963),(1303,2039932),(1304,12685009069),(1305,11745444009),(1306,1017933924591100018),(1307,132505044328583),(1308,842273747041992818),(1309,13355960682153647882282),(1310,481918149437308975),(1311,986391134678106271),(1312,1058466323049865370),(1315,123159127982193),(1316,9298167939323516395550),(1317,136351656902713),(1318,15101190342),(1319,70730646931628243549544618),(1320,113260301246486),(1321,13577920662914648899632),(1322,13577366650333239574576),(1325,10604437530),(1327,126457729998987),(1329,940939013525543582905609707579),(1331,8523413677836462268531),(1332,15033139280),(1333,12618581872588349693977),(1334,136351858401432),(1336,123703447691379),(1338,824257699667894444),(1340,129204361674891),(1342,14020088509751536082989),(1343,12322906976431257542670),(1345,6936818041063652671602),(1348,9335110950026084720754),(1349,108203325485551235583762511),(1350,70729060313450380912541810),(1351,990912325216264306),(1352,1058473471284396146),(1353,12987642854854590472272),(1354,9298276029017134923869),(1357,8670983144970466771151),(1358,287),(1361,846779546565034098),(1362,990912328437964915),(1364,7505387856700126030729720984199195),(1366,3357681261970483920902),(1367,9334894770645156020338),(1368,6899902032168378056819),(1370,1121520566325100658),(1373,12765709902292852490266),(1374,1013413832088191132),(1375,114363102093451),(1376,986399379404505203),(1378,1139539913509396685),(1379,1139539913509298381),(1380,8670956105778502656114),(1381,13577312604388663763017),(1387,1585333595798102089),(1388,111230030490288337657126959),(1389,8892339543313627709486),(1390,824250001945419890),(1391,9298140911124588765262),(1392,120410483581133),(1393,1540287703315791951),(1396,100616656593031),(1399,70730646877534465519370282),(1403,1058459725509836934),(1406,113813010128967),(1407,1288079524898267165),(1408,132506252337354),(1409,1585329197751697487),(1410,1117015867520663641),(1411,108203325485551235583762470),(1412,8486331036855090659496),(1413,6936818045462168944774),(1415,8634112154473709068347),(1416,1058470170803470504),(1417,108207494967663784778072111),(1418,4243233054552609906714),(1419,481918149437284378),(1420,116010826260627),(1422,1117016414861123641),(1423,1121523315976364201),(1426,1044962122311344334),(1427,11409866798),(1429,15436726343),(1431,1058472370967634059),(1432,1396146674501828639),(1433,1841989291568349190),(1434,98416425255046),(1438,193522167455824),(1439,94909975052706117683920943),(1442,1116992771199328279),(1444,7261716727097430491967127309467727),(1448,8634112156672665083962),(1449,8634112154473641828406),(1450,990912328102273181),(1453,91277847448039477437923375),(1454,940939013525403965817992208413),(1455,138553095626840),(1457,9298240006267967471818),(1458,157233854013454),(1460,111225787599529900205940815),(1463,12765709898993713274909),(1464,14905446625006609326090),(1465,931039717331005828323848421448),(1466,14020088509751939129436),(1467,623994323983093688972834766890),(1471,123624987840968476690931730),(1473,130305953980587),(1474,833266547921584281),(1475,222108463186019),(1476,1085496717980950733),(1477,827043686533867342118183862342),(1478,1040445877024604298),(1480,1058466873409265803),(1481,12618090913706902216729),(1482,127008761258150),(1484,886401642377635721902182293551),(1487,6510280784),(1490,8120967248),(1491,1058472920723611783),(1493,6899906535768945041562),(1494,16644833489),(1498,139100906021032),(1499,8560329705972183711912),(1502,1540294299177181203),(1503,1085496717980852429),(1504,1121523315976560841),(1509,1974481),(1510,842273746773524627),(1516,986403230916870298),(1523,8670987639222433071242),(1524,68725987041360),(1527,986399382491603098),(1528,129206576603275),(1529,76473708738656327737770163),(1530,12322934001327489499150),(1531,13960339531),(1533,127006881923177),(1534,2434178864865948489930935166894132),(1539,68725986951197),(1540,7626493056676983223126425174900808),(1541,13892198471),(1542,127007486197895),(1543,990912328840200339),(1547,102816485187731),(1550,114363102470279),(1551,1540294300586934294),(1554,896344759624742151614636867626),(1557,100616522227758),(1558,10671595544),(1560,8375664079363223412871),(1561,716158658924912719),(1562,12987156414964926521435),(1563,8855491084563197567006),(1564,1058448728715944075),(1567,1058448728716075162),(1569,14020088505352482938909),(1570,1824007878944710662),(1571,102816485294234),(1572,8855419053355559501905),(1573,1139531114798727325),(1575,120407194804371),(1576,1035927981598785670),(1577,109413152407687),(1579,120960977551507),(1581,1053962173465280650),(1582,71032730812578761746538634),(1587,103366643761299),(1589,1040448076048335047),(1598,129208052998283),(1604,8523413684433464967302),(1606,3383355),(1607,1666447868322136114),(1608,1085496716839960746),(1614,11437499272096421175334),(1615,76171182131347190535766170),(1616,76171182131347188388020378),(1617,120410684514451),(1619,1657439569421631536),(1622,100065759912075),(1623,13892198475),(1629,11585118260682304167978),(1635,13577312602188029493265),(1638,132502896558225),(1639,1085496717980573866),(1640,12322888965331215573009),(1643,100615985512595),(1644,113260301246479),(1645,23575750664013640577925126),(1647,17531121683048928624328710),(1652,102815008759955),(1654,824256600088977543),(1657,8855364983771751915550),(1663,8634062630277010899082),(1673,134154512908402),(1675,127005405601927),(1676,96768768680071),(1677,96768768532615),(1680,132503232192687),(1681,1085496717980590253),(1684,129207314800711),(1686,13355929156955920621615),(1687,9298140884736309698590),(1688,1121523315976298665),(1694,981901830581215370),(1695,129207314809039),(1700,136354475475033),(1702,927825092632322126),(1707,9298167934925336166493),(1708,8855364996965891448886),(1709,1040455772226789511),(1711,120410617364573),(1713,9298086833846011830353),(1714,986388934379520134),(1715,1135033563760001095),(1716,15100796956),(1718,13356577678601401155626),(1720,12618117945200270843926),(1724,856730677555827116400691798094),(1732,120410617364555),(1736,8523238036351483216022),(1738,8486430115495793778730),(1739,13208413754460270772262),(1741,842273747645841542),(1742,1139513522210095258),(1747,8265123242997524987979),(1750,100066162573335),(1752,3473467),(1766,1824026575072108616),(1768,1837537373954220104),(1771,1040455772629491847),(1773,1085494518957334697),(1776,9150666051479267565734),(1782,12987070839973862924305),(1783,1058466873409659027),(1789,4612194984015730008106),(1791,123709756661965),(1792,1751930493697449994),(1793,299598718729367594470465421318),(1794,117581244339748101895807014),(1795,14020088509750865256508),(1799,129206173704365),(1812,9298001285247925452954),(1814,3288653839),(1815,13208332681419029930031),(1816,76170997447705630625464474),(1820,102816082665617),(1822,1085496717980688557),(1826,113259361722383),(1828,16643792985),(1830,9298140877039728304144),(1832,981884780364947479),(1835,981871590655615111),(1844,9298212975316300472413),(1846,98967926169768),(1847,108203104088588605979025455),(1848,111829881506892948152139803),(1849,1058470170803527819),(1857,9298240005716868702286),(1859,1585320401255915597),(1862,14905478146905801613352),(1864,111225787635561995961163824),(1865,1080978821413699752),(1868,1080972771884539985),(1871,9298240006266692165771),(1872,8080516178031825715357),(1876,28110587807869520008265734),(1882,481917599077490714),(1884,15100796952),(1886,10671497240),(1889,10671497244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfe469f80b112d5 0x40ac80b9036a 0x2b8a058c07f0036 0x86413784490952) (w 0x41c089810f100e 0x1d2442c88430202 0x2e63f587350a62 0xbe44318b330751)) (q (w 0x18bc0b3807500de 0x1fc42c88610172 0x1a8429887490036 0x3fa05cc0010fd6) (w 0x3440dac831146a 0x214c00784a905b6 0x6c03f88610172 0x2e605880010a9a))) (q (q (w 0x41c26e8509100d 0x130c07a42198202 0xf9c06087f1044e 0x130c42c884310a6) (w 0x24f207ac7eb0d42 0x86440384490a76 0x6d210cc857020e 0x3d400782190e12)) (q (w 0x1a8439a80b910ae 0x1fc058854d0fd6 0x400d884310c2 0xf3c06783ac8037) (w 0x1a8435e837106e6 0x1fac3a087350e46 0xd741ee85c680ff 0x2e6342801a8163)))) (q (q (q (w 0x3d64228be910a1 0x202a081c0750205 0x101c09f41b582be 0x242210cc7eb0e46) (w 0x1abc6244227838e 0x6cc0c942a58a6e 0x43c11382d685d3 0x2e7a113c2810fa2)) (q (w 0x12a417cc4670f56 0x6545fd8654861f 0xc8622483788623 0xe921aec4491481) (w 0xda449a43798982 0xe8638285448707 0xac452081e70c05 0x6740cb844908ae))) (q (q (w 0x1e5c36a860d0c12 0xa0435385f90de2 0x13d41f5419d81a2 0x6542ba865083cf) (w 0x9161228cc70e02 0x152c1f98b8906cd 0x10546298c508563 0x11ec21382b2874b)) (q (w 0x168c1d584df09ca 0x24143b985310f6e 0x1c7403c43a98b6e 0x1a643568dd11606) (w 0xeac3bd40798d26 0x4fc00a89d6875b 0x1a9c3b180cd0346 0x109c058847a8347))))) (q (q (q (q (w 0xf7e4c389b28163 0x59a1f0c4b712b5 0x1a8404982ab0512 0x1fac75a8b170c5e) (w 0xa0c13c8a028513 0x1bc409f82d700e6 0xa2c16a42838d4e 0xec0cf807305ae)) (q (w 0x84c34b8b708517 0x56c1aa897f0082 0x2c2020c0c7019a 0x2fd2058c5310f0a) (w 0x10e03781670086 0x1bcc0b2828b02d1 0x3814214406f8d92 0xa2e31282ba82d3))) (q (q (w 0x248c19b807d043d 0x2a3c5c6407d9266 0x7a10fc41709ca 0xdc43ac425f84be) (w 0x129c25084211606 0x4cc1e58ac087d7 0x292423d41338012 0xa9412b43fd99e6)) (q (w 0xa3456f8a950952 0x12cc058899284af 0x186a058c3e10f72 0xa9639b828d8de6) (w 0x1524069830b1335 0xdc471780710196 0x120c3798599033e 0x1ea2038c6a70ec6)))) (q (q (q (w 0xd9a065c87115be 0x151c35a40d38b22 0x37341fd83710eb6 0x2e9425487a90e52) (w 0xc2e3f5894f15ae 0x111a1fdc65f0e51 0x100e1e2841113be 0x101e2db84ff1885)) (q (w 0x2202204c42f180d 0x1ad220ec8011726 0x1e5c30684491b12 0x18743f944298d4e) (w 0x155c326443381d2 0x111e1408625193a 0x20b2135c4b104d5 0x81c41641a98352))) (q (q (w 0x816102882c840f 0x20b20dcc1b91059 0x99c41641ab8356 0x83611b820c84cf) (w 0x20b2101c2031059 0x6b441641b7836e 0x996132882c835b 0x20b2124c2491059)) (q (w 0x29e4416444d9462 0x116e519882c88af 0x1982233c237176d 0x30c4416446b846e) (w 0x121e11b8be688ef 0x20b2259c23712d1 0x8dc64444b78f02 0x13e6690882c8983)))))) (q (q (q (q (q (w 0x20b207ec0fd1059 0x31744164307860e 0x1416691882c8a03 0x20b2283cced1059) (w 0x1efc4164509921a 0x149e68d882c8a1f 0x2c22299cd191059 0x13344164537846e)) (q (w 0x15166ed882c899b 0x1f8a2a4ce391059 0x282c4164557846e 0x160674f882c8abf) (w 0x23322c1c2370f59 0x2c2c4164591846e 0x16f647d882c8b43 0x20b22dfc7e51059))) (q (q (w 0x1aac41645c191c6 0x166e2cd882c8b87 0x20b22e3ca831059 0x8dc4fe45cd9a62) (w 0x180e11b8a8c8bab 0x522308c9391059 0x12144164149846e 0x16602c882c890b)) (q (w 0x20b230ecc3f1059 0x5744164035806a 0x8be117882c82bb 0x20b21f8c3f11059) (w 0x26e441646278e8e 0x1946514882c8c9b 0x20b232ac2371259 0x1cec4164661934e)))) (q (q (q (w 0x1a464c5882c8cd3 0x20b216ec2dd1059 0x29d44164693939e 0x1ab6502882c8d57) (w 0x20b2359c8c51059 0x268c41643e987d2 0x1b5e68b882c8d6f 0x20b236cca4f1059)) (q (w 0x10f441646d18da2 0x18f631e882c887b 0x96a372c77f1059 0x38c4416425b846e) (w 0x147628e882c8df3 0x20b2240c4811059 0x2abc41644a5894a 0x4f611b813c8df7))) (q (q (w 0x20b2380c9551059 0x267c41647059bc2 0x1c5e4c2882c8e17 0x20b2393cdd71059) (w 0x98c416472991d6 0x896112882c84c7 0x20b2399c9831059 0x167441647378f2a)) (q (w 0x8d611a882c8b3b 0x20b239dc7ed1059 0x3cc416405380a6 0x5160a2882c81e7) (w 0x20b21cac3951059 0xd6441642bd857a 0x986130882c86b3 0x20b22c7c58f1059))))) (q (q (q (q (w 0x8dc0de46138c26 0x14fe29f882c837b 0x20b20edc1db1059 0x333441645938b26) (w 0x3e607c882c8e8f 0x20b2041c2370105 0x9b441641298252 0x9b6148882c846f)) (q (w 0x28f2148c3a51059 0x41619b810504ea 0x2062188c3690621 0x8c35c43378036) (w 0x1054337804b010e 0x155c20184110b5a 0xe962a78ac7078a 0x93c209819f09a9))) (q (q (w 0x17942f3841704aa 0x100e2bb85af0b6a 0x5bc0b880b70dcd 0x7944ca810101e2) (w 0x1a9c3c287630806 0x216442e8281191a 0x153c19b82c71086 0x214a1d2c861074a)) (q (w 0x215c42e8757034e 0xe9432c859910b2 0x21620d3c68110c2 0x1d8c70243a5935e) (w 0x2c62bb86a70162 0x218442b83a510b9 0x69e34081a70cb2 0x2d7a1d2cebd0fad)))) (q (q (q (w 0x7cc5af44038952 0x215c29887490952 0x5c452544d5834e 0x73c22388070cdf) (w 0x14c43d3885710b2 0x1a9c3cb84830de6 0xb1c42181a710c6 0x12a41fd4447866e)) (q (w 0x215c22386e79656 0x135442981a710c6 0xf142f685ac834f 0x69c43044479a7e) (w 0x5e425887f0834f 0x69c42c8b1d0f8e 0x1a2442e82c7066e 0x1c220d3c861034e))) (q (q (w 0x19fc0d340bd817a 0x3c40748c2c89ab 0x2f440c40e988a6 0x21640388852817b) (w 0x24640fb40719086 0xb5401e8011042a 0x25fc4888c9d059e 0x1b2405e4011833e)) (q (w 0xf641b6403d8906 0x2c0c0218be909ee 0xf442987570832 0x215c42e88631032) (w 0x1d2426a859910b2 0x1c8c24186c90a62 0x201a05ec8430fd6 0xdb66f680f18f9e))))))) (q (q (q (q (q (q (w 0x2174431885516ba 0x153c26a83cd10ae 0x14c43db8749017a 0x1fac3a084830d46) (w 0x2fa41f545ad9086 0x218c42987570e8a 0x1d2442c885710ba 0x1d363f587230a62)) (q (w 0x16b626a85990b5a 0xf3442a817514c5 0x16b23a8c8631086 0x2f22d6c1a70d0e) (w 0x1d3205ec1a70d0e 0x2f426a8599016a 0x37b424580f08e9b 0x215c42e886310aa))) (q (q (w 0x2f42d684d51086 0x2f63a685310e92 0x150442c8d291439 0x2f435387630aae) (w 0x2f42d6807081e3 0x177c2b0407181e2 0x109c20982b306d2 0x2fa427584170856)) (q (w 0x218c5af8855033e 0x14c43db885910ba 0x2152078c6a70ec6 0x1d36431875717d2) (w 0x2f442b807101e2 0x16b40d384d50c8e 0x21542458d6880e3 0x69c3438070817b)))) (q (q (q (w 0x1356616880680e3 0x1c60388685034d 0x21520d3c115076d 0x1a921dbc8570836) (w 0x16cc2d783ab0b6a 0x206406883b68837 0x16b60f2841a876f 0x1fc416c84ab0e61)) (q (w 0xaba352c80702e2 0x2154408886309d6 0x1f5a157c8571032 0x1d663cc873191de) (w 0x20a444b80d107cd 0x1d7605a881887cf 0x2064005812f1125 0x4be00783c5181a))) (q (q (w 0x215c42a84a90711 0x1c42a9876790c2 0x1c407b812f07f2 0x1c407b8818825f) (w 0x4be09786ec8ed3 0x218414086651d71 0x31606287fe8edb 0x4bc3b4876d1085)) (q (w 0x81c4e88456825f 0x5c416c404d809a 0x193c3d886f30fa2 0x1a0443186250952) (w 0x2184163866f058e 0x1a040e78862840f 0x218442b8207100e 0x1a243b48843025e))))) (q (q (q (q (w 0x7cc3b3412f825e 0x218425486ed0e8a 0x176a0e7c85d10ae 0x4845f742079446) (w 0x5bc0bb8cac88af 0x27450f82730c9f 0x139c46180a90016 0xfc438281ad0326)) (q (w 0x20642a58681098a 0x4bc163807101ee 0x1b8419089fe813b 0x19f414787350c46) (w 0x21543f583e1093a 0x152c2a983f90aae 0x1a0442e86ed0952 0x1c4097809d10ae))) (q (q (w 0x155c0b8820684e7 0x3dc40c809d0a96 0xb1c5258071025e 0x1a0442b82730dda) (w 0xc6a04ec68310c2 0x64c07984e70592 0x12042a2800b1216 0x82a079c54b0a0a)) (q (w 0x1314345800b091e 0x3ce2a5859b01e6 0x9ce0b780b7119d 0x1f2c5af88070242) (w 0xc8642b88630952 0x119c0c782a10911 0xac4316858708c6 0x2064079854b07e6)))) (q (q (q (w 0xc8440c42a181ee 0x218404e807101ee 0xd9c1648b948563 0x2e4424384d90782) (w 0xa843168463008e 0x3cc158820b07e6 0x152c07b8819013a 0x11e09782c700e2)) (q (w 0x2760ca85751521 0x8ca07bc67f008d 0xedc431412f89e6 0xac63a688568543) (w 0x3a419142c981ee 0x3a642b886310aa 0x217442a878d06d9 0x120c3a486a310c6))) (q (q (w 0xf442182810a62 0x201a190c0f710ae 0xa044498039024a 0x210c42b88630eba) (w 0xf14606800b01ee 0x1a92191c00f00e2 0x13ac150845303ce 0x215c43188550502)) (q (w 0xc8c07b82c71086 0x16444b8835c83cf 0x6743cb88190c1a 0xa042ab85410d4e) (w 0x1a140f383211086 0xe2c5c5419d808e 0xf620f3c7190e1e 0x1c8c24186c90086)))))) (q (q (q (q (q (w 0x129c1d042a18fd6 0x48426e84490c1a 0x13ec0f382a11032 0x11cc391879709ca) (w 0x1fac353847b100e 0x214c3ab873f0e8a 0x166442b886310ba 0x210c14084c30aa6)) (q (w 0xb240ce80f700e2 0x1a1c0238685033a 0x118455a40f7808e 0x218c0468854833b) (w 0x1764429408d90ae 0xf4421885710c6 0x11c33f881901a2 0x201c21787ce807b))) (q (q (w 0x217442a848b17d2 0x210c2a583cd10c6 0x1c4023867f10ae 0x1d12038c03d01ee) (w 0x2174429873f096a 0x12ea07bc85710c6 0x19fc07b41e788c6 0x1a1c038803d008e)) (q (w 0x96c1b3403d808e 0xf2038c009033a 0x138a01ec0470d0a 0x1ce440383ab024a) (w 0x1d7442d88a70072 0xcda01cc85710c6 0x323c01c40478cfe 0x1dcc005885d114e)))) (q (q (q (w 0x1e5c140800f120a 0x71c34a40398d4e 0x1b5459886bb0c56 0x229c58781eb0e12) (w 0xb1c431875d10b6 0x1dcc24186f30d92 0xe207bc281120a 0x210c02380f7001a)) (q (w 0xb8c5814039807a 0x206442d85b70542 0x215c431885d10a6 0x14c43c2874910b2) (w 0xf401c8843008e 0x3de65787388073 0x211c33f885101ea 0x1dcc5a8884b109a))) (q (q (w 0xe419b803d120a 0x1a9c3cb80ac81eb 0x3d401c8281007a 0x210c02382ae815b) (w 0xe1201cc039015a 0x2654080816f0042 0x2b636c81e5123a 0x3d601e82c7016a)) (q (w 0x215c3ab8783173d 0x21ac0e2888e833b 0x1d2444288991136 0x6720e3c5310f0a) (w 0x3d601c884301ea 0x48608081210299 0x5bc26380b703d9 0x13820a6c03d001e))))) (q (q (q (q (w 0x1ce4581860d0756 0x2174429885b114e 0x14c43a4885710c6 0x24143b986a70f2e) (w 0x1bcc090814d033b 0xa0401c803d0906 0x2b2090c0f51086 0x210c01c803d058e)) (q (w 0x3d409082b10242 0x2c3a056c6830073 0xb1c056886314e2 0xe64218039007a) (w 0x214c42a822110b5 0x2b642c886310ba 0x2c4c5ad85e11a59 0x216442e885b114e))) (q (q (w 0x120c4c08843058e 0x24143b986a70ec6 0x1d9a01cc039007a 0x1bb42a983f90eba) (w 0x601c80010d06 0x1c240898013044d 0x4e36a80d116ca 0x2062000c67f0001)) (q (w 0x1b2401c85530026 0x4e42184830de6 0x1d5c0b885390fe1 0x3a4203875d100e) (w 0x218c42e885b10ae 0x1edc3a4800102b2 0xf43f587350a62 0x8fa074c8430026)))) (q (q (q (w 0x21841078665185a 0x4c3438001007a 0x607488430502 0x206413b8a2f0035) (w 0x4421885d10b6 0xb443b34013807a 0xcd41c483dd028e 0xfe425485db173e)) (q (w 0xf8429887490aa6 0x1bb442e885710c2 0x216c51e8b150072 0x44218281007a) (w 0xe634186590cfe 0x21743eb842f0275 0x1e1442b817301d3 0x1a8c59f80130a62))) (q (q (w 0xe443182810906 0x401e884310b6 0x120c3518b3f02ea 0xa04009803d0002) (w 0x18c2000c0391086 0x4e3e4849d08ea 0xcd201cc5a510ad 0x1fc207ac20702e6)) (q (w 0x81c1b481711146 0x1bb420b875d0826 0x21843f58735174a 0x44e19b801b10ae) (w 0x12542ef846f1811 0x104c1d583690b46 0x1ea420b84270822 0xf842548ba50dda)))))))) (q (q (q (q (q (q (q (w 0x216c42b886103de 0x1cd432c88430002 0x14c43d387eb129e 0xf408989050ee6) (w 0xd3a090c67f10ba 0x1b0c12885a30756 0x218c43085770b6e 0x120c4c0878510b2)) (q (w 0x24143b986a70ec6 0x14c442d81ef10ba 0x44c421803d0242 0x21840828932828f) (w 0x216c0a3855310c6 0x1e143db877310ba 0x40898531120a 0x41601e81211086))) (q (q (w 0x48442180d10119 0x1e41898584811b 0x43c01d84a70752 0x1c245b282f90202) (w 0x210c000808d01a2 0x216c42e81050c8e 0x14c43a4885710c6 0x48424186f30d92)) (q (w 0xe4c3874079807a 0x2da420c82a109ee 0x1e442987451606 0x218c42d885d1086) (w 0x14c43c2874910ae 0x1d5a03cc03d0242 0x12ac29c8b5f0eba 0x1e440c81710fe2)))) (q (q (q (w 0x1d243db8407100e 0x216c42e88430a62 0x215c0908863007a 0x12f422e80ae80f3) (w 0x4a046c6050a1a 0x62c3668dcd0f3e 0x2b2c65d825d04b2 0x37ec3c286a30886)) (q (w 0x442c85310906 0x16dc42b81050c8e 0x7bc42e812110c6 0xf442d884300f2) (w 0x21541c38456815f 0x1e7c00984eb1b9a 0x1d6c38188070756 0x151c2038cbb0b46))) (q (q (w 0x1edc35187731032 0x120c48282771bf6 0x154c0f785b70a62 0x191c4218001015e) (w 0xf442d885d020a 0x1e442b812110c6 0x4e04686ce8003 0x1f1a03cc1790001)) (q (w 0x1e43f88a4b0962 0x2064430885d10b2 0x1ff203cc2c70036 0x5b4258808d8622) (w 0x2be15a87f11496 0x1fac379873500f2 0xb1c00d88610906 0x600086870002))))) (q (q (q (q (w 0x1f5c09d802b00f9 0x5ec2db81ef07ee 0x5ec56c407990c6 0x416340800080fb) (w 0x1372087c1770fad 0x3c4b8800b08c6 0x1a24000411393e6 0x21843c382228243)) (q (w 0x41442182810277 0x51e0008685007a 0x2e600080b91031 0x13520a6c37107f5) (w 0x2d7c42a84b9021a 0x1b9c429410d90c6 0x1edc0a3810d016a 0x1d0424186a30a62))) (q (q (w 0x216c05c88430fd6 0x1ed40828863007a 0x486090800110ae 0x13520a3c6850001) (w 0x14c43a4861b0f1e 0x120c43180b90de6 0x215c090810510b2 0x4344814710c2)) (q (w 0x1e6461988528173 0xc1408687a9016a 0x14c43db874910ae 0x1fac3a084830d46) (w 0x206443080af10c2 0x1bcc00d80b91086 0x216c3f587350906 0x2be163803d020a)))) (q (q (q (w 0x2e7c325839116e5 0x29f434d876f0952 0x1774140862508e2 0x1e9c05c85530002) (w 0x32ec37985310f6e 0x210c24186a303de 0x44a086c10510c6 0x2e7c089c4e5082e)) (q (w 0x41425485db16be 0x130c18540b98172 0x2e4429840303de 0x4144318843021a) (w 0x6c40c88610c3e 0x2bc01e800110b6 0xbcc046816c8003 0x1fac39a84830de6))) (q (q (w 0x60a38000807b 0x20c4359809f0ee9 0x20c2046c001066e 0x112c29f409f8002) (w 0x2c615827b01fa 0x2be0b781730236 0x131c20a83c701c5 0x2c1c2ae819506d2)) (q (w 0x222c4ed8885116a 0x7240df88871106 0x2343538763013e 0x1a2c32c89ae811b) (w 0x20944108827103e 0x2c9a046c08d0036 0x1c615827b0da2 0x47405740b9800a)))))) (q (q (q (q (q (w 0x1acc05c8774815f 0x236000808d1062 0x23404f81c90ee9 0x38e034809e811b) (w 0xbd4421408d811a 0x153c1e6881901fb 0x41642b808d0cfe 0x43617e81290311)) (q (w 0x2bc2c0850f0606 0x41404f86b30cfe 0x19fc0464105811a 0x1d0455480c2823b) (w 0x1dcc35387970fd6 0x215a090c453120a 0x229c39c40fd81fa 0x2174094c85b10c6))) (q (q (w 0xeac4828773028f 0x27c08e81cd0d1e 0x3c6b24105820a 0x56607e8818823b) (w 0x73433f868f078a 0x2a0b6c09f011a 0x1aaa0f5c00f146a 0x7c42a41ed8e66)) (q (w 0x56200fc85b0fae 0x7340b6854d03d6 0x234082809f0cfe 0x143c057810c82db) (w 0x160400586b30c66 0x2ca057c1cd0cfe 0x344c0c486050a2a 0x2c9c00e80db05be)))) (q (q (q (w 0xefc0b783490e52 0x297c0f6804f0092 0x25ec34783510012 0x19fc08e80af0a9a) (w 0x4140b6809f039a 0x1a1c024c0e3011a 0x1d42057c337011b 0x153c05780490d06)) (q (w 0x14c435187410f6e 0xa12059c4830fd6 0x2b740538a6d03aa 0x1a1c63e800b0a1e) (w 0x1acc0b781790166 0x12404f80f9015e 0x41634180488167 0x234082823f041d))) (q (q (w 0x2cc02480af02ea 0x216c3058862811b 0x344c311810590ba 0x5bc593801d05be) (w 0x1a3c1a88a5f009e 0x2bc0ba811d047e 0x27c0e4808d0d06 0x12607180b30092)) (q (w 0x122046c5ad0631 0x2212057c3370d0a 0x211c4ed88750242 0x72434783ab04e2) (w 0x38e34080488167 0x211a086c4470091 0x26b440641218f82 0x5b6445888d10ea))))) (q (q (q (q (w 0x229443f84530119 0x8fc4f3816d014a 0x134080800b0236 0x43409086b302de) (w 0x27c071854f015e 0x27c05786b30172 0x2ca026c0490d12 0x1340e48689023a)) (q (w 0x1a14057809f0092 0x231c0f6404d8092 0x23602485c10326 0x1842059c4610959) (w 0x29c56e82b70352 0x5bc05c800b0a1e 0x23205cc6b30b7e 0x4741a880090e7a))) (q (q (w 0x12405c81c90a9a 0x1a404f804d015e 0x1e6c66b4049813e 0x1a3c229800b0756) (w 0x153c2ab885518fa 0x1fac3a081cd0092 0x224a026c337013e 0x218c05e808d92e2)) (q (w 0x6fc42188570d06 0x734026809f066e 0x105c176404d813e 0x2e60e6809e815f) (w 0x2f60b781570965 0x1b1c2dc83af0b45 0xdc00784b110aa 0x28400587f106ee)))) (q (q (q (w 0x2f405b80df01b6 0x216c42e8843066e 0x1342b2886110b2 0x24143b987eb0e6a) (w 0x27c0e6809f0092 0xde05c809f132e 0xdc19b86451ac9 0x2152026c09f001e)) (q (w 0x12a42a983f90712 0x215c430804d006e 0x176c10f8b9e809b 0x12a419b804d001e) (w 0x13642b8861006e 0xcdc3f5894f01e9 0x2d7a050c4a9009a 0x13425480a10d02))) (q (q (w 0x35a2026c85710c2 0x215443184530eee 0x1a0c0f18843066e 0x28604f8037009a) (w 0x12405080830415 0xfda041c04d006e 0x1242b2879102f6 0xcdc53381fb032a)) (q (w 0x20c02680370aa2 0xde0268689013e 0x12442e807910b5 0x1edc4c087731086) (w 0x120c48286a90f0a 0xdc34180830a62 0x1343448337009a 0x13633f803790c2))))))) (q (q (q (q (q (q (w 0x3f203cc685006d 0x155c01b88190cfe 0x1042041c0490a9e 0x2904092851707da) (w 0x2c14e84630166 0x73400783c50096 0x27c0418159006e 0x277c2854083809a)) (q (w 0x45c42a40a18096 0x27c421881910ae 0x13943c988568167 0x27c0e683c50096) (w 0x2e405980828173 0x1c457b8b108173 0x152c58f8bc112f6 0x73402480830172))) (q (q (w 0xdc3438037013e 0x9d405b84b280e3 0x2564091831d0c5e 0x229c193890510c6) (w 0x216440c885b0aca 0x217402480711086 0x7aa041c09f039a 0xa2205cc54d039a)) (q (w 0x4421885b1022 0x27c05c80bd8092 0x20e40c808300e2 0x201c1d5851118ad) (w 0x218c2db84070b46 0x2f04007867f01fe 0x20c04f85510166 0x159442d885d1086)))) (q (q (q (w 0x24144c6877310ae 0x20e01b804900e2 0x15041378dfb10c5 0x201c0058a3508c6) (w 0x2f40808107001e 0x73400080830512 0x216c42e8843013e 0x602480710aca)) (q (w 0x1c64a5815b004d 0xdc34380011031 0x20e34380368003 0x3a2000c0790001) (w 0x216c43184071d86 0x4024884310ba 0x14c442b87850f6e 0x2340004049809a))) (q (q (w 0x37b41d2404d839a 0x2365af88550956 0x433f8863009a 0x217401b87eb129e) (w 0x1e4024809f10ae 0x1d241f540018106 0x36c429887450e42 0x217442184c30b32)) (q (w 0x216442b800110a6 0x215c3a6809f00ae 0x206201bc0470002 0x466c88530432) (w 0xde01b885d10ae 0xe4c6e8849101d9 0x1d1423d86c30e46 0x214c42e88430fd6))))) (q (q (q (q (w 0x218c42b875710b6 0x6c33f8001006e 0x2fa441a401b9032 0x5c43cc40379082) (w 0x11ec25587f10cfe 0x214c3ab87450dda 0x215c42e801b0002 0x17ac71685608037)) (q (w 0x109446987850eca 0x2cac64686a90aee 0x214c42c88610fae 0x6c0bd80011086) (w 0x3e40054047866e 0x1a1c023885c8093 0x1a1c00d40478036 0x27c0348046809b))) (q (q (w 0x1f5c722824480af 0xcdc00d817b07ee 0x1fac3918853008e 0x15c35489650d3e) (w 0x6e026885d0002 0x6a023c7010e8d 0x15e19b804d8d0a 0x215a03cc6810035)) (q (w 0x7f43f040838a36 0x1fc204fc89b10d6 0x1f5a059c8551ae2 0x214c42b87f10ace) (w 0xf3c3fc40018002 0x205cc7f30fea 0x14c43a4817102e6 0x1e3c431400180ae)))) (q (q (q (w 0x201c02bc86110ae 0x38e2988749017b 0x146a000c00100f2 0x1a2400040798d02) (w 0x352446740018036 0x602680008037 0xac430404d861a 0x93c12a802b90ba)) (q (w 0x153c11785b5040a 0x14c43c288590002 0x654058885881db 0x21744308857164e) (w 0x410285990cb2 0x6546cb885881fb 0x150442e8861164e 0x1aa43b280fd0dca))) (q (q (w 0x3b600080ed040a 0x410283c50521 0xf14444854f011e 0x147a07ec00107f2) (w 0x404095879901a2 0x206442b81d70842 0x3f4429883110ba 0x41e076867f0002)) (q (w 0xb74114841f0015 0x153c4278a391286 0x41c33f8b2f0dca 0x3b6000820501da) (w 0xeac1b48bad0819 0x2184453836108a2 0x41e354876510b6 0x13943bd87a91135)))))) (q (q (q (q (q (w 0x270c0548a2b0756 0x3b4083410d8002 0xd5c27e411783ca 0x114456b8b030802) (w 0x229c1b08853100e 0x20c442e881910ae 0x1b24298874910c2 0x46e35487650906)) (q (w 0xd8408d83ab13a9 0x4760008659038e 0x144c1378b8317e5 0x4ac1a389d5116e) (w 0x45c08e41218002 0x2c9a08bc1e501da 0x217442c8b07032a 0x1aa43b2886110b6))) (q (q (w 0x86c36f81f4823b 0x2c0c52985e509fa 0x201c02183e10aee 0x216442987570236) (w 0x218442e881910ae 0x1b2429887850e92 0x13435487210906 0x45c08e411b838e)) (q (w 0xc9c452411781da 0x23da091c89f112a 0x1a2a092c88312a2 0x4041cc4117822e) (w 0xc9c1d588410e12 0x1cfc40741578ef6 0x1e720acc32710d2 0x112431787151c02)))) (q (q (q (w 0xeac26f84db0202 0x150c27284730d6a 0x225c3a28b030086 0x14c43a4884110e6) (w 0x1aa439084830d92 0x5640b6c6a70f2e 0x12dc3698cfe82b3 0x7260008c470662)) (q (w 0x45a0eac3ab0731 0x7542d141e38cfe 0x1b240ab88970b6e 0x7563548a2d0906) (w 0x20840f5c3271051 0x7be42e81d503db 0x18ba0fdc543112d 0x7540ab81010be2))) (q (q (w 0x21740f284830d92 0x7560f6882482af 0x794076885b02ae 0x494442415783c6) (w 0x7b61498000824b 0x210dc2950001 0xcfc000421f8682 0x80610080008443)) (q (w 0x2104c2090001 0x169c0004205840a 0x4e609c8000844f 0x209bc1370001) (w 0x4d4000412b8256 0x4c60988000826b 0x211fc3250001 0x47c0004127824e))))) (q (q (q (q (w 0x4b60968000823f 0x2122c3290001 0xcbc0004251865a 0x9be195800084b7) (w 0x213bc3470001 0x1340fb427b8662 0xa06026828683ef 0x20fac04d03e9)) (q (w 0x7e400042858536 0x80e101800083f3 0x2143c29f0001 0xc7c00042898532) (w 0x7fe0ff80008527 0x214ac3450001 0x268400042998686 0xa764f280008537))) (q (q (w 0x214fc7bd0001 0x188400042a18c2a 0xad62358000855f 0x215bc4770001) (w 0xfbc00042c99456 0xb8e37f800085a3 0x2176cc670001 0x1df400042f39942)) (q (w 0xbe625b800085eb 0x246a185c04d19bd 0x33a4000430d809a 0xc4e28080008623) (w 0x218cc5090001 0x312c000431d8c86 0xc865e68000863f 0x2169c2d30001)))) (q (q (q (w 0x2eac000432392fa 0xca64158000864b 0x2195c8150001 0x22cc000432d909e) (w 0xcc62578000865f 0x219bcd910001 0x237c000433f9b3a 0xd0e47e80008683)) (q (w 0x21a2c9170001 0x133400043479252 0xd3e60b80008693 0x21abc9430001) (w 0x27dc000435d928a 0xdb65da800086c3 0x208cc04d0231 0x257400043778a92))) (q (q (w 0xe1e2c18000870b 0x21c4c8ed0001 0x170c00043918b42 0xe864d280008727) (w 0x21d2c6750001 0x38a400043a98b8e 0xefe2ea8000876f 0x21e3c6030001)) (q (w 0x39cc00043d996aa 0xfb651c800087bb 0x21f7c9fb0001 0x30e400043f1890a) (w 0xfee30e800087e7 0x2203ca170001 0x5740004035806a 0x103638f800082bb))))))))) (q (q (q (q (q (q (q (q (w 0x220acea10001 0x189c000422f845e 0x110e3288000884b 0x2223caa30001) (w 0x19540004451924e 0x11863b0800088af 0x2233c9ef0001 0x1a44000408f811e)) (q (w 0xc26184800088d7 0x2237c6530001 0x1a4c00042dd85ba 0x11ce2f9800088e3) (w 0x2028c0510001 0x18ec00044778d5a 0x121e3a98000890b 0x2014c0290001))) (q (q (w 0x2ac400044898ad6 0x123e71e80008917 0x223cc4790001 0x1adc00043e987d2) (w 0x116622c80008923 0x224acac90001 0x18f4000443d887a 0xef61de8000895b)) (q (w 0x2001c04d0005 0x66400044af8dca 0x12d637c80008333 0x225bc51d0001) (w 0x93400043b5876a 0x12962528000849b 0x20a5c14b0001 0x311c00043f587ea)))) (q (q (q (w 0x131e5448000897b 0x2266ca3f0001 0x1ecc00044d58df6 0x1386385800089b7) (w 0x2131c2630001 0x17dc00044e38e6e 0x8d611a800089e7 0x227dc73b0001)) (q (w 0x24400040338066 0xe561ca80008123 0x227ecd9b0001 0xd64000441f883e) (w 0x53e0a7800086b3 0x221bc4370001 0x75c0004501933a 0x1196026846483af))) (q (q (w 0x20b0c1610001 0x16a400045058b2e 0x15602a80008a13 0x210bc04d042d) (w 0x253400043398672 0x10602680408003 0x216a026c04d00dd 0x13941ec406f81da)) (q (w 0x2bbc2d18b030756 0x1d240ac816d0b6e 0x21743548a2d0a62 0x1bc0f1812503aa) (w 0x79408b864701da 0x116c0c9406f82ae 0x84c3ab85e8822f 0x49629887850b76))))) (q (q (q (q (w 0x24c04a8b530c19 0x4941854093818e 0x12f418e8116812b 0x20c43848101024b) (w 0x1bc24186c902af 0x5661d5829080df 0xf7a037c06f1031 0x215c42e865906fe)) (q (w 0x79a0b6c06f1032 0x200a0eac4e1044e 0x78e41f88410f1e 0x11ea0b6c16d0d15) (w 0x9474c801d1abe 0xe641dd836706fa 0x79e0958186804b 0xeac44289510b45))) (q (q (w 0x1aa45168399004a 0x19fc26781e503ce 0x14cc0d581dd04ca 0xbd40c9835d0016) (w 0x1bc076854d02da 0x14ca012c20303f2 0xfac43541dd84ca 0x100443441e7911e)) (q (w 0x16dc0a585a30ab6 0x359c00a846503ce 0x33fc224899b0a5a 0x1c245b2833d0202) (w 0x1edc3a484c301a2 0x1c8424186c90a62 0x20c440c86a9145a 0x19fc10181e510ae)))) (q (q (q (w 0x1bc076802502da 0x1b240ab8818804b 0x23a012c0250906 0x1be0f283f9020e) (w 0x1c0abc20308f9 0x296c175416d837e 0x30ac0b68101047e 0x35245cf416d837e)) (q (w 0x23c14284210a0e 0x5b642e81bf02da 0x1d944428a8b1105 0x14ec3fb41e78d52) (w 0xa8400585070892 0x1cd40f38285146a 0x207c44588670fd6 0x3b42a6806f02da))) (q (q (w 0x1be101802510ba 0x2c9a0b6c2950a09 0x215c0df81e79856 0x11ca037c02500de) (w 0x612150c3010352 0x13840c9834f11a2 0x1bc15081f9083e 0x4dc0054185804a)) (q (w 0x3c0e683bc8617 0x98434e87e8863b 0x107c615850702da 0x11ac09b82a10016) (w 0xa8420a824504f6 0x940378185063a 0xc740b0819c82db 0x676150832304ea)))))) (q (q (q (q (q (w 0x67409c81e709f9 0x1bc0b6818501da 0x30ac130416d804a 0x2c3ee841f033b) (w 0x11ac08081370a56 0x52c446426184f6 0x6743ee416182c2 0x40409c852b09fa)) (q (w 0x28b4130832302c2 0x276c29886a90f6e 0x5b440f8867110a 0xc7415080ed10ba) (w 0x586012806f030a 0x2c1148c2b0495 0xcb44bd846b069a 0x58414282e3146a))) (q (q (w 0x1bc1508185082a 0x9601280ed0a9a 0x2a942c7845f01a5 0x2e9427284170592) (w 0x8840c988610f52 0x1d24270820504c6 0x14c43a480bd0a62 0x1be012826f0d02)) (q (w 0x15a069c2670a65 0x38a02bc5310e92 0x1a0406981930442 0x9bc012826300de) (w 0x22544e3887080df 0x1d7c4c384a9104e 0x3b6129875881c7 0x2d4c42089bf0c0d)))) (q (q (q (w 0x1fac39a80e282c3 0x1bc67f844901c7 0x1be102820310ae 0x78c0b6c7091031) (w 0x14c424187490d92 0x943408857030b 0x78e3408024833b 0x1bc080812b0339)) (q (w 0x28dc570836680df 0x215c00580e3086a 0x12ec224846308ba 0x15340378203004a) (w 0x43444a406f840a 0x14c424e87490952 0x38e05482c909ca 0x1a04086c2750275))) (q (q (w 0x940378205033b 0x22144ed842884c3 0x3be07788948593 0x98411380d30751) (w 0x80c037823f0526 0x3b442b406f804a 0x8bc2f7824e81a7 0x3b603780250a9e)) (q (w 0x5b6364816d1061 0xdb40b687550105 0x4ac16e825304ce 0x20e122827b0202) (w 0x98610d84f9049d 0x9407e80ed0106 0x12f408b408380de 0x87c0c240ed84c6))))) (q (q (q (q (w 0x93c095810109f2 0x215c012806f01da 0x3b40ce824481db 0x20e041806f004a) (w 0x3b6080816d0905 0x1bc041826104f6 0x1a04112406f804a 0x1a14012408384a6)) (q (w 0x153c1ca406f80de 0x8141fd83ed08ee 0x129461582e0822f 0xdb41a682d30016) (w 0x93c4638323048a 0x105408b8139026e 0x18208bc2050abe 0x943428185839a))) (q (q (w 0x1c4cb419d80de 0x89608b820308fa 0x9d44ed89791119 0x218413d824b0e02) (w 0x1a9c3cb8681044a 0xe32112c1170d0a 0x1a1434082850682 0x1a0411080d28497)) (q (w 0xc8c13d826f1cda 0x92c11288c704ce 0x940ce81170a9a 0x149c175411780de) (w 0x93c11f84e11856 0x6760378117026e 0x34a112c3330489 0x3fc095819d03c6)))) (q (q (q (w 0x9408b8139026e 0x19c4117402580de 0x41a037c54f07e2 0x3fe03780d383ca) (w 0x1ae408bc02318b5 0x1bc07f811c833b 0x19642aa81c680df 0x1bc18986a9145a)) (q (w 0x79401282f90a9e 0x94413b811a81ff 0xbe4037831301fe 0x1a2c2a780250cb2) (w 0x1aa451680ac80df 0xfc0638cda81ff 0x1c7436084d10c5e 0x288c40381a30176))) (q (q (w 0x20c442a881910b2 0x14c43a484830d92 0x196413b87eb0e82 0x12a438889b28237) (w 0x196462d881906d2 0x2184102885d087a 0x476037802510ae 0x2c9c14a81ab0325)) (q (w 0xb4425e82510016 0x476037843d023a 0x46c0d5ca231605 0x46e298874904ee) (w 0x1ee40228e870771 0x214c42a881910b2 0x1d2424186c91062 0xf843f587230a62))))))) (q (q (q (q (q (q (w 0x940f1c85d0cb2 0x18ba037c11d00de 0x10c0228b0308aa 0x20fc46b887110fe) (w 0x1c8c037889f104e 0x1fac0e386c90e92 0x196401284830a62 0x11642b8205023a)) (q (w 0x2184037c11b10b9 0x215c0228251004a 0x356401b40458d16 0x7941028b76806f) (w 0x34e10280d28237 0x10f462d84a90705 0x26ca08ec7eb0e6a 0x2d1431784a901a2))) (q (q (w 0x196440c862f10ba 0x1a2c06980450202 0x8c043841281a7 0xfbc593800b0896) (w 0x10f4037844305da 0x4742a784af10c2 0x21e0698861004a 0x104c08ec41714a5)) (q (w 0x9541138b270046 0x1bc3c28443048a 0x94430843d0a62 0x8e34580d3010e) (w 0x9141138117164d 0x45c037868a822f 0x10f401280870046 0xc4a011c0d310c2)))) (q (q (q (w 0x1b243b5406f943e 0x20643f587410906 0x8c2a7806f0202 0x1a2a022c025008a) (w 0x8c012886103c6 0x2d2443d4023808a 0x8c42b404590ca 0x21e4a3813e8047)) (q (w 0x18bc3a080c31ca1 0x1e8443d40d38fd6 0xda412a899b08a6 0xd4462d800d033a) (w 0x2d94042803b094e 0x120c364853101a2 0x17140af8920822f 0x33c41e8cdb0d32))) (q (q (w 0x59c01f8e510192 0x1b2406981650e12 0xfe29887490906 0x59603782f90625) (w 0x5620cec67f0045 0x150c193873903ca 0x21ec43b88791102 0x153c25786a9145a)) (q (w 0xa041d786ee82b3 0x181c25384a1055a 0x21043b88a1b0e72 0x44441e883b16a6) (w 0xfc4ab8453022e 0x28b421e83f902b2 0x12bc35387970d52 0x2fdc2cf403f8a9e))))) (q (q (q (q (w 0x208c61b89d9082e 0x28b4410882911d2 0xfc2a784af0d52 0x164a01fc19d004a) (w 0xa4472883ab1576 0x120c31789b70d92 0x40440c8205120a 0x6740128205024a)) (q (w 0x266c1ea8aac8223 0x1044006836907a2 0x45e068835118b6 0x20ec21385b70565) (w 0x45408b4159907a 0x105c25381590e12 0x218c5f4865f09d6 0x120c4c686c910aa))) (q (q (w 0x45e323843d120a 0x109c215898d0565 0x23a461b8905093a 0x45c4128a491052) (w 0x191c012803f0222 0x85a011c19d0046 0x1b6c0fa403f91ca 0x13dc56582131326)) (q (w 0x10c19385b711ce 0x21dc43c84191606 0x120c364886510f6 0x1c8c29887850e92) (w 0x3a0c57741118fd6 0x67401182b0822f 0x592011c857004a 0x1a0401141598a9e)))) (q (q (q (w 0x676201886082cb 0x8c342802502ca 0x734138402390ae 0xc4c002827082cb) (w 0x11441b641e382ca 0x106a0fac54f095e 0x109444689e708a6 0xe14122833303ea)) (q (w 0x734326839309fa 0x21d42a782050046 0x1bc0eb41f5804a 0x942a781e303ea) (w 0x34f40a241e38046 0xb9419882bf125e 0x16f4005805f014e 0xfe472b836d0d16))) (q (q (w 0xfb4248832d029e 0x8140f1808f050a 0x8a053c023004a 0x2d244324145830a) (w 0x78e42e86a90eca 0xdbc02188e50129 0x120c36488530762 0x1aa451687eb0e46)) (q (w 0x2560df800d10ba 0x25604a84a91121 0x3bc1d88043007d 0x120c364809510e2) (w 0x1aa451687eb0e46 0x78c0df800d10ba 0x19640e38819007f 0x21ac7348b028087)))))) (q (q (q (q (q (w 0x1d2402183fd007e 0x1f6a01fc85d0a62 0x1ac2021c86503fa 0x1a34387828f089e) (w 0xa5c56b88e50d32 0x10c42983b11d0e 0x1d2424186c9013e 0x12a42b840438a62)) (q (w 0x294023800d0086 0x8c012803f10c2 0x1cba01fc145014e 0xa5c10b807506ea) (w 0x276c6d3886711ca 0x207c4418875110a 0x1aa43648a2d007e 0x9405381450906))) (q (q (w 0x94053854d076a 0x1a14257403f8046 0x153c42d80438cfe 0xda44568236808f) (w 0x65405b86e9027e 0xc8c17e847305ca 0xa8403d83770326 0x1d2461a886280eb)) (q (w 0x1d633f80750a62 0x794199810104b5 0x217403a885480f7 0x2164023854f0086) (w 0x20a407b89b080eb 0x28b441089d91a5e 0x1aa402380750e92 0x10c42e867f0a62)))) (q (q (q (w 0x8c01f86850a9e 0x1382023c857004a 0x2dfa03ac1f9083e 0xdc41e781b506e6) (w 0x21e443584211d0e 0x1d2424186c9111e 0x1fac3a087350e46 0x44444040958a62)) (q (w 0x199c03d83a6813f 0x21bc56f811704ea 0x239400a868c80f7 0xa5c5818a7f0a5e) (w 0x10843a283b1043a 0x1c8c3a0879700f6 0x27c36487490f6e 0x14c43f586a7012a))) (q (q (w 0x217433f83fd0906 0x153c0218047004a 0x1eec10b407b807e 0x1ea04ac3b10a86) (w 0x25203dc03f0d0a 0x1a843918a2d052e 0x219c3f588e50d52 0x220c43a88851b4e)) (q (w 0x10c023807b103e 0x11e01f80250a9e 0x2c0c3a5857910a9 0x201c080833313ce) (w 0xfec196814f10c6 0xa1404782050cfe 0xed203dc68510ba 0x11c012807b0a9a))))) (q (q (q (q (w 0x8e42b8023007e 0x19c447a81550969 0xfc424584bd0da6 0x81401a83fb045e) (w 0x2d40114025826a 0xfc2fa8cfe807f 0x153c01284fb026a 0x3a4c20940258046)) (q (w 0x8b42f783e908a2 0x16741178159049e 0x16a01fc54f040a 0x16c42a404789da) (w 0x794083868113ce 0x5bc08f81010db2 0x10f41a88c5b0042 0x1ee0118025007e))) (q (q (w 0x227204ac6810dd9 0x107204fc89b0516 0x1ac432089e702e2 0x114c0b0809f0762) (w 0x32c12b85dd10aa 0x14c43a48973012a 0x27e01f86a70f2e 0xdc450d84530595)) (q (w 0x220c43a888510ce 0x25cc3cb809f106e 0x9401f807b0d4e 0x2dc28040258046) (w 0x4d4724827280f7 0x294a04fc8570046 0xfa420984170d02 0x1d3c34f8b5f0b3a)))) (q (q (q (w 0x95404f84a9167a 0x105c1028861049e 0x8c2ce83e90826 0x42c33c40a790ae) (w 0x17240c985d31c1e 0x2d61b682450436 0x12343b285631129 0x197c3e186a90952)) (q (w 0x279c42b885510c6 0xc642288195016a 0x93c053806f0a82 0x16740eb8101023e) (w 0x27c0128023040a 0x2d611f89c8814f 0x840b780070a9a 0x10f436c8c5b06a2))) (q (q (w 0x8c012809f014e 0x2dc595849a8197 0x1cd44b1816f1a92 0x288c3d440ef8fd6) (w 0x9407784d510c2 0x32c2988749013e 0x13b429140258046 0x21fc44d88711026)) (q (w 0x94080811f040e 0x32c04f87eb0e82 0x67442b8023014e 0x352424e4025813e) (w 0x32e4f38177014f 0x23c2012c02510ad 0x5bc05b80db1a92 0x23c0b28875061a)))))))) (q (q (q (q (q (q (w 0x9c2077c3f9039a 0x11c40440f78c1e 0x99c0cc410b90ca 0x1d1c59386b90312) (w 0x42c210885d049a 0x38461582af0d96 0x47c098812d0016 0x38607780f70202)) (q (w 0x1af42ae86490dd5 0xed42a1876508a6 0x21d42a688850d52 0xc3207bc88306e2) (w 0x219c07b81d7096e 0x27c07780e11116 0x19aa012c0250046 0x233c51687fb1476))) (q (q (w 0x79462784bb0d52 0x3c075800b166a 0xeac05b80fd0a9a 0x4d40b7801d0732) (w 0xc5c508409f8046 0x7426e84e5013e 0x27e011813502de 0x386011813503ad)) (q (w 0x33fa075c67f0049 0x72427d84e11946 0x27c0708023026a 0x5c433f805881df) (w 0x103427080e7099a 0x3bc09a84e30a02 0x27c0708023004a 0x233c48f8d4c81df)))) (q (q (q (w 0x140422480b71336 0x3bc002896319fe 0x8c09a809f01c2 0x841a8409f90ae) (w 0x10f40b781d718b6 0x3be255887c81c3 0x122a07bc16f0045 0x2dc05c80d509c2)) (q (w 0x1fac39a80ef01ee 0x2e6011809f01c2 0x13844e4817100b1 0x28c25d405981aa) (w 0x19fc02c80e7050e 0x9405c84e302de 0x8c04f81d70a9a 0x12740b9878a80b3))) (q (q (w 0x2a4c119869d1892 0x1d244b186850cfe 0x94070853100b2 0x11ea02cc09f0046) (w 0x104c20b867f13ce 0xeb420840a387d2 0x16c20b887710f2 0x272436c81e508f6)) (q (w 0x1b6411f80eb13ce 0x27c01280a30a9a 0x4c4096811f0202 0x1272051c02300b2) (w 0x19fc4f3847b025e 0x47c04f80250d0a 0x215c051802300b2 0x27e506850080b3))))) (q (q (q (q (w 0xe8427e40a38406 0x11bc05184cd00a2 0x5bc2568a0c8147 0xd4205cc02300b2) (w 0x10c11580eb839a 0x10e09881010a9e 0xcb40c98229049d 0x143c03a82fd0086)) (q (w 0xa8405c8131025a 0x8c01280590146 0x1a0c0f7885a8047 0x3f401181e50d12) (w 0x1b4c17b813a804b 0x9425e827b04ea 0x83a012c0fd0046 0x9bc19986830d12))) (q (q (w 0x8142708cff0152 0x10e011802505f2 0xd455e86d309e5 0x72425e83ef04f6) (w 0x942a780230086 0x10a450981fa806b 0x83c199826f04ea 0x1a9c3cb885b0246)) (q (w 0x112434180438d12 0x122c0f2820519fe 0xbe40128035000e 0x30741b340258046) (w 0x117426e40358872 0x37fc01a40598a06 0x3f4092854d03aa 0xd60118059001e)))) (q (q (q (w 0x1534092820303a9 0xeca03ac02503ae 0x16413780a392de 0x8c0eb86830a9a) (w 0xf9c42040a9804a 0x2dd205cce830b6e 0x137c27282b30c92 0xeac1eb838f0dea)) (q (w 0x2e42d185e90bce 0x28b442e885b0ebe 0x1aa43c287b70e6a 0x95426185310fd6) (w 0x86c0c985330d12 0x79467f84490152 0x1d4002868303f2 0x8c012803503ae))) (q (q (w 0x1a242574025824a 0x2a62a7868300eb 0x216a05cc6830045 0x7ac41140ef8aaa) (w 0xccc10740f79042 0x2a4088c26f0217 0x8c05480b9021a 0x8a086c0230d12)) (q (w 0xca448141178d12 0x4be10d833e8247 0x94102820306a1 0x168c2db88628277) (w 0x1a6439589a90992 0x2d944cd803b0132 0x1cd435080d10e12 0x21743548a2d0fd6)))))) (q (q (q (q (q (w 0xda4418881910b6 0x43409d800d123a 0x81401280b903ca 0x11940818852801b) (w 0x65435c410381a2 0x48c42041038206 0x79442e8103106a 0x40e101820507a6)) (q (w 0x40a091c2930145 0x1fac3508483021a 0x40e012800d0172 0x206c40e8c370cf5) (w 0x218a086c8231052 0x217443088591d22 0x95442d85310f0a 0x2e4006810d0206))) (q (q (w 0x1a2410281e5004a 0x2092006c1250046 0x2a4011402581ee 0x36076800c8153) (w 0x3de46c87250c5d 0x64a051c0a30489 0x40e0fc84e103ba 0x3209dc6870045)) (q (w 0x1372006c0230d0e 0x4d40b7853d003a 0x7942248042803b 0x1a0c00e81c919fe) (w 0x8c09a80a909f6 0xb6413f401d801a 0xfc62d817906d2 0x28b405687eb0e6a)))) (q (q (q (w 0x1a2434184fb0d52 0x34011801d007e 0x1ec595899a803b 0x153434186190892) (w 0x4d401a81d700b2 0xd600e800d0046 0x1b6201fc3e91499 0x4b401f854d016a)) (q (w 0x34011843d01c2 0x20f200ec035003a 0x2cac3fe403582c6 0xd401fc7f110c2) (w 0x1cd43d381791496 0x3401187eb0a62 0x8c3438117003a 0x30c1d88912801b))) (q (q (w 0x217c431401d80b6 0x216c4298855100e 0x6a418382e0806b 0x9dc10f805f0326) (w 0x8c403a8205048a 0x193427e8393048a 0x3f4047854f045e 0x3401180f907f2)) (q (w 0x4e40054043840a 0x8c07c8059826e 0x9b202fc1d7001a 0x110c114834914b6) (w 0x17c037854f065a 0x4040218205001a 0x1a0c107404383ae 0x8c1c8805f8666))))) (q (q (q (w 0x341fc808f039a 0x45c01186870086 0x2c6424282ea80df 0x3427084fd081a) (w 0x10c1018cff03f2 0x11f41c4407580de 0x80c05c8075000e 0x10c037854d001a)) (q (w 0xfb402f825080eb 0x34021802300ea 0x1aa451680ee80bf 0x79402f804300de) (w 0x111c31f812280eb 0x15340068075050a 0x2a03ac0b90086 0x3fc1f6407b9856))) (q (q (w 0x1bc02f80750172 0x8c343800d0086 0xbaa02fc0230d12 0x1384615862f016e) (w 0x17c11f8101026e 0x340f280b9004a 0x3ac00640258086 0x9407782030086)) (q (w 0x10c0f286a9145a 0xe2450a800a804b 0x153400680b9004a 0x1a2402f82030086) (w 0x47455f40258046 0x73412782550016 0x6f801a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139100167577754),(1,1992482575180009390086),(6,15436529710),(7,14698537099),(8,51513710409124042249651836107134205999),(9,616563963110808357464184070258),(11,70730425570698803507068954),(13,74961665943825021701726230),(14,856730678145897723134166556698),(15,70730203876459017486999600),(17,15436873774),(18,1117019162901987374),(19,34760380886610822390079510),(20,100615649935474),(21,13577920662906461806640),(23,15100682268),(24,8855085730906832756774),(25,1040426082593824814),(26,9298212975323011842074),(27,76171182054774999270301750),(28,13872960416274352840807),(30,1040398040282095641),(31,12618689965582584053815),(32,32040334496790677406572567),(33,129208052596782),(34,7261716728910966849441487366545498),(35,517967289568698394),(36,8670983125174760587310),(37,1058466873409659014),(38,130870426294833415283007510),(40,136901480046743),(41,1085494517681938478),(42,1135039063265132683),(43,138555109933085),(44,14698111110),(45,63228093358106),(47,126454441656366),(48,1117019166458962054),(49,824258247879999602),(50,15100780560),(52,15503646766),(53,29319698112943136233086993),(55,7464540824947335876119187072106542),(56,284757040223115857019531288586),(60,106394622796628697675858017),(61,824250550828744750),(62,911196412764967734312945967151),(63,4464630036425815482399),(64,8671010155020405497970),(65,72846414640353093813936174),(66,8265123192968470323222),(67,12214067214),(68,554660008236435892330417979527),(70,106394770266972655318868065),(71,12281856078),(72,1080993118688264238),(73,916146359717950851494646571027),(74,139104865747150),(78,1058472913676345383),(79,120408805466250),(80,1139539913039536262),(81,76171477238712273909137522),(82,1035928528602734689),(83,1117015863091535964),(87,113804889907271),(88,307045703955184264552217583654),(89,12618554814707104899094),(92,16980426798),(93,851248505401106459),(94,1585405623944347804),(97,1558308699096301594),(98,1116976278525108247),(101,623996741465770982720280862817),(105,8043600134496430841882),(113,41210814522698260247578046796317597738),(114,69520835506133846121111594),(116,111230030490288337657274415),(117,8634112174271025832074),(118,12215107739),(119,109416420787298211269074986),(120,41875550215048038563308134632469749807),(121,76171477279255114640408622),(122,871582331471207808439407091800),(123,8301962674758698131482),(125,623996741465770995364395901016),(129,810741950969946158),(130,1135039063197122620),(131,614090803668837671670008143914),(133,9298276037814302253171),(134,623994323983066660774779109406),(135,10671562768),(136,76171477301774763320098931),(137,69823546688981661314162769),(140,34457706651298199509360650),(141,623994323614131779301460934702),(143,10671595675),(144,9335169514414970069149),(146,11409768494),(147,10537361547),(148,109417084888105854285258826),(149,14698127515),(150,10671579283),(151,139100368879730),(152,10671579275),(153,1058466319626756211),(154,14698143899),(155,14698111123),(156,14698111115),(157,16711991342),(158,11142482000992471924750),(159,2080555022),(161,66196436765371994835509262),(163,109417084915129658790273098),(164,8634112168221362970671),(165,940943845723931660218104897634),(166,4612199485416267251791),(167,100616723734642),(168,1135043460572610649),(169,12766083761536674521114),(171,579422134675010628176915095598),(174,98966717947950),(175,224306882355276),(176,7505115550092952816780514607906870),(179,157232243359758),(180,59485265268544525803150469104295788561),(181,307043890308155370335036063782),(182,238056482521114),(190,70730241049186287003713650),(194,1117019166459158711),(197,222104838832168),(205,13208413748962376736809),(209,4464621029224144429063),(210,72846304000435343800205447),(211,2150160748464657939917601346150427),(213,12987489698379782168655),(214,127004935774254),(215,824256599485046919),(219,127005875298350),(220,127004801294382),(222,1080943080708104206),(223,9150666050926625734753),(224,10268844128),(226,7464798281412636652810498506235983),(229,281379258510763385941133587263205122780148179197894710),(230,13893034119),(231,106394622792141045530255462),(233,127006882013353),(237,101716906524718),(238,92918464438318),(240,3357676757270204243997),(243,100616723554350),(246,12148170899),(249,12987566294214372171873),(251,1342130966025822218),(252,11611234350),(255,11611234443),(256,15772000427),(257,11476754478),(258,15771983918),(260,15771984011),(261,1058472921126355058),(262,1053936882281431087),(263,9298276037814301646908),(264,9298240006267967193133),(268,508960089508667406),(269,12148170866),(272,12685058205),(273,1053968764427460658),(274,11946770493),(275,98415552807026),(277,1053962173397491738),(282,74961924031618763497300014),(287,12013887643),(288,1360113478899417126),(289,1360113478899417102),(291,1360112928808026126),(292,97318256042030),(296,12617859226),(301,103366039781530),(303,37783101309056312618115089),(306,97318121644078),(308,454634856566628979584445494274118706675726),(309,66528171450393),(311,12617924762),(317,11946770586),(318,1058472919313989746),(319,103372308143979643743551510),(321,2332742040212813377453618920415254),(322,12282388594),(323,12013690994),(324,12282388627),(325,37783396492998536334155867),(326,15975425360015923732505),(329,12685041835),(330,16980091053),(332,12684992669),(333,10671579270),(334,101167351931027),(335,12416622746),(337,819754100241612915),(338,12655011426748204441625),(343,100616455241842),(344,1135039062526869710),(346,8486331036854419079215),(347,1022413883913068590),(348,12765709912188456771610),(349,37783396497502135961526363),(350,132506654679086),(352,9150666051477992169518),(356,4746653367380488420071199941738538),(358,396361849265897486),(359,1396146674501828646),(360,93468824330354),(362,1396146674501730326),(363,1396146124410372118),(364,12215058455),(365,986341650613919766),(371,45084674809887),(372,1040430481513177223),(376,1896135297608646678),(377,9298240006267967193242),(378,136904365744242),(386,16644833360),(388,139103993348269),(389,120406926246022),(391,932311649829183519),(392,10671562899),(394,4464625524577501896726),(397,1040455772562309254),(399,139102919147677),(400,100616455241875),(402,824252201572737178),(403,4612203994514123972650),(405,134155586691186),(407,101167352037490),(408,134154512949362),(410,1585399025263312984),(411,1040432681274671254),(412,103366442541170),(415,139100369076378),(417,1058449278807416946),(418,139103388999794),(419,1135031363327942770),(421,103916131229846),(423,12147990675),(425,123704789164055),(426,463901001343385614),(427,1058466321237434482),(428,756691059396722734),(429,729113),(430,124259511984242),(431,15100747792),(432,120960977100914),(434,43433863667738),(437,579421831557904821953730363423),(438,16980091048),(444,9150643533480996839538),(450,10537361542),(451,1035928529676689455),(459,3691241498),(460,120410416431258),(461,121510599196879),(462,563012083009683516),(463,436897547735842838),(464,10671538315),(465,9298140883638408863804),(466,846777345595490438),(467,1558308699163549722),(468,846769099258085422),(473,134155586650226),(474,124259445170290),(475,1135006074090520730),(478,986388935117717638),(479,1053940179675463727),(481,343),(483,8633769856713981050927),(486,9298240006267967594703),(493,4169428074854378496017),(494,129207784521867),(498,13893214406),(502,100616723710066),(503,846776797584769139),(505,129204562944139),(506,136354609651826),(507,131951059410991),(509,129204562903086),(514,1117015867587485727),(515,120960977617055),(516,563012082338078737),(519,563016481593114715),(534,3691241486),(536,1058466322848080019),(537,6937153599133337569513121891631159),(538,132505379938511),(539,8670798477591716356242),(540,123709286916303),(549,131953543487632),(550,12684992558),(555,1053962723153567791),(556,1139539913844285554),(558,120410819158130),(560,8670789457197181001843),(563,129205234032779),(564,100615985537171),(568,11141210158),(569,136901547188390),(572,1139510772894089331),(573,6510313552),(574,70730241049186286936604787),(575,1103511116020621519),(576,1085494518957006894),(577,432),(578,101716369662106),(579,103364764582035),(580,846777345394131058),(581,819748601005752435),(583,132506923581613),(585,127008760848519),(586,1058466321237368946),(587,8523409193480704614602),(588,188022394601494),(590,6510313560),(593,9298276019117369720929),(598,87421308985390),(601,8486326530504804843567),(603,100615985356846),(606,12148097178),(607,113652235457531251960594505),(608,8523413684433464639535),(610,9150666051479267237934),(611,1139539910623338610),(613,1558296054712647754),(614,120408470012063),(617,57181517660198),(618,1139497026381037614),(619,1540350927046377494),(621,101167351783538),(624,94018043166766),(625,846761401334513710),(627,9150643533480057020530),(628,871585959134056324671609110625),(631,74962256293718160435232903),(632,2072696),(638,100617327558790),(644,9298240006268302483570),(652,1396146674501730335),(653,106394770402106484743864417),(656,34155733486838173420216342),(658,1053968764359983142),(660,1842129479837917198),(664,413),(666,871585959134110393705593700449),(667,8486331036855090610223),(669,1540297598517370905),(674,1085494518957285422),(677,129208120270962),(679,15436898419),(680,15705333875),(684,62476251402708054973642869016728633416),(702,15099723800),(741,132505043869767),(742,1121523315976249390),(744,9335110971468507898056),(747,9298240006267967348906),(753,124808731189362),(764,30790016974870),(766,1058472920119394418),(775,100615985512583),(777,8523220008206661992494),(779,1017933926604423282),(780,9298276030116244635762),(781,11437526317883374034969),(791,2080587798),(794,6288294709540321106910483858055195),(795,63779392602162),(796,1058473471284658290),(799,124259109585010),(807,819742553691791499),(813,1135043461646639261),(814,563016481593032760),(815,68725987041368),(816,1085494515199189038),(820,127005002620974),(827,4169428061659701960721),(843,222652312666118),(844,224851335921670),(846,1080987069696835665),(847,3481969),(848,3514655),(851,420),(852,424),(855,1585335794821455960),(860,11812519982),(863,3383583),(868,3547423),(871,1040451924674601105),(873,950359589014364275),(875,127005405274158),(881,34155733468823774910734358),(884,517972787932479526),(885,63779392733266),(886,136355549806798),(888,3449143),(889,3547447),(890,9298276032309361516649),(891,13577366650333239771184),(894,563016481593065532),(898,9150666051479267491886),(899,35364179619045444489150503),(900,157233854013466),(902,1974396),(904,48383209693215),(905,30830486416546749686562822),(907,69823509664851186986246167),(909,11437499269896189689875),(910,1585329197751697425),(913,3514703),(915,1040455772629164078),(918,4612194984014454849553),(920,113259362132060),(922,3514711),(927,563012082338488349),(928,3514715),(930,62128917250127),(931,132502292406318),(939,131955220553809),(945,3449191),(946,3481959),(947,9150593986730954375246),(953,3416427),(956,563012083009585200),(968,26391433527334),(971,3449203),(972,138548934877277),(977,1823983689688825871),(978,79170139054102),(980,193522167455836),(983,8671014676764458287218),(996,563013732679901276),(997,68725987016733),(1002,9298276025714439249980),(1007,8486322008206566809616),(1013,428),(1060,544997684231667760),(1097,129207314800794),(1107,128658296430691),(1108,1288072926217814033),(1109,50029859618835),(1111,58830448975883),(1112,11142342353119804121105),(1116,129206509478033),(1117,100615985512586),(1118,50029859676174),(1119,9298276019117571121249),(1121,1139534962686836850),(1124,134150553231474),(1125,936862529195171882),(1127,986372987299758102),(1130,43433863667734),(1133,3394610782210705539094),(1136,53332220174353),(1138,50032745373715),(1145,101717107900569),(1151,1288072927291629590),(1154,416),(1159,8855446074959027961910),(1160,11142297321521979711530),(1166,1053962173465280683),(1170,1121523314097201198),(1173,123708951281809),(1178,103371201177208933120147526),(1179,824242854582960266),(1181,68727597703259),(1183,121504357154906),(1187,12214067223),(1188,37783396492990289057349692),(1191,3514721),(1192,9298240005718076661856),(1193,10402127894),(1199,8855473083357954695207),(1201,87421510426759),(1202,3481903),(1207,1135043461982617789),(1211,436899194788372505),(1216,3547439),(1219,1117015865104736310),(1220,15089648338520537948170),(1223,1121496924475826326),(1228,1040455772629557383),(1229,5503500310),(1240,193520556802128),(1242,2892111),(1247,9150404784419448447030),(1248,13872496542763753201720),(1252,1017933374499733618),(1259,13208413754460270542886),(1267,1135030266030686301),(1268,129206173802669),(1276,819700216856043534),(1280,1918659564040838266886),(1281,32340684347767820887670790),(1286,100615985488010),(1297,119857237205085),(1298,7464550728467797728603775821422622),(1302,3481963),(1315,123159127982193),(1317,136351656902713),(1320,113260301246486),(1322,13577366650333239574576),(1332,15033139280),(1333,12618581872588349693977),(1352,1058473471284396146),(1357,8670983144970466771151),(1358,287),(1376,986399379404505203),(1378,1139539913509396685),(1387,1585333595798102089),(1389,8892339543313627709486),(1391,9298140911124588765262),(1396,100616656593031),(1403,1058459725509836934),(1406,113813010128967),(1407,1288079524898267165),(1408,132506252337354),(1410,1117015867520663641),(1411,108203325485551235583762470),(1417,108207494967663784778072111),(1420,116010826260627),(1426,1044962122311344334),(1429,15436726343),(1434,98416425255046),(1438,193522167455824),(1449,8634112154473641828406),(1455,138553095626840),(1457,9298240006267967471818),(1458,157233854013454),(1463,12765709898993713274909),(1467,623994323983093688972834766890),(1474,833266547921584281),(1475,222108463186019),(1476,1085496717980950733),(1482,127008761258150),(1484,886401642377635721902182293551),(1487,6510280784),(1490,8120967248),(1491,1058472920723611783),(1502,1540294299177181203),(1503,1085496717980852429),(1504,1121523315976560841),(1509,1974481),(1516,986403230916870298),(1524,68725987041360),(1528,129206576603275),(1534,2434178864865948489930935166894132),(1539,68725986951197),(1541,13892198471),(1543,990912328840200339),(1551,1540294300586934294),(1554,896344759624742151614636867626),(1570,1824007878944710662),(1572,8855419053355559501905),(1589,1040448076048335047),(1608,1085496716839960746),(1615,76171182131347190535766170),(1617,120410684514451),(1619,1657439569421631536),(1635,13577312602188029493265),(1639,1085496717980573866),(1640,12322888965331215573009),(1643,100615985512595),(1644,113260301246479),(1663,8634062630277010899082),(1673,134154512908402),(1695,129207314809039),(1700,136354475475033),(1707,9298167934925336166493),(1709,1040455772226789511),(1713,9298086833846011830353),(1718,13356577678601401155626),(1724,856730677555827116400691798094),(1738,8486430115495793778730),(1750,100066162573335),(1768,1837537373954220104),(1782,12987070839973862924305),(1783,1058466873409659027),(1793,299598718729367594470465421318),(1795,14020088509750865256508),(1826,113259361722383),(1830,9298140877039728304144),(1835,981871590655615111),(1847,108203104088588605979025455),(1848,111829881506892948152139803),(1862,14905478146905801613352),(1876,28110587807869520008265734),(1889,10671497244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x10c05c8225041d 0x1bc02f4075804a 0xa242988785004a 0x35e2037c00d00ea) (w 0x4e40938045003a 0x9408081e709fa 0x1aa43b287eb0e82 0x2e403a806f00be)) (q (w 0x28a00ec00d0086 0x2e400e82850c7e 0x94021854d001a 0x1f5a00ec0230d12) (w 0x4ec00e40258e5a 0x3410188ba803b 0x11c2021c27b003a 0x10c27e83a105be))) (q (q (w 0x10e00e800d0c1e 0x11609681310091 0x8ac098813501d5 0x11609a8101008a) (w 0x11414281af0015 0x10c098812d00f6 0x3600e800d0046 0x1f5c42b842f0609)) (q (w 0x760d686b904ca 0x740c9833f041d 0xccc1fd800d03f2 0xb9a00ec85d04de) (w 0x24d4582898708a6 0x442011c7eb0e6a 0x2152021c68307f6 0x72022c83115fe)))) (q (q (q (w 0x1a84022401d8086 0x201c1b088190fd6 0x9bc34580010ce6 0x10e6b6885a8003) (w 0x794024c6a9145a 0x21741fa83fb0a82 0xb0427080010d06 0x1c12000c00d003a)) (q (w 0x1bb202fc193035a 0x150402440018002 0x10a024c85d098a 0x12427083f50a82) (w 0x7943548a2d10ba 0x4006868307f6 0x1382000c27b003a 0x8142a8800d098a))) (q (q (w 0x740f6805e803b 0x8142a881f9001a 0x1e94612401d8002 0x1aa40438a2d02b6) (w 0x1bb4341810d01ee 0x40c2a085e319fe 0x86c14382c1098a 0x814101801d044e)) (q (w 0x6000800d03ca 0x49200ec10910a9 0x42c12840018002 0x214c01288628093) (w 0x2522012c85b10ba 0x218c42b87990952 0x64c1a7886100bf 0x7e410285510a8a))))) (q (q (q (q (w 0x13fc4a4406f8666 0x21044018987106e 0x1a240374075907e 0xcfc39384e104de) (w 0x154400685450326 0x1be0fc8001040a 0x81435c85691239 0x13840f6806e80f7)) (q (w 0x342a281930e4e 0x8142a881f90002 0x28e102815680df 0x301c09f83ff1335) (w 0x222c452887101a2 0x1d4403805f104e 0x15140c982210666 0x1a240fc82050aa2))) (q (q (w 0x3467f86810892 0x81403782030002 0x21041b5883280bf 0x17c11087d480df) (w 0x15140c9826f0666 0x410285510d02 0xd202fc1f9001a 0x1d640c8807003a)) (q (w 0x64c0f6848109c1 0x3400085510a8a 0x494102805f03f2 0x2a61ac818680bf) (w 0x8140418689057a 0x4006805f03f2 0x1d1c34480a88107 0x5f427082bd0372)))) (q (q (q (w 0x20c1018001001a 0x64a054c05f040a 0x1d411080ad857a 0x34340826f0152) (w 0x20c0fc82050002 0xa4c15e83a880eb 0x402f8075001a 0x64c14c8ada80bf)) (q (w 0x17c3308251097a 0x600680010d12 0x1c5c4018047106d 0x2023c62f01a2) (w 0xae442a400181da 0x19a4005405f90c6 0x21544f383a680eb 0x20c0b687428107))) (q (q (w 0x2a634186ec8107 0x600680690001 0xd9c22f8d5714d1 0x1ec20983e5082e) (w 0xd3c343833f0ada 0x7e42e6819303da 0x154400680011782 0xe6c60740b5840a)) (q (w 0x102c1dd865706ce 0x3435c83990ad2 0x7b413782c5053e 0x7e42e6819309c2) (w 0x2e600680011782 0x38624f83c31269 0x2e4070807b0cad 0xb1414f80b506d2)))))) (q (q (q (q (q (w 0x64c27081ed04de 0x410285510b9a 0x20da03dc1f9001a 0x14a45b2890f02be) (w 0x2e60af8950816b 0x2e442983ff0bc9 0x18bc00a803b0d32 0x2d44a3899b0932)) (q (w 0x1e143f587350d42 0x289440f40158a62 0x162c1b383d5002a 0x1e14000800d0aea) (w 0x2c9432b40158a62 0x2174224845f002a 0xcfc045820319fe 0xd3c403829f0d0e))) (q (q (w 0x13840f6826f058a 0x42a885cd0326 0x81403d81f9001a 0x11ec0848c48802b) (w 0x279c086811b008e 0xd3c403807b002a 0x7b419f81e50d0e 0x15442e6819309c2)) (q (w 0x7e40068001040a 0x28b42ff8042802b 0x2dc35481051336 0x2174367845f0156) (w 0xb0c199833f03ca 0x17340c981ed04de 0x3400082050aa2 0x74023407b83f2)))) (q (q (q (w 0x112c40c880700f6 0x13840f68687069e 0xda40fc85cd0326 0x400a82490ae6) (w 0xc6c00682050aa2 0x8142a880150492 0x1bdc43d4015801a 0x266c22988791102)) (q (w 0x4343c2806f01a2 0x9542ba83690a62 0x1b5c2b785730146 0x19fc00381b90e4e) (w 0x15440f2800d0002 0x560768015040a 0xa64128401d824a 0x19fc3438082808f))) (q (q (w 0x1641c281010002 0x3400a8669003a 0x2ec7038856802b 0x195c23686230232) (w 0xec24f899b03b6 0x1edc38880d10e12 0x14c441880870d42 0x206419986870fd6)) (q (w 0xda42c681ad003b 0x3400a8001124a 0x19fc271834d0282 0x40fc8193002a) (w 0x178c00e826e8077 0x2b7c4548e4c803b 0xdc23d86a101a2 0x1a7440c8b770fd6))))) (q (q (q (q (w 0x740a083b6806f 0x77401b8cff0bc6 0x16341b4803b0702 0x64c2e68925035a) (w 0x19fc0f281f90406 0x5404880010d0e 0x760768125001a 0x1aa4516804310b9)) (q (w 0x12f40f28091006f 0xbd42a0800d0cfe 0x3b400a8001003a 0x3403480010d0a) (w 0x8d426a865a8003 0x56000800d03f2 0x5bc15b802103a5 0x23240b7401d898a))) (q (q (w 0x138c00a83b70cda 0x64c00e84e1044e 0x340fc8203046a 0x113412840158002) (w 0xcc23c868a803b 0x14f420383a28043 0xfbc1fd83330da6 0xcc023847910c2)) (q (w 0x3400080150042 0x5401984790092 0x2a010c00d0002 0x8401dc2d102ba) (w 0x400680150cd2 0x862a08036802b 0x12f416281e50766 0x244097821b0752)))) (q (q (q (w 0x540c78191046a 0x1d200ac001001a 0x4b4098800d03f2 0xb0405440478002) (w 0x4c4096800d0016 0xb0401a8001002a 0x11c11a80910016 0x4d408f8131025a)) (q (w 0x400680150202 0x7e4023801c802b 0x7600680010066 0x17342a081e5006d) (w 0x24400a867f0326 0xce0fc800d003a 0x794019802105e9 0x7404880150cfe))) (q (q (w 0x12f401d4015801a 0x400680150cd2 0x5403a4021803a 0x340108131025a) (w 0x7e405640158002 0xb42010c015001a 0x84334800b025a 0x74006800102ba)) (q (w 0x201c34480568043 0x840c783a90442 0x5400e86810d0a 0x1d1c25180168043) (w 0x1a244f381b900a6 0x5c098800a802f 0x40409a811f025a 0x1a0434280f30042))))))) (q (q (q (q (q (q (w 0x40068015003a 0x12dc256800a802b 0x6dc00e8613055e 0x60068001002a) (w 0x225c44e86f51cdd 0x224c6ca400d9082 0x5e0f280158002 0x336459589f91031)) (q (w 0x12a406882f0803b 0x1a9c42b88611062 0x275c1b4892b1032 0x21844188d95033e) (w 0x1aa43b281e510b2 0x5e42e8001002e 0xa54106800f1b29 0x38c164402183ca))) (q (q (w 0x1a0c13782750546 0x3ba010c1e50042 0x1dcc0108683020e 0x7940008017120a) (w 0x1f7c4588818802f 0x1aa43c8896512be 0x79400b800107ee 0x3444558a00802f)) (q (w 0x1b412c89c105de 0xd5448886250346 0x2184418886310aa 0x259429887a710b2) (w 0x5440c885d0d52 0x410081930386 0xc9c42c402183ca 0x1d9442d885d001a)))) (q (q (q (w 0x79400080210d52 0x1040b3400d802e 0x158460585e4802f 0x21844188577033e) (w 0x1d94298878510b2 0x16bc2da885d0d52 0x5c09f40219b2a 0x16bc2da802a802f)) (q (w 0x216441880170472 0x1fac35088190b32 0x153c01085310f0a 0x216a006c00d0002) (w 0x216443088311732 0x3442e86a90eca 0x60c01c400d8002 0x1f5c26987f10c02))) (q (q (w 0x67c2bb861b05ae 0x216443080d10cee 0x1bc429887a71032 0x32010c0010d4e) (w 0x18d4069400d8cfe 0x97412c818b04f2 0x1bc435489650f22 0x7da015c19f0d4e)) (q (w 0x1b7401581e50422 0x2d8c1d588e50f46 0x1b41e688b910aa 0x19dc00b87d719b2) (w 0x1a842cc854f10b2 0x2064418802b8fd6 0x15ec06882828067 0x216c589819f064e))))) (q (q (q (q (w 0x1aa43b2885910c6 0xcc40c8831006b 0x36000800d10ba 0x280c13c86290445) (w 0x5ac1418093019a 0x2c4c0cf857f0dd2 0x2164430883110b6 0x1e5c35487651032)) (q (w 0x1a0400640338d4e 0x1fac3508016806f 0x1f5c25481c0802f 0x34428c82f11496) (w 0x1a9c3788cd91126 0x166400b8067033e 0x206442c88610002 0xbbc16740399062))) (q (q (w 0x66c0c5403b84f2 0x7c40f485430d2e 0xd5400b8093019a 0x1e5c3548765027e) (w 0x1a9c378819f0076 0x1f5c2e585248077 0x67c01d806719b2 0x2064000885910c2)) (q (w 0x198c1f18ea88077 0x26c00182ab0dfa 0x68400c86e88083 0x4fc0b388af0082) (w 0x18243db87eb0d42 0x1d9425f86a70f2e 0x6629887a70d52 0x20dc1558dd10df9)))) (q (q (q (w 0x1b434480030d32 0x12fc04d801900e6 0x20fc4df883b0c12 0x205c0b0884116a6) (w 0x1d943cb803b1072 0x14c435486a70f4e 0xdc00680010072 0x2172001c00d0d0a)) (q (w 0x2172006c67f0042 0x860cb879104ba 0x4006802b10b9 0xca006c8311032) (w 0x2172015c6590cfe 0x20c440c802b006a 0x1e42006c001001a 0x2594121402b833e))) (q (q (w 0x1a1400640338d52 0x444728e02806b 0x224c3318855042a 0x1edc4308cd90c4a) (w 0x1bc435489650a62 0x5c03680730d4e 0x4015859910c6 0x16bc2d985b50756)) (q (w 0x46000802b03ca 0x2154344828b10ad 0x218c2ee8861002a 0x3401a80110472) (w 0x5c2a78003054e 0xe000859910b2 0x2062008c0c70e35 0x20c400686810006)))))) (q (q (q (q (q (w 0x34342803a8007 0xe5a001c8310006 0x20c440c80030202 0x96c0e1836c8007) (w 0xb5c13a81e50506 0x902006c4830de6 0xaa400680211d1a 0x4416b82d50f46)) (q (w 0x3624189810de6 0x14c43c28ca71195 0x17e417784f08023 0x1cc0368a0104f2) (w 0x56000819702b6 0x18dc23a838b0e0d 0x2645de85f90932 0x16ec2dc8015012e))) (q (q (w 0x3411d823d0022 0x40400087eb0e6a 0x361cb885d02b6 0x216a008c07710a5) (w 0x1a040008011001a 0x364188819085a 0x206200acba70141 0x440c8011085a)) (q (w 0x1cd40c180b28023 0x543eb87eb0ece 0x154c000842d00ce 0x3443080d107f2) (w 0x206433f80110006 0x5646a8000801b 0x26c2006c00d1061 0x128446d84cb034e)))) (q (q (q (w 0x60442b401789d6 0x21540228027100e 0x1fac35080670fae 0x224c1fc80218002) (w 0x154c1cb810102b6 0x9e0018011085a 0xa0c16a81d10bcd 0x16dc2d1823d0472)) (q (w 0x841cc885b0756 0x1e1424186f307f2 0x448287730a62 0xe5c080815b10ba) (w 0x218c2a9842d004e 0x36001800d0022 0x2c141c588ab0e25 0x2182010c0850046))) (q (q (w 0x8e42a88571276 0x1f5c22981e1005d 0x54460f402790aa 0x114c00b402b9102) (w 0x1a243428404802f 0x3441fc8020805f 0x9a010c07300da 0xbc0108b010756)) (q (w 0x1a142a9813f00ce 0xc00880d1001a 0xe41888190002 0x261c5d281cb0f51) (w 0x364df883f106e 0x11ca008c121063d 0x6f2010c3010362 0x214c66c88d506a6))))) (q (q (q (q (w 0x86442b40278002 0xbe42e885319b2 0x9a2013c0270002 0x2cac1b2807f0192) (w 0x214c66c886114a2 0xd63f5872310b2 0x1baa013c0271031 0x1a1401340198032)) (q (w 0x12a42ac87a8806f 0x14c44a787a715ae 0x218443186250fd6 0x1a042ee855310ae) (w 0x9c3448027006e 0x166401a403990a6 0x216c4538018806b 0x21843868625006a))) (q (q (w 0xc1638cd910b2 0xdc01c8001004e 0x27a412840199032 0x11cc19b8af7086e) (w 0x3043f88303053a 0x4fc0b380b70202 0x9e3f586a1039a 0xd6007830b1125)) (q (w 0xd401bc07110a9 0xfe42a9802700da 0x1a1c42b8001039a 0xe1c05b8016804f) (w 0x2d7c0058be9071e 0x153c1e6805510aa 0xfe40008857004e 0x1d0434386850b32)))) (q (q (q (w 0x19fc43187eb129e 0x5e0018019039a 0xc9442a88bd100d 0xcdc00581ff001e) (w 0x3043f88303053a 0x4fc0b380b70202 0x843f586a1039a 0x13f409b83be8043)) (q (w 0x9e000800f0016 0x1b43438857006e 0xfe400085530042 0x39c442a4021839a) (w 0x404259814b04ea 0x1a8409f8167016e 0x1e5c29887b70fd6 0xd648287730d4e))) (q (q (w 0x8e42928afd14a9 0xeac1938035047a 0x840a38859114e 0x1e140e6800110ba) (w 0x218c48287730a62 0x6400b868510b6 0x1a2a00bc67f0006 0xf14050804b092e)) (q (w 0x1fac4a781ce8043 0x103c6228b86806f 0xe6430886310aa 0x33c01080370d06) (w 0x4fc3508167039a 0x16642a980170fd6 0x54a01bc0190006 0x1f5c34184410072)))))))) (q (q (q (q (q (q (q (w 0x1d042cc81cf10aa 0x73401087eb129e 0x401b807300ce 0x640018553002e) (w 0x3c27e83be8043 0x22f42be40378002 0xfe442a87670182 0x59c0808037027e)) (q (w 0x30a01cc7eb0d42 0xda41d5899b02b6 0x114c220892b0822 0xfe442a87670fae) (w 0x19c01387eb0e82 0x842a889990072 0xc00c80010aa6 0x196449f4021802e))) (q (q (w 0xe626183cd0096 0xd7a01dc3c907b9 0x5fc40388bd00ce 0x215c229853b0fe2) (w 0x1cd4000886110aa 0x153c0df80390fd6 0x8f401a4039839a 0x1a0c43181290086)) (q (w 0x21744538857160e 0x1d8c430885b10b2 0x6fc48287730d4e 0x5c01080390002) (w 0x640e680030032 0x7cc42a40218006 0x218443188570516 0x1fac4a785990bba)))) (q (q (q (w 0x21fc35788a4806b 0x1a0401a40399116 0x14ec2be40358d12 0x1d9c42a845316de) (w 0xfe44308863004e 0x15444cc86810aa6 0x1fac3a08735006a 0x6401080170006)) (q (w 0x9c3448184804f 0x5c00c80030042 0xc8424282e48007 0x80400581370862) (w 0x5e00784fd077a 0x206200cc02310c5 0xc0c23940038006 0x214c0d588568043))) (q (q (w 0x79472280328047 0x5ba013c3f70916 0x12ac1cf4033966a 0x2cac3f882d90eae) (w 0x794072403590ae 0x8c42e40418916 0x218c39f88568047 0x2174761804390a6)) (q (w 0x832023c67f0006 0xefc24582a30322 0x2172025c0070093 0xc0058311148e) (w 0x15656082b080a7 0x122c0b784930b56 0xc2308053000e 0xcc1df40538cfe))))) (q (q (q (q (w 0x9a02bc0030002 0x11c00080570012 0x1c013405380a6 0x9e000804700a6) (w 0x9c00181770069 0x9ec0048032806b 0xc07281e50916 0x401a83f7004e)) (q (w 0x1c1fb80408013 0x401380350012 0x9e09a82b08013 0x2633f80030012) (w 0x14413d804f00a9 0x2433f800b02de 0x10c40340338006 0xca01ac85d08d2))) (q (q (w 0x19fc00180350c1e 0xc33f80270012 0x1fc41ad87ca8013 0x9e0b98177100e) (w 0x216c2728def10a9 0x1f5c074871d1bda 0x14c43c287eb129e 0x193c1fb801e8067)) (q (w 0x215c0058461001e 0x433f885d10c6 0x52200fc0090006 0x9c019403583fe) (w 0x19fc42e886310ae 0xc00f80090002 0x12ac4678a6a803f 0x1fac39a82d90fe2)))) (q (q (q (w 0x5bc06c883110ae 0x16a00fc003003e 0x40442b88551446 0x7c013c135023e) (w 0x5c01b401f8006 0x218c0468856802f 0x5c3f5894f10ba 0x24001867f039a)) (q (w 0x7c0e6829b003e 0xcd2004c0030012 0x9ac4a787f102ee 0x12a441880030fd6) (w 0x7e42b800910c2 0x8e3f5894f0045 0x1bb43a280170ecd 0x215c43085530952))) (q (q (w 0x7c004885d00c2 0x2600f80030c1e 0x2409a811f0045 0x4b400581cd0006) (w 0xc00f80090262 0x2a00bc6850013 0x1e200fc00308c2 0x193c0b780e702e2)) (q (w 0x253c00480030016 0x8e42b80170fd6 0x5c6a482d9119d 0xce00180230622) (w 0x3524019868101f5 0x8c18880170012 0x112420340338006 0x127439a84e50866)))))) (q (q (q (q (q (w 0x1a0407d88310fd6 0x20dc13587f68083 0x8c18880331116 0x22011c003002e) (w 0x2dc00d40338d02 0x1aa00dc16f02ee 0x54443987e71ac6 0x233c32e80c48087)) (q (w 0x340b88a4b1a92 0x14c44a787a70a36 0xeac00d80430fd6 0x102006c0071582) (w 0x342a988bf1a92 0x177400180010066 0x3600b80090046 0x13a200dcd4901f5))) (q (q (w 0x253c019801b02ee 0xc00b800d0fd6 0x1a041db400d90ae 0xe9406f84690696) (w 0x4cc307800b09fa 0x6e00680090006 0x14d2011c1730195 0x253c011804189d2)) (q (w 0xc34286810fd6 0x6e42b801b0012 0x1446a488cf10ad 0x5bc26680b701b6) (w 0x115c23e8ac1009e 0x6c00680030002 0x253c0208856801b 0x29c42b401b8fd6)))) (q (q (q (w 0x6c0b9817713ce 0x343408003002e 0xa2c431400d8012 0x1a1442b886110aa) (w 0x3444985990bba 0xefa00dc0330012 0x8e000800f166a 0x8c00b83f90ecd)) (q (w 0x122a020c00d0036 0x1042a98049006a 0xd6006801b0002 0x3524525865d0071) (w 0x5c015803501aa 0x3400180b70046 0x6c3f5894f0e6a 0x5e001816f0066))) (q (q (w 0x6c00b80050095 0xf2464840058002 0x37c005820917e2 0x24001816f0006) (w 0x1fac39a84d6802f 0x2dc06d86851a92 0x5c01b80090006 0xc0b78005001a)) (q (w 0x9c00180050c1e 0x14f420340058006 0xc002801f1946 0x2600181331176) (w 0x1f52006c6830009 0xccc00680050d0e 0x24001801f090e 0x5bc02887d4802f))))) (q (q (q (q (w 0x2c1f984670666 0x5c66b8003001a 0x2182004c0030012 0x5d4004401784d6) (w 0x12004c0050006 0xfdc012401b8d0e 0x24006868902f6 0x7e0008003000a)) (q (w 0x6c41880170fe1 0x266c05784ca802f 0x13d43bc80b70e82 0x21740b787eb08a6) (w 0x218c42d8855100e 0x10fc209402387ee 0x5d413f802306d2 0x1cd401b816f016e))) (q (q (w 0x5c00d800d0fd6 0xc002801f02f6 0x5a004c0010012 0x5e400180090c1e) (w 0x2172002c0050006 0x214c42c87d707b6 0x17c40340099062 0x47c08087eb0e82)) (q (w 0x340018005026a 0x2c24984ee8007 0x1a042a5845907ea 0x40401440058006) (w 0x447f8167016e 0x403b8003011e 0x2a74006c003011e 0x64c2c487ae802f)))) (q (q (q (w 0x123c30c84e706c6 0x134241401b8a96 0xfa011c0bf003f 0x9e3f88859054a) (w 0xb142eb8ccf0325 0xcbc19c84370362 0x17f419583471632 0xae00182850a96)) (q (w 0x53a019c0171031 0x6541a6824703ca 0xcbc19c818f031a 0xd60008003056a) (w 0x20c440c80bf0029 0x5601987f110a6 0x1fc442b84ab173d 0xdc3428756806f))) (q (q (w 0xf4013403790ae 0x215c255803710c2 0x1a1c41887f10002 0xb642588314804f) (w 0x292c41887f10006 0x2f2013c02710c2 0x253c3eb8173012a 0x218425c87eb11c2)) (q (w 0x214c00a8857006e 0x65401840378fe2 0x15dc50682af02f6 0x217404f820b10b2) (w 0x214c000868907e6 0x1a1c4308003050a 0xfe34180368073 0x214c01f807d10c5))))))) (q (q (q (q (q (q (w 0xe4298878510b6 0x40138015006e 0x64a00ac0370d12 0x80400583671ab6) (w 0xbd41ae86170782 0x152c2848c9f05e6 0x4d446740278006 0x2e5417484c0806f)) (q (w 0x18fc18485d106f6 0x23c000854b1186 0x20201cc00307f2 0xc2411381930702) (w 0x152c01c83450076 0x8c42c40398006 0x440c87f11062 0xc00a83f9011e))) (q (q (w 0xfe2a583cc8047 0x1fc442b84ab05b5 0xfe40478dad1032 0x1063438003002a) (w 0x19c403806510ad 0x215409f804512ee 0x23c00088190fe2 0x1b24001801507f2)) (q (w 0x23c6d680410906 0x106001801507f2 0xf643084b10079 0xfe404788310082) (w 0x8c3f88003002a 0x130431f8c6a8047 0xfe40478001044e 0x7640c940418006)))) (q (q (q (w 0x272431c827d0436 0x1e02080070702 0x215c16c803716bd 0xfe404787f106b6) (w 0x5401186870cfe 0xf43f840238006 0xfe404788310046 0x224a01bc003002a)) (q (w 0x215c078803d826a 0x120a020c0030002 0x23c4188861051a 0x2164000800307f2) (w 0x5401b80230fe2 0x23540268868802b 0x8e00080030906 0x7e001801f0001))) (q (q (w 0xde42987990a41 0x214c00e84490285 0x7642b800119b2 0x2172011c0d10045) (w 0x34442b8001006e 0x2064013812b1062 0x8c41840278cfe 0x61a013c819004e)) (q (w 0x2e540ef84450112 0x1740c981b31522 0xc2456283450016 0xc2a5845906ba) (w 0x2172008c68b0022 0x9c0088819003a 0x3444a988928023 0x4640c80111062))))) (q (q (q (q (w 0x12a416684490035 0x442b8cd910c2 0x1a0406880031032 0x7600886851032) (w 0xd9a013c3cb07b9 0x6c016845d034a 0x108c3e980270016 0x20fc4198ba5082e)) (q (w 0xd745c4801d106e 0x54001854b06f2 0x6e00886850d02 0x20e44c3814d1081) (w 0xc01188371066 0x44342801b0d02 0x8fc689401b9032 0x2f6422e847f0b62))) (q (q (w 0x104421d84350bda 0xc008801b078a 0x5449b898e8023 0x2e1200dc003050a) (w 0x131c00584db15d2 0x54001801b0d16 0x16545e585fa8037 0x1364198896f06c6)) (q (w 0x173c1a185b10452 0xbec01481930402 0xac26d80dd15d2 0x6c34086850016) (w 0xc0088357092a 0x34400f4011802a 0x76418801b90b2 0x109c0af81151311)))) (q (q (q (w 0x197c31788ab027e 0x218c42a80d117d2 0x7e418885710ba 0x44011c0011032) (w 0x12a437140278cfe 0x2064000885301a2 0xe400f402d9062 0x215c42e8861005a)) (q (w 0x206401380110002 0x21640cf80b0805b 0xc418885710c2 0x9c01680010b32) (w 0x7c00040278cb2 0x21740138022803f 0x71442c40238022 0xc047885710c2))) (q (q (w 0x1afc3a486c50d3e 0x136c0524027801a 0xc44f888711e6 0x9c40c402d802a) (w 0x131c33f8005005a 0xc01185990cb2 0x6340a7834c800b 0x122429b8437031e)) (q (w 0xc0c01080d701ba 0xa1400a8001131e 0x14345802b0006 0x8634080058046) (w 0x21c2011c6850009 0x219c43288731276 0x4400080d111aa 0x8641880230042)))))) (q (q (q (q (q (w 0x845df803b000d 0x44001854b091e 0x1e40c801d000a 0xfb40a78e5700c1) (w 0xbfc17d81930402 0x1dc3628965006a 0x4400a8001001a 0x1a040158685011e)) (q (w 0x206400380050006 0x12003c687000b 0x274663400d8d06 0x43eb83f7027a) (w 0x540c1885d0006 0x1b1434f896510a6 0x3444298cd911fe 0x1a2401f80011062))) (q (q (w 0x36001800d000a 0x21742bb81830061 0x20c442c819f002a 0x1442986890002) (w 0x1e006800710c2 0x34fc21c845d1535 0x1e0028003000e 0xc003820b0039)) (q (w 0x60c00a4005800a 0xcc0028818800f 0x128419d8bfc800b 0x1f241ce847b094e) (w 0x218c3cc80d105b6 0x191c001885d0cfe 0x1a14403800510b6 0x1e1400980e8801b)))) (q (q (q (w 0x19fc4318531005e 0x216c42b80150006 0x343428001000a 0x7c418801b10ae) (w 0x1640c86850cfe 0x215c430830f005d 0x1a044188001000a 0x20c40028404801b)) (q (w 0x4400280188023 0x206400b8819001a 0x344033813e800b 0x3600088310fae) (w 0x206400680070009 0x1f5a002c819002e 0x215c42e88630812 0x19fc0bb8171100e))) (q (q (w 0xf1a003c005002a 0x43a006c00f12c6 0x2174431885504be 0x54000885710b6) (w 0x44c3d4400f800a 0x215c43083050dda 0x1400185310e92 0x12a407a4011800e)) (q (w 0x215c43085310e92 0x1e0088007000a 0x4600281770029 0x14c43a481710179) (w 0x143428681002a 0x4d40064007800e 0x3600a80030002 0x21743eb842f1091))))) (q (q (q (q (w 0xfdc42b885910c2 0x1c000867f0022 0x20c402080088027 0x4432380050002) (w 0x4c34580070026 0x24009800e8013 0x3c0068024801f 0x4c004801107ee)) (q (w 0x215a004c0050002 0x22007c9e70e62 0x26d459e40138d0a 0x214c430842319a2) (w 0x5e42b88590fae 0x5a00dc6810011 0x4400380010026 0x11d43b181688027))) (q (q (w 0x1a9c32f8be90c92 0x218c42a819f0576 0x21643eb803d10c2 0x1774000883110ae) (w 0x166400d80130022 0x2400280030d0a 0x6c00c4001800e 0x4c3428001001a)) (q (w 0x540bc80050012 0x131c0074001800a 0x6ec0bc83b50a9a 0xbfc005819302ee) (w 0x4c409a811f025a 0xa4172806307f2 0xa1406d808f055e 0x5400180050002)))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h71 h80 h95 h96 h107 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u43 := (R (R (R Z4068 u32 32) u96 96) u107 107)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3939,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1058,Z1971,Z2921⟩,⟨⟨(R Z377 u16 16),Z4132,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1248,(R u98 Z2152 98),(R u128 (R u127 Z3292 127) 128)⟩,⟨Z618,Z1429,Z2354,Z3613⟩,⟨(R u80 Z818 80),Z1791,Z2665,Z3817⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3975,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1103 82),Z2019,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z446 65),Z4164,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1282 u81 81),(R u43 Z2224 43),Z3337⟩,⟨Z648,Z1479,(R u63 (R u43 Z2394 43) 63),Z3684⟩,⟨Z936,(R u98 Z1836 98),(R (R Z2722 u55 55) u61 61),Z3848⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4049,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1151 u55 55),Z2046,Z3001⟩,⟨(R u43 Z519 43),(R u82 Z1329 82),(R Z2270 u107 107),Z3462⟩,⟨Z671,Z1533,Z2488,Z3739⟩,⟨(R Z967 u81 81),Z1886,Z2767,Z3880⟩⟩,⟨⟨⟨Z302,(R (R Z4077 u32 32) u96 96),Z302,Z302⟩,Z1211,Z2100,(R (R Z3198 u61 61) u64 64)⟩,⟨Z555,(R Z1388 u95 95),(R Z2327 u125 125),Z3531⟩,⟨Z741,(R u98 Z1735 98),(R (R Z2619 u55 55) u59 59),Z3786⟩,⟨(R u82 Z1010 82),(R u34 Z1918 34),Z2872,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3949,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1069,(R Z1984 u55 55),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R Z402 u71 71),Z4138,(R Z402 u71 71),(R Z402 u71 71)⟩,(R Z1259 u17 17),(R u98 Z2163 98),(R u128 (R u127 Z3298 127) 128)⟩,⟨Z622,(R Z1442 u96 96),Z2359,Z3635⟩,⟨(R (R u80 Z829 80) u96 96),(R u34 Z1800 34),Z2680,Z3828⟩⟩,⟨⟨⟨Z159,Z3980,Z159,Z159⟩,(R u82 Z1113 82),Z2026,Z2969⟩,⟨(R u65 Z452 65),(R u18 Z1290 18),(R u43 Z2229 43),Z3380⟩,⟨Z653,(R (R Z1495 u95 95) u125 125),(R u63 (R u43 Z2401 43) 63),Z3697⟩,⟨Z948,Z1850,Z2736,Z3859⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4059,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1156,Z2064,Z3085⟩,⟨(R u43 Z525 43),Z1344,Z2294,Z3467⟩,⟨(R Z693 u16 16),(R Z1548 u96 96),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3758⟩,⟨(R u18 Z973 18),Z1894,(R Z2779 u50 50),Z3884⟩⟩,⟨⟨⟨Z309,Z4108,Z309,Z309⟩,Z1218,(R (R Z2116 u97 97) u107 107),(R u128 Z3214 128)⟩,⟨(R Z563 u107 107),(R (R Z1392 u95 95) u123 123),Z2331,Z3553⟩,⟨(R Z749 u16 16),Z1746,Z2630,Z3793⟩,⟨Z1027,(R u98 Z1937 98),(R (R Z2883 u55 55) u64 64),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3956,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1076,(R (R (R Z2008 u71 71) u111 111) u119 119),Z2947⟩,⟨⟨(R u1 Z417 1),Z4154,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1265,(R u43 Z2179 43),Z3319⟩,⟨Z631,Z1455,Z2364,Z3642⟩,⟨(R u82 Z910 82),(R u34 Z1811 34),Z2692,Z3832⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z4035 u32 32) u96 96),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1120 82),Z2032,(R Z2989 u50 50)⟩,⟨Z501,(R u18 Z1303 18),(R u43 Z2233 43),Z3397⟩,⟨Z658,(R (R Z1499 u95 95) u125 125),(R Z2456 u64 64),Z3719⟩,⟨Z952,Z1866,(R (R Z2750 u119 119) u125 125),Z3864⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4064,(R Z244 u71 71),(R Z244 u71 71)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2074,(R (R Z3096 u59 59) u64 64)⟩,⟨(R u43 Z531 43),(R Z1364 u59 59),(R Z2300 u61 61),Z3495⟩,⟨(R u80 Z701 80),(R u63 Z1568 63),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3762⟩,⟨(R u18 Z985 18),(R Z1903 u97 97),Z2787,Z3896⟩⟩,⟨⟨⟨Z316,Z4112,Z316,Z316⟩,(R Z1233 u96 96),(R u34 Z2125 34),(R u128 Z3218 128)⟩,⟨Z573,Z1403,Z2336,Z3575⟩,⟨(R u80 Z804 80),(R u43 Z1763 43),(R (R Z2645 u119 119) u123 123),Z3801⟩,⟨Z1039,(R u98 Z1944 98),Z2901,(R (R Z3925 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z3966 u32 32) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1087 18),Z2013,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z424 1),Z4158,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1273,(R (R u43 Z2193 43) u59 59),Z3327⟩,⟨Z643,(R Z1471 u61 61),(R u63 Z2385 63),Z3670⟩,⟨Z924,(R u98 Z1826 98),Z2700,Z3839⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4044,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1132,Z2042,Z2994⟩,⟨Z513,(R u82 Z1319 82),Z2242,Z3449⟩,⟨Z664,Z1510,(R (R Z2461 u16 16) u64 64),Z3733⟩,⟨Z962,(R Z1877 u33 33),Z2756,Z3874⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z4073 u32 32) u96 96),(R Z295 u66 66),(R Z295 u66 66)⟩,Z1186,Z2083,Z3177⟩,⟨Z543,Z1369,Z2320,Z3506⟩,⟨Z724,(R u63 Z1573 63),Z2604,Z3771⟩,⟨(R u82 Z1000 82),(R u34 Z1910 34),(R Z2804 u114 114),Z3906⟩⟩,⟨⟨⟨Z323,Z4128,Z323,Z323⟩,Z1239,(R u34 Z2137 34),(R Z3228 u125 125)⟩,⟨(R Z590 u16 16),(R Z1415 u32 32),Z2342,Z3591⟩,⟨(R u80 Z810 80),(R Z1769 u33 33),Z2653,Z3808⟩,⟨Z1051,Z1958,(R u128 Z2905 128),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3944,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1063,(R Z1979 u55 55),Z2922⟩,⟨⟨(R Z378 u16 16),Z4135,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1251,(R u98 Z2154 98),(R u128 (R u127 Z3293 127) 128)⟩,⟨Z619,Z1430,Z2356,Z3620⟩,⟨(R u80 Z821 80),(R (R Z1794 u97 97) u107 107),(R Z2670 u50 50),Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3976,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1107 82),Z2020,Z2965⟩,⟨⟨(R u65 Z447 65),Z4166,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1285 u81 81),(R u43 Z2226 43),Z3339⟩,⟨Z650,Z1481,(R u63 Z2396 63),Z3686⟩,⟨Z937,(R u98 Z1837 98),(R (R Z2724 u55 55) u61 61),Z3849⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4050 u32 32) u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1153 u55 55),Z2047,(R Z3015 u114 114)⟩,⟨(R u43 Z521 43),(R u82 Z1331 82),Z2276,Z3463⟩,⟨Z677,Z1534,Z2499,Z3741⟩,⟨Z970,Z1887,Z2768,Z3881⟩⟩,⟨⟨⟨Z304,(R (R Z4078 u32 32) u96 96),Z304,Z304⟩,Z1212,Z2109,(R (R Z3199 u61 61) u64 64)⟩,⟨(R Z560 u107 107),(R (R Z1389 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3540⟩,⟨(R Z746 u16 16),(R u98 Z1736 98),(R (R Z2620 u55 55) u59 59),Z3787⟩,⟨(R u82 Z1011 82),(R u34 Z1922 34),Z2878,Z3914⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3951,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1070 u81 81),Z1985,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z406,Z4139,Z406,Z406⟩,(R Z1260 u17 17),Z2166,(R u128 (R Z3316 u96 96) 128)⟩,⟨Z625,(R Z1446 u96 96),Z2361,Z3637⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1801 34),Z2681,Z3829⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4017,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1114 82),Z2028,Z2972⟩,⟨Z455,(R u18 Z1293 18),(R u43 Z2230 43),Z3382⟩,⟨Z654,(R (R Z1496 u95 95) u125 125),(R u63 Z2402 63),Z3706⟩,⟨Z949,Z1852,Z2745,Z3860⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4060,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1176 u71 71) u95 95),(R u43 Z2065 43),(R (R Z3092 u59 59) u64 64)⟩,⟨(R u43 Z528 43),Z1355,(R Z2297 u61 61),Z3488⟩,⟨(R Z694 u16 16),(R Z1549 u96 96),Z2525,Z3759⟩,⟨(R u18 Z974 18),Z1898,Z2781,Z3885⟩⟩,⟨⟨⟨Z310,Z4109,Z310,Z310⟩,Z1224,Z2117,(R u128 Z3215 128)⟩,⟨(R Z564 u107 107),(R (R Z1393 u95 95) u123 123),Z2332,Z3559⟩,⟨Z750,(R u43 Z1751 43),Z2636,Z3794⟩,⟨Z1032,(R u98 Z1938 98),(R (R Z2884 u55 55) u64 64),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3959,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1077 18),(R (R (R Z2009 u71 71) u111 111) u119 119),Z2948⟩,⟨⟨(R u1 Z420 1),Z4155,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1267,(R u43 Z2185 43),Z3321⟩,⟨Z632,Z1464,Z2365,Z3651⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1813 34),(R Z2696 u114 114),Z3833⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4038,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1121 82),Z2039,(R Z2990 u50 50)⟩,⟨(R Z509 u66 66),(R u18 Z1306 18),Z2235,Z3399⟩,⟨Z659,Z1500,(R (R Z2458 u16 16) u64 64),Z3721⟩,⟨Z953,Z1867,(R (R Z2752 u119 119) u125 125),Z3866⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R Z4067 u32 32) u96 96),(R Z272 u2 2),(R Z272 u2 2)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u43 Z2076 43),(R u128 Z3110 128)⟩,⟨(R u43 Z532 43),(R Z1365 u59 59),(R Z2302 u61 61),Z3496⟩,⟨(R u80 Z712 80),(R u63 Z1569 63),Z2594,Z3763⟩,⟨(R u82 Z997 82),(R Z1904 u97 97),Z2788,Z3901⟩⟩,⟨⟨⟨Z317,Z4113,Z317,Z317⟩,(R Z1234 u96 96),(R u34 Z2128 34),(R u128 Z3219 128)⟩,⟨Z574,Z1404,Z2337,Z3579⟩,⟨(R u80 Z805 80),(R u43 Z1764 43),(R (R Z2646 u119 119) u123 123),Z3803⟩,⟨Z1043,(R u98 Z1948 98),(R u128 Z2902 128),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3969,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1089 18),Z2015,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z426 1),Z4160,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1274,(R (R u43 Z2195 43) u59 59),Z3328⟩,⟨Z645,(R Z1472 u61 61),(R u63 (R u43 Z2388 43) 63),Z3680⟩,⟨Z926,(R u98 Z1827 98),Z2706,Z3840⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4045,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1135,Z2043,Z2995⟩,⟨(R u43 Z516 43),(R u82 Z1322 82),Z2243,Z3456⟩,⟨Z665,Z1519,(R u80 Z2476 80),Z3735⟩,⟨Z963,Z1880,Z2757,Z3875⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4074 u32 32) u96 96),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1188,(R Z2089 u33 33),Z3194⟩,⟨Z544,Z1370,(R (R Z2323 u111 111) u125 125),Z3517⟩,⟨Z735,(R Z1574 u32 32),Z2610,Z3773⟩,⟨(R u82 Z1007 82),(R u34 Z1911 34),(R Z2805 u114 114),Z3908⟩⟩,⟨⟨⟨Z353,Z4129,Z353,Z353⟩,Z1242,(R u98 Z2145 98),(R u63 Z3246 63)⟩,⟨(R u80 Z597 80),Z1423,Z2343,Z3595⟩,⟨(R u80 Z812 80),Z1778,Z2654,Z3810⟩,⟨Z1052,Z1959,(R Z2908 u119 119),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3945,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1064,(R Z1982 u55 55),Z2932⟩,⟨⟨(R u80 Z393 80),Z4136,(R u80 Z393 80),(R u80 Z393 80)⟩,Z1254,(R u98 Z2157 98),(R u128 (R u127 Z3295 127) 128)⟩,⟨Z620,Z1436,Z2357,Z3632⟩,⟨(R (R u80 Z826 80) u96 96),(R (R Z1796 u97 97) u107 107),Z2678,Z3826⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3977,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u82 Z1108 82),Z2021,Z2966⟩,⟨⟨(R u65 Z449 65),Z4167,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1286 u81 81),(R u43 Z2227 43),Z3341⟩,⟨Z651,Z1490,(R u63 Z2398 63),Z3688⟩,⟨(R Z940 u17 17),(R u98 Z1839 98),(R Z2725 u61 61),Z3854⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4055,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1154 u55 55),Z2058,(R Z3017 u114 114)⟩,⟨(R u43 Z522 43),(R u82 Z1332 82),Z2283,Z3464⟩,⟨Z680,Z1535,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3745⟩,⟨(R u18 Z971 18),Z1892,(R Z2776 u50 50),Z3882⟩⟩,⟨⟨⟨Z307,Z4104,Z307,Z307⟩,Z1214,(R (R Z2112 u97 97) u107 107),(R (R Z3200 u61 61) u64 64)⟩,⟨(R Z561 u107 107),(R (R Z1390 u95 95) u123 123),Z2329,Z3542⟩,⟨(R Z747 u16 16),(R u98 Z1739 98),Z2623,Z3789⟩,⟨Z1023,(R u98 Z1932 98),(R (R Z2880 u55 55) u64 64),Z3916⟩⟩⟩,⟨⟨⟨⟨Z88,Z3952,Z88,Z88⟩,(R Z1072 u81 81),(R (R Z2005 u111 111) u119 119),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z408 1),Z4140,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1262,(R u43 Z2172 43),Z3317⟩,⟨Z628,Z1447,Z2362,Z3639⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),Z2682,Z3830⟩⟩,⟨⟨⟨Z172,(R (R Z4019 u32 32) u96 96),Z172,Z172⟩,(R u82 Z1115 82),Z2029,Z2977⟩,⟨Z460,(R u18 Z1297 18),(R u43 Z2231 43),Z3385⟩,⟨Z656,(R (R Z1497 u95 95) u125 125),Z2435,Z3716⟩,⟨Z950,Z1854,(R (R Z2747 u119 119) u125 125),Z3861⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4061,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1177 u95 95) u119 119),(R u43 Z2067 43),(R (R Z3093 u59 59) u64 64)⟩,⟨Z529,Z1358,Z2298,Z3489⟩,⟨(R Z695 u16 16),(R Z1552 u96 96),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3760⟩,⟨(R u18 Z981 18),(R Z1900 u97 97),Z2782,Z3886⟩⟩,⟨⟨⟨Z314,Z4110,Z314,Z314⟩,Z1227,(R u34 Z2119 34),(R u128 Z3216 128)⟩,⟨Z565,Z1394,Z2333,Z3560⟩,⟨(R u80 Z751 80),Z1752,(R (R Z2641 u119 119) u123 123),Z3799⟩,⟨Z1037,(R u98 Z1942 98),(R u128 Z2899 128),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3960,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1081 18),(R (R (R Z2010 u71 71) u111 111) u119 119),Z2958⟩,⟨⟨(R u1 Z421 1),Z4156,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1268,(R (R u43 Z2191 43) u59 59),Z3323⟩,⟨Z633,(R Z1469 u61 61),Z2376,Z3661⟩,⟨Z917,(R u34 Z1814 34),(R Z2697 u114 114),Z3835⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4040,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1126,Z2040,(R Z2991 u50 50)⟩,⟨(R Z510 u66 66),(R u18 Z1308 18),Z2239,Z3439⟩,⟨Z660,Z1507,(R (R Z2459 u16 16) u64 64),Z3722⟩,⟨Z960,Z1872,Z2753,Z3868⟩⟩,⟨⟨⟨Z275,(R (R Z4069 u32 32) u96 96),Z275,Z275⟩,Z1182,(R u43 Z2077 43),(R u128 Z3115 128)⟩,⟨Z539,(R Z1366 u59 59),Z2307,Z3500⟩,⟨(R u80 Z713 80),(R u63 Z1571 63),Z2597,Z3764⟩,⟨(R u82 Z998 82),Z1905,Z2794,Z3902⟩⟩,⟨⟨⟨Z318,Z4124,Z318,Z318⟩,Z1235,(R u34 Z2131 34),Z3222⟩,⟨Z575,Z1410,Z2339,Z3582⟩,⟨(R u80 Z807 80),Z1765,Z2647,Z3805⟩,⟨(R Z1044 u17 17),(R u98 Z1949 98),(R u128 Z2903 128),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3971,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1094 18),Z2016,(R Z2962 u123 123)⟩,⟨⟨(R u65 Z440 65),Z4161,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1277,(R (R u43 Z2196 43) u59 59),Z3333⟩,⟨Z646,(R Z1473 u61 61),(R u63 Z2390 63),Z3682⟩,⟨Z934,(R u98 Z1828 98),Z2710,Z3842⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4046,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1141,Z2044,Z2997⟩,⟨Z517,(R u82 Z1323 82),Z2265,Z3458⟩,⟨Z666,Z1520,(R u128 (R u80 Z2477 80) 128),Z3737⟩,⟨(R Z964 u81 81),Z1881,Z2761,Z3876⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4075 u32 32) u96 96),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1189,Z2096,Z3195⟩,⟨Z546,Z1375,(R (R Z2325 u111 111) u125 125),Z3524⟩,⟨Z736,(R u34 Z1719 34),(R (R Z2615 u55 55) u59 59),Z3774⟩,⟨(R u82 Z1008 82),(R u34 Z1916 34),Z2859,Z3909⟩⟩,⟨⟨⟨Z357,Z4130,Z357,Z357⟩,Z1245,(R u98 Z2148 98),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u80 Z608 80),Z1424,Z2344,Z3596⟩,⟨(R u80 Z814 80),Z1779,Z2655,Z3813⟩,⟨Z1053,Z1962,Z2912,Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3946 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1065,(R Z1983 u55 55),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u80 Z399 80),Z4137,(R u80 Z399 80),(R u80 Z399 80)⟩,(R Z1256 u17 17),(R u98 Z2160 98),(R u128 (R u127 Z3296 127) 128)⟩,⟨Z621,Z1440,Z2358,Z3633⟩,⟨(R (R u80 Z827 80) u96 96),Z1799,Z2679,Z3827⟩⟩,⟨⟨⟨Z146,Z3979,Z146,Z146⟩,(R u82 Z1109 82),Z2025,Z2968⟩,⟨(R u65 Z450 65),Z1288,(R u43 Z2228 43),Z3352⟩,⟨Z652,(R Z1494 u95 95),(R u63 (R u43 Z2399 43) 63),Z3690⟩,⟨(R Z941 u17 17),(R u98 Z1841 98),(R (R Z2726 u55 55) u61 61),Z3858⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4056,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1155 u55 55),Z2063,Z3071⟩,⟨Z524,Z1341,Z2285,Z3465⟩,⟨Z681,Z1536,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3756⟩,⟨(R u18 Z972 18),Z1893,(R Z2778 u50 50),Z3883⟩⟩,⟨⟨⟨Z308,Z4105,Z308,Z308⟩,Z1215,(R (R Z2114 u97 97) u107 107),(R (R Z3201 u61 61) u64 64)⟩,⟨(R Z562 u107 107),(R Z1391 u123 123),Z2330,Z3543⟩,⟨(R Z748 u16 16),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2624,Z3791⟩,⟨Z1025,(R u98 Z1936 98),(R (R Z2881 u55 55) u64 64),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3955,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1074 u81 81),(R (R Z2006 u71 71) u111 111),Z2946⟩,⟨⟨(R u1 Z414 1),Z4153,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1264,(R u43 Z2174 43),Z3318⟩,⟨Z630,Z1453,Z2363,Z3641⟩,⟨(R u82 Z907 82),(R u34 Z1810 34),Z2683,Z3831⟩⟩,⟨⟨⟨Z184,Z4034,Z184,Z184⟩,(R u82 Z1119 82),Z2031,Z2978⟩,⟨Z498,(R u18 Z1299 18),(R u43 Z2232 43),Z3393⟩,⟨Z657,(R Z1498 u125 125),Z2446,Z3718⟩,⟨Z951,Z1860,(R (R Z2748 u119 119) u125 125),Z3863⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4063,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2070,(R (R Z3094 u59 59) u64 64)⟩,⟨(R u43 Z530 43),(R Z1363 u59 59),(R Z2299 u61 61),Z3493⟩,⟨(R u80 Z700 80),(R u63 Z1566 63),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3761⟩,⟨(R u18 Z983 18),(R Z1901 u97 97),Z2783,Z3895⟩⟩,⟨⟨⟨Z315,Z4111,Z315,Z315⟩,(R Z1232 u96 96),(R u34 Z2122 34),(R u128 Z3217 128)⟩,⟨Z569,Z1398,Z2335,Z3561⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u43 Z1754 43),(R (R Z2642 u119 119) u123 123),Z3800⟩,⟨Z1038,(R u98 Z1943 98),(R u128 Z2900 128),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3964,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1083 18),Z2011,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z423 1),Z4157,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1271,(R u43 Z2192 43),Z3325⟩,⟨Z634,(R Z1470 u61 61),Z2381,Z3665⟩,⟨Z922,(R u34 Z1815 34),(R Z2699 u114 114),Z3837⟩⟩,⟨⟨⟨Z194,Z4041,Z194,Z194⟩,Z1129,Z2041,Z2992⟩,⟨Z512,(R u82 Z1316 82),Z2240,Z3445⟩,⟨Z663,Z1509,(R (R Z2460 u16 16) u64 64),Z3724⟩,⟨Z961,(R Z1875 u33 33),Z2755,Z3873⟩⟩,⟨⟨⟨Z282,(R (R Z4070 u32 32) u96 96),Z282,Z282⟩,Z1185,(R u43 Z2080 43),(R Z3121 u123 123)⟩,⟨Z541,(R Z1367 u59 59),Z2311,Z3505⟩,⟨Z722,(R u63 Z1572 63),Z2598,Z3765⟩,⟨(R u82 Z999 82),(R u34 Z1906 34),(R Z2802 u114 114),(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨⟨Z320,Z4127,Z320,Z320⟩,Z1236,(R u34 Z2134 34),Z3223⟩,⟨(R Z588 u16 16),Z1414,Z2341,Z3589⟩,⟨(R u80 Z808 80),(R u43 Z1766 43),Z2652,Z3806⟩,⟨(R Z1048 u17 17),(R u98 Z1950 98),Z2904,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3972,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1100,Z2018,(R Z2963 u125 125)⟩,⟨⟨(R u65 Z443 65),Z4163,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1280,Z2223,Z3335⟩,⟨Z647,Z1478,(R u63 Z2392 63),Z3683⟩,⟨Z935,(R u98 Z1829 98),(R (R Z2721 u55 55) u61 61),Z3847⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4048,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1146,Z2045,Z2998⟩,⟨Z518,(R u82 Z1325 82),Z2269,Z3460⟩,⟨Z669,Z1532,(R u128 (R u80 Z2481 80) 128),Z3738⟩,⟨(R Z966 u81 81),Z1882,Z2762,Z3878⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z4076 u32 32) u96 96),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1192,Z2097,Z3196⟩,⟨Z550,Z1381,(R (R Z2326 u111 111) u125 125),Z3525⟩,⟨Z738,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2616 u55 55) u59 59),Z3784⟩,⟨(R u82 Z1009 82),(R u34 Z1917 34),Z2871,Z3912⟩⟩,⟨⟨⟨Z363,Z4131,Z363,Z363⟩,Z1247,(R u98 Z2151 98),(R u128 (R u127 Z3291 127) 128)⟩,⟨Z615,Z1428,Z2345,Z3606⟩,⟨(R u80 Z816 80),Z1782,Z2656,Z3816⟩,⟨Z1057,Z1965,Z2920,Z3938⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
