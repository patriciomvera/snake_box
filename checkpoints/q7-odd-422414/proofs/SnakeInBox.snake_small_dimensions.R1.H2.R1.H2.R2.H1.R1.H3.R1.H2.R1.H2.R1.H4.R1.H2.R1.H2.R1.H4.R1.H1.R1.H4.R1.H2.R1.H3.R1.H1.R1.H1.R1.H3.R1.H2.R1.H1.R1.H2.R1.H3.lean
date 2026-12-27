import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2456510 : Store4 := (node (node (node (node (node (lf 90119) (lf 16443154611) (lf 7315742763) (lf 12214640694)) (node (lf 117108525703317) (lf 680003) (lf 3293443) (lf 128658296356966)) (node (lf 18144022454295) (lf 62128917192781) (lf 3359067) (lf 18144022454295)) (node (lf 1400875) (lf 1558296054712582170) (lf 10201096216) (lf 1400875))) (node (node (lf 2885804043) (lf 101167352135830) (lf 925799) (lf 133053390143546)) (node (lf 963870386419859607) (lf 15503909063) (lf 3490077) (lf 963870386419859607)) (node (lf 18143888220177) (lf 14698586323) (lf 3309929) (lf 18143888220177)) (node (lf 11879686315) (lf 68725987057693) (lf 119857237147676) (lf 11879686315))) (node (node (lf 10671497359) (lf 833265998702641304) (lf 134156727894226) (lf 14362214486)) (node (lf 1269787) (lf 14027399305) (lf 3326251) (lf 1269787)) (node (lf 417827) (lf 16443482325) (lf 3506553) (lf 417827)) (node (lf 96768768655502) (lf 133056343867619) (lf 10604027934) (lf 96768768655502))) (node (node (lf 1237141) (lf 68723570860061) (lf 66528306077753) (lf 15704342624)) (node (lf 1286173) (lf 14027432139) (lf 3547567) (lf 1286173)) (node (lf 100067236446375) (lf 66526426882133) (lf 9664225296) (lf 100067236446375)) (node (lf 12282405043) (lf 6912794663) (lf 1425475) (lf 12282405043)))) (node (node (node (lf 1543626759) (lf 16443220149) (lf 129758144512202) (lf 12214730806)) (node (lf 47832447000599) (lf 11953940565911115726914) (lf 3482023) (lf 15436054630)) (node (lf 1288046537603203086) (lf 62128917192721) (lf 3539291) (lf 1288046537603203086)) (node (lf 129205167038635) (lf 120960977617050) (lf 15369175064) (lf 129205167038635))) (node (node (lf 5033517067) (lf 66524279136309) (lf 7584194609) (lf 14630469699)) (node (lf 84122774184073) (lf 5973286983) (lf 3490079) (lf 84122774184073)) (node (lf 88521357631633) (lf 16309215443) (lf 3359091) (lf 88521357631633)) (node (lf 12685025453) (lf 121510263619740) (lf 128653330300956) (lf 12685025453))) (node (node (lf 1187857) (lf 1414163272302936090) (lf 2007157) (lf 14630518874)) (node (lf 32437673615371) (lf 1663051) (lf 3408183) (lf 32437673615371)) (node (lf 1482921) (lf 1540279456911474758) (lf 3391869) (lf 1482921)) (node (lf 11879702701) (lf 893029) (lf 10604118046) (lf 11879702701))) (node (node (lf 1269911) (lf 12685058205) (lf 1693419988130267192) (lf 1015904)) (node (lf 86322065875085) (lf 14832771277) (lf 3293509) (lf 86322065875085)) (node (lf 7046766631) (lf 66526426882121) (lf 15369109520) (lf 7046766631)) (node (lf 16308936883) (lf 127558852821158) (lf 1876142) (lf 16308936883)))) (node (node (node (lf 4765048839) (lf 1396146674501828646) (lf 129207784521898) (lf 12482797626)) (node (lf 10671562903) (lf 1876173) (lf 3244303) (lf 15704490090)) (node (lf 87421510402190) (lf 1728595) (lf 3440993) (lf 87421510402190)) (node (lf 128655344107691) (lf 53332555817045) (lf 133051108442136) (lf 128655344107691))) (node (node (lf 112711552966797) (lf 11511308765289616048152) (lf 13577312604388730732592) (lf 917571)) (node (lf 101715094446217) (lf 5436416009) (lf 3227941) (lf 101715094446217)) (node (lf 10805829777) (lf 6241853525) (lf 3506547) (lf 10805829777)) (node (lf 15906349229) (lf 1585320401323098144) (lf 10469998620) (lf 15906349229))) (node (node (lf 97316511015049) (lf 103366643826858) (lf 68727597867093) (lf 128657491050586)) (node (lf 10671595675) (lf 129207314784459) (lf 3211577) (lf 10671595675)) (node (lf 1876149) (lf 119311441748167) (lf 3539325) (lf 1876149)) (node (lf 11879702673) (lf 1941733) (lf 12214255651) (lf 11879702673))) (node (node (lf 1728667) (lf 1548465) (lf 1711436585663037500) (lf 15705350250)) (node (lf 121508719730829) (lf 14832738445) (lf 3162443) (lf 121508719730829)) (node (lf 12416524455) (lf 66526963769369) (lf 133050571571216) (lf 12416524455)) (node (lf 16308986035) (lf 127008761233574) (lf 16241770610) (lf 16308986035)))) (node (node (node (lf 109962438312073) (lf 101717107957927) (lf 68726792233005) (lf 12483076154)) (node (lf 118209782161559) (lf 12027736542807803314182) (lf 3490073) (lf 16241328242)) (node (lf 53328528793629) (lf 12470512453668838203458) (lf 3539297) (lf 53328528793629)) (node (lf 7315234859) (lf 68725718605901) (lf 11678220316) (lf 7315234859))) (node (node (lf 17043571204107) (lf 12416639129) (lf 1666395641519816754) (lf 14362124374)) (node (lf 7969822190145161576596) (lf 15638012103) (lf 3211559) (lf 7969822190145161576596)) (node (lf 10805780625) (lf 14832804051) (lf 3375481) (lf 10805780625)) (node (lf 97318524477583) (lf 106993846205060452603936802) (lf 10603749406) (lf 97318524477583))) (node (node (lf 6493974569610265067656) (lf 1548349) (lf 134706483601589) (lf 14630748250)) (node (lf 120409073885339) (lf 6241755211) (lf 3440955) (lf 120409073885339)) (node (lf 100617059377319) (lf 118761685827734) (lf 86871082516496) (lf 100617059377319)) (node (lf 32439284441139) (lf 7047274567) (lf 15435874339) (lf 32439284441139))) (node (node (lf 1243039680132513813) (lf 1450145) (lf 3187075) (lf 16242221170)) (node (lf 8117414157133615939724) (lf 13960298638) (lf 3408215) (lf 8117414157133615939724)) (node (lf 15637815465) (lf 119311240331416) (lf 86871619387416) (lf 15637815465)) (node (lf 7852204085) (lf 108807456308923179341512744) (lf 12214362166) (lf 7852204085))))) (node (node (node (node (lf 1161964990027087878) (lf 12685090997) (lf 7181459531) (lf 15369420854)) (node (lf 1237015) (lf 811075) (lf 3326211) (lf 15435956326)) (node (lf 1288047087694594070) (lf 53331750395921) (lf 3391835) (lf 1288047087694594070)) (node (lf 10994736873683535806474) (lf 1558295504352788506) (lf 117657945423896) (lf 10994736873683535806474))) (node (node (lf 5033287691) (lf 101167352037526) (lf 876647) (lf 12483231802)) (node (lf 1253401) (lf 126458200129735) (lf 3359007) (lf 1253401)) (node (lf 53328528777241) (lf 16309199059) (lf 3285391) (lf 53328528777241)) (node (lf 12684992683) (lf 121510733455517) (lf 10469769244) (lf 12684992683))) (node (node (lf 11745239183) (lf 1531963) (lf 134156727894194) (lf 133055269191766)) (node (lf 32437673631771) (lf 15638143177) (lf 3162419) (lf 32437673631771)) (node (lf 811043) (lf 14832803989) (lf 3187075) (lf 811043)) (node (lf 96218677297294) (lf 133056612303075) (lf 15369224222) (lf 96218677297294))) (node (node (lf 1269909) (lf 12685107381) (lf 66528305946681) (lf 917600)) (node (lf 51129237069845) (lf 14832738507) (lf 3178821) (lf 51129237069845)) (node (lf 126456052383911) (lf 53332287348809) (lf 117657408552976) (lf 126456052383911)) (node (lf 133602945179827) (lf 128108608643271) (lf 14362722390) (lf 133602945179827)))) (node (node (node (lf 2617368583) (lf 16443154581) (lf 129758144512170) (lf 133053121708086)) (node (lf 30238650327047) (lf 1679561) (lf 3514795) (lf 15704391786)) (node (lf 87971601793174) (lf 14027432081) (lf 3318163) (lf 87971601793174)) (node (lf 129205167055019) (lf 120960977551514) (lf 126454038577176) (lf 129205167055019))) (node (node (lf 42333143965709) (lf 66524279136297) (lf 7584161873) (lf 786499)) (node (lf 101715094462613) (lf 7047028807) (lf 3522847) (lf 101715094462613)) (node (lf 10805829789) (lf 16309248211) (lf 3391859) (lf 10805829789)) (node (lf 11879686285) (lf 53332555800609) (lf 10469900316) (lf 11879686285))) (node (node (lf 79724190736521) (lf 1414162721943142426) (lf 68727597867123) (lf 14630559834)) (node (lf 50029859659787) (lf 12175328511995280900106) (lf 3424567) (lf 50029859659787)) (node (lf 1876137) (lf 1540279456911474710) (lf 3416479) (lf 1876137)) (node (lf 97318524526737) (lf 958565) (lf 133051511095326) (lf 97318524526737))) (node (node (lf 1466519) (lf 12684992669) (lf 1693419988130136120) (lf 15435874405)) (node (lf 103914386186389) (lf 15906513101) (lf 3342661) (lf 103914386186389)) (node (lf 3825606697) (lf 66526426882073) (lf 126453501706256) (lf 3825606697)) (node (lf 12550856883) (lf 1044962122311188646) (lf 15436464230) (lf 12550856883)))) (node (node (node (lf 92919001391241) (lf 1396146674501828630) (lf 1941613) (lf 117660227125306)) (node (lf 12282175639) (lf 1876181) (lf 3178773) (lf 16241279088)) (node (lf 1318945) (lf 50033618231379) (lf 3473761) (lf 1318945)) (node (lf 1417261) (lf 53332555817037) (lf 10201530392) (lf 1417261))) (node (node (lf 112161729937549) (lf 12416639157) (lf 1990771) (lf 16241279043)) (node (lf 119309428007049) (lf 7047028745) (lf 3309861) (lf 119309428007049)) (node (lf 88521223381137) (lf 6241820693) (lf 3539315) (lf 88521223381137)) (node (lf 15906218125) (lf 1585320401323032608) (lf 11678236702) (lf 15906218125))) (node (node (lf 114908697059465) (lf 103366643826842) (lf 68727597867061) (lf 14630649946)) (node (lf 120407194837147) (lf 15772377291) (lf 3277113) (lf 120407194837147)) (node (lf 125356406571176) (lf 119311441649815) (lf 3383707) (lf 125356406571176)) (node (lf 11879686289) (lf 2007269) (lf 12482723875) (lf 11879686289))) (node (node (lf 1728691) (lf 1548449) (lf 1711436585662906428) (lf 917605)) (node (lf 6936696433977169445004) (lf 15906480269) (lf 3342667) (lf 6936696433977169445004)) (node (lf 11342766217) (lf 119311441764505) (lf 9664659472) (lf 11342766217)) (node (lf 1089973376620331187) (lf 1908841) (lf 1425528) (lf 1089973376620331187)))) (node (node (node (lf 1006739467) (lf 101717107957911) (lf 130307900154029) (lf 126456320278586)) (node (lf 12282224791) (lf 14430052551) (lf 3522841) (lf 16241361010)) (node (lf 18144022437905) (lf 133605092925651) (lf 3162467) (lf 18144022437905)) (node (lf 4094042157) (lf 68725718605853) (lf 100066027552796) (lf 4094042157))) (node (node (lf 17043571204103) (lf 101717107875993) (lf 1666395641519685682) (lf 15369683030)) (node (lf 7969822186296669536392) (lf 13490512009) (lf 3309863) (lf 7969822186296669536392)) (node (lf 725166411895472272) (lf 16443416787) (lf 3408249) (lf 725166411895472272)) (node (lf 96218744414351) (lf 106994141370980030466244642) (lf 117658348077086) (lf 96218744414351))) (node (node (lf 7674638256168252850316) (lf 68723570860085) (lf 134706416615636) (lf 827488)) (node (lf 12550660251) (lf 7315497035) (lf 3506491) (lf 12550660251)) (node (lf 127005338443943) (lf 118211594469526) (lf 11678122000) (lf 127005338443943)) (node (lf 63225878470707) (lf 7047274535) (lf 15704342563) (lf 63225878470707))) (node (node (lf 10537345173) (lf 103366442483872) (lf 3195139) (lf 983141)) (node (lf 8117414155484147122316) (lf 13960265870) (lf 3424599) (lf 8117414155484147122316)) (node (lf 12416524425) (lf 1794139) (lf 11678187544) (lf 12416524425)) (node (lf 7852236853) (lf 128108407095464) (lf 117659958689846) (lf 7852236853))))) (node (node (node (node (lf 1006706695) (lf 12416622741) (lf 130307900137643) (lf 126456051843126)) (node (lf 30238650343447) (lf 630857) (lf 3350935) (lf 133056342933606)) (node (lf 1288047087694594062) (lf 62128917192777) (lf 3440987) (lf 1288047087694594062)) (node (lf 102816082665643) (lf 121510733439179) (lf 119856968712216) (lf 102816082665643))) (node (node (lf 2885902347) (lf 100617260679318) (lf 7584194665) (lf 12483264570)) (node (lf 84628054252200188107210772) (lf 1646665) (lf 3408159) (lf 84628054252200188107210772)) (node (lf 53328528777233) (lf 133605361377491) (lf 3375473) (lf 53328528777233)) (node (lf 11611234445) (lf 121510733389981) (lf 15369207836) (lf 11611234445))) (node (node (lf 11745353871) (lf 1414163272303001642) (lf 134156727763122) (lf 14362280022)) (node (lf 50029859676187) (lf 14564270217) (lf 3309875) (lf 50029859676187)) (node (lf 10773348927599370633250) (lf 16443416725) (lf 3219847) (lf 10773348927599370633250)) (node (lf 1450033) (lf 827491) (lf 126454441230366) (lf 1450033))) (node (node (lf 1466517) (lf 12685107373) (lf 66527500640313) (lf 16241279072)) (node (lf 85837127663781805736280084) (lf 15906480331) (lf 3195205) (lf 85837127663781805736280084)) (node (lf 1384489) (lf 66526963769431) (lf 119856431841296) (lf 1384489)) (node (lf 12550840499) (lf 127008828350631) (lf 14631157850) (lf 12550840499)))) (node (node (node (lf 4764852231) (lf 9002857885867424759956) (lf 1062978719843958954) (lf 12214796342)) (node (lf 47830836371463) (lf 1745097) (lf 3547567) (lf 133056611369066)) (node (lf 87971601793166) (lf 14027399313) (lf 3375457) (lf 87971601793166)) (node (lf 102266259734699) (lf 120410617757850) (lf 128653061865496) (lf 102266259734699))) (node (node (lf 95118293082253) (lf 66524279136281) (lf 7584161841) (lf 15435874371)) (node (lf 101715094462601) (lf 5973352521) (lf 3178789) (lf 101715094462601)) (node (lf 88521357598865) (lf 6241820755) (lf 3424627) (lf 88521357598865)) (node (lf 15906250925) (lf 53332287299617) (lf 133051376877596) (lf 15906250925))) (node (node (lf 97316511015053) (lf 103916399648939) (lf 66528306159701) (lf 15369715802)) (node (lf 50031738740763) (lf 14698520779) (lf 3506487) (lf 50031738740763)) (node (lf 1482925) (lf 1540279456911376406) (lf 3441021) (lf 1482925)) (node (lf 11879702697) (lf 1876195) (lf 10604183582) (lf 11879702697))) (node (node (lf 1728663) (lf 851282596235411612) (lf 1693419987324829752) (lf 15436914790)) (node (lf 103914386186381) (lf 14027432077) (lf 3211591) (lf 103914386186381)) (node (lf 7046766601) (lf 66526963769429) (lf 128652524994576) (lf 7046766601)) (node (lf 133603213631667) (lf 1044962122311188646) (lf 15704899690) (lf 133603213631667)))) (node (node (node (lf 110511187435657) (lf 1396146674501730326) (lf 68727060930637) (lf 119859250413626)) (node (lf 14429659287) (lf 125358554317000) (lf 3277077) (lf 983152)) (node (lf 18144022470681) (lf 63227757764691) (lf 3490145) (lf 18144022470681)) (node (lf 4094009387) (lf 68725987057755) (lf 10201563160) (lf 4094009387))) (node (node (lf 112161730035853) (lf 101717107974297) (lf 64329148424243) (lf 119861129461846)) (node (lf 6789122479188201341064) (lf 14027399367) (lf 3326245) (lf 6789122479188201341064)) (node (lf 10805813401) (lf 7852433429) (lf 3309941) (lf 10805813401)) (node (lf 97318524510375) (lf 1585320401054597152) (lf 100066161770526) (lf 97318524510375))) (node (node (lf 97316510998665) (lf 103366643761306) (lf 112434528969722038816768052) (lf 133055537627226)) (node (lf 12550643867) (lf 128657491853515) (lf 3359035) (lf 12550643867)) (node (lf 1368103) (lf 118761685926086) (lf 83572547584016) (lf 1368103)) (node (lf 11879653521) (lf 1892455) (lf 14362001443) (lf 11879653521))) (node (node (lf 945853788618670228) (lf 1515697) (lf 1711436585126035516) (lf 1876080)) (node (lf 8117288054694580748428) (lf 13624729743) (lf 3277139) (lf 8117288054694580748428)) (node (lf 15637749927) (lf 119311441666201) (lf 9664692240) (lf 15637749927)) (node (lf 7852171315) (lf 66528037642343) (lf 1425532) (lf 7852171315)))) (node (node (node (lf 2885787659) (lf 101717107859607) (lf 130307430383788) (lf 128655343566906)) (node (lf 14429708439) (lf 15503794375) (lf 3244315) (lf 1015928)) (node (lf 53328528793625) (lf 14430150867) (lf 3309923) (lf 53328528793625)) (node (lf 7315267629) (lf 68725987057749) (lf 102265050841116) (lf 7315267629))) (node (node (lf 1215980696489771014) (lf 12416622745) (lf 1666395090623021106) (lf 126458199326806)) (node (lf 7969822190145161576584) (lf 14564335817) (lf 3326247) (lf 7969822190145161576584)) (node (lf 319523) (lf 14832836821) (lf 3424633) (lf 319523)) (node (lf 96768768688294) (lf 133606435250403) (lf 119857371365406) (lf 96768768688294))) (node (node (lf 7674638256168252850312) (lf 33539064438813) (lf 134705476960436) (lf 1876064)) (node (lf 14698143899) (lf 6241787981) (lf 3522875) (lf 14698143899)) (node (lf 127005875314855) (lf 1777753) (lf 100065222246416) (lf 127005875314855)) (node (lf 11289920815357093109794) (lf 6913024071) (lf 917539) (lf 11289920815357093109794))) (node (node (lf 12147990677) (lf 581699) (lf 3227907) (lf 1876088)) (node (lf 8117414157133615890572) (lf 13557612686) (lf 3490135) (lf 8117414157133615890572)) (node (lf 15637881001) (lf 1558296054712647754) (lf 100065759117336) (lf 15637881001)) (node (lf 12416622771) (lf 1925227) (lf 119858981978166) (lf 12416622771))))) (node (node (node (node (lf 2617319431) (lf 16443187381) (lf 129207851638955) (lf 128655075131446)) (node (lf 47830836387863) (lf 696393) (lf 3449251) (lf 15436021862)) (node (lf 1288047087694561294) (lf 53331750363153) (lf 3490139) (lf 1288047087694561294)) (node (lf 129204361732267) (lf 120960977617098) (lf 10201333784) (lf 129204361732267))) (node (node (lf 5033385995) (lf 1515577) (lf 7584194641) (lf 14362001475)) (node (lf 84628054252200188107210760) (lf 5436416071) (lf 3440927) (lf 84628054252200188107210760)) (node (lf 53328528744465) (lf 14698602707) (lf 3457393) (lf 53328528744465)) (node (lf 15906218155) (lf 121510666338508) (lf 126454307012636) (lf 15906218155))) (node (node (lf 95668115996815) (lf 1414163272303001626) (lf 133605831098546) (lf 14362312790)) (node (lf 50031738724379) (lf 15638012041) (lf 3359031) (lf 50031738724379)) (node (lf 1417385) (lf 1761367) (lf 3375485) (lf 1417385)) (node (lf 62125695672337) (lf 860261) (lf 128653464518686) (lf 62125695672337))) (node (node (lf 1728661) (lf 12685107357) (lf 1693419988130267224) (lf 983136)) (node (lf 85837127663781805736280076) (lf 13758980237) (lf 3260741) (lf 85837127663781805736280076)) (node (lf 3825541159) (lf 53332287348761) (lf 9664462864) (lf 3825541159)) (node (lf 133603213615283) (lf 127558852821190) (lf 1425504) (lf 133603213615283)))) (node (node (node (lf 4764917767) (lf 1499191) (lf 129758144315562) (lf 12214829110)) (node (lf 47832447049751) (lf 1745101) (lf 3383707) (lf 15704457322)) (node (lf 87971601760398) (lf 114912656949392) (lf 3408225) (lf 87971601760398)) (node (lf 128654538801323) (lf 1810525) (lf 10201464856) (lf 128654538801323))) (node (node (lf 112710479126669) (lf 66524279021593) (lf 7583965233) (lf 15704342595)) (node (lf 119309428007063) (lf 7047094345) (lf 3195173) (lf 119309428007063)) (node (lf 10805829785) (lf 7852433491) (lf 3473779) (lf 10805829785)) (node (lf 12684992653) (lf 1585320401323098192) (lf 10469965852) (lf 12684992653))) (node (node (lf 114908697059469) (lf 103916399648923) (lf 68727329415253) (lf 126458467762266)) (node (lf 10404369013426366930954) (lf 15772262603) (lf 3522871) (lf 10404369013426366930954)) (node (lf 1876141) (lf 1540278906820018198) (lf 3506557) (lf 1876141)) (node (lf 97318524493969) (lf 1908965) (lf 10604216350) (lf 97318524493969))) (node (node (lf 1466523) (lf 1548473) (lf 1711436585663037532) (lf 15704342629)) (node (lf 103914386137229) (lf 15906611405) (lf 3342663) (lf 103914386137229)) (node (lf 11879653543) (lf 66526963769417) (lf 9664593936) (lf 11879653543)) (node (lf 16308953267) (lf 127558852591782) (lf 1425520) (lf 16308953267)))) (node (node (node (lf 109962438246537) (lf 1396146124410372118) (lf 68727060930605) (lf 12483035194)) (node (lf 118208171548823) (lf 1630279) (lf 3375385) (lf 1015920)) (node (lf 18144022470673) (lf 63228026216531) (lf 3514795) (lf 18144022470673)) (node (lf 3020251149) (lf 53332555816989) (lf 86871887822876) (lf 3020251149))) (node (node (lf 1171471) (lf 12416639145) (lf 1666395641519816786) (lf 14362083414)) (node (lf 7969714099905612644488) (lf 14564270279) (lf 3162407) (lf 7969714099905612644488)) (node (lf 10805813393) (lf 14564368595) (lf 3252619) (lf 10805813393)) (node (lf 97318524510351) (lf 1859683) (lf 102265185058846) (lf 97318524510351))) (node (node (lf 114910844559497) (lf 102816283967642) (lf 112434676543674628493180980) (lf 14630715482)) (node (lf 14698127515) (lf 1679437) (lf 3391803) (lf 14698127515)) (node (lf 10847144904496058220550) (lf 118761685926038) (lf 85771570872336) (lf 10847144904496058220550)) (node (lf 1466419) (lf 57731273482311) (lf 14630469667) (lf 1466419))) (node (node (lf 1220629) (lf 1515681) (lf 3162371) (lf 16241279077)) (node (lf 8117414157133615939732) (lf 13960298694) (lf 3359063) (lf 8117414157133615939732)) (node (lf 12416589993) (lf 119311374647496) (lf 85772107743256) (lf 12416589993)) (node (lf 4094107701) (lf 66528037642313) (lf 102266795671606) (lf 4094107701)))) (node (node (node (lf 1812062219) (lf 101167352135846) (lf 925803) (lf 12483166266)) (node (lf 14429905047) (lf 127008023060679) (lf 3391773) (lf 14429905047)) (node (lf 53328528793617) (lf 133605361361107) (lf 3342691) (lf 53328528793617)) (node (lf 7315365933) (lf 68725987057741) (lf 117658213859356) (lf 7315365933))) (node (node (lf 96217938927759) (lf 12416524441) (lf 133605898215603) (lf 128657222615126)) (node (lf 7969822190145161560200) (lf 15638077641) (lf 3244331) (lf 7969822190145161560200)) (node (lf 352291) (lf 16443449557) (lf 3449251) (lf 352291)) (node (lf 96768768688270) (lf 128658297356515) (lf 10603986974) (lf 96768768688270))) (node (node (lf 7674638256168252833928) (lf 68723570860077) (lf 66528306077785) (lf 15435874400)) (node (lf 14698373275) (lf 5436448781) (lf 3350935) (lf 14698373275)) (node (lf 127005875364007) (lf 53332287348821) (lf 102264245534736) (lf 127005875364007)) (node (lf 102816619602099) (lf 6913024039) (lf 12215238710) (lf 102816619602099))) (node (node (lf 99516339658901) (lf 614467) (lf 3260675) (lf 1876092)) (node (lf 1302559) (lf 1712209) (lf 3539287) (lf 1302559)) (node (lf 15637749897) (lf 1558296054712647706) (lf 102264782405656) (lf 15637749897)) (node (lf 12685058227) (lf 7315742795) (lf 12214599734) (lf 12685058227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10842f580430ad5 0x1a8615e82948d3f 0x1a8e17e82b505f1 0xa6e14d832906a9) (w 0x17ae2f584210bdd 0xd5a251c5530945 0xdc42c546a5812a 0x198c1b8858e8d4f)) (q (w 0x33408146a98d2a 0x1ab603482528d57 0x1abe021830b05f1 0x1a9e34386a70cbd) (w 0x14f2358c6a90842 0x33430b46b38a7e 0x1ade15e83788d6b 0xa5235cc3bd07cd))) (q (q (w 0x14fc28846bb86ea 0xed429ec53d0d7b 0x1712360c46b0d7f 0xfd423346c38842) (w 0x193c066861a8d8b 0x1b26251850c8d8f 0x14e2365c4210b91 0x108434a46cd8aa6)) (q (w 0x13562a984d48d9f 0x15aa368c2490a1a 0x12ca369c6830612 0xa240a284e90a16) (w 0x1b5e210865e8dab 0x7bc0b046d98cc6 0x1b76210863c8db7 0xe1a366c6cd098d)))) (q (q (q (w 0x5d41fd46df85a6 0x1b8e17086a08dc3 0x1ac1ad46e585f6 0x1ba618682948dcf) (w 0x7bc11046eb8616 0x14f423546ed8126 0xbf435182a28ddf 0x1bc621086868547)) (q (w 0x123425546f38d2a 0x1bd60f682208957 0x1bde32983970b55 0x1aaa37cc18b0bbd) (w 0x1a408646fb811e 0x62c2db46fd821e 0x108430f46ff8b66 0x5bc0b147018c36))) (q (q (w 0xed2381c1bf0386 0x1a0a382c309024e 0x412383c41f0846 0x1b9417e4709819a) (w 0x130e2a184c28dcb 0x11c2385c20708b9 0x41a386c45304b6 0x1b8a387c11d010a)) (q (w 0x57c1f44711866e 0x15242a5850e8e27 0x1c5e04b810e8e2b 0x177a38cc0450219) (w 0x123c2a3471b808a 0x1c7628b8514891f 0xeca243c4870995 0x154c28044cb8d92))))) (q (q (q (q (w 0x136a38fc50d0a03 0x152c26b47218916 0x141a391c4a509af 0x14042a347218e42) (w 0x1c9e15082f68e4b 0x131a35dc3730d75 0x75c12344c78aa6 0x1cae24584cc8e53)) (q (w 0x129c396c53f09f5 0x13da398c34d0e5f 0x1cce29c84f78aa6 0x89239ac487094d) (w 0xd94306473782be 0x143239cc5ff0bf6 0x152c2a4473b89ee 0x12a624584a88a93))) (q (q (w 0x5142688545095d 0x122c28a83b289a3 0x1cf602281be8917 0xa2239fc63b02a5) (w 0x19fc0a9474189c6 0x51424284b48cff 0x9540378250890b 0x103a3a1c185096b)) (q (w 0x11408847458316 0x1d261de840a8e8f 0x140a3a5c0dd0215 0x1d3e27c874d8a96) (w 0x41a3a8c3bd088d 0x107c2e347538e62 0x57c0e147558b92 0xf341e984408eaf)))) (q (q (q (w 0x61c20d840c8eb3 0x1084345440d859e 0x30c2d3475b8846 0x8823aec61b0b8a) (w 0xb84187475f83d6 0x1d8617d82fd057a 0x17b2244c4890a4d 0x17ca293c5ef083e)) (q (w 0x19222f6c5e306ca 0x1d8e2d186690736 0x1d961e882eb0839 0x1d9e146828f061d) (w 0x1da60a3814d0481 0x1364296c53f0a59 0xb5617082d48a7f 0x1322170c5530a51))) (q (q (w 0x123c29445538a96 0x14a6068810a891f 0x14ea3b5c2ff05f5 0x150c23b453b8a92) (w 0x51400184ad0edb 0x1136226846a8edf 0x17323b8c37108d5 0x152c29547738896)) (q (w 0x1dd616280168a57 0xa3b9c7730b9d 0x10ea23bc47908ee 0x1b3423644798896) (w 0x6840c846cd842a 0x123624684dc8eef 0xf0226ec22d0ee1 0x13542a343c1879a)))))) (q (q (q (q (q (w 0x1de616982fc8ee3 0x6fa3bdc53d08d9 0x76c21e477d8316 0x37c193838c8eff) (w 0x1e0e06f83888f03 0x1e160d181a9037d 0x91a0b7c16f037d 0x150c278478783b6)) (q (w 0x1e261f9846c89e3 0xbf23c5c3250719 0xcf414a478d8542 0x1e4615b83568f1f) (w 0xd623c9c2e30711 0xb1414a47118e22 0x154c2814795867e 0x1e5e1b5846a8aa7))) (q (q (w 0xbf23ccc16107d1 0x1db4271479b808a 0x1dba3b6c2890006 0x82422e41d983b2) (w 0x18d4063859e8edf 0xefe1e683be8f3b 0xd5a3cfc3090769 0xd0422047a1864a)) (q (w 0xc7e18f83890f47 0xd6a3d2c2d305ed 0x1b241d847918f22 0x1e4e3c9838c8f4f) (w 0x111a3d4c0870205 0xf941e047ab83da 0x1ebe0f082208f5b 0x84a3d8c54b0949)))) (q (q (q (w 0xc5c0ed837f0aa6 0x84c39a81068aa7 0x1ed615d80188f67 0x1ede1a6873b0769) (w 0x1aac281c7b10a05 0xed23d8c0cd0702 0x1eee08287b98d92 0x11b23dec0c30205)) (q (w 0x1afe1fa83710d7e 0x1cc23dfc1290df9 0x1f063d4808706ce 0xe023e1c2a106b5) (w 0x5bc0e147c5872a 0xdfc38f83b082df 0x120c26f84f28e3f 0x43a3e3c0030596))) (q (q (w 0x1f26020812d825a 0x13f23e5c0d30219 0x1cd4109472b8e56 0x13ec35e83b08f9b) (w 0xd2c397810689f7 0x1ee63dc81028d7b 0x23c398c7310205 0x1f4608e857a8f9f)) (q (w 0xd5a275c4eb0511 0x1ac1ab47d3813e 0x1f5e38a846e8fab 0x133a27ec51709f9) (w 0x153c23a44cf89c2 0x91a28ac5150a2e 0xf641a647d984c2 0xfec36d83e88fb7))))) (q (q (q (q (w 0x10741de86db828e 0xef422385e9051e 0x7c40c647dd8bd6 0x17ac1de84470822) (w 0x1f7414a82e50836 0x23c08147dd8bd2 0x146c2a184e28fbf 0x142c29a44e38512)) (q (w 0x1f86144845709d2 0x1f8e288872d0695 0xb9420d818d0821 0x1b841f8441b852a) (w 0x82412946e187ce 0x1c4039844308ba 0x17a41de87dd0836 0x106e3ee83230bd6))) (q (q (w 0x27404a87d10b65 0xd3439d83ae8fa3 0x13a627482888e77 0x1104223820108b9) (w 0x1f7629e84668403 0x141a3f2c0950af5 0x23c10945078a2e 0x1fa613382528fcf)) (q (w 0x6323f5c40705f9 0x1b6e2f481f10db6 0x1d223f6c2a106a9 0x106c1de84470db6) (w 0x5cc00c46db8bd6 0x116e1e9845a8fdf 0x1172385c3d30e15 0xf3c1fd445d87a6)))) (q (q (q (w 0xf461e8841c87f7 0x1dba20ec3d30f29 0x4fc0c1476f8682 0xfe61e383f88307) (w 0xb2a22bc3cb08ad 0xf2c22a42cb84fe 0x7760a081dc88ab 0x55a18cc2810631)) (q (w 0x9f414c4157827a 0xee60a183b88533 0x1f1a0a1c1430775 0x46c35543bb84fe) (w 0x120624080028f2b 0xa241c4830005 0x11f4001447b88f6 0xe23f800288fb))) (q (q (w 0x51223fc4ad0289 0x12c40a244ad895e 0x5162598144895f 0xa22258c4e50511) (w 0x152c24f428989ce 0x126628b8498893f 0x126a250c5170941 0x150c28d449b89c2)) (q (w 0x12de2a184b68967 0x12b223dc54508f5 0x151425844ad8a8a 0x11f629b847c8963) (w 0xa257c537095d 0x148c14440038a46 0x120628584808513 0x12f2270c50b09d1))))))) (q (q (q (q (q (q (w 0x137c26044bd89be 0x120e26f84828983 0x50a1dcc2830771 0xf141dc41438506) (w 0x50e1e281428773 0x1dba1e1c3cd0785 0x4743e044df87a6 0xda41b084e089cb)) (q (w 0x13a614b82f689cf 0x63a285c0c70fb1 0x63e12b82530346 0xd2a262c4810989) (w 0x11b228bc46b0e66 0x3143ef451b8d66 0x14de19c87a28a47 0xcee221833b088d))) (q (q (w 0xe022a1c5030705 0xe6c06384750e4a 0xc44222454584c2 0x1c96392837e8a97) (w 0x145a399c42508d1 0x1c9423945178112 0xdfa392c261018e 0x1dbe239850b086a)) (q (w 0xf423d1c4130811 0x1f1e20887c1834e 0x8b428b47d98812 0x21c08d86bc8a2f) (w 0xf7421b47f186d6 0x1fd6169838a8fe7 0x1c9216dc2db0775 0x105436a47258736)))) (q (q (q (w 0x13bc14c46d5882e 0x1f6616987d88fef 0x1dba3fcc31106ad 0x14123b7c39b018e) (w 0x5541f447fb8a5a 0xc441be47fd87e6 0x20062a4846e8fff 0x200e1ac806d06a9)) (q (w 0x802402c3c307cd 0xef42044807877a 0x11b40fc84569013 0x35c1c4445788ce) (w 0x110c03984409017 0xec2407c449101b 0x1b6a38ac4730e2a 0x20462f48807051a))) (q (q (w 0xa7c35c82c306a9 0xa2c1e8429f8db6 0x2024208841b034e 0xae41f44355877a) (w 0x1f8c1d842b987e2 0x1b6e104845c8837 0x95a3f1c4cb0205 0x1c41c5481383e2)) (q (w 0x205e0378220902b 0xd5440882c90ffd 0x20460f6821e8fff 0x20661d283a30529) (w 0x102420882ef0f81 0x12bc25f81828f83 0x98428a83b2895f 0xba435044bf8742))))) (q (q (q (q (w 0x20541c34515867a 0x206e25c81568d43 0x207608e80870f6d 0x94240fc1eb0449) (w 0x40a0c4c1ed0312 0xb941c34821810a 0xba414a482385de 0x138e2718142904b)) (q (w 0x50e0a184b308fd 0x1dba23fc2c909d1 0x4a4086476f84c2 0x11fc1be48278082) (w 0x11fe27b85010692 0xf9a414c7c10d41 0x1f44087482b8542 0x49c2d9855b0082))) (q (q (w 0x1b7a3e8c113023a 0xb34350482d866e 0x13bc1428298905f 0x3c01384830776) (w 0xd2c1a4837d06fe 0x20c60d3818c850b 0x200a419c09d0b65 0x13c416548038542)) (q (w 0xf0420444f18e82 0x20de01680f2906b 0x20a2013c02709e1 0x20641c544f185a6) (w 0x20c08388329053 0x14041be831106b6 0xec428c850d0956 0xdc35d857b0fa2)))) (q (q (q (w 0x1c9c17d82c9059e 0x1f461ae85e90542 0xd2c1a4800f0531 0x119c212846e801f) (w 0xc5c14248338896 0xb241ea8834850b 0x20b619e882c906b 0x14442a486b31065)) (q (w 0x200a41cc3af0a1e 0x20c08347d18fa2 0x20f641c85f49077 0x17bc2f9880306ba) (w 0x17942f887d105fe 0x1f941ac47d18bce 0x17aa3f2c35d06e2 0x1f9441c47d18fa2))) (q (q (w 0xa842f985f10bce 0x1f44169872705fe 0x1b43f647e58bde 0x1f963f285f48fdb) (w 0x10440d387810319 0x1f941e082d30812 0x20cc2fa41a78fa2 0x11fc29c85470bde)) (q (w 0x109c3eb447f862e 0x16cc2cc81190762 0x156c35080411032 0x17a422588390612) (w 0x1b7a2adc2f90be2 0x17ba2f4c2d3102a 0xbdc14e85f50ab6 0x17c423f85e505a6)))))) (q (q (q (q (q (w 0xbfc41e447f8bc6 0x17ac2f8847f0bde 0x17cc2f381a70bda 0x11fe2258472834f) (w 0xec22adc2c30dc1 0x69c293453d8a7a 0x11bc29d8466834f 0x112c41c84270856)) (q (w 0x17ce04781068a77 0xc5c142883506f9 0x1e0628084f707fa 0x11523e8c2c905f1) (w 0x1e3a22ac4e10a6a 0x203c23747d785c6 0x151c1d784270fcb 0xef43a685010a1e))) (q (q (w 0x149c2fa85ef0ffe 0x149c16983548bdf 0x179c0d385ef0bca 0xca414f43558bd6) (w 0xca43e9429f8a4e 0xcac06f838c8bdf 0x17ac14f85ec8fa7 0x69e2f381a706aa)) (q (w 0xdda14fc2cf05ed 0x4221aac28b051e 0x17b606683810a06 0x143427b85010509) (w 0x109c23a42858762 0xec43c0850c8fff 0x14d627085348f03 0x149a407c2970ed5)))) (q (q (q (w 0xe542f2838f0bd2 0x69e2fa85e7034e 0x202a2f2c38f0bd1 0x1a43e145e78656) (w 0x156c1f345f580e2 0x1f763ee83b48ab7 0xd2a405c4fd0a61 0xc5c1a44815862e)) (q (w 0x94c03280f69067 0x20e60f88252906b 0x3ca41ec09b0215 0x1c84124483f84d2) (w 0x210e04287b29083 0x21161d081250e29 0xca423c041021d 0x31c1bf42e785ce))) (q (q (w 0x212e1de86e09093 0x18123ffc7ff0765 0x1114305484d8842 0x25e04b857c909f) (w 0x17f2428c18b04ad 0x25a069c59b01a6 0x25e306873906e2 0x702429c3bd0821)) (q (w 0x4c4087485583a2 0x215e2ae871b00d2 0x34e1d0839501a5 0x1ce440387810c15) (w 0x1d9c18782eb0bf6 0x181417c86a30f1a 0x180c20f86070842 0x12438d85d10bf2))))) (q (q (q (q (w 0xdfc18883810592 0x140406080dd0bfa 0x182418483b30a1a 0x17fc30780d310ae) (w 0x166c09285fe8093 0x12642b804901a2 0x34e224844b109d 0x94c2fb8261108a)) (q (w 0x183c139806d00d6 0x166c098855d0c1a 0x17fc04b810d0256 0x12638d80490222) (w 0x120a04bc41f0c11 0x7e4239471b8192 0x112c0f8860a8ecf 0x95412b825908e6))) (q (q (w 0x30437c850f0a92 0xb243e280cd0bee 0xb4c2fe850d0a02 0x6fa37cc0490b6a) (w 0x1be430747818086 0x32c24046f98c1a 0x215e16786ae909f 0x216612a81ff04ad)) (q (w 0x201242dc60302a5 0x181c21186050bce 0x17f42cd82f705a6 0xadc16183950742) (w 0x2016307838f057a 0xc2442ec6f9075d 0xbdc2ef80430aba 0xaf41ae82fb0c12)))) (q (q (q (w 0x181a402c2b7100a 0x17fc4028097812e 0x217e1cb871e900b 0xcde19f83370881) (w 0x183c3cf83950df1 0x17f417b835d0bfe 0x1be630480970f4a 0x16d437c811f0bfd)) (q (w 0x10c2ef46f98092 0x1be617d86f90aba 0xcda12ac18b04a9 0xdc3724861877a) (w 0x1d1425585f70e12 0x47c3cf85df0a32 0xbac18586090aba 0xd7430182950dc6))) (q (q (w 0x1242da86f9100a 0x177c021830e85d7 0xe5442e46e385fa 0xa3c371860f06ba) (w 0xbfc40285ff05d6 0x14542f442eb8df2 0x17f2371c6030df2 0xbae04b86e305d6)) (q (w 0x1b8e20883e50385 0xdda37cc395075d 0xe5429d474590c2 0x182c306860f10bb) (w 0x108430282a10e8a 0xbac402835d0c12 0x17f441683768e8b 0x1b7a431c8050e8a)))))))) (q (q (q (q (q (q (q (w 0xa841a883c10f82 0x17f416982eb10c6 0xcac41142eb8e8a 0x182421086051012) (w 0xb4c416829505d6 0x201430187450bfa 0x1ddc0e142eb8bfe 0x21c3a947458382)) (q (w 0xbae17580968ea7 0xbea3bbc0490b69 0x79c1284805808a 0x115e29a84569047) (w 0x216a29ac1d10bbd 0x3f22efc26b04d2 0x1f1a031c0f900c6 0x11ba3e3c809077a))) (q (q (w 0x56c0de445f88be 0x3dc0d7803290c7 0x8fc42d41af81ea 0xa7414a4865847a) (w 0x21a6092859690cf 0x1b32435c1db0871 0xf9c1f883f302aa 0xa5419e838890db)) (q (w 0xd6c1ab82b70f26 0xe2c19c882490df 0xad615a8339871a 0x1e6c16ac2d505f5) (w 0x1c4638882fa904b 0x1d2a3b0c2a10ec1 0xc94223474b813a 0x21ce1f283be90e3)))) (q (q (q (w 0x58243ac15f0445 0x5861f383f102ea 0xf9e20888310811 0xbe2418c09d0215) (w 0x58215ac2fd056a 0x14fc21d41618542 0x21de0ed843a8a7f 0x84243cc2e9061d)) (q (w 0x20ac336487b83b6 0x1f0a1e7c3cd079e 0x1c46150878d0e22 0x1a4a1f7c2a107dd) (w 0xcf41ab482b8612 0xbfc3e8487d863a 0x21fe035821e8fa3 0x1b422248818446))) (q (q (w 0x102c17284109107 0x221e047834a910b 0x1eca444c3a10761 0x7442b8488b811e) (w 0x170c3a18152911b 0x223e2e181528e87 0x1c2a448c3950915 0x1c92449c4430676)) (q (w 0x11aa392c3170896 0x1bc41e453d8a7a 0xef41f44895844a 0x5dc0b881bc912f) (w 0x226614b83f082ef 0x226e1ca83970b61 0x1afa42fc0c710bd 0x20c235fc1270612))))) (q (q (q (q (w 0xe8432c483181a2 0x15c244dc89b0b42 0x94a44ec5750896 0x13ec40a489f80d6) (w 0x174176803489f7 0xbc401942ed80b2 0x1042450c0f301ee 0x11242a548a38316)) (q (w 0x1d8e44d87628a97 0x37c1c6807304a5 0x229e00a80b6914b 0xfea454c1870b65) (w 0xe542de48ab8586 0x10843e185c4915b 0xadc35c48af8b92 0xda401342c38586))) (q (q (w 0xd241be837f06c2 0x11bc2a384f70a02 0x16f407d85970736 0x17042dc832b00e2) (w 0x117410483110b76 0x804033880d0892 0x104c17782f30b9e 0xa3c16b82cf1012)) (q (w 0x17341de83fd0b86 0x6c407d8596804f 0x104c1e885450366 0xfec3cc42cf8b9e) (w 0x7021a4c147030e 0x6340ad83e902f2 0xb3c3a48349111e 0x7c40f7806f0b6e)))) (q (q (q (w 0x16f43e382c905ea 0x110436f8459068a 0xa5429b833b0646 0x170c150829d004e) (w 0x223a013c297077a 0xdac28b418d9152 0xfec14587c6859f 0xef41f88175080a)) (q (w 0x16fa191c0270d72 0x16fa1b0c37d072a 0x1414359846706ca 0xca42de85bb06c2) (w 0x8042e783110656 0x20342e6844908b2 0x1ae41f983bd0b86 0xc8c40482c9004e))) (q (q (w 0xef41f88175031a 0x212a0c6c0270d72 0x170c0398201051a 0xf42013c3bd004e) (w 0x110c19d845d029a 0x6342058885004e 0xb4c17c4027877a 0xd941b58586831b)) (q (w 0x164c1b386668647 0xdc42c143238646 0xdc42bc43618c6e 0xdf604d889486d3) (w 0xc8e19183610c89 0x223a1b0c48f08e1 0x172a202c26b04d2 0x202c21e4517804e)))))) (q (q (q (q (q (w 0x70229bc317102a 0x20820bac17902ea 0x56c0a94545822a 0x1d8a2e1c3cd077e) (w 0x13ca3ccc38f0712 0xaec00b48098982 0xdda410c359017a 0x21842ad820106a2)) (q (w 0x216a1a8c3bd0586 0x832425c1d303aa 0x11cc03b81d70892 0x135c2a480e5048e) (w 0x219203bc261093e 0x1d64100485b8472 0x11561e584548403 0x1b523acc3671039))) (q (q (w 0x11441243c98792 0x11f4248803c8dab 0x19a408c85b0807b 0xcec22e84428923) (w 0x1f406888a0903b 0x8240a9407d84d2 0x219616982b4904b 0x225611b823302a5)) (q (w 0x167c31b84bf0c8d 0x22c6068883c9153 0x22ce04d81ef0449 0xfea412c7851049) (w 0x1a7215cc3e90572 0x20f245ac68907ea 0xbea41ec09b102e 0x98423f48b78086)))) (q (q (q (w 0x102c44283d09173 0x1a141fa8698910b 0x7240e6815287eb 0x22f633e81529177) (w 0x26c3a3809b102d 0x192440a8636902f 0x191a460c665117f 0x12d2461c6430896)) (q (w 0x98c0a948c58316 0x7b444948c784ca 0x232e1e688949193 0x54a466c3cd02a5) (w 0x112c34941df83be 0x112c30648cf8d2e 0xd6c15b878e91a3 0x202c21d48d386ae))) (q (q (w 0x235603482569017 0x235e44281ad0815 0x11fa46cc09f0441 0x152c23948db891e) (w 0x218c2d9454b86fe 0x1d5421086ff0b8a 0x218a2d9c2710b92 0x90c2d948dd839a)) (q (w 0x90e1328263111e 0x16ce2e580270b8d 0x1b3246fc18b11b9 0x1b36116836b0112) (w 0x10e2470c1db0425 0x16240a9436186c2 0xc4429f824a8b13 0xe1e1c583870182))))) (q (q (q (q (w 0x207229fc67102a5 0x239611b88e3919a 0x239e04780850b05 0x23a609281230aa9) (w 0x17ea475c0c50b39 0x239e473857d010e 0x46e08d811d0acd 0x54a476c65d02a5)) (q (w 0xc9443748ef8cda 0x23c620381be90df 0x91412380250305 0x7bc4418220804b) (w 0x220e035888291e7 0xe9a179c2f307a1 0x23d607b80f3005e 0x6f243bc31710ed))) (q (q (w 0xe0210cc2510432 0x114c0a148419082 0x231430941438896 0x11d40ce814291ef) (w 0xe74270414388e6 0x106620c8474833b 0xe5420482d30c69 0x108432044138826)) (q (w 0xdbc22584e291f3 0xdb6236846906da 0x102c44281b10969 0x23ee2f184e38316) (w 0x23f61cf839d09d5 0x221247fc15f1101 0x9140c989018302 0x21fc43a4025804a)))) (q (q (q (w 0x6761cf819c9207 0x112c23f841308e1 0x241620f86408827 0x57c15c817d1205) (w 0xc0421847138e26 0x47c2dd490386da 0x241e02180450ac6 0x5d61f481750571)) (q (w 0x16ec10580b911cd 0x43c221881d1126 0x190c04181d706a2 0x17ec43d82150422) (w 0x241c0ba815502be 0x18f41db863b0226 0x18fc263863711f2 0x82e32085e3083e))) (q (q (w 0x1f0435087090c69 0xdc02282f50b76 0x23e431e83f102ea 0x22c4274351876e) (w 0x1d1c1ca85bb06fe 0xc4419580710c6a 0x190c04181d7088e 0x17ec43d82150422)) (q (w 0x82c1a8815502be 0x128c31b85d50c4e 0x147431f8501098e 0x191c2f1841f0772) (w 0xedc47c863d0c82 0x190c104880c8417 0x940da81db04f6 0x64c12f88850e7e))))))) (q (q (q (q (q (q (w 0x17ec1158229090a 0x241c0ba815b02be 0x18dc2ea86390226 0x178c31f86470c8a) (w 0x147c26083b70c7a 0x1f0611388f90772 0xcac13d81350f39 0x190c40684470412)) (q (w 0x6d40eb81db0492 0x221439f80250302 0x12142c1819304be 0x17ec1158229045a) (w 0x1f041a8815b02be 0x147c260820b044e 0x107c31f83b90bc6 0x175431c84a309aa))) (q (q (w 0x190447c863d076e 0xdb2012c6470c8a 0xeba0c9c903082a 0x10940ce820b88be) (w 0x14740c983f70856 0x14e42a3841f0772 0x1914012850d0a4a 0x189c31c88f90c6e)) (q (w 0x10c20c9c6470c82 0x11c40ce8461060a 0x67612f841708ea 0xc1611582290909) (w 0x17ec1a8c8ff0bc5 0x147428f819d060a 0x175431c86270772 0x191c31b88f90c7a)))) (q (q (q (w 0x151c29286450c82 0x107c0c98227004a 0x23ec31f41938c82 0x24140c98613076e) (w 0x112440688c28327 0x19141db8469033b 0x215c3ec8634860b 0x71c0a18563072a)) (q (w 0xc140b584850336 0x9429c85470e1a 0x178c28f84e30c26 0x10a4216863f0772) (w 0xedc2ea8639083e 0x1904323863711f2 0x18fa012c1930c8a 0x20c0814143883e))) (q (q (w 0xe542f4863482d7 0x1a44284193871e 0x71e0c0824a8337 0xc1632188c310d5) (w 0x18f21b6c32b0f05 0x1faa1a8c42106a2 0xfc08643e587ca 0x105642b87d887ef)) (q (w 0x70220bc4b702ad 0x179c2cf445f8086 0xe3c1ca83a10c6a 0x104c12c827a88c3) (w 0x89c2c1863f0272 0x151c43d84dd083e 0x14cc17084cf0a72 0x9432188c3060a))))) (q (q (q (q (w 0x104e32386450c6e 0x1e7406688270b75 0xb2431a88410182 0x6fc3e387d90302) (w 0x191c230804310ae 0x1c4c2fd84130c6e 0x1cfa25bc45f02aa 0x7f40378065106e)) (q (w 0x167c09b827b1126 0x12dc323825904c2 0x1c4c2fd841302b6 0x50c209c45f02aa) (w 0x184c2718142896f 0x1bf42dd44b7896e 0x13060898907023e 0x18d228fc3950765))) (q (q (w 0xc1427885311122 0x10c2292c647004a 0xfc41f982f50f46 0x11ba0bac17507d2) (w 0x75c22184490e66 0x67423942118422 0x167a0cec6450c8e 0x964130827b026a)) (q (w 0x89c1168583033a 0x1acc0ba81550422 0x144426784890a92 0xecc28c85130a1e) (w 0x191c260852508c2 0xc2438985fb0c8a 0x108431e84b70ac6 0x18fc27186130c6e)))) (q (q (q (w 0x235c0a14175883e 0x5d40e682b9036a 0x6fa0bac4210c7a 0x676021885507ca) (w 0x62c46f88c70969 0xf960ce81748423 0xe1a1f9c8951101 0x1c241d98635071e)) (q (w 0x14cc29884ab0e3a 0xfcc2fd830503b6 0xdc02289070b76 0x7040c08187080e) (w 0x18dc012863b037a 0x184c32186451186 0x11941e48430870f 0xecc1da839d06de))) (q (q (w 0x21ec11582290982 0x14c426784890e3a 0x17ec18285330a5e 0x189c1c3815502be) (w 0x191432380250baa 0x84430983bd0c86 0x158c31b83090c76 0xdbe0a1817507ca)) (q (w 0x14c438e81930765 0xd442fd84c1060a 0x191c31b8309004a 0x7442b182750c8a) (w 0x5d413888f7077a 0x5d636e814306de 0xecc28785490fc9 0x10a4260852508c2)))))) (q (q (q (q (q (w 0x17ec2b183090c8e 0x191431b87130826 0x5d40e282110c26 0x89c43d41938c76) (w 0x4d4267825904f6 0x76c191853306c2 0x17ec45487dd060a 0x158c0aa815f0982)) (q (w 0x10bc216819d070e 0x191c31b80250852 0x18ec0e282110c26 0x19141de88c30c86) (w 0x1b740a181750326 0x11da012c6410bc6 0x3043a341438192 0x15243a6854a82eb))) (q (q (w 0x676184851e8327 0xcd400482ad0ed9 0xecc23982df0036 0x39408281030762) (w 0x12a438e854701ce 0x91c26d84d50942 0x2613080c30742 0x6e06683950fc5)) (q (w 0x2d2072c1ab01e5 0xbe20e2c0b90eea 0xee2108c6a310f2 0x239c2dd42ad8966) (w 0xe54066819285bf 0x103a182c0cd0e52 0x22020d6c1a1035a 0xb0405b435182b2)))) (q (q (q (w 0xdbe3ad868086c3 0x13140ee43878e0e 0x11f424e80ce873b 0x9f4140834e819f) (w 0xf260e081a684fb 0x1b0a1cec1410739 0x9e3aa85c9004e 0xf9604787cd0fbd)) (q (w 0x194a1f9c39508e5 0x12ac2f94413883e 0x10b616380168853 0xec418483650d29) (w 0xe5427d442f8766 0x11860e581be8863 0xd1c47380890af1 0x148c1cb87a688cb))) (q (q (w 0x122633c815288fb 0x12762ba83950ac9 0x119a250c8ad0b9d 0x1621e3c3cb078e) (w 0xef429343cb8026 0x3342fb44b38bd6 0x13061a080f6896f 0x94a262c06b0169)) (q (w 0xe5432841e783ce 0x134411845138d22 0x2054080837e89a3 0x4642ce4101862e) (w 0x46408f85568a3f 0x124624885ce8a47 0x148e29188690ab1 0x168a292c11f0ad1))))) (q (q (q (q (w 0x46423e4117822e 0x47408c857688fb 0x15e409185968a5f 0x19d40a9452f8a5e) (w 0x195c06686228a97 0x160e32681528ac7 0x54a2eac3710c45 0x49c2ab45698ad2)) (q (w 0x15fa2f1c8e90aee 0x74c2a545d58baa 0x47c09385788bf7 0x156408e85548c6b) (w 0x48c2d545598c6a 0x12940b546398b1e 0x1de06180770442 0x5ae09b81d304f5))) (q (q (w 0xf9a31dc2690911 0x9a42c143e785a6 0x1cbc355458384d6 0xe54142470d902a) (w 0x1a242ec862d0d0a 0x10c434947298c9e 0x1c7a399c6970ca6 0x9ac0b54775819a)) (q (w 0x1e762ad835882d7 0x1f0c15083cf087e 0xa3c1bc443f87aa 0x1f0611988e48f47) (w 0x1e7236ec6dd0c81 0x1fb23cec2a1079e 0xf5415083cf0ab6 0x1e761ea879c8ab7)))) (q (q (q (w 0x1b4c2b7889d0d89 0x4dc13d47cd8ae6 0xa841ac47dd84ce 0xd6c15b83788fcb) (w 0x1afc2af435b86ae 0xde6311861b0c3e 0x23223f5c2a10dc9 0x14ba0c4c189077e)) (q (w 0x16aa3f6c58904d2 0x18c42ee86730012 0x1eba40ac6970c3e 0x26441047af8126) (w 0x19ac00485a69043 0x186c34485d90c5a 0x1ef435585a0904f 0x5740bc83e89083))) (q (q (w 0x5e62d2815282bb 0x213e2c783670c81 0x621bcc3790afd 0x6602c805b0582) (w 0x11920d9c1b305e5 0x7542fd42f3841e 0x17ee33688ba88cb 0x2203ec14d00f9)) (q (w 0x5040ec40098232 0x5361e384568283 0x1f2a0ecc3bd0881 0x4ac03e44578256) (w 0x19b618487cc80fb 0x1a5432088cf0f2d 0xe5c2ab47978b1e 0xf5c21b47cb8aca))))))))) (q (q (q (q (q (q (q (q (w 0xb84359883308ce 0xc5c2a3854d09ee 0x10de04387bc87af 0x153613282631179) (w 0x1f3613282630911 0x189a42ac26904f5 0x10c42e7427d84fa 0x1cca434c5bd0b7e)) (q (w 0x143446083b50cda 0x129c25186b30e5a 0x41c43485ca8cdb 0x112c1fa466d8cda) (w 0x1b04359846d116a 0xfd63cf83090a22 0x1ca2360c15f0571 0x22e430f48698842))) (q (q (w 0x21a434986970b56 0x1d8c1d8850f0a92 0x163c043873290d7 0x21ac09588690b92) (w 0x1cce36e83230226 0x184e30983650c2d 0x1b72435c86b0db9 0x168a36ec86b06ca)) (q (w 0x199432486170e4a 0x18de36e86690c6e 0xf041fe84f10e65 0x9940c588848dbb) (w 0x172421b85aa8e4b 0x10842a547338b1e 0x178c278863690d7 0x178e1fe83c10db2)))) (q (q (q (w 0x148c2b381170b7d 0x152c21088ee822f 0x1722448c23710f3 0x1a5c30f85ab00ee) (w 0x169c21b85c480ef 0x186e31e861b0b16 0x1cce32087330c3d 0x188c2d784370b99)) (q (w 0x191a21bc6450b26 0x15b2322c66906ca 0xe541d846478612 0x168a454c653112b) (w 0x156c3ce48ad822a 0x98406182468ab7 0x1fe61ae87f88f3b 0xd4245ac39b1171))) (q (q (w 0x1b0c2e44351846e 0x22f41b288ec8d87 0xdc3bc473f8e7e 0xa5c255864f020e) (w 0x1ee43ac8519019a 0x15ac36980870e0a 0x18f42c585c50cbe 0xdc432463d8842)) (q (w 0x1e5408380c10ca6 0x1c1604386750f52 0x1e56188838f0dbd 0x1a5432083650cc5) (w 0x22e630986228f53 0x9ea45ec11f0f3d 0x1a444f48c383aa 0x9dc0f58221113f))))) (q (q (q (q (w 0x235c13d48c984e6 0x23241c387250316 0xe1a392c1a70782 0x69c392826f118a) (w 0x98c13288e28e4b 0x1bd440881590d5a 0x6243e046ad83da 0x1c940f686ad04de)) (q (w 0x61410c4189834e 0x23fc13a826f1196 0x6260d381890e26 0x7b608e86350aa9) (w 0x8660da8885070d 0xf040d381c90446 0x86410f463580d6 0xf040d381c90c6a))) (q (q (w 0x78c43585fa8433 0x1da0f1c1cd0392 0x3cc0f687630c7a 0x1bb40348061004e) (w 0xa8c04d82d305ce 0x74413c83650e02 0x23340dc8221004a 0x78c10f81b5110a)) (q (w 0x7241c381890432 0x1de37981a7039a 0x86403b81e311b1 0x4d431b4077834e) (w 0x13c437981130dba 0x26e1e083870e0e 0x3ec0c381b30815 0xd6c149887d02a6)))) (q (q (q (w 0x108440a40fb8276 0x3ec09a813b904e 0x19403781e1115e 0xe1c40b806b00e6) (w 0x1dc13d81130136 0xf040d3818906a2 0x4ec36140fb83ae 0x75c07d81370262)) (q (w 0x62403b827b0226 0x9ec46c809a81f7 0x26e07d818900ee 0x1f6c23340fb83de) (w 0x1c1425386b30e5a 0x11242c786830ade 0x23cc37680270c7a 0xd941c38701102e))) (q (q (w 0x9ec08981a70312 0x884041809b00ee 0x2364379802501f6 0x1b1439940fb81f6) (w 0x12ac359861b086e 0x1e641d885190a22 0x23cc03680690892 0x7bc11081390646)) (q (w 0x26c07d81370262 0x62403b827b0226 0x1de04d81ef11b2 0x1a4c1ca83170ee9) (w 0x21a431b85830d2e 0x1c1c41e84f10d86 0x9cc1b28701070e 0x1bcc1e08351004a)))))) (q (q (q (q (q (w 0x9ac13485688137 0x20f43618117023e 0x9cc0c483510136 0x18f204dc1a700ee) (w 0x16aa07dc3870dda 0xa3c1a28069035e 0x137c22e8221108a 0x23cc0f784490412)) (q (w 0x1c0407d86970ade 0xd94139883d04b2 0x62403b809b004a 0x14940a940fb8de6) (w 0x156209dc159080a 0x26c41e80fb0dda 0x193a04dc07704e6 0x1bc1c783950712))) (q (q (w 0x1a1446c853b00e6 0x3ee04d84210d12 0xdc441084210b15 0xd4413980fb06ba) (w 0x3ee0d380770136 0x20540dac26b02a5 0x172446c81d703fe 0x26c41e80fb0cea)) (q (w 0x6241a8807704e6 0x236207dc6f3034e 0x3ee04d80fb03de 0x9a404c813b0445) (w 0x3ec08b855904d6 0x9cc0d3809b107a 0xf5c1f9409980ee 0x1a5c46786930ca6)))) (q (q (q (w 0x1c1c27888690e52 0xf0412c8365070e 0x26e01280770de6 0x23cc02183d31049) (w 0x26404d888102b2 0x21e204dc1a700ee 0x23640ff80430f0a 0x26404d888102b2)) (q (w 0x1a3a04cc1a700ee 0x1ebc43c409b883e 0x10842d540fb8fda 0x46407d826b0b4e) (w 0x9cc41e86c3023a 0x69c1a8809900ee 0x23fc0d340778db2 0x21c2c7407780ee))) (q (q (w 0x1564361863d0cda 0x178c0df88b1006e 0xde41c384f1030e 0xc8c0128277044e) (w 0x8cc44883c10472 0x1dc0c481a704ea 0xe1c0c387808133 0x8cc0d388910132)) (q (w 0x146a04cc07704ea 0x1d4c25380fb87b2 0x1a0c2b7858f0e0a 0x1142ac80270c7a) (w 0x61c0df8379006e 0x7bc3e08893077e 0x8e4012832304ea 0x69c0c48077044e))))) (q (q (q (q (w 0xefc0c381bf0086 0x2640f788930f82 0x26603b8275034e 0x162c2b5812707e9) (w 0x1c74454413b8842 0x103409385410fb2 0x15bc2a5858f08d6 0xf0409d8697119e)) (q (w 0x6fc0c388788277 0xe1c358813b0086 0x9d41198227034e 0x4ee03b82370472) (w 0x27c222833f06b5 0x27e19485ef03de 0x1dc11c80990276 0x6fc0d280188133))) (q (q (w 0x26604c86f28277 0x112429787990a79 0x1a4030888301e6 0xdf4112832300da) (w 0x9dc11381ef013e 0xf0c0d2826f0472 0x57c0de88cb030e 0x69c04c86c104ea)) (q (w 0x1a5204fc077046e 0x61c04f81898136 0x57c36081bd1196 0x8dc13a81a70132) (w 0x27e36c809980ee 0x61c0dcc41f0cc1 0x23b404f815f037a 0x9d411b80990cc6)))) (q (q (q (w 0x1de0d380770466 0x44204cc03f0259 0x7ac129409f8082 0xc441c7841a825b) (w 0x2d20f0c38d0716 0x920f1c07b0266 0x7b61ae836506ae 0x4cc07942198622)) (q (w 0x8961b280248447 0x98411cc44b0e29 0x1bc038844684ef 0xa4e17286a084f3) (w 0xb7a172c15507d9 0x3341bf42df85e6 0xd16355850305e7 0x15642c3811b0b7d))) (q (q (w 0xd46116886c8237 0xd6e145828d074d 0x3ca182c4d70609 0x1dc428543798156) (w 0x1dc423f437d916a 0xb7c2da43a7848e 0x1cbc1a742df91ce 0xfb6390884887af)) (q (w 0xfce252874d06fd 0xfd608186ab11d5 0x412206c09d021d 0xcb43b6441b8186) (w 0xcce199876c865b 0x16b221bc3270f85 0x7442f844678a52 0x43401f85f08a07))))))) (q (q (q (q (q (q (w 0x1644093857100d2 0x17c2086c1130122 0x754244451b837e 0x2ac03f805902d6) (w 0x8f424440598152 0x6640a040a9847e 0xe0423a8023001a 0x152408482470492)) (q (w 0x143c255848d0a02 0xebc39d85190a1a 0x190c32a80cd072a 0xbfc1ae860b0712) (w 0x2fc049806d012a 0x1a6c0b2801300ba 0x9a407780f10912 0x1f7413d862104b2))) (q (q (w 0x2a404186330cee 0x16b42e58503005a 0x12240ea83ca8127 0x164079826b04d2) (w 0x2fa02cc5ad0126 0x184049c0f50a2a 0xd3207ac67900be 0xb24253872d09d2)) (q (w 0xe5406685ed0212 0xd741c486430caa 0x3c405f806d012a 0x4c07a804f01de) (w 0x188413484890d36 0xdc04187dd04f6 0x1fc41f404f8152 0x13c02681d50912)))) (q (q (q (w 0x9ac1bc816a809b 0x1a402c804d005a 0x4642c885710b5a 0x4342e5811d023e) (w 0xba4374404d8226 0x3cc1a180b100be 0xb4135816b01f2 0xa52027c67903a6)) (q (w 0x2f402f82bd0616 0x1fc24481d50026 0x13c05486790102 0x3cc009863a80b3) (w 0x13c0548059016a 0x206461848880b3 0x2f6054807f01de 0x4c02a88550911))) (q (q (w 0x2a402c80bd016a 0x4642b885ad009e 0x44c08585cb023e 0x15405a404f809a) (w 0x16607680e904f6 0x14402b87d705f1 0x1224134827b01fa 0x2d405c8013002a)) (q (w 0x20202bc0a90cf2 0x16402b80eb00fe 0x145402f40578152 0x61c3464059816e) (w 0x14c28d841f034e 0x10c2f8405383a6 0x3f402c805300b6 0xb4135869300f6))))) (q (q (q (q (w 0x16b433c805703a6 0x44c08f81190ae2 0x17c2029c04f009a 0x16b409285710132) (w 0x13c02985cb01a2 0x119c2e5404f809a 0x13c2c8811d0246 0x1363328113009a)) (q (w 0x43a027c0cd0ca9 0x2443e4405380d2 0x20611a848880af 0x1e9204cc12f0215) (w 0x235205ec2bd056e 0xb5417e40e983d6 0x3d60c5870281d7 0xd3207cc15f07e1))) (q (q (w 0xc5c1c141098e56 0x4360c581a68217 0x922087c045034d 0xdfa0a0c19f0332) (w 0xfd430a4165862e 0x20240c141999082 0xa416c81838596 0x91c1798383032a)) (q (w 0x14c424685070496 0x67e066843d0a66 0xe3211ac18708c1 0x99425a424785a6) (w 0x58c0de42b7830a 0xbec166886685ab 0xeca185c6eb05f2 0xe5c1c043798612)))) (q (q (q (w 0x11d41ff83808797 0xffe3bd888887eb 0x221c470846310ed 0x1cb428484cf011e) (w 0x118618b85050a5a 0x119e1af836309d5 0xed2274c06b10a1 0x31c1e5450386ce)) (q (w 0xc0c18387408797 0x152c10182208607 0x9940ac867503be 0x944037812d0443) (w 0x1d7a096c221030a 0x564096854b0466 0x5dc0d4854a825b 0x207a0acc203037a))) (q (q (w 0x8dc2a5412d825a 0x80c44f812c82ef 0x564128417782ee 0x87410d8177030a) (w 0x3a40964159825a 0x1b41df87aa81d3 0x5de0c5881102be 0x4b40ac81bb10fd)) (q (w 0x77c0ae83868407 0x61433a81c1043e 0x4b40ac81770786 0x4b607482030316) (w 0x62c096815f070d 0x108432740e981d2 0x56620f85a8825b 0x1a4a0aec84d0c11)))))) (q (q (q (q (q (w 0x17ca0bbc6850842 0x77e30585cb009a 0x80e32980cd0c3d 0x15ca10dc851034d) (w 0xd2a10ec555045a 0x1acc396846b086a 0x2141f28545094e 0x1c8c3ce421f86d6)) (q (w 0xd3439588e08443 0x8de1b580890467 0x20a215ec2bd061d 0x1c4432142d185a2) (w 0xc3e0418037060f 0x19e4041808f060d 0x4ce09988a6860f 0x1e3a282c2d30d45))) (q (q (w 0xb1605a80b9058a 0x14f2284c0d501e5 0xf5c2f9451b871e 0x202c1a54525811e) (w 0x197c08e858a8a53 0x213c33145458b8a 0x156625085be8aab 0xd322f1c4fb0ca5)) (q (w 0x17be1b385ed8112 0x14e02280530e31 0x69a110c2210f79 0xd941d845fb83a2) (w 0x44644f81108c37 0x4e40ea823f04f5 0xa4e17782928c67 0x8da09fc13f095d)))) (q (q (q (w 0xa041964237845a 0x72c0a3813a85df 0x94c26f83888277 0x12be1b2868e865b) (w 0x7340d346359112 0x18ee1b2853c8c6f 0xe841b881230471 0x18f618b88488473)) (q (w 0x193e29788ad0b0d 0x5a336c8d7037d 0x4e605d80b90272 0x117216ac18705a9) (w 0x2540f1433f867e 0x1a8e45181a68cef 0x92a356c6d10765 0xc5c0ed83830e42))) (q (q (w 0x85c395834e8d63 0x1b061218632869f 0x1b462df82670a5d 0x1b443aa80d504a9) (w 0x1b7629785be8da3 0x8f43a146d18da2 0x99444746e984f6 0x74436086e904c6)) (q (w 0x1422360c1130da2 0x9c2e5450980f6 0xdf60ed837c804f 0x1872368c23d04f5) (w 0x40a374c61f083e 0x12dc2fe43f387e6 0x1bb621085a6896f 0x166a37ac35d1129))))) (q (q (q (q (w 0x1c162bb822d00ee 0xd5a389c3bd04f1 0x1f5238ac31b06e6 0xc6e18d833b066e) (w 0xa5219bc38f06f1 0xcca390c82d017a 0x10c0d347238562 0x79e13181e68e4b)) (q (w 0x10b2394c2631045 0x1184179442d82fe 0x112c43b472b862e 0x218416182948e5f) (w 0x103601f840c8587 0x1992399c0cd0705 0x91a3a1c5cb0f72 0x14923afc06d00d2))) (q (q (w 0x8023b6c297006e 0x80613c832b063e 0x1dc62d4841f0b55 0x165c443874f05e5) (w 0xd942bb859d0132 0x1d8c2d182cf03ce 0x16bc03b859b103a 0xc4410085a104f2)) (q (w 0x1124194859f00da 0x5e204cc0730886 0x6fc0e0834902b6 0x1b843e382f51176) (w 0x1dc421085990b4e 0xa3c14681ef0b4a 0x111c0f4844108ba 0xae204cc5ab0132)))) (q (q (q (w 0xfea0f7c3e902fa 0x562146c2c702fe 0x58a04cc099077a 0x1bb20acc17300ee) (w 0x1a843b140998132 0xf6c20b42b9871e 0x26604c85aa858f 0x9421088030b4d)) (q (w 0x16bc2d585a306ca 0xb4c15c42f386ba 0x107c29d85a90ec6 0xbcc2d785a30b56) (w 0x26604c85ad0b62 0x6d2179c0850d55 0xf8c37341b584d2 0x20c21a4c441088a))) (q (q (w 0x1ca41e043db8256 0x62c3be88bb0cda 0xfa61b8868e87c7 0x41c081803b0285) (w 0x237c3e684b48287 0xfee27183c10316 0x1f1220bc0d90fd1 0x200c32144418592)) (q (w 0x167e1ae83650b33 0x1696346841f0d25 0x17c42d2806b0335 0x19b611682148337) (w 0x31c370c8650ca9 0x60a373c6790182 0xe040cb801d0056 0x135c3a680e70492)))))))) (q (q (q (q (q (q (q (w 0xdac2f6401d893e 0x11408285ca8057 0x1952073c5f1006e 0x60e1c783950bd2) (w 0x65e07383070205 0x12ac0cb807d0b95 0x182c0c183b30a32 0xe84356418380ee)) (q (w 0x1a140c185ad04c2 0xc2420f868d0842 0x74444686930912 0x19942f881c9039a) (w 0x1c742a387fe8307 0xc1e12484db09aa 0x6940bd80a90f69 0x17413d81bf05f6))) (q (q (w 0x15c409b804300b6 0x2a62f882ff0612 0x65c2e5812b0df9 0xecc28c84ab01ce) (w 0x96413085ad0152 0x1dc3058665060e 0x1fd434640a98306 0x16b432a80d7083e)) (q (w 0x2a41c783a1072a 0x1a6c0bb86930cca 0x20611d80808153 0x39e2f8882b1119) (w 0x214443181ff0911 0x21d20c1c5f10316 0x23c2c8860b0102 0x2062f88083010e)))) (q (q (q (w 0xdc30581870ead 0x1d0c3dd808f0102 0x69633280ff0be2 0x17c418488b70ae1) (w 0xfec2f8423b85fe 0x1e6c3d68410860f 0x143407383b286d7 0x19541e583970a02)) (q (w 0x70c1b582c905a6 0x169402685f1008a 0x74403e88ba81cf 0x39c2d685f10cf2) (w 0x1f602680a90302 0x66c073c0db0e8d 0x4ac2d6419b8be2 0x17c402287190dce))) (q (q (w 0x66c310807d0182 0x4ac38c407d8b4a 0x70e2f8819b81a2 0x70c2d686e70151) (w 0x604026818b0c42 0x1f42f880450e7a 0x334370407d8b4a 0x77c01b877d0c42)) (q (w 0x1342f886790fbe 0x182c2d2807d0b96 0x60a0efc5990387 0x16942f888c5056e) (w 0x16b416886548307 0x60c31080c3019a 0x1c3c2c886bb06ea 0x172c0268679020a))))) (q (q (q (q (w 0x190c30585a500fa 0x65a0c1c1df0386 0x13433c8865009e 0x60c01b877d0c42) (w 0x169403e85cb0be2 0x604054404f8c16 0x60e02685f1037e 0x10c2b8819d0d35)) (q (w 0x1342f880cd0306 0x60e349807d0b96 0x10c1c583370ae1 0x17c433c886505a6) (w 0xc1c31041c3809a 0x1a4c0e186550306 0x13c251850d0b4a 0x1a62027c17700ee))) (q (q (w 0x1343cf81838b3e 0x60405486208387 0x15c402181bf0efa 0x128c28686930386) (w 0x1bc39b860b032e 0x30402685f100d2 0x1f42e58177009e 0x694187404f8b4a)) (q (w 0x13433c87bb0e86 0x1084342807d0b96 0x20439840a98d26 0xa842b886430396) (w 0x2a411d8309052e 0x1f42e5804d0be2 0x1a4c2108685009e 0x1a4c21086850306)))) (q (q (q (w 0x195416981ac809b 0x6a412a8621019a 0x13c03e85cb0be2 0x1222040c04d0182) (w 0x95412b81ff039a 0x30402785f10316 0x103a054c081009a 0xe2c0db83a507a2)) (q (w 0x16b432a82d310ca 0x2a431080c3019a 0x172c2f886790102 0x134060804f00fa) (w 0xd3440783b4809b 0x129c251872d0a1a 0x199402685a4809f 0x1f618b819e809b))) (q (q (w 0x2062c584210b1d 0x2a61c883930e81 0x1320bbc40d0af5 0xb4c3c6418390e2) (w 0x15ec2c6858b0086 0x65e2c7841f0842 0x44c0cb874b0235 0x696182804c832f)) (q (w 0x17342b9811f0ccd 0x163c04486088353 0x1e7c3e583b0835b 0x161c04488c0836f) (w 0x6b437b85e28387 0x111c02641cb8cc6 0x237c2a684b483bf 0x62c0c441ff8312)))))) (q (q (q (q (q (w 0x464333418b83fe 0x62c34341ff8b5e 0x204c026418b8d9e 0xcec36d88388477) (w 0x9560f882790886 0xec2168c2f507e1 0x15241fa430583da 0x11640ec43078e9a)) (q (w 0x1d2402641d9900e 0xcde224851a861f 0x13219dc3690b99 0x7a40264325864a) (w 0xda622c804c83d3 0x1321b5c4430099 0xef40264397888a 0xef6219845a874b))) (q (q (w 0xf0a0f8c1f10099 0xcac02643c38866 0xca6194804c8657 0x1320f9c43303e5) (w 0x10cc1e043cb8f16 0xc7e18f804c8783 0x1321f8c8070099 0x203402643f58d72)) (q (w 0x10363e9804c87f7 0x13214dc29b0099 0x1f1c02644438bce 0x111e449804c888b) (w 0x13222cc4331139 0x10cc467445b903a 0x127e3d0804c8913 0x13225ac86f0099)))) (q (q (q (w 0x64c026451b9106 0x1536429804c8327 0x1321b6c36d0099 0x10cc3cb44b38966) (w 0x10fe21f804c8ae3 0x13213cc2790099 0x225c026457b8ea2 0x79e0f3804c8b23)) (q (w 0x1322ccc7290099 0xd24026459f8e26 0xb0e161804c8693 0x13218dc31b0099) (w 0x80402645a58e2a 0x16b6459804c8403 0x1320e1c4330385 0x764026425584aa))) (q (q (w 0x39e04e80e6809b 0x20c20ecc3ed0a15 0x1c41ab43ed8226 0x19241b286568867) (w 0x104e20986508b97 0x171a2f1c0370ed5 0x1e8a2f3c5a90232 0x4743bb45ed8516)) (q (w 0x73c01f81c08be3 0x47c3bb41cf82b6 0x4642da460b8bfe 0x1262cd80490bfe) (w 0x188614783430589 0x2fa321c07b0091 0x190e089864305d6 0x2da32ac06f072d))))) (q (q (q (q (w 0xb442d466580f6 0x3ca33cc6430092 0x44c11f85df00d2 0x190c33c80ab0092) (w 0x12417581130cca 0x44c03d80f28157 0x190e02485df0092 0x11761cb834108b9)) (q (w 0x14e427b85010202 0x34c012873908d6 0x2cc11e838f06ae 0x9ec07e85fd044e) (w 0x1c406b806f0bbe 0x3442da807b00d2 0x183c089860d0c86 0x12c02880130092))) (q (q (w 0x177c024404b8156 0x9ea028c0ab0026 0x14408980ad0a6a 0x1bbc1d740ad8156) (w 0x16c1ab82ff0e72 0x2e4113885b03a6 0x183c175807111a2 0xe3c2ff860d0096)) (q (w 0x14402480f3015a 0xd0432a40d38226 0x74c02d82e9052a 0x16e089860310b6) (w 0x16c09c862106ed 0x124079860300e2 0xb8c17c405b8226 0x16c2d282950dd6)))) (q (q (q (w 0x144025801301a6 0x2b405580150c06 0xb442d82c48097 0x44c301804b005e) (w 0x9ea025c0ad0092 0x44c03f80b11096 0x216c13d405b8092 0x12c07e802d00aa)) (q (w 0x44c055805100b6 0x182c2ae40498092 0x17c42ff40498092 0xb7a024c0490afa) (w 0x1112025c0830fca 0xe9427140518592 0x184c23e85b680ab 0x942ce86150c2e))) (q (q (w 0x12b412f841880b7 0x4414c84ed0962 0x54a055c1690556 0x2b6162823d047e) (w 0x2c62d081190c91 0x60c13c806b0969 0x40604488e081a7 0x16aa09cc8db0e5d)) (q (w 0x70a0b4c61f10be 0x70e27e871d0762 0xbb401a828b0fdd 0x660e0813b0032) (w 0x14c06d82730221 0x6201ac1a7008a 0x74401f81cf01a2 0xfe1cd81648033))))))) (q (q (q (q (q (q (w 0x4461e983cd07f5 0x19d20b2c4210ce9 0x5941e741cf883e 0x59439f853a82cb) (w 0xf343ec864d072a 0x53c33a867f0522 0x73c338814b02a2 0x44632e81110cfa)) (q (w 0x52e35580cd0a85 0x45a0a7c6450d39 0x4b43294151835e 0x5460898150825b) (w 0x5962de811d0b09 0x1b920d7c1b90cc5 0x6e6088835306e6 0x1aea0e7c1110529))) (q (q (w 0x4441f841d38222 0x54e088815284e7 0x206213cc1110a29 0x444388428b8222) (w 0xa5608883388523 0x1f5a155c1110569 0x44446342b58222 0xb8e08888d285bf)) (q (w 0x1faa176c1110969 0x44441442f98222 0x16608880588673 0xb12049c1110125) (w 0x44418542c58222 0xd4e08888648617 0x6d2161c1110585 0x4441f141b58222)))) (q (q (q (w 0xdde088872086e7 0x2b2026c1110099 0x44406940ad8222 0x4460fe844681a7) (w 0x29a1cdc0890cd9 0xebe16e80a50e46 0x16f21e6c37b0ab1 0x1d541c783cd0bd2)) (q (w 0xbc40e88032879b 0x1ec079827b01ee 0x92c12280c104b2 0xce09a8181030e) (w 0x223c202807f1141 0x4d40e681d10392 0x9ec431840485e3 0x1fc03481c4879f))) (q (q (w 0x724178c2f1111e 0x4d41e781cd03a2 0xb843b98438879f 0x76c20883b70a1a) (w 0x153403b85b50b6e 0x45c30d43d385a6 0x94350838f07a6 0x10dc2df85cd0086)) (q (w 0xf4e02282d30ebe 0x2dc14e82c10f49 0xf4c09a807b0516 0x103c14983770d42) (w 0x122a160c2d30ebe 0x133417f85bf0236 0x8b414b82130f4a 0xb042bc804b046e))))) (q (q (q (q (w 0x1a841c785b703b6 0x103c1498377004a 0xb4c2a6875f086e 0x173403b85b50086) (w 0xb7c452404b808a 0x12e169804b11be 0xb4c02586e30ef1 0x189c047827c8097)) (q (w 0xa4e26f8396846f 0x3041c180dd0c51 0xa04141877e8583 0xa0413f873287a7) (w 0xe0c0ba85b887c7 0x3040e3417587c6 0x9fc0ba41c78822 0xe941f341758502))) (q (q (w 0x18c4210862c87c7 0x1b4035857a87cf 0x1d3c11b43f18e8e 0x1ac31487c302ea) (w 0xfc42dc857b048e 0x18c420f862f0b3e 0x5d21fdc5e107ce 0x8dc31484f90e9a)) (q (w 0x178403683290656 0x167c1f885b907f6 0x107c31783e70bc2 0x5d629883d30c62) (w 0x189c11b874f0215 0x37c2fa85b90c52 0x2144060827f01b6 0xf9c02a843d03ae)))) (q (q (q (w 0x18bc14082830a62 0x5d43088631083e 0x107c31740558bc2 0x20c16087468217) (w 0x9fc11b827d0b72 0x141c27e85e10502 0x474179417580aa 0x18a431586110b72)) (q (w 0x1de4274809d0b02 0x12a42f082910372 0x17d4150880300aa 0x18aa11bc3e702ea) (w 0x10c2dc8561117a 0x17843188237008a 0x200c1ae80550e3a 0x18c408583e702ea))) (q (q (w 0x42e09483f680ab 0x4a640182790e4d 0x15602a80770bf1 0xb520bac6c91129) (w 0x156c1124237828e 0x9e61e183870a76 0x1541c983910fc1 0xca418d827284fb)) (q (w 0xe8413b427f874a 0x84c39a810284ef 0xa0e21b83868503 0x177434b80090cc5) (w 0x76c2d585c90ce6 0x37406f80d70c3e 0xe1a004c60900aa 0x632160c3c109e2)))))) (q (q (q (q (q (w 0xefc1bb86df05d2 0x1bc0348183093e 0x464331418380e2 0x1ea216ac5ab0b92) (w 0x14341d8835d093e 0x1902174c6630946 0x106c3ef80370306 0xe1c36f838f05d2)) (q (w 0x1dc30482c105aa 0x172403880690182 0x16ac06f861f01ba 0x100412442c181ae) (w 0x152434b826108e2 0x18243ef84a509ae 0xe5c39b86410892 0x167c34585270506))) (q (q (w 0x1c403780690182 0x37c30f80dd0b92 0x92616080d70b56 0x1bc03487370011) (w 0xb5412481a70582 0x63a004c0dd01ae 0x47429e40e981d2 0xd7434a8663045a)) (q (w 0x474331418f871e 0x63c14d42498b92 0xe5c2248341039e 0x25403585c90b1e) (w 0xe243c982ed013a 0xc0a0c7c32b0012 0xe5a0a1c0550286 0x4cc05f806b0e16)))) (q (q (q (w 0x4ce00a807b026e 0x11942a5802d00b1 0x4dc11e823f015e 0xa6e19f8396815f) (w 0x9a4160c5fb04f5 0xb14035829b05d3 0x1ec00a8133015e 0xf840554015826e)) (q (w 0x1acc1cd834d08da 0x114c26784f70a92 0x1434287851108a2 0x8b430d863b0a32) (w 0xe3c33985dd0492 0x2ae02a85c9011e 0xd3401d871b0fed 0x13dc3ad87df0be6))) (q (q (w 0x146428682470956 0x542b7811f085e 0x1a5c15280ab0b1e 0x1e4c2ee83a30516) (w 0xcac0048389071e 0x172404786950c3e 0x63c3d486630c82 0x1b2430d401580aa)) (q (w 0x16ac16a87bd015f 0xe241c78663002a 0x1a5430f832b0012 0x63c32085c9011e) (w 0x12cc28d8746802b 0xe243c983a90682 0x12ca099c32b0012 0x8040998457008a))))) (q (q (q (q (w 0xe1a00ac609002a 0x1dc00a4133848e 0x7c41968396802b 0x561958009002a) (w 0x4de2d582d50441 0x1ac3c982e30711 0x4ca0c7c0730012 0x7ba124c00900e6)) (q (w 0x69c171c87502be 0x163c09a82c485db 0x198c3d486950156 0x4dc2e440ab8c82) (w 0xe243c9861f0156 0xbb430485c9011e 0x69c3a386970c82 0x92417681f303fa))) (q (q (w 0xf0c035806503ae 0x540398009048e 0xb440e04065831e 0x2ae1c381cd02b6) (w 0x152a09bc863070d 0xe340d382b70156 0x91c1e1806503ca 0x2ae00a80730012)) (q (w 0x221a0c7c41705a9 0x7ce32083110f52 0x63c1d985e30be5 0x172438e84a90cc6) (w 0x1ea41a64249871e 0x7cc3c18249052e 0x190401a85c9011e 0x92605584fd0c12)))) (q (q (w 0x4ca074c1eb01d1 0xbd43a241338012 0x4cc0d380f902be 0x91c1e1838d01d2) (w 0x1a0a07cc0150012 0xedc1ee815507d6 0x2ec21e8217085a 0xa5c1ae852b090e)) (q (w 0x149435e84a5094e 0x198a05dc08f0be6 0x5405d8133823e 0xc9c32080670622) (w 0x1b400487470b92 0xbb8ade 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741068806),(4,14698111088),(7,103375185313602399407587400),(10,14697775216),(12,69821923163833995139154065),(13,309514329630138465305336471574),(14,69288159443515199456957103638206169105),(18,1753174),(19,10604134430),(21,12618117929805699014681),(25,6369258502982133474749238083018802),(26,1532063),(30,2435123348914091147270),(31,104576695600647841765367834),(36,12214255649),(37,8671010166565680529438),(38,1058472920119418994),(39,86745666869564125003120662),(40,1058472919716216907),(41,11745362079),(42,67),(43,10671562897),(44,4482848325663525781442146834940040),(45,539806541522675632447970295863),(49,990895282853224588),(50,120409006956656),(59,183),(62,284758249185828964745806757919),(64,15436283928),(73,4239479217460481894408915371786376),(75,15704965174),(76,1277980),(77,15704457329),(79,87421510402193),(84,117269494288334069109948482),(85,14698307696),(86,66800678579997442506408084),(87,10588976087196683132960),(88,981870486713802783),(93,36391896428653273130181518812273590286),(94,129207314882761),(103,222849156487367541195838406662),(105,124259512541298),(114,56826044448500371395133588),(115,118210050777247),(116,1053945129424076912),(117,128657491804302),(122,8671005645374336917646),(124,120410617602160),(125,15532703502249109282872),(128,93695994163116321169399833),(132,1400667868462891030),(133,788217356501598353),(134,15772115115),(135,1302671),(136,124257230561394),(139,86871888756769),(141,86871620321313),(148,127008425828554),(150,15436824666),(153,61574866001937),(155,1053939081573384361),(156,2535600816705977789725482202652727),(157,6457139636505010118798),(159,32040223802813787805122570),(160,1414190210337841178),(161,389299645075102643614248539636182877913105),(162,14905419600110310195234),(165,27506087995559712257204246),(166,62476231120297846563851675032787419202),(167,14362312793),(168,66498447062040091559067681),(169,12081004712),(171,1324114368224616454),(172,15436406921),(174,15436529718),(176,1040455773166420142),(178,8043492068447883051041),(180,460560846853634004508767567904),(181,101166680875153),(183,96218677321870),(186,10588994101595125514272),(187,7932820615056862617624),(188,810742502202245148),(193,8486488680432690905202),(196,1917048),(197,12550791288),(198,129207314808974),(199,8080516175282240880673),(201,1032495794575179479632694444058),(203,986406526094942232),(204,86446239720617418101612566),(205,11745353885),(206,106390084321065885076029457),(207,284758249185828961997027688479),(210,1032479775902164654429017956383),(211,174),(212,86871083253793),(214,819738702582046743),(215,1917024),(217,1941645),(218,12684951709),(219,871575679870109442291643645984),(220,977399326908276878),(225,71284273369143989987072704177043333152),(226,55616786528941771532173456),(227,94909347827387610566189106),(229,4422015950924079323985045283856416),(231,14228750536),(233,119311441690777),(236,37782326473739374294351901),(238,1378164162030895155),(239,124258908258418),(240,542278793642921171429886263318),(241,6789108968389319205000),(243,102816485163122),(244,12148170866),(246,945838393240854617),(247,127008761127078),(248,12550824050),(249,12618536832743583965215),(255,85769960300575),(256,15168397426),(257,981886980864598043),(261,7708187196958688130282974519984208),(264,121509592039566),(268,675606471069343827),(269,129205167079578),(270,684626312023171088),(271,20106906128769766346185588702034739225),(272,37781108803955435071840278),(273,56825306493165181198278796),(274,117655865139289),(281,284752808613717738307371589654),(282,1058442131310518414),(283,8671005642625155195053),(284,37783396492990286909382681),(285,102815746965618),(289,103916399476766),(291,129207314825370),(292,15828292821221484445808),(298,15168135282),(313,1058472920253874290),(315,309521584070576445756839034909),(316,70726772678473018522738780),(318,2515308503280075556285756197109812),(319,129208120172658),(320,16926990841650492131721238),(321,128657559052438),(322,156547503123621811077211596800598703620128),(324,14794739153262386675778),(325,121510733349021),(326,1908873),(328,127008022642830),(329,995410979054829682),(330,986403230916870298),(332,1468229558448218118),(333,977396579941367922),(335,129206576586950),(337,126458200146062),(341,120410080493710),(342,213862125977699),(346,121510599155912),(347,12550791341),(348,13557268573),(350,119311039037584),(352,103366442352785),(353,1058472920589369458),(355,1751957982092255238),(357,1486246156249423882),(359,4464634531228745654297),(362,86871888494625),(365,4021867630863151349766),(367,12685107368),(368,3383667),(369,1040455771018879126),(370,1044962122311188519),(371,111611974123661),(372,828761847977189521),(373,14564114486),(375,247616118444883924500302872582),(376,250477234773065033166076296379399830372382),(380,1040450825364340878),(386,106393220434204796455190560),(387,126035128862779262621941786),(389,1040451924674093198),(391,1062978720179241074),(396,1522279352254496851),(399,1017933926604423282),(401,14362542169),(402,120410953375858),(404,14430134386),(405,14698569842),(409,2028471240184721324206693374050310),(411,74054860457265503704383520),(412,986399382491603098),(413,711652310518538270),(415,16443449524),(418,27808651527885493341773846),(420,9003060573691461648498),(423,26297162157928486757777430),(424,571996609764109550677863374870),(425,129207314366606),(426,14564376781),(429,14832845001),(432,65289705903524282327285908),(436,134704470073458),(437,134155586650226),(438,120960977428594),(439,15705358442),(441,1058472368820052110),(444,12987016787981905428497),(446,37783396492986988307603485),(451,1917158),(459,134154512908402),(461,11437526309087280939033),(462,34456821090472030252384262),(466,129208120270962),(467,309521584070553912365539541018),(471,25577393817150391245302906748612852971103158616070),(476,194620672491619),(477,3911052058432072925190),(478,16443408499),(479,15705358563),(480,15436898419),(481,15705333875),(483,206716307021912),(484,11812520078),(485,986406529451376754),(486,10603962398),(487,571983915194674084552383864862),(488,15906472108),(491,1292580927314640918),(493,14429708445),(497,8671010166566418759794),(498,26296202859679909463449626),(500,1053900593431257113),(502,118208171581473),(503,127558852731046),(504,8671010142375350845554),(505,27808651527870649867649046),(506,1058473471284658290),(508,13282160193960348811304),(511,309521583664748076135027572765),(514,851272699154243614),(518,120410080764018),(521,15705260122),(522,1058470171944280209),(523,120409074057373),(524,14020088496555383291949),(525,10551803340134145040398),(526,134704738697353),(532,15975272211238770434062),(536,309519770017737215563647942678),(537,118761685475478),(539,127008291610774),(543,1040449723436286066),(544,12766061198457352970266),(545,120960977182834),(547,124257230536818),(550,13872496542212319518776),(554,297140974714950986839901093940),(556,648584874647511056),(557,124256894992498),(558,995410978450849906),(559,96768768655505),(560,859166961513258265664530341919),(563,123314123386405015691821122),(571,1751936541212622854),(572,13651153631026661179442),(573,1769950939722104838),(574,29319808829440772280672285),(575,14020088512500852293692),(576,1823994135250550790),(577,1842008533760032774),(578,15089887040847405711394),(579,3449143),(580,66528306159728),(582,3547451),(583,3121523),(584,86871888592929),(588,3514649),(589,3547417),(590,981863890114289680),(592,981871586695684126),(593,3383583),(596,3514655),(597,3547423),(598,14499591230488700059682),(599,1053900593431257175),(603,8043618185727237677083),(606,3350823),(607,37782916796570231252451357),(608,74054565611136138632970388),(609,3186995),(610,6789208051429613404296),(611,3383607),(613,1292586425543950368),(615,3547447),(616,297135834677144667480610062360),(618,3383611),(619,3416379),(622,13872496542762679066649),(624,14942313105852063088706),(625,129207784399023),(626,3579060201952221806617),(627,122408203798455938494070850),(629,15052993570294320398402),(632,15772434651),(635,3383639),(637,284755528881373903497283764246),(638,3514711),(640,3383643),(641,12986944724889504055321),(642,129207314751630),(643,3514715),(644,6936818032816577257612),(645,11585118278274758623261),(649,1053962166686457949),(651,1058472916629209118),(653,16375799922),(655,6862891410292029530143),(657,711654512695975969),(658,26297162157928485549760526),(659,1917102),(660,35063091916325800731099158),(661,3416435),(662,3449203),(663,711654513232846881),(667,34760233285634986286137366),(669,37783396492999085485949016),(671,1053941280395296874),(674,1035914785915191329),(676,3416445),(677,98967590600816),(681,2332704912893443004169322554933270),(682,117657945636953),(684,119857371389982),(685,15503999191),(689,981886981401468955),(692,810742502202146832),(696,13872915397320442249272),(705,981888633891168346),(708,810742502202212376),(712,1058473471284396146),(716,102816485294194),(719,129208119681138),(726,100616455315570),(729,1040418382992457758),(737,8634098642579275219111),(741,119852807954519),(746,837753100084912186),(754,15772377181),(755,8633787881006215995425),(757,1884334),(758,14564303000),(759,12618009843414642122777),(761,10551929453568162258958),(762,15503909019),(765,1450129),(781,12987052816778924843040),(793,103365435662481),(794,871580514429518622655745622045),(795,1450153),(796,702645112270495777),(797,36574286124867380379582496),(798,104576326562183576145059869),(803,8633724806971932811345),(807,711654513232322591),(827,7932928700348474990728),(847,126453434687504),(848,14765744330),(849,129207784521915),(850,118761685926041),(851,126454038577241),(852,10201464921),(853,10551947470165694996502),(855,112713499271313),(856,284753715308100463677694885914),(857,3449209),(858,837722313356206107),(859,119311240405144),(862,26599578134303431016497166),(863,36574175471427282584936465),(864,6899870500373311791134),(865,15436333086),(866,13872496542763753201752),(867,8486484160886587252763),(868,2892063),(869,10604044318),(870,4464580488031405129753),(872,846776247560437913),(873,1035907085978312785),(874,1053962172861112479),(875,15435964512),(876,1884256),(878,711654513232322590),(884,15704997946),(888,15436021873),(889,1884280),(890,12987485177736650776608),(891,981870488190722141),(892,12987070831177367224400),(893,86441553801713007995387935),(894,10738720910),(895,1058439931279917086),(896,15436562490),(897,1035927981598785678),(898,702645112874147868),(899,1884267),(900,10551947470165694996494),(902,284753715345052498618726211606),(903,10551974489564368805902),(907,968361891486441614),(908,96218006151322),(909,123615100291544634567647238),(910,3514721),(911,29319845736440270149648410),(914,1187983),(915,127008023118026),(917,299616249518986732075724759071),(918,3449175),(919,916113412467674390415538610231),(920,26599578080260235488083990),(923,1040432131183337622),(924,117659958714422),(925,29319845722928921377816598),(928,14315123807345938333762),(930,1053944579131490446),(931,96217939001494),(934,3416411),(937,26599578080260235488075790),(938,15704768542),(940,3579060207452397232153),(941,1917031),(942,8486340030308973068315),(943,15772377239),(944,1040450825363783822),(945,14631010397),(946,15906513068),(947,14020088496554242416693),(948,101717040799896),(950,60149335686491133622616095),(951,940939013525403965817992208413),(952,15704752156),(953,86869271273502),(955,12214255646),(958,1058448728581857422),(961,120960977617083),(963,11585073225236054728730),(964,1693481561116835896),(966,127008023068814),(968,118211594494102),(969,120410617782426),(970,129207313866835),(974,11585118260681968443421),(978,129207314809030),(979,1292586425544015904),(980,14362214489),(984,27808651491856696322809878),(985,16926990841650492131688462),(987,29319698144468883111936022),(988,29319698112917294823981078),(989,29319698112917294823981070),(991,87421711687822),(993,127008023134358),(994,12765709902292852490266),(999,26599578080272879938953242),(1000,9530122315),(1007,10551929453568162258970),(1009,29319845686869884500394006),(1011,11437373169657520209951),(1012,102816283861146),(1016,36573216146123571549315086),(1017,13651113095330674655303),(1020,118207567044691),(1021,3039579),(1022,127008760471591),(1024,1878069771875745884),(1025,15503917271),(1026,114362498277535),(1031,9530122311),(1037,1765467131706925062),(1047,14765744333),(1049,12618090910408166268998),(1050,8117414171977224265882),(1051,56825896815999337094086801),(1053,1288112508703596558),(1057,16926990841650492131713038),(1059,87971601760401),(1063,963853890657984601),(1064,1058448728716075162),(1067,129206375014545),(1068,102816485294234),(1070,37783396492999085485940824),(1073,1040428282691272873),(1081,128658095792295),(1083,111829918476942290041921591),(1085,11437499272096421175334),(1091,12617969311018801094687),(1093,26296202859679909463449614),(1095,810742502202261534),(1098,12987070831177367224352),(1100,127008760971335),(1101,119857237205085),(1109,15638143144),(1116,117660227149882),(1118,12987016787981636984849),(1119,103371201321300480420937750),(1122,129205234262191),(1134,127005338452137),(1135,1058472918575866025),(1136,11437499272096421175318),(1142,98967590600800),(1144,8670992143371145175182),(1146,539805937133561809179447034001),(1150,123315045737123898500644930),(1152,129207784276011)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456510,get4 s2456510 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456510 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19042c787f10d29 0x89c099888a83d7 0xc442b781eb0176 0x1b400487470b92) (w 0xe1a05dc3270c82 0x4ce02183530616 0x2ee00483210176 0xb920f5c3850555)) (q (w 0xa6417d834f057e 0xb340e782a5053a 0x1d6c27681eb0716 0xd4c23d83c3070e) (w 0x2ec01b803b0072 0x542ee81330ade 0x172404783210622 0x190403680090e8e))) (q (q (w 0xe1a01dc055064e 0xd4c1e1806d05c6 0x2ee01b80150012 0x198c0a887a90769) (w 0xbec27b82ff0a1a 0x1a0c185829d03e6 0x73c05d86090846 0x19c1908327059a)) (q (w 0x7ac03687470b92 0x2401b83530d16 0x2401b81eb0716 0x12ac0a885f28177) (w 0x1a0c18581f309fe 0x19c190882f0846 0x1d1c2e483270c82 0x1a2c0f580bb00da)))) (q (q (q (w 0xe1a099c00906a6 0xd4c09986090e6e 0x4ce036800900e6 0x5460048851070d) (w 0x5430f81db0075 0x149201dc0770c12 0xf0c0dd818f1132 0xec428815104ae)) (q (w 0x2ec09980770c12 0x5400487470b92 0x1904039806d0622 0x1e9201dc1a7064e) (w 0x140a05dc3530eda 0x44c33185ef101e 0x133427e871d0c82 0x1d142c78155042e))) (q (q (w 0x114041809d0122 0xec12387190e8e 0x187c0ed81a70012 0x14e42b84091802a) (w 0x5447084c70506 0x163c042861f048e 0xec032807500f6 0x4ce04885c90012)) (q (w 0x4cc0a8c22d0d29 0x2403a807b0b1e 0x163a032c0650076 0x64409b413382a2) (w 0x4de0da826b04e2 0x9ec0d581d105cd 0x4d41c6813701e6 0x69c12382270266))))) (q (q (q (q (w 0x19403080090076 0x1ea4244846a80c3 0x4ce00a80950d2a 0x14e4099855b0141) (w 0x18447084c7070e 0x91c1e180650106 0x187c00a80090076 0x1a5a030c091041e)) (q (w 0x156c320808f0442 0x76c12383c3070e 0x18416a85ab0c3e 0x2401d80910b92) (w 0x3e43044061802a 0x105a030c03b00c2 0xea2032c0610156 0xec3c180650f26))) (q (q (w 0x1a52048c0610012 0x1a52050c58f0472 0x54124854f08fe 0x1e0c1c7824701d2) (w 0x94c34b82590076 0x3a603080090156 0x1d407480950141 0x1a5c04883430cc6)) (q (w 0x16ac055825304b2 0xec3c1801500ca 0x152a004c0610012 0x69a00ac23f047a) (w 0x186097803b80a6 0x1eda032c15f0b59 0x6b43318641109e 0xa5c15081130c82)))) (q (q (q (w 0x18400486d500a6 0x167c1f8407580ca 0x1a5a03ac0750123 0x13dc050c50d112a) (w 0xa84320884f0bde 0x14c4028113052e 0x1842c780090ca6 0x1d417f80650c12)) (q (w 0x98434b40658cc6 0x1aa41d8850f003a 0x187c06381310ade 0xe1c022870701ea) (w 0x1bdc2d586630226 0x77a00ec6630ca6 0x1ac04e82a3080e 0x74068874700da))) (q (q (w 0x14c02280770e06 0x1840048065070e 0x66c0d3401d834e 0x20c06d809e80cb) (w 0x1bdc31c84fb02d2 0xc5c03086630aaa 0x24329801d0c82 0x1dc0e5407580ca)) (q (w 0x48400486410aaa 0x16ac030858f0ade 0x19600e806500ea 0x136c38e86f506ad) (w 0x1a5c0ec850b0622 0x198c1ed85ab0dee 0x74004865303b6 0x1dc3048065013a)))))) (q (q (q (q (q (w 0x1adc393401d8226 0xc740398257080e 0x149c40187c302c2 0x18406d80e70bd6) (w 0x18603b8065013a 0x18430f801d0075 0x1863ad8156803b 0xa6a032c52b10ed)) (q (w 0x78c05f806d00d6 0x52409a807b0026 0x1f7c25180a080e7 0x107203ac56f023e) (w 0x1a40f180b906aa 0x7a4106836911ea 0x1d403981b50a96 0x11f42d5813500f6))) (q (q (w 0x2432986630f52 0x172432080770c12 0x1a40724075803a 0x5ac13581c504f6) (w 0x4d403d8075028e 0x198c3d4847d0b56 0x1dc30480090ca6 0x1d600e85c90c82)) (q (w 0xec444a81f504f9 0xa9c359850d08d6 0x1ee41f284a70946 0x27e04787df0f9e) (w 0x3cc037807108b9 0x47c2b7802d01fa 0x8f400a81b5013e 0x4d403a8227047e)))) (q (q (q (w 0x16ac03d86950ce6 0x194c33187a908fa 0x190403b86090012 0x27a03ac01d0b92) (w 0x1d42c7811d045a 0x19cc32086950f52 0x742e480090ca6 0x1d603b86090cc6)) (q (w 0x22540fa82af04f9 0x1434235846d0762 0xa0425384a30d66 0xb2a050c1030f72) (w 0x74c38384f305ae 0xd5c3e1858f0906 0x20c042808b0046 0x140408181050702))) (q (q (w 0xec428c850d0956 0x742e486530bba 0x8e02a80090cc6 0x194c01183950d2d) (w 0xca430486630012 0x69a011c07700ea 0x1e4403182b50d5e 0x74c08f856f005e)) (q (w 0x1d4194809506ae 0x4642d5811d0b1e 0x44c331801d0b92 0x54039402f8046) (w 0x16ac017826b036a 0x47c08c858f0ade 0x742e48023023a 0x1a9435440158cc6))))) (q (q (q (q (w 0x1d4194801506ba 0x8e02a84e6802b 0x1202001c0550005 0x154144402f80aa) (w 0x1d602a84e080e7 0x13aa055c0550e81 0x15423b40e580aa 0x3a602a847a81cf)) (q (w 0xa1207ac05508a9 0x15438d40f980aa 0x4de02a814c8267 0x33a0a3c05511f9) (w 0x1541ce40cf80aa 0x54602a8332829b 0xf20afc05508cd 0x154054403d80aa))) (q (q (w 0x15602a83ae8153 0xe5c26781d70425 0x193a0b0c4490a32 0x87a0b4c6dd01fe) (w 0xd1c0e14115822a 0x23c1eb87de831f 0x1d5404780968323 0x17cc17f84ca8337)) (q (w 0xc941c440bb8176 0x6b611680548357 0x2ae22680e70155 0x55a059c0b30865) (w 0x11d2072c0e5097a 0x33a0a0c25f0282 0x33e00f80a7000a 0xac4002839302a1)))) (q (q (q (w 0x29c05283b1076a 0x7c26684990e3a 0x47442182130502 0x32c02a4151810a) (w 0x1c3c1d883b5000a 0x12a438e80a70206 0x16042811d0932 0x32c1c984350e3d)) (q (w 0x130c073807303ba 0xcd403c8493092a 0x29c05282b3000e 0x53202ac1f5023a) (w 0x2c1c982af0156 0x1c3c1d883b50196 0x126c25185190206 0x8540fa8055092e))) (q (q (w 0x150426684dd08da 0x4740428151000a 0xe94223405586e2 0xeac212820a80f3) (w 0x14e42358469075a 0x1324263871d0a92 0x112c055c87b099a 0x9ec11381fd00f2)) (q (w 0x5540b1857f04d2 0x1bf40e0877d02d2 0x52403b80490b0e 0x164c08985950b1e) (w 0x114021811a8197 0x34407b40cb8196 0x26429d838f079a 0x6408540e786e2))))))) (q (q (q (q (q (q (w 0x662d885cf0aea 0x15cc2e680410f7d 0x1e400c809901ce 0x8f403b814902c6) (w 0x69c13781fd040a 0x10608980528033 0x1722073c1d108bd 0x101413d87550032)) (q (w 0x28c0ad813b02a6 0x151200cc1d10086 0x5a407380190d96 0x28c08980410236) (w 0x69c08e81270246 0x106089803a8033 0x39e2b7811f0b91 0x83403484c10779))) (q (q (w 0x714036806b009a 0x44c134807f047a 0x1164055404d8236 0x6cc07940ab8aea) (w 0x1ec055859f061e 0x157c0de822702aa 0x72415b818704f6 0x15b403b804904d6)) (q (w 0x6a4210856b083e 0x46c07381a7023e 0x15a2055c0410226 0x15a2079c23d047e) (w 0xa34262404d809a 0x42e2c883a508b6 0x11cc1db84f10939 0x135429685470872)))) (q (q (q (w 0x11640ed824509b2 0x157c12c807b0216 0x218c46f827b0302 0x1340a481cd02b6) (w 0x6a42ba80ab01e6 0x44c08f856d0ad6 0x108408d80770092 0x10407381a7083e)) (q (w 0xedc2788558809b 0x14b42a3843908e6 0x76c01984d909aa 0x8fc13d86ff04b2) (w 0x1dcc3aa81cd10c6 0xce0d385cf004e 0xf3c13d81a105e1 0x200c2dd40ab880a))) (q (q (w 0x128429d835d06ca 0x8f444781870096 0x17342e780330156 0x1343aa80270b8a) (w 0x46c0738421034e 0x1dc02481130082 0xcc02085228067 0x12e0eb81928067)) (q (w 0x7a4037883702a5 0xe542658708809b 0x16fc29d85ce8157 0x35c15c8099022a) (w 0x8b4169800901ba 0x1af43b940dd8182 0x10c02282cf0236 0x91c1a98311006e))))) (q (q (q (q (w 0x37604480a301ba 0x14e41cd87fd08d9 0xd3427f84f7099e 0x3741e18351052e) (w 0xd4206ec22d0112 0xf0c06e80250542 0x39c041843681cf 0xa02073c0dd004a)) (q (w 0x3ce0ed822d010a 0x91a085c51f0b6d 0x5aa08ac32701ae 0x162a08ec0770ed2) (w 0x163c0e0842102b6 0x49e0ea81a70086 0x44c09382e90b11 0x64297811b023a))) (q (q (w 0xdac43980ea824f 0x90410381fd0196 0x74402181c102e2 0x640cb8077034e) (w 0xe9a093c1270236 0x165406681db072a 0x4ee12c82670afe 0x5f400c83ef0101)) (q (w 0x14bc08e858902e2 0x75413d80190236 0x46c08e81130b12 0x15e42c981270276) (w 0x640cb85850a5e 0x1632040c0770092 0x69c0e8841f0196 0x163c00c80810236)))) (q (q (q (w 0x5dc01940818032 0x20608980190102 0x4842b3809d108d 0x161c08983ed0b46) (w 0xdf404c409d8102 0x1e34478855a8197 0x198c210865f0086 0x20408d81af03a2)) (q (w 0x19da040c1a7013a 0x2760408013047e 0x18c11180b300b1 0x25403d8153005a) (w 0x44c040827b047a 0x17ec04e81b5013a 0x223c08c88ec80b3 0x10c11a409d82f2))) (q (q (w 0x107c0d386610167 0x27408c811d8cc6 0x26404080590c66 0x2cc0d3412180b2) (w 0x18cc04e81210eaa 0x10e2059c0590102 0x17343b9847f091e 0xedc20585c68243)) (q (w 0x76c2e48121083e 0x124408583a1004e 0x12413281a30362 0x16fc059825900ee) (w 0x9b2085c0590b2e 0x2cc02c810b0486 0x197c46f81a68217 0x198c20f86610842)))))) (q (q (q (q (q (w 0x27413680990232 0x27602c80b30216 0x42c02c81190131 0x69a04ec09d023a) (w 0x4842de83b7082a 0x171c2e681db0196 0x9c13083a1083e 0x1dc02485bf0b6e)) (q (w 0x164248809905aa 0x6bc13f86d68167 0x264059811905aa 0x1794330410b80b2) (w 0x32c20f83a70c92 0x30c130810b03b6 0x2cc08c86170cce 0x1dc02480990922))) (q (q (w 0xb0202cc05905aa 0x27411e805904c6 0x200a02cc0810226 0x71204ec2910372) (w 0x1fc11e8149012a 0x16408b80810226 0x2ce04a808080ff 0x5fc1f780330db1)) (q (w 0x44c0e280b502e6 0x30e05980590102 0x1c401881d306ad 0x9bc07b80fd02a6) (w 0x44c05980c3047e 0x1fc02c81170102 0x2dc15d83588063 0x44c14583750166)))) (q (q (q (w 0xc402c81170102 0x5c11f80c281ef 0xc402c808106b6 0x11c10840c381ee) (w 0x54c11b8386808f 0x8fc03b8129008e 0xc405b8375056a 0x1fc05980c3016a)) (q (w 0x9d4089808100b2 0x44c05980c3016a 0x47c2e740318102 0xc2023c6690aea) (w 0x164040811700f6 0xc408787168063 0x11e2018c0810226 0x134202cc37f0ff6))) (q (q (w 0x1b040d3407f82ce 0x78c03480928103 0x754009805f00f6 0x9ac134853f047e) (w 0x144c09c405f8226 0x1b41c483970ca2 0x2d4347833f00d6 0x3c407780ed017e)) (q (w 0x14fc11f801300be 0x9a4135861d0d22 0x94089825904ce 0x4e03b86070062) (w 0xb429f823d0581 0xb600986330226 0x17e13d81d10a4d 0x89c11e855308b9))))) (q (q (q (q (w 0x1c41c780770c0e 0x23c02f82230182 0x35c03785c70ca2 0x18c111861d01a2) (w 0x4c016807b0a12 0x181c01880250226 0x642c6401380ee 0x1632009c0330026)) (q (w 0x4942b6812300ae 0x4e00985a90bce 0x66293812f00a5 0x156a016c4af0c7d) (w 0x17e1b780578786 0xc94031c0950f85 0x1a4432380aa80d3 0x149c04e80370086))) (q (q (w 0x642e380130d16 0x17c034865106de 0x1a2037c61d06de 0x16a2034c36f00be) (w 0x1c7c06080c50fd2 0x4c3e1843f0622 0x12ac41d880306ba 0xdc28983b10a32)) (q (w 0x1944401809d06ba 0x17c1b7806f00d2 0x17e00c85c70026 0xd3401b829701d5) (w 0x143425584f70be6 0x4c34888950a32 0x17c31f808f0ca2 0x642e380770c0e)))) (q (q (q (w 0x1294213880080d3 0x1be04786fb0036 0x17c31f84af00d1 0x186c12d807e80d3) (w 0x14343c38141042e 0x128c26b8549090e 0x1f7c1f284a5094e 0x1ca038c1db011e)) (q (w 0x1344269825f0832 0x7dc3b340738462 0x59c1af836300e6 0x238410b861b0762) (w 0x128c2a484870a1a 0x1ce0ed84a5094e 0xc54227835f0a51 0x2c0a1803c80ff))) (q (q (w 0x133c38e82170766 0xba049c5510a9e 0x133c0a282170016 0x8a423f851904be) (w 0x24c347861b0456 0x1c406480730be6 0x76c348807f0146 0x17c31f808f0c3a)) (q (w 0x1dc30380190b8e 0x1c62ed866f0026 0x133438e861b0d1d 0x76c00980710fce) (w 0x171c03b86070c3a 0x1c602f863f0032 0xed4153800d05dd 0x23c119888700ff)))))))) (q (q (q (q (q (q (q (w 0x13f41f2888b003e 0x76c3f384cd0e3a 0x4c33785db095e 0x171c03b86070c3a) (w 0xe7c02f863f0032 0xb2049c69100e2 0x4c027402d80be 0x12e403040a3806e)) (q (w 0x85c0b3800b01d2 0x1fc1a64061899a 0x18427e871d110e 0xb405187df0192) (w 0x17c31f808f0026 0x19bc2ed80190b8e 0x1dc303861d03b6 0x24c3488071073e))) (q (q (w 0xd3415383b4805b 0x1861cf814702be 0x23c00884af0699 0x1dc303805f0c7e) (w 0x121203fc0190b8e 0x4cc3c3825f04b6 0x85c0b3806100fe 0x135c243872d0a1a)) (q (w 0x17cc25284a70946 0x1a440388093005a 0x19bc2ed861d03b6 0x17c31f808f0026) (w 0x642e380770c0e 0x20d41c7861a805b 0x4d413380d90d1e 0xb402f863f0026)))) (q (q (q (w 0x18d42d4406180d2 0x1f7c251850d00c2 0x1dc303863f0026 0x17c34880190b8e) (w 0x1a4413c868a80c3 0x99c41a40718d1e 0xe3c1d085a9026a 0x1a4403080c100e2)) (q (w 0x110c2d4402d805a 0xb4030c38f0742 0x1a2a038c69100d2 0x1acc14c868f0d8a) (w 0xa1c07484ed0a22 0xc27a8319065e 0x17cc00685db003e 0x12ac3ef802d069a))) (q (q (w 0xd2c034837b0a32 0x4c1d8850d09ee 0x1dc303808f00e2 0x17c31f80190b8e) (w 0xe02f863f095e 0x6600183e90b19 0x146a00fc70f0b8d 0x17d421b81ab066e)) (q (w 0x1a2c210868101ce 0x1a3c11680190026 0x1dc30380030b1a 0xec40b0863a805b) (w 0x374348832b00c2 0x1a3c11680190026 0x1634016863f0112 0xdbc03b86070006))))) (q (q (q (q (w 0x5b416380a8805b 0x186c23682b1000e 0x143429c80a70736 0x13fc27b849b099e) (w 0x8b4044802b0f6e 0x2384066809e8057 0x11f40028055099a 0xac14b86d50b8e)) (q (w 0x19bc2ed868f045a 0x22401686510026 0x181c001858d0c7e 0xb4289400580ee) (w 0xdc022801e80bf 0xc2c680770c0e 0xbec15083868007 0xec428c84ab0006))) (q (q (w 0x1400982ff00be 0xe1c15080ea803f 0xed428c84ab0006 0x140168013003e) (w 0x85a001c1a70032 0xadc0d3400583b6 0x7e0c281a68033 0xfd2016c0750a39)) (q (w 0x129c14b86b30f12 0x21c06686ab0e62 0x16dc070805480bf 0x17dc2e9861900b6) (w 0x10ac1ec83f880ab 0xe4c03a81370a42 0xd2c1d888950626 0x1acc396850d054e)))) (q (q (q (w 0x129c25184e50f72 0x17dc2da86ab019a 0x8b411786010bfa 0x139407d860480c3) (w 0x1aac066805f094e 0x1842fe85f70b6a 0x28435983c680d3 0x1c635580cd094e)) (q (w 0xac1ec83e10d99 0x1c42e085170b8a 0x94034806100aa 0xec400381ac8057) (w 0x133c28680a7042a 0x13fc27b80c90936 0x1e2f787cf0eb2 0x29406780e30761))) (q (q (w 0x13fc27b849b0a1a 0x17bc3e78753000e 0x1fcc4194007845a 0xe5418b844b01f2) (w 0x225428682e109ee 0x1860ad81a680ab 0x8da034c0030cc1 0x69c038c0770392)) (q (w 0x55c01784ba80eb 0x1fe35a8648805f 0x21e3d483650135 0x33433d80a907e5) (w 0xd941b1808f062e 0x22601287390b96 0x1ea2002c08f0009 0x1c32049c3650de2)))))) (q (q (q (q (q (w 0x12ac083409b811e 0x17dc02d8622813f 0x28605786fa80b7 0x28e34b841f0d21) (w 0x92052c3c70cf5 0x26a053c08f04fe 0x200c45c40a986ca 0xdc3dd40ab86ba)) (q (w 0x2ce4018024815f 0x26c0cf82ad0111 0x76c3338025062e 0xd7405740898c1a) (w 0xa7a04ec803013a 0x27604e81d305fe 0xf94252846300c9 0x196012809b0df6))) (q (q (w 0xc7a057c3090f75 0xbda05ac3a50b3e 0x2205fc29d061a 0x10c18540c3883e) (w 0x22c01082da818b 0x41412587c508de 0x123428385470206 0x14cc29882e10956)) (q (w 0x8ac09f4021872a 0x21ec12587c50052 0x1434267848d0a02 0xe9c12f825b0a32) (w 0x186a014c39503b6 0x1fe444a40cf8bca 0x128c3a6850d06fe 0x782068c395094a)))) (q (q (q (w 0x1ec206cc1030182 0x3761ca801b0fa2 0xbe0b3813d005d 0x6bc071c3a50401) (w 0x2384017821681cf 0x1b2406c402f83b6 0x146401b809e81b3 0xe3c19e83b105f2)) (q (w 0x200c1ae85f50356 0x27e19287c30106 0x3a074c077012d 0x91c27782a50622) (w 0x304099859b0672 0x41c082841b011a 0x146428684ab09ee 0xf5407482d3019e))) (q (q (w 0x1ce430685d1004a 0x9dc307400f80ee 0x3a41a980d70b36 0x183439c800f006e) (w 0xb74072400f80ee 0xec418a82a70022 0x1af4052834d076a 0x2960128087011b)) (q (w 0x39635e87950761 0x1a841c780730d39 0x33c33d80e506ce 0x4f40b380a505a6) (w 0x121c396850d000a 0x222c25384a30d66 0x9404783d50be6 0xa039c00f03b6))))) (q (q (q (q (w 0xe3c3f140a58186 0xd4c17f80c10d42 0xdc05282d3031a 0x94007808f00e6) (w 0x1ce03b85fe801f 0x12b2052c00f035d 0x12e43c385a304ba 0xe340ab80c101ae)) (q (w 0x1af41a683110022 0x1cb425284d7011e 0x121c0028167027a 0x76c44585f3094e) (w 0x71c1c640118cb6 0x10ec21c8311076e 0x118c00840e585a6 0x76c44581f90cce))) (q (q (w 0x129426b852b01ca 0xb4c0ed83d50be6 0x168c26b879c8023 0x1f7c14584a50cd2) (w 0xd4c28280c10d42 0x2941698011006e 0x94007807303b6 0x38c0618068801f)) (q (w 0xd9406c400f801e 0x185c008c2d3019e 0x17dc04780c30c3a 0x1dc012800f0c46) (w 0xa5202bc057001f 0xb4c05e87a50bea 0x3c40182a100ae 0xe9404f81ae80af)))) (q (q (q (w 0x3e007805701a6 0x143400281670119 0x128c35984870e5a 0x23c2f987b3094e) (w 0x1c7445e400583b6 0xbc01e84cd00af 0x42410b402f8192 0x183a005c00b001a)) (q (w 0x1ce42fe83fd00aa 0x1dc2e8860d012e 0x194c0548694801b 0x13c01787de807b) (w 0x26c01b800b0bae 0x160ed808f000a 0x142e583650111 0x94006803d083e))) (q (q (w 0x2742c7400580ee 0x200c101869501e6 0x2e2ad83c30542 0x10f42b280570a61) (w 0x1f0c0218311033e 0x69c401835d0522 0x1c9c02182bc801b 0x195a017c8030f1a)) (q (w 0x1aac21c86590896 0x133426484a90a56 0x22ac1f78155042e 0x17b4017840711ba) (w 0x69c0068083012a 0xf0c0ed83fd0016 0x200c2ad82eb076e 0x3c1ea8077000a))))))) (q (q (q (q (q (q (w 0x2e42e8624800b 0x188c30a80ab0c3e 0x142002c00f000a 0x140413987c5051e) (w 0x225438f850d0622 0x17f425b860f072a 0x3c03b80970e72 0x21c0ba86fa801b)) (q (w 0x5a017c4130146 0x9bc1fa804d053a 0x2e4146817b00f2 0x5e03d8135016e) (w 0x77a01ec3550585 0x1e9a026c06d00d6 0xd42028c1990ec6 0x192c2c28007052e))) (q (q (w 0x23c2b180cd0bae 0x15cc10e846c800f 0x10c00a83090856 0x1ee4253804f0d66) (w 0x14400b80070fbe 0xe94026803d011e 0x9400681a7005e 0x3d2003c005001e)) (q (w 0x1bc18081a503f6 0x1bec1ca801b094a 0xd7c1b187a9029e 0x23c00385cb06ca) (w 0x140078025001a 0x33420f8014800f 0xe942098003001b 0x1400780070ab6)))) (q (q (q (w 0x15fc02680168007 0x156c02d802b007a 0x1ba405583a5014e 0xc31186150bee) (w 0x3c07f8077000a 0x156c0ed80648007 0xf0c3748189019a 0xcc401640058826)) (q (w 0xaa41e283b905b2 0x6440cf814b068a 0x192406683170136 0x161a003c1db011e) (w 0x67c079831100c6 0xedc324807f0cce 0x76c00380250ab6 0x1cc00283fd07aa))) (q (q (w 0xc30b800f0006 0x161c116805e800b 0x12a003c6670646 0x168c3b1822104c2) (w 0x12940268007002e 0x19a401e86fb074a 0x23c324807f035e 0xc00285ff004a)) (q (w 0x6ba003c077001e 0xc003855b074a 0xe0018617000a 0x13c40d780c30025) (w 0x46c0338360800b 0x2f405f82470f4a 0x44c14580d7053a 0x2b2003c75f05a6))))) (q (q (q (q (w 0x215c11a80c50686 0x1c0b481170086 0xf0c16986a10ebe 0x3fc00280078226) (w 0x14da002c1a70006 0x21c23083830806 0x62406683170026 0x940478413035e)) (q (w 0x1dc02481db0062 0x54c2c186d0801f 0x10c11a81c102b6 0x1924019816503a2) (w 0xb24358401b8226 0x6fc1e881810812 0x7440218857046a 0x1dc0248031004a))) (q (q (w 0x8c27e88be8057 0x1cac39783990a62 0xac0d48033008e 0xf14066808f01fe) (w 0x3c1fe8317033e 0x1240ed8031004a 0x67c1dc851d00ee 0xf5407f801b062e)) (q (w 0x1240ed8031004a 0x8e00783fd00ee 0x2c40ff80cb0921 0x1dc02480ff0046) (w 0x187c00586168047 0x2e31186150156 0x1f407f801b0161 0x3c01183fd076e)))) (q (q (q (w 0xc4012800b03b6 0x69c03b80030092 0x4c3304005800a 0x3e1f185268017) (w 0xcc00980b50189 0xc061800f01ce 0x8241b5400f800a 0x54c08881e904f6)) (q (w 0x7440e0823502b6 0x45a009c3a50086 0xf4009811b002e 0x2a00bc3a5009a) (w 0x69c00b8413001a 0xc408980ff001e 0x1ba4005c0050006 0x47c2af81a70026))) (q (q (w 0xc089800b0c2e 0x161c38003800a 0xe3c08a80bb0049 0x91c01b838b0622) (w 0x1d74363835305a6 0x3fc03b865f0c0a 0x2e06080050006 0x2c21080090259)) (q (w 0x632005c003019a 0x12a408280370eca 0x10440c0824b09b6 0xb4c1e081db0812) (w 0x1a7c0f680ae801b 0x60c004875f006e 0x3e16983250796 0x3c012808f0021)))))) (q (q (q (q (q (w 0x574038800d0de6 0x162006c0770006 0x1a241ca853b0432 0x1b64041842103b6) (w 0x3e03b815d0de6 0x4fc25680011035 0x1e1c1258217032a 0x8ac11484d7090e)) (q (w 0x40c14084a5094e 0x108433585d9001e 0x1dc0ae81db07fa 0xa418240018de6) (w 0x10ec21c831107be 0x1a5c24483950042 0x19cc2ee81db07fa 0x1bcc341812d0106))) (q (q (w 0x92a007c07702ba 0x40c25284d71202 0x1b640388001001e 0x5740ed83c1025a) (w 0x2c36c800d00ee 0x1f12000c003000a 0x15ac28080390776 0xb5c42b81050a1a)) (q (w 0x1a240e980d1112a 0x7b421085d90b16 0x214194801506ae 0x3e1fe80830116) (w 0x1a2406e819d0d3d 0x128c28680150842 0x1dc0ae800f0206 0xf64369400f8de6)))) (q (q (q (w 0xa9c02186b3026e 0x129c1c98391072a 0x2843e787b9009e 0x94049808f0fbe) (w 0x4b400086f3001e 0x2c36c815d001a 0x69c002800300ee 0x10c16982a28003)) (q (w 0xc400280030066 0xc36c81a70002 0x140422082fc800b 0x1be439d850d052e) (w 0x108434b400b872a 0x17417f800b0d12 0x704379836502b2 0x4b40e88043019a))) (q (q (w 0xc08980330bd6 0x1240188025011e 0x1b6400280770002 0x600187010006) (w 0xe3c09482250a75 0x10842e280038d42 0x17343aa85c905a6 0x42df85cf004e)) (q (w 0x2cc2e240058076 0x14ec210835d06ca 0x17342e485cf0ab2 0x1400085bf004e) (w 0x143c1308306800b 0x3602985ea8017 0x1732002c03b0009 0x173c21085c50006))))) (q (q (q (q (w 0x42e485bf05a6 0x14ec09a833a8007 0x173c25085cd0196 0x16fc2e480030b7a) (w 0xe00280010b6e 0x189431183a10a75 0x844350400f8c3e 0x4c40d382d3008a)) (q (w 0x4e00280030023 0x195c2c2822d0201 0x3e2ea800e802f 0x6e1ae88030d4d) (w 0x1234096876f0d11 0x152428685010a32 0x1d8440140218a1e 0x26400d81b70042))) (q (q (w 0x140431e401b8842 0x6dc266850d002e 0x6c0128323031e 0x3c44d81a7008a) (w 0xdf432940178132 0x3c00b86950d2e 0x4c409780130132 0x3e00280030256)) (q (w 0x1924334837d0ccd 0x3c30b85a30022 0xe00280030256 0x3e00180010ea9) (w 0xc034841f0039 0x1c1435f4003801e 0x155c2bb85a70b5e 0x8b421283fe801f)))) (q (q (q (w 0x1a24353858b097e 0x10843698421001e 0x3e3798701003a 0x3c008c091034d) (w 0x9c09781310256 0x3e00180050002 0x3c2df80110db1 0xec2007c0030002)) (q (w 0x1dc405180c70016 0x4ac44d84130d52 0x9c37480c3025e 0xc0028001083e) (w 0x3c0d7800f00d2 0x160b781a68007 0x69a005c5c3034d 0x138c0d3400f918a))) (q (q (w 0x4e1b981a68023 0x69a00bc18b034d 0x1c0d3401b91ba 0x760188024800f) (w 0x32010c0010d85 0x3601080030226 0x1a42d9800709e1 0x16ca003c5c9083e)) (q (w 0x1c2ac841f0a76 0x17242e685cf06ca 0xc00e80010b7e 0x107c0344007801a) (w 0x1c0208002801b 0x1dc00087768007 0xb4c20640018006 0xb4c35183c10002))))))))) (q (q (q (q (q (w 0x46404040038002 0x2003c0010a46 0x434000401d83ca 0x8e0f880008043) (w 0x2013c0df0001 0x36c0004029849e 0xb606a80008057 0x2017c2510001)) (q (w 0x95c000403184a6 0x7e00f80008067 0x201cc24d0001 0xb7c000403b8476) (w 0x1061218000807b 0x2021c36d0001 0x86c000400f801e 0x11e3f48000808b))) (q (q (w 0x200cc0190001 0x1664000404983ce 0x4600880008097 0x2009c0130001) (w 0x2164000404d84aa 0x5e00b8000809f 0x54a000c0350001 0x3840034005800a)) (q (w 0xe0018386806b 0x461e08011070d 0xec028c021070d 0xde434f403b8022) (w 0x10408284a30a1a 0xb400780151136 0x12c03a8005006e 0x14401d80c10006)))) (q (q (q (w 0x8c01740038022 0xe0018386800b 0x4c392802d022d 0xa4025845a8027) (w 0x4400983bf000a 0x1b6401d80510006 0xc015803a8007 0x24022800c8007)) (q (w 0x28c0438430800b 0x940d7819b0826 0x4602283c30ab6 0x6bc01a80470131) (w 0x1400880450027 0xcac14940058006 0xcfc1a440118086 0xa640183ef0652))) (q (q (w 0x186c28c8429012d 0x443b18029004a 0x2c1e48037002e 0x12402382710082) (w 0x1340188045035e 0x1400180450026 0x194a002c033003e 0x21c20f80090862)) (q (w 0x66c05181af00d2 0xf0c001855b004a 0x1401180098042 0x18dc0f7827a8017) (w 0xc00e815300c2 0x8a008c039003e 0x2c08980110786 0x54a002c0050042))))) (q (q (q (w 0x6c027800b8032 0xf2002c0050006 0x1d3401f40118036 0x1f7c25280a30826) (w 0x4e04c8755012e 0x2640038021035d 0x260028009005a 0x5200bc0270009)) (q (w 0x8400280c1001a 0x1c0d740098012 0x4400740078132 0x3e004800d8006) (w 0x156c012802d0025 0xf0c00280c10006 0x1a007c017001e 0x3c004800d005a))) (w 0x12c0054005800a 0x1400480030036 0x100ee 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h23 h55 h59 h61 h67 h69 h73 h95 h96 h97 h103 h120 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456510 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1323 82),(R u55 Z2704 55),Z4042⟩,⟨Z498,(R u34 (R u1 Z1668 1) 34),Z3325,Z4153⟩,⟨Z725,Z2025,Z3733,Z725⟩,⟨Z1023,(R (R Z2300 u47 47) u61 61),Z3926,Z1023⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1390 u95 95) u123 123),(R u63 (R u55 Z2811 55) 63),Z4062⟩,⟨(R Z563 u67 67),(R u103 Z1789 103),Z3456,(R Z563 u67 67)⟩,⟨Z788,(R u73 Z2097 73),Z3799,Z788⟩,⟨(R u82 Z1103 82),Z2345,Z3951,(R u82 Z1103 82)⟩⟩,⟨⟨(R u103 Z335 103),(R Z1444 u124 124),(R (R Z2959 u123 123) u125 125),(R Z4120 u120 120)⟩,⟨Z618,(R u98 Z1838 98),Z3525,Z618⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2160 98),Z3863,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2538 u81 81) u97 97),Z3973,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1510,Z3086,(R Z4136 u112 112)⟩,⟨Z671,(R u98 Z1932 98),Z3620,Z671⟩,⟨(R (R Z964 u67 67) u81 81),Z2226,Z3904,(R (R Z964 u67 67) u81 81)⟩,⟨(R u73 Z1264 73),(R u55 Z2613 55),(R Z4020 u23 23),(R u73 Z1264 73)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1332 82),(R (R Z2747 u119 119) u125 125),(R Z4046 u120 120)⟩,⟨Z522,(R u34 (R Z1729 u2 2) 34),Z3335,(R Z4157 u126 126)⟩,⟨(R (R Z750 u31 31) u47 47),Z2031,Z3741,(R (R Z750 u31 31) u47 47)⟩,⟨Z1058,(R (R Z2325 u111 111) u125 125),Z3933,Z1058⟩⟩,⟨⟨(R u1 Z213 1),Z1398,(R u55 Z2863 55),Z4083⟩,⟨Z593,(R u34 Z1801 34),Z3465,Z593⟩,⟨Z805,(R u73 Z2106 73),Z3833,Z805⟩,⟨(R u82 Z1113 82),(R (R Z2381 u112 112) u126 126),Z3956,(R u82 Z1113 82)⟩⟩,⟨⟨Z353,(R (R Z1471 u31 31) u61 61),Z2965,(R Z4124 u112 112)⟩,⟨Z632,Z1852,Z3574,Z632⟩,⟨(R u82 Z907 82),(R (R Z2191 u47 47) u59 59),Z3874,(R u82 Z907 82)⟩,⟨(R u96 Z1210 96),(R u34 (R u18 Z2560 18) 34),(R Z3977 u120 120),(R u96 Z1210 96)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u96 Z1538 96),(R (R Z3093 u59 59) u64 64),(R (R Z4140 u112 112) u126 126)⟩,⟨Z702,(R u98 Z1942 98),Z3639,Z702⟩,⟨(R u18 Z974 18),Z2231,Z3911,(R u18 Z974 18)⟩,⟨(R u73 Z1271 73),(R (R Z2642 u119 119) u123 123),(R Z4027 u23 23),(R u73 Z1271 73)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1363 u31 31) u59 59),(R (R Z2752 u119 119) u125 125),Z4051⟩,⟨(R u73 Z539 73),(R u98 Z1740 98),Z3385,(R Z4161 u126 126)⟩,⟨(R (R Z776 u95 95) u111 111),Z2064,Z3760,(R (R Z776 u95 95) u111 111)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2330,Z3937,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z293,(R Z1420 u32 32),(R Z2885 u64 64),(R Z4095 u120 120)⟩,⟨Z605,(R u34 Z1812 34),Z3491,Z605⟩,⟨(R u96 Z811 96),(R u34 Z2128 34),Z3840,(R u96 Z811 96)⟩,⟨(R u82 Z1120 82),(R (R Z2458 u47 47) u64 64),(R Z3960 u126 126),(R u82 Z1120 82)⟩⟩,⟨⟨Z385,(R (R Z1495 u95 95) u125 125),Z2977,Z4128⟩,⟨(R u73 Z645 73),Z1886,Z3582,(R u73 Z645 73)⟩,⟨(R u82 Z914 82),Z2198,Z3879,(R u82 Z914 82)⟩,⟨(R u96 Z1216 96),(R u98 (R u82 Z2586 82) 98),Z3983,(R u96 Z1216 96)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u128 (R u96 Z1647 96) 128),(R (R Z3199 u61 61) u64 64),Z4144⟩,⟨Z717,(R u98 Z1949 98),Z3661,Z717⟩,⟨(R u82 Z998 82),Z2242,Z3915,(R u82 Z998 82)⟩,⟨(R u73 Z1280 73),(R (R Z2646 u119 119) u123 123),(R Z4031 u23 23),(R u73 Z1280 73)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1369,Z2773,Z4057⟩,⟨Z548,(R Z1769 u39 39),Z3437,(R Z4165 u124 124)⟩,⟨Z781,(R Z2089 u9 9),Z3764,Z781⟩,⟨(R u18 Z1083 18),Z2337,(R Z3943 u23 23),(R u18 Z1083 18)⟩⟩,⟨⟨Z302,(R u96 Z1426 96),(R (R Z2934 u59 59) u61 61),Z4116⟩,⟨Z614,(R u98 Z1828 98),Z3500,Z614⟩,⟨(R u96 Z820 96),(R u98 Z2148 98),Z3858,(R u96 Z820 96)⟩,⟨Z1161,Z2511,Z3967,Z1161⟩⟩,⟨⟨Z400,Z1500,Z3001,(R Z4132 u126 126)⟩,⟨Z654,(R u34 Z1910 34),Z3593,Z654⟩,⟨Z948,(R (R Z2221 u111 111) u123 123),Z3897,Z948⟩,⟨Z1236,(R u55 Z2600 55),Z4005,Z1236⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R u128 (R u96 Z1652 96) 128),Z3318,Z4148⟩,⟨Z721,(R (R (R u103 Z2008 103) u111 111) u119 119),Z3718,Z721⟩,⟨(R u82 Z1009 82),(R (R Z2275 u112 112) u124 124),Z3919,(R u82 Z1009 82)⟩,⟨(R u18 Z1303 18),Z2670,Z4036,(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R u82 Z1325 82),(R u55 Z2712 55),Z4043⟩,⟨Z512,(R u34 (R u1 Z1669 1) 34),Z3327,(R Z4154 u120 120)⟩,⟨(R (R Z747 u31 31) u47 47),Z2026,Z3735,(R (R Z747 u31 31) u47 47)⟩,⟨(R Z1046 u23 23),(R (R Z2302 u47 47) u61 61),Z3929,(R Z1046 u23 23)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1392 u95 95) u123 123),(R u63 (R u55 Z2817 55) 63),(R Z4063 u124 124)⟩,⟨Z565,(R (R Z1796 u67 67) u97 97),Z3460,Z565⟩,⟨Z790,(R u73 Z2100 73),Z3823,Z790⟩,⟨(R u82 Z1107 82),Z2362,(R Z3952 u112 112),(R u82 Z1107 82)⟩⟩,⟨⟨(R u103 Z336 103),Z1447,(R (R Z2960 u123 123) u125 125),Z4121⟩,⟨Z621,(R u98 Z1839 98),Z3553,Z621⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2161 98),Z3866,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2539 u81 81) u97 97),Z3974,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R u96 Z1527 96),Z3087,(R (R Z4137 u112 112) u120 120)⟩,⟨Z678,(R u98 Z1936 98),Z3632,Z678⟩,⟨(R (R Z967 u67 67) u81 81),Z2228,Z3907,(R (R Z967 u67 67) u81 81)⟩,⟨Z1265,Z2623,(R Z4023 u23 23),Z1265⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1334 82),(R (R Z2748 u119 119) u125 125),Z4047⟩,⟨Z529,(R u98 Z1735 98),Z3337,(R Z4158 u120 120)⟩,⟨(R (R Z773 u95 95) u111 111),(R u103 Z2041 103),Z3756,(R (R Z773 u95 95) u111 111)⟩,⟨Z1064,(R (R Z2326 u111 111) u125 125),Z3934,Z1064⟩⟩,⟨⟨Z262,Z1403,(R u55 Z2865 55),(R Z4085 u112 112)⟩,⟨Z594,(R u34 Z1802 34),Z3467,Z594⟩,⟨(R u96 Z806 96),(R u73 Z2109 73),Z3835,(R u96 Z806 96)⟩,⟨(R u82 Z1114 82),Z2448,(R Z3957 u120 120),(R u82 Z1114 82)⟩⟩,⟨⟨Z380,(R (R Z1473 u31 31) u61 61),Z2966,Z4125⟩,⟨Z633,(R Z1875 u39 39),Z3575,Z633⟩,⟨(R u82 Z909 82),(R (R Z2193 u47 47) u59 59),Z3875,(R u82 Z909 82)⟩,⟨Z1211,(R u34 (R u18 Z2561 18) 34),Z3978,Z1211⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u96 Z1540 96),(R (R Z3094 u59 59) u64 64),Z4141⟩,⟨Z703,(R u98 Z1943 98),Z3641,Z703⟩,⟨(R u18 Z981 18),Z2233,Z3912,(R u18 Z981 18)⟩,⟨(R u73 Z1273 73),(R Z2643 u119 119),(R Z4028 u23 23),(R u73 Z1273 73)⟩⟩⟩,⟨⟨⟨Z184,(R (R Z1364 u31 31) u59 59),Z2753,Z4054⟩,⟨(R u73 Z541 73),(R u98 Z1742 98),Z3412,(R Z4162 u120 120)⟩,⟨Z777,Z2065,Z3761,Z777⟩,⟨Z1076,Z2331,(R Z3938 u124 124),Z1076⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u96 Z1421 96),Z2912,Z4097⟩,⟨Z611,(R u34 Z1815 34),Z3495,Z611⟩,⟨Z814,(R u34 Z2135 34),Z3841,Z814⟩,⟨(R u82 Z1121 82),(R (R Z2459 u47 47) u64 64),(R Z3963 u23 23),(R u82 Z1121 82)⟩⟩,⟨⟨Z386,(R (R Z1496 u95 95) u125 125),Z2978,(R Z4129 u120 120)⟩,⟨Z648,(R u103 Z1892 103),Z3585,Z648⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2205,Z3881,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R u96 Z1222 96),(R u98 (R u82 Z2587 82) 98),Z3985,(R u96 Z1222 96)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u128 (R u96 Z1648 96) 128),(R (R Z3200 u61 61) u64 64),(R Z4145 u120 120)⟩,⟨Z718,(R u98 Z1950 98),Z3670,Z718⟩,⟨(R u82 Z999 82),Z2253,(R Z3916 u124 124),(R u82 Z999 82)⟩,⟨(R Z1283 u81 81),Z2647,(R (R Z4032 u23 23) u124 124),(R Z1283 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z1370,Z2789,Z4059⟩,⟨(R u73 Z550 73),(R u103 Z1777 103),Z3439,(R Z4166 u126 126)⟩,⟨Z782,Z2093,Z3765,Z782⟩,⟨(R u18 Z1087 18),Z2339,Z3944,(R u18 Z1087 18)⟩⟩,⟨⟨Z305,Z1428,(R (R Z2935 u59 59) u61 61),Z4117⟩,⟨Z615,(R u98 Z1829 98),Z3505,Z615⟩,⟨(R Z825 u112 112),(R u98 Z2151 98),Z3859,(R Z825 u112 112)⟩,⟨Z1167,Z2513,Z3970,Z1167⟩⟩,⟨⟨Z403,Z1507,(R (R Z3012 u124 124) u126 126),(R Z4133 u112 112)⟩,⟨(R u73 Z656 73),(R u34 Z1911 34),Z3595,(R u73 Z656 73)⟩,⟨Z950,(R (R Z2222 u111 111) u123 123),(R Z3900 u23 23),Z950⟩,⟨Z1248,(R u55 Z2601 55),Z4007,Z1248⟩⟩,⟨⟨(R u73 Z486 73),(R u96 (R Z1653 u95 95) 96),Z3319,(R Z4149 u124 124)⟩,⟨Z722,(R (R (R u103 Z2009 103) u111 111) u119 119),Z3719,Z722⟩,⟨(R u82 Z1010 82),Z2276,(R Z3922 u23 23),(R u82 Z1010 82)⟩,⟨(R u18 Z1306 18),(R (R Z2699 u120 120) u124 124),Z4039,(R u18 Z1306 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u82 Z1328 82),Z2736,Z4044⟩,⟨Z518,(R u34 Z1719 34),Z3328,Z4155⟩,⟨(R (R Z748 u31 31) u47 47),Z2028,Z3737,(R (R Z748 u31 31) u47 47)⟩,⟨Z1051,Z2307,Z3930,Z1051⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1393 u95 95) u123 123),(R u55 Z2860 55),(R Z4064 u126 126)⟩,⟨Z588,Z1799,Z3462,Z588⟩,⟨Z792,Z2102,Z3826,Z792⟩,⟨(R u82 Z1108 82),Z2364,Z3954,(R u82 Z1108 82)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z1469 u31 31) u61 61),(R (R Z2961 u123 123) u125 125),(R Z4122 u124 124)⟩,⟨Z622,(R u98 Z1840 98),Z3560,Z622⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2163 98),Z3868,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1182,(R u34 (R u18 Z2551 18) 34),Z3975,Z1182⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u96 Z1528 96),Z3091,(R Z4138 u112 112)⟩,⟨Z694,(R u98 Z1937 98),Z3633,Z694⟩,⟨Z970,Z2229,Z3908,Z970⟩,⟨(R u73 Z1267 73),Z2636,(R Z4024 u23 23),(R u73 Z1267 73)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1337,(R Z2749 u119 119),(R Z4048 u124 124)⟩,⟨Z530,(R u98 Z1736 98),Z3339,Z4159⟩,⟨(R (R Z774 u95 95) u111 111),(R u103 Z2044 103),Z3758,(R (R Z774 u95 95) u111 111)⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2328 u111 111) u125 125),Z3935,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z287,Z1404,(R u55 Z2866 55),Z4091⟩,⟨Z599,(R u34 Z1810 34),Z3488,Z599⟩,⟨Z808,(R u34 Z2122 34),Z3837,Z808⟩,⟨(R u82 Z1115 82),Z2453,Z3958,(R u82 Z1115 82)⟩⟩,⟨⟨Z382,Z1478,Z2968,Z4126⟩,⟨Z634,(R u103 Z1880 103),Z3578,Z634⟩,⟨(R u82 Z910 82),(R (R Z2195 u47 47) u59 59),Z3876,(R u82 Z910 82)⟩,⟨(R u96 Z1213 96),(R u98 (R u82 Z2577 82) 98),(R Z3979 u124 124),(R u96 Z1213 96)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R Z1551 u126 126),(R (R Z3096 u59 59) u64 64),Z4142⟩,⟨Z705,(R u98 Z1944 98),Z3644,Z705⟩,⟨(R u18 Z986 18),Z2235,Z3913,(R u18 Z986 18)⟩,⟨Z1274,(R Z2644 u123 123),(R Z4029 u23 23),Z1274⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1366 u31 31) u59 59),Z2767,Z4055⟩,⟨(R u73 Z542 73),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3417,(R (R Z4163 u120 120) u124 124)⟩,⟨Z778,Z2067,Z3762,Z778⟩,⟨(R u18 Z1081 18),Z2332,(R Z3939 u126 126),(R u18 Z1081 18)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1423,Z2922,Z4114⟩,⟨Z612,(R u98 Z1826 98),Z3496,Z612⟩,⟨(R u96 Z815 96),(R u34 Z2137 34),Z3848,(R u96 Z815 96)⟩,⟨Z1156,(R (R Z2460 u47 47) u64 64),Z3964,Z1156⟩⟩,⟨⟨Z391,(R (R Z1497 u95 95) u125 125),Z2989,Z4130⟩,⟨(R u73 Z650 73),(R (R Z1903 u69 69) u97 97),Z3589,(R u73 Z650 73)⟩,⟨Z917,(R (R Z2217 u111 111) u123 123),Z3895,Z917⟩,⟨(R u96 Z1225 96),Z2594,Z3995,(R u96 Z1225 96)⟩⟩,⟨⟨(R u73 Z455 73),(R u128 (R u96 Z1650 96) 128),(R (R Z3201 u61 61) u64 64),(R Z4146 u120 120)⟩,⟨Z719,(R u103 Z1997 103),Z3703,Z719⟩,⟨(R u82 Z1000 82),Z2258,(R Z3917 u126 126),(R u82 Z1000 82)⟩,⟨(R u18 Z1297 18),Z2652,(R (R Z4033 u23 23) u126 126),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z1375,(R (R Z2805 u120 120) u126 126),Z4060⟩,⟨(R u73 Z551 73),(R u103 Z1778 103),Z3445,(R (R Z4167 u124 124) u126 126)⟩,⟨Z784,(R u73 Z2094 73),Z3773,Z784⟩,⟨(R u18 Z1089 18),Z2341,Z3945,(R u18 Z1089 18)⟩⟩,⟨⟨(R (R Z323 u23 23) u39 39),(R u96 Z1432 96),(R (R Z2938 u59 59) u61 61),Z4118⟩,⟨Z616,(R u98 Z1836 98),Z3506,Z616⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2154 98),Z3860,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2525,Z3971,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z404,Z1508,(R (R Z3017 u124 124) u126 126),(R Z4134 u112 112)⟩,⟨(R u73 Z657 73),(R u34 Z1916 34),Z3596,(R u73 Z657 73)⟩,⟨Z952,Z2223,Z3901,Z952⟩,⟨(R Z1260 u9 9),(R u55 Z2606 55),(R Z4009 u120 120),(R Z1260 u9 9)⟩⟩,⟨⟨(R u73 Z491 73),(R u34 (R u1 Z1663 1) 34),Z3321,(R Z4150 u124 124)⟩,⟨Z723,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3722,Z723⟩,⟨(R u82 Z1011 82),(R (R Z2297 u47 47) u61 61),Z3923,(R u82 Z1011 82)⟩,⟨(R u82 Z1316 82),Z2700,Z4040,(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R u82 Z1329 82),Z2745,Z4045⟩,⟨Z519,(R u34 Z1720 34),Z3333,(R Z4156 u124 124)⟩,⟨(R (R Z749 u31 31) u47 47),Z2029,Z3739,(R (R Z749 u31 31) u47 47)⟩,⟨Z1053,(R (R Z2323 u111 111) u125 125),(R Z3931 u112 112),Z1053⟩⟩,⟨⟨(R u1 Z212 1),Z1394,(R u55 Z2862 55),Z4081⟩,⟨Z590,(R u34 Z1800 34),Z3463,Z590⟩,⟨Z795,(R u73 Z2103 73),Z3829,Z795⟩,⟨(R u82 Z1109 82),(R (R Z2376 u112 112) u126 126),Z3955,(R u82 Z1109 82)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z1470 u31 31) u61 61),(R (R Z2964 u123 123) u125 125),(R Z4123 u126 126)⟩,⟨Z628,(R u98 Z1841 98),Z3572,Z628⟩,⟨(R u82 Z906 82),Z2170,Z3873,(R u82 Z906 82)⟩,⟨Z1198,(R u34 (R u18 Z2557 18) 34),Z3976,Z1198⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u96 Z1529 96),(R (R Z3092 u59 59) u64 64),(R (R Z4139 u112 112) u124 124)⟩,⟨Z695,(R u98 Z1938 98),Z3637,Z695⟩,⟨(R u18 Z972 18),Z2230,(R Z3909 u112 112),(R u18 Z972 18)⟩,⟨Z1268,(R (R Z2641 u119 119) u123 123),(R (R Z4025 u23 23) u112 112),Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1341,(R (R Z2750 u119 119) u125 125),(R Z4049 u126 126)⟩,⟨Z531,(R u98 Z1739 98),Z3341,(R Z4160 u124 124)⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z2063 u112 112) u120 120),Z3759,(R (R Z775 u95 95) u111 111)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2329,(R Z3936 u120 120),(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z288,Z1414,(R u55 Z2869 55),Z4093⟩,⟨Z601,(R u34 Z1811 34),Z3489,Z601⟩,⟨(R u96 Z809 96),(R u34 Z2125 34),Z3839,(R u96 Z809 96)⟩,⟨(R u82 Z1119 82),(R (R Z2456 u47 47) u64 64),(R Z3959 u124 124),(R u82 Z1119 82)⟩⟩,⟨⟨Z383,Z1479,Z2971,Z4127⟩,⟨(R Z643 u9 9),(R u103 Z1881 103),Z3579,(R Z643 u9 9)⟩,⟨(R u82 Z912 82),(R (R Z2196 u47 47) u59 59),Z3878,(R u82 Z912 82)⟩,⟨Z1214,(R u98 (R u82 Z2583 82) 98),(R Z3980 u126 126),Z1214⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u128 (R u96 Z1645 96) 128),(R (R Z3198 u61 61) u64 64),Z4143⟩,⟨Z714,(R u98 Z1948 98),Z3651,Z714⟩,⟨(R u82 Z997 82),Z2240,(R Z3914 u120 120),(R u82 Z997 82)⟩,⟨(R u73 Z1277 73),(R (R Z2645 u119 119) u123 123),(R (R Z4030 u23 23) u120 120),(R u73 Z1277 73)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1367 u31 31) u59 59),Z2768,(R Z4056 u112 112)⟩,⟨Z545,Z1746,Z3432,(R (R Z4164 u120 120) u126 126)⟩,⟨Z779,Z2076,Z3763,Z779⟩,⟨(R u18 Z1082 18),Z2333,Z3940,(R u18 Z1082 18)⟩⟩,⟨⟨Z300,(R u96 Z1425 96),(R (R Z2933 u59 59) u61 61),(R Z4115 u112 112)⟩,⟨Z613,(R u98 Z1827 98),Z3498,Z613⟩,⟨(R u96 Z817 96),(R u98 Z2145 98),Z3854,(R u96 Z817 96)⟩,⟨Z1158,Z2488,Z3965,Z1158⟩⟩,⟨⟨Z398,(R (R Z1499 u95 95) u125 125),Z2990,(R Z4131 u124 124)⟩,⟨(R u73 Z651 73),Z1905,Z3591,(R u73 Z651 73)⟩,⟨(R Z940 u23 23),(R (R Z2219 u111 111) u123 123),Z3896,(R Z940 u23 23)⟩,⟨Z1235,Z2597,Z3997,Z1235⟩⟩,⟨⟨Z459,(R u128 (R u96 Z1651 96) 128),Z3317,Z4147⟩,⟨Z720,(R (R (R u103 Z2005 103) u111 111) u119 119),Z3716,Z720⟩,⟨(R u82 Z1007 82),(R (R Z2270 u112 112) u124 124),Z3918,(R u82 Z1007 82)⟩,⟨(R u18 Z1299 18),Z2664,Z4034,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z1389 u95 95) u123 123),(R u63 (R u55 Z2808 55) 63),(R Z4061 u120 120)⟩,⟨(R u73 Z554 73),Z1780,Z3452,(R u73 Z554 73)⟩,⟨Z786,Z2096,Z3774,Z786⟩,⟨(R u18 Z1094 18),Z2343,Z3950,(R u18 Z1094 18)⟩⟩,⟨⟨Z334,(R u96 Z1437 96),Z2958,Z4119⟩,⟨Z617,(R u98 Z1837 98),Z3521,Z617⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2157 98),Z3861,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2537 u81 81) u97 97),(R Z3972 u112 112),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z405,Z1509,Z3085,(R Z4135 u112 112)⟩,⟨(R u73 Z663 73),(R u34 Z1918 34),Z3613,(R u73 Z663 73)⟩,⟨Z961,Z2224,Z3902,Z961⟩,⟨Z1262,(R u55 Z2607 55),(R Z4017 u23 23),Z1262⟩⟩,⟨⟨Z497,(R u34 (R u1 Z1666 1) 34),Z3323,(R Z4152 u126 126)⟩,⟨Z724,Z2011,Z3724,Z724⟩,⟨(R u82 Z1012 82),(R (R Z2299 u47 47) u61 61),Z3924,(R u82 Z1012 82)⟩,⟨(R u82 Z1319 82),(R u55 Z2703 55),(R Z4041 u112 112),(R u82 Z1319 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
