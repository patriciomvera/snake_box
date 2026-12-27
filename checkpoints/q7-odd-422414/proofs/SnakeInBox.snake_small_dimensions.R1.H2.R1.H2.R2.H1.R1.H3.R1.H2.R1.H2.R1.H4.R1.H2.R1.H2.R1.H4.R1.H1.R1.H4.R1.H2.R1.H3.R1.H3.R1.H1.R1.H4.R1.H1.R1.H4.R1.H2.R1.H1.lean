import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s2564823 : Store4 := (node (node (node (node (node (lf 17314234378) (lf 4094124077) (lf 3228003) (lf 17314234378)) (node (lf 14429659287) (lf 1504246261309030414) (lf 1917034) (lf 14429659287)) (node (lf 11745435815) (lf 6241820701) (lf 11745435815) (lf 11745435815)) (node (lf 401425) (lf 3162371) (lf 401425) (lf 401425))) (node (node (lf 5033287691) (lf 1745097) (lf 3244411) (lf 5033287691)) (node (lf 17044376608787) (lf 114912656949392) (lf 17044376608787) (lf 17044376608787)) (node (lf 12416589993) (lf 16242262243) (lf 12416589993) (lf 12416589993)) (node (lf 133053122248883) (lf 3490079) (lf 133053122248883) (lf 133053122248883))) (node (node (lf 11745353871) (lf 15503909063) (lf 86871619387416) (lf 11745353871)) (node (lf 1288046537603203086) (lf 14832836821) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 128654538801323) (lf 129207784521898) (lf 128654538801323) (lf 128654538801323)) (node (lf 1396146124410372118) (lf 3424567) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 3422773267) (lf 15772262603) (lf 1294366) (lf 3422773267)) (node (lf 270361) (lf 5973401673) (lf 270361) (lf 270361)) (node (lf 1360113478899417102) (lf 134156727894226) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 1531963) (lf 3359055) (lf 1531963) (lf 1531963)))) (node (node (node (lf 1237135) (lf 11658617006051033448476) (lf 3211625) (lf 1237135)) (node (lf 14429905047) (lf 114363102478478) (lf 14429905047) (lf 14429905047)) (node (lf 15503532199) (lf 14832738461) (lf 15503532199) (lf 15503532199)) (node (lf 97318323159184) (lf 3350935) (lf 97318323159184) (lf 97318323159184))) (node (node (lf 112161730035853) (lf 47834058006599) (lf 83572547584016) (lf 112161730035853)) (node (lf 12550660251) (lf 14430150867) (lf 12550660251) (lf 12550660251)) (node (lf 15637881001) (lf 127558852821158) (lf 15637881001) (lf 15637881001)) (node (lf 3825639445) (lf 3260709) (lf 3825639445) (lf 3825639445))) (node (node (lf 927837191354318991) (lf 14027399367) (lf 117657945423896) (lf 927837191354318991)) (node (lf 87971601760398) (lf 1540279456911474710) (lf 87971601760398) (lf 87971601760398)) (node (lf 4094042157) (lf 15906726093) (lf 4094042157) (lf 4094042157)) (node (lf 101167352135830) (lf 3375425) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 1237015) (lf 5436448781) (lf 117659958689846) (lf 1237015)) (node (lf 88521290514584) (lf 119311374647496) (lf 88521290514584) (lf 88521290514584)) (node (lf 96768768688294) (lf 16443662549) (lf 96768768688294) (lf 96768768688294)) (node (lf 3959840811) (lf 3342675) (lf 3959840811) (lf 3959840811)))) (node (node (node (lf 1630359) (lf 12685107357) (lf 3375473) (lf 1630359)) (node (lf 119309428007061) (lf 5436465229) (lf 119309428007061) (lf 119309428007061)) (node (lf 15503646887) (lf 193520221224992) (lf 15503646887) (lf 15503646887)) (node (lf 32439284424723) (lf 3547567) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 43433863553039) (lf 127007486189767) (lf 100065222246416) (lf 43433863553039)) (node (lf 103914386186389) (lf 133055269994707) (lf 103914386186389) (lf 103914386186389)) (node (lf 58827026571307) (lf 1621353597059530792) (lf 58827026571307) (lf 58827026571307)) (node (lf 12148170901) (lf 3162411) (lf 12148170901) (lf 12148170901))) (node (node (lf 7674566190327676371080) (lf 15638143177) (lf 86871887822876) (lf 7674566190327676371080)) (node (lf 2214846493) (lf 119311441649815) (lf 2214846493) (lf 2214846493)) (node (lf 12684992683) (lf 202317388120112) (lf 12684992683) (lf 12684992683)) (node (lf 1515577) (lf 3178821) (lf 1515577) (lf 1515577))) (node (node (lf 47832447000599) (lf 15906480331) (lf 1523770) (lf 47832447000599)) (node (lf 1417385) (lf 14832787659) (lf 1417385) (lf 1417385)) (node (lf 1450033) (lf 942139) (lf 1450033) (lf 1450033)) (node (lf 102816351084699) (lf 3490135) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 11342651529) (lf 175925618933792) (lf 3252619) (lf 11342651529)) (node (lf 7969822186296669536392) (lf 663569) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 7046897705) (lf 194621209395299) (lf 7046897705) (lf 7046897705)) (node (lf 133602945179827) (lf 3359007) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 10671497359) (lf 15503794375) (lf 126453501706256) (lf 10671497359)) (node (lf 1302559) (lf 14564368595) (lf 1302559) (lf 1302559)) (node (lf 129204361732267) (lf 130307900137643) (lf 129204361732267) (lf 129204361732267)) (node (lf 1499191) (lf 3506479) (lf 1499191) (lf 1499191))) (node (node (lf 7674638256168252833928) (lf 1663051) (lf 102265185058846) (lf 7674638256168252833928)) (node (lf 270367) (lf 118761685827734) (lf 270367) (lf 270367)) (node (lf 15906250925) (lf 63228563054643) (lf 15906250925) (lf 15906250925)) (node (lf 101717107974297) (lf 3342661) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 47832447049751) (lf 14027432077) (lf 1687630) (lf 47832447049751)) (node (lf 1368103) (lf 14765670554) (lf 1368103) (lf 1368103)) (node (lf 401455) (lf 2007229) (lf 401455) (lf 401455)) (node (lf 846779546229620890) (lf 3473761) (lf 846779546229620890) (lf 846779546229620890))))) (node (node (node (node (lf 1171593) (lf 4094124061) (lf 3359079) (lf 1171593)) (node (lf 12282224791) (lf 1504245711217672206) (lf 1982578) (lf 12282224791)) (node (lf 127005338443943) (lf 6241755165) (lf 127005338443943) (lf 127005338443943)) (node (lf 97318524526737) (lf 3187075) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 2885902347) (lf 1745101) (lf 3342715) (lf 2885902347)) (node (lf 32437673631771) (lf 1728595) (lf 32437673631771) (lf 32437673631771)) (node (lf 11879653513) (lf 1892455) (lf 11879653513) (lf 11879653513)) (node (lf 133053390684339) (lf 3522847) (lf 133053390684339) (lf 133053390684339))) (node (node (lf 13892837519) (lf 5973352521) (lf 100065759117336) (lf 13892837519)) (node (lf 720663361889681550) (lf 16443449557) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 128655344107691) (lf 1941613) (lf 128655344107691) (lf 128655344107691)) (node (lf 101717107859607) (lf 3506487) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 99516339658901) (lf 15772278987) (lf 100067235512366) (lf 99516339658901)) (node (lf 270353) (lf 5973401625) (lf 270353) (lf 270353)) (node (lf 1360113478899384334) (lf 134156727894194) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 4094124083) (lf 3457359) (lf 4094124083) (lf 4094124083)))) (node (node (node (lf 1368207) (lf 12685107381) (lf 3342697) (lf 1368207)) (node (lf 963870386419859607) (lf 114363102445710) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12282355879) (lf 1810589) (lf 12282355879) (lf 12282355879)) (node (lf 1466419) (lf 3449251) (lf 1466419) (lf 1466419))) (node (node (lf 1171471) (lf 56630687948871) (lf 85771570872336) (lf 1171471)) (node (lf 85837127663781805736280084) (lf 133605092925651) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15637749897) (lf 127558852591782) (lf 15637749897) (lf 15637749897)) (node (lf 4094074901) (lf 3309861) (lf 4094074901) (lf 4094074901))) (node (node (lf 114910844559501) (lf 14564270279) (lf 126454038577176) (lf 114910844559501)) (node (lf 87421510402190) (lf 1540279456911376406) (lf 87421510402190) (lf 87421510402190)) (node (lf 3288702989) (lf 15906726061) (lf 3288702989) (lf 3288702989)) (node (lf 828762948696850582) (lf 3473729) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 17044108140563) (lf 7315628109) (lf 126456051843126) (lf 17044108140563)) (node (lf 88521290514576) (lf 119311374647448) (lf 88521290514576) (lf 88521290514576)) (node (lf 96768768688270) (lf 16443662517) (lf 96768768688270) (lf 96768768688270)) (node (lf 3959775259) (lf 3359063) (lf 3959775259) (lf 3959775259)))) (node (node (node (lf 1630375) (lf 851282596235411612) (lf 3457393) (lf 1630375)) (node (lf 119309428072601) (lf 5436465225) (lf 119309428072601) (lf 119309428072601)) (node (lf 3825541159) (lf 193520221159456) (lf 3825541159) (lf 3825541159)) (node (lf 63225610002451) (lf 3383707) (lf 63225610002451) (lf 63225610002451))) (node (node (lf 25840603750411) (lf 13893181639) (lf 102264245534736) (lf 25840603750411)) (node (lf 8117414157133615939732) (lf 5973385299) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 58827026554891) (lf 15638003880) (lf 58827026554891) (lf 58827026554891)) (node (lf 16443154611) (lf 3359023) (lf 16443154611) (lf 16443154611))) (node (node (lf 7674638247921714299016) (lf 14564270217) (lf 126454307012636) (lf 7674638247921714299016)) (node (lf 2214846489) (lf 118211661586583) (lf 2214846489) (lf 2214846489)) (node (lf 11611234445) (lf 202317387923504) (lf 11611234445) (lf 11611234445)) (node (lf 3825655861) (lf 3195205) (lf 3825655861) (lf 3825655861))) (node (node (lf 30238650327059) (lf 13758980237) (lf 117661569302606) (lf 30238650327059)) (node (lf 1482921) (lf 14832787611) (lf 1482921) (lf 1482921)) (node (lf 3288719405) (lf 876603) (lf 3288719405) (lf 3288719405)) (node (lf 103366643826858) (lf 3539287) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 92919001391241) (lf 696397) (lf 3449251) (lf 92919001391241)) (node (lf 7969822190145161576584) (lf 114912858316945) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11879653543) (lf 133606435250403) (lf 11879653543) (lf 11879653543)) (node (lf 133603213615283) (lf 3408159) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 11745239183) (lf 127008023109831) (lf 128652524994576) (lf 11745239183)) (node (lf 1288047087694594070) (lf 14832804051) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 129205167038635) (lf 129758144512202) (lf 129205167038635) (lf 129205167038635)) (node (lf 1396146674501828646) (lf 3522863) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 1812111379) (lf 1486246156249423882) (lf 117658348077086) (lf 1812111379)) (node (lf 2214830105) (lf 118211594469526) (lf 2214830105) (lf 2214830105)) (node (lf 15906349229) (lf 134706483716307) (lf 15906349229) (lf 15906349229)) (node (lf 101717107875993) (lf 3211591) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 10671562903) (lf 1695823) (lf 126458199326806) (lf 10671562903)) (node (lf 56628003282983) (lf 14765605018) (lf 56628003282983) (lf 56628003282983)) (node (lf 3288719377) (lf 1941693) (lf 3288719377) (lf 3288719377)) (node (lf 102816283967642) (lf 3490145) (lf 102816283967642) (lf 102816283967642))))) (node (node (node (node (lf 1237129) (lf 4094074909) (lf 3424615) (lf 1237129)) (node (lf 14429708439) (lf 114363102478534) (lf 14429708439) (lf 14429708439)) (node (lf 12282306727) (lf 1810645) (lf 12282306727) (lf 12282306727)) (node (lf 97318524493969) (lf 3293443) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 95118293082253) (lf 14228750536) (lf 3416479) (lf 95118293082253)) (node (lf 10671595675) (lf 47834460741651) (lf 10671595675) (lf 10671595675)) (node (lf 15637815465) (lf 1612345298024710182) (lf 15637815465) (lf 15637815465)) (node (lf 3825639475) (lf 3178789) (lf 3825639475) (lf 3825639475))) (node (node (lf 13892968591) (lf 7047094345) (lf 102264782405656) (lf 13892968591)) (node (lf 87971601793174) (lf 1761367) (lf 87971601793174) (lf 87971601793174)) (node (lf 4094009387) (lf 7315742765) (lf 4094009387) (lf 4094009387)) (node (lf 100617327796375) (lf 3277117) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 117108525703317) (lf 128656686547147) (lf 1425454) (lf 117108525703317)) (node (lf 88521357631641) (lf 119311441764505) (lf 88521357631641) (lf 88521357631641)) (node (lf 1360112928808026126) (lf 134156727763122) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 4094124075) (lf 3490127) (lf 4094124075) (lf 4094124075)))) (node (node (node (lf 1630351) (lf 103916399599773) (lf 3244397) (lf 1630351)) (node (lf 84628054252200188107210772) (lf 113813011087502) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 127005875364007) (lf 14832803997) (lf 127005875364007) (lf 127005875364007)) (node (lf 32439284441139) (lf 3482023) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 25840603766799) (lf 1468229559387750471) (lf 86871082516496) (lf 25840603766799)) (node (lf 85837127663781805736280076) (lf 16309199059) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1400875) (lf 127008761233574) (lf 1400875) (lf 1400875)) (node (lf 12416622771) (lf 3326245) (lf 12416622771) (lf 12416622771))) (node (node (lf 114910844690577) (lf 14564335817) (lf 128653061865496) (lf 114910844690577)) (node (lf 1318945) (lf 1540278906820018198) (lf 1318945) (lf 1318945)) (node (lf 7315365933) (lf 130307833036972) (lf 7315365933) (lf 7315365933)) (node (lf 101167352037526) (lf 3506497) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 30238650343447) (lf 14027432139) (lf 1490998) (lf 30238650343447)) (node (lf 88521156264080) (lf 119311374549144) (lf 88521156264080) (lf 88521156264080)) (node (lf 96768768655502) (lf 134706416484532) (lf 96768768655502) (lf 96768768655502)) (node (lf 103916399648939) (lf 3424599) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 891803995751956616) (lf 175925887434784) (lf 3482023) (lf 891803995751956616)) (node (lf 6789122479188201341064) (lf 663631) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3825606697) (lf 193519952724000) (lf 3825606697) (lf 3825606697)) (node (lf 11289920815357093109778) (lf 3490073) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 43433863536651) (lf 127008023060679) (lf 113259361976336) (lf 43433863536651)) (node (lf 8117414157133615939724) (lf 6241853525) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 10994736881380184383498) (lf 1925227) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 12685090997) (lf 3440943) (lf 12685090997) (lf 12685090997))) (node (node (lf 7674638256168252850316) (lf 15638012041) (lf 1277980) (lf 7674638256168252850316)) (node (lf 2214846489) (lf 118761685926086) (lf 2214846489) (lf 2214846489)) (node (lf 15906218155) (lf 202317119488048) (lf 15906218155) (lf 15906218155)) (node (lf 3825655849) (lf 3227973) (lf 3825655849) (lf 3825655849))) (node (node (lf 47830836371475) (lf 14832771277) (lf 126457662455886) (lf 47830836371475)) (node (lf 1482925) (lf 14161633435) (lf 1482925) (lf 1482925)) (node (lf 3288719401) (lf 207815348928570) (lf 3288719401) (lf 3288719401)) (node (lf 103366643826842) (lf 3318163) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 1812062219) (lf 178126521466952) (lf 3187075) (lf 1812062219)) (node (lf 7969822190145161560200) (lf 114912858284177) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416524455) (lf 15705358563) (lf 12416524455) (lf 12416524455)) (node (lf 133603213631667) (lf 3440927) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 13892722831) (lf 14430101703) (lf 1179664) (lf 13892722831)) (node (lf 1288047087694594062) (lf 16443416787) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 129205167055019) (lf 129758144512170) (lf 129205167055019) (lf 129205167055019)) (node (lf 1396146674501828630) (lf 3309875) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 1812127763) (lf 13893214411) (lf 126454441230366) (lf 1812127763)) (node (lf 2214830097) (lf 1777753) (lf 2214830097) (lf 2214830097)) (node (lf 1433647) (lf 134706483585203) (lf 1433647) (lf 1433647)) (node (lf 101717040857256) (lf 3162443) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 100615985504407) (lf 1504246261309063238) (lf 1753174) (lf 100615985504407)) (node (lf 56628540203047) (lf 14094516378) (lf 56628540203047) (lf 56628540203047)) (node (lf 401453) (lf 1810621) (lf 401453) (lf 401453)) (node (lf 1548349) (lf 3514795) (lf 1548349) (lf 1548349))))) (node (node (node (node (lf 1368201) (lf 4094009373) (lf 3539303) (lf 1368201)) (node (lf 118209782210711) (lf 936862535504150670) (lf 118209782210711) (lf 118209782210711)) (node (lf 127005875314855) (lf 1810637) (lf 127005875314855) (lf 127005875314855)) (node (lf 97318457409704) (lf 3326211) (lf 97318457409704) (lf 97318457409704))) (node (node (lf 112710479126669) (lf 1630279) (lf 3383707) (lf 112710479126669)) (node (lf 12550643867) (lf 1522279351851835410) (lf 12550643867) (lf 12550643867)) (node (lf 12416524425) (lf 127558852821190) (lf 12416524425) (lf 12416524425)) (node (lf 4094107701) (lf 3195173) (lf 4094107701) (lf 4094107701))) (node (node (lf 113811198828687) (lf 7047159881) (lf 113259898847256) (lf 113811198828687)) (node (lf 87971601793166) (lf 1540279456911474758) (lf 87971601793166) (lf 87971601793166)) (node (lf 7315234859) (lf 1639370194860736556) (lf 7315234859) (lf 7315234859)) (node (lf 101167352135846) (lf 3350935) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 116560313417877) (lf 6241755211) (lf 113261912113206) (lf 116560313417877)) (node (lf 88521357598865) (lf 119311441666201) (lf 88521357598865) (lf 88521357598865)) (node (lf 792729753094504590) (lf 133605831098546) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 4094124059) (lf 3539279) (lf 4094124059) (lf 4094124059)))) (node (node (node (lf 1368215) (lf 12685107373) (lf 3285391) (lf 1368215)) (node (lf 84628054252200188107210760) (lf 1712209) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 15503581351) (lf 14832738461) (lf 15503581351) (lf 15503581351)) (node (lf 63225610018867) (lf 3514795) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 43432789811215) (lf 118211393167559) (lf 95667175669776) (lf 43432789811215)) (node (lf 88521223397525) (lf 16309215443) (lf 88521223397525) (lf 88521223397525)) (node (lf 32438747504683) (lf 1908841) (lf 32438747504683) (lf 32438747504683)) (node (lf 12685058227) (lf 3162407) (lf 12685058227) (lf 12685058227))) (node (node (lf 6493974569610265067656) (lf 15638077641) (lf 1245208) (lf 6493974569610265067656)) (node (lf 2214846493) (lf 119311441748167) (lf 2214846493) (lf 2214846493)) (node (lf 11879686315) (lf 202317388120144) (lf 11879686315) (lf 11879686315)) (node (lf 100617260679318) (lf 3522881) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 47830836387863) (lf 14832738507) (lf 113262180548666) (lf 47830836387863)) (node (lf 160532187676712) (lf 119311240331416) (lf 160532187676712) (lf 160532187676712)) (node (lf 96218677297294) (lf 942187) (lf 96218677297294) (lf 96218677297294)) (node (lf 103916399583387) (lf 3473751) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 10268844169) (lf 175925887369248) (lf 3539313) (lf 10268844169)) (node (lf 7969714099905612644488) (lf 5436465169) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3288670217) (lf 1859683) (lf 3288670217) (lf 3288670217)) (node (lf 102816619602099) (lf 3391773) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 43433863667727) (lf 14430052551) (lf 117657408552976) (lf 43433863667727)) (node (lf 8117414157133615890572) (lf 5973385237) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 102816082665643) (lf 7315742763) (lf 102816082665643) (lf 102816082665643)) (node (lf 12416622741) (lf 3457327) (lf 12416622741) (lf 12416622741))) (node (node (lf 7674638256168252850312) (lf 8560262142083443769480) (lf 100066161770526) (lf 7674638256168252850312)) (node (lf 2214846481) (lf 118761685926038) (lf 2214846481) (lf 2214846481)) (node (lf 12685025453) (lf 1990771) (lf 12685025453) (lf 12685025453)) (node (lf 3825655833) (lf 3293509) (lf 3825655833) (lf 3825655833))) (node (node (lf 47832446984211) (lf 15906513101) (lf 128656685744206) (lf 47832446984211)) (node (lf 12081004712) (lf 14765670602) (lf 12081004712) (lf 12081004712)) (node (lf 3288719377) (lf 2007261) (lf 3288719377) (lf 3288719377)) (node (lf 103366643761306) (lf 3375457) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 2885804043) (lf 1679561) (lf 3219847) (lf 2885804043)) (node (lf 1269787) (lf 114912791199944) (lf 1269787) (lf 1269787)) (node (lf 15637749927) (lf 16242229475) (lf 15637749927) (lf 15637749927)) (node (lf 102266796671155) (lf 3473695) (lf 102266796671155) (lf 102266796671155))) (node (node (lf 96217938927759) (lf 15503843527) (lf 85772107743256) (lf 96217938927759)) (node (lf 1288047087694561294) (lf 14295916693) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 102266259734699) (lf 129758144315562) (lf 102266259734699) (lf 102266259734699)) (node (lf 1396146674501730326) (lf 3359031) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 5570224147) (lf 129206509478091) (lf 128653464518686) (lf 5570224147)) (node (lf 270365) (lf 5973401685) (lf 270365) (lf 270365)) (node (lf 1360113478899417126) (lf 133605898215603) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 101716906541208) (lf 3342667) (lf 101716906541208) (lf 101716906541208))) (node (node (lf 12282175639) (lf 1504246261309063182) (lf 1884262) (lf 12282175639)) (node (lf 1324114369164148775) (lf 1810525) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 401449) (lf 134156258083004) (lf 401449) (lf 401449)) (node (lf 4094124085) (lf 3539297) (lf 4094124085) (lf 4094124085))))))
set_option maxRecDepth 65536 in
private def p2564823 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ba242c2af05a9 0x9f2217c18102f2 0x9341124487852a 0xa3412482888913) (w 0x12360c0843c8917 0x100a247c02d02c1 0x109c1cc4403884e 0xf22248c3c90733)) (q (w 0xe441e74493884e 0xe7224ac219079f 0xf3224bc4050836 0x12661d08219071e) (w 0x126e19d835b05ed 0xbba24ec09f03e9 0xc6c193449f849a 0x128e17382248943))) (q (q (w 0xc52252c4270765 0xe641fb44a781b2 0xf5c1fa83aa8953 0x124c1d943ab81de) (w 0x124e13182f687af 0x1222255c2af05ed 0x12be14584ad84da 0xa6e14d829d0449)) (q (w 0x10321d1c3910745 0x8741a383d50832 0xf5609e816e868f 0x1042206c0fd02bd) (w 0x5e410c44b1894a 0xedc20a839e8967 0x12de11382c6896b 0xa3225cc08105b1)))) (q (q (q (w 0x4a40e344af895e 0xcaa25dc1070656 0x12d405e44bd821e 0x2f40fe849c897f) (w 0xe341e4839f042a 0xe4e1d983b70726 0x12b21d9c1ad033d 0x434194449d8572)) (q (w 0x85c24880be8983 0x131602380c68987 0xfea263c1db0129 0x13261e683fb87fa) (w 0xf92265c41507c5 0xf021f2c3b907fa 0x12a4189438b8716 0x133611d82848783))) (q (q (w 0x133e183825d05f5 0xeda251c2e50945 0xf2c0b183b7871a 0xefe21383be89a3) (w 0xe3c1e144d38792 0x135e1d081bf09ab 0xe741f6c41b07d9 0xfaa26dc2cb09b3)) (q (w 0xe2c1ce43eb884e 0xe461c883ba89bb 0xfda1ddc3070449 0xe3c1d044df87d6) (w 0xe861e8821c871f 0xe2607783890759 0x6a610e81a90755 0xcfa1d5c0a90195))))) (q (q (q (q (w 0x11c06543ad827a 0xf462688216808f 0xfdc1f0c42707c1 0x134626d80be884f) (w 0x2fa270c10d0655 0x6c403344e38932 0x58c25a80be89cb 0x13a61c6841289cf)) (q (w 0x56e0a8815b067d 0x312275c23f0515 0x3d40ee44ed81ca 0x9bc13244ef81e2) (w 0x892278c2f905fa 0x8f414644f38552 0x95e094825689eb 0x13de0d681b503e9))) (q (q (w 0x41d2841d0701 0x4c409984f981de 0x5841eb82168267 0xe0c1c0800089f7) (w 0xe0e008828a8703 0x113a0a1c14f0285 0x2a417c44fd83ae 0x140607e832489ff)) (q (w 0xcf2281c0430191 0x98c14645058686 0x104c1c683ca8a0f 0xeee18283ba871b) (w 0x134c0de441385ee 0x5aa284c21509a7 0x5aa285c15102ae 0xaf4158450d8236)))) (q (q (q (w 0x14460c2816c8a1f 0x7ea258c4b102c1 0x10741ee45138152 0x145613182fc87bb) (w 0xa32202c41b0809 0x4c16d441b8476 0x89228cc00f0a2f 0x3d40c4451b8582)) (q (w 0x127624e82d88313 0x77a28ec23d05b5 0x12c41a941df81e2 0x147e0ce81ce8963) (w 0xb5a290c19d03f5 0x98417d4523855e 0x128c25c4525860e 0x149e13182848973))) (q (q (w 0x14a616d824b05ad 0x10c6231802d0861 0x118e05d84d90591 0x9be17e826f05f1) (w 0xd9a295c06f0175 0x924195452d833a 0x99417b452f849e 0x6f426e80be8a63)) (q (w 0x6cc1ae836c8a67 0x14de05481f48a6b 0xb2c29cc4df0629 0x12a625483148a77) (w 0xb8c26d453d817a 0xb6a295c52b00de 0x14340b7453f8476 0x15061a4833a8a1b)))))) (q (q (q (q (q (w 0xfc22a1c0a5018d 0x2ea1f8c1bd09aa 0xa541a744a98952 0x1e426d80ba869f) (w 0x4140ed81cc89ab 0xf661ec821c89b7 0x151616a801105ad 0xa122a3c28f0509)) (q (w 0xd4a142c289001a 0x3c0e44549852a 0x8922a6c1c70a97 0x1e405d454f8692) (w 0x154e09081cc8aa3 0xc9e19380130651 0x104a2aac23f0659 0xe4064455784c2))) (q (q (w 0xc4a2adc0850ab3 0x2f22aec27f084e 0xf8e1f18415073e 0xb5220ac22b090d) (w 0xbc05e44878476 0x15860eb82188abf 0x226dc07f09b5 0xe1c0004385870a)) (q (w 0xe1e1d280ee8003 0x3ba1d2c3a701dd 0xf4c10e40ef8752 0xe9e2108374843b) (w 0xe5a1bac42306e9 0xff41ca4397884a 0xea620e83ae872b 0xe921d7c41d0761)))) (q (q (q (w 0x107c10e43a5883e 0xec620c8400843b 0xe12077c40f01dd 0xf1c000438587ea) (w 0xaf615e85348003 0x14aa1e3c2770699 0x80c10a43d381aa 0x7d40a8814087eb)) (q (w 0xe341a943fd83f6 0xe141de4401842e 0xef62748352870b 0x12da207c1290665) (w 0x5c410b44198546 0xf8e1f1827e883b 0xb6a20fc02f052e 0x1c416444218482))) (q (q (w 0x109605482fa8847 0xbda25bc2f50509 0xd52295c2a304b2 0xb6a1c6c219071a) (w 0xc3c1124535801a 0x8b413e430d861a 0xda41558360845b 0x158e1b58362861f)) (q (w 0xa0413e80210001 0x17c15383e90acb 0x99202fc2c70596 0x20416d426584e2) (w 0x9f4010825a84e3 0x9cc02840218502 0xa9e157854484e7 0xf7a165c3890815))))) (q (q (q (q (w 0xcb21f4c0210aca 0x8e4207440b8472 0x8e61968329039a 0x7d22b2c1110106) (w 0x1a416d4567814e 0x90416c4569844e 0x15b60d781a08ad7 0x2ea2b7c1fb03ee)) (q (w 0x66c1b145718782 0x8ac163457386d6 0x15de0ce81c68aeb 0x8522bcc0670139) (w 0xf741d0457b83a2 0x2242b540218042 0xb0413a84888743 0x122615882f687bb))) (q (q (w 0x26a2a0c2610a81 0x132418a401b8036 0x9d613a82248afb 0x7da2bfc19d03e9) (w 0x9402745818152 0x15360ce854c8b07 0x8922c2c2b90925 0x55409f425f84be)) (q (w 0x108e17184228b0f 0xdfa2c2c2c10b09 0x98c14242bd857a 0x162e03c80be8b13) (w 0xffa2c6c2af06c1 0x88c174458f892a 0x8fc1954591843e 0x9dc11245938222)))) (q (q (q (w 0x165e119828a8b2b 0xb56157822f05a9 0x4f40b6810f0639 0x166e11e82d88b33) (w 0x52c13482b70351 0x2ae05680ab022a 0x5b2056c13d03f5 0xae42574115801e)) (q (w 0x52e28e823d05b2 0x5820d4c2630511 0x5d41c3426987ae 0x6bc0fd417582e6) (w 0x29c0fb41af83ee 0xb0c15c8360856f 0x167601d816c8587 0xb0a2cfc13d03ed))) (q (q (w 0x4c0b742c38636 0x5b40a1816e8b43 0x134603784d08287 0x9fa2d1c2ff0621) (w 0x8841764427884e 0x40c0b442eb85d6 0x8c6118822485db 0xa1e11e803d050d)) (q (w 0x9d22d2c3bb05f1 0x9d617e82fb0576 0xd9c1b081b3033d 0x127624e828a8b4f) (w 0xd9a2d4c2af06cd 0x6ce15783610366 0xd9a1b0c14509f1 0x6ce15781b3033e))))))) (q (q (q (q (q (q (w 0x3b22d5c10d0399 0x37410b40938126 0xae416c45ad8406 0xcea2d7c23d0a3a) (w 0x9d22c3c3410b0e 0x16c614682890492 0x13e22d9c2630681 0xd0c19f40fb81f6)) (q (w 0xebe1d783868b6b 0x14fa2b0c1790ac1 0x106e11d841b093a 0x6ea1ebc3d702bd) (w 0xcb224ec3c9077e 0x13ea29fc00b001a 0x7f427d45b782f2 0x29418582fa8b73))) (q (q (w 0x16f6008832c8b77 0xac22dfc0830399 0xab42d242bb8576 0x8ac14045c1844a) (w 0xa5421383148b87 0x171603c82c8884f 0x14ca2e3c06d09c5 0xa5413f45c980f2)) (q (w 0x5ac00581688b97 0x173e09b80f68b9b 0x1746085807f039d 0xca22e9c31b0659) (w 0x6d40f945d58636 0x48408e8168836b 0x176607385588baf 0x176e0b781390285)))) (q (q (q (w 0x7da2eec34b0679 0x6d22efc1370a16 0x8dc17741ad835a 0x21402080ca836b) (w 0x42c0e745e18152 0x13dc0d081f48bc7 0x179e09e83408bcb 0x16722f4c10f02d9)) (q (w 0xec0b3459d8202 0x4522f5c1850202 0xa5418941158012 0xade10882b68bdb) (w 0xcca2f7c0a705f1 0x12822f8c12904a2 0xcca250c2510496 0x93c19945f3843e))) (q (q (w 0x17d6171844e849f 0xb8c23945f788fa 0x47c0b64473888e 0x24062411f824a) (w 0x38c21645f9818e 0x18c04e45fb81b2 0x17fe14a83148bfb 0x17621e3c159078d)) (q (w 0x2242f145d980f6 0x5560aa834c8bc7 0x16c229ac0090a69 0x102c19945b184c6) (w 0x1f406246018652 0x181609f833c8c07 0x16fa165c2cb0661 0x65c07b45bf8216))))) (q (q (q (q (w 0x3be07783c48c0f 0x7ca1e2c0a705f5 0x152c2bb4609833a 0xb6c125851a8a97) (w 0x904195451b85ae 0x182e11582cc8aef 0x183600580090399 0x181a0e3c10d038d)) (q (w 0x41e0e481cd020e 0x17a307c0890399 0x175c07b405f8456 0x82c0fa41ad835a) (w 0x11d407e84668c23 0x1e403684488c27 0x110c03784688893 0xf9413f406f8892))) (q (q (w 0x3f423f43e582c2 0x146c17c444988da 0x1212137c2af04de 0xa0a124c249049a) (w 0x1e40df4283806e 0x57c00f836088d3 0x6d416d448582c6 0xb6e03f81cc836b)) (q (w 0x182228dc13b0bb9 0x5e410b413b8276 0x6460c881c08bbb 0x61a30ac03709cd) (w 0x134c2b041878242 0x3d40ef44d383ae 0x1586080816c83bf 0x57c0b1801f0269)))) (q (q (q (w 0x4d608882da803f 0x16aa16dc10f0aa9 0x3fc0af4555822a 0x494094855481ff) (w 0x1306260810d0c02 0x47e194811f0c01 0x161a2aac40b0449 0xea407f458784c6)) (q (w 0x74409a40ff870e 0xd1e1358346826b 0x5b20a1c0450285 0xcfa1d4c0450216) (w 0x4bc0af461784c2 0xc6c1b48554825f 0x116e037845a8c33 0xcfa30dc4b502c1))) (q (q (w 0x18620acc14f02b2 0xe140ca46198692 0xe1626e8468832b 0x11a605f84b502c9) (w 0x119225ac4910179 0x5b4232461d827a 0x18603081948c3f 0x11920cac0450bd1)) (q (w 0x3bc10445cd8b9a 0x826115850081df 0x14ea2f4c5df08c9 0xa4e11482e10526) (w 0x10d229dc04502dd 0x5aa21ac299052a 0x11b20b5c1370306 0x1c4220462189fa)))))) (q (q (q (q (q (w 0x2fa311c2c500de 0x97c19d4625806e 0xe4c0b2425f8a9e 0xe4e1de839e82cb) (w 0x1522132c33904c9 0x1324259433982f2 0xd0c1c943bd8bda 0xc0c18083d88993)) (q (w 0xf6617f83128603 0x86407c81d10399 0x18c04a454982c6 0x6e0ed801a8a9f) (w 0x10aa0edc3fb0b45 0xc722d1c0df01c6 0xfac02f46278222 0x77404d405f87c2))) (q (q (w 0x18ae0c581c08c53 0x11da316c14f01ed 0x1202237c46f06e6 0x116223bc47106e6) (w 0x12c222cc45f06e6 0x110222fc12d0686 0x10fa258c0d901c2 0x1142068c0d501a2)) (q (w 0x346068844101b6 0xc4c06dc29508f1 0x18be004851e8883 0xbba28bc5170399) (w 0xdc21346318446 0x93e127828a884f 0xb5a319c23b05b1 0x12fc0b041b5836a)))) (q (q (q (w 0x15660418558897f 0x18d621e803108f1 0x502311c1b90c45 0x89c2834637829e) (w 0x11341b984448c73 0x11360418502888b 0x141a281c2970b85 0xdc4238463b8056)) (q (w 0xdfa31ec48306e3 0x5541bf463f8686 0x4b42dc464183ee 0x190e0fd81f50b73) (w 0xd921ebc3d7042d 0x36422842ab8556 0xc2c17c464581be 0x192618584548c8f))) (q (q (w 0x10a2301c0e50c05 0x149a214c0e301c2 0x892325c26304ea 0x4842e745978b2e) (w 0x68a326c16d02de 0x3cc07881cb020e 0xaaa083c3330be2 0x188c22d41a386d2)) (q (w 0xaae05485f88397 0x19a22dc23f0a0d 0x17c604b809b036e 0x188e006800905b1) (w 0x193e06b80cf0855 0x2ea328c2370971 0xecc2fe465389ae 0x4b425f43b3833e))))) (q (q (q (q (w 0x173e0cd85ce8bfb 0x7d22b5c0810ad5 0x18922e7c1f70b9e 0x37421644d789ae) (w 0x36423040dd88a2 0x124624885dc88a3 0x37209dc20f0275 0x240b740dd8c9e)) (q (w 0x72c22b41c5838a 0xdc268406f80de 0x134626c82cc8397 0x11ec22e85c908d5) (w 0xd4c0a682ca88f7 0xb405f414d86aa 0xbc0c084c289b3 0x166e044859a8c9f))) (q (q (w 0x2fa32ac26d053d 0x44c0af461b8c36 0x8c08983608caf 0x2f40b1816100ba) (w 0x69c1d18391017e 0x17401180008227 0x129431280bd02c2 0xb2a000c0370732)) (q (w 0x195c07f405d8232 0x864089821681ff 0x16c05d4113879e 0x152202dc06b011a) (w 0x2da035c3cf0722 0x4f4286404b8096 0xb2e14a857c8233 0x85c19c81fd0c7d)))) (q (q (q (w 0xffc1fc83cf09d2 0xd8614a8179062a 0x1526126824b0a4d 0xf52247c17b091d) (w 0x1344060457d8216 0x18fe1ea84648183 0xcaa32bc1790719 0xd0c1d64659844e)) (q (w 0x6403f84c6875b 0x126624c80bc898f 0xedc1a98337091d 0x5ee0bd839f09d2) (w 0x5e4259803704d1 0xa2c12e823084d3 0xc4a118c29b0512 0xbcc1b242998532))) (q (q (w 0xbce079819b0b9e 0xb1c10d82a507d1 0xdcc1f083eb00be 0x17e115831507ee) (w 0x45c0a481ab09f1 0x23c10c805b011a 0x33c22a405b842a 0x23e0bc815e811b)) (q (w 0x1032067c24d0541 0xf3c1c8821703ca 0x89c26880ba822f 0xbdc146809f0546) (w 0x79c27d414985f6 0x12d410b415f897e 0x57c0f281eb0357 0x124210dc179006e)))))))) (q (q (q (q (q (q (q (w 0x5e40af80bd03ca 0x9ce1368272854b 0x1192163c30b0789 0x98c24543c582de) (w 0x123e10f865087d3 0x12fa25ac1d70b8d 0x9641d644f9805a 0x7cc04f85fc875b)) (q (w 0xa4412d44fb8c86 0x7f424880bc84b7 0x5e432184fb013e 0x12e026804a8523) (w 0x6fa026c25b0505 0x35c26c425b83ae 0x8a6114814c8507 0x187a0f6c1ed06fd))) (q (q (w 0x162a248c17102f2 0x193a26cc07909a2 0x3540e544fb81ae 0xdc22e40d58456) (w 0x33402785fa8397 0x17f609e833c8b8f 0xa020c1c18308c9 0x91402e4643852e)) (q (w 0x47427b80f6848b 0xa34136828a8c9f 0x4c008851e84db 0x196e00585068ca3) (w 0x12ec195852f0665 0xbd41bc857e8977 0x67418e852d06c6 0xa3425d85070a5b)))) (q (q (q (w 0x67400780090516 0x196c0e744bb8ca2 0xa342968651033a 0x12ec0e7800b0222) (w 0x18ba25dc651033a 0x12ec23c452d8016 0x14840a8864e8977 0x6740e481cf0afe)) (q (w 0x726087840a82a3 0xa422bfc5eb01ed 0x1274259462f806e 0x193e0c2862c893b) (w 0x169232dc0430195 0x12022d2c2210552 0x1976241836f86de 0x197e020807b0195))) (q (q (w 0x198602080830195 0x42c23246638152 0x14c00b80e88ccb 0xe4c2af405380aa) (w 0x152c32e40558302 0xe641e482148727 0x34423081d10176 0x20c053839303fa)) (q (w 0x1824290809f00fe 0xd32068c0690cba 0xbcc270837f0be6 0xdac2b18141063a) (w 0x197432880f301ea 0x70c326814081eb 0x3d432e852d0726 0xe4c0ef80d103de))))) (q (q (q (q (w 0x19341fe40d180fe 0x197429680d109ee 0x592068c3930386 0x54c2e38461006e) (w 0x83c304812d0c6e 0x42c00380f708ca 0x189c2b984bb0a5a 0x147c08e80f903a2)) (q (w 0x2a41c9865d01a2 0x11dc32e80d102a2 0x3d6185864481a3 0x176421983730875) (w 0x3840718459088a 0x8442b3415381b2 0x594155864482cb 0x12d20a9c153019a))) (q (q (w 0x7c40e240d381a6 0x35c14b80548387 0x41e128810680ab 0x6ae01681770355) (w 0x13620a4c0450291 0x15820e2c22b005e 0xf3c10a41df808a 0x54c2fb82c907e6)) (q (w 0x34431081fd058a 0xde41b282a303ea 0x32c03481f50cba 0x5020f7c0a90082) (w 0x2a429b81fb041e 0x5020f7c1ef0283 0x5060f780a90cbe 0x17e20f7c0a509d9)))) (q (q (q (w 0x50423b434d814a 0x83c10580f68283 0x10f4015851086e7 0x71611581c509b2) (w 0xb423c82310879 0x8c6148802b006e 0x6540928045049d 0x15420cac23f097a)) (q (w 0xbcc04f837f0992 0x93e1b980f70b9e 0x61403380eb0139 0x93c07980190242) (w 0x5b40b78171029e 0x43c16285f705ba 0x3ac2f84019863a 0x6400480030076))) (q (q (w 0x11940ca8479052a 0x5942fb831d0462 0x11dc162815306c6 0x344236814108c2) (w 0x6632e82dd055a 0xb3423f82270659 0xe7423c83ed038a 0x3dc2a881490202)) (q (w 0x7d409b809f05ea 0xa8c1bc837703e6 0x5261ad836b00f2 0xa6c21e817b0505) (w 0x2bc033414f851e 0x83c04c809b03f2 0x3dc0ee84fd025a 0x3c00384d708d2)))))) (q (q (q (q (q (w 0xcb401b80f90212 0x1364113822b08fe 0x11b403c82a3006e 0x12dc0fa406788ca) (w 0x19c23c814f06f2 0xdac1ad814908ca 0x120403c82ad0032 0x197416e846108da)) (q (w 0x11dc0a0815301a2 0x53c26785968033 0x1582033c62508f2 0x7d407b81fd083a) (w 0x19c23285df0c22 0xf3c1d1858b0056 0xab423183f3013e 0x11b424080790b8a))) (q (q (w 0x54c068865d08c2 0x6415184770282 0x14c400584ae8033 0xc74195824b043e) (w 0x92c128865d06ce 0x19e32e836906ee 0xac21e864f0b31 0x8c42e5841f08ca)) (q (w 0xe7c265837903e6 0x97404f84790aa2 0x54c17b82f904b2 0x11b40a0846108ee) (w 0xd9c18e836b01a2 0xeec1b28369044a 0x14c2057c65d0032 0x197400c836506ee)))) (q (q (q (w 0x2be13d80af043e 0x54c0ca823108c9 0x11e432e8367063a 0x5042308477015e) (w 0x197400c836506d2 0x2be03c860a8033 0x11f2068c22b09b1 0x50632e8019054e)) (q (w 0x13e20a4c2af0841 0x9c4177414f82ee 0x5040d180670482 0xabc2d4831d06ca) (w 0x19e32e801908fa 0x50624585950511 0x154a0a9c16b08c9 0xaec17e416b8236))) (q (q (w 0xab432e417b85f6 0x71632380ec8347 0x112a0fcc10108c9 0x15d4164846b00e2) (w 0x9f413380208463 0x36e06d83528497 0x93e2ff84df0ae9 0x150a128c04507d1)) (q (w 0x90c05540e581ca 0x26c0db80968157 0x90e2cf8464836f 0x19a12ec18b00cd) (w 0x5e41a9426783e2 0xc4c055831084e3 0xf241fb8217042a 0x80c1cd8399072e))))) (q (q (q (q (w 0x129c17083008157 0x38c21e42158626 0x5d4097838684fb 0x642097c1d303aa) (w 0x66c033407780ee 0x37c21f41758cba 0x6462a4825e81bf 0x97e2c285490449)) (q (w 0xd02141c2af0a69 0x180a144c33b08be 0x128411242bb814a 0x1ec06142c38586) (w 0x113425840c38072 0x20c32d42f3819a 0xd6e022857c8603 0x19721b2c4bb0cb9))) (q (q (w 0xd6e13d84bb06b6 0xd92180c0a90601 0x1d407d436584f6 0xe441d1808f0176) (w 0x105c0198205040e 0x10bc1a982910802 0x119421b842b0872 0x4b40f8814f0686)) (q (w 0x119418f833b0682 0x103c3064075813e 0x8fc2c9852f0a0e 0x3ee13182850222) (w 0x374142828f00e9 0x1d6131817b014e 0xa2401583e90541 0x150403a842d02ee)))) (q (q (q (w 0xa1414780fb063e 0xd6c232836504c6 0x1d6180827b0976 0x441a081f1039d) (w 0x141c0bd831f0026 0x9ec25d826301f6 0x9ec25d865d007a 0x11342fd407580ea)) (q (w 0x241c140dd819a 0x5de157865c829f 0x12e414d8273050d 0x33400b803d047a) (w 0x153a102c07f0b5e 0xb04025428583b2 0x14414d8065012e 0x12e2c1802502ae))) (q (q (w 0x54032823305d1 0x3dc08284c70036 0x113432282850096 0x37401e8017040a) (w 0x6aa00dc07f019a 0x1182025c1eb03ca 0x118206ec47102be 0x12e21e84710096)) (q (w 0xa0c0a540dd81ba 0x7ae28684648357 0x1974033819d08ed 0x16140d582e8840b) (w 0xae4044851c8357 0x6aa142c49f05d6 0x814126828500fe 0x6e00d82f28357))))))) (q (q (q (q (q (q (w 0xd7c19f85d1027d 0xab411285410692 0x12c0af42858826 0x10c232842f08c2) (w 0xfa4128829d0056 0x6c2fb8471050a 0x8140d5859b04c6 0x4fc2da82708097)) (q (w 0x1064209413f88ca 0x4fc0228251051a 0xfdc1fc83eb09d2 0x6c23e804b062a) (w 0xa3c0d5859b04c6 0x126c1bf404b840a 0x10c21780dc827f 0xeec1f4829d0056))) (q (q (w 0xd2c1d48465027e 0x98c025815902b6 0x162431e82050036 0xc7c0c8401b840a) (w 0x2242d784bb01f6 0x9ec00d80750b36 0x454232401b840a 0x3842ec80de8097)) (q (w 0x62206ec5a30c8a 0xac26c40fb81e6 0x3c2de413f844e 0x14fc087811e82b3) (w 0x56e0888238823f 0x57e19481290c01 0x4ae12a812b0665 0x19720c4c2cb0965)))) (q (q (q (w 0xbfc2ae41918a2a 0x6ae17e82f904b2 0x9641fb83d905ed 0x27c05e83e30732) (w 0x241ea41ab8356 0x46c1954239801e 0x55c0d6411b824a 0x4340b481c703e6)) (q (w 0x7ce1c5862a838f 0xd32128c5d30905 0x37e06f84b1019a 0x11e212ac5a90905) (w 0xa02138c43d005e 0xd9c241428587ce 0xa8c18b8359050f 0xbe01785028543))) (q (q (w 0x52a133c13d04cd 0x99c29d800f008a 0x114283847684cf 0x19a133c267047a) (w 0x1e42a8839d03e6 0x2a40538461011a 0x1d42368507013e 0x114133847d01f2)) (q (w 0x143203ac53b0026 0x11428541f3808a 0x7cc0d781f701ee 0xec246407580ea) (w 0x3da0f9c17102ce 0x4060808267841e 0x1e415cc26f08f9 0x7cc01580090986))))) (q (q (q (q (w 0x11b40d7810102ce 0x4060fb81fd0a42 0x2fc2c580690571 0xf242f5839904e2) (w 0x5c40ab821701ee 0x11840fe80750202 0x14840d781f708da 0x8342bf843c817f)) (q (w 0x6bc05f808d01ae 0x142a046c46103ee 0x143407b40bf8082 0x7dc0468041017e) (w 0xf5432e408d835e 0x141432e40bf8216 0x10f406b82970802 0x198423080bf0076))) (q (q (w 0x7f42b6810b03e6 0x23418f807508f2 0x7da046c1fb03ee 0x2fe09e81af04ce) (w 0x7ec11c85ab0ad9 0x4942ea85d703ee 0x2fc04682ed0206 0xeb402a40bf827a)) (q (w 0x11e404f80d7083e 0x1d421e8461017e 0x156020803b027a 0x1d602a82830cb9) (w 0x190a05fc0550cb9 0x60427d802f0452 0x74c27484cb052e 0x162c2e4839f03aa)))) (q (q (q (w 0x62c0ce846d00f2 0x11f405f847900ce 0xec21e85fb00ea 0x10423080550056) (w 0x4a404e402f808a 0xc9201dc12b0666 0x2b42324075892e 0x2b61578482813b)) (q (w 0x120a05fc1990905 0xd8c24140d78336 0x40e18d84828203 0xc82094c35706d9) (w 0xd7c241416786ae 0x66e1ab81a08333 0xac20cec2ad0905 0xd7424141a186ae))) (q (q (w 0x8361ab850e83e7 0x120a114c357063d 0xd5c2444267861e 0xab616a8482852f) (w 0x120a0d9c1b30905 0xd5c2f242af8b82 0xa9e15384828563 0x120a15cc58d0905)) (q (w 0x158c24142c18a9a 0xb562d384828597 0x120a124c2490905 0x15cc241426f84de) (w 0xbae30c848285d3 0x120a083c357020d 0x4ec24142f38956 0xbf61ab856c8277)))))) (q (q (q (q (q (w 0x120a180c5210905 0x12ec241430f8baa 0x5460a884828637 0x5ea18fc3570add) (w 0x126c241417b86ae 0x5260a484828643 0x120a161c2c30905 0xd5c0c843298a46)) (q (w 0xa0e14184828323 0x520a3c1470819 0x6d417782cf04a6 0xb3e05684f084a7) (w 0x9161a9824506a1 0x18c2177c3490c2d 0x97c1b7421f843e 0x98418382968667))) (q (q (w 0x92432a42238446 0xcbc1c6424985e6 0xa5e07080de84c3 0x7d405981b10335) (w 0x104087816e8363 0x47a19fc13d060f 0xcfe232833f02ce 0x8921a4c5e108c9)) (q (w 0x9b40b3852f033a 0x241968507029e 0x14ec1e381ec865b 0x4560078143022a) (w 0x142422b84310985 0x844075857903a2 0x1a4174864103fa 0x5e4033818b0bf6)))) (q (q (q (w 0x7cc08a846508ee 0x22c0ce84af00ce 0xbd40a7826d000a 0x141c18e828d05e2) (w 0xdbc00d80090022 0x1600480110a0e 0x141c00281a30535 0xcb40048011029e)) (q (w 0x141a002c011001e 0x45600282d30012 0x1608a81770009 0x53c164828f0a71) (w 0xa8c034847d0bee 0x4540428004822b 0x31a08ac00500f6 0x10c008828d05ea))) (q (q (w 0x1608a80cd000a 0x31e16882e5095d 0x45624380050c65 0x161a0a1c10904a1) (w 0x1524156414f8206 0x5de05682630826 0x68e022823d095d 0x2140f6c0390195)) (q (w 0xac1d58370847b 0xb4617a831e855b 0x11820e5c1cb0c25 0x98c169c479006e) (w 0x1462178c2ad06de 0x4f41ea810b05a2 0xac1b782f108ca 0x43c11442d186e2))))) (q (q (q (q (w 0xb4a178c3d50bce 0xbc423282ad09ea 0xdbc015837105a2 0xb4601b8478855b) (w 0x141c11c82d308c9 0xab4042802b0022 0xbbc1b7423986de 0x8e611c8370855b)) (q (w 0x4642ef81af01ed 0x6142324119827a 0x38c2c78298827b 0xd601a838081c7) (w 0x4620c2c20f03ed 0x162c2a8802b013e 0x3c1208250841f 0x4fc29342418292))) (q (q (w 0xb8c06a413f8b62 0x1e4268855081ab 0x162c14783c084a3 0x64c0e0413f827e) (w 0x94415184128327 0xb4e05682f88533 0xb52139c01704e5 0xa540d542d58206)) (q (w 0xb8e03481c08357 0x87e08a821f04bd 0x17fc0d3824700b9 0xf241fb82170432) (w 0xcc41a3834e80bb 0x6da12fc17f02fa 0x892177c081002e 0x65423242f180ca)))) (q (q (q (w 0x106c0638114832b 0x8d611a8224818f 0xe404281ef0b45 0x15c13c804e8073) (w 0x21401c80c8809f 0x3342ad4039819a 0x128a01cc0390852 0xbcc25885fb04e6)) (q (w 0xa0c1538039019a 0xc3417384b080af 0xe432282a700ae 0x1914247830c80af) (w 0xdc2064c0390962 0xe43228057014e 0xe4108864483df 0x9c0f780b506e2))) (q (q (w 0x32402b80cd0946 0xe425885fb0c8a 0x3dc11b825680af 0x960138025044a) (w 0x194012862300a1 0x15c17780970136 0x19142fd8081002e 0x9601c80cd0962)) (q (w 0x12c2013c0390bf5 0x9e01c8027002e 0x5b40b781210c59 0x7cc0e781dc80a3) (w 0x61c0ab837f0252 0x9dc02780510242 0xb6411283090026 0x19424785450c46))))))))) (q (q (q (q (q (q (q (q (w 0x334177809b012e 0x17ec3228027004a 0x13e01c84b10102 0x2dc10883710491) (w 0xf7432280cd0122 0xb9425182790536 0x12c402780250bf6 0x2c413a40578072)) (q (w 0x12c432280cd012a 0xdfc09480ac80cb 0x15c04a806300ca 0x2043228027019a) (w 0x9dc256824d07ba 0x13c01282e50946 0xbda013c0390962 0xb9401384ad07ba))) (q (q (w 0x9401c84b1009e 0x9e040851c804b 0x119201cc0690291 0x62c150404f826e) (w 0x15e07e82090382 0x1192031c201042d 0x83c2324065823e 0x25608c84648123)) (q (w 0xe541c783c900b5 0x25e03c846c80b7 0x14f2058c3850b15 0x45406382dd0056) (w 0xa5402e8354816b 0x2de08184c080bb 0xc3c20582f10075 0x17201dc2c30206)))) (q (q (q (w 0xf9c2e5405d8822 0x5e4144811304b2 0x1194063c037052a 0x2de1b88103016e) (w 0x32604f81c9055d 0x18e1e4806300b9 0x7fc0c681d30a11 0x5f40bf8409074a)) (q (w 0xb7c274806304be 0x12a42b8839f0732 0x31c23280c90aa2 0xc8c23682950a82) (w 0x11f41498103066a 0x11f404b81030366 0xdc408180b70366 0x161a05bc47908e2))) (q (q (w 0x2dc1b8810305b6 0xa3c04f80b4816f 0x8ec26682e70c96 0xb5205ac263022a) (w 0x150401d40c7833a 0x18a2064c1030222 0xecc00781090596 0x40c2a082c30076)) (q (w 0x12c406680170192 0x2dc05c85fb0c8a 0xee23b801786e2 0x27c051864905f5) (w 0x2e60c080e2816f 0x1fc1e7857b0399 0x93c20a85f507ce 0xa8c232847d0216))))) (q (q (q (q (w 0xc2c323821b05a6 0x2dc22a847904b2 0x79c051809f08fe 0x11c41b8803b0036) (w 0xfbc265841480ff 0x1e423c822b059a 0x11fc23b846d04c6 0xb4c151847d04b2)) (q (w 0x1154185864705f6 0x27c23880a300fe 0x14203fc3710076 0x42c2f181cd017e) (w 0x2fc07b40a38112 0x42c2e884db0bb6 0x28e14180a2816f 0x28c232821b08f1))) (q (q (w 0xa542e140a38036 0x2f41cf84cb08fe 0x6c23c80a308fa 0x8ac1e9844e8193) (w 0xdc232847f016e 0x11f406484790056 0xec238801b0146 0x1152051c37100fe)) (q (w 0xb7415340ab8156 0x155c25140b78bfe 0x1b41948529089e 0xffc1d180bb00d2) (w 0x11b4064c0ad016e 0xa4c14a824a81c7 0x94426a82b30882 0xec23f846d0456)))) (q (q (q (w 0xe7c265827b0146 0x1fc05d839907ee 0x1fc071847d012e 0xee19a83710146) (w 0x25e17f830b0155 0x119402286390181 0x2ae24982a3054a 0x2ac166802b0c71)) (q (w 0xfb404b84930546 0x11f403c8551073a 0x11c4236847902ee 0xdc4051807f0076) (w 0x86201dc0d908ee 0x15da03fc1d502fe 0xaa411a40978222 0x28e25182d705b2))) (q (q (w 0xa32055c5910585 0xbfc09f40bb8b42 0x69403040c18546 0x7407e81c1037e) (w 0x17b4115824a803b 0x18617082df052a 0x17dc23c805f08fd 0x8c422340d988fa)) (q (w 0x67c08040e38846 0x42e09c84648203 0x1192022c04508c9 0x104232410f821e) (w 0x4660b484648083 0x1192086c10d08c9 0x1664232403f807e 0x4a61768464823f)))))) (q (q (q (q (q (w 0x1192023c04708c9 0x57402441378b7e 0x4e60d684648093 0x181209fc4c108c9) (w 0x14ec232416982ba 0x5be0ae858682db 0x11920bec4c508c9 0x70c232417f8bfa)) (q (w 0x6363318464830f 0x11920cfc65f08c9 0x167423241a583be 0x6ce0e38464835b) (w 0x1192046c08d08c9 0x154232402f805e 0x70e183846480ab 0x11920d1c1a308c9))) (q (q (w 0x5740a7405180a2 0x2ee05d8464829f 0x11820aec0cd0bf1 0x84c1bf403b8076) (w 0xa6c0a080fb0642 0x42c009819d0c3e 0x16ec05d83bb0826 0x98c1f481a90a0e)) (q (w 0x3ee01d83710086 0x80c113863b07a1 0x16ec18b8455064a 0x45c131816f080e) (w 0x294061410b82f2 0x9f406e80e101be 0x112408580a5819a 0x6e4238847f01f6)))) (q (q (q (w 0x124424a40c38076 0x2b405b851907fe 0xc0c1f0802081f7 0x10f41fa80b90792) (w 0xb8407285d908aa 0x364115805f05be 0xcd402080fb08fa 0x30c23f8479052a)) (q (w 0x86238803b06e2 0x18605b806108f9 0xf341f083fb062a 0x11540c085ad0792) (w 0x1042ec80e5087a 0xdc419a802109fa 0xa5423f84710076 0x37a010c0c308f2))) (q (q (w 0x374070803f01ca 0x8601d802104fa 0xf9c1ff80610bfd 0x11e42388335022e) (w 0x84052817908fe 0x861b8803b0186 0x100c0df85690a01 0x30201fc0fd077e)) (q (w 0x16c428a82fb0056 0x154404f806184c6 0x2de0818064814b 0xf5a05cc3710042) (w 0x5e424e81e303d2 0x150407c85548183 0x11c40dc80c1018e 0x2e401083710206))))) (q (q (q (q (w 0x1dc01a81628183 0x12941df80f9025e 0x11e411280630816 0x3040a780c70a82) (w 0x11f4191847102f2 0xdc405c81030482 0xc9a01ac1b90042 0x3da031c1030256)) (q (w 0x26c0db84ef023a 0x5c230807b00ef 0xdc40318035019a 0x40200bc1b90042) (w 0x3cc078816905d6 0x2e408180170c02 0x37c0dc802106e2 0xd401280ab01c2))) (q (q (w 0x91200bc02106e2 0x3e432c40218686 0x2cc15f81a0806b 0x11da059c30b0c8e) (w 0x5cc2064017802e 0x6c23640b98262 0x2140a540c1802e 0xd414040c38086)) (q (w 0x1ac142403582c6 0x36600b846c818f 0x4dc0e780bf00a1 0xec33280830082) (w 0x11e2028c37101b2 0xb740e880bf8312 0x21c05683290a2e 0x14401d837101b2)))) (q (q (q (w 0x176431a40878182 0x8ac063805f0bee 0x11fc14a81790106 0x1441b8847908e2) (w 0x364043847d0182 0x40c2b2405f8076 0x31c060846e818f 0x56a060c03b06e2)) (q (w 0x3641b884770206 0x79407f40c780be 0xe442ee81a70402 0x17fc23883ff079e) (w 0x31c03e85f50312 0xec00b80d90182 0x21c23e805f0646 0x1562028c05102f2))) (q (q (w 0x144236803b019a 0xaec214405f802e 0x5c028846d0b46 0x78400bc05f0076) (w 0x11f41d180908077 0x6ac1a98239082e 0x173417a829502e2 0x11e4236808d08c2)) (q (w 0x5fc1a1834104c6 0x187411482b70c8a 0x11405d4051802e 0x11e400b861d04c6) (w 0x8ac03a809080bf 0xf1406480f908fa 0x2342308055013e 0x11fc00b861d08da))))))) (q (q (q (q (q (q (w 0x19141d8831900be 0x187419a82b7074e 0x14601d801700a2 0x144332802f0c7d) (w 0x99415e4051802e 0xb1c0b2830b0c8e 0x15600b80a70422 0x5a02fc197002d)) (q (w 0x82c00b407581ae 0x21e30e801680fb 0x5a048c0a7002d 0x7c400b40a78152) (w 0x2ee0fb80168153 0x5a060c1f5002d 0x7ec00b40c78422 0x13e02780168193))) (q (q (w 0xdd206bc03b074d 0x47c00b40d98076 0x37e2c0801681bb 0x5a070c2b1002d) (w 0x17a400b40e58c7e 0x3ce2f7801681e3 0x5a07cc2b7002d 0xec00f40fb8c0e)) (q (w 0x3fe1748016803f 0x3ba080c139002d 0x54c00b40ef8076 0x45e18080168217) (w 0x5a08ec243002d 0x13fc00b409d813a 0x4ae2128016823f 0x5a097c2ab002d)))) (q (q (q (w 0x61c00b413182fe 0x4e618d8016826f 0x5a0a0c165002d 0x63400b414b8a36) (w 0x5460a88016829f 0x5a0a9c31f002d 0x18bc00b415b8522 0x5a60ba801682cb)) (q (w 0x5a0b7c2c1002d 0x23400b41738366 0x5d60d78016811b 0x5a017c02f002d) (w 0x144c00b413b8276 0x6060d8801682ff 0x5a0c3c349002d 0xeac00b418d867e))) (q (q (w 0x69e1638016832f 0x5a04ac095002d 0xec00e4017830a 0xee0f580f6803b) (w 0xdfa0c2c05106dd 0x133c323815503e6 0x24406381410616 0xae41bb82d28283)) (q (w 0x12bc2bc808a82ab 0x3ac1108233002a 0x4f40908123055e 0x6940fc84cf02aa) (w 0x19c07b80a9008a 0x14418e814102d2 0xb3a00ac04f030a 0x11e2045c2550152))))) (q (q (q (q (w 0x34623f827101a2 0x1182090c13d0359 0xa8c090846d01a2 0x19c07b80a909e2) (w 0x22c23e804f02d2 0x14418e8185002a 0x99c0d182a6802b 0x1bc25484608117)) (q (w 0x27c07580770bee 0x3c4085828f019e 0x3c01d826d0516 0x5b402280070026) (w 0xc7407c808b02d2 0x1e00a818500a2 0x2b414185190789 0x942007c015030a))) (q (q (w 0x11fc11584150a56 0x132c1fb844105fe 0x15441cf839908f2 0x4c04f808c8027) (w 0x3c23e846d08c2 0x3e2003c007002a 0x61402886450282 0x154322400f800e)) (q (w 0x1912007c00f000e 0x814003800f01f2 0x2bc23c400780a2 0x11f4236846108fe) (w 0x4e043836e801f 0x47200ac0a900cd 0xdbc053813106f6 0x252022c0070452)))) (q (q (q (w 0x4f40e240518082 0x1d407b804b033e 0x11c0788005050e 0x14418e804302fa) (w 0x1160038045014e 0x29c0c3819f0bed 0x38c03483f0808f 0x1040cf81970c42)) (q (w 0x61c23e84f10546 0x11b40c580a700a2 0x1440238067008a 0x1a022c007014e) (w 0xea003c045029e 0x19a01dc17501e2 0x60c07d4045813a 0x6642784047827a))) (q (q (w 0x21c009819500ca 0x54c009c045000e 0x5e00980168097 0x3dc094800d0235) (w 0xec0228075002e 0x4e00380130096 0x4a00bc0690a65 0xf12009c087002a)) (q (w 0x1c009810f005e 0x55c080860c8027 0x39404381190176 0x4c086813f02ce) (w 0x984195402f800e 0x340e885fb086a 0x5b40178137039a 0x4640b98171008e)))))) (q (q (q (q (q (w 0x4340b3808701ca 0x360038013027e 0x4fc00681030409 0x46a006c0070026) (w 0x19406580dd0022 0x1c02780f70082 0x3400381c3001a 0x63405b81688023)) (q (w 0x4600680070022 0x63405b80150385 0x1e00680070022 0x1772006c48f09e5) (w 0x3e00783f3079e 0xa8c00782390b6d 0xdf419d82f904c6 0x4b40fe822906f6))) (q (q (w 0x3e00380c70c8a 0xdbc007819b0181 0x58420681ca801f 0x322008c179011e) (w 0x7a007c00f0336 0xa02009c145075e 0xb641ef8227009a 0xf2403480230002)) (q (w 0x5e425984e30932 0x63c0e981ba802b 0x8e06380b2803f 0xa22017c0730325) (w 0xee131822f0a8e 0xec23c800d0355 0x11f42d28225089e 0x1494273806d00f2)))) (q (q (q (w 0x361b7800701fa 0xac01b85b108f1 0x1c1b78229001a 0x1a006c47f08c2) (w 0x36236800d02f2 0x1f407a81810c89 0x3600680cd001e 0x12fa007c0570599)) (q (w 0x16cc096809f02f2 0x89c14c403b800e 0x8e428383e908fa 0x8a4131803b0056) (w 0x8419e403b813e 0x5e409681d3040e 0x114c00884b30bba 0xe7c1db84e9000e))) (q (q (w 0x58a008c3990792 0x4600880fd02f2 0x8a401d8091000e 0x11f42a8839f076e) (w 0x1212010c00d013e 0x5e403f801f005e 0x8401b86130bba 0xe641c583b70792)) (q (w 0x11f42a8839d073e 0x3401d809f000e 0xe7c1db8010803f 0x1c00f8239017a) (w 0x3401d8091013e 0x4c2ee400d8452 0x460bc807f011e 0xdbc236800d08c1))))) (q (q (q (q (w 0x12941f08034801b 0x12cc32b83c9065e 0xab4051401382f2 0x138c096844f00d2) (w 0x1c0bc826901a6 0xab40548164803f 0x128c2b540218a4a 0x1c00f84fd0042)) (q (w 0x341b7846108f2 0x861e484b2803f 0x172017c58b0732 0x5e42ee861b028a) (w 0x162c1cc83c908f2 0xc8c00f847d00f2 0xb440038461001a 0x116a00fc00708c2))) (q (q (w 0x2d410f40358056 0x7c230800d06de 0xccc075809a8077 0x69c004803d0006) (w 0x116c11181d109fa 0x118400f802f04c6 0x341b7803b08fa 0x341b78035000e)) (q (w 0x25a004c46d003e 0x44404483a1020e 0x27c0bd400d88fa 0xdc213853d04b2) (w 0x4d4009401f852a 0xdc14a801f0bee 0x3e2009c2c5000e 0x4c23c401f80aa)))) (q (q (q (w 0x362308009001a 0x127c12980590091 0x9a404f80150b4a 0xf9c0e881270932) (w 0x1ac0b5860f01d2 0xa4044810509b6 0x11e40038179003e 0x15040a5815b01f6)) (q (w 0x3411483350472 0xd82009c009000e 0x6ac10681a1060a 0x3dc26d80370bee) (w 0x8a40a5816500be 0x340048479000e 0x6c1b784610026 0x24401140098012))) (q (q (w 0x2401280cd0c8a 0x5fc2dc80c08013 0x196c0028190801b 0x560ae80088027) (w 0x17d400dc621017d 0x139407080988047 0xc07684a305fa 0x7c29285a5001a)) (q (w 0x8f411c80cb018a 0xdbc0048007010a 0xac1f284788007 0x176403d84350196) (w 0x5ec12c81790046 0x1c0bc800308fa 0x4c0048153025a 0xe00480a70012)))))))) (q (q (q (q (q (q (w 0x188c307801f0125 0x9fc23c400b8016 0x4b406f400d87ce 0xe442ee816103fa) (w 0x9640068013879e 0x31432d800b02f6 0x20c065802b03da 0x196c0f6843502f2)) (q (w 0xc00480070106 0x52001c009014e 0xe0048003014e 0x26309825b088d) (w 0x110a005c22b001d 0x36299847b01aa 0xfc22e800108e9 0x35c06c83b10632))) (q (q (w 0xc00380ad08da 0x9040bc84b30792 0x12c431083350006 0x12c400d4001800e) (w 0x600380010bee 0x45a007c1d102dd 0x9a424c812d013e 0xc09c8461006e)) (q (w 0xc007800702f2 0x119a000c0010962 0x138a007c44703ae 0x56003803702f2) (w 0x1c0eb800b0895 0x2e20283ed0716 0x2c22180d508d5 0x2e0038625073a)))) (q (q (q (w 0x19c0c586210379 0x62c00b846c8037 0xdc31080670292 0x134a00bc003000e) (w 0x119c036802384ba 0x5e0038017088e 0x119a00ac6210029 0x1bc00a84470046)) (q (w 0x12c40038001002e 0x189426e801a802b 0x2b40da4017800e 0xc74133801700d2) (w 0x12c40018001002a 0x27c167401788da 0x184c007806d0ca6 0xc00b844708ce))) (q (q (w 0x5425880070002 0x640c5800c802f 0x11f400380370016 0xcc02d400b80de) (w 0x2405883c3077e 0x119c309800f08e6 0x11f4037800b088e 0x40038015002e)) (q (w 0x410284610962 0x9bc0c582e28003 0x542004c0a704aa 0x400180a70106) (w 0x3617f812a8017 0x91c1a3814708d9 0x36c1c6847f056a 0x5e422082950312))))) (q (q (q (q (w 0xf2c27483c9094a 0x3e25983cd07f6 0x40c29f8159032d 0x3c23c40158006) (w 0x400a8297000e 0x8a007c621066a 0x964095401580e2 0x91c10e83db045a)) (q (w 0xe3417f826b056a 0xa541de83390bfe 0xf241f08179058a 0xf2c27483cd07f6) (w 0x8a00bc0250966 0x5c22384670072 0x3c00380010646 0x6e00180250c42))) (q (q (w 0x11b400480fd002d 0xefc00d831d08f2 0xc01284b30792 0x188400780070002) (w 0x111c00a84668003 0x11f414b85f70312 0x1c00786210002 0xc0bb40018016)) (q (w 0x124a005c0010013 0xb2418882a305fe 0xf241e683eb07f6 0x17dc03784b308fa) (w 0x3dc11f8142801f 0xc08180ff0296 0x1c310800e802b 0x4001827b0272)))) (q (q (q (w 0xa0c145400b8016 0xf341fd8315051e 0xb7411d80070966 0x9ec09c8621022a) (w 0x6f2007c0030002 0x2b41df81b500d2 0x19c1e4818b08da 0x4e431080070966)) (q (w 0x99c001800104f6 0xc005800f063a 0x6f41df8020801f 0x5e00380190316) (w 0x2c037847d08da 0x9ec09c800f0c42 0x2e25880030002 0x16c2007c0a70cb5))) (q (q (w 0x2c00080a70086 0xf0c2fb81da8033 0x1a400281bd023e 0x30c033818b001e) (w 0x9ec09c86210016 0x11b400c80030002 0xc000827b0272 0xdc0d54001852e)) (q (w 0x2e0018240800b 0x155a00cc003054d 0x2b400c84a305ce 0x185200cc0010006) (w 0x1e40bc84790892 0x4200dc47d000e 0x194c1db83c903a6 0x29404f839f0732)))))) (q (q (q (q (w 0x1e419a800700c2 0x2423e80070892 0x4600e85508013 0xa7c04d805301d5) (w 0xc3c205815f024a 0x3dc0ac853f0212 0x52c2a080ff0052 0x40c00580630156)) (q (w 0x2e00f80010006 0x64236801b08c1 0x24236400b8016 0x26005801508c2) (w 0x5bc26d81d901ed 0x2400080030276 0xe2c1c780108013 0xc00383b50772))) (q (q (w 0x1124273400b80f2 0x2622880088023 0x912002c005000d 0x74c0a28337082e) (w 0x1724261861b0226 0x85200ac17900f2 0x74c1a283fb0712 0x142420083cd03aa)) (q (w 0x52200cc079042e 0x6e00080030102 0x120423c80370029 0x1c19180670316) (w 0xb84274814c803b 0x15442548019073e 0xabc079809f08aa 0xa6c14e819d060a)))) (q (q (q (w 0x13ac136843d051e 0x540bc802b005a 0x12040ea81d3047e 0x11f403c801d002e) (w 0x1c00183230036 0x11b400480670316 0x2b40028478802b 0xc05680270006)) (q (w 0x28409940038002 0x23c2a885dd01de 0x2c1c783c90172 0x7540e983c3077e) (w 0x5e424e81c10022 0x1c23f84810892 0x11f4033818b00f2 0x11b400a80090006))) (q (q (w 0x24102400388c2 0x32001c4510006 0xffc2e5831304b2 0x160bc801307ce) (w 0x11e400280310879 0x1c09780e7086a 0x3a002c0030002 0xc000800500f6)) (w 0xd342ec85a2800b 0xc0008005019a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2564823 : (runProg 5 (evenMask 217) (s2564823,get4 s2564823 0) p2564823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h59 h60 h61 h67 h73 h95 h96 h97 h109 h123 h126 h128
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u32 := (R (R (R Z4077 u60 60) u96 96) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u48 := (R (R (R Z4139 u60 60) u112 112) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have u56 := (R (R (R Z4163 u60 60) u120 120) u124 124)
  have good : Claims4 f s2564823 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R u32 Z1502 32),Z3769,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33)⟩,⟨(R u67 Z547 67),(R (R Z1983 u47 47) u55 55),(R (R Z4160 u60 60) u124 124),(R u67 Z547 67)⟩,⟨(R u67 Z949 67),(R u48 Z2342 48),(R u67 Z949 67),(R u67 Z949 67)⟩,⟨(R u56 (R u32 Z1202 32) 56),Z3317,(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1736 98),Z3869,(R u1 Z207 1)⟩,⟨Z619,(R (R Z2063 u112 112) u120 120),Z619,Z619⟩,⟨(R u82 Z1007 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R Z1285 u73 73) u81 81),Z3465,(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨(R u67 Z343 67),(R u67 Z1792 67),Z3919,(R u67 Z343 67)⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z2154 98),(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2752 u119 119) u125 125),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3575,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z423 1),(R u109 Z1886 109),(R (R Z3979 u60 60) u124 124),(R u1 Z423 1)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u48 Z2228 48),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2959 u123 123) u125 125),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1447,Z3680,Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R Z1525 u62 62),Z3794,(R u67 (R u65 Z125 65) 67)⟩,⟨(R u67 Z558 67),(R (R Z2008 u111 111) u119 119),(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u67 Z953 67),(R u109 Z2364 109),(R u67 Z953 67),(R u67 Z953 67)⟩,⟨(R (R Z1234 u96 96) u120 120),Z3328,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1751,Z3895,(R (R Z298 u66 66) u69 69)⟩,⟨(R u109 Z660 109),(R u109 Z2091 109),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u82 Z1011 82),(R (R Z2642 u119 119) u123 123),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u18 Z1302 18),Z3493,(R u18 Z1302 18),(R u18 Z1302 18)⟩⟩,⟨⟨(R Z350 u69 69),(R u98 Z1826 98),Z3929,(R Z350 u69 69)⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z2193 u47 47) u59 59),(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R u18 Z1087 18),(R u126 Z2787 126),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3614,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z512,(R u34 Z1918 34),Z4039,Z512⟩,⟨(R (R Z826 u96 96) u112 112),(R (R Z2270 u112 112) u124 124),(R (R Z826 u96 96) u112 112),(R (R Z826 u96 96) u112 112)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u126 Z2997 126),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u61 Z1465 61),Z3706,(R u61 Z1465 61),(R u61 Z1465 61)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u126 Z1536 126),Z3826,(R u67 (R u65 Z129 65) 67)⟩,⟨Z607,(R u56 Z2014 56),Z607,Z607⟩,⟨(R u67 Z963 67),(R (R u48 (R Z2458 u47 47) 48) u64 64),(R u67 Z963 67),(R u67 Z963 67)⟩,⟨Z1247,Z3339,Z1247,Z1247⟩⟩,⟨⟨Z310,Z1778,Z3901,Z310⟩,⟨Z703,(R (R Z2114 u73 73) u97 97),Z703,Z703⟩,⟨Z1027,(R (R Z2671 u50 50) u60 60),Z1027,Z1027⟩,⟨(R u82 Z1322 82),Z3517,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z401,(R u98 Z1839 98),Z3940,Z401⟩,⟨(R u48 Z781 48),Z2205,(R u48 Z781 48),(R u48 Z781 48)⟩,⟨(R u82 Z1107 82),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1394,Z3632,Z1394,Z1394⟩⟩,⟨⟨Z522,(R u98 Z1937 98),(R (R Z4063 u60 60) u124 124),Z522⟩,⟨(R u82 Z906 82),(R u109 Z2307 109),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1182,(R u63 (R u61 Z3137 61) 63),Z1182,Z1182⟩,⟨Z1490,Z3722,Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z3854,(R u67 Z175 67)⟩,⟨Z615,(R u56 (R u48 Z2031 48) 56),Z615,Z615⟩,⟨(R u18 Z985 18),(R (R (R Z2513 u17 17) u33 33) u50 50),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1265,Z3460,Z1265,Z1265⟩⟩,⟨⟨(R u67 Z331 67),(R u67 Z1782 67),Z3912,(R u67 Z331 67)⟩,⟨Z724,(R u98 Z2145 98),Z724,Z724⟩,⟨Z1053,Z2736,Z1053,Z1053⟩,⟨Z1341,Z3542,Z1341,Z1341⟩⟩,⟨⟨Z405,Z1852,Z3965,Z405⟩,⟨(R u48 (R u32 Z787 32) 48),(R (R Z2221 u111 111) u123 123),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u82 Z1115 82),Z2932,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1423,Z3641,Z1423,Z1423⟩⟩,⟨⟨Z531,(R u98 Z1944 98),(R (R Z4112 u60 60) u124 124),Z531⟩,⟨Z917,(R (R (R u109 Z2325 109) u111 111) u125 125),Z917,Z917⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u128 (R u126 Z3216 126) 128),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨(R Z1498 u125 125),Z3761,(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R u32 Z1503 32),Z3784,(R u67 (R u65 Z115 65) 67)⟩,⟨(R u67 Z555 67),(R (R Z1984 u47 47) u55 55),(R (R Z4165 u60 60) u124 124),(R u67 Z555 67)⟩,⟨Z950,(R u48 Z2344 48),Z950,Z950⟩,⟨Z1211,Z3318,Z1211,Z1211⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1739 98),Z3872,(R u1 Z211 1)⟩,⟨Z621,Z2064,Z621,Z621⟩,⟨(R u82 Z1008 82),Z2594,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R (R Z1286 u73 73) u81 81),Z3467,(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R u67 Z344 67),(R u34 Z1810 34),Z3923,(R u67 Z344 67)⟩,⟨(R Z772 u111 111),(R u98 Z2157 98),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2753,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z1375,Z3578,Z1375,Z1375⟩⟩,⟨⟨Z497,(R u109 Z1892 109),Z4017,Z497⟩,⟨(R u48 (R u32 Z797 32) 48),(R u48 Z2230 48),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2960 u123 123) u125 125),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R u61 Z1454 61),Z3684,(R u61 Z1454 61),(R u61 Z1454 61)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u126 Z1533 126),Z3800,(R u67 (R u65 Z126 65) 67)⟩,⟨(R Z561 u73 73),(R (R Z2009 u111 111) u119 119),(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u67 Z960 67),(R u126 (R u109 Z2365 109) 126),(R u67 Z960 67),(R u67 Z960 67)⟩,⟨Z1235,Z3333,Z1235,Z1235⟩⟩,⟨⟨Z300,Z1763,Z3896,Z300⟩,⟨Z694,Z2093,Z694,Z694⟩,⟨(R u82 Z1012 82),(R (R Z2645 u119 119) u123 123),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u18 Z1305 18),Z3495,(R u18 Z1305 18),(R u18 Z1305 18)⟩⟩,⟨⟨Z395,(R u98 Z1827 98),Z3934,Z395⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2195 u47 47) u59 59),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z1088 18),(R u126 Z2788 126),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨(R Z1391 u123 123),Z3617,(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨Z513,(R u34 Z1922 34),Z4044,Z513⟩,⟨(R (R Z827 u96 96) u112 112),(R (R Z2272 u112 112) u124 124),(R (R Z827 u96 96) u112 112),(R (R Z827 u96 96) u112 112)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u126 Z2998 126),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u61 Z1467 61),Z3716,(R u61 Z1467 61),(R u61 Z1467 61)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R Z1547 u96 96),Z3829,(R u67 (R u65 Z130 65) 67)⟩,⟨Z610,(R u48 Z2016 48),Z610,Z610⟩,⟨(R u18 Z972 18),(R (R u48 (R Z2459 u47 47) 48) u64 64),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1251,Z3341,Z1251,Z1251⟩⟩,⟨⟨Z314,(R u67 Z1779 67),Z3902,Z314⟩,⟨Z720,(R u34 Z2119 34),Z720,Z720⟩,⟨Z1039,(R (R (R Z2699 u114 114) u120 120) u124 124),Z1039,Z1039⟩,⟨(R u82 Z1323 82),Z3536,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z402,(R u98 Z1840 98),Z3955,Z402⟩,⟨(R u32 Z783 32),Z2211,(R u32 Z783 32),(R u32 Z783 32)⟩,⟨(R u82 Z1108 82),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u32 Z1395 32),Z3633,(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩,⟨⟨Z524,(R u98 Z1938 98),Z4103,Z524⟩,⟨(R u82 Z907 82),(R u109 Z2309 109),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u32 Z1184 32),(R u63 (R u61 Z3139 61) 63),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3724,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z184,(R u34 Z1723 34),Z3861,Z184⟩,⟨Z616,Z2041,Z616,Z616⟩,⟨(R u82 Z997 82),Z2525,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1268,Z3462,Z1268,Z1268⟩⟩,⟨⟨(R u67 Z332 67),Z1789,Z3913,(R u67 Z332 67)⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z2148 98),(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,⟨Z1058,(R (R Z2747 u119 119) u125 125),Z1058,Z1058⟩,⟨(R (R Z1363 u31 31) u59 59),Z3543,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1877 u33 33) u45 45),Z3970,(R u1 Z411 1)⟩,⟨(R u48 Z790 48),(R (R Z2222 u111 111) u123 123),(R u48 Z790 48),(R u48 Z790 48)⟩,⟨(R u82 Z1120 82),Z2946,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1428,Z3644,Z1428,Z1428⟩⟩,⟨⟨(R u67 Z543 67),Z1958,Z4118,(R u67 Z543 67)⟩,⟨Z924,(R (R (R u109 Z2326 109) u111 111) u125 125),Z924,Z924⟩,⟨(R u56 Z1192 56),(R u128 (R u126 Z3218 126) 128),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3762,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R u32 Z1512 32),Z3787,(R u67 (R u65 Z116 65) 67)⟩,⟨(R u67 Z556 67),(R (R Z2005 u111 111) u119 119),(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u67 Z951 67),(R u126 (R u109 Z2361 109) 126),(R u67 Z951 67),(R u67 Z951 67)⟩,⟨Z1214,Z3325,Z1214,Z1214⟩⟩,⟨⟨Z287,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3875,Z287⟩,⟨(R u109 Z648 109),Z2068,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨(R u82 Z1009 82),(R (R Z2620 u55 55) u59 59),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u18 Z1290 18),Z3488,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R u67 Z345 67),(R u34 Z1811 34),Z3924,(R u67 Z345 67)⟩,⟨(R (R Z773 u95 95) u111 111),Z2170,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u18 Z1081 18),(R u56 Z2757 56),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1381,Z3602,Z1381,Z1381⟩⟩,⟨⟨Z498,(R (R Z1901 u69 69) u97 97),(R (R Z4032 u60 60) u124 124),Z498⟩,⟨Z804,Z2253,Z804,Z804⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2961 u123 123) u125 125),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R u61 Z1456 61),Z3686,(R u61 Z1456 61),(R u61 Z1456 61)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1534,Z3813,(R u67 (R u65 Z127 65) 67)⟩,⟨Z588,(R (R Z2010 u111 111) u119 119),Z588,Z588⟩,⟨Z961,(R u126 Z2374 126),Z961,Z961⟩,⟨Z1236,Z3335,Z1236,Z1236⟩⟩,⟨⟨Z308,(R (R Z1770 u3 3) u33 33),Z3897,Z308⟩,⟨Z695,(R u109 Z2096 109),Z695,Z695⟩,⟨Z1023,(R (R Z2646 u119 119) u123 123),Z1023,Z1023⟩,⟨(R u82 Z1316 82),Z3496,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z399,(R u98 Z1836 98),Z3935,Z399⟩,⟨Z777,(R (R Z2196 u47 47) u59 59),Z777,Z777⟩,⟨(R u18 Z1094 18),(R (R Z2802 u114 114) u120 120),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3618,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z518,(R u98 Z1932 98),(R (R Z4048 u60 60) u124 124),Z518⟩,⟨(R (R Z829 u96 96) u112 112),(R (R Z2274 u112 112) u124 124),(R (R Z829 u96 96) u112 112),(R (R Z829 u96 96) u112 112)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z3015 u114 114) u124 124),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1478,Z3719,Z1478,Z1478⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z3830,(R u67 Z139 67)⟩,⟨Z612,(R u56 (R u48 Z2019 48) 56),Z612,Z612⟩,⟨(R u18 Z981 18),(R (R u48 (R Z2460 u47 47) 48) u64 64),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R Z1260 u17 17),Z3437,(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨Z316,Z1780,Z3906,Z316⟩,⟨Z721,(R u34 Z2128 34),Z721,Z721⟩,⟨(R Z1048 u17 17),Z2700,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u82 Z1325 82),Z3539,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z403,(R u98 Z1841 98),(R (R Z3959 u60 60) u124 124),Z403⟩,⟨(R u48 Z784 48),(R (R Z2217 u111 111) u123 123),(R u48 Z784 48),(R u48 Z784 48)⟩,⟨(R u82 Z1109 82),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u32 Z1399 32),Z3635,(R u32 Z1399 32),(R u32 Z1399 32)⟩⟩,⟨⟨Z525,(R u98 Z1942 98),Z4108,Z525⟩,⟨(R u82 Z910 82),(R u109 Z2320 109),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u32 Z1187 32),(R (R u61 (R Z3149 u45 45) 61) u62 62),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3756,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3866,(R u1 Z205 1)⟩,⟨Z617,Z2044,Z617,Z617⟩,⟨(R u82 Z998 82),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1274,Z3463,Z1274,Z1274⟩⟩,⟨⟨(R u67 Z333 67),(R u67 Z1790 67),(R (R Z3916 u60 60) u124 124),(R u67 Z333 67)⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z2151 98),(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,⟨Z1064,(R (R Z2748 u119 119) u125 125),Z1064,Z1064⟩,⟨(R (R Z1364 u31 31) u59 59),Z3560,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z417 1),(R u109 Z1880 109),Z3975,(R u1 Z417 1)⟩,⟨(R u32 Z791 32),Z2223,(R u32 Z791 32),(R u32 Z791 32)⟩,⟨Z1129,Z2948,Z1129,Z1129⟩,⟨(R (R Z1442 u96 96) u124 124),Z3661,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩⟩,⟨⟨Z544,(R (R Z1979 u47 47) u55 55),(R (R Z4122 u60 60) u124 124),Z544⟩,⟨Z935,(R (R (R u109 Z2328 109) u111 111) u125 125),Z935,Z935⟩,⟨(R u56 (R u32 Z1197 32) 56),(R u128 (R u126 Z3219 126) 128),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨Z1500,Z3763,Z1500,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R u32 Z1514 32),Z3792,(R u67 (R u65 Z117 65) 67)⟩,⟨Z557,(R Z2006 u111 111),Z557,Z557⟩,⟨Z952,(R u126 (R u109 Z2363 109) 126),Z952,Z952⟩,⟨(R (R Z1230 u96 96) u120 120),Z3327,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨Z288,Z1746,Z3881,Z288⟩,⟨(R u109 Z654 109),(R (R Z2089 u33 33) u45 45),(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R u82 Z1010 82),(R (R Z2641 u119 119) u123 123),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u18 Z1299 18),Z3489,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z346,(R u34 Z1813 34),Z3928,Z346⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2191 u47 47) u59 59),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R u18 Z1083 18),(R (R Z2778 u50 50) u62 62),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3613,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u34 Z1910 34),Z4038,(R (R Z510 u66 66) u73 73)⟩,⟨Z808,Z2258,Z808,Z808⟩,⟨(R Z1176 u95 95),(R (R Z2964 u123 123) u125 125),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u61 Z1457 61),Z3688,(R u61 Z1457 61),(R u61 Z1457 61)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u126 Z1535 126),Z3823,(R u67 (R u65 Z128 65) 67)⟩,⟨Z590,Z2011,Z590,Z590⟩,⟨(R u67 Z962 67),(R u126 Z2375 126),(R u67 Z962 67),(R u67 Z962 67)⟩,⟨Z1239,Z3337,Z1239,Z1239⟩⟩,⟨⟨Z309,Z1777,Z3900,Z309⟩,⟨Z698,(R u109 Z2102 109),Z698,Z698⟩,⟨Z1025,Z2647,Z1025,Z1025⟩,⟨(R u82 Z1319 82),Z3498,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z400,(R u98 Z1837 98),(R (R Z3938 u60 60) u124 124),Z400⟩,⟨(R u32 Z780 32),Z2198,(R u32 Z780 32),(R u32 Z780 32)⟩,⟨(R u82 Z1103 82),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3619,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z519,(R u98 Z1936 98),Z4053,Z519⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2275 u112 112) u124 124),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 (R u61 Z3135 61) 63),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1481,Z3721,Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z3832,(R u67 Z172 67)⟩,⟨Z613,(R u56 Z2021 56),Z613,Z613⟩,⟨(R u18 Z982 18),Z2488,(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z1262,Z3452,Z1262,Z1262⟩⟩,⟨⟨Z320,(R u67 Z1781 67),Z3907,Z320⟩,⟨Z723,(R u34 Z2132 34),Z723,Z723⟩,⟨Z1051,(R u61 Z2709 61),Z1051,Z1051⟩,⟨(R u82 Z1328 82),Z3540,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z404,Z1850,Z3964,Z404⟩,⟨(R u32 Z785 32),(R (R Z2219 u111 111) u123 123),(R u32 Z785 32),(R u32 Z785 32)⟩,⟨(R u82 Z1113 82),Z2912,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u32 Z1400 32),Z3639,(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩,⟨⟨Z528,(R u98 Z1943 98),Z4109,Z528⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R (R u109 Z2323 109) u111 111) u125 125),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u32 Z1190 32),(R u128 (R u126 Z3215 126) 128),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3758,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u98 Z1735 98),Z3868,(R u1 Z206 1)⟩,⟨Z618,(R (R Z2058 u112 112) u120 120),Z618,Z618⟩,⟨(R u82 Z1000 82),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1282 u73 73) u81 81),Z3464,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z334,(R u67 Z1791 67),Z3918,Z334⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z2152 98),(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2750 u119 119) u125 125),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3572,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z421 1),Z1881,Z3976,(R u1 Z421 1)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u48 Z2224 48),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2958,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1446 u96 96) u124 124),Z3670,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩⟩,⟨⟨(R u67 Z546 67),(R (R Z1982 u47 47) u55 55),(R (R Z4156 u60 60) u124 124),(R u67 Z546 67)⟩,⟨(R (R Z941 u3 3) u17 17),Z2329,(R (R Z941 u3 3) u17 17),(R (R Z941 u3 3) u17 17)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R u126 (R Z3228 u125 125) 126),(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨(R u32 Z1501 32),Z3764,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2564823 ok2564823)
