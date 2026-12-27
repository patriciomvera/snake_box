import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1396146674501828630) (lf 1089997568963535010) (lf 123155503644696)) (node (lf 12013707411) (lf 1433759) (lf 132507057660081) (lf 105565330604086)) (node (lf 10671595673) (lf 1679563) (lf 3350935) (lf 16643981413)) (node (lf 4094042157) (lf 47834326425623) (lf 3342675) (lf 4094042157))) (node (node (lf 10134610055) (lf 66524816023577) (lf 127558852821190) (lf 10940039198)) (node (lf 30238650327047) (lf 1745097) (lf 133605831098546) (lf 123157785346106)) (node (lf 417827) (lf 1712209) (lf 3473695) (lf 417827)) (node (lf 11745452175) (lf 53332287348809) (lf 3309923) (lf 11745452175))) (node (node (lf 10403045515) (lf 103916399648939) (lf 8855486620552901755048) (lf 1425443)) (node (lf 7969822186296669536392) (lf 118211393151111) (lf 9298276040562678857908) (lf 133053792796736)) (node (lf 1026919682631073954) (lf 132506252353741) (lf 3424565) (lf 1026919682631073954)) (node (lf 132503030800529) (lf 119311441666201) (lf 3375481) (lf 132503030800529))) (node (node (lf 113811198713999) (lf 68723839311901) (lf 16980484301) (lf 16912769148)) (node (lf 12550627467) (lf 8560262142083443769480) (lf 942139) (lf 136353267253326)) (node (lf 11879653543) (lf 16309215443) (lf 3227973) (lf 11879653543)) (node (lf 3825639475) (lf 1843357) (lf 105562780467216) (lf 3825639475)))) (node (node (node (lf 1204363) (lf 101717107957911) (lf 1876195) (lf 138548666662936)) (node (lf 12013756563) (lf 175926223011888) (lf 132506722107568) (lf 123157516910646)) (node (lf 15100797073) (lf 1679501) (lf 3547567) (lf 131956831289446)) (node (lf 12684992683) (lf 1540278906820018198) (lf 3490135) (lf 12684992683))) (node (node (lf 13355901063) (lf 136902151184565) (lf 1908841) (lf 105563719991326)) (node (lf 118208171548823) (lf 125358554317000) (lf 68727597867093) (lf 131953878499386)) (node (lf 1466531) (lf 62128917192783) (lf 3195173) (lf 1466531)) (node (lf 62126769446957) (lf 66526426882073) (lf 3457383) (lf 62126769446957))) (node (node (lf 13624369291) (lf 102816351084699) (lf 15839543498) (lf 12482723875)) (node (lf 32437673631771) (lf 1035941177416278150) (lf 1693419988130136120) (lf 14362001475)) (node (lf 10846928731713944436742) (lf 8855446076609906966728) (lf 3506487) (lf 10846928731713944436742)) (node (lf 32439284441139) (lf 136904298930377) (lf 3539321) (lf 32439284441139))) (node (node (lf 113811198697607) (lf 139101174472877) (lf 139104396091565) (lf 1425475)) (node (lf 1279055281468424204) (lf 13893214411) (lf 8389566525) (lf 15369683030)) (node (lf 15637815465) (lf 5973385299) (lf 3342663) (lf 15637815465)) (node (lf 7852204085) (lf 1679517) (lf 131951059927056) (lf 7852204085)))) (node (node (node (lf 1105927) (lf 35737953558581) (lf 1892455) (lf 102265050841116)) (node (lf 1237015) (lf 1581241) (lf 7852679219) (lf 131953610063926)) (node (lf 15100780689) (lf 1504246261309063182) (lf 3522833) (lf 133057014022256)) (node (lf 12684992653) (lf 972895731106496662) (lf 3408225) (lf 12684992653))) (node (node (lf 92919001391241) (lf 136901614182553) (lf 132506789404873) (lf 123155906297886)) (node (lf 118209782145171) (lf 98531217785703672605851654) (lf 136905641320629) (lf 12885450816)) (node (lf 1417379) (lf 62128917192721) (lf 3326245) (lf 1417379)) (node (lf 132503030849709) (lf 53332287234073) (lf 3285391) (lf 132503030849709))) (node (node (lf 17043571204107) (lf 35738222026797) (lf 15168258218) (lf 1335363)) (node (lf 10671595675) (lf 7047159881) (lf 136905641107641) (lf 16241279043)) (node (lf 127004935774343) (lf 47834460741651) (lf 3375425) (lf 127004935774343)) (node (lf 92487031319405306755432466) (lf 9150593986187708924056) (lf 3342715) (lf 92487031319405306755432466))) (node (node (lf 10035389090457605750792) (lf 1581239) (lf 62129722695761) (lf 1425509)) (node (lf 157232243359766) (lf 13893197963) (lf 16980484285) (lf 126458870415456)) (node (lf 12550774955) (lf 1745107) (lf 3359055) (lf 12550774955)) (node (lf 12416622771) (lf 193520556769360) (lf 86871619387416) (lf 12416622771)))) (node (node (node (lf 4764917767) (lf 66524816023607) (lf 1612345848116068390) (lf 123155772080156)) (node (lf 47830836387863) (lf 811075) (lf 134706483716275) (lf 105565599039546)) (node (lf 15101075601) (lf 114363102478534) (lf 3391773) (lf 138554706460786)) (node (lf 97318524510351) (lf 1777753) (lf 3514795) (lf 97318524510351))) (node (node (lf 2885787659) (lf 4094124083) (lf 136905372803273) (lf 131951999451166)) (node (lf 10330573028832560988180) (lf 127008023060679) (lf 139104933028053) (lf 12885729344)) (node (lf 1876137) (lf 132505178595529) (lf 3309867) (lf 1876137)) (node (lf 132504104607917) (lf 119311441764505) (lf 3506545) (lf 132504104607917))) (node (node (lf 113809185431691) (lf 35738221977629) (lf 13429788191944442740780) (lf 16241279011)) (node (lf 10671579283) (lf 14564335817) (lf 1121530463204868280) (lf 123159127523406)) (node (lf 6715398561535624495238) (lf 133605092925651) (lf 3506497) (lf 6715398561535624495238)) (node (lf 133603213631667) (lf 14094516378) (lf 86871082516496) (lf 133603213631667))) (node (node (lf 5570224147) (lf 1532079) (lf 1657386792527724592) (lf 16241770610)) (node (lf 1302679) (lf 5436448843) (lf 3227907) (lf 138553498501216)) (node (lf 12550758539) (lf 2007253) (lf 3539279) (lf 12550758539)) (node (lf 16443187381) (lf 1843409) (lf 105563317338136) (lf 16443187381))))) (node (node (node (node (lf 1138823) (lf 1396146674501730326) (lf 827491) (lf 126454038577176)) (node (lf 10403111059) (lf 864793395251757214) (lf 132506990739664) (lf 12214362166)) (node (lf 10671595665) (lf 1712333) (lf 3449251) (lf 16644874360)) (node (lf 3288702989) (lf 1540279456911474758) (lf 3359063) (lf 3288702989))) (node (node (lf 11208351879) (lf 136901614297269) (lf 127558852821158) (lf 11678236702)) (node (lf 47830836371463) (lf 1876169) (lf 2007157) (lf 12483076154)) (node (lf 811043) (lf 53331750412365) (lf 3490079) (lf 811043)) (node (lf 792729753094504590) (lf 66526963769431) (lf 3342691) (lf 792729753094504590))) (node (node (lf 11476787339) (lf 12550824107) (lf 9150634525732254580904) (lf 1425571)) (node (lf 1269787) (lf 127007486173319) (lf 2039929) (lf 136352327729216)) (node (lf 1368103) (lf 132505178579089) (lf 3359031) (lf 1368103)) (node (lf 132504104607889) (lf 136903762043033) (lf 3424633) (lf 132504104607889))) (node (node (lf 113810124955787) (lf 139101174472891) (lf 16980484269) (lf 12215238710)) (node (lf 6862900449933387776138) (lf 1663051) (lf 207816020082746) (lf 138552290541646)) (node (lf 12416524455) (lf 14430134419) (lf 3260741) (lf 12416524455)) (node (lf 3557187605) (lf 2072789) (lf 9664225296) (lf 3557187605)))) (node (node (node (lf 1335435) (lf 12416639143) (lf 1908965) (lf 86871887822876)) (node (lf 14161240211) (lf 175926222979120) (lf 1990771) (lf 12214640694)) (node (lf 15101075615) (lf 15906480269) (lf 3383707) (lf 133056342933606)) (node (lf 15906218155) (lf 119311441748167) (lf 3539287) (lf 15906218155))) (node (node (lf 13356032135) (lf 136901614280857) (lf 66528037642343) (lf 10603749406)) (node (lf 118207768879239) (lf 1630279) (lf 112434676543674628493180980) (lf 133053390143546)) (node (lf 1859747) (lf 53331750412305) (lf 3227941) (lf 1859747)) (node (lf 35737416572945) (lf 66526963769429) (lf 3506535) (lf 35737416572945))) (node (node (lf 13624500363) (lf 846779546229620890) (lf 15839543466) (lf 12483584058)) (node (lf 32437673615379) (lf 1035945575462789254) (lf 1693419987324829752) (lf 15033172035)) (node (lf 10847144904496058220550) (lf 8265082710607389065360) (lf 3522871) (lf 10847144904496058220550)) (node (lf 30240126951443) (lf 136903761928345) (lf 3187075) (lf 30240126951443))) (node (node (lf 113811198828687) (lf 139100905906333) (lf 132507057627309) (lf 13825851470)) (node (lf 1548445) (lf 13893214411) (lf 1711436585663037500) (lf 133055269191766)) (node (lf 15637881001) (lf 7852433491) (lf 3162443) (lf 15637881001)) (node (lf 4094074901) (lf 2072733) (lf 133050571571216) (lf 4094074901)))) (node (node (node (lf 1006706695) (lf 31339772813337) (lf 57731273252903) (lf 105563585773596)) (node (lf 17044108140563) (lf 581699) (lf 64329148424243) (lf 133053121708086)) (node (lf 15101075613) (lf 1504246261309030414) (lf 3424537) (lf 136355548954736)) (node (lf 15906349229) (lf 118761685926038) (lf 3440993) (lf 15906349229))) (node (node (lf 110511187435657) (lf 7084382990303170461848) (lf 132506789404841) (lf 10604027934)) (node (lf 6715326495144419672198) (lf 118211393167559) (lf 139104664576213) (lf 113262583201856)) (node (lf 1482915) (lf 132505178595533) (lf 3162407) (lf 1482915)) (node (lf 132503030849705) (lf 66526963769369) (lf 3375473) (lf 132503030849705))) (node (node (lf 43432789811215) (lf 35738222026781) (lf 1941613) (lf 13825761358)) (node (lf 10537361555) (lf 14027399367) (lf 136905574121688) (lf 16643981379)) (node (lf 127005875364007) (lf 63227757748243) (lf 3408193) (lf 127005875364007)) (node (lf 133602945179827) (lf 1728715) (lf 3391869) (lf 133602945179827))) (node (node (lf 7674638247921714299016) (lf 1581231) (lf 62129454063665) (lf 1876142)) (node (lf 157232243359758) (lf 13893197963) (lf 139104597409980) (lf 131956428636256)) (node (lf 11611234443) (lf 16443416787) (lf 3440975) (lf 11611234443)) (node (lf 12685058227) (lf 23623114840) (lf 11678187544) (lf 12685058227)))) (node (node (node (lf 9597689991) (lf 66524279136281) (lf 1612345298024710182) (lf 133051376877596)) (node (lf 47832447000599) (lf 696397) (lf 134156727894226) (lf 12482797626)) (node (lf 1008911880251736216) (lf 114363102478478) (lf 3359007) (lf 138555109113976)) (node (lf 11879702695) (lf 53332287348821) (lf 3539297) (lf 11879702695))) (node (node (lf 1812062219) (lf 4094124059) (lf 136905372803241) (lf 133051511095326)) (node (lf 10330573028832560988168) (lf 118210990497927) (lf 139104933028021) (lf 15369502784)) (node (lf 1482925) (lf 114912858284177) (lf 3277107) (lf 1482925)) (node (lf 132503030833297) (lf 123709622509769) (lf 3539313) (lf 132503030833297))) (node (node (lf 96216999387271) (lf 68723839311925) (lf 16980517101) (lf 16241680498)) (node (lf 10671579275) (lf 15638077641) (lf 136904768684216) (lf 15369617486)) (node (lf 8486322021408760414342) (lf 118211795902611) (lf 3522881) (lf 8486322021408760414342)) (node (lf 133602945163411) (lf 1843413) (lf 11678122000) (lf 133602945163411))) (node (node (lf 3422773267) (lf 1532063) (lf 1657386792259289136) (lf 16644423800)) (node (lf 1302671) (lf 7315497035) (lf 3285391) (lf 16107044965)) (node (lf 6862972516324592599178) (lf 1761367) (lf 3162451) (lf 6862972516324592599178)) (node (lf 16443220149) (lf 1859683) (lf 10201096216) (lf 16443220149))))) (node (node (node (node (lf 1204359) (lf 1396146124410372118) (lf 893029) (lf 133051108442136)) (node (lf 12013723795) (lf 1441187618913452080) (lf 132506990739632) (lf 113261912113206)) (node (lf 12953313437) (lf 15906513101) (lf 3482023) (lf 16912449637)) (node (lf 7315267629) (lf 1540279456911474710) (lf 3424599) (lf 7315267629))) (node (node (lf 13355835527) (lf 136901614297257) (lf 127558852591782) (lf 100066161770526)) (node (lf 47832447049751) (lf 1745101) (lf 68727597867123) (lf 15369453626)) (node (lf 1368227) (lf 62127843434573) (lf 3522847) (lf 1368227)) (node (lf 1450033) (lf 53332287348761) (lf 3359079) (lf 1450033))) (node (node (lf 13624270987) (lf 12550824091) (lf 9150666052578913616040) (lf 12214255651)) (node (lf 17044376608787) (lf 127008023044231) (lf 1693419988130267224) (lf 138551351017536)) (node (lf 56628540153895) (lf 132506252353737) (lf 3424567) (lf 56628540153895)) (node (lf 7084346957107568115856) (lf 136904298930389) (lf 3449251) (lf 7084346957107568115856))) (node (node (lf 113811198697611) (lf 139100906021037) (lf 15906480301) (lf 12483674170)) (node (lf 1286173) (lf 43435877294091) (lf 2072701) (lf 123159664394326)) (node (lf 15637749927) (lf 133605092909203) (lf 3293509) (lf 15637749927)) (node (lf 7852171315) (lf 1745053) (lf 113259361976336) (lf 7852171315)))) (node (node (node (lf 1335443) (lf 12416639127) (lf 1941733) (lf 11678220316)) (node (lf 14161436819) (lf 12953559217) (lf 7852679267) (lf 15369420854)) (node (lf 10537345169) (lf 1695823) (lf 3178761) (lf 136354877866086)) (node (lf 12685025453) (lf 118211661586583) (lf 3318163) (lf 12685025453))) (node (node (lf 9740205152083120300038) (lf 136902151184553) (lf 62129454243881) (lf 113260301500446)) (node (lf 118209782161559) (lf 56630687948871) (lf 139104933028083) (lf 136351925076026)) (node (lf 434217) (lf 62127843434513) (lf 3260709) (lf 434217)) (node (lf 62126769446953) (lf 53332287332377) (lf 3539303) (lf 62126769446953))) (node (node (lf 918828892453707914) (lf 1548349) (lf 15839346858) (lf 12885426211)) (node (lf 32437673615371) (lf 1646665) (lf 136905641238745) (lf 15435874371)) (node (lf 127005338443943) (lf 8855446076609772716176) (lf 3359035) (lf 127005338443943)) (node (lf 32439284424723) (lf 9150593986187843240136) (lf 3219847) (lf 32439284424723))) (node (node (lf 7600842263877932630150) (lf 7084401006900703232156) (lf 9298240007367613317292) (lf 14362722390)) (node (lf 1302559) (lf 1679563) (lf 16980549869) (lf 136353804124246)) (node (lf 1342096881098178570) (lf 5973385237) (lf 3244363) (lf 1342096881098178570)) (node (lf 7852236853) (lf 1135030265628426396) (lf 136349106503696) (lf 7852236853)))) (node (node (node (lf 1543626759) (lf 35737953558569) (lf 1612345848116297798) (lf 10469531676)) (node (lf 47830433718291) (lf 614467) (lf 7718199347) (lf 136351656640566)) (node (lf 15100747921) (lf 1504245711217672206) (lf 3522841) (lf 138554572243056)) (node (lf 15906218125) (lf 118761685827734) (lf 3473761) (lf 15906218125))) (node (node (lf 1138699) (lf 1531963) (lf 136904835915977) (lf 15369224222)) (node (lf 7896026205551422750854) (lf 127007486189767) (lf 139104664576181) (lf 117660629778496)) (node (lf 1417385) (lf 114912858316945) (lf 3211559) (lf 1417385)) (node (lf 132503030849681) (lf 123709622509781) (lf 3457393) (lf 132503030849681))) (node (node (lf 43432789794827) (lf 68723839311931) (lf 68727060930637) (lf 14362001443)) (node (lf 10537361547) (lf 14564270279) (lf 136905574121656) (lf 16912449603)) (node (lf 127005338427527) (lf 12470512450370236071954) (lf 3440961) (lf 127005338427527)) (node (lf 133603213615283) (lf 1728667) (lf 3416479) (lf 133603213615283))) (node (node (lf 1204243) (lf 1581215) (lf 1657386792527921232) (lf 15436464230)) (node (lf 157232243326990) (lf 1663115) (lf 3162371) (lf 133055940280416)) (node (lf 12550791339) (lf 1777877) (lf 3457359) (lf 12550791339)) (node (lf 16443154611) (lf 23623114832) (lf 100065759117336) (lf 16443154611)))) (node (node (node (lf 11208302727) (lf 66524816023605) (lf 128108608643271) (lf 136349911810076)) (node (lf 30238650327059) (lf 11953940565911115726914) (lf 134156727894194) (lf 113262180548666)) (node (lf 319523) (lf 114363102445710) (lf 3408159) (lf 319523)) (node (lf 11745452199) (lf 66526426882133) (lf 3162467) (lf 11745452199))) (node (node (lf 5033287691) (lf 3959840795) (lf 132506789159081) (lf 136350046027806)) (node (lf 12416393353) (lf 127007083520135) (lf 9150688575524852891828) (lf 126456722931776)) (node (lf 1876141) (lf 132506252353743) (lf 3309875) (lf 1876141)) (node (lf 106114751733905) (lf 123709622509721) (lf 3342709) (lf 106114751733905))) (node (node (lf 113809185431687) (lf 35738221912093) (lf 16175177933) (lf 16643981347)) (node (lf 12550660251) (lf 15638143177) (lf 1024115) (lf 131955220676686)) (node (lf 3825606697) (lf 16309199059) (lf 3547567) (lf 3825606697)) (node (lf 133603213598867) (lf 1843405) (lf 100065222246416) (lf 133603213598867))) (node (node (lf 5570256915) (lf 1499311) (lf 132507057856721) (lf 16912859260)) (node (lf 10671579279) (lf 5436448781) (lf 3293443) (lf 16241279077)) (node (lf 1417261) (lf 48934106587159) (lf 3277139) (lf 1417261)) (node (lf 1499191) (lf 13060808269526108487714) (lf 113259898847256) (lf 1499191))))) (node (node (node (node (lf 1335431) (lf 12416639155) (lf 958565) (lf 136349643374616)) (node (lf 14161207443) (lf 175926223011896) (lf 132506990543024) (lf 117659958689846)) (node (lf 15100797081) (lf 1941709) (lf 3514795) (lf 16913309820)) (node (lf 11879686315) (lf 1540279456911376406) (lf 3473751) (lf 11879686315))) (node (node (lf 11208417415) (lf 136901614297241) (lf 127008761233574) (lf 102265185058846)) (node (lf 118207768879251) (lf 1876181) (lf 66528306159669) (lf 126456320278586)) (node (lf 1400995) (lf 53331750412361) (lf 3178789) (lf 1400995)) (node (lf 35737416605713) (lf 66526426882121) (lf 3424615) (lf 35737416605713))) (node (node (lf 11476885643) (lf 12550758555) (lf 15906660555) (lf 12215148598)) (node (lf 17044376608779) (lf 963883583378350214) (lf 1693419988130267192) (lf 13825065027)) (node (lf 56628540137479) (lf 132505178546321) (lf 3473719) (lf 56628540137479)) (node (lf 1466419) (lf 136903762026649) (lf 3506553) (lf 1466419))) (node (node (lf 113810124955783) (lf 139101174472885) (lf 139104396091597) (lf 12886327360)) (node (lf 1279055281468424212) (lf 1486229663507824650) (lf 8389566573) (lf 14362124374)) (node (lf 12416589993) (lf 16309182611) (lf 3342661) (lf 12416589993)) (node (lf 3825639445) (lf 2072781) (lf 123154966773776) (lf 3825639445)))) (node (node (node (lf 89070240874630) (lf 1515577) (lf 2007269) (lf 100066027552796)) (node (lf 46732801187861) (lf 12953526449) (lf 7852679251) (lf 126456051843126)) (node (lf 15100780697) (lf 1504246261309063238) (lf 3326217) (lf 138553901154406)) (node (lf 15906250925) (lf 118761685926086) (lf 3375457) (lf 15906250925))) (node (node (lf 9740205152083657170950) (lf 136902151184537) (lf 136905372803303) (lf 117658348077086)) (node (lf 118208171532435) (lf 56630151012359) (lf 136905641320661) (lf 138550948364346)) (node (lf 10773348927599370633250) (lf 62128917192781) (lf 3309861) (lf 10773348927599370633250)) (node (lf 62126769446929) (lf 66526963769417) (lf 3342701) (lf 62126769446929))) (node (node (lf 1171471) (lf 35738222026805) (lf 129757540335786) (lf 12886237248)) (node (lf 10404224881745549475850) (lf 5973352521) (lf 136905641238713) (lf 16107044931)) (node (lf 127005875314855) (lf 1728595) (lf 3350935) (lf 127005875314855)) (node (lf 63225878470707) (lf 8265118743802991411352) (lf 3244411) (lf 63225878470707))) (node (node (lf 7600842271574514024582) (lf 1581243) (lf 1974385) (lf 15033811040)) (node (lf 17044242358287) (lf 1695947) (lf 16980549821) (lf 138552827412566)) (node (lf 11745468587) (lf 14564368595) (lf 3342667) (lf 11745468587)) (node (lf 93091568025198314593337364) (lf 1843297) (lf 138548129792016) (lf 93091568025198314593337364)))) (node (node (node (lf 2617368583) (lf 35737953558553) (lf 1612345848116297766) (lf 117658213859356)) (node (lf 30238650343447) (lf 680003) (lf 134706483716307) (lf 138550679928886)) (node (lf 15101075609) (lf 114912858300615) (lf 3244315) (lf 136355683172466)) (node (lf 11879702699) (lf 118211594469526) (lf 3490145) (lf 11879702699))) (node (node (lf 1006739467) (lf 33539064487963) (lf 136904835915945) (lf 126454441230366)) (node (lf 10330428896601853558792) (lf 113812943986823) (lf 134706483601589) (lf 123158187999296)) (node (lf 1482921) (lf 123709085573321) (lf 3227943) (lf 1482921)) (node (lf 106114751766673) (lf 136903762043093) (lf 3482023) (lf 106114751766673))) (node (node (lf 43432789794823) (lf 68723570860061) (lf 68727060930605) (lf 1876131)) (node (lf 12550643867) (lf 15638012103) (lf 136905573990584) (lf 117661569302606)) (node (lf 127005875298439) (lf 14430150867) (lf 3473729) (lf 127005875298439)) (node (lf 133602810945683) (lf 1663131) (lf 3383707) (lf 133602810945683))) (node (node (lf 1812111379) (lf 1532087) (lf 1657386792527921200) (lf 16107552880)) (node (lf 1288046537603203086) (lf 1679437) (lf 3187075) (lf 136354475212896)) (node (lf 11745452171) (lf 16443449557) (lf 3490127) (lf 11745452171)) (node (lf 12685090997) (lf 193520556769360) (lf 102264782405656) (lf 12685090997)))) (node (node (node (lf 13355786375) (lf 66524816023593) (lf 127008828350631) (lf 138548935098396)) (node (lf 47830836371475) (lf 1679561) (lf 134156727763122) (lf 117660227125306)) (node (lf 352291) (lf 113813011087502) (lf 3440927) (lf 352291)) (node (lf 96218744414351) (lf 48934106603545) (lf 3228003) (lf 96218744414351))) (node (node (lf 13624254603) (lf 11584825526706189451290) (lf 136904835670185) (lf 138549069316126)) (node (lf 14563877001) (lf 127008023109831) (lf 9298262528114529304756) (lf 131954281152576)) (node (lf 1876149) (lf 132505178595473) (lf 3326259) (lf 1876149)) (node (lf 132504104607913) (lf 136903762043081) (lf 3252619) (lf 132504104607913))) (node (node (lf 96217938927759) (lf 68723839311917) (lf 16175177901) (lf 16912449571)) (node (lf 12550627475) (lf 15638012041) (lf 1024059) (lf 133054732320846)) (node (lf 3288670217) (lf 133604958691475) (lf 3178821) (lf 3288670217)) (node (lf 6863008549520194945170) (lf 2072801) (lf 102264245534736) (lf 6863008549520194945170))) (node (node (lf 5570453523) (lf 1499295) (lf 132507057856689) (lf 102266795671606)) (node (lf 10671546511) (lf 14027432139) (lf 3326211) (lf 16242221170)) (node (lf 3020251149) (lf 48934106488855) (lf 3293523) (lf 3020251149)) (node (lf 1396146674501828646) (lf 16309346531) (lf 117657945423896) (lf 1396146674501828646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x116238ec361071d 0x6bc3334405880a 0xc3a38fc5db08b3 0x48c20b47218652) (w 0xb641544723823a 0xc7c169831a8e4b 0x1ca62eb85a48e4f 0x154428dc5d70a35)) (q (w 0x156a396c0f10e57 0x1cc6145872f8a12 0x148c14585070ab1 0x1cd62e285c28e67) (w 0x1ce626387378aaa 0x10821e8c2d907a1 0xf04154473b87fe 0x1cfe2e285928e7b))) (q (q (w 0x1d061fb85c38b86 0x163a3a1c42b0989 0x1d1e07a87458a36 0xfda3a4c5d70b1d) (w 0x1ca42e0474b8e8a 0x1d362158743082a 0x14ba2a6c5d70a99 0x1d3e09785650b1a)) (q (w 0x3c23a8c5050b51 0x59422247538e96 0x1d5e010831c8eab 0x16ca17fc2ff0e49) (w 0xcec15447598bae 0x1424292475b866a 0x1d76155831e8a4b 0xe0a3afc2ab0639)))) (q (q (q (w 0x5d431347618556 0x2ac1ca47638c46 0x4a40ee800e8ecb 0x7fe10c81fe8ecf) (w 0x1da616982d90729 0x1d6623a87590b49 0xb4c16483330551 0x1db60f881de8ed7)) (q (w 0x1dbe0c4818b09e5 0x1dc635b83df0d89 0x127a3b9c45b0905 0x116c2244775895a) (w 0x1de621c84d28eef 0x1dee13a82730c45 0x15643bec5990b2d 0xa243c0c3f50eff))) (q (q (w 0x1e162db85748f07 0x15122bbc5990aed 0x1d141fa45038a06 0x34c06a800e8a8b) (w 0x3a3c3c0d70c96 0x193c00747898cc2 0x192e325800e8c9f 0xc6219bc3370551)) (q (w 0xf7419b478b857e 0x1cf61dc873c866f 0x13ca3c6c77f0511 0x4fc206840f04da) (w 0x83c101478f827a 0xaa432b800e8f23 0x150e2eb85428caf 0x15423c9c7370991))))) (q (q (q (q (w 0x141c2a447958a86 0x1612283c5230406 0x1e5e28f85238b8a 0x175c2c14799870e) (w 0x1e6e281851e8b07 0x156c23d85090b75 0x156e323800e8a13 0x1bb2323c5230ae5)) (q (w 0x1e7635a86870432 0x1a523cfc3e70551 0x1e8634486870746 0xe1c3d1c5830b1d) (w 0x17542e947a587ea 0x1adc10c86f68ba7 0x13ec29d47a78d12 0xa7227dc52d03a2))) (q (q (w 0x103c279452d8abe 0x19840a0453b881a 0x140429846618e0e 0x79c3a74501825e) (w 0x15c418941e7853a 0x1d3e25684d68a63 0x1ea6204840f0939 0x1eae35980630c9d)) (q (w 0x142e2c7850b0a61 0x12b424e453187ea 0x1ebe1ff844a8f5b 0x163c3d8c5d70ae1) (w 0x1ed625684d28f67 0xc4c3dbc7850a41 0x1eee3a885868f73 0x188c33587b901e9)))) (q (q (q (w 0x19b43cc80f48f73 0x17142b947bd8c46 0x18ec0ec86268f7f 0x1f0631f84dd09be) (w 0x1f0e12a82530c3d 0x1f1630d82530d55 0x1f1e30682610cf9 0x3a399c73301e9)) (q (w 0x194c00747c98c86 0x1024207849a8ca7 0x1dae3b584888f97 0xd6e1dc835b0725) (w 0x1f360b081650911 0x1f3e205840f09a9 0x1f4616c82dd0911 0x19ea3e9c5050b69))) (q (q (w 0x11323eac66d0746 0x11b20c9c1890326 0x13d23ebc40d060a 0x429387d98b96) (w 0x10a426347db825e 0x1f7e1d984c88fbb 0x13d627b84f50001 0xc7c18d82d30595)) (q (w 0x1f861b883ec89ef 0x181e10b82190c0d 0x198c3f1c2190ccd 0x1f9e19c82a88fcb) (w 0x1f7a3f4c3fb0891 0x1f7e1d987410436 0x100609584090801 0x11423f5c2ef063d)))))) (q (q (q (q (q (w 0x132a3f6c043008a 0x116c22547ef8856 0x16d428285568fe3 0xf8c3cf45058516) (w 0xa1c3ca82008f3f 0x1cf405383908f2b 0x1fd6159879e8fe7 0x15ea3fbc4310905)) (q (w 0x10a420a457b8b96 0x15ae2e5856a8ff3 0x1f223fdc3db066d 0xf62035c06700d6) (w 0x86c36147fd85de 0x20061b083d88fff 0xc7a401c5c50b4d 0xf741544805857e))) (q (q (w 0x95e12b8612900f 0xe4c404c3750551 0xc62405c3030ed2 0x19c3d5480d8566) (w 0x5a422147ab8d66 0xaa2221c483090e 0xe5a1dac3b50776 0xf24154480f8582)) (q (w 0x136c0fc84be9023 0xf6c40344bf89a6 0x135c0b58440900f 0xbd41ec481389a6) (w 0x205e2818200902b 0xa7400087d90abd 0x7240e687da8fb3 0x13bc0fd84c0839b)))) (q (q (q (w 0x13be1a282a883f7 0x206633182170be5 0x16e23c6c78d07e5 0xd841c945b98b32) (w 0x1d9639e87649037 0xd7440ec3790935 0x20861778318903f 0x135a411c3a507e5)) (q (w 0xe4a412c4d302d6 0x4ba413c39705aa 0x79424884fb89f6 0x1d163a283f283cb) (w 0x3c2414c30107b1 0x107c200482b8132 0xb6c1698424883f 0x20be1ff849a905b))) (q (q (w 0x20c6100879b01e9 0xa1a419c261050d 0x10bc24447938f26 0x1e8e3d183f6906b) (w 0x13ba1e2c3c51021 0x1d2c07943418682 0x1d2e06480f089df 0x10ac1d987410995)) (q (w 0x124020831a9023 0x20de23084488093 0x19e22dcc5b90b2d 0x114241cc4dd06c2) (w 0x1ecc187483b85ea 0x71c100483d87ee 0x1e6e3cd8200907f 0x1cfc1f9484181e2))))) (q (q (q (q (w 0x2941c385858b0a 0xe143cb80f48e7f 0x211619484749087 0x1e66052879901e1) (w 0x176a423c4330845 0x137c33248498656 0x213603985da9097 0xfcc427c5b908e9)) (q (w 0xa72429c32910a3 0x30c07845678ace 0x11b40a8884690ab 0x2b42f941518282) (w 0x215e3b684d6908f 0x134a3acc7590829 0x954332485988fa 0x29407a485b8cce))) (q (q (w 0x217e04d87a490bb 0x1d9a2c4c5990b11 0xbcc007486182f2 0xe3c1c982c9010a) (w 0x166c397883290c7 0x219e194883c90cb 0xe4a2a5c55d0a95 0xc62434c38f0052)) (q (w 0x9418c486b8642 0x8418f486d8636 0x216a437c80f0582 0x21c6311877b04f6) (w 0xfca42dc27110b5 0x914425486590ca 0xf8c1bc849f0cfa 0x111c40f424587b2)))) (q (q (q (w 0xb241c74245848a 0xca41fa487390d2 0xc6443682ca90eb 0x21de18382a88597) (w 0xfd2122c673048a 0x16541fa48798662 0x11d42dac5b50b6e 0x1e8e3d1838290f7)) (q (w 0x21da43ec0a501e1 0x916339824506ba 0x157a43bc1150be5 0x157e14e859d0b96) (w 0x105243fc35d0551 0x148c1c248818856 0x81c26b48838b26 0x108c0b184da910b))) (q (q (w 0x81c24e4887886e 0x10dc0a784229113 0x15862b0829c9117 0x2236211802b058d) (w 0xb0c213488f8842 0x10843aa84269123 0x224e21784d28eab 0x1f9410d81170be5)) (q (w 0xb8c22648958cc6 0x22664198666912f 0x19f422682471095 0x91441482ed0f3e) (w 0xb2a44dc6730552 0x9dc425489d85d6 0x22861fd8414913f 0x13022b2c5650539))))))) (q (q (q (q (q (q (w 0x228e24d84a103ea 0xa1a452c221050d 0x170c26248a78fca 0x13cc25188a987e2) (w 0xe4c05385f29157 0xfd2456c3990766 0x14c18887b38f66 0x148407948af8656)) (q (w 0xc4c2bac5750b6e 0x142c1fb48b180a6 0x175c2b887208a17 0x215c07083d88ae3) (w 0x2141068863001e 0xedc1c9886909ae 0xdd44428856841b 0x11341ec82430112))) (q (q (w 0x215e13d86228baf 0x80426f80a50cca 0x198c2d485b70a8e 0x10a41078207082a) (w 0x71c1ba84d309ae 0x175c177866b055a 0x19d4321820d0cda 0xf64124884a841b)) (q (w 0x83433e4249889a 0xfec24f824507c6 0x83644d84af0936 0x1e922a3c2690ccd) (w 0x29410045a98132 0x110c190883c8b6f 0x212e1bc889a8baf 0x1d32431c3751135)))) (q (q (q (w 0x10ac194875909ce 0xb8c2eb86750cee 0x19ec33982ad0492 0x19bc3ea866d0cea) (w 0x4ec0ef424987b6 0x224071817b04fe 0x11341ec8243008e 0x19f22ebc2ef07ca)) (q (w 0x19ac439824907c6 0x91432188630bae 0xfec24f820d1136 0x19da106c84b0936) (w 0x211a124c6751102 0x175e33387e50442 0x92439087bf0b4d 0x1d242d245a78cee))) (q (q (w 0x190e05286628b4b 0xbbc33582ad10cd 0x1d0a3a4c3d905c6 0x165c2cc85c709ce) (w 0xaa22cbc85107e2 0x19cc40e859985da 0x91410683ff0892 0x1d6615f838e841b)) (q (w 0x3ca3dfc42f0905 0x4940ac481d80a6 0x12f620784bc82b3 0x56a0bdc12702f5) (w 0x4a40ef415b824a 0x130620784c083bf 0x1112220c40b0881 0x103423644458816))))) (q (q (q (q (w 0x1db6094876c88db 0x7ea035c06300d5 0x47c0b641fb86f2 0x5b620384aa823f) (w 0x742173c29505cd 0x4740a441d18242 0xd5614b83548293 0xac208ec11d0295)) (q (w 0x48c1fe414b8526 0xac6053835a8247 0x217a0f2c40703c9 0x1c0a8435b874a) (w 0xff627e800082a3 0x2203c4ff0001 0x149c097400189f2 0x13e6294812e8957))) (q (q (w 0x4ba27ec52b025d 0x15040f7412f8a5e 0xa762b1829c83df 0x138a27fc5cf09c5) (w 0x175428c44e38ba2 0x144e2e285128a33 0x14420f7c5c503dd 0x157428a45118aba)) (q (w 0x149e2e5859c8a2b 0x13e2294c5cb0a65 0x16fc2cf44f98b9a 0x14be2df85368a57) (w 0x13f2000c5bf0001 0x16fc2b044fd8b7e 0xa762d8829c8a67 0xff229bc58d0afd)))) (q (q (q (w 0x16342b243fd8b1a 0x143e2a7850e8a83 0x101a29fc54f0a7d 0x49400744078a9e) (w 0x4ce099800e824b 0x3a095c12b001d 0x4a40074127824e 0x4c6098800e8253)) (q (w 0x3a2a7c651001d 0x196c007455d8c42 0x1e0038140801f 0x502005c00b0281) (w 0xa64091400d801a 0x103c0fd41238806 0x79609081e48283 0x10520a8c40d02a1))) (q (q (w 0x19cc43f41fb8f76 0xe742a04561841a 0x10c3e44563874e 0xf742b045658636) (w 0x19cc176887e8aff 0xffc224858d841a 0x826104876c8b3b 0x167e00580070251)) (q (w 0x121a2d8c253050d 0x88414545bf860e 0x172e02987bc8b8b 0x188a29ec3fd0a79) (w 0x152c10045cd9162 0x174632383148b9f 0xdce24e83730941 0x188a2eac5750629)))))) (q (q (q (q (q (w 0x1f1c144462181e6 0x101c2d146478e3e 0x196e1a787608ca3 0x10a414587370995) (w 0x1cde2438483034a 0x2c00680070f91 0x1eee0a184248ec3 0x190a2bac5750621)) (q (w 0xc3a321c77b04e2 0xf6c15447bd8556 0x8b43b048478ce6 0xa1a425c6730452) (w 0x1ef41c7485f8e56 0x218e0c5846c8f7b 0x2441ca486788a2 0x2216229847490ff))) (q (q (w 0x210e1d480991085 0x1d7a44dc0450f91 0x1f223afc387009e 0x22ce1c988690106) (w 0x132245ac4dd0cf9 0x210a249c2010926 0x42c2f9862300a6 0x137433c4843822e)) (q (w 0x1fcc05587c8916f 0x36c06c87c88fe7 0x1426284828a9173 0x17ca45dc2ad0829) (w 0x43c333871f0b8a 0xe5a2e2c1110226 0x10a424148bd804a 0x23063be83f6917f)))) (q (q (q (w 0x199a3b0c6730ec1 0x1d8413388c38f1a 0x121c21981a5031a 0x13cc181824d0906) (w 0x10c421048c588ce 0x562464c2b9118f 0xae421048cb815a 0x23261ff88c8919b)) (q (w 0x233e16b82d30905 0x234624382db0909 0x228a469c1c30911 0x175c14548d587fe) (w 0x112246bc3970cce 0x7a40b648d987fe 0xd6424d416d8996 0x5b426248db8966))) (q (q (w 0xf400a840682db 0x1cea46ec313061e 0xa8421888d50cb6 0xe1c03c83548cb7) (w 0x23742c048df8706 0xe0c1c3807906aa 0x914218873a80f3 0x834166829c91c3)) (q (w 0xe0c46f834f0afa 0x237e33c86690ce2 0x1cea471c2bd0f91 0x34c3e448e58556) (w 0x23a6176844891cf 0xf417348eb88ba 0xfda476c313061e 0x10c42ce48ef8652))))) (q (q (q (q (w 0xe0a2cec73b11c2 0xaac2c2c34f0b0a 0x200406a83ec91e3 0x1dcc218879e91e7) (w 0x23de3bf83f291eb 0xa8410648f9850e 0xe3a47dc67311aa 0x83415c873b05ba)) (q (w 0xa7c15088f291fb 0x23ce1b0820d05ea 0xe5421281611195 0xae421888d10eca) (w 0x116c339879f07ce 0x1fce3f9839082c3 0xf4c339879f119e 0x100422482ed05ea))) (q (q (w 0x1e7a0b0c45b02c2 0x2002465c38f0572 0x12541c248ff81aa 0x163c2a585830402) (w 0x1cdc19083f70b36 0x1f943318623014a 0x9bc13b827b0cce 0x199426e867d08b6)) (q (w 0x38440a490189c2 0x240e2708665102b 0x1384482c2770cc9 0x10a43dd81fe920f) (w 0x1f9426484cb0922 0x199c48381ff8cc6 0x1cd42cd854b04de 0x1994248c3f10b26)))) (q (q (q (w 0x240433b832909c2 0x1e7c06f88e28f77 0xaac39082e307b2 0x163c3d889030f76) (w 0x137433e867307e2 0x19dc19484e10cca 0x7fc33347bb9202 0x1994137867b04ee)) (q (w 0x1e8a0ffc67909c2 0x23042a481ff0556 0xca43dd834f0e82 0x19b43ea89010cee) (w 0x1d0a0ffc6790cf6 0x160c39a8383091e 0xca41f8858f0b26 0x19d415689010cee))) (q (q (w 0x1f54336867b03fe 0x23742b741ff8cf2 0x19da2a4c8ed091f 0x19cc190832911ea) (w 0x62c14f846c8e83 0xffc46c8451048a 0x55c15e84268f77 0x55e1ff81db0f92)) (q (w 0x23c446c88e10f75 0x1f5433688fb07a6 0x109c16b84228fcb 0x1409a81589183) (w 0x55c12181df02f6 0x13b446c87af05ea 0x2304250849b03ea 0x55e1ff86730f3e)))))))) (q (q (q (q (q (q (q (w 0x114c21488530ced 0x23c446c873b0b3a 0x19b43f2815707a6 0x198a3f2c1ff0faa) (w 0x149407848e184ee 0x1d1443e48e38122 0x23c606180dd0c46 0x1052441c88307e5)) (q (w 0x228c1fd8447117e 0x22fe339820d0542 0x199c3c6c2530f19 0x116c4688271034a) (w 0xe0c1b5874291eb 0x1ec42c1873500f2 0xca41f8858f0b26 0x227c33e436b855a))) (q (q (w 0x183447a8904913f 0x19cc44f879f07d6 0x40c424883c91eb 0x212439f86229093) (w 0x19dc47a8663055a 0x122c3f2867506d6 0x190433d866d0faa 0x35c1ec82e30cd2)) (q (w 0x83414f82a107da 0x137c33283ef03fe 0x99c279473f8cfa 0x6e40df8761096a) (w 0x23440d2878d0cce 0x1fe43b9484988b6 0x20f42c783210e52 0x13fc295812307e6)))) (q (q (q (w 0x19041b58677055a 0xf6417184e50cd2 0x1834424866511e2 0x198c39f879f07d6) (w 0xdac33b867311ea 0x7fc24587e50cea 0x190433d866d0faa 0x19d415685850cd2)) (q (w 0x7fe3ea866d0fca 0xe3a1b5c2c50729 0x116c1cc873f919e 0x19e426f867d1092) (w 0xa6c0b647e589c2 0x14042d785bd080a 0x132c0c2815d03d2 0x1f4c39a847b0e86))) (q (q (w 0xfc442885950b26 0x1514078416d8856 0x2a431180c903d3 0xecc1c985f30122) (w 0x19dc194816d0732 0xfac33a860d0fca 0x19f41b081570f3e 0x19cc27084df0cf2)) (q (w 0x1cda054c6410ce2 0x70c1c886670bae 0xcac3b985db05ba 0x116c46788d10642) (w 0x70e13788d682af 0xe4616c82dd0ee5 0xfc42cd872f0385 0x23440d288cf02ae))))) (q (q (q (q (w 0x19e426e867d08b6 0x10043a0849082af 0x19940ab83d30892 0x116c467867b0152) (w 0x137433e86730f3e 0x17cc1d981ff0cf2 0x7fc33d839102c2 0x19e426e867d0f3e)) (q (w 0x1f8c0a441578ce6 0x12ac455852904c6 0x614229815d055e 0x11d42658249082e) (w 0x10ac24684a708f6 0x19c424886750e86 0xca426e867d0c82 0x12343a141618cee))) (q (q (w 0xaac15c82490cea 0x1ca43e9873502c2 0xfc42c785950b26 0x61633b832902c3) (w 0x1c820e1c6730fe5 0xf6417182af8f66 0xaac15d87c901be 0xe641d985f30386)) (q (w 0x19dc1948903030a 0xca40b08678830b 0x152c41f41618cee 0xfd4278859b0496) (w 0x175c0bc8663089a 0x9bc3e48091015a 0x2b63398765072a 0x5e42158885089d)))) (q (q (q (w 0xae43e486750802 0x16543e980ad0576 0xe641d985f307ea 0xd8c1e983d502c2) (w 0x55c33b8329030a 0x137433e879f07ce 0x2a433286730cf2 0x120a056c67b03fe)) (q (w 0x233c1c782d905ba 0xfb406b8801088e 0x83414f82a11146 0x55e1b083ef0ce6) (w 0x58622d83910e7d 0x764331821b0401 0xd840b04185838e 0x55e33981570f3e))) (q (q (w 0xf042f9821b1021 0xb8c2d382ab071e 0xfb41fd80d71002 0xa7c15086751146) (w 0x227c331820d11fa 0xd841f7867b0ce6 0x23820e1c6770652 0x61424f84a30fbe)) (q (w 0xfc42f9859b0a96 0xe5c1cc83c10122 0x5b20c2c329071e 0xca41e0c6410ce2) (w 0x2002202c6770cea 0x22b43e480e105ea 0x61415d82b9080a 0x19dc0e184e50f3e)))))) (q (q (q (q (q (w 0x2b4245836102ae 0x19ec33980a90cca 0x1ce414340a983fe 0x2ac05387c8815b) (w 0x616156838282af 0x230415e87cd02b1 0x199a0e1c3ff0b3a 0x1f1c45241ff8c8e)) (q (w 0xaee33381ff10ee 0xaea202c73b0ce9 0x16041aa42bb8b8a 0xe2402b8407073a) (w 0x3d406380c5070e 0x160c42b887d014a 0x183441985510a36 0x198c320866907c2))) (q (q (w 0x19bc13b867b112a 0xea42e544178152 0x188c2f985db014a 0x199c08581170232) (w 0x70c33a82ad082e 0x19ec1a282770cc6 0x15fc26f86650cda 0x19bc33e84dd0cf2)) (q (w 0xf4c46a41c38152 0x173220bc6730f76 0x11d2246c0c301ba 0x1d0a248c32508aa) (w 0x12442b188df0952 0x10ac12481230b42 0x1f4c20b8675055a 0x155c2c187290e6a)))) (q (q (q (w 0x19c415d85510aaa 0xa84336867b0cd2 0x19f426e86790afe 0x70c33b80a90cde) (w 0xab447d8674882f 0xcb442187b9069e 0x17cc2ed809900a6 0x42c08b81190c46)) (q (w 0x19e40e18677082e 0x19ec186866d09ba 0x42e33e80a90cde 0x22ca08bc8b70cf9) (w 0x200433281c381c2 0x154439488bf09be 0xae42eb88330cea 0xe3c1c9860d0556))) (q (q (w 0x19f433d836107c2 0x45c2bf83bb0cce 0x2a433783f90216 0xaac15c824887f3) (w 0xd84451838f07f6 0x1ca4150867b0ce6 0xfe433b82bb0aa2 0x19ec08b857f0776)) (q (w 0x42e054866f0216 0x42c26f826f0cc9 0x2a433783df0cfa 0xfa41f282a88153) (w 0x114418388628217 0x15ac29642bb8892 0x10e43b943bb91da 0xf9619083290cee))))) (q (q (q (q (w 0x108c210802b02b1 0x105e1cc83f687f3 0x188c270827b0cc9 0x82c1fc44a78cf2) (w 0x82e211888709b6 0x14a6145820f09a9 0xd4e1a9809f0711 0xaa22a2c45d0891)) (q (w 0xedc15445638872 0x10d421043b7877e 0x167621a88cc8ad7 0x1f2415c8363071d) (w 0x19cc17682f50552 0x108416a888e8b4f 0xf2c1e382a88b5f 0x16f61bc84be878f))) (q (q (w 0x17161ba83030e49 0x1ef22e5c45d0905 0x1d822e6c2e307a6 0x9c21245d782ce) (w 0xaa41b582c5086a 0xdae33982ed0b4e 0x199a2d3c4610551 0x59c14587610372)) (q (w 0x191e10788d1034a 0x1352392c255050d 0x20da39bc4bb0446 0x14d408e473985da) (w 0x3d410184f900ae 0x2940d681a904b2 0x199c331828b050e 0x1904338826f04ee)))) (q (q (q (w 0x152c292820f0822 0x166c39786470cee 0xfac30683e507ea 0x47605486730f3e) (w 0x5e401381570165 0xe54212836304ee 0xdac15c88cb089a 0x7e4276811d0cda)) (q (w 0x1e7c21a84db09a6 0x2a4076867307c6 0x17cc1ad86628167 0x19da08ec231044a) (w 0x55e214843908ea 0x113c0b8811d0ec1 0x134c26d84bb09da 0x15bc47682fb02ae))) (q (q (w 0xb8c02a8057080e 0xab4187831306a6 0x2cc33a86410cd2 0x1f4c2c785830f62) (w 0x1e7c1f283f50b2a 0x213208ec0a90ce6 0x5e40278053009a 0x113c0d280f502e2)) (q (w 0xe54229847b0122 0xb7c16d81570cee 0x2a4214843905ae 0x212c118811a82f3) (w 0x13b422781710ec2 0x5e426984db0976 0x1f4c08e866d0b9a 0x163c2ca85250f62))))))) (q (q (q (q (q (q (w 0xfac1f283f50b36 0x2cc200879f07ce 0x129c076866f0ce6 0x137433e84e10cca) (w 0x2382059c0a90cf2 0x19d42128143040a 0x160c1c282ad092a 0x163c04c85a90a96)) (q (w 0xfc42f9866d0b36 0xb541e582dd077e 0x2cc1cc879f07ca 0x1374270867d0cca) (w 0x2a4339866f094e 0xb6c25f40b38cf2 0x101c2b7411d8542 0xd4e029873282f3))) (q (q (w 0x19e426e83df0cf9 0x89426d40b38166 0x12140b384da86d7 0x211a253c45b0876) (w 0x198a27cc2a1054a 0x89411885f30136 0x191e1a087728a6b 0xb542d7838b0419)) (q (w 0xe3a39fc73b07fe 0x1d96106874185ae 0x1d923dcc88707f1 0x16343dd476586c2) (w 0xd9c250458d886a 0x1f7e339879e8f7b 0xaa23f1c09701e1 0x1d043cf47e58606)))) (q (q (q (w 0x8323a0c67306c2 0x2cc0548361077e 0x1d443f484148fe7 0x19d415683830b0e) (w 0x15841a782ed11b2 0xb743f4c20d048a 0x19b405983990852 0x3743a447f98fe6)) (q (w 0xf2c2f985a90c46 0x1e8a2d4c399041a 0x137c33285a9069e 0xab41cc866f0652) (w 0x2a43fc873f0cea 0x1fcc336830d0166 0x198c13f86228b53 0xf2c2f9809b0132))) (q (q (w 0xe0c1c3834f041a 0x75424f47a38732 0x12c429448378962 0x234c0e086670ec2) (w 0x12242ed845f034a 0x105c190832b0906 0x162c291872f0b26 0xab42d486770f46)) (q (w 0x2a4186873f0cea 0x1fcc33680b30cde 0x1f7a20bc67d0ff2 0x105c0548529877e) (w 0x15bc14d88ec8b53 0x1ec42c188dd00f2 0xfc43d2858f012a 0x17cc39f8675055a))))) (q (q (q (q (w 0x1f7c1e582dd07ca 0x190433485a90cda 0xe64337848b061a 0x25605984170152) (w 0x1d821f2c3e7076d 0xab420244178456 0xd4424744058556 0x160c46f88ed0706)) (q (w 0x21442c784550f62 0x190433483f10f4a 0x16d4248448f8652 0x157c09145a98776) (w 0x16cc20a84910abf 0x16a42b987b11006 0xab424783a10736 0x11bc194858d0cea))) (q (q (w 0x19f424586690ce2 0x123e3b2866d0852 0x17cc0b8841709ad 0xbb41d2844d092e) (w 0x1fa4106824511d6 0x10a421d84390ac2 0x19da20bc7650cda 0x137c3328417091e)) (q (w 0xca415744178cfa 0xb8c22388cf0cee 0x1d9c15588010942 0x21a4106838f1166) (w 0xabe337836111e6 0xa6c1a8817905cd 0x1e41c1803d002a 0x1ec42c187210626)))) (q (q (q (w 0xca41f887a50b1e 0x1c7c08687c6802b 0x13ac26d822f0cce 0x174c23c84d30946) (w 0x19f42ca85910fa6 0x19c41dd845507ea 0x17cc1cd83a10652 0x122c2028015074a)) (q (w 0xabc33686690c82 0x105c33e84df0cca 0x2a405980950cde 0x5633783290f66) (w 0xc3c22f8171112d 0x163c29a87b10ec2 0x175a086c3f10f4a 0x5e6241848908be))) (q (q (w 0x6ec125848d0bb5 0x112c2428499031a 0x8c43b0845f02e2 0xc8408683a50be6) (w 0x134c26d84b102f2 0x19b420280150cee 0x19f426f8665055e 0x2cc3378095082e)) (q (w 0x83c26d40158152 0x92e229887a821b 0x7dc14385470ec1 0x114c39784f3049a) (w 0x83c1f888510b36 0x9343c08286855f 0x92c2794417841e 0x17cc1178667082e)))))) (q (q (q (q (q (w 0x1d0433682af074a 0x135c412866f0652 0x25425684d30852 0x92e05480150166) (w 0x1f7a157c46909e5 0x25425684d30872 0x19dc05480150166 0x7c43b040158496)) (q (w 0xfec227849d02e2 0x1ca4187841505c6 0x1f4c44240958f62 0x20cc2a88557012a) (w 0x135c107826f0cce 0x54059857f0792 0xfec22740958152 0x1ca4187841505c6))) (q (q (w 0x45440c424b8f62 0x9bc33381ff1066 0x105e306867d0aa2 0x1cc2dd872f03fd) (w 0x654027815704de 0x92c1898453031e 0x5c413b84170f62 0x19f404a84b10ec2)) (q (w 0xab421f82df0852 0x10d433a87650cda 0xf2416d83e10c1a 0x5405480b30afe) (w 0x5c1cf87d8812b 0xe1c20c803b018a 0x160c394882b01ea 0x20620abc0990a36)))) (q (q (q (w 0x55c2a8883304ee 0x45433386230be6 0xcb42ed81190212 0xab43068095064a) (w 0x19943b2866d07c2 0x10a421a867509be 0xb3432086690ce2 0x54059857f0792)) (q (w 0x167204ac67d0152 0x70c400419587fe 0x20cc2a887b10b9a 0xf84306826f0cce) (w 0x83c2bf83c906c2 0x7fe1ff820a8387 0x101c04781cb03dd 0x10b400b84fd0292))) (q (q (w 0x14bc09184150836 0xeec2b6856f0a56 0x13ac22a845711da 0x20cc2a985550ba6) (w 0x183413786670f8e 0x1904334867107c2 0x134c25182cd0916 0x1ca40ff8675041e)) (q (w 0x1ec41878313007a 0x19940e1866d080a 0x15fc1e484db09be 0x25433e80a9002a) (w 0x9bc44c408f8166 0x154410783e10c1a 0xf2404a84db011e 0x199405480b30afe))))) (q (q (q (q (w 0x23e00a867d09be 0x48c01d80c50ca1 0x105407a80f1002e 0xe4c15580910832) (w 0x52624583610e3a 0x524336840502ad 0x1ca42e984eb08e2 0x20cc2a885530a36)) (q (w 0x188c2f986670f8e 0x42408a81190c1a 0xc9419685db07c2 0x83c0ff8675011e) (w 0x25426984db0946 0xb3432086690ce2 0x54059857f0792 0x5e2047c67d0152))) (q (q (w 0x25626984db0962 0x23c33b83410872 0x15fc1e484f90ce6 0xf7c05480150166) (w 0x107415d4015802a 0xbbc1658319085e 0x2a622e82a8811f 0xf6406180fd0c41)) (q (w 0x14942c18383069e 0x13c1f9859b0b1e 0xc6418d82ab0167 0x55e00a866b0293) (w 0xb2a0bcc66d0732 0x5e20e1c31905aa 0x5e600a866b05de 0x5e20e5c3cb0f3d)))) (q (q (q (w 0x19bc33985290b8a 0x22e43104117822e 0xe0c1a783d90186 0xc6c43682ab009e) (w 0x62c0bd41798632 0xb043ab839483df 0x17402c87c88417 0x188c3a383f480bb)) (q (w 0xc7c190804f01fe 0x5433582ef0632 0xafc1ca80ff8122 0x54335866d0497) (w 0x23c2de84d2880b 0x19cc18c82b50fbe 0x2943c8408f85de 0x198c311814309b6))) (q (q (w 0x9dc13d882d086a 0x138433e86650fbe 0x1d7220bc67909ba 0x105a20dc389009e) (w 0xdec047859b0a96 0x19bc00a866b080a 0x23c19083f5022e 0x10141bd80150cd6)) (q (w 0xf62047c66f022e 0x1f240bd8363048e 0x91e105831b0086 0x47442c83790551) (w 0x47618286730fae 0x13b41b1c2db09a5 0x91c08ec11d0f3e 0xbbc22484510316))))))))) (q (q (q (q (q (q (q (q (w 0x54335866d0ce6 0x134c27684be848f 0xb2c18c82a105ae 0x47420082ef0892) (w 0xbbc22484510316 0x176a08ec4010ce6 0xdec08e440590f2 0x19ac0478401048e)) (q (w 0xc6a047c117002a 0xbcc22881178086 0x54125866a823b 0xbbc3fa8318848f) (w 0xacc07f87688497 0x22dc33e824b0f3e 0x3fe00a866b0ce6 0x19b2125c2b50631))) (q (q (w 0x3f4311415782ae 0xd3c1c083d901ea 0x87c01740fd809e 0xa2c038850f0442) (w 0x52c33384590ad2 0x3f41c280190c86 0xc7c2ed804f0166 0x1f7c16682b50676)) (q (w 0x1cbc29285110b06 0xc841f8859b0b1e 0x19b433b841102ae 0xbbc3ea88b70cfa) (w 0x23c33d80150cd6 0xc840a440198cde 0x10ac224845310a2 0x1f5400c86750802)))) (q (q (q (w 0x19bc33b80ff0cda 0x19ac177808f0cf6 0x1cf41e84019802a 0x1e2c123833306ea) (w 0x19ac177866f0ce6 0x116c45a402f802a 0x23c01784010892 0x5433582ef0cf2)) (q (w 0x1f54480402f8032 0x19bc00c802f0cda 0x6633c808f0cf6 0xfca017c2eb0a89) (w 0x6b428040718b86 0x3843e4408f8352 0x20e4400886f01be 0x134a059c4df0cca))) (q (q (w 0xfb406b8749092e 0x17142b082a105b6 0x19cc0bc82bb0606 0x1eec33a86770cde) (w 0x19b400a866b05de 0x137c33282ef0166 0x166c2c785250b06 0x6400a866b0cfa)) (q (w 0x3f6159820c8167 0x83407fc35f0551 0x19cc16182b50f92 0x19bc05983f28293) (w 0x52e13b885a8167 0x134a059c0b30cf5 0x12b433983e50eca 0x5e42e2836282af))))) (q (q (q (q (w 0x19b43ef82ef0ce6 0x163c292858302ae 0x5433584ad0b36 0xd8424d415787e6) (w 0x19ec0ab80b282f3 0x2022059c66f0032 0xbbc3dd41578602 0x91e00c80150cd6)) (q (w 0xa8447988e707d9 0x83443783d9053e 0x19ac1b1c36105de 0x237a1c0c019002a) (w 0xc8419783190556 0x1d0c27384a910a2 0x163c2c985830e6a 0x19ac1f982ef0856))) (q (q (w 0x19d433b848b002a 0x19f412383810cda 0x91e05980190cde 0xad439d82db0631) (w 0xffc17787390ac2 0x91c00a866b07a3 0x21ac0b643e58032 0xfec12482ef0556)) (q (w 0x1cd43a184a30936 0x19c42c785930e52 0x19d433b848b0c82 0xd8427283f302db) (w 0x176a124c0150cd6 0xc84198831d00ba 0xd9c1c182ab0782 0x163c0b68583069e)))) (q (q (q (w 0x19d424580150cd6 0x19b427283f30cee 0x2cc12383e50492 0x106a059c0190cde) (w 0x21541ec80f5069e 0x9ec3318623014a 0xd8c177866d04ee 0x14942c184df0cca)) (q (w 0x54335859b0b1e 0xc6a0b6c0190cfa 0x1743e4824785e6 0xd8e257849a8493) (w 0x92207ec0fd071d 0x17419d831d056e 0xc6c19a85608493 0x176177805d0492))) (q (q (w 0x9261b380df07b1 0xbbc124805d0809 0x5b433b84df0cca 0x19ac33780190cfa) (w 0xb6c410405d802a 0x19cc1e8881305ae 0x12b426980150cd6 0x2cc1cc801900ba)) (q (w 0x20e407e416d8cf6 0x19cc3fa871c866b 0x130c3ea805d0677 0x19ac059839902da) (w 0x17600c866f002a 0xbac106838b0631 0x19cc1db83bf0666 0x832059c0150cd6)))))) (q (q (q (q (q (w 0xad4154816d86de 0x19cc1ff873b005e 0x54335842f0783 0x1f9a1e8c05d0032) (w 0xdd40e183e58666 0x19cc05983d105de 0x54335805d0032 0xccc10585648167)) (q (w 0x19cc12282a9089a 0x91607e836506b2 0x19f21e8c3391019 0x543358019066a) (w 0x10bc0ff43358166 0x101614f889c87e3 0x101404a84390ac1 0xce42b0409587e2))) (q (q (w 0x5433580950666 0x105e1ae849a812b 0x6405983350129 0x230a04ac67b00ba) (w 0x13cc0d2824d051a 0xedc1998467090e 0x2272059c3990ce6 0x2022146c29f118a)) (q (w 0x1cc42cd43358722 0x19cc14683348837 0x171425680b30732 0x2ce00a866b0ce6) (w 0x10b600a833b0cd5 0x115615483710419 0xa362568673051a 0x19cc22ac33308a9)))) (q (q (q (w 0x12b4269843908af 0x10e4216828c88b3 0x2cc22c84ad09a6 0x13ca146c0150cd6) (w 0x1d842348487031a 0x19b41d285f30456 0x209422c828d0676 0x25425680b309ae)) (q (w 0x17400c866f0cf6 0x109a04ac0150cd6 0x832059c7c90046 0xa3633982a906b2) (w 0xcee261836f11f5 0xcec1e684310781 0x54335805d0032 0xcee04a84c30702))) (q (q (w 0x70c00a82ef0cd5 0xe0400a866b0676 0xce40b683cc8677 0x17400c83810676) (w 0x25426180150cd6 0x914175828c82db 0xc7444d8318848b 0x91419c82b30416)) (q (w 0x5433580fd06ca 0xd7c059831c81fb 0xbc08e82a90292 0x2ce106867307fe) (w 0x2cc0a4c2ef0595 0x82e00a866b08ae 0x229a106c1f303bd 0x199c311887104fe))))) (q (q (q (q (w 0x190c3af80f4848b 0x52c144428d8ef6 0x1dac05281a50cc6 0xaac16b82b7070e) (w 0xa8400a866b0ce6 0xa3433382451042 0xce433e86730cb6 0x149439780150cd6)) (q (w 0xfcc2c785830b36 0x130c3ea866d0986 0x19bc0b680fd0416 0x3f604a805d0032) (w 0x19cc22d80b30885 0x115426180150cd6 0x2ce00a866b0ce6 0xce400a88210cd5))) (q (q (w 0x52e00a866b0166 0xce40a582d70ee5 0x3f400a866b0166 0x6600c805d012a) (w 0xc7a02ec3a307ed 0xad42b540958586 0x3f618282a88167 0x147c1a785230711)) (q (w 0x19b4052885d07b2 0xacc02786230092 0x198c03587c90556 0x92443683190636) (w 0x137c33282ef04ee 0x5433584f9066e 0x19e42bf867d0ce6 0xe3a00ac019116a)))) (q (q (q (w 0x52035c3610566 0x135a00ac01907be 0x172c15440198976 0x5b611684da8297) (w 0x1d52105c1230829 0x21c092424587fe 0x5dc2264027804e 0xbf41b681e68493)) (q (w 0x3a4073815d0306 0x60e110869482bb 0x19fa0f3c3ff08a1 0xbbc18d428d89be) (w 0xecc11088f88567 0x32c06684068443 0x34005855a856f 0x1092165c0070d1a))) (q (q (w 0xdbc24d43198336 0x3bc3d2433b86ee 0xdbe1ff833a81df 0x107a1bbc065063d) (w 0x1a3416543818916 0xf0621585968597 0xf3646c83ff10cd 0x16bc20fc2dd0551)) (q (w 0x1ef2216c3ff06de 0x127222ac55b0ece 0x156a22bc1d50962 0x11d222cc0830092) (w 0x15dc192830f05f6 0xbee39485b30b56 0x9e1c780270729 0x4a2192c8291011))))))) (q (q (q (q (q (q (w 0xdc43f24471810a 0x77a246c2d307b2 0x123e250849b03ea 0xe4c164c2d50591) (w 0xd842504497872e 0x126c0fa84a08933 0x77c25044a986c2 0x56225fc3610952)) (q (w 0x566210842702ca 0x7be22881ef0891 0x139e1c988270649 0xc6a275c3eb0c2d) (w 0xaa2246c31f091a 0x1f3c38144f98572 0xd36181834c89fb 0xe5c1c980250591))) (q (q (w 0xbb4183844e8593 0x8c01284268a1f 0xe4c15c83248a23 0xae41ca4325872e) (w 0x14ae21784228a53 0x120a054c7d10151 0x118c2cf452f8872 0x7c420582430896)) (q (w 0x135c41284d30eda 0x90c1e984508a6b 0x1516256849b093a 0x1db409f841f09a9) (w 0x14d42a2841f83be 0x12b424e849b011a 0x113c12081de8a6b 0x1184279830103e6)))) (q (q (q (w 0x118c13284f283e7 0x1db40f8840b0b3e 0x90626b882509a6 0x7cc120833b0a69) (w 0x12b424e849b011a 0x59c244846c83e7 0xb7426a8233026a 0x10341e382a905fe)) (q (w 0x115c137844b08a2 0x2340f9841f0486 0x90619d849d0936 0x90e35484df0e29) (w 0x22c2132c4df0dc5 0x137c362426f865a 0x5641c582c685ff 0xcee0018177023a))) (q (q (w 0x906120830711d1 0x11ea1c5c2ad0625 0x2941c2441f865a 0x1a8426f86f888f7) (w 0x151622f844a8a6b 0x126a2a3c0a51061 0x1db40b8845107a6 0x209426b81f10b3e)) (q (w 0x23412084d30816 0xc42120c49d0936 0x12c15d45618652 0x15a61fe85388acb) (w 0x1bfc0058007001d 0x2c003864a801f 0x15722b5c00d0d4a 0x3431a80070016))))) (q (q (q (q (w 0xde425e457f8c6a 0x2c006864e897b 0xfd22c6c6bb000e 0x1c426445918656) (w 0x165646082c680e3 0x1ad22cbc3ff084d 0x108a2cec6bd055a 0x118c22545a987fe)) (q (w 0xcc436e45af82de 0xd0424443318656 0xe4c268849e8b6b 0x16f63d8831089a3) (w 0x125a2e1c45b0909 0xf741da449786ca 0x174e25684f28b9b 0xd222ebc17508a1))) (q (q (w 0xd2618282db08fa 0x151223ec18b0afd 0xb4c3e645db82de 0x10f621e84230842) (w 0x18ea2f9c42f0909 0x10e43cf460d89c2 0x190622d84f28c43 0x902321c3470551)) (q (w 0x189a328c3ff1112 0xb5439d465b89be 0x240f7466585ba 0x19be0a7814d03be) (w 0x128425888610afe 0x1572338c3ff0936 0x15722b2c08d0aca 0x15fc0a783670676)))) (q (q (q (w 0x19c42b2849d0962 0x119418283ff0a1e 0xaa417588d908c2 0x12720a7c63506de) (w 0x108a19dc49b0aca 0x118419d84cd029e 0xaa401782eb11b2 0xb0c1ff863506de)) (q (w 0x221c2bf414f856a 0x13361ff84b10677 0x23641ff83050239 0x222c2bf456585e6) (w 0x15941e681f303a6 0x224c046855d05e6 0xffc0a784cd093a 0xbac07f414f8586))) (q (q (w 0x62c0b988d90aba 0xad41618635029e 0xaa41af855c81ff 0x3fc228850f05e6) (w 0xad416183ff0c6a 0x15fc21b842281ff 0xbac46c84650ce2 0x12bc25882a90a1e)) (q (w 0xffc31a80ff0936 0x157207fc2b50586 0x11844518367023a 0xa9417588d9060a) (w 0x108a08ec3ff0c6a 0x21842bf84330cde 0x236422883cd0316 0x207c154414f87fe)))))) (q (q (q (q (q (w 0xad407f811d06bf 0x3fe1ff86350586 0x230408ec325058d 0x18d42bf817b029a) (w 0xb0e02580ff07fe 0x5bc1fc82d70239 0x22404282c3026a 0x1404681d703b6)) (q (w 0x76e07f83ff0c6a 0x12dc25987c103bd 0xbb4154835d0936 0x18d40ed855d057a) (w 0xd7a0edc04b07fe 0xaf41ff863505da 0x76e02581db0ece 0xb0e16283650ab9))) (q (q (w 0x166415e83670ab9 0x12c0ed84a106e6 0x15720edc3ff0c6a 0x228a192c36705ea) (w 0xc941afc49b09da 0x112c31a82a1057a 0x472232c3ff03b6 0x4760028089010a)) (q (w 0x223c09a85450889 0x4742ae82c502a2 0xd7424d84b70966 0xdcc22580ff05ea) (w 0x76c28784650552 0x53a08ec3ff0c6a 0xd6446d849b096e 0x53e1ff82a506e6)))) (q (q (q (w 0xb0c0a785a71145 0x23641ff8635058a 0x12cc0a8414f823a 0xa941ae849b096e) (w 0xe741d3853283b7 0x160c47683830ada 0xcb423a85b30f62 0x5a41a780730bb2)) (q (w 0x118431c84451146 0xbdc475830b060a 0x144400f81db0552 0x18bc44782c70852) (w 0xaac319862b0c6a 0x114c31e80ff0c5a 0x47422888d90316 0x11c0a7416987fe))) (q (q (w 0x47422881691002 0x137c31f414f87fe 0x76e0bb862282d3 0xa961ff811d08a2) (w 0xa942ae836706bd 0x23640a782a1057a 0x4761ff8635023a 0x2364228818b0675)) (q (w 0xffc16a82bd064a 0x11f20a7c11d0962 0x223c28788d9086e 0xb0c0a782a90b32) (w 0x12bc07f83ff0c6a 0x19c207fc11d0962 0x15fc21b84230056 0x4741ff88d90316))))) (q (q (q (q (w 0x18d4154850f05da 0xffc08e84b1095e 0xaf43b3865a8057 0xffc07f84a10056) (w 0x115c32d402b8c7e 0xdbc2cc40ff87fe 0x81c13e84d703de 0x126c24e808d03be)) (q (w 0x764120414f87fe 0x157415e80ff029e 0xac24d849d011a 0x4741ff86350c7e) (w 0x118c3b787ae8057 0x12740e9888b0afe 0x3fe1ff84ad03e6 0x3fc01581731075))) (q (q (w 0x222c2bf83ff023a 0x53e1ff811d03a6 0xb5421a82790f71 0x77c430850f0552) (w 0xffc31a84af0962 0x3fc01580090006 0x53c120814f023a 0x11420a7c11d07fe)) (q (w 0x3fc0158003064a 0xffc0a784a1023a 0x47407f802b03b6 0x117421882a88057) (w 0x111414f83cc81ff 0xdcc25884b501fe 0x5642bf81d3093a 0x12c0bb817311b2)))) (q (q (q (w 0x109c0b286350006 0x476015873b07fe 0x7542ae815502f5 0x53e24d849d011a) (w 0x12d431f84df0ec5 0xffc213813b029e 0x188a08ec11d0056 0x59408e857f02de)) (q (w 0xac39d83ff084e 0x188c0aa8324823b 0x118c2bf84b50936 0xac39d842702ca) (w 0xffc08e844b08a2 0x54c13c81de829f 0x130424e86230276 0x109c0b284450542))) (q (q (w 0x11b409d802b0e76 0x474225814f0a1e 0x12bc20b414f87fe 0xac39d84350552) (w 0x18d41ff811d0a1e 0x207c07f414f829e 0xac39d8635029e 0x53e1ff811d0896)) (q (w 0x3fc2bf81d706e5 0x109c0b286350a8a 0x474225802b0e76 0x9120a9c14f07fe) (w 0xaa20b9c2a1095e 0x118c0b988a3086a 0x2340eb849b0afe 0x1cec21381650c6a)))))))) (q (q (q (q (q (q (q (w 0x474287844b0056 0x2360a9814f07fe 0x53e2bf84630981 0x53c09d84b508d9) (w 0x12741b982a9086a 0x112c2878153011a 0x1cec2138165023a 0xae31a83ff0056)) (q (w 0x17da046c1690c4d 0x21ca08ec6ad0752 0x1b0a0a7c38f05ae 0xac31d41538746) (w 0xe3c16b84da8057 0x5ce29280f482d3 0xa9c20583cf09a5 0x1320e9c2a3081e))) (q (q (w 0x6f4165403f807e 0x94c3c141b7836e 0x756006859e837b 0x3fa0ebc3390a5d) (w 0xefc0b440ff881a 0x7663e588a282d3 0x12720edc6a50ad5 0x22f2120c3730982)) (q (w 0x1407142458042 0x6d42da42a58006 0x1cec1ff888c854f 0xb0e177848c857b) (w 0xc2e371832b0bdd 0xc96205840d0909 0xcee37182ad0e1d 0x112c224804b02f5)))) (q (q (q (w 0x179c19686d886bf 0x112c287846c873b 0x1c2c2158716874f 0x10de2ca8426882f) (w 0x4aa22bc4bd055d 0x1024003800b001a 0x119621584c688c3 0x21a204ac0690129)) (q (w 0x314203447586c2 0xb54404447d818e 0xf62259c393072e 0xab403c44b585c6) (w 0x88c112846080f3 0x11c0258800897b 0x3400381268983 0x2c0038652899b))) (q (q (w 0x1222299c6db001a 0x10ec2a2c4db0b8a 0x15122aec139037e 0x13f431084c309fa) (w 0x11fc26a45458986 0x1fc223fc54509e6 0x340058007024e 0x11fc20784bb08c2)) (q (w 0x11fe2a281b90aba 0x98c2a2c4e103b5 0x11840ea87ad001e 0x9a426184fd001a) (w 0x1352133c47f04ce 0x10ec2e1447f895a 0x13ca0dfc267037e 0x9cc3b0426384c6))))) (q (q (q (q (w 0x99e0df822d0452 0x6fc24284cf055d 0x116c13382690372 0x19fc2708692837f) (w 0x29404b85fe84cf 0x189c04c869e855f 0x26434344858bee 0x3a267c2af0bea)) (q (w 0xd84273400f801a 0xb5c16e871c89cf 0xb4c16c871c8abb 0x4a4178814e8acb) (w 0x1c7424f841d010a 0x55c1bc881f08ea 0x139c400855d0552 0x80a20ec3611052))) (q (q (w 0x3243f1456b814a 0x15fe10b82868adb 0x134a2cac4e10de9 0x77a2ccc40f0816) (w 0x8c4299459f8012 0x137c34f45a78456 0x11de28284768bb3 0x7ba0aac1551121)) (q (w 0x1384375450585de 0x16602c82468bcf 0x1132123c04701c5 0x1132311c45d05d6) (w 0x107a319c45d05da 0x50c102441f835e 0x12c411484d68c6b 0x194e05084f48c77)))) (q (q (q (w 0x196e2ec83eb0ddd 0x3c2337c4a30fb9 0x205a338c51b047a 0x8e6078851f0472) (w 0x94c10b885f0ad9 0x146c2a8857e8adb 0xbf43ec457f8fc6 0x274050803706da)) (q (w 0x3a407383f507e6 0x14643be874b01e6 0x15442a985590a36 0xf2c26b40378192) (w 0xdc143820f0f3a 0x1b24372879f059a 0x1a1c32a86e90dce 0xf7c35a82530c5e))) (q (q (w 0x1b2401b86e481cf 0xb441ef86550dce 0xa1c2aa8735098e 0x12b4376879d0f26) (w 0x1bbc34380e70946 0x185c129862f0bb2 0xde35a869f0cb6 0x185c01b856d0bfd)) (q (w 0x1ad4343869f0cb6 0x179c34f40378c5e 0x73c01b86ea81cf 0x15a201bc6870d3e) (w 0x1d2c08f809d0142 0x8fc074817f0072 0x154c28d854d0a32 0x135a01cc0c90aa2)))))) (q (q (q (q (q (w 0x179c37484ad0396 0x1ad4143820f0f3a 0x3a621c85b48143 0xfac30b80390141) (w 0x18bc34386550d92 0xe412984ea8073 0x94c3ca40398d6a 0x133c10b83eb0c2e)) (q (w 0x1a7c01b80390bfe 0x1ad42ec86ef0d0e 0x134a01bc2810c5e 0xd3418d403989da) (w 0x9cc01b40a18e4e 0x5fe1948810806f 0x194a054c0a9090d 0xdc33641cb813a))) (q (q (w 0x73e1ff81f2806f 0x18ba168c45b090d 0xdd405442fd899e 0xd360e584aa8153) (w 0x11443f680470919 0x61c0c7844c86db 0x12242358562898f 0xd0c321446b890e)) (q (w 0x13ca275c46b0687 0xda2a9c1f903ee 0x135a2b1c66d04fa 0xd1c3fb456985ba) (w 0x10c41a384888adb 0x179e10c82868bb3 0x7422ffc2190c1d 0x2174340453d8a7a)))) (q (q (q (w 0x20604080c08c2f 0x3060008517019d 0x33e14982970711 0x145e090807b0a79) (w 0x21f229ec1ab0515 0x17a2317c0a50f36 0xcc619885e50652 0x13541ba82dd079d)) (q (w 0x70424443cf89ae 0x181c0c185f48383 0x181c3ff85f88307 0x133c04d85f08bd3) (w 0x2c26645f186f6 0x181e3e586fe899b 0x1772007c6ff001d 0x2112321c5ed0432))) (q (q (w 0x1a5a2dcc8750b72 0x86447c465389be 0x1fc0f246558746 0x196e21784da83cb) (w 0x1b7a339c1f503a9 0xa542ea467589c2 0x160c03c46778526 0xe8c26540798f62)) (q (w 0x1dfc43a467b8432 0x17fe2ff861c8cfb 0x1a1e34282190dc1 0x1a62372c4b109a9) (w 0x137c34c46e789c2 0x1bb60c384cc8dd3 0x1ab2377c0c901e5 0x119635386a908ca))))) (q (q (q (q (w 0x1982132c2650d39 0x1c620edc1db09be 0x1aaa330c4e109be 0x1c0e33086af09ba) (w 0x1c7e35484e10e21 0x189a398c2ad0e11 0xecc356460d8c1a 0x1d0611180188e7f)) (q (w 0x1d2a39fc73f0bed 0x138430247498132 0x7543d647558bee 0xd7e22d835e8eaf) (w 0x16f23aec4df0e35 0xe522dec58f0656 0x151400742bf857e 0x17dc26f8608872b))) (q (q (w 0x17dc1d2869e8a8b 0x1076205841c8ebf 0x115a2f8c1fd0be1 0xa8407444578276) (w 0x1d86192876a81d3 0x11aa090c1210399 0x4f427541cd827a 0x2a619280a888d7)) (q (w 0xc420ddc1bb08d5 0x62c266446b8656 0x13ae27086a08317 0x1d8e35382ad0d39) (w 0x177a3b2c4e10c4d 0x1da62f5876789c2 0x1b223b5c32d0715 0xe8c350477b819e)))) (q (q (q (w 0x9f400a469f8d3e 0x11340cc831a8eff 0xf741da88728333 0x165435043b586c2) (w 0x19d633a869c8b2b 0x1ab23c0c4e10d59 0x20c093469f8d3e 0xe9e09383a68f07)) (q (w 0x220a3c8c379093d 0x1b023c9c3d9069e 0x1d14079479b89c2 0x5de0bb883a8e8b) (w 0x18723cec4e10d39 0x12c08b47a387d6 0xc601880728097 0x115a08bc21f0a79))) (q (q (w 0x6261af87f10312 0x4cc09487f10481 0x1812094c12b024e 0x1aca018c5eb0062) (w 0x137c3b141338b3a 0x22c250421f8676 0xcfc02c408b8112 0x2c605884e680b3)) (q (w 0xcee205840d0905 0xe9a17ec5f105f9 0xaca098c12b0262 0x13e438e40fb81f6) (w 0xe9e169838e867f 0x1a0222bc1af0bbd 0x85c1a944f98bd2 0x17dc2ef81af012e))))))) (q (q (q (q (q (q (w 0x44c08781110d32 0x44e08184568223 0x224a1a9c5bd07e9 0xc0c2df44578962) (w 0xc0618084c70a7b 0x8221b5c43b06d5 0x16644094209810a 0x16f618184828b3b)) (q (w 0xe4c24780850941 0x141e28380f08b7f 0x23422ecc1b50bb1 0x87425545f188b6) (w 0x1d8e2568650843b 0x166c2c786710b9d 0x1eb60c1828a8b9f 0x21ca3c8c3710f21))) (q (q (w 0x1a221b8c37106ea 0x16723d9c69110ea 0x6bc39947b986f2 0x11843ab473380a6) (w 0x13c0a181a28eaf 0xa2c07a8203034a 0x1eee39785250a96 0x18920b6c43b02d9)) (q (w 0xe0a17ec4cf05fa 0x81c3b641fb83f6 0x6e60dc81cc899f 0x73622f84c7090d) (w 0xe223b6c1090bdd 0x151c31647978f2e 0x3d23dec6d70d0a 0xba43c547c180a6)))) (q (q (q (w 0xeb41d8856685d3 0x7e60fc8232875b 0x224a1d8c7b70ac1 0x63c41a44b98972) (w 0x1dc07847b78f7e 0x142a03bc0930172 0xb54410450b8652 0x1e7c36242d985b2)) (q (w 0xd4e19583528f8f 0x18ba07bc79701ed 0x8ac26647c98192 0x10e401c44cd8462) (w 0xe62cc879f03ae 0x19aa0c1c18309f1 0x14cc23485f30362 0x11a644984bb094e))) (q (q (w 0x1c23380b30cad 0x1efc230800d0016 0x12ec23483e50f6e 0x224c25c84a7081e) (w 0x1a842d88618800f 0xce43cf400b8d6e 0x2ce31084d2801b 0x5c43f843398db6)) (q (w 0x100436f84e10d3a 0x1d042998339095a 0x5c6003803906d6 0x138434e81750cd5) (w 0xce60f987f10dbe 0xce420084ad0165 0x1c01c81710db6 0x1dbc1e9844e800f))))) (q (q (q (q (w 0x88c0b5853308c6 0x1ed4256849b03e6 0x9e433540398e9e 0xe436f84e10d3a) (w 0x18b40e385b68167 0xa0424f86d70d0a 0xf4c2a1855d04fa 0x118414281930aa2)) (q (w 0x12b42e98553049a 0x11da0b8c16b041e 0x83c359817108a6 0xe943c941718852) (w 0xf5415786d70db2 0x127c316855d07be 0x7c434282810bfa 0x111c23084bd0b4e))) (q (q (w 0x5ac20084ad08c6 0x127c0e387bc850b 0x1574027805f04fa 0x6440c9807307a6) (w 0xa142e9855308c2 0x5c40d281af0bca 0x167416f82db0cd6 0x1ed4256820f02d6)) (q (w 0x1acc05984010e9e 0xe2003c0070dba 0x9e434e403987fe 0x19ac01c86df09c2) (w 0xb4c2104007800e 0x1a1c3594039911e 0x5ae13c80148167 0x132c145847307ed)))) (q (q (q (w 0x146c39a85510b1e 0x8a437241718a3e 0x134c0fc84da8327 0x8a6393879e83f3) (w 0x19b2142c1750fe1 0x189201bc03704f2 0x220435e42af81ea 0xe6c1d085668673)) (q (w 0x1a543f7868e86d7 0x1086270867e8743 0xe0c14d83510a91 0x163c3d8858300f2) (w 0x1f6a03cc2ad07ee 0x57c009818103d6 0x2ec14580770172 0xd14403401381ea))) (q (q (w 0x69c0d5821c80ef 0x55a05cc289050e 0x2ee18d831d05aa 0xa1a009c013050d) (w 0x86434c415f8e5a 0xda41aa41818d5a 0x1bd20d3c3870712 0xf7c38141ab87be)) (q (w 0x8762f8879e83d7 0x6f216ac8750de9 0xad430d88210642 0x7ac3cf83eb0dea) (w 0x520dec6ab0dfe 0xfac38c42b58502 0x95635587c504aa 0x1e7a18ec24f025d)))))) (q (w 0x10c418c43458dfe 0xc6622d88cf0be2 0x186a1a2c5f10689 0x9cc33c435187d6) (w 0x19e418c879e87ef 0xc6635586610dfe 0xd1635583450cc1 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,9335174016365330169934),(5,96722330575308749361905720),(6,1139543212178415823),(7,1089970077414260850),(9,29233222134314316329596799643072931737703702249482),(10,174),(12,1139547609419415733),(19,972895730300936330),(21,127004197142558),(23,132506319446221),(24,4908858160339018662918310913572880),(27,14362787926),(28,8560329705974331482318),(31,918845935957803149),(36,114363102093451),(37,114363102224523),(44,132505043869835),(46,1585333595798167632),(53,1094493471136932041),(56,544999333096521784),(59,132506453811409),(60,18943588268311194510422012578941386775),(64,65288783467237556555505800),(69,133605830647955),(70,138550948642846),(71,123616834470152191827386402),(74,1040445326933483655),(80,8855446075510126411918),(84,132505715474608),(86,4464634540573453680696),(88,8966144558747664728211),(89,9150512907648506642489),(92,960738189015586725194300145681),(93,1026940026012426382),(96,163425615864559321056148537350),(103,188022327369750),(115,133055269781590),(116,9187564041576979701936),(119,240186967199489090452912824335),(123,26297162157915291007500302),(125,13960339615),(126,1067478470241165512),(127,1085497817962438868),(133,15302459549),(134,136904768684089),(136,557129238521819793298523873311),(137,56220917383822964527939633),(139,1441218405574451217),(142,9150422813659485626426),(143,163830185680906),(144,2028404386284037923462673126735878),(145,23757471843),(146,91819019944070),(147,94018043199622),(148,9150679567770338803846),(149,124804368777350),(151,14905419600110310195234),(152,1135039057291722886),(153,8486466157489234174016),(160,16645005501),(164,1035945575999725768),(165,8892375604000108183752),(167,8597218685024632193230),(168,623993417178057513059625566343),(169,9150449805020680085568),(170,1040455772629491847),(171,125358889853128),(172,8523413684433464967302),(173,1035927981128999046),(174,3166841945927421368051857362902655245186474010),(175,2398346976348290105366),(176,1139543211306008777),(180,1121514518809747640),(181,187),(182,1121528812863496361),(184,86744892178375571109584952),(185,238046347968526),(187,15168037003),(188,134156727894231),(189,837765199746654346),(191,36574175471427284128694297),(192,9150449853946866901047),(193,1116998272919207993),(194,12618036865563303231567),(196,76473708765689471380701358),(197,1067478468093370536),(201,1121529913448865973),(202,1121529913381937353),(204,8707800065326412341423),(211,103375628089502813068115986),(213,139104462192736),(219,7121262966551994310710),(220,9187564032779745763501),(221,1121528812594897041),(222,626470808413817213602937446448),(223,139104932995265),(224,1085495067505139857),(225,8486479672687237652682),(229,117570471175457090184601610),(230,132505111445677),(231,1139547611231740086),(232,11289920815357093109778),(233,1121522216330772632),(234,1026919683100868776),(235,1121528814205788361),(236,9298276039463033012434),(237,1135009372759752872),(239,837769598330101906),(242,4316911943906366947368),(243,133606166577322),(244,436893146400636950),(245,16242188474),(247,1017924578943811722),(249,1139547611231699126),(252,75264192533143952200892568),(253,31435871780660690543067206),(255,9187573050975660474542),(260,102266997989527),(261,13209463093723271061574),(262,851282596369686674),(270,139104396017840),(271,9298194954326089850951),(272,544988885588344857),(276,1139536063943491726),(284,18438295717155610424459286),(288,9298276039463032750258),(289,138554572750960),(290,118211594018951),(291,6862958997828122402962),(292,129755929501835),(293,1040445877025063113),(298,1089973372055986237),(299,7084252354570109820987),(305,1139544861982597307),(306,138552291049550),(307,133053390700598),(311,4169319983513908494353),(322,1139543212044017839),(326,102266796220470),(334,14794739153262386675778),(338,837756402579759239),(339,72846340947976033335107729),(343,10552357352159087607822),(344,118211795427475),(345,13960339598),(346,159),(347,123615100291544634567647238),(349,138554573078730),(350,8966162581944348033224),(351,1040450275608486038),(353,125358218363022),(356,8486470663288824971407),(357,819754099772031030),(360,139104395854000),(362,12987597822154301644879),(364,14564319433),(371,181424519471114),(372,1040449725382910157),(381,13245271208861257801798),(382,963870386419859479),(383,138551350526011),(384,16174915757),(389,9298086833846011830353),(396,1090003616478478450),(398,1000285777286429109445917474850),(402,16175112368),(408,1080977169931051089),(410,1139543212178481356),(411,1026944424327389391),(412,886434588447054839993682411584),(413,16175112400),(415,73450766964290252902662348),(416,1085492869623087313),(417,1085492868750647441),(418,1090003613458497650),(420,1067481219825541326),(422,16616688722534411402086030355577626634),(424,139104462192668),(425,436892599530430478),(426,1522279351851835410),(429,3579060207452397428761),(431,9335137993064527020204),(433,1121529913046376658),(437,123314123386405015691821122),(438,1026944973747601547),(439,133606166700245),(440,1035946126091075784),(441,133605831123122),(443,932356186829086859),(448,124807925784691),(453,12322888959833724805134),(456,139104395927753),(458,1089973376486047912),(462,8265069165717538734161),(464,931005871429744064899861381174),(467,972895731106586825),(470,123314123386405014953541657),(472,10588940058398791647246),(474,73450730070807053285834952),(475,1121521666105204940),(477,6774572421017909044438524787998786),(480,37783396483986388673036368),(482,1121521666642092236),(483,1121521666105114777),(486,9298253519815964197066),(487,9187577550176100221080),(488,1085485721589465289),(498,1085492868750647503),(504,9187573055923462799534),(507,16241926258),(508,8560329705972183711912),(510,14942159955973048975366),(512,16242229475),(514,1035945575999725773),(515,15089733908562725388294),(523,9150675058121249792105),(525,194068164837424),(526,133606300901530),(527,13577312602188029632529),(528,102266796138550),(534,73450766964290802591318220),(539,8523413693231168536710),(542,1085494518957547689),(544,1080992019110232232),(545,74962293209726508034818248),(546,1117024664621220008),(554,73450582312183234219262006),(555,9187573055923462799541),(556,62871780391747587306209334),(560,124806650757288),(562,931005871798895159290219675704),(565,12322861933837510909966),(566,1135039063399170220),(568,98416425255046),(570,133605160050823),(573,12617969311018801094687),(574,123615100178952994481725446),(575,1139547611231748280),(578,7896044219949998620695),(582,1026934528051200142),(583,8966135548799832473746),(584,13577366650333038239821),(585,7626953570371634206016490371997718),(587,73450730012249808406995078),(588,133605831139506),(596,133605831139509),(597,14315123789751604543522),(601,1026938926634991766),(602,14094123083),(607,8966135551548611543186),(608,133605092581515),(611,13557440685),(614,9187505471138766872729),(615,102266997989522),(616,75264598357019869989716118),(625,224308694499386),(627,1094500068206264470),(629,123157785501792),(631,3579064711049407315982),(634,14351864145614343323654),(635,8486466158039661658246),(637,2312442300355490579888528234397714),(638,15369437304),(639,217711624732730),(640,15089887040847405711394),(641,3449143),(642,1017927327722881162),(643,2066283055127776673814),(644,4169432579004432842800),(645,4169401058206027399182),(647,15168282794),(648,127008760782983),(649,3449113),(650,3547417),(651,282270278373146871828672757766),(652,3416349),(653,3383583),(657,3449175),(658,3547423),(659,3187043),(660,1040450275608436886),(661,1121528813870399654),(662,14315123807345938333762),(663,1121528814205796553),(664,436893149622222862),(666,138553499009120),(667,3318099),(669,16980418748),(670,16174915760),(671,3350835),(672,14942313105852063088706),(673,3383607),(674,138550948593688),(675,3209985700644520189966),(677,3547447),(678,3383611),(679,80273610948675),(681,139104060121269),(685,819735405792378934),(686,133606300901577),(687,34458075653734221088358466),(688,12322934001327489499150),(689,14362820694),(690,133605092892873),(691,15052993570294320398402),(692,1121530463271854264),(693,11437373169657520111647),(694,1085497268072161425),(696,15237519564973598654534),(698,2951834876848101343246),(699,3514703),(701,3187027),(703,2398346975798534291481),(705,3383639),(706,950312853595414598),(708,3514711),(710,864790096045736000),(712,193520556695569),(714,133055940870240),(715,133606166544550),(716,16711983320),(718,9187577558973267247304),(719,837769598330101899),(722,2941281),(724,133606233923750),(727,139103388950701),(728,1441187618846343197),(730,8892375604000980631728),(731,11437373169657520209951),(732,508966138500882511),(734,132506990739661),(735,73450582442805770187129014),(737,139104396050608),(738,15302598865),(741,132506722107597),(742,125359426838743),(743,13023667059206975119382),(744,1544778107864006670),(745,1139547611231781052),(746,2914918868503522131982),(747,124258371461295),(748,1085494517279613073),(749,132506319184045),(755,1441218405574606903),(756,1116998270905163831),(767,9150404801458388541468),(771,15369650290),(774,133053390503966),(779,86445280471873255691771918),(785,132505044361386),(791,3209985700644520189978),(793,16174915754),(794,1396207697397170198),(797,1121529912375124149),(800,139104597450940),(801,9150404794861318774800),(803,9335137996365880893652),(805,837749804301860922),(807,864771402066083904),(808,1121530463943188665),(809,138550679396406),(810,4464548962834684805175),(813,1121528813870317752),(816,16913416251),(818,133606166700233),(823,1693488165703065656),(824,1860019085119840278),(825,1103507265045233832),(826,133054732910670),(827,355821206282387470),(829,113643491624268673533354039),(830,176479200354383),(847,9150593984536695742522),(883,105565599457344),(884,105565599539264),(886,1026919682966642856),(887,1288061931101593614),(897,16913416378),(910,133605160050886),(911,133057014612080),(912,12322934001327489499206),(913,196819561537571),(914,1441220604597854264),(915,113813011112078),(916,3383655),(917,2629919),(919,3547457),(920,8855473044873370263623),(921,34155069282441684479819793),(922,3449209),(923,1139547610493149365),(924,16980394189),(925,133606233923782),(926,1026940026482163865),(927,9150422813660022513722),(929,13872496542763753201752),(930,436897544447148046),(931,194065882857486),(932,10551929455767118389273),(933,1288061931101593622),(934,36574286196931022469922886),(935,1139547611231617208),(936,3481959),(937,3579064711049407315990),(938,133053390454808),(939,76473745663674068514472104),(940,1040450275608510671),(941,1026937277300465809),(942,138555109081147),(943,7896044216647773003834),(944,72846340956976084891861126),(945,1139547611231740089),(946,102265185525790),(947,102264246001680),(948,133053390389264),(949,100949475365900790123339790),(950,1135030811826814992),(952,105561438552128),(953,139104396050640),(954,1139547611231568050),(955,139104396001482),(956,1121530463808848073),(957,188030850195478),(958,3514721),(959,183),(960,136351925076083),(961,770200758566076550),(962,3481935),(963,86322065752122),(964,1134987379708313724),(965,1040449725382910154),(966,3579064702804949336093),(967,1139536612692541596),(968,16309199026),(969,7453178213453494149142),(970,2398346976349900914710),(971,1292580927314640918),(972,3247018808627060531226),(973,133053792387131),(974,113262180851790),(975,16980410568),(976,9150593984536427307062),(977,139104864895004),(978,3579064714900986707990),(979,9150593972441799458873),(980,16309330098),(981,7084265876919165763648),(982,11807033199947460124720),(983,133606502359210),(984,3383631),(985,12987588814959610028086),(986,1139547611231748312),(987,1121528813870252205),(988,9187559539076260077768),(989,1072108970797933207916078424086),(992,1288072926217814033),(993,1134992872366907451),(994,8929061886975671803965),(995,1026930679089168448),(996,26296313544650701335158813),(998,132505111175335),(1008,1135030265561317532),(1009,1288059732078313497),(1013,13893157006),(1014,15167774859),(1016,139104396001450),(1021,125359426773199),(1022,14094557338),(1024,133605092835482),(1025,3449191),(1026,1040449725315760270),(1027,15302664392),(1029,1026938926635032726),(1031,968389382498336903),(1034,14094393483),(1037,133605160050838),(1038,1288072926217846801),(1039,16309305557),(1040,13960339654),(1041,193520556761113),(1042,136905573990569),(1043,118211594494102),(1044,14094540954),(1045,1288077324264357913),(1046,127007620407462),(1047,134156727935186),(1049,1441220604597829661),(1050,1121528813870252208),(1051,1121529911972421813),(1054,3579064711052628934726),(1056,2066283061724846440470),(1063,1589832798117363792),(1065,4169450606599229603919),(1070,1288077325875011598),(1074,4612122915974116999197),(1076,118761685926023),(1078,114363102478471),(1081,8486475169637500305608),(1082,193521630584911),(1084,193521630584849),(1086,1288077325875011610),(1087,118761685827607),(1088,13208413754460270772294),(1095,8560329705974331457736),(1104,1612413468148555846),(1108,4464634540575601393744),(1111,436892599530545169),(1117,13208337187768711700559),(1120,127008761258150),(1123,1085494518957547718),(1124,1094507216106086601),(1127,132506990485703),(1128,132506990485680),(1129,1085495067505336465),(1130,76171477315283916290687186),(1132,133606502359242),(1134,8296332496021207130562548075782162),(1137,238054401105946),(1138,133606233923655),(1141,16175087821),(1143,1585329197751664719),(1147,21542740056),(1148,436897546729127992),(1151,1094492920508293259)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd140c3819706bd 0x198418c84010fe2 0xd3407841878d56 0x93c10a831980aa) (w 0xa2c188823b04a2 0x1cbc29287b10512 0xc4623c85bb0b66 0xc440d5c3290355)) (q (w 0xb8c17784530dbe 0x9f4228844b0d26 0x19640d28679032e 0xad430686fd0da2) (w 0x61c38883f70d82 0x19821a2c6ab0cc2 0x21fa0d5c6df0356 0xaac3758203077e))) (q (q (w 0xc3c15684130f3e 0x150c3d8870b082e 0xa2c21485510846 0xe521a6c6ff0a12) (w 0x1e7c00c84db087e 0x8643028717078e 0x6741a6820f042e 0xc44229844b02de)) (q (w 0x1bfc37e86d10cb2 0x198439c81870e22 0x1b0433c827d0d26 0x1aac15a860d07ee) (w 0xd3602a81ca8623 0x93c10a831901e5 0xa24145823b04a2 0x11e42dd872f0a4a)))) (q (q (q (w 0xc44171844908a6 0x19e413e86930356 0x183437e86d10cb2 0x1c441fb86c1056a) (w 0x85636f86ab030e 0x13403980330235 0x6841ef83eb0f3e 0x1ce41fb82b50dfe)) (q (w 0x19842d78177068a 0xac4447404d8d56 0x4940ad82a9088a 0x74019800f0032) (w 0x1cc01880bf017a 0x18142ba804f0346 0x1f1401f80c90afe 0x1b7c1a286ff0c36))) (q (q (w 0x114417185af02ee 0x9f434981ab009a 0xad430686610e72 0x19e40d785eb0d56) (w 0x1b040c38711042a 0x1aac33083eb07ee 0x1bac05281e8801f 0x186c169838f0192)) (q (w 0xfac3cf83d30dea 0xc8437f83df0b8a 0x198415a800f0c1a 0x105c427401d8d56) (w 0xd2441684d307ea 0x17143cf84ed0dea 0x11240ce845307be 0x7f4141801d08a2))))) (q (q (q (q (w 0x1c441fb82b50dfe 0xc843558661030e 0x9f433c400f801e 0xdb2007c00f0d26) (w 0x684114401d85de 0xbbc228801d03de 0x1aac33086ff001e 0xc637f8228801f)) (q (w 0x1842f581af0379 0x1b0435586610062 0x10040c3871107ee 0x3e33c82ef001e) (w 0xff411f8539023d 0x15402b809d0242 0x146c2a680f301e2 0xfdc12a86c08063))) (q (q (w 0xfe06483508067 0xfd406480310b1d 0xfac37a861b0652 0x1b4432c803307be) (w 0x9f434986610dfa 0x1b7c33c81ad0352 0x1b040c38711001e 0x1aac15a860d07ee)) (q (w 0x17ac08a82d48063 0x181428d877d103a 0xa242bf85510ab2 0x1a4c0188033007e) (w 0x3c36f867904fa 0xfdc36081870e22 0x1aac15a86610c1a 0xc61778726801f)))) (q (q (q (w 0x2172019c3b300e1 0x105201fc0a50f2e 0xc4c19383230abe 0xf62026c7850ea2) (w 0x1714054409d8fc2 0x2f60d881d48153 0x1bca05fc40706d5 0x112a08fc331073a)) (q (w 0x1bbc31f412182ea 0x1be2092c6af0c3e 0x1c3a0bac4df07d6 0xe1a0c3c6a709be) (w 0x6861d2819d8136 0xfca0d5c089024d 0x6d424441b18746 0x16dc24a847a837b))) (q (q (w 0x62e206818a83df 0x126a10ac8230015 0xa8c0744229895a 0x2a619280a881d3) (w 0xdc211fc33b0885 0xf0c23a42558542 0xe140f284c88563 0x5060a0849e83cb)) (q (w 0x145a169c3b101e9 0x16dc12c803b002e 0xa1c42e887d0ad6 0x5e39785250a96) (w 0xc6a16ac21b00e1 0x105207ec72701fa 0x5ea188c729043e 0x1d424743198b3e)))))) (q (q (q (q (q (w 0x6060c0867e864b 0x1a4435f82190e25 0x5fe10d817e864f 0x1f0c30882610d5d) (w 0x2f60d980bc8437 0x62e224818b08a1 0x6ce06d80d90c9d 0xe52130c7310db9)) (q (w 0x4e609f8139027a 0x1832198c3e70e05 0x160c00a81ef0502 0x85c2cd858f0a96) (w 0x1654354875511de 0xf1419a83c701ce 0x1c0c34c8331076e 0x3c27083990272))) (q (q (w 0x1c0a0f7c77f04ce 0x9cc00a421787d6 0xaa20f7c1ef0677 0x19d41ba82d90662) (w 0x1c7a0f7c13903de 0xb5c41086750b72 0x1904229859505b6 0x154c1ef84290f3e)) (q (w 0x4e400c84d303ee 0x6638184bb03de 0x7de09c879f0e05 0xe54198c5af0029) (w 0x7dc21a843f0802 0x520fbc0190e06 0x5be00c839502de 0x1da408a88750b29)))) (q (q (q (w 0x2943dd87330b36 0x9e212802701ce 0x1da439081150b29 0x2943dd87330af2) (w 0x9c15582b901ce 0x9cc30681f90d32 0x3c27080150502 0x1e7c0fb871f03de)) (q (w 0x19d417a82e30272 0x118c0b7844d05de 0x99c3818019072a 0x9c2008330804f) (w 0x83c3818019072a 0x9e3cd86988033 0x7bc26d877f0031 0xa0408d401983ee))) (q (q (w 0x1c0c1ef8217002a 0x136c00c822d0462 0xa2a00cc1ef03ee 0xfd42cd872f021a) (w 0x191c19081a50b2a 0xa8421c852f11a2 0x6fc22d80270f3e 0x1c0c09c81ef0032)) (q (w 0x6419a87b48033 0x9e21c82a3053e 0x14bc0b3845f03b5 0xf1403b80e909b6) (w 0x9c21c82a3053e 0x39e0ba86a080ef 0x1ec4145830f0d65 0xfd42cd858f0e5e))))) (q (q (q (q (w 0x436146869681d3 0x158c10f80e901cd 0x120c17183210aca 0x63c26387af03ae) (w 0x83c0b381db0dda 0x69421c82a30032 0x54140808c81cf 0x23940c340e980a6)) (q (w 0x1ec4074838b0626 0x1b8c074c3f50b1e 0x5be2f780190616 0xf9424480e709b5) (w 0x10e415182a105b2 0xe3c073876082eb 0xedc434819502d2 0xa8414f801906c2))) (q (q (w 0x76a073c4390546 0xa840dd83470382 0xcac07441698872 0x5bc26f85df0d3a) (w 0x39c2b180e98032 0x5a429a843902ea 0x122414784da81cf 0xa8c15082d907ca)) (q (w 0x6e4230416f8872 0xedc2b285bf02da 0x5bc074803706c2 0x14d40b480e704e2) (w 0xa8414f807707da 0x6401384390546 0x127c10f858480ef 0xb640f885350ac6)))) (q (q (q (w 0x19441cc83c9077e 0x1dc25884d309aa 0x9e00c8439004e 0x17141ba85cb07d9) (w 0x12c426988070216 0x55c2634077827e 0x2a40b381db027a 0x1de00c807709aa)) (q (w 0x103c1ba85c50295 0xc1c2de407780ee 0x201c08584af07da 0x6403b859909a6) (w 0xaa418081da80ef 0x102c00c84af0962 0x17e2073c0770876 0x15442c7828b1046))) (q (q (w 0x16426085630622 0x65c0bd84cd038a 0x18cc0d2828f07f6 0x10a429e830111d6) (w 0x14d421781870876 0x6403b840b100e 0x5202cc20f004e 0xfd41908487017a)) (q (w 0xdc3fe83110b1e 0x7541c9808908be 0x8240f88207099e 0xd741b1849f07f6) (w 0x10a426b80590552 0x14d421781870876 0x39c03b840b100e 0x7ea02cc0270032))))))) (q (q (q (q (q (q (w 0xd3c2b18187043e 0x12c26080471052 0x18cc1fd819702f6 0x171415484c711d6) (w 0xe641ba80a902ae 0x10a4205842f00b2 0x166013801900ee 0x1de3cf840902f1)) (q (w 0x6fc1f5878f0f3d 0x9b2013c02700b2 0x74c29d84fd045e 0x1e7c03b813f027a) (w 0x12b426183df07d6 0x7c423040598032 0xbf203bc2290eea 0x16ac2c48389056a))) (q (q (w 0x1bc205ec2ad082a 0xfec05e87090b72 0x88c115800703e6 0x20841a787570c76) (w 0xb6c16b80770ac6 0x2094214855d086a 0x6425687b50e9e 0x26c3c940bd8546)) (q (w 0x39e36c86850bfa 0x1cbc2c783f30015 0x180a074c58b0b06 0x6141c2868f0136) (w 0x39e1ea80e701d2 0x1cdc03b834f07a6 0xf7c00c81370326 0x2242674077841e)))) (q (q (q (w 0x39a074c77507b2 0x7cc22380e9069e 0x1dc3ab8225045a 0xb642b183cf041e) (w 0x19941e583bf05ba 0x9c23180bd0732 0x1641518019095a 0x12ca03bc3df08a6)) (q (w 0x1dc2e940bd86c2 0x9b203bc3eb0032 0x643ab822d01d6 0x18c2073c4f10aa6) (w 0x1a8430c874904fe 0x156428d877d07e6 0x158c1e483990aa2 0x1e41c340e9877e))) (q (q (w 0x1af435981330652 0x163c3b182d90b06 0x85435f86b10c9a 0x122c07482870016) (w 0xf241cc820f0032 0x1802005c3bf0ac6 0x8cc00585f911f2 0x39c09a826b04d2)) (q (w 0x9c1cc83cb0792 0x83c12680590546 0x2e03b84f10aa6 0x1d5c134877f0465) (w 0x13c42a984ad104a 0x2c02c80770546 0x169420a40e78032 0xfec003813310ea))))) (q (q (q (q (w 0x1dc435e81f31042 0x1ed421484e50d7e 0x13c02640e98032 0x1bec367870904c2) (w 0x1c08f832900e6 0xfcc1fa839b1042 0x13445d86f0809b 0x155c2ac87290efa)) (q (w 0x122c07482870aa2 0x158c1ef87b50852 0x1c00c81f307f6 0x157407382271042) (w 0x10d4107824d004e 0x1ed416f82d705b6 0x1d5c1348191031a 0x154c256800b104a))) (q (q (w 0x6402c82a309e2 0xb743a7400780ee 0x6402c800708fe 0x1a443908684800f) (w 0x3441ec827f05c6 0xe0c04c834f011a 0x1ec42c181a1070e 0xe941f688230b1e)) (q (w 0xa8414f802707de 0xb5c16d8821043e 0x6421a855d0ac6 0xc92005c0070a8a) (w 0x122c1c481a7069e 0xbec450404d8032 0x13629b8541009a 0x42403e887d0119)))) (q (q (q (w 0xcb42bd85df034e 0x14942bb83bb0a5a 0x10542d685ab05f6 0x1a7402685a10246) (w 0x6424586a30d52 0x1661c4810d059a 0x1d2c196876d0119 0xbec29285770776)) (q (w 0x48c20a85ad0b56 0x1b8c30f804d0b42 0x16426f87050e2a 0x122c3bd8387073e) (w 0x43404d82cd0032 0xf4c25040598ac6 0x84c10082bb038e 0x48c0a285a30a02))) (q (q (w 0x105420c83fb0806 0x161c2a587510e46 0x43404d80590b16 0x158c01380190916) (w 0x23202cc00707c2 0x16203bc09904fe 0x151400585350efe 0x208410f81870852)) (q (w 0x15742b182d705b6 0x12c40ed817d086a 0x10fc00380190ad2 0x41c08083ec8017) (w 0xa7202cc2a1053e 0x1c1438a86e305f6 0x160429f81d109be 0x78403f81a70afa)))))) (q (q (q (q (q (w 0x16b42a5856b040a 0x16241c4838706d2 0x80203ec0a50b56 0x13409782110392) (w 0x137c38a86e30d8a 0xe241c38369021a 0xca408a853480ff 0x124420f83bb0bbe)) (q (w 0x1abc354869d0d32 0xe1c1b482cd00fe 0x137c351407f8712 0x51403f40998e0a) (w 0x1f42d9854b0aee 0x105418885ad0b56 0x13602685a10246 0x122c32f87150dc6))) (q (q (w 0x61c16680990032 0x87c1c4838706d2 0x1a7203ec10d014a 0x137c32486a9009a) (w 0x1dec1c3836900fa 0x26400c848b0712 0x29410f8187059a 0x202026c563021a)) (q (w 0xf4c24784a1010a 0x1d4420a83fb0316 0x54139804d0b0e 0x2c3bf8059011a) (w 0x15a425881db02fa 0x61c4108563043e 0xb5c16f843f0aba 0x10a416e843505b6)))) (q (q (q (w 0x2e00380270032 0x13635f83290d65 0x87c2b183bf0e39 0x16600c82ab0e76) (w 0x136a03ec2f511fd 0xca4121407f8016 0x151429a856306b6 0x1fc1e583c9077e)) (q (w 0x9940058059004e 0x1dc1c3407f800e 0x15142b1858f0b06 0xe641e583bf07e6) (w 0x2c02c853509b6 0x1de003807f021a 0x136a03fc3c509b5 0x2c03f807705b2))) (q (q (w 0x1132005c29f0546 0x77c236827f048e 0x11040448137026a 0xd741bc84d9093e) (w 0x42c1ff82a9013a 0x1de17782bb0812 0xd8440087830725 0x1014226886d0096)) (q (w 0xffc03b83070606 0x232025c2ef0576 0x12409880d90e8a 0x21b402788010186) (w 0xe642e280bb0386 0xaec20483ff0096 0x2c013801905de 0x1ee2025c0070a6a))))) (q (q (q (q (w 0xf0c1c9407786ea 0x2942a2856306c2 0x86c0f4857f0122 0x43404686c50192) (w 0x5413e828104e6 0x14d412183290032 0x42c26f861f04ca 0x9c00584df0e0e)) (q (w 0x1a6203fc0070096 0x3d2040c83304ea 0x3140e583fd00ae 0xd34079409b818e) (w 0x4bc255809b03d2 0x5413e810d0422 0xa2414381ad0352 0x26419d86990436))) (q (q (w 0x184434d86490652 0x21d42cd85250e5e 0x26e04682650a6a 0x1a940858243056a) (w 0x1c013804b00fe 0x20bc2ce404b8016 0xfb41ae837506f2 0x201c08580270032)) (q (w 0x134203fc0070e0e 0x200409880830112 0x21b422683610982 0x1b1204ec8d90292) (w 0x1cbc2d880e78676 0x83c26f88750b36 0xc1c181809d04ca 0x14d4025807f05da)))) (q (q (q (w 0x6408588070c3e 0x137c38380270486 0x89c2a2407f800e 0x72c1fe810d0126) (w 0x3cc0f4805500ae 0x24c081808c8127 0x6b409784ab0bde 0x8ec1278251035e)) (q (w 0x1b5404c82870516 0xca410784df0cbe 0x21d42cd85250e5e 0x14d426f824301ce) (w 0xa8414f802707da 0x1c132807f0016 0x4340e387c88127 0xa0413e84a1011a))) (q (q (w 0xf340ff856307a6 0x6419f843507fe 0xa8414f8707004e 0x1fc1e4800b041e) (w 0x1c04983e10c3e 0x1c742b1409d89be 0x15fa073c2ab043e 0x45436285450436)) (q (w 0x32413785ef0232 0x9c12182b5011a 0x137c1f0861f04ca 0x24c1e4809d01ce) (w 0x24e00c800700fe 0x1c049877f0219 0x1b1439585b08127 0x187c07d8291024a)))))))) (q (q (q (q (q (q (q (w 0x137c38383e1066e 0x13c005820f0542 0x24c177807f0e4e 0xcbc05f409d800e) (w 0xfcc06580cd0146 0x1df407980f507ea 0x2fe2a885590a36 0x540d780610bdd)) (q (w 0x19c42c740cb8516 0x151417e85471046 0x1b14138822f021a 0x26407680bf0196) (w 0x83c26f865f0daa 0x1e2205fc563009e 0x19c03187fd06ce 0xfb405f808d01a2))) (q (q (w 0x1c9c035809d0a6a 0x2c04982ef05b2 0x137c03f829f0542 0x9c00382430032) (w 0x19c1b3813080ff 0x39a049c0630ffa 0xe2c1898563077e 0xca443a858f0f62)) (q (w 0x64027809304ca 0xa2a04ec4110486 0x21d42cd872f0226 0x1a7205fc1050d32) (w 0x15c205fc0bf0062 0xf342c7805905c6 0x9940c38875086a 0x34405f8093013a)))) (q (q (q (w 0x90c00c83e90216 0x14d403f86a5004e 0x166025820f000e 0x21d42cd872f0101) (w 0x4c2040c6af04ca 0x18c033809301b2 0x18e12180190102 0xaec3ad83ff00ed)) (q (w 0xbbc15980a10e4e 0x1fc35280270032 0x18c0408067800e 0x9c12180590c22) (w 0x83c003853500fe 0x1d1c41140598096 0xb4a031c563090a 0x21a41328787096a))) (q (q (w 0xefc00c836100d6 0x18c1b084b30122 0x23401382430032 0x42c1f4853500b2) (w 0x1c2a2807f0d4a 0x1d406081e880c7 0x244194805500ae 0x12cc43482650c96)) (q (w 0xefc1b0806b00fa 0x192401382430032 0x14d402c808d0d36 0x1a9408583e901ca) (w 0x4a03bc00700fe 0x149428a882b0076 0x1d7c411859b0e5e 0x18c03b8563090a))))) (q (q (q (q (w 0x1a6c32480990a8a 0x1a6429a808d041e 0x1c02580590676 0x1ec27d401380fe) (w 0xa2c100825b035a 0xee397854b050e 0xfd434e83210565 0xec078406390ea)) (q (w 0x294031859b0a4a 0x122c02780770ac6 0x1abc32480990032 0x1a6429a808d041e) (w 0x9c12180590676 0x5f4113810d00fe 0x8ac003823103b6 0x2f201dc04b0026))) (q (q (w 0x217407a85630122 0x1a7403085de80ef 0x21d443c8063002a 0xec03b851b0b1e) (w 0xfa40098227021a 0x1a9401382430032 0x14d40258059011a 0x1a62009c00700fe)) (q (w 0xee2a888330676 0x1c025820f0d5e 0x18e03f80130c22 0x1dc2b182ed1001) (w 0x1ee07980c310ba 0x139c08682270909 0x30c048807b0103 0x1a9400c80f301ea)))) (q (q (q (w 0x1fc0258059011a 0x12e031851b000e 0x12c02780670135 0x9c12180590026) (w 0x2da009c00700fe 0x4b40f1850d005a 0x804062851709ea 0x4342a280970fc6)) (q (w 0x542ef827d022a 0x994029805500ae 0x146c2a185130062 0x1a6441985510aaa) (w 0x64245804f0676 0xb34357869b0c92 0x2440404027811a 0x3cc07a80770186))) (q (q (w 0x83c013808d0032 0xf741f086110016 0x1fc00986a5100e 0x146c01d4019800e) (w 0xf8430886af0032 0x4c403800b041e 0xad403f86a5000e 0x2e0d2878c800f)) (q (w 0x4e30884df0c3d 0x209200cc2cf02b9 0xfca013c757095a 0xa2414383f50032) (w 0x146c28c85510b1e 0x125a00cc2530a3a 0xffc045402d800a 0xdd416c82a88063)))))) (q (q (q (q (q (w 0x29c055864e8077 0xd9c06c87fc8097 0x15b202cc6b30f56 0xc5435f813308b6) (w 0x9a031c30d0ac2 0x1b0c00388370376 0xfd40d88399009a 0x18c3d8858f07e6)) (q (w 0xdec35d83530bc2 0x9140d94027861a 0x1b2031c80106c2 0x10c2138511033e) (w 0x18c09981e707fe 0x13c298830d0556 0x10e35b85e10656 0x178402182e306a5))) (q (q (w 0x52021c6b7009e 0x10e02c804300be 0x1dc426f827b0d31 0x52021c04307de) (w 0x1c7435a405980d2 0x1e14277838b0732 0x91202fc0f30a42 0x16c00a406386c2)) (q (w 0x13c02f832b0bc2 0x1acc35e80430c52 0x16401180250b2e 0xb9c2e8818480b7) (w 0x54a02fc56f06d6 0x15cc2918185000e 0x33402f83230716 0x1a0413b8699056e)))) (q (q (q (w 0x193435886b9007e 0x3d41be83f280bf 0x15e43d885250b1e 0xd3c1ec82e3062a) (w 0x13c02d80c300be 0x1ad402186290022 0x18c09986b30d7a 0x16401180250b2e)) (q (w 0x149413b86168023 0xc5426f85790d32 0x13c1ec82e30ee2 0x1dc202dc0630d6a) (w 0x1a0413b869909be 0xf84152405f807e 0x30c3cc868104ee 0x13c02f834f00b6))) (q (q (w 0x1adc03186b50c52 0x10a4293820a80cf 0xb3c40382e10a5a 0x1e141c5832105f2) (w 0x147c29085d51006 0xda402d80f50186 0x122c027834f06fa 0x6c35886b90d76)) (q (w 0x1adc35e86b50c52 0x4cc00880670732 0x10c02c86b300c6 0x17c01180250b2e) (w 0x13c02c81330022 0x18c35a80430c52 0x4601180250b2e 0x6e02080d30c9d))))) (q (q (q (q (w 0xc3403782790dd1 0x1ff435980238022 0xf6402283eb0d8a 0x6e008801b0086) (w 0x1a02012c04f007d 0x18a409980250efe 0x52012c41106f6 0x193c012805980ca)) (q (w 0x4400d834f06ce 0xbe41c5401b8086 0x175429082e70f0a 0x101c2b780c90dde) (w 0x32407b809f0146 0x184c314864d0d62 0x9dc01f8680804b 0x1acc09980250d32))) (q (q (w 0x1141ec834f00b2 0x10c314804f006a 0x9600d841106f6 0x1dc41f180270f3d) (w 0x1acc17180230d8a 0x193c1b387fd07b2 0x4435d804f004a 0x6c436140238086)) (q (w 0x163c26f80070ee2 0x13c34c86ef0a36 0x193c06f86130c52 0x4400d80230082) (w 0x118c17f401b8086 0x53434c87af0b1a 0x1bc0fa81dd033e 0x1ff441784a1086e)))) (q (q (q (w 0x1fb432783670062 0xdec00d86bd07fe 0x139a00dc0430022 0x126432780850062) (w 0x4435d83ff0fda 0x1f1a011c01b0d6a 0x206c16484df05b2 0x193c06f80830d32)) (q (w 0xd8400886bb0082 0x8e011801b0d6a 0x1b0c0c180330ee1 0x1a6400384a309be) (w 0x9e405885f9093e 0x1bc327804b08e2 0x139c40087fd008a 0x6c35a83610046))) (q (q (w 0x4600886bb0086 0xaa200dc2f306ed 0xd2a011c36f0cca 0xa92012c5650606) (w 0x9e15082c30216 0x922019c5830705 0x20c3fe403585e6 0x8340a04041810e)) (q (w 0x121c0cc817a8087 0x188c175845d039a 0xe9c43940458666 0x3e13c800e80b3) (w 0xe1a02dc01d0a09 0x67202fc2ad0746 0x10bc01c40678752 0x1a418f40398f6e))))))) (q (q (q (q (q (q (w 0x19e2034c2ef0582 0x9f4333400f801e 0x23ac216406d84e2 0x165c007406f87fe) (w 0x1ee0f9800e80ef 0x1a1203fc499001d 0x1b82040c5dd00a6 0x19ca049c5ed00a6)) (q (w 0x14c3b54099881e 0xb6016800e8137 0x1a9a04ec3390d7d 0x20ba058c6a91102) (w 0x3a05bc8d5096e 0xd8400740bd8f5e 0x30624e800e817f 0x3a065c49f001d))) (q (q (w 0x12b400740cd87fe 0x37e1ac800e81a7 0x3a073c35d001d 0xd9400740e986ce) (w 0x3d60ee800e81d7 0x100207bc801001d 0x207c00740fb8916 0x40e0ec800e8203)) (q (w 0x3a082c8d5001d 0x1cec00741099192 0x4661b9800e8227 0x3a08fc3f1001d) (w 0x1c74007412391b2 0x1ae035800e824b 0x3a096c4bf001d 0xf34007412f8952)))) (q (q (q (w 0x4d622a800e8263 0x3a09ec241001d 0x11d40074141857a 0x52e0bc800e8293) (w 0x3a0a6c48f001d 0x107400741538982 0x5762b2800e82af 0x3a0b3c4e7001d)) (q (w 0x79c0074169839e 0x5be417800e82db 0x3a0bac48b0e05 0x122c0c44179876a) (w 0x4a6094800e82f7 0x3a045c08b001d 0xcfc007417d88ae 0x61e24581ea830b))) (q (q (w 0x3a0c4c5a9001d 0x1ea4007418b8562 0x63e2458216831b 0x4e203ec07d001d) (w 0xc400741398916 0x8e011800e8063 0x3a008c011001d 0x206c00740438086)) (q (w 0x96012800e8323 0x3a031c063001d 0x1bc00741938f22 0x3e05b800e80df) (w 0x32a05bc3df0d11 0x60c39241958112 0x9e433141998d02 0x67e46788c6833b))))) (q (q (q (q (w 0x52a056c2190159 0x22043a183fb0946 0x4940c282ab0d1e 0x21402141858d1a) (w 0x114c065826309e6 0x10ac3a188530946 0x1a3c1d086850306 0x614011803b0e7a)) (q (w 0x2fc25981610d22 0x1a343cf83e307ce 0x164c39a858f0e52 0x59a021c69507e6) (w 0x4b403f808b010a 0x22e40a855a810b 0x2fc41483b70292 0x1a34042807f01ea))) (q (q (w 0x1cc0db811a825b 0xe5c407801f0102 0x3c40798091009e 0x163c06e851b0c4a) (w 0x5240c5839907e6 0xfb409a83030612 0x4b406180d701c2 0x21409780bf0206)) (q (w 0x7e08083ef0d1a 0xf9c2cd88e30965 0x1734344801f07e6 0x4d431281490732) (w 0x21405f80e101ba 0xe64021401f8d1a 0x40c1ef86890292 0x22c05f8101025a)))) (q (q (q (w 0x21403f80f5017e 0x30c00f40738d1a 0x674086401f80e6 0x206346879f00e7) (w 0xdd4072804307d9 0xefc1cc85cd0d12 0x10e3468081053e 0x1a5c01183c10d1d)) (q (w 0xca4021860f07d6 0xe6434285cd0d12 0xefc34a868d053e 0x1a02021c6910102) (w 0x9d430780a90016 0x1734344839901a2 0xf9c086400b8d1a 0x189407880910966))) (q (q (w 0x149405f80c30016 0x173434483f30b36 0x2e33f83990d1a 0xfac46981990d2d) (w 0x1d2c457860f0bba 0x1a040d287ac8103 0x20431282750152 0x24417183b70e7a)) (q (w 0x55c0b380f71052 0x171405f867f0016 0xfcc2cd85250e5e 0xe6434685cd0d12) (w 0x2e0ce80430d0a 0x4ac04880af055d 0x7c1eb82f102ce 0x1a241f9859b0a4a)))))) (q (q (q (q (q (w 0x2c1cc868d0b9a 0x1892021c063009e 0x124079812b01b2 0x18c02180f70186) (w 0x171400f80bb009e 0x1a241f9859b0a4a 0x2c1cc868d0b9a 0xc840f486248017)) (q (w 0x30c2ad845901b6 0x201c34487fd0082 0x52405f868d00d6 0x10600581910122) (w 0x1a5c1ef87730f65 0x1d2c28d858f09be 0x1f433f86250c1e 0x20c2ad881501b6))) (q (q (w 0x1a140c880910292 0x7c0668059029e 0x10e05f800b0082 0x15c02a84070759) (w 0xc3c18a83f30646 0x148428d87850b1e 0x183c1f5810c80c7 0x198c13c867f0e96)) (q (w 0x1a0c322868b00c6 0x49434280910556 0x17d403a82e30082 0x4ac0578625014e) (w 0x10c07b82f5003e 0x2e00581490322 0x2c34483df00e5 0x7e00387a08017)))) (q (q (q (w 0xdc341864500f2 0x10619483ef0016 0x1ec2c787a10065 0xa6c098835510ea) (w 0x15bc2c082e705ee 0xc4c46e82e3007a 0xdc34186450e42 0xca423783ef0016)) (q (w 0x7c4774033819a 0x1a3c01987b10b1e 0x7e1f7800b0082 0xe432d81630595) (w 0xda019c17d0a56 0xf600580398362 0x116c1f1819f0551 0x502020c0cd11d6))) (q (q (w 0x131408184290542 0xd3c0b784a30082 0x164c2c187350706 0x1a543d0803d0b1e) (w 0x1a34066806f0066 0xfbc186800b006e 0x34c1c887788067 0x6d4331403d8f3e)) (q (w 0xc8419582d10bba 0x43401e87a100f2 0x7c34880330d1e 0x1a34341864507de) (w 0x7e0058037013e 0x1a2433f83df0ca5 0xf4c0b7401f803e 0x22a422984a30246))))) (q (q (q (q (w 0xf7c344832910a6 0x1a4408681690d2a 0x1a3c089842906fe 0xaac0058037055a) (w 0x176c0ac4033803e 0x5bc0a68099000a 0x10c415480e70232 0x44c0b2803311d6)) (q (w 0xab434780cd00ee 0xdc346801f0556 0x95c36240058016 0x13a432a401f8436) (w 0x102409080148067 0x1dfc0ef403d881a 0x4e40c6860701d2 0x1a6201ec13f007a))) (q (q (w 0x1faa00fc01f0436 0x21c05a80210052 0x6c00a40298efe 0x49c09584508037) (w 0x1fac17780210036 0x3e4014838d010e 0x8601e82a88037 0x202a014c03d0e79)) (q (w 0xf43cf4043807a 0x1be01e834080c7 0x1712039c03d0209 0xf4085407b807a) (w 0x21e01e848c8103 0x1fea045c03d03a9 0xf41f24099807a 0x2be01e85b48153)))) (q (q (q (w 0x59a05ac03d0965 0xf40bc40bb807a 0x34e01e82a681a3 0xd0a06bc03d100d) (w 0xf43ad40d9807a 0x3601e800c81b7 0x3f200ec03d0039 0xf416140dd807a)) (q (w 0x8e01e802281c3 0x16a072c03d0439 0xf4013405b807a 0xee01e803a804f) (w 0x212007c03d001d 0xf42e64085807a 0xf601e804081eb 0x10636480a50ef5))) (q (q (w 0x6e3ac801b057d 0x16dc43e8237050d 0xccc17440f98d62 0x1a6a07ec01b0052) (w 0x14943a5810384f2 0x41605280cf0b16 0x9e434d80c90ced 0x176406b410b80a6)) (q (w 0xf8430a810b0bc6 0x128c252816e8227 0x3fc36a80ad06ae 0x121c16886d30852) (w 0x7a2056c8350912 0xd5c1c981198122 0x2b419080d90772 0x1ac4129857f0bf6))))))))) (q (q (q (q (q (q (q (w 0x1a6c06481b504e6 0x44c365861504f2 0x1b2430a810b0bc6 0x1a6a056c615020a) (w 0x392082c27909be 0x42e10c828b034a 0x3940cb818f0179 0x9e408286d508b6)) (q (w 0x196c36940ad815a 0x152c07c820f0432 0x33c2c5872f0a4a 0x1ac400d86c9014a) (w 0x3340178022817b 0x1b1c11a80bd031e 0x1b22017c103015a 0xe642fd879901fa))) (q (q (w 0x32405e82530afe 0xbc30a82790d36 0x2b436382930d62 0xde4010402f84e6) (w 0x33408488eb0296 0xbe0178668815b 0x2f6017827b0c55 0x2f40fe80cd0109)) (q (w 0x23ac0808020819f 0x1f3207cc0cd033e 0x10f41638189062e 0x22c0ac816d0866) (w 0x33409e81510632 0x22e22f845d08b6 0x3c1fc80e701fd 0x8c08f808b026e)))) (q (q (q (w 0xa0407c845b08ba 0x334017862b03fa 0x3e27080cf017a 0x3e00780bd0d35) (w 0xbe2fd81070d95 0x202045c4dd0da9 0x382040c2ef07a2 0xfc078804f0186)) (q (w 0x149405282970526 0x18ac052877b0b16 0x178a01fc6c90502 0x14c1908429037a) (w 0x1d4418a830f082a 0x2943bd85870f0a 0x1b2414c82950526 0x1b5205ec00f0d9a))) (q (q (w 0x41436a40cf89be 0xa0431540e78b86 0xfe01f86c7017a 0x6d403780a90049) (w 0x1b5407383e30ee6 0xfc13c869b09be 0x10a05ec42900df 0x1ff436580c30232)) (q (w 0x10e190862b067a 0x3441cc883d0d95 0x57402186c700b2 0xc8414a8293017e) (w 0x38c04180b48087 0x2043fe8049008a 0x1c3694045817e 0xe642e084cb0093))))) (q (q (q (q (w 0x1bc20a814f0e52 0x2f402180bf008a 0xa4c01f828104f2 0xfe00786cd0532) (w 0xa14045404389c2 0xfc07d80430d36 0x138434d400f801e 0x3e0078668807f)) (q (w 0x1c021c2790cd1 0x86413986b0808b 0x19a400780450da6 0xe8c017862a801f) (w 0xa4c1c1804100ce 0x1aa017c6c9052e 0x33a022c06305b2 0x9e434d806b00c6))) (q (q (w 0x1d3402440598cd2 0xa4c04480cb0946 0x3c36786cd0532 0x3ac02c80430732) (w 0x153a021c0eb0ffa 0x10c183803500d2 0xd633480590076 0x1a01dc2810cd1)) (q (w 0x1d4444086d304f2 0xec31580410b0e 0x19a414c8293006a 0xd600786cf0d9a) (w 0xfc33482ef0bad 0x1b2a01ac03501f6 0x15dc01dc72107be 0x1b4c36a88810b56)))) (q (q (q (w 0xa4c34d800709be 0x1b3c3668299052a 0x9e401a86c7001e 0x138408140358cd2) (w 0xa4c01d403f8cd2 0x3a43fe403b852a 0x5542a780418062 0x161c3c2803b0d8e)) (q (w 0x1b540428177005e 0x1a6c00384df0da6 0x1b3c0fe80cd04f2 0xd401f8669001e) (w 0x33413c8084801f 0x3c3bf8682805f 0x6c03d878a801f 0xd606c84868037))) (q (q (w 0x3da01dc3df0d41 0x106c43c403f85de 0x62433780c08087 0x80c0e38143019a) (w 0x12628187350402 0x8601080230a51 0x16616280bf072d 0x8c01080df0725)) (q (w 0x2ec0d5807e8043 0x164010850f02a6 0x9f42104021819a 0xf7c0d886f28047) (w 0x19e413806280b3 0x1a62f3872b10b9 0xff2000c00f0001 0x3c2b3406b801e)))))) (q (q (q (q (q (w 0x1ee00784f480df 0x72a03fc00f08f9 0x3c03c4081801e 0x5e007801680f3) (w 0x18a007c00f0031 0x6603282f10e4e 0xbc440280fb0039 0x12040d1408380ca)) (q (w 0x4dc09d815b08da 0xfb4226819303be 0x6404180d70606 0x24001804701aa) (w 0x201413c831b0e4e 0x21c3bf806505e2 0x11b2004c06505e2 0x68c24084c700c6))) (q (q (w 0x11340b68381060a 0xc6c1bb8727003a 0x11c178806509ee 0x19404380090006) (w 0x124a001c01505e2 0xb542fb40098432 0x65200cc6ad0e7e 0x29c016401d81d6)) (q (w 0x4ac0c78084805b 0x1960248592808f 0x140c29180090709 0x164c0d840098e6a) (w 0xd60da80348107 0x1605280050d09 0x22643a81b10dc1 0x158a037c3ab00dd)))) (q (q (q (w 0x8604880a50042 0x1acc370810b0d09 0x29e087811c8117 0x2e408b82510639) (w 0x179a035c07b00d6 0x12407885550476 0x16443b340b582e2 0x18a05cc79d09d6)) (q (w 0x8c00a40bd8ada 0x1df405c40c183fa 0x19fc0ba810b0ab2 0x2e627080c10d5a) (w 0x2e40ba845b0179 0x166c02b81728173 0x31443a808100f6 0xebc037407b818e))) (q (q (w 0x1542ba84ef05ca 0x12ac03d81e90102 0x97412c81ad011e 0x184433e85e70516) (w 0x1dfc33f8181031e 0x1ab432486a300ab 0x1aa434e86a10652 0x20a037c4e10172)) (q (w 0x19fc0c080050092 0x1bc05685630efe 0x17203dc6a10d5a 0x6042b1802100ca) (w 0x5413e802f0cfe 0x1a8403d86a90652 0x21f2017c06f0d5a 0x155428f85e70476))))) (q (q (q (q (w 0x43410c804900cb 0x158c3bf80050eba 0xbc037803d015a 0x7a406487a280f7) (w 0x206389875d0652 0x1a4419385cf00b1 0x16606680850ac6 0x1cbc1f585e70c1d)) (q (w 0x1d4c2cd80c90476 0xe8c02c832911de 0x33404285630102 0x8642e788ee80b3) (w 0xe8c02c810d0486 0x2142b180050102 0x1bc066807b0efe 0x1942b14059805e))) (q (q (w 0x1e9c04280210092 0x16437b877f0d12 0xbe03780cd005e 0x2d202cc03d04c9) (w 0x21401085630746 0x1b743bf86850166 0x1a7437086d900b2 0xbe03780cd005e)) (q (w 0x164c21080a50011 0x6c2b183a30362 0x1dfc3c084eb05de 0x1040934009805e) (w 0x3340b6805b02aa 0xbc17780030012 0xbfa00dc6e70013 0x1a6400d802f807a)))) (q (q (q (w 0x24036403d8012 0x152c31a80768083 0x1d4c2cd82ab047a 0x158c1d1805d0f4a) (w 0x10434080850042 0xf4026801b019a 0x2435b86c30d32 0x254018864e8043)) (q (w 0x334008805b010e 0x8417780030036 0x6e0c380098012 0x1ca010c111003d) (w 0x3341ed82bb07a6 0x66c057403187be 0x35c1ed84311182 0x155201ec0cd0506))) (q (q (w 0x84020c5e70092 0x1ab4354867f0302 0x86402040218d3a 0xf843ae801f021a) (w 0x1401e83df0042 0x1dfc06680850ac6 0x8600480ed0036 0xbbc06b80990495)) (q (w 0x1a62010c0090042 0x840048031005e 0xf7c17f40098036 0x6c404487128037) (w 0xbe05d85628043 0x2407d802302f5 0x177c029846a8047 0x15443d880e5036a))))))) (q (q (q (q (q (q (w 0x1a7435686a10216 0x1124171817b0046 0x138400480fb08b6 0x3ec17787768047) (w 0x152011c0230012 0x1a8c3c0869d0652 0xc601186a90c92 0x1842ef81af0085)) (q (w 0x1dfc0c083e301ba 0xc402d82ef0892 0x2401180fb0d52 0x61c0ba84eb09c2) (w 0x42c00540238dce 0x402b82d28063 0x58427f869d0d52 0x184406380c5007e))) (q (q (w 0x18c04882e30d42 0x2ec07b83df07d6 0x1abc32480c3017e 0xca4077850a8003) (w 0x23dc085403d8746 0x158c356803b0746 0xfac30840418cfe 0xec33d85c9002e)) (q (w 0x60402086a90856 0x42b1877f0cfe 0x2435686af0d4e 0x29401740018046) (w 0x183c017c7950122 0x864017403b8bfe 0xec1f5871b021a 0x32411e823b0efe)))) (q (q (q (w 0x601180c30002 0x8fa017c67d0bcd 0x144035403b85ae 0x116c01d87728083) (w 0x10e0da80e48077 0x8fa024c23902bd 0x18a028c45b02c2 0x2fc033405382c2)) (q (w 0x14e05f805280ab 0x1e9c007c00f0c39 0x29402483df07d6 0x407980530ac6) (w 0x1ab432e87010046 0x52029c77f0d2a 0xf8c0298093006a 0x2da029c30d08b6))) (q (q (w 0x42c002868f00be 0x158c28f8523061a 0x8c28d85510062 0x9402840318012) (w 0x10c05f83df004b 0x8c00480050ac6 0xc40788015061a 0xc63bf800100a6)) (q (w 0x22c006803b1041 0x34159403b8012 0x24402a8563000a 0x3c4079804f00a3) (w 0xc401d85510a36 0xc63bf80010046 0x3c401dc09100cd 0x21d42cd852500a7))))) (q (q (q (q (w 0xf7c05f87130dee 0x1a8443a86a880af 0x163c02a80910092 0x156005821907be) (w 0x15c02a851b00a5 0x8437b4053817e 0x26c2f48643022a 0x1ab438986950092)) (q (w 0xc43bf80090e1a 0x163c2908785061a 0x8600080f10a36 0xe8c02f88ef0e11) (w 0x1a243d3804880ab 0x8402a83df0d42 0x147c28d85230b1e 0x14c2b1800501e2))) (q (q (w 0x1dfc0008009061a 0x3a010c0310046 0x1bdc32e870107d6 0x1142b1887d07be) (w 0x3e35686950dc2 0x86434e803b0091 0x2e05f800b008a 0x1a7405980050091)) (q (w 0x23a002c0230d0a 0x11942f3828b03da 0x19fc0c086a909c6 0x147c39a86a30c92) (w 0x1a2201dc51b0aa2 0x146c2c783df0362 0x864024405381e2 0x24078803b00a6)))) (q (q (q (w 0x9c06d403b8046 0x10415984f70bba 0x1cbc29280f3009e 0xf7c34481b10b36) (w 0x27c33f868b0c8a 0xbbc01d80a3014a 0x3c0058563000a 0x1dfc00080090042)) (q (w 0x1601880ed0046 0x4c2cd872f0b61 0xa437c83e907e6 0x18240c88399077a) (w 0x24405280970ac6 0x1c6c34b82190092 0x43bf80050d5e 0xb402340018046))) (q (q (w 0x13a411040058156 0xfb400285450032 0x19fc35684e50d42 0x2c406985de800b) (w 0x146c39480150f82 0x4942f382ab0aa2 0x141f080f5003e 0xbd401f869d04aa)) (q (w 0x3dc41483fb0122 0x2fc04280bb02ae 0x8c00084e50012 0x30c3bf867f0d5a) (w 0x1a7c0198070800b 0x2e2b186ad0d42 0x51c0d3807f0b01 0x150c070856b043e)))))) (q (q (q (q (q (w 0x5c2a8804f0b16 0x18442f38069018a 0x29400583e1003e 0x139406180050ac6) (w 0x1ab432480230002 0x60433f80090d4e 0x52409440058efe 0x132423280750732)) (q (w 0x51439a807d09f6 0x7c12d825f09d2 0x57c28388410a3e 0x1a8c00084e501e2) (w 0x19fc35386ad0c92 0x1dfc01180050302 0xfa4308400f8012 0xef401486a110ca))) (q (q (w 0x25c0c885f70732 0x4011800f0122 0x3e3bf81810cfe 0x1cd429180a703c9) (w 0x147c00f825f028a 0x21f4317815f0a0e 0x3c2b1800b014a 0x1a9c33f8181000a)) (q (w 0x1dfc00084e50d5a 0x600084df0012 0x184a002c0bf0049 0x2e34c80c907d6) (w 0x158c00280350505 0x3c428f852300be 0xf8c005877f00a2 0x3b426f86c508b6)))) (q (q (q (w 0x2435e86c30d32 0x1acc35b80230022 0x4cc01e400b8002 0x1512007c6b30ac6) (w 0xfac340804b02fe 0x3c3bf80bb00fa 0x1a6406180c90c26 0x272007c6b30d7a)) (q (w 0x2141cb83fb0556 0x54078827d0122 0x166c2c785250e52 0x8c00780bf10ea) (w 0x1b0c00486b30d7e 0x1e43a940138002 0x4c2b140178746 0x1afc026800f002e))) (q (q (w 0x193401186b30016 0x1adc00486bd0d86 0x74327400b8002 0xc013837909ee) (w 0xe00880e105de 0xc05480db0141 0x4407682ef0566 0x2400080230016)) (q (w 0x400d86988007 0xe00380018006 0x18c22d88cf1041 0x10c00a400b801a) (w 0x171c3be81b0801b 0x7f402280370cf6 0x10ac19d86290c62 0x18f431c87650c6e))))) (q (q (q (w 0x182a007c33b0002 0x18b4017825307d6 0x18c43138639001e 0xcec00086290c7a) (w 0xcec0008764801f 0x3400280388023 0x42c2ac877d0c62 0x7f400780110016)) (q (w 0xcec000863d0c52 0xad419d8001011a 0x141ef808c800b 0x1c15a833b0002) (w 0xcec00487648003 0xaa002c2b50002 0x419d8009056a 0xa000c007000a))) (q (w 0xad431240038676 0x5ac3bf80010006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h55 h59 h61 h80 h95 h97 h109 h110 h117 h123 h125
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1364 u31 31) u59 59),(R Z2538 u97 97),Z3931⟩,⟨(R u65 Z440 65),(R u127 (R u95 Z1599 95) 127),Z2901,Z4035⟩,⟨(R u80 Z804 80),(R u110 (R u98 Z1936 98) 110),Z3328,Z4149⟩,⟨(R u18 Z1087 18),Z2185,Z3706,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z125 65),Z1413,(R (R Z2641 u119 119) u123 123),Z3962⟩,⟨Z529,(R u98 Z1736 98),(R (R Z2964 u123 123) u125 125),Z4056⟩,⟨(R u18 (R u1 Z838 1) 18),Z2011,Z3464,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u95 Z1169 95),Z2228,Z3773,(R u95 Z1169 95)⟩⟩,⟨⟨(R u65 Z231 65),Z1478,Z2696,(R Z3981 u23 23)⟩,⟨Z615,Z1790,Z3017,Z4076⟩,⟨(R u82 (R Z916 u66 66) 82),Z2051,Z3566,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1227,Z2258,Z3858,Z1227⟩⟩,⟨⟨Z336,Z1516,(R u117 Z2787 117),Z4016⟩,⟨(R u109 Z664 109),Z1850,(R u63 (R u61 Z3137 61) 63),Z4112⟩,⟨(R u82 Z997 82),(R u109 Z2102 109),Z3635,(R u82 Z997 82)⟩,⟨(R u18 Z1290 18),(R u110 (R u109 Z2359 109) 110),Z3903,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1370,(R u98 (R u82 Z2577 82) 98),Z3939⟩,⟨(R u65 Z449 65),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z2910 u119 119) u128 128),Z4041⟩,⟨(R u80 Z812 80),(R u110 (R u98 Z1949 98) 110),Z3339,Z4154⟩,⟨(R u82 Z1107 82),(R (R Z2196 u47 47) u59 59),Z3722,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1433,Z2647,Z3966⟩,⟨Z545,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2977,Z4061⟩,⟨(R u82 (R u65 Z864 65) 82),Z2019,Z3489,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1197,Z2233,Z3789,Z1197⟩⟩,⟨⟨(R u65 Z238 65),Z1490,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3985⟩,⟨Z621,(R Z1795 u97 97),(R (R Z3094 u59 59) u64 64),Z4081⟩,⟨(R Z938 u23 23),Z2058,Z3578,(R Z938 u23 23)⟩,⟨Z1236,Z2266,Z3864,Z1236⟩⟩,⟨⟨Z345,Z1541,Z2794,(R Z4020 u23 23)⟩,⟨(R (R Z695 u16 16) u46 46),(R u109 Z1880 109),(R u61 Z3184 61),Z4117⟩,⟨(R u82 Z1009 82),(R u34 Z2119 34),Z3651,(R u82 Z1009 82)⟩,⟨(R u18 Z1303 18),(R u110 (R u109 Z2364 109) 110),Z3914,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨Z88,Z1395,Z2594,Z3945⟩,⟨Z512,(R u95 (R u80 Z1638 80) 95),(R u61 Z2919 61),Z4046⟩,⟨(R u80 Z818 80),(R (R Z1982 u47 47) u55 55),Z3399,Z4162⟩,⟨(R u82 Z1119 82),(R Z2218 u111 111),Z3759,(R u82 Z1119 82)⟩⟩,⟨⟨Z184,Z1440,Z2679,Z3972⟩,⟨Z554,Z1769,Z2995,Z4065⟩,⟨(R u82 Z902 82),Z2031,Z3496,(R u82 Z902 82)⟩,⟨Z1212,Z2241,Z3823,Z1212⟩⟩,⟨⟨Z302,Z1502,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3991⟩,⟨(R u109 Z648 109),(R u34 Z1813 34),Z3113,Z4097⟩,⟨Z953,Z2068,Z3614,Z953⟩,⟨Z1260,Z2275,Z3872,Z1260⟩⟩,⟨⟨(R Z378 u16 16),(R u127 (R u95 Z1586 95) 127),Z2871,(R Z4026 u23 23)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u109 Z1893 109),(R u110 Z3223 110),Z4135⟩,⟨(R u117 Z1058 117),(R u110 (R u98 Z2148 98) 110),Z3680,(R u117 Z1058 117)⟩,⟨(R u82 Z1316 82),(R (R (R Z2456 u46 46) u47 47) u64 64),Z3919,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1401,(R (R Z2619 u55 55) u59 59),Z3952⟩,⟨Z519,(R u34 (R u1 Z1669 1) 34),Z2947,Z4050⟩,⟨(R u80 Z823 80),(R (R Z2005 u111 111) u119 119),Z3452,Z4166⟩,⟨Z1158,Z2223,Z3763,Z1158⟩⟩,⟨⟨(R u1 Z200 1),(R u61 Z1454 61),Z2690,Z3977⟩,⟨(R Z588 u16 16),Z1780,Z3003,Z4071⟩,⟨(R u82 Z909 82),Z2043,Z3524,(R u82 Z909 82)⟩,⟨Z1223,Z2253,Z3831,Z1223⟩⟩,⟨⟨Z330,Z1512,(R Z2778 u53 53),Z4011⟩,⟨(R u109 Z657 109),(R u98 Z1836 98),(R Z3121 u123 123),Z4105⟩,⟨Z964,Z2093,Z3618,Z964⟩,⟨Z1274,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3897,Z1274⟩⟩,⟨⟨(R u1 Z421 1),(R u127 (R u95 Z1594 95) 127),(R (R Z2883 u55 55) u64 64),(R Z4031 u23 23)⟩,⟨(R u95 (R u80 Z756 80) 95),(R u34 Z1906 34),Z3321,Z4140⟩,⟨(R u117 Z1069 117),(R u110 (R u98 Z2160 98) 110),Z3688,(R u117 Z1069 117)⟩,⟨(R u82 Z1329 82),(R u110 (R u80 Z2476 80) 110),Z3925,(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3934⟩,⟨(R u65 Z443 65),(R u95 Z1600 95),(R (R Z2906 u119 119) u128 128),Z4036⟩,⟨(R u80 Z805 80),(R u110 (R u98 Z1942 98) 110),Z3333,Z4150⟩,⟨(R u18 Z1088 18),(R (R Z2191 u47 47) u59 59),Z3716,(R u18 Z1088 18)⟩⟩,⟨⟨(R u65 Z126 65),Z1424,(R (R Z2642 u119 119) u123 123),(R Z3963 u23 23)⟩,⟨Z530,(R u98 Z1737 98),Z2965,Z4057⟩,⟨(R u18 (R u1 Z840 1) 18),Z2013,Z3465,(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1178 u119 119),Z2229,Z3774,(R Z1178 u119 119)⟩⟩,⟨⟨(R u65 Z232 65),(R u95 Z1484 95),Z2697,(R Z3982 u23 23)⟩,⟨Z618,Z1791,Z3071,Z4077⟩,⟨Z917,Z2053,Z3572,Z917⟩,⟨Z1228,Z2259,Z3860,Z1228⟩⟩,⟨⟨Z341,Z1530,(R u117 Z2788 117),(R Z4017 u23 23)⟩,⟨Z665,Z1852,(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4113⟩,⟨(R u82 Z998 82),(R u109 Z2103 109),Z3637,(R u82 Z998 82)⟩,⟨(R u18 Z1296 18),(R u110 (R u109 Z2361 109) 110),Z3904,(R u18 Z1296 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u95 Z1372 95),(R u98 (R u82 Z2583 82) 98),Z3940⟩,⟨(R u65 Z450 65),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2912,Z4042⟩,⟨(R u80 Z813 80),(R u98 Z1950 98),Z3341,Z4155⟩,⟨(R u82 Z1109 82),Z2198,Z3724,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1436,Z2652,Z3967⟩,⟨Z547,Z1746,Z2990,Z4062⟩,⟨(R u82 (R u65 Z866 65) 82),Z2020,Z3491,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1199,Z2235,Z3791,Z1199⟩⟩,⟨⟨(R u65 Z239 65),(R Z1498 u125 125),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3986⟩,⟨Z630,(R Z1796 u97 97),(R (R Z3096 u59 59) u64 64),Z4085⟩,⟨(R Z940 u23 23),Z2059,Z3579,(R Z940 u23 23)⟩,⟨Z1238,Z2269,Z3866,Z1238⟩⟩,⟨⟨Z346,Z1546,Z2795,(R Z4022 u23 23)⟩,⟨(R u110 (R u80 Z713 80) 110),(R u117 Z1881 117),(R (R Z3203 u46 46) u64 64),Z4121⟩,⟨(R u82 Z1011 82),(R u34 Z2125 34),Z3661,(R u82 Z1011 82)⟩,⟨(R u18 Z1305 18),(R u110 (R u109 Z2365 109) 110),Z3915,(R u18 Z1305 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1397,Z2604,Z3946⟩,⟨Z513,(R u34 (R u1 Z1663 1) 34),Z2922,Z4047⟩,⟨(R u80 Z819 80),(R (R Z1983 u47 47) u55 55),Z3434,Z4163⟩,⟨(R u82 Z1120 82),(R (R Z2219 u111 111) u123 123),Z3760,(R u82 Z1120 82)⟩⟩,⟨⟨Z185,Z1441,Z2680,Z3973⟩,⟨Z559,Z1777,Z2997,Z4067⟩,⟨(R u82 Z903 82),Z2040,Z3498,(R u82 Z903 82)⟩,⟨Z1215,Z2242,Z3826,Z1215⟩⟩,⟨⟨Z309,Z1503,Z2753,Z3994⟩,⟨(R u109 Z651 109),(R u98 Z1826 98),(R (R Z3118 u123 123) u128 128),Z4099⟩,⟨Z961,Z2080,Z3615,Z961⟩,⟨Z1265,(R u110 (R u109 Z2307 109) 110),Z3874,Z1265⟩⟩,⟨⟨Z402,(R u127 (R u95 Z1588 95) 127),Z2878,(R Z4027 u23 23)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u117 Z1894 117),(R (R Z3225 u125 125) u128 128),Z4137⟩,⟨(R u117 Z1059 117),(R u98 Z2151 98),Z3683,(R u117 Z1059 117)⟩,⟨(R u82 Z1319 82),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R Z3922 u23 23),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1404,(R (R Z2620 u55 55) u59 59),Z3958⟩,⟨Z522,(R u34 Z1723 34),(R (R Z2959 u123 123) u125 125),Z4051⟩,⟨(R u80 Z826 80),(R (R Z2008 u111 111) u119 119),Z3460,Z4167⟩,⟨(R u95 Z1160 95),Z2224,Z3764,(R u95 Z1160 95)⟩⟩,⟨⟨(R u1 Z205 1),(R u61 Z1457 61),Z2691,Z3978⟩,⟨(R Z590 u16 16),Z1781,Z3004,Z4072⟩,⟨(R u82 Z910 82),Z2044,Z3559,(R u82 Z910 82)⟩,⟨Z1224,Z2254,Z3832,Z1224⟩⟩,⟨⟨Z332,Z1513,(R u117 Z2781 117),Z4012⟩,⟨(R u109 Z659 109),(R u98 Z1837 98),(R (R Z3122 u123 123) u128 128),Z4107⟩,⟨Z967,Z2094,Z3619,Z967⟩,⟨Z1277,(R u110 (R u109 Z2356 109) 110),(R Z3900 u23 23),Z1277⟩⟩,⟨⟨(R u1 Z423 1),(R u127 (R u95 Z1595 95) 127),(R (R Z2884 u55 55) u64 64),(R Z4032 u23 23)⟩,⟨(R u95 (R u80 Z758 80) 95),(R u34 Z1911 34),Z3324,Z4145⟩,⟨Z1070,Z2170,Z3697,Z1070⟩,⟨(R u82 Z1332 82),Z2488,Z3926,(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3937⟩,⟨(R u65 Z446 65),(R (R Z1628 u31 31) u64 64),(R (R Z2907 u119 119) u128 128),Z4038⟩,⟨(R u80 Z806 80),(R u98 Z1943 98),Z3335,Z4151⟩,⟨(R u18 Z1089 18),(R (R Z2193 u47 47) u59 59),Z3719,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1429,(R (R Z2645 u119 119) u123 123),Z3964⟩,⟨Z531,(R u98 Z1739 98),Z2966,Z4058⟩,⟨(R u82 (R u65 Z859 65) 82),Z2014,Z3467,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1182,Z2230,Z3784,Z1182⟩⟩,⟨⟨(R u65 Z233 65),(R u95 Z1485 95),Z2699,Z3983⟩,⟨Z619,Z1792,(R (R Z3092 u59 59) u64 64),Z4078⟩,⟨Z926,Z2054,Z3575,Z926⟩,⟨Z1229,Z2261,Z3861,Z1229⟩⟩,⟨⟨Z342,Z1535,(R u117 Z2789 117),(R Z4018 u23 23)⟩,⟨Z671,Z1856,Z3177,Z4115⟩,⟨(R u82 Z1000 82),Z2106,Z3639,(R u82 Z1000 82)⟩,⟨(R u18 Z1297 18),(R u110 (R u109 Z2362 109) 110),Z3906,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u95 Z1373 95),(R u98 (R u82 Z2586 82) 98),(R Z3943 u23 23)⟩,⟨(R u65 Z452 65),(R u95 Z1634 95),(R u61 Z2917 61),Z4043⟩,⟨(R u80 Z814 80),Z1958,Z3351,Z4156⟩,⟨(R u82 Z1113 82),Z2211,Z3756,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z164 u2 2),Z1438,Z2654,Z3969⟩,⟨Z548,Z1763,Z2992,Z4063⟩,⟨(R u18 Z891 18),Z2021,Z3493,(R u18 Z891 18)⟩,⟨Z1200,Z2236,Z3792,Z1200⟩⟩,⟨⟨(R Z298 u66 66),Z1500,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3987⟩,⟨Z632,Z1799,Z3111,Z4091⟩,⟨Z950,Z2063,Z3589,Z950⟩,⟨Z1247,Z2270,Z3868,Z1247⟩⟩,⟨⟨Z349,Z1547,Z2805,(R Z4023 u23 23)⟩,⟨Z724,(R u117 (R u109 Z1886 109) 117),(R u110 Z3220 110),Z4122⟩,⟨(R (R Z1046 u23 23) u53 53),(R u34 Z2132 34),Z3665,(R (R Z1046 u23 23) u53 53)⟩,⟨(R u18 Z1306 18),(R u110 Z2381 110),Z3916,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1399,(R (R Z2615 u55 55) u59 59),Z3947⟩,⟨Z516,(R u34 (R u1 Z1666 1) 34),(R u61 Z2931 61),Z4048⟩,⟨(R u80 Z821 80),(R (R Z1984 u47 47) u55 55),Z3439,Z4164⟩,⟨(R u82 Z1121 82),(R (R Z2221 u111 111) u123 123),Z3761,(R u82 Z1121 82)⟩⟩,⟨⟨Z194,Z1447,Z2681,Z3974⟩,⟨Z564,Z1778,Z2998,Z4068⟩,⟨(R u82 Z906 82),Z2041,Z3500,(R u82 Z906 82)⟩,⟨Z1218,Z2250,Z3829,Z1218⟩⟩,⟨⟨Z315,Z1504,Z2767,Z3995⟩,⟨(R u109 Z653 109),(R u98 Z1827 98),(R (R Z3119 u123 123) u128 128),Z4101⟩,⟨Z962,(R Z2089 u45 45),Z3616,Z962⟩,⟨Z1268,(R u110 (R u109 Z2309 109) 110),Z3875,Z1268⟩⟩,⟨⟨Z406,(R u127 (R u95 Z1589 95) 127),(R (R Z2880 u55 55) u64 64),(R Z4028 u23 23)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u117 (R u109 Z1898 109) 117),Z3317,Z4138⟩,⟨(R u117 Z1064 117),(R u110 (R u98 Z2154 98) 110),Z3684,(R u117 Z1064 117)⟩,⟨(R u82 Z1323 82),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z3923,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1407,Z2623,Z3959⟩,⟨Z524,(R u34 (R Z1729 u2 2) 34),(R (R Z2960 u123 123) u125 125),Z4053⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2009 u111 111) u119 119),Z3462,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u95 Z1166 95),Z2226,Z3765,(R u95 Z1166 95)⟩⟩,⟨⟨(R u1 Z207 1),(R u61 Z1466 61),Z2692,Z3979⟩,⟨(R u80 Z608 80),Z1782,Z3015,Z4073⟩,⟨(R u82 Z912 82),Z2045,Z3560,(R u82 Z912 82)⟩,⟨Z1225,Z2256,Z3849,Z1225⟩⟩,⟨⟨Z333,Z1514,(R u117 Z2782 117),Z4013⟩,⟨(R u109 Z660 109),(R u98 Z1839 98),(R u63 (R u61 Z3125 61) 63),Z4110⟩,⟨(R u18 Z981 18),(R u109 Z2096 109),Z3620,(R u18 Z981 18)⟩,⟨Z1280,(R u110 (R u109 Z2357 109) 110),Z3901,Z1280⟩⟩,⟨⟨(R u1 Z424 1),(R u127 (R u95 Z1597 95) 127),Z2897,(R Z4033 u23 23)⟩,⟨(R u95 Z764 95),(R u34 Z1918 34),Z3325,Z4147⟩,⟨Z1076,Z2174,Z3703,Z1076⟩,⟨Z1341,(R Z2513 u53 53),Z3928,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u95 Z1368 95),(R u34 (R u18 Z2561 18) 34),Z3938⟩,⟨(R u65 Z447 65),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z2909 u119 119) u128 128),Z4039⟩,⟨(R u80 Z810 80),(R u110 (R u98 Z1948 98) 110),Z3337,Z4152⟩,⟨(R u82 Z1103 82),(R (R Z2195 u47 47) u59 59),Z3721,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1430,(R (R Z2646 u119 119) u123 123),Z3965⟩,⟨Z542,(R u98 Z1742 98),Z2969,Z4059⟩,⟨(R u82 (R u65 Z862 65) 82),Z2016,Z3488,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1196,Z2231,Z3787,Z1196⟩⟩,⟨⟨(R u65 Z237 65),(R u95 Z1487 95),(R u117 Z2732 117),Z3984⟩,⟨Z620,(R Z1794 u97 97),(R (R Z3093 u59 59) u64 64),Z4079⟩,⟨Z937,Z2056,Z3577,Z937⟩,⟨Z1235,Z2265,Z3863,Z1235⟩⟩,⟨⟨Z344,Z1539,Z2793,(R Z4019 u23 23)⟩,⟨(R (R Z694 u16 16) u46 46),(R (R Z1877 u45 45) u53 53),(R u61 Z3182 61),Z4116⟩,⟨(R u82 Z1007 82),(R u109 Z2109 109),Z3641,(R u82 Z1007 82)⟩,⟨(R u18 Z1302 18),(R u110 (R u109 Z2363 109) 110),Z3909,(R u18 Z1302 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1394,(R u98 (R u82 Z2587 82) 98),Z3944⟩,⟨Z478,(R u95 Z1637 95),(R u61 Z2918 61),Z4044⟩,⟨(R u80 Z816 80),(R (R Z1979 u47 47) u55 55),Z3359,Z4157⟩,⟨(R u82 Z1115 82),(R (R Z2217 u111 111) u123 123),Z3758,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z165 u2 2),Z1439,Z2678,Z3970⟩,⟨Z551,Z1765,Z2994,Z4064⟩,⟨(R u18 (R Z900 u2 2) 18),Z2025,Z3495,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1202,Z2240,Z3817,Z1202⟩⟩,⟨⟨Z300,Z1501,(R (R u117 Z2751 117) u125 125),Z3988⟩,⟨(R Z643 u45 45),(R u34 Z1810 34),Z3112,Z4095⟩,⟨Z952,Z2064,Z3613,Z952⟩,⟨Z1248,Z2271,Z3869,Z1248⟩⟩,⟨⟨Z352,(R u127 (R u95 Z1583 95) 127),Z2859,(R Z4025 u23 23)⟩,⟨Z735,(R u117 (R u109 Z1892 109) 117),(R u110 Z3222 110),Z4123⟩,⟨(R u117 Z1053 117),(R u98 Z2145 98),Z3670,(R u117 Z1053 117)⟩,⟨Z1311,Z2435,Z3917,Z1311⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1400,(R (R Z2616 u55 55) u59 59),Z3950⟩,⟨Z518,(R u34 (R u1 Z1668 1) 34),Z2946,Z4049⟩,⟨(R u80 Z822 80),Z1985,Z3445,Z4165⟩,⟨(R u95 Z1157 95),(R (R Z2222 u111 111) u123 123),Z3762,(R u95 Z1157 95)⟩⟩,⟨⟨(R u1 Z195 1),Z1453,Z2682,Z3975⟩,⟨(R Z586 u16 16),Z1779,Z3001,Z4070⟩,⟨(R u82 Z907 82),Z2042,Z3501,(R u82 Z907 82)⟩,⟨Z1222,Z2252,Z3830,Z1222⟩⟩,⟨⟨Z318,Z1510,Z2768,Z4004⟩,⟨(R u109 Z654 109),(R u98 Z1828 98),(R (R Z3120 u123 123) u128 128),Z4103⟩,⟨Z963,(R u109 Z2091 109),Z3617,Z963⟩,⟨Z1271,(R u110 (R u109 Z2311 109) 110),Z3881,Z1271⟩⟩,⟨⟨(R u1 Z411 1),(R u127 (R u95 Z1592 95) 127),(R (R Z2881 u55 55) u64 64),(R Z4030 u23 23)⟩,⟨(R (R Z750 u31 31) u47 47),Z1905,Z3318,Z4139⟩,⟨(R u117 Z1065 117),(R u98 Z2157 98),Z3686,(R u117 Z1065 117)⟩,⟨(R u82 Z1325 82),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3924,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1412,Z2636,Z3960⟩,⟨Z525,(R u98 Z1735 98),(R (R Z2961 u123 123) u125 125),Z4054⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2010 u111 111) u119 119),Z3463,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1167,Z2227,Z3769,Z1167⟩⟩,⟨⟨(R u65 Z227 65),(R Z1468 u31 31),Z2693,Z3980⟩,⟨(R u80 Z609 80),Z1789,Z3016,Z4075⟩,⟨(R u82 Z914 82),Z2047,Z3561,(R u82 Z914 82)⟩,⟨Z1226,Z2257,Z3854,Z1226⟩⟩,⟨⟨Z334,Z1515,(R u117 Z2783 117),Z4015⟩,⟨(R u109 Z663 109),(R u98 Z1841 98),(R u63 (R u61 Z3128 61) 63),Z4111⟩,⟨(R u18 Z982 18),Z2100,Z3632,(R u18 Z982 18)⟩,⟨Z1282,(R u110 (R u109 Z2358 109) 110),Z3902,Z1282⟩⟩,⟨⟨(R u1 Z426 1),(R u127 (R u95 Z1598 95) 127),Z2898,Z4034⟩,⟨(R u95 Z767 95),(R u98 Z1932 98),Z3327,Z4148⟩,⟨(R u18 Z1082 18),Z2179,Z3704,(R u18 Z1082 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u117 Z2525 117),Z3929,(R (R Z1363 u31 31) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
