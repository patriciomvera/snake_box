import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 10603487262) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 6912548903) (lf 120410416439435) (lf 66528306159669)) (node (node (lf 43432789794827) (lf 15704342595) (lf 43432789794827) (lf 43432789794827)) (lf 401453) (lf 120410953375891) (lf 3514795)) (node (lf 84023517546404981246148614) (lf 8120639543) (lf 51133398294557) (lf 3342667)) (node (lf 33537319477275) (lf 4094107697) (lf 136905372803303) (lf 3539321))) (node (node (node (lf 13355835527) (lf 12215148598) (lf 13355835527) (lf 13355835527)) (lf 7046897705) (lf 1810637) (lf 1135043461982863540)) (node (node (lf 1187857) (lf 128657222615126) (lf 1187857) (lf 1187857)) (lf 92484965266054652776169490) (lf 16443482325) (lf 3490079)) (node (lf 7895918115861830975622) (lf 1531963) (lf 16980353237) (lf 3539287)) (node (lf 10551960966121102950414) (lf 827477) (lf 1630361895557480490) (lf 86871082516496))) (node (node (node (lf 5033287691) (lf 16241279011) (lf 5033287691) (lf 5033287691)) (lf 90068884532266470469812234) (lf 13893214353) (lf 16712007864)) (node (node (lf 12013707411) (lf 16643981413) (lf 12013707411) (lf 12013707411)) (lf 7852171315) (lf 118211661586583) (lf 3522863)) (node (lf 17044376608787) (lf 12550758555) (lf 1859683) (lf 3457383)) (node (lf 2214830097) (lf 118210990497927) (lf 132507057873101) (lf 86871619387416))) (node (node (node (lf 112709673787531) (lf 138550679928886) (lf 112709673787531) (lf 112709673787531)) (lf 15906218155) (lf 50033618231379) (lf 25636634718)) (node (node (lf 1237015) (lf 138555109113976) (lf 1237015) (lf 1237015)) (lf 1396146674501828646) (lf 52233044189267) (lf 3277117)) (node (lf 87421711769747) (lf 103916399665309) (lf 1612345848116297798) (lf 3342701)) (node (lf 417827) (lf 1646729) (lf 63228563054643) (lf 86871887822876)))) (node (node (node (node (lf 1204363) (lf 10603749406) (lf 1204363) (lf 1204363)) (lf 6912532487) (lf 981897982156300426) (lf 68727597867061)) (node (node (lf 5301723143) (lf 117661569302606) (lf 5301723143) (lf 5301723143)) (lf 3288670225) (lf 1089988771796639890) (lf 3244301)) (node (lf 87421443301511) (lf 8120639541) (lf 68725718491165) (lf 3457359)) (node (lf 103914654638235) (lf 3825606689) (lf 136904835915945) (lf 3391869))) (node (node (node (lf 9740205152083657170950) (lf 13825064995) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15637749927) (lf 1695823) (lf 2039929)) (node (node (lf 10035244966473436872712) (lf 138552827412566) (lf 10035244966473436872712) (lf 10035244966473436872712)) (lf 133602945179827) (lf 1761367) (lf 3260709)) (node (lf 1253401) (lf 32439015923739) (lf 16980353181) (lf 3473755)) (node (lf 10805829783) (lf 1745101) (lf 129207851638955) (lf 102264245534736))) (node (node (node (lf 13624254603) (lf 16912449571) (lf 13624254603) (lf 13624254603)) (lf 837764100167843978) (lf 1974479) (lf 14020102025498824900700)) (node (node (lf 14161207443) (lf 133056342933606) (lf 14161207443) (lf 14161207443)) (lf 12685058227) (lf 118211594469526) (lf 3359031)) (node (lf 32437539397643) (lf 4094124085) (lf 106994141370980030466244642) (lf 3211625)) (node (lf 10805829789) (lf 127007486173319) (lf 130307900154029) (lf 102264782405656))) (node (node (node (lf 918828891648401546) (lf 119859250413626) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906349229) (lf 63228026216531) (lf 3162371)) (node (lf 30238650343447) (lf 12416639155) (lf 12765570287955625000986) (lf 3440961)) (node (lf 120407060603019) (lf 139100906021021) (lf 128108608643271) (lf 3391859)) (node (lf 1466531) (lf 58829174317131) (lf 1666395090623021106) (lf 102265050841116)))) (node (node (node (node (lf 1543626759) (lf 10604027934) (lf 1543626759) (lf 1543626759)) (lf 127005875298439) (lf 6241755211) (lf 136905641320629)) (node (node (lf 113809185431687) (lf 128656685744206) (lf 113809185431687) (lf 113809185431687)) (lf 1466419) (lf 5973385299) (lf 3227925)) (node (lf 118207768879239) (lf 136901614297269) (lf 14832853197) (lf 3277139)) (node (lf 8117288054694580748428) (lf 1441222253529661472) (lf 1080992019110232232) (lf 3383707))) (node (node (node (lf 110511187435657) (lf 14630469667) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034123400) (lf 1504253957890457670) (lf 13872528070710125199448)) (node (node (lf 1812127763) (lf 16107913306) (lf 1812127763) (lf 1812127763)) (lf 133602945163411) (lf 52232775720983) (lf 3309863)) (node (lf 101715631349909) (lf 1414162721943142426) (lf 6376087639) (lf 3514795)) (node (lf 18144022470681) (lf 56630151028807) (lf 129207784521898) (lf 9664503824))) (node (node (node (lf 11476885643) (lf 117659958689846) (lf 11476885643) (lf 11476885643)) (lf 7315234859) (lf 1679505) (lf 139104664527069)) (node (node (lf 7748434236364146507923) (lf 133056611369066) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443187381) (lf 48934106603545) (lf 3506487)) (node (lf 50029859659795) (lf 68723570860085) (lf 133056612294818) (lf 3391851)) (node (lf 88521223381137) (lf 1035945575462789254) (lf 1080994218401956012) (lf 119856968712216))) (node (node (node (lf 43431850270731) (lf 16107651130) (lf 43431850270731) (lf 43431850270731)) (lf 3288686607) (lf 102158438020455122562727954) (lf 3260675)) (node (lf 47832447000599) (lf 12282388631) (lf 121510733439131) (lf 3547567)) (node (lf 102815008776331) (lf 1135011022429913260) (lf 127558852591782) (lf 3539315)) (node (lf 1417379) (lf 58829174300683) (lf 133605898215603) (lf 119857237147676)))) (node (node (node (node (lf 4764917767) (lf 133051511095326) (lf 4764917767) (lf 4764917767)) (lf 3825541159) (lf 1679563) (lf 139104933028053)) (node (node (lf 711647915559436422) (lf 138552290541646) (lf 711647915559436422) (lf 711647915559436422)) (lf 63225475784723) (lf 7852433429) (lf 3359007)) (node (lf 118208171532423) (lf 136901614280857) (lf 121510733455517) (lf 3408215)) (node (lf 1302559) (lf 680003) (lf 59930564976683) (lf 3506559))) (node (node (node (lf 1006739467) (lf 15436374118) (lf 1006739467) (lf 1006739467)) (lf 58827831877675) (lf 13893198023) (lf 136905641238713)) (node (node (lf 5570256915) (lf 15435874405) (lf 5570256915) (lf 5570256915)) (lf 8929061900174174208146) (lf 12617996333166656897094) (lf 3359023)) (node (lf 828746454143238280) (lf 103916399648923) (lf 6376054815) (lf 3342691)) (node (lf 2214846489) (lf 98530627489893313900199942) (lf 59930564993069) (lf 133050571571216))) (node (node (node (lf 15944059559947) (lf 128655075131446) (lf 15944059559947) (lf 15944059559947)) (lf 7315234829) (lf 16174882961) (lf 139104597278908)) (node (node (lf 117108525703317) (lf 16644964472) (lf 117108525703317) (lf 117108525703317)) (lf 31339772796967) (lf 66526426865689) (lf 3440955)) (node (lf 50031738707987) (lf 4094009373) (lf 958565) (lf 3539307)) (node (lf 725166411895472272) (lf 7047159881) (lf 132506990739632) (lf 16107372568))) (node (node (node (lf 2080514063) (lf 13825065027) (lf 2080514063) (lf 2080514063)) (lf 166029477363726) (lf 133605361361107) (lf 3350935)) (node (lf 30238650327047) (lf 1515577) (lf 120960977617050) (lf 3293509)) (node (lf 120409073868939) (lf 1532087) (lf 66527500754985) (lf 3252619)) (node (lf 1482925) (lf 129207314784459) (lf 1099011914909499570) (lf 16107405340))))) (node (node (node (node (node (lf 1138823) (lf 10940039198) (lf 1138823) (lf 1138823)) (lf 56628540153895) (lf 129206509461643) (lf 68727329415253)) (node (node (lf 5301723147) (lf 1966147) (lf 5301723147) (lf 5301723147)) (lf 401449) (lf 133605092909203) (lf 3547567)) (node (lf 87421443301523) (lf 66524279136297) (lf 68725718605901) (lf 3359055)) (node (lf 51129505521691) (lf 4094107681) (lf 132506789404873) (lf 3187075))) (node (node (node (lf 11208417415) (lf 12482723875) (lf 11208417415) (lf 11208417415)) (lf 7046766601) (lf 1941709) (lf 1117027414004367540)) (node (node (lf 26939175854093) (lf 16107880534) (lf 26939175854093) (lf 26939175854093)) (lf 92487031301390908245950482) (lf 14832803989) (lf 3522847)) (node (lf 7896026205551489900690) (lf 33539064487979) (lf 14832803997) (lf 3178841)) (node (lf 10551960965571011592206) (lf 11953940565911115726914) (lf 130307900334283) (lf 9663963152))) (node (node (node (lf 2885902347) (lf 16241680498) (lf 2885902347) (lf 2885902347)) (lf 129205167038635) (lf 1695945) (lf 136905574121656)) (node (node (lf 14161191059) (lf 16912449637) (lf 14161191059) (lf 14161191059)) (lf 4094107701) (lf 14430126278) (lf 3162419)) (node (lf 17044376608779) (lf 102816351084699) (lf 63229100089443) (lf 3506535)) (node (lf 2214797329) (lf 127007083520135) (lf 132507057873069) (lf 10200834072))) (node (node (node (lf 95118293049483) (lf 12482797626) (lf 95118293049483) (lf 95118293049483)) (lf 12685025453) (lf 63227757764691) (lf 8658067577)) (node (lf 30238247673875) (lf 1396146674501828630) (lf 51133398212635) (lf 3350935)) (node (lf 120407194837147) (lf 139100906021045) (lf 1612345848116297766) (lf 3285391)) (node (lf 811043) (lf 15638012041) (lf 1666395641519816786) (lf 10469269532)))) (node (node (node (node (lf 1335435) (lf 113260301500446) (lf 1335435) (lf 1335435)) (lf 88859811120682653817520134) (lf 1053955576194228362) (lf 112434676557187076642734132)) (node (node (lf 5301854223) (lf 119860592590926) (lf 5301854223) (lf 5301854223)) (lf 132503030833297) (lf 1089990970819895442) (lf 3211535)) (node (lf 100615985504407) (lf 3825541145) (lf 12839352759550854397980) (lf 3490127)) (node (lf 103914386186389) (lf 1441184869865881632) (lf 136905372803273) (lf 3416479))) (node (node (node (lf 84122371432583) (lf 13825761358) (lf 84122371432583) (lf 84122371432583)) (lf 12416589993) (lf 43435743043599) (lf 70926621122649)) (node (node (lf 10035244966473436856328) (lf 14630559834) (lf 10035244966473436856328) (lf 10035244966473436856328)) (lf 133603213615283) (lf 52232775721043) (lf 3309861)) (node (lf 48929945346057) (lf 1414163272303001642) (lf 139103053717661) (lf 3490139)) (node (lf 10671579287) (lf 14228750536) (lf 129758144512202) (lf 113259361976336))) (node (node (node (lf 10403045515) (lf 102266795671606) (lf 10403045515) (lf 10403045515)) (lf 1417261) (lf 1695889) (lf 14020102025498824900668)) (node (node (lf 12013756563) (lf 136354877866086) (lf 12013756563) (lf 12013756563)) (lf 16443154611) (lf 14430027926) (lf 3408183)) (node (lf 50029725442059) (lf 4094124077) (lf 133606435250403) (lf 3309929)) (node (lf 88521357598865) (lf 127008023044231) (lf 139104396091597) (lf 10201096216))) (node (node (node (lf 918828892453732493) (lf 12483076154) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906218125) (lf 50033618214931) (lf 3187075)) (node (lf 47830836387863) (lf 101717107957927) (lf 12765570287955624935450) (lf 3473729)) (node (lf 120409073885339) (lf 139100905971869) (lf 127558852821190) (lf 3424627)) (node (lf 1859747) (lf 58829979623499) (lf 134706483716307) (lf 10469531676)))) (node (node (node (node (lf 2617368583) (lf 126454441230366) (lf 2617368583) (lf 2617368583)) (lf 819747502366670982) (lf 7315497035) (lf 139104664576213)) (node (node (lf 113810124972175) (lf 16107814990) (lf 113810124972175) (lf 113810124972175)) (lf 32439284441139) (lf 6241820755) (lf 3211543)) (node (lf 118209782161559) (lf 101717107875993) (lf 16980353243) (lf 3293523)) (node (lf 8117414157133615939732) (lf 1441222253261226016) (lf 1117020816129196200) (lf 3408255))) (node (node (node (lf 110512261243017) (lf 14631067738) (lf 110512261243017) (lf 110512261243017)) (lf 1400875) (lf 1504253957890457614) (lf 13872528070710125199416)) (node (node (lf 3422740499) (lf 133055537627226) (lf 3422740499) (lf 3422740499)) (lf 133603213598867) (lf 48934106488855) (lf 3162411)) (node (lf 6789122479188201341064) (lf 12685107379) (lf 6376087631) (lf 3162467)) (node (lf 18144022470673) (lf 56630687948871) (lf 1941613) (lf 126453501706256))) (node (node (node (lf 13624369291) (lf 119858981978166) (lf 13624369291) (lf 13624369291)) (lf 4094042157) (lf 16174915729) (lf 139104127525053)) (node (node (lf 10182981059645284720658) (lf 136355146301546) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 16443220149) (lf 66526426882121) (lf 3522871)) (node (lf 32437673615371) (lf 68723570860061) (lf 827491) (lf 3441003)) (node (lf 10805813401) (lf 1646665) (lf 1135037413930401964) (lf 10201374744))) (node (node (node (lf 17043571204103) (lf 133053390143546) (lf 17043571204103) (lf 17043571204103)) (lf 3288653839) (lf 120410953392339) (lf 3285391)) (node (lf 30238650327059) (lf 100617327796375) (lf 121510733373595) (lf 3178821)) (node (lf 120407194820747) (lf 1135011022429913244) (lf 127008761233574) (lf 3277173)) (node (lf 1482915) (lf 99739700883462732043010058) (lf 134156727894226) (lf 10469810204)))) (node (node (node (node (lf 11208302727) (lf 136350046027806) (lf 11208302727) (lf 11208302727)) (lf 7046766631) (lf 14832738507) (lf 139104933028021)) (node (node (lf 927820697673220230) (lf 119861129461846) (lf 927820697673220230) (lf 927820697673220230)) (lf 32439284424723) (lf 14832804051) (lf 3408159)) (node (lf 118209782210711) (lf 136901614182553) (lf 139103053766861) (lf 3424599)) (node (lf 17044242358287) (lf 811075) (lf 1630362445917470794) (lf 3539327))) (node (node (node (lf 2885787659) (lf 15704342563) (lf 2885787659) (lf 2885787659)) (lf 3959775243) (lf 113813011087502) (lf 16712106216)) (node (node (lf 5570453523) (lf 15704342629) (lf 5570453523) (lf 5570453523)) (lf 1482805) (lf 12617996333166656897046) (lf 3408175)) (node (lf 828750302635278472) (lf 103916399583387) (lf 6375989279) (lf 3359079)) (node (lf 2214846481) (lf 118211393167559) (lf 13429720636300764741676) (lf 136349106503696))) (node (node (node (lf 42333143965709) (lf 16107618358) (lf 42333143965709) (lf 42333143965709)) (lf 11879686315) (lf 1974417) (lf 139104060407996)) (node (node (lf 810733705035423890) (lf 16913399932) (lf 810733705035423890) (lf 810733705035423890)) (lf 31339772796951) (lf 66526426767385) (lf 3473723)) (node (lf 50031738707979) (lf 8389107757) (lf 1892455) (lf 3178861)) (node (lf 1335331) (lf 1646791) (lf 1990771) (lf 133051108442136))) (node (node (node (lf 43432789811215) (lf 14362001475) (lf 43432789811215) (lf 43432789811215)) (lf 166029477330958) (lf 120410819158163) (lf 3416479)) (node (lf 47830836371463) (lf 3825655861) (lf 120960977551514) (lf 3342661)) (node (lf 6862900449933387776138) (lf 1532063) (lf 57731273269289) (lf 3375481)) (node (lf 98967590600866) (lf 120410282221707) (lf 133605831098546) (lf 133051376877596))))) (node (node (node (node (node (lf 1204359) (lf 100066161770526) (lf 1204359) (lf 1204359)) (lf 3691307015) (lf 129207314768011) (lf 68727329415221)) (node (node (lf 2080497671) (lf 16241279043) (lf 2080497671) (lf 2080497671)) (lf 401425) (lf 133605361344659) (lf 3383707)) (node (lf 100615582834835) (lf 66524279136281) (lf 51133398229021) (lf 3408207)) (node (lf 85837127663781805736280084) (lf 4094042145) (lf 132506789404841) (lf 3219847))) (node (node (node (lf 13355901063) (lf 12483584058) (lf 13355901063) (lf 13355901063)) (lf 11879653543) (lf 1679501) (lf 1135041812513849524)) (node (node (lf 82208726765350394861289480) (lf 133055269191766) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 92487031319405306755432466) (lf 16443416725) (lf 3178789)) (node (lf 7896026205551489900678) (lf 33539064487963) (lf 16980353229) (lf 3359067)) (node (lf 88521357615255) (lf 1679561) (lf 130307900334251) (lf 10939924496))) (node (node (node (lf 5033385995) (lf 16643981347) (lf 5033385995) (lf 5033385995)) (lf 129204227498123) (lf 16174932169) (lf 2072701)) (node (node (lf 10403111059) (lf 128658296356966) (lf 10403111059) (lf 10403111059)) (lf 7852204085) (lf 118211594469526) (lf 3277107)) (node (lf 32437673631771) (lf 846779546229620890) (lf 106993846205060452603936802) (lf 3539303)) (node (lf 88521357631641) (lf 127008023109831) (lf 139104127639757) (lf 10939990040))) (node (node (node (lf 95118293082253) (lf 113262180548666) (lf 95118293082253) (lf 95118293082253)) (lf 11879686285) (lf 63228026200147) (lf 1056893)) (node (lf 47830433718291) (lf 1396146674501730326) (lf 52232909840411) (lf 3375425)) (node (lf 120407060603027) (lf 103916399599773) (lf 1612345848116068390) (lf 3482023)) (node (lf 1368227) (lf 1663051) (lf 1666395641519816754) (lf 10940022812)))) (node (node (node (node (lf 1335443) (lf 117658348077086) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 1053962173263995018) (lf 139104933028083)) (node (node (lf 81605370651179753903570950) (lf 13825253454) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 132503030800529) (lf 1089990970954113170) (lf 3457297)) (node (lf 118208171548823) (lf 8120639529) (lf 12839492372788570325020) (lf 3539279)) (node (lf 121506572230805) (lf 1441222253529727024) (lf 136905372803241) (lf 3539325))) (node (node (node (lf 92918464454791) (lf 14362001443) (lf 92918464454791) (lf 92918464454791)) (lf 15637881001) (lf 52232104534031) (lf 66528305946681)) (node (node (lf 9731940489) (lf 126458467762266) (lf 9731940489) (lf 9731940489)) (lf 102816619585683) (lf 48934106587207) (lf 3326245)) (node (lf 48932092846103) (lf 1414163272303001626) (lf 139103053652125) (lf 3244381)) (node (lf 720663361889681550) (lf 1630279) (lf 129758144512170) (lf 117657408552976))) (node (node (node (lf 11476787339) (lf 12214362166) (lf 11476787339) (lf 11476787339)) (lf 3288703019) (lf 16174932113) (lf 14020102025498824769596)) (node (node (lf 14161240211) (lf 138553901154406) (lf 14161240211) (lf 14161240211)) (lf 12685090997) (lf 118211594469526) (lf 3424567)) (node (lf 50031738724379) (lf 4094124061) (lf 128658297348258) (lf 3342697)) (node (lf 10805829785) (lf 963883583378350214) (lf 139104396091565) (lf 113259898847256))) (node (node (node (lf 1171471) (lf 126456320278586) (lf 1171471) (lf 1171471)) (lf 8707709976289488486540) (lf 63227757748243) (lf 3195139)) (node (lf 30238247673863) (lf 12416639143) (lf 12765570287405265141786) (lf 3506497)) (node (lf 102815008776339) (lf 139100905906333) (lf 127558852821158) (lf 3473779)) (node (lf 10773348927599370633250) (lf 58829979639883) (lf 134706483716275) (lf 113260167282716)))) (node (node (node (node (lf 4764852231) (lf 128653464518686) (lf 4764852231) (lf 4764852231)) (lf 1384489) (lf 7315628109) (lf 139104664576181)) (node (node (lf 113810124955787) (lf 133054732320846) (lf 113810124955787) (lf 113810124955787)) (lf 63225610018867) (lf 7852433491) (lf 3244315)) (node (lf 118208171532435) (lf 136901614297257) (lf 14832853149) (lf 3342675)) (node (lf 8117414157133615939724) (lf 581699) (lf 1117024664621220008) (lf 3441023))) (node (node (node (lf 900812294115631238) (lf 1335397) (lf 900812294115631238) (lf 900812294115631238)) (lf 3959791659) (lf 1504253957890424846) (lf 13872528070710125068344)) (node (node (lf 5570224147) (lf 136354072559706) (lf 5570224147) (lf 5570224147)) (lf 6863008549520194945170) (lf 52232641470487) (lf 3244331)) (node (lf 720660063086346376) (lf 12685107371) (lf 6376087583) (lf 3260771)) (node (lf 2214846493) (lf 47834057990151) (lf 68726792478797) (lf 128652524994576))) (node (node (node (lf 13624500363) (lf 12214640694) (lf 13624500363) (lf 13624500363)) (lf 7315267629) (lf 1974473) (lf 139104597410012)) (node (node (lf 86321931657363) (lf 138554169589866) (lf 86321931657363) (lf 86321931657363)) (lf 16443154581) (lf 48934106505241) (lf 3359035)) (node (lf 50029859659787) (lf 4094074909) (lf 860261) (lf 3457387)) (node (lf 10805813393) (lf 5973286983) (lf 1135039063399170220) (lf 126454038577176))) (node (node (node (lf 1140973575) (lf 136351925076026) (lf 1140973575) (lf 1140973575)) (lf 2886000655) (lf 133605092925651) (lf 3293443)) (node (lf 47830836371475) (lf 12282290327) (lf 120960977617098) (lf 3195205)) (node (lf 120409073901723) (lf 1135011022429847708) (lf 1908841) (lf 3309941)) (node (lf 1417385) (lf 120410416455883) (lf 134156727894194) (lf 126454307012636)))) (node (node (node (node (lf 10134610055) (lf 138549069316126) (lf 10134610055) (lf 10134610055)) (lf 3825606697) (lf 15906480331) (lf 136905641074869)) (node (node (lf 927828394321764490) (lf 14362124374) (lf 927828394321764490) (lf 927828394321764490)) (lf 63225878470707) (lf 16443416787) (lf 3440927)) (node (lf 118209782145159) (lf 833265998702641304) (lf 121510733389981) (lf 3473751)) (node (lf 10551960966121102983190) (lf 630857) (lf 1630362445917470762) (lf 83572547584016))) (node (node (node (lf 1812062219) (lf 1966115) (lf 1812062219) (lf 1812062219)) (lf 7181131819) (lf 1695949) (lf 136905574121656)) (node (node (lf 10134659219) (lf 1966181) (lf 10134659219) (lf 10134659219)) (lf 3825639475) (lf 12617996333166656798742) (lf 3440943)) (node (lf 828750302635262088) (lf 12550824107) (lf 1810593) (lf 3408231)) (node (lf 18143888220177) (lf 127007486189767) (lf 13429788191944442740780) (lf 138548129792016))) (node (node (node (lf 9887797121270329483274) (lf 133053121708086) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 12684992683) (lf 1080977173958426768) (lf 1139544861982818492)) (node (node (lf 954862087250813074) (lf 136355683172466) (lf 954862087250813074) (lf 954862087250813074)) (lf 31339772698647) (lf 12691900403601361141784) (lf 3506491)) (node (lf 85232590831888008332066826) (lf 8389107741) (lf 57731273482279) (lf 3244397)) (node (lf 319523) (lf 15638012103) (lf 64329148555315) (lf 136349643374616))) (node (node (node (lf 5301739535) (lf 14630469699) (lf 5301739535) (lf 5301739535)) (lf 166029074677774) (lf 133604958691475) (lf 3449251)) (node (lf 47832447049751) (lf 3825655849) (lf 120410617757850) (lf 3211591)) (node (lf 8043618172539877081226) (lf 1499295) (lf 13282128667113555558440) (lf 3424633)) (node (lf 1368103) (lf 129206375243915) (lf 2007157) (lf 136349911810076))))) (node (node (node (node (node (lf 1335431) (lf 102265185058846) (lf 1335431) (lf 1335431)) (lf 6912663591) (lf 1053962173398221003) (lf 68727597867093)) (node (node (lf 43432789794823) (lf 16912449603) (lf 43432789794823) (lf 43432789794823)) (lf 3288702993) (lf 981902380739747986) (lf 3293449)) (node (lf 118207768879251) (lf 3825639449) (lf 68725718605853) (lf 3440975)) (node (lf 85837127663781805736280076) (lf 8657543217) (lf 136904835915977) (lf 3375485))) (node (node (node (lf 13356032135) (lf 1335363) (lf 13356032135) (lf 13356032135)) (lf 12416524455) (lf 15906611405) (lf 1135043461982617780)) (node (node (lf 10035244966473436872716) (lf 136353804124246) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 100617462112403) (lf 1098999269653364884) (lf 3227941)) (node (lf 7896026205551422750854) (lf 33539064422427) (lf 14832738461) (lf 3391835)) (node (lf 10805829787) (lf 1745097) (lf 130307900137643) (lf 100065222246416))) (node (node (node (lf 9597722763) (lf 16644333688) (lf 9597722763) (lf 9597722763)) (lf 129205167022219) (lf 13893181585) (lf 68727329366077)) (node (node (lf 12013723795) (lf 16108011622) (lf 12013723795) (lf 12013723795)) (lf 12416622771) (lf 14430126230) (lf 3309875)) (node (lf 50029859676187) (lf 1548349) (lf 106994141352965631956762658) (lf 3178857)) (node (lf 88521357631633) (lf 118211393151111) (lf 139104127639725) (lf 100065759117336))) (node (node (node (lf 112710479126669) (lf 117660227125306) (lf 112710479126669) (lf 112710479126669)) (lf 12684992653) (lf 63227623530515) (lf 1056889)) (node (lf 17044108140551) (lf 1396146124410372118) (lf 12765570287955625001034) (lf 3408193)) (node (lf 102814874558603) (lf 139100906021037) (lf 1612345298024710182) (lf 3359091)) (node (lf 1400995) (lf 50033081294923) (lf 1666395641519685682) (lf 100066027552796)))) (node (node (node (node (lf 89070240874630) (lf 119857371365406) (lf 89070240874630) (lf 89070240874630)) (lf 127004935774343) (lf 1679437) (lf 136905641320661)) (node (node (lf 113809185431691) (lf 126457662455886) (lf 113809185431691) (lf 113809185431691)) (lf 97318323159184) (lf 1744981) (lf 3522833)) (node (lf 100615582834823) (lf 8120639513) (lf 14832853205) (lf 3162451)) (node (lf 6936696433977169445004) (lf 1441222253529727008) (lf 132506789159081) (lf 3359103))) (node (node (node (lf 92919001391241) (lf 14362632278) (lf 92919001391241) (lf 92919001391241)) (lf 15637749897) (lf 52232104501263) (lf 70926621024345)) (node (node (lf 1204243) (lf 128657491050586) (lf 1204243) (lf 1204243)) (lf 133603213631667) (lf 48934106587159) (lf 3162407)) (node (lf 101715631349911) (lf 1414163272302936090) (lf 9298154428528259072156) (lf 3318163)) (node (lf 1318945) (lf 47834058006599) (lf 129758144315562) (lf 119856431841296))) (node (node (node (lf 13624270987) (lf 113261912113206) (lf 13624270987) (lf 13624270987)) (lf 4094009387) (lf 1974477) (lf 14020102025498287898684)) (node (node (lf 14161436819) (lf 16108044394) (lf 14161436819) (lf 14161436819)) (lf 12416622741) (lf 66526426882133) (lf 3473719)) (node (lf 32437673615379) (lf 8389107771) (lf 133056343859362) (lf 3359083)) (node (lf 10805829777) (lf 1035941177416278150) (lf 139104127393965) (lf 117657945423896))) (node (node (node (lf 17043571204107) (lf 128655343566906) (lf 17043571204107) (lf 17043571204107)) (lf 3288686631) (lf 102157552558725185994768402) (lf 3227907)) (node (lf 47830433718279) (lf 12282388647) (lf 121510733439179) (lf 3522881)) (node (lf 120407194820755) (lf 851282596235411612) (lf 1044962122311188646) (lf 3506547)) (node (lf 1384611) (lf 50033081278475) (lf 134706483585203) (lf 117658213859356)))) (node (node (node (node (lf 2617434119) (lf 16107421726) (lf 2617434119) (lf 2617434119)) (lf 3288670247) (lf 7315496973) (lf 134706483601589)) (node (node (lf 113810124955783) (lf 136353267253326) (lf 113810124955783) (lf 113810124955783)) (lf 63225878454323) (lf 7852499029) (lf 3375389)) (node (lf 118209782145171) (lf 136901614297241) (lf 139103053766869) (lf 3359063)) (node (lf 8117414155484147122316) (lf 614467) (lf 1925227) (lf 3473791))) (node (node (node (lf 1138699) (lf 15435874339) (lf 1138699) (lf 1138699)) (lf 7181017131) (lf 12322848423038629232654) (lf 13872528070709319761976)) (node (node (lf 3422773267) (lf 138553095848026) (lf 3422773267) (lf 3422773267)) (lf 8929061901273753084066) (lf 47834326425623) (lf 3309867)) (node (lf 828750302635278484) (lf 103916399648939) (lf 6376054863) (lf 3309923)) (node (lf 18144022437905) (lf 56630151012359) (lf 68726792478765) (lf 16107307024))) (node (node (node (lf 7453250302387237781643) (lf 126456051843126) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315365933) (lf 1646737) (lf 139104597409980)) (node (node (lf 99516339658901) (lf 16242311282) (lf 99516339658901) (lf 99516339658901)) (lf 1499191) (lf 66526426882073) (lf 3391803)) (node (lf 50031738740763) (lf 8389107765) (lf 893029) (lf 3506539)) (node (lf 10805780625) (lf 7047028807) (lf 16175177961) (lf 128653061865496))) (node (node (node (lf 43431850270727) (lf 138550948364346) (lf 43431850270727) (lf 43431850270727)) (lf 166029477363750) (lf 118211795902611) (lf 3326211)) (node (lf 47832446984211) (lf 828762948696850582) (lf 990912328639266970) (lf 3227973)) (node (lf 120409073868947) (lf 1135011022027194524) (lf 66527500755017) (lf 3342709)) (node (lf 1482921) (lf 129206509478091) (lf 134156727763122) (lf 128653330300956)))) (node (node (node (node (lf 11208351879) (lf 12214255651) (lf 11208351879) (lf 11208351879)) (lf 7046832169) (lf 13758980237) (lf 139104664330421)) (node (node (lf 927828394321764486) (lf 126458199326806) (lf 927828394321764486) (lf 927828394321764486)) (lf 63225610002451) (lf 14295916693) (lf 3473695)) (node (lf 6715326495144419672198) (lf 1116994424628740264) (lf 139103053766813) (lf 3490135)) (node (lf 10551960966121102983182) (lf 827469) (lf 1630362445917274154) (lf 85771570872336))) (node (node (node (lf 2885804043) (lf 1966243) (lf 2885804043) (lf 2885804043)) (lf 7181000715) (lf 16174932173) (lf 16712106168)) (node (node (lf 10403094675) (lf 16241279077) (lf 10403094675) (lf 10403094675)) (lf 4094074931) (lf 12617996332616565440534) (lf 3457327)) (node (lf 1269787) (lf 12550824091) (lf 1802400) (lf 3424615)) (node (lf 2214830105) (lf 127008023060679) (lf 139104396091627) (lf 85772107743256))) (node (node (node (lf 86321394720907) (lf 136351656640566) (lf 86321394720907) (lf 86321394720907)) (lf 11611234445) (lf 1728595) (lf 1056863)) (node (node (lf 954862087519248530) (lf 138554706460786) (lf 954862087519248530) (lf 954862087519248530)) (lf 30239992635415) (lf 1794139) (lf 3522875)) (node (lf 85232590957988797898440714) (lf 95509714816837451367415836) (lf 56631493189671) (lf 3309933)) (node (lf 352291) (lf 1908937) (lf 64329148424243) (lf 138548666662936))) (node (node (node (lf 2080497675) (lf 15435874371) (lf 2080497675) (lf 2080497675)) (lf 1450033) (lf 133605361377491) (lf 3482023)) (node (lf 47832446984199) (lf 3825655833) (lf 1810525) (lf 3342663)) (node (lf 1286173) (lf 12483739806) (lf 13282196222757233557544) (lf 3449251)) (node (lf 3691323431) (lf 129207314800843) (lf 68727597867123) (lf 138548935098396))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1582471c47f0985 0x158a472c3950736 0x10ea473c1dd03c6 0x1e4439d48e987b6) (w 0x1a663c886988e77 0x23b60ce88eb8dca 0x1b9235ec77f0d79 0x23ac1c848ef8f22)) (q (w 0x23ce0ab819c91e3 0x1a72377c6830ddd 0x1bb247ac73f0efe 0x1bb635083930d02) (w 0x1ba43bec77f0ef9 0x23e62a5856a91ef 0x198247dc7910d71 0x23fe34088fd8f32))) (q (q (w 0x240e0d089018d42 0x2416342878f0cc1 0x1e443bd49078ef6 0x1b563c886d49213) (w 0x7b437c872f0d55 0x241c31a490b8746 0x243e33f8740921b 0x23bc35c49118ace)) (q (w 0x242648486c88d73 0x1652489c3ff09e9 0x111c1d549158452 0x1a0c35149178882) (w 0x246610382768d47 0x1e6a48dc5eb0b55 0x1a7a48ec6610d06 0x1fe248fc6bf0eca)))) (q (q (q (w 0x4442654921869a 0x24960ab819e9247 0x3a493c23d04f1 0x1b0a494c1e90566) (w 0xa8c35286c38f06 0xc04170492b83da 0x24be1a7838c925b 0xeaa498c3db0995)) (q (w 0x24ce1ed83cf087e 0xad249ac91f033d 0x1b543724937858e 0x24ee1c7832b1273) (w 0x1a2634487790d21 0xe8c39687790ded 0x16fc2d5450b8a16 0xe4447581a08d23))) (q (q (w 0x24fe0868134927b 0x1c224a0c6850f0d 0x199440e49438eca 0x1c2e398870a928b) (w 0x1b9a33ec67d0d99 0x203a4a3c7890f16 0x1e4439249498a62 0x252e34086dc8e4b)) (q (w 0x1a6c4a6c78b0dad 0x252e4a5872a929f 0x1e1a419c833001d 0x209400749518e4a) (w 0x254e22183aa904b 0x14fc4aac5250a42 0x2566288895292af 0x1b4a3cac7950cc1))))) (q (q (q (q (w 0x14841d5491d923a 0x14dc44d495b8a4a 0x19fc35f495d8a66 0x2586375827b12bf) (w 0xeaa4b1c2f905c9 0x14e44444965887a 0x14dc40649679016 0x1b224b3c9670a76)) (q (w 0x23dc31a46c98f22 0x25ae36486e492d3 0xa44196496d85ca 0xb9434086d092df) (w 0x1dfc38d49718d42 0x1c5a4b9c69d0e37 0x1a7238bc77b0f22 0x208400749758cfa))) (q (q (w 0x1afc3b287969043 0x25de13d86bf8cc2 0x229a360c6830d81 0xeaa4bcc8510602) (w 0x1e2c3c4497b8a36 0x1a0634086a092fb 0x1aa415286730d89 0x1a8641781fa8ce7)) (q (w 0x1ab2417c6f30745 0x13ea33cc1ed0cf2 0x32427c46ad8802 0x2606306863e92ff) (w 0x17d24c1c481098d 0x152c2d649858c1a 0x26264b08390930f 0x256a381c7910e05)))) (q (q (q (w 0x1e2c393498b88aa 0x263e331881c931b 0xeaa4c8c6671035 0x264e30c858b089e) (w 0x236a4cac63f0c82 0x229a4cbc8cd0b02 0x112446d49998cce 0x183431d499b9132)) (q (w 0x267e4a1869e933b 0x160444f49a1886a 0x1af436649a39146 0x1b364a4880c8d7b) (w 0x1b3429c85351135 0x252620084f48d9b 0x1ffa4d2c4691159 0x1e3a4d3c34f069a))) (q (q (w 0x1e3e330839111de 0xd3443948ef86ba 0x1bb40d049a98ff6 0x128c0c680de8ddb) (w 0x20ac007418d817e 0x26ae2a188149057 0x26b613d891f0341 0x164e2ec83df0b25)) (q (w 0x16ba3ccc7310f31 0x17524d7c25d04d2 0x1e443a749b18846 0xd4c11e832e8e9f) (w 0x26d614283929367 0x197c14289610725 0x26e63bf876a936f 0x1e443b346d98db2)))))) (q (q (q (q (q (w 0x7d40fc831e8f23 0x13f420d840a863f 0x8ac14749bb89f2 0x251e4a3838e937b) (w 0x81c45649bf8c9a 0x81c4db49c190a6 0x1da43c586ca936f 0x19344a087669387)) (q (w 0x2716372838e9283 0x271e1c789390659 0x19a24e4c6bd04f9 0x435289cb8f06) (w 0x8dc11f89cd83da 0x27462ba8632939f 0x1da24e9c5ff1035 0x12c417149d58f16))) (q (q (w 0x19ec3bd86cb0c6a 0x197c3b387690d0a 0xb8c48486348963 0x12c42f384b50956) (w 0x8f413e44ab8cbe 0x1da43c5873c8963 0x19ee18088d2896b 0xe42342c9d31039)) (q (w 0xd3c365c2790d72 0x23b3c65f050a 0xf42334c66b0cd2 0x17f432543d187b6) (w 0x1da62ff85e68cd7 0x1f721e8c3d10875 0x21d2484c2ff0602 0x81c17249d3847a)))) (q (q (q (w 0x276622283aa93af 0x1932341c6830dbd 0x81c2b346df8bfe 0x153e0f5854e93b7) (w 0x16c233fc67f0d9d 0x10ea4eec05100a6 0x13c2d849df87fe 0x17fc255404d809a)) (q (w 0xc041c949e1853a 0x27962df85ac93c7 0x271a4f3c5fd0ca9 0x19624e3c65f069a) (w 0x27ae2fe89e9868e 0x271a4f6c5bf0ca9 0xa742f449ef853a 0x25ee28b897a93e3))) (q (q (w 0x25ac17149f389ea 0x16cc4f349f5871e 0x5dc27c49e78bc6 0x1d563b2875493ef) (w 0x19fc3a049f98db6 0x1d0614e832c8cff 0x8f42cf89f9065d 0x1d463c5875093f3)) (q (w 0x196a4fdc49d0911 0x58c1b749fd8b66 0x1dac3bf875293ff 0xcaa3b5c5e30b36) (w 0x128432d4a018d06 0x1c3e3c1870e9407 0xe8c2378a058de6 0x28262ff8898940f))))) (q (q (q (q (w 0x14fc4acc50f12b1 0x28361ff84fc9417 0x1eda507c6190cb1 0x15d431d4a11850a) (w 0x28561dd84ca9427 0x13f250bc4390995 0x1dfc39f4a1988fe 0x1dfe1e2843a8e7f)) (q (w 0xeaa50dc51109f5 0x144427a4a1d8a22 0x288620d84f8943f 0x1332511c26306dd) (w 0xf6c1d544cd878e 0x289e2658419144b 0xeaa35ec6bd04ed 0xb443124a298936))) (q (q (w 0x2872515c63b0c82 0x135c31a4a1d8a1e 0x28be0d3853e945b 0xa741a989410bcd) (w 0x10e426149418cbe 0x279e4f3859a9463 0xb92519c1a90a7d 0xc7233fc5650cfe)) (q (w 0x8b42c84a35858e 0x28ca51bc63b0c7e 0x110c4b24a398936 0x28ee4af827892cb) (w 0x1bca3e2c7c5001d 0x1bce1d180011396 0x272e149829b1399 0x28f644b85331169)))) (q (q (q (w 0x28fe263849b0a7d 0xeaa0f7c1ef001d 0x14cc4274a4188aa 0x14cc3e84a4390a6) (w 0x108429f4a458f9a 0x222c2988888948f 0x144c29f495d92ba 0x1eb429b87aa9493)) (q (w 0x228c29b88929497 0x293e10387d4949b 0x294645185311161 0x17ca529c47f098d) (w 0x11e427c8a558942 0x2966289865894af 0x296e31d822d0c7d 0x2976171896b0725))) (q (q (w 0x7b252fc0790f4d 0x96448546738ce6 0xc241868499082e 0x6140c3864d0c9e) (w 0x1b9434b8787071e 0x126651084fc882f 0x288629c80eb0339 0x1a6a530c2af0bf5)) (q (w 0x17fc4864a638f16 0x299e4c6879294cb 0x1bca534c66109ce 0x105a535c3e707de) (w 0x199c0da835d028e 0xf7c1ed8570882f 0x29be2a585f294db 0x13e427a80530815))))))) (q (q (q (q (q (q (w 0xb8c4ba81a094e3 0x19941ae838e94e7 0x199c4b4838e94eb 0x14fc0ea845c92d3) (w 0x1c9a53bc3a9074e 0x1184379472794c6 0x1e5c3304a6388d6 0x290253cc7650f2f)) (q (w 0x51c2754a41889e 0x23fc3954a7b87da 0x29f60a2819c91ff 0x29fe1d584730811) (w 0x16aa3c9c7930cc1 0x2a0e1fb8a818b8a 0x17da542c2af0be9 0x24741714a878522))) (q (q (w 0x1c2653c8708923b 0x24040ce4a79886e 0x2a2e4ba82e29513 0x15b2546c07b1205) (w 0x2a461068a8f8b0a 0x1e6633087990e3d 0x1e4a549c90111e5 0x1e263c4878b8f16)) (q (w 0x1bec1d14a958c92 0x17541078a8e8df7 0x175c31d4a8f83f6 0x1c7e398871e952f) (w 0x1e6a54cc2471251 0x2a6e33083310d06 0x1b4a54ec6ef14e9 0xc1448e46d38de2)))) (q (q (q (w 0x942634a9f81e2 0xc5c31f4aa18986 0xf1c00e843a9547 0xd4c19644cd899a) (w 0x2a9e36982e6954b 0x2aa655083cf0985 0xeaa555c3150c81 0x3f40ce4aad8846)) (q (w 0x2ac6174863e955f 0x16242b682270c81 0x2ad617485f49567 0x2ade2c4820d0ad9) (w 0x2ae620480030799 0xf3237bc6f70745 0x15ac55dc56d004e 0x2afe1e48572957b))) (q (q (w 0x24562b589150ae5 0xcbc36bc78b0dad 0x2b062c0863a8f17 0x1952561c49d0c75) (w 0xfe450f4ac58c1a 0x2b1e2fe864c943f 0x2b2630882a90bed 0xe8a565c5410ac1)) (q (w 0xb2c31346f98df2 0x15fa566c5f30bf6 0x2b3e2b085670436 0x1caa502ca050745) (w 0x5e427e472b8e62 0x2b4607e82e28e63 0x195236bc6d70659 0x1542044ad38a2e))))) (q (q (q (q (w 0x195256ac5ad0b56 0x2b663098ad78a42 0x299e3308a6709d1 0x195256dc50f1225) (w 0xecc2184add92b6 0x2b861e284c295bf 0x67a571c07b033d 0x15324d0c07b1342)) (q (w 0x7a415c454d83d6 0x84e0f282128573 0x9222a8c1eb0aa1 0x7a415b424983ce) (w 0xad60f482b4856f 0x15f249bc1e9126d 0xe5c1f9457d8aaa 0x9060ef824087e7))) (q (q (w 0x182a2bfc5550afd 0x784152460b8ab2 0xa8e0f082a2854b 0x16f2150c1e10541) (w 0x155c2dd45bd8aae 0x11c61cc84708b77 0x82a237c39908dd 0xe541dc420b83ba)) (q (w 0x151e0f185468773 0x15222a2c1e30a89 0x14d4479454983c6 0x24ae0f0892a91e7) (w 0x273a53bc52314ed 0xe5c53549cf83be 0x298e1cc8a6294d7 0x23ba4d0c53b1341)))) (q (q (q (w 0x1c54748ef8cca 0x19d633a8000951f 0x233bc6770001 0x19bc000466d8cda) (w 0x633880008cdf 0x7b2338c6a503d9 0x1aa40f646a58d4e 0x7b635581ec8d4f)) (q (w 0x19821d1c6f50745 0x1d9434646618f36 0x1a3e378868e8d1b 0x1aba354c7830e65) (w 0x1e0c35946ab8f06 0x19b63c2866c8d5f 0x19ba1d1c7850745 0x1de4352466f8ef2))) (q (q (w 0x1ace3bc86f68d4b 0x2378c7630e69 0x1d8c35340018ec6 0x1a1e39786868d4f) (w 0x19d237ac72f0e25 0x1cbc37c46758e5e 0x19de37186768def 0x3a0f2c1e5001d)) (q (w 0x7ac00741f383e6 0x76e0ed800e83d7 0x3a0f3c1e7001d 0x7c400741e983d2) (w 0x1b8e413800e83e3 0x3a37cc835001d 0x20e400747139006 0x1cce421800e8e5f)))))) (q (q (q (q (q (w 0x3a39ac83f001d 0x211c00747638fca 0x3e3d2800e8ecb 0x7ea003c00703f5) (w 0x340fd400b8016 0x7ee1cd8546801b 0x15222a2c39b0a89 0x154c0fd45478736)) (q (w 0x15162a9854483f7 0x24ba2a3c5530a8d 0x14e455745498cca 0x1e0e10882b48ef3) (w 0x33c0f483cb090d 0x1e6e1f68ade8f0b 0x2a923d2c98d0e09 0x1c0f447e5829a))) (q (q (w 0xd341c748038016 0x121c06785f4904f 0x15dc2bc890a906b 0x20fe48286e49073) (w 0x1b1a421c727033d 0xfec27d48478cea 0x18d438b84ba925f 0x2a960a2832c8e2f)) (q (w 0x1b4c1714aaf869a 0x2b960a3877895bf 0x17ea52ac49b14a9 0x1742573c5f5093a) (w 0x2b5c574c65904d2 0x2bb60d384f895d7 0x13aa577c35b0cf1 0x141c0a6864f12a2)))) (q (q (q (w 0x183c560495186a6 0x2bce23a8ae095e3 0xe4a57ac50714f5 0x23fc53d4af7907e) (w 0x2bee33b873895f3 0x1c52384c7090865 0x117c2fb4afd8cee 0x15d40fe857095ff)) (q (w 0x51c5104b01875a 0x2c1647f84ea9607 0x4fc583c45f09f1 0x2c2e20c84f49613) (w 0x1932586c51108fe 0xedc21a4b0f92fa 0x3c438b407780ee 0x2c4641f838e8e2f))) (q (q (w 0x16aa589c8eb071d 0x127432c4b158b66 0x2c6613085d4962f 0x2c762d58b1b8b62) (w 0x1c5a58fc0e10995 0xebc5354717860a 0x17f42f14b21876a 0x27542f14b238a82)) (q (w 0x2c9e2df8ad4964b 0x1d7e2dd86f70ebd 0x13ea594cafb0a89 0x24045714b2b87fe) (w 0xc3c1a78968965b 0x2ba65748654965f 0x4fc27c4b318c32 0xf9409f84fa9667))))) (q (q (q (q (w 0x2cde30c8654966b 0x2ce622f83e509e9 0x131a59dc3ff1639 0x17f431f4b3d88be) (w 0x2d061a7878e967f 0x2d0e0a3850709d1 0x188a5a2c2d30cb5 0xfb45344b4785a6)) (q (w 0x19545a3865a94d3 0xeb422f84c2968f 0x9442de4b4989ce 0x2d242184b4b8b36) (w 0x2d362a1859a9693 0xeaa5a7c10d098d 0x196c296c52b0a5a 0x2d4e33c876096a3))) (q (q (w 0x132c26180c90915 0x16ea5abc3bf16ab 0x160c2b545bb8eba 0x17925adc3bf16b3) (w 0xefc2b54b5d8a82 0x2d862a58b5a96bf 0x132a5b1c3df0bb1 0xf2c4914b65821a)) (q (w 0x2da62a58acc96cf 0x17ca5b5c54b0b55 0x132a5b6c61308ea 0x18542fa4b6f8226) (w 0x16fc2e58a7096e3 0x2dd6208843096e7 0x17942f180bb08dd 0x17041fc85aa96ef)))) (q (q (q (w 0x1054208859a96f3 0x1c6038867696f7 0x130a5bec6790e99 0xefc2614b7f8ad2) (w 0x28165028b769703 0x13ea5c1c1691431 0x2e1e0bc8b85880a 0x101427d80510b61)) (q (w 0x15cc1ee856c9713 0x2dac20d8ad49717 0xf2c2654b8d8a96 0x2e461e083aa971f) (w 0xb8a5c9c3db0985 0x1b941c94b958522 0x13ec0668488972f 0x17dc09f896e9733))) (q (q (w 0x24243496f89f2 0xecc25c4b9b8812 0x105e2838416973b 0x2e7e1d383db16a9) (w 0x179a5abc3a716ad 0xf9427d4ba188be 0x108c1d48b469747 0x2e9e2118b46974b)) (q (w 0x24066840b09f5 0x37a205ca710912 0x2f609d813d017a 0x27ae48689eb071d) (w 0xeaa5d4c2f9071d 0x2c6228ec51d0a32 0x2c662d585b1084e 0x2e3a5d5c5fd0c79)))))))) (q (q (q (q (q (q (q (w 0x4642654bad8232 0x8ae1158640975f 0x84a5d8c3c10995 0xf944f34bb3804e) (w 0x279e27c84fb08be 0x2ece2b68bb30ad5 0x18fa5dac3bf0995 0xbb45d94bb785f2)) (q (w 0x2ee62b68ab30c82 0x2eee23680f5097d 0xeaa5dec5c10b55 0x1441244bbf8b16) (w 0x2f062d585b10b92 0x2d7a5e1c5870ad5 0x4745c74b5f8b0e 0x2f1e2508a2a978b))) (q (q (w 0x28aa5e4c5811582 0x2aa25e5c3a70b16 0x2e6427a4bcd9452 0x171c4d7865a9733) (w 0x2f462e283aa979f 0xe425e9c34f071d 0x12745384bd5869e 0x2f662c08bb897af)) (q (w 0x2f6e30d83110c79 0x196a540c3f91501 0x19625eec5c706ce 0x28aa5efc61b06c6) (w 0xc725f0c3a707be 0x26e42f14be3844e 0x15d42b24be58f2a 0xc4431f4be78c76)))) (q (q (q (w 0x2fae1b6865a97d3 0x16245554bed8b8e 0x163411585d897df 0xa3a5f8c5bf0457) (w 0x7dc3124bf384b6 0x2e725faca370b22 0x2fa23ccc79908d2 0x2acc5d94b9d8c22)) (q (w 0x2fde24285fa97d3 0xad25fcc2690cb1 0xb1c06582e9067e 0x6725fec5f717f7) (w 0x10841d54bff81d2 0x184415585f69803 0x30162e686569807 0x2ee241ac8350be5))) (q (q (w 0x1aa43384bb98a96 0x15aa604c547180f 0xfd45cc4c0b878a 0x303e1fb83aa981b) (w 0x18fa608c2610491 0x186451b4c138c3a 0x12741d54c15874e 0x3066166836e982f)) (q (w 0x178c2f482c10c15 0x307614486789837 0x307e250849d1225 0x3032598cb310755) (w 0x2cdc1d54c0d8752 0x147427d4b3792f6 0x181414a85e49843 0xeac2e28b469847))))) (q (q (q (q (w 0xe9c1dd8b54984b 0x2ef61fb8bbc984f 0x30a62bc82030ac5 0x24aa615c0fd0341) (w 0x11f41d54c2d857a 0x30c62b4863a985f 0x17ca619c5750ae1 0x30de23a8c358c1e)) (q (w 0x13f261cc60f146d 0x276261dc48502ee 0x120c263443f887e 0x30f62c08bb893b3) (w 0xad261fc54d14a9 0x106c5144c418592 0x241e48386369887 0x19642fc833909f1))) (q (q (w 0xa8219cc61308f2 0x11ec27c4c458d8a 0x312614e89f4988f 0x15c255fc211157d) (w 0x179a625c2110792 0x172c5a34c4d8bfa 0xc6c3204c4f8752 0x2f0a629c58918a3)) (q (w 0xd341974bc3877a 0x315e23484ba98ab 0xcba62cc5ff12d1 0xeec2614c5b9296) (w 0x309262fc47f18bb 0x186c31f4c2592b6 0x318e25083aa98c3 0x1d5a632c0e914e5)))) (q (q (q (w 0x210c57a47578e16 0x1c6659287189087 0x1a2592c6d305c9 0x5342744069883e) (w 0x24562a58914883f 0x319e01180c903c9 0x217a634c3c70995 0x152c2d84c6b861e)) (q (w 0x31be41f854898db 0x1f9a638c3530c9d 0xfb44294c738382 0xc241ab838e98eb) (w 0xe3c162864c98ef 0xa0c33842c586ae 0x55433a4c798502 0x148c1d5415582a2))) (q (q (w 0xc1c1c74c7b8a4e 0x14ac5074c7d8692 0xa0414181ec941f 0x34005882098ff) (w 0x30761438c1c9903 0x1962640c0071901 0x33427a4c838592 0x152c58d4c8589f6)) (q (w 0x24a45fb4b1b96d6 0x18442fa4c879042 0x5344d94c898556 0x51c29a819e9917) (w 0x323e0708ade991b 0x13e2648c3530fc1 0x2f1c31d4c9392f6 0x325614e85e4978f)))))) (q (q (q (q (q (w 0x178a5facbf51455 0x38449844b5896a 0x178c4e182e4992f 0x18ec32085fd05f2) (w 0x130c63384ca9387 0x326e137859c9933 0x27d632f82ff13e9 0x27d24a0c5ff1281)) (q (w 0xbfc52e4c9d869a 0x327e06381e894bb 0x13f427d849b1801 0x328616582b49803) (w 0xe3a651c5fb0be6 0xd3417f896d92da 0x11fc2fd4ca58cbe 0x17cc16585fa994f))) (q (q (w 0x93c4e64ca988fe 0x32a415a85fa9957 0x197c52e4cad88fe 0x197c484896c94bb) (w 0x15cc114821292db 0xf142654caf8ad6 0x32ce22687ae9963 0x2cc14e8afb0a8d)) (q (w 0x159c11e823b0022 0x9dc13d82e505c2 0x1b9447d86c90e76 0x2bee103865f0726) (w 0xe42652c1bf1949 0x131a65ac34d0382 0x70c57d4cb7819a 0x168257dc2ff050a)))) (q (q (q (w 0xa744fa4cb98a82 0x32ee1ef864093eb 0x16aa65ec4270ba9 0x15ca608c5b11822) (w 0xf6c6004cbf878a 0xeaa661c43b1983 0xf146574cc5877e 0x33261ff85b0998f)) (q (w 0x332e10482011399 0x179a666c6d90bcd 0x16cc2d74ccf853a 0x179a669c3e519a3) (w 0x1b0413b4cd593aa 0x336614e82e099af 0x273266dc6b904ed 0x132a66ec39b0aa6))) (q (q (w 0x1b241704cdf87ba 0x9bc1954ce18dca 0x17a4103854499c7 0x339e03e827a99cb) (w 0xc72674c3530ff1 0x33ae31f8a5b059a 0x2f523b3c23d0ecd 0x1d9c46d4ced850a)) (q (w 0x1d9e43887b7119e 0x33be244849b09f5 0x33c61d584791925 0xe9c28b8b171925) (w 0x33ce2c0856c962f 0xcaa67ac1fd04ed 0x25921a8c29306a2 0x294267bc53f0a46))))) (q (q (q (q (w 0x33e64ae8a518892 0x33ee45985ff116d 0xf4267ec29d1939 0x22ba67fc0030806) (w 0x128431f4d018a86 0x34162a185e49a07 0x200c2e383670cad 0x18fc52d8937058e)) (q (w 0x18342fa85f3019e 0x16b420e85b09a0f 0x1f404587a0883b 0x202c03c87aa9a13) (w 0xecc21a4d0b9a12 0x1afe35f827c9a1b 0x286a687c08b1205 0x5143f64d1187f2))) (q (q (w 0x1fe2689c8651016 0x34564388817028a 0x205a68bc5c30b59 0x268e42d89a30ef2) (w 0x216c4d1897505c1 0x7a41e4857303fa 0x268e2ad82910806 0x102400183cd195d)) (q (w 0x205c0a387f89a33 0x4d40d789a31162 0xf242b98c670036 0x65c68c840303d2) (w 0x127c1bd833f063a 0xeac61b8a5508f2 0x107468b82f9146e 0x16b413582690b62)))) (q (q (q (w 0xb1c40189370486 0x33c31d8a5b0c7e 0x236a4d1c5f50be6 0xf7c4d14c378cca) (w 0x280433049a38c76 0x1cca68dc34f1403 0x2092399c00b000e 0x3476006800b000e)) (q (w 0x34003800b0e25 0x195c25086229a3f 0x176421185d29a43 0x348e01a81348ba7) (w 0x15ca692cb8b0799 0x152c2b64d278a96 0x171c6908bdc9a53 0x126c2434d2186ce))) (q (q (w 0x280e50186229a57 0x16b25fccbf90ca9 0x280c3104d2d8b8e 0x164e2e185928c43) (w 0x7ea501c5bf0bb1 0x10c2697c6790e72 0x11dc1d54d3187da 0x2826504889488ef)) (q (w 0x34ce29f8a470a5d 0x215a69ac60d0cad 0xf9c5314d378a86 0x109c2e843ef87de) (w 0x2bfe2fe8afe9a73 0x34ee1d283a70a5d 0x34e432c4d3d8a7e 0x2a8408f4d398cae))))))) (q (q (q (q (q (q (w 0x33841c64d3f898e 0x114422b83aa99c3 0x350e1308d1e9a83 0x3516202816909f5) (w 0x163c2b5c3db0ad5 0x17b62f6854e8b1f 0x27b26a3c3a71481 0x196a5a2c5bf168a)) (q (w 0x16042ec4d4992b6 0x259c5bf85d89a97 0x20544828d170b26 0x1b2c65a823d0dca) (w 0x195424e86191322 0x342c142895b1482 0x98c12e834703ea 0x1e840e08367100e))) (q (q (w 0x11546a4836d0fc2 0xfb438445938b9a 0x11242c947098a66 0x2dfe029817a8b27) (w 0x256a2c9c45b0b25 0x186c31d4d4d8b16 0x35461b481d89a9f 0x296c6a9c6191481)) (q (w 0x355e30c8a5a9aab 0x186c166895b0cb1 0x16fc32b4d598b16 0x353c6ac863e9ab7) (w 0x353e6aa8d1f0c36 0x13aa6aac3ed101d 0x11641d54d5987da 0x357e0b584f89abb)))) (q (q (q (w 0x17d225ac4b50ac1 0x168e2d189a31562 0x2ad62a58ab51345 0x1b5413c803d065d) (w 0x16726b0c23d11f6 0x6bc29f4d63847a 0xad40048c109acb 0x2a6468f8d67841a)) (q (w 0x152c2f985fb0c22 0x35ae5598d1e9ad3 0x2daa6b6c54b0c22 0x35c62018d6f8846) (w 0x341c1548ab71a3d 0x1c4c2018d711636 0x35b42fa8ac1019e 0x30ba6b6c3c90a96))) (q (q (w 0x9145b5871307ee 0xef41e48d6d04c2 0xeac23e8712985f 0x30bc2d8841d0806) (w 0x30be1de83c90a96 0x35a468f85890ad9 0x10741fb8b6b0b92 0x17cc30786110756)) (q (w 0xef41e4854b185e 0xfde1fb8d6e985f 0x65a6b6c4491635 0x205a6b7c7e1068e) (w 0x2dac6b68d718b7e 0x35b623e87130806 0x347c2c28d670ad9 0x16c458d82611532))))) (q (q (q (q (w 0x1f826b3c54b16d6 0x25441358269032e 0x254640e85b30baa 0x9240fa85951765) (w 0x201c2248951130e 0x1c4c49482b10196 0x198c6b383e50806 0x184c40786cd103a)) (q (w 0x17cc4898617094a 0xeac52a8ae71ada 0xef4617881b07ee 0xfde2a583c50792) (w 0x9224a8c4c70799 0xf744a84c2f80aa 0x31c61781f51766 0x152c00280cf0562))) (q (q (w 0x7d41244d6d87ee 0x35d620c84089ae7 0x32426bbc3f700aa 0x253409f832b032e) (w 0x97c12e87931536 0x20743318d731a3e 0x17cc30b84a50c26 0xfe41d58a5508f2)) (q (w 0xf2c1e189671aee 0x152c4038d6d0e26 0x154119881b07ee 0x295c1d54c918522) (w 0x2b326b6c54b07f2 0x10241d487850cb6 0xd0c1e18d6d171a 0x152c64883371252)))) (q (q (q (w 0xcde02a85a707ee 0xd0e1e68005090d 0x1e161e584830e25 0x32461d583f90685) (w 0xf0c56a84850e25 0x2b9c3c28c91074a 0x169c02a83370bf6 0x1c4a19bc3f70a96)) (q (w 0x2e6e5cd8485080a 0x254600280c712a1 0x2af40fa8d170b29 0x254438983cb151e) (w 0x11e42f986170c26 0x2b9c2d683f7080a 0xcdc20e83db0756 0x141c6b749518a96))) (q (q (w 0x24143c386490c96 0x20742fe84a50cc6 0xf3423a8b6d0be6 0x14cc001804900a6) (w 0x29544a8880f0812 0x10742d983db0756 0x202c2a583370b5a 0x359a19bc81b07ee)) (q (w 0x11d45b685f30c2e 0x19262a583a915ce 0xfdc00183cd155a 0x2b324a8c33716d6) (w 0xf2c3c2864917a2 0x192619b8b6b0a96 0xeac1a185c51599 0x175c58d43438a96)))))) (q (q (q (q (q (w 0xd0c6b883a916d6 0x152c4a88649157a 0xd0e19b8b6b07ee 0x17cc30b8613151d) (w 0xf3455683a908f2 0x16c45b5826107ee 0x25461a1854b066e 0x254450c80510c91)) (q (w 0x152c19b85b10686 0x135c38b433787b6 0x16c41308d6a8687 0xe941e18b9b16d6) (w 0x184430783f70a96 0x16246a14649866e 0x324455e841d16d6 0x152c3c286490756))) (q (q (w 0xcdc308860f07ee 0x15b40138d688c93 0x2dac1308d1f0b12 0x1c4a38bc3370a96) (w 0x15b45d980270562 0x107420c87168f0b 0xcdc308860f0756 0x7d43c247178a96)) (q (w 0x1c5c2c38d6b0a96 0x152c30886490bf6 0xaa44d14649866e 0x1e162a587178bea) (w 0x17d40678ab10569 0x268a4a8c54b0be6 0x17d43c28951055e 0x192619b854b0c92)))) (q (q (q (w 0x9142d685a30b61 0x168e2a583370c92 0x161c5c582eb0c81 0x10742d1860f0756) (w 0xaa455b8d1f048a 0xbae2a583370c92 0x10741d5858717d1 0x183c30882b51532)) (q (w 0x192400480030a96 0xbac4d182eb066e 0x2e6a175c3370a96 0x16c420e83ab077e) (w 0x17ec324800307ee 0xfde2a582eb15ce 0x18441fb82451ad5 0xcdc32482eb0bea))) (q (q (w 0x160c1d542eb8a96 0xe9458d43378b82 0x184430a83370b2a 0x347c15485f515ce) (w 0x1541228b6b195e 0x152c2b982290006 0x9221fbc2eb11f2 0xaac12445a39912)) (q (w 0xde412446498bea 0x1b0c63c82768f0b 0xb9417080b3054a 0x18cc3c086c10da6) (w 0xc8440888010602 0x23e42ba85db0492 0x17f415d823303fa 0x201440d881d0cc6))))) (q (q (q (q (w 0x168c32486150f0a 0xbac2b983f703f2 0x160440b45a38a96 0x23e42d1849d0c4e) (w 0x1e0c389461585d6 0x17d23c0c0cf0c93 0x90c1fb87810c2a 0x8a42d18d1f0c8a)) (q (w 0xbac47c854b0ae6 0x141588cae8c2b 0x1652324c5730c92 0x18342c9878187be) (w 0x17d42fd8615103a 0x168c68f82430c92 0x152c2b9822907ee 0x34621fbc2eb11f2))) (q (q (w 0x17cc23a84790892 0x347c57386170552 0x205c2c18d17066e 0xbac47c85730452) (w 0xfdc2d685b1083a 0x161c1d542a98a96 0xbd617a84ca85d7 0xcde1b981f906e9)) (q (w 0xdce296836d0cb9 0xdd62a189110f2d 0x1f221fbc14d1609 0x1f1a2d1c87509ae) (w 0x318a30ac85f09ae 0x1926523853f07be 0xb2c2f780cf0571 0xe9c1d4845c8f07)))) (q (q (q (w 0x2352488ca2b0f0b 0xf74554495187da 0xf8401a4a2b8986 0x2c16089880c9533) (w 0x11245cdc45b1a15 0x31c1788ca098c7 0x2b9c23a84c70be6 0x324615488189913)) (q (w 0x2ffa650c58d0ba5 0xdf44034bff8362 0x171432d4d1986f2 0x359e28a853e9a87) (w 0x35a620c84230b5d 0xeaa6b5c08b109d 0x108c32c8d6d8c3e 0x33e26b7c1f91362))) (q (q (w 0x1240344d718952 0x1a63098ad28093 0x200a569c66517a9 0x198c36f4803801a) (w 0x14c62988c568dbf 0x1e6a53dc53314f5 0x14d45a1479b8a66 0x2b8e29d8ae29687)) (q (w 0x249257ac53315e9 0x14e45dd49258a6a 0x2c0e0d88b029777 0x30aa5eac66318ed) (w 0x78c66e4c2b8a72 0x31de0fc8d2098af 0x33f23ccc5330f31 0x6fc64e4cdd837e))))))))) (q (q (q (q (q (q (q (q (w 0x32860fa8ca0993b 0x26fa532c66314c9 0x199416249bf8cca 0xce628b8338858b) (w 0x20e2665c1dd1995 0xc04f48398aaa 0x14092409d813a 0x1994676409f8246)) (q (w 0x4962998a688247 0x346a534c6651681 0x189c2fa4b418cca 0x140bd4ced95ce) (w 0xd744df4cfd8006 0x2aea690c8771a37 0x158a55dc8f90a96 0xffc6614d738a86))) (q (q (w 0x35e61d985649aef 0x16526bdc7390a8d 0x16aa6bec56d1716 0x1752617c5ad185e) (w 0x19626bfc5ad083a 0x343b24d8186de 0x15ca6c1c0070016 0x17fc4544d259a4a)) (q (w 0xfb42d04d85914a 0x362624e84c69b0f 0x1f026c5c0c5023d 0x11a42f14b05960a) (w 0x17343108c049b1b 0x2c00681ea9b1f 0x340f24d91800e 0x189624e86249b27)))) (q (q (q (w 0x365646d85ff11ad 0x217a370c6a70dc1 0x18544284d978bfe 0x36662508bf48c2b) (w 0x2a826cdc47f0be5 0x5ac27d4d9d88fe 0x1cc620287309b3f 0x34926d0c6210cad)) (q (w 0x1e2436f4da3841a 0x2bfc32647898cc6 0x2414395878709d2 0xecc4054aff91fa) (w 0xaa615488149b4b 0xa741714da79032 0x34942c782129b53 0x28626d5ccaf079a))) (q (q (w 0x1f626d6c05100aa 0x25043ee4daf8892 0x24443e387c908be 0x1f6c1be837b0986) (w 0xf7c22a8d4111c6 0x14ec3e084ff07b6 0x143c1d585150f7e 0x1f3429b87cf0a22)) (q (w 0x36bc52285130fbe 0x25064b0838c9223 0x1c005800d0f89 0x117c666833092c3) (w 0xcc627d84f5027e 0x1ae613c86b90719 0x3336006800703cd 0x3400580071055))))) (q (q (q (q (w 0x223c103884e9b5f 0x36ce0a287f09b63 0x2eca6dac19f124a 0x55c6d94db78b02) (w 0x36e65148aa09b67 0x36ee07e80e90f9d 0x216233fc2070cfd 0x131a6dec84b047a)) (q (w 0x55c3f04dbf81c2 0x14d44054dc1829a 0x3ac4334dc38a66 0x21426e2c7c9100e) (w 0x371e6dd87c701d6 0x372610380e90fa9 0x372e13c891f1249 0x1cba6e6c00b001d))) (q (q (w 0x1cbe005800d000e 0x167a399c00d0e65 0x1e46e54dcf87ca 0x335e66b86609ba3) (w 0x374e42f82071195 0x238a1eec3dd11c5 0x10045154dd587b6 0x17dc2b480c703d2)) (q (w 0x128452a8d9d11c6 0x294c50c83dd0756 0xf7623f84f90932 0x32aa6ebc0fd05c9) (w 0x376613d8277007e 0x2dc26edccdb0719 0x90c6964ddd8556 0xbfc0dc838e9a5b)))) (q (q (q (w 0x378614d82e69bbf 0x22c4d64de38162 0x18cc1ec857c9bcb 0x1e43764de78c6a) (w 0x11a46674de9850a 0x18fc3248640999f 0x19946374649839a 0x37ae33388d898df)) (q (w 0x2bda6f6c0090569 0xc6c6d74af78602 0xabc2fb4def8632 0x37c606384c6855f) (w 0x65262dcc5b09d5 0x1e40cf4df389fe 0x193a6fbc1571beb 0x8f46e84df98cca))) (q (q (w 0x37ee03c880c9ba3 0xe32577c35715dd 0xfc12048f791ee 0x34ba6fec27704f6) (w 0x2caa697c5ff0c12 0x361464a4b2b82d6 0x124c5034d85914a 0x1d542ce44e189c2)) (q (w 0x37fe1ff8c84940f 0x1682502c7911409 0x1b543a7832f166a 0x38060a98668966b) (w 0x16ea31ec5810c79 0xc6431f45bb8d4a 0x380e22d87ac8d4b 0x16ba702c46f0bd1)))))) (q (q (q (q (q (w 0x3502703c5c107f2 0x1fbc704c53f0a46 0x6bc0dd81b50f5a 0x17ec57384869c17) (w 0x193c2cc84ea9c1b 0x383e5788a408b33 0x1a82708c0f90cd1 0x280a709c36b06da)) (q (w 0x26044bc4e158b0a 0x17f44e84e1785f2 0x38663938a7a93a3 0x226a70dcb6312f5) (w 0x387609f815709f6 0x296a70fc1d30a7d 0x12543054e218c1a 0x2e862fe8ba08c17))) (q (q (w 0x1b5a711c60d0cb1 0x16cc3354e25853a 0x15fa335c9871346 0x389e2b1856707ae) (w 0x1b4c14d8de30dad 0x2244e64de38cc2 0xbf417d823b046a 0x1b04637827704f6)) (q (w 0xd3c1038de30cc2 0xb6413b4e298cca 0x199433086c118de 0x151c6144e2b9682) (w 0x19a433a86710e6e 0xb9411d82350022 0x23ec364873b04ee 0x1b9414e82930536)))) (q (q (q (w 0x19942a48ce11282 0x228a716c207069e 0x2902717c2851c06 0x36ac0028ca308f2) (w 0x8ec33b4dab8a96 0xcac10280b10e72 0x33646d487410a8a 0x21ec4528d85053a)) (q (w 0x36ac4ae4d85905a 0x361444f8c6f0892 0x1b9436486d50f22 0x20b47178e2d0a92) (w 0x25e42cb887b113a 0x2144454834f114e 0x15226c2c8a310ce 0xa147014dab99b6))) (q (q (w 0x22a410388a31b56 0x358a716c8a1047a 0x19c439b85b703f6 0xa7414d86690cea) (w 0x1d3c6b0832b06a2 0x1b9410281ff0daa 0x8f41a785491b56 0x22847168e2f1c63)) (q (w 0x227443d89791b0a 0x219c4548851105a 0x15ec21783b89b0b 0x1bfc2a385630ace) (w 0x19d433b86710e6e 0x1cec17280110cd2 0xa74149829b0d92 0x2504372823b046a))))) (q (q (q (q (w 0x31bc2a48dab19c2 0xa4e103834f0cca 0x112c33a80750f59 0x8d4444827b03da) (w 0x38ac71486c10476 0x227443d86611bc6 0x81c1a78665105a 0x25f459f864c80eb)) (q (w 0x2572217c2770d76 0x14fc2248a410a1e 0x1f3c03a88a3039a 0xa4c17e82fb05fe) (w 0x22a4416889d10f6 0x325203ace2f0b2e 0x18ec45285410bfa 0x21442c08bb917d2))) (q (q (w 0x18442c486a08527 0x7b44d1856d0496 0xa6c45286750a96 0x7f410281ff053a) (w 0xcac1a8832f007a 0x227443d86b91b56 0xd3c3328851105a 0x15ee2a486e50daa)) (q (w 0x1792335c54b0cd5 0x1ce40f685450c0a 0x7fc05886770cea 0xa7466c8da9040a) (w 0x8d433588a50e82 0x25f42bd82330476 0x1b9c36486d50f22 0x227443d85490dca)))) (q (q (q (w 0xd3c3328851105a 0x1f3a2bdc89f0b2e 0x181617c82ff0c92 0x214471780750af6) (w 0x13fc21740759152 0xbfc3e781cd0a7e 0xd3c3328dab05f2 0x81c3028e30885f)) (q (w 0x228411e8e2f085e 0x21ec1bf8d8500ea 0x22a4428882d113a 0x7fc170407590ce) (w 0x66c173442f8606 0x53c700457b84fa 0x19260798e108c0b 0x8ec10281ff1395))) (q (q (w 0x8f4500466b846a 0x19dc6bd8c288d77 0x258a4a0c29b1396 0x81c673496381c2) (w 0x280e50188a29403 0x16cc13f8d4b1145 0x228411e859d04ee 0x17a259fc5410a96)) (q (w 0x1514305c5e50c16 0x19c433c86a90eee 0x31be2a58d0697d3 0x152c2fa89d10ad9) (w 0x1af635e892c93a3 0x27f2509ca130ac5 0x11444d859f0a3e 0x15d450149fd82b6))))))) (q (q (q (q (q (q (w 0x6413d856504fe 0x27944514a038022 0x1792673c54b192b 0x1cdc0f685450c02) (w 0x21403f86749af7 0x36ae11a82769b0b 0x19626f1c0cf0569 0x280c1724e018c26)) (q (w 0x23ec364873b1282 0x376c372823b046a 0x21ec4508e2f071a 0x81c333882d113a) (w 0x8f47178dda9283 0x81c33389411407 0x33867178ce09283 0x199c670829d1281))) (q (q (w 0x29044514941840e 0x229432c86131c23 0x14a41a38e29853a 0x38ae4a0834d0fde) (w 0x38b632d85bf1145 0x228411e8e2f04ed 0x24b4367895f1c5a 0xd343f785291c56)) (q (w 0x25061038941068e 0x152c6ed82331929 0xa7445286671c5e 0x325450188a0992b) (w 0x25e44a0889f0cce 0x219c4288075114e 0x38bc47b89d09407 0x10b41f948f78cce)))) (q (q (q (w 0x358c2d085b909ca 0x19dc39b870103f6 0x241419789cb0cea 0x1b9436a874f1ac2) (w 0xa6c14e838d0d72 0x19ac47b88a11c5e 0x280c0fe820503fe 0x21ec148829d114a)) (q (w 0x227c333882d113a 0x1d445389791282 0x22920fdc86710a2 0x8d433a8d7b19ce) (w 0xcac05882330476 0x1b543c882e3065a 0x38bc1c686e50d92 0x20b444e887b1142))) (q (q (w 0x7fc1028941113e 0xe321f9c66719c2 0xcac36a86e51c5e 0x199c0fd83f3047a) (w 0x214403a88a712f2 0x38a442841fb90ce 0xd343f78529068e 0xfce03a886703f6)) (q (w 0x2282216c1c90a7d 0x1af2272c5291c5a 0x27f433a45b99c5e 0x247454d87510162) (w 0x19ae416887b0f26 0x379a35cc44912b9 0xf942cf87530efa 0x196c2fe85b30662))))) (q (q (q (q (w 0x14a445186b914b2 0x1c06294865a8d7b 0x29623a9cdc71019 0x1af435c88a50c26) (w 0x1d343358e111146 0x8140ff81ed0cf2 0xfcc272823d0b72 0xd2c1a683490fde)) (q (w 0x199c4a081fb068e 0x219c416889d12f2 0x7ee453807510a2 0x388c1f9c5290fdd) (w 0x256a272c347069a 0x18ec29f85b987be 0x2282335c60d039a 0x81c11e889f18de))) (q (q (w 0x1af60e18e028d73 0x183459f8a13113d 0x2b0444f48f78a82 0xa444c288f7040e) (w 0xb8247bc8a30c1a 0x1d3c47b832b0d72 0x23ec36486d50e76 0x228c35e838b0dca)) (q (w 0x139470b866b0f9e 0x38bc03a885110ce 0x10b2335c1fb06fe 0xd343f786b98a52) (w 0x23de4ad853e8e77 0x25e60e6894188aa 0x8f444f82931141 0x1e4466c832b040e)))) (q (q (q (w 0xe2c37286c90daa 0x228c4bc87cf0d7a 0x1cec428829d1c5e 0x1f3c4bc88a28527) (w 0x19ac452829305fe 0x1d4428886706fe 0x20341be807583f6 0x1340288cc283f7)) (q (w 0xdf4406404d8b62 0xc4418a86a08527 0x11e455885f68cd7 0x357235ec3ab0c1e) (w 0x8f4195445388a6 0xcac05b8c2c92f3 0xb3432b49d1865e 0x27441c749fd85a2))) (q (q (w 0x284e5a985bc9407 0x2ea2558c4130b79 0xb43ac82310dde 0x29b41e685411ac6) (w 0x11342b685710b66 0xb62c2820d0bb2 0x219c3f781450525 0x3014335420d80ea)) (q (w 0x284a118c60d1302 0x168413b84130402 0x1e5c3a8895f1ac6 0x8c445285430f26) (w 0x1e3c1a3834b0692 0x191403a882d113a 0x24ea118c867047a 0x26144c0829105f2)))))) (q (q (q (q (q (w 0x1d842de475990ce 0x358c2d086790826 0x1aec3a882971277 0x1d6445285430f26) (w 0x8f4322882d113a 0x8c4140828310ce 0x173401686a08463 0x9fc1428d4b0f5a)) (q (w 0x16045ed88670f1e 0x34e2016c8a100ea 0x11645a846a18c36 0x1e4c3a885a08eb3) (w 0x1d347134b3f8a86 0x29a25a9c67916a3 0x2ea645488671c5e 0xdf44b384491145))) (q (q (w 0x259a5d4cba900ea 0x325603a837d0892 0x2492366c37d0d99 0x112c4444ce18116) (w 0x37dc0458ce78f5a 0x1eb269cc157033e 0x25642258e1d1bea 0x33da6aec86707fe)) (q (w 0x145470e4d618392 0x3842106c867041a 0x1fbc28a84f908f2 0x1b54197813f028a) (w 0x14a470f4ddb847a 0xc3c3f787cf1bcf 0x199c1c88393069a 0x199c5d48e2f107e)))) (q (q (q (w 0x31fa41fc867114e 0x7544ab4df59b0a 0x22c03c8ce69c23 0x219c1be880d124a) (w 0x339e44d869900ea 0x10cc0cf83e50419 0x20346ae88890116 0x376a106c07506fa)) (q (w 0x373c5cc4d5d89ca 0x296432d86190b66 0x2adc7094dcf8a26 0x5142a187ef113e) (w 0x373c1a3832f166a 0x8f46ae88a50aa2 0xdf4406820d1142 0x1c0c3a78ce70a26))) (q (q (w 0x2ea443386990daa 0x196a106c075107e 0xe2c1a3834d07e6 0x228c2df899505f2) (w 0xfce5d488671c5e 0x228c118802d113d 0x240469c402d9142 0x1544016873b101a)) (q (w 0xfcc4338ba91136 0x8c641f820d0dca 0xbe42a6863d1145 0x1834272838f005a) (w 0xfcc5d488670462 0xb641f820d0dca 0x1b743408c631249 0x8f40cc8157065e))))) (q (q (q (q (w 0x173433589948463 0x19ae22a8adc89cb 0x8c414946dd8c1a 0x1d444d88a110ce) (w 0x372a118c3f31146 0xe1c39d880d18c6 0x8f401688a30462 0x22845d488671136)) (q (w 0x20fc10686e507e6 0x8366a98654805b 0xb428988a309ca 0x32545d48075107e) (w 0xdf44b3402d9146 0xa4e60a89648463 0x7ea1c3c1d70a7d 0x2902016c02d1c16))) (q (q (w 0x1f413c41fb8a46 0x139618087e687e7 0x278a381c8470549 0x1a540af473b850a) (w 0x247c13e415f8cde 0xe6425f474f8342 0x2dc381483f872a 0xa241c9470383c2)) (q (w 0x1de244fc2fd108f 0xd7a480c0fd1516 0x1e449e435f8dc2 0x17262e485ae8dc3) (w 0x276a48fc35d0fd9 0x21c0af493d8766 0x17f45874a8b8102 0x17bc2f889a2956f)))) (q (q (q (w 0x9a41318d4a8be3 0x172612185c8961f 0xd2370c2850dc1 0x2140aa43e387c6) (w 0x241437289b4966b 0x32566b588049753 0x31ae4848c6b0f8d 0x12a46e380f10f81)) (q (w 0x34e604581a099cf 0x2c6664d5d81d6 0x35ae30d86a4999b 0x16aa6e5c60d1069) (w 0x25da5e8cbd1181e 0x16fc4694977840e 0xecc1ba4c0f91b2 0x1f43654dcf840e))) (q (q (w 0xc043d346cb850a 0xe3c1428ddb8f76 0xc045884e138722 0x38761468e149c2f) (w 0x2fe05f84a501bd 0x38a63fc835d11b5 0x38ae3fc81471161 0x385e4028e171035)) (q (w 0x1b663a086d9199d 0x333e6878d131511 0x1fb2716c2910dad 0x2492717c88b029a) (w 0x29a43c5868104e2 0x38c60ab834f11fa 0x38ce2ac85550c61 0x1902193c32704f1)))))))) (q (q (q (q (q (q (q (w 0x3f44294e358b02 0x1a04646489b9136 0x38e603281949c6f 0x373271dce29071d) (w 0x200a6e6c007001a 0x140be4e3d8596 0xd1c136417d8006 0x38e61b68e3884db)) (q (w 0x234a6e8c2851ba1 0x1a4c08049d393a6 0x1a4e06b81368203 0x1aae63c86ab0415) (w 0x38c24e4c9c905cd 0x15042b34e318cca 0xc64308863e9c7f 0x35e61038d789c83))) (q (q (w 0x19d2721c3b30acd 0x13943fe4e45807e 0x213c180889689cb 0x1c00687629c8f) (w 0xdac68e4e498016 0x3439a4e4b86da 0x17a2726c00b000e 0x242a727c29d08d2)) (q (w 0x242e41e88bd1106 0xdc61b882670321 0x19d23c6c78d0c99 0x35ca0acc15902b6) (w 0x37dc3d54e51840e 0x200c7064df79016 0x1ff464588b49c1b 0x394e43a88d311c2)))) (q (q (q (w 0x1ff440d81451365 0x233a72ac87511c2 0x201a72bc871047a 0x7ba72cc8650116) (w 0x36447064e5b880a 0x3ac3ee4e0d801a 0x397e1d988c69cbb 0x2882730c31118c1)) (q (w 0x3232731c7cd1a26 0x39963ff88990116 0x2612733c3ff1821 0x16fc6174e699006) (w 0x21dc0ab88b69cd7 0x18e03181969cdb 0x1e43d781570f51 0x234a737c1a1033a))) (q (q (w 0x5a427b4e559caa 0x21946fb888a9ce3 0x236c53288d69bef 0x21dc11e88d49ce7) (w 0x39de3c08c0a9ceb 0x16c2739ce7311b1 0x1c6c94e79848e 0x173c5eb4d938016)) (q (w 0x173e32c865b0c46 0x188a5ebc2cb0571 0x2f143b246239b12 0x2c561f28b149b13) (w 0x39ee3f4814710d1 0x9e273ec1e70b61 0xb5405f4935926a 0x339e16b8ce6817f))))) (q (q (q (q (w 0x3432725c3691c95 0x14cc6984d0d8a6e 0x379629d8de49a63 0x363a575c52115d5) (w 0x155c3af4d8f83f2 0x34be0f18d2e8ebf 0x13822ddc5570b75 0x74470444e18732)) (q (w 0x357629b8d5c9cff 0x37a2370c1bb0dc1 0x155c5094de98376 0x272e0f089ca9427) (w 0x373a687c53b1a1d 0x14cc53c4dcf8a6e 0x2cb629d8b2c94f3 0x2baa6acc5331ab1))) (q (q (w 0x15646974aeb8c26 0x1cee333873a9a5f 0x333257bc66715ed 0x313c6b64e8184c2) (w 0x204a741c97b0cb2 0x135c3ce4da59b4a 0x3ac53e4e858f76 0x219e2d188669d0f)) (q (w 0x1fa2744c14d0ffd 0x3232745c8690a0e 0x6c43fc4e8d8366 0x20fc43d41b1902e) (w 0x228426b87d6907f 0x1fd40a688ac9143 0x31160008c449d1f 0x1f6440b8e870ff1)))) (q (q (q (w 0x4f654c813c9d0f 0x2a664518e8710e1 0x2c7a0d8c1b10fb1 0x11fc5544b1f875a) (w 0x32fc1148e769d0f 0x11fc27a4c0b9816 0x2a961a98aa49cef 0xeaa51fca3f1a81)) (q (w 0x1e46464b819702 0x3a4643487e90f52 0x203a731ce631015 0x27e2749cdc11b66) (w 0x79c6bf4e95868e 0x3a5e08b89829aff 0x308274cc37d102d 0x336c1c84e9b82d2))) (q (q (w 0x64c1b5800c99b7 0xbc018852d1c72 0x2a24582400d81aa 0x11d42fb4b0581c2) (w 0x63e0e8818e9c73 0xf3a74ec51f09f1 0x4472243cf9262 0xac45fb4e4583da)) (q (w 0x1e963d28d3097ef 0x17a2151c3490545 0x211a74fc1e103c6 0x9746c74847861a) (w 0x27aa750ce6b13ca 0x39aa4f5c9050dca 0x386a751c9e504ba 0xb2c64146538ca6)))))) (q (q (q (q (q (w 0x386e126892a9907 0x3a96029804b07a1 0x3a9e06580cd0bf5 0xb2754c11714a5) (w 0x3aae5e2853906f2 0xf242b885811d31 0x2f141188eab0422 0x3ab622488169d57)) (q (w 0xb26c0cbf91b01 0x8c41be8ead0a72 0x108c6a4423186f2 0x2fd652083ab17ea) (w 0x6241bc837d19f9 0x11cc1e0853f17ea 0x131c6ce84cb09e2 0x3aae7558231023a))) (q (q (w 0x3aac1bc837d02f9 0x3aae1ff8c0082fb 0x286a29cc539102d 0x11cc1e083ab0832) (w 0x8c408e84c70996 0x286e366817d82fa 0x370c407853b1115 0x132c1e3837d1b87)) (q (w 0x5f60be8a1b023a 0x31a250dcd9d0461 0x3ac61188eaf823a 0x11cc1e08d4108b9) (w 0x3ac45d28a710996 0x8c408e817d0a26 0x11cc5c8417d9436 0x1d9a50dcaa10996)))) (q (q (q (w 0x291c0d78d411a16 0x6e43e647678752 0x3ac43b38a1a9723 0x5f6118811d02fa) (w 0x1d9e40b853b1125 0x5f61be837902f9 0x8c408e844f1435 0x287c50d417d82fa)) (q (w 0xfe45e04a1f88fe 0x287c2a78a1b1a22 0xde4118811d02fa 0x1b340bec231178a) (w 0x5f46348dc28463 0x223a0bec231023a 0x5f2118c8ad0a66 0x14cc449417d86fa))) (q (q (w 0x14cc3d746cd9162 0x28242998cfa9437 0x25e64d38978943f 0x20aa5d2cd210fd1) (w 0x26fa29dc7130a76 0x20ca5e0cba5134e 0x205a389c7130a6a 0x38e229ac8b10a6a)) (q (w 0x11d44b248338c26 0x348652a896499f7 0x259471cc475098d 0x14e629c88a29d63) (w 0x1cd2677ccef09f9 0x3ace29c8e9702fa 0x11de50a8477098d 0x14e46e18117087a))))) (q (q (q (q (w 0x1c4e0be8eb30e26 0x11cc518ca3109e9 0x11cc4b24eb392ca 0x173a75bc9491d6b) (w 0x2d1c2e881f904d2 0x173e2898a7108e6 0x2c0b4836d00c5 0x2f6c55581d901ba)) (q (w 0x2e9c2e740638012 0x1c4c75b853881bb 0xfec27a45cf92b2 0x1c4e2398aa88ba3) (w 0x2f022e7c5cf0ecd 0x127c09a4ba7861e 0x173e2e785349783 0x1ab25edc16f188d))) (q (q (w 0x14dc44b4c4782e6 0x2f8422e48a7914e 0x24be0b9892e9d6f 0x13ea75cc35d12d1) (w 0x21a21fdc3fb02f2 0x226275dc8650a66 0x290275ec8b70a66 0x17445384ebf8e26)) (q (w 0x1bdc11b81ec8ba3 0x1eaa760c8791122 0x14cc3f84a1b9436 0xbd42b84ec38fda) (w 0x3b1e2c183bf1d8b 0x3b26538840509e9 0x143c2398e970a76 0x113c4b38dc30756)))) (q (q (q (w 0x5f60be844908aa 0x3b161df83df1d89 0x25920bec17d0b9d 0xdf40be45cf95e6) (w 0x312632f8c4882fb 0x251e32f89470c95 0x1d9a585cb0b14e1 0x31429d4ecb9482)) (q (w 0x2a8426384f91d92 0x259c2278a4108e6 0xcc411985ae8a77 0x24c2198c4190846) (w 0x1da41d58771191e 0xcc62ff829d0662 0x37229dc53b0ecd 0x5f442d40dd9482))) (q (q (w 0x3ad4518853a8ecf 0x112429c49678a76 0x14d229cc53b12ce 0x14e429acdc30892) (w 0x11fc5188b0a8a73 0x1d4e67387528a77 0x112421e8aeb12c9 0x28c62a78b1892cf)) (q (w 0x256429c850f1d95 0x17f468d45398a72 0x14d2647c63b05f2 0x310c58c45358a72) (w 0xb9a29cca55159a 0x366451b4dc3840e 0x12845708a369b33 0x69c29a4eb58936))))))) (q (q (q (q (q (q (w 0x25a2766c4fb1d97 0x7240d78d951c52 0x27bc43649698a6a 0x7240d788c90fea) (w 0x287c75c48c98a6a 0x81c4964eb99d7a 0x3b460e0879c9d9f 0x1efa75cc1bf1d71)) (q (w 0x22ba769c79f0386 0x24b276ac8910a66 0x69427c4ed7852a 0x29c276cc535098e) (w 0x226276dc3a908f2 0x70c3cf4edd8a6e 0x7cc6764edf837e 0x31ac53a4ee183d2))) (q (q (w 0x14d40be81af039a 0x216c76788c69dc7 0x365471489be9d9f 0x3b9e08a89d89dcb) (w 0x141c7724ee98a6a 0x3b963fc88db1162 0x3b92770c1eb1dc1 0x3b963fc87b70382)) (q (w 0x1f62768ced10f7d 0x3b82775c7b70386 0x45423b4ee19dd2 0x7c46bf44778a6a) (w 0x3ba61bd80749aff 0x1d4776c37b0a69 0x3b2c27c4eef82fa 0x295c0ba8ca29de3)))) (q (q (q (w 0x3bce29a817d08f2 0x14d41df81a90995 0x20a457d88649deb 0x26dc1d6807d10f2) (w 0x290c1bd81a90996 0x286c0d7895d02fa 0x22ca4dbc535039e 0xcba299c8950a66)) (q (w 0xd3411e86cb1c5e 0x38a46ca864c8d97 0xf042624afb91b6 0x35fe0f58d7e9def) (w 0x22a25c2c1731709 0x14dc3f64edd9dba 0x14dc44a47ef8fde 0xd744a348a5914a))) (q (q (w 0x3bee66288e29df3 0x213a4dfc5fd137d 0x21460be88510a6e 0x1f3e3e685370f9d) (w 0x2ebe29a83c7175d 0x18fc52d8a350be9 0x3c466e88649dfb 0x21440be80750a6e)) (q (w 0x3282780c37b1dff 0x36dc2c0856d044a 0x32745438a1e9943 0xdec75d81bf174e) (w 0x2d3c2638a4501c2 0x3af4761849b0942 0x14d44ad8c7b0756 0x13fc0be8a4312ba))))) (q (q (q (q (w 0x1b32543ca3d0842 0x2a1e5438c9d88aa 0x12845548ac10d99 0x2a1c21083ab0936) (w 0x131a543cc9d12ba 0x3c1623a8f039466 0x1b2c783c37b1d75 0x3b0c39d86e50daa)) (q (w 0x14fc50d81af0392 0x290c29a865f08b6 0x3be2365ca3d02fa 0x2eb429a4ef9837e) (w 0x2a1c36586cc9e13 0x73429f46cb9daa 0x3812786c5351e17 0x19dc37287150f22))) (q (q (w 0x5241c7887d1062 0xd3407180ed029a 0x197c14e8cdd13de 0x11d455447159ae2) (w 0x1902787caf11c0b 0x2acc2c0861d063a 0x1c547834f119582 0x14cc78882310a86)) (q (w 0x29042478f0f0aa2 0x3b0c0d78ed50d9a 0x14d429f82ff0392 0x2a1c3658f0d148a) (w 0x1b2e0be8a4312ba 0x2a1e3068ceb1c45 0x18646758a970cb9 0x1b2a32ec17d1482)))) (q (q (q (w 0x153469046cb993a 0x236264ec6cb0b9e 0x1b2c22584491dca 0x4a40be8c6b1a43) (w 0x1b2c2218c9d18f6 0x2d3c24d8964993b 0x1b2c29a8c9d1222 0x3276365853d12ae)) (q (w 0x14d476aca331d61 0x3c1e3658c9d1dcb 0x31ac29a81c91a41 0x327429f817d0252) (w 0x7343ec4d219e0e 0x14fc36584490a6a 0x1c52690cc9d1a42 0x231c3fc88710a86))) (q (q (w 0x5f446b885b119e 0x7240d786cb0892 0x53446447158a6a 0x72445687f510da) (w 0x5344f748c98a6a 0x1f443e387db0f7e 0x123c77687150f92 0x11244b385511816)) (q (w 0x34847868c6b0d96 0x7240d7817d193a 0x14fc36589650a6a 0x1cd238accf9193a) (w 0x14fa0b6c16d02e2 0x1544663417198f6 0x1b2c5d7817d0b9e 0x14d475a8f028b9f)))))) (q (q (q (q (q (w 0x110c2e78a37093a 0x1b2c38a89650892 0x173c52886ca8b9f 0x29042398b0a8b9f) (w 0x1c562e7853d0d97 0x14f423f85d11dc1 0x3b40384a518b9e 0x88c4b680a901c6)) (q (w 0x1d2c2be821b0512 0x18cc28486f70df6 0x365457d84db09b2 0x25f43be868d12d2) (w 0x3b8c37386e90dd6 0x22f43fc8e290fb2 0x216c46c883d1106 0x6bc32f87151126))) (q (q (w 0x14d40e68c6b0392 0x3c24528855b02fa 0x1c436587b680e3 0x14d42e7853d039e) (w 0x173c6ce8a5080e3 0x86e22a8ebe8153 0x346c37285091409 0x3b8c2a184db09b2)) (q (w 0x235c46389691b2a 0x220c45e87f90fb2 0x137c038821b11b2 0x7240d784a90b9e) (w 0x5f429a81cd18d6 0x1b2c46740718152 0x1c62e7853d00e2 0x375423f8a1d1615)))) (q (q (q (w 0x287429f40a98b9e 0x346a111c4550437 0x35043fc87b70382 0x1c5627f850f0a2a) (w 0x23641808d950a7e 0x2a40be822310b6 0x3b62038c0710b9e 0x29041118a1d08e6)) (q (w 0x173c03888db08aa 0x11fc23980dc80e3 0x173c03885131616 0x2a64ac8eb280e3) (w 0x2f82038c0710b9e 0x3762898a1d1baa 0x106422e8f110755 0x2aa426381a509ee))) (q (q (w 0x73c78680a902fa 0x13de29a80dd0a7e 0xeac20c8ecd0a7d 0x15445f084f708e6) (w 0x1c42e780dd0a76 0x374519853489ef 0x190229dc5cf00e2 0x7c418e8f090b22)) (q (w 0x1954169836f03ea 0x108c49781751a92 0x24c45138b3109f6 0x2c2c3c284810a76) (w 0x7240e784f70cba 0x2a406e8f0d0a7e 0x173c29a817d00e2 0x2a65208a4c80e3))))) (q (q (q (q (w 0x254c2e7850f00e2 0xb4e21085cf0a1e 0x1f3a27bc9e110c9 0x7240e687ef1e02) (w 0x290476d88a50a7e 0x1c416985cf0a6a 0x3bca29dc071149a 0x1b6c3aa85a10a82)) (q (w 0x1fe41a9823d065e 0x4fc0ba816310e2 0x11e427a84f907ca 0x10a44cd8bdb119e) (w 0xb4c21e84430756 0x14ec22485350b9e 0x1124180885a8cbb 0xdec43846db82fa))) (q (q (w 0x235c36d89e112d3 0x10a429a899b0cba 0x216c46c80711146 0x10a629d844902fa) (w 0x324c14e817510e1 0x235c2fe849d0956 0x10a44b38ae90db6 0x228c46c885b0756)) (q (w 0x1c42e7853502fa 0x110c224843d05a6 0x3c44fa42d38a76 0x1f644388e2911ae) (w 0x7240d7817d10b6 0x5f403880750a6a 0x12ae50e8eda8853 0x29342e784551482)))) (q (q (q (w 0x6bc6b3465d80e2 0x3bfc62487ed0db7 0xbfc1a7865d114a 0x1f3c76e886501e2) (w 0x1d429b85cf10a2 0x3bc232ec17d00e2 0x173c29e896508f2 0x10a24b6c5cf1416)) (q (w 0x10a632e896d0892 0x173a4b6ca0b0b9d 0x10a429f865d12b2 0x2292214c53506f6) (w 0x7243f78eff150e 0x144c169853502fa 0x1c43e785cf0852 0x173c21485130a7e))) (q (q (w 0x11242218b3080e3 0x173c28982d3087a 0xb4c776807085a7 0x25b429d40718852) (w 0x1c629a8071039a 0x287c169ca6f1551 0x3b7c24d84a1174e 0x115422d8a4118f6)) (q (w 0x257475e84ff00e2 0x126c25082d28853 0x14f40388d3d0a5e 0x1b32169c95d0842) (w 0x2932214ca3d0852 0x143c50e8a411baa 0x236c6ca87148a77 0x173e2878a4111b2)))))))))) (q (q (q (q (q (w 0x19763f78eff1149 0x14ec0be8c6b0b9d 0x13da214c9110852 0x229c4528537060a) (w 0x5f44288edd00ea 0x18ec0e189be89ef 0xf7c17f834f1436 0x13fc1698c7b08ae)) (q (w 0xb4e0be8a431d7a 0x126c26380e119b9 0x2e7c63d83ab1d86 0x290c75d82d30a66) (w 0xb4e210817d12ba 0x6f41ef8c8f1975 0x1fbc50e8d411496 0x143c28a80dd1dba))) (q (q (w 0x13fc488842905a6 0x3c1452086cc81bb 0x1da2169c95d0a6a 0x155c284879109c2) (w 0x2e9c37280e309b6 0x29d466e8eb91df2 0x3af46b88ec3037e 0x14cc14e8a1f060a)) (q (w 0x10b475d817d1486 0x29141698a3d0a6a 0x3c3c52042d381ba 0x257436684550853) (w 0x117c39c8ce489c3 0x77443e84c70cee 0x38407180ed0292 0x31244f78cd90fca)))) (q (q (q (w 0x1e442708533053a 0x3b0c37286c90daa 0x72417f834f071e 0x3aec169853f035e) (w 0x3af4522895d1486 0x165c29a817d0cbe 0x3b82169c0dd00e2 0x1c473b84051b3a)) (q (w 0x25bc23c80a889c3 0x1b942fe86d5069e 0xc140df8a75165e 0x2a645384d710a2) (w 0x1fba216c42d0a69 0x219476e842d0152 0xb4c27080750a6e 0x13843e7817d01ba))) (q (q (w 0x235a054c2d301ba 0x29040be885b0662 0x34441d5433180e2 0x11cc0388ef51d96) (w 0x11cc22f833089c3 0x11cc52088d91db2 0x13dc06e82d31db2 0xcc60be8c6b0152)) (q (w 0xa1c12c812b0155 0x15142ae875f05ca 0x18cc354870f16ee 0x1df43468415105e) (w 0x136426d86c90f22 0x1ba43758ba5128e 0x29d42ff8c590dca 0x1ea43f4887306ba))))) (q (q (q (q (w 0x21d4425886b10c6 0x1c42cb865f0662 0x13dc25482d309be 0x6bc0be8c6b0152) (w 0x2ae29a81cf0392 0x11cc2f38a411b29 0x1b9427c879108be 0xa744f7838f027e)) (q (w 0x1ffc43b88df069a 0x72405588e110c2 0xb4c29a865f035e 0x31ac05484f701ba) (w 0x2ae06e853f02fa 0x1e4409f8b070ed1 0xe3c3df86e5138e 0xd3c29f81af0392))) (q (q (w 0x1f7429a865f18d6 0x1f6c0be87c7053a 0x2a405587df0f92 0x14fa054c0dd05a6) (w 0x2bb2055c47f1db2 0x2ac5268a4108f2 0xb4c06e853f0a6a 0xcdc2398bf48157)) (q (w 0x2f840e48ed909c2 0x1972095c5350a7e 0x14d4095853f0392 0x2a4055812b0f9e) (w 0x14d41bd80dd05a6 0xa4452e87668153 0x12840708edf0bee 0x25947588cf719f6)))) (q (q (q (w 0x112429e89111422 0x2a477280a90896 0x259423c8ada8157 0x5f405580751ae2) (w 0x26c2055c0a900e2 0x30442d885ab048a 0x132c1e284390a9e 0x112403885350352)) (q (w 0x35c403a80ab0152 0x100c51840dd82fa 0x2ebc24d8d7f15c2 0x1c44b284770a7e) (w 0x374095c449087a 0x35c403a80ab0152 0x81c46440dd82fa 0x9661e489de848b))) (q (q (w 0x311c6428d7f012e 0xffc59d854f143a 0x1c429a80ab01ba 0x2a42218449087a) (w 0x126c5a740a99dda 0x73452080ab8a7e 0x291c1d540dd8a6a 0x7345a7893108ea)) (w 0xb4e29a895d021a 0x2e7c5238a3f08b9 0x257408680dd05a6 0x37629a80a9039a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,626446022704158281875865084041),(7,657604719695413264),(22,14362820694),(36,111611974123661),(38,8670987648569691422859),(49,2821383227403651632271058591972326056456749195),(52,1139544312226996437),(56,1917023),(58,117660227911766),(59,12322888963681947885575),(78,113260302041231),(79,963870386419859607),(84,16912679007),(85,968391028611735705),(94,64079857652130375701569672),(95,134700644655253),(110,138553096519775),(128,118477903405421912725274630),(145,1441220604194979857),(146,4722848418613416312911),(149,9298249002470830506079),(158,55616786528941771397922950),(170,122407096840658888262115334),(172,122407096840672632358789126),(175,1825580289944514897476308764278790),(182,1080966725577695366),(184,13423083677),(190,1499231),(198,121508115734677),(199,56825306493165181198278796),(216,1080950782457741345),(237,80273610948643),(242,91819019944070),(243,94018043199622),(244,98416089710726),(245,124804368777350),(246,14905419600110310195234),(247,92918531571846),(248,95117554827398),(249,99515601338502),(253,16175046813),(261,10847144912192706764806),(262,1139547611097563356),(265,100066833784966),(269,14698479776),(273,16175030432),(277,136905372827817),(280,1035947774887903327),(288,10994736881380184383498),(290,4908912642395095600446168950562855),(292,102266125508746),(300,8671010166567827783815),(310,8707655931444491026493),(329,1139547611030405327),(336,11289668611578937106450),(337,92487031332919954129707026),(338,11289920815357093109778),(340,1094501713648107550),(343,1099011913835569335),(346,837769598330101906),(347,1089973376620331187),(348,1089973376486105234),(354,14020966716625668972576),(361,1094494570044137567),(373,1121524415823773900),(378,118210789040295),(399,136351858475181),(403,11142108172536653242382),(412,9335147000265996673211),(417,316949224343168704206558650393),(424,11585118260682304167978),(431,2515266397298923014271456770277404),(440,5111711970866114490478215791067284),(441,9335151509361906786461),(442,38689869460746878073749542),(451,14765203601),(465,14499591248083033849922),(476,12027664488512367419398),(487,8486470661089331953798),(488,8486466158039661658246),(494,1094502817254269082),(497,1049431081818857606),(503,2028466291749516073564784185065478),(505,1360130521396756497),(507,38689094629935189449990173),(509,990912328303599755),(517,599233709292125307270466224332),(523,68457777383735339923533166140278956061),(526,129207784546474),(527,104575551798932480008347677),(532,9187573055922388975816),(534,14765236319),(535,1396182408629731369),(543,16174973135),(553,16174973073),(567,12470404365078758055954),(568,12470512453668838203410),(588,120410617782426),(597,8966171582546465898696),(600,1360145915297710094),(602,35063091988392191936053318),(614,968389382498762887),(626,1116992773615460380),(645,247616118703174372530829410332),(654,121510733349021),(662,139103053611165),(664,12618090910408166268950),(665,1089990970416447583),(666,1294431),(668,623996742166846378499186073800),(674,194620672491619),(675,194621209395299),(676,1441220604195176496),(678,15705358563),(679,16242229475),(680,16242262243),(693,127558852821193),(701,767614100285683726121861111835),(702,1621353597059530792),(703,1621361843598065704),(711,1085494518957547689),(713,1139543208487010334),(716,517286689427102108695301729244003095109658),(721,9150422813659485626426),(732,16980451549),(733,32947139636544433371283490),(734,1639378441399271468),(740,1058458625931436205),(744,8634067138824709456011),(745,9298244509318241452204),(758,134705611301043),(760,9187573052623585460403),(770,117570471193471488694116358),(773,921139219441970303187357696050),(778,9150548930945954291766),(784,9150688575525389566132),(785,9150688575523980214422),(786,1135041812513841332),(798,1121530463808970936),(804,117570471175457090184601610),(809,9335137990317962666160),(814,73147908220992401047281689),(816,28992077918),(820,14351864145614343323654),(821,139104597450988),(822,14499438098204019736582),(823,14647012050793696149510),(824,14315123789751604543522),(825,2312442300355490579888528234397714),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,1117021357562339383),(830,3449143),(831,3837386676579871416342),(832,3514655),(833,3547451),(834,9298275992726473170974),(835,3318025),(836,2269453),(838,3481873),(839,3547409),(840,1139543212648317130),(841,6789217058629136621718),(844,3383583),(848,76473745650166568704188588),(849,3547423),(850,136905573703833),(851,14794739135668052885538),(852,3187043),(853,2069053383902744706177133699153926),(854,990912328437547147),(855,3186987),(857,14647165200672710262850),(860,16979845277),(861,4722848419710847377458),(862,9187573043827022823607),(863,576512432168812558),(864,3547439),(865,3186995),(868,3383607),(869,8892384606801786233038),(873,3547447),(874,3383611),(875,4722789854223926706202),(876,287236849089221411937397956634),(877,14698127393),(878,1139547611231822060),(879,14020088512500852293692),(880,4722789854222047428625),(881,80273610948675),(886,316941061880069820791631560718),(887,3547457),(888,3285347),(889,2028448957264014187361744988487686),(890,3318099),(891,14942313105852063088706),(892,80273610948709),(893,15052993570294320398402),(896,139104060145821),(897,282270278373146871828672757766),(900,576519582283063310),(901,3514703),(903,3187027),(905,8486488680436583743688),(907,9187577560622870315189),(908,1544798451580813394),(909,3449175),(911,3514711),(914,3383643),(915,2842911),(917,3514715),(919,1035926881885814886),(920,1058466323049701515),(921,1089970077414260850),(922,131951194357894),(925,1441218404903288849),(927,3449191),(928,11585073225236054728730),(935,28411306458600357314609166),(936,3416427),(937,7896026205551489114135),(938,3481963),(939,2974031),(940,9335137998562219237521),(943,32947139672586426409041964),(945,702641815480746012),(946,1116972981198831736),(947,16106905654),(948,13651153631026661179442),(949,35063092006408789468790858),(956,10551929453568162258970),(958,3449209),(959,1040449725315760270),(960,136355549880488),(961,134704335896755),(962,131955691208848),(964,4612231017210527318076),(965,4722789854223926640666),(966,15938563409164618137660),(967,576512433376854048),(968,3383667),(969,27918336094),(970,28186771550),(971,28455207006),(972,38689869442725882091987023),(973,12322906983029065572431),(978,1562807900677201990),(994,684627416971264024),(999,963883580156272664),(1010,11585118278274758623261),(1025,98968060395688),(1040,819735405792378934),(1042,837749804301860922),(1043,11806492700365767835677),(1045,927821796849270862),(1049,1139544310817661106),(1050,9003105606939157643476),(1052,2454431560583041301546289728946210),(1055,1540348726613663766),(1057,20771357884727134605634768046089519118),(1059,11806492734449621663761),(1075,9150548933144977547322),(1101,8043744286519219970071),(1103,11806492698165737947153),(1104,8634040080387332194393),(1137,133605361377478),(1138,196819561537603),(1139,196819561537571),(1140,113813011112078),(1141,2629919),(1142,11843233051280771596310),(1143,563001633689305117),(1144,1292603465826435104),(1145,10551947470165694996502),(1146,2941215),(1147,16980181152),(1148,1094503917638443206),(1149,3383599),(1150,28723642462),(1151,23287824478),(1152,26296202859679909463449626),(1153,4722789838828884639758),(1154,27717009502),(1155,4722911475605470642232),(1156,136349642858551),(1157,72538648572195291275821096),(1158,4722911482202540408888),(1159,3481959),(1161,1058466873409683663),(1162,74962367014719950362837190),(1163,14228775057),(1164,1360143716006101034),(1165,9039999100585275711690),(1166,4722789852024635015190),(1167,927827293534535741),(1168,131951864815675),(1169,118210788794503),(1170,10551947470165694996494),(1171,1360145915297792014),(1172,1094477525801844870),(1173,282280554095039643588122443794),(1174,1396182408629731366),(1175,990912328303370379),(1176,14430052502),(1177,1085493968262193286),(1178,28411527837543640338743310),(1179,837771247731761298),(1180,2629947),(1181,492749472505919006510441782558455633346594),(1182,13208332681419566997559),(1183,7932820615056929751176),(1184,16980517024),(1185,3481935),(1186,138549069357086),(1188,990912328639307915),(1189,2842939),(1190,3416379),(1191,2580767),(1192,9298212923638247186507),(1193,14228775116),(1194,16980353231),(1195,16980238496),(1196,14832853199),(1197,16980353224),(1198,119861130412127),(1199,3481903),(1200,810742502202212376),(1201,1396217599444312102),(1202,1736911),(1203,139104530284751),(1204,16107429946),(1205,2629943),(1208,1292563883072208918),(1209,2810143),(1210,2547999),(1211,4722830405312002261006),(1212,11585690271164783878194),(1213,139103053766856),(1214,3416445),(1215,990912324880752787),(1216,139104933011640),(1217,120410952876179),(1218,1139547611231699122),(1219,1094504467595583658),(1220,4722636725238116909070),(1221,16980517085),(1222,3416411),(1223,1134993976173994014),(1224,136350046101534),(1225,1139547611366039785),(1226,139104932995256),(1227,1135044010932404326),(1228,136353804197974),(1230,139104933011688),(1231,2744607),(1232,2914900833214291722257),(1233,9187577560622870315190),(1234,8486484121853924925523),(1235,138548934582331),(1236,1089973374874959933),(1237,8633787858466026315806),(1238,28411527819529241829228558),(1239,129206173802669),(1241,11585118287070851473434),(1242,1441222253261094929),(1243,65894057952691829588033561),(1244,3449203),(1245,8634062630277010899082),(1246,101716705247376),(1248,1035947773277192231),(1249,616564261504849560192244039702),(1250,1855553419247812640),(1252,2029367051181713702926),(1253,2028404386284037923462673126735878),(1254,2028404384168011861222355525255174),(1255,264949393987766173110248816646),(1256,52174511276858908223245567086349860904),(1257,1117021362931564587),(1258,3416435),(1259,1396172513092231190),(1260,133605092409491),(1261,1612345298024710199),(1262,129207784136843),(1263,1058466322848465038),(1265,11806492734450561318944),(1266,1139543212648317098),(1267,7505387898412236316570225952514146),(1268,139104597278781),(1269,626464155521392693811075285024),(1270,1139544862318485724),(1271,284754923200821343185275166746),(1272,13651108582383788974135),(1273,1139531116342493384),(1275,990912328639144083),(1276,3984978645767349035034),(1277,1103514963975757970),(1278,139104060121269),(1279,66195662330929307807113371),(1280,11142297334716589015057),(1281,3568546647687712776215439100349208780087820320),(1283,1914089222441812010),(1284,9298248997517256466510),(1285,14698537120),(1286,1058466323049865370),(1287,1139547609218121885),(1288,16107307057),(1289,37480722140563735033741346),(1290,118211393167510),(1291,118211393183894),(1292,1094495120404332698),(1293,981897978128883728),(1294,14832853192),(1296,10551929440923711389721),(1297,851282596235452572),(1298,14228750535),(1299,118211728728214),(1300,121510196510920),(1301,1049465171444646094),(1302,113643749955257344492765209),(1303,14765252763),(1305,14765252759),(1306,833265998635532440),(1307,1121530463741853896),(1308,117112149631127),(1309,233649442471950),(1311,118208238633105),(1312,1974484),(1313,981897980679020598),(1314,981897978665754648),(1315,1679520),(1316,16980336800),(1318,131955758317663),(1319,1035911480870232088),(1321,133605361377430),(1322,133605831188693),(1323,1094498968963555482),(1324,139104597270716),(1325,16712106153),(1327,819734300642762767),(1328,1094498968359362743),(1329,2028466291749516060052333485178886),(1330,4612231017210527285304),(1331,4722789871818260496410),(1332,563001634427633696),(1333,2028466290842674116885172300431366),(1334,15503794342),(1335,1099011915513651410),(1336,8634067138824709456076),(1337,232749654376493142173167042574),(1338,1441220603993653277),(1339,131955691208861),(1340,4722776353871411855374),(1341,104576031414278396255133725),(1342,86441664356061815668711446),(1343,64987548258139110620332170),(1344,1139539913509396685),(1345,1139539913509298381),(1346,1099011914909311159),(1347,9335174031209676587160),(1348,4722789838828884672534),(1349,14955417426364607916704153666395979791),(1350,38689094571355955815170065),(1351,623993417178057513059625566343),(1352,1085494518957400233),(1353,38689094625413994817773590),(1354,4722929496601989464156),(1355,136905574195437),(1356,5801363422547628973613459480231968),(1357,4722789853673566847002),(1358,1950127361886519325),(1359,38690090763120168722120729),(1360,14430126215),(1361,136905573720217),(1362,11585118260681968443421),(1363,1950088878576943126),(1364,1035946125889749192),(1365,136904768413865),(1366,15906537672),(1367,1414162721943052317),(1368,1639378441399263276),(1369,136904701657257),(1370,9187577560622870356153),(1371,15385688009759605358652),(1372,65894353303314524758671559),(1373,73450914556265487358607560),(1374,8560329705974331457736),(1375,1040455772629557383),(1376,136905574195431),(1377,136904768659667),(1378,1139547611231781084),(1379,14020628948305098539068),(1380,1121529911972389045),(1381,1612413468148555846),(1382,9298276039463033012434),(1383,891425031574011810672575840326),(1384,11437373169657520209951),(1385,1441220604195110944),(1386,8707921672962785788108),(1387,139104597410005),(1388,139104530301141),(1389,1058466323251216591),(1390,139104597409992),(1391,1950089428668399638),(1392,127008023134415),(1393,10551893412126692425745),(1394,86441553801710807428620317),(1395,133605831123122),(1396,9335151511563212128460),(1397,9335147007963584700620),(1398,990912328638931103),(1399,15089999657227509891106),(1400,1121529914053157077),(1401,1094501717474189519),(1402,104576695564619044209549341),(1403,544987235649716256),(1404,316944992291134308760793899037),(1406,12507189738243388162054),(1407,4929066279031579845472555744329754),(1408,127000640020519),(1409,10551947485558790660121),(1410,3712072192162342348069982219485208),(1412,120960976576539),(1414,133605361377485),(1415,1121528813870096557),(1416,576512433376919584),(1417,1292603465826500640),(1418,129207783759947),(1419,1139531116543705242),(1420,9298240006267967611082),(1421,76171292834334579537576138),(1422,9298240006267967471818),(1423,14428987415),(1424,2028466291749552967052931537059858),(1425,1666466567536140370),(1426,1950089428668301334),(1427,76473450479738995181469900),(1428,262474119589653374185372729350),(1429,8670960626971927077021),(1430,4722722284834474115089),(1432,76473745650166570851860680),(1433,120960977616923),(1434,122407096840658888262115343),(1435,9335174027361318961352),(1436,120960976576587),(1437,76171182131347190535807180),(1438,14429634643),(1439,38689869460746878073782314),(1440,563001634427650090),(1441,12765709898993713274909),(1442,1139543212648267957),(1443,9335169527061367455956),(1444,856755460423944312410004381770),(1445,901329760961706433388141428779),(1446,13355960682703672369226),(1447,118211594150041),(1448,123323642009937538569273382),(1449,59485386955573298366970991795922845730),(1450,1089990971021230278),(1451,1089998118048161993),(1452,1085494518957547718),(1453,1085494518957662409),(1454,1666456664482406450),(1455,1121523315976626377),(1456,8966203116541158547657),(1457,132506990485680),(1458,118210788843673),(1459,127008022667399),(1460,76171477315286115515269330),(1461,1094504467595583690),(1462,1139544311555875029),(1463,118210789040281),(1464,1139544311555596466),(1465,76473450488742895968469198),(1466,12322848430735546228806),(1467,916177787583101432530488442964),(1468,1085496717980950733),(1469,1630361895557636173),(1470,13318999609771288756258),(1471,7490215850328657715346),(1472,1040449725651370188),(1473,8966104026352293486731),(1474,1058466873409265803),(1475,1058466873409495179),(1476,1058470172011749515),(1477,127008761258150),(1478,73450951463264434129682638),(1479,127008022642823),(1480,927825091356794911),(1481,14430126281),(1482,1396214294534086678),(1483,1855553418979311648),(1484,8929215044004330766538),(1485,132504976867343),(1486,136905506611381),(1487,133055538454729),(1488,1666466566462398514),(1489,120960977158219),(1492,576512433108287505),(1493,136904768422005),(1494,127008022716551),(1496,118210990096519),(1497,1044962122311057576),(1498,127008023060630),(1499,16712106041),(1500,1121529913650512103),(1501,12618090908207934595091),(1502,1085496717980852429),(1503,1121528814004502732),(1504,7859263322892843270280),(1505,1121523315976560841),(1506,127008022913159),(1507,1135044011537268957),(1508,9298280542513911357661),(1509,1135044011537342665),(1510,8486497687635368706248),(1511,1139539913106604205),(1512,9335110971468507898056),(1513,11806492736649853075488),(1514,1441220608355901472),(1515,1103514962096447634),(1516,136905372786914),(1518,1139539913106481325),(1519,1139547609687875765),(1520,138555177189577),(1521,833265998702633112),(1522,4722888963654916227154),(1523,13208990287230585585702),(1524,4125806661722910743014263376384913609589063714),(1525,1139540462862180509),(1526,1139539913106366621),(1527,136904701305001),(1528,1139547611097555113),(1529,97318256050320),(1531,1094498968963309715),(1532,139104597278893),(1533,12416606363),(1534,1099011913835552923),(1535,86441664338046867269173273),(1536,120410080870554),(1537,1121529911972421813),(1538,1139544862318100653),(1539,13097638680886774136866),(1540,282282369181081190045405478946),(1541,9150666051479267893455),(1542,8929215044004330725581),(1543,1139547061072363626),(1544,1058470170803519626),(1545,136903493353653),(1546,1139547611030405333),(1547,134704336044232),(1548,851282596570955932),(1549,921139219441970303187357958226),(1550,15089887040847741206545),(1551,1103511116020621519),(1552,986399382491603098),(1553,13651153627726985224245),(1554,9335169527061300281544),(1555,1089990971021189321),(1556,13208413748962376736809),(1557,10551929453568162258958),(1558,282280554205729115229634494482),(1559,1062978719843827884),(1560,1121530463137849543),(1561,127006881923177),(1562,1121529913046376658),(1563,16913399937),(1564,9187573055373639852232),(1565,1094495119531794579),(1566,1121529914053189863),(1567,1094503367748329685),(1568,851282596369686674),(1569,121510196502728),(1570,1338782651207984607975840436797446),(1573,1044962121035997319),(1574,1666466560019677234),(1575,9335169527061703000269),(1576,136904768299161),(1577,136904701190297),(1578,1414162721406165018),(1579,29922832695026112912244742),(1581,232760536037143348928926007322),(1582,118211594543305),(1583,1094495120404373705),(1584,139104932528309),(1585,16174530575),(1586,232749654376493142173167067150),(1587,116009685147786),(1588,118211392749703),(1589,136351656902713),(1590,1094503917571096746),(1591,9335174031210683621558),(1592,114852675792881974466011165),(1593,819740897712545809),(1594,8043600130098720235574),(1595,9335169527061300076717),(1596,1747451634491203618),(1597,14832697501),(1598,11806492700365566509081),(1599,1819509228529131554),(1600,819754099772031030),(1601,139102986346675),(1602,120960977551507),(1603,601707171482019217629267410998),(1604,1094498968695120058),(1605,11585118287072999202845),(1606,10551947455322220896270),(1608,1058472916629209118),(1609,1139531116342476954),(1610,927841589400092687),(1611,14430052375),(1612,118210788909194),(1613,13355929156955920539687),(1615,98416425255046),(1616,76171514199766513923932342),(1617,8966135548799832473746),(1618,28714165179367012799029270),(1619,1094498968963571890),(1620,1094498968963571893),(1621,16616688737389691836617105506075492358),(1622,73450582456316567458594962),(1623,1040455772025569414),(1624,127008023109782),(1625,1085487370855989264),(1626,11806492700365230940177),(1627,118207903088787),(1628,1630427866859126826),(1629,16711753912),(1630,1135039063399309484),(1631,1040455773166624934),(1632,120410080862362),(1633,986402131404865678),(1634,1040449725651321031),(1636,1058470171944542378),(1637,255045873673483131460744527882),(1638,98967590625448),(1639,4178636939805184104236677517795350),(1640,129206173646957),(1641,129204025663563),(1642,1878064824006098994),(1643,576512432571498534),(1644,11437499272096421175334),(1645,4722636725238385393696),(1646,34760122461037210118594582),(1647,128107534688406),(1648,10551947481162623221791),(1649,11584825526706189508647),(1651,711652309847171095),(1652,1080949680864993339),(1653,1121530460318908568),(1654,9298276039463032750258),(1655,8929210537655118545042),(1656,9335146996416699236506),(1657,1121528813870399654),(1658,166037463367722),(1659,13892845725),(1662,837756402579759239),(1663,8671005660219421343883),(1664,8634058074443668545626),(1665,136904030462136),(1666,13651113095330943262770),(1667,9335174031210683580598),(1668,86871082917903),(1669,113260302041103),(1670,1504258906229694478),(1671,576504185160458262),(1672,129207314784410),(1673,7600896314770914394139),(1674,1080966175754780699),(1675,1085496717980573866),(1676,12281397278),(1677,4612208486565456117789),(1678,837768498281513018),(1679,810742502202261534),(1681,495226796502223161188336926854),(1682,8523413693231168536710),(1683,1094503917571063974),(1684,1094503917638443174),(1685,995415378779332754),(1686,1139539913509134509),(1687,37783396502000237560561704),(1688,1504261105521385542),(1689,1135026967093182620),(1690,1139547611231781052),(1691,8486321992267675230262),(1692,10551960991959693385750),(1693,1135028616763613340),(1694,1135026966354985116),(1695,7933045807683017572498),(1696,1736849),(1697,1139539913106628796),(1698,1058466873409249419),(1699,1974473),(1700,139104060244156),(1701,1121528814205984944),(1702,1139547611097538781),(1703,9335174030106943537182),(1704,76471531802146809119441040),(1705,139104933028081),(1706,8043492043707663343646),(1707,139104932765865),(1708,12765628834750780792858),(1709,1139544862318485692),(1710,10551929466762301792281),(1711,990912328639144093),(1712,13892837533),(1713,1630362445917470779),(1714,1802273),(1715,14698152093),(1716,15772262570),(1717,139104932503705),(1718,1139545409590984885),(1719,8855504629451973951669),(1720,14630510679),(1721,13208386729564038815782),(1722,119860593516682),(1723,1058466322848104590),(1724,13208337187767973437495),(1725,549957784193497929607120731413282958934050),(1726,9150666051479267508390),(1727,9298240006262598221958),(1728,9335151500564874297500),(1729,1116991675178483832),(1730,14942159955973921456143),(1731,13355924648408021327914),(1732,74961924180243597642252408),(1733,6715326496793754263686),(1734,13651113095330339184727),(1735,9335169527061702738093),(1736,124806650757288),(1737,98967590600871),(1739,9150404784419448447030),(1740,76171514204273412019036360),(1741,1099011914909573335),(1742,133605361377415),(1743,990912328102273181),(1744,9335169527061367193780),(1745,69823804974949733793865862),(1746,8486430102296889712670),(1747,1040418382992457758),(1748,11437499272096421175318),(1749,1360119526280503334),(1750,1094495120404078731),(1751,927840490828922958),(1752,1035941176207327271),(1753,981870484633411611),(1754,708167594684214036332414230542),(1755,9187564043226314096808),(1756,995413728840712327),(1757,963853886832238615),(1758,1053944579600334891),(1759,14430126103),(1760,711654509138894875),(1761,1396172513025081366),(1762,7896044219949998620695),(1763,963870386016215063),(1764,8486186851288941322263),(1765,76473745663672971553325268),(1766,810742502202146832),(1767,38689869460746877604061239),(1768,3948013091777675517969),(1769,1117019163639873575),(1770,133605361377481),(1771,11437373169657520111647),(1772,411077715929231053555777610326019267510278),(1773,1116992772810154000),(1774,1139544311555645621),(1775,11806492700915456532505),(1776,11437247068317056942099),(1777,950361788171845811),(1778,2914801757321091604502),(1779,16979828889),(1780,4722789852023024173073),(1781,16644964481),(1782,837769598330101899),(1783,9187406391946964574286),(1784,118211594313875),(1785,6936696433977169379421),(1786,247607957051781775102520213519),(1787,5801308950768048777645504607141920),(1788,1711436585126035516),(1789,963857187447382031),(1790,91284894117785883143143462),(1791,1058466873409659027),(1792,1139544311153205436),(1793,132505513148432),(1794,8966153565948933161160),(1795,1085496717511073962),(1796,10738704529),(1797,117653515804703),(1798,8966099522201434030248),(1799,136905507086567),(1800,139102113734801),(1801,96723215973965199523151904),(1802,9335137998015349260457),(1803,614073271440088721703009779742),(1804,86744375574962615928217629),(1805,2312442299146564760276648040136722),(1806,9335137998015349203089),(1807,14765236377),(1808,139104933011625),(1809,1139547611231649980),(1810,38689869402176441069002778),(1811,108816532174561988472799270),(1812,138554572505149),(1813,1080983767805583387),(1814,6604510890821396422682),(1815,8043708243427744768027),(1816,4612109406824099479583),(1817,1693423836756484184),(1818,136905372786872),(1819,15827716260403152658446),(1820,133605092925590),(1821,96723363809133164656787488),(1822,134702188298408),(1823,1612413468081176614),(1824,136905506594969),(1825,13208332681419566997542),(1826,16616688715104353277841031299877453839),(1827,1117005969499996217),(1828,810742502202245148),(1829,1139514620849135674),(1830,131953476337832),(1831,111829881506892948957519927),(1832,13208386729564038815799),(1833,777502516148493557006649753720),(1834,777502516148493539412584661112),(1835,131957100331051),(1836,927843788423381007),(1837,8670956114573656211590),(1838,9150269673679834308631),(1839,1080990360245231687),(1840,139104932520117),(1841,5801279234161443803774831741747232),(1842,708177872398634426966338699295),(1843,8670987648569691291786),(1844,76473745663672969002844328),(1845,9335137998015013798060),(1846,9298140900131283918875),(1847,708167595791243879977809338390),(1848,8117553796212875042955),(1849,76171477310785255472037944),(1850,1135035761441079339),(1851,1094495670428688586),(1852,1058470170803527819),(1853,8043618171433854951451),(1854,8670987639219748421766),(1855,10537345169),(1856,130304208887976),(1857,626472622208528145703354466485),(1858,9150269686874108518416),(1859,8966153568148090634440),(1860,9297861642867312123931),(1861,8043618171438351753274),(1862,10551947454772330766350),(1863,8486484144393913065499),(1864,708167595791297950662873317407),(1865,981871590654828571),(1866,6973355707450805149722),(1867,120410953146515),(1868,16107626526),(1869,986399382491603083),(1870,1139531116342124698),(1871,203417369329699),(1872,76473708765689471985008826),(1873,9335137998015013822650),(1874,8486466158036507517062),(1875,133605830647955),(1876,1094495120404177043),(1877,1058466322848481434),(1878,13892829214),(1879,118211393020039),(1880,133605092876438),(1883,76171514204273410408284304),(1885,981897980947456058),(1888,318538525087338821254070603741081563889698),(1889,981897978934190108),(1890,127008023060663),(1891,1085494518219350199),(1892,8117553796213143863435),(1895,11438062316066542919730),(1896,702645114417455128),(1897,702645114417455132),(1898,1094495670160187551),(1899,11437526324480443850790),(1900,8117553798962191016031),(1901,8966171583096624423118),(1903,85771570913305),(1907,133605092483219),(1908,117659959287894),(1909,131951597060129),(1911,14362075222),(1915,968389382095683719),(1917,8966158071747718054092),(1918,9187577560622265974936),(1925,14765252761),(1926,14765203551),(1927,75264598474116210959696072)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2872198cf0d0151 0x14d408683311262 0x73411143318152 0x336a23bc535066f) (w 0xb3c06f44db8466 0x2932270c1350276 0x37419880a908ee 0x434758812a81bb)) (q (w 0x7340be837b00ea 0x4ae06e85350152 0x3740958a0b1ae1 0x2a629a80a9039a) (w 0x289c06ec4230b55 0x1c42a584750756 0x2ca2095c931098e 0x3b40a481dd0736))) (q (q (w 0x27bc66c85e901c6 0x4ac2998cdd053a 0x117c37286c90f22 0x3aec2638231136a) (w 0xbfc1bd81a9136e 0x7240e78ec31436 0x165c29a865f035e 0x5f4521895d00e2)) (q (w 0x81c11840ed948a 0xf6c76188f9194a 0x1c44ad852907be 0x29140be8a430152) (w 0x52629a837b1d76 0x522118c0ed0a7d 0x2a4118895b192e 0x2e7c4ad414992ba)))) (q (q (q (w 0x3b40a4853f0463 0x3c32076c95d0152 0x257407682d30462 0x375474340ed8152) (w 0x184c520414981da 0x2a4038851313da 0x324c0d5812a8463 0x14d46ea847f0292)) (q (w 0x8c452680a901da 0x11cc513412b81da 0x69c0d48ed909f6 0x2a428985350a7e) (w 0x2a4289842c8293 0x52432e87ce8357 0x3b40d5853506f6 0x734524412b8256))) (q (q (w 0x14d4076812b0293 0x255405440ed8152 0x14d476a812b81da 0x14d40be8ee901da) (w 0x11243b341ab9ae2 0xd1c26d423181da 0x19642d88c6b048a 0x12742a78c150462)) (q (w 0x6bc50b84c71962 0x255c4b28a111466 0x197c0958f0d06f6 0x1c4054853502fa) (w 0x6ac076844b0892 0x13ea095cd711dde 0x4ac1ff8513145e 0x14d403880a901da))))) (q (q (q (q (w 0x2a676f8ed080e3 0x2412076caf710b1 0x1e946ac412b80e2 0x5f6434886510de) (w 0x22da0d5c66311b5 0x106c20342319d12 0x249c0768e52848b 0xe2c37288fb0daa)) (q (w 0x21d2076c071134e 0x1c4076884b15ee 0x3b7c0e087be81db 0x3b6635828501da) (w 0x1c44c684e91161 0xcc60388e1685a7 0x86010801d0995 0x2362203c07b0f3d))) (q (q (w 0x6d43cf442d8cc6 0x51c0be44778376 0x5f640388690fd2 0x203c40581251029) (w 0x38459e82d289b7 0x13de0388a6885a7 0x316a299c07111fd 0x14d603883ed1b82)) (q (w 0x14de40781b50fe1 0x316a29dc1b90f7d 0x173e038814d06a6 0x179e0388e2d15fd) (w 0x152c2138a550a5d 0x19942f3465d971a 0x7ec3f68e2f06a6 0x197e27f88991116)))) (q (q (q (w 0x117c3a88cb91945 0xfb411e81250f26 0x179a364c0710642 0x1b243fb86cd829a) (w 0x1b261a784ff06fa 0x70436ac45b0f5d 0x198418086ef14ea 0x1fc445a837d10a6)) (q (w 0x3b9c21480710d92 0x1b263328d3b0cbe 0x39d41f689a718b5 0x1b2446a88b70462) (w 0x1c4190865f09fe 0x14f4699423183f6 0x1974554849b0cbf 0x8c40fd8d3b0d93))) (q (q (w 0x1c40da8e308463 0x2264445880b0fda 0xd3c6e085e68e2b 0x8f429a47678cca) (w 0x8c427f87668a6b 0x26cc4a78db48ecf 0x6d40388db30116 0x1d9c40788af0fe2)) (q (w 0x14d23b3c2310e2a 0x22dc27f88d5134e 0x1b2411887150ece 0x3a447642319a76) (w 0x179a29ac0711bbe 0x117c5c94715869e 0x8c60fd82308ecf 0x1afe03882070d7d)))))) (q (q (q (q (q (w 0x132a3c8c58d1555 0x4342918527198a 0x2f4c1be8c6b09ca 0x1c540a686610dde) (w 0x1c427f8231085a 0x132c1df845c8f4b 0x1e946a08eeb021a 0x5343fc85270a46)) (q (w 0x13fc118842d0e2a 0x1c523d2c231102e 0x10b427f87a502ae 0xfb446747158462) (w 0x263427388930f4b 0x1c421684ff0f26 0x153452a8acd08be 0x8c445882310e2a))) (q (q (w 0x1b361a986cc8e2b 0x9543af84131691 0xdf442d83010a92 0xf4c0ab8607102e) (w 0x31ec2f3864f0c9a 0x165c44187f9069e 0x13fc36687151126 0x25f44c686610dde)) (q (w 0x10b447e870b0f26 0x8c446c80710462 0xc0c10182e48bcf 0x8c42f388b08407) (w 0x149c175863a8bcf 0xd3c32685fd0a46 0x1e4c366897d0ff2 0x1c42f3823109fe)))) (q (q (q (w 0x28dc1a78ac685d7 0x18ea303c4ff1a76 0x19342fe871587be 0xd3c038879312fa) (w 0x25f427f860718f6 0x179c17580710f26 0x17ca175c6650462 0x130c2f3c63b0ad2)) (q (w 0x1d7e24d84a10c0f 0xbae17582311161 0x8c6175823111b5 0x14ea0d5c1ab11c1) (w 0x9242d742eb836a 0x1f3e1ed8b648a77 0x22d23f7c667112d 0xf04491482f8cce))) (q (q (w 0x21461a689c48783 0x229603889710339 0x1bbc6358921071d 0x1f3c1be80710cc2) (w 0x149429083ab08aa 0x262c6f548a78462 0x229e11888a7115f 0x385c1c7830f1609)) (q (w 0x2a4c3f0881b069a 0x13a422f84c701c2 0x1e4c330898d0dde 0x13fc0388dc10952) (w 0x229e11888af114e 0x229a464c5bf16c5 0x22c2453c2310a52 0x229c118895b08aa))))) (q (q (q (q (w 0x23b61848670914f 0x23f4395841f1da5 0x117c1d38d410f9e 0x23fe03883db0986) (w 0x117c47f8dc114cd 0x13fc4ad83db0986 0x14a403888a70462 0x7043d748ff8462)) (q (w 0x148429487f11a82 0x8c445388af11fe 0x18342dc863a914f 0x8c611888a70b73) (w 0x2e2c2658023195d 0xe4a453c54b077e 0x1c43c748af98d6 0x199433388e08f1f))) (q (q (w 0x1ea403e80ec91ff 0x3b608f837b10ca 0x1ac13582650bb1 0xcfc19e809d00ae) (w 0x116c0768b4f02fa 0x31c1d6856905e2 0x131c2618aa9193e 0x128452a8db90bee)) (q (w 0x13fc32f83a90936 0x15e1228d3b0462 0x38a4035c0711621 0x27647f837918d6) (w 0x235440e8e191cc9 0x21c2076c8990ffe 0x27602b8231013a 0x5f63e081bf0fc1)))) (q (q (q (w 0x5f2122c2eb06f6 0x91404e417d85d6 0x276118805710e2 0x2072122c91f1131) (w 0x1c41ae88d515f2 0x23fc714878e84d7 0x15c04e81d71422 0x1e4c1698a88813b)) (q (w 0xb4e1988e2b00e2 0x205a04ec09d1a65 0x34ca175c7f9036a 0x1f9a04ec09d035e) (w 0x91413584e5123a 0x1c447f837b05a6 0x9ac1bd82ea84d7 0x3841488871055e))) (q (q (w 0x126c25084c70bee 0x8c427f8057013a 0x2762108bcc80af 0x9ae33083011539) (w 0x15a157c49b1551 0x214a02bcd3b0d92 0x22dc47f837904d6 0x1fc445a823110d2)) (q (w 0x203a135c07100ae 0x21a413581b506f6 0x15e02b87f10462 0x2ffa0d5c42d0355) (w 0x1ff440d885f028e 0x22da135c0710fba 0x34ec21442d38cca 0x2d0c405442980ae))))))) (q (q (q (q (q (q (w 0x2d0c40a442d8fda 0x139c21683ed0fee 0x1e94273442d80e2 0xd741c886e50e4a) (w 0x2adc373456980e2 0xd7422f83910c0e 0x284444987f90ad2 0x216a2b4c0ed0cca)) (q (w 0x197e53a87d905fe 0x193422f85fd0c0d 0x1b9c392897d085a 0x1fe41ae865f0dca) (w 0x75c1bc80ed0cca 0x13fc4b488710ad2 0x15c0d784290462 0x1e4a2b4c4291162))) (q (q (w 0x263446d80710cca 0x6bc4b480ed085a 0x15a44588aa908be 0x10a469d823109fe) (w 0x10b63af8c3881db 0x233c40b8e2b1085 0x3b4699456980e2 0x15c69d8429085a)) (q (w 0x1ecc10387a681db 0x10a448d8a36885b 0xabc621852f084e 0x15c076865d1552) (w 0x37c469f40579a76 0xa2c1468d1c81db 0xa360fd80568517 0x205c3ec80e91a71)))) (q (q (q (w 0x10ca213c07110b6 0x139c04587291286 0xfb43b3807109b6 0x31ec449837b119e) (w 0x15c146823110e2 0x22c41468c3709fe 0x7ec4384429851a 0x197622a88708c0f)) (q (w 0x181e118860700ad 0x14e62a588a70a71 0x3a45088e7f0fb1 0x81c04582e512ee) (w 0x231c42d88170602 0x1e5433e889300e2 0xdec46c80710356 0x10a414685390c0e))) (q (q (w 0x6ae303837900ae 0xa361038dc91025 0x9840b383650689 0x2c6456a84090baa) (w 0xf6c31d84c30bd6 0x31ec520852707be 0x15c21486070a46 0x59c2f88b9282cf)) (q (w 0x15c21481ab18f6 0x15c1bc860680af 0x231c103885a80af 0x6ae2508a3682cf) (w 0x256a214c07b0f51 0x8c611880570cba 0x15c2908a411125 0x14e603887948a4f))))) (q (q (q (q (w 0x181e03889711a71 0x22c232ec98b00ad 0x117c6f588cf024a 0x148429284ff1702) (w 0x197e02b865d0a4e 0x17ec36980e11729 0x49422f8661098e 0xc04467807109fe)) (q (w 0x2be440d46c98a9a 0x1b2403887fd11a6 0x2bda364c4ff1bd6 0x1b2445846e780e2) (w 0x149c32e823106f6 0x149e32e885b0cbe 0x2db429288a70755 0x1eda32fc0570a96))) (q (q (w 0x23ec364c8c71402 0x242450883930dca 0x1c966f587cf08ae 0x257c22b8a110d91) (w 0x205c0458c8d0d3e 0x256c45887250ff2 0x149c32f865d1126 0x149e32e885b00ae)) (q (w 0x19763f081c10f41 0x14846a0847706f6 0x14a4118852700ae 0x1c4533452780ae) (w 0x1b266aa88148cbf 0x39a2392c5bf1a91 0x16e429347299b22 0x15e118837900ae)))) (q (q (q (w 0x116c118c4770cb9 0x149e504889688ef 0x6820cec0710339 0x1c425c41a180e2) (w 0x67e038819e8973 0x13aa0d1c0710345 0x1c427444eb80e2 0x139e03884e689d3)) (q (w 0x12fa25ec0710979 0x1c425d44bf80e2 0x13b603884ec8977 0x10d2219c0710865) (w 0x1c4218443580e2 0x10de03884368863 0x26b22dcc0711205 0x1c4376465d80e2))) (q (q (w 0x1d7e03888ee8ddb 0x29923b3c07114e5 0x1c453e479580e2 0x1f3e038891c8f4b) (w 0x24323f8c071153d 0x1c4330484380e2 0x1e4e03887928cc3 0x1e5a453c07111f9)) (q (w 0x1c41a1479780e2 0x23be0388a9a8687 0x1da47dc0711511 0x1c45ba407780e2) (w 0x240e0388b4091fb 0x107a1fbc07107ed 0x1c41ba441f80e2 0x24160388be486eb)))))) (q (q (q (q (q (w 0x36d2486c0711529 0x1c43c4491180e2 0x1b5e03886d68f13 0x1aea2ccc0710b31) (w 0x1c459f46bb80e2 0x24760388cd69237 0x1e2a48fc07112ed 0x1c4370478b80e2)) (q (w 0x248e0388de88dc3 0x38c24a3c0711519 0x1c4632495580e2 0x25b60388e2492bb) (w 0x39ca49ac0711269 0x1c46fb496f80e2 0x1d3e038874e92e3 0x39ba4bbc0711531))) (q (q (w 0x1c4483499b80e2 0x26b60388cce920f 0x2ea241fc071107d 0x1c469c49b180e2) (w 0x1c603889ea9367 0x2bd24dbce37114d 0x237a299c6650a66 0xb3439949bf8cca)) (q (w 0x186452d863f0cb2 0x19542e585cd0756 0x2a5c32a47338c32 0x11544ad89c58c32) (w 0x26fe4df89c79482 0x12f2399c3a70e65 0x1d4c40249e18e3e 0x199445447539b8e)))) (q (q (q (w 0x27ae0ce89449153 0x1f7a4f7c66510c1 0x199446649f58cca 0x173e28385ce9403) (w 0x199444c807d0f79 0x28263328898940b 0x3ac4f7831713e9 0x2b942034a1781fa)) (q (w 0x12fc39086a30342 0x76409884a708be 0x21c3814131835e 0x67456888e50102) (w 0x1b4c48781a111e6 0x12fc390871d0d46 0xaec16784a708be 0x27bc09881d3063a))) (q (q (w 0x25140d783b305f2 0x68447984288103 0x154c0098a6a8263 0x3434218846b09aa) (w 0x12f447385610aca 0x1c6c39f8943097e 0x27d4098869d0d3e 0x285c040831706f2)) (q (w 0x18fc52d848f128a 0xecc307863b0aea 0x19fa040c53f035e 0x27d41be89ef01e2) (w 0xbe42ba8081039a 0xecc31d845b0c7e 0x22a45048af11402 0x3c3c3078a97158a))))) (q (q (q (q (w 0x290429f83a70892 0x2ff427c4081937e 0x18fc04082d308f2 0x29043078a97158a) (w 0x2b7c4f74081937e 0x285c14882e90e8a 0x18fc2fb856105f2 0x2954307849b0a82)) (q (w 0x18fc51a85f68263 0x2352203c60f0936 0x1cfc56544298cca 0xf94218870714aa) (w 0x140818d2288d7 0xcf44a28407126e 0x16bc2fb813105d2 0x18fc52d84a30936))) (q (q (w 0x183c31d85751402 0x15d41d9846b187e 0x22a431d8a971402 0x3c3c504860f15e2) (w 0x116c224853d1482 0x4c604089bf08aa 0x1ef2174c973097d 0x115450e44078cca)) (q (w 0x18346a6863a88d7 0x1fd41a9886c8947 0x20425181308cff 0x4fc4d04081937e) (w 0x113c2eb8ad48e43 0x107e4a5841e8e8b 0x6823d6cdfb0f59 0x1e40d048f380f6)))) (q (q (q (w 0x252e35188f2926f 0x18924b9cb1f0869 0x286e5608e3505a2 0xc7250fc513173d) (w 0x108c22e4a2f85a2 0x23ac0cf4a318cb6 0x237a51ac145196a 0x305a51ec87315a6)) (q (w 0x290e320863f0b16 0x10d2522c08b0869 0x337c2c84a4b933e 0x29460a2819e949b) (w 0x297600180090241 0x299624980b90de5 0x10c00b82191955 0x67c13d82790162))) (q (q (w 0xb0c35186c10342 0x29a630c8ac094cf 0xe42539c5c31a95 0x299e377839314ce) (w 0x7b417d83490719 0x81411a823b0cea 0x1b0413d827903fe 0x1a8c3304a7d8dde)) (q (w 0x14fc0c681349513 0x2a4e294853e951b 0x1fec63d845511ad 0x235a54ac7b90382) (w 0x1b9254aca9508b6 0x2a6e1c68a998256 0x2a560d78a950a7d 0x1c254fc23d11dd)))))))) (q (q (q (q (q (q (q (w 0x19f46eb40718cce 0x5d427d4ab78d3a 0x197e234865e82eb 0x2b1e2df88c91a91) (w 0x1962480c29d1201 0x186c31f8acb859a 0x2bde6a7881a95bf 0x13b257cc54311a5)) (q (w 0xc5c09d47278e4e 0x216c3db81d70062 0x2b9457180e10fb2 0x233a57dc19d1606) (w 0xf941f684ff179e 0xeaa57fc4ed09d2 0x2b8c57d87b708a2 0x2c162248c3695f7))) (q (q (w 0x251220dc41b0811 0x3c407e89f5039a 0x2c1e332887693eb 0x2c2e38686a3033d) (w 0x12842a78a9715a9 0x4c42ed8bc9143a 0x11542278b0511fe 0x12fa588cc371482)) (q (w 0x250c38f84311672 0x26ca367c6cf0da2 0x25144fa8a45133e 0x22a41bc837b13de) (w 0x14fc0d78b051412 0x69c4f54b1f9622 0x11a416984f9027e 0x30dc09884bf08be)))) (q (q (q (w 0x1a8c29f81af11fe 0x27ae383871b0e1a 0x67c1698a431665 0x25145028925142e) (w 0x27ac4fa89ef06fa 0x22a447f870d0d46 0x30dc227845b160a 0x2c7c583853f035e)) (q (w 0x2c445828a09086a 0x23cc55b89ee93d7 0xbe450b81fd05da 0x23fc2c08e350ae2) (w 0x2c4429f81af1152 0x101c03d89eb075a 0x2c145048c3708b6 0x1ec4f583b31402))) (q (q (w 0x101c5828a091152 0x2f8a176cc3708b6 0x2b0471a85710c3a 0xeb41d98a010b02) (w 0x2c1450488a911fe 0x27aa58fcc371482 0x7341be8b1f140a 0x116c58282ed128a)) (q (w 0xbb6588853f186e 0x2c1c2f4829d13dd 0x25140ba845f06fa 0x1ec1f28a1d14e2) (w 0x34c421a843105a6 0x1d0c39e870b13aa 0x28041d985430ac2 0x23fc09885750b02))))) (q (q (q (q (w 0x113c5828a091152 0x30dc22d840708aa 0x29c2218c2ed0852 0x2c1447f8a1d1586) (w 0x30dc5208455089e 0x251239ec43105da 0x27bc1be8641142e 0x12fc27f853f13ea)) (q (w 0x1c1c4c6871b09ce 0x11a41f68d310e0a 0x30dc098873d05a6 0x2c1450488a911fe) (w 0x1cf621882ed0852 0x1cf41d98abd1401 0x115417685510862 0x23fc61b81310bb6))) (q (q (w 0xbb65828a091152 0x30dc224845b1409 0x2dc1608cca8863 0x158c021855704a2) (w 0x166c2f185e911ca 0x275439f84ed1b0e 0x1c14383898d0ea2 0x10ca39ec3ed0a86)) (q (w 0x28241f6873d0862 0x11cc169845f1402 0x2aa424e863b0aea 0x112409885db1796) (w 0x23fc1768c371482 0xb4c56a842885a7 0x2aa4239849d152e 0x4c42ed8bcb0a9e)))) (q (q (q (w 0x112422788ff05da 0x23ca169cc371482 0x2512214c07b1496 0x3841d684290352) (w 0xb4c50d84c70986 0xbb409885db035e 0x282422d840711fe 0xaba169cc370892)) (q (w 0x2904169853f1792 0x176c1768bcb0892 0x4c661b88ff0262 0xc5c169c37d03b1) (w 0x101e675865885db 0x232a218c66710e9 0x1cf646988dd169a 0x37aa3a1c66711b9))) (q (q (w 0x186431d48a98892 0x228c23488b091cb 0x1864176863e91ff 0xeac09889571152) (w 0x101a176c443087a 0x14844548619039a 0x10f41d5813112ae 0x171c72644078886)) (q (w 0x195452d8d6b128b 0x4c430c852115d2 0x22a4176840703b2 0x10f41d5813112ae) (w 0x283a176c4490886 0x4c40e9861919d6 0x39345f68b30880f 0x296c31f84070622)))))) (q (q (q (q (q (w 0x1484454861905da 0x10f41d5813112ae 0x2baa176c4490886 0x117c23488d714de) (w 0xb3472644078262 0x22a60988bcf0cb2 0x234a321c3190c85 0x199c3ee49eb8cce)) (q (w 0x27d633387fc93df 0x5340ab89910392 0xbb622582ec9403 0x1d0a502c75b0b79) (w 0x3c442f49bf937e 0x27e2504c6670fba 0x1eea4fcc4311402 0x14946274a178dce))) (q (q (w 0x2b0e333885e9497 0x10c2574c6671195 0x5344b44b0586f6 0x2c461be885a960f) (w 0x12e258fc1b91ab9 0xbb444947198e32 0x14a40ea853e9653 0x12ec1f78432965f)) (q (w 0xed41d7871b1286 0x684214869d0d3e 0x296c4544b3980f6 0x14342744b3d8c7e) (w 0x29ac35981510e5a 0x26344a1843307ce 0x1cb659e8dea8a1b 0x313259ec12f1301)))) (q (q (q (w 0x6244388659053a 0x13d422f853f1b3e 0x115c47b4b3f8262 0x89c10948f7839e) (w 0xf6c2b88cbb06fa 0x2cf42654b4187be 0x2bfc7264b3d96aa 0xebc46383ef18a6)) (q (w 0x2cf445183b3076a 0xeb44c689430866 0x32344d0869b0d3e 0x1e143fc8e2b00f6) (w 0x74c6b588170f6e 0xbb409881cd070e 0x6bc45e883d1bd6 0x143257fc8b10a7e))) (q (q (w 0x1a6c34f84ad09a2 0x1ec0bf88f31672 0x191440b81d901d6 0x22f4441883d0262) (w 0x1f64458853f035e 0x1edc1d783b515fe 0xd3436c88d6895b 0x21c442d8a870bfa)) (q (w 0x233c1bd837d0e5a 0x37ac09883e507da 0x7243fc8aff1162 0x164531450d8a7e) (w 0x263405384ed00b6 0x10cc38687050d1e 0x20f42868a1100fa 0xed445881af117a))))) (q (q (q (q (w 0x7243fc87b7075e 0x1fe4583853f095a 0x22c429f84ad0392 0xfb445488ce80b3) (w 0x1a6c4c684ed07ca 0x101c581863f14b6 0x205c3fc8e2b0c32 0x73c59784511a82)) (q (w 0x4c41d988c700b2 0x1f64458853f1bd6 0xba4581405995fe 0x186460a840701d6) (w 0x11446a088170ff2 0x37ac09881cf165e 0x3ac214405b8a7e 0xebe03e8434814f))) (q (q (w 0x2b2411682691b21 0x372c5628e23150e 0x11a446b8981133a 0x22c46f5813108be) (w 0x141437944078952 0x29ac27684e70296 0x39407784d509a2 0x1c6c20384bf0972)) (q (w 0xebc3828707131a 0x29c40b81c90ff2 0x16402d87b70f0a 0x22f4441883d05da) (w 0x1f64458853f035e 0x1d04588405995fe 0xdec438834d029a 0xebc3fc870d0d06)))) (q (q (q (w 0x16e458853f0392 0x65c0ab836910e1 0x16c40b81d91342 0x235c24580c3019a) (w 0x11742118425158a 0x37ac0988931098e 0x2bfc458853f035e 0x1e143db80591146)) (q (w 0x28cc40b405b85da 0x1edc02d80e10852 0x393202dc53f035e 0x4c45ef865906ce) (w 0xb344a240a79bd6 0x4c432c86551662 0x186431f8a5b1bd6 0x4c422b84511a82))) (q (q (w 0x9a472640e59bd6 0x388c5438b9d062a 0xeb45aa8981158a 0x228c072878500b6) (w 0xbb40988aff00b2 0x18e403140599bd6 0x474726873517f2 0x37ac098811b0622)) (q (w 0x16e29f812f1a82 0x18e30d82cd14b1 0x13ec09f89a11d31 0x16c2658a27075a) (w 0x1edc29f81af1d2e 0x13ea02dc0591a82 0x132c51383ad0e42 0xc740e6812f102e))))))) (q (q (q (q (q (q (w 0x1edc29f81af00b6 0x37ac02c80631a82 0x240442d405b8262 0x73418b88171a2a) (w 0x21c417c81af1bd6 0x394169831c81cb 0x10642058bed17ba 0x235c02d88a31732)) (q (w 0x18c7268bf90c1a 0x16429f8deb05da 0x1cd202dcd410262 0x216a031c92f175a) (w 0x4e44a681130e82 0x33f457180350d36 0x21c4031881703b2 0xdb41b3813f017e))) (q (q (w 0x13ec6428b99068e 0x393421184190cb6 0x235c30d845d0b22 0x260431f86411976) (w 0x6bc6f582ed00b6 0x1edc09880590a7e 0x4440f740359a82 0xdbc05f83fb0272)) (q (w 0x196c27d8c851732 0x8bc22e84230832 0x74c18d86411976 0x7d40fb853f05da) (w 0x37ac0988a5b0c1a 0xdbc4988a3080b7 0xbb427d8175034a 0x289a031c1310a7e)))) (q (q (q (w 0x14fc0ec80631466 0x350402d81f503ee 0x3844a5870c80c7 0x1ec1f28a270866) (w 0x47459f885a817f 0xeb434d84cb13aa 0x5a44d08ae303de 0x2fc27d8c85027e)) (q (w 0x6bc03181c9102e 0x35043db80590a7e 0xd452d860d11ae 0x275a031cdeb0262) (w 0x3c446383b30d9e 0xbe4113885b0ae2 0xf6c1ef8cbb1556 0x228c5cc84190756))) (q (q (w 0x183402d87d900c6 0x37ac6a0803514b6 0x306201ac13100b2 0x2fe431f8a5b014e) (w 0xd453b861914b2 0x1646f582ed0262 0x1c744a183ae806b 0x16e04d81ac80b3)) (q (w 0x37c0c680050012 0x1f6409a813b059e 0x16425f80e101e2 0xf7c4ce88d711fe) (w 0x37ac176853d07c2 0x144c294852112b6 0x23dc3db88a3006a 0x37c09a40598262))))) (q (q (q (q (w 0x2d04002802300c7 0xf842b88227063a 0x18ec320861b0a7a 0xeb41d988c70b0e) (w 0x256c6f5885b00b2 0x228c01a85290a42 0x2b3a02cc37d0262 0x17cc3a588c70a82)) (q (w 0x1bdc1da860d14de 0x11841f783e711ae 0x13ac467845f11fe 0x263439f8a7b09d2) (w 0x6d457d869b0d3a 0x228c02c88171c56 0x220c41e8deb0c52 0xf4c29084ff117a))) (q (q (w 0x1fe428988b112b6 0x16609880350a52 0x144c02c8057173d 0xbb4098803512b6) (w 0x11544ad8a32806b 0x4c40168059898e 0x11a422f837b006a 0x2fe515863a814f)) (q (w 0x4c44a08a011609 0x354c09840df806a 0x3be56c8a4081cb 0x17dc0608c8301b5) (w 0x29042908613094e 0x1d0c35c8941039a 0x117c05380810262 0x144c57640a7806a)))) (q (q (q (w 0x36e098882f1282 0x18ea0a5c9c51481 0x52c4ad858b01ca 0x117c05380db0262) (w 0xf433440a7806a 0x2394520803481cb 0x4c401a85d70297 0x52e0a5813082eb)) (q (w 0x52c4c9858b15b9 0x4c401a814b82ea 0x4c44c5803482eb 0xbb42548abc831b) (w 0x25041bd89f8834b 0xfb4098803502ea 0x19644f585b3068e 0xd40c689ed0caa))) (q (q (w 0xb4e0ba882f0262 0x1dbc39580df09d9 0x27ac1f685430bc6 0xbb42ad854f164e) (w 0xd42ed8a4b014e 0x17f40ba882f0262 0x5d406f431185a6 0x37c36c8b0481bf)) (q (w 0x2b0c2fe8d49068e 0xd422a882f06fa 0x37e09882d302ea 0x2ba406f85d70349) (w 0x5d42ed85510622 0x266206fc03508aa 0x290424e80df00b2 0x5d416980350262)))))) (q (q (q (q (q (w 0x28246d48b0481bf 0x1dc436980591332 0x127459385410bc6 0x2b0c6358a4101be) (w 0x73405382ed06fa 0x5d42ed8a4b1282 0xb4c2fe8131006a 0x243c3a48ace80b3)) (q (w 0xe5c1f4876d0746 0x178c2aa862f07b2 0xecc25a87190ed6 0x9d42ce40df8a86) (w 0x243c3aa8d0d0ace 0xe2a169c3b31286 0x306c0968777183a 0x78416087dd0f76))) (q (q (w 0x12fc25c85e90c56 0xb4c375871d0eda 0xecc2a180df0ab2 0x6bc47b80a70c8a) (w 0xd40ba8941039a 0x69457440a78262 0x15442d985d7014e 0x19544cc834713d6)) (q (w 0x12742398a5913da 0x36c5208455091e 0x176c02c84df0a26 0x166098803502ea) (w 0x196450083ed1d29 0x2b64309882f0b66 0x250417685211db6 0x1643a18131006a)))) (q (q (q (w 0xd4520817513d6 0x29e1bd81750862 0x29c06dc5bf01dd 0xd40ba80590e86) (w 0xfb441740598262 0x15bc3a88a710e7a 0x1a6c24e85b30bae 0x23cc32c865b075a)) (q (w 0x7643dd83690852 0x26441768a4108b6 0x292c4a081af00b2 0x15444f58131006a) (w 0x1ff470c826a814f 0x13fc2898529105e 0x7f409889eb014e 0x26fc6d4843105ca))) (q (q (w 0x27bc0748c6b006a 0x29e02c89911586 0x14f432d845b1aa1 0x36a421880a70b7e) (w 0x3a40988941137e 0x31ac02c899113de 0x2902053c0351586 0x199c05340df9066)) (q (w 0xd4171829101be 0x27bc0748c6b0262 0x29e02c89911586 0x23cc06fc45b0f75) (w 0x4c401a8941035e 0x264456189ef01d2 0x1b44340866700b2 0x127426140a7814e))))) (q (q (q (q (w 0xfb4077c9eb13da 0x1a7c1d689430866 0x20bc0a38c8d1342 0x1ec0988941035e) (w 0xd452080591322 0x10cc4cf8ae2825b 0x13d464983e5027e 0x290422a812d08e6)) (q (w 0x1ec0e987fd035e 0x25040eb86670f76 0x1644c88131006a 0x4c401a89410a7a) (w 0xfb41d680ee825b 0x1a7c4a18433086a 0x29040d78991124a 0x250402c83790862))) (q (q (w 0xd409680a7031a 0x199c3dd40a78262 0x2dcc0c4865a81df 0x29c41784731d3a) (w 0x116c0ec80ef00f6 0xbb4096818d1482 0xd44a080591322 0x2c2c21940a78262)) (q (w 0x324c1f2813f025b 0x2af4574417589ea 0x4fc4d083b3031b 0x3bc053899905da) (w 0x27b423c855108b6 0x5d424e86550bae 0x1644c881af08aa 0x4c44a0853d1482)))) (q (q (q (w 0x150c0c640ef806a 0x1c143a889d513ce 0x3bc27d83e50866 0x26fc2a889eb0bae) (w 0x127423c89ed0caa 0x1644c882ed02ea 0x14f422a80a7035e 0xd452081311282)) (q (w 0x27bc0e989f481df 0x6bc0d08c8d01d6 0x15046c689be831b 0x27b45938ad90bfa) (w 0x10cc1f689eb0b7e 0x1a6c34f89d51286 0x2904077882f031a 0x2644176844f0a7a))) (q (q (w 0x4c401a894100b2 0x264404580a71332 0x17345f5405980b2 0x3be2c68c50814f) (w 0x26745598bf10aa1 0x6bc4a0418d8b1a 0x9ae5348a40834b 0x162160c3ed0259)) (q (w 0xd609880350296 0xbb43f7820d0261 0x186454b80351652 0x2ca417687ef1482) (w 0x250429e8131006a 0xd601a8b290262 0x67a02cc12b172d 0x11a4274413180f2))))))))) (q (q (q (q (q (q (q (q (w 0x8364bd86588297 0x12fa169c0350b71 0x1b416942ed88d2 0xc5601a806a8623) (w 0xc5218dc0350255 0x70c4d8438b868e 0x16ac20c8ad48747 0xed60958850875f)) (q (w 0x6fc602834700d5 0xc5c1b987cd0fda 0x18ec31f858b05f2 0x1e447308daf0b9a) (w 0x114c1d187aa86e7 0xa0c100891c8747 0x358c2d084131426 0x8063c98751047a))) (q (q (w 0xe8a1f3c5e5052e 0x196a1d1c3730c32 0x17344f2842104ba 0x36bc2e68d4887df) (w 0x19042c587911cc2 0x112401a83a305f2 0xd9c100886487f7 0xfbc448854307f6)) (q (w 0xc1c320858b0756 0x20a432283a305f2 0x225430c824b111e 0xd41b9860d0a9e) (w 0x11243c88e611b5e 0x26e41f3420184d6 0x150c41488650a72 0xfbc4488379112a)))) (q (q (q (w 0xc5c320858b0756 0x223c32282010f9a 0x1e447308daf0496 0x18342a786190bfa) (w 0x112401a826b06e6 0x12dc26488888403 0x15843e783ad01c2 0x18ec31f857505f2)) (q (w 0x17f422f85390e7e 0x223c14e85e50bd2 0x80442785391372 0xdce01a844904d6) (w 0x196c1b3822b1b5d 0xdcc4328b730457 0x17f4482845f0c36 0xe8e2248895006a))) (q (q (w 0xfac10a83d31d81 0x166c2ce8daf0756 0x8ac2d985cd0b96 0x22341d1888b08ca) (w 0x165c3c987511052 0x186430d837310ca 0x17f42f28295120a 0x225401a85391372)) (q (w 0x8ae2248201109e 0xeb432089630991 0x36c42b183750aea 0x1cfc33e888f1112) (w 0x17f4482845f0a72 0x804427826b006a 0x222a1b9c449112a 0x24141b984690a26))))) (q (q (q (q (w 0x112444a80350bfa 0x36c42b1422b8456 0x223c115863b0aea 0x9ac10085390e7e) (w 0xad2115c0350892 0x37bc0678c0506ce 0x3bf42f985f51ad6 0x112410089810c1a)) (q (w 0x22542a1822a86e7 0x223c2cb854d06e6 0x106a115c26b0892 0x16ac02a89ed0a26) (w 0x8ac44889e50b7e 0x153a02acd530892 0x22442df80550dba 0x15613584490456))) (q (q (w 0x6d403f86490339 0xdce0dc85348457 0x12ea1d1c56b1579 0x1b321f3c4d701d6) (w 0xd43c943eb8a0e 0x229a203c9d507f7 0xd43e74423806a 0x2882214c29d084b)) (q (w 0x1c7c25f44318372 0x1196369866088a3 0x108a254c0351209 0x6d43f644ad8e3e) (w 0x12de66a8792896b 0x1e5a25cc0350f1d 0xdec40644c99286 0x135601a89b489a3)))) (q (q (q (w 0x134670584d10059 0x108a274c45502e1 0x14d60ce850d8d02 0x23ac0ce453d81c2) (w 0x18e1d380628ad7 0x19022b7c0cd03e5 0x1e5a2c5c63b145e 0x7344ab458d8eaa)) (q (w 0x18ae01a891e8b23 0xe1c317c45712b5 0x1a3e05986728c73 0x1a82366c2bf0ce5) (w 0x74c27446a183f2 0x1b4616c8e268d9f 0x7dc2df818d1b41 0x2b0236cc5510a9e))) (q (q (w 0x1b762c0864105a2 0xb82375c51d1655 0xcfc27c446588ca 0x33424345ef8bde) (w 0x1b12278c49b09e2 0x2cc15285470de2 0x81c17082e50ac6 0x19f439f86330c12)) (q (w 0x2a240cf42a58efa 0x1c1601a86608de3 0x299a383c3e50865 0xdec40687ad050a) (w 0x134443d882d113a 0x1d401a86610142 0x206a03ac8a31c06 0x8e44e64719931e)))))) (q (q (q (q (q (w 0x67c197803f0022 0x2534453868111f6 0x13243cd471d8f26 0x5341a6878a8e43) (w 0x1cf61a684b88e5b 0x278445347438382 0xd429c47498766 0x1db62ff890c8ed7)) (q (w 0xe3c143828911d9 0x2dfc27c476f8722 0x6d4413477189ea 0x1e4613f80588f0b) (w 0x45e08b811d0e69 0x21d22c6c58d0b41 0xd402c479b8602 0x20b60da87fc8fdf))) (q (q (w 0x20be458815710e1 0x1982428c4150b75 0xd42c648a9954e 0x1aea476c23d11cb) (w 0xa7447748ff806a 0x24364a78aa49203 0x247e6d4896b17a5 0x1fea497c0351239)) (q (w 0x1ee40e482850e86 0xdec439845b0a7e 0x7ec1da87fa8e87 0xdec4398a950e86) (w 0xdf442e8301006a 0x256c39941fb91ae 0x1ee414284f711be 0x2a5422a8a4108b6)))) (q (q (q (w 0x7ec46e837b10e6 0x196c12e85ac83f7 0x7ee0fd88d6876b 0x22ca2d6c34903d9) (w 0x206409f81571aee 0x2a24492473383f6 0x31e41a48a028e87 0xa0414180170c0a)) (q (w 0x249c2dc827d033e 0x1b0409586e5047a 0xd433086830d46 0x237622688d68b73) (w 0xdfc03c82d70b71 0x210445f888511a2 0x21cc0fd8819152a 0x30822dcc8dd0f72))) (q (q (w 0x5141ff87fb088a 0x24940cf88b3027e 0x1a640fd8819152a 0x7ec40c80790dca) (w 0x7ec03c881891a3 0x206454a87330de2 0x1ee42dc803503f6 0x14b2399c87311ba)) (q (w 0xd1c2df865b088a 0x28d41c888df0ff6 0x206454a82850246 0x1b401a887303f6) (w 0x1ee42dc88d10e66 0x16e646b887311ba 0x1fec6a387071841 0x67c459813f028a))))) (q (q (q (q (w 0x229c351870b19c2 0x206454a808b0cc2 0x225446b803503f6 0x1320fdc8730b72) (w 0x3144bf404d87fe 0x1cce1ff88e88b73 0x21ce17f80e90dd9 0x225617f81b912b9)) (q (w 0x10da459c27f1c29 0x6ec49b48d18116 0x15a62b488b091bb 0x343a492c0350e91) (w 0xecc1764937806a 0x1ecc1ae86e085db 0x1b8601a88cd0fea 0x108a4a2cd050fed))) (q (q (w 0x1274245494b93c2 0xff42d7494f8c7e 0x26cc4cf88d087fb 0x258e508878e92bb) (w 0x20724b5c35d0f3d 0x262e43b87ff14a2 0x1fe440b808b0ad1 0x114a2b4c89311b6)) (q (w 0x2594427498f95e2 0x264e18b86409323 0x3a9225ec0f10979 0x106421d49998006) (w 0x243648687a49343 0x1eb603c8e850f59 0x202a4dac0351535 0xd458949bf9722)))) (q (q (q (w 0x273628d8c0c938b 0x8361d386190419 0x275e1d384731925 0x345a4f0c60d0be5) (w 0xea457549e78486 0x146e28d8c4e93d7 0x17424f7c66517a5 0x252476445d19292)) (q (w 0x21ce0dc88729293 0x25da333c667108d 0xe9c61c48478362 0xabe1d382ae92ef) (w 0x28d24fac0cf098d 0xf8403149f9836a 0x247e332891e80c7 0x196a3d6c1990f59))) (q (q (w 0xe645324a018b96 0x28260e38e089407 0xe420bac97b02e9 0x1a643728a2f806a) (w 0x27d606389f49463 0x1d123b6c6630ed9 0x18a44b747458892 0xa14478819e92df)) (q (w 0x8ac0cf48f180f2 0x57c01e8c2a8457 0xd9c1b18d90946b 0x298e18088049497) (w 0x2ab2532c5550ac5 0x11cc5204a8791d2 0x2a6e22d87bc9513 0x140628285010ded))))))) (q (q (q (q (q (q (w 0x13b4273813f1be5 0x2a9603e87b68def 0xeba2f3c60f0bcd 0x3a44294aa78b82) (w 0xdc40c94aab8fa2 0x1f24187887486e3 0x2b2618288429587 0x202c445815710c9)) (q (w 0x9266f6824895bb 0x2ba64888e7b033d 0x120e24182b30bf5 0x1c0a4a8c951116d) (w 0x3a449b4aeb857a 0x2bee531881a95db 0x23623cdc79b1095 0x2c9a57fc85b0602))) (q (q (w 0x81c2324b05954e 0x2b12232c7d50f8e 0x27ba134ce2304d2 0x1d5c2194b078602) (w 0x22c44947578b36 0x342589c8171617 0xd7443b40d1820e 0x17da4d3c9a70fd2)) (q (w 0x1962594c4850566 0xf6c1d586130666 0x19c0ca4b2b8986 0x16ac74085b09673) (w 0x2cfe2008e9a967b 0x224a5a0c0351201 0x10145c14b499cbe 0x18463088716969b)))) (q (q (q (w 0x327c06281eb0bf5 0x2a8420284c709f2 0x2cf238bce7708fe 0x95433846118c22) (w 0xe3c10e864f058a 0xc3c40d4b558722 0x28041d54b658f82 0x34bc2ce4a018a5a)) (q (w 0x1d4c26b874896e7 0x14c23a4c7c1101a 0x20438c44ad895a 0x14c64be83fa8103) (w 0x205a38cce0f102d 0x1c664ad87191792 0x1f845bac35d0f11 0x34625bfc81b103a))) (q (q (w 0x203c1fd894d1916 0x2064154881d0fc2 0x256c63d871916fe 0xe3a154c4ff143a) (w 0xd409586e508ee 0x19342fe863c8e33 0x1c644be82f915f6 0x19941ae881707f6)) (q (w 0x1f844ad881d09fe 0x8c2154c2a918f6 0x112404e463d8896 0x193c58a84e68ccb) (w 0x1e4c26d8787131a 0x112440684690256 0x287440784ff0cca 0xd4154854f1032))))) (q (q (q (q (w 0x31ec3f0835d102e 0x1e8226dc95b103a 0x250c22d8d0d00fa 0x202c02b880d0f2e) (w 0x204c26d85db0102 0x112450e895b0552 0x278c4694081902e 0xd409242a990b2)) (q (w 0x197e01a865e89b7 0x1d2332c0350f2d 0xfda38cc02d06f2 0x243c33243f7806a) (w 0x203e1f68432901b 0x4d24f1c0351659 0x1fa2167c13b059e 0x36cc43481471b82))) (q (q (w 0x2cb62c3895a962b 0x1e9a5bfc34d0fd9 0x3f4340884f15c6 0x1e2a5c0c8fb114e) (w 0x6ec3d34b83847a 0x2e467108728971b 0x28443db81bb14cd 0x20f445e8883006a)) (q (w 0xd457f838e972b 0x206c26b87c0972f 0x2b2e1688aca973b 0x2e963ee86390f75) (w 0x2f2a5d3c1bf0382 0x36ac3384ba98bb6 0x2ebe17d82fd18f2 0x2f2e11d80830d7d)))) (q (q (q (w 0x158a5e6c0f71bc1 0xed210cc2210432 0x2fec31f43b58b8e 0x300430784790bee) (w 0x11161ff8445087e 0x260471082cd0e51 0x152c75342cd9c46 0xefc64c8b8a8e53)) (q (w 0x14ac7004bd38a96 0x2a9e5bc8aa68a57 0x247437282d90a91 0xd3c11e812b0d76) (w 0x21bc2a1886c8d77 0x2f7669b885897b7 0x15fa5efc23d1231 0xd42644be38e9a))) (q (q (w 0x2fae63582e497cb 0x67a35bc6b70481 0x2fc609f8bed8a1a 0x2fd633086a314a1) (w 0x2fd25fdc4571439 0x14340d14bf5806a 0xb3613482cc8347 0x33cc6a582251b6d)) (q (w 0x112c2248a10844b 0x287422a88c697fb 0x8be11783e297ff 0xf8e3db81bb102d) (w 0x1e725c6cb8d1009 0x6e40dd8c058d9e 0x305e11883e3181b 0x11e467e851d1225)))))) (q (q (q (q (q (w 0x299a60ec3a71aee 0x20643dc8c2180f2 0xa146104819910a 0x23341ae87f4910b) (w 0x22fc6c6889c9843 0x22762ac85531156 0x30de3db8079102d 0x206a61cca1100b1)) (q (w 0x23ba61fc7dd0372 0x221433048ef9cea 0x18fc25283aa9887 0x201a623c1391976) (w 0x23ba624cdc511f6 0x269c0b18c49069e 0x240c46d48ef827e 0x20bc21887d8989b))) (q (q (w 0x16046254c4f902e 0x316638f84ba98a3 0x312c2c3843d0d79 0xbe407586ec8d7b) (w 0x2a8c40b87d907c6 0x1401689fb0c7e 0x3144508806d006a 0x33f428e89130122)) (q (w 0xf244ef80971d56 0x1544625858706f2 0x745c78abf0d7a 0xf2435e855113be) (w 0xd1c5074091957e 0x255447887f9132e 0x1edc4178c3713f2 0x284443888b1102e)))) (q (q (q (w 0xd4225896507c6 0xde41be8c4b0ab6 0x311a048cc510122 0x7c013801b1342) (w 0x6e18b810f05ee 0x1e0c5eb8c3512c9 0xc5c31f801b0bda 0x382200dc091000a)) (q (w 0x2c544cd801f83aa 0xd421188fb0d02 0x20747368a20812f 0x2ff456945ed8fbe) (w 0x1af601a86610dde 0x17b43c1c4490525 0x24421186810d7a 0x201a2f6c01b005a))) (q (q (w 0x6c2f68dc5012e 0x6bc67b817c812f 0x3abc1be801b012e 0x207403c87bc8037) (w 0xc8c36084f704f2 0x4fc47786611892 0x1dc427c839103a6 0x28dc24e81af183e)) (q (w 0x28741d582930a7e 0x10f45fe837d006a 0x3abc1bc801b0122 0x2a64221844b000a) (w 0x9b200dc449006a 0x2461c9838f04fe 0x86a04bc9af0a75 0x1304651421b88ae))))) (q (q (q (q (w 0x3644679426d995e 0x2bcc21f42939b26 0x1154702443d80ae 0x2e4c554453b9482) (w 0x1af661884c28bdb 0x179e1d585e70985 0x26ca477c04d1ccd 0xde40fd499781d2)) (q (w 0xc2c02c41fb90ba 0xd44d840598506 0x1f6c42ec1c30617 0xbfc0fd49a18f72) (w 0x1b920fdc7db1342 0x116c0fd47db8636 0x39fc3fd41fb91ae 0x1fee31c88df06ba))) (q (q (w 0xa1446b845b0f71 0x1fee3fd81fa8f73 0x28f246bc37b1351 0x14fc46b852906f6) (w 0x1e3c3fd8819039a 0x1b9433088bf1082 0x7ec54a80350256 0xa405241fb8f72)) (q (w 0x8ac0a086688053 0x13b2052c2fd0ce2 0x1cac0a888fb016a 0xc14172422b914e) (w 0x12f626b84bc8f73 0x1e2a329c65313d9 0x12cc21a47fb806a 0x1ac19287ce9033)))) (q (q (q (w 0x1c2192c03511f6 0x241a3e7c30f09ae 0x6dc4794841806a 0x135e26b894a836f) (w 0x1acc14c84670bd1 0x284c3ad875d0cd2 0x95410f82998b7a 0x24741eb8041002a)) (q (w 0x19843608d7304fa 0x1e4c4ea8797121e 0x119e2a1858d0826 0x1b7a2deca350339) (w 0x1e720c0c1830302 0x31ac2324183803e 0x7ec54285f50522 0x1f7433185fd0bfe))) (q (q (w 0xa143ce44658a9a 0x14fc0d7845b0722 0x1f021c8c64d09fe 0x1f0c0d781c91886) (w 0x13a42fac7d30f96 0xd743df801f0f3a 0x4ac37287870722 0x1f7c3ee866308ca)) (q (w 0x60e142818288cb 0x15e41ae8dd90f7e 0xe4405982bf01f2 0x1e1c49682e50c66) (w 0x1bbc36086d30ef6 0x1f2c3e186610256 0x1f0410386630fa6 0x1f1c3ef837b18d6)))))))) (q (q (q (q (q (q (q (w 0x34fa1c8c7dd06f2 0x1e3a359c47f1652 0xa041ad801f181a 0x2cc20b86730f7e) (w 0x24b417285770af2 0x4ac29c86d3054a 0x1f0435987d10cc2 0x18240fd837b18d6)) (q (w 0x81c1c885fd0bfe 0x198c3e987cb0f86 0x165c19087dd0fbe 0x1f5423283790f8e) (w 0xe46224853a854b 0x1124232c4550139 0x150c2dd864a8a77 0x241428187870612))) (q (q (w 0x1e3c03582870512 0x1f442ff812b0f12 0x11cc0fd879d08be 0xe440d7845b0bda) (w 0x14ec29f84491482 0x198c15287c9069e 0x1f543ef87c30fba 0x2b8c271843280d7)) (q (w 0x1efc0e487c100f6 0x1f5a152c1af0a0e 0x139c09283e50b56 0x1a8c4a1898d054a) (w 0x2a5c33087970f26 0x153c3ce845f0fa2 0x17b401a8473093a 0x14fc520839108b6)))) (q (q (q (w 0x1ae3e6806b0fbe 0x1aa152c1af1539 0x2dd2035c44908ca 0x7ec3ee87df0a0e) (w 0x11942fa87be88cb 0x1f7c331845b0f3a 0x132469844658fba 0x148c5ba87be8993)) (q (w 0x1f74232853f09fe 0x11963ef81fb1482 0x141c152835d0f19 0x72449187c0854b) (w 0x116c3ce82a50f7e 0xd4070853f0fbe 0x286c17c85fd098e 0x119471a8ac11792))) (q (q (w 0x16e43e242a580d6 0x11cc2638aa11292 0x290415287d1143a 0x1f42152c44f08aa) (w 0x1f343eb84ab0992 0x120c69f44658cc6 0x32245308a551466 0x130c1d684650a96)) (q (w 0x2bc423a87dd098e 0x11245208455054a 0x10f2035c7df00d6 0xbc415a42a58a26) (w 0x320c2638b2b018e 0x2904227883308ea 0x1ac1c882a5854a 0x1f241b4865a85e3))))) (q (q (q (q (w 0x51c0ab85b30f7e 0x150c1f682c10eae 0x6bc3e88b270fae 0xbc42a781fb1282) (w 0x1f0403d87d50752 0x11243e6845b0f3a 0xb060358a410a42 0x1ec160847302e9)) (q (w 0xe9c4a081af0f82 0x116c3ce84490f9a 0x1c4a0bac06b1482 0xb065208449074e) (w 0x290422483a71551 0x166c1288298887b 0xedc282803f0cce 0x1bbc4dc87550762))) (q (q (w 0x1e5c26481250e12 0x150c2c686610a72 0x1dd460d425187da 0x9444dc83b10a02) (w 0x117c29c84c9024a 0x2c9c3eb8543087a 0x1efc01a82c10fa2 0x116c3ce81750d72)) (q (w 0xea424784490f9a 0x1f0c3ea854f1482 0x6bc32287d30f96 0xbc40fd806b1282) (w 0x7f45f587c6824b 0x132c2b980e10236 0x154433083ad0da6 0x5d601a85970992)))) (q (q (q (w 0x2d144f681a90c45 0x7620bac1750fae 0x290453481750bea 0x250426f8b5712b6) (w 0x11243e682f100d6 0x2860508035024a 0x131c55080c50f89 0x113c23989d71292)) (q (w 0x1ae03585131482 0x116c3ce80a10fa1 0x2cb44ce406b80d6 0x375450e40a1859a) (w 0x1ae03587d8824b 0x5d60d78a9302f9 0x23ca0d4c12500ad 0x1172128c07b12e6))) (q (q (w 0xa662108eb7143e 0x2472160cd2703f5 0x3362178c78b070a 0x341c0fd43b1975e) (w 0xa746718cd88843 0x119665381fa887b 0xa744808b09096d 0x1e9c03d884e8993)) (q (w 0x1eec03d889689c7 0x140e08480628a03 0x14163ec80f110b5 0x7fc6eb821d04f5) (w 0x1a7c4af869d0cfa 0x14ee074806a8a73 0x172c6a4458d8ea6 0x51c452459b874a)))))) (q (q (q (q (q (w 0x198628984f88beb 0x35222fdc5fb03f5 0x12ac0fd466396c6 0x15042f085fa8957) (w 0x14ec6dd45e188be 0x1ace36987048a77 0x1e3a36fc9d903f5 0xd4438892105d6)) (q (w 0x86c02b83868e13 0x2041c347578896 0x8c43bac4550ebb 0x1e3623b82ea8f17) (w 0x28c069868900b9 0xb1423082550072 0x1e3c0c381850c9e 0x1b941ae85071686))) (q (q (w 0x263409587870d2e 0x1a045818c8d0f26 0x51c47d80f5114e 0x22c3784039806a) (w 0x2554432405d806a 0x28e02e88991116 0x251a069c2550b75 0x6e43ce412b806a)) (q (w 0x6ec3e041858f42 0x2aea0c2c1850386 0x27220c3c54b0e8a 0xb160ef81e103ba) (w 0x29ba230cb210865 0x39c230bcb690c2e 0x22a2327c4010a3a 0xd4480829d04ea)))) (q (q (q (w 0x1a5e55288928d13 0x7ea378c98703f5 0x176c15c447f88fe 0xaae15581fa8573) (w 0x7ea2f9c5f303f5 0x17e40fd45f78bee 0x152e2a581fa8bf3 0x15423c7c92903f5)) (q (w 0x17ac0fd45518bb6 0xe4e01a83928bd7 0x122a1c6c0350719 0x18340fd448b8bb6) (w 0x184e30981fa8c1b 0x18da31ac0350c69 0xd43184637806a 0x18ce01a86328c63))) (q (q (w 0x7ea23ac47503f5 0x11f40fd447988f2 0x12262ed848888fb 0x7ea246c5db0919) (w 0xd43254485890a 0x193601a864c8c97 0x7ea15bc5db056d 0xacc0fd460f8c1e)) (q (w 0xac615881fa8567 0x1bb21c7c035071d 0x28640fd46ed806a 0x1e5e2ed89fa8f27) (w 0x7ea2a7c5db0a9d 0x2b340fd47cb94ae 0x229e56281fa914b 0x7ea3f8c0350fe1))))) (q (q (q (q (w 0x27ac0fd48a995b2 0x235e58681fa917f 0x2d1a46fcb6903f5 0x2db40fd48fb8bb6) (w 0x24165b081fa9203 0x210a47cc8f903f5 0xd41a14843806a 0x241e52a81fa8687)) (q (w 0x7ea48ecae703f5 0x30f40fd406980d2 0x251e5b581fa9253 0x7ea4a5c5db16ad) (w 0x176c20548e391c6 0x25ce2ed8b988817 0x2f824c3cbb903f5 0x176c5cf49a18bb6))) (q (q (w 0x20d641a81fa9353 0x309a4d7cc3b03f5 0xd43cc49b18bb6 0x27262ed8c248f33) (w 0x7ea48ac91503f5 0xd463e49d998be 0xce619c81fa93bf 0x7ea4f5ccad03f5)) (q (w 0x268c0fd49fb9952 0x283e58d81fa9347 0x32d250cccf103f5 0x321c0fd4a1f806a) (w 0x28ce2ed8bc69443 0xdd2310c5db0c41 0x176c63b4375806a 0x28f655a81fa946b)))) (q (q (q (w 0x7ea4c2c98503f5 0x2aec0fd4a5599da 0x29866ce81fa94af 0x363a542cd9b03f5) (w 0x34d40fd4a958bb6 0x2a6664481fa952f 0x368254ecb7103f5 0xd45164aa38bb6)) (q (w 0x2a9660181fa945b 0x7ea55acca303f5 0xd436b4abb9b5a 0x2b1601a8dde8daf) (w 0x7ea1eec3dd03f5 0x37740fd4a5394a6 0x29e601a8a78959b 0x7ea2ccc0350b31))) (q (q (w 0x31bc0fd49819302 0x2b6663681fa95a7 0xcc248dc0351235 0xd47194331806a) (w 0x227e01a889e95cf 0x373a491c0351245 0xd44c44af1806a 0x25b601a896c9313)) (q (w 0x188a4b7c5db12dd 0x29bc0fd46238bb6 0x2bce2ed8e8294df 0x26b2581c03518e1) (w 0x25dc0fd49ad806a 0x2c265fb81fa92ef 0x3a82419c83303f5 0x176c28d4b0d8bb6))))))) (q (q (q (q (q (w 0x2c6e75881fa8a37 0xdca590cea903f5 0x15c0fd4373806a 0x1afe01a86be80af) (w 0x7ea457c035115d 0x39dc0fd4b299db6 0x2d0e77d81fa9657 0xfae0fd803507d5)) (q (w 0x7ea5a3c5db1b31 0x176c29345f18be2 0x286e2ed8a1a8a4f 0x7ea533c03514cd) (w 0xd453e4b579c1a 0x27864f081fa94fb 0x7ea4cec99d03f5 0x176c31244a38946))) (q (q (w 0x1e1601a87848c4b 0x1c724fcc03513f1 0xd4439471d806a 0x209e01a882690e7) (w 0x7ea5b0c0351c25 0xd43b74b699a52 0x26de01a89b68edf 0x1b622f7c5ef03f5)) (q (w 0xd439046d98bb6 0x263e4c781fa8e43 0x253a4b3c96703f5 0x383c0fd494f8bb6) (w 0x27362ed89cc96d7 0x23c225bc035096d 0xd471d48f1806a 0x2dc661a81fa96db)))) (q (q (q (w 0x7ea5bac5db19dd 0xd45c0426984d2 0x2e465c881fa9703 0x7ea38bc71703f5) (w 0xd44b140db81b6 0x1cb601a872c92c7 0x2a7a3a4c0350e91 0xd45644a9f806a)) (q (w 0x1d0e01a87429593 0x7ea5ccce2103f5 0x11140fd4b4d969a 0x120e24181fa888b) (w 0xaa25aac03516a9 0x18440fd42a9806a 0x2e7e01a8bca8c23 0x7ea3c8c0350f21))) (q (q (w 0xd402c452b8a56 0x2ee601a8c4280b3 0x2e0a5e3cbd303f5 0x1ca40fd4b83806a) (w 0x2f2601a8c388e53 0x22722f3c5e703f5 0x9b40fd489d8bb6 0xb3616681fa84db)) (q (w 0x22125e5ce3903f5 0xd40484885806a 0x1aee01a86ba8123 0x8aa5e9cc1d03f5) (w 0xd4233422b806a 0xe461c881fa88cf 0x7ea152c2a503f5 0x2840fd4125824a))))) (q (q (q (w 0x6a60d481fa8143 0xbc214cc5db0531 0xd426442f1806a 0x13263ab81fa806b) (w 0x7ea2edce4103f5 0x185c0fd4187830e 0x185e5fd838683f7 0xc523abc92110e1)) (q (w 0xc0418a492185fe 0xd4c2cc832e97af 0x1f922ccc14d0a0e 0x269c18a441f883e) (w 0x19642e58d6c97c3 0x150c50345cb8cb6 0x1b043824a078cca 0x20544d58d6297d7))) (q (q (w 0x1dcc3054bf79026 0x216c17f842897f7 0xa7454f4c038fb2 0x197e0a6865e9837) (w 0x29c260ec1c91acd 0x2cac23f84190e2e 0x131406184e0983f 0x14841ed83e1127e)) (w 0x131608686b912b6 0x18e43e381bf0fcd 0x1ae45c6893f965e 0x24fe49f87a718e6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,626446022704158281875865084041),(7,657604719695413264),(13,136903090692231),(15,1286289),(16,14429577351),(20,370271081194294296269087961412092477669382),(22,14362820694),(26,66499000275189672045895722),(28,37782289562233528018788381),(36,111611974123661),(38,1058470171944542347),(42,139104932995150),(43,995415378846400626),(44,2751725593),(45,510079659085119510680716787846),(46,43432857034778),(49,60755163984163364022698130),(52,1139540462795399282),(53,14429650968),(56,9335043359741414146080),(58,14362787926),(59,1504258905692315655),(64,121509457936414),(72,96722773211589328304013344),(75,8707921659766699933834),(78,1035949424760176840),(79,963870386419859607),(80,139104932913266),(81,76170370343981555338436634),(82,26125456894393832926306952315008618737570351759366),(83,1139543211641249949),(84,85772108693537),(85,968391028611735705),(94,64079857652130375701569672),(95,9187577553474702426318),(104,64987511238522682488291475),(105,32947139636544433706827810),(109,139104396075122),(110,129207784546506),(111,136355616063504),(114,117570471080877648846643206),(118,7933045807684426907800),(119,136905372278937),(128,118477903405421912725274630),(139,1080982120351064202),(145,1441220604194979857),(146,121510733471858),(149,355801964828868625),(150,2914918847612801204238),(152,1288047087694594065),(158,55616786528941771397922950),(164,139102919057561),(165,12765664863547799822362),(170,122407096840658888262115334),(172,122407096840672632358789126),(175,1825580289944514897476308764278790),(179,131956831862823),(182,1080966725577695366),(184,13423083677),(186,139098825359393),(190,86871888822305),(192,114852565094406978030247963),(193,86321863729176),(194,86871620321313),(195,596758131850833316399541715058),(198,1139547611097522345),(199,56825306493165181198278796),(206,1288047087694594070),(207,1288047087694594062),(208,1288047087694561294),(209,17044175241230),(210,16980516897),(212,121510464962674),(213,9187559539076595622088),(216,1080950782457741345),(219,10551893411576533925905),(237,80273610948643),(242,91819019944070),(243,94018043199622),(244,98416089710726),(245,124804368777350),(246,14905419600110310195234),(247,92918531571846),(248,95117554827398),(249,99515601338502),(253,76171477279255118063509618),(256,1139547611097129038),(257,11437526317883373985814),(261,10847144912192706764806),(262,1139547609620979900),(265,100066833784966),(268,1612345298024603689),(269,14698152081),(273,16175030432),(274,9187564045975429071030),(277,409868250168680467),(279,128102769434758),(280,86871888756769),(288,10994736881380184383498),(290,1135020366264647741),(292,6863008549520195027115),(296,100955858443749050693181457),(300,8671010166567827783815),(308,1139547609687761010),(309,139104932995303),(310,4685796232327918672635962653196402),(325,8892168412026620747834),(326,8486213926214093299735),(329,9187564043223227007144),(332,75264487703579775684706419),(336,11289668611578937106450),(337,92487031332919954129707026),(338,1139543212379791474),(340,96723216208173269390852128),(341,102816485367922),(343,1035949424760234190),(344,100617327632498),(345,102816350888050),(346,837769598330101906),(347,837769598330101875),(348,837768498751094899),(352,1058472919313989746),(354,30238918754318),(358,139104932823154),(359,815239503753166984),(361,17594266599438),(372,1292580927314640918),(373,131951999811617),(374,103367400792108542871592982),(376,265735470309449754),(378,118210789040295),(389,3758358545),(392,78617229123606),(394,4026990624),(397,413),(399,136351858475181),(402,2176968032515577339926),(403,11142108172536653242382),(408,9150404802557564420126),(411,132505849290905),(412,9335070435223637811314),(417,4464634531228745654297),(424,11585118260682304167978),(431,2515266397298923014271456770277404),(440,623988277582909994478114914452),(441,270246216292581401),(442,517972787932479526),(451,14765203601),(453,12684034080),(454,175925887434800),(455,175925887434784),(456,132506587947122),(457,175925618933792),(465,1044962122311319758),(471,1062978719844090062),(472,7870342540319347642695828864548898),(474,1139539913509404845),(476,12027664488512367419398),(480,118210990121095),(487,8486470661089331953798),(488,8486466158039661658246),(494,1049459124130234482),(497,131951999713313),(499,12618117929806504124441),(501,563012631691485213),(503,9335137998015013953709),(505,1360130521396756497),(507,414381198463688733),(509,416),(510,1062978718434410635),(515,371),(517,579422437386274564424498511987),(523,68457777383735339923533166140278956061),(525,995415378242396298),(526,129207784546474),(527,37782326473739374294351901),(528,9335174026812032729202),(529,428),(530,30790016974870),(531,86447051359343370377486368),(532,517946396499173398),(534,1035927979517337616),(535,1396182408629731369),(536,1288077324264357913),(537,183623744045070),(538,183623744012302),(539,1504245711217672206),(542,777520040665260331767880409137),(543,16174973135),(546,9187564045424867795058),(552,1932092074401251350),(553,16174973073),(560,55497297290311987246700995496735031310),(562,1017933926738837618),(563,168799163856272483143475468785030770507810),(565,16175046875),(567,12470404365078758055954),(568,12470512453668838203410),(570,118211795902578),(571,132501755625505),(572,120410819158130),(574,117112149532786),(575,120410953375858),(577,1017931725836279922),(578,120410684416114),(580,963886882650996851),(581,981901281160478835),(582,981902380672106611),(588,120410617782426),(593,1139547611097440370),(596,63779392733266),(597,8634062631926278717554),(598,517963990832963606),(600,1360145915297710094),(602,927827290380050463),(603,63779392602162),(604,4026925088),(605,1540279456911474710),(606,12618117929805699014681),(607,1540278906820018198),(610,9335047915022920704153),(612,968361891083722866),(614,968389382498762887),(616,14362001441),(618,175925618802705),(619,544983388365463574),(621,481935743771099215),(624,64078972100324597892792456),(625,7600878292668978028559),(626,1116992773615460380),(627,1558296054712647754),(628,16174547101),(629,1558296054712582170),(630,1558295504352788506),(632,121510397894811),(635,68723436552224),(640,9150512881256066441231),(641,497706303358279790522293960839),(642,1080963976328306711),(645,247616118703174372530829410332),(646,287),(653,9335169526510470668403),(654,121510733349021),(659,9298276019114752237646),(661,1139527816330846322),(662,139103053611165),(664,381),(665,4612167953620597465117),(666,17594266632214),(667,981871590655082529),(668,10588822941716185341966),(669,83566574952471),(670,83015275634714),(674,194620672491619),(675,194621209395299),(676,1441220604195176496),(677,129208120270962),(678,15705358563),(679,15436898419),(680,15705333875),(692,623994323983066660774780043296),(693,1445673074652561430),(695,950359037580492934),(701,767614100285683726121861111835),(702,1621353597059530792),(703,1621361843598065704),(709,1121523862779265176),(710,6715326495137976279063),(711,1085494518957547689),(712,139102113751193),(713,1139543208487010334),(716,940939013525403961419945697309),(717,139104395829436),(721,9150422813659485626426),(726,122105197404644304371384354),(732,120960977133715),(733,32947139636544433371283490),(734,26125345419253054536899987026500122338348176130054),(740,1058458625931436205),(741,9335137989766931775669),(743,4612095886679368613917),(744,1053963273782313099),(745,9298244509318241452204),(749,136901345615986),(752,97863179329587),(755,75264155635162102235725938),(757,134705409843314),(758,126458267320526),(759,9039895508444775866482),(760,9187537010630480781426),(761,134155586912370),(762,225322014140726817328243908630),(763,134154512908402),(764,1099002567986659442),(765,124258908258418),(770,117570471193471488694116358),(771,23878351220444054044270614),(773,921139219441970303187357696050),(774,139104933027954),(775,136905641074802),(776,9187537018878160076914),(777,139104664330354),(778,9150548930945954291766),(779,14698094737),(784,9150688572223633391731),(785,9150688560678224183411),(786,1135041810433212531),(789,56628540211214),(791,16980353169),(792,1693419988130267224),(793,1693419988130267192),(794,1693419988130136120),(795,1693419987324829752),(796,16979796113),(798,113810057953313),(801,1121530463204581529),(804,117570471175457090184601610),(805,1711436585663037500),(806,1711436585662906428),(807,8080619774019407945867),(809,76473561187229983072297136),(814,1771058585456223633422),(815,4243165518152532975645),(816,139102919475354),(817,1139543212715114672),(818,424),(819,1441218403963764753),(820,14351864145614343323654),(821,139104597450988),(822,14499438098204019736582),(823,14647012050793696149510),(824,14315123789751604543522),(825,2312442300355490579888528234397714),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,1117021357562339383),(830,3449143),(831,8486340029207381065789),(832,3514655),(833,3547451),(834,9298275992726473170974),(835,3318025),(836,4243016879569526505487),(838,3481873),(839,2312442300355490579888528234397719),(840,1139543212648317130),(841,6789217058629136621718),(843,131955220938767),(844,3383583),(848,9335174029561348718773),(849,3547423),(850,136905573703833),(851,14794739135668052885538),(852,3187043),(853,2069053383902744706177133699153926),(854,990912328437547147),(855,3186987),(857,311),(859,14905446625006609326090),(860,16979845277),(861,563008781253271600),(862,9187577554025263587538),(863,56628540162062),(864,3547439),(865,3186995),(868,8634058098081557733406),(869,8892384606801786233038),(870,2312442301262406305528384630046738),(871,16174522521),(872,7302553858654304744000000899833896),(873,3547447),(874,132505781616656),(875,32989308665882),(876,9335137993614417010803),(877,14698127393),(878,136905372786869),(879,118207567519858),(880,76170812840636257952587798),(881,80273610948675),(883,66524144861216),(885,8670956116774760177821),(886,2066251526631850164238),(887,3547457),(888,1062978720179241074),(889,2028448957264014187361744988487686),(890,3318099),(891,856711332602670283501880361034),(892,80273610948709),(893,15052993570294320398402),(896,139104060145821),(897,282270278373146871828672757766),(898,432),(899,183632065585166),(900,1080966175754780720),(901,3514703),(903,3187027),(905,8486488680436583743688),(906,16712106185),(907,1058466873409724530),(908,1753174),(909,3449175),(910,1193225992035504769351963476334033625973735442),(911,3514711),(912,481941791085092943),(914,1139543212648104124),(915,1292583126337929242),(916,1058472916428152946),(917,3514715),(918,50031738830877),(919,1035926881885814886),(920,1058466323049701515),(921,1058466322848489614),(922,131951194357894),(925,1441218404903288849),(926,32438814507037),(927,3449191),(928,11585073225236054728730),(929,409860003831472142),(930,1085496718450770138),(932,529893348768790964247219265566),(935,1549697656571709014030),(936,3416427),(937,963870386419859479),(938,3481963),(939,131953878859837),(940,9335137998562219237521),(942,900806797161537566),(943,68722698223645),(945,702641815480746012),(946,1116972981198831736),(947,16926990841650492131688462),(948,13651153631026661179442),(949,420),(950,563016481593196636),(951,960738189015586722443776229393),(952,66499000698567076326113426),(954,1085454381883727902),(956,10551929453568162258970),(958,3449209),(959,1040449725315760270),(960,136355549880488),(961,139104932905167),(962,1441184320109928477),(964,563016481593065532),(965,8892042298041303310366),(966,10604478497),(967,842271545871089778),(968,11878727712),(969,986406529451376754),(970,563016481593032760),(971,1103499570611110003),(972,4243215057748501389391),(973,1116994974383554617),(978,10551803340134145040406),(982,74961296707196870690332687),(988,11437526291493953937430),(994,684627416971264024),(997,1017933926604423282),(999,9335043359741346840601),(1005,321),(1010,11585118278274758623261),(1015,3758489632),(1016,544983387359035417),(1021,32989308600346),(1025,98968060395688),(1030,359),(1031,1504261105521385486),(1036,12322825909438874050574),(1040,819735405792378934),(1042,837749804301860922),(1043,1441184320109936669),(1045,927821796849270862),(1046,1116978477548183583),(1047,1080983769818849307),(1049,1139528917520367730),(1050,9003029041347177382002),(1052,2454431560583041301546289728946210),(1055,188030850195478),(1056,66527433523256),(1057,66528238829624),(1059,86447051503473952019415192),(1064,32947139713105627036581922),(1070,3758301201),(1075,9150548933144977547322),(1081,247724369865023502),(1090,130869909619354619324129297),(1098,247725469376651278),(1101,8043744286519219970071),(1102,1666451723256750181),(1103,1441182120080048145),(1104,8634040080387332194393),(1106,9298276030116244635762),(1107,1139547610761887858),(1108,139104060350578),(1111,11807033199947459985440),(1113,9335137998015349202993),(1119,1139542662825287794),(1124,1139543212648112304),(1128,1504245711217672223),(1131,120410953326706),(1134,157232243326993),(1135,76171477279255118197964914),(1137,120410953269362),(1138,58830449360938),(1139,196819561537571),(1140,113813011112078),(1141,2629919),(1142,58830449360955),(1143,1058470171944542394),(1144,270233571908861969),(1145,10551893412126692392977),(1146,2941215),(1147,16979845265),(1148,1058473471284658290),(1149,9335169523761758765171),(1150,1504253408134668358),(1151,58827899101234),(1152,1139534964968824946),(1153,68723436568618),(1154,8892389116448459006066),(1155,124259646742642),(1156,136349642858551),(1157,72538648572195291275821096),(1158,37781108803955435071840278),(1159,3481959),(1160,86446239585456102966550542),(1161,1058466873409683663),(1162,74962256311735308865028210),(1163,14228775057),(1164,1360143716006101034),(1165,517972787932512298),(1166,124259109585010),(1167,37783174879837282938126358),(1168,32989040082969),(1169,30788406132753),(1170,463919145969901590),(1171,1360145915297792014),(1172,1121528814138876018),(1173,282280554095039643588122443794),(1174,1396182408629731366),(1175,3221569574),(1176,14430052502),(1177,1085493968262193286),(1178,1771076599854733148174),(1179,43432857034774),(1180,2629947),(1181,492749472505919006510441782558455633346594),(1182,13208332681419566997559),(1183,139100435169313),(1184,16980517024),(1185,3481935),(1186,916146356987535491015058538524),(1187,1062978720179503218),(1188,990912328639283339),(1189,1040451375120064627),(1190,3416379),(1191,9187460449436949430387),(1192,9298212975317508284491),(1193,14228775116),(1194,562999985160060959),(1195,16980238496),(1196,14832853199),(1197,16980353224),(1198,2914918868503589281814),(1199,3481903),(1200,810742502202212376),(1201,131951059501088),(1202,1736911),(1203,139103926083698),(1204,16107429946),(1205,702640715096104976),(1206,517946946456313882),(1207,9298239943588354654264),(1208,708167596529302829302429630496),(1209,8117553798412569755763),(1210,2547999),(1211,1121528264047370354),(1212,11585690271164783878194),(1213,139103053766856),(1214,3416445),(1215,990912324880752787),(1216,139104932528242),(1217,120410952876179),(1218,1139547610090455154),(1219,1121525515402666098),(1220,270242368471695374),(1221,708177871660773688811612012558),(1222,3416411),(1223,1121528813869736050),(1224,116560446996534),(1225,136904768413849),(1226,139104932995256),(1227,10551893424771143295001),(1228,1035945575932190859),(1229,86446239720610821031845910),(1230,139104932921458),(1231,2744607),(1232,138555176853619),(1233,9187577556224219463794),(1234,8486484121853924925523),(1235,138550948626493),(1236,119861197480051),(1237,8633787858466026315806),(1238,62266542610603327629811734),(1239,986399381619105906),(1240,981902930159935603),(1241,1288072926284996630),(1242,4026990640),(1243,409845160357371918),(1244,3449203),(1245,8634062630277010899082),(1246,101716705247376),(1247,927828394858102817),(1248,1035947773277192231),(1249,616564261504849560192244039702),(1250,157783945576480),(1251,16980582641),(1252,9335169523211465982067),(1253,2028404386284037923462673126735878),(1254,9335038907277064642675),(1255,264949393987766173110248816646),(1256,52174511276858908223245567086349860904),(1257,1117021362931564587),(1258,3416435),(1259,1139531116678127770),(1260,986406529787306098),(1261,1612345298024710199),(1262,129207784136843),(1263,1441184319908610073),(1264,1139547610090717298),(1265,355801964828901393),(1266,1139543212648317098),(1267,1085496717980688557),(1268,139104597278781),(1269,68312389450507019835555954),(1270,1139544862318485724),(1271,1441220604195176480),(1272,13651108582383788974135),(1273,1139531116342493384),(1274,14429872275),(1275,990912328639144083),(1276,2176931990524217401358),(1277,1017933926738862194),(1278,139104060121269),(1279,66195662330929307807113371),(1280,9335137985368885264541),(1281,2028471242300489109506482273075206),(1282,1747464832456163372),(1283,517973337956999210),(1284,10671595665),(1285,14698537120),(1286,1058466323049865370),(1287,76171182131349938308202610),(1288,16107307057),(1289,37480722140563735033741346),(1290,118211393167510),(1291,9150233609146070204432),(1292,9335038901779036323954),(1293,9298280541963484291187),(1294,14832853192),(1295,1441184319573041169),(1296,559615093345517799776568885302),(1297,851282596235452572),(1298,14228750535),(1299,118211728728214),(1300,121510196510920),(1301,1049465171444646094),(1302,13872496542762007986201),(1303,175925887369248),(1304,157783945510944),(1305,1135044010866090099),(1306,9335169523209788039283),(1307,1121530463741853896),(1308,117112149631127),(1309,233649442471950),(1310,9187577556224555032690),(1311,118208238633105),(1312,1974484),(1313,1121528812528042168),(1314,183623744012319),(1315,1679520),(1316,16980336800),(1317,1139535512979595432),(1318,8855486620552029077654),(1319,1035911480870232088),(1320,10551803340134145040398),(1321,120410952876146),(1322,9298276030114096889970),(1323,71032952232058840738758770),(1324,139104597270716),(1325,16712106153),(1326,963857191877664907),(1327,819734300642762767),(1328,120410952753266),(1329,819742001720664094),(1330,1612345298226266150),(1331,1072086299601816092997629239310),(1332,1139547611097522389),(1333,2028466290842674116885172300431366),(1334,15503794342),(1335,1099007517198532722),(1336,8634067138824709456076),(1337,9187564045425672847533),(1338,1441220603993653277),(1339,131955691208861),(1340,409871001766641678),(1341,104576031414278396255133725),(1342,8782530966338483356790588807725070),(1343,64987548258139110620332170),(1344,1139539913509396685),(1345,1139539913509298381),(1346,1099002568590942322),(1347,1067469673812541582),(1348,132505849749715),(1349,14955417426364607916704153666395979791),(1350,6641548527698237898888),(1351,623993417178057513059625566343),(1352,1085494518957400233),(1353,16979853469),(1354,9335169526508390031475),(1355,1139547610761625714),(1356,1017931727581429874),(1357,138554639351824),(1358,1139534962686836850),(1359,58827831918618),(1360,14430126215),(1361,9335169523759611019379),(1362,1121511768487010418),(1363,1085496717980844237),(1364,1035946125889749192),(1365,8043600154838469697559),(1366,15906537672),(1367,1414162721943052317),(1368,1639378441399263276),(1369,136904701657257),(1370,8338874179505261527154),(1371,10588822942266880737311),(1372,65894353303314524758671559),(1373,986406527370879090),(1374,8560329705974331457736),(1375,1040455772629557383),(1376,136905574195431),(1377,1116994972370288697),(1378,1441184869798633497),(1379,1139543212648005808),(1380,544999332492271641),(1381,139102986379445),(1382,1139534963089514610),(1383,891425031574011810672575840326),(1384,11437373169657520209951),(1385,9335174026812368273522),(1386,8707921672962785788108),(1387,139104597410005),(1388,1058472919582457970),(1389,1058466323251216591),(1390,8043708259925788049435),(1391,139104932823221),(1392,127008023134415),(1393,10551893412126692425745),(1394,86441553801710807428620317),(1395,206716307021912),(1396,86446239720617418101612558),(1397,282270278373169389826809610246),(1398,355814609279770649),(1399,15089999657227509891106),(1400,4243233078744013463607),(1401,626472622171535567917967384691),(1402,104576695564619044209549341),(1403,9335137963375833579550),(1404,9150638968851158327395),(1405,1116992773749678110),(1406,12507189738243388162054),(1407,136355549462585),(1408,127000640020519),(1409,14020088505352482938909),(1410,9335137998015014060238),(1411,11806479223651947700256),(1412,1017933924591100018),(1413,131955220013071),(1414,76473708761182573218447475),(1415,1121528813870096557),(1416,16107429942),(1417,131955221053455),(1418,8043618172539943247899),(1419,1139531116543705242),(1420,9298240006267967611082),(1421,118211392749682),(1422,9298240006267967471818),(1423,1288077327485624345),(1424,986406528176250994),(1425,1666466567536140370),(1426,1950089428668301334),(1427,76473450479738995181469900),(1428,8634067138824910782578),(1429,990912328974811250),(1430,1139547610560651485),(1431,16979828881),(1432,76473745650166570851860680),(1433,120960977616923),(1434,122407096840658888262115343),(1435,9335174027361318961352),(1436,66498484090639526938230929),(1437,76171182131347190535807180),(1438,1058470170803470504),(1439,986402131270672523),(1440,517946396431958042),(1441,8523382168583935721586),(1442,1139543212648267957),(1443,76171514195260714602004595),(1444,1080990368231252039),(1445,901329760961706433388141428779),(1446,8670956121169920614514),(1447,118211594150041),(1448,123323642009937538569273382),(1449,59485386955573298366970991795922845730),(1450,7870515857365382719099762496520224),(1451,8043744285425212391538),(1452,1085494518957547718),(1453,1085494518957662409),(1454,1666456664482406450),(1455,1121523315976626377),(1456,11807033199946923212832),(1457,132506990485680),(1458,1116979579207491614),(1459,127008022667399),(1460,1058473471284396146),(1461,136905372786802),(1462,11807051246232075173920),(1463,118210789040281),(1464,1121520566325100658),(1465,60150102410084754279964678472482504744),(1466,8080637785666051260531),(1467,916177787583101432530488442964),(1468,1085496717980950733),(1469,1630361895557636173),(1470,13318999609771288756258),(1471,927827290380279867),(1472,62266394973562410019053594),(1473,58827899101210),(1474,1058466873409265803),(1475,1058466873409495179),(1476,1058470172011749515),(1477,127008761258150),(1479,127008022642823),(1480,1139547607003398258),(1481,14430126281),(1482,1950190589710688270),(1483,11807033231835310555168),(1484,139104932405362),(1485,132504976867343),(1486,9150296712869919252510),(1487,463914196288331787),(1488,1666466566462398514),(1489,120960977158219),(1490,1139547053219840016),(1491,1139547053219913757),(1492,1135044011469906035),(1493,136904768422005),(1494,127008022716551),(1495,960732748074450556284108587042),(1496,118210990096519),(1497,1044962122311057576),(1498,127008023060630),(1499,16712106041),(1500,3689646071011162185745),(1501,12618090908207934595091),(1502,1085496717980852429),(1503,1121528814004502732),(1504,7859263322892843270280),(1505,1121523315976560841),(1506,127008022913159),(1507,8671010164368401842290),(1508,131951059468320),(1509,118211795402866),(1510,11437373171306787553299),(1511,1139539913106604205),(1512,9335110971468507898056),(1513,4766908538978287230469930816168050),(1514,1441220608355901472),(1515,66524480462880),(1516,136905372786914),(1517,8634112156672665083962),(1518,8634112154473641828406),(1519,11142315362309506523184),(1520,1135009371148189728),(1521,1837534625711849512),(1522,335),(1523,13208990287230585585702),(1524,4125806661722910743014263376384913609589063714),(1525,303),(1526,17594266632206),(1527,136904701305001),(1528,85214298890254),(1529,97318256050320),(1530,265729972281516046),(1531,896339319089276680710371368990),(1532,139104597278893),(1533,990463861641951598581708652594),(1534,1695793),(1535,126458670047334),(1536,120410080870554),(1537,8855256894083367919638),(1538,1085453831522942992),(1539,13097638680886774136866),(1540,282282369181081190045405478946),(1541,9150666051479267893455),(1542,1085453831523016735),(1543,1139547061072363626),(1544,1058470170803519626),(1545,136903493353653),(1546,1139547611030405333),(1547,86871082541087),(1548,851282596570955932),(1549,517972784979566618),(1550,14698143901),(1551,990912328974844018),(1552,1135033560404377661),(1553,13651153627726985224245),(1556,13208413748962376736809),(1557,10551929453568162258958),(1558,282280554205729115229634494482),(1559,1062978719843827884),(1561,127006881923177),(1563,131951999713295),(1567,1116979579208007713),(1568,851282596369686674),(1570,1338782651207984607975840436797446),(1573,1044962121035997319),(1574,1135039051452530730),(1575,86447051521488350528864343),(1577,136904701190297),(1578,1414162721406165018),(1579,29922832695026112912244742),(1580,1932092624492707862),(1582,118211594543305),(1584,139104932528309),(1585,16174530575),(1587,116009685147786),(1588,118211392749703),(1589,136351656902713),(1594,8043600130098720235574),(1596,1747451634491203618),(1597,14832697501),(1599,1819509228529131554),(1600,819754099772031030),(1601,139102986346675),(1602,120960977551507),(1605,11585118287072999202845),(1606,10551947455322220896270),(1608,1058472916629209118),(1609,1139531116342476954),(1610,927841589400092687),(1613,13355929156955920539687),(1615,98416425255046),(1616,76171514199766513923932342),(1623,1040455772025569414),(1624,127008023109782),(1625,1085487370855989264),(1627,118207903088787),(1629,16711753912),(1630,1135039063399309484),(1631,1040455773166624934),(1632,120410080862362),(1633,986402131404865678),(1634,1040449725651321031),(1636,1058470171944542378),(1637,255045873673483131460744527882),(1638,98967590625448),(1640,129206173646957),(1641,129204025663563),(1644,11437499272096421175334),(1648,10551947481162623221791),(1651,711652309847171095),(1652,1080949680864993339),(1658,166037463367722),(1659,13892845725),(1662,837756402579759239),(1663,8671005660219421343883),(1664,8634058074443668545626),(1665,136904030462136),(1668,86871082917903),(1669,113260302041103),(1670,1504258906229694478),(1672,129207314784410),(1673,7600896314770914394139),(1674,1080966175754780699),(1675,1085496717980573866),(1677,4612208486565456117789),(1678,837768498281513018),(1679,810742502202261534),(1682,8523413693231168536710),(1685,995415378779332754),(1686,1139539913509134509),(1687,37783396502000237560561704),(1689,1135026967093182620),(1694,1135026966354985116),(1695,7933045807683017572498),(1696,1736849),(1697,1139539913106628796),(1698,1058466873409249419),(1699,1974473),(1701,1121528814205984944),(1703,9335174030106943537182),(1705,139104933028081),(1707,139104932765865),(1708,12765628834750780792858),(1709,1139544862318485692),(1710,10551929466762301792281),(1711,990912328639144093),(1712,13892837533),(1714,1802273),(1715,14698152093),(1716,15772262570),(1717,139104932503705),(1719,8855504629451973951669),(1721,13208386729564038815782),(1722,119860593516682),(1723,1058466322848104590),(1724,13208337187767973437495),(1725,549957784193497929607120731413282958934050),(1726,9150666051479267508390),(1727,9298240006262598221958),(1728,9335151500564874297500),(1729,1116991675178483832),(1730,14942159955973921456143),(1731,13355924648408021327914),(1732,74961924180243597642252408),(1733,6715326496793754263686),(1736,124806650757288),(1737,98967590600871),(1739,9150404784419448447030),(1745,69823804974949733793865862),(1746,8486430102296889712670),(1747,1040418382992457758),(1748,11437499272096421175318),(1751,927840490828922958),(1755,9187564043226314096808),(1757,963853886832238615),(1758,1053944579600334891),(1759,14430126103),(1761,1396172513025081366),(1762,7896044219949998620695),(1763,963870386016215063),(1766,810742502202146832),(1768,3948013091777675517969),(1769,1117019163639873575),(1771,11437373169657520111647),(1772,411077715929231053555777610326019267510278),(1773,1116992772810154000),(1777,950361788171845811),(1778,2914801757321091604502),(1779,16979828889),(1786,247607957051781775102520213519),(1788,1711436585126035516),(1790,91284894117785883143143462),(1791,1058466873409659027),(1795,1085496717511073962),(1796,10738704529),(1800,139102113734801),(1802,9335137998015349260457),(1805,2312442299146564760276648040136722),(1806,9335137998015349203089),(1807,14765236377),(1811,108816532174561988472799270),(1812,138554572505149),(1813,1080983767805583387),(1815,8043708243427744768027),(1818,136905372786872),(1822,134702188298408),(1823,1612413468081176614),(1825,13208332681419566997542),(1826,16616688715104353277841031299877453839),(1827,1117005969499996217),(1828,810742502202245148),(1829,1139514620849135674),(1830,131953476337832),(1831,111829881506892948957519927),(1832,13208386729564038815799),(1834,777502516148493539412584661112),(1835,131957100331051),(1836,927843788423381007),(1837,8670956114573656211590),(1838,9150269673679834308631),(1841,5801279234161443803774831741747232),(1845,9335137998015013798060),(1846,9298140900131283918875),(1850,1135035761441079339),(1852,1058470170803527819),(1854,8670987639219748421766),(1855,10537345169),(1861,8043618171438351753274),(1862,10551947454772330766350),(1863,8486484144393913065499),(1864,708167595791297950662873317407),(1865,981871590654828571),(1867,120410953146515),(1870,1139531116342124698),(1871,203417369329699),(1873,9335137998015013822650),(1878,13892829214),(1879,118211393020039),(1890,127008023060663),(1891,1085494518219350199),(1895,11438062316066542919730),(1899,11437526324480443850790),(1909,131951597060129),(1915,968389382095683719),(1925,14765252761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7043d3845b10b5 0x3646a04b8d8fce 0x2e34367885a984b 0x30966128134984f) (w 0x1f1a618c1c30f4d 0x30c261acc270372 0x2e3461a88051412 0x1fba5c6cc270f8e)) (q (w 0x4fc29a4c2785f2 0x38465887529863 0x148c520885a986b 0x2ee2291c1c90a7e) (w 0x2e34426881f10aa 0x7c29187a7100a 0x30e64e9832a8a47 0x1a62e680691481))) (q (q (w 0x1f613f807d0c55 0x2fe2613cc270c81 0xc5261dc5131aa6 0xe3261ec79b034a) (w 0x1bbc4e98301087a 0xa74341832b0da6 0x2a541b383470e0a 0xb5c61e80691876)) (q (w 0x30ec54a8367068e 0xd9c1bf438d80d2 0x1a416b8c3b152a 0x324c0d38940987b) (w 0x146c1d5849d187a 0xe342e6865316c6 0x1a461d8a9504c6 0xe365d387fc80d3)))) (q (q (q (w 0x194e0fc83671545 0x1d25d3c5250755 0x17343804c3b969e 0x7d46db470186da) (w 0x2d661ed8b58987b 0x201a09cc22f0271 0x14d2117cdd719b2 0xd344b64c4381fa)) (q (w 0x1d34368860a988f 0xbf435386790ee6 0xd1c33146d185f6 0x208c3688791062a) (w 0x1734125864510d6 0x1dac4dc873f034a 0x31261418b528ee7 0x1fbc1038a65040e))) (q (q (w 0x31463b5873f0496 0x314436882d914c9 0x17f42f281e1052a 0x19143b983670cae) (w 0x1cfc0d285cd0496 0x2c9a3b9c76b1372 0x1ed21f7c3ef0892 0x1734331845300fa)) (q (w 0xd9c32b861900aa 0x17343b9854317b6 0x1a42a783ef0c52 0x194c3cd838a80fb) (w 0x198a1c5c5cd152a 0x1dce1b385cd0f22 0x117c4d28c3b1025 0x15445684db14f6))))) (q (q (q (q (w 0x13fc3b982ff0faa 0x23143fa83670cb6 0xe2c1f7807d10da 0x173416b83fb131a) (w 0x153c0348701034a 0x3a3c62387f480fb 0x279468086d086cf 0x5340ef82331156)) (q (w 0x209c3a0832b0602 0x6941258645069a 0x1a0c377829d0a9e 0x1dac4dc873f0e0a) (w 0x1a4380807d06ce 0x136e2a187f68717 0x195c2fe83ef1289 0x136c36843ef8b9a))) (q (q (w 0x97418a89e50602 0x1f8c3f983ef068e 0x1cfc4dc83670716 0x153c03e829d0ed6) (w 0x1c040d2824b0c8a 0x2d7461e407d80d2 0x173432b8a950bfa 0x17f456b83aa86cf)) (q (w 0x15042a885e51ad2 0x274a1c5c76b1372 0x2d8c1c589e517ae 0x2c3c131825d0656) (w 0xc8414e8367068e 0x1f40d285cd05ae 0x1dac4dc87050d06 0x154422a872486cf)))) (q (q (q (w 0x19aa1c5cc3d161e 0x1ba43be86330bfa 0x15d443a879b071e 0x53445a43ef8bb2) (w 0x98c1b383ee89b7 0xe2c54a8653068e 0x6942e682d700fa 0x98e26d87fc80fb)) (q (w 0x2902134c4a304d1 0x1f42e683679152 0x6d40a3805c80fb 0xfbe34481a28717) (w 0x2a226dc3850879 0x1736294817d11ee 0x6bc5d3850303dd 0x70472446538a42))) (q (q (w 0xa74438466b9b9a 0x3840314689884a 0x16a374c0090d12 0x1402dc103151a) (w 0xc4c49f86e90ca6 0x2f41bd895705f2 0x19ac5d384550066 0xce29085cd035e)) (q (w 0x4f2189c3010d11 0x4f60fb82d105aa 0x38422a83130719 0xf84167810b127e) (w 0x17340198521174e 0x42409e8643035e 0xf7c0d783e1059e 0x17340198521174e)))))) (q (q (q (q (q (w 0x16c0f8403386f6 0x14281405b83f2 0x2274665886c8213 0xa7414f82e5107e) (w 0x1b4c38f89b9052a 0x1c14211876b084a 0x42c49f82130ae2 0x2401b806301c2)) (q (w 0xbe41bd810900b6 0x13141ed83e1017a 0x92c5d3895707be 0x6bc01981f903ea) (w 0x8c428985210b9a 0x1ff202dc62f0067 0x294a031c7bb0382 0x2f64f58465018e))) (q (q (w 0x229432082f91a35 0x148c28987e710c2 0xf743e584f909fe 0x2a142fe847f171a) (w 0x17bc54240c78a9a 0x31a084c0bd08ca 0x29845a188210e62 0x1194159847f0932)) (q (w 0x298451040c7817a 0x31a085c0bd02f2 0x31e084810b120e 0x298441080c514a5) (w 0x11fc59584f900a6 0x14c4ec8a1c80a7 0x2c0c28988608213 0x1e942d9869b12fa)))) (q (q (q (w 0x212c40287e70b5e 0x1cc40b98b4d1576 0x2e3427980c51042 0x384530805309fe) (w 0x2012085c47f14a6 0x10140f5811512ba 0x2e34085879307ca 0x238c1d68a61018e)) (q (w 0x4244278a5301c2 0x15341df8a1c8213 0x42402988e3018e 0x31e0a2805c80a7) (w 0x125c25441098fce 0x56c5a0410b88c6 0x56e16482b6827b 0x162a109c5ff0685))) (q (q (w 0xc041c742cf831a 0xb56228842285a3 0xc4e0b781731049 0x357a0a5c5070295) (w 0x7546b343438a2a 0x11560dc82d288a3 0x10ec036808f0f8a 0x44c75780c901c2)) (q (w 0x125e5ca870488c7 0x1b475680e105a5 0x6bc0c88230898b 0x118c0258047098a) (w 0x259424d849f1d5a 0x3ab42318eaf0132 0x118e03c82d2808f 0x1c9a023c0470875))))) (q (q (q (q (w 0x1ebc3d4899b02ae 0xf94007840106f2 0x11c0c2845f08c6 0x3247568eaf0226) (w 0x14d2023c44b01c2 0x112c3d64463962a 0xb4c3b5871b0976 0x48400d8379005a)) (q (w 0x3ab4064845f01c2 0x112c0074121808e 0x76c37c8bb9001f 0x324090810f0dc6) (w 0x7c0c241219d5a 0x43c00741db82fa 0x32409081bb03b6 0x359c31e400f9d5a))) (q (q (w 0x34ac6b2410f835e 0x14344cd410f821e 0x17c61881908243 0x10ea02fc12103a2) (w 0x17c23141218622 0x34ac243849f06f2 0x3c52e810f01c2 0x17e0648ead008e)) (q (w 0x3ab408780e10241 0x17c20080470192 0x117c16a400f801e 0x3841bc802d075a) (w 0x28ba007c00f0982 0x376c3f740479422 0x17e2258bfd00f2 0x108c34081af0342)))) (q (q (q (w 0x3c07089590a7e 0x4bc31f410f9d5a 0x25644b2853f093a 0x43e007809f021e) (w 0x297c3fe873b0f3d 0x74c0ce81a1028e 0x38451b853f035e 0x1bbc01280230582)) (q (w 0x205c38288b10d46 0xc21d83a9081a 0x12740938025003a 0x34ac2468487074e) (w 0x3c04f810f0192 0x32ba00ec44b0892 0xc0419240258a96 0x43e3068a36813f))) (q (q (w 0x48622480c90e69 0x49e40b89230f6d 0xc46224844b05f2 0x11242258c6b024d) (w 0x48408883110c7e 0x3c0708965093a 0x17c1694121803a 0x14fc0d78449102e)) (q (w 0x3c07089650936 0x253c097853e80bf 0x259423984750936 0xc08f801d00be) (w 0x3e064800f0242 0x3e0078a3912c9 0x1fba00ec4ef1a55 0xa1439e405f85fe))))))) (q (q (q (q (q (q (w 0x2ecc2eb8d6e8243 0x39e415a8c4103ee 0x152c4a381e7123a 0x15a093c3a715b2) (w 0x2ef4553412f8916 0x103607887b88623 0x124405c8afd08e1 0x21c1d9892505aa)) (q (w 0x2e61698535007a 0x3f43c288eb0f49 0x118421a4463836a 0x11c616e87ee88c3) (w 0x122e43d80fd107d 0x218c1cd839711d9 0x2b840078cb0891b 0x13161bd88088983))) (q (q (w 0x108c246870b11a2 0x13be43c8397072a 0x1c7c40484c10915 0x12341bd84ef0846) (w 0x1236260887a8917 0x64a277c0fd05a9 0x2b1a281c51d02ca 0xb44286c27f068e)) (q (w 0x27c2290c3010726 0x23422e6c3990736 0x101c2e645ef97ca 0xe5c1ca85ee8b9b) (w 0xe641ca84ee8bdf 0x17bc43c4399891a 0x13141ccc399091b 0x2a6418883aa898b)))) (q (q (q (w 0x122c440854b120a 0x173c3f544ef898a 0x241c3e5819710fa 0xeac15a80c10196) (w 0x97c1888a55110e 0x8cc0fc807d04ba 0x1bc45ac8225185e 0x218c2a582d7072e)) (q (w 0x65e2458881098a 0x2b642c784390799 0x2a3c1248803195e 0x17042df854b14aa) (w 0x175c5d942258b86 0x65c494822503ee 0x122c440854b05ae 0x65e2e684ef098a))) (q (q (w 0x20240cb837b10c5 0x2f9421b41978732 0x81c4068566844b 0x65c43f839b072a) (w 0x92610782c0832f 0x3c2a12ec54b11dd 0x65c441425f89fe 0x2024224848c832f)) (q (w 0x65c426888306fa 0xe5607586ec832f 0x10244b2860f0f01 0x2cf4378841d0b86) (w 0x2ad4165833d1006 0x23e411485f30bf6 0x8442a580050006 0x1d1448a42cb8582))))) (q (q (q (q (w 0x152c1d3891d0be2 0x113c48a439791f2 0xe5c2438bc70756 0x84400180050596) (w 0x10641d542cb8582 0x161c308860f072f 0x8a42a582cb1346 0xb2e160821111f2)) (q (w 0x11f45b84025804a 0x10244b287450f02 0x17ea1ccc22903ca 0xe6e160854b05de) (w 0xb042a582ef1239 0xbd424342ef804a 0x94160839b05de 0xe6460842ef8012))) (q (q (w 0x152c2ca83a506f2 0x9416588f90452 0x184217ac2ef0582 0x8a42a58587072e) (w 0x8a43a282f48453 0x8a647c82c10a96 0x8a448e82b103c9 0xb04165802505de)) (q (w 0x107451240258a96 0x18fa114c0250a96 0xb2e114860f147a 0x9c0f2840314ad) (w 0x17540fa8d7d0b2a 0x112455c40278a96 0x1bc423e8475004e 0xe9c012841d15b2)))) (q (q (q (w 0xbbe165854b0452 0x23447238767109d 0x318c0d0869f1286 0xdec07081af1922) (w 0xf3455a84c70a7e 0x112471e8a8f1522 0xf9437883ad1a2e 0xe9c012841d15b2)) (q (w 0x8a448e8291120e 0xbbc0fd854b0be6 0xbcc5d941fb8596 0x7d42638d7d0b2a) (w 0x1bc40fd85d5004e 0xe9c012841d15b2 0xb2c2a58229123a 0x10e420441fb85de))) (q (q (w 0x2b640fd80090597 0x7ee2a58025083a 0xccc21c8a7706dd 0x171c30986591906) (w 0x247448381fb13ca 0x152c3788ad90452 0x184c6c041fb804a 0xf6c22e83ab165e)) (q (w 0x15c41a42299906 0x8a611489070ca2 0x74c5fe8a31189d 0xd1c093836f06fa) (w 0x320c537865908fa 0x256c38c81af0c26 0xef41e289570756 0x152c19e82290792)))))) (q (q (q (q (q (w 0x16fc0fd82610b4e 0x2892093c0250b8a 0x152c2e28127123a 0x25941d74127804a) (w 0x152c09388a90453 0x8a62a58228824f 0x8a41d4843915a9 0x96012854b128e)) (q (w 0x11240c3833d1531 0xe9c1d4891d141e 0x942d381270a96 0x2ab4012418783f6) (w 0x29045074229830e 0x942d38127074a 0x96114818703f6 0xb32093c5870b15))) (q (q (w 0x27140ce418780ae 0x1f34218888883f7 0x67c47583928453 0xbbe30e83aa84c3) (w 0x37659d83ff01b9 0x13e217ac3f90755 0x2b12157c473055e 0xcce0dc899711d6)) (q (w 0x5ea19ec4730755 0x1e4a1c9c4fb190a 0xf4575439787fe 0x1de461582e71bae) (w 0xe660cb86a30da6 0xe6e12a82831425 0x209a1d2c54b14a9 0x2c1c43843af837e)))) (q (q (q (w 0xf1646d885b11b2 0x2e5a1e6ca530049 0x299a1edc31b0dca 0x9ec0ee847110aa) (w 0x257c38289370116 0x19a2218c1970cca 0x10e60cb80890106 0x65c02e80430c91)) (q (w 0x121e1bd881688fb 0x9f4191887108fa 0x2cc15f8c790872 0x2bfc17282e10dce) (w 0x20f442d816711b2 0x1dac33e8893117a 0x11f61ed866512be 0xf12245c37b0ead))) (q (q (w 0x122c0e3837b1526 0x2bfc18d86e51792 0x10c0cf41c787b6 0x205c3248d8504fa) (w 0xafc63c8c7f038e 0x1a0476782e50166 0xf6c373867d12be 0x59c3b586650846)) (q (w 0x236442d883d117a 0x1d20e3c19715fe 0x30ac246c0e11962 0x108c340885b05a6) (w 0x192415f8670898b 0x9cc03f82e505c2 0x19f41408283098a 0x22f43b583db0dce))))) (q (q (q (q (w 0x2bfc46c885b107a 0xe620e3c197038e 0x1c143f7808504e6 0x6721edc0fd05a6) (w 0x13160cb81a1166a 0x15dc2b083d50c61 0x158612389e489df 0x13b401e88fd0de5)) (q (w 0x133c5358a7909ce 0x15de0cb846909a6 0x10dc27680e50e45 0x3960cb8a6b09ba) (w 0x7740f18e43106d 0xb8c4ba819c89bb 0x8c1e582c089db 0x30cc4204023971e))) (q (q (w 0x169e07484868b2b 0x1cd22e6cbe51489 0x1eda2e7c17702f2 0x1d5c18a45d58c72) (w 0x205c3ab83728baf 0x17be1388a5086e7 0x108c38487fb0d02 0x1d5c3fc8871102e)) (q (w 0x5dc09f85f185d6 0x29420b2c16502de 0xa5c126821d1c8a 0x1fec2eb87090d02) (w 0x20f421185350dae 0x1fe44388817117a 0x5be0cb82eb0eae 0x28bc1c7821d13a1)))) (q (q (q (w 0x19322f9c6ef0d06 0x1c54298c5fd0a62 0x28743fc88db06a6 0x13e427f85150cc2) (w 0x1876438848502ca 0x1982317ce9d11b5 0x1eda321c48502ca 0x6fc0e087d90c2e)) (q (w 0x121427c85150ff2 0x236c1a7831502ca 0xb5c4388aff0c86 0x17dc1a785308c87) (w 0xac646d84850562 0x14c642d861d0c85 0x13fc28982b110e1 0x1214298816509f2))) (q (q (w 0xf8c228878c8563 0x262430b8a108a63 0xd1c19987d90a62 0x205c0b383451626) (w 0xdec2a585a91126 0x17ec1bc885b141a 0x13f415880050f1e 0xcce0048165090a)) (q (w 0x26ec2fb84a112a5 0x13e4158878f0666 0x59400480050932 0x1d342be42b1890a) (w 0x19e033818e8667 0x4dc3c4831711b1 0x236c1b8834f09fe 0x2abc3fc8e9d03a2)))))))) (q (q (q (q (q (q (q (w 0xfec382894d172a 0xa440b288171626 0x140048c9f0182 0xa9c1588871019e) (w 0x24343fc418f86fa 0x2432153c1af03a2 0xc428187f905d6 0x30414882a70266)) (q (w 0x205c0028009193e 0x236c00681328063 0x26cc01881af05d6 0x3040b2881701fa) (w 0x360028009193e 0x30400681cb026d 0x224c0028009193e 0x284450f87f8801b))) (q (q (w 0x6bc6158817038a 0x343db8697026e 0xc6c21186e50d02 0x216c0ad82b7058e) (w 0x2464f80c1031e 0x228c1588871000a 0x21c42828c02801b 0xc600688a30562)) (q (w 0x13e428a837d108d 0x33c0b284230d02 0x327c2638031001a 0x3606780050012) (w 0x233c4638e571235 0x18bc3ab4031941a 0x21c472b88ff1206 0x345068291119e)))) (q (q (q (w 0x5ba006c0cf02ca 0x4ce05780c19a2a 0x12e209bc34305d5 0x167c17d80a504ae) (w 0x1fc13a82730b7a 0x2b4461582e7010a 0x19f4332875501fa 0x20f424381970ed6)) (q (w 0x1a0419084df117a 0xdec09b40a58846 0x29426388a282b7 0x2bc50688cf02b6) (w 0x140048c9f0522 0x13f41f282ad10b6 0x2960b280cf001a 0x2c4c0b7c0fd05a5))) (q (q (w 0x216c1bd818f902e 0x27d4451815b055a 0x36067800d014a 0x27da052c47b12c9) (w 0x177432640cf92b2 0x146446d89a712f2 0x95e43884ff0a2e 0x245c5c58a1119e9)) (q (w 0x257c4a682570756 0x19941fd88e50f0e 0x13e424c8e570636 0x154446784fd07ca) (w 0x59450683790562 0xac40b2803084af 0x13f41f2837904ae 0x33a446d403182ca))))) (q (q (q (q (w 0x259212bcc930a3a 0x59427c8257074e 0x233c47f80a510e2 0x95e1588871053a) (w 0x59412b80a51419 0x205c61b8496814b 0x11ec48b425786f6 0x29442d425784ae)) (q (w 0x30dc052c25706fa 0x233c5f58926854f 0x35dc0528098855b 0x240028a11055a) (w 0xa9c12b887102ca 0x12c46fa892e814b 0x95e0cb866512be 0x29623d89170149))) (q (q (w 0x3a7462640318062 0x23fc3ab8165014a 0x395c018885b053a 0x29450688cf0562) (w 0xdca018c87102ca 0x41c26342a79a2a 0x2940678030856f 0xc409b818e8063)) (q (w 0x228c1bd837910b6 0xbac28a8192814b 0x30c0c7837b035e 0xde442d88a3014a) (w 0x296018816506f6 0x131c09b80e1126d 0xdec40b80a50902 0x216a052c0311126)))) (q (q (q (w 0x228c07e80cf86f2 0x205c49b80e1098e 0x56c1bd80311126 0xbac0c780ce82b7) (w 0x63e4518369019f 0xb1e42d82eb1855 0x7dc1bb81d10269 0x3240c7802f03ea)) (q (w 0x1f643828b950186 0x205c0528b13163e 0x1a040ad84811146 0xbe01888930846) (w 0x2941bc8361058d 0x1a040ad84811146 0xc458988170846 0x39341b280ce8187))) (q (q (w 0x294018802f0186 0xdec0ad84811146 0x2962a188ce805f 0x1f6407581b9126d) (w 0x205c01888a31126 0x2b60568c248187 0x74c28a8b950322 0x2c4c060870501aa)) (q (w 0x59405780c3020a 0x205c158802f0062 0x2b402484fa8187 0x14540c9819104ce) (w 0x2aba024c0d503a6 0xbac3d2869b129a 0x122056c8170ff2 0x594056851512fe)))))) (q (q (q (q (q (w 0x1eda024c02f10e2 0x108c34081b71c12 0x2b642d889301fa 0x7543db807b1129) (w 0x216c14e8893015a 0x3f402487d9054e 0xc4061885b053a 0x205c158802f10e2)) (q (w 0x45c26340319146 0x12601884810012 0x205c3ec80e91805 0x35406040ad90b6) (w 0x2bc02480ad01a2 0xac4017887102ca 0x360188481001a 0x1b453e838909b5))) (q (q (w 0xc60cb81af035a 0x71446d851f0325 0x175c4f7834701aa 0x21c418d86e5062a) (w 0x1260b2800d005e 0x9bc33a80ff05cd 0x31fc1c0832b0476 0x1c140d6806d14fa)) (q (w 0x1dac33e83fb129a 0x20f40e6819705f6 0x260c45140ad917a 0xc402480ad0183) (w 0x22f441e80af053a 0xfec4a688710e0a 0xac4017876b0cfa 0x2c440b2800d0206)))) (q (q (q (w 0xdf40064049801a 0x2b6508805e801b 0x300c07085050181 0xbc4388049001a) (w 0x18e404d400d8562 0xbe004800512ae 0x6b401783eb11b5 0x3445887f9039a)) (q (w 0xbe1bd88710206 0x1473f8cf70135 0x203c46740498012 0x24c0d640c19126) (w 0x1243fc40938396 0x21c418d86e5143e 0x28443db837b035a 0x1260e681030126))) (q (q (w 0x72c0e2848b008d 0x5343a04047835e 0x22c43fc8757005e 0x39fc438885b001a) (w 0x6b404d83fb129a 0xc6c372804706f6 0x40c00480050092 0x17f42fc402f86fa)) (q (w 0x24f41a9864d0a82 0x3432023c63911b6 0x231c02380498d2e 0x243c6ac88cf0e52) (w 0x19943c3870b0e56 0x228c32f831b0846 0x4fc4588893169e 0x5b443880cd0196))))) (q (q (q (q (w 0x5843fc800d000a 0x97c1be885b005e 0xf946688b02808f 0xfdc1198e570f0e) (w 0x4fc45887fb0636 0x236c4388353001a 0x5b40e6804712ae 0xbc0b087f9000a)) (q (w 0x4541e6402f84be 0x1fe417f83ae808f 0xc6c372802f0fb2 0x1eda049c37d10b6) (w 0x216c17f885d1412 0x24c01787d906fa 0x24e103840c805f 0x1b7a017c02f12d1))) (q (q (w 0x30e451809b820e 0x33da064c34f11e1 0x30dc13040cb83a6 0x2ee2066c8171422) (w 0x22f441e80cf832e 0x7c3db802f102e 0x1f6473f83e281a3 0x205c06881038372)) (q (w 0x38ac29a40d1805e 0x34017881701a2 0x41601780d105d6 0x14ec07081d7147d) (w 0x205c08280fd1146 0x1ec4db4105805e 0x224c08287b70366 0x3406887f91162)))) (q (q (q (w 0x26da082c02f102e 0x205c3db81b3186e 0x3406887f91162 0x416082844b005e) (w 0x216c1bc802f0265 0x23c2082c0d1020a 0x34471583790eae 0x45e006802f102e)) (q (w 0xd64372889f0ce5 0x13b40fd8699057e 0x2bfc07e8ae508c6 0xb3408b813390b6) (w 0x22c445e883d015e 0x205c0688e2b0ff2 0x6bc082800d005e 0x38a4478414d8a7e))) (q (q (w 0x14fc3db81af029a 0x34471580c3070e 0x414006802f102e 0x22f441e8132829b) (w 0x18e43db81170366 0x38ac3fc88b1015e 0x1e34061800d102e 0x2be068802f020a)) (q (w 0xe418d839d082d 0x20f446c80af11b6 0x205c00688b1117a 0x4143c680c30ff2) (w 0x2be0cb80d1005e 0x103c17c8d030a5d 0x236c7148039062a 0x33201cc7f91162))))))) (q (q (q (q (q (q (w 0xe431c898105f2 0x30c3c68e2b015e 0x205c0688105029a 0x361a01cc00d005e) (w 0x17c2057c3ed1696 0x3440b8e2b06f2 0x14d2061c02f01a2 0x6c4061885b0a76)) (q (w 0x3440b8e2b0072 0x273a017c02f01a2 0x65c3374039832e 0x60cb80008187) (w 0x19da066c1970ce9 0x65c37d40d1832e 0x4ce0cb8668822f 0x142a0a6c1970cd9))) (q (q (w 0x65c0aa415b832e 0x5860cb8cca82ab 0x37620b2c1971071 0x65c6c2416d832e) (w 0x6460cb8648831f 0x18120d8c1971395 0x65c0af41b3832e 0x6de0cb870282bf)) (q (w 0x5620e2c1971515 0x65c5334159832e 0x97e0cb8a7c8397 0x2212133c1970e39) (w 0x65c62242a7832e 0xb1e0cb84668563 0x2e21a1c1970b79 0x2c9438240b9832e)))) (q (q (q (w 0xbfc0cbc85b02ce 0x216c2d3885b06cb 0xdce372838e86e3 0x25721b8c37906e1) (w 0x4dc2618377875a 0x1004449837b102e 0x1cd427e80e107ca 0x11fc53085cf14a6)) (q (w 0xdec2134137801a 0xde444984230d02 0xdc63ec83710982 0x28452381d30ad1) (w 0xe7609b80571e16 0x1840eb86f716d9 0x1cac37783470c72 0x108c38283151422))) (q (q (w 0x1cd442d8aff0dce 0xe741bc88d9005e 0xefc46783ab07da 0x117c26588b1079a) (w 0x224c1b884c708ea 0x259426583cf026e 0x1eda017c4c708ea 0x3c2c1c3881704a2)) (q (w 0x108c340870b00c3 0xbc1e3889300ae 0xbe265813706e2 0xbc6b2896500ad) (w 0xbe09b84c708ea 0x130c2fd83ad1c7d 0x19f439f82e70522 0x38446381670ed6))))) (q (q (q (q (w 0xde442d802f001e 0x73c05643718982 0x24dc03088170fb2 0x1a04385853f035e) (w 0x15c01780e10846 0xdc4449885b026e 0x205c589845480c3 0x184089811b0fb2)) (q (w 0xbe01780e106e2 0x34aa030c1991629 0x6642c640ad825e 0x4be0cc8c168237) (w 0xbda09bc1991359 0x1e040fb822d0572 0xae623c8964845b 0x1e7c3f987e3019d))) (q (q (w 0x21ac41180ce86e3 0xdc45fa839d8f52 0x201c09087e0875f 0x4863c683af0f42) (w 0x201c40e828509ed 0xc9c51743af8f42 0x1bbc360819f064f 0xf1e21187050d02)) (q (w 0x4821e7c4011985 0x14541e7806d011e 0xdf41bc840109f6 0x12c20088e88243) (w 0xae43b88a1d0242 0xde41be812102d2 0x303411841218012 0x4fc22485f087ef)))) (q (q (q (w 0x86c118440f82e6 0x27e43db421b835e 0x284440b88710ff2 0x1124036808f012a) (w 0x2560a287fa811f 0x23e207808f079d 0x2cfa1e7cc5d0c9d 0x2dd41e7800f1262)) (q (w 0x5a409084010012 0x1de2047c379011e 0x1e9a090c0fd05d2 0x207c42a82e9819e) (w 0x21bc58388d2879f 0x1ab2207c8d510b2 0x11fc56d441792b2 0x16bc67f854f150e))) (q (q (w 0x12c0288401009a 0x297c0cf4427882e 0x266222ac68101fa 0x5e4213854d017a) (w 0x212a231c08f082e 0x4fc6de87e718aa 0x5e4382868302d2 0x119e213808f082e)) (q (w 0x1fda243cc1b10e1 0x119c243886f188e 0x11240b4813f08c6 0x109e20b8179084e) (w 0x1ea2231c29f05cd 0x5a431e44678896 0x2b6a243c41702e6 0x101c2f4848b88be)))))) (q (q (q (q (q (w 0x1342d78541150e 0x4fc60d829d102a 0x1004047880500a2 0x5e40b988070096) (w 0xd345c1404d882e 0x1f84403804d1b4e 0x5cc0bc8169027e 0x14d2026c417084e)) (q (w 0x4fc48b842308aa 0x1004213877f00ea 0x121c04784170096 0x28742e84407809a) (w 0x12c474840708f2 0x105c028840115b2 0x27a43fd4407884e 0x1e5c0908dbd1096))) (q (q (w 0x244f9897b08be 0x10ec1d688e9027e 0x1dfc03a804d090e 0x23c0258401084e) (w 0x101e20b8179080e 0x212c43083530ff5 0x101c6218dbd0fce 0x121c0bc8169027e)) (q (w 0x109c3bf8075009a 0x23c20b804b0802 0x4fc245812082d3 0x134243843b075a) (w 0x2a1c047877f00ea 0x10040b480510b5e 0x12e21384170096 0x12c2258a5f17d9)))) (q (q (q (w 0x105c09f8487009a 0x37fc73e404b811e 0x321402581eb0096 0x14623f84f8809b) (w 0xfca047c4830179 0x20346b94121850a 0xd4e09f805c82d3 0x31621f9c2f90629)) (q (w 0x2b2421284230bbe 0xb8a200c30501e2 0xb8e18086350bbe 0x19c2203c24d1859) (w 0x12e43f7835b061a 0x105e18d86e517aa 0x21944038b1f0f91 0x11564f787bc884f))) (q (q (w 0xcb2243cd150be1 0xbaa245c32b0086 0x14d2081c8170206 0x2932175c6d705b6) (w 0x19c224bc99d1732 0x152c55a44db8266 0xb1e1638a0689fb 0x1792112c3b30449)) (q (w 0x3a427645038aba 0xb42276c29d060a 0x172a285c7411272 0xe3a28bc36b0a5a) (w 0xc1e1508307057e 0x402297c27f0861 0x15643384101829a 0x1ea40de87e88a63))))) (q (q (q (q (w 0x8d411d81b08ad3 0x1c14341832d0ff6 0x1ef40de87fe8b1b 0x1ff40de87ba8b4f) (w 0x1ed40de87f68b53 0x16be2a58bb2837b 0x131a2dec14d0df9 0x2952270c4e11782)) (q (w 0x2722e5c1eb03d2 0x31a41e08f0b175a 0x23042c643c18232 0x173e180838305fa) (w 0x15a22eec1af02e1 0x17720dec1bd1836 0x1ac51f81bd1762 0xdec1be8b8d0782))) (q (q (w 0x46401081ad027e 0x58c6ba41bd835e 0x6b41e080a90006 0xc0de8c1118d2) (w 0x841bd8bad0a9e 0x6bc51f81af0232 0x6a429f40218232 0x6bc01081191636)) (q (w 0x4662a688a48043 0x840d781710461 0x7c0be41a987c2 0xae01081a90056) (w 0x3bda010c02103b5 0x14fc28a8c7b015a 0x4d400280d912ca 0xac0d780210222)))) (q (q (q (w 0x6bc010811109c2 0x86a002c02b000a 0x4544c140218db6 0x2b628a84f88057) (w 0xa642d387890b51 0x88c4ac81251a82 0x6bc29f84ff0a1e 0x434056866100d6)) (q (w 0x198405689a7098e 0x2e3462380bc815b 0xdf418981eb0ec6 0x2b409f817302c6) (w 0x2e32056c02b000a 0xdf41898763188e 0x1409f817302c6 0x366056847f0056))) (q (q (w 0x6fc4b086171b99 0x7cc0f881ef0382 0x1601580050ec6 0x6b40278cc10995) (w 0x3504054402b821a 0x359c0d780050056 0x6bc056847301b2 0x6bc52340058042)) (q (w 0x15c4d48c7a8057 0x28a2027ccf70a7e 0x2a40868b4f1262 0xac0d7853f009e) (w 0x6fc3fc4005800a 0x6bc704806b08b6 0x6bc6a080ab000a 0x267c5224005800a))))))))) (q (q (q (q (q (q (q (q (w 0x2ae749896c8057 0x2b63f481b5100d 0x366002801f0f19 0x61411886cf07c5) (w 0x17da002c00501b2 0x8c206cc4750c1e 0x43622581850196 0x28541dd800f0985)) (q (w 0x1e346b3804e822b 0x16002837b035e 0xcaa027c1f30b95 0x19c45d7823505b2) (w 0xbec1c1825f0872 0x496360838905fa 0x2d0a09ac0e114a5 0xb420b1c5e7074e))) (q (q (w 0x54429a417d868e 0x4c00a83748353 0x10c02288e48027 0x7be21c8c78837b) (w 0x17820f8c34f1241 0x81c49e82e70522 0x1c6c17184ba83e7 0x2dc2118c77d0cfa)) (q (w 0x11a4434429988f2 0xb8e2f285e3053a 0x1cd2189c3190d25 0x4cc3a343bb801a) (w 0x138606787aa8783 0x15a60ef81dd04f9 0x1f9a0a5c1810295 0x1c69241818a46)))) (q (q (q (w 0x16a61a783308b4f 0x20722eecab71855 0xa042f945a98b52 0x151c06887388bbf) (w 0x179e5ea8c788bc3 0xa3a2f8cae71181 0x356c3ac862103ee 0x17e62df8a95158e)) (q (w 0xdb451788b31b05 0xdae2fc834706d6 0x1ea21b6c52b1401 0x116c3d4452b870e) (w 0x208c43580cf0bf7 0x187631c853a8c0b 0x1814310c15700b9 0x18f622d83f68c5f))) (q (q (w 0x1e12317c1990c5e 0x138c3f3863918d6 0x6e436787d08c87 0x1b5229bc1990a6e) (w 0x19264558831019e 0x23ca317c62f0a6e 0x193e37287a90d32 0x6644328b9b0e85)) (q (w 0x213a328c62f0892 0x119a329c8970a42 0x2c1c44c465f819e 0x19a64328897109e) (w 0x14b432c85170c45 0x199c1a585ac8a5b 0x16b609980cd0ede 0x6da311c44d0f51))))) (q (q (q (q (w 0x10940378073057e 0x1ce18a82d30a6a 0x22ac41880cf1965 0x194631786511116) (w 0x199e38285df09ed 0x6644df86cf0969 0x18bc336c4490cd7 0x1134335462f8ca2)) (q (w 0x19be0c886708ca3 0x342a33ac62f10e1 0x18844494677803e 0x18bc458862f0cea) (w 0x19d606787a88c43 0xe76310844b0739 0x1d0c2438e11186d 0xe744aa88db0332))) (q (q (w 0x18bc458862f0c42 0x18860cc8102873b 0xfba1cec39d0c5e 0x112c1f143ef81fa) (w 0x1a2613887fa8c5f 0x22640d985e709ed 0x22c042888d1052 0xd3c34484f68bcf)) (q (w 0x19345ea88508d13 0x1a644be86e50c96 0x33c3dd46938d36 0x1b5646088450d5b) (w 0x2d141458e151a39 0x1a6034845912f6 0x31e2145c05d112d 0xc5407d81b30612)))) (q (q (q (w 0x22c49b805d078e 0x2da44ee83dc8db7 0x8c23282f3193e 0x247a179c54b079a) (w 0x3f411843dd81fa 0x1b7e2df88fa8463 0x2874520847309e9 0x3a5c6c446e39d8e)) (q (w 0x1b8c46c46e9880a 0x24da374c39d0dd2 0x3b1c4158a7f1b7e 0xfe42028e97178a) (w 0x1e2443b46e38dc6 0x13fc28a8513134e 0x1bc41a984fa8de3 0xc3c0fd435390ca))) (q (q (w 0x132c0a2806b01c2 0xefc3fc89a716de 0xe7450e85150a26 0x1bce76289c883f7) (w 0x1bcc6bf8d45090d 0x321427a8473178a 0x1b8c0cc835303f6 0x35f20fdc39d0dd2)) (q (w 0x2f1472d81eb03ca 0x1b8c0fd84051d2e 0x185c72e41fb873a 0xb444b86d5126e) (w 0x1eac06488988dab 0x127422d805d13da 0x13ec4b984f5027e 0x3712064c35308d6)))))) (q (q (q (q (q (w 0x66449b80cf0a56 0x2194378882310d6 0x14ae1ce81fb0daa 0x22c211870b0865) (w 0x1f3418783948dc7 0xa144fc87ed0d9e 0x664631845b0f56 0xf9429586e3072b)) (q (w 0x7ec01686d50192 0x31c3fc40c9873a 0xe7428a8893018f 0x14ae02e889283f7) (w 0xd4c0fd84fb027e 0x7ee1ce80c911b2 0x224c0fd83e50dc5 0x1b3c0bd40c98192))) (q (q (w 0x131c4a485b91b16 0xea423984f91542 0x1de20bdc46b1482 0x84c34e845f1666) (w 0x1b3c2d187c90462 0x193a0fdc87717c2 0x3f40fd852100d2 0xb4432884b0f36)) (q (w 0x3240bd86d508d6 0x4e2034c39d0332 0x33f42ec831f018a 0x288c0ec836f0ee2) (w 0x129422d84f90312 0x27b45a2865b093a 0x3164a085bf0dbe 0x1f9c27283dd0ffd)))) (q (q (q (w 0xa1c14486928273 0x138c3d3819f13f2 0x207c43085ff08b6 0x269c09c81450a16) (w 0x31ac6dd83248273 0x31409c86cf0a46 0xb436a846b00d2 0x6641ce859702f6)) (q (w 0x319c53640698192 0x13e451389c9080a 0x21c2062c9d709f6 0x51429e413980d2) (w 0x14541df87f90996 0x1e7a0bdc39d143a 0xd3403589e30c72 0x62642d850b09da))) (q (q (w 0x148c0e984ed00d5 0x213c5bf850a83f7 0x14fc09f81fb0312 0x12046bf40c5818a) (w 0x38426583cb098e 0x148c6a283010852 0x314449839d018e 0x23641ce813902f6)) (q (w 0x712062c0c900d2 0x3f404f40c7853e 0x314016887110b6 0x1a6064806911b2) (w 0x4fc27a83e50259 0x11ac52087cb08f2 0x152c4328e59013f 0x22c04f40c58332))))) (q (q (q (q (w 0xe5444b409f8a96 0xbcc01680c5013e 0x33f204fc39d00d2 0x286422e8da3165e) (w 0x2a041d183df0f02 0x237a062c2f30a96 0x152c2878b19003a 0x9c0fa8c2e803b)) (q (w 0x8441608b8b1afa 0xbcc6088d7f07f2 0x745c4854b1612 0xbcc584809f018a) (w 0x1a42a58199073a 0x11e439484fc804f 0xe8a034c54b0f96 0x152c54083ab07be))) (q (q (w 0x664013837e813f 0x37fc224822c804f 0x8446258913001e 0x3161ff8959009a) (w 0x98429183ef0f35 0x10ec48a806d018a 0xf2409f84491422 0x13ec1c984430896)) (q (w 0x13040168959009a 0xe7401383ff0096 0x66431e40278332 0x3260978026818b) (w 0x9c06281b90fb1 0x4b428a8386825b 0x9c0cc821b0192 0xae44894027873a)))) (q (q (q (w 0x2264045898a8193 0x1a043418e550f12 0x269c0cc84230e0a 0x4cc29884a8825b) (w 0xa0c140803718ae 0x12e474f821103ca 0x38407a80fb05ee 0x2b2c64183471372)) (q (w 0x19643b581370576 0x11ec24e802d1b02 0xde22f839d08e6 0xdc2058b5b0755) (w 0x15441ce851b14e2 0x11cc6924037804e 0x145c1d58d93000e 0xe9c5ad840a800f))) (q (q (w 0x146c0538a71000e 0xcf453840078aa2 0x29e2a88b5b0a36 0x63c0b686b10415) (w 0x4be1e384b9010a 0xc2409786ab04ad 0x1e12097c23d061a 0x1b940a2834d05d6)) (q (w 0x294c01641398636 0x626070817b81fa 0x7160f481eb08c9 0x24da0f2c0f90341) (w 0x13dc63f80cd01ce 0x1c3ee88e113be 0x53c3fe85150d9e 0x225c02e814502a6))))))) (q (q (q (q (q (q (w 0x1b94460884510ea 0x39e2a88a910636 0xe742898007006d 0x1e01385511522) (w 0x9c27f85150259 0x20640954037873a 0x1c2c43287a900f6 0x10d41ca412b8846)) (q (w 0x4ac63182d30966 0x108c385819908b6 0x1b3c0a287fe8257 0x149c43b87df00ba) (w 0x2104318830f0bfe 0x15d418d877b0256 0xdc365802d157a 0x154407380071a8e))) (q (q (w 0x4da003c39d004e 0x1a040cc81a10cee 0x223427040378846 0x11cc2e68e9f1a82) (w 0x132c26383ad08be 0xdc070876b1372 0x4dc2288d0a81cf 0x108c34081990342)) (q (w 0x12cc2e688928257 0x1f32095c39d0256 0x68449b8d0b070e 0x6cc63c412d8332) (w 0x67c1938569026f 0x22c1c3822883d3 0x3ec0f48d0b0336 0x17c40388309025a)))) (q (q (q (w 0x39c01687cf0256 0x1dec37281990a26 0x1b0421186810636 0x1c43888d90e0a) (w 0x179c29a40e7873a 0x1a0418d86e50342 0x5c258412b8846 0x22f446789ef025e)) (q (w 0x67c2b4814f11b6 0x21c4073812b1616 0x1a04360800711b2 0xc6c21187050dca) (w 0x1e01382d70ab6 0x2d0a00bc513183d 0x2902073c50f0a22 0x1c01385131652))) (q (q (w 0x18e43ec412b873a 0x18e4114412f9422 0x342c0cd808b03f7 0x1f3c096812f078e) (w 0x108c46c88710d02 0xb41ce85130332 0xe7400380170256 0x351c2558a40802f)) (q (w 0x395c1a785f28257 0xf1c46d8281117a 0x1c1409588711616 0x1c16b8027002e) (w 0x359c3fc4007873a 0x5e06281af036a 0x40a003c007073a 0x1124003412d818a))))) (q (q (q (q (w 0x12c55f83ba825f 0x9c0038551073a 0x9c4b3420b825e 0x177a108c0070416) (w 0x236c72b84f7069e 0x84e3828871117a 0x4bc105802705ae 0x314317412f8422)) (q (w 0x1e0cc8007025e 0x1392097c46b0739 0xc545c0879b028a 0x127452c834708b6) (w 0x29c538840b005a 0x1c013839d0a36 0x4e427140a7825e 0x31ac2728a510c2e))) (q (q (w 0x108c18a86810f36 0x269c097c007073a 0x31c43240a7814e 0x109416985351046) (w 0x31ac29d817f0852 0x29c29186cf018f 0x29e003839d09be 0x4be0538757025d)) (q (w 0x4bc29181d3018d 0x1c1ce84df1492 0x29c18d86e5078a 0x190c52840a7800e) (w 0x9c09540c78fce 0x1fe2095c39d014e 0xc6c37280c70272 0xc92063c4230d02)))) (q (q (q (w 0x31c2918aff0312 0xe74053800710e2 0x2cc13340a78256 0x1e9442a881f057a) (w 0x8740a28139155e 0x269c18a84b909ca 0x1c1434184230d02 0xc6c37283c4818f)) (q (w 0x1c09580a7025f 0x21c4095c449014f 0x31ac06584e48313 0x216c07e8139064a) (w 0x4ac605802d0312 0x9c00380a70aa2 0x29c01389670257 0x148c06388588313))) (q (q (w 0x1c01381891096 0x2bfc19283da818f 0x31c260802d01fa 0x29c003812b0892) (w 0x252003c39d002e 0x153c5864017869a 0x1f6c2904095800e 0xd62fe8034814f)) (q (w 0x95a063c9551161 0x53c14b812b82c2 0x274c5c188ff02a6 0x62646988451182) (w 0x11242808433112d 0x5c38587fd165e 0x16ac11983e50846 0x82e2a785bf13ca)))))) (q (q (q (q (q (w 0xc8c2ce8ab111c9 0x19e43b087770c16 0x1dac4dc83490696 0x8e412a859c8423) (w 0x84425c81898312 0x150c42288c10432 0x1dac39f88cb11a6 0x86e43a88e10416)) (q (w 0x84410f821702d1 0x85e2a183150fde 0x234c1fd87510436 0x232c42288c10416) (w 0x82e4708875000e 0x236210dc0410199 0x1b3c3ea420b8416 0x33c54d42298fea))) (q (q (w 0x254116c8491186 0x4fc58b8a40812b 0x1b3c03d8ae315d2 0x8c422488648463) (w 0x108c34086390f52 0x144c5448a708463 0x109c574802d0a36 0x112400f81991cb2)) (q (w 0xd1c11880cf0f52 0x208c43584230d02 0x2b0c31c86748463 0x21ac4118231062a) (w 0x318c1e34231812a 0x24ea11cc1990702 0x1fcc12bc543047a 0x99e3fb87f50fc6)))) (q (q (q (w 0x1ecc3d187b104ad 0xa14141845b0f6a 0xd241a582390fde 0x1c1fd8751012a) (w 0x17bc00b42398462 0x1a041408267002f 0xc3418484b90846 0xa146024257862a)) (q (w 0x12e4187825708b6 0x1d441188239062a 0x254105800707f6 0x8b64388095845a) (w 0x1d5a118c30f0fb1 0x284211cc2311bce 0x8e43f78757165e 0x108c34080168473))) (q (q (w 0x5c6f387f8802f 0x8e418a84b90462 0x82e11680950416 0x1fcc31c80cf0f3d) (w 0x82c46d422d8fc6 0x116c3564095812a 0x10ca105c8c1108a 0x16cc03d876d0822)) (q (w 0x11242ec87a910ca 0x13642ba8165003e 0x18cc4d3835b04fe 0x1f2418a87ef0f2a) (w 0x1c2c3bd86451586 0x1b945ea85ff0846 0x21b441180950636 0x1424069407b800e))))) (q (q (q (q (w 0x12e43c4864b061a 0x1b3c4d387e9062a 0x1e1c322882300f6 0x165c1058bd50bfe) (w 0x1ee04a831b0dca 0x17642dd857511cd 0x16cc12a84150452 0x9fc10e8017061e)) (q (w 0x13dc4f787890c96 0x17fc5ea807b069e 0x1b943c3873f0416 0x254003831b0ed6) (w 0x1d440c440178b2e 0xd3c27b854307f6 0x1c465887511a6 0x1a9a03dc017012a))) (q (q (w 0x269c362864b0b6e 0xc0418686cf0542 0x208c43586451586 0x16d45bd876c81a7) (w 0x18cc1ad849102ca 0x2ec06983150f2a 0x26e43a88bd50bca 0x12a4372877b0f0e)) (q (w 0x2f6c18d876b07f6 0x17fc411886d10de 0x13bc085811681a7 0x1ac2a18679005a) (w 0x1dec3eb87c30faa 0x42e3b5873f0636 0x54c68680770201 0x8a43f187ed0f3e)))) (q (q (q (w 0xb4c528819f0162 0x1a04003819918c6 0x116c22484230e16 0x105412a810b0d9e) (w 0xc24187864b0aae 0x1e243c3821d0602 0x17fc18d84f7062a 0x5c03d80d3069e)) (q (w 0x16ea00bc095000e 0xc54184821d107a 0x192c12a8789082a 0x17fc1a7831b0f0e) (w 0x242a03bc4f711b2 0x150c25484ef0926 0x105412a8077118e 0x1cfc10e83090c96))) (q (q (w 0xc543c4877b0f0e 0x17fc18d876b09ee 0x5c46c8871069e 0x219a00bc095000e) (w 0x1b3c56180710722 0x1c417852910ea 0x1c600b8e6d00c2 0x1c40ab86491161)) (q (w 0x198423c8a4080e3 0x1de43b8871002e 0x3a7423c8d410d59 0x230442288e10ffa) (w 0x1efa03dc145027e 0x1f0c0674095845a 0xc92085c79d0fa6 0x45e27287e701fa)))))))) (q (q (q (q (q (q (w 0x42a04ac1450129 0x2546b38d4103a6 0x11fc01683e708f2 0x4fc330845f002e) (w 0x1dc03d84230e3e 0x1ee00b8071027e 0x256112819b0171 0x25444c83f512a5)) (q (w 0x14423c83e5005a 0x1ffc28a84f909f6 0x51403d88cd1092 0x1c03884df00ee) (w 0x3a8a038c13f002e 0x16fc4f6865b0bd6 0x4c43118e5880ef 0x108c340819f0332))) (q (q (w 0x1eea03dc07110e2 0x184c1a388f108a6 0x42e2df89ed0cb6 0x5962a68901087d) (w 0x594085811512b5 0x3ac5d2410b8516 0x42c0168535019e 0x238446c88451182)) (q (w 0x42e0388017000e 0x130c04b80031265 0x2e4c30983ab0832 0x16fc03b89ed0cb6) (w 0x2cc095400380ae 0x2a7c03f83490696 0x20a40cf823d1706 0x1a044478891111a)))) (q (q (q (w 0x1de211853500ba 0x17434081fb12e1 0x66403b80030846 0x1f5431c87b28007) (w 0x5c224800280ef 0x1bc2d64003800e 0x1ec001852a80df 0x18743db409780e2)) (q (w 0x38458d411590b6 0x313c03785d48257 0x1b940cc883d117a 0xb407a80110636) (w 0x108c340819f0256 0x42c00180170a6a 0xe04b807100f6 0x28c067844b0f79))) (q (q (w 0xc03888491186 0x342c52981fa8007 0x17434080e1033e 0x25e0cc84230a6a) (w 0x2a7c5c186c70545 0x112404b410b831e 0x626289871682cb 0x25920fdc1350a69)) (q (w 0x6641ff83d117a6 0x42c467420b80da 0x3d404b820b107a 0x1a040cf81fb005a) (w 0xb5c0b284230a6a 0x1bc30b87bc812f 0xb407580f50fbe 0x3840cf801114a6))))) (q (q (q (q (w 0x108c29a86e50d02 0x238446188490636 0x5c003807b012e 0x212a03dc00300e2) (w 0x25e070801702f6 0x3ae070817b10bd 0x207c03786390f4d 0x1d4c3bc80f510aa)) (q (w 0x25c0758a53005a 0x1b9400b80030332 0x67c00880e10636 0x1ec29a84230d02) (w 0x5ec430406f80e2 0x1ec29a80e100de 0xe0018071002e 0x5c003839111b1))) (q (q (w 0x217c175831480df 0x87407a840680e3 0x14d43fd86d7062a 0xb5c037802d09ee) (w 0x22d41a7815700e2 0xc00b88c110ea 0x1ee302887080df 0x1ec0ab8649105d)) (q (w 0x2b74224882e80f7 0x3ae03d805c812f 0x1ec432812b0a69 0xaf4455892a8217) (w 0x255414182810166 0x13dc29a86d7062a 0x42c1a7807b05ae 0x1ee00b800301d6)))) (q (q (q (w 0x174075c391105d 0x19a2085c007002e 0x3ac29a810b0256 0x1c03d831b0dca) (w 0x1ee00b80030c8a 0x66449b86cf1b89 0x1b6a030c82f00c2 0x1841a781571156)) (q (w 0x1dac39f802d09ba 0xc037800700f6 0x3a42030c199012e 0x219443886cf0896) (w 0x1a040cc8dc500ba 0x67c34485350846 0x1ec211868100c2 0x14545f040618006))) (q (q (w 0x14452981131586 0x13fc1ae8b5480df 0x3ec27d813302be 0x2e41f280450162) (w 0x1e1c37284df012a 0x219203dc13f0636 0x1bc016807b0cbe 0x1840018645027e)) (q (w 0x21b4411886b002e 0x31fc20b406f800e 0x2f5403f818f0266 0x3d403dc31b0dca) (w 0x3840088a53005a 0x1a040378535033e 0x18400b80030846 0x1be43a882310d6)))))) (q (q (q (w 0x1d9428c84050231 0xc3c18a40978ffa 0x44c08e809700d6 0x2c84529879300a2) (w 0x177a04bc13f08fe 0x25444b83ff13a6 0x1ff428a84fb07ca 0x137c46088451196)) (q (w 0x13dc016813f05ae 0xd3c0a280970e0a 0x155c32540958c8a 0x137436d40eb8ab2) (w 0x1e1c075876b0e7e 0x224a085c34f0636 0x44e3f687cd0d9e 0x192c326841502b5))) (q (q (w 0x12ec1ea84cf0c5a 0x1f2c452845f05aa 0xb4c0368d770a9a 0x108c38f84df0c8a) (w 0x46618d878701d6 0x4640cd80fb03d1 0xc3c075810b0226 0x1a0436080950612)) (q (w 0x1c1418a86e50f0e 0x25c016831b0846 0x1914003813f028a 0x1bc1a78061002e) (w 0x13fc32640958006 0x17dc2a685fd0e2e 0x25f4196829108ca 0x4bc47f129a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(1,1116994970491027487),(2,1761313),(3,136354945515551),(5,98967590600843),(6,16107921555),(7,14161666199),(9,517972787932028935),(11,1116994969887047711),(13,136903090692231),(14,41875712499088807383011130715090862194),(15,1286289),(16,14698135585),(17,1058472920454586482),(18,129208120197234),(19,1117021915707818015),(20,370271081194294296269087961412092477669382),(21,157785220759583),(22,14362820694),(23,131955825270898),(24,39555389699240286043962857525161479241204752457746),(25,9335047882586253582369),(26,74054824005140013426073642),(27,927843779967442966),(28,32342455257716895141478406),(35,8671010164365583343730),(36,100954161302797611661189199),(37,14698537099),(38,8670960626971927199878),(39,9298275986130812846194),(40,990912328974418034),(41,986406528108871734),(42,139104932995150),(43,995415378846400626),(44,2751725593),(45,1139532212229529633),(46,43432857034778),(47,30239791251481),(48,1117012566837821471),(49,1116978479159509025),(51,61964384938171274156474513),(52,71032915284526946693070962),(53,14429650968),(55,9150422830699835031583),(56,614073270037829908083090120730),(57,282267860447734166629275320337),(58,14362787926),(59,1139537156407230480),(61,2535600812170365878114905330147334),(62,139104395567159),(64,121509457936414),(71,8338914727844826472562),(72,96722773211589328304013344),(73,11437526317885521584153),(74,9150422830698090192923),(75,8458334323337439128577729416880154),(77,118207768846450),(78,1035949424760176840),(79,626468692793686946597150769266),(80,139104932913266),(81,76170370343981555338436634),(82,1080992561147732067),(83,9335137998007966294048),(84,85772108693537),(85,65892287042749350055206967),(86,837756402578964513),(87,901329760961706433389148102732),(92,2312449737668424247267662166745110),(94,8338914727845095194738),(95,9187577553474702426318),(96,12323506033805235019790),(97,1787947744971800582),(98,16173506591),(99,8855419008822787964959),(100,1058466873409658994),(101,13892821145),(102,1823976541990764550),(103,450378656582459409),(104,1841990940500246534),(105,41210956509472330595527811888132341792),(108,1121514519010885746),(109,139104396075122),(110,9298240006267967594703),(111,136355616063504),(114,2121223767992764304133457803596774729419829073878620192774),(115,1040453024656056434),(117,208915598712892),(118,7933045807684426907800),(119,136905372278937),(128,212942008510136900825406062598),(129,16107421729),(130,16107331699),(132,55011880532433434608664607),(134,13892829217),(135,9335174029561080381554),(138,9335133465265240727568),(139,614073271366117078580116840476),(141,819738698756382743),(144,166031557738513),(145,1441220604194979857),(146,71950834196086004564417656595941695506),(147,9187518990734413070488),(150,10603470879),(151,9298276037811080970272),(152,1288047087694594065),(153,1751918947952836614),(154,120410952581143),(155,247605841431597449501464551430),(156,265742616732360733),(158,4243160996958571937803),(164,139102919057561),(165,7708172341678216737237175869120541),(166,1769933346462318598),(170,14942272545964605792262),(172,14942272559708702466054),(175,222846737750257574251306500102),(176,31133529438102815655477258),(177,75264155653179249926963314),(179,131956831862823),(180,517972787999858726),(182,50180385232885341968700090921890496518),(183,391843406298734606),(184,13423083677),(186,139098825359393),(190,1441255792728006688),(192,12214255644),(193,86321863729176),(194,86871620321313),(195,9335174017465445892210),(196,1139539913039601778),(198,1139547611097522345),(199,1823976542863245327),(200,14351814606019314769930),(203,1080990366620385302),(206,1288047087694594070),(207,1288047087694594062),(208,1288047087694561294),(209,17044175241230),(210,16980516897),(212,409845160357314579),(213,9187559539076595622088),(216,247605841542286926641138581510),(217,14351832620417824284678),(219,34456525915544701768908806),(222,58830448975883),(226,8080642258478279213170),(227,9150666038282174070815),(229,130869909538289826031460366),(237,10604445729),(242,10551785325735635435527),(243,94018043199622),(245,124804368777350),(246,14905419600110310195234),(247,30226060310143496416804879),(248,562982392705581081),(249,886458763679773548575596142614),(256,1139547611097129038),(257,11437526317883373985814),(262,1139547609620979900),(264,492749472769627472280687993799906548842530),(265,76171182126821593628196896),(267,492749472769627472280798683270448347889696),(268,1612345298024603689),(269,14942200488369695350790),(273,16175030432),(274,463918595677175822),(276,1085493960878817304),(277,409868250168680467),(279,767579045237236939775961128998),(288,10994736881380184383498),(290,1135020366264647741),(292,8671010155020405497970),(296,100955858443749050693181457),(300,8671010166567827783815),(302,8671010166567828144242),(303,1072086299343593208859802615822),(304,2066251526631850197006),(305,9150566931048664883227),(308,1139547611097047154),(309,139104932995303),(310,4685796232327918672635962653196402),(326,8486213926214093299735),(329,9187564043223227007144),(332,1121520566727778418),(336,11289668611578937106450),(338,1139543212379791474),(339,15975330746489054158865),(340,96723216208173269390852128),(341,102816485367922),(342,1080992557389185038),(343,8486488680436583743642),(344,143617366974359995321851920390),(345,102816350888050),(346,837769598330101906),(347,118211594100883),(354,30238918754318),(355,2515303549404408924402198767779874),(357,981896882577531018),(358,139104932823154),(359,76473745654669071705620632),(360,1441218405239021600),(361,17594266599438),(362,47834259308566),(369,916141522391061676920597569591),(372,55011437905148507632959519),(373,18136064266755552825303066),(374,103367400792108542871592982),(375,1121531011081502901),(376,265735470309449754),(378,1058466323184050376),(387,792374110107909430037184716818),(389,3758358545),(392,132506923581645),(393,9187293788211378331798),(394,4026990624),(397,413),(408,9150404802557564420126),(409,1837526379173314600),(411,132505849290905),(412,9335070435223637811314),(417,3189129079498501617188107814150684140422447110),(424,11585118260682304167978),(431,2515266397298923014271456770277404),(434,8855473083354129309718),(435,139104396083314),(437,53174251895117464725960071300659437600),(438,9335137978771009937522),(440,702640708854734876),(441,226503422312480),(442,517972787932479526),(443,7342159966391041777686),(453,50033080918045),(454,1139547055636545569),(455,175925887434784),(456,132506587947122),(459,8670956121173276180594),(460,71946777681972486200700469567958466566),(461,4575283464424284102690),(466,76171477279255116050219122),(471,9297996769551387459614),(472,7870342540319347642695828864548898),(474,1139539913509404845),(476,12027664488512367419398),(477,131956093304966),(480,1625818158386462726),(482,96723363845208145057464352),(483,265738768441663502),(486,1058472920454709362),(487,819734300642770975),(493,34457595853725325345423391),(497,131951999713313),(501,563012631691485213),(505,12415631392),(507,1085454381278830623),(509,416),(510,1062978718434410635),(512,4464630028179209642009),(518,11437526309087280939033),(519,792357796619918102712984354848),(525,995415378242396298),(526,129207784546474),(527,37782326473739374294351901),(528,9335174026812032729202),(529,428),(530,30790016974870),(531,86445796998760756637524026),(534,1035927979517337616),(535,1396182408629731369),(536,819698566112215071),(537,183623744045070),(539,1504245711217672206),(540,1751943688038268943),(542,777520040665260331767880409137),(543,16174973135),(546,9187564045424867795058),(553,16174973073),(554,96723363376734269283237904),(560,6774572423133787505700802631188494),(561,11437499269896189689875),(562,1017933926738837618),(563,113811936198672),(567,12470404365078758055954),(568,247724370401951767),(570,118211795902578),(571,132501755625505),(572,120410819158130),(574,9150666050928169631776),(575,120410953375858),(577,1017931725836279922),(578,120410684416114),(579,131953878876316),(580,963886882650996851),(581,1414163272303001611),(582,1040445325590577175),(587,76473745650164371492618354),(588,120410617782426),(593,1139547611097440370),(597,8634062631926278717554),(598,517963990832963606),(600,1360145915297710094),(602,927827290380050463),(603,63779392602162),(604,4026925088),(605,1540279456911474710),(606,12618117929805699014681),(607,1540278906820018198),(608,15503909071),(610,122414291183437625738649622),(612,968361891083722866),(614,968389382498762887),(616,14362001441),(618,175925618802705),(619,544983388365463574),(621,247603725516224686323537100806),(626,1116992773615460380),(627,1558296054712647754),(628,16174547101),(629,1558296054712582170),(631,113652235457531251960594505),(632,121510397894811),(635,68723436552224),(641,111829918476949987696984103),(642,1080963976328306711),(646,1139543212646965297),(653,9335169526510470668403),(654,121510733349021),(656,96723400707168341942788128),(657,12215099446),(659,9298276019114752237646),(662,5132063720829071798431397528649843),(663,819752444262350879),(665,4612167953620597465117),(666,17594266632214),(667,1085487363003785247),(668,10588822941716185341966),(669,83566574952471),(674,194620672491619),(675,194621209395299),(676,1441220604195176496),(677,129208120270962),(678,15705358563),(679,15436898419),(680,15705333875),(688,9335137998015013806219),(692,20267163662),(693,1445673074652561430),(695,950359037580492934),(699,31608697296444705490859237808514012121835503763462),(701,767614100285683726121861111835),(702,1621353597059530792),(703,1621361843598065704),(709,1121523862779265176),(710,30225359365397191783038982),(711,1085494518957547689),(712,139102113751193),(713,1139543208487010334),(714,8523287566047618203704),(716,940939013525403961419945697309),(717,139104395829436),(721,9150422813659485626426),(723,571996610354788217590283305126),(724,76171477040524195503800350),(727,8671014676762847412338),(734,1472695771055865862),(740,1058458625931436205),(741,76171477031510404481728626),(742,5302173727),(743,74955577788643124103561222),(744,1053963273782313099),(745,9298244509318241452204),(747,1080966175619743776),(749,136901345615986),(750,26296202859673312393682958),(752,34458297014635613919461382),(758,126458267320526),(762,225322014140726817328243908630),(763,134154512908402),(764,76473708761182570668073075),(765,132503633870864),(771,23878351220444054044270614),(774,139104933027954),(775,136905641074802),(776,9187537018878160076914),(778,9150548930945954291766),(779,14698094737),(784,16106397727),(786,1135041810433212531),(789,56628540211214),(793,1693419988130267192),(794,1693419988130136120),(795,1693419987324829752),(796,16979796113),(805,1711436585663037500),(806,1711436585662906428),(808,1085447230024065055),(809,6490997545790706143291930548224032),(814,1771058585456223633422),(815,62568773804244330600464415),(817,1139543212715114672),(818,424),(819,309519467896823148815029977120),(821,1085480765128712223),(822,132496385908767),(823,2028377149487147582856308617043978),(824,14315123789751604543522),(825,2312442300355490579888528234397714),(828,15089887040847405711394),(829,1117021357562339383),(830,3449143),(831,8486340029207381065789),(832,3514655),(833,3547451),(834,9298275992726473170974),(835,3318025),(838,3481873),(839,2312442300355490579888528234397719),(840,1139543212648317130),(843,131955220938767),(844,3383583),(848,9335174029561348718773),(849,3547423),(850,136905573703833),(851,14794739135668052885538),(852,3187043),(855,3186987),(857,311),(859,14905446625006609326090),(860,16979845277),(861,563008781253271600),(862,9187577554025263587538),(863,56628540162062),(864,3547439),(865,3186995),(868,8634058098081557733406),(870,2312442301262406305528384630046738),(871,16174522521),(872,4126125166683064173639764228620411048397471778),(873,3547447),(875,32989308665882),(876,9335137993614417010803),(878,136905372786869),(880,76170812840636257952587798),(883,66524144861216),(885,8670956116774760177821),(886,2066251526631850164238),(887,3547457),(890,3318099),(898,432),(899,183632065585166),(901,3514703),(903,3187027),(905,8486488680436583743688),(911,3514711),(912,481941791085092943),(914,1139543212648104124),(917,3514715),(918,50031738830877),(919,1035926881885814886),(920,1058466323049701515),(921,1058466322848489614),(922,131951194357894),(925,1441218404903288849),(927,3449191),(932,529893348768790964247219265566),(935,1549697656571709014030),(936,3416427),(937,963870386419859479),(938,3481963),(942,900806797161537566),(943,68722698223645),(946,1116972981198831736),(948,13651153631026661179442),(949,420),(954,1085454381883727902),(956,10551929453568162258970),(960,136355549880488),(961,139104932905167),(964,563016481593065532),(965,8892042298041303310366),(966,10604478497),(967,842271545871089778),(969,986406529451376754),(970,563016481593032760),(972,4243215057748501389391),(973,1116994974383554617),(997,1017933926604423282),(1005,321),(1010,11585118278274758623261),(1015,3758489632),(1016,544983387359035417),(1021,32989308600346),(1025,98968060395688),(1040,819735405792378934),(1043,1441184320109936669),(1046,1116978477548183583),(1047,1080983769818849307),(1049,1139528917520367730),(1056,66527433523256),(1057,66528238829624),(1070,3758301201),(1075,9150548933144977547322),(1081,247724369865023502),(1101,8043744286519219970071),(1102,1666451723256750181),(1104,8634040080387332194393),(1107,1139547610761887858),(1111,11807033199947459985440),(1119,1139542662825287794),(1124,1139543212648112304),(1128,1504245711217672223),(1131,120410953326706),(1134,157232243326993),(1135,76171477279255118197964914),(1137,120410953269362),(1138,58830449360938),(1143,1058470171944542394),(1144,270233571908861969),(1145,10551893412126692392977),(1146,2941215),(1147,16979845265),(1148,1058473471284658290),(1151,58827899101234),(1152,1139534964968824946),(1153,68723436568618),(1155,124259646742642),(1156,136349642858551),(1159,3481959),(1160,86446239585456102966550542),(1164,1360143716006101034),(1166,124259109585010),(1168,32989040082969),(1169,30788406132753),(1173,282280554095039643588122443794),(1174,1396182408629731366),(1175,3221569574),(1178,1771076599854733148174),(1179,43432857034774),(1182,13208332681419566997559),(1184,16980517024),(1189,1040451375120064627),(1192,9298212975317508284491),(1194,562999985160060959),(1195,16980238496),(1196,14832853199),(1197,16980353224),(1199,3481903),(1201,131951059501088),(1202,1736911),(1203,139103926083698),(1205,702640715096104976),(1206,517946946456313882),(1207,9298239943588354654264),(1211,1121528264047370354),(1213,139103053766856),(1216,139104932528242),(1218,1139547610090455154),(1219,1121525515402666098),(1222,3416411),(1223,1121528813869736050),(1224,116560446996534),(1225,136904768413849),(1226,139104932995256),(1230,139104932921458),(1232,138555176853619),(1233,9187577556224219463794),(1235,138550948626493),(1237,8633787858466026315806),(1239,986399381619105906),(1240,981902930159935603),(1241,1288072926284996630),(1242,4026990640),(1243,409845160357371918),(1244,3449203),(1246,101716705247376),(1248,1035947773277192231),(1249,616564261504849560192244039702),(1251,16980582641),(1254,9335038907277064642675),(1258,3416435),(1259,1139531116678127770),(1261,1612345298024710199),(1262,129207784136843),(1263,1441184319908610073),(1264,1139547610090717298),(1266,1139543212648317098),(1267,1085496717980688557),(1271,1441220604195176480),(1277,1017933926738862194),(1278,139104060121269),(1279,66195662330929307807113371),(1281,2028471242300489109506482273075206),(1282,1747464832456163372),(1283,517973337956999210),(1285,14698537120),(1286,1058466323049865370),(1288,16107307057),(1289,37480722140563735033741346),(1291,9150233609146070204432),(1293,9298280541963484291187),(1294,14832853192),(1301,1049465171444646094),(1302,13872496542762007986201),(1303,175925887369248),(1305,1135044010866090099),(1306,9335169523209788039283),(1309,233649442471950),(1312,1974484),(1313,1121528812528042168),(1315,1679520),(1317,1139535512979595432),(1318,8855486620552029077654),(1319,1035911480870232088),(1320,10551803340134145040398),(1321,120410952876146),(1323,71032952232058840738758770),(1324,139104597270716),(1325,16712106153),(1327,819734300642762767),(1328,120410952753266),(1329,819742001720664094),(1332,1139547611097522389),(1333,2028466290842674116885172300431366),(1334,15503794342),(1337,9187564045425672847533),(1338,1441220603993653277),(1344,1139539913509396685),(1345,1139539913509298381),(1346,1099002568590942322),(1348,132505849749715),(1355,1139547610761625714),(1357,138554639351824),(1358,1139534962686836850),(1360,14430126215),(1361,9335169523759611019379),(1362,1121511768487010418),(1364,1035946125889749192),(1365,8043600154838469697559),(1369,136904701657257),(1376,136905574195431),(1379,1139543212648005808),(1382,1139534963089514610),(1383,891425031574011810672575840326),(1385,9335174026812368273522),(1389,1058466323251216591),(1391,139104932823221),(1396,86446239720617418101612558),(1398,355814609279770649),(1399,15089999657227509891106),(1400,4243233078744013463607),(1401,626472622171535567917967384691),(1402,104576695564619044209549341),(1403,9335137963375833579550),(1404,9150638968851158327395),(1405,1116992773749678110),(1407,136355549462585),(1408,127000640020519),(1410,9335137998015014060238),(1411,11806479223651947700256),(1413,131955220013071),(1417,131955221053455),(1422,9298240006267967471818),(1425,1666466567536140370),(1430,1139547610560651485),(1431,16979828881),(1432,76473745650166570851860680),(1435,9335174027361318961352),(1436,66498484090639526938230929),(1438,1058470170803470504),(1440,517946396431958042),(1443,76171514195260714602004595),(1444,1080990368231252039),(1446,8670956121169920614514),(1448,123323642009937538569273382),(1449,59485386955573298366970991795922845730),(1451,8043744285425212391538),(1453,1085494518957662409),(1455,1121523315976626377),(1456,11807033199946923212832),(1458,1116979579207491614),(1459,127008022667399),(1461,136905372786802),(1462,11807051246232075173920),(1465,60150102410084754279964678472482504744),(1466,8080637785666051260531),(1467,916177787583101432530488442964),(1468,1085496717980950733),(1470,13318999609771288756258),(1473,58827899101210),(1474,1058466873409265803),(1475,1058466873409495179),(1477,127008761258150),(1478,12214255649),(1479,127008022642823),(1480,1139547607003398258),(1482,1950190589710688270),(1484,139104932405362),(1486,9150296712869919252510),(1487,463914196288331787),(1488,1666466566462398514),(1489,120960977158219),(1492,1135044011469906035),(1493,136904768422005),(1495,960732748074450556284108587042),(1497,1044962122311057576),(1498,127008023060630),(1499,16712106041),(1501,12618090908207934595091),(1503,1121528814004502732),(1505,1121523315976560841),(1509,118211795402866),(1510,11437373171306787553299),(1511,1139539913106604205),(1512,9335110971468507898056),(1514,1441220608355901472),(1516,136905372786914),(1517,8634112156672665083962),(1518,8634112154473641828406),(1519,11142315362309506523184),(1520,1135009371148189728),(1521,1837534625711849512),(1523,13208990287230585585702),(1524,4125806661722910743014263376384913609589063714),(1527,136904701305001),(1528,85214298890254),(1529,97318256050320),(1531,896339319089276680710371368990),(1532,139104597278893),(1533,990463861641951598581708652594),(1535,126458670047334),(1536,120410080870554),(1539,13097638680886774136866),(1540,282282369181081190045405478946),(1543,1139547061072363626),(1544,1058470170803519626),(1545,136903493353653),(1546,1139547611030405333),(1548,851282596570955932),(1550,14698143901),(1552,1135033560404377661),(1553,13651153627726985224245),(1555,136904767307808),(1556,13208413748962376736809),(1557,10551929453568162258958),(1559,1062978719843827884),(1562,8523328107242841112599),(1563,131951999713295),(1564,777501306705948881646967545906),(1567,1116979579208007713),(1569,391843406298734618),(1572,59485386955573298366970994544970350626),(1574,1135039051452530730),(1577,136904701190297),(1579,29922832695026112912244742),(1584,139104932528309),(1585,16174530575),(1588,118211392749703),(1589,136351656902713),(1594,8043600130098720235574),(1596,1747451634491203618),(1599,1819509228529131554),(1600,819754099772031030),(1601,139102986346675),(1605,11585118287072999202845),(1606,10551947455322220896270),(1608,1058472916629209118),(1610,927841589400092687),(1613,13355929156955920539687),(1616,76171514199766513923932342),(1623,1040455772025569414),(1624,127008023109782),(1627,118207903088787),(1629,16711753912),(1630,1135039063399309484),(1631,1040455773166624934),(1634,1040449725651321031),(1636,1058470171944542378),(1638,98967590625448),(1641,129204025663563),(1644,11437499272096421175334),(1648,10551947481162623221791),(1651,711652309847171095),(1668,86871082917903),(1669,113260302041103),(1670,1504258906229694478),(1672,129207314784410),(1673,7600896314770914394139),(1679,810742502202261534),(1685,995415378779332754),(1686,1139539913509134509),(1687,37783396502000237560561704),(1689,1135026967093182620),(1694,1135026966354985116),(1695,7933045807683017572498),(1696,1736849),(1697,1139539913106628796),(1699,1974473),(1701,1121528814205984944),(1703,9335174030106943537182),(1707,139104932765865),(1709,1139544862318485692),(1710,10551929466762301792281),(1712,13892837533),(1716,15772262570),(1717,139104932503705),(1723,1058466322848104590),(1724,13208337187767973437495),(1725,549957784193497929607120731413282958934050),(1727,9298240006262598221958),(1729,1116991675178483832),(1736,124806650757288),(1737,98967590600871),(1739,9150404784419448447030),(1746,8486430102296889712670),(1747,1040418382992457758),(1748,11437499272096421175318),(1751,927840490828922958),(1755,9187564043226314096808),(1761,1396172513025081366),(1763,963870386016215063),(1768,3948013091777675517969),(1769,1117019163639873575),(1771,11437373169657520111647),(1773,1116992772810154000),(1777,950361788171845811),(1778,2914801757321091604502),(1779,16979828889),(1788,1711436585126035516),(1790,91284894117785883143143462),(1795,1085496717511073962),(1796,10738704529),(1800,139102113734801),(1802,9335137998015349260457),(1805,2312442299146564760276648040136722),(1806,9335137998015349203089),(1807,14765236377),(1811,108816532174561988472799270),(1813,1080983767805583387),(1815,8043708243427744768027),(1818,136905372786872),(1827,1117005969499996217),(1829,1139514620849135674),(1830,131953476337832),(1831,111829881506892948957519927),(1832,13208386729564038815799),(1836,927843788423381007),(1841,5801279234161443803774831741747232),(1845,9335137998015013798060),(1850,1135035761441079339),(1852,1058470170803527819),(1855,10537345169),(1861,8043618171438351753274),(1862,10551947454772330766350),(1863,8486484144393913065499),(1870,1139531116342124698),(1873,9335137998015013822650),(1899,11437526324480443850790),(1909,131951597060129),(1925,14765252761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25c34d81350339 0x3ac4954097869e 0x1e1c07a82bd049a 0x14d436b87fb043a) (w 0xb427b831b062a 0x1bc1a78095012e 0xc00b800705ae 0xddc471406f80c2)) (q (w 0x3841f2839710ca 0x2f452987930a9a 0x1bc00b8061000e 0x80c3664095827e) (w 0x109433e835b016e 0xb407e876b062a 0x21ac00b8003012a 0x1c43688751046))) (q (q (w 0x256037879b1096 0x18400b81350a6a 0x25c621802c812f 0x256037884b012a) (w 0x294c08881070ec9 0x2c1c2a684e5169a 0xc5402980bd0272 0x25e18d86e5069e)) (q (w 0x2e444b844915fd 0x2114465885f01fa 0x31ac04b802d09be 0x1bc04a834f062a) (w 0x5c03080070006 0x2e458385228173 0xc6c3728145022e 0xc546358097005a)))) (q (q (q (w 0x1840378095069e 0x1e00380170006 0x14d418480b31c35 0x1c417586d70ff6) (w 0x8743c380eb000e 0xd3c27b831b062a 0x5c001806f012a 0x13ac6698df88007)) (q (w 0xc0628620800f 0x5e53484528007 0x18636085690395 0x21c442d834f12d9) (w 0x792037c82f11b6 0x53c0b04071810e 0x16fc453408782a6 0x2b0431284c6812b))) (q (q (w 0x27bc17c8e34812f 0xabc5d483aa8173 0x2b1a062c54f16f2 0x3a8c4f28e6b04b6) (w 0x12c414b808681f7 0x3141a7889111fe 0xa0409f80551132 0x1a0443283c7033e)) (q (w 0x223c38286c10846 0x4da043c003111a 0x9c448187fb052e 0x15444c834f09ee) (w 0x21944468087010a 0x2fa043c0031052 0x25a05fc47f0c1a 0x233204bc6dd01c2))))) (q (q (q (q (w 0x117c4e140c59206 0x15c426180e103fa 0x41e2c383bf176a 0x18fc52d8e4b1831) (w 0x2cdc30c820d0b8e 0x3062085ca810756 0x129c2e3863f0316 0x186410689d708e6)) (q (w 0x4464bd83ab166e 0xec2089ca8116be 0x1740d988bd02ce 0x1c14360876b0cfa) (w 0x45e211868100e2 0x58a08cc069013d 0x2e8a08ec47f11ae 0xeb41df88d112f6))) (q (q (w 0x132c2398cc48257 0x83c6c94135898e 0x4e6307863e826f 0x16ba0a2c1fd0b29) (w 0x22d20a7c5830b1e 0x54e2f288b70bfe 0x236c2348507083d 0x1f220abc8b10ff2)) (q (w 0x152c0a7415b8802 0x1a45bc83aa829f 0x125423741638a96 0x17820b2c5e90bca) (w 0x16f41dc417b83c6 0x62e07e80f901e6 0x21414f82950071 0x1dac33e82d305ce)))) (q (q (q (w 0xb9415e81b68367 0xf4103808505ce 0x93406686b6807b 0x66c35f862b0086) (w 0x6820dbc0f301f2 0x1a8c369819d007a 0x72e1828636807b 0x21b443482ed10c9)) (q (w 0x1f24206887483cb 0x53434541e9840e 0x8cc003408d811a 0x21b433f8e8f065e) (w 0x10145ba4007915a 0x54a004c00902e6 0xada0a6c29d1c9e 0x7cc16a41538902))) (q (q (w 0x2e7c5e6817b01fe 0x165c10383b3127a 0x1dac39f87050da6 0x7ee2a285e882e7) (w 0x80e4c28de313c1 0x72e3e481cb10e9 0x1ef43cf85990f5d 0x336428186328417)) (q (w 0x792106c29d0bfe 0x224a10ec7c901e2 0x126211870b0092 0xecc07b80ff0aed) (w 0x21a443281e50f32 0x108c395871f0e16 0x88c69e8080845b 0x21d2040c4e90a7e)))))) (q (q (q (q (q (w 0x56e016886702b6 0x1fd2118c00509a1 0x36442d3423987d6 0x1504727854a84ab) (w 0x96e260807484af 0x72c25e8b010819 0x72e43a87c90b46 0x17da0a2c3ad0289)) (q (w 0xa442fe84bb08be 0x22843f88a2d01e2 0x1c7c18d877b00ea 0x24f2133c7d70846) (w 0x1b4c39f8bcd02f6 0x3320bdc7050ed6 0x151c4ed428781fe 0x6b403686be8513))) (q (q (w 0x26d20d6c13f0652 0x2cc339835b0502 0x15e4304892d05ca 0x21043ca88430da6) (w 0x21ac43682070e0a 0x1632145c3011046 0x38407f8297835a 0x1b4c103892d05ca)) (q (w 0xc044da82830e0a 0xa5a157c34f0547 0xb8407080ff0506 0x1c1436982e5136a) (w 0x16a40538816852f 0xade16b8003100e 0x1e3422d86cf0309 0xc15b88170573)))) (q (q (q (w 0x1ae418085d6856f 0xadc18d86e50a42 0x17ec4f78a9a8583 0x1b941e283010616) (w 0xb0616082d70636 0xb560e081bf00ed 0x6bc4ab88f70091 0x12615b82c10462)) (q (w 0x12416a86b90fe9 0xd9a024c2c1056e 0x16fc16ac0fb0a9e 0x208c11640498092) (w 0x22642bb88b6845b 0x78c2af80f701fe 0x5346d48cd9041a 0x1b4c18d877b045a))) (q (q (w 0x108c395870b0e0a 0x2102106c76b1372 0x83466c814d0aba 0x1b4c4dc889d045a) (w 0x23320a6c7050ed6 0x36a410384af0ed2 0x25bc4388cd9053a 0x1dac4dc87050da6)) (q (w 0x26d41918276841b 0xb843608a1110e2 0x8b638286d3040e 0xbc411d817b1125) (w 0x8b42258871035a 0xb8417280e101fe 0x1b4c0d782b7040e 0x165c180820d0e0a))))) (q (q (q (q (w 0x231c16082310092 0xcdc224814c841b 0x1415b8cd90f92 0x81c180820d0092) (w 0x8c438286d30126 0x1124106414d8582 0x1f4c4d382a2845b 0x24c19b8c1d03d2)) (q (w 0x139a175c7050da6 0x134c2578a6b1d16 0x219443486cf099e 0x21ac43b87c90516) (w 0x2234151428b81fe 0xbc411d832302f6 0x8b4175828b035a 0x2cc07080ff029a))) (q (q (w 0x24c17082e503c2 0x1c1421186d30e56 0x6bc15b8597040e 0x83402482c10462) (w 0x116c3d9414d8602 0x26d40d6c28502f7 0x53443688cd069e 0x12610680490602)) (q (w 0x303c16a414d91b2 0x116c5b0420d8b2e 0x112c031422d869e 0x242409286cf112e) (w 0x6bc1188297179a 0x834470834f045a 0x1c1437286d30d06 0x21d416b8dd30636)))) (q (q (q (w 0x230442280031036 0x1260a680491196 0x190431f8ba11455 0xb3405f805680c7) (w 0x77c07f816c817f 0x81c48c82e7179a 0xb5c1bf41258646 0x26c460a83aa829b)) (q (w 0x15642a985e4841b 0x2f3407f81328547 0xbe40318074856f 0x4ec1f0895a8583) (w 0x3843ec8f0b039a 0x336417382f905fe 0x534438829d02ce 0x4ee38286d305ae))) (q (q (w 0x4ec08783df1339 0x15d45d5410f8092 0xeb422f8565096e 0xb9c07084cb098e) (w 0x1dac39f87050da6 0x1be03788168277 0x153c08782d711de 0xbae09d807485ab)) (q (w 0x8c407080f70061 0x7ea176c6830da6 0x19c4099873908da 0x26845a341fb8cf2) (w 0x248403542f18a7e 0xbc40e481cd134e 0x6ec70487a885e3 0x2b60d78807015a))))))) (q (q (q (q (q (q (w 0x20f440b81171125 0x45e43882d705aa 0x2f3407f848b0265 0xd3c4f78baf05ce) (w 0x236c41e816700ea 0xc6c37282d705e2 0x1c1434186d30d82 0x26e4438829d0546)) (q (w 0x12408781170ed6 0x27020ddc103022f 0x1f540ac8f0b17fe 0xbec103820503da) (w 0x109417382ff05fa 0x77c11a813f05da 0x236c1a7890312da 0x6ec438829d0546))) (q (q (w 0x1dac36989b9022e 0x45e08782d70e0a 0x258c49086170fb1 0x43c0accc1d134e) (w 0x39fc3fc41bb829a 0x1edc3ec83eb05ab 0x236c09181f11162 0x21c418d86e50376)) (q (w 0x22620ddc117021e 0xa22178c8cd02e6 0x2ebc04686a9002a 0x246431581df0476) (w 0x81c5e682970712 0x1b4c3608231035e 0x6643b5873f0e0a 0x56118859702e6)))) (q (q (q (w 0x2363f481c108cd 0x259405481ab1e15 0x35845058d3d0896 0x6ec0d7810f021a) (w 0x7043f640a98092 0x561188173002a 0x307400a8bff0a7d 0x32ec0b841ab835e)) (q (w 0x3824508854905f2 0xbc418d86e5035e 0x6ec11880a910e2 0x5c6024810f022e) (w 0x5c400a82391159 0xbc41a780eb0356 0x1e1c054810310e2 0x8c408b810f0636))) (q (q (w 0x8ec09e40a98376 0x1d45e680ff0266 0xb9c5d782f90276 0x233445b820719b2) (w 0x1b4c36082d71092 0x26e414e82a30e0a 0xbf4092410f8ed6 0x12e43f789190586)) (q (w 0x45e38286d30d82 0x49609c8bbf0c81 0xeaa09ec4490151 0xb9a0b8cba90e26) (w 0x2eba0d5cbaf056e 0x89466c8bcd0872 0x226442488cd040e 0x2f3414382e68377))))) (q (q (q (q (w 0x77c11d826f18fe 0x27bc48184f705f6 0x1b9414e82a30376 0x1c1436986c10636) (w 0x114a0ddc76b1372 0x219211cc7ab0272 0x42a11dc86d127a 0x269a085cb051a8e)) (q (w 0x9441c788070392 0x116c52187a905f2 0x274554853f089e 0x21942a7810b1752) (w 0x185c49087c8813b 0x23cc1a187a906ba 0x1a8c07e80711776 0x208c211871f0e0a))) (q (q (w 0x269c490407189be 0x201c0e681c90f92 0x1c643b822300e2 0x3a2c07286030c99) (w 0x3dc36783d9134e 0x11a43cc80f101fe 0x1c443481e5043a 0x21dc03a8d790766)) (q (w 0x21ac4368865013a 0x3ec31482d71046 0x1e1c372854f0152 0x1c2c38286a30636) (w 0x1cfc211872b0e3e 0x1c6024813d0ed6 0xbe422d830b08a9 0x26e418d86e500c6)))) (q (q (q (w 0x2460840638ed6 0x1d40dd83e5029a 0x3ec16b829d00c6 0x4f4038854f0152) (w 0x9bc0d540098092 0x240c4f7848b03be 0x24087834f09ee 0xa74151806300ea)) (q (w 0x1b4c34189b900e2 0x1c143b586e50d82 0xb5c2a780fb0636 0x2609e80a90092) (w 0x2902031c4a30129 0x8ec2a089a30c1e 0x1dac39f839100ea 0xb5c02480a9027a))) (q (q (w 0x5cc0d640718012 0x13dc4f782f90472 0xe4403a82f10246 0x18c038831b0dca) (w 0x2a402482d70012 0x123c0724009827a 0x3fc07b83d91a66 0x35e43cc846901e2)) (q (w 0x21a40f284e90766 0x18a4411886d10ca 0x108c395871f0e16 0x370a038c76b0e7e) (w 0x1b4c0558e8f05da 0x1dac4dc889d0e0a 0x25b409f829d000a 0xd3c48181df09d2)))))) (q (q (q (q (q (w 0x2274038829d021e 0x153c582876b1372 0x88c1188005027a 0x1240548009035e) (w 0x19342fe89a280e3 0x8c411d88770a82 0x14fc27f8063134e 0x1dac39f831b0f0e)) (q (w 0x240d782d709d2 0x12409e80710152 0x1c0758014812b 0x1a0c395809505e2) (w 0xc6c38284230f0e 0x14fc4d3878d09fe 0x88c038806309d2 0x4f400481af0462))) (q (q (w 0x132003c0490152 0xcc785400992b2 0x116c0c240158c72 0x126367878a8067) (w 0x1ae41e240638066 0xc0418d85d70dca 0x1c013881705ae 0x1ae400a407191b2)) (q (w 0xe1413a825e802b 0xc409f86d71682 0x3dc66c82a303ba 0x1b4c34189b901c2) (w 0x8c4382876b084a 0x10f42a44031853a 0xd3c37786d30d06 0xc040188870812b)))) (q (q (q (w 0x1c40038027102e 0x33423685e8813b 0xb9c35482050a8a 0x8d417681ed0ce2) (w 0x1b5c195848b027e 0xbec36986831372 0x1c143b5838305fa 0x2114460829d0062)) (q (w 0x1c4118809d10ea 0x9c2ad8597102e 0xc2c2fd4071800e 0x1c404ec2d70f36) (w 0x2ae39d8a9a8153 0x2d82072c521160e 0xdac3fe834d11ee 0x39440d822d11c2))) (q (q (w 0xb5c054831b0dca 0x2a60388007004e 0x39607f820505cd 0x5fc1c6842f1af5) (w 0x30c066869502ba 0x122c0ef823501ca 0x356c1a386d70656 0x95c2f2846d0bfa)) (q (w 0x1a0c4dc82a30bd2 0x165c382876b0da6 0x150414e82310ab6 0x8d40fd40f181f6) (w 0x1fa40a588768217 0x543c3872b10d2 0xc6c21183370d9e 0x8c4002807102b6))))) (q (q (q (q (w 0x1c013880710ea 0x9c07840158152 0x540548071000e 0xc404a881c81e3) (w 0x1b3c13140318e0a 0x2bec18085cf066e 0x39407880311212 0x9c16b87050da6)) (q (w 0x2a41188071000e 0x9b200ac015053a 0x152c01183cd008e 0x9412e8118808f) (w 0x1c0138c91008e 0xe92038c01505ae 0x12145d981f7056a 0x1a40b188df0b06))) (q (q (w 0x1e0447c40a98a96 0xeac5c583c3041e 0x2e14608804f07f2 0x2a446f8485003a) (w 0x1c4023802500d2 0x1c2a580271922 0x44200ac01505ae 0x760038015020e)) (q (w 0x18645fc849b0d79 0xeaa013c94b0756 0x150400e40479aae 0x7600380150226) (w 0x11a038c9fd18c1 0x26e417140479296 0xffc12a40a98ed6 0x2acc56f8d93167a)))) (q (q (q (w 0x3c62898113076a 0x364c59e82cb0ae5 0x2cb431d400b8016 0x2acc005861b15be) (w 0x2c2e28c2e8017 0x2cb45d9400b81e2 0x2e00581f5076a 0x89c30c8a6d0755)) (q (w 0x3c62c4864114b6 0x34446a189ff0299 0xb5c0058d9101e2 0x54003851315be) (w 0x7f4359822e81e3 0x1d4536814905f2 0x742c3858b0c82 0x2f3c30c83f90756))) (q (q (w 0x144c07881f517f2 0x7616b8007002a 0x2b7c4ad8d6b024d 0x17f405440f19b22) (w 0x11c52d8075020f 0x7416b800b0a82 0x1902023c007002a 0x350c1a3858907e6)) (q (w 0x2c07880470a4a 0x43e16b8007002a 0x742a080a900e9 0x14942e286550bfa) (w 0x5400580f1008e 0x43a023c2d7000e 0x2fe2023c047000a 0x9c03a8541020e)))))))) (q (q (q (q (q (q (q (w 0x54005801d008e 0x18ea054c2d7000e 0x2a44ad8587020e 0x2c2a0802700ea) (w 0x7416b8007002a 0x10645e7400b808e 0x2e023800b0a4a 0x7600582d700dd)) (q (w 0xcac24581df0215 0xc41c182fb05fa 0x1a0c4dc80e50546 0x8c4382876b0da6) (w 0xc641494027853a 0x2e2023ce3518a6 0xdfa037c31b0dca 0x256427d853f034e))) (q (q (w 0xb5c00e80a987fe 0x746b08156803b 0x1d40058871053a 0xb5c00380a90982) (w 0x2b46b0808c803b 0x76224801c811b 0x2a60a6800b02b1 0x1f944b182d50fb1)) (q (w 0x1a0c46d834f03e2 0x21c414e87051162 0x10c2054c00b0152 0x219440387a9050a) (w 0x1bc18587bc815b 0xbe400e82d7015a 0x2a400a8e3508b6 0x2f8200ec0070016)))) (q (q (q (w 0x14fc17c801d0392 0x2a42c08a331c6a 0x7600a800b000e 0x9c43840a98206) (w 0x156c2cb80a90332 0x9e00e800b000e 0x9c2c08a330a7d 0x54005801d035e)) (q (w 0x161c4c3400b800e 0x2acc30883f90756 0x542a5802500d2 0x1e00582d7000e) (w 0x30e2005c0a5118d 0x1a0c18d86e505a2 0x5614e80070e0a 0xe4353829f17f5))) (q (q (w 0x2f7c1c08cd8803b 0x9e14e88ff040e 0x1a614e823d018a 0x2964e6897b1661) (w 0xd6289803514b1 0x2cbc45886970181 0xd343fc80351ac2 0x233c11e88ff068e)) (q (w 0x53400384230e16 0x313201ac871053a 0xa7401a88cf047a 0x122201ac00710e2) (w 0x3a740c9849f01aa 0xb2435040a98a3e 0x1c16b89850406 0x2842a640ad806a))))) (q (q (q (q (w 0x51425e40ad815a 0x28440908a168173 0x1b042c886391126 0x350450840c18e0a) (w 0x233c11e80c1115e 0xb5c45f831b0dca 0x5340038871006a 0x2b2060c2d7025e)) (q (w 0x2b600380c1006a 0xbe4062c1391a81 0xd3c4f7896301ab 0x1b9401a887111b6) (w 0x2b605680c10636 0x3063da81c10fed 0x3c63de81c30fbd 0x3bac15685910d2d))) (q (q (w 0x22fc6a081031422 0x2b44388035000e 0x1f6430b88b0806b 0x38243fc81bf1916) (w 0x236c46786bb1422 0x6bc01a87050d06 0xd60038871015a 0xdb2056c4390961)) (q (w 0xc543dd834708b2 0xb6405641078616 0x12e447f8c790536 0x2b617d87050d82) (w 0x42e0a688f70f51 0x209c35c88f70f3d 0xc04185814d0216 0x1ff2085c31b0dca)))) (q (q (q (w 0x53400a834d0d72 0x242200ac10b10ea 0x2422083c1070d9e 0xd344138b610c72) (w 0x1b9400a81070ffa 0xb5c08588750636 0x5601a81a5006a 0x15fa083c29506bd)) (q (w 0xa0c083410b96fa 0xc543f782e104a6 0x2462083c7050da6 0x3122087c2370502) (w 0xc543f7810706aa 0x18a43228bdb0da2 0x1cfc103886b1046 0x1b04087876b1372))) (q (q (w 0x21bc43680150e0a 0x6346db4111800e 0x4cc1c0848a8227 0x1d407f8bcd022e) (w 0xb9c41d8baf0276 0x1b0416b8207004e 0xa8c38286830da6 0xbe43b589b9053a)) (q (w 0x1354103817a804f 0xc6c372803519b2 0x3fe08887050da6 0x3fc17c89950069) (w 0x320c10140ff802a 0x153407f84a3130a 0x5401a800705ae 0x160402382ce81ff)))))) (q (q (q (q (q (w 0xd403e82d701fe 0x250401a4015802a 0x312200ac015035e 0x1b941c787ef06ae) (w 0x3fe3b5873f0636 0xbec088c2fd16a5 0x21dc103810f01fe 0x21ac4378bdb10da)) (q (w 0x1cfc38286c11046 0x45e00380150ed6 0x9e46280270129 0x30208cc1c909d1) (w 0x34a090c1af09d2 0xd443b81170c52 0x103a069c007002a 0x34c03488d5004e))) (q (q (w 0x1b0418d86e505ae 0x1c00a87050da6 0x2f6c224823a804f 0x1c3b5873f006a) (w 0x4ca069c0270462 0x81c5d7848b179a 0x23544628095069e 0xa8c07280691076)) (q (w 0x9c11880d3053a 0x1b0436986831372 0x1c00a87050ed6 0x14ec03987a8804f) (w 0x269c27486cf03aa 0x1b940138035071e 0x2902034c0150636 0xc03482f90272)))) (q (q (q (w 0x1a3a034c035004e 0xb8417283570506 0xc6c372838f0fde 0x201a039c7050da6) (w 0x4940348a47039a 0xbe417f87c90f36 0x21dc103810f00e6 0x208c435886f10da)) (q (w 0x1b04013803505ae 0x1a600380150e0a 0xcdc3fe85991169 0xb5c20787dd0d9e) (w 0x25600a8035000e 0x10e40d88baf05c1 0x2f3444c8b9f0112 0x2f414c8075087e))) (q (q (w 0x1b4c013854d05ae 0x81c4618849006a 0x23545ef8283021e 0x1afc38286c100d2) (w 0x1c00a8e75119a 0x31e421c8898817b 0x24b41a4829b0892 0x2f7c10386bf05a2)) (q (w 0x212446188cd11c2 0x7c404a40d3847a 0xb5c20780d3160e 0xc6c3c386e5006a) (w 0x1c1434186d30d82 0x1c00a84230e56 0x1ffa04ac14d00d2 0x2f408c88b70e5a))))) (q (q (q (q (w 0x1c00a80351cea 0x2f604a814d00d2 0xcdc11181cf0f39 0x3143da40d3806a) (w 0x82c2258e2e81cb 0x23fc0f080ad0232 0xbe406980e51706 0x3ac0f889ef0246)) (q (w 0x53404a80bd069e 0x1b94013803500d2 0x1c14341831b0f0e 0x1c00a84230e56) (w 0x6bc103829680d3 0xe2414b40958462 0x23345ef8207070a 0x2b611881af1186))) (q (q (w 0x2f601a82b900d1 0x21b4432872110d1 0xa2a069c23110de 0xcdc17280f70892) (w 0x21d43cd82070252 0xb5c411886d03d2 0x1cac38286d3006a 0x1a411880150846)) (q (w 0xabc46940e5817a 0xa5a08bc8bb11aa 0x2f7c1a7838901d6 0x6bc1038117015a) (w 0x6b435d41178462 0x1e1c08b88c5119a 0x39438286c10636 0x1a40038015006a)))) (q (q (q (w 0x23406940e5817a 0x48406a8094811b 0x252069c8bb118a 0x1aec0758e8f0712) (w 0x23406980ad1706 0xd42748223134e 0x1b0418d8787004e 0x2f400380150e0a)) (q (w 0x9e03481af01ca 0x2382034c09d0069 0xb5c034822d0156 0x5401a831b0dca) (w 0x304367826680d3 0x236180800505ae 0x1b4c18280b90819 0x256211871f0e0a))) (q (q (w 0x17ea04ecaef0665 0x72c36787e90382 0x1b4c18d877b004e 0xd4211871f0e0a) (w 0x2a6a055c0690462 0x116c07840ad850a 0x2b44da89a70d9e 0xd41808069002a)) (q (w 0x2dc0f78460815b 0x2e0c47f87af06a2 0x1e8c24784ab047a 0x116c520808d0f56) (w 0x152407582850892 0x2ac01880ad069e 0x1e1c37280030602 0x1c2c38286830636))))))) (q (q (q (q (q (q (w 0x351c03482310846 0xc601a8007002a 0x234c35d828501bd 0x54018887511c2) (w 0x3282018c035000e 0x9c01882d70aa2 0x2dac01a8007002a 0x1e01a80270062)) (q (w 0x125a00ac47909f1 0x32c3f0400f801e 0x2ea460983aa804f 0xd652887be8063) (w 0x205a034c00710b5 0x1124034837d0006 0x2ae224885a811b 0x2b640b80c711b5))) (q (q (w 0x25ec39984470131 0x13602583ff009a 0x201a04cc7830119 0x2e6411886b0cbe) (w 0xdfc00d804b0775 0x2b405c40bd811a 0x26604c80bd015b 0x100c5e78bef1c99)) (q (w 0x256c56f81050e6a 0x264221837f0036 0xffc00440b9811a 0x26046837f0036) (w 0x9400480b90159 0x2608680990012 0x1eda04ccd2b0599 0x12c4588dd10896)))) (q (q (q (w 0x21c408288cf0e6a 0x24046837f0036 0x259c00382128037 0x43440b80090036) (w 0x6e037881c8013 0x22037c34f0ccd 0x1124034837d0892 0x23622b875c8013)) (q (w 0x2c4c243801f1729 0xdf40048705102e 0x22c01a406980d2 0x2d9418540359aba) (w 0x7c3d080690d9e 0x1dd43d040ad8006 0xd3403484b9050a 0xc545b28003100e))) (q (q (w 0x201c05687e1069a 0x12403440ad8006 0x1a401980ad0006 0x4244274003815a) (w 0x1b3c00480071096 0x185c574403380d2 0x1b3c0048e590f52 0x185c051404980d2)) (q (w 0x1b3c0048d130f56 0x185c1b840a380d2 0x28c0458a511222 0x12e435182850092) (w 0xc5c4ca89a70e0a 0x1a400186cf0066 0x222c04383908067 0x2194100889912aa))))) (q (q (q (q (w 0x1a2024c0690012 0x338455540879512 0x24003884b109e 0x28c2e680488147) (w 0xeb421186810066 0x2401b80e10996 0x38426380870006 0xf1a01bc009006e)) (q (w 0x22c01a8d5d0306 0x1eaa01ac4230d02 0x223473180cf003e 0x1a0421380351052) (w 0xd601680090846 0x284a019c033006e 0x8441f488ff057a 0x8f410b82190b42))) (q (q (w 0x92c40a89ab17ee 0x1a43228d4f01f6 0x204440088070c52 0xfec3a888131016) (w 0x153c0048665121e 0x48c22d87a0806f 0xc6c01b86e5103a 0xe4401bc80700d2)) (q (w 0x126001803300d2 0xde01980370005 0x159a043c2691a9d 0x8f413789df1812) (w 0x1bc3e082810506 0xebc40e877509ee 0x1b944878037010e 0xb46d2831b0cca)))) (q (q (q (w 0x200440888130092 0x240038033100e 0xdca016c00300d2 0x294471a869905f2) (w 0x148c64a87e7069a 0x1a400480071096 0x68401587aa8067 0x130c07083ad1246)) (q (w 0x116c63182f9098e 0x9ac0048e351436 0xd40348003005a 0xc2c080331326) (w 0xc5b58069005a 0x353a004c069005a 0x1a400d80690b26 0x244038003005a))) (q (q (w 0xe6a001c0690572 0x46403440098612 0x116c3d3401b8006 0xd3425c82850057) (w 0x1c4258b8d0fce 0xc1be801b00d2 0x1e04c89e08007 0xa00dc3210005)) (q (w 0xd8c001402d8556 0xd61b080028067 0xa01bc2430005 0x1e3c0014049848e) (w 0x1be0bc800280d3 0xa04cc1770005 0xd1400140a382d6 0x2e61b48002815b)))))) (q (q (q (q (q (w 0xa8205ec01b0481 0xde400140c18036 0x34e1bd8002818f 0xa06ac33f0005) (w 0xcd400140df8682 0x3ae159800281cb 0xa078c33b0005 0x26bc00140fb970e)) (q (w 0x42619c8002820b 0xa08bca350005 0x6c6fe41198e62 0x48e55280028243) (w 0xd7a093cacd0005 0x1724001412f8036 0x4f600d815e8277 0xa0a2ce790005))) (q (q (w 0x292c00141498dd6 0x53669680028297 0xa0abc01b0ce5 0x120c001415993ce) (w 0x57600d82b082b7 0xf6a0afc01b0731 0x158400141638036 0xe017800282d7)) (q (w 0x6da017c01b060d 0x6c36641738036 0xf600d803c82ef 0x1ca083c01b020d) (w 0x2f742f4401b8036 0x1ce07980b3016a 0x23c4fd8aa10b95 0x241c2e8408f88fe)))) (q (q (q (w 0x2a1423f808f0c4e 0x365c2f1408f93f6 0x232a059cbdd10c2 0x1b9c40240b595f2) (w 0x62c3a38ace82f3 0x143c00a417b8322 0x21841ae8a2e802b 0x206a0bfc5230fce)) (q (w 0x51c0c0418382f2 0x67c615889b0303 0x108c340807505a6 0x218457a884e831b) (w 0x214c29188590fce 0x6663ed817e8327 0x298c40e8a750fc1 0x3f40bf41a59036))) (q (q (w 0x5fe38285350dde 0x69e0708a530ea5 0x6ae12289210f99 0x1a040cf80110a69) (w 0x14cc3f341b18846 0x2164430884f10a6 0xc042ee41b7900a 0xb8414684248377)) (q (w 0x11f20dfc76b0cfa 0x70e40b81c1838e 0x205c0b38aff1bad 0x19f40e18231171a) (w 0x5cc0cf41c98ed6 0xa44056417385a6 0x12e20e6c3470397 0xbec63f816d82da))))) (q (q (q (q (w 0x3f46eb84c50352 0x8347268075042a 0x2a0c6bb814d1162 0x5cc0368b13010a) (w 0x1dac340895f0cfa 0x7242a784230cca 0x216c40b88bd107a 0x73e2cb8167118e)) (q (w 0x1cc07c83550071 0x1fbc0cb83150506 0xb1c08786d1020e 0xdd44ea895f121e) (w 0x2c46783fb0cca 0x216c4638167039e 0x191441e88bd102e 0x7b2083c1c90c52))) (q (q (w 0xb820e7c8ad02aa 0x4820eac29505f6 0x1ad463f84b906b6 0xf9411580c3031e) (w 0x37422088b1163a 0x5cc589808500fe 0x33c3db88db0b2e 0x257c45e8817107a)) (q (w 0x44407f41218cca 0x3fe00588cf021e 0x243c33e81d50242 0x19943b5868112be) (w 0x231c46d81670846 0x41c41e88bd10b6 0x40c0e486290a9e 0x16fc0728aa2820f)))) (q (q (q (w 0x446083854f13ca 0x9cc16980e900ed 0x374c103873b0dce 0x63a0e4c31b0dca) (w 0x22ec63f892d053e 0x20a20f2c83b11a6 0x15541f282c70876 0xdd40b488e5075a)) (q (w 0x1b404581e50a86 0x19944af86bf1232 0x7963b5867d03aa 0xa0c0b485550071) (w 0x18ac0b9807301f2 0x26e4211868105a6 0x77c3b5867d03aa 0x230405a86d083d3))) (q (q (w 0x1fbc25c86e7049e 0x7940ef81e904e2 0x1dac4dc8665121e 0xe40c7827c83cb) (w 0xb9414f8c7f01f2 0xc0449686e7042a 0x22e446588c50e5e 0x7240ea81e5106e)) (q (w 0x19944af864500fa 0xe3a0e4c76b0cfa 0x2a8c1a384b90012 0x281c47285b30826) (w 0x2618d86e50c8a 0x7be13a826f00c1 0x1804362802f0bc9 0xecc01c80010202))))))))) (q (q (q (q (q (q (q (q (w 0xb4c42780730032 0xc6c3728271089a 0xa9c3d3876b1372 0x159c42c823f103e) (w 0x21540f785630af2 0x19944878bdd0e0a 0x1134427402f90ae 0x1e9c004802f0862)) (q (w 0x2f7442f8859054e 0x72440f885510ae 0x8cc0e5402f8e0a 0x81c00482e1068e) (w 0x205453183311356 0x200440988051036 0x4443b5867d005e 0x9fc4644009820e))) (q (q (w 0x353c02a8b370862 0x56418885bf160a 0x1134448402f8892 0x11343d141018f6a) (w 0xdd42aa82c71052 0x22c03c81011ca2 0x1b42088c2070d7e 0x150c728810f0aaa)) (q (w 0x1e413881010fde 0x4440ef81e90116 0x243c4af8629040e 0x4063b589b90cca) (w 0x2bb4088c0ef0fa9 0xa9c3d9844d111e 0x40441b88b90e5e 0x406382864500fa)))) (q (q (q (w 0x82420981331409 0x257c13e8a0711ca 0xedc1e041c98cca 0x72413783751c4e) (w 0x2c40de82830502 0x17449b808b0862 0x215c5ee885900aa 0x18a43228101103e)) (q (w 0x2bda080c665121e 0xbc080880500fa 0x41c2a780090c52 0x1fc0c88c788013) (w 0x1b9c0b981d505ca 0x238442488c30602 0x1dac33e84230d02 0x15a40b9402f840e))) (q (q (w 0x19944af84230d02 0x200c0be80ac8203 0x78c03d4173999a 0xeb42b285670aaa) (w 0x243c07080f30996 0xb9404282070cca 0x81c2cb81010602 0xb920bec76b0cfa)) (q (w 0x7543738c790322 0x19f4723888d1052 0x72603f808b0ed6 0x5f403a83011bad) (w 0xbc103876b0cfa 0x1eea0bec5970012 0x5f444b81cb889a 0x165c080808b00f2))))) (q (q (q (q (w 0xf6404e417d820e 0x8543ca863303c7 0x1cbc2ff830105a2 0x20dc45c88cb119a) (w 0xc6c372877b02fa 0x153c08381590012 0x18cc0f1863482fb 0xc04372877b05a2)) (q (w 0x113421c880a83c7 0x7a605682330d7e 0x19c44968291053e 0x1e841a383570cfa) (w 0xc5410a876b0502 0x347c10381790616 0x204c40d881d14c6 0x240be88011022))) (q (q (w 0x5f62a7810702b2 0x214c4688a0d1c8d 0x157c0aa80450c66 0x207c10481610aba) (w 0x2f20f7c85f10aa 0x7bc021c27d0086 0x30425b85e508be 0x31fc63c86af0d86)) (q (w 0x67c03080b10502 0x215440f859705a6 0x108c38586810e0a 0x19944af831b0ef6) (w 0x3252030c76b1372 0x2f5403080c1889a 0xc6c06786e50f4e 0x2014430885f1b2e)))) (q (q (q (w 0x5f440f885510ae 0x6ca0bec009020e 0xb1c11f82370cde 0x23542a183751852) (w 0x199448788491186 0x1dac33e82071dae 0x30a42aa81ec8367 0x8dc2a18e51019a)) (q (w 0x40403980f9047e 0x257c16985690d7e 0x3b5c4dc8665121e 0x7be3b5867d040e) (w 0x87c11f80d116a1 0x18ac35f807301f2 0x158c3b589b905a6 0x7c6332890f040e))) (q (q (w 0x1d2c387815508dd 0x12441ec857d0e8e 0xb7c3ca8633096e 0xc6c3bd81ff05ba) (w 0x18ca0fac0f90bfe 0x9f401c8303043e 0x7d60fa8ed704f6 0x1ec0fdc5550c65)) (q (w 0xc6c3bd80730602 0x2142ff876b1372 0xb9417081e103de 0x1dac33e81b30602) (w 0x113444b41b3840e 0x33c0f887bb0116 0x230442280b511a6 0xa0c0f140b58366)))))) (q (q (q (q (q (w 0x232c46685ff0dce 0xc6c05a88371172 0x16dc02084da8367 0x1afc50388e50026) (w 0x6457d82e48083 0x3b5c14f80410072 0x81c61489db0bca 0x206c40a881d1356)) (q (w 0x200440888130d0a 0x19f4332890f0366 0x280a0d9c76b1372 0xafc3c4864b082a) (w 0xdd205dc0bb02ba 0x6f405d82090032 0x108c34082d3033e 0x1dac4dc85e50f0e))) (q (q (w 0x1dec332890f09de 0x112464a40bb8636 0x365c42c80bb02bb 0x2cc4308bdd10be) (w 0x207c42a8857100a 0x5f43b589b90366 0xbaa0bec009020e 0xb8417382f901fa)) (q (w 0x7be3b5867d040e 0xf5c1dc82211bad 0x81c4ed85631c4e 0x18941d68be68403) (w 0x3f403a84c70996 0x5b2101c20701c2 0x8042a982fd18f2 0x344099874b0dfe)))) (q (q (q (w 0x1fc0428629031e 0x165c080808b12be 0xb940f78295053e 0x19f4332890f0406) (w 0x7bc0f082070ed6 0xb4c07481108267 0x5b622687b28223 0x82e0458079111e)) (q (w 0x24099872f0222 0x153c083817d02b2 0x83e224880a8267 0x8cc2d883e50866) (w 0x1c2c63188130d7e 0x153c08381330846 0x4042a181f08267 0x7c6332895f0ad2))) (q (q (w 0x8042a1844d0f69 0x63c068874b0dfe 0x18a40f781e1053e 0x1dac33e8665121e) (w 0x1e403f808b010a 0x86401c804083df 0xb9417380b7057a 0xdd41eb817b0a6a)) (q (w 0x223441485431ca2 0x1fc0f788911132 0x81c0f880850116 0x19f4332890f0c52) (w 0x147445640418ed6 0x7440328155032a 0xd1c1ab8c2118fe 0x33c18a87ef0f66))))) (q (q (q (q (w 0x131c312863f05f2 0x3a403a87d51752 0x67c39780e101f2 0x1a0408882d31856) (w 0x233445c88370846 0x196020820b0082 0x1afc10f82370215 0x308c631810b8c56)) (q (w 0x26ac72889db07ae 0x20444098815103a 0x243c4dc80651002 0x2409986650ed6) (w 0x26083817d0c52 0x207c42a80cf0055 0x3445f1402b900a 0x9ec00c83d7043e))) (q (q (w 0x297a032c37502d2 0x4ce64a8111889a 0x2608380090055 0x19b2015c3890c55) (w 0x19f4172802b0116 0x81c11880fd0ed6 0xae0838009171a 0x5a60da81b90451)) (q (w 0xae00481070056 0x24c3e086cf08ed 0x19f45c682311036 0x202049c8130ed6) (w 0x153c0ac80931a9e 0x2bc41074093835e 0xac4098093102a 0x41c0048231171a)))) (q (q (q (w 0xb940708a4c8013 0x7dc63082f90c76 0x2edc6eb402b8c36 0x19f4103802b00ea) (w 0x704463861b0ed6 0x81c090402b8012 0xac46384230d02 0x205c00482bb0a9e)) (q (w 0xf5c0c5402b90b6 0xcc35081c08127 0x22f407f88da820f 0x41c0e18629107a) (w 0x243c4af82bb040e 0x216c40b88c70cca 0x24ba015c0090056 0x28ec33240ff840e))) (q (q (w 0x4865d482ee820f 0x223c0ce8d77039d 0x7fc238806d06b6 0x12e42188681040a) (w 0xaec211892f020e 0x204c45c88370012 0x5540b2417b919a 0x30ac0cf80f305be)) (q (w 0x1bd4102827305a6 0x1dac4dc84230d02 0x63c0c8846282cb 0x19f40b2827d00fe) (w 0x1514332876b12be 0x5ec63f8c790d52 0x20dc2cb80090576 0x1a920b2c8131172))))))) (q (q (q (q (q (q (w 0x9c416941218242 0x4843ea80e900be 0x153c0b28233083a 0x17e409802b0012) (w 0x2402f85bf00e1 0x1b9c465405f8056 0x78a0b2c05f00e3 0x17fc0b282830636)) (q (w 0x232c45c8837119a 0x11645f9405f80be 0xcc4f28ac70e4a 0x240fb854f00be) (w 0x318c080405f8056 0x596015805f0b2e 0x1f020bdc0f308c5 0x8cc17f841d0242))) (q (q (w 0x6fa0bec0ff0fde 0x1f0417f8921039a 0x62e2a7841d0242 0xb9c17080f70581) (w 0x11344058439053e 0x1e840c582330d7e 0x153c0be828518f2 0x81c01580090576)) (q (w 0x17c3b589b90cfa 0x3de0b288111002 0xa4414f81e90f41 0x24b439d803518f2) (w 0x3dc40d81a50306 0xaec0b288011022 0x1b94103802b0012 0x17c3b5867d0636)))) (q (q (q (w 0x8cc13f80fe806b 0xd401989e5158e 0xac004854f00be 0x10fc1d38148806b) (w 0x5c4112807480bf 0x1f9c5bc805f109e 0x5540a1804510a6 0x207c2a7820902c2)) (q (w 0x2c4021885710aa 0x1a042cb82d3033e 0x304332895f0846 0x31e414087a70d5e) (w 0xaec0cc80cf18fe 0x215440f802b0012 0x182021c035100a 0x21840218d970266))) (q (q (w 0x201401580090576 0x3252021c03510ae 0x9fc30f8279087e 0x27945638d5b0466) (w 0x19944af80430066 0xac004854f006a 0x8fc0ff866e806b 0x41c13d82d3046e)) (q (w 0xc2021c66512be 0xd1c3ea80d700ce 0x12e417c82ff0fea 0x1e43d987ef0ebe) (w 0x22e441b82bb0086 0x7441894031919a 0x6443ea81430fea 0xb4c0cf80e101d2))))) (q (q (q (q (w 0x17e41b84230d02 0x186139817b031d 0x31fc63c87b300be 0xaec0d98031019e) (w 0x1dac33e802b0012 0x231440988b9106e 0x1540384031806a 0x20dc15d80430116)) (q (w 0x4bc16840439172 0x17c0c888cb0286 0x1ecc03082d3033e 0x31fc63c82830502) (w 0xc43228043019e 0x20dc45c8813118a 0x1a0401580090576 0x19f418d86e50846))) (q (q (w 0x28ba018c0350ed6 0x8042a180bd049e 0x34435a86ff0e9a 0x5ec042808b0186) (w 0xfc0ef8629040e 0x39442ba8c26807f 0x3fc315803f102a 0x1994487831b0dca)) (q (w 0x6cc018876b0cfa 0x174a021c02b006a 0xa0462b85630aea 0x7c4042807f0506) (w 0x243c15d81f902f6 0x81c3b5867d0cca 0xa045a9405f84fe 0x200440889ab0506)))) (q (q (q (w 0x6cc314804300be 0x243c01580090576 0xc410380350cca 0x7e401f8d4e8087) (w 0xfc0f28afa807f 0x8cc056829105c2 0xc6c37280ff0c56 0x1dac33e8665121e)) (q (w 0xfe0198645040e 0x353c0f8808b00a9 0xe202fc1f90c52 0xb94163829f0032) (w 0x2bdc57d8375125a 0x7944008811102a 0x191401f805f0506 0x7e401882070086))) (q (q (w 0x19f401580090576 0x582018c0350ed6 0xb4c11f823700e6 0x19944af810704f6) (w 0x58201fc76b1372 0xaec31480650502 0x2ea021c855103e 0x10c42f80b31b2e)) (q (w 0x67c01f8073037a 0xaec430815d05a6 0x19944af84230d02 0x215440f876b1372) (w 0x21645ee880510ae 0xaec099803e8087 0x2164402885710aa 0x58400c8566807f)))))) (q (q (q (q (q (w 0x67c03981bd019a 0x243c211868105a6 0x17e3b589b90cca 0x9cc13882c70acd) (w 0xfc1408c7f00be 0x2f7442c80430c8a 0x207c42a8857100a 0xd4332890f0062)) (q (w 0x2600482bb0056 0x1942015c1af0101 0xfdc0b4862b0116 0xae0048b8d0056) (w 0x1dac33e83891bad 0x2e341188169040e 0x1dd43a940318012 0x1e8433e82e5006b))) (q (q (w 0x81c14283890ed6 0x2e3400280311026 0x16a015c02b0012 0x6bc015853f0a52) (w 0x40c004402b8012 0xae5f880098056 0x223c015807902d9 0xae004813f00ba)) (q (w 0x131a018c5ff03c5 0x1eea01fcc690ade 0x1e43d187b100f6 0x3844ee803e8087) (w 0x107201fc13f0a6a 0x1ec44b812101be 0x226444687cd1052 0x165c080805d007e)))) (q (q (q (w 0x14d407980e90362 0x1134021403f827e 0x4040d88203005e 0x3cc332890f0b2e) (w 0x3bc44b402f8a6a 0x1f344148daf00f6 0xfc0178899111a 0x3f407480f300ea)) (q (w 0xac08085350362 0x165c004813f00ba 0x692015c54f02b2 0x894051807502e2) (w 0x10742d883e50812 0x244ee86bf0466 0x202c18d86e50a9e 0xbe01588130892))) (q (q (w 0x339a01fc1f3097d 0x204c6d2803f0eea 0x5c4204403f9016 0x277406f841d0b62) (w 0xa7c06640438a9e 0x60c57d8c7f05c2 0x22401f80750086 0x202c0178d090106)) (q (w 0x243c33e81d50892 0x108c332876b0e3e 0x20044088813040e 0x1e9a015c0090056) (w 0x174067884f089a 0xac40f8855100a 0x35fa015c009027e 0x3844ee8c69196e))))) (q (q (q (q (w 0x1a043bc80750a6a 0x67c589813f0846 0x1a04004813f0a9e 0xac40b802b0846) (w 0x10fa015c02b10b6 0x195c279841b0942 0x5ac34880f10cb6 0xbe2a789e50b7e)) (q (w 0x2646648c6903cd 0x153c4ee8a83041a 0x3f403a80e1038e 0x4fc015802f0a6a) (w 0x1a040cf8b130012 0x2409f802f0846 0x148457b403f8056 0xc6c372881702b2))) (q (q (w 0xfe015854f007e 0x24015802f10b5 0x24c2b1402b807e 0x243c41e800b13b6) (w 0x1eca005c2070cca 0x4c402e888f0896 0xbe09f84230d02 0xac01780410169)) (q (w 0x1fc017800b0012 0x4fc02e8535033e 0xac21186810012 0x179414f8038805f) (w 0x1afc08585ff1852 0xf5c3b589b91846 0x243c728820706ea 0x64172403f8cca)))) (q (q (q (w 0x19f4085803f14c6 0x26e461188111002 0x81c1ba83d70ed6 0xfe332890f1ca2) (w 0x16841388c270305 0xfc224880b0856 0x15d440e89ab0eaa 0xdd4332890f1ca2)) (q (w 0x205c4098207102a 0xdd2017c02b005e 0x1540f2403f858e 0x1dc00582070c8a) (w 0x1740cf80e900fe 0x1a8c09f85350262 0x88400e400b8e0a 0x4c13886e70fde))) (q (q (w 0x1dac39f8e511372 0x81c0ea803f046e 0x332009c7050da6 0x24b4172829f0032) (w 0x9ec63f810b0602 0x1b4c36081d50026 0xf5c01f823f0e0a 0xdd43b5873f1ca2)) (q (w 0x204440a89ab040e 0x191400588131002 0x2e0158009005e 0x4e3d3844d10b5) (w 0x4fc02e884f0262 0x201438286a30012 0x32c4449400b8016 0x14d43bc80e100ea)))))))) (q (q (q (q (w 0x7638286a30116 0x294015ce111c55 0x130461b81c71786 0x2c2c005801d0aa2) (w 0xe463f8276803b 0x75418082fd1182 0x1b9c0e5402f85ca 0x2140c7802f04e6)) (q (w 0x1c1436986c100f2 0xbe0cd85510226 0x74465f80a91169 0xc044848ddb0172) (w 0x5ec21284e503fa 0xbc05b81510282 0x1b4c03c813f0336 0xbe2a881130e0a))) (q (q (w 0x1a8c29a87790919 0x7742bd403f8e0a 0xfc01781df03c2 0xbe38286d30d82) (w 0x225c0e482730dcd 0x9cc17240418116 0x66c154867b0087 0x44c020803f005e)) (q (w 0x1c1437286d3003a 0x762a8800b0636 0x3340ea88bd18fd 0x1b4c13e827b047e) (w 0x15a416980f901e6 0x452017c7050d82 0xbc16f82a3019e 0x1b042b4876b1372)))) (q (q (q (w 0xbe46782d30e0a 0x360a02ac47104f5 0x11462b82bb02e6 0x198c2d9859d0b3e) (w 0x15b41c78585068e 0x1f40fe82dd04de 0xa0c140827f027e 0x1c440578b76808b)) (q (w 0xe7c1d0888d0eb6 0x6440008c570ab2 0x9f40ea823f0072 0x1541408283008a) (w 0x154401781130c8a 0x26e4369831b0dca 0x3cc1fd87510ed6 0x67c360856901f2))) (q (q (w 0xb4c07e87050d46 0x33c31c87b48003 0x2017c8bb0fae 0x15a403a802f1962) (w 0x1b0407080e901fa 0x2c00e870505a6 0x347a00ec8170003 0x167c2c286c915e6)) (w 0x15440fe826f0ada 0x9fc33185b3102a 0x5f 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,626468388754176349702688342047),(1,16107888754),(2,1761313),(3,76473745587107379572523122),(4,1035927980457803891),(5,1035927980457484320),(6,16107921555),(7,626472924366146531271623958642),(9,113811667730448),(10,120410818691186),(11,1139547611097522321),(13,2535583481010627643120239560114208),(14,626470204061475265346827378720),(15,1286289),(16,14698135585),(17,1058472920454586482),(18,129208120197234),(19,932331994552188956),(20,370271081194294296269087961412092477669382),(21,76473413509679203836223515),(22,12148170866),(23,2219242882905863299711398053401937817765459603579012964382),(24,68457777383739873801311185363949338656),(25,16980091061),(26,72845676657986958795194391),(27,15772000427),(28,32342455257716895141478406),(30,130870426294833414276374550),(31,69823103854476721492582426),(32,614080525880391556778604879887),(33,11437233557518913028111),(35,1121528813869957273),(36,15771984011),(37,14698537099),(38,9335110967619881255046),(39,9298275986130812846194),(40,990912328974418034),(41,986406528108871734),(42,11142081144890501292046),(43,995415378846400626),(44,2751725593),(46,43432857034778),(49,132501754617886),(52,98415552807026),(53,14429650968),(55,14698111115),(58,14362787926),(61,2535600812170365878114905330147334),(62,139104395567159),(67,9335174030106003652638),(70,86871687438366),(71,623996741834741925980799418482),(72,96722773211589328304013344),(74,8522940745993075220505),(75,76171514199764863581839383),(77,118207768846450),(78,309516747887696143326615240738),(79,626468692793686946597150769266),(80,139104932913266),(81,14698127515),(83,9335137998007966294048),(85,13893025846),(86,103366039781530),(92,16980091037),(94,1342130966025822218),(95,9335174024062515658866),(98,136901546877042),(99,183),(100,1058466873409658994),(101,13892821145),(103,450378656582459409),(105,159),(106,1466523),(108,1121514519010885746),(109,139104396075122),(110,9298240006267967594703),(114,1548459),(115,1040453024656056434),(117,12013690994),(118,7933045807684426907800),(125,129207382007947),(129,16107421729),(130,120410080436338),(132,1139534965237260402),(134,13892829217),(135,1360145918250639405),(136,8892262988710051831823),(137,9335174030110903517366),(138,9335133465265240727568),(139,1139547060938580083),(140,129207314825355),(141,819738698756382743),(142,1121523315506864242),(145,136903292002418),(146,1121528812058116210),(147,139103388999794),(149,6774951275103083049049932136308767),(150,10603470879),(151,307039355139001662269479469084),(154,1040451924875903126),(155,1040430481513177223),(156,136903493353586),(157,129206375235757),(158,27202085446041802861789190),(162,129207784521867),(164,1058466322848481437),(165,139103456174248),(166,139103993348269),(167,8892389116447519326322),(169,120410952900755),(170,14942272545964605792262),(171,282280554021248159845097685010),(172,132506923581613),(173,124259243548786),(174,1085467576358060047),(175,8782565635006296249892509514383366),(177,4206249492763375829023),(179,131956831862823),(183,391843406298734606),(186,139098825359393),(187,282280554353289553171869614098),(188,6715326478095076294686),(191,76169041642404026291314714),(192,819705163584626715),(193,9150404802556759113758),(194,86871620321313),(195,9335174017465445892210),(196,1139539913039601778),(198,8043744286515327655950),(200,14351814606019314769930),(201,856730678146176996344949293087),(203,1080990366620385302),(204,1135007165279764512),(207,1288047087694594062),(208,1288047087694561294),(209,17044175241230),(211,8080493646288585113623),(212,409845160357314579),(213,76169927396925116330205216),(214,132506587021361),(219,623992510003987372082644353078),(221,36573216024530230370885646),(223,8486213926214160539698),(226,8080642258478279213170),(227,9150666038282174070815),(234,1396179110094872614),(237,10604445729),(241,68457777383740176032766089021243015200),(245,124804368777350),(246,14905419600110310195234),(250,10381271327748231944895012817234088831045067557108658311844031185822007302),(253,1693419988130242616),(269,14942200488369695350790),(273,16175030432),(280,704545),(292,8671010155020405497970),(300,8671010166567827783815),(301,127007486034006),(304,2066251526631850197006),(309,139104932995303),(332,1121520566727778418),(338,1139543212379791474),(339,15975330746489054158865),(354,30238918754318),(358,139104932823154),(360,1441218405239021600),(361,17594266599438),(372,55011437905148507632959519),(378,1058466323184050376),(389,3758358545),(394,4026990624),(397,413),(408,9150404802557564420126),(434,8855473083354129309718),(453,50033080918045),(455,175925887434784),(456,132506587947122),(486,1058472920454709362),(487,819734300642770975),(497,131951999713313),(509,416),(510,1062978718434410635),(528,9335174026812032729202),(529,428),(534,1035927979517337616),(536,819698566112215071),(537,183623744045070),(539,1504245711217672206),(543,16174973135),(546,9187564045424867795058),(560,6774572423133787505700802631188494),(562,1017933926738837618),(570,118211795902578),(572,120410819158130),(574,9150666050928169631776),(575,120410953375858),(588,120410617782426),(598,517963990832963606),(602,927827290380050463),(604,4026925088),(608,15503909071),(610,122414291183437625738649622),(612,968361891083722866),(614,968389382498762887),(619,544983388365463574),(632,121510397894811),(642,1080963976328306711),(646,1139543212646965297),(653,9335169526510470668403),(654,121510733349021),(657,12215099446),(659,9298276019114752237646),(662,5132063720829071798431397528649843),(663,819752444262350879),(666,17594266632214),(667,1085487363003785247),(668,10588822941716185341966),(674,194620672491619),(675,194621209395299),(677,129208120270962),(678,15705358563),(680,15705333875),(692,20267163662),(693,1445673074652561430),(717,139104395829436),(727,8671014676762847412338),(749,136901345615986),(750,26296202859673312393682958),(758,126458267320526),(762,225322014140726817328243908630),(764,76473708761182570668073075),(771,23878351220444054044270614),(774,139104933027954),(776,9187537018878160076914),(778,9150548930945954291766),(779,14698094737),(789,56628540211214),(796,16979796113),(809,6490997545790706143291930548224032),(814,1771058585456223633422),(817,1139543212715114672),(818,424),(821,1085480765128712223),(824,14315123789751604543522),(830,3449143),(832,3514655),(835,3318025),(838,3481873),(844,3383583),(848,9335174029561348718773),(849,3547423),(855,3186987),(864,3547439),(868,8634058098081557733406),(871,16174522521),(873,3547447),(876,9335137993614417010803),(880,76170812840636257952587798),(883,66524144861216),(886,2066251526631850164238),(887,3547457),(898,432),(899,183632065585166),(901,3514703),(914,1139543212648104124),(917,3514715),(921,1058466322848489614),(922,131951194357894),(925,1441218404903288849),(932,529893348768790964247219265566),(935,1549697656571709014030),(936,3416427),(937,963870386419859479),(949,420),(966,10604478497),(997,1017933926604423282),(1015,3758489632),(1025,98968060395688),(1040,819735405792378934),(1046,1116978477548183583),(1049,1139528917520367730),(1056,66527433523256),(1070,3758301201),(1081,247724369865023502),(1102,1666451723256750181),(1128,1504245711217672223),(1134,157232243326993),(1144,270233571908861969),(1146,2941215),(1152,1139534964968824946),(1166,124259109585010),(1168,32989040082969),(1169,30788406132753),(1174,1396182408629731366),(1178,1771076599854733148174),(1179,43432857034774),(1192,9298212975317508284491),(1199,3481903),(1202,1736911),(1205,702640715096104976),(1211,1121528264047370354),(1216,139104932528242),(1218,1139547610090455154),(1222,3416411),(1223,1121528813869736050),(1224,116560446996534),(1241,1288072926284996630),(1243,409845160357371918),(1244,3449203),(1246,101716705247376),(1251,16980582641),(1261,1612345298024710199),(1264,1139547610090717298),(1285,14698537120),(1288,16107307057),(1294,14832853192),(1312,1974484),(1319,1035911480870232088),(1323,71032952232058840738758770),(1327,819734300642762767),(1328,120410952753266),(1337,9187564045425672847533),(1338,1441220603993653277),(1355,1139547610761625714),(1358,1139534962686836850),(1369,136904701657257),(1376,136905574195431),(1379,1139543212648005808),(1385,9335174026812368273522),(1389,1058466323251216591),(1403,9335137963375833579550),(1405,1116992773749678110),(1407,136355549462585),(1417,131955221053455),(1425,1666466567536140370),(1436,66498484090639526938230929),(1444,1080990368231252039),(1451,8043744285425212391538),(1453,1085494518957662409),(1459,127008022667399),(1461,136905372786802),(1462,11807051246232075173920),(1465,60150102410084754279964678472482504744),(1468,1085496717980950733),(1477,127008761258150),(1478,12214255649),(1479,127008022642823),(1480,1139547607003398258),(1484,139104932405362),(1486,9150296712869919252510),(1509,118211795402866),(1512,9335110971468507898056),(1516,136905372786914),(1524,4125806661722910743014263376384913609589063714),(1535,126458670047334),(1536,120410080870554),(1539,13097638680886774136866),(1553,13651153627726985224245),(1557,10551929453568162258958),(1562,8523328107242841112599),(1563,131951999713295),(1567,1116979579208007713),(1577,136904701190297),(1585,16174530575),(1589,136351656902713),(1594,8043600130098720235574),(1596,1747451634491203618),(1599,1819509228529131554),(1600,819754099772031030),(1606,10551947455322220896270),(1608,1058472916629209118),(1610,927841589400092687),(1613,13355929156955920539687),(1616,76171514199766513923932342),(1623,1040455772025569414),(1629,16711753912),(1630,1135039063399309484),(1669,113260302041103),(1670,1504258906229694478),(1687,37783396502000237560561704),(1689,1135026967093182620),(1695,7933045807683017572498),(1696,1736849),(1699,1974473),(1701,1121528814205984944),(1716,15772262570),(1725,549957784193497929607120731413282958934050),(1727,9298240006262598221958),(1747,1040418382992457758),(1751,927840490828922958),(1763,963870386016215063),(1769,1117019163639873575),(1773,1116992772810154000),(1778,2914801757321091604502),(1779,16979828889),(1795,1085496717511073962),(1802,9335137998015349260457),(1806,9335137998015349203089),(1807,14765236377),(1818,136905372786872),(1827,1117005969499996217),(1855,10537345169),(1862,10551947454772330766350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x6421b81350d91 0x9f4170829f0072 0x14b43f08355005e 0x1c1436986c11022) (w 0xfec3a884230e16 0x166c141807d102a 0x2bec01a80e1068e 0x44c0c184590662)) (q (w 0x2bdc39d87a10aa2 0x418d86e500fa 0xb9200cc01d0016 0x1c143698019005e) (w 0xd1c57d83fb0ea2 0x44c0c184590662 0x2bdc39d87a10aa2 0x418d86e500fa))) (q (q (w 0x202a00cc01d0016 0x1cec3d08019089a 0x1b9400e807d15ee 0x167a00cc0010636) (w 0x4463f829f0436 0xb940ea82e10b66 0x9fc13982710cc6 0x2bec1988183068e)) (q (w 0x20042a8800b0226 0x1d4438286d31022 0x64000881507f6 0x2342000c001102e) (w 0x132c1d6812b18ea 0x4431c8dc68023 0x33c3d382d301c2 0x30d2008c855103e)))) (q (q (q (w 0x4fc008884f0c72 0x1a0438587a7033e 0x2c21182d3019e 0x216442a881f100a) (w 0x216c000815d0002 0x29c57b40018002 0x132008c00100fa 0x4440b401984b2)) (q (w 0x1a6437286528023 0x4d200ec1a1126e 0x143418a402f8a36 0x2e42fc40358862) (w 0x1b9434c8c8d0fda 0x2fa2022c6531116 0xb6c4dc88451182 0xa04141830105f6))) (q (q (w 0x191421880350ed6 0xbc2ad80450b2e 0x7407080fd00ea 0x7600080110016) (w 0x1c940198e1d1b5d 0x740458d0b08b2 0x403e80110016 0xeac0728d68803b)) (q (w 0x26f430c86d91976 0x160400b863b051e 0x16fc00e81131a96 0x5e005800100fa) (w 0x1b0402a82850229 0x5c008870505a6 0xbe0b78074803b 0x5e00b8b130039))))) (q (q (q (q (w 0x6461b802b007d 0x1304224802f00da 0x5c008800b0002 0x44135885a8023) (w 0xcc64040178016 0x45c2978e15158e 0x4402884f10b6 0x2ac00880170016)) (q (w 0x1241fe40018022 0x4ec07d8cbd0023 0x2d9c09a873507f2 0x384074800d0fb2) (w 0x1514611400d85a6 0x5e0aa873718fe 0x67c46d88bd1162 0x26e407c883d00aa))) (q (q (w 0x1dac16986c10d46 0x5bc03a800d0e0a 0x400585970ab6 0x25c169400d902e) (w 0x29cc13280908033 0x11c17c80370b86 0x64017401d8c82 0x9f416f85e88033)) (q (w 0x12642a0823308be 0x1c143608b791c0e 0x38409a876b1372 0x4bc14a8d7a8057) (w 0x23841c5815505a2 0x22d201ac8c3116e 0xc200bc8c1002e 0xde18085ff03f6)))) (q (q (q (w 0x5e141877b002e 0xac00b80351131 0x15a409f82810506 0x1b044dc819f00aa) (w 0x1dac07c86810dde 0xb4c21187050636 0x6401785970ab6 0x661418030802f)) (q (w 0x3400080170015 0xae00f87e0802f 0xbfc42e8a750f42 0x72017c7050dde) (w 0xbc3e0401d8b02 0x207438286ef003a 0x5c006800b0002 0x200400c8182801b))) (q (q (w 0x6640d831b1022 0x156c00b881d001a 0x2c4a006c0010016 0x29d2006c00d18c6) (w 0x64409e8c7905f6 0xeb446883f107da 0x15445e88cf0996 0x3e407980e10ad2)) (q (w 0x236c0cf86ef0e16 0x108c3408c2b00ea 0x3438286c105a6 0x5e58988930002) (w 0x7607486170fbd 0x1ef2017c9510865 0x1c14377873b003a 0xb4c38588e1005e)))))) (q (q (q (q (q (w 0x147459c401d8846 0x29d41a387fd03a2 0xbe38286ef062a 0xbec16e803904f9) (w 0x22d401781348063 0xc541ab8c7f02aa 0x23043ee87bb0062 0x3cc070856911a6)) (q (w 0x67c09f80f901d2 0xa0c14284230d02 0x1c1436082d300aa 0x156c02a8283006e) (w 0x15a4169831b0ef6 0x328400e87050d82 0x1a04615807516b6 0x225a00ec5510846))) (q (q (w 0x224444c852703ea 0x3cc07c801d111a 0xb4c615819f0ad2 0x1b0421186810ab6) (w 0xc6c3bd87050da6 0x328402085511942 0x1544000800b002e 0x7640b8017801a)) (q (w 0x156c00e8ca10031 0x207400685510016 0x96a006c0170002 0x30da00bc2d301fa) (w 0x2c00680170896 0x2f645918ac08033 0x5c006401d88d2 0x318c00c40178016)))) (q (q (q (w 0x3200bc817002e 0x2082006c0170892 0x4d424085c10022 0xba2008c4c7171e) (w 0x446e3822303ae 0x215440f893701c2 0x26dc3f34011909e 0x216c00888530a46)) (q (w 0x287438384fa8023 0x1c2c3958d470326 0x216c02e8423027e 0x2c4278c950022) (w 0x6000800d100a 0x4224800d10b5 0xc241aa838e8003 0x3601986a08017))) (q (q (w 0x6a2008c08500f5 0x100c0a2401781ea 0x606380008033 0x40c00040218042) (w 0x1f7430b87ba805f 0x30fc367882c8063 0x227400e8461099e 0x12b438589b902a2)) (q (w 0x14dc211876b0346 0x19ac04582c50042 0x2e3407e8005005e 0x12d2002c0010462) (w 0x68c685808b003e 0x41188b8d01fa 0x31c0028009027e 0xba002c001021a))))) (q (q (q (q (w 0x6002800100c6 0x165b682ff0fb1 0x1ef2000c0d30001 0x26185831512d6) (w 0x765088aff0fdd 0x48c2d284f10159 0x52c18e8657005a 0x18344c08b99059a)) (q (w 0x2b4c05f80218842 0x47a017c001018e 0x8c2a583cd02b6 0x4240c4809e8067) (w 0xd6000854b004a 0xde00080db0005 0x236442d81670375 0x5d406d88171626))) (q (q (w 0x401a803700ea 0x213a017c0c7005e 0xbd201bc7cd05fe 0x2acc2d786110b0e) (w 0x24dc44940398532 0x350201fc0011922 0x1e340c280a30f96 0x10600080250a96)) (q (w 0x161448e802d1005 0x2de40a78a570756 0x94020803f02b2 0x42a580330ea6) (w 0x1f0417f8804805b 0x10601e87048067 0x21842918a750fcd 0x59c10381ac808b)))) (q (q (q (w 0x1a6437280450c0e 0x11604589b30dda 0x11e3f3838b10a5 0x371c024c52300a6) (w 0x11600080450236 0x213c447811b0081 0xb40178001008a 0x136140801a808b)) (q (w 0x2074103805b8fde 0x200440888051026 0xb40178001008a 0x69c2918046805b) (w 0xdc00089370236 0x76c0168033005a 0xdc0b1402d818e 0x1d4c0008937109e))) (q (q (w 0x46c49b402f80ea 0xde1c587e68067 0x11600080330091 0x223a023c0010549) (w 0x46c00180470082 0x1160008045109e 0x1260298523036d 0x248c3d5801f0355)) (q (w 0x12408d82ff0066 0x114035802d0002 0xb92016c1db005e 0x6fc103817701c6) (w 0x205c14080471026 0x1643f789210da6 0x204440080010e0a 0xbe40287c105fe))))))) (q (q (q (q (q (q (w 0xce04380951035 0x2e7401987491025 0x1d440b80871036 0x1f044058001005e) (w 0xd74015402f900a 0x207442e89210f42 0x20143e082ff005e 0x34c063802d03b6)) (q (w 0xd6c103801a8057 0xbe2828196805b 0xce00080e700a1 0x259423a80ed1065) (w 0x116000802b018e 0x11400080c70041 0x2e2c09b8cae8043 0x24740a68bd1077a))) (q (q (w 0x4063854b153a 0xbe0178074808f 0x1a440183c90491 0x11c0938019029a) (w 0xba00cc0010a96 0x64063802118d6 0xac22480450056 0xbe260802a8043)) (q (w 0xc72023c0010005 0x3406389811732 0x205a006c0210002 0x31ac03a885b02c6) (w 0x40638045001a 0x58a006c02b0892 0x5d400640218002 0x1162a580dc801b)))) (q (q (q (w 0x4028c2ff02c5 0x205c063885b0fb2 0x31c017805380ea 0xb4c0b1811080bb) (w 0x38d417c8001018e 0x17e06384c100ea 0xbfc42e898f0f41 0x1d4c02f87c1100a)) (q (w 0xac063805d0982 0x11fc266405d8002 0x1409f856a80bf 0x161ff81491802) (w 0x284432e8873149d 0x14399844700da 0x148c0ec40058056 0x1d4c0028a0b0896))) (q (q (w 0x12c0828d7f00be 0x3400080c707fe 0x1640b802b00ba 0x31c23f815b1a7d) (w 0x142a680530002 0x1112002c05d018e 0xa6421f404b8002 0x4002804b0a9a)) (q (w 0x1f52002c05d0056 0x3b406c40538082 0xd943ec405f88ea 0x31c001875310b6) (w 0x10fa030c05d0002 0xac00080c700be 0x4029405f80c2 0x4063807500a2))))) (q (q (q (q (w 0xbfc016892080a3 0x20443e08813103a 0x31c3a980511002 0x60429a402d8002) (w 0x1d4c016880510a6 0x31c02e800500be 0xf5c04e4005801a 0x210402c84d7062a)) (q (w 0x1f1c42f861510c2 0x1d4c010881f10aa 0x31ac006802f00ea 0x862ad80c7000a) (w 0x6c3238d2f1935 0xfec14081e30ea2 0x60c19880590636 0x20146d3881b103a))) (q (q (w 0x8440088110f82 0x14635800d0ab6 0x71a00dc001018e 0xac00280c70892) (w 0x200402681788043 0xae40280011022 0x204c40d881d040e 0x31ac00d8021100a)) (q (w 0x76c00680c7000a 0xf4447400581a6 0x360008705126e 0xe200dc0010081) (w 0x86000854b018e 0x1194011811900d1 0x8e000854b08fe 0xb63e580d51239)))) (q (q (q (w 0xb45bc814f0755 0x2a5a016c0010a96 0x2e645c8814b0b8e 0x108400280010bb6) (w 0x23d44ed402f8002 0x2c4c5a488c71856 0xbec6034039902e 0x37943038547049a)) (q (w 0x3f461585390e9e 0x224c0b388bd0072 0x440b8b13107a 0x54c08c81c48073) (w 0x40028a6108fe 0x1d407e800c807b 0x13615387a68083 0x9201fc0fd007d))) (q (q (w 0x1b82010c0010042 0x1430b8bff1c3e 0x19744b28d0a80a3 0x8400089771422) (w 0x492029c0050c2e 0x1d3c17c82331c0e 0x14c0258d0b0bba 0x407e8051040e)) (q (w 0x12e00286170042 0x4fc68680151321 0xa9c1ae870d11e2 0x215c3d38a5f0fce) (w 0x207c42a88610a46 0x185c01080010096 0xf403a802f000a 0x41c88046802b)))))) (q (q (q (q (q (w 0x1b82025c021007b 0x3400d80cb0896 0x84025807501fa 0x25da006c005005e) (w 0x1e9c0eb8d3308b6 0x1f9c0a3835d11e2 0x3442988610a46 0x40108015005e)) (q (w 0x6401a400d800a 0x6600080da802b 0x8628980010191 0x64010803910b5) (w 0x40c48075002a 0xfc42d40158b2e 0x8c03a802d008a 0x2b6a00cc0150002))) (q (q (w 0x464027402188f2 0x4530847f02a6 0xa140184023800a 0x1b8410381bb0cba) (w 0xe436786171a16 0xb6002812901fa 0x1e9c153870d1a19 0x215c64a884f0c2e)) (q (w 0x14016881f10aa 0xb40108964805b 0x5400c802300ea 0x5600685970002) (w 0x104000839108f9 0x340008015004a 0x148c01b884e8033 0x6600a801910a6)))) (q (q (q (w 0x1bb432e83011ba5 0x376c2fa879e8043 0x82011c7af085a 0xb60118079050a) (w 0xc6000809b0009 0xd600c8449008d 0x112c5088c370041 0x5400c8001004a)) (q (w 0xd403a80fd001a 0x1b3c225802c8043 0xd403a80fd0042 0x54012800d000a) (w 0xa2010c0190002 0x82405e83d30076 0x9ec34386af0e4a 0x257c0f6867110b6))) (q (q (w 0xd641aa830d0d1a 0x98449a869f068e 0x297c1428e8d11e2 0x1409486390f4e) (w 0x217c42a881f0b2e 0x148c3f3814710ae 0x66414280128053 0x6401088530052)) (q (w 0x40068015004a 0xa140178182801b 0x3400286390f42 0x4e452088168027) (w 0x207402d82f915f6 0x324440982070026 0x344008811100a 0x4b4006c0c70002))))) (q (q (q (q (w 0x343c686cf102e 0x3c0c3400d800a 0x26144f080eb000e 0x10c37340078002) (w 0x24dc16988971c8e 0x232a007c76b0cfa 0x4e00d81630602 0x1d440f1864716e5)) (q (w 0x7fc103826f0502 0x5e419883fb0636 0x2044400881d0056 0x205440d8afb100a) (w 0x40504015801a 0x866f380048033 0x9623f89650bd9 0x416640298002))) (q (q (w 0x4152801c8057 0xb600c80050c72 0xb4c03c8ddb02c5 0x4016807501fa) (w 0xf3c00c80050c72 0x1a016c0050c72 0x1e4e3802b0a26 0x3f40b188dd1bb5)) (q (w 0xae21186810002 0xbe40f88550099 0xae38280750056 0x3cc496828302ad) (w 0x1e7c373800b021e 0x10b43d187b10f6a 0x43dd87b30046 0x1dac33e831b0dca)))) (q (q (q (w 0x2372005c66512be 0x2c03c828500aa 0x108c340866512be 0xac4808029005e) (w 0xb42a680070e0a 0x1431c800d0002 0x1534003400b8042 0x1e8414281830032)) (q (w 0x3400286390016 0x342c09c8964800f 0x40b182d305f2 0x2e07e80050c2e) (w 0x1d40058b6b10b5 0x6da005c001023a 0x132417c807502c6 0x75c00f80c50896))) (q (q (w 0x14003800d0002 0xbe471a80028033 0x14fc0e980010012 0x1c00084c100ae) (w 0xe0058019000a 0x20f43d784c503d9 0x66c17e82fb117a 0x1fbc0bf868100f2)) (q (w 0x2844211818d0332 0x1d45ab824b16d6 0x314c00580190006 0x400380050bb6) (w 0xcc03781ea8007 0x40478b670062 0x185c0024009800a 0x34004800b8056)))))))) (q (q (q (q (w 0x122004c003000e 0x1c0068001001e 0xc6a08bcb01c2 0x290200fc0010982) (w 0xb4c00e80e11796 0x7c68580010006 0x112c007401d8982 0xc00e807501fa)) (q (w 0x3c2258192801f 0x1c00683fb131a 0xc00e802b0012 0x1430b80188007) (w 0x414c80248013 0x3f400d8050801f 0x1c0078075079e 0x2400680030a9a))) (q (q (w 0x66001803c801f 0x21421680fd02bd 0x1d40c6807914be 0x2400787050032) (w 0x2a004c0030002 0x15340038001011e 0x2e0018009001a 0x3600080fd0025)) (q (w 0x214c43080170021 0x3440f885510be 0x2c00c8075031a 0xe00380030012) (w 0x60008b6b102d 0x12e4685835d004d 0xa1400088130c56 0x207400a808d0f42)))) (q (w 0x140038003100a 0x473f878c8003 0x1e3436783e3000a 0x34c0638001000a) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h32 h55 h56 h59 h61 h95 h96 h97 h104 h108 h112 h114
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3961,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u23 Z924 23),Z1893,Z2969⟩,⟨⟨Z315,Z4093,Z315,Z315⟩,(R u32 (R u23 Z1184 23) 32),Z2103,Z3337⟩,⟨Z536,(R u32 Z1401 32),Z2336,Z3670⟩,⟨Z674,(R u32 Z1617 32),Z2678,Z3864⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3984,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z985 18),(R u104 (R u98 Z1942 98) 104),(R Z3013 u114 114)⟩,⟨⟨Z353,Z4119,Z353,Z353⟩,Z1256,(R u98 Z2160 98),Z3465⟩,⟨Z560,Z1447,(R u112 Z2367 112),Z3724⟩,⟨(R Z749 u31 31),(R u34 Z1726 34),(R (R Z2726 u55 55) u61 61),Z3897⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4011,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1048,(R u104 Z2041 104),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4149,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1297 18),Z2211,Z3543⟩,⟨Z619,(R u95 Z1487 95),Z2488,Z3789⟩,⟨(R u32 Z791 32),Z1781,Z2782,Z3919⟩⟩,⟨⟨⟨Z277,Z4049,Z277,Z277⟩,(R u82 Z1109 82),Z2065,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z512,Z4167,Z512,Z512⟩,(R (R Z1363 u31 31) u59 59),Z2277,Z3602⟩,⟨Z645,Z1532,(R (R Z2615 u55 55) u59 59),Z3817⟩,⟨(R u18 (R u1 Z838 1) 18),(R u104 (R u98 Z1838 98) 104),Z2932,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3967,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u23 Z936 23),(R Z1900 u97 97),Z2978⟩,⟨⟨(R u23 Z319 23),Z4103,(R u23 Z319 23),(R u23 Z319 23)⟩,(R u32 Z1199 32),(R Z2114 u97 97),Z3375⟩,⟨Z543,(R u32 Z1407 32),Z2349,Z3684⟩,⟨Z700,(R u32 Z1623 32),Z2682,Z3874⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3993,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1000 82),Z1958,Z3071⟩,⟨⟨(R Z378 u40 40),Z4123,(R Z378 u40 40),(R Z378 u40 40)⟩,Z1265,Z2170,Z3493⟩,⟨Z565,Z1464,(R u112 Z2371 112),Z3738⟩,⟨(R u95 Z756 95),(R u98 Z1739 98),Z2745,Z3902⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4015,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1070 u87 87),(R u112 (R u104 Z2045 104) 112),(R Z3198 u61 61)⟩,⟨⟨(R u65 Z447 65),Z4155,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1319 82),(R (R Z2220 u108 108) u123 123),Z3572⟩,⟨Z626,(R u32 Z1501 32),Z2513,Z3794⟩,⟨(R u112 Z807 112),Z1791,Z2789,Z3924⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4055,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1120 82),Z2076,Z3317⟩,⟨Z518,(R u95 Z1368 95),(R Z2299 u61 61),Z3616⟩,⟨Z653,Z1536,Z2623,Z3835⟩,⟨(R u82 (R u65 Z864 65) 82),Z1855,(R (R Z2938 u59 59) u61 61),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3973,(R u1 Z99 1),(R u1 Z99 1)⟩,Z963,(R u34 Z1910 34),Z2995⟩,⟨⟨Z333,Z4109,Z333,Z333⟩,Z1235,(R u34 Z2119 34),Z3415⟩,⟨Z547,Z1424,(R u112 Z2357 112),Z3703⟩,⟨Z719,(R u32 (R Z1630 u31 31) 32),(R Z2696 u114 114),Z3881⟩⟩,⟨⟨⟨Z185,Z3997,Z185,Z185⟩,Z1021,(R (R Z1979 u40 40) u55 55),(R Z3092 u59 59)⟩,⟨⟨(R u1 Z417 1),(R Z4129 u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1277,Z2177,Z3505⟩,⟨Z603,(R (R Z1473 u31 31) u61 61),(R u63 Z2394 63),Z3763⟩,⟨Z778,Z1752,(R (R Z2752 u119 119) u125 125),Z3910⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4039,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1083 18),(R u112 (R u104 Z2052 104) 112),Z3220⟩,⟨⟨Z455,Z4159,Z455,Z455⟩,(R u82 Z1329 82),Z2227,Z3578⟩,⟨Z631,Z1507,(R (R Z2539 u97 97) u114 114),Z3803⟩,⟨Z814,(R Z1796 u97 97),(R Z2802 u114 114),Z3930⟩⟩,⟨⟨⟨Z304,(R Z4061 u56 56),Z304,Z304⟩,(R u23 Z1132 23),Z2089,Z3323⟩,⟨Z522,(R u95 Z1379 95),Z2309,Z3620⟩,⟨Z658,(R Z1548 u96 96),(R (R Z2645 u119 119) u123 123),Z3841⟩,⟨(R u82 Z902 82),Z1868,Z2958,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3978,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z972 18),(R u104 (R u98 Z1932 98) 104),Z3003⟩,⟨⟨(R Z347 u87 87),Z4113,(R Z347 u87 87),(R Z347 u87 87)⟩,Z1245,(R u34 Z2137 34),Z3460⟩,⟨Z556,Z1436,Z2362,Z3718⟩,⟨Z724,(R u34 (R u1 Z1668 1) 34),Z2710,Z3885⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4006,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1032,(R u104 Z1985 104),Z3112⟩,⟨⟨(R u1 Z424 1),Z4141,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1286,(R Z2191 u59 59),Z3536⟩,⟨(R Z615 u108 108),Z1479,(R u63 Z2401 63),Z3774⟩,⟨(R u32 Z783 32),Z1768,Z2763,Z3915⟩⟩,⟨⟨⟨Z249,Z4045,Z249,Z249⟩,(R u18 Z1095 18),(R u104 Z2056 104),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z498,(R Z4163 u56 56),Z498,Z498⟩,Z1343,Z2239,Z3593⟩,⟨Z637,(R u32 Z1514 32),(R u34 (R u18 Z2561 18) 34),Z3809⟩,⟨(R Z824 u96 96),(R u34 Z1813 34),(R (R Z2907 u119 119) u128 128),(R Z3936 u56 56)⟩⟩,⟨⟨⟨(R u23 Z308 23),Z4079,(R u23 Z308 23),(R u23 Z308 23)⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),Z2096,Z3328⟩,⟨Z529,Z1394,(R (R Z2325 u111 111) u125 125),Z3639⟩,⟨Z664,(R u127 (R u95 Z1592 95) 127),Z2656,Z3854⟩,⟨(R u82 Z910 82),Z1886,(R Z2963 u125 125),(R Z3957 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3962,(R u65 Z24 65),(R u65 Z24 65)⟩,Z926,Z1894,Z2971⟩,⟨⟨(R u23 Z316 23),(R Z4095 u56 56),(R u23 Z316 23),(R u23 Z316 23)⟩,(R u32 (R u23 Z1187 23) 32),Z2106,Z3339⟩,⟨Z539,Z1403,Z2337,Z3680⟩,⟨Z675,(R u32 Z1618 32),Z2679,Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3985,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z986 18),(R u104 (R u98 Z1943 98) 104),(R Z3015 u114 114)⟩,⟨⟨Z356,(R Z4120 u56 56),Z356,Z356⟩,Z1259,(R u98 Z2161 98),Z3467⟩,⟨Z561,Z1452,(R u112 Z2368 112),Z3725⟩,⟨(R Z750 u31 31),(R u34 (R Z1729 u2 2) 34),Z2732,Z3898⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4012,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1058,(R u112 (R u104 Z2042 104) 112),(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4151,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1299 18),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3553⟩,⟨Z620,Z1490,Z2499,Z3791⟩,⟨(R u32 Z794 32),Z1782,Z2783,Z3920⟩⟩,⟨⟨⟨Z281,Z4051,Z281,Z281⟩,(R u82 Z1113 82),Z2067,(R u63 Z3265 63)⟩,⟨Z515,(R (R Z1364 u31 31) u59 59),Z2285,Z3613⟩,⟨Z648,Z1533,(R (R Z2616 u55 55) u59 59),Z3823⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1841 98),(R (R Z2933 u59 59) u61 61),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3969,(R u65 Z29 65),(R u65 Z29 65)⟩,Z941,(R Z1901 u97 97),Z2991⟩,⟨⟨(R u23 Z320 23),Z4104,(R u23 Z320 23),(R u23 Z320 23)⟩,Z1224,(R Z2115 u97 97),Z3384⟩,⟨Z544,(R u32 Z1411 32),(R Z2351 u48 48),Z3686⟩,⟨Z703,(R u32 (R Z1627 u31 31) 32),Z2690,Z3875⟩⟩,⟨⟨⟨Z172,Z3994,Z172,Z172⟩,(R u82 Z1007 82),Z1971,Z3083⟩,⟨⟨(R Z379 u40 40),Z4125,(R Z379 u40 40),(R Z379 u40 40)⟩,Z1268,Z2171,Z3495⟩,⟨Z574,(R (R Z1469 u31 31) u61 61),Z2374,Z3739⟩,⟨(R u95 Z762 95),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2747 u119 119) u125 125),Z3906⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4034,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1076,(R u112 (R u104 Z2046 104) 112),(R Z3199 u61 61)⟩,⟨⟨(R u65 Z449 65),Z4156,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1323 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3574⟩,⟨Z627,(R u32 Z1502 32),Z2525,Z3799⟩,⟨Z808,Z1792,Z2793,Z3926⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4057,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z1121 82),Z2077,Z3318⟩,⟨Z519,Z1369,(R Z2300 u61 61),Z3617⟩,⟨Z654,Z1545,(R (R Z2641 u119 119) u123 123),Z3837⟩,⟨(R u82 (R u65 Z866 65) 82),Z1860,Z2946,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3975,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z964 u87 87),(R u34 Z1911 34),Z2997⟩,⟨⟨Z335,(R Z4110 u56 56),Z335,Z335⟩,Z1236,(R u34 Z2122 34),Z3424⟩,⟨Z548,Z1428,(R u112 Z2358 112),Z3704⟩,⟨Z720,(R u32 (R Z1631 u31 31) 32),(R Z2697 u114 114),Z3882⟩⟩,⟨⟨⟨Z187,Z3998,Z187,Z187⟩,Z1023,(R (R Z1982 u40 40) u55 55),(R Z3093 u59 59)⟩,⟨⟨(R u1 Z420 1),Z4130,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1280,Z2179,Z3517⟩,⟨Z612,(R u95 Z1474 95),(R u63 Z2396 63),Z3765⟩,⟨Z779,Z1763,Z2753,Z3912⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4040,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1087 18),(R u104 Z2053 104),Z3223⟩,⟨⟨(R Z483 u2 2),Z4160,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1332 82),Z2231,Z3579⟩,⟨Z632,Z1510,(R u34 (R u18 Z2551 18) 34),Z3805⟩,⟨(R u112 Z816 112),Z1799,(R Z2804 u114 114),Z3932⟩⟩,⟨⟨⟨Z305,Z4062,Z305,Z305⟩,(R u23 Z1135 23),Z2091,Z3324⟩,⟨Z524,Z1381,Z2311,Z3632⟩,⟨Z659,(R Z1549 u96 96),(R (R Z2646 u119 119) u123 123),Z3847⟩,⟨(R u82 Z903 82),Z1874,(R (R Z2959 u123 123) u125 125),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3979,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z974 18),(R u98 Z1936 98),Z3004⟩,⟨⟨(R Z349 u87 87),Z4114,(R Z349 u87 87),(R Z349 u87 87)⟩,Z1247,(R u98 Z2148 98),Z3462⟩,⟨Z557,Z1440,Z2363,Z3719⟩,⟨Z735,(R u34 (R u1 Z1669 1) 34),(R (R Z2721 u55 55) u61 61),Z3886⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4007,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u23 Z1037 23),(R (R Z2010 u111 111) u119 119),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4143,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1288,(R Z2193 u59 59),Z3538⟩,⟨(R Z616 u108 108),Z1481,(R u63 Z2402 63),Z3784⟩,⟨(R u32 Z785 32),Z1777,(R Z2776 u56 56),Z3916⟩⟩,⟨⟨⟨Z262,(R Z4046 u56 56),Z262,Z262⟩,(R u82 Z1103 82),(R u112 (R u104 Z2057 104) 112),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z506 u66 66),(R Z4164 u56 56),(R Z506 u66 66),(R Z506 u66 66)⟩,Z1344,Z2243,Z3594⟩,⟨Z638,(R u32 Z1515 32),Z2594,Z3810⟩,⟨Z830,(R u104 (R u98 Z1826 98) 104),Z2912,Z3937⟩⟩,⟨⟨⟨Z309,Z4081,Z309,Z309⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),Z2097,Z3331⟩,⟨Z530,(R u32 Z1395 32),(R (R Z2326 u111 111) u125 125),Z3641⟩,⟨Z665,(R u127 (R u95 Z1595 95) 127),Z2657,Z3858⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1887,(R (R Z2964 u123 123) u125 125),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3964,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u23 Z934 23),Z1898,Z2972⟩,⟨⟨(R u23 Z317 23),Z4097,(R u23 Z317 23),(R u23 Z317 23)⟩,(R u32 (R u23 Z1190 23) 32),Z2109,Z3341⟩,⟨Z541,Z1404,Z2338,Z3682⟩,⟨Z694,(R u32 Z1620 32),Z2680,Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3986,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z997 82),(R u104 (R u98 Z1944 98) 104),(R Z3016 u114 114)⟩,⟨⟨Z374,Z4121,Z374,Z374⟩,Z1260,(R u98 Z2163 98),Z3488⟩,⟨Z563,Z1453,(R u112 Z2369 112),Z3733⟩,⟨Z751,(R u98 Z1735 98),Z2733,Z3899⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4013,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1059,(R u104 Z2043 104),Z3177⟩,⟨⟨(R u65 Z443 65),Z4153,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1303 18),(R (R Z2218 u108 108) u111 111),Z3559⟩,⟨Z621,(R Z1498 u125 125),Z2511,Z3792⟩,⟨Z804,Z1789,Z2787,Z3921⟩⟩,⟨⟨⟨Z287,Z4053,Z287,Z287⟩,(R u82 Z1114 82),Z2070,(R u63 (R u32 Z3268 32) 63)⟩,⟨Z516,(R (R Z1366 u31 31) u59 59),Z2291,Z3614⟩,⟨Z651,Z1534,(R (R Z2619 u55 55) u59 59),Z3830⟩,⟨(R u82 (R u65 Z859 65) 82),Z1852,(R (R Z2934 u59 59) u61 61),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3970,(R u65 Z31 65),(R u65 Z31 65)⟩,Z952,(R Z1903 u97 97),Z2992⟩,⟨⟨Z322,Z4106,Z322,Z322⟩,Z1227,(R Z2116 u97 97),Z3395⟩,⟨Z545,(R u32 Z1412 32),(R Z2355 u48 48),Z3688⟩,⟨Z704,(R u32 (R Z1628 u31 31) 32),Z2691,Z3879⟩⟩,⟨⟨⟨Z173,Z3995,Z173,Z173⟩,(R u82 Z1011 82),Z1973,Z3087⟩,⟨⟨(R u104 Z392 104),Z4127,(R u104 Z392 104),(R u104 Z392 104)⟩,Z1273,Z2172,Z3496⟩,⟨Z575,(R (R Z1470 u31 31) u61 61),Z2375,Z3745⟩,⟨(R Z772 u111 111),Z1746,(R (R Z2748 u119 119) u125 125),Z3907⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4036,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1077 18),(R u104 Z2047 104),(R Z3200 u61 61)⟩,⟨⟨(R u65 Z450 65),Z4157,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1325 82),(R (R Z2222 u111 111) u123 123),Z3575⟩,⟨Z628,(R u32 Z1503 32),(R (R Z2537 u97 97) u114 114),Z3800⟩,⟨(R u112 Z810 112),(R Z1794 u97 97),Z2794,Z3928⟩⟩,⟨⟨⟨Z300,Z4059,Z300,Z300⟩,Z1126,Z2080,Z3319⟩,⟨Z520,(R u95 Z1372 95),(R Z2302 u61 61),Z3618⟩,⟨Z656,Z1546,(R (R Z2642 u119 119) u123 123),Z3839⟩,⟨(R u18 (R Z900 u2 2) 18),Z1866,Z2947,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3976,(R u1 Z101 1),(R u1 Z101 1)⟩,Z970,(R u34 Z1922 34),Z2998⟩,⟨⟨Z341,Z4111,Z341,Z341⟩,Z1239,(R u34 Z2125 34),Z3445⟩,⟨Z551,Z1429,(R u112 Z2359 112),Z3706⟩,⟨Z721,(R u34 (R u1 Z1663 1) 34),(R Z2699 u114 114),Z3883⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4003,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u23 Z1025 23),(R (R Z1983 u40 40) u55 55),(R Z3094 u59 59)⟩,⟨⟨(R u1 Z421 1),Z4131,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1282,Z2183,Z3521⟩,⟨(R Z613 u108 108),(R u95 Z1475 95),(R u63 Z2398 63),Z3771⟩,⟨(R u32 Z780 32),Z1764,Z2761,Z3913⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4042,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1089 18),(R u112 (R u104 Z2054 104) 112),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z486,Z4161,Z486,Z486⟩,(R u82 Z1334 82),Z2232,Z3589⟩,⟨Z633,(R u32 Z1512 32),(R u34 (R u18 Z2557 18) 34),Z3806⟩,⟨(R u112 Z818 112),(R u34 Z1801 34),(R Z2805 u114 114),Z3934⟩⟩,⟨⟨⟨(R u23 Z306 23),Z4063,(R u23 Z306 23),(R u23 Z306 23)⟩,(R u23 Z1141 23),Z2093,Z3325⟩,⟨Z525,(R u95 Z1384 95),(R (R Z2323 u111 111) u125 125),Z3633⟩,⟨Z660,(R Z1550 u96 96),Z2647,Z3848⟩,⟨(R u82 Z906 82),Z1880,(R (R Z2960 u123 123) u125 125),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3980,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z981 18),(R u98 Z1937 98),Z3007⟩,⟨⟨(R Z350 u87 87),Z4116,(R Z350 u87 87),(R Z350 u87 87)⟩,Z1248,(R u98 Z2151 98),Z3463⟩,⟨Z558,(R Z1441 u96 96),Z2364,Z3721⟩,⟨(R Z747 u31 31),(R u34 Z1719 34),(R (R Z2722 u55 55) u61 61),Z3895⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4009 u56 56),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u23 Z1038 23),(R u112 (R u104 Z2039 104) 112),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z434 65),(R Z4145 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1290 18),(R Z2195 u59 59),Z3539⟩,⟨(R Z617 u108 108),(R u95 Z1484 95),(R u112 (R u104 Z2476 104) 112),Z3786⟩,⟨Z788,Z1778,(R Z2779 u56 56),Z3917⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4047,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1107 82),(R u104 Z2060 104),(R Z3229 u128 128)⟩,⟨⟨(R Z509 u66 66),Z4165,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1349,(R Z2249 u48 48),Z3595⟩,⟨Z640,(R u32 Z1516 32),Z2598,Z3813⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),Z2921,Z3938⟩⟩,⟨⟨⟨(R u23 Z310 23),Z4083,(R u23 Z310 23),(R u23 Z310 23)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2100,Z3333⟩,⟨Z531,(R u32 Z1399 32),(R (R Z2328 u111 111) u125 125),Z3644⟩,⟨Z670,(R u127 (R u95 Z1598 95) 127),(R Z2670 u56 56),Z3860⟩,⟨Z917,Z1888,Z2965,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3965,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u23 Z935 23),(R Z1899 u97 97),Z2977⟩,⟨⟨Z318,Z4101,Z318,Z318⟩,(R u32 Z1196 32),(R Z2112 u97 97),Z3357⟩,⟨Z542,(R u32 Z1406 32),Z2339,Z3683⟩,⟨Z695,(R u32 Z1621 32),Z2681,Z3873⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3991,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z998 82),(R u98 Z1948 98),(R Z3017 u114 114)⟩,⟨⟨(R Z377 u40 40),Z4122,(R Z377 u40 40),(R Z377 u40 40)⟩,Z1264,(R Z2166 u108 108),Z3491⟩,⟨Z564,Z1455,(R u112 Z2370 112),Z3735⟩,⟨(R u95 Z753 95),(R u98 Z1736 98),Z2736,Z3901⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4014,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1069,(R u104 Z2044 104),Z3195⟩,⟨⟨(R u65 Z446 65),(R Z4154 u56 56),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1316 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3560⟩,⟨Z622,Z1500,Z2512,Z3793⟩,⟨Z805,Z1790,Z2788,Z3923⟩⟩,⟨⟨⟨Z288,Z4054,Z288,Z288⟩,(R u82 Z1119 82),Z2074,(R u63 (R u32 Z3271 32) 63)⟩,⟨Z517,(R (R Z1367 u31 31) u59 59),(R Z2297 u61 61),Z3615⟩,⟨Z652,Z1535,(R (R Z2620 u55 55) u59 59),Z3833⟩,⟨(R u82 (R u65 Z862 65) 82),Z1854,(R (R Z2935 u59 59) u61 61),Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3971,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z953,Z1905,Z2994⟩,⟨⟨Z330,Z4108,Z330,Z330⟩,(R (R Z1229 u87 87) u96 96),Z2117,Z3399⟩,⟨Z546,(R u32 Z1413 32),(R u112 Z2356 112),Z3697⟩,⟨Z718,(R u32 (R Z1629 u31 31) 32),Z2692,Z3880⟩⟩,⟨⟨⟨Z184,Z3996,Z184,Z184⟩,(R u82 Z1012 82),Z1976,Z3088⟩,⟨⟨Z406,Z4128,Z406,Z406⟩,Z1274,Z2174,Z3498⟩,⟨Z597,(R (R Z1471 u31 31) u61 61),Z2380,Z3756⟩,⟨Z777,Z1751,(R (R Z2750 u119 119) u125 125),Z3908⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4038,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1081 18),(R u112 (R u104 Z2051 104) 112),(R Z3201 u61 61)⟩,⟨⟨(R u65 Z452 65),(R Z4158 u56 56),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1328 82),Z2226,Z3577⟩,⟨Z630,(R u32 Z1504 32),(R (R Z2538 u97 97) u114 114),Z3801⟩,⟨(R u112 Z812 112),(R Z1795 u97 97),Z2799,Z3929⟩⟩,⟨⟨⟨Z302,Z4060,Z302,Z302⟩,(R u23 Z1130 23),Z2086,Z3321⟩,⟨Z521,(R u95 Z1378 95),Z2307,Z3619⟩,⟨Z657,(R Z1547 u96 96),(R Z2643 u119 119),Z3840⟩,⟨(R u82 Z901 82),Z1867,Z2948,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z3977 u56 56),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z971 18),(R u34 Z1924 34),Z3001⟩,⟨⟨Z344,Z4112,Z344,Z344⟩,Z1242,(R u34 Z2134 34),Z3451⟩,⟨Z554,Z1430,Z2361,Z3716⟩,⟨Z722,(R u34 (R u1 Z1666 1) 34),Z2700,Z3884⟩⟩,⟨⟨⟨Z194,Z4005,Z194,Z194⟩,(R u23 Z1027 23),(R Z1984 u55 55),(R Z3096 u59 59)⟩,⟨⟨(R u1 Z423 1),Z4132,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1283,Z2185,Z3524⟩,⟨(R Z614 u108 108),Z1478,(R u63 Z2399 63),Z3773⟩,⟨Z782,Z1765,Z2762,(R Z3914 u56 56)⟩⟩,⟨⟨⟨Z244,Z4044,Z244,Z244⟩,(R u18 Z1094 18),(R u112 (R u104 Z2055 104) 112),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z497,(R Z4162 u56 56),Z497,Z497⟩,Z1341,Z2233,Z3591⟩,⟨Z634,(R u32 Z1513 32),(R u34 (R u18 Z2560 18) 34),Z3808⟩,⟨(R u112 Z821 112),(R u34 Z1802 34),(R u104 Z2897 104),Z3935⟩⟩,⟨⟨⟨Z307,Z4064,Z307,Z307⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),Z2094,Z3327⟩,⟨Z528,(R Z1391 u123 123),(R Z2324 u111 111),Z3635⟩,⟨Z663,(R Z1552 u96 96),Z2655,Z3849⟩,⟨(R u82 Z907 82),Z1881,(R (R Z2961 u123 123) u125 125),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3983,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z983 18),(R u98 Z1938 98),Z3010⟩,⟨⟨(R Z351 u87 87),Z4118,(R Z351 u87 87),(R Z351 u87 87)⟩,Z1251,(R u98 Z2152 98),Z3464⟩,⟨Z559,(R Z1442 u96 96),Z2365,Z3722⟩,⟨(R Z748 u31 31),(R u34 Z1724 34),(R (R Z2724 u55 55) u61 61),Z3896⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4010 u56 56),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u23 Z1039 23),(R u104 Z2040 104),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4147,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1293 18),(R Z2196 u59 59),Z3540⟩,⟨Z618,(R u95 Z1485 95),(R (R u112 (R (R Z2484 u108 108) u111 111) 112) u128 128),Z3787⟩,⟨(R u32 Z789 32),Z1780,Z2781,Z3918⟩⟩,⟨⟨⟨Z275,Z4048,Z275,Z275⟩,(R u82 Z1108 82),Z2064,(R u63 Z3235 63)⟩,⟨⟨(R Z510 u66 66),Z4166,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1355,Z2276,Z3596⟩,⟨Z643,Z1525,Z2610,Z3816⟩,⟨(R u18 (R u1 Z836 1) 18),(R u104 (R u98 Z1837 98) 104),Z2922,Z3939⟩⟩,⟨⟨⟨(R u23 Z314 23),Z4091,(R u23 Z314 23),(R u23 Z314 23)⟩,Z1182,Z2102,Z3335⟩,⟨Z532,(R u32 Z1400 32),Z2329,Z3651⟩,⟨Z671,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R Z2673 u56 56),Z3861⟩,⟨(R u23 Z922 23),Z1892,Z2966,Z3960⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
