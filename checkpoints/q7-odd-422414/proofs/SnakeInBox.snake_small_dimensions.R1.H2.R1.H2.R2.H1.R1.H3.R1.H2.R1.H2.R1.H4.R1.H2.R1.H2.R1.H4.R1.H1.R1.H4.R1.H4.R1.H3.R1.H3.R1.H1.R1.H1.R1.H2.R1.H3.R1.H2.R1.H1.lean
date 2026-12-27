import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2076594 : Store4 := (node (node (node (node (node (lf 1138823) (lf 60478508843022) (lf 1138823) (lf 1138823)) (node (lf 102814874558603) (lf 4501501009324950700106) (lf 102814874558603) (lf 102814874558603)) (node (lf 96768768688294) (lf 974903) (lf 96768768688294) (lf 96768768688294)) (node (lf 103366643761306) (lf 128653330300956) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 11476885643) (lf 16443482325) (lf 11476885643) (lf 11476885643)) (node (lf 35736342732817) (lf 139104396091597) (lf 35736342732817) (lf 35736342732817)) (node (lf 16174686353) (lf 1007723) (lf 16174686353) (lf 16174686353)) (node (lf 4362592311) (lf 138550679928886) (lf 4362592311) (lf 4362592311))) (node (node (lf 6493974569610265067656) (lf 67076383981594) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 100067236438150) (lf 132506990739664) (lf 100067236438150) (lf 100067236438150)) (node (lf 4353710854812276670486) (lf 1056879) (lf 4353710854812276670486) (lf 4353710854812276670486)) (node (lf 106115490054304) (lf 2031736) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 100615582834823) (lf 4353927054535982596134) (lf 100615582834823) (lf 100615582834823)) (node (lf 1400973) (lf 136905641320661) (lf 1400973) (lf 1400973)) (node (lf 136901614297241) (lf 95667175669776) (lf 136901614297241) (lf 136901614297241)) (lf 14027399305))) (node (node (node (lf 9597689991) (lf 132505178579089) (lf 9597689991) (lf 9597689991)) (node (lf 6936696433977169445004) (lf 129207851638955) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1450033) (lf 136904835801273) (lf 1450033) (lf 1450033)) (node (lf 68723839311931) (lf 102266258800686) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 9731940491) (lf 64877092192278) (lf 9731940491) (lf 9731940491)) (node (lf 12953329821) (lf 1135039063399416012) (lf 12953329821) (lf 12953329821)) (node (lf 63225878470707) (lf 4722929499901061333052) (lf 63225878470707) (lf 63225878470707)) (node (lf 4228309039) (lf 128655343566906) (lf 4228309039) (lf 4228309039))) (node (node (lf 12013756563) (lf 139103053717661) (lf 12013756563) (lf 12013756563)) (node (lf 58827831894059) (lf 1990771) (lf 58827831894059) (lf 58827831894059)) (node (lf 101167352135830) (lf 974911) (lf 101167352135830) (lf 101167352135830)) (node (lf 1679561) (lf 133056342933606) (lf 1679561) (lf 1679561))) (node (node (lf 31338296188951) (lf 127558852821190) (lf 31338296188951) (lf 31338296188951)) (node (lf 1941681) (lf 136355885498580) (lf 1941681) (lf 1941681)) (node (lf 136351858475160) (lf 131951059927056) (lf 136351858475160) (lf 136351858475160)) (lf 1663051))) (node (node (node (lf 13355835527) (lf 942163) (lf 13355835527) (lf 13355835527)) (node (lf 1319063) (lf 129207784521898) (lf 1319063) (lf 1319063)) (node (lf 62126769446929) (lf 136904768684216) (lf 62126769446929) (lf 62126769446929)) (node (lf 12685107357) (lf 102266795671606) (lf 12685107357) (lf 12685107357))) (node (node (lf 3154255887) (lf 8120901657) (lf 3154255887) (lf 3154255887)) (node (lf 106113677893785) (lf 7584210991) (lf 106113677893785) (lf 106113677893785)) (node (lf 133603213598867) (lf 139104664527037) (lf 133603213598867) (lf 133603213598867)) (node (lf 4722659250934311747616) (lf 138550948364346) (lf 4722659250934311747616) (lf 4722659250934311747616))) (node (node (lf 116558434312338) (lf 1859683) (lf 116558434312338) (lf 116558434312338)) (node (lf 12550758539) (lf 134706483716275) (lf 12550758539) (lf 12550758539)) (node (lf 35737953558553) (lf 8658067569) (lf 35737953558553) (lf 35737953558553)) (node (lf 1630279) (lf 133056611369066) (lf 1630279) (lf 1630279))) (node (node (lf 6789122479188201341064) (lf 1908841) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1062952877965000844) (lf 8121147495) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 4501284810151336230938) (lf 128653061865496) (lf 4501284810151336230938) (lf 4501284810151336230938)) (lf 14027432139))) (node (node (node (lf 109961364447366) (lf 16443416787) (lf 109961364447366) (lf 109961364447366)) (node (lf 1237135) (lf 132507057873101) (lf 1237135) (lf 1237135)) (node (lf 132504104607919) (lf 8389615675) (lf 132504104607919) (lf 132504104607919)) (node (lf 16980123837) (lf 128655075131446) (lf 16980123837) (lf 16980123837))) (node (node (lf 11745239183) (lf 119311240331416) (lf 11745239183) (lf 11745239183)) (node (lf 100617059360903) (lf 909415) (lf 100617059360903) (lf 100617059360903)) (node (lf 133053390676114) (lf 139104597278908) (lf 133053390676114) (lf 133053390676114)) (node (lf 106115557171377) (lf 1884262) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 10268893331) (lf 16242229475) (lf 10268893331) (lf 10268893331)) (node (lf 129204361715851) (lf 133605831098546) (lf 129204361715851) (lf 129204361715851)) (node (lf 35737953443865) (lf 8657969217) (lf 35737953443865) (lf 35737953443865)) (lf 14564270279)) (node (node (lf 3959660571) (lf 136905372803273) (lf 3959660571) (lf 3959660571)) (node (lf 4058562945784431820814) (lf 974963) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 103916399583387) (lf 100066027552796) (lf 103916399583387) (lf 103916399583387)) (lf 15906513101)))) (node (node (node (node (lf 1204359) (lf 60478508810254) (lf 1204359) (lf 1204359)) (node (lf 12550627475) (lf 4501501009324950700074) (lf 12550627475) (lf 12550627475)) (node (lf 96768768688270) (lf 4722911483303528431672) (lf 96768768688270) (lf 96768768688270)) (node (lf 102816283967642) (lf 131951865233436) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 13624369291) (lf 16443416725) (lf 13624369291) (lf 13624369291)) (node (lf 35736342700049) (lf 16980517101) (lf 35736342700049) (lf 35736342700049)) (node (lf 132504104607889) (lf 8255266875) (lf 132504104607889) (lf 132504104607889)) (node (lf 4362592303) (lf 105565599039546) (lf 4362592303) (lf 4362592303))) (node (node (lf 7674638256168252850316) (lf 67076383916058) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 126455515504774) (lf 132506990739632) (lf 126455515504774) (lf 126455515504774)) (node (lf 101717107957927) (lf 1056831) (lf 101717107957927) (lf 101717107957927)) (node (lf 106115489988768) (lf 2064508) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 12282159251) (lf 4353927054535982366758) (lf 12282159251) (lf 12282159251)) (node (lf 1941675) (lf 139104664576213) (lf 1941675) (lf 1941675)) (node (lf 136902151184537) (lf 105562780467216) (lf 136902151184537) (lf 136902151184537)) (lf 15638143177))) (node (node (node (lf 11208302727) (lf 132505178546321) (lf 11208302727) (lf 11208302727)) (node (lf 8117288054694580748428) (lf 129758144512202) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35737416622097) (lf 136905574121688) (lf 35737416622097) (lf 35737416622097)) (node (lf 68723839311901) (lf 105564793733166) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 10537279629) (lf 1777753) (lf 10537279629) (lf 10537279629)) (node (lf 10805780625) (lf 7584211051) (lf 10805780625) (lf 10805780625)) (node (lf 102816619585683) (lf 4722929499901061201980) (lf 102816619585683) (lf 102816619585683)) (node (lf 1581121) (lf 131953878499386) (lf 1581121) (lf 1581121))) (node (node (lf 14161240211) (lf 139103053652125) (lf 14161240211) (lf 14161240211)) (node (lf 12550791339) (lf 4501537042520553046098) (lf 12550791339) (lf 12550791339)) (node (lf 101167352037526) (lf 909375) (lf 101167352037526) (lf 101167352037526)) (node (lf 1745097) (lf 136354877866086) (lf 1745097) (lf 1745097))) (node (node (lf 48932092911641) (lf 127558852821158) (lf 48932092911641) (lf 48932092911641)) (node (lf 1548429) (lf 138554908754132) (lf 1548429) (lf 1548429)) (node (lf 136352328261784) (lf 136349106503696) (lf 136352328261784) (lf 136352328261784)) (lf 876619))) (node (node (node (lf 11208417415) (lf 14228807826) (lf 11208417415) (lf 11208417415)) (node (lf 1319055) (lf 1941613) (lf 1319055) (lf 1319055)) (node (lf 12953460911) (lf 8389615731) (lf 12953460911) (lf 12953460911)) (node (lf 16980091067) (lf 105565330604086) (lf 16980091067) (lf 16980091067))) (node (node (lf 9731956875) (lf 136903762026649) (lf 9731956875) (lf 9731956875)) (node (lf 19596214312) (lf 7449960551) (lf 19596214312) (lf 19596214312)) (node (lf 102266796662930) (lf 139104664395965) (lf 102266796662930) (lf 102266796662930)) (node (lf 4722659250934311682080) (lf 1572928) (lf 4722659250934311682080) (lf 4722659250934311682080))) (node (node (lf 116558702747794) (lf 63229100089443) (lf 116558702747794) (lf 116558702747794)) (node (lf 15772115115) (lf 134156727894226) (lf 15772115115) (lf 15772115115)) (node (lf 66524816023607) (lf 8658067521) (lf 66524816023607) (lf 66524816023607)) (node (lf 843847) (lf 138554169589866) (lf 843847) (lf 843847))) (node (node (lf 7969822190145161576596) (lf 66528037642343) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1433647) (lf 991351) (lf 1433647) (lf 1433647)) (node (lf 4501284810151336165402) (lf 131951596797976) (lf 4501284810151336165402) (lf 4501284810151336165402)) (lf 14832738507))) (node (node (node (lf 10403045515) (lf 14832836821) (lf 10403045515) (lf 10403045515)) (node (lf 87971266216078) (lf 16175177963) (lf 87971266216078) (lf 87971266216078)) (node (lf 132503030849681) (lf 8255332459) (lf 132503030849681) (lf 132503030849681)) (node (lf 139101174472861) (lf 131953610063926) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 11745222795) (lf 136354006204568) (lf 11745222795) (lf 11745222795)) (node (lf 127005875364007) (lf 7449927727) (lf 127005875364007) (lf 127005875364007)) (node (lf 4353710855362368127014) (lf 139104060407996) (lf 4353710855362368127014) (lf 4353710855362368127014)) (node (lf 106115557171361) (lf 1917034) (lf 106115557171361) (lf 106115557171361))) (node (node (lf 100615582834835) (lf 16242262243) (lf 100615582834835) (lf 100615582834835)) (node (lf 129205167022219) (lf 2007157) (lf 129205167022219) (lf 129205167022219)) (node (lf 66524816023577) (lf 3309861) (lf 66524816023577) (lf 66524816023577)) (lf 15638012103)) (node (node (lf 10537361555) (lf 131957033582792) (lf 10537361555) (lf 10537361555)) (node (lf 4058562945234340462606) (lf 7986896951) (lf 4058562945234340462606) (lf 4058562945234340462606)) (node (lf 102816351084699) (lf 102265050841116) (lf 102816351084699) (lf 102816351084699)) (lf 15906611405)))) (node (node (node (node (lf 1204363) (lf 1712209) (lf 1204363) (lf 1204363)) (node (lf 12550627467) (lf 4501501008774590709802) (lf 12550627467) (lf 12550627467)) (node (lf 96768768655502) (lf 4722911483302723125304) (lf 96768768655502) (lf 96768768655502)) (node (lf 1548349) (lf 138548935098396) (lf 1548349) (lf 1548349))) (node (node (lf 13624500363) (lf 64877092290630) (lf 13624500363) (lf 13624500363)) (node (lf 10805813401) (lf 16175177933) (lf 10805813401) (lf 10805813401)) (node (lf 1080969475564880016) (lf 1007675) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 4228341815) (lf 1523770) (lf 4228341815) (lf 4228341815))) (node (node (lf 12013707411) (lf 1810525) (lf 12013707411) (lf 12013707411)) (node (lf 126456052375686) (lf 132506990543024) (lf 126456052375686) (lf 126456052375686)) (node (lf 101717107957911) (lf 1007735) (lf 101717107957911) (lf 101717107957911)) (node (lf 106115221553312) (lf 128658296356966) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 12282159239) (lf 4353927053985891008550) (lf 12282159239) (lf 12282159239)) (node (lf 1548465) (lf 139104933028053) (lf 1548465) (lf 1548465)) (node (lf 105565532897432) (lf 1179664) (lf 105565532897432) (lf 105565532897432)) (lf 14564270217))) (node (node (node (lf 10134610055) (lf 114912656949392) (lf 10134610055) (lf 10134610055)) (node (lf 8117414157133615890572) (lf 129758144512170) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 62126769446959) (lf 136905574121656) (lf 62126769446959) (lf 62126769446959)) (node (lf 12953559227) (lf 1425454) (lf 12953559227) (lf 12953559227))) (node (node (lf 918820095555379338) (lf 5973385241) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12953329817) (lf 7584211047) (lf 12953329817) (lf 12953329817)) (node (lf 133603213631667) (lf 4722929499900524331068) (lf 133603213631667) (lf 133603213631667)) (node (lf 35738221944865) (lf 133053390143546) (lf 35738221944865) (lf 35738221944865))) (node (node (lf 14161436819) (lf 138553297895628) (lf 14161436819) (lf 14161436819)) (node (lf 11745452171) (lf 4501537042520552914994) (lf 11745452171) (lf 11745452171)) (node (lf 100617260679318) (lf 576527830432464958) (lf 100617260679318) (lf 100617260679318)) (node (lf 1745101) (lf 138553901154406) (lf 1745101) (lf 1745101))) (node (node (lf 101715094462613) (lf 127558852591782) (lf 101715094462613) (lf 101715094462613)) (node (lf 1941693) (lf 138555110105300) (lf 1941693) (lf 1941693)) (node (lf 1531963) (lf 105563317338136) (lf 1531963) (lf 1531963)) (lf 13691871370))) (node (node (node (lf 13356032135) (lf 14564368595) (lf 13356032135) (lf 13356032135)) (node (lf 1269911) (lf 68727060930667) (lf 1269911) (lf 1269911)) (node (lf 11879702673) (lf 8389615723) (lf 11879702673) (lf 11879702673)) (node (lf 139100906021021) (lf 1490998) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 96216999387275) (lf 136903761928345) (lf 96216999387275) (lf 96216999387275)) (node (lf 1368103) (lf 909419) (lf 1368103) (lf 1368103)) (node (lf 133053390700723) (lf 139104597410012) (lf 133053390700723) (lf 133053390700723)) (node (lf 4722659250934043246624) (lf 131954281152576) (lf 4722659250934043246624) (lf 4722659250934043246624))) (node (node (lf 1237015) (lf 133606435250403) (lf 1237015) (lf 1237015)) (node (lf 102816082649227) (lf 134156727894194) (lf 102816082649227) (lf 102816082649227)) (node (lf 66524279136281) (lf 8658034801) (lf 66524279136281) (lf 66524279136281)) (node (lf 13423403142) (lf 136355683172466) (lf 13423403142) (lf 13423403142))) (node (node (lf 7969822190145161576584) (lf 136905372803303) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4058562945784431853606) (lf 8121147447) (lf 4058562945784431853606) (lf 4058562945784431853606)) (node (lf 4501284809600976371738) (lf 136349643374616) (lf 4501284809600976371738) (lf 4501284809600976371738)) (lf 15906480331))) (node (node (node (lf 11476787339) (lf 16443449557) (lf 11476787339) (lf 11476787339)) (node (lf 1318945) (lf 16980484331) (lf 1318945) (lf 1318945)) (node (lf 12953460881) (lf 1007731) (lf 12953460881) (lf 12953460881)) (node (lf 16980091037) (lf 133053121708086) (lf 16980091037) (lf 16980091037))) (node (node (lf 11745222791) (lf 136354006106264) (lf 11745222791) (lf 11745222791)) (node (lf 127005338427527) (lf 909359) (lf 127005338427527) (lf 127005338427527)) (node (lf 4353710855362368126998) (lf 1056891) (lf 4353710855362368126998) (lf 4353710855362368126998)) (node (lf 106115288670369) (lf 1966192) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 10268893319) (lf 1892455) (lf 10268893319) (lf 10268893319)) (node (lf 1450155) (lf 68727597867123) (lf 1450155) (lf 1450155)) (node (lf 106115288719513) (lf 3293509) (lf 106115288719513) (lf 106115288719513)) (lf 14564335817)) (node (node (lf 10537361547) (lf 136355080093896) (lf 10537361547) (lf 10537361547)) (node (lf 97318524510351) (lf 974951) (lf 97318524510351) (lf 97318524510351)) (node (lf 103366643826858) (lf 1277980) (lf 103366643826858) (lf 103366643826858)) (lf 14832738445)))) (node (node (node (node (lf 9799024774) (lf 7583965201) (lf 9799024774) (lf 9799024774)) (node (lf 121506840682637) (lf 130307900334283) (lf 121506840682637) (lf 121506840682637)) (node (lf 96218677297294) (lf 136905641238713) (lf 96218677297294) (lf 96218677297294)) (node (lf 35738222026781) (lf 100067235512366) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 86321394720907) (lf 64877092290582) (lf 86321394720907) (lf 86321394720907)) (node (lf 10805813393) (lf 16980484301) (lf 10805813393) (lf 10805813393)) (node (lf 1466419) (lf 2072701) (lf 1466419) (lf 1466419)) (node (lf 4228341807) (lf 126456320278586) (lf 4228341807) (lf 4228341807))) (node (node (lf 12013723795) (lf 8389369885) (lf 12013723795) (lf 12013723795)) (node (lf 1400875) (lf 132506722107568) (lf 1400875) (lf 1400875)) (node (lf 101167352135846) (lf 1007679) (lf 101167352135846) (lf 101167352135846)) (node (lf 178126521466952) (lf 131956831289446) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 1253401) (lf 128108608643239) (lf 1253401) (lf 1253401)) (node (lf 1450125) (lf 138555110105330) (lf 1450125) (lf 1450125)) (node (lf 136352328261814) (lf 126453501706256) (lf 136352328261814) (lf 136352328261814)) (lf 15638012041))) (node (node (node (lf 11208351879) (lf 1728595) (lf 11208351879) (lf 11208351879)) (node (lf 1319067) (lf 129758144315562) (lf 1319067) (lf 1319067)) (node (lf 62125695688721) (lf 136905573990584) (lf 62125695688721) (lf 62125695688721)) (node (lf 139101174472891) (lf 131953073193006) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 1171471) (lf 5973286937) (lf 1171471) (lf 1171471)) (node (lf 12953329809) (lf 925807) (lf 12953329809) (lf 12953329809)) (node (lf 133602945163411) (lf 139104664527069) (lf 133602945163411) (lf 133602945163411)) (node (lf 4722659250934311747632) (lf 136351925076026) (lf 4722659250934311747632) (lf 4722659250934311747632))) (node (node (lf 86321931657363) (lf 121510263619740) (lf 86321931657363) (lf 86321931657363)) (node (lf 15772016811) (lf 4501537041969656250418) (lf 15772016811) (lf 15772016811)) (node (lf 1515577) (lf 8658067577) (lf 1515577) (lf 1515577)) (node (lf 14228750536) (lf 131957099724906) (lf 14228750536) (lf 14228750536))) (node (node (lf 101715094462601) (lf 127008761233574) (lf 101715094462601) (lf 101715094462601)) (node (lf 1941645) (lf 8121147507) (lf 1941645) (lf 1941645)) (node (lf 4501284810151336230954) (lf 1245208) (lf 4501284810151336230954) (lf 4501284810151336230954)) (lf 1679437))) (node (node (node (lf 109960827576454) (lf 14832804051) (lf 109960827576454) (lf 109960827576454)) (node (lf 1269903) (lf 139104396091627) (lf 1269903) (lf 1269903)) (node (lf 16174686383) (lf 1024123) (lf 16174686383) (lf 16174686383)) (node (lf 12953559197) (lf 126456051843126) (lf 12953559197) (lf 12953559197))) (node (node (lf 96216999387271) (lf 136354006204616) (lf 96216999387271) (lf 96216999387271)) (node (lf 56628540203047) (lf 7449960495) (lf 56628540203047) (lf 56628540203047)) (node (lf 133053122240658) (lf 139104597409980) (lf 133053122240658) (lf 133053122240658)) (node (lf 4722659249834531618848) (lf 133053792796736) (lf 4722659249834531618848) (lf 4722659249834531618848))) (node (node (lf 3691192343) (lf 15705358563) (lf 3691192343) (lf 3691192343)) (node (lf 129205167055019) (lf 134156727763122) (lf 129205167055019) (lf 129205167055019)) (node (lf 35737953542169) (lf 8658034753) (lf 35737953542169) (lf 35737953542169)) (node (lf 14027399367) (lf 138554706460786) (lf 14027399367) (lf 14027399367))) (node (node (lf 1269787) (lf 136904835915977) (lf 1269787) (lf 1269787)) (node (lf 4058562945784431853582) (lf 7986896999) (lf 4058562945784431853582) (lf 4058562945784431853582)) (node (lf 103916399648923) (lf 138548666662936) (lf 103916399648923) (lf 103916399648923)) (lf 14832771277))) (node (node (node (lf 13624270987) (lf 14564368533) (lf 13624270987) (lf 13624270987)) (node (lf 35736342732825) (lf 15906726093) (lf 35736342732825) (lf 35736342732825)) (node (lf 16174817457) (lf 8255332411) (lf 16174817457) (lf 16174817457)) (node (lf 4362592315) (lf 136351656640566) (lf 4362592315) (lf 4362592315))) (node (node (lf 88520417992845) (lf 67076383981642) (lf 88520417992845) (lf 88520417992845)) (node (lf 127005875298439) (lf 132506789224625) (lf 127005875298439) (lf 127005875298439)) (node (lf 4353710855362368028694) (lf 1056887) (lf 4353710855362368028694) (lf 4353710855362368028694)) (node (lf 106115490054320) (lf 1982578) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 12282175639) (lf 4353927054535982596166) (lf 12282175639) (lf 12282175639)) (node (lf 1548459) (lf 139104933028083) (lf 1548459) (lf 1548459)) (node (lf 136902151184567) (lf 3318163) (lf 136902151184567) (lf 136902151184567)) (lf 15638077641)) (node (node (lf 12550643867) (lf 136355549880520) (lf 12550643867) (lf 12550643867)) (node (lf 96218744414351) (lf 7986798647) (lf 96218744414351) (lf 96218744414351)) (node (lf 103366643826842) (lf 126454307012636) (lf 103366643826842) (lf 103366643826842)) (lf 60478508843078)))))
set_option maxRecDepth 65536 in
private def p2076594 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf661b2810f0719 0x43e08781110715 0x43c1b0810d06c5 0x4460ee81ce821f) (w 0x9921b0c10b0369 0x9cc1e04265816e 0x6841c343638772 0xc941a643db8346)) (q (w 0xab6156834c87bb 0x3d21efc0d7020d 0x4340da43e1816e 0xe0e0c3838287c7) (w 0xe421f2c1a70715 0xf2a1f3c19f0342 0xe7a1f4c2f305fa 0x3da1cfc2f30602))) (q (q (w 0x67c1c443eb8192 0x6240d743ed8346 0x9ce139830487df 0xc16081801f051d) (w 0xfc606f80e3066d 0xb5a1f9c2970581 0xec00343f585be 0x67c0d943f7870e)) (q (w 0xfee18b83b087f3 0x7121fec3530785 0x70a1ffc1c101ca 0x10060cc833b01d2) (w 0xe4a201c0bb0201 0x44c0e144058602 0x532204c199080f 0x54c1e0440b8176)))) (q (q (q (w 0xf02206c3950766 0x44c1c4440f85e6 0xcaa1c4c3910352 0x6640e144118626) (w 0x105600d81068827 0xe2a20bc2df061d 0x6841ca44198352 0xbe41db441b8766)) (q (w 0x107616f830a876f 0xf0220fc34f0781 0xa84162435586aa 0xecc1ab83c08843) (w 0x66408f81c28847 0xc8419283a8884b 0x9b605d826c884f 0xe12214c0bb020d))) (q (q (w 0x6021c2c189030e 0x9f220ac0d5082a 0x10ae16282c303be 0x5221aac3550779) (w 0x16e02d842d8256 0x10be0ee81e3058d 0x10c6011828f04b5 0x10ce1be82470785)) (q (w 0x10d606f80ed051d 0x5c2181c2310605 0x32407d44378252 0x10e610f805281f7) (w 0x1c403981e5002d 0xcb614a832c83cb 0xa4221dc0b5027d 0x6d221ec01d003e))))) (q (q (q (q (w 0xa5c146415382a6 0x11060c381b0887f 0x4ea221c221049d 0x39408144458252) (w 0x88419d444781be 0x112e02b813c8893 0x43c1c7810b06d1 0xda606480f4821f)) (q (w 0xc2a1c7c21b039d 0x49c0c1444d85d6 0xb3609482cc889f 0x41a228c27b0615) (w 0x5a40e0445381b2 0x115e096814c88ab 0x60222cc12d0305 0x884169445b831a))) (q (q (w 0xfe60c383f888bb 0xd3222fc12d05b1 0x3b419a42ef85de 0xaac14a828088c3) (w 0x9d41634281862a 0x119605881c088c7 0x119e16380e90581 0x1a234c1eb0509)) (q (w 0xd32235c0bd019a 0x15c114446d857a 0x11c6055809a88df 0x97a237c23108dd) (w 0x74c114447384e2 0x11d618c834c8453 0xd32232c19b08c9 0x74c0ff4477862e)))) (q (q (q (w 0x52400980c288f3 0x74c112447b828e 0x11862308338844b 0x9a4135801503a9) (w 0x11fe13a830a88fb 0x71a240c2df0669 0x82416241c786ba 0xc9403c824286bb)) (q (w 0xa2c01281ec8907 0x9d41604025851a 0x121e1a8834c890b 0x51a244c2fd0449) (w 0x14a245c1490026 0x6ac0874053808a 0x6ae01d8452821f 0xe221f7c19f07dd))) (q (q (w 0x6940a0438982ba 0x1236180834c88a7 0x71a059c35b0165 0xd4c1f741c786be) (w 0x86010843086b7 0x11e21afc04d0425 0xd321f7c2b303d6 0xc841a642b38566)) (q (w 0x11e60f5823e8863 0x5fa247c1fb0589 0x1172248c18301be 0x86416c445d842e) (w 0x7ac140421985aa 0x124e15a84308503 0x11fa24ac07f02fd 0x18c003449785c2)))))) (q (q (q (q (q (w 0x70a24dc0650933 0x2fc0a5449d832e 0xb5e10782d6893f 0x128609780630291) (w 0x902233c27508cd 0xc741a644a380f2 0x129e157834c894b 0xb2a254c00f000d)) (q (w 0x84411244ab85b6 0x12b618d834c844b 0x47c257c18d0385 0xb2e10882ca8963) (w 0x8fa259c29b0585 0x92c0e7423f863a 0x73411b42498492 0x12de09082c4896b))) (q (q (w 0x12e616281df0585 0x9aa25dc2550515 0x920edc26f03b6 0x12f612a84bb03e6) (w 0x60a25fc2d1066d 0x2040c044c1826e 0x34c0c0408181b6 0x51a262c18d0987)) (q (w 0x7ac10044c7825a 0x13260af81be8403 0x9ac13480150181 0x2fc09c814c802b) (w 0x9e40e740c180ca 0x9a40ec847c8997 0x8d411981ce899b 0x86c0fb81108467)))) (q (q (q (w 0x72c13c844c8223 0x13460b18310899f 0x134e14e81930675 0x4de0c08049026d) (w 0x99c0a544d582fa 0x1366095800689af 0x26a184c30909ad 0xbdc11244d780ee)) (q (w 0x4b4069817c844b 0x127e030849e89b7 0xb5226ec2a3066d 0x6fa1afc2d306be) (w 0xb9422844df831a 0x9d406144518396 0x138e14e833689c3 0x52272c29b096d))) (q (q (w 0xaca273c31102c2 0xb7420842b38636 0x13a60e5824e8823 0xe3a275c15f0381) (w 0xb84169438f83e6 0x13be10b848089db 0x70a25ac1c90969 0x4c40c144f18152)) (q (w 0x139e13a84e68263 0xc2a113c211044d 0xcda279c3350222 0x87417544f581d2) (w 0x4e227cc30d09ef 0x13ee0a3814b00c6 0x98227ec0a90381 0x3540c044ff84a2))))) (q (q (q (q (w 0x140e03d80068a03 0x60a282c0c701ed 0x954148450781ae 0x140e03e85028a13) (w 0xcb2285c0db0305 0x4340d9432d862a 0x108610484208a1b 0x143e10e821505a5)) (q (w 0x40a01bc0370209 0xafc08245118236 0x45c08142bf84ce 0x85610a82128a27) (w 0x145608280dd020d 0x1a08dc11b0209 0x146604285178106 0xa4414681f503d9))) (q (q (w 0x8ec0e5823c8a37 0x8f605781c48477 0x14760c0804902f9 0x89a28fc0e50589) (w 0x7ac121422785f2 0xa0e06482828a43 0x982291c0b501f1 0x10ec137426184e2)) (q (w 0x149607181028877 0x832293c1170855 0x11c003452983e2 0x14ae06a84c0808f) (w 0xb0a296c0bb0295 0x3241dd452f81c6 0xdf405083f88a63 0x14c629883a487f3)))) (q (q (q (w 0xce419b81fb049d 0x113e063844e8a67 0x137a29ac0b704c5 0xc407c4537823e) (w 0xcce19982ea8a73 0x14ee007801104dd 0x52c0a38065008d 0x14fe05b83b88a7b)) (q (w 0xb022a0c2a70675 0xb7c1af42c184f2 0x15160c983368a87 0xb4c0268133053a) (w 0xa422a3c2df05aa 0x11d20fac28d03ea 0x10641c9447586a2 0x14fc1ca441987b6))) (q (q (w 0x15260c5837c8a7f 0x7b22a5c29b0519 0x3b414881810046 0x4cc06981f5051a) (w 0x8e16982d5009a 0x40a121c3470485 0x12a2148c0d50076 0x6e08181010036)) (q (w 0xd1e0c680ad0385 0xe92254c15d0729 0xd1e1a384a9034a 0x6940d38113070d) (w 0x44c1a3438782ba 0x91c19d83a08953 0xa3c1cc4247848a 0x6a412181e903d6))))))) (q (q (q (q (q (q (w 0x1dc03f8379048e 0x6a406e80e90302 0xe1c1c484a9071a 0x90e0ae83470372) (w 0x6a123c0850301 0x32c1a3c1810a3a 0xcdc11082e886f3 0x2e4030814c870f)) (q (w 0xb5410c82ec8713 0xe8601e800685db 0x3341d044a98076 0x153608b8101020a) (w 0xeca2a7c4a90a29 0xf941d145518486 0x7560ed81d487cb 0x134a008c26f0022))) (q (q (w 0x4b40c9829d070e 0xe1e069819302fa 0x13522a9c0cb020d 0x112417445558326) (w 0x67c09583a485d3 0xfb2224c14d0aa2 0x11240a185510922 0x156606581828aaf)) (q (w 0xa32293c2a30a4d 0xe922adc0cf053a 0x155c2ac8551033e 0x1452224c4490286) (w 0x111c0c04557807a 0x157625485598196 0x11242a8819f074a 0x157e0d1838c8893)))) (q (q (q (w 0x112622485618aa2 0xe522b1c0cb0301 0x11262a881a10892 0xf6c1c883f70ab1) (w 0x112402f805d00b2 0x15440d081a3033e 0x90e121841a87b7 0x41a173c2e905cd)) (q (w 0xe92174c2430172 0x67c17483f78a32 0xf6c04b83db0aa2 0x32c2b042e98ac2) (w 0xf4082444985d2 0x37422483ed0172 0xfdc17485510486 0x90e2a8819f07b6))) (q (q (w 0x80a174c3ed07c9 0x6941c943db840e 0xb0a1c9c3e70746 0xf406243e5852e) (w 0x70a1f3c1030202 0x6a41ca417982f2 0x3740e143ed871a 0x154616f83368893)) (q (w 0x10e603a843900e1 0x1ca2b0c1130389 0x2c21c44b5896a 0x2142ac4439820e) (w 0x159e0c681c08acb 0x15a604180590135 0xfb2257c113095d 0x174003456b8ab2))))) (q (q (q (q (w 0x15762ae83ec80bb 0x3f60e180fd0301 0x106a16bc2db05ad 0x6a2b6c3ed0226) (w 0x106c2ae856d02f2 0x20c2b5401b87da 0x20c07e41798036 0x5e420d801b031a)) (q (w 0x4c082401b87da 0x93a023c047001a 0x88412480fd83ee 0x38c19d83f102f3) (w 0x33c2a5455d81be 0x15b60e6820c8ad7 0x15be07180e90201 0xcea2b8c2d104b1))) (q (q (w 0xb0a0bcc33702f2 0xc94251457384ea 0x15d610882ce8947 0x97a2bbc20b039d) (w 0xac41a6457985ee 0x107e20f83c28af7 0xe521fec3fd0765 0x57c1ff41a5834a)) (q (w 0x8c6118836e8afb 0x6942be857f8782 0x98a2c0c19f0766 0x67c1d9426383a6) (w 0x16160af857e8b07 0x161e0898199037d 0x24c0898447037d 0x160c2c081a50b0a)))) (q (q (q (w 0x7600e81008b03 0xe322c2c0bb0855 0xffa2c0c1a70b02 0x90c1748589815a) (w 0x90c05685608b17 0x67c0b6858b0766 0x364182419f8b02 0x7600e8104860b)) (q (w 0x1562216c0630859 0x146404d4561811e 0xadc1f545618ac2 0x16060e6823887d7) (w 0x1042199c2210665 0xd441964411869e 0xa0e1918282865b 0xbba060c0030181))) (q (q (w 0x68c07b42ef869e 0xf8e0d183e2869f 0xa0a21dc2f50875 0x142954283856e) (w 0xbbe18982ee8a57 0xaca189c2b508d1 0xd641f142b385ee 0x162e0fc820c87c7)) (q (w 0xb122c6c169037d 0x38c08045258a4a 0x16460f881ec8b1f 0x10aa2c0c5810419) (w 0x40c07184470992 0x160c0d281050176 0x69e0d3838c8b27 0xc06145938b26)))))) (q (q (q (q (q (w 0x24c0e240c38272 0x12e405d827d02be 0x37c07681010586 0x9f62c18593034a) (w 0x70a2cac1d30799 0x164c2c1827d0126 0x340a5427d834e 0x165e02582d88b27)) (q (w 0x5321edc1d307b5 0x12a42ccc063025e 0x40c0d3459b820a 0x160c0d284c901be) (w 0x160c0af81c50126 0x76c13f44c9834a 0x4bc1d041db84d6 0x5340ed80cf04b6))) (q (q (w 0x4040d284c904fa 0x1262097c105003a 0x41400e812f001a 0x166c0d2400d834a) (w 0xd241a18272825f 0x67e1dc814f033e 0x67c1e583db06d5 0xef401784c90696)) (q (w 0x414006827d0072 0x6940b6812f09f6 0xd8c13183b8801b 0x9f41a58349077a) (w 0x3405d80b50992 0x81c1b2400d834a 0x67e22e835e825f 0xc32006c00d034d)))) (q (q (q (w 0x2e400341a584ea 0x75413742078a7a 0x34089858283ab 0x89c1df400d834e) (w 0x98e0678100834f 0x3f616282e301f9 0x1372137c2a30675 0x5f2139c2a305ce)) (q (w 0x44c26f427d81c6 0xb3e12982ce84ff 0x522171c12d02f9 0x4e09684c70026) (w 0x164a173c2e7066d 0x774188400f801e 0x4b4175434983be 0xd2e072801c85d7))) (q (q (w 0xa321b1c0e905cd 0xb5c195436b81d2 0x13dc18842418482 0x32c28e42d7861a) (w 0xf2e03c81748657 0xf6e15d82b70789 0x6fa263c2750029 0xc32264c199023e)) (q (w 0x15c22944f785be 0x340d4839088a7 0x10de18f84368b07 0x4022c9c18f02f9) (w 0x13722cdc0b5018e 0x47c26482c3060e 0xea22cec2a30332 0xf2218dc31f0636))))) (q (q (q (q (w 0xbec09e42ff85fe 0xbec222459f8252 0x3423a4445801a 0x168605781c288eb) (w 0x6ba2d1c00d02e1 0xaf41c645a5821a 0x2941fc83b28b4f 0x84416643f9815a)) (q (w 0x16a6006834c859b 0x4022d5c0050265 0x81a2d6c17d0286 0xa461488207885a) (w 0x80a216c0390a21 0x15ba101c1d30572 0x3a402145af8176 0x2ec0ed40ef81de))) (q (q (w 0x36606c81028b63 0x6c2155c2ab08e9 0xd4e0c48353001a 0x84a23ac0e30ae5) (w 0x26a109c2d90432 0x127203dc05900f6 0xf9a058c1130162 0x73a10cc0ed0ae6)) (q (w 0x8241058233092e 0x65c203420b88c6 0xcec25c8248832f 0x78416342d98546) (w 0x15404d41e783ce 0xc7e18f85a8880f 0x10da046c21f0119 0xb7c19c4437801a)))) (q (q (q (w 0x16d607684808b67 0x73a2dbc1290b45 0x16e6162842f03f6 0x4a40b7c00d02dd) (w 0x3e4017809a8b77 0x50401784068b7b 0x9542a3414181f2 0x1360268132880f)) (q (w 0x16e2099c2970589 0x3a414745478436 0xa9426545b981ba 0x15da163c2c5058e) (w 0x15de16384cb8412 0xb1425c8529051d 0x16fe067829b085a 0x14b40a3801d008d))) (q (q (w 0xbc26b401d8176 0x11e00680f902e2 0xb140a3c4b902f1 0x135e08b85be82e3) (w 0xc422dfc249049d 0x17060b08277046a 0xf521a7c031069d 0x54a1eac2f305f2)) (q (w 0x38c0c045c38216 0x9022e3c0ed0b8b 0xa7c1474241862e 0x9960e98264853f) (w 0xaf42e4c5590719 0x3942b945cb869a 0x4b424845cd81da 0xf5e18e83d68b9f)))))))) (q (q (q (q (q (q (q (w 0x172a2e8c0d3053d 0x106c1fe8093011e 0xf0c18b83950602 0xe3417c846c8b97) (w 0x23c2e78559077e 0xc5c2e583fd0126 0x23c2e445cb8786 0xecc2e581a30126)) (q (w 0x137c06e845a8b93 0xf5e18b83d689bf 0xef22e4c0ad0b91 0x78c11c45cb86a2) (w 0xc36187830d0436 0x174e06581150205 0xf422eac0d30a95 0x6022ebc31d0642))) (q (q (w 0x64c13e45058a0a 0x176619083ba84fb 0x130a09bc0e3026d 0x64c2e244c38326) (w 0xd3e085834e8b8b 0x130c2edc4930775 0x172404783950602 0xb940a382c68987)) (q (w 0x17140c084dd01ba 0xecc1ac83bd0326 0x130e26185c9011e 0xd92137c19304dd) (w 0x2ac1d9840d06c2 0x130c211838d013a 0x14e608585388987 0xe341d98365057a)))) (q (q (q (w 0x244055814b016a 0xb9a2eec4c302c2 0x64c0bf812d0b8a 0x130c2e4808f0b8b) (w 0x157c1d944c38bba 0xf02261c4c30abf 0x82412745c38b86 0xa8c1378221058a)) (q (w 0x52a104c12109ba 0xc0423b426f8a46 0xc0415e84768a47 0x12322e4c3910762) (w 0xe5418c85dd857a 0x17261fe85c90786 0xe941b2810b07f1 0x14d21fcc4c3071a))) (q (q (w 0x121413883b903a6 0xefa1f9c29707e6 0x80c1dc8407086e 0xfac1dd83f3040a) (w 0xc4085818700f2 0xe541b283bd06fa 0xd041d28359014a 0xe342e483f9067e)) (q (w 0xfce05584c305d2 0xe5404e85c306c9 0x108c26182e9071a 0xfce1d980ab07e6) (w 0xaf41fcc0b50a71 0x244055814b06ca 0x130c174838d02c2 0xaf41ee443787e6))))) (q (q (q (q (w 0xe3421b840f074a 0x12da1eec4c305d2 0xfe41b244378546 0x58404880ab0296) (w 0xe341ee83410846 0x2ae1f984c305d2 0xa3c09984b90a51 0x2ac1d943dd852e)) (q (w 0x2d40a7814a8157 0xc4207cc0f9036a 0x4dc13e41b584ea 0x101c06984d4826f) (w 0xfe6009800687e7 0x1d4038821f00a5 0x184245814b0016 0x12e429482c480a7))) (q (q (w 0x1d609084b280c3 0x8cc0e782790621 0x67412585408917 0x82616c82088497) (w 0x12de14e819d0aa1 0x6b60c281ad0a09 0xd92261c4230699 0x43408583bd0416)) (q (w 0x64c104420b8212 0xbae175830e8413 0x10da282c1ed051d 0xeea0a3c2a3028e) (w 0x1334273443783d6 0x20402e809a899b 0x154202ec56900fe 0xb442714081853a)))) (q (q (q (w 0x5f40c080850a36 0x139e15e843085a3 0x1fc0428053000d 0xa641ae453580b6) (w 0x99618082648533 0x4cc14b81df02f1 0x88c039413387ca 0x584119848b061e)) (q (w 0x3d4227814080e7 0x5dc05a85bc8283 0xf220bbc1490296 0x15d2111c2fd05f2) (w 0x17040bc435d8252 0x3b416143c9890a 0x113e128826487cb 0xb52245c0df0519))) (q (q (w 0x16fa026c2d3009a 0xcdc19d84b90442 0xc2410a82d285ab 0xb7c27b84170942) (w 0x73a10ac05f02c2 0xfd41df430983ea 0x168c10b81270252 0xdf41728079066a)) (q (w 0xa8c0c2819d0aee 0x4341de8325028e 0x4241c6810b06ca 0xaf42af84c3072a) (w 0x130a0a3c38d064a 0x10840a3805f00e6 0x43408583bd06ca 0xaf42af80ab0212)))))) (q (q (q (q (q (w 0x1320a3c325071a 0xb7c15e826504a2 0x14e6236838c8843 0xaf41b44541864a) (w 0xa2c0f9833a86d3 0xa5c24580250ad3 0x96405b83690776 0x13322bac38d0772)) (q (w 0x9441ae44cd84ea 0xc941df8575099a 0xe540b684208aeb 0xa8427984848843) (w 0xee413a847f0466 0xef42ba82df0842 0xe541c6854106b2 0xe3415e855f0986))) (q (q (w 0xeea210c147064a 0x15a21b4c38d06d2 0x17341e4448b8916 0xda412c848a8793) (w 0x92402943698542 0xda427b848109c2 0x2d40e482a10792 0x5841de814b00e6)) (q (w 0x17c2a0842306b2 0x157c05581470842 0xee410a83be80a7 0xc0417e82f9072a) (w 0xd32029c053081e 0xc941c682bd0abe 0x11a039c05307fa 0x5240a58127016a)))) (q (q (q (w 0xefc02f81610416 0xbf417c83950772 0x624039840f0602 0x2ac19280530786) (w 0xd92023c38d057a 0x43408583bd0412 0x21428d40538212 0x3d40a083bb018e)) (q (w 0xee412c80b70566 0x1ce1df8301057a 0xfca0a0c3010bb5 0xe5403981410326) (w 0x51e18084e68283 0x101c011844f0771 0x50416f81470776 0x14e1ca82bd00a6))) (q (q (w 0x174403a85290909 0x11fc11a8233054a 0x11dc1e1414184ea 0xe3415e8053028f) (w 0x992029c3950602 0x13ba104c2bd04a6 0xb7c169835f0546 0xee412b8209077e)) (q (w 0xa8c2a242098776 0x824266825b05be 0x34c21f4209871a 0x2060c980808417) (w 0x96410884ab0281 0x82c1288081077e 0xff41ac83bd0412 0x157c0558053067a))))) (q (q (q (q (w 0xe541808047074a 0xaf421883ba80a7 0x64c16a40818602 0x2040a38299052e) (w 0x43408583bd06ca 0x42e18082bd0212 0x2020a0c4bf02f9 0xb42040c3950846)) (q (w 0x6bc07a8185018e 0x2dc2ee83170786 0x42c15e83b900e6 0xe342ee839480e7) (w 0xa7425e84d281eb 0x1cc07a831d077e 0x1ce1c683a5072a 0x1fc02e802f0359))) (q (q (w 0x6bc0c2818b06fa 0x20403983c302a6 0x108c1e0840d0216 0x157c055839500a6) (w 0x11c1d2838d057a 0x17617c82ce80a7 0x43406881770301 0x127c1de83f7000e)) (q (w 0x96c02e83b9099a 0x16c1c682bd0776 0xefc108831d024e 0x17c0b08149025a) (w 0x171c147405d874a 0x3c00380db003e 0x16c02e85350136 0x3e02f83a502c2)))) (q (q (q (w 0x3c20784230bb5 0x2ac2af804700a6 0xc5c207834c80b7 0x108c02d83870786) (w 0x11c1d28053001e 0x2ac1c6855f057a 0xa1c0a0400f8766 0x2b40e040478512)) (q (w 0xbec17b839680a7 0x16c17f839c80b7 0xf4202ec53900b7 0x1ce18d83ad0646) (w 0x14a02ec5d700b9 0x11a2029c3a5031e 0xee402980c904a6 0x17419e83bb077e))) (q (q (w 0x14e1c682bd001e 0x16c15e80730699 0x63c09b82e680e7 0x2ae0cc82728103) (w 0x20403980f586aa 0xe34007805302c6 0x1ce27c84d080a7 0x5fa040c0dd09a9)) (q (w 0x984039410b831a 0xefc1dc80b704a6 0x107c0b183bb072a 0x3c02d805300ba) (w 0xd8a029c38d057a 0x63c0e181c102c6 0x12b41dd405b815a 0xe5417d838d057a))))))) (q (q (q (q (q (q (w 0xcf41e5405d877e 0x58c232837d0192 0x66c13940738252 0x4dc1e5837c826f) (w 0xcf403983550192 0xef2039c3bf0252 0xf0c20f8351099a 0xe541d28073026f)) (q (w 0x96c1c6800f0776 0x4da039c05d00a6 0x14c02e807300b6 0xea2029c00f04b6) (w 0xc541d8405b8632 0x3241e7405d8646 0x12c400740738756 0x5ca09bc00f015a))) (q (q (w 0x12740c2837d00f2 0xfaa0a0c3a50386 0x42409183650062 0xe9406483230282) (w 0xd5417a846c8283 0x66407485510782 0xe9405683230826 0xc0415541478776)) (q (w 0x5041de81470786 0xe3400783a5015a 0x14e1ca83bb00a6 0xd9409780310401) (w 0x104c21283bd023a 0xf0417a84868283 0xef40c681c102c6 0x5041e183150962)))) (q (q (q (w 0xeec1c682bd001e 0x3c0568053072a 0x5060ae858880a7 0xe32029c00f00a6) (w 0x54e00d81478b06 0x90c2c4415d815a 0x3a029c00f00a6 0xc941fd417387fe)) (q (w 0x10d20cdc34d02ef 0x5ca030c29b00c2 0x26a0b9c00f015a 0xcc010804100de) (w 0x152c21581ed04aa 0xa6c06f80eb086a 0x58c09185a10532 0x1840e14021815a))) (q (q (w 0x5cc0568021023e 0x66a010c00f00a6 0x2b41cf81c30332 0xd540ae838d057a) (w 0x3c0b981630042 0x1861cf846c8067 0x7c044806d0135 0x5dc030406d80fa)) (q (w 0xe3403681ed0496 0x6f4010835502ba 0x16e407381630372 0x14c019800f02e6) (w 0xcdc0f9844280c3 0x16e4030819b0802 0xaf4029839f01d2 0x841aa815d071a))))) (q (q (q (q (w 0xcc0dc81bd02c6 0x4dc010c00f02e6 0x3c05685668067 0x148c1e140618042) (w 0x16e428d8047072a 0x34c0e1808509aa 0xaf4056818d098a 0x14c030816306aa)) (q (w 0x84007815d071a 0x3e00781410066 0xeb2010c30d0671 0x1482019c31d064a) (w 0x3f419d40478642 0x18608e85a080a7 0x1b628480e30975 0x602037c4330821))) (q (q (w 0x23c26f40fd80fe 0x16a09bc1c10247 0x16e02e83d300ba 0x13ea02ec19909c5) (w 0xf12061c47b0186 0x2fc29e414185fa 0x7e4077415d800e 0xf940e140ef8552)) (q (w 0x78400c4173823e 0x5d200cc0410086 0x29403d4043801a 0x2ae2ce80aa80f7) (w 0xc0a0bac3210625 0x68c1b0419b85e6 0x6e618e82cc835b 0xd720e0c2bd069d)))) (q (q (q (w 0xaf407b41e1863a 0x8260d181ae81ef 0x167a07dc2b701f5 0xc040dc420b801a) (w 0x78618081e08373 0xb6210ac1210aed 0x72c2b64235833a 0x1860c6806084c3)) (q (w 0xe9a132c2950775 0x1bc1e1427383a6 0xb8a037c3c1077e 0xdfa14ac18f0892) (w 0xae41e3429780f2 0x35c1a34299855e 0xa9615c83b88543 0x6fa00bc1e7002d))) (q (q (w 0xc407b41e78226 0x70c14a836281ef 0x32c0804295831e 0xd406c42a98286) (w 0x40c0708018806b 0x38626c817e81b3 0x3820bfc325075d 0xad41e240e18a02)) (q (w 0x165418c82728557 0xaae15c82aa84e7 0x60a159c0490b2d 0x94c2bc40d581aa) (w 0xb3605a8444856f 0xcb2105c0570415 0xabc1e742cf8312 0x3423b42d1856a)))))) (q (q (q (q (q (w 0x70606481c085ab 0x9360e481cb0499 0x28e1b780a306c9 0xeea16cc1f7091d) (w 0x9941de4047808e 0xdf40f5848284cb 0xad41dd41eb8776 0x7260e484e885eb)) (q (w 0xeca17bc3250b51 0x3240ba40a38146 0x5d61c183b48193 0xda17dc1a30a19) (w 0x9941e14037817a 0xbfe2e583c284cb 0x1052181c32108f1 0xaa40c143138696))) (q (q (w 0xa4608180970522 0x7fa154c11f058d 0xb1e1a081ff83d2 0x53c084801d0719) (w 0x760d982fb0362 0x4040ea80cf04b5 0x147a0d9c115006e 0xb9423f43158546)) (q (w 0xc7614d85728637 0x142a190c03b0a25 0x1f4045432d810a 0xb740cd4027804e) (w 0x66e05e856080fb 0xcda16ec08f0035 0xd641de83fd062a 0x94c16543158766)))) (q (q (q (w 0xefc06e81f50776 0xb9416f81cf04b2 0xb041dc831505b6 0xcfc19e82c5090a) (w 0xd641de83fd0846 0xb1c14741f58766 0xee410281d303d6 0xb940c983f1074a)) (q (w 0x72412781790636 0xd641de83fd0846 0x7d41d9811103ee 0xa3c0f4823e83ef) (w 0x37410883030776 0x77c27982df077e 0xfbc1dd41df8972 0x7dc2408259087e))) (q (q (w 0x17340ce855d0772 0xef40ef8179040a 0xecc1fe842306b2 0xadc1dd417983ea) (w 0xee41ee827103a6 0x3942e680df0586 0xcd41df82e50996 0x5e412284810676)) (q (w 0xef41fe84230682 0x5e61d981f506b2 0xecc1ac82a30779 0xee20bcc17907fa) (w 0x7cc0f641df844a 0x45c297851283d3 0x7de141838c83eb 0x11f2112c4a30751))))) (q (q (q (q (w 0x11041be423f84ea 0x94e0bc83b3074a 0x9614581f10049 0xd32141c11706f1) (w 0x75c134428b85fa 0x44c08241d788fa 0xade133810084d3 0xd1a058c0b1001d)) (q (w 0xb06065818d0226 0xc42163c00f0471 0x173414142cb82ca 0x105c119830c8507) (w 0x3b407482a08607 0xc5611984168543 0xc6e074855109a9 0x66c083433581ba))) (q (q (w 0xd2e0cd8104868f 0xe4215dc2bb07c1 0x41a1a7c00d0036 0x95428d40c5818a) (w 0x39406f829086a3 0xd7405c80e086bb 0xc4c070c0b90a32 0x38401e85528627)) (q (w 0x534189812b000e 0x146406a40e181c2 0x3840318065000e 0xc4c10380e1028a) (w 0x5e420d834c80c7 0x5e407a841e80cb 0x32c0c685ac81ab 0xca070c27f0226)))) (q (q (q (w 0x3d62eb83d709a6 0x7cc127819501f9 0xa7419b828f0442 0xf5c019819301a6) (w 0x1642019c0f50bae 0x65424a40f5803e 0x36e06d824681fb 0x151a0a2c21b0a65)) (q (w 0x78c17541118222 0x4b416b827b0396 0x656019834c829b 0xeca103c2f9077d) (w 0x3940c042218346 0x5e4110834c848f 0xb5e2a483b284f7 0xe3410382bd04f5))) (q (q (w 0x3440c080e50522 0x116c0968033010a 0xee2068c08501a2 0xb1410283bb07de) (w 0x171c12c814d0a96 0x574096818101ca 0xef20a6c12b01a2 0x6142e681af021a)) (q (w 0x9ec111846c84f7 0x4041c683b30442 0x3940a6814f0286 0x5e409680330302) (w 0x96428d80468287 0x10cc03b80d1025a 0x6520a6c14300fe 0x81c1c68221057a))))))))) (q (q (q (q (q (q (q (q (w 0xaf410384a4832b 0x10a40ca4259877e 0x4b40a18097029a 0x81c249414382f2) (w 0xe340bc82210776 0x4b40a180cb01a6 0x57c091857c8287 0x63409b41438286)) (q (w 0xf0c03e836e826f 0x57c20f83c1077e 0x3c0968137029e 0x23c14a407d81c2) (w 0x48c27540e18b8a 0x63403e80e102be 0x38606b828c80fb 0x6340be808f0891))) (q (q (w 0x111a03ec07d0216 0x44c0e281bf0126 0x48e05d82628217 0x1612085c15f0215) (w 0x4de134810301c6 0x2ec1dc82f10559 0x37c1e181010632 0xe9400681130332)) (q (w 0x42c1aa83c100fa 0xc94156414d877a 0xe9400683b905e2 0x24c13441958782) (w 0x5340e181950176 0x1f40898355077a 0x44c09b414d8216 0xa9409182f4826f)))) (q (q (q (w 0xa8c02984dc8247 0x107c06a8199046a 0x48c10083ba80a7 0xb140808205019e) (w 0x4dc01781130b0a 0xd3206ac10b029a 0x1f41d2800d0246 0x44c085814d00a6)) (q (w 0xee42d780d480a7 0x42c1e0805305e2 0x14e03e83a5064a 0x3561d383190799) (w 0x9ba085c11d0479 0xd941ec80910062 0x340af810b07fe 0xe341de82b1074a))) (q (q (w 0xeea08ec07d00a6 0xc421a80b501f6 0x24429483650296 0x34029838d0216) (w 0x12e4162807d074a 0x47c0e281bf01da 0xb52085c15f023a 0xe941e1840f057a)) (q (w 0x1f4029838d083e 0xcec16c820c823b 0x47415184b9058a 0x472091c11f0b42) (w 0x47608581230332 0xd541d2840f05ed 0x14c1c6811d057a 0xe92029c10b00fa))))) (q (q (q (q (w 0x14ec28a407d83d6 0x47605d810b83aa 0x6d410e842f0471 0xb7c27a4123834a) (w 0x52e1ac82fa826f 0x9a0a6c0cd0641 0x6a415d4027814e 0x3ee00680fa82bf)) (q (w 0x1292070c2a101c1 0xbf4114419585f2 0x6a60728334834b 0x3e200ec3590039) (w 0xd5c1a640f98346 0x80601d85648347 0xe3206cc11501b1 0x64c19c414b8296))) (q (q (w 0x87603c837c840f 0x8a61e182d50749 0xbf41d381c106cd 0xf6c265834d0282) (w 0xb842a583b300b6 0xb1406f81790ae2 0xe3417480ed01ca 0x14c2e6847b0186)) (q (w 0x50628782c680b7 0x70615e828b0771 0xd1406a827304bd 0x50412882bd0382) (w 0xe3402982e902f2 0xc3c2e680c304e2 0x11ec0a1827900b6 0x3b407282c30b9a)))) (q (q (q (w 0x105c088848080b7 0x39402d81930186 0x1a02dc0ed0b9a 0x4040a680b90942) (w 0x30e072805b01be 0x53408080b90931 0x35602d80e501be 0x52409580d1000d)) (q (w 0x37c08080b901aa 0x168a068c0e500b6 0x22c10183a7052e 0x10b4049820d05b2) (w 0x12e407585cd030a 0x81406f8513005e 0x3b4072805b058a 0x4e40228049024e))) (q (q (w 0x30c2eb814901a2 0x22e07a828e805f 0xbc05c803b0931 0x3b428982c50116) (w 0x39406f805b0202 0x2740d883b2805f 0x164410680010032 0x7340e5805302f2)) (q (w 0x53c075818501ea 0x3d4289838d0442 0x3b414780e5058a 0x14c017816101be) (w 0xd442d582ec8003 0x16c406780e10ab6 0x40a00cc2550ad6 0xf9a017c43d06d6)))))) (q (q (q (q (q (w 0xbc28d403b819e 0x16e17f85da805f 0xd2045c5b50b65 0x240824035822a) (w 0x62c1d840098016 0xd92005c38506f6 0x2861be83b30142 0x109c14e84350aa1)) (q (w 0x3a05cc03302ee 0x58407280c387ce 0x95414481f3062a 0x67c21382870aa2) (w 0xcc0bb80b905be 0x594000845081a3 0x9540ce8199049e 0x93a000c2df061a))) (q (q (w 0x344000821b096e 0x7cc21382870aa2 0x5dc16f819f0172 0xcc0bb808b0066) (w 0x2e619283a48003 0x7a2068c00102fd 0x15c0d240d5803e 0x3ae16484ce81c3)) (q (w 0x3b62b981f908c5 0xdf207ac35b0749 0xdbc1d9809f813e 0x4e615e82ee8223) (w 0x1420a0c2df0605 0x12c2e74005800a 0x12e096845f0426 0x76a028c29b051d)))) (q (q (q (w 0x24c2ac4143817a 0x24c04883468293 0x96c08e417f81ae 0x7062ab80068317) (w 0xe920e5c2550239 0x18c16e41e9801a 0x7e40a4801a83f3 0x157c00683a500c6)) (q (w 0x18c02983ec80c7 0x7e606f82188293 0x18c0a482c103d1 0x32c14183e680c7) (w 0x52405681688293 0x52602984b104fe 0x1f2101c0cb07cd 0x52419380a90866))) (q (q (w 0x9d41f381f90892 0xf4083407d80a6 0x4640a441f9817a 0x119c13a81d68293) (w 0x83602f852c840b 0x2ec08080e502f9 0xf7c09584a88427 0x84e06b82130176)) (q (w 0xed41df82af063d 0x5e40678101022e 0xedc10983a30176 0x72c029838b00a6) (w 0xeca0e5c0530716 0x2dc07d421380a6 0x11142cd816e81f7 0xb2c2bf42358252))))) (q (q (q (q (w 0x1401342398456 0x9c10f8004847b 0x44c0c78378800b 0xe341f68258804f) (w 0xef41ec80f6843f 0xd0c07bc38d06ca 0x2ac0138061043e 0x1860298555018e)) (q (w 0xfc406e82df0b19 0x1152055c18f00a6 0x63c02981c30352 0x9e013800e8353) (w 0x2ac22d808f0351 0x69a013c061004e 0x5e2030c36f00ae 0xc6c0e140ab8962))) (q (q (w 0x2ac17f8355031e 0x31c0bc80530a62 0x5e401382fe8157 0x23c22d8178831f) (w 0x2ae0558531018e 0xe520c6c18d02f1 0x5e20d3c17900a6 0x87e17f81a9823e)) (q (w 0x4dc0bc80530101 0x14c1aa8137026a 0x20610f81a902f2 0xcfc056844b06dd) (w 0x14c0a783950686 0x6fc0e1812702f2 0xe92040c08102f2 0x173420f413582de)))) (q (q (q (w 0x49c19e813482df 0x2ac040818d030a 0xeec01880fa8103 0x2bc1b283a5034e) (w 0x16ea07dc18d02f2 0xc1c1f24135867a 0x7140bc8053009a 0xefc12e8257083e)) (q (w 0x6341d280fb026a 0x2ac0d38179030a 0x5bc1dc40fb81ca 0x10dc14240fb81f6) (w 0x4d61dd8341067a 0xdbc09f8057034d 0x70c0df80ad029e 0xd0c19f80b7023e))) (q (q (w 0x3ee07d8179034e 0xee426382510269 0x2ac079805301f6 0x109207dc179083e) (w 0x5e209ac179015a 0x9c0bc416f8332 0x132409a8168831b 0x5e407d859d00a6)) (q (w 0x4d606e859281f7 0x13f20b4c137077d 0xdf427a8179060e 0x20409a83a500f2) (w 0xee400a804302f2 0xcf41d2812902be 0xefc08480ab00a6 0x20409a813704b6))))))) (q (q (q (q (q (q (w 0x10a055c17901e6 0x85c299404380f2 0xefc16f83f50b66 0xe940bc80a90416) (w 0x53c0b1836f031a 0x5e405581c3037e 0x5e402983950102 0x3ec1aa81790332)) (q (w 0xe9203cc0fb05fe 0xb8429b83bf0372 0x69c13c8307039e 0x12ca040c17905b6) (w 0x204055c179023e 0x10d40df408180f2 0x2ac154830703e2 0x2040e68179023e))) (q (q (w 0x114c1b7408180f2 0xefc094830f0466 0x204029833f0046 0xe940d383b9016e) (w 0x37c14781f10a6e 0xa6c1628573037e 0x13fc0bc811f00f2 0x2ac1388341067e)) (q (w 0x47c2b983b9016e 0x5e40d380790536 0xd0419f84fe81f7 0xe9422283be826b) (w 0x53c09a85d50046 0x9c41dc80b701f6 0x47c14d80ab0ae6 0x5e402981a70102)))) (q (q (q (w 0x6e41df408180f2 0xe5402e82db05be 0x9c1d2805300f2 0x206040817905fe) (w 0xd540b7811f0265 0x20420f817900f2 0xd5408c817080f3 0xa8c0bc8079071a)) (q (w 0x44c278408186aa 0x2ae0bc8079071a 0x53c1ca82cd0201 0xe3408980530b0e) (w 0xe941df817900f2 0x107415b8256816f 0x1e41c68053009a 0x16cc0a282df02f2))) (q (q (w 0x20405580b705be 0x5e403c838d0226 0xdf419e8042809b 0x14c1ca81290156) (w 0x38c2a883bf02f2 0x2041d2804d018e 0x5e4040859d031e 0xfc0f9802c8087)) (q (w 0xc14147833b010e 0x33c14e810301e2 0xe3402184090226 0x5e40cc817900f2) (w 0x87a01fc41f005b 0xb417f4043805a 0x14c10c81c2809b 0x134021803f02f2))))) (q (q (q (q (w 0x40c0498079071a 0x10e03c838d0086 0x33c161807d0785 0x5e4026811901c6) (w 0xfc0168079071a 0xfe1a6802d8086 0x124a021c131077d 0xb423b404d805a)) (q (w 0x1f6109840480f3 0x22a017c0cf005d 0x592040c2df033e 0xa9c1bc8141001e) (w 0x64c103833701d2 0x15c1b74087804e 0x2de03f84908157 0x96a063c02d0b49))) (q (q (w 0x3ee11f85730536 0x98a098c02d094d 0xb418f4135822e 0x5161808394826f) (w 0xefa0afc2d3077d 0xb2412d416f84aa 0x5e601681b682e3 0xefa0c6c02d035d)) (q (w 0xb4194418f85be 0x4b609683be834f 0x6c20d4c2e1077d 0xb2422641af805a) (w 0x6de22b83be8363 0xefa0dcc02d0919 0x12841df41c3892e 0x73601685a8838b)))) (q (q (q (w 0x3020f8c45d077d 0x8c1df40c18592 0x81e164852a8047 0x822105c2c90665) (w 0x4c1df4209805a 0x85e17183be8027 0xb9a10cc551077d 0x13dc1df421f8592)) (q (w 0x8fe26d83be8467 0xefa12ac5b3077d 0x9041df425b882e 0xfe41df4241805a) (w 0x6b601681ac84bb 0x135212fc2c907a9 0xb2411142638592 0x1b603683be8447))) (q (q (w 0xefa037c2c900dd 0x12dc1df42698566 0x9c601682d484df 0xefa0cac02d0329) (w 0xb407c427388b2 0x9e62a183be81f3 0xefa0d9c2c90365 0xb24019419f833e)) (q (w 0x9ee2e783be8067 0x96213fc2c90981 0x8a212cc2c9005a 0x13b41df4229805a) (w 0x22e04583be8507 0xefa00cc019077d 0xb240c541418282 0xb6016857a8317)))))) (q (q (q (q (q (w 0xefa025c04b077d 0xb2403042858b32 0x20604083be80c3 0x3ea043c087077d) (w 0x7c1d040fb8592 0x33c083856f051e 0x2840bc401f8176 0x11404980890016)) (q (w 0x39c00f832b0092 0x404084811501ca 0x2ec02980cf020e 0x14b40a780f30396) (w 0x7e0ba83aa8017 0x1412024c2bd007d 0x226125829d019e 0x4ac04185070bb1))) (q (q (w 0xbf41dc40e78002 0xfdc095849082eb 0xa12095c003074a 0x5d60ba80bb05f2) (w 0xbd405d81350779 0x5d40e682a5055e 0xeea073c0e70256 0x4d6031812b809a)) (q (w 0x5d61de82af0451 0xfa0bcc1a10765 0xbe402641a18066 0x340658390809b) (w 0x16da0e5c399009a 0x44412941cd830e 0xa1e17c81308497 0x94a09bc2f9026d)))) (q (q (q (w 0x9641c64253881a 0x126024838c84b3 0x16a144c1310779 0xc34230405b80c6) (w 0xa360a382588517 0x6ec19b80e30206 0x9c029828b037a 0x3c4067828c8523)) (q (w 0x93c23e81fd02e2 0x5c20e4c1c9065e 0x38c0818015053a 0x6ec18381c90676) (w 0xb940138053037a 0x3a40df41bb8522 0x66419d41bd8662 0x1cc07b4199837a))) (q (q (w 0x51c1c6828f005a 0x6fc0f9811301ba 0x6f40cc820b049e 0x167414882e50376) (w 0x2bc02982f90066 0x9c0548093015a 0x186030839480e7 0x3de2bf80a980a6)) (q (w 0x5d2039c0ad00e6 0x47c07d411385f2 0x131409a40eb81d6 0x162a07dc2f90226) (w 0x3ac08f82c303ba 0x2bc07d827508ce 0x182039c073011e 0x14c05680730afe))))) (q (q (q (q (w 0x3ac160811280e7 0x3dc12c80a90456 0x2be00d81e88153 0x84402682250701) (w 0x10cc054800f095e 0x1360298073015e 0x5d407bc4d7001d 0x2a400784af009a)) (q (w 0x14c03980af05f2 0x2a60398197009b 0xdd207dc057044d 0xe52089c3770272) (w 0x3ee2bf811301f6 0x8ac075802d0779 0x3ec1ca8057044e 0x134054838d0162))) (q (q (w 0x1cc057803305f2 0x134058836f00a6 0xaf4204838c805b 0x1360ca8073005a) (w 0xb4026840902a5 0xef2016c05300e6 0x2c0b8404d89ae 0x17c05d840b03aa)) (q (w 0x17e1ca800f0182 0x1ce157804d05e9 0x78405a82510215 0x53c02f81290276) (w 0xdbc007800d05f2 0x135c1b9405f874a 0xad4157838d06e2 0x5c40eb40a9857a)))) (q (q (q (w 0x2be13a813308c6 0xbe401980a9007d 0xc1404440b1801a 0xabc168801f053a) (w 0x440678170803f 0x652008c1050202 0x3c006802d003e 0xabc222839a803f)) (q (w 0x16e40b84089826e 0x2d4083826b01aa 0xcdc19d83070112 0x7c06e800f01d2) (w 0x7e0c2814f02c2 0x4dc157818d0769 0x226006802d0212 0x7c04482350729))) (q (q (w 0x584007814f0066 0x2262e680ae803f 0x2c4007801f022e 0x87a00fc05f074a) (w 0xb40b385af01ca 0x2ec00840af801e 0x3c01681670163 0x68c1ba40af815e)) (q (w 0x7c057836d0152 0x3417c802d0066 0x10a200fc05f074a 0x98a02fc40b02f6) (w 0x17c065810301ca 0x17e0078095012e 0x4405a813b0729 0x604121814f01ca)))))))) (q (q (q (q (q (q (q (w 0x17c0078183024e 0x394201401185f2 0x3c0c080110153 0x4600780cb00be) (w 0x36c069859100a1 0x119c10285cd02e2 0x7c008836e80a3 0x7e02883bc8023)) (q (w 0xbe4016803300c9 0x7c157800f041a 0x1460428206803f 0xe00180bd0a99) (w 0x124413f804500e1 0x5c04b80930132 0x32c08b842d0a26 0x5e007820d0006))) (q (q (w 0x50c05e83df02e1 0x24c25a403d807a 0x11421a855903da 0x20c02c851d0306) (w 0x11600780d7000e 0x6440c2819300dd 0x156400780ff0a3a 0x5c40ed80070106)) (q (w 0x7c00b803d008a 0xdbc007820d00a2 0x1cc00740178022 0xe4c17c8033007e) (w 0x19c00b8011041a 0x11c2008c02d001e 0x7341be40178072 0x8741d983a5072a)))) (q (q (q (w 0x8dc07681ce803f 0xcc00f83a4807b 0x15fc13a8238803f 0x6c2022c0610512) (w 0x9d423182610112 0x4c4058855e80a3 0xbe42bf8051077a 0x196058838c80bf)) (q (w 0xd941e0815b0359 0x19e10980a306de 0xd9402a803101f1 0x3cc08782bd044e) (w 0x1bc028806680df 0xcc02f82130146 0x146016801100ca 0x6c04980910695))) (q (q (w 0x4401980450726 0x6e02882f9005a 0xe541b281510359 0xe3405183b306de) (w 0xb400880510036 0x6c11580608037 0x98401e40458022 0xe3201ec42f08c6)) (q (w 0x84c01e80b100de 0x6c115823b008a 0x6e01680110146 0xc4113805501f1) (w 0xecc1b28061057a 0x6b41d940318146 0x15fc1b281b5029e 0x3cc09280310456))))) (q (q (q (q (w 0x42401680110146 0xa1c1de40318036 0xe3400d8033022e 0x35419d40318062) (w 0x16bc07285b90016 0x126c20580dd0852 0x6c0c580bb0356 0x2e01680310abe)) (q (w 0x5fc0cd81cb020d 0xe4c1a780930122 0x5e4110800b071a 0x454005c02d0062) (w 0xe42e9801e8037 0x29c281809a803f 0x6c01b801f0072 0x36200fc00b005a))) (q (q (w 0x7c048801b006e 0x4600580110072 0xb400884190091 0x48a008c03305f2) (w 0x2ec0d9401b8242 0x964005c0110016 0x44005855e8023 0xbd401f400b805a)) (q (w 0x461ca8301001a 0x7e21383a500a6 0x7a016c0530289 0xc6016805b0292) (w 0x7e0188027003d 0x6e41ca826d03ed 0x9e40e7825103b2 0xeec0c7830b0436)))) (q (q (q (w 0x7ec149800d0bb2 0x52a013c2550432 0xecc088858f030e 0xdf41d2805302c2) (w 0xc40dc83948063 0x73c0a081f104ce 0x9dc1de81690492 0x342ec802704ea)) (q (w 0x95410c81fb074a 0xc8c008400d85ea 0xcb412b40118776 0x714025812d04ba) (w 0xe5407083b8804f 0x9dc06983088063 0x5bc01180150352 0x2c142854e802b))) (q (q (w 0xe3c14f40238176 0xfc40a0825703c6 0x22c0cf823304b6 0x18c01f4037831e) (w 0xba022c2ab007b 0x4bc0ff402f82de 0xa9401d81150b72 0xee01783b903a6)) (q (w 0x132024c25108e5 0x45c292404d8076 0xc04026812a80a3 0xfa026c063072a) (w 0x18c03c4055854a 0x2c019805480b7 0x18c1ca8301009a 0xc0429f813e8067)))))) (q (q (q (q (q (w 0xdbc02b83b302a2 0xf0a02ac063072a 0x34418b809f01fa 0x18c0a8803f07c6) (w 0x9d41de813d024e 0x54402b80550596 0xe541d9836f0602 0x8c41c682bd0456)) (q (w 0x18c019800f0afe 0xfe03f85628067 0x90202ac1ef039d 0x8fc248818500ee) (w 0x18c0dc405f825a 0x19605d828480c3 0x10ea033c063035d 0x18c00e406f80c6))) (q (q (w 0x1c603180c6803b 0x92a039c0630341 0x18c129407980c6 0x216179846e80c7) (w 0x19a017c00b005d 0x3bc0784067829e 0x53408a80350052 0xbf401e4029819a)) (q (w 0x22606e8246806b 0x15bc1f880a9066d 0x2e401e40918176 0x26e168803c8133) (w 0x85a04fc1d10109 0xcdc04380a781c6 0x2c11140878326 0x63c04340a980e6)))) (q (q (q (w 0x244064838c815f 0xbf41dc816f0776 0x22c0c7819f04a2 0xf4048c0a90afe) (w 0x2c62bf83a50002 0x9dc0d48055038d 0x55c188830f0166 0xee41a9814f02b2)) (q (w 0xe94116822f05fa 0x2a402983b30456 0x2c41e1857f06de 0x1562bf8001007a) (w 0x460c7805d0021 0xcc00882710785 0x154008c3950602 0xce2bf80a9074a))) (q (q (w 0x1560c9827d0431 0xfdc04a80bf036d 0x4c16b806680bb 0x1541e183f700fe) (w 0x14c09683b30922 0xcc0b6857f0152 0xf0c18b80608027 0xcc0098395015e)) (q (w 0x702009c0a90afe 0x12a405d84470052 0x70c10a402981ce 0xe34104810d077a) (w 0xee41e181890052 0x1ac04e82fd0122 0x28c1d983a506de 0x14c2bf80a90456))))) (q (q (q (q (w 0x2402040338026 0x2607384a901b2 0x15fc00080330079 0x15fc05483a50022) (w 0x4b405b81108023 0x1841ca403380a6 0xf0c18b80330083 0x2a42bf8011015e)) (q (w 0x2c15240118026 0xeec08b831c8027 0xad41de838d0772 0x15fc15782bd0572) (w 0x97c03940118022 0x4400581de8067 0xce009803280ab 0x14c0b7816b004d))) (q (q (w 0x103c04c40278096 0xf2013c033004e 0x9e20780270bb2 0xa9417a80190b4d) (w 0x9ea013c0270066 0x5bc037406180fe 0x19c0e983b880cf 0x5542ec808503a2)) (q (w 0x27c033406b80ae 0x15c035803d054a 0xf417a839502aa 0xcc1e0839500d6) (w 0x9e1b78027073e 0x6c0da83490b01 0x2a200dc02708ce 0x62400e40138026)))) (q (q (q (w 0x340ce81ea803b 0x914043816f074a 0x9c0c7808b0102 0xe9400e83bc801b) (w 0xf0c0b7804b040a 0x5f406e85728067 0xd4c1d2812d014e 0x9c00d85cd029e)) (q (w 0x7600e83a480af 0x5b4096805d0921 0xf0c02b83bd003a 0x17603e8013001a) (w 0x19e013818f0515 0x176180805d0729 0x7414082510095 0xcc1dd8057077a))) (q (q (w 0x9c109800d0786 0xce02d83c2803b 0x17400e816500ce 0x4742d3401d8026) (w 0x15c0b782f480af 0xaf4017838c80af 0x6c02ec2d100b7 0x4c00e805702ca)) (q (w 0x95c13780788037 0xdc0cf8087029e 0x76013818f0116 0x17c11f81910865) (w 0xee417e8228806f 0xdc12b4057803a 0x741e180570096 0xc202bc01b0026))))))) (q (q (q (q (q (w 0x15c00d80318022 0x23200dc01b054a 0x8542e681c30436 0x7cc0e740578056) (w 0x8f202fc24d03e2 0x714187815d0352 0x140ae4067804e 0x1c2002c1c500ce)) (q (w 0x17c002c005029e 0x4741d2838d0312 0x84c0b7806d0096 0x15c1de800d0786) (w 0x9c04e80a30222 0x84c16783a480bf 0x91400240678786 0xa40338189071a))) (q (q (w 0x17c1dd8061074a 0x341e18057077a 0x28c013809d0426 0x82002c01b0222) (w 0xcc013818f033a 0x141ca830102ca 0x1600d800b0222 0x16002805b05e9)) (q (w 0xa6c03a80490049 0xe3408683bd09ca 0xdc07a81090012 0x69a004c3c3004e) (w 0xb6c10a818904ca 0x12c0af8283074a 0x1224107800904ae 0x74c18b81a500d2)))) (q (q (q (w 0x741dc83c305fa 0x27400882130056 0x15408880a3000a 0xee2004c0270036) (w 0x241ca80ab034a 0x1415280050022 0x40178014800b 0xb401e800b0bb2)) (q (w 0x260028053004e 0x2e00280530061 0x144c1c640098012 0x5cc23a8093057a) (w 0x9c02e8275023e 0xdbc0058009000a 0x2608b8202800b 0x37c215816303cd))) (q (q (w 0x46402980c301c6 0x1532005c005001e 0x3600980bb00ca 0x46002800f00c6) (w 0xafc02c8269002d 0x46c02881f508d6 0x4405080390a22 0x460098005001e)) (q (w 0x1ec027803903c9 0xc0a6800700b2 0x3400880a502ce 0x26a001c005001e) (w 0x4c00c4011884e 0x8c1cf8011002b 0xe002800f0006 0xfa402280f70009))))) (q (q (q (w 0x149c0bb40118006 0xc002800f0022 0x4414c80988023 0x7a001c00307d2) (w 0x14001800f002a 0x2c20481748023 0x14c056839f0022 0xe002800f0006)) (q (w 0x14007800d0099 0x584106400b8026 0xbc1688040801b 0x14007800b001a) (w 0xee2005c0030002 0x400582a5006a 0x20c02140018006 0x4c06581f9000e))) (q (q (w 0x4002800f0402 0x1e00980ae8007 0x9ca005c191007d 0x1409683890a2e) (w 0x10e4062400d8026 0x20c04b8095011e 0x340b383e70112 0x4610080050196)) (q (w 0xef403b803b008d 0x1c00480890866 0x44065800d07ce 0x400182010026) (w 0x3c0058005001e 0x41608001000a 0x5001e 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2076594 : (runProg 5 (evenMask 217) (s2076594,get4 s2076594 0) p2076594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h48 h79 h84 h86 h90 h95 h109 h111 h123 h128 h184
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u43 := (R (R (R Z4115 u48 48) u107 107) u112 112)
  have u45 := (R (R (R Z4124 u48 48) u109 109) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have good : Claims4 f s2076594 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R (R u39 Z1982 39) u47 47) u167 167),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z652,(R Z2721 u181 181),Z652,Z652⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 (R u43 Z3037 43) 63),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3956,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z2160 98),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z791,Z2793,Z791,Z791⟩,⟨(R u86 Z1224 86),(R u63 (R u45 Z3138 45) 63),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u63 Z1560 63),Z4049,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨Z400,(R (R (R u45 Z2299 45) u47 47) u173 173),Z400,Z400⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z2906 u119 119) u128 128),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z1367 u155 155),(R u63 Z3234 63),(R Z1367 u155 155),(R Z1367 u155 155)⟩,⟨(R (R Z1655 u95 95) u128 128),(R (R Z4139 u48 48) u112 112),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨Z546,(R Z2616 u179 179),Z546,Z546⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2994,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z1430,Z3900,Z1430,Z1430⟩,(R u98 Z1838 98)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2053,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z718,Z2745,Z718,Z718⟩,⟨Z1182,Z3117,Z1182,Z1182⟩,⟨Z1504,Z4018,Z1504,Z1504⟩⟩,⟨⟨(R u86 Z276 86),(R (R (R u43 Z2195 43) u47 47) u171 171),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u79 Z806 79),(R Z2800 u114 114),(R u79 Z806 79),(R u79 Z806 79)⟩,⟨Z1248,(R Z3199 u190 190),Z1248,Z1248⟩,⟨(R u63 Z1571 63),Z4060,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨(R u65 Z449 65),Z2374,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1038,Z2912,Z1038,Z1038⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z3243 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1735 98),Z4155,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z571,(R (R Z2641 u119 119) u123 123),Z571,Z571⟩,⟨(R u86 (R u82 Z1115 82) 86),(R (R Z3015 u90 90) u114 114),(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨(R (R Z1444 u84 84) u90 90),Z3914,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,Z1852⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u45 (R u43 Z2076 43) 45),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u111 (R u79 Z757 79) 111),(R (R Z2752 u119 119) u125 125),(R u111 (R u79 Z757 79) 111),(R u111 (R u79 Z757 79) 111)⟩,⟨Z1202,(R (R Z3122 u123 123) u128 128),Z1202,Z1202⟩,⟨(R u86 Z1534 86),Z4034,(R u86 Z1534 86),(R u86 Z1534 86)⟩⟩,⟨⟨(R u39 Z310 39),(R u43 Z2233 43),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z815,(R u63 Z2815 63),Z815,Z815⟩,⟨Z1280,Z3221,Z1280,Z1280⟩,⟨(R Z1629 u160 160),Z4064,(R Z1629 u160 160),(R Z1629 u160 160)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z2488,(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨(R u86 Z1057 86),Z2947,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1400,(R u63 Z3266 63),Z1400,Z1400⟩,⟨Z1746,Z4159,Z1746,Z1746⟩⟩,⟨⟨Z612,Z2647,Z612,Z612⟩,⟨(R u86 Z1126 86),(R u63 Z3023 63),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R Z1470 u157 157),Z3935,(R Z1470 u157 157),(R Z1470 u157 157)⟩,(R u98 Z1932 98)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R u98 Z2151 98),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨(R u111 (R u79 Z768 79) 111),Z2782,(R u111 (R u79 Z768 79) 111),(R u111 (R u79 Z768 79) 111)⟩,⟨Z1217,(R u63 Z3128 63),Z1217,Z1217⟩,⟨(R u86 Z1541 86),Z4045,(R u86 Z1541 86),(R u86 Z1541 86)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z2271 u107 107) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z960,(R u63 (R u39 Z2823 39) 63),Z960,Z960⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z3226 u125 125) u128 128),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z1643,(R (R Z4135 u48 48) u112 112),Z1643,Z1643⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1065,(R (R Z2964 u123 123) u125 125),Z1065,Z1065⟩,⟨Z1411,(R u63 Z3273 63),Z1411,Z1411⟩,(R u98 Z1827 98)⟩,⟨⟨(R u45 Z628 45),Z2690,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1154 u151 151),(R u63 (R u43 Z3030 43) 63),(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨Z1481,Z3944,Z1481,Z1481⟩,(R u98 Z1943 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R u39 Z1983 39) u47 47) u167 167),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z656 79),(R Z2722 u181 181),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z3094 u188 188),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3957,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z2163 98),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z794,(R u86 Z2794 86),Z794,Z794⟩,⟨Z1228,(R u63 Z3139 63),Z1228,Z1228⟩,⟨(R u63 Z1562 63),Z4050,(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨Z403,(R (R (R u45 Z2300 45) u47 47) u173 173),Z403,Z403⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z2907 u119 119) u128 128),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1369,(R u63 Z3236 63),Z1369,Z1369⟩,⟨(R (R Z1656 u95 95) u128 128),(R (R Z4140 u48 48) u112 112),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z550 79),(R Z2619 u179 179),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2997,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z1439,Z3903,Z1439,Z1439⟩,(R u98 Z1839 98)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2056,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z719,(R (R Z2747 u119 119) u125 125),Z719,Z719⟩,⟨Z1190,(R (R Z3118 u123 123) u128 128),Z1190,Z1190⟩,⟨Z1516,Z4019,Z1516,Z1516⟩⟩,⟨⟨(R u86 Z287 86),Z2223,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u79 Z808 79),(R u63 Z2808 63),(R u79 Z808 79),(R u79 Z808 79)⟩,⟨Z1273,(R Z3200 u190 190),Z1273,Z1273⟩,⟨Z1606,Z4061,Z1606,Z1606⟩⟩,⟨⟨(R u65 Z450 65),Z2375,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u86 Z1051 86),(R Z2933 u185 185),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z3245 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 Z1736 98),Z4156,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z584,(R (R Z2642 u119 119) u123 123),Z584,Z584⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z3016 u90 90) u114 114),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R (R Z1446 u84 84) u90 90),Z3916,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R u45 (R u39 Z1866 39) 45)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z2112 u97 97) u107 107) u109 109),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u111 (R u79 Z759 79) 111),Z2753,(R u111 (R u79 Z759 79) 111),(R u111 (R u79 Z759 79) 111)⟩,⟨(R u86 Z1210 86),(R u63 Z3125 63),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R u86 Z1535 86),Z4035,(R u86 Z1535 86),(R u86 Z1535 86)⟩⟩,⟨⟨(R u79 Z328 79),Z2265,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R u63 Z2817 63),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨(R (R Z1282 u81 81) u90 90),Z3222,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z1630 u160 160),(R (R Z4070 u48 48) u112 112),(R Z1630 u160 160),(R Z1630 u160 160)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z2499,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨(R u86 Z1058 86),(R (R Z2959 u123 123) u125 125),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1401,(R u63 Z3268 63),Z1401,Z1401⟩,⟨(R u43 (R u39 Z1763 39) 43),Z4161,(R u43 (R u39 Z1763 39) 43),(R u43 (R u39 Z1763 39) 43)⟩⟩,⟨⟨Z614,Z2652,Z614,Z614⟩,⟨Z1129,(R u63 (R u43 Z3024 43) 63),Z1129,Z1129⟩,⟨(R Z1471 u157 157),Z3936,(R Z1471 u157 157),(R Z1471 u157 157)⟩,(R u98 Z1936 98)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R u98 Z2154 98),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R u79 Z771 79) u95 95),(R u86 Z2783 86),(R (R u79 Z771 79) u95 95),(R (R u79 Z771 79) u95 95)⟩,⟨Z1218,(R u63 Z3135 63),Z1218,Z1218⟩,⟨Z1542,Z4046,Z1542,Z1542⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z2272 u107 107) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z961,(R u63 Z2824 63),Z961,Z961⟩,⟨(R Z1363 u155 155),(R (R Z3227 u125 125) u128 128),(R Z1363 u155 155),(R Z1363 u155 155)⟩,⟨Z1644,(R (R Z4136 u48 48) u112 112),Z1644,Z1644⟩⟩,⟨⟨Z541,(R (R (R Z2539 u81 81) u97 97) u114 114),Z541,Z541⟩,⟨Z1069,Z2965,Z1069,Z1069⟩,⟨Z1413,Z3495,Z1413,Z1413⟩,(R u98 Z1828 98)⟩,⟨⟨(R u79 Z645 79),(R (R Z2696 u84 84) u114 114),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1155 u151 151),(R u63 Z3031 63),(R Z1155 u151 151),(R Z1155 u151 151)⟩,⟨Z1490,Z3945,Z1490,Z1490⟩,(R u98 Z1948 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2011,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z658 79),(R Z2726 u181 181),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z3096 u188 188),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1500,Z3960,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R u43 Z2191 43) u47 47) u171 171),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u79 Z804 79),(R u86 Z2795 86),(R u79 Z804 79),(R u79 Z804 79)⟩,⟨(R Z1233 u84 84),(R u63 (R u45 Z3140 45) 63),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u63 Z1566 63),(R (R Z4056 u48 48) u112 112),(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R u65 Z440 65),Z2329,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z2909 u119 119) u128 128),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1370,(R u63 Z3237 63),Z1370,Z1370⟩,⟨(R (R Z1657 u95 95) u128 128),Z4153,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z555 79),(R Z2620 u179 179),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u86 (R u82 Z1113 82) 86),Z3003,(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z3909 u48 48) u112 112),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,(R u98 Z1840 98)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z2059 u103 103) u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z723,(R (R Z2748 u119 119) u125 125),Z723,Z723⟩,⟨Z1191,(R (R Z3119 u123 123) u128 128),Z1191,Z1191⟩,⟨(R u86 Z1528 86),(R (R Z4025 u48 48) u112 112),(R u86 Z1528 86),(R u86 Z1528 86)⟩⟩,⟨⟨(R Z295 u66 66),(R u43 Z2227 43),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u79 Z809 79),(R u63 Z2811 63),(R u79 Z809 79),(R u79 Z809 79)⟩,⟨Z1274,(R Z3201 u190 190),Z1274,Z1274⟩,⟨Z1620,Z4062,Z1620,Z1620⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2376 u109 109) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u86 Z1052 86),(R Z2935 u185 185),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R u63 (R Z3247 u47 47) 63) u191 191),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1739 98),Z4157,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z594,(R (R Z2645 u119 119) u123 123),Z594,Z594⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R Z3017 u90 90) u114 114),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z1447,Z3925,Z1447,Z1447⟩,(R (R (R Z1900 u97 97) u103 103) u109 109)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z2145 98),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u111 (R u79 Z763 79) 111),Z2755,(R u111 (R u79 Z763 79) 111),(R u111 (R u79 Z763 79) 111)⟩,⟨(R u86 Z1211 86),(R u63 Z3126 63),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z1536,(R (R Z4041 u48 48) u112 112),Z1536,Z1536⟩⟩,⟨⟨Z329,Z2269,Z329,Z329⟩,⟨Z917,(R u63 (R u39 Z2820 39) 63),Z917,Z917⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z3224 u125 125) u128 128),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z1631 u160 160),Z4075,(R Z1631 u160 160),(R Z1631 u160 160)⟩⟩,⟨⟨Z512,Z2525,Z512,Z512⟩,⟨Z1063,(R (R Z2960 u123 123) u125 125),Z1063,Z1063⟩,⟨Z1404,(R u63 Z3269 63),Z1404,Z1404⟩,⟨(R (R (R Z1794 u97 97) u103 103) u107 107),Z4165,(R (R (R Z1794 u97 97) u103 103) u107 107),(R (R (R Z1794 u97 97) u103 103) u107 107)⟩⟩,⟨⟨Z616,Z2678,Z616,Z616⟩,⟨(R Z1151 u151 151),(R u63 Z3025 63),(R Z1151 u151 151),(R Z1151 u151 151)⟩,⟨(R Z1473 u157 157),Z3938,(R Z1473 u157 157),(R Z1473 u157 157)⟩,(R u98 Z1937 98)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R u98 Z2157 98),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z777,(R u86 Z2788 86),Z777,Z777⟩,⟨(R u86 Z1222 86),(R u63 (R u45 Z3136 45) 63),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R u86 Z1546 86),Z4047,(R u86 Z1546 86),(R u86 Z1546 86)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z2274 u107 107) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z962,(R u63 (R u39 Z2826 39) 63),Z962,Z962⟩,⟨(R Z1364 u155 155),(R u63 Z3232 63),(R Z1364 u155 155),(R Z1364 u155 155)⟩,⟨Z1649,(R (R Z4137 u48 48) u112 112),Z1649,Z1649⟩⟩,⟨⟨(R u79 Z543 79),Z2594,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2966,(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,⟨Z1426,Z3639,Z1426,Z1426⟩,(R u98 Z1836 98)⟩,⟨⟨(R u79 Z646 79),(R (R Z2697 u84 84) u114 114),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1158,(R u63 (R u43 Z3035 43) 63),Z1158,Z1158⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z3952 u48 48) u112 112),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R u98 Z1949 98)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u39 Z2021 39),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z712,Z2732,Z712,Z712⟩,⟨(R (R Z1181 u95 95) u119 119),Z3112,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1503,Z4017,Z1503,Z1503⟩⟩,⟨⟨Z275,(R (R (R u43 Z2193 43) u47 47) u171 171),Z275,Z275⟩,⟨(R u79 Z805 79),(R u86 Z2799 86),(R u79 Z805 79),(R u79 Z805 79)⟩,⟨Z1235,Z3177,Z1235,Z1235⟩,⟨(R u63 Z1568 63),Z4059,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨(R u65 Z446 65),(R u45 Z2339 45),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1023,(R (R Z2910 u119 119) u128 128),Z1023,Z1023⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z3240 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z4154,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z565,Z2624,Z565,Z565⟩,⟨(R u86 (R u82 Z1114 82) 86),(R (R Z3013 u90 90) u114 114),(R u86 (R u82 Z1114 82) 86),(R u86 (R u82 Z1114 82) 86)⟩,⟨(R (R Z1442 u84 84) u90 90),Z3912,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u98 Z1841 98)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2064,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u111 (R u79 Z754 79) 111),(R (R Z2750 u119 119) u125 125),(R u111 (R u79 Z754 79) 111),(R u111 (R u79 Z754 79) 111)⟩,⟨Z1192,(R (R Z3120 u123 123) u128 128),Z1192,Z1192⟩,⟨Z1530,Z4030,Z1530,Z1530⟩⟩,⟨⟨Z300,(R u43 Z2232 43),Z300,Z300⟩,⟨(R u79 Z811 79),(R u63 (R u39 Z2814 39) 63),(R u79 Z811 79),(R u79 Z811 79)⟩,⟨Z1277,Z3220,Z1277,Z1277⟩,⟨(R Z1628 u160 160),Z4063,(R Z1628 u160 160),(R Z1628 u160 160)⟩⟩,⟨⟨Z486,(R (R Z2377 u109 109) u112 112),Z486,Z486⟩,⟨(R u86 Z1053 86),(R Z2938 u185 185),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1394,(R u63 Z3265 63),Z1394,Z1394⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z4158,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨Z599,(R (R Z2646 u119 119) u123 123),Z599,Z599⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u63 Z3019 63),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R Z1469 u157 157),(R (R Z3931 u48 48) u112 112),(R Z1469 u157 157),(R Z1469 u157 157)⟩,Z1905⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R u98 Z2148 98),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R u111 (R u79 Z765 79) 111),Z2781,(R u111 (R u79 Z765 79) 111),(R u111 (R u79 Z765 79) 111)⟩,⟨(R u86 Z1212 86),(R u63 (R u45 Z3127 45) 63),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u86 Z1540 86),Z4044,(R u86 Z1540 86),(R u86 Z1540 86)⟩⟩,⟨⟨Z332,(R (R Z2270 u107 107) u112 112),Z332,Z332⟩,⟨Z935,(R u63 Z2821 63),Z935,Z935⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z3225 u125 125) u128 128),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z1632 u160 160),Z4076,(R Z1632 u160 160),(R Z1632 u160 160)⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1064,(R (R Z2961 u123 123) u125 125),Z1064,Z1064⟩,⟨Z1406,(R u63 Z3271 63),Z1406,Z1406⟩,⟨(R u98 Z1826 98),Z4166,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z618,Z2681,Z618,Z618⟩,⟨(R Z1153 u151 151),(R u63 Z3029 63),(R Z1153 u151 151),(R Z1153 u151 151)⟩,⟨Z1479,Z3939,Z1479,Z1479⟩,(R u98 Z1942 98)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R u98 Z2158 98),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z789,(R u86 Z2789 86),Z789,Z789⟩,⟨(R u86 Z1223 86),(R u63 Z3137 63),(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨(R u63 Z1557 63),Z4048,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨Z381,(R (R (R u45 Z2297 45) u47 47) u173 173),Z381,Z381⟩,⟨Z963,Z2904,Z963,Z963⟩,⟨(R Z1366 u155 155),(R u63 Z3233 63),(R Z1366 u155 155),(R Z1366 u155 155)⟩,⟨(R (R Z1654 u95 95) u128 128),(R (R Z4138 u48 48) u112 112),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z544 79),(R Z2615 u179 179),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2992,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1427,Z3756,Z1427,Z1427⟩,(R u98 Z1837 98)⟩,⟨⟨(R u79 Z647 79),(R (R Z2699 u84 84) u114 114),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1167,(R u63 Z3036 63),Z1167,Z1167⟩,⟨(R (R Z1496 u95 95) u125 125),Z3955,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R (R (R u39 Z1979 39) u47 47) u167 167)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2076594 ok2076594)
