import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2563651 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3539291) (lf 155655) (lf 155655)) (lf 10847144912192706764806) (lf 7047159881) (lf 57731273482279)) (node (node (lf 1171471) (lf 119856431841296) (lf 1171471) (lf 1171471)) (lf 11879686315) (lf 114912858300559) (lf 139104127639725)) (node (node (lf 99516071190675) (lf 126457662455886) (lf 99516071190675) (lf 99516071190675)) (lf 133603213631667) (lf 7852499029) (lf 66527500640313)) (node (lf 981870491076804746) (lf 33539064487979) (lf 53332555817045) (lf 3408159))) (node (node (node (lf 11208302727) (lf 3539303) (lf 11208302727) (lf 11208302727)) (lf 3825541159) (lf 58829979639883) (lf 62129454243913)) (node (node (lf 113811198713999) (lf 133051108442136) (lf 113811198713999) (lf 113811198713999)) (lf 1360113478899417126) (lf 62128917192781) (lf 132507057856689)) (node (node (lf 10268893331) (lf 138553498501216) (lf 10268893331) (lf 10268893331)) (lf 16443154611) (lf 14564253847) (lf 1711436585663037500)) (node (lf 121508719730843) (lf 846779546229620890) (lf 123709890977949) (lf 3359023))) (node (node (node (lf 110512261243017) (lf 3539313) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034123400) (lf 1053962173398221003) (lf 1117020816129196200)) (node (node (lf 114908697043081) (lf 123156980039726) (lf 114908697043081) (lf 114908697043081)) (lf 62125695688721) (lf 123709085524113) (lf 134706483716307)) (node (lf 119307280507029) (lf 1396146124410372118) (lf 12691900403601361141784) (lf 2040049)) (node (lf 1288081172622163982) (lf 139100905906333) (lf 9298167940976408625308) (lf 3359035))) (node (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (lf 129204227498123) (lf 13758980237) (lf 129207784521898)) (node (node (lf 3422773267) (lf 126456320278586) (lf 3422773267) (lf 3422773267)) (lf 63225878454323) (lf 16309199059) (lf 13724936101522781667380)) (node (lf 6107144219) (lf 66524279119897) (lf 50033349713947) (lf 3383707)) (node (lf 123156108116120) (lf 13893181639) (lf 15101305049) (lf 3162443)))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (lf 100616656707719) (lf 15638012103) (lf 1612345848116068390)) (node (node (lf 5301739535) (lf 131951059927056) (lf 5301739535) (lf 5301739535)) (lf 12685025453) (lf 936862535504150670) (lf 1135039063399416012)) (node (node (lf 99516339658901) (lf 138552290541646) (lf 99516339658901) (lf 99516339658901)) (lf 1089971177462849682) (lf 14832804051) (lf 1693419987324829752)) (node (lf 33537319477275) (lf 1414163272303001642) (lf 68725718605909) (lf 3522847))) (node (node (node (lf 13355835527) (lf 3457387) (lf 13355835527) (lf 13355835527)) (lf 7046832169) (lf 12175328513094859710474) (lf 66528037642313)) (node (node (lf 927820697673220230) (lf 1277980) (lf 927820697673220230) (lf 927820697673220230)) (lf 97318524510375) (lf 62128917192721) (lf 16175145169)) (node (node (lf 12282159251) (lf 136354877866086) (lf 12282159251) (lf 12282159251)) (lf 12685058197) (lf 14497235094) (lf 16980549853)) (node (lf 121508719730829) (lf 68723570860085) (lf 121510733389981) (lf 3522863))) (node (node (node (lf 1006739467) (lf 3178869) (lf 1006739467) (lf 1006739467)) (lf 32438747488267) (lf 1053962173398212746) (lf 59930564976683)) (node (node (lf 6493974569610265067656) (lf 113261912113206) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524493969) (lf 8265082710607389065360) (lf 134156727894226)) (node (lf 119307280490633) (lf 100617327796375) (lf 15101272265) (lf 3162371)) (node (lf 2214830105) (lf 1135011022027194524) (lf 6376087631) (lf 3506491))) (node (node (node (lf 13624500363) (lf 3383707) (lf 13624500363) (lf 13624500363)) (lf 129205167022219) (lf 15906611405) (lf 62129722712109)) (node (node (lf 10403094675) (lf 138550948364346) (lf 10403094675) (lf 10403094675)) (lf 63225610002451) (lf 133604958691475) (lf 136905641320629)) (node (lf 3959644171) (lf 101717107974297) (lf 12765570287405265141786) (lf 3244303)) (node (lf 1417385) (lf 13490512007) (lf 15101206689) (lf 3440975)))) (node (node (node (node (lf 1543626759) (lf 3514795) (lf 1543626759) (lf 1543626759)) (lf 127005338427527) (lf 14027399305) (lf 128108608413863)) (node (node (lf 3154239495) (lf 102264782405656) (lf 3154239495) (lf 3154239495)) (lf 15906349229) (lf 1712209) (lf 1135039063399170220)) (node (node (lf 1237015) (lf 131956025983066) (lf 1237015) (lf 1237015)) (lf 4094074931) (lf 16443449557) (lf 16712016089)) (node (lf 51131384602653) (lf 103916399648939) (lf 68725987057741) (lf 3309861))) (node (node (node (lf 7305658333200028598407) (lf 3309933) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11342766217) (lf 113813212455051) (lf 136905372803303)) (node (node (lf 1187857) (lf 126454307012636) (lf 1187857) (lf 1187857)) (lf 792729753094504590) (lf 123709085573321) (lf 1085497268139327664)) (node (node (lf 31338296188951) (lf 136355146301546) (lf 31338296188951) (lf 31338296188951)) (lf 1499191) (lf 1777753) (lf 16980353213)) (node (lf 8117414157133615939724) (lf 68723570810909) (lf 139103322218653) (lf 3309875))) (node (node (node (lf 2885902347) (lf 3375481) (lf 2885902347) (lf 2885902347)) (lf 10994520702001000833034) (lf 7315497035) (lf 1630361895557480490)) (node (node (lf 7674638256168252850312) (lf 128655075131446) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030800529) (lf 1728595) (lf 2007157)) (node (lf 7969822190145161576596) (lf 828762948696850582) (lf 14564270233) (lf 3260675)) (node (lf 6509830169) (lf 1745097) (lf 53332555800657) (lf 3178821))) (node (node (node (lf 95117487743115) (lf 3506559) (lf 95117487743115) (lf 95117487743115)) (lf 1417261) (lf 1695823) (lf 68727060930605)) (node (node (lf 12013723795) (lf 1884262) (lf 12013723795) (lf 12013723795)) (lf 11289920815357093109778) (lf 133605361344659) (lf 136905641074869)) (node (lf 102814874558611) (lf 136901614297241) (lf 120410684874907) (lf 3277079)) (node (lf 1368103) (lf 15503777927) (lf 194620672491619) (lf 3162451)))) (node (node (node (node (lf 4764917767) (lf 3342691) (lf 4764917767) (lf 4764917767)) (lf 1035927981128999046) (lf 8560262142083443769480) (lf 127558852591782)) (node (node (lf 96216999387275) (lf 123155503644696) (lf 96216999387275) (lf 96216999387275)) (lf 26941189349415) (lf 62127843434569) (lf 1657386792527921200)) (node (node (lf 3691175955) (lf 128657893703776) (lf 3691175955) (lf 3691175955)) (lf 7852236853) (lf 16443416725) (lf 2072701)) (node (lf 121506840682651) (lf 846779546229620890) (lf 105181121517887267174711324) (lf 3162411))) (node (node (node (lf 110510650499207) (lf 3441009) (lf 110510650499207) (lf 110510650499207)) (lf 15637815465) (lf 129207314800843) (lf 136904835915945)) (node (node (lf 88520417992841) (lf 136349911810076) (lf 88520417992841) (lf 88520417992841)) (lf 96218677297294) (lf 123709085573265) (lf 1666395641519816786)) (node (node (lf 84628054252200188107210772) (lf 138554572243056) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 30239992635415) (lf 66526963769417) (lf 3129438)) (node (lf 2214813711) (lf 103916399599773) (lf 8265136760400524181660) (lf 3473719))) (node (node (node (lf 10403029131) (lf 3539321) (lf 10403029131) (lf 10403029131)) (lf 96218878664843) (lf 7315628109) (lf 129758144512170)) (node (node (lf 1812111379) (lf 1523770) (lf 1812111379) (lf 1812111379)) (lf 1080961228892078224) (lf 63228026183699) (lf 68727329415253)) (node (lf 1269787) (lf 31339772813337) (lf 9150593986187708924056) (lf 3449251)) (node (lf 88521223381137) (lf 56630151028807) (lf 12986944728738600517712) (lf 3342661))) (node (node (node (lf 112710479126669) (lf 100065222246416) (lf 112710479126669) (lf 112710479126669)) (lf 7315234859) (lf 12322848423588720623686) (lf 139104396091627)) (node (node (lf 14161436819) (lf 2031736) (lf 14161436819) (lf 14161436819)) (lf 102816485367955) (lf 6241820755) (lf 1135043461982617780)) (node (lf 120409073885339) (lf 1116994424628740248) (lf 120960977551514) (lf 3326235)) (node (lf 56628540203047) (lf 5973286983) (lf 15705358563) (lf 3359067))))) (node (node (node (node (node (lf 141838208024582) (lf 3244381) (lf 141838208024582) (lf 141838208024582)) (lf 100617059377319) (lf 5973286921) (lf 57731273252903)) (node (node (lf 1140973579) (lf 123154966773776) (lf 1140973579) (lf 1140973579)) (lf 12684992683) (lf 114912858267791) (lf 130307900154029)) (node (node (lf 117108257235091) (lf 128656685744206) (lf 117108257235091) (lf 117108257235091)) (lf 133602945163411) (lf 6241820693) (lf 1693419988130267224)) (node (lf 981886983818403986) (lf 33539064487963) (lf 53332555817037) (lf 3440927))) (node (node (node (lf 13355786375) (lf 3178857) (lf 13355786375) (lf 13355786375)) (lf 2751782921) (lf 50033081278475) (lf 62129454243881)) (node (node (lf 113811198697611) (lf 136349643374616) (lf 113811198697611) (lf 113811198697611)) (lf 1360113478899417102) (lf 53331750395921) (lf 16175177937)) (node (node (lf 100615582834823) (lf 128658296356966) (lf 100615582834823) (lf 100615582834823)) (lf 12685090997) (lf 14161600663) (lf 1711436585662906428)) (node (lf 121508719763613) (lf 102816283967642) (lf 139103053766869) (lf 3408175))) (node (node (node (lf 900812294115631238) (lf 3391859) (lf 900812294115631238) (lf 900812294115631238)) (lf 1400875) (lf 981897982156300426) (lf 1117024664621220008)) (node (node (lf 114910844559501) (lf 138550143057966) (lf 114910844559501) (lf 114910844559501)) (lf 11215841098488869093392) (lf 132505178546321) (lf 134706483716275)) (node (lf 119307817394327) (lf 101717107957927) (lf 15101272277) (lf 2040033)) (node (lf 1288081172622131214) (lf 1135011022429913260) (lf 6510338139) (lf 3391803))) (node (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (lf 102816082649227) (lf 14832771277) (lf 1941613)) (node (node (lf 5570256915) (lf 128655343566906) (lf 5570256915) (lf 5570256915)) (lf 63225475784723) (lf 14295916691) (lf 13724936103172250435636)) (node (lf 50031738724379) (lf 66524279021593) (lf 12765570287955625001034) (lf 3211529)) (node (lf 123156108116112) (lf 127007486189767) (lf 15101305041) (lf 3342667)))) (node (node (node (node (lf 9799024774) (lf 3408225) (lf 9799024774) (lf 9799024774)) (lf 127005875314855) (lf 13490512009) (lf 1612345298024710182)) (node (node (lf 43433863553039) (lf 136349106503696) (lf 43433863553039) (lf 43433863553039)) (lf 11879686285) (lf 114363102478478) (lf 1135039063399415980)) (node (node (lf 117108525703317) (lf 123159932829786) (lf 117108525703317) (lf 117108525703317)) (lf 1089973376486105234) (lf 16443416787) (lf 16712114393)) (node (lf 51129505521691) (lf 1414163272303001626) (lf 68725718605853) (lf 3178789))) (node (node (node (lf 11208417415) (lf 3539307) (lf 11208417415) (lf 11208417415)) (lf 7046897705) (lf 12175328519691929477130) (lf 66528037642281)) (node (node (lf 927837190414786698) (lf 113260167282716) (lf 927837190414786698) (lf 927837190414786698)) (lf 97318524510351) (lf 123709085573325) (lf 16175145137)) (node (node (lf 12282159239) (lf 138553901154406) (lf 12282159239) (lf 12282159239)) (lf 16443220149) (lf 118761350283414) (lf 16980549821)) (node (lf 6936696433977169445004) (lf 33539064438813) (lf 139103053766813) (lf 3244337))) (node (node (node (lf 1812062219) (lf 3309941) (lf 1812062219) (lf 1812062219)) (lf 58827831894059) (lf 1679437) (lf 1630362445917470794)) (node (node (lf 7674566190327676371080) (lf 119858981978166) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030849705) (lf 8855446076609906966672) (lf 134156727894194)) (node (lf 119309428007061) (lf 828762948696850582) (lf 16711950553) (lf 3187075)) (node (lf 2214830097) (lf 630857) (lf 778331) (lf 3522875))) (node (node (node (lf 7453250302387237781643) (lf 3408255) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 837765199746654346) (lf 14832738445) (lf 68726792478797)) (node (node (lf 12013707411) (lf 1687630) (lf 12013707411) (lf 12013707411)) (lf 63225878437907) (lf 16309248211) (lf 139104664576213)) (node (lf 6107127819) (lf 136901614297269) (lf 121510733439179) (lf 3490065)) (node (lf 1482921) (lf 15503843527) (lf 1013430876934635680) (lf 3457359)))) (node (node (node (node (lf 2617368583) (lf 3539297) (lf 2617368583) (lf 2617368583)) (lf 127005875298439) (lf 15638143177) (lf 127008828350631)) (node (node (lf 5301723143) (lf 1245208) (lf 5301723143) (lf 5301723143)) (lf 15906218125) (lf 53331750412365) (lf 1974385)) (node (node (lf 1677910035) (lf 136354072559706) (lf 1677910035) (lf 1677910035)) (lf 7852171315) (lf 14564368533) (lf 16712016057)) (node (lf 85835946946058649289785356) (lf 103916399648923) (lf 53332555702301) (lf 3326245))) (node (node (node (lf 9740205152083657170950) (lf 3342701) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15637749927) (lf 129207314784459) (lf 132506789404873)) (node (node (lf 44533509398543) (lf 128653330300956) (lf 44533509398543) (lf 44533509398543)) (lf 96768768688294) (lf 132505178595529) (lf 1990771)) (node (node (lf 48929945346057) (lf 138554169589866) (lf 48929945346057) (lf 48929945346057)) (lf 31339772796967) (lf 66526963769429) (lf 139104664395965)) (node (lf 8117414155484147122316) (lf 68723570745373) (lf 139103053717661) (lf 3359031))) (node (node (node (lf 5033385995) (lf 3424633) (lf 5033385995) (lf 5033385995)) (lf 10994736874783114616842) (lf 6241787981) (lf 130307900137643)) (node (node (lf 7674638256168252833928) (lf 131953610063926) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1080961229026328744) (lf 63228026200147) (lf 68727597867123)) (node (lf 7969822186296669536392) (lf 101167352037526) (lf 16711884953) (lf 3293443)) (node (lf 6509830161) (lf 1745101) (lf 53332555800609) (lf 3195205))) (node (node (node (lf 112709673787531) (lf 3539327) (lf 112709673787531) (lf 112709673787531)) (lf 3288703019) (lf 44535523139655) (lf 13429734148749316948012)) (node (node (lf 14161207443) (lf 1917034) (lf 14161207443) (lf 14161207443)) (lf 102816619602099) (lf 1089990970819895442) (lf 1135043461982863540)) (node (lf 120407060603027) (lf 136901614280857) (lf 120960977617098) (lf 3326231)) (node (lf 30239724216359) (lf 1035941177416278150) (lf 194621209362531) (lf 3293523)))) (node (node (node (node (lf 4765048839) (lf 3359079) (lf 4765048839) (lf 4765048839)) (lf 1035927981531652230) (lf 1663051) (lf 127008761233574)) (node (node (lf 113809185431691) (lf 126454038577176) (lf 113809185431691) (lf 113809185431691)) (lf 26941189349391) (lf 62128917192783) (lf 1657386792527724592)) (node (node (lf 3691175943) (lf 131956428636256) (lf 3691175943) (lf 3691175943)) (lf 12416622771) (lf 9003002018649834406036) (lf 68727329366109)) (node (lf 103914386186389) (lf 103366643826858) (lf 123709890978005) (lf 3244331))) (node (node (node (lf 110511187370119) (lf 3457393) (lf 110511187370119) (lf 110511187370119)) (lf 12416524425) (lf 120410416439435) (lf 132506789159081)) (node (node (lf 97316511015049) (lf 138548935098396) (lf 97316511015049) (lf 97316511015049)) (lf 1450033) (lf 132505178595473) (lf 1666395641519816754)) (node (node (lf 84628054252200188107210760) (lf 136355683172466) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1396146674501828646) (lf 53332287234073) (lf 2072825)) (node (lf 2214780943) (lf 139100906021037) (lf 9298167940976811344028) (lf 3506487))) (node (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (lf 129204361732267) (lf 14027432139) (lf 1062978719843958954)) (node (node (lf 1812127763) (lf 113262180548666) (lf 1812127763) (lf 1812127763)) (lf 1466419) (lf 1522266157712302098) (lf 68727597867093)) (node (lf 1946378259) (lf 66524279136309) (lf 1794139) (lf 3482023)) (node (lf 123705863938201) (lf 56630151012359) (lf 12986944728738600517664) (lf 3162439))) (node (node (node (lf 774704907479523466) (lf 102264245534736) (lf 774704907479523466) (lf 774704907479523466)) (lf 4094042157) (lf 12322848423588720623630) (lf 132507057873101)) (node (node (lf 7748434236364146507923) (lf 2064508) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133603213615283) (lf 7852433491) (lf 2039929)) (node (lf 120409073868947) (lf 1116994424628641944) (lf 990912328639266970) (lf 3375389)) (node (lf 56628003266567) (lf 7047028807) (lf 16242229475) (lf 3391835))))) (node (node (node (node (node (lf 1138823) (lf 3342685) (lf 1138823) (lf 1138823)) (lf 96218610196615) (lf 14027399367) (lf 1612345848116297798)) (node (node (lf 1140973575) (lf 126453501706256) (lf 1140973575) (lf 1140973575)) (lf 11611234445) (lf 113813078204559) (lf 139104396091597)) (node (node (lf 117108525670547) (lf 131955220676686) (lf 117108525670547) (lf 117108525670547)) (lf 133603213598867) (lf 7852433429) (lf 1693419988130267192)) (node (lf 981886983818403978) (lf 33539064422427) (lf 68725987057755) (lf 3473695))) (node (node (node (lf 10134610055) (lf 3309929) (lf 10134610055) (lf 10134610055)) (lf 7046766631) (lf 58829174300683) (lf 66527500755017)) (node (node (lf 113811198697607) (lf 138548666662936) (lf 113811198697607) (lf 113811198697607)) (lf 1360113478899384334) (lf 62128917192777) (lf 16175177905)) (node (node (lf 10268893319) (lf 131956831289446) (lf 10268893319) (lf 10268893319)) (lf 12416622741) (lf 14497235142) (lf 1711436585126035516)) (node (lf 121506572181645) (lf 1548349) (lf 121510733455517) (lf 3457327))) (node (node (node (lf 900812294652502150) (lf 3424627) (lf 900812294652502150) (lf 900812294652502150)) (lf 32438747504683) (lf 1053955576194228362) (lf 1925227)) (node (node (lf 114910844559497) (lf 102266795671606) (lf 114910844559497) (lf 114910844559497)) (lf 97318524526737) (lf 132506252353681) (lf 134706483585203)) (node (lf 101715094462601) (lf 101717107957911) (lf 16711885013) (lf 1974497)) (node (lf 1288081172219478030) (lf 1135011022429913244) (lf 6510338127) (lf 3440955))) (node (node (node (lf 11476885643) (lf 3539325) (lf 11476885643) (lf 11476885643)) (lf 129205167055019) (lf 15906513101) (lf 68727060930667)) (node (node (lf 5570453523) (lf 131953878499386) (lf 5570453523) (lf 5570453523)) (lf 32439284424723) (lf 133605361361107) (lf 139104933028083)) (node (lf 3959644179) (lf 11511025036863824265240) (lf 12765570287955625000986) (lf 3326221)) (node (lf 123156108083344) (lf 113812943986823) (lf 15101304993) (lf 3359055)))) (node (node (node (node (lf 1105927) (lf 3440993) (lf 1105927) (lf 1105927)) (lf 100617059360903) (lf 14564335817) (lf 128108608643271)) (node (node (lf 3154239499) (lf 138548129792016) (lf 3154239499) (lf 3154239499)) (lf 15906250925) (lf 114363102445710) (lf 1080994218401956012)) (node (node (lf 954862087250813074) (lf 126458467762266) (lf 954862087250813074) (lf 954862087250813074)) (lf 1482805) (lf 14295916693) (lf 16712114361)) (node (lf 51129237069837) (lf 1414163272302936090) (lf 68725987057749) (lf 3195173))) (node (node (node (lf 13355901063) (lf 3178861) (lf 13355901063) (lf 13355901063)) (lf 11879653543) (lf 120410416455883) (lf 13282160193960348811304)) (node (node (lf 927837190414786694) (lf 119857237147676) (lf 927837190414786694) (lf 927837190414786694)) (lf 97318524477583) (lf 132505178595533) (lf 132506789224625)) (node (node (lf 819738705199775878) (lf 131957099724906) (lf 819738705199775878) (lf 819738705199775878)) (lf 16443154581) (lf 14497136790) (lf 16980484317)) (node (lf 8117288054694580748428) (lf 68723570860077) (lf 123709890928797) (lf 3162419))) (node (node (node (lf 2885804043) (lf 3342709) (lf 2885804043) (lf 2885804043)) (lf 58827026554891) (lf 5436448843) (lf 1630362445917470762)) (node (node (lf 7674638247921714299016) (lf 123157516910646) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849681) (lf 8855446076609906933904) (lf 134156727763122)) (node (lf 6789122479188201341064) (lf 101167352135846) (lf 15101272217) (lf 3195139)) (node (lf 6509830173) (lf 178126521466952) (lf 778319) (lf 3350935))) (node (node (node (lf 9887797121271134789642) (lf 3441023) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1053937981860438154) (lf 15906480269) (lf 68726792478765)) (node (node (lf 14161191059) (lf 1785946) (lf 14161191059) (lf 14161191059)) (lf 11289668611578937106450) (lf 14698569875) (lf 139104664576181)) (node (lf 6107389979) (lf 101717107875993) (lf 121510733439131) (lf 3522833)) (node (lf 1482925) (lf 13893165191) (lf 1859683) (lf 3490127)))) (node (node (node (node (lf 4764852231) (lf 3162467) (lf 4764852231) (lf 4764852231)) (lf 819750800968704134) (lf 14564270217) (lf 127558852821190)) (node (node (lf 5301985295) (lf 113259898847256) (lf 5301985295) (lf 5301985295)) (lf 8707709976289488486540) (lf 62127843434573) (lf 62129722695729)) (node (node (lf 1677910023) (lf 138553095848026) (lf 1677910023) (lf 1677910023)) (lf 4094107701) (lf 16443482325) (lf 136904835801273)) (node (lf 85837127663781805736280084) (lf 103916399583387) (lf 68725987057693) (lf 3211559))) (node (node (node (lf 84122371432583) (lf 3285391) (lf 84122371432583) (lf 84122371432583)) (lf 12416589993) (lf 120410282221707) (lf 132506789404841)) (node (node (lf 82209907429036952849072140) (lf 131951865233436) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 96768768688270) (lf 114912858284177) (lf 64329148424243)) (node (node (lf 48932092846103) (lf 133057014022256) (lf 48932092846103) (lf 48932092846103)) (lf 31339772796951) (lf 53332287332377) (lf 139104127525053)) (node (lf 8117414157133615890572) (lf 103916399665309) (lf 139103053652125) (lf 3408183))) (node (node (node (lf 5033517067) (lf 3449251) (lf 5033517067) (lf 5033517067)) (lf 10994736881380184383498) (lf 7315529805) (lf 129207851638955)) (node (node (lf 1204243) (lf 136351656640566) (lf 1204243) (lf 1204243)) (lf 1080961229026328720) (lf 50033483997203) (lf 66528306159701)) (node (lf 7969822190145161576584) (lf 100617260679318) (lf 123709622493337) (lf 3326211)) (node (lf 53328528777233) (lf 14228750536) (lf 53332555735073) (lf 3227973))) (node (node (node (lf 112710479093899) (lf 83572547584016) (lf 112710479093899) (lf 112710479093899)) (lf 4094009387) (lf 44535523139599) (lf 13429788191944845393964)) (node (node (lf 12013756563) (lf 1966192) (lf 12013756563) (lf 12013756563)) (lf 100617462112403) (lf 1744981) (lf 1117027414004367540)) (node (lf 102814874558603) (lf 136901614182553) (lf 990912328639266970) (lf 3522841)) (node (lf 56628540153895) (lf 1646665) (lf 194621209395299) (lf 3342675)))) (node (node (node (node (lf 9597689991) (lf 3424615) (lf 9597689991) (lf 9597689991)) (lf 1384489) (lf 50033081294923) (lf 1908841)) (node (node (lf 96216999387271) (lf 128653061865496) (lf 96216999387271) (lf 96216999387271)) (lf 26941189316623) (lf 53331750412305) (lf 1657386792259289136)) (node (node (lf 10256632912558071889926) (lf 133055940280416) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12685058227) (lf 14564352199) (lf 68727329366077)) (node (lf 103914386186381) (lf 103366643826842) (lf 123709890977997) (lf 3309867))) (node (node (node (lf 92919001391241) (lf 3482023) (lf 92919001391241) (lf 92919001391241)) (lf 15637881001) (lf 129206509461643) (lf 136904835670185)) (node (node (lf 114908697059465) (lf 100067235512366) (lf 114908697059465) (lf 114908697059465)) (lf 62125695688749) (lf 123709085556881) (lf 1666395641519685682)) (node (node (lf 88520954929301) (lf 138555109113976) (lf 88520954929301) (lf 88520954929301)) (lf 1396146674501828630) (lf 66526963769369) (lf 2072817)) (node (lf 1812127759) (lf 139100906021021) (lf 9298167940976811278492) (lf 3522871))) (node (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (lf 102815948431499) (lf 14832738507) (lf 129758144315562)) (node (node (lf 3422740499) (lf 119859250413626) (lf 3422740499) (lf 3422740499)) (lf 32439284441139) (lf 1522279351851835410) (lf 68727597867061)) (node (lf 1946378251) (lf 66524279136297) (lf 51133398278171) (lf 3514795)) (node (lf 123705863938193) (lf 1468216364308684806) (lf 12986944728738600452128) (lf 3211591))) (node (node (node (lf 918828891648401546) (lf 1179664) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315267629) (lf 12322848423588720590862) (lf 132507057873069)) (node (node (lf 10182981059645284720658) (lf 119860592590926) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 133602810945683) (lf 6241853525) (lf 66528306077785)) (node (lf 120409073868939) (lf 1116994424494424216) (lf 120410617757850) (lf 3490077)) (node (lf 56628540137479) (lf 5973352521) (lf 16242262243) (lf 3473755))))) (node (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 14564270279) (lf 1612345848116297766)) (node (node (lf 3154255887) (lf 128652524994576) (lf 3154255887) (lf 3154255887)) (lf 15906218155) (lf 114363102478534) (lf 132507057627309)) (node (node (lf 117110136283283) (lf 136353267253326) (lf 117110136283283) (lf 117110136283283)) (lf 837769598330101906) (lf 14564368595) (lf 1693419988130136120)) (node (lf 981886983751221386) (lf 32439015923739) (lf 53332555816989) (lf 3490079))) (node (node (node (lf 11208351879) (lf 3391851) (lf 11208351879) (lf 11208351879)) (lf 3825606697) (lf 58829979607051) (lf 66527500754985)) (node (node (lf 783705509597364358) (lf 102265050841116) (lf 783705509597364358) (lf 783705509597364358)) (lf 1360112928808026126) (lf 53331750363153) (lf 132507057660081)) (node (node (lf 12282175639) (lf 133056342933606) (lf 12282175639) (lf 12282175639)) (lf 16443187381) (lf 118761350283414) (lf 16980549869)) (node (lf 121508719730837) (lf 33539064504349) (lf 139103053766861) (lf 3506479))) (node (node (node (lf 1138699) (lf 3506547) (lf 1138699) (lf 1138699)) (lf 58827026571307) (lf 1053962173263995018) (lf 59930565173323)) (node (node (lf 114910844690577) (lf 1490998) (lf 114910844690577) (lf 114910844690577)) (lf 132503030849709) (lf 8855446076609906966728) (lf 133605898215603)) (node (lf 119307280507017) (lf 101717107859607) (lf 14564368537) (lf 138555110064352)) (node (lf 1318945) (lf 1135011022429847708) (lf 794719) (lf 3473723))) (node (node (node (lf 13624369291) (lf 3359103) (lf 13624369291) (lf 13624369291)) (lf 129204361715851) (lf 14027432077) (lf 62129722712141)) (node (node (lf 10134659219) (lf 136351925076026) (lf 10134659219) (lf 10134659219)) (lf 63225878470707) (lf 120410819158163) (lf 136905641320661)) (node (lf 6107127827) (lf 11511308765289616048152) (lf 12765570287955624935450) (lf 3162383)) (node (lf 160532187676712) (lf 15503794375) (lf 15101272273) (lf 3408207)))) (node (node (node (node (lf 2617319431) (lf 3490145) (lf 2617319431) (lf 2617319431)) (lf 127005875364007) (lf 15638077641) (lf 128108608643239)) (node (node (lf 5301723147) (lf 85772107743256) (lf 5301723147) (lf 5301723147)) (lf 12684992653) (lf 113813011087502) (lf 1135037413930401964)) (node (node (lf 954862087519248530) (lf 128657491050586) (lf 954862087519248530) (lf 954862087519248530)) (lf 3825639475) (lf 14832836821) (lf 136905641107641)) (node (lf 51131384569883) (lf 1414162721943142426) (lf 53332555767837) (lf 3227941))) (node (node (node (lf 13356032135) (lf 3244397) (lf 13356032135) (lf 13356032135)) (lf 12416524455) (lf 129206509478091) (lf 13282196226605859799080)) (node (node (lf 927837190347636870) (lf 123155772080156) (lf 927837190347636870) (lf 927837190347636870)) (lf 96218744414351) (lf 114912858316945) (lf 16174948529)) (node (node (lf 1253401) (lf 133056611369066) (lf 1253401) (lf 1253401)) (lf 9002857885867424759956) (lf 14094483606) (lf 16980484285)) (node (lf 8117414157133615939732) (lf 68723570860061) (lf 123709890863261) (lf 3277107))) (node (node (node (lf 5033287691) (lf 3252619) (lf 5033287691) (lf 5033287691)) (lf 58827831861259) (lf 6241755211) (lf 1630362445917274154)) (node (node (lf 7674638256168252850316) (lf 126456051843126) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030833297) (lf 8855446076609772716176) (lf 133605831098546)) (node (lf 7969714099905612644488) (lf 101167352135830) (lf 16711885001) (lf 3227907)) (node (lf 2214797329) (lf 1679561) (lf 1843297) (lf 3547567))) (node (node (node (lf 86321394720907) (lf 3473791) (lf 86321394720907) (lf 86321394720907)) (lf 1053944578930204810) (lf 8707854109071898132620) (lf 68727060930637)) (node (node (lf 10403111059) (lf 1835104) (lf 10403111059) (lf 10403111059)) (lf 11289920813158069854226) (lf 16309182611) (lf 134706483601589)) (node (lf 85232590957988797898440714) (lf 136901614297257) (lf 121510733373595) (lf 3178773)) (node (lf 12081004712) (lf 127007486173319) (lf 63229100089443) (lf 3539279)))) (node (node (node (node (lf 2617434119) (lf 3309923) (lf 2617434119) (lf 2617434119)) (lf 1035923583082487942) (lf 15638012041) (lf 127558852821158)) (node (node (lf 81605370723237347941498886) (lf 119856968712216) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1433647) (lf 53331750412361) (lf 1657386792527921232)) (node (node (lf 3691192343) (lf 126458870415456) (lf 3691192343) (lf 3691192343)) (lf 7852204085) (lf 14832803989) (lf 1121530463204868280)) (node (lf 85837127663781805736280076) (lf 102816351084699) (lf 105180088500219139439820828) (lf 3326247))) (node (node (node (lf 92918464454791) (lf 3375473) (lf 92918464454791) (lf 92918464454791)) (lf 11879653513) (lf 129206375243915) (lf 136904835915977)) (node (node (lf 82209907429036952849072136) (lf 133051376877596) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 96768768655502) (lf 132506252353743) (lf 63228563054643)) (node (node (lf 48932092911641) (lf 136355548954736) (lf 48932092911641) (lf 48932092911641)) (lf 31339772698647) (lf 66526426865689) (lf 1139544861982818492)) (node (lf 2214813719) (lf 139100906021045) (lf 9298167940976811344076) (lf 3424567))) (node (node (node (lf 9597722763) (lf 3506553) (lf 9597722763) (lf 9597722763)) (lf 102816082665643) (lf 5436448781) (lf 129758144512202)) (node (node (lf 1543675923) (lf 138550679928886) (lf 1543675923) (lf 1543675923)) (lf 1080961229026295952) (lf 63227623530515) (lf 66528306159669)) (node (lf 7969822190145161560200) (lf 1515577) (lf 123709622395033) (lf 3350935)) (node (lf 53328528744465) (lf 1630279) (lf 53332287299617) (lf 3293509))) (node (node (node (lf 95118293082253) (lf 85771570872336) (lf 95118293082253) (lf 95118293082253)) (lf 3020251149) (lf 43435743043599) (lf 13429788193594314162220)) (node (node (lf 14161240211) (lf 1982578) (lf 14161240211) (lf 14161240211)) (lf 133602945179827) (lf 5973385299) (lf 1135041812513849524)) (node (lf 120407060603019) (lf 1116994424628740264) (lf 120960977617050) (lf 3244315)) (node (lf 30239724199943) (lf 5436416071) (lf 133606435250403) (lf 3211609)))) (node (node (node (node (lf 10134560903) (lf 3457383) (lf 10134560903) (lf 10134560903)) (lf 3288670247) (lf 58829979623499) (lf 66528037642343)) (node (node (lf 113809185431687) (lf 131951596797976) (lf 113809185431687) (lf 113809185431687)) (lf 25841409253391) (lf 62127843434513) (lf 16175177961)) (node (node (lf 100615582834835) (lf 136354475212896) (lf 100615582834835) (lf 100615582834835)) (lf 12148170901) (lf 14564352151) (lf 1711436585663037532)) (node (lf 121506572230797) (lf 103366643761306) (lf 139103322218715) (lf 3326251))) (node (node (node (lf 110511187435657) (lf 3506545) (lf 110511187435657) (lf 110511187435657)) (lf 15637749897) (lf 129207314768011) (lf 1080992019110232232)) (node (node (lf 114910844559503) (lf 1425454) (lf 114910844559503) (lf 114910844559503)) (lf 62125695688745) (lf 132505178579089) (lf 1666395090623021106)) (node (lf 84122774184073) (lf 1396146674501730326) (lf 66526426767385) (lf 2072801)) (node (lf 1288081172622163990) (lf 139100905971869) (lf 9298154428528259072156) (lf 3211577))) (node (node (node (lf 10403045515) (lf 3375485) (lf 10403045515) (lf 10403045515)) (lf 129205167038635) (lf 15906480331) (lf 1062978719843958954)) (node (node (lf 5570224147) (lf 123157785346106) (lf 5570224147) (lf 5570224147)) (lf 63225610018867) (lf 14698586323) (lf 13724918087124272185396)) (node (lf 3959660571) (lf 66524279136281) (lf 51133398212635) (lf 3547567)) (node (lf 123705863905425) (lf 1468229558448218118) (lf 12986944728738332016672) (lf 3342663))) (node (node (node (lf 918828892453707914) (lf 113259361976336) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315365933) (lf 12322848423038629232654) (lf 139104127639757)) (node (node (lf 86321931657363) (lf 123159127523406) (lf 86321931657363) (lf 86321931657363)) (lf 102816619585683) (lf 7852466261) (lf 66528305946681)) (node (lf 837755303000948874) (lf 1531963) (lf 1810525) (lf 3359007)) (node (lf 10847144907794660253702) (lf 5436416009) (lf 1892455) (lf 3490139))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x230249fc4eb0a49 0x22fa460c8830582 0x250e43e89418582 0x10bc4a2c40d07a9) (w 0x122a4a3c48f091a 0x2a4a4c48f080a 0x14b4277894b824a 0x10bc1ea83e10a4a)) (q (w 0xf5c292494d887a 0x195c2f686c10c0a 0x1c9c4798893129a 0x21a440d494f8dd6) (w 0x1dfe434877e92a3 0x254e48b861f123d 0x227a4aac53d1135 0x227e49b891b0a7a))) (q (q (w 0x29a4abc16d037d 0x3bc1ce495980c2 0x2576257848a92b7 0x255448b495f8142) (w 0x215442949559252 0x214c42a883892c3 0x17dc30a48398d3a 0x94277800a92c7)) (q (w 0x104c24685250a5a 0x18432e4965881e 0xf54005842f12cf 0x15444a38121024a) (w 0xf524a3c5250a5e 0x10bc4a689698aa2 0x1c9c4a386c10cae 0x21a43d049478dd6)))) (q (q (q (w 0x214c42a880c8f43 0x1c0a429c5df101b 0x1dfc404494d8c3e 0x1ce24b6c1c312d7) (w 0x25be3ae887190e2 0x25ce0e189718f0e 0x1d863b088670e71 0x21a4428497590a2)) (q (w 0x25e6434886692ef 0x25f639c897b9012 0x2544428497f8bbe 0x260630f894d0c0a) (w 0x22123e0c8690f81 0x1e424c1c9250952 0xf340f387d7100e 0x261e4ba8706930b))) (q (q (w 0x182c40fc75b103d 0x262e117834e9313 0x21424c6c9751299 0x25dc3d9497992f2) (w 0x25de21c85728f67 0x190a4c7c357069d 0x13ac2b949918466 0x2656012848c9327)) (q (w 0x12344cbc45b1289 0xf54218800a9333 0x20da4cdc3e107da 0x1a74433899d90d2) (w 0xf52433c61f0e72 0xf524cfc4af096a 0x1d7c3c449a188de 0x21cc0b681c10f13))))) (q (q (q (q (w 0x213c41749a38e72 0x19d61e686750faa 0x20fc3b5c8110ed5 0x269e13282b8934b) (w 0xd3a4d4c1f90541 0x1b0432b49ab8602 0x1ca439384390ae6 0x1e863d08836935b)) (q (w 0x26324d7c3010735 0x1d7c43949b18da2 0x20f43c249b38e72 0x7c41aa49b58f4a) (w 0x75c2ef49b78c16 0x14f44c649b98952 0x251c30a889311e2 0x10bc1ea83e112ca))) (q (q (w 0x1c9c3688657087a 0x23e439e88f50dd6 0x26b447685c30e76 0x251e39f88ef11e6) (w 0x1ce24b2c5c31361 0x20743ac886d90da 0x2594298853d129e 0x251c2fb88f10c3e)) (q (w 0x23e44d688ed0b86 0x1cec47788f311ea 0x14b24a3c73f0e7a 0x5b40e0494f824a) (w 0x26664cc848e92cb 0x18624d6c24b0545 0xc1400549b18422 0x26f61f5890c9377)))) (q (q (q (w 0x1eb24dfc4b90919 0x79c177878b10b6 0x270619386f88f5b 0x270e36e83a90e41) (w 0x14b24e2c0210089 0x206a4e3c405081a 0x12b41ea481b933a 0x19724e4c40507e6)) (q (w 0x19f44e5c2b500c6 0x7024e6c25b058e 0x45c0e149cf936a 0xc6c18349d183a2) (w 0x27560ed88ee93a7 0x23b4477859f11f5 0x2766283899693af 0x18c44edc20f0c2d))) (q (q (w 0x23d445f88c711e2 0x1b94366463191f2 0x23ec1de88d893bb 0x2184431880a93bf) (w 0x278e1de839c93c3 0x1faa4f2c811101d 0x20443f649e7907a 0x1eda4f4c7a70fdb)) (q (w 0x25ac2ee47598eb2 0x27ae0bb800a8f6f 0x21a43fc49ed82e6 0x1f0a4f7c8090ff3) (w 0x27ce3c089f190c6 0x2a4fac9ed11b9 0x27d44fbc17102ea 0x27e625883d493eb)))))) (q (q (q (q (q (w 0x27e24fdc3eb090d 0x26cc3de49f98b3a 0x27f621d88ea9367 0x27fe2d3842d0af1) (w 0x1e924b4c54712d1 0xd5c19f4a018eb6 0x61400481829407 0x61625583d48307)) (q (w 0xb6c1c54a0591d6 0x1eee3ae87ba940f 0x2102504c787067e 0xd02505c69d0ebe) (w 0x21ba3ddc7870f76 0x1e9639c87a5107a 0x1d7c3d44a0d854a 0x284612c82b4941f))) (q (q (w 0xf52509c20f06a9 0x218c4304a158b4e 0x1d763ae8786942f 0x79c3df885d0f19) (w 0x28661b8834e8f0f 0x1e4a50dc7d10799 0xae23abc1e70eae 0x3d41a1800b00be)) (q (w 0xd0e12b839f0736 0xe6a3c9c43b0af1 0x14a250ec39d00ca 0x9941594a1f89da) (w 0x288e132865c9443 0x1b2a512c0f50015 0x17dc32c4a278dca 0x21a643487e49453)))) (q (q (q (w 0x218c3fd4a2b9012 0x28be2fb86ce945b 0x1e12518c6b70c15 0x18d430c4a3393ce) (w 0x69c0874a35840e 0x29a51bc3290a2e 0x28e6246848700c6 0x11742ce818300d5)) (q (w 0x10c4255848a9477 0x28f600583d50146 0x186251fc43b0ae5 0x83c15c4a41841e) (w 0x23e430f88f49487 0x28f2522c7430e8a 0x182251ec4df09da 0x17bc48c4a478c3e))) (q (q (w 0x292e18f810e9493 0x242a526c5a90359 0xad2527c8af02c2 0x294e0518a5184c6) (w 0x295615289b50385 0x1a1e25686870d61 0x151c52bc4e30a51 0x47c17f834e94b3)) (q (w 0x1d6e3ad883a94b7 0x2976033865d0bf9 0x22bc490858b1215 0xa0c148865c94bf) (w 0x298e232869094c3 0x29961e883d3099d 0xe32533c3ef0919 0xde2534c3af0496))))) (q (q (q (q (w 0x15f21bcc37b03d6 0x2154422437b89a2 0x111a3e2c7c5108b 0x29ae246848f08b6) (w 0x29b602d80610191 0x29be0f481ed06ed 0x15dc2be845d0889 0x29ce1f6803094e3)) (q (w 0x29d646581f91219 0x1c2253bc23d0831 0x12442464a7990a2 0xc6c191839c94f7) (w 0x29fe42d874894fb 0x2a060f380030f16 0x210a541c247049a 0x92c153484390c6))) (q (q (w 0x2a1e0f8860a950b 0x1d263a587490005 0x1af23a5c02d0919 0xa041374a898da6) (w 0x1e8e43187a29517 0x2a546c4b307a9 0x2a460128a8f81de 0x1c8a3afc75f0f95)) (q (w 0x7e430547cb8da6 0x2a562ca871e9527 0x2a5e03280670cc1 0x198254cc439091d) (w 0x29e254dc06100c6 0xb0434e4a798c3e 0x19e432c4a9d8952 0x1f964ce87e4953f)))) (q (q (q (w 0x90c15c499d8d3a 0x28562d18a149543 0x13b42be4aa38ae6 0x187420c4aa582f6) (w 0x2aa60bd8576954f 0x1f1c414c83d1051 0xa0c14482b48f8f 0x2ab611682b49557)) (q (w 0xe32557c24b0c9d 0x1f1e125864f0f8e 0x15ca558c863104d 0x12cc2464ab389ca) (w 0x2ade2f78650956b 0x209a55cc7a10545 0x216c3f847a38f46 0x1f82413c7d10fe3))) (q (q (w 0x166c4fc47e190b6 0x2aee21c857c93f3 0x23e255ec6650e49 0x150c1ea4abf86be) (w 0x2b06297852907c2 0x10ec216800b09da 0x23b2561c5cb11da 0x2c562c5cb0876)) (q (w 0xfca561cac30252 0x14bc2948ac7880e 0x2b2e2e688ea9593 0xf842964ac39586) (w 0x23ba567c549159b 0x23b2561c5c71586 0xf542168ad18b96 0x14b429785070a92))))))) (q (q (q (q (q (q (w 0x2b0c015802f15a7 0x2b562e388ee9587 0x2b0e2e688eb1586 0x12244e38a0515a9) (w 0x141c0138ac308e2 0xac017852d0a5e 0x13ac2be4ad79596 0x2b6e332869a95b3)) (q (w 0x85a40ec8551039 0xfac24748559316 0x23ac2588a049317 0x2b7e2ce857895bb) (w 0x121c26f83e107aa 0x2b8e02f848a95c3 0x137c0058add15c2 0xf52570c8eb09da))) (q (q (w 0x16742448ae587c2 0x2b9e2be8a3f00be 0x15ca574c59d07a9 0x16742b94aeb8b36) (w 0x4a4577cac115db 0x2b9e5758ae70016 0x2b845738aeb15b9 0x171c2e588ef11da)) (q (w 0x2b0c56b85cd11d6 0x2b5e1d788a89587 0x11c456e8aeb15a1 0xac017852e95cf) (w 0x2bce28783d495e3 0x2bd623189c70a52 0xf52573cae715a9 0x172c4768aeb15da)))) (q (q (q (w 0x2b9c56a848707c2 0x9c017848895cf 0x2b9e5738aca95d7 0x121a57bcacf11d5) (w 0x23ac56e8af987c2 0x2bf6017852c95f7 0x2bfe57384df15a1 0x2b745758ae115a1)) (q (w 0x173457f8ae711d6 0x3bc2944ae195aa 0xf542a1859b0aee 0x28f421d842d0016) (w 0x171c2e588ef11da 0x2b0c1f583e10436 0x28f6565802f15c2 0x15da561c4070a51))) (q (q (w 0x10b41ea4ae788ba 0x173447788eb0a86 0x2b8427685250b8e 0x2bae0058ad1147a) (w 0x2b5257fcae100c6 0x23b427685250a92 0x2c51e8aff0b96 0x123257fcae100c6)) (q (w 0x23bc580c8eb15ba 0x2bfc51e85c70b9a 0x2bae5758aff87a2 0x170c2e289fd11d9) (w 0x2c0e0f682d893fb 0x2b165708ac515d5 0xf5426f85430a49 0x28f42e488ed086a))))) (q (q (q (q (w 0x2bac4fe88ef15fe 0x2b1447549fd95c2 0x150c29649fd93fa 0x27664ec852c958b) (w 0xac51e8ae115e2 0x9c51e848d13fa 0xf524fecacb13fa 0x231a51ec5430a92)) (q (w 0x2b861ab835f06a6 0x29ca575c3ed0a5d 0xf54005852d082a 0x10ec26f84ed1336) (w 0x2b0456a4415885a 0x23ac21689fd082a 0xd5220acad10b9a 0x1214569499b85b6))) (q (q (w 0xdf220acad5082a 0x105456549fd83d2 0x29ce2e68adc882b 0x29ce53984891595) (w 0x23ca569c24b11b1 0x121c5654aff8cba 0x2b5420a852d0bce 0x2c1e28483d4960b)) (q (w 0x16741ea85cd15ed 0x2bba57bc8ed0b36 0xa402f800b01ee 0x23b458284150916) (w 0x2c162cd8ae895df 0x15e2577caef1595 0x10544768aef15ee 0x7a416a44158b96)))) (q (q (q (w 0x137c56042d585ae 0x23b44758add0956 0x2b5420a85cb0b9a 0x14942b58afa85af) (w 0x166c1ea847107c2 0x105656a859d147a 0x2bbe47885ef11e5 0x122220ac4151595)) (q (w 0x150c51e8a05085a 0x2c01685250a92 0x15dc4758a9101de 0x105456a82d70b9a) (w 0x2a4620a8576940b 0x281454880670ae5 0x17c5394a05882a 0x10ec5654a7380ce))) (q (q (w 0x105456a8a730af2 0x281426f82d70a46 0x942e68b00882b 0x3cc26f84150016) (w 0xb5c56a8a050a46 0x20a432742d795a2 0x6162588184882b 0xa8a502cab90d35)) (q (w 0x282c3d44a739402 0x282e11782168f53 0x3d4548c85506a9 0xc53f87d09573) (w 0xb9454047d1879a 0xcac37c4a7f85ba 0xd52568c7331597 0xc041d14ad58602)))))) (q (q (q (q (q (w 0x16ec1e985bc95ef 0x16f625485de8b77 0x20fa57dc067091d 0x13ac294483f9022) (w 0x169c21985789603 0x2c2e4b4894e9613 0x121a586c5150d91 0x2b0c2974b0f8872)) (q (w 0x22f404388789587 0x2c46095800a917b 0x25ac2ed4b138252 0x2b9c2be4b15837e) (w 0x2c5e18086ce95cf 0xd3a58cc6130bf5 0x218c3c04b1b85ea 0x2c7e3698986963b))) (q (q (w 0x21aa590c97d0bb5 0x1ce42b18b23945a 0x2c9e2e18585164b 0x108e20e84230fa1) (w 0x2ca620784050c31 0xe32595c5f70d91 0x152c2944b2d93e6 0x15cc0338444965f)) (q (w 0x1b1437a4b318aee 0x11a43474b338642 0x19441c386be966b 0x148c290851a966f) (w 0x2cee332864a9673 0x2cf6011840b0089 0x255c3fdcb1d0ff5 0x1ce258ec16d0ace)))) (q (q (q (w 0x2cfe41e886f90de 0x15562ab855507a9 0x155e21081610acd 0x7ba4b7c96f0ffd) (w 0xe6a5a0c00b04b2 0x177a5a1c3210656 0x22424e81c112d6 0x2d1e0af81be968b)) (q (w 0x187c29e88530e11 0xf5426f844290a7 0x33c00e80449693 0xfac2974b4b81a6) (w 0x2d3e2c28566969b 0xae25a8c9470d99 0x1cfc1e44aad955a 0x2b8e0338ae296a7))) (q (q (w 0x176a435c86b0e71 0x1f8a5aac56513de 0xc21487550f9a 0x2d6633f865696af) (w 0x25d43844b5b885e 0x203e41f880e92eb 0x1a5a41fc3010d95 0xcf25aec621094a)) (q (w 0x2cfc3f549b39366 0x6fa5b0c47f16bf 0x2244b94b6392e2 0x2d9e24d869696cb) (w 0x2bda5b4c06f00d5 0x125c2ef4b6b84d2 0x2dbe29e85da96db 0x85a5b8c57f1641))))) (q (q (q (q (w 0x218c4354b73845a 0x255a430c86110c7 0x1654590497192e2 0x2dde0778a9096eb) (w 0xd4a5bcc8610e3d 0x2c825bdc20906da 0x1f641e64b7d8b0a 0x2dfe01a814c8fb3)) (q (w 0x20ea5c0c9e10e3d 0x2cfe34b883b967e 0x9aa5c1c2691375 0x21ca5c2c3070012) (w 0x2e1e39c838f0ebe 0x1ef25c4c43d0015 0xb429447bd8f9e 0x12442434b8b8a4a))) (q (q (w 0x122c0148486971b 0x2e464be85d8971f 0x123a5c9c1df0bd5 0xebc1c54b95804a) (w 0x2e663de8340972f 0x2e6e5c583f30a49 0x85a5cec5cb0e71 0x2e7e1a6834f0056)) (q (w 0x1b825d0c5310bb1 0x187c30246e1862e 0xd3a5d2c5ed1747 0x106c3304ba781e6) (w 0x2eae10586169753 0xbdc3654bad8c72 0x1f541e64baf8dd2 0x2ec61f7861a8fab)))) (q (q (q (w 0x264630a89910c35 0xe343e1c8630f85 0x2ece195839c90c7 0x19725dac0270919) (w 0x5b41c74bb78836 0x2eee1eb852a9773 0x2bb25dec0350195 0x8cc31f4aed8866)) (q (w 0x2f060b68566977f 0x149429781270ab1 0x1f5e3eb83cc9787 0x1c225e2c4330ae5) (w 0x25e61af8b9d12f2 0x1be25e3c5ed0d91 0x2f2636486cf0642 0x1c0a5e5c27d0ce9))) (q (q (w 0x894317480d901a 0x1772317c6050c16 0x2f36044847b1456 0x7025e7c97d0bb9) (w 0x1fae3f5883d0f0a 0xf3241ec08908fa 0x20443ff4827904e 0x2f460be857c8fff)) (q (w 0xe2a5e9c10b0a35 0x150c5cd47c38f86 0x195c034844297ab 0x4442954bd78cb2) (w 0x2e744bd85dc97b3 0x2c8c2b2497b8b0a 0x2e760b18b238e72 0x2a5edc59b12ed)))))))) (q (q (q (q (q (q (q (w 0xfac2924bdd81e2 0x2f865ee852897bf 0x27125f1c0890381 0x3ac52549c58462) (w 0x2b4628a8ad09497 0x29624e8c5c713a1 0x172c4ab4a598242 0x2dee0918b7a92af)) (q (w 0x28ea5a7c5c3169d 0x17345a24a3b8b5e 0x2df62e18b7c968b 0x20f25aac5c316a9) (w 0x171c4bd483d8b9a 0x1d4e3a9800292f7 0xa3aac7550005 0x1d3c001474d8e9a))) (q (q (w 0xe3a880028e9f 0x79a3a8c78b03cd 0x1e3c0f3478b8f1a 0x79e3c881e68f1b) (w 0x1ce21e6c7d30799 0x20443be473990e6 0x1db63e7876c8efb 0x20523bac7cf0ee9)) (q (w 0x216c3ed478f90b6 0x1d9e42d87668f23 0x1d323ccc85b0f31 0x21743c5474d90ba) (w 0xf3642e83cc8f17 0x1e323a7c84f0e9d 0x213c3ea478d909e 0xe41a80028f9f)))) (q (q (q (w 0x1d4a3e9c8070fe5 0x201c3eb4753900e 0x1d963e687648fab 0x1de23b9c7cd0ee5) (w 0x1f343cb47798f9a 0x1e7e3e6879e8f2f 0x2cca3aac7cd0ea9 0x172c58e47cd8a16)) (q (w 0x1f6e2358a3a8faf 0x2d123f9c06514b9 0x58c5cb480783a6 0x20561a289d29023) (w 0xd5241ac021042d 0xff44c2484f804e 0x1894313898490b7 0x21ce505835490bb))) (q (q (w 0x274e00380f31521 0x9b251dc2830791 0x3dc1d1839d0506 0x20ec34d4a5d8012) (w 0x2cce3a987b0963b 0x2c325a2c15f0715 0x142c3674b0d8a12 0x18c2234b978d96)) (q (w 0x155a5f2c48d090e 0x162c2ab4be792de 0x2f1e2688bc697d3 0x9b25f5c75b0d35) (w 0x2d7c23d4bed943a 0x2fbe3aa87f496bf 0x18625f8c4d10d99 0x1fac23d4bf383e2))))) (q (q (q (q (w 0x1fae0e78089093e 0x14a258ec6651639 0x13442bb4bf5824e 0x2fe61f8852e97ef) (w 0x1c8a5fdc4d90845 0x279c23f4bfd90c2 0x204435a856497ff 0x1ad439148118e46)) (q (w 0x300614386908d6b 0x301632b8c038cc2 0x2a603c1110a59 0x1f544184c09804e) (w 0x2a339c27f0ce6 0x19bc4c2483180c6 0x199434b4c0b8ce2 0x303e21c8c04981b))) (q (q (w 0x2042608c4d10a51 0x1592408c58b02c6 0x274a609c1610b16 0x3a408649d381f2) (w 0x14ba60ac1b50362 0x10845924c178052 0x209e41384dc964b 0x2e4260cc01507bd)) (q (w 0x16d41ea4b918936 0x17b435f4c1b8b66 0x307e2688562983b 0x308637584e117a5) (w 0x1c12419c7571065 0x308e315869d044e 0x1492612c6650e3d 0x13ca613c3d709a2)))) (q (q (q (w 0x30a6296852501e6 0x30ae1f386330c29 0x30aa616c3e70c29 0x1f4c40b4c2b8bee) (w 0x11e23e9c5f309ba 0x253a60cc47b1832 0x17dc5e4494f87e2 0x30c62fb8656985f)) (q (w 0x1c22619c1670ea9 0x138436446e18dc2 0x1b843814c358dd6 0x30de093852c8dc3) (w 0x1b2a61cc3e70c31 0x113c23c4c3b8dda 0x117c2224c3d88a6 0x30fe0b9800a888b))) (q (q (w 0x16663e788030b31 0x200e33d84330cad 0x15cc2bc84ed13d5 0x11e4027842a93d7) (w 0x11840654c4188fa 0x2fe60958bf89887 0x2f2a622c4ed0015 0x187c34b869d08b2)) (q (w 0x31261eb852c988f 0x312e22c844f0c95 0x176a626c3e70a49 0x2f224f0c72313c2) (w 0x1b4c6124c4f961a 0x5f421f8578984b 0x314e525815298a3 0x315630d84090c2d)))))) (q (q (q (q (q (w 0x2f5a62bc1790739 0x31662fb8c3108ba 0xc2262dc3f10a59 0x31761d1839f063a) (w 0xcf262fc7b7037d 0x5d41cf4c6185b6 0x2a632c26918c7 0x3ea633c1250242)) (q (w 0x5645034c6981fe 0x307a503c5770d9a 0x3e452e4c1f8836 0x31ae337869694bb) (w 0x31b61e883e71851 0x1af2637c1111821 0xd32638c2db09a2 0x39c0874c738602))) (q (q (w 0xf5263ac15502ae 0x300263bc5a90b4a 0x300632b866108d2 0x31e63c6879b04a5) (w 0x14b263dc49b179d 0xbc10a4c7d87d2 0xc2a63fc6170c2a 0x32061aa83530636)) (q (w 0xf52641c67b0cad 0x9aa642c54f0a8a 0x195c330868300ca 0x322631b8614990f) (w 0x316a616c6371859 0x118c4a24c8b8256 0x19fc1ea49458a1e 0x2dc09981c2991b)))) (q (q (q (w 0x323e0b985768267 0xc225acc43316b1 0x32461cd839f01ea 0x324e3a8879904a1) (w 0x325643688450d71 0x187430a4c978bde 0x326e17f83549933 0x55264ec32b0ded)) (q (w 0x134c5fd4c9f807a 0xc0412f839a97f7 0x328e27886ce9943 0x15ca652c117037d) (w 0x14ba653c46908be 0x118c1ea4ca98222 0x32b6180839c9957 0x1b32606c49b1819))) (q (q (w 0x2e7a657c6e905f6 0x17dc6164cb18602 0x20461d788109967 0x25da65ac3eb0c29) (w 0x10bc1ea4cb78a0e 0x32ee143826a9973 0x32f61eb85ef0c09 0x14b265fca590015)) (q (w 0x123a4cac3ed132a 0x26c0054cc18136 0x10a2662c09f1987 0x1b8a214ca1b0fc2) (w 0xc4e35c86bf0626 0x1b8e28a850b12ed 0x12323f0c2e90ea9 0xfac4fd89951062))))) (q (q (q (q (w 0x3326407869a998f 0x14b2665cc770af1 0x2f7c1f58cc701e6 0xf441f08c28998f) (w 0x333e030848a999b 0x32da668c43d0cc2 0x1f3439b4cb78a1e 0x320e2178c8299a7)) (q (w 0xf72081c10301f5 0x181c1e6801b0fba 0x335e1e687dc99ab 0x181a66cc3d10b71) (w 0x1c5a0fac62703ea 0x106c2454cdb8a3e 0x337e013821499bb 0x1b7e3ea884b0dbd))) (q (q (w 0x2c9a670c45d15e5 0x1e244ab4ce389a2 0xc6427f86de99cb 0x33a621e848a99cf) (w 0x33ae27781290a51 0x33b627086e70d91 0x339e3928ce70e3d 0x33be278817b0af9)) (q (w 0x121a4aec42f12b9 0x12b45464cf1885e 0x2be62598af8951b 0xc1a679c3e117c9) (w 0xc141d14cf5863a 0x2c1e22e8b0699ef 0x212a176c7af05d9 0x12142ba47af8faa)))) (q (q (q (w 0xf5c53d484b8a5e 0x33ee1f7848e99f3 0x323a67ec24f0ca1 0x141c2794cff89e2) (w 0x14b40798bde9a03 0x3bc5a64d0387d6 0x104c4c84d0581ee 0x21443814d078c2a)) (q (w 0x203640685de9a13 0x8521f1c3e31911 0x11941ea4c89845a 0x16f4407869c9a17) (w 0x187c34e480f8952 0x343e4dd839c9a1b 0x16f253cc76114f1 0x190a664c4a91992))) (q (q (w 0x1592688c4130472 0x17dc4c84d1382c6 0x1be40f686909a2b 0x3cc00547278e4e) (w 0x17e268cc02b1a2f 0x346e13282b70422 0xad268ec3ed0a59 0xe7a68fc65d0d4a)) (q (w 0x15342964d2184c6 0x14bc242857c9a47 0x9941d14d2589da 0x34a62fb86609a4f) (w 0x2662695c3af0e49 0x2bac1f6852d0a0e 0x34be13483a29a5b 0x122a698c53d1641))))))) (q (q (q (q (q (q (w 0x122a699c09b0976 0xed40f74d358146 0x1d5269cc3b91a6f 0x1d4a69dc16502d2) (w 0xf5269ec16702d6 0x257a69fc5af0b5a 0xc741d14d41885e 0x1b4c35c4d43873e)) (q (w 0x351e0bc839e9a8b 0x322601382ad1911 0x352628885070d91 0xe7a6a5c09d056d) (w 0x1a9c15a4d4d84ca 0x35462fb8d489a9f 0xae26a9c0a3091d 0xae26aacaad0432))) (q (q (w 0x1acc58c4d57805e 0x2ba62878ae89633 0x2a2e15b8a8b0571 0x35662bc80f70ae5) (w 0x158a6adc2070c2d 0x110a6aec5db13de 0x357e330865908be 0x1b826b0ca2b08f5)) (q (w 0xc141ce47af8f5e 0x33c11b8b3c9ac7 0x3a40da4d658196 0x8cc10c4d678362) (w 0x30c42fb8c029ad3 0xbec37486ca9807 0x2f1e5e38b3a9ad7 0xe6a6b6c2070565)))) (q (q (q (w 0x7026b7c39f01ea 0x2a6b8c1610b96 0x35d60778d7380be 0x35de1f6809f0911) (w 0x35e61f6809f0919 0x15da6bdca150aed 0x15d26bec3d50a1e 0x121c247894500be)) (q (w 0x1b4438b4d7f8876 0x149468c852c9b03 0x3616012800a9b07 0xa8a6c3c6ad0569) (w 0x1ea41524d89941e 0x362e18e83c88f53 0x34042964d8d8512 0x15e42848caa9b1f))) (q (q (w 0x36462028cab8afa 0x1b3c3648321060d 0x27664ec848c9b27 0x2b226cac66d0e41) (w 0x13ac3674d9789da 0x1b2419086ce9b33 0xc1c3674d9b89d6 0x31726cec4eb1b36)) (q (w 0x101c6be4d9f84c6 0x3686297852915ce 0xd4a6becae71af9 0x1a46aa4da3841e) (w 0x3696246848b07d6 0x185430d82330429 0x2bac283852c9b4f 0x11a43484da987da))))) (q (q (q (q (w 0x198465d86569b57 0x1e8e3d1864e9977 0x53a6d6c3eb0c35 0x36442454daf8816) (w 0xf9c1ea4d91891e 0x36ce1f58da69b63 0xd3a6dac4d10d7d 0x85c0f5822f0616)) (q (w 0x1f1435e4db79902 0x36e6160887a8f8b 0x133a66bccd707b9 0x210c35e4dbb88c6) (w 0xa8650782a08d7b 0x2d326dec2e70675 0x27661f5898b13b2 0x32726dfc3eb0c31))) (q (q (w 0x18fc38b47338e66 0x14a40148ac6993b 0xa443484ac78a5e 0x36dc0138c809b83) (w 0x31262988c489b87 0x371601380290c35 0x35f26e3c2db1511 0x35f6297852907ce)) (q (w 0x33ca6e4c3e70a59 0x15e2679c3cf138e 0xb430d4dcb8b56 0x33762488cdc9b9b) (w 0x1b326e7c1f9122d 0x90c67b4dd181e6 0x2ad61f28ab49ba7 0x375616e83a90711)))) (q (q (q (w 0x8024cdc1f11335 0x20fa6ebc74d0f2a 0x117c33046e58dca 0x21c43f4dd98cb2) (w 0x2df447e4ddb812a 0x1a726eec8ff1212 0x1e941534ddf893e 0x378e04a89729bc3)) (q (w 0x23326f2cb7d11d9 0x35842ef4dcf9b9e 0x74c43e4d618936 0x10cc56f4de791de) (w 0x37a60af88ae95bf 0x19626f5c5950bb5 0x34c6f34ded8cfa 0x126c23d4def838e))) (q (q (w 0x37ce24d88ea9be3 0x376432c8dc1073d 0x37d604a88ea9b83 0x9446fbc7530f39) (w 0x211e4f288469bf3 0xad4159805f1811 0x37ee1cf8d6f1813 0x15b62b6850909e5)) (q (w 0x30226fec25703dd 0x48c1aa4dff858e 0x2e5c4e04e01841a 0x10844764e038d96) (w 0x381e07c857c9c0b 0x185a704c5f70c35 0xc8c1cd4e0b8bee 0x383e07b86cc9c1b)))))) (q (q (q (q (q (w 0x384611a822f0565 0x32424a8c9510c0d 0xec0a74e138776 0xae412d8a8a8077) (w 0x385e34086589c2b 0x2aac1cf4e1984b6 0xc6c7064e1b84ae 0x8d411782b09c1b)) (q (w 0x127425489049c3b 0x16142c388ba9c3f 0x22e429e888e9c43 0x244c29e88969c47) (w 0x389e18d83549c4b 0x38a646f8587114d 0x11e2715c86908f5 0x13bc5644e2d8842))) (q (q (w 0xf5c5ff87fc9c5f 0x8341aa47fd8ac6 0x38c627183d497ff 0x388445685951229) (w 0x38ce2f788ce9c43 0x357a71ac06315b1 0x9943304d5f84ca 0x2fc63688bf09c6f)) (q (w 0x16fa71cc6cd11ed 0x297a71dc3cf07a2 0x383c6b14a5f9c42 0x14a45c5812c9c1f) (w 0x38fe10882b69c7b 0x8146a54e419b8a 0x12f426083d49c87 0x9401582b69c8b)))) (q (q (q (w 0x392612d8dec9c8f 0x89c18a845310b5 0x1c8438f869704f6 0x5dc2bc485b8d32) (w 0x1a432b4e4b887e 0x3c0194e4d8cb2 0xf3c266400f8806 0xf4c26440338996)) (q (w 0x132e24d85dc8993 0x53a266c61f0d31 0xef46a34e4f807e 0x17242108b5e9a8f) (w 0x3946033817e96bf 0x394e4358ab10c99 0xf5272ac4210acd 0x5e42bb44c38986))) (q (q (w 0x30a400383f29caf 0x199459f4e5989e6 0x396e2098642967f 0x193272ec715047a) (w 0x101c4b14e5f8496 0x18e430b4e618826 0x399631a86b09cc7 0x96c733c64318fd)) (q (w 0xd4c1834e6983d2 0x39b61e984429cd7 0x39be33d863307a9 0x122a738c067030d) (w 0x2842454e738872 0x7b41e34e758972 0x262443743c5878a 0x103c32143c78bde))))) (q (q (q (q (w 0x103c6c3863e9313 0x361e21089328c7f 0x2e6a73bc0f70a51 0x1b3a73cc5250812) (w 0x1841594e7b8bf2 0xd34078830a9cfb 0x10440214e7f86a6 0x36960518da49d03)) (q (w 0xada4e5c2671395 0x8cc15b4e7d9cfa 0x1abc15a4e838472 0x3292742cae300ca) (w 0xbe41ce4ca58392 0xe7c1318bdc9d0f 0x15dc52f4e89873a 0x17403f4e8b8afe))) (q (q (w 0x3a3e08481569d1b 0x3a463ec808d0ea9 0x144e28981090ab1 0x1cca574c54915d1) (w 0x3dc2b647338a2a 0x3e111800e8adb 0x2ffa111c5cb1781 0x17242ab4bc18256)) (q (w 0x2ffe2a38c208aaf 0x2f8a609c5cb1825 0x17245f44be38b9a 0x25962e5896497d3) (w 0x2b2610c0051b49 0x2ffa055c0ab000a 0x153c66640ad8b66 0x33362e28df097ff)))) (q (q (q (w 0x383a265c5c50995 0x17146b04da5860a 0x367e0048d9e9ac3 0x2c925c8c5c51721) (w 0x17343f54b258b92 0x37c6143868c8fd7 0x383e3a78769012d 0x3a4e033856f088d)) (q (w 0x3a565cb86f90d95 0x320260bc025182d 0x1c0bf4e97841a 0x17bc303417f800a) (w 0xbc3088d689d33 0x242424e888c9d37 0xf161e2832e9d3b 0x3a7e04081f1056d))) (q (q (w 0x1b3a750c3f30a59 0xc0c5a04ea381ee 0x19943264b4185ee 0x1946044ea591f6) (w 0x185c62a86429d4f 0x3aae24d847c9d53 0xd963c587bf06c9 0x1efe495861f1279)) (q (w 0x9aa756c6c70bf5 0x3abe32c865700d2 0x3ac6441849f11fd 0x3ace32c8dd90d21) (w 0x24ee493861f1275 0x2bfa75ac74311dd 0x15f275bc41b0842 0x15a275cc5fd0d8e))))))))) (q (q (q (q (q (q (q (q (w 0x10843284ebb8842 0x3afe1328dfa9d7b 0x4b2760c0ef0301 0x96c1594ec381de) (w 0x3b1e22f868e9d8b 0x2612764c05f0151 0x85c1a5436386c6 0xd3a765c00701de)) (q (w 0xc047014ecd824e 0x3b462d78a3c9d9f 0x2da769c56b0a49 0xbcc0f749a5934a) (w 0x3b5e28586f69dab 0x60276cc6d311a9 0x3b6e6b7839f00ce 0xe7276ec61f0e09))) (q (q (w 0x33ea703c17b1c0e 0x288c4684cfb814a 0x1b2276fc6630cca 0x13ac5c54ee189d6) (w 0x5740ad87549dc7 0x57608a875482b7 0x2fd2772c1790af1 0x10fc5e84bf589a2)) (q (w 0x3ba66d5865c9dcf 0x3bae76a83b9073d 0xe8a776c2cd0569 0xbcc1cc4eeb9dd6) (w 0x27415c4eef876a 0x3bce01683529de3 0xc04639802b069d 0x82476a834e9deb)))) (q (q (q (w 0x101c5794ef78056 0x2b6a579c5290a5e 0xfc430c4ef9893e 0x3bf62b78eda9df7) (w 0x3bfe013802506a5 0x1bde18082f30ded 0x3c061d1805f1555 0xe6a777c1751ddd)) (q (w 0x2a6c4d34f019e02 0x3c1617983c89e07 0x3acc783c28d0cb1 0x3c2e20d857c9e13) (w 0xd32786c129069d 0x82c76a4f0f841e 0x1f2a788c34f06a6 0x2fc4391486190c2))) (q (q (w 0x1ffc42f8bf18aca 0x181a789c8710ec2 0x4ac1a94f158c3e 0x3c660bd8c089e2f) (w 0x7ba78dc2e70679 0x7ba78ece0d1c22 0xe7278fc36b06de 0x2ecc41f4f21876e)) (q (w 0x1940348ad89767 0x13443e2838e9e47 0x1f162bc857302b2 0x35ba4d1c0891345) (w 0x7e44644f2584ae 0xbd41a64f279202 0x3cae0af88ac9e53 0x26b2796c1c112ca))))) (q (q (q (q (w 0x1e0a3d1c24b0f46 0x242a3c1c6bb108a 0xf52797c8ff0842 0x5b47954f31897e) (w 0x3cce08885289e57 0xb5c46f8d311121 0x3cd60b088a69a63 0x226e0fc81171135)) (q (w 0x3cde0e781d11105 0x45c04381f914a9 0x3ce6448887b11c2 0x27a615189e908f5) (w 0x3682150c2a10e71 0x104c49f4da189d6 0x103449f4f3b8812 0x10ec73c4f3d880a))) (q (q (w 0x1b3430680f10016 0x14545868ee3127e 0x2b6479d83d519c2 0x13ac2bb8ae71b42) (w 0x132c04a896c9cf3 0x3d060af8ca49e7f 0x9a43308ead0745 0x30ea756cbd102fa)) (q (w 0x97c70b4f4385f6 0xe8c32a8b169c2f 0x3d160bd8cef09e2 0x3d1e767870d107d) (w 0x13ac60b8af1134d 0x19643528f089e93 0x3d3677b83529e97 0x3d3e1818dd1069d)))) (q (q (q (w 0x1a426e8cbdd1ba1 0xdac096446d88da 0x3d46004800506e6 0x16da7a9c09511fd) (w 0x3d560d781ab00f2 0x3d5e20880bd0085 0x248a7acc94311e9 0xa944d688d103f2)) (q (w 0x3d7611a82d29eb7 0xb4a7afc6651cbd 0x3d8606780cb046e 0x14a27b1c3010d99) (w 0x3d9e07c8f6581e2 0x2c724fec1ed13f9 0xa340674f69893e 0x15fc0d84f6b8526))) (q (q (w 0x3dbe10282b69edb 0x31aa3eac58d0fa9 0xa446fd4c6b8942 0x99432c8eb31e96) (w 0x3dce1388eb29ee3 0x3dd62c8858d0fb1 0x2d0a7bbc43f0cc1 0x31cc74a8d1904d2)) (q (w 0x20fc1808b171356 0x14e45b649ab9d9e 0x1f562c887d496db 0x2ec27bcc8170be5) (w 0x18d46ad4f7b8422 0x3a1e0b88e869efb 0x3aa20ffc01703fd 0x1d5a7bfc6171d06)))))) (q (q (q (q (q (w 0x3c027c0c35d06b6 0x5c40054f0184c6 0x3e1603781aa9f07 0x1a627c3c1710739) (w 0xdb40f74f898e3a 0x3e36040848c9f17 0x33a27c7c4f11551 0x99c15a4f918136)) (q (w 0x294604c8a509f27 0x1932508c0991421 0x16142ee4f959052 0x3e6605182b49f2f) (w 0x10e46ac4f9b84ce 0xf7e3ef83de9f3b 0x3e7e299853919ad 0x3462756c43f1d59))) (q (q (w 0x10e45c74fa18876 0x26c21d848a9f47 0x3e9e0b487489f4b 0x398a7d4c5a10af1) (w 0x19947294e63840e 0x3eae217865c9ca7 0x10cc32e4fad8cf6 0x12745e74faf8cf6)) (q (w 0x3ece0f883409f63 0x3ed639286490acd 0x2fc650b8a2d17e1 0x3e5a7dbc1f10561) (w 0x46c3a44f978952 0x441fe87d09f73 0x115c024850501ae 0x6fc2ed85dd0e46)))) (q (q (q (w 0x217c0cb81950382 0x1f043be875d13ca 0x57c2ca838b0f92 0x317a024c5c7075e) (w 0x35e2e3816d0b0a 0x35a20cac7fb0aad 0x161c6894457804e 0x3f628180fc8a0b)) (q (w 0x122a3bec2e70f85 0xcea3e0c9491b76 0xd026b4c35d03e6 0x3e9a6ddc2a7037a) (w 0x7cc3a88fa782ca 0x37546dd83ad03ee 0x1ef45078b870712 0x2a026eac7390ebe))) (q (q (w 0x4647dc4fbb86ba 0x3ef62fa86069f73 0x1aea7dfc5390bb1 0x205c0f385f10dae) (w 0x24404687529f83 0x3f164da82a29f87 0x3642701ce03069d 0x3f1e3308a9b00ca)) (q (w 0x19727e4c4210445 0x1fdc2a04fcb84b6 0xa3432e43cd879a 0x12fc26145418502) (w 0xf6424b84788987 0x10ae3f187d90856 0x2f723fbc077019d 0x368c1a68e7d1c8e))))) (q (q (q (q (w 0x83c2fc4fcd841e 0x2eae11e8baa9f9f 0x19da61dc2f71875 0x2ac432848339066) (w 0xd327e8c5ef10d6 0x25927e9c31d0646 0x10845574fd5812a 0x3f5e1018e7e955f)) (q (w 0x15027ecc1090785 0x379447d4fdb80c6 0xbc659982f09bcb 0x2cce49e85851225) (w 0x318a4b6c96d0bbd 0x28ec1d14c6384c6 0x1ddc0b74a3b873a 0x29415b47778e9e))) (q (q (w 0x3f7e15b88be9fbb 0xaec04081f1053a 0x38607082f09fc3 0x1222178c0a51c7d) (w 0x362439c4e3f87ae 0x3f8e0518aac9b13 0x1c8a7f2c05b0365 0x1a0c32e4fe78b0a)) (q (w 0xe7c6c583a28d07 0x9947784fe984ca 0x3fae0f889a69de3 0x25ca7f6c25f0d05) (w 0xae27f7c8bf1bea 0x126c4444ff1814a 0x2c5243fce1f10fe 0x18e430c4b1582c2)))) (q (q (q (w 0x3fce28a86f69c3f 0x177c2c2849d11f9 0x16145fe4ff58bb6 0x3fde16282b497fb) (w 0x2afc4494ff984ae 0x3fee12f8dec957f 0xada7fec0950385 0x3eaa7ffc2c90406)) (q (w 0x32e432b4fab8cfe 0xedc0f74c8d991a 0x7e45064cb98776 0x11340488e90941b) (w 0x159c6b884d909ee 0x28b41fe87890aca 0x21ac5e787391642 0x2022748c1610b0e))) (q (q (w 0x3a44459495192a2 0x161c58a492f925e 0x2fb65f6839a962b 0x1e12800c49b12fd) (w 0x194c222500397d6 0x25ec476444580d2 0x22342c28880a00b 0x402602f8180a00f)) (q (w 0x402e45a81611221 0x21f2806c49d12f5 0x198c801500f9f62 0x6560ca8d70a023) (w 0x163e2c9858f0fb1 0x1f0a2c9c7891ae1 0x82c73f501385b6 0x405e2108886a02b))))))) (q (q (q (q (q (q (w 0x35c280cc1670fa1 0x1154339501b8eba 0x1fda339c71f0e46 0x11342b347f7859e) (w 0x160c4358bcf145a 0x407e12e8eeaa03b 0x6c2810c25d073d 0x1c0c0502380ee)) (q (w 0x3b547905025800a 0x2dc40d8502783de 0x40ae19081eea053 0x40b60028007030d) (w 0x6b23fbc4bb0fed 0xf04811502f80f2 0x6c47ec81aca047 0x11bc6b38e709fb3))) (q (q (w 0x40ce08581aca063 0x4240a650358b4a 0x3ef63c78fbca06f 0x3b3264fc36d193d) (w 0x3e1a81cc36905ee 0x1bc0654f8785fe 0x97c33e8294a077 0x40c40d8429580ee)) (q (w 0x40f611a8376a063 0x15927dfc4971f7d 0x24aa5fdc56717f6 0x1994482503f8b0a) (w 0x20406750419206 0x16043ec50438576 0x20d61188834a08b 0x411e4998585121d)))) (q (q (q (w 0x41261e1828f0359 0x32661eb8c9916cd 0x32524efc9df1151 0x1e1c1b3504b8da6) (w 0x15ee268857a86cf 0x6f43aa901d0fb1 0x1e1e04680910376 0x2ee2826c1cd1151)) (q (w 0x161c4544bb98496 0x41462c38556a09f 0x109e0b584270ad1 0x3a62829c28103dd) (w 0x158435f505583f2 0x164e2c988008ac3 0x248c4968edd1261 0x239476e88e69003))) (q (q (w 0x1edc6b8505791c2 0x74c43b47b78b0e 0x8547544877839a 0x22e40af8a68a0b3) (w 0x23a2534c8e7127a 0x164c5f4505b92ca 0x49c6298ecc8b27 0x20f624e883c97d3)) (q (w 0x2392629c09511b5 0x7345a34db99b72 0x116c01f84c6a0bb 0x281282fc0cf0192) (w 0x22ba502c2430cc6 0x74444950618396 0x41961df81eea0c7 0x419e44a853d120d))))) (q (q (q (q (w 0x1a74152862b1bad 0x14f4473462b8582 0x222c29e8874a0d3 0x176c2ee9067093a) (w 0x1e243b68132a0d7 0x41b60888fee8267 0x41be69482871861 0x41c6452853d1279)) (q (w 0x22e2834d0691121 0x161474e50738b2a 0x41c283ac5df0bb6 0x24f283bd06b0b0a) (w 0x41dc83a5073a0e6 0x419c24d889ea0ef 0x227e2e785db0bba 0x7460e981d110e9))) (q (q (w 0x1c9243ad0411211 0x23ca820c9092082 0x419e20d842120de 0x6ac0d885170219) (w 0x32ee21c8cbaa0df 0x26aa280c5010f5d 0x9456a47af8bee 0x14bc0178ac89357)) (q (w 0x35245e4507986a6 0x24547128ff4a0f7 0x41ae8359077200e 0x245283bc45d00d5) (w 0x184c297505ba0b6 0x23a40b68914a0fb 0x41a482e8e22a0ff 0x4206683852c9c47)))) (q (q (q (w 0x21ea841c4630b6d 0x6fc043888102da 0xf4c2ac50858386 0x29a65348930a10f) (w 0x24d22bac1770ae9 0x3582844c939163e 0xfac8404d61812a 0x330621e8cc0a103)) (q (w 0x27ea845c9890919 0x26245ef8c6d1f42 0xfac65a8d071322 0xbc6db49899d52) (w 0x40524c8c9d31902 0x126c4b64fa183d6 0x4056844893692db 0x38aa844ca630cb9))) (q (q (w 0x14b2715c809093a 0x9a4330508d87d6 0x38a671488dca11f 0x214425084a50a01) (w 0x1d844bf8b21131a 0x58446e45018c3e 0x8ac1b25091914e 0x2c6e08f8b1aa127)) (q (w 0x292a315c0170c55 0x3b3429481510a1a 0x187c54e5095824e 0x425e0178216953b) (w 0xa940b481650c55 0xb0425489730382 0x21c43ae81d3010e 0x1ce441b8a0f153a)))))) (q (q (q (q (q (w 0xb04407462b8ec2 0x2d1c4ab88aca133 0x2ade1258ab6a137 0x19945bc509d8836) (w 0x82c11c8616a13f 0x273e4e782a2a143 0x2a851c2690015 0x2af448850a58876)) (q (w 0x1a242328f6aa14f 0x34c447350a98d16 0x33c2088044a157 0x202483544118192) (w 0x3a4e22e8e92a15b 0x11b27abc01d1ead 0xa5c7ac42938526 0x3a1e1da8e8688db))) (q (q (w 0x38b2508c2c51421 0x170c2824e2d8b92 0x3d662e3905c8a0b 0x256a213c5cb084d) (w 0xbcc5d945cb81e2 0x2db62e28b6c92b7 0x37425d9c3051e89 0x170c7cb4dd1800e)) (q (w 0xa5616782949e8b 0x317a765c0f51d95 0x171479f45c78b8e 0x1260e6804898bf) (w 0x378a58ac5c31629 0x170c3db45cd8b9a 0x378e77e839e8f6f 0x4ca5b0c5c916c1)))) (q (q (q (w 0x170c7484133839e 0x3a160518e849d23 0xa5277ec5c51f7d 0x172472a42958772) (w 0x170e2e18bfc9cab 0x1eda58ac1cd1629 0x17245fd47b7839a 0x17262e489a297f7)) (q (w 0x3a42215c5c50855 0x127423d45c5839a 0x13261e884c89347 0x363a5fecc25110d) (w 0x24426c7cc170052 0xa1c0f74e91899a 0x3cfe3328918850f 0x15dc2b983031ca1))) (q (q (w 0x2c7c3df4f978d9e 0x297c4304fbf92ea 0x417648f891d1242 0x3aca857c6650999) (w 0x80c51050b18522 0x42ce17f800a9443 0x24ea176c00305d9 0x220a49dc9751f7e)) (q (w 0x405243bc87720c2 0xf5c603493b9276 0x1f7e3ef83dc980f 0x2e6a7dfc5ef1265) (w 0x40562758aed147a 0x26227ebc1eb1fad 0x32d46d690810466 0x2d161d78b449313))))) (q (q (q (q (w 0x3042626cc4d07a9 0x313c7cb4c118a62 0x41004c4f89d6 0x87c3c587ad0f2a) (w 0xe34153827b0622 0x280412589ad1772 0x5b43c0878513e2 0x243474889128003)) (q (w 0xf5c0f88a468403 0x1afc4cd860a84f7 0x14a429684d107ae 0x1e560f88a8a8f17) (w 0x16f23d6c2ff1e19 0xf5c5d1499b83a6 0x3e5e0778e889d23 0x418621e908919d1))) (q (q (w 0x39f23c5c5ef0f15 0xc0c78650898406 0xad46048e34a16b 0x2647c94e359e46) (w 0x42de0948a1e9f27 0x78285cca5f1641 0x78606880cd00de 0xd4c85dc231042d)) (q (w 0x42fe6fa82a6a17b 0x3a5285cc5cf2171 0x2dac2fc90c192b6 0x215456a50c38602) (w 0x12a443e48558602 0x2dc65b88578a18b 0x2a4271fc4911c7d 0x432617f90c78252)))) (q (q (q (w 0x1974245828d14c5 0x99c21e80a3056a 0x433636985c2a197 0x326a867c5150d99) (w 0x296e08f8a5b1416 0x49c2948c711521 0x14c447d88f70da6 0x1e2e093878a98e3)) (q (w 0x73486181751151 0x30046ac50d18016 0x3e464050d38872 0x5dc66550d586aa) (w 0x43662c28abca1af 0x409a86dc5cf0e8d 0x37f286ec39f0776 0x2a86fc3a31e42))) (q (q (w 0x3e1e1de8c631f0e 0x7bc1018e1d18e5 0xe8c1db83bb00be 0x38761808263135e) (w 0x2dc2870d00111d5 0x12d42444b7180d2 0x15f42bc8523142a 0x3fbc871c09b0876)) (q (w 0x24480c50e58222 0x2d8c36a8583094a 0x2634590897f12e6 0x426443e90e511da) (w 0x11c08888bf0c3e 0x23b280cc7190a02 0x5d40be88a9162a 0x224c29e800b2032)))))))) (q (q (q (q (q (q (q (w 0x2c5647881290222 0x2dcc85d809b03c1 0x25fc57088eb0922 0x21f42e78a792002) (w 0x14f4478861f2132 0x2c5400588bf1126 0x22a42e288ec83c3 0x2c560ba817d15c3)) (q (w 0x78683190c903c1 0xef40ec806f2051 0x54a80cc5c51152 0x27fc2bc8969146e) (w 0xdb401e90e10876 0x23b45b8839f21ba 0x21f4093800b2032 0x23dc478861f2132))) (q (q (w 0x22fc093885514b6 0x5ec0b88ae0946f 0x23dc51b8b150016 0x28de45f812710aa) (w 0x22fc43e883b1539 0xef40ec8f849077 0x13cc2e2850d1152 0x2b8647b8b1511da)) (q (w 0x2dc686e825d204d 0xf464f81d917d1 0x2b8426f8b7106da 0x215447b8b151076) (w 0x296c09385290016 0x23c445f8a370a62 0x2e444a488ea9077 0x1840d8857f1836)))) (q (q (q (w 0xbfc005806f00d2 0x22a41de839f073a 0x71c2e78de7039a 0x7344fb88a8946f) (w 0x2c64f8b7095c3 0x379c2988a5b024e 0x20ec0e38ae1146e 0x78686d85cf03c2)) (q (w 0x223c44b85c51141 0x24342e289269077 0x27fc1ea48a19162 0x42cc1ce492787c2) (w 0x7860f088f4946f 0x2c56475857f0f25 0x438c4758df512d9 0x426443e897111da))) (q (q (w 0x2364449861f0a7a 0x22fc86d811111e2 0x41124b6c12703c2 0x177c2ed8755094a) (w 0x3d825f4c53d0226 0x22a40ec806f2046 0x176c248857f0b0e 0xa7c5c350198bbe)) (q (w 0x335c3c38a4701ba 0x224c80c85330a72 0x3f54040809117d2 0x1d7440e887d12ca) (w 0x21b4315901d1012 0x5b44b8876110e2 0x22fc47888d911da 0x1acc6db462b808e))))) (q (q (q (q (w 0x409e60d9022a033 0x40a60658f61007e 0x436c0f083310c55 0x2c848008b148c57) (w 0x23ac3f68eaa962b 0xf5c49388711bea 0x14c4294852d09be 0x436c4b6862b162a)) (q (w 0x40cc1ea462b917e 0x40a425a84af1836 0x311a4b6c06f0136 0x2e842964eab8b02) (w 0xf642108eab0222 0x126c23e8ccd07ae 0x25b46fa88eb038a 0x418c0e6816d1152))) (q (q (w 0x1d743f68a9d10fa 0x1d844388809106e 0x1c6447888d911da 0x219a5d0c1c7117e) (w 0x18c82f849b0576 0x1bc4b6857911d6 0x379c0e688a90b56 0x71c2e788f120c6)) (q (w 0x78486d862b1742 0xc3b8811c8c57 0x2594048808d17d2 0x21c480e88090eba) (w 0xe0b689710ec2 0x106c21c8ab711e5 0x176c280857f0af2 0x21ac55887611012)))) (q (q (q (w 0x224c0938a1e8ee3 0x43824b6c5310a7a 0xc476896d0ee2 0x236445f87190662) (w 0x6ba3b8c00b01aa 0xfc60d902320ca 0xf040d54a1f807a 0xda41b681ef00ee)) (q (w 0x22a407f8a1f029a 0x418c6f3811f039a 0x23c40058771038e 0x18ac0f090db0b9e) (w 0x3fc0ec814c8c57 0x287e07f8a1e8ee3 0x3e442448cbd11e5 0x1404800849111d6))) (q (q (w 0x21b440e861f12fe 0x1a5c3238c46956f 0x187c2b485650ba2 0x36da323c5390a66) (w 0x181432388ed09d6 0x14b429483d709a2 0x14c429e8893024e 0x207454e887d156e)) (q (w 0x21c443688370ffe 0x187c45f87190ec2 0x19c02f800911e2 0x3540014ba182b2) (w 0x356484e88f28007 0x23ac00188ed12ee 0x2c8428090010afe 0x21ac55880f70e32)))))) (q (q (q (q (q (w 0x2fa629885288007 0x2c07780f70006 0x236445f83311742 0x306c39b400391e2) (w 0x32c7b08289007e 0x13342488663019e 0x2e863b0883710ce 0x2e8415f82bd06c9)) (q (w 0x25d44c683170da2 0x21f4097861f0662 0x22fc3b08837153a 0x2fd42b24ba191e2) (w 0x1ffc5d085310ba6 0x73445481c710e2 0x734454817711da 0x56402c805f20c6))) (q (q (w 0xf47654ba18006 0x3bc83181830ee2 0x32f60b9904c97eb 0xd5c54e8bf510f9) (w 0x32f43b08975106e 0x2c07780f717d2 0x23c430f80031742 0x42ec0664003917e)) (q (w 0xc3154a9d96e6 0xe47a90db03c2 0x210c4768bf70d7d 0x2f3c435857f0b0e) (w 0x23ac479849b0bde 0x23dc1018fe31e06 0xb6c47888a903de 0x98c1d183010bf6)))) (q (q (q (w 0xe7c1de83b70776 0x1d9c50d41e184c6 0x16f404b84a50b02 0x2024800897f1642) (w 0x191c748462b8ec2 0x14c45f484d10a5a 0x444008901d0c56 0x23644b8896502da)) (q (w 0x1ffc3ae8761106e 0x18ae436881d10e2 0x191e296827b1901 0x14f444981271b42) (w 0x18ac4768b150a62 0x1c64478886d103a 0x388a3b3c0470012 0x389258ac111024e))) (q (q (w 0x444093906912ae 0x78414b876696e7 0x1d9e1338f7683c3 0x78600181e121b5) (w 0x124424d8ae311d5 0x22a44768587179e 0x21f25d0c17d02ea 0x1d844048ab70b7a)) (q (w 0x2fa42758646956f 0x20740888ab70a62 0x18ac4368b6311da 0x2e84023800911e2) (w 0xc14b90db0e32 0x78402f806702b2 0x18ae0948c9a83c3 0x2c17f90df0406))))) (q (q (q (q (w 0x385479481ee8c8f 0x12341eb8a4703e2 0x23ac43e80a11ffe 0x40042de83570922) (w 0x1d844048a7912fe 0x435255bc86d103a 0x33ac5f4852d04f6 0x2c55b85310252)) (q (w 0x6aa13dc86d103a 0x9ec4784ab783b2 0xc86d864704f7 0xbfc1d1464783c2) (w 0x413c4764ba184ca 0x5c45f48b2117eb 0x2c07b80ef02f6 0xc13d864703c2))) (q (q (w 0x3e1c82641e183c2 0x71c7c2904c84f7 0x191e185831d063e 0x29e265ec5ab0aed) (w 0x7c41ab86091892 0x187c3238c81069e 0x7ba711c86d103a 0xf5c2968551204e)) (q (w 0x71c0f882030c12 0x49c82685cf1bce 0xaec73e4e25a0c6 0xd5c53c85d70d3a) (w 0x388c81c8e2506a6 0x21b441b881d024e 0x418c13d861f0ec2 0x2c47885cf1bce)))) (q (q (q (w 0x388e1de8a3684f7 0x47c58d8e2506a5 0x33ac86a4b1ba0c6 0x29e4712853117d2) (w 0x207458d835706d2 0x418c08f861f10da 0x248268e2311e2 0x78400190db04f6)) (q (w 0x23b475d88ea84f7 0x19842688b1b91e6 0xf5c2f6852f091e 0xd4c0f886090c0e) (w 0x3896831812706ae 0xf5c15d8fb70c11 0x14c42eb852d0d3a 0x20740938e2514f2))) (q (q (w 0x21c443688370ffe 0x23c4831861f0ec2 0x17c032904d02ee 0x29e22ebc15900ce) (w 0x3dc5f488f1131e 0x175c00580f501de 0xe0f0800304f6 0x10a20f0c03f0195)) (q (w 0xc47a427b809e 0x175e18f81b28007 0x328a712c0df104d 0x30442b24ca38606) (w 0x3aae43887ff1642 0x80c192814b06f9 0x42d4675835501f6 0x3aee094830309de))))))) (q (q (q (q (q (q (w 0x3b2e5b181111d55 0x6ca001c00311f1 0x141c7504f038a32 0x3882750c4f307a2) (w 0x37b47824f298e7a 0x9a454f83a3073e 0x20ec3c588b69e0b 0x3b2c298853d02c2)) (q (w 0x20744228f291642 0x22fc43688a1125e 0x22dc3c588b29077 0x14f40b0888f1162) (w 0x413c5908ecb0a62 0x3c14436881d108a 0x23ea447c0030bf6 0x1a466748a18e7a))) (q (q (w 0x24be5be88a0916f 0x2284449871918e1 0x21b4422892f0a7a 0x2647764ccf8006) (w 0x23cc3c588929e0b 0x7ba3c5c8f111ee 0xad41018f29858e 0x4444b980810572)) (q (w 0x294c7f18f289eef 0x14b427983d107e6 0x24bc2988f770a52 0x98c77780090006) (w 0x224a447c88f199e 0x430a638c53d18e2 0x223e001888f0e7a 0x333e54d8f4b0569)))) (q (q (q (w 0x2a447c88f11d9 0x3e164478f77a192 0x3e1e2c28673179d 0x23ea5d0cba10015) (w 0x23ca7dbc8f7163e 0x3ffe47888f7078e 0x14c4296902787ae 0x4a464d81f11f6e)) (q (w 0x2c39e87ad06ae 0x223c0018f851742 0x17e439e90c09937 0x3e1618083a304ca) (w 0x223c0018c9b1eee 0x326e5be88fa911f 0xa7dbc97111b1 0x2dcc6db492f925e))) (q (q (w 0x23a40888970a053 0x2b22822c73d1b6e 0x2df48224ea19d42 0x21c43ae90290012) (w 0x223c814c0090006 0x3ede0888fb6a08b 0x28c0f890270919 0x12447db8ea11902)) (q (w 0x1e2a7dbc00912fe 0x21147db85310a7a 0x4114447886d103a 0x25f64be90749f6f) (w 0x28c2458d4f0cb5 0x224a6a7c267087a 0x3a840938c9b0a7a 0x3edc1338a9f1a9e))))) (q (q (q (q (w 0x2400185fb208a 0x2ee65dc89329f6f 0x2ee2813c16d1d55 0x1ce43af90270b0a) (w 0x2a4416d88d90e7a 0x21c43ae800316e6 0x4116497888f117e 0x416c4b880dd0f0d)) (q (w 0x1d7c438875d1772 0x34d446d47878e72 0x13445938b250836 0x14c409384910a52) (w 0x16145be8d31179e 0x1cf42e788e311d2 0x1d745b990269773 0x23ec698c58510e2))) (q (q (w 0x411439e8bb91936 0x2df25dcc88f0006 0x34c644788d91a62 0x1b1c6688fd51211) (w 0x14b427089c91522 0x326c2988b7317d2 0x22fc00188710eba 0x223c7db8bb911b2)) (q (w 0x2726001873d1a62 0x3e6c69a86a70cb9 0x3ec2353c267087a 0x23a443d88db0b0a) (w 0x1a9c1338f050e7a 0x3e6e16590889a63 0x3b2a667c267199d 0x40e4838816d0b0a)))) (q (q (q (w 0x99c7828d3112fa 0x273439e81ef0d4e 0x3edc5dc89c91f36 0x2fa2353c88f0006) (w 0x14c45b9852d1322 0x223c438875d125e 0x2c18190c692fb 0x2e324bec6a712fa)) (q (w 0x217c7c349918836 0x182437e88fb0ec2 0x21b440e85390a66 0x1a4c7ff864511e2) (w 0x4a4298852d07ae 0x43540f8873d0006 0x2c094892f17d2 0x1bf600186a7111e))) (q (q (w 0x25f437e8ebb0015 0x80c15946a78d4e 0x1a9c47646fd8596 0x223e6908a368d4f) (w 0x25f64788c9711e5 0x17bc479843f1889 0x15dc2bc84d1192a 0x27263698b210afe)) (q (w 0x211447b88fb18e2 0x2a51bc8f110da 0x14c485b857d087e 0x28de51b86a6971b) (w 0x272647d89c911e1 0x2fa42688ccf12f9 0x25b4449800b024e 0x23ec36989c90a7a)))))) (q (q (q (q (q (w 0x2e9a4bec5fb11ee 0x25f451b49c981f2 0x274c6db497d8d4e 0xc39e897c946f) (w 0x101c205815292fb 0x2e9e861800a82a7 0x1a9c4be84eb0aed 0x13c45688f629773)) (q (w 0x31c61808ba7073a 0x2c542fc85a51791 0x1d742758529171a 0x31c459088710a62) (w 0x2ee42bf86a712fa 0x121a353c0030e7a 0x5c485c497d951a 0x20ec4764b158016))) (q (q (w 0x1a9c0018f7702ea 0x2e365b98be89077 0x37945c68b73146d 0x20ee41d88710eba) (w 0x2c5435381752171 0x49c4494a378d4e 0x28dc29e85310a52 0x2c565478528946f)) (q (w 0x5d47108ecb11d9 0x56451b80f70016 0x1e240df4a378d4e 0x444093906b1026) (w 0x240ac8e851d42 0x1a9c032883b1e0a 0x1dfc856483b8006 0x2ee67508b73024e)))) (q (q (q (w 0x2c54780f717d1 0x1a9c41d8a8f9bca 0x31c60be800a9077 0x325e47d85951151) (w 0x34c60bb8d219642 0x348600581731a41 0x21143c54d319a62 0x14f4298886d103a)) (q (w 0x1e2e353883b1a62 0x28dc41dc17b0015 0x1e2c2fd86a7152e 0x28dc81488ec946f) (w 0x3c146a78bb89a63 0x240328de51a62 0xc3c585fb0d4e 0x3dc0054a37946e))) (q (q (w 0x1a9c51b8a8e9773 0x17ec54b8d20946f 0x14c485b800a951f 0x1e2c51b8a97151e) (w 0x2dda3c5c5fb0d4e 0x1cf43c54a3781ea 0x1cf474a478b8006 0x3dc00580651686)) (q (w 0xc1808b17107e 0x2a3e2fc878b0d4e 0x23a2497c92f11d9 0x3aac2c2873d0f0e) (w 0xc39c878916e6 0x22fc47686a702b2 0x24bc29c8533151e 0x2b8c7fa89148f0f))))) (q (q (q (q (w 0x202424890071936 0x24be3b0897f1642 0x2dde0f7903920e1 0x2dcc47685851d55) (w 0x24bc5bb87390f12 0x1947cd8f051bfe 0x1cf435381590016 0x2a3c001878b0f0e)) (q (w 0x24be07a8ea28f0f 0x17e43c586a70f0e 0x2c0bb8c4e8f0f 0x1e1c497873d18e2) (w 0x1e2c35380030bf2 0x7ac7068cb08f0f 0x5d450e8a610792 0x1cf4005806700ca))) (q (q (w 0x263c4c34a8f8602 0x1b3436880ef17d2 0x2a3a4c7c0f501ee 0x1b1c5484a8fa192) (w 0x1ce43c48b8d16e6 0x19e44768c9b152e 0x2c03380650cba 0x1e2c3c38003151e)) (q (w 0x28de3538a370d4e 0x19c02f80651a3d 0x2dce2408442951f 0x96c15a86b10cba) (w 0x7bc32082c70cfa 0x270410183d107a6 0xd3c1aa86cd064e 0x2c07a80ef01ee)))) (q (q (q (w 0x1a9c51b873d151e 0x28de3c587870006 0x143c5cd86a31ce5 0x13ac2b985c107a2) (w 0x5dc32e86790cf6 0x2c033805f00ca 0x1e1c00186a70b9e 0x1a9c4c78a370f16)) (q (w 0x191c1a846a78f16 0xf40f78eef06d2 0x26c3fb80cb153a 0x3a8403784bb116e) (w 0x173c6f381c70016 0x1e1e8318127209a 0x23dc47690cd11f5 0x379c0e38f55074a))) (q (q (w 0x1cf43c5d04d0b9e 0x41343c380ff14b2 0x1e1e353800320c6 0x2c75084bb15c5) (w 0x418c09385cf1bce 0x1e1c83181271572 0x43423c3c6a70006 0x418c1808a5b13c6)) (q (w 0x34cc56447f7a09a 0x2d3c2b2841b09a2 0x12ec7c8498f8b0a 0x263e4c788a0946f) (w 0x28b446c88ed02da 0xc005812710d6 0x1a9c2e78de720c6 0x3fc27780fa94b7)))))))))) (q (q (q (q (q (q (w 0x1fdc52d8303023e 0x1e1c3539063209a 0xc4c788ec8f0f 0x418c0ac800b024e) (w 0x21ac51685cf1bce 0x42ec0a647f78d4e 0x3bc074887306a2 0x1e1c83187f701ea)) (q (w 0x332a3c3c6a7038e 0x15444b487f7886a 0x327c80f81ee90e7 0x49c54882f310e6) (w 0x418c2e78de70016 0x23ea439d04d038e 0x49c548498f997a 0x2c439864720c6))) (q (q (w 0x1a9c2e787871bce 0xd5c85e87708c8f 0x25b439e88fb163e 0x47c2e78de711ee) (w 0x1e1c323904d20c6 0x2f22323c0030d4e 0x15f42d5843f0bf2 0x1bc81a84eb0aee)) (q (w 0x173c6f39063038e 0x47c6344873a09a 0x21cc00584f10606 0x1e1c82690630c8e) (w 0x1e1c82689ed0d4e 0x17bc75e46478d4e 0x23cc439c8eb0f0f 0x16da52dc8f711da)))) (q (q (q (w 0x1cf47ec8a9d961a 0x12ec4358ab114b6 0x98c06785f9097e 0x2647c9824304b2) (w 0x418c0e38f0500de 0x379c16688f1209a 0x17bc82542598b9e 0x134447b88f311f6)) (q (w 0x2e8417f8e2301f6 0x2c07f811f11e2 0x1c0a52dd04d20c6 0x13442288be910ba) (w 0x15945bc83a9075a 0x16143698861169e 0x23dc3c588fb09ea 0x214447688d902da))) (q (q (w 0x1cf44358a2d0ec2 0x418c00580ff023e 0x23c412c8a5b209a 0x1e2e00186a70c8e) (w 0xf3c23186410d61 0x1dc14881ad0b6e 0x80c1b48f550786 0x3ec1aa834f09d2)) (q (w 0x1e2c39e8f850606 0x964005811f01fe 0x418c6f3904d059a 0x191c35381c70b9e) (w 0x3a9c00542598006 0x2d3c226885c8f17 0x28b436e86db0bb2 0x21ac4c389751012))))) (q (q (q (q (w 0x3bb236ec5850ec2 0x9c436e4a5b8142 0xda447688fb03de 0xd541a7820306ae) (w 0x3bc07b8be90e7a 0x23c4166878b01ea 0x9640ac90631bce 0xc32386a70b9e)) (q (w 0x33c01f8f3084b3 0x1bc04c8a6d206a 0x7ba3c5c2cd1e0a 0x1dc4479803d1c92) (w 0x2c7c35d83570bde 0xbd44c782db0da6 0x263e07f811f01f6 0x263a55cc4bb0919))) (q (q (w 0x23dc436884509da 0x1e2c00585fb12da 0x379c82688f1038e 0xc32390630b9e) (w 0x3ea4b6c6a704b2 0x3fc4b684f10606 0xc3c5800b023e 0x379c8318647038e)) (q (w 0x1a9c12c904d0b9e 0x1a9c12c904d13da 0x191e1eb8ab884b3 0x23e2353c4bb1f49) (w 0x32ac587496d84b2 0xc8c1a5498f8872 0x2dde21c8d909573 0x3bd25c6c2131761)))) (q (q (q (w 0x8d46fe4bb19d9e 0xc2a627c2b70572 0x7ac0f483511e22 0x2baa634c6431cba) (w 0x31c60038da909e6 0xe8a64dc0071b1d 0xae445f4d1f84c6 0x34c6031848c9a43)) (q (w 0x12ac0c284e11581 0xc0c27786ce9a67 0x2b3c7188ac09a9f 0x363e21a85729583) (w 0x365a6dbc50d029d 0x2b8c2bc4d978252 0x340c0054dff8876 0x38862768aa89a07))) (q (q (w 0x15ca6c7cd8f1661 0x612711cb31087e 0x2eac7d04e3189be 0x3aae2168a3c9d47) (w 0x22fa58acb150aed 0x2c1c6004ebb9a4e 0x2cc2765cb0d1792 0x1fa767c3d309ca)) (q (w 0x36c449f4f118516 0x3e161318d549e63 0x14927c3c447091d 0x3b40864f93880a) (w 0x2fde5fb8a889f43 0x43a7d2c2930cb9 0x3ec60a78155064a 0x1d827dbc4650cad)))))) (q (q (q (q (q (w 0x2afc4634fd585ae 0x242472a89149fb3 0x25bc72a4ff59266 0x409e853890ea03f) (w 0x285c5168ff50aca 0x94296502985ae 0x5b42b250458052 0x5b480f504b85ae)) (q (w 0x413e044888ca03f 0x420a82dc96f2095 0x3cdc44c44c98992 0x31ec48841d183a2) (w 0x25be16b896e98f7 0x7244494f379caa 0xe1455e41c99152 0x1ffc42f864f1caa))) (q (q (w 0x21bc43887611052 0x2c8282fc2d70cca 0x3f24488506985ae 0xb5c8098f129f93) (w 0x11a458685be9e27 0x3c4a809cc590bee 0xf442db506b82c6 0x38ac2ee5071879e)) (q (w 0x22e16b849d0116 0xb5c475900f11dd 0x3c4e0b68f129c57 0x378616b81f91bc1) (w 0x403e475901f11e5 0x31642fb84691539 0xb5c2bf900e953b 0x407e268905aa01f)))) (q (q (q (w 0x15fc8078a9d1736 0x23b416b874520e2 0x28b472a88f2a0b7 0x417a83ac2d710d6) (w 0x41d4475505f8842 0x403c476507582da 0x41ae1d7906aa107 0x22a2844d05b11e9)) (q (w 0x42762bf9099a0d6 0xb5c6178c1f1805 0x2f241eb8ba4983f 0x412c47884d10a4a) (w 0x42742d685af183e 0x28b4841857f2112 0x416c436881d10d6 0x308a5d2c8f905ae))) (q (q (w 0x2d9c2998c0b0e3a 0x187c24d8b911dfa 0x23ac47a88f111de 0x20dc4288f130752) (w 0xb5c438876113ca 0x307e40584ca8e3b 0x2e9454e871d11f1 0x23b4841905b0afe)) (q (w 0x404c69f8a9c8e3b 0x2e9638e900f1966 0x2e6c2bf84d12095 0x21ac516874320e2) (w 0x1c7616b871d174a 0x2f3a40ac0f11029 0x41145de4ba585ae 0x23ec38e88ec977b))))) (q (q (q (w 0x15fc84c88ec8e3b 0x403a5e7c71d1da2 0x32ce4768bcf153a 0x23b279fcf3f1235) (w 0xccc305500fa0ea 0x17647668473118e 0x279440e82db0446 0x21b45c38357145a)) (q (w 0x5b436e886b10e2 0x3c4c1d688ef11e2 0x19742f6824305ae 0x15fc47588f90cae) (w 0x156422e84690a62 0x15fc80788ed0a1e 0x1c7428785b720e2 0x2c82199ccb3179e))) (q (q (w 0xccc2a988ef20c6 0x1c745e785310afe 0x126c488433385ae 0x2e4447a447391fa) (w 0x1c767e4892c8dbb 0x23ea5e7c4211675 0x344c45943338666 0x21ac51682d7164a)) (w 0x44484d4cb385ae 0x1d7465984d10a52 0x659c2d710e2 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5821333838919515698717910599327758),(1,74962256289190918019096670),(7,1188999232510689289),(25,1080987069898670224),(29,65289410570967669760229511),(36,563003283695091741),(69,29319845682389375690997777),(85,113261375783055),(86,1139544310682984601),(107,37782510941179011878092822),(112,34456525915544701768908806),(126,10183021592041931055122),(129,64383048328715367900954771),(153,1072084487061781021328693927950),(169,7416487435122425118868),(173,224852074258438),(174,1841985993033531402),(191,102265051635847),(193,119859250954395),(194,123709286916303),(202,32342160285471891928621070),(228,10470228001),(232,123155504037921),(240,62871558931738411075223692),(243,222104838832168),(250,13208413748962376736809),(255,10847144907794660253719),(256,911198831170329092483483123760),(273,1558296054712582203),(300,74961887142613322434355294),(317,32039633624114613744893967),(323,130304208887976),(329,138554573168781),(330,8892389092256384262289),(336,423364756406353958),(362,131953275027600),(363,95),(374,17531416866987303042629638),(376,1040445325188653191),(393,921139219441970303187357958226),(409,9298253509369731334203),(417,56826413437437686706446470),(433,299606879753503323454850826265),(434,2103172047373022330904),(435,4427475311459307946008),(444,136351858475160),(445,120410080493651),(482,623995531137845708197954027668),(483,4243233078744483151910),(486,4427619444241717592088),(495,1837524727892598790),(497,1121523315976560841),(520,435805674616520401644369838214),(522,1914089222441615402),(529,27506161805062804009533446),(531,1558304301049856011),(532,32039633624114613744893962),(533,67797402372312750923445173886997069834),(546,130305953980587),(555,1049465169229701263),(566,131951059410991),(569,8855419053355559501905),(609,132505379938449),(612,76170591772482038329360528),(613,12987016787981905813536),(614,13577348635934797389872),(640,2515318406800869481697668827381792),(642,12765583798204147130397),(649,74961665934843113161072789),(672,129206173704365),(682,123709622419609),(683,12765628834750780792861),(688,111829881506892948152139803),(694,133055739748507),(698,8117553796212875042955),(701,990912328102002771),(711,1837521980522823709),(713,37782879876059934501347342),(716,37480131907821365445066780),(733,1135030266232520860),(734,106389641527148872540094481),(737,563013731606028348),(738,517967289568845853),(739,3579082725447983906838),(740,409871000759697425),(741,103366643605651),(742,43433863675926),(747,66497856869826268782346380),(789,102816619479187),(791,891425031574052344718489616454),(792,8338468814851498491950),(799,70428415436174596618125454),(803,1085481319381712967),(825,7707625169460437423097580949741640),(826,37480722275689318188646444),(833,1058458625931321514),(835,8892375592454766067885),(851,1085487920612253835),(858,114852565067372739238002739),(862,1878064824006098994),(878,1080917243057602639),(879,36272091640008665385730100),(880,931043344219167655751412547668),(881,1103511116020621519),(882,9335174031210079281335),(891,9298262511619103187123),(894,1085468127255675049),(910,856727051368718100774339076155),(915,9150688574425945243852),(921,134706416558269),(924,3539038),(932,213856219643910),(933,936862532081139847),(934,216055242899462),(935,218254266155014),(936,213308745809960),(937,222652312666118),(938,224851335921670),(939,224853617901608),(940,3449143),(941,3481969),(942,3514655),(943,3547451),(944,3383390),(946,3350797),(947,1058470171944280203),(949,3514641),(950,3547409),(952,55616380669045303061651592),(953,3350807),(954,3547417),(955,27202970889757340920266758),(956,3350811),(958,4243174508307478405146),(959,3383583),(961,1292596872448065586),(963,109412029908202684592807978),(964,3547423),(965,4888602985113667842125120987603083),(966,218256548134952),(967,3187043),(968,3187015),(969,990912328437547147),(970,8633913992243559088167),(971,3350823),(972,3186987),(975,3350827),(976,3023151),(977,32644945066125572801159182),(978,2482270),(980,34155991687194967395319822),(982,102816686727315),(983,76171477315286115515064503),(985,3088695),(987,436899197002948622),(989,1292563332980850710),(990,3547447),(991,9298276032309361516649),(992,72543814313632103021019278),(993,423371354281492506),(994,544759813427198308464242081834),(995,32644945066126123295170586),(997,14020088512500852293692),(998,136355885244595),(999,218258695880776),(1000,3099395317538511470598),(1001,4206317070399232958482),(1002,1824026575072108616),(1003,3394610777814538125334),(1004,224306009833544),(1005,68010231737543660301041803),(1007,1837511533753065478),(1008,15089954596491553226758),(1010,3023183),(1013,4169319985712596197393),(1014,3514703),(1016,3187027),(1017,1090000867430719627),(1019,8080597252170094690443),(1020,3383643),(1021,2842911),(1022,492728548786953075409384194062),(1023,3514715),(1024,931005871798913197877985361976),(1025,1085496717980950733),(1027,436897547668373521),(1030,299616552193190518950048956448),(1031,279805884528897659532103385105),(1032,7708172398800109287982643586490397),(1034,102266997989527),(1037,3023207),(1038,3449191),(1039,3481959),(1043,4206235996809310306322),(1044,3481963),(1048,111610229284998),(1049,37480832969660159670714408),(1050,126455515504777),(1052,1697919188905623600),(1053,986391133134340230),(1054,3579024173155269951505),(1055,1099011914909311159),(1057,3416435),(1058,3449203),(1059,3039585),(1061,66499000698578620929720463),(1063,824256598411174023),(1065,2454451367624149564049094705676313),(1066,73450729886136376067539078),(1069,63145794036037720617211347521329856569),(1070,36573880323514957748928556),(1072,4612231017210527318076),(1073,423371354281426970),(1075,4464621029226762076208),(1076,3383631),(1077,3407966),(1078,3440734),(1079,3473502),(1080,3506270),(1081,109415387251655096578826282),(1082,9298240005716868702286),(1083,123155772473377),(1087,1080977169931051089),(1095,6936818045462168944774),(1101,8486186851289478258711),(1103,7140022271288023457882377219178528),(1104,1974396),(1115,114363102224523),(1118,819750799357165583),(1120,8264925050529462878257),(1171,9335038906177552965786),(1175,133605830647955),(1181,5111781311528574055185944001839160),(1183,133605361385670),(1184,95665095319569),(1185,95667176218673),(1186,14832836817),(1187,1139545412208287850),(1188,113813011112078),(1189,84122774159498),(1190,13872496542763753201752),(1191,127008089776263),(1192,1589827849979445286),(1193,9150621011627119288416),(1194,9150621011629736509529),(1195,1288079525166710806),(1196,783720353071489158),(1197,8966135536155247419546),(1198,1058459725644046478),(1199,932357836364963985),(1200,3449209),(1201,1094503917638443206),(1202,1288079525166710798),(1203,1062978718232862859),(1204,14564294809),(1205,2892063),(1206,9150620989088540139614),(1207,347),(1208,423388396711575574),(1209,51679194169358),(1210,544992735825428536),(1211,1058466873409683663),(1212,4464580490232643117081),(1213,563003285842821152),(1214,1085484072322023622),(1215,436900846807679008),(1216,36574286196931022469922886),(1217,8855473062466563088465),(1218,3099395317540793450536),(1219,544999332895195192),(1220,9150675063626660593871),(1221,127007486197902),(1222,4464634545523806421080),(1223,8670956116774760267930),(1224,113812741693515),(1225,133605428519114),(1226,118761216139399),(1227,119311240405195),(1228,977397681265098894),(1229,12987016787982040104977),(1230,1508768004556062768),(1231,116562259992721),(1232,71334740879533037279838348),(1233,100948885029553636389298190),(1234,111526358554691710335696904),(1235,1058448728514674830),(1236,11142297321521979711530),(1237,8965959893569615552647),(1238,11142315338119512449038),(1239,1094478076094898346),(1240,1044962120431952007),(1241,423369154989801494),(1242,2482463),(1243,108205613165563492789141574),(1244,106389641527148872540037137),(1245,1094477525801844870),(1246,981898531575742554),(1247,1013423728900579470),(1248,1135043461982617785),(1249,14020088512500382261301),(1250,109962371203209),(1251,14027399318),(1252,116010826260627),(1253,1062978716488294539),(1254,1085496714558021771),(1255,28411527860067136100843534),(1256,1288082823433101326),(1257,1035943925054292115),(1258,88521223381088),(1259,121504357154906),(1260,127007485771918),(1261,1044962122311065775),(1262,1139547611231568050),(1263,103912170799132),(1264,309520072249205632218914324512),(1265,1139513522008596634),(1266,3514721),(1267,3481935),(1268,232756908816962640674497576974),(1269,990912328102027398),(1270,120407060603014),(1271,2892123),(1272,3416379),(1273,2580767),(1274,707150362641645626),(1275,102814874558598),(1276,1013431426891784399),(1277,127007553347786),(1278,136351858401432),(1279,1139531116141191322),(1280,3481903),(1281,1396217593001721878),(1282,71635164107590728847581198),(1283,777500098112323837167787278395),(1284,1292563883072208918),(1285,1035929630799093894),(1286,3800452647788931833870),(1287,3547439),(1288,96218878451851),(1289,1040432131183337622),(1290,139103053766856),(1291,3416445),(1292,1121496924475826326),(1293,213310893555784),(1294,103366643826827),(1295,626446022704158281875865084041),(1296,8670811988390934077609),(1297,1062978718233223343),(1298,98416693690502),(1299,1139547611231699122),(1300,1094504467595583658),(1301,2892111),(1302,3416411),(1303,1094503917571162290),(1304,108203104070562660382826534),(1305,2744607),(1306,1085494517078286505),(1307,1085496716705276043),(1308,7674777888649368436870),(1309,9298001285247925452954),(1310,15101272268),(1311,990912328639307915),(1312,1044962120432017583),(1313,1040432130981970062),(1314,15100354663),(1315,13208413754460270542886),(1316,8634085096041432768608),(1317,116560246309013),(1318,66196252509633430609363084),(1319,1008926173768187931),(1320,842269899086766219),(1321,932347939015483531),(1322,28411527860064937077555214),(1323,118761551216787),(1324,14295441555),(1325,1085481321395208337),(1326,1053958323832209555),(1327,1135030266030686301),(1328,129206173802669),(1329,1135039063399211180),(1330,1080987070167130256),(1331,1040445877024571527),(1332,777502516148493539412450148399),(1333,8634058125027579117706),(1334,6494024117452704669832),(1335,136351858475181),(1336,8634062630277010899082),(1337,1914056233065988110),(1338,8486484158686758821927),(1339,65289669010057027776749704),(1340,4464621029226762141752),(1341,113812742193233),(1342,102816753819802),(1343,17833685210871661313736710),(1344,1918659564040838266886),(1345,32340684347767820887670790),(1346,11142315338119445266446),(1347,1612380482732572742),(1348,13651153631026661179442),(1349,8633913992245169733770),(1350,132505379938511),(1351,1085496714557874315),(1352,8486326530506415587462),(1353,13208332681418425950255),(1354,14020088509751603503133),(1355,129207784136843),(1356,1058466322848465038),(1357,129207784038539),(1358,623995230714383416589069009102),(1359,1139543212648317098),(1360,96218408665131),(1361,1139531116342493384),(1362,120410080764051),(1363,7969930299079226622057),(1364,990912328639144083),(1365,103915594293390),(1366,96218677321870),(1367,109411771653779054783848495),(1368,3416427),(1369,1094495670428672202),(1370,1085481323139809415),(1371,56825306493165181198278796),(1372,6973693518111768363158),(1373,1058466323049865370),(1374,14020088508102268911676),(1375,136349642858551),(1376,1013423729303273619),(1377,14094508182),(1378,123709353934998),(1379,1035943376841785487),(1380,1035943376841785478),(1381,1135043461982617789),(1382,118761148981398),(1383,123708951306390),(1384,136355885326525),(1385,102261762416683),(1386,1094477526070509718),(1387,85770296074299),(1388,133605361270938),(1389,13577366650333239574576),(1390,123709286916174),(1391,1058469622188712090),(1392,842258351462817825),(1393,114363102093451),(1394,116562125750471),(1395,120410617782426),(1396,123709890978009),(1397,115462613680263),(1398,1058469622188753101),(1399,128658296430691),(1400,14094229639),(1401,121510129402006),(1402,121510129442966),(1403,1094477526070542490),(1404,132505044336841),(1405,932353984919879819),(1406,118758464209031),(1407,129755929460842),(1408,133605361385622),(1409,1080963428250878096),(1410,123709890977992),(1411,121510196502728),(1412,1139539913039519898),(1413,112163474841735),(1414,133605831188693),(1415,1058466322915647686),(1416,100615448576138),(1417,12282159242),(1418,8117553799511946641542),(1419,1094498968359362743),(1420,124807925784691),(1421,104580717454789894455574554),(1422,4612194984015461744688),(1423,4612231017210527285304),(1424,436900847076180000),(1425,423388948615282714),(1426,481935743771099215),(1427,563003285842837578),(1428,127007620407462),(1429,1099011915513651410),(1430,1292566082363932698),(1431,136904298872982),(1432,8634067138824709456076),(1433,9298276025712023183453),(1434,1135037413930541228),(1435,7505387856700126030729720984199195),(1436,9003002016999626956948),(1437,13356005721448725102666),(1438,109412682498185),(1439,4612194984016132948048),(1440,73448995856160252103032966),(1441,134702725243050),(1442,1414199006430904349),(1443,10551960980964577091606),(1444,7785453852792479875210),(1445,515043509127709532471063355532),(1446,127007687565462),(1447,12765709902292852490266),(1448,9335146991469098057834),(1449,1013413832088191132),(1450,29319845736440270149648410),(1451,32039412254177976394006534),(1452,1139539913509396685),(1453,1139539913509298381),(1454,13577312604388663763017),(1455,481935193277063182),(1456,409871001766641678),(1457,51679194202134),(1458,423381797829787665),(1459,13577312604388730871887),(1460,61057026490673648194666635),(1461,8966176068551893532811),(1462,12987052816778052313120),(1463,106389936675054052161355801),(1464,9334894775043940892811),(1465,8043721780623295242378),(1466,4612122919274195189789),(1467,1058466322848104590),(1468,563013732344250460),(1469,100616656593031),(1470,563003285842886688),(1471,55616491349509745386070151),(1472,1589839395724034140),(1473,8966176068551625236614),(1474,56221766037669437796352171),(1475,423370803921633306),(1476,1058459725509836934),(1477,14497235079),(1478,1040455772629557383),(1479,114363102478471),(1480,508960090381549647),(1481,8302025743848535433361),(1482,932356186828890247),(1483,133605831123122),(1484,1950088878576943126),(1485,1035946675645563080),(1486,3468402267056396263453),(1487,8486331036855090659496),(1488,71031291808897980798419078),(1489,13208413754460270772294),(1490,53332488618016),(1491,5111781311830436381587432015020166),(1492,129207784259659),(1493,1040455771153162409),(1494,1121523315976364201),(1495,1121529913046130869),(1496,76171477315281164759916679),(1497,8966176086144348250259),(1498,936862535235461255),(1499,129758144053323),(1500,116008879734918),(1501,118761349890119),(1502,65289668825384701358342279),(1503,1080992019110232231),(1504,100617260753031),(1505,74961665912330613857763511),(1506,1058466873409683661),(1507,896342341883292443312474710090),(1508,9298276039463033012434),(1509,37480722275689318188646449),(1510,240188780772685958084458446865),(1511,109412398870107956041179215),(1512,986403780672577675),(1513,73752592536779443454320793),(1514,8486515700934635012296),(1515,8707921672962785788108),(1516,118761350283287),(1517,8670983144970466771151),(1518,98416425255046),(1519,127008090243279),(1520,972892980246560902),(1521,1288072926284955665),(1522,8634058125577939419334),(1523,3948026620722459303965),(1524,14094090329),(1525,1914091971287842864),(1526,8633923006042299809964),(1527,186368428949510),(1528,8458366497383650343857979038072858),(1529,127558852591655),(1530,119857237205085),(1531,916142128071627735384957280306),(1532,127007687368839),(1533,856689267197407851383156326406),(1534,7707895048851962056212470370631696),(1535,1121529362753642697),(1536,9298240006267967611082),(1537,76171292834334579537576138),(1538,9298240006267967471818),(1539,14496096279),(1540,792729753094414482),(1541,37783101318056363772248104),(1542,111225787599529900205940815),(1543,76171182131347190535807180),(1544,10067058771),(1545,1558314196654506013),(1546,544757697290793403921059741836),(1547,14094033031),(1548,827042477460491789297842208840),(1549,139103053611165),(1550,1666456664415027250),(1551,15348200029416728420384),(1552,936862534161784971),(1553,113652604392412726822567977),(1554,114852565094406983399596124),(1555,14496194631),(1556,1089990971088339142),(1557,1094507216374653129),(1558,136904701657289),(1559,76171477315286115515269330),(1560,1094504467595583690),(1561,1842022277185617926),(1562,139104530219221),(1563,118760544854169),(1564,127558852616358),(1565,1139544311555612853),(1566,12322848430735546228806),(1567,986374640459923590),(1568,6775141880085588885621298107613254),(1569,62871706699349633019265160),(1570,120410684342406),(1571,61147003124512628533347499552801423432),(1572,10067058759),(1573,1630361895557636173),(1574,1040450275407184076),(1575,6899915548466227757198),(1576,1058466873409495179),(1577,927843781712404495),(1578,127008761258150),(1579,986391685037965469),(1580,73450951463264434129682638),(1581,127008089751687),(1582,8929066404872709161106),(1583,34155733486838173420224534),(1584,1396214294534086678),(1585,846779546028187787),(1586,1058449279075721355),(1587,10268893322),(1588,337600322000798704219003710184697560744082),(1589,13577366650333038387277),(1590,1089998118048170185),(1591,14496194583),(1592,1089990970483851399),(1593,1094477526137757862),(1594,534854176828936409132123234440),(1595,121510733349021),(1596,32038452888361113923944458),(1597,594277108893243268489802276896),(1598,118760745910407),(1599,8560329705972183711912),(1600,8929061901822569136274),(1601,1085496717980852429),(1602,16711885004),(1603,71032730754029767500349595),(1604,100067437764751),(1605,127008090022023),(1606,9335110971468507898056),(1607,990912328638898323),(1608,8929070911221921120426),(1609,17531343052985563827470346),(1610,522480785271013458),(1611,138548934877277),(1612,911193692718559914615343013959),(1613,1089990966658588807),(1614,616567892894588971334980010152),(1615,65288746528717261354746001),(1616,8966176069101918019757),(1617,1094498968963309715),(1618,10551960978765352484889),(1619,130306826453197),(1620,14094483479),(1621,986403230916870298),(1622,1094478076094898330),(1623,1121529911972421813),(1624,73450729886136926427529384),(1625,4746623654399369362725684432560160),(1626,127558852821199),(1627,1058466323519676623),(1628,139100906021032),(1629,71032730817082911062605962),(1630,1139531116342124698),(1631,117108257144966),(1632,1058459725174284427),(1633,932325396946477190),(1634,113809252556943),(1635,127008090226895),(1636,279807093454717274161278091281),(1637,986399382491603098),(1638,12322934001327489499150),(1639,1135036313881665675),(1640,1058470171206344843),(1641,76473708738656327737770163),(1642,7261360160768925166130698052501575),(1643,3099404326940413845510),(1644,8265136760399987286172),(1645,9187577554573945405591),(1646,113808983597131),(1647,819750800968704143),(1648,121510599155912),(1649,950328247362216010),(1650,1950108670390173718),(1651,7707625170669437038695704552898632),(1652,1058460275534053515),(1653,133605159788691),(1654,136905506963669),(1655,1094495119531794579),(1656,1058460275534569670),(1657,1053962173465305238),(1658,851282596369686674),(1659,1094477525197996179),(1660,113808983597127),(1661,1040445326933483655),(1662,13355924648406880313355),(1663,1094495670428213395),(1664,1089990971155439762),(1665,1040450275071049862),(1666,127007485812883),(1667,9150666051479267909830),(1668,1855549574715605080),(1669,130306356682952),(1670,13577348635934461657136),(1671,8965964399367460831366),(1672,1117024664621359281),(1673,104575551798932480008347677),(1674,74962367014719950362837190),(1675,116008611299462),(1676,116009685147786),(1677,68613440138143526198296711),(1678,118761148563591),(1679,842270998598467723),(1680,93469629595694),(1681,123708346933398),(1682,8080606234080112173199),(1683,1058448728716075162),(1684,1094503917571096746),(1685,14020088505352482938909),(1686,113809520967815),(1687,1058448728715903115),(1688,936862535571259531),(1689,1094498418536603798),(1690,936862535503962251),(1691,851283145454321821),(1692,103916399558813),(1693,224854087524358),(1694,222657211752454),(1695,123709890822301),(1696,1058459725644292241),(1697,102816485294234),(1698,13651153631026661310546),(1699,1139531114798727325),(1700,133605831155925),(1701,792729752825897095),(1702,1058449279075868826),(1703,133605830877331),(1704,1094503917571219669),(1705,932356186829086859),(1706,8486322025257252274310),(1707,896312544523829383),(1708,120960977551507),(1709,1044962122311000233),(1710,240188780772735502628699062304),(1711,71032730812578761746538634),(1712,34155733468823776722804768),(1713,1094478076094660755),(1714,62871485144761566481203340),(1715,8117414157133615882380),(1716,11437526291494759424041),(1717,1121529913046163637),(1718,1040428282691272873),(1719,103366643761299),(1720,1288079523354746894),(1721,85221950218374),(1722,85222285762694),(1723,936862535503716487),(1724,114363102011527),(1725,1139531116342476954),(1726,1040451924539949206),(1727,8080651300866537078923),(1728,1121523865061097589),(1729,118760544723082),(1730,83022926962826),(1731,9298212923638247186507),(1732,423364756406353934),(1733,1135011021960085660),(1734,1135011021960126620),(1735,8634067138824709456011),(1736,986402131404865678),(1737,8966135548799832473746),(1738,14020088509751536091181),(1739,8486488675486767669382),(1740,133605831172274),(1741,133605831172277),(1742,8966135553747634798738),(1743,8929066404873044705419),(1744,133605360877718),(1745,1040432681274695830),(1746,1099011912359174291),(1747,8523413684433464967302),(1748,117111881121927),(1749,1135039063399309484),(1750,127008761307302),(1751,65289410746611903719719060),(1752,127007821758663),(1753,8523413689381267292294),(1754,1666447868322136114),(1755,65289853522512868277403784),(1756,8855274904080005603375),(1757,767614100285683728870908674075),(1758,11437499272096421175334),(1759,127558852665510),(1760,76171182131347188388020378),(1761,599232499111764944048062873743),(1762,127008760782983),(1763,13651396827605965365330),(1764,127008090169494),(1765,1139531115805253786),(1766,1040455769877831815),(1767,8486511180284925698087),(1768,1099011909875818634),(1769,1094477524124196907),(1770,37782400116585637045723178),(1771,30829600828698431366184966),(1772,129207784546474),(1773,113259361722383),(1774,76170591758964634256261152),(1775,13577312602188029493265),(1776,463901001343385614),(1777,8154375214670621786268),(1778,1135026959375073312),(1779,15033565217),(1780,1008892084880891931),(1781,106390084249006641569333277),(1782,1085496717980573866),(1783,8265078190510791786529),(1784,1080994218401956011),(1785,113257281757265),(1786,13824811023),(1787,164378196393990),(1788,17531121683048928624328710),(1789,846779546095444138),(1790,842272098110234792),(1791,990912328505090187),(1792,824256600088977543),(1793,76171477315281164491440278),(1794,119853948723275),(1795,986399381686542483),(1796,1094503917571063974),(1797,1094503917638443174),(1798,102816753819818),(1799,23575750664013640577925126),(1800,101716571013289),(1801,76473487157030168680571050),(1802,6862977020473640075402),(1803,1139539913509134509),(1804,1139539913509036205),(1805,842269349196808334),(1806,9335146978823103701131),(1807,1121523314097201318),(1808,120960977428627),(1809,8117553796213143863435),(1810,4206235996809310306327),(1811,833266548525547670),(1812,8265123232005697019962),(1813,1008919575893082144),(1814,12322906976431257542726),(1815,8966153560996902494342),(1816,1013430326843285711),(1817,8486321992267675230262),(1818,8966104004910004715659),(1819,1058470170803527855),(1820,134154512908402),(1821,1135028616763613340),(1822,972892980448002194),(1823,932356183070220359),(1824,1040455770549117063),(1825,792729753027223687),(1826,123709286916241),(1827,96768768532615),(1828,1085496717980590253),(1829,1058466873409249419),(1830,129758144512139),(1831,65289410570967669760229521),(1832,914332989407846546),(1833,4612194984015730294826),(1834,12765628834750780792858),(1835,990912328639144093),(1836,599232500292505204447992463560),(1837,1117024664621359272),(1838,131957033476281),(1839,13355929156955920621615),(1840,1094503917571219657),(1841,1121523315976298665),(1842,8892393620047616409769),(1843,614090803558139179633424580776),(1844,5030631863957386563715866889134251),(1845,56221839824645732097507474),(1846,981901830581215370),(1847,8892398125847945208020),(1848,981896331680506002),(1849,1058466322915647630),(1850,1013423729169260689),(1851,118757658902675),(1852,133606300934298),(1853,1094503367748239538),(1854,96768768655499),(1855,8929061902373466046630),(1856,941344690761965702),(1857,128104850071694),(1858,1085481321395085451),(1859,102816485187731),(1860,6936818041062713122950),(1861,9298167934925336166493),(1862,918845935957803149),(1863,65288783476248604570755208),(1864,13208765039629923311714),(1865,128657693171867),(1866,9298276039463032750258),(1867,73146875099735434166681735),(1868,13208386729564038815782),(1869,128106460790951),(1870,9298086833846011830353),(1871,96768767614991),(1872,73148498570856949995421830),(1873,8929264587446643253417),(1874,13356577678601401155626),(1875,792729752087707787),(1876,9150666051479267508390),(1877,1013430327245922507),(1878,1058472370967634059),(1879,8707921672960638042284),(1880,8265069165717538734161),(1881,9298240006267967209642),(1882,2039904),(1883,1062942976655351883),(1884,8634098664021563957402),(1885,1058448728715903022),(1886,13355924648408021327914),(1887,1058449279075877039),(1888,981870491076845706),(1889,819740354534367366),(1890,1058442681200779430),(1891,1135037413930393772),(1892,927826745054322822),(1893,623996742166846378499186073800),(1894,101167352135833),(1895,8966171583096624423118),(1896,123709890961565),(1897,995415928669298886),(1898,842273747646120104),(1899,1135041812513841332),(1900,9150404784419448447030),(1901,8043694750228364476572),(1902,13872496542763753201720),(1903,500184299868763656465291255862),(1904,134156727894235),(1905,133605361385607),(1906,990912328102273181),(1907,1058466323049701515),(1908,76171182131344440615600298),(1909,6899906535768945041562),(1910,1085463728873414798),(1911,6899906541816393212043),(1912,8670811983992216232071),(1913,896317493198766215),(1914,1094477526137757831),(1915,6899911046515666509959),(1916,111225787599529898527817745),(1917,127558852329607),(1918,12987052816778924777545),(1919,101167351849095),(1920,842270998598623371),(1921,74054823978158554413744268),(1922,1085463728873414795),(1923,1058470169125691562),(1924,9298240006267967250602),(1925,120410617364555),(1926,101167352135827),(1927,1040432681274720431),(1928,918831641232777354),(1930,13208413754460270772262),(1931,101167352037511),(1932,8080516174183870578843),(1933,11437499272096421175318),(1934,842274846889312426),(1935,136901614297260),(1936,1139513522210095258),(1937,133605361016971),(1938,846779546028318867),(1939,8486430115490425069607),(1940,1085466478122492072),(1941,119857236893723),(1942,86446239585475346231984142),(1943,8265123242997524987979),(1944,8966158071747785162956),(1945,14497234967),(1946,837755298705260571),(1947,481935743771074586),(1948,38219077783379907297194162266996858912),(1949,133606300934345),(1950,133605361328329),(1951,8855491120847081283680),(1952,10551960980966120595481),(1953,1139544311555645621),(1954,106390084321065885076029457),(1955,9298253512116429856951),(1956,8966176086144348184711),(1957,1135036313881682090),(1958,6899911046515666370695),(1959,1099011912090706067),(1960,1121498024188764299),(1961,1008919572671488015),(1962,41875225666782005104206695762565955729),(1963,114910240563337),(1964,1288082823701569558),(1965,747786514375139103323181146126),(1966,1080965627274182828),(1967,109412398870107956040917039),(1968,594274089419844137426158207116),(1969,1099011913835569335),(1970,118761350127763),(1971,14496981139),(1972,37783101309054662545375249),(1973,8744693534779314937998),(1974,6936696433977169379421),(1975,792729753027199111),(1976,9298240006267967332527),(1977,9298240006267967193133),(1978,1837537373954220104),(1979,8486344547653704040582),(1980,222109000056931),(1981,1040455772629491847),(1982,1085494518957334697),(1983,74962256293718159898493070),(1984,1842038771873669164),(1985,842259452384067718),(1986,69520134529876093897367686),(1987,70730204160229230425260170),(1988,111225787617547597250011184),(1989,833266548458487961),(1990,114363102445583),(1991,1094495670428459155),(1992,1058460275534078091),(1993,118761350373577),(1994,1914089222441812010),(1995,6936818041062511763590),(1996,932341891634380939),(1997,1085468127255666827),(1998,1058466873409659027),(1999,36573585112556085078188038),(2000,954879131560116373),(2001,1058466322915647623),(2002,9298240006266356580493),(2003,213858971246598),(2004,1013430326238879898),(2005,1139539912234213546),(2006,1085496716705767594),(2007,1085496717511073962),(2008,534854175943384603354314457224),(2009,1396207697397170198),(2010,63145347823023719496319548222385512474),(2011,1058470171273437386),(2012,213858702778378),(2013,299598718729367594470465421318),(2014,117581244339748101895807014),(2015,9298212923639857995875),(2016,8195009592078595304595239553302568),(2017,222654258888719),(2018,1292559484488859662),(2019,8670987648569691422859),(2021,1062978718233125037),(2022,1040432681274704047),(2023,1053967119656804519),(2024,4243233078744483184682),(2025,103916131229862),(2026,413),(2027,8929061902373466005673),(2028,136351656902713),(2029,1058443230822129803),(2030,932341891634348167),(2031,96768164479022),(2032,3288653839),(2033,932341341543014539),(2034,66497856824778177679360139),(2035,14020088509750865256508),(2036,76170997447705630625464474),(2037,1058448728514478119),(2038,1058458625931436205),(2039,927837187058434070),(2040,932341341542989959),(2041,9298262516566905512115),(2042,856730678146176996341057290266),(2043,788225053955334286),(2044,842269349196734606),(2045,1085496717980688557),(2046,10551960991960700026902),(2047,8929278100438373679142),(2048,4169401061505166336032),(2049,1292595222710714416),(2050,981853444753719328),(2051,9298140877039728304144),(2052,981870491076804751),(2053,1080983767806246939),(2054,4612122917624323768337),(2056,1292663392767180848),(2057,623995230714383414939600142492),(2058,73450914547254989904527560),(2059,8633724794875492786192),(2060,569508639874179046496250413171),(2061,1932094270068727822),(2062,3579091738697572548634),(2063,950311204596441147),(2064,846779545893945483),(2065,76472675437228434505547921),(2066,119857237680263),(2067,940906974040123966614305194044),(2068,69291121041790809157195973726378098714),(2069,134702188298408),(2070,119859250946183),(2071,66498483964537087903039633),(2072,39216688545572550453213186462837874828),(2073,66498779112442267255906444),(2074,66196547657538609962229900),(2075,55617266144289887205113992),(2076,133602945179801),(2077,62870046285209169762017416),(2078,1116994424628740273),(2079,9298194897145512566875),(2080,940910601039015841510602686524),(2081,7674566190327541407759),(2082,14496686215),(2083,9298212975316300472413),(2084,5111711970866114490478215791067284),(2085,1558296054712647739),(2086,10469777441),(2087,1134986279256711183),(2088,12765628837499559862301),(2089,98967926169768),(2090,108203104088588605979025455),(2091,931005871798895159290219675704),(2092,614090803558139169737283010694),(2094,5111781311527983705351631355494460),(2095,37783101309053563839307835),(2096,623994324019910590635405590667),(2097,10201341985),(2098,1139514621117661341),(2099,8966158046450628026443),(2100,53332488683552),(2101,8965680620359905665053),(2102,927837190884147232),(2103,465519862336850895076083253388),(2104,1135030266232520905),(2105,9298275991627162722397),(2107,66800715464475091397607563),(2108,8486448143090188738710),(2109,9298276039463033053394),(2110,1040456322586566806),(2111,1135026965348057115),(2112,9150666051479267827862),(2114,708167595791243879978815979542),(2115,9150593986187239162008),(2117,74962256302714915336290446),(2118,127008090218646),(2119,1058470170803527819),(2120,981886983817609243),(2121,3874072990348069928984),(2122,7969822202790015107225),(2123,1035937327380496551),(2125,86446239585475346231984150),(2127,4612208498113751269468),(2128,1040455771018895529),(2129,1058448728246075526),(2130,986402131471908998),(2132,76171182140358783877128334),(2133,74961665795205130460020768),(2135,111225787635561995961163824),(2136,76171182140359338062487722),(2137,842273747645841542),(2138,133603012305043),(2139,120411020255379),(2143,1360200340318011430),(2146,79172421296209),(2148,8486344547653704114310),(2149,9298240006266692165771),(2151,1094496219781808306),(2153,76171182131347190535807123),(2154,8929174493463661822102),(2155,986399382491603083),(2156,114852565058373787260248124)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563651,get4 s2563651 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563651 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcca789c3e91615 0x26cc4634fc98e7e 0x2272807c2d71fb2 0x279448c893116de) (w 0x227616b8871164a 0x23fc47e85051155 0x24642ab88ae8a0b 0x32cc435904d145a)) (q (w 0x1cf4199455785ae 0x32ce82688ee96df 0x242a2abc55711d5 0x32cc2ab88fd18f6) (w 0xb5c7e4857f16de 0x246479782228aaf 0x364c07886ce98f7 0x14a4093905b8a52))) (q (q (w 0x17e482d507589a2 0x13442948c4d024e 0x279463d889f2096 0xdfc4358871145a) (w 0x16cc2da857f05ae 0x407c626489f8666 0xb5c2d985b50afe 0x412c83a9062a03f)) (q (w 0xdfc4358a2d18f6 0x227c80f85f905ae 0x155c7e483330afe 0xada2abc8ed16de) (w 0x28240df489f859a 0x4840a74a0985ae 0x1cb462c4c7b81fe 0x11a461a85b89f93)))) (q (q (q (w 0x336262ccc590bee 0x4ac63e4cd9879e 0xb5c5ce88ae98fb 0x15fc5cd84d10e7e) (w 0x2e7439f8cd8973b 0x2e762ab83331f92 0xccc5ce85b111dd 0x2e7439f890a973b)) (q (w 0x2f2c34e4b9d8666 0x2e4430f853316ce 0x22d44588efd0936 0x1ffc68985051172) (w 0x1d844388809106e 0x112c47682d70b9e 0x2e6c26885090b72 0x15fc39e8fc919b2))) (q (q (w 0xccc2ab86450e32 0x2a282cb9d0b9e 0x107433a48b58132 0x2d9c34e822304fa) (w 0x187c41b87ff0a66 0x1d84438849b1722 0x23c416b88f911ea 0x191438c857f11d6)) (q (w 0x1cf460d8fc907ea 0xccc2ab8b9d0a0a 0xcce199873b11da 0x3154296802b1b4d) (w 0x23aa282c5f707ce 0x14c42bf88ef0dba 0xcce19985e116de 0x23ac4798be71151))))) (q (q (q (q (w 0x19d62bf855785ae 0x2c9455886d1178d 0x1b76210886b213e 0x2f5245cc33311b1) (w 0x2bf442a4b6f8a12 0x17942dd4afd95aa 0x376c2368d88973b 0x9a400590451ec2)) (q (w 0x13bc32e8fed0486 0x11ac23187451736 0x22e45118b9d117e 0x2dbc2df846908ba) (w 0x19d471d85bb2026 0x23b42dd85e105ae 0x16ee16b86dc88d7 0x21e233acc131155))) (q (q (w 0x231a36ec88503f2 0x2dbe6fa88f11bc2 0x21ec46f84210115 0x2e7646d88e3117e) (w 0x41c428787410ab1 0x21ec80688de978f 0xbec6fe4bcb91b6 0x2f3624e8bcc97ab)) (q (w 0x26ea5f3cf651c79 0xe74689cc6718b6 0x71c0f28bcb18c6 0x3d967238c5a9797) (w 0x42ac687cc631a1d 0x2f2c0ec82cd1eca 0x68c0e383330afe 0x2f2e23587450332)))) (q (q (q (w 0xbec1f88a3503dd 0xe7c1ce8d0f04ae 0xccc5e588dd1f93 0x11ac3a081990346) (w 0x403628490ce9797 0xb5c45f82bb1b11 0x2cd473281ee9b13 0xbec6c48d1304ba)) (q (w 0x2e741cf839d0486 0x15fc26481e51bb6 0x6640d181c70666 0x132645f846b0e8a) (w 0x2f9c47584d11139 0x76446c839d0602 0x71c199857f0992 0x1d143a081990346))) (q (q (w 0x13264768bcb08d6 0x38aa3d2c2d70f49 0x2f1c0ec889d8afe 0x11ac3a281c70992) (w 0x2cd608b85cc8993 0x22c44681d9114a 0x108446b8fc91186 0x23a44998921195a)) (q (w 0x1d142648909122a 0x15fc0e381a30332 0x2f32045c46b0666 0x2f541ce433385ae) (w 0x1d1444e44c9873e 0x230e1088d4a913b 0xe4400584ef0d99 0x7bc1038d6d1cfa)))))) (q (q (q (q (q (w 0x343c1dc83b515a2 0xb34461874113ee 0x11ac45c889d173b 0x22745ce8de6913b) (w 0x227623587451172 0x9b25cec4d11775 0x1ff25ddc06f00ee 0xb5c294852d09a2)) (q (w 0x2c8408887fd8a62 0x23cc6fa8fef0842 0x1d142bf88ef11d6 0x2f1e16b889d117e) (w 0x84c5e5c12b15a9 0x32b40328f82979b 0x2f1c4764bd5935e 0x344e3a288ee978f))) (q (q (w 0x5047f383a51ea9 0x149429784f50db6 0x38c24983d7104e 0x3bf423d847f02b2) (w 0x20244f384d11caa 0x21bc5928a2d142e 0x37d4210886b0ec2 0x418c47d88f911e6)) (q (w 0x15fc45f8d131bce 0x2f1c3a288eb0d66 0xb5c235808b113a 0x23ca045c74111da) (w 0x13442bf88eb164a 0x22c2fc8b0d1792 0x343a045c8ed0e82 0x23d23b0cc631f06)))) (q (q (q (w 0x16ee47d88f30b76 0x26c2413c49b1259 0x81c70f489d87e2 0xfc4108861a978f) (w 0x11f421088269a1f 0x2482413c2d708fe 0x74c1994d4b9e7e 0x15fc2dd88ea8667)) (q (w 0x11fa045c8ed0116 0xb5c2108b25184e 0x309e131800a8b77 0x2f045ea81a10746) (w 0x1b1c6af4d898602 0x1d84631839b1716 0x1040ab4e1f84ca 0x3c746c486c717ce))) (q (q (w 0x370467b83a303de 0x6841da81a70772 0x28f41ea85e51c3e 0x11ac2d685af0e8a) (w 0x288a020c08b04ca 0x2e6a0d3c46908ba 0x16dc287c5090a1e 0x1048388a9d034e)) (q (w 0x1412020c8b90116 0x17962fb8ecb1da2 0x30046e081750885 0x90c0fc86070bda) (w 0x2dbc47888c7148a 0x16bc45c886d103a 0x11ac04587450bca 0x179616b8041117e))))) (q (q (q (q (w 0x33ac63e89f7174d 0x17943d78ed11a7e 0x11ae45c808b08d6 0x117432e824316dd) (w 0x41c428785b708d2 0x11ac54e8041117e 0x376c15145e58116 0x82481c81ee8f5f)) (q (w 0x2c4c57e8ad50ab2 0x3fb432e82691eee 0x143c2db846908ba 0x2e9e0458a9d20e2) (w 0x2f9e28485151ec5 0x1042358ba70bc9 0x11ae3a180419172 0x179649281f911a5))) (q (q (w 0x19741218b6f117d 0x117423488b9034e 0x22c54e850f0b6e 0x428a5d3c46b20e2) (w 0x3fb478f8ef50f5a 0x11a422e865d1172 0x41c4020850f0b6e 0x2e9c045846b153a)) (q (w 0x1412045c73f0083 0xb5c436446b9cc2 0x21bc4f385ba8a0b 0x22a40ca88f28b77) (w 0x1ef40888c60832b 0x134439c8af30d9e 0x21b616b857f164a 0x155e2bf855711d9)))) (q (q (q (w 0x2a76020873f18b1 0x181c4108a0f217d 0x231c47a81f90c3e 0x90c2f688f111f2) (w 0x69c32e8657117e 0x1cb428785b908ba 0x2a7445c80410e7a 0x155e0458cd90aae)) (q (w 0x134459085311899 0xb5c47588f3164a 0x398470f846a9043 0x41b2235c8ed1042) (w 0x13447898af30ec2 0x23cc4368b25157e 0xb5c475857f0bf2 0x1cb42218a229043))) (q (q (w 0x21b61de85b518c6 0x132c30f85ed12a1 0x1cf439688f517ae 0x208443688bf03f2) (w 0x16d42bf846b11e2 0x23b445c83bd0b66 0x23bc46388f911d6 0x1042ab8c1b0b62)) (q (w 0x16ce16b85ba88d7 0x37d42d98c6511e5 0x1d8463d88bf0016 0x418c2a88f13007e) (w 0x306c23581c71bce 0x15fc47688eb11de 0x16c445c83bd0b6a 0x2c8a235c0410aae))))))) (q (q (q (q (q (q (w 0x1cec235455785ae 0x1944d7446b8082 0x2f3400545b3995a 0x20fc7b185f909de) (w 0xc043988729143a 0x16d623580411172 0x2bf4095800311dd 0x32822ddc2d70ab2)) (q (w 0x3e2c76647298776 0x16e40d385bb2072 0xc040458cd918b2 0x10439e872917ce) (w 0x22e23588b90b6a 0x379c6ed846d139d 0x3d7401080270192 0x3bd412188bf15aa))) (q (q (w 0x5640cc819f0256 0x21b46568bd5135e 0x1cf404585b1077a 0x11ac2da88b90e52) (w 0x10439d82d70082 0x2e6c2878e588083 0x3b44636408b8082 0x4a400541999a7e)) (q (w 0x11ae1aa8bc1034f 0x70a0dfc2d7037d 0xb5c2ef41c385ae 0x16d616b85da8b63) (w 0x7120e0c2d70381 0xb5c4dc41c585ae 0x159e16b85668b77 0x158a2b2c2d70ac9)))) (q (q (q (w 0xb5c2ee456385ae 0x176616b85d88bb7 0x11ea2b4c2d70ad1 0xb5c23e447b85ae) (w 0x11e616b847888fb 0x25ca23fc2d708fd 0xb5c52a45dd85ae 0x16f616b85bc8bbf)) (q (w 0x2d1a396c2d7163d 0xb5c429473185ae 0x214e16b89b29043 0x1ce2436c2d7130d) (w 0xb5c435473985ae 0x21c616b887090d7 0x3102437c2d710dd 0xb5c60c48b985ae))) (q (q (w 0x25ce16b8b8692a3 0x20424c3c2d716c5 0xb5c61e481185ae 0x26e616b8cc89367) (w 0x2cfa4bfc2d712fd 0xb5c1e34a2385ae 0x295616b8c94878f 0x2632406c2d71019)) (q (w 0xb5c652498d85ae 0x27a616b89e8953b 0x3cb255fc2d716f1 0xb5c79c4afd85ae) (w 0x218616b8860963f 0x1f0a407c2d7101d 0xb5c7a047c385ae 0x2c8e16b8f689643))))) (q (q (q (q (w 0x3ed259fc2d71ca5 0xb5c58e4b4785ae 0x2d8e16b8bf0963b 0x3f425bcc2d71ba9) (w 0xb5c1504b8785ae 0x283616b8a0c8543 0x40725d3c2d71fdd 0xb5c4314bcd85ae)) (q (w 0x2d9616b8b6490c7 0x1df2099c2d70265 0xb5c280477d85ae 0x273e16b89ce8a03) (w 0x29e249dc2d71275 0xb5c84f4a7985ae 0x2fc616b905c97cf 0x426a4d1c2d71345))) (q (q (w 0xb5c8424c1985ae 0x310616b8dea987b 0x2dd24bac2d712e9 0xb5c12c4b7585ae) (w 0x313616b8ffe84b3 0x278258dc2d71635 0xb5c00149e185ae 0x316616b90008007)) (q (w 0x25c2433c2d710cd 0xb5c7fe497185ae 0x266e16b899a98c3 0x25b2631c2d71ab9) (w 0x9415c42d785ae 0x25b617f83490016 0x177a632d01b10e1 0x2c140454c9583f2)))) (q (q (q (w 0x332615a88be994b 0x3bca58fcb1f1189 0x10843d14cd9805e 0x35760e7887c8f47) (w 0xad26c4c0270431 0x3cd222bc2b308ae 0x70a6eac1bf12ae 0x3b6c3304deb8112)) (q (w 0x10b44fd4e1f84ca 0x326e0128c9a9c57 0x6b2603cc0708f9 0x16840cc4e5380de) (w 0x14d429d87d88333 0x14ee1eb847c8a6b 0x27a272ccd3b0a69 0x22fa732c4210496))) (q (q (w 0x3b2e15d82c11f9a 0x3c32766c09b0919 0x4a452b4ef385ea 0x3c7e0958d1c94af) (w 0x176a796c09508f9 0x3b5a79ac4930b06 0x1cec1a785290642 0x3ce62bf8abc8643)) (q (w 0x3baa79fc15f0381 0x8d47eb4f4182f2 0x3dde7e281c29ed3 0x3e0e3bf88090b61) (w 0x1f427dacc610936 0x1f42071c4f901c6 0x2d32281c50301b2 0x28ac2ed4fc589da)))))) (q (q (q (q (q (w 0x1c4e98ac89f93 0x4e406c81be93a7 0xc8438b40d98226 0x3f467ea88088643) (w 0x3f5e0d6894502ad 0x3f9e0a7894501a5 0x6d27f7c1a901a5 0x1e2439c40c38186)) (q (w 0x53a7ffc1c51ffb 0x119432e4f579eae 0x404e04d903aa003 0x20da80dca1710d5) (w 0xa440da501d9faa 0x3a9a80fc6910526 0x5240694ea78012 0x70a81cc079035a))) (q (q (w 0x7ac321505d8f12 0x41d61258972a0db 0x126c2d88a2b08f9 0x2dce22d8b729457) (w 0x420e2068407161d 0x2a427c84f1521 0x224a842cff10146 0x3f6c15c5089839e)) (q (w 0x98c1a48ed50566 0x3ce61d28f389fb7 0xd4c1a7820d2165 0x426e36988faa133) (w 0x23d284ec70d0d99 0x1f9423d509f859a 0x429e107861aa147 0x42ae32c867d1b81)))) (q (q (q (w 0x277e0b6816113bd 0x24c2856c08908f5 0xb2c45f50b98bde 0x42f63fd8568a177) (w 0x22fa85fc45d0885 0x1e240e050c1854a 0xdcc0f750c38fde 0xeec1cf437586ea)) (q (w 0x9fc13c838ca18f 0x430e861847aa19b 0x23ba867c1590381 0x42f44b250d1a0c6) (w 0x21c0e050db82da 0x238450688c4a1bb 0x2042ee4f5b9eb6 0x438604388bea1bf))) (q (q (w 0x438e5d28a4f130d 0x306660c8dd511b9 0x116c5eb4dd59ffa 0x211428250e58cae) (w 0x15fc2ed50e78d76 0x43ae80e869ca1d3 0x214a835c58b20d5 0x162c5b150ed85ce)) (q (w 0x3fde12d8ff6a1df 0x21aa878d01b0e41 0x2540e246bd8d7a 0x43d64f3886ea1e7) (w 0x43de04e803501a1 0x40ba20ac41510dd 0x16142da50f98b5e 0x268e21089a2a1f7))))) (q (q (q (q (w 0xcca87ec111130d 0x12fc06943338842 0x14c483444bf80f2 0x32ba880c57f21ff) (w 0x7b41694bb99772 0x20a4437510383d6 0x43c633290f0a20b 0x20429dc53b0c31)) (q (w 0x81c6b682b90472 0xad46c482b2a20f 0x181c40f886e9b13 0x442e07c8308a213) (w 0x16c2886c4a90bb5 0x1adc2b4510f8936 0x44461088ff08d6f 0x25fa54fc265153d))) (q (q (w 0x322424651138922 0x10562108414a22b 0x7040e1811b02b5 0x44667fe81c0a22f) (w 0x15a288dc4331dc9 0x2040e0511d8842 0x44865d188f0a23f 0x125624c84950fb1)) (q (w 0x2afa24cc5951749 0x129c50d45958da6 0x101c67044a38946 0x15da203c48b091a) (w 0x1d42253c5731ca2 0x290a728c3b10766 0xda47c551239b8a 0xae404c82d8a24b)))) (q (q (q (w 0x17c4b651279cfa 0x34fa4b6c3490572 0x43e42aa85eb07c2 0x28424681ef0212) (w 0x1fc06551298972 0x117471d803f0876 0x12340118cbea257 0xe8c1e2512d8142)) (q (w 0xf141a48c20878b 0xda461043c582a2 0x44b403482b9078a 0x145c0f78e8d0196) (w 0x101c89583d50a2a 0x28473a873f08ba 0x23da1e2d1290972 0x15342f542fd85fa))) (q (q (w 0xf1625c83c51843 0x542746d1050ca1 0x350413285551c1a 0x44147498c20a20b) (w 0x60c76081ef01d2 0x12e45718e750302 0x44162aa85ea9d27 0x34fa2b7c56f085a)) (q (w 0x15342f5819f03c2 0x12e41e2856f1d26 0xb2416280a11cea 0x7c43d282a4833f) (w 0x34fc03f43c586aa 0x123406583e50516 0x1fe25c809f006a 0xf964568223114d)))))))) (q (q (q (q (q (q (q (w 0x17ac22e8a5907a9 0x55c1458f5c8adf 0x38ec01f80ff0196 0x2c0cf84850ade) (w 0x17ac22e874500fe 0x15be39f84b90a9a 0x53c7ae811f14dd 0x3fc2df48a782ae)) (q (w 0x123405d88a70a2e 0x117403f800b0ade 0x15343a285eb0e86 0x145e0cf873f0972) (w 0x23b41f281610acd 0xa246f1886b145a 0x17ac69f857f1ec2 0x32c2aa803f0e8a))) (q (q (w 0x18c034805d0862 0x106c0cf84b90a2e 0x229c07583c487cb 0x29bc45f800b023e) (w 0x32c63a80811eba 0x1fc8818f11007e 0x1d0c2d0859b160a 0x10ec2aa87450bd6)) (q (w 0xaec25c83e5085a 0xf14537407f833e 0x39c07581551eba 0x1d0c15d85e1114e) (w 0x2c61088bf0e8a 0x122c040809b0176 0x1fc0cf84b9171e 0x24440b688e480ff)))) (q (q (q (w 0x67e5cc87388177 0x25ca1e2c6d30d75 0x27cc5a243e585ce 0x35b228bc2e71642) (w 0x27cc0e2456f8596 0x133a2dfcb4502be 0x85430c45e1881a 0x27ce7fe8964914f)) (q (w 0x29be21e82670cc1 0x21c25490030381 0x31d621c8fc69733 0x310a73ad0a30d35) (w 0x29745384c4388b6 0x25c252ec00902f6 0x7647274e93822e 0xad411689a69c9f))) (q (q (w 0x17ec6af4f1184ca 0xb2405080991ada 0x40227e3cf1104ca 0x18c5b9500381ea) (w 0x40260b881aa96e7 0x30a410c49b1041 0x25423f40c3818e 0x428e04385de818f)) (q (w 0x44a64908ccd1211 0x44ae04081110bb9 0xaca896c0991bce 0x44be17986fd1e52) (w 0x439a896c7432259 0x126c58e50e78bde 0x1ebe23687aea263 0x42ca524ca49122d))))) (q (q (q (q (w 0x116c80051338256 0x3fcc78186f6a003 0x44d628584f29e07 0xe7a89bc51f17a1) (w 0x10dc32e513980b6 0x44f67da88eea277 0x241262fcc5f11d5 0x1734475513f8b9a)) (q (w 0x394a8a1c1112283 0x71c6598de702ea 0x98c89682b8a28b 0x44fa896d1330692) (w 0x1bdc38b513da27a 0x451e1a2810b0282 0x43428c85450e2d 0xd1417982ff228e))) (q (q (w 0x131c1e98c28a28f 0x44ac09390d0a293 0x3384035514b8e86 0x453665991450352) (w 0x44fc62f913d11fd 0x23fc2c288fc98bf 0x15fc2bb913d1212 0x14c41cf914d18be)) (q (w 0x297c6598c5ea27b 0x43489e817d02ea 0x49c28f854f0a8a 0x14c439d87430222) (w 0x14648a2454f917e 0x44cc7f986f72286 0x44b445f873b0e86 0x8fc11c80c88def)))) (q (q (q (w 0x379c0ba8eeb00de 0x2e9c62fc1c71966 0x3ac448d4ba78e86 0x4445d3487f90fe) (w 0x2e9e899914b225a 0x452c5d3854f0e2d 0x44cc1a282f305fe 0x153e37b912d0e82)) (q (w 0x2e9e2368ddb1eed 0x3772758c8bf1bce 0x3d546594ddd8b9a 0x4347588ddd038e) (w 0x14c489b81270a8a 0x377645f81110e2e 0x3ac60e380c91bcd 0x1840668cab2291))) (q (q (w 0x141f9806900b6 0x8fc11c8eb1174e 0x1c440f7863d0c72 0x97402d80691bba) (w 0x90c0308391072e 0x44b445f86f70a9e 0xbfc18087430e76 0x44cc1a2811105e6)) (q (w 0x2e94477454f8e82 0x17bc34e89348c7b 0xa763048605053a 0x411c14e903f1379) (w 0x177441b881d11de 0x18f41eb8fd50a0a 0x7bc24784910c72 0x9a403488b71b22)))))) (q (q (q (q (q (w 0xc04030839704ba 0x1d04899811105e6 0x22fc39d87430a9e 0x2af214ec61d225a) (w 0x23cc47d86f7a036 0x2b8c1cf83a511ea 0x297a49ac63d0922 0x3b924dec17d02ea)) (q (w 0x15fc64b88ed214a 0x24d447d88ef0b0a 0x24d639d8743000a 0x7bc02f8291073d) (w 0x17ec3068639091e 0x24d421e865d211e 0xbcc17f8301053a 0xa762a787412266))) (q (q (w 0x10f48478dbf0bf5 0x153c89983490602 0x1bc2674935853a 0x2524245806b00ea) (w 0x133e3a1811121be 0x362c14790df00d5 0x153c8998111099e 0xa3e1c9873b0e82)) (q (w 0x1cec5e88ed719b5 0x16143328910899f 0x1c8c3908d4b208e 0x321438b86d12036) (w 0xe94147843b0862 0xa743a19133068a 0x153c39d893511f6 0x1244871428f8e82)))) (q (q (q (w 0x5f40ba8ae3137a 0x3c0c52f863c8e47 0x133c24885210e2e 0x16c03488b7091e) (w 0xd14179839f00c2 0x1d0c39d8723053a 0xc0408891330a9e 0xa741c8828e853b)) (q (w 0x1ccc4a28716851f 0x317c7b09147228a 0xd1418083910772 0x71c896873b0e82) (w 0x379c037854f0136 0x44cc3a1828f1966 0xa74093906e853b 0x32cc6f3817500de))) (q (q (w 0xbfc3a1828f038e 0x17f2147d13305e6 0xa766d6898b087a 0x3702267d1390361) (w 0x10422a7c269152e 0x1962038c00500e2 0x25ac0e1441184ca 0x23a479f88ba8e47)) (q (w 0xcce2c283328e67 0x220c46081d12145 0x23ec33288f29177 0xb1445f49358d2e) (w 0x317e24f847c974f 0x336e1178a7d03dd 0x12326dfc41b1675 0x177a6eec48f08b6))))) (q (q (q (q (w 0x2ed2460c91b1182 0x123210bc217212e 0x18445df4bb58142 0x3bae14783529daf) (w 0x3c0e5468d3112f9 0x3d561f58bdf09c2 0x3dde033805f1315 0xfac27781290a5d)) (q (w 0x22dc57183a29fe7 0x14442838f62a037 0x2c80d8f55151a 0xd527aac3011fe6) (w 0xc046e88f4f19b6 0x3dc6568af70506 0x3d5416b4f4f9ec6 0x299a7aac74111de))) (q (q (w 0x2b5430c80250d52 0x7ba81fc21307de 0x41345bd8369052a 0xa5677a8de720c6) (w 0x2dee017802d15a9 0x85c54c84912009 0x23ec104820d004e 0x2dec5d885f91796)) (q (w 0x2ec481f85f9052a 0x23bc7aa873d0e82 0x32b210bc74511d6 0x1b2c7a385710e56) (w 0xc0422385f9162e 0x409214acef5000a 0xe8c70681ef0772 0x82477a8655135e)))) (q (q (q (w 0xc041aa80271532 0x251c7a34bcb96f6 0xa543228bcb0d96 0x9c1098ddd091e) (w 0x3bd4180812b06aa 0x9c4d5429596f6 0x27f46278bec9357 0x3d1c38686ed0e56)) (q (w 0x23aa5bdc3010d96 0x262c2fc4295852a 0x1a47c58c7316f6 0x31cc141826900c2) (w 0x23ca5bdc5b31fa6 0x11b447a88fb163a 0x1cfc5a984b914c2 0x171a5e5c4911966))) (q (q (w 0x23ec39f88ef0b0e 0x22a40df878121de 0x22fc5e58bed91da 0x5f4033805f0572) (w 0x2dec1d1815902ea 0x12442d983a51fa6 0x2dee08883012036 0x21f25e5cea7117d)) (q (w 0x2fb40e58cb30972 0x5640ba817d1152 0x406c24885b3074a 0x2c5a5f6c1110602) (w 0x313e24785f90a46 0x82c309895b03dd 0x184034848f189e 0x2fb457b8b6b0506))))))) (q (q (q (q (q (q (w 0x336a5bdc5b316f6 0x3d1a5f6caf70506 0x313e18086cb0e56 0x184c0f78f011415) (w 0x19c02f848f189e 0xd3c117832317da 0xc042d98b7b06aa 0x28bc3098f869417)) (q (w 0x7bc3608aab10aa 0x2fb40bd822f064e 0x1cac4e083d306aa 0xd3c0058f4f0e1a) (w 0x12e45f24b7b8602 0x3c065098a2f014e 0x23ec0e090ef0f01 0x17aa7aac8a911da))) (q (q (w 0x2047aa81c71eae 0x1d1c4e0851116f6 0xee40ac817b01d2 0xe945f6872b15a2) (w 0xc9c0f7870d06fa 0x8bc505800b1e9e 0xdf61808355069e 0x1d1c4e083d31e01)) (q (w 0x32cc0e0470d8e1a 0x1e9c3ae870d0e7e 0x184c5358081054e 0x5ec12188bf10aa) (w 0x2f547928ca102b2 0x7bc1be8cad135e 0x2c7a783270d82 0xd3c11781f11416)))) (q (q (q (w 0x2a117c30106aa 0x8bc6278cad125e 0x8be5058301069e 0x8ba193c5cb0015) (w 0xa544758a0b1626 0x2fb46564217842e 0x8be180834f06aa 0x23cc47890e711ed)) (q (w 0xdf61ca8f18852b 0x1a342e5c1ed1c25 0x10b4247468d9be2 0xd32386c0a507da) (w 0x137c6bd47a79dd6 0xdbc3d3485587a2 0x41f42fc4a0b8412 0x28e2568cd9909d6))) (q (q (w 0x32f46594a399d9a 0x2f561de8c5696f7 0x72e45481cb10f9 0x43425f6c0091ba1) (w 0x1c8644c4f825e 0x32860038d9698af 0xc9a6bdc1dd21f1 0x28fc6c743278b66)) (q (w 0x28fe51f8e229b1f 0x1fa6cbc3cf1e25 0x7a4038407f83be 0x143e1e8850e80e3) (w 0x1a224b6c39712d9 0x1451c46898d1a 0x28e60ec90388d1b 0x2e623c5c1d90f15))))) (q (q (q (q (w 0x1bec12c4b998582 0x37460048e3484b3 0x1e2a4e9c12913a5 0x994855478b82ee) (w 0x31a62098c689be3 0x3b8a49dc6fb1275 0x154c7714e138a9a 0x38d6148868e9c47)) (q (w 0x347a775c0a51edd 0x2948454d1f82fa 0xfbc4d882f10472 0x3c4e4cf8d789e03) (w 0x342e4a48d0b0915 0x2cb26cac3ad1b29 0x3db27a7cf3f02be 0x3d562b4856302b2))) (q (q (w 0x3b5a7abc203117d 0x116c22044098812 0x247452491088883 0x18c655491d922e) (w 0x2fd40ca4ed780be 0x65647688ef11d6 0x1fee2b287fb0381 0x7227b6c69117ad)) (q (w 0x232a7c3c1c7035e 0x3fd27c5c897022e 0x1640da501ba0fe 0x6ba0c1c1870306) (w 0xef43b05039a092 0x356c11c8d6ca07f 0x3fe67fc88bea093 0x2bf2837c16d2239)))) (q (q (q (w 0x237a596cf2b165a 0x242c46688991d26 0x425e12d8d88a117 0x2bf657e90910381) (w 0x429627783050d9d 0x3e1e0e381831f0d 0x61a855c4191341 0x18c22450c980be)) (q (w 0x1c00480a8a1c7 0x361e6c38914a1cf 0x23fc48c8d4b0829 0x361c8944d4b9216) (w 0x2e9287cc9091272 0xc3c0705109893a 0x2f9a070c341067e 0x255c476430f8b0a))) (q (q (w 0x4476438875d11b2 0x44a60e381b11965 0x2404492895518b1 0x224c41088f492ab) (w 0x23bc47588f111f2 0x247c62c89369043 0x11b44e7512d920e 0x144437c51339bb6)) (q (w 0x20ae672882aa26f 0x1dc2672cf830381 0x1e44b447718242 0x44e64b48c7a9f07) (w 0x23ac43e85c911b1 0x8d463945c991da 0x2422510c2031442 0x48407d513d8b0a)))))) (q (q (q (q (q (w 0x15c86481b2a27f 0x60e0c181aea287 0x3ca289ed13d11f9 0x305c15b4f298596) (w 0x27347e75147841a 0x2c73e8f9b03de 0xc0c3a38f29228e 0x1d1436686c905ee)) (q (w 0xae24e6c73d0d86 0x126c43a4fcfa10a 0x2aca34cc69d0d32 0x2c3c21c818513f2) (w 0x70c808865c9567 0x379c6a980611282 0x6144cf800b10fa 0x121c04090450922))) (q (q (w 0x13bc27088f5091e 0x23ac29681110a4a 0x224c8688e929283 0x141440e860a9d27) (w 0x42160fc90118bda 0x1982749ce9311b1 0xd8a143c657050e 0xd8629b853f06c2)) (q (w 0x17ac72690bf0cad 0x14de39f88fa86c7 0x23ba29fc43b21ad 0x451e3a290d785ae) (w 0x2c7447d51498e82 0x45362c288a0a297 0x453e10382cb0481 0x14a26f9cdf311e9)))) (q (q (q (w 0x10fc58a51518aa6 0x2c564c984eb1716 0x27728a9c2c51bcd 0x449a4eec0f701ea) (w 0x206c5d1512784ce 0x125c7ba481b899a 0x2be28aac5b50b62 0x455e1f08a8d1a62)) (q (w 0x25d2804c0ff2011 0x456630f83570a62 0xc0c2778ff31cf5 0x61469889fa9cf7) (w 0x34c61f58bdf0a12 0x23d44788d0d11f1 0x3fce210847a9a1b 0x456e0aa8325029d))) (q (q (w 0x400e1cf90030735 0x42fa8aec1111ffd 0x3cac84850bf80c6 0x424612588629e57) (w 0x23c28afc0ef035d 0x11ba8b0c8f514f2 0x3a0c45f516380c6 0x3afe75f88bea2cb)) (q (w 0x340a8b3cf11117d 0x26544fd848d00c6 0x335666a8604a2d3 0x23d443e846d1df1) (w 0x45ae56c80409df3 0x192a717c0071c5d 0x181a22ac44d08aa 0x1a72115c22b0442))))) (q (q (q (q (w 0x100e2008403134a 0x2794886818d0169 0x24ba4d2c4a90ed6 0x2eac754516d8bee) (w 0x13842a38528a2df 0x39846c18c54a2e3 0x2f8262ac5f707ce 0x2f862708b971a92)) (q (w 0x3526191829103dd 0x45ce47185ef11c1 0x26a2719ce3311a1 0x420c1ea51758496) (w 0x3fac46c5177996e 0x255c19f8feb8102 0x1ce43c487bd13a2 0x45c2e78c4f1fb2))) (q (q (w 0x1dda8bcc893118e 0xcfc78d80130096 0x1ef44e881bf01b2 0x1c1c42c87890eea) (w 0x1cf447d86d31882 0x45c2e78c4f0a7a 0xcfc78d8fea81b3 0x45c3c487bd13a2)) (q (w 0x21f46ac8cc48e0f 0x37cc2dd84391ce6 0x12442bf80d911ea 0x1c1c40985b10b6a) (w 0x23e429e917911da 0x173c6278fd9118e 0xffc28140d99126 0x4e419f8013011a)))) (q (q (q (w 0x1ef44e881bf0276 0x114c39c87890eea 0x313c29e85b10b6a 0x22fc7e881170b9e) (w 0x231c47c889301b2 0x10bc4be40d99fb2 0xfac09cc9690a8e 0x4e468e413ba11a)) (q (w 0x35046f343ff87da 0x173c6f28de1117e 0x32cc5ba450391d6 0x140c4bb85a91152) (w 0x20447d88eb0b9e 0x122c46382430a3a 0x1cf416b865d12fa 0x154c33d842f095a))) (q (q (w 0x23c429889690a8e 0x4ee47583ff0276 0x5b41ffc79d04a9 0x3ffc139816b1a7a) (w 0x2362256cde1141a 0x714463816d15aa 0x140e39c8789095a 0x25e22ddc74511e9)) (q (w 0x17244d588c7148a 0x274052887d039e 0x224c29888ed11e2 0x14b42a588f91a46) (w 0x9c0148e09004a 0x23b408b84ac8e0f 0x1d148b044ad9126 0x23644f985030262))))))))) (q (q (q (q (q (q (q (q (w 0x22fc25688c715aa 0x3432280810e0e 0x224c29888ed11e2 0x14b42a588f91a46) (w 0x9c0148e09004a 0x357c3638d268263 0x201c0ac816d11b2 0x274052887d11d6)) (q (w 0x14c460b88ed000a 0x4c447780250a5a 0x6dc28144ad8052 0x58445483bd1bca) (w 0x3e0c89441b791da 0x3f644104707a1a2 0x2ac03c873d1616 0x14b42988de5095a))) (q (q (w 0x382409888ef004a 0x20823bac0270052 0x6c40ec8fd90e7a 0x1c1c6f2873b0eea) (w 0x5640b088a9036e 0x23b400686450102 0x23bc012852d0a62 0x12b405588bf0262)) (q (w 0x382447889ab0082 0x37ca0dbc0270052 0x2046f28ce50e7a 0x23bc012852d0a62) (w 0x1dd60db80290262 0x43943d482bb1bdd 0x23d46f986c10c3e 0xef433f873d0e6e)))) (q (q (q (w 0x1ea647c88ef11e2 0x1ea447d85850aad 0x43444b4855300f2 0x7e40db87751966) (w 0x7404089ab118e 0x9429688ed11e2 0x4c44778c1709a2 0x22fc01380291c12)) (q (w 0x6de02084ad0156 0x15a423e83d90845 0x28b43f685d50b02 0x21c4281855701ba) (w 0x1c1c1d287c310d6 0x5b447788f11966 0x2d548a68df28a07 0x40b40b6850319ca))) (q (q (w 0x2ac02081b711b2 0x34322808111d6 0x94296853111da 0x4c44778c1709a2) (w 0x22fc01380291c12 0x264467240ab895a 0x23d20dbc16d21b6 0x1c1e25485038e7a)) (q (w 0xa9c152827304a9 0x34f4409879d141e 0x1c1c67285b102d6 0x26ac46381f91bca) (w 0x21f46f381b711b2 0x12b445f80ab013e 0x14c4268813111de 0x204476852d182e))))) (q (q (q (q (w 0x23c4012800d0c8a 0x2ae01380291c12 0x305a098c57f1749 0x20488c41b789d6) (w 0x1ce43c48f3e895b 0xda40f747079152 0x1ea60db80aa8eeb 0x349a410c05f187d)) (q (w 0x36bc58248599376 0x7245598aed0aaa 0x15564bb81c71966 0x2c078916d1b41) (w 0x1ea42fb8a9b1b32 0x43442d081c892f3 0x4440318c670bba 0x2046d08ad90aee))) (q (q (w 0xebc4f0499189d6 0x28542bf88ef11f6 0x420c4bb855515da 0x2b1c368853122ee) (w 0x3bc46c86cd1602 0x22a40bd80f501d2 0x264402f88210016 0x3a64bc84eb0f52)) (q (w 0x216445f8dd31bc1 0x2c09488c70102 0x5b47ff45558f52 0x204088855511b2) (w 0x155647880e911da 0x1d14477914d0b69 0x2047ff48218a62 0x236407488ed02da)))) (q (q (q (w 0x156438790b492f3 0x1c3e27783030d9a 0x23e44c8c98d11e9 0x1b443878b2f0e8a) (w 0xc0c07d86cd0a32 0x224c4bc8117118e 0xf84294853111e2 0x13bc2aa8ac70a5e)) (q (w 0x291a28cc7a90016 0x3ffc4378337103e 0x4ec46388f522c2 0x153447c88ef05ae) (w 0x2040b685190aa6 0x14a429888f111da 0x2b1c238852f07ae 0x1ea400584ef0aaa))) (q (q (w 0x2a4a09dc0e911b2 0xb5c43788c7103e 0x1c3c463451991e2 0x14642a985451d26) (w 0x146600588ed11de 0x42944639085117d 0x11c409d821710b2 0x15542978ac707ae)) (q (w 0x23c43d4800b09de 0x2a6c80888f08277 0x23c4463813b03f2 0x379c52286048aab) (w 0x44443785dd103e 0x198436385ed158e 0x22fc05180991a4e 0x18c03080810aaa)))))) (q (q (q (q (q (w 0x362a2aac8f10276 0x4b40a18141035a 0x298456385250e5e 0x349c6a683d70d8e) (w 0x243d48b6b0aaa 0x197454d805f00ae 0x28c020806300c2 0x5b48ae414381d2)) (q (w 0x42242e4470f91b2 0x14c440388ef1a46 0x5b443e88eb0a5a 0x1722403c8ed11b2) (w 0x20f24bcc5eb038e 0x10144bc88ef1bce 0x201c1eb851d07e6 0x23640b6870f1592))) (q (q (w 0x23ac020887d0286 0x1ea404080a30132 0x23d20a1c0e911da 0x1dfc25488091042) (w 0x23bc6f381c119ca 0x23d2387c87d0a62 0x2cbc47c87451302 0x28429883d70e1e)) (q (w 0x14a429785ed0da2 0x24bc0ac86cd1c5e 0x4ec07a80f701de 0x1ea404081430016) (w 0x50e47880e911da 0x23d4236901d0999 0x23c42a588f90e8a 0x1d0c47c470f8cc6)))) (q (q (q (w 0x11b44a083d71036 0x11c4478874511ea 0x50c45f870f0cc6 0x85c1eb85548e1f) (w 0x5b429888d91282 0x23d42368b991372 0x50c45f80e911da 0x3ee4251455590fa)) (q (w 0xb5c5d285dd118e 0x23ec27a85850e82 0x3eb433c8af907aa 0x1c3c4778de70aaa) (w 0x2a6c32e85ed0cc6 0x2564023806300be 0x1ea4040887d014e 0x11c40a180e911da))) (q (q (w 0x2d445708de4814f 0x19143a288ef0a32 0x14c449785ed117e 0xf8407a852907ae) (w 0x2c07b80ef0a5e 0x23bc8688b7c8947 0x27742a5855311f6 0x128c47a898111f2)) (q (w 0x17b4368853107ae 0x24bc36685290a5e 0x4ec07a80f701de 0x1ea4053809b0016) (w 0x23c40a180e911da 0x1441ed87d0814f 0xfdc26c84d31d7a 0x17bc72a847f08aa))))) (q (q (q (q (w 0x279c2108ff3164a 0x21c43ff886f1052 0x12e425b846c8277 0xfde30f90548287) (w 0x128e32b8a050cc1 0x354a28ccfcf117d 0x340c1f58555887a 0x5645bb88ec8cf3)) (q (w 0x1c4468346cd8102 0x39841ea470f8c2a 0x31dc64747d19aa2 0xca40d8480789ce) (w 0x24037810d1037 0x5fc63b89769043 0x5fe1e88b7709ca 0x24aa41ed0890bb9))) (q (q (w 0x141c0a749418cca 0x1c4e38987a692f3 0x3b524c0c0871111 0x26e61a98355047a) (w 0x3a5a4e8c5850b29 0x943a549dd800e 0x21f4254897e8e97 0x4ac6d485311e26)) (q (w 0x1d0c47a88ef1e3e 0x154c78f49e18e82 0x27863a189e121a2 0x23d2502c369206d) (w 0x2a4e477887d0b7a 0x2baa4bcc50d12f1 0x13e426e4ab38256 0x140518f8495c3)))) (q (q (q (w 0x95c16382b2965f 0x3cb433a4b51841a 0x22fc43887ed0ffe 0x2c47d81ef1422) (w 0x137c4bc88ed0046 0x130425e83d514b2 0x348c1eb84910972 0x14a426881cb193e)) (q (w 0x49c84a83690e7e 0x724659854d038e 0x28ec79585568ceb 0x15fc2b684f301f2) (w 0x42541b484d10a12 0x49c58288ed0a52 0x153433a873f0bd6 0x2e6665981c70392))) (q (q (w 0x10424589951985 0x2c145838b9919d6 0x49c29485eb0396 0x71c0e4854d0cea) (w 0x32847d84b999966 0xf842058e3b07ce 0x14a439f85091732 0x49c691854d0bd6)) (q (w 0x72465981c70cea 0x1cc45b806a8ceb 0x1ce04d8ae30862 0x32ca45bc09d117d) (w 0x17bc59f4b998e86 0x310672388be987f 0xe7a581c1eb1605 0x28a4694872f00ce))))))) (q (q (q (q (q (q (w 0x33163638c5c989f 0x371415b86ab0c2d 0x41ec5c54ceb8422 0x34760158dcc9a07) (w 0x35066e282111efd 0x3546109916f06a5 0x36a630b823d1d51 0x105e20b823f0c85)) (q (w 0x5426d7d0f508f9 0x3dc0768a3b14fa 0x3ec0808a3a9b9b 0x42c432c40fb9b9a) (w 0x26a47e18f788203 0x17ca6e6c24b135a 0x79c3c78fc31bc2 0x373415e82bf0ea2))) (q (q (w 0x2caa6e6c24b1ebe 0x1ab488a4dd38e16 0x37be1f58cb51b5a 0x36cc66f802b1a59) (w 0x37741ea4cdf9b5a 0x3a4e7c98b9a9cc3 0x175a74bc11712ad 0x39822ebc30719ea)) (q (w 0x27bc2b14cf587d6 0x2f7c2708cf493df 0x204156853a9cc3 0x1f963f28dde8a77) (w 0x3d7e48c8f3711fd 0x70c0df80851f4d 0x1d8e3a68762810b 0x3b9265dcc751975)))) (q (q (q (w 0x37c2b44f798b56 0x21c43ff8167130e 0x15fc7e4847a9f07 0x3e162be85770836) (w 0x106c40490e90ae5 0x5640e090c30efe 0x944d34f859f0a 0x126c24c4f938056)) (q (w 0x3f2606e8df69f5b 0xdce0848373065d 0x29aa7f5c31b1425 0x962808c48f00d2) (w 0x123281bc20d041e 0x186274dc2b71d36 0x33c283dc239045a 0x84477850858956))) (q (q (w 0x425687a8e2ca113 0x7ba858c2891e39 0x15bc1638f0f1c1a 0x42d610782b3225e) (w 0xacc78790b10735 0x5643f550b1841e 0xb146a6841b10fa 0x3c7444982890a82)) (q (w 0x1b4c47c87a706e2 0x23ac43588430d76 0x42c416d82ff1f9e 0xacc38c8f710bda) (w 0x99485a88f5041e 0x11ec30e899c8fd7 0x21f4014849f0c32 0x150416283430836))))) (q (q (q (q (w 0x20411a8ed50512 0x23ac15982bb134e 0x23d410782ff1f9e 0x441a1a1c265216a) (w 0x72c24f8deb1466 0x3f6c47d83bd10fa 0x2c3f58d4d0132 0x368c77f811112da)) (q (w 0x3f3c47b88eb0686 0x83c4d382ff0602 0x42c413290b511ea 0x1a9416c434384ca) (w 0x83c159865d0a82 0x18c04c8f0f1c22 0x187429d45419486 0x4a42a0800a8a77))) (q (q (w 0x99c23545419426 0x15065e0820f0a82 0x1a723f5d0f518bd 0x21bc41b89e70a76) (w 0x14ee15d849f1faa 0xacc720823d1681 0x28a24b6c20f1f9a 0x8e482981ef051a)) (q (w 0x382c2fb82f712da 0x196a4cec541041e 0x2c89380630d42 0x343c78381ef05ea) (w 0x3da42a0820f13b6 0x196e5218343133a 0x23ec0e186d30f05 0x1cf443e81cf11f2)))) (q (q (q (w 0x449c04c88930e82 0x3bfc0888bdd024e 0x7bc17a831b1902 0x23dc2a082db041e) (w 0x1e0e0408343133a 0x2d063068e5d0a55 0x3e45a6853b11d5 0xc2c47a887d102a)) (q (w 0x7b416382c51cfe 0x290c32d85ed0f06 0x26747b48541041e 0x2c44640453b8686) (w 0x14ec133905305ea 0x15041a1820f1ed2 0x210c2b042f5933a 0x23b4435897316c2))) (q (q (w 0x17b45208d7d07ae 0x3d45d5823d11d6 0x435464081ef169a 0xc6c121825b0102) (w 0x3f3415982b7102a 0xb6c4ce88f705ea 0x83c1a188d90a82 0x14c47b342f5917e)) (q (w 0x276c30e88f912ea 0x3f341ab82f50bfa 0x42dc7024343917e 0xbd447988eb08fe) (w 0x36b445f90a707ae 0xd0c38a886f13ce 0x17f404089db041e 0x2c45f8fcd05ea)))))) (q (q (q (q (q (w 0x17f415580611b8a 0x23b21a1c8bf05ea 0x43442be849b01ae 0x1cec3a188fb11de) (w 0x429c47581270a46 0x124469a453b8222 0x14ec7ea88370d3a 0x17fc19886fb0c62)) (q (w 0xbd42fe89db0c3a 0x22fc10782b70576 0x15060e78dea8a77 0x1ce409387891126) (w 0x1ab443e848b11d6 0x44429d8ea9059a 0x2403280691902 0x3a8c1a182b71516))) (q (q (w 0x17f44ed820f11b2 0x391a1a1c8bf05ea 0x3b544dc8e892142 0xd0c12b8391072e) (w 0xbd42fe89db041e 0x3f4c7cb4343917e 0x14ee1318dfd0016 0x9bc005811f13f9)) (q (w 0x1ce43c4854084df 0x21f4245889311d6 0xb34356806106d2 0x9bc73e806920a6) (w 0x14ec08889db1b52 0x284c787802d1756 0xbd42fe90a70686 0x11aa137c8bf041e)))) (q (q (q (w 0x83c1b590531cfa 0x17f41a18f0f1756 0x9be13788bf05ea 0x2d94093874503a1) (w 0x44452180a311d6 0x412475482cd10fa 0x9bc15982f50bfa 0x448c0d388bf041e)) (q (w 0x22fc13782f50bfa 0xd0e3f28c5e834f 0x28c04c88eb10fa 0x1bec31881290016) (w 0x18742ff8331034e 0x448c85383d713b6 0x290c04082f50bfa 0x83c13782b30576))) (q (q (w 0x36b447541a7917e 0xb1447a887d0686 0x284c18d81ef1e52 0x20415d81a71b46) (w 0x9bc52182b32092 0x276c853861d07ae 0xbd445f820f0bfa 0x44408f883c834f)) (q (w 0x28c00583031426 0x9be45f81a7014a 0x23b48a185931151 0x1cf473c916b11f6) (w 0xc941b48893039e 0xb1c57b81ef1fa6 0x2a473e806100c6 0x35d4475887d21ce))))) (q (q (q (q (w 0x1b1c4e64343804a 0x284c18d8f2912da 0xbd4479823d0686 0x83c0d3887d04de) (w 0x1d140ca431b917e 0x73c8b58ad92286 0x3f4c19283691126 0x17c1638af703de)) (q (w 0x3e6c73e806100c6 0xc6c52080290152 0x83c0d390e705ea 0x73e43e826f117e) (w 0x3c3c7e682f71e51 0xc6c3a081ce8637 0x2d020e7c1a7117e 0xa45098a410d8e))) (q (q (w 0x39f40058e471c82 0xd0e0d388bf041e 0x23d430e901d1bbd 0xf5c3f5453b90fa) (w 0xaec29d8a410a83 0x23ac0e788f5117e 0x439c1a1887d04de 0xd0e43e826f039e)) (q (w 0x23ec476859f0af1 0x37ac56d816d1bce 0x21a43c48837038a 0xbd447991070fde) (w 0x23d476588eb093e 0x368c6ba8111039e 0x31cc46c8fcd0556 0xd0c77f800b00c6)))) (q (q (q (w 0x9bc10781a721ce 0x23b229dc8bf10fa 0x39d445490671f52 0x1cfc47d86650b7e) (w 0x164e46c88f511e6 0x7bc2c98de716c9 0x4446ba80630a76 0x2c76582db05ee)) (q (w 0x3c3c6d18c731dfe 0x73c47a849f0686 0x83c13788eb21ce 0x21f40d382f5117e) (w 0x15041f588ea839f 0x23d416c82391482 0xadc521828110fa 0x9be45f820f039e))) (q (q (w 0x16c21a1c0691315 0x127429e81d70e46 0x21f41a188eb1a26 0xda4449874111f2) (w 0xbdc50981110636 0xa0413782cb03de 0x83c0e782b71486 0xbdc23588bf034e)) (q (w 0xa0413782cb03de 0x83c0e78a43056e 0x23aa0e7c1a7117e 0x8d43ba41d78112) (w 0x29041f581d684df 0x83c04082b70472 0x11ac1a181d68637 0xa0418d81ef05ee)))))))) (q (q (q (q (q (q (q (w 0x73c0408a43056e 0x69c45f820f10fa 0x3e1c4158ebc839f 0x262c8b588ed11d6) (w 0x90c03280691e46 0xc9c04c88d91486 0x23cc5e081291626 0x284c0888fd305ea)) (q (w 0x36a42f6832504de 0xbdc787836b041e 0xb1416481ef034e 0x75e0e788bf059a) (w 0x230c005830308d5 0x69c0e781d71cfa 0x7120e7c8bf041e 0x2cda000c00102da))) (q (q (w 0x3ce41cf41d78836 0x193420d82430af2 0x1afa137c6651676 0x1d243e782e309ae) (w 0x19dc419882d105e 0x5413e82290d2a 0xa9c15083fb009e 0x207c39c8a0f1d32)) (q (w 0x1144435884310de 0x1f2a171c5ef1d1a 0x22fa0c5c18b0312 0x13ac503431b8566) (w 0x2a2c45f432591ee 0x114636990f08687 0x34c4020859b1e61 0x135e2798e3c893b)))) (q (q (q (w 0x37aa29dc5ef179d 0x23da2a0c089180e 0x17542b345939c12 0x160c50d45bf88f2) (w 0x1e46b246318b02 0x2de232dc4af1bba 0xb946e646778496 0x283c41482e705ba)) (q (w 0xb7639c886f0cee 0x2c52172cd9911ed 0x22446446ad8fa2 0x224483471590f2) (w 0x45c44947759116 0x24ac1608c948f07 0x15da3e7c0871272 0x12dc24547e58b3e))) (q (q (w 0x1b3e36788f68fd7 0xe2a3f7cdb9163d 0x2c121d3c3a705c2 0x2b2a40ac0411e76) (w 0xa5c0e745118a22 0x2c9438d8a549057 0x108443788290c96 0x3c4470d81ee905b)) (q (w 0x22d2417c2651a86 0x33dc47b4833813a 0x25b671788f6907b 0x2e5c6b1872b1595) (w 0x2676182892f0d96 0x23d24dccbe90b69 0x273647d88f308a2 0x23c404087db0939))))) (q (q (q (q (w 0xf5c5d181c5094e 0x17b4088812118ce 0x3664580893f09d6 0x1d7416d824311da) (w 0x1f0c431906b103a 0x23e447a850510e2 0xdfc2a687430e8a 0x1cfc47d83af02be)) (q (w 0x12764548cb30392 0x1f0c2ab885f0d69 0x124461146b59faa 0x19d446347db8bd6) (w 0xebc0af88f70efa 0x22a4659873f11f6 0x8f40ab449d893a 0x1c0a0abc4170c86))) (q (q (w 0x13543ec86291f12 0x4c7f08e510e92 0xcf41a08f8106ba 0x3ffc0238a1d05b6) (w 0x14a4463811118ce 0x23640e4854d0cea 0x14143ac8961093a 0x6241d28fd5106e)) (q (w 0x28b460984d10766 0x1cfc47d88a910d6 0x2cac47843b39966 0x1a5c47986d1148a) (w 0x1134337841f157e 0x304c2b384d10766 0x20dc659873f11f6 0x6244358a2d1faa)))) (q (q (q (w 0x3c8c6f143b39152 0x319c7738bd11b1e 0x153420fcb0109d6 0x23e40e483b311da) (w 0x127446c8cb31732 0x7221d9c3a511ea 0x14c424e88d9083e 0x302c1fe869c883f)) (q (w 0x1bfc42d835d1fc2 0xb6c19e83410e02 0x44463381c5143a 0x13dc33a8529118e) (w 0x107c4768c1309a2 0xec40c483b30a62 0x2e6447c81c9074a 0x2364659873f11f6))) (q (q (w 0x20dc2828759093a 0x21ac5168fd510be 0x22a447a88710eba 0x13ac7738c668313) (w 0x2e0c32e43b39602 0x2d8c268841b1716 0x23b40b08c130ace 0x23640e4854d0766)) (q (w 0x23cc4358a2d093a 0x6243928663157a 0x22a447a8fd510be 0x626659873f11f6) (w 0x15dc0be8e130015 0x162c4768f8f09d6 0x23ec0e481890afe 0x127446c8cb30e7e)))))) (q (q (q (q (q (w 0x62665987451152 0x7ba1d9c0952231 0x40ca162c2c50592 0x110c02e8e4500ce) (w 0x26445f441f897a 0x127624e88d8889b 0x232446d85171155 0x305226ac909112a)) (q (w 0x36ba28bc28b0512 0x1b4c52a4629812a 0x1c0689088f48dff 0x216e61786ef1655) (w 0x2da244ac2c71d89 0x31dc2ba48ab8132 0x38c42b945758876 0x1a3249fc43b1bfe))) (q (q (w 0x2c144fc83e11a6a 0x67a49fc43b127e 0x25861f282e7053e 0x23da4edca2911ed) (w 0x1acc18544eb89d6 0xbde17b88f68617 0x23da17dc2fb11ed 0x1bbc47b46e98dd2)) (q (w 0x1bb637688f68ddf 0x23da365c6cb11ed 0x17dc47b46c98d92 0x1bd635986f48bef) (w 0x17f24ddc9bb11ed 0x1b0c47b45fd8d66 0x1b1e36388f68d87 0xc22360c6c111ed)))) (q (q (q (w 0x1acc27943098d66 0x1bae37588f689e7 0x23da4a3c94711ed 0x139447b44e189c2) (w 0x13a627488f689cb 0x23da278c4f111ed 0x1b1447b44ef89de 0xc0618088f68d8b)) (q (w 0x23da379c6b30de5 0xc1447b46e78dce 0xc0e18188f6860b 0x23da3f9c6b30fe5) (w 0x1acc2fd49fd95b2 0x281e58b88f68bf7 0x23da514cbc911ed 0x2dac47b4a419706))) (q (q (w 0x2af656a88f69517 0x30a256acc2f11ed 0x30d447b4ad98d66 0x2c5e61588f69623) (w 0x23da4b1c96311ed 0x2c3447b40ad815a 0x2c7e5cb88f6961b 0x23da59bcced11ed)) (q (w 0x1acc6364b419862 0x2d9665888f696c7 0x23da5b4ccef11ed 0x1acc5ff4b6b9a2a) (w 0x2e5e67f88f69707 0x23da5d5cd9d11ed 0x1acc6404bc99b36 0x1b9637288f697ff))))) (q (q (q (q (w 0x23da601cc0311ed 0x1acc6cf4c0b9ad6 0x308e3598dc29827 0x23da2b6c6b30ad9) (w 0x369447b4c299ac6 0x289e51388f69857 0x23da617ce9511ed 0x3b8447b4c319dc6)) (q (w 0x31b677a88f6986b 0x23da41fc83f11ed 0x31cc47b49af935e 0x32067b188f698e7) (w 0x23da64accaf11ed 0x3c8c47b4caf9b26 0x33b67a488f69963 0x23da4adc95b11ed))) (q (q (w 0x39e447b4b019602 0x33de79e88f699df 0x23da67fcda111ed 0x3d1c47b4d159e86) (w 0x2ece5d988f69a63 0x23da5f6cbed11ed 0x30ec47b4baf975e 0x34a669488f69877)) (q (w 0x324269ace0311ed 0x1acc49d4c918d66 0x262635989889277 0x23da5f8c6b317e1) (w 0x405447b4b2b9656 0x31363598c4c9ac7 0x23da6a7cd4f11ed 0x1acc64d4ca39946)))) (q (q (q (w 0x35ae35990d49937 0x23da638c6b318e1 0x1acc7504d339a66 0x31a63598c689aeb) (w 0x23da5d8cbb111ed 0x374447b4d939c3a 0x24be49788f69b33 0x23da020c04111ed)) (q (w 0x416c47b47618ec2 0x367676788f69b37 0x23da4c9c99311ed 0x132447b45b38b66) (w 0x1ca639488f68993 0x23da6cfcf3111ed 0x1acc1904af795ee 0x368684e88f68643))) (q (q (w 0x3f1a5dccbb911ed 0x28bc47b4da58d66 0x36e670588f6945f 0x1a22656ccad11ed) (w 0x85c47b46898d66 0xa563598294842f 0x23da6e1d0ef11ed 0xc9c47b422f845e)) (q (w 0x31763598c5c864f 0x2472680c6b31a01 0x2b4447b491d8d66 0x373671188f695a3) (w 0x23da14ec6b30539 0x1acc89a49ab9356 0x172e35985ca9ba3 0x23da6efd03f11ed))))))) (q (q (q (q (q (w 0x45ac47b4b15962a 0x37ae73d88f69bc7 0x23da6fed0a511ed 0x313c47b4a219442) (w 0x315662a88f6989f 0x23da6ffd16d11ed 0x3a447b47d18fa2 0x2ae05588f681d3)) (q (w 0x23da4eec6b313b9 0x216447b4e039cc2 0x2f865f088f690b3 0x442a702d17111ed) (w 0x340c47b4e098d66 0x5fe0bf88f69a07 0x23da6e9cdd311ed 0x1ea447b40a7814e))) (q (q (w 0x6de0db88f68f53 0x69a0ccc6b30331 0x403447b41a78d66 0x135e35984d69c17) (w 0x23da356c6ad11ed 0x267447b46b3902a 0x6260c488f6902b 0x430242dc85b11ed)) (q (w 0x76452648f79286 0x26763558d109287 0x21ce478887311d9 0x30a66148c27073d) (w 0x29c2709c58b1e6d 0x2d1c1c64e1d89d6 0x58e0b1858b075e 0x3f921c6d10911d5)))) (q (q (q (w 0x105446443af80ca 0x21bc2f78f949193 0x388e4808903168f 0x6c2464c8c911a1) (w 0x712717cd67030e 0x187c74c47bb8f76 0x29ee0408a7a9c8f 0x238c47090551189)) (q (w 0x231c1738294918b 0x23cc82a88c69ca3 0xb9c83a4e6191e2 0x39e604981c49ceb) (w 0x1ffc4f28efd17f5 0xf3c8434bfb90e2 0x39f60a480ca9cf7 0x2c542a1873d098d))) (q (q (w 0x13ac22d8b3107aa 0x38e2598c99319ee 0x39142f54e7f81ea 0x3a5614483c29d13) (w 0x441274cc32306ed 0xfc69f80790182 0x1dfc43485409d43 0x3a8e2d080408a83)) (q (w 0x3dc2762cf7118fd 0x1c6c5d24ecb8bee 0x3a6c76386b08e37 0x3a6e05084bb0916) (w 0x21f2763c0871419 0x95c6c4438d871a 0x7fc19d4d8983d2 0x1dc06941ff867a))))) (q (q (q (q (w 0x36c46d3433d859e 0x25847ff4ecf800a 0x22b40e6890a9dc3 0x7cc15f82a4839b) (w 0x22b60dd8fb90ea2 0x317c301861911e1 0x283c3f6861d11ee 0x11b439c887121d6)) (q (w 0x21f424f88bf0d26 0x23de3f28b7a8c07 0xb9449780f119fd 0x14d25d5cbab16f7) (w 0x1d2431845358eaa 0x3bd61eb8c5e9dc7 0x247a741ce8303dd 0x162c4304b339666))) (q (q (w 0x3bf647d88ed1152 0x23ea77fc9cd11f1 0x104445f4ad795ae 0x3c1e13c82548823) (w 0x17aa787c5a11cad 0x4ac4ee4f238922 0x31c2798c00313bb 0xb047634f378256)) (q (w 0x3ce669187829d8f 0x176a79dccc31bcd 0x267c76649ef93de 0x26c4cf84889e7b) (w 0x3cc661848e9e87 0x437a661c51f1e3e 0x49c088818521a2 0x1edc4544f47890e)))) (q (q (w 0x72a3dbc8ed11de 0x44ac7a4c1c7035a 0x1434661805f00ae 0x3cc0058f470a12) (w 0x1772661c51f1e3e 0x330c2474f47810e 0x3d8e0b690bc9987 0x224a7b4cf4710f9)) (q (w 0x49c7b48d5d9aba 0x2ca47014f698222 0x3d8c4ab429d853a 0x794286818492af) (w 0x3cac2bf8f550366 0x25bc26885690ac6 0x3d8e1d2839911da 0x7c3cd5d2239))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459644815663473045342135697422),(1,9150666050926625734753),(7,1188999232510689289),(25,1080987069898670224),(29,65289410570967669760229511),(32,121510666289266),(36,563003283695091741),(56,53199119357152700186869899),(57,936862535705043083),(63,1013423727491358865),(66,14352854951277199802385),(69,8486497689285307252936),(83,1058472370161967218),(85,1058465768797167730),(86,1139527814250438770),(93,1080983769819512859),(97,66498631664601462463430801),(99,1504245711217672239),(107,37782510941179011878092822),(108,9150643506538129285217),(112,6287829244992428595538186706436102),(113,28110587807869520008265734),(116,129207314276466),(125,41875063330742616552647318617246056595),(126,10183021592041931055122),(128,9298240006267967348906),(129,64383048328715367900954771),(152,121502545084448),(153,130869503854043088608698382),(156,8892389108751340716185),(157,34760565381073707878440974),(161,1013424829015400495),(169,7416487435122425118868),(171,614090803631881119930512515220),(173,224852074258438),(174,1841985993033531402),(177,940939013525403961419945697309),(191,581898015011997952937150177394),(193,544759510679549847462585991314),(194,123709286916303),(196,10469916705),(197,114852565094406978030247963),(202,70730425570698807533109262),(204,1040455223813054579),(207,30239925518358),(211,127005874872366),(219,120406120915058),(223,157232310468630),(224,157232310468622),(225,157232310435854),(226,157231907782670),(228,10470228001),(229,10470162465),(230,1008926173768138785),(231,15503646766),(232,123155504037921),(235,7505387883296789250697935456788507),(240,62871558931738411075223692),(243,222104838832168),(250,13208413748962376736809),(255,767611684168065468537604784168),(256,911198831170329092483483123760),(267,102816619053134),(273,1558296054712582203),(277,1612345298024603689),(279,842273745968218226),(300,1035928528602734689),(311,7708211984171665776226566818062434),(317,32039633624114613744893967),(323,1058470170803470504),(327,1121499123834839191),(329,138554573168781),(330,1053968764427460658),(334,69823436017550810080723083),(336,26391433527334),(354,98967926202513),(362,131953275027600),(363,1117019163707097185),(366,4612194984013112729647),(369,2515303550009019421672902249234470),(370,124259512238194),(374,17531416866987303042629638),(376,1040445325188653191),(378,129208119910446),(379,100617462112370),(381,102816485367922),(382,99517816004722),(384,102816619585650),(385,100617327632498),(386,102816350888050),(388,819754100241612915),(389,837768498751094899),(391,4612208498113751294043),(393,921139219441970303187357958226),(397,96768433111086),(400,75264192533139554221342835),(402,94909679841768682671276091),(403,6936818045460558168178),(409,4612167956919938048017),(414,72845455256526777952116872),(417,8633913987295756763182),(432,4464512927989814886425),(433,4787230566592869173743951543910560),(434,2103172047373022330904),(435,4427475311459307946008),(441,75264635128894884081279129),(442,136901614207129),(444,136351858475160),(445,120410080493651),(446,8080525187430506422427),(454,927820694585835552),(467,11585073224685896048666),(471,8117414163180929843339),(473,43433863675930),(482,13651153631026661310514),(483,517972787932479526),(486,4427619444241717592088),(495,1837524727892598790),(497,1121523315976560841),(498,517946396431958042),(507,886401642377635721902182293551),(511,14905446625006609326090),(513,279801350429790208583092281358),(515,995414828620832910),(516,131957033328807),(520,1062978719843835950),(522,486447589735653418),(523,136355549880457),(527,37389000051368593396386383260223217809),(529,27506161805062804009533446),(531,1558304301049856011),(532,32039633624114613744893962),(533,67797402372312750923445173886997069834),(544,1053962173599563979),(546,130305953980587),(550,79724190720046),(552,4612231017211802509372),(554,1630361895557537869),(555,8597218666330316988586),(565,824256600089084042),(566,131951059410991),(569,8855419053355559501905),(572,1504246261309063238),(573,1504246261309063182),(574,1504246261309030414),(575,1504245711217672206),(586,1837530776011939919),(588,563003285104230429),(590,12483526689),(593,581900130225930512271197724686),(595,8117553796211801292946),(598,9596829722),(607,72845344589573134576918664),(609,132505379938449),(612,6936818041063652671602),(613,12987016787981905813536),(614,13577348635934797389872),(615,66497856896837421186105483),(618,623984046342550348275899064398),(619,65894427117300319310200947),(624,14295916658),(626,120410819158130),(628,117112149532786),(629,14698569842),(631,14161174642),(632,120410684416114),(633,981901281160478835),(640,307045703955184262902547415072),(641,2072688),(642,420),(647,126458669998286),(648,1135043461982658749),(649,74961665934843113161072789),(651,544757696995631995089851752600),(652,932338592495321134),(666,29319734988387194570358790),(667,1843324),(669,896306371617738378730550288463),(671,986402131270672523),(672,15237983426389368635409),(679,9298240006267967332491),(682,1058459725174530187),(683,50583642456090),(688,111829881506892948152139803),(689,1558296054712647754),(690,1558296054712647706),(691,1558296054712582170),(692,1558295504352788506),(694,121510196109427),(695,1085494515534741673),(698,8080619774019407945867),(701,990912328102002771),(711,1837521980522823709),(713,1058472919313989746),(714,563016481593196636),(716,37480131907821365445066780),(728,1585320401054597152),(729,846779546564911218),(730,1585320401323098144),(733,1843312),(734,12987016787981636993041),(735,7018540696129529389610611375349786),(737,563013731606028348),(738,517967289568845853),(739,3579082725447983906838),(740,981897980947857440),(741,9334894774494520754291),(742,43433863675926),(747,544749839051600474697813344396),(748,1585320401323098192),(749,1585320401323032608),(750,2147663886),(751,1771099121151471960078),(752,8855446081008154804368),(754,8855473083357954695207),(763,129208120270962),(765,15436898419),(766,15705333875),(769,59848248285538505636569102),(788,43985767284783),(789,102816619479187),(791,891425031574052344718489616454),(792,1747449987975569480),(798,123151476981792),(799,70428415436174596618125454),(803,1085481319381712967),(813,62569475050789542951002254),(825,7707625169460437423097580949741640),(826,12282200097),(827,4612167936026800963631),(828,8671010164918560612486),(833,1058458625931321514),(835,8892375592454766067885),(836,72544293987523164351414387),(838,936862535235518603),(844,7464550728467797728579036809797680),(851,1085487920612253835),(854,8671010167118389411954),(857,1049462423068196978),(858,37783175028475312430604314),(859,104576326593708772664172570),(862,63779392602162),(864,134705409843314),(865,134705409581170),(866,134704335839346),(867,124808731189362),(868,134155586912370),(869,134155586650226),(870,1058459717925560335),(871,124258908258418),(878,8486322008206566809616),(879,36272091640008665385730100),(880,931043344219167655751412547668),(881,1103511116020621519),(882,9335174021861613166706),(883,136905641074802),(884,136905640812658),(885,139104664330354),(886,139104664068210),(887,134704470073458),(889,1135043461982355571),(890,1117027411990839411),(891,563012083009683516),(894,1085468127255675049),(895,563016481593114706),(896,13208949747138566045766),(899,85765866651662),(902,986402131606364295),(903,1080990919330308294),(905,1121524412870746278),(906,927841588460568591),(909,4612212999513684181024),(910,856727051368718100774339076155),(913,194065949966350),(915,9150688574425945243852),(916,9335110950026084720754),(918,563016481593032760),(920,1288061931168702486),(921,86447494099214436525146126),(924,432),(932,213856219643910),(933,114363102060679),(934,216055242899462),(935,218254266155014),(936,213308745809960),(937,222652312666118),(938,224851335921670),(939,224853617901608),(940,3449143),(941,3481969),(942,3514655),(943,3547451),(944,6936818041062914310258),(945,145686498721798),(946,3350797),(947,1058470171944280203),(949,3514641),(950,3547409),(952,6789108968389117878408),(953,3350807),(954,1117005966950203407),(955,27202970889757340920266758),(956,3350811),(958,517946946456313882),(959,3383583),(961,10200997911),(963,109412029908202684592807978),(964,3547423),(965,72845861093901949281116299),(966,218256548134952),(967,3187043),(968,3187015),(969,990912328437547147),(970,8633913992243559088167),(971,3350823),(972,3186987),(975,3350827),(976,3023151),(977,267427390608980068933149515790),(978,303),(979,1121499123901980838),(980,129202213937266),(982,102816686727315),(983,11142914397690499817514),(985,3088695),(987,1008926173768056846),(989,2029367048981885141006),(990,3547447),(991,9298276032309361516649),(992,72543814313632103021019278),(993,32989308665882),(994,544759813427198308464242081834),(995,32644945066126123295170586),(997,14020088512500852293692),(998,136355885244595),(999,5111761500856887597461936594403345),(1000,1058472920589369458),(1001,4206317070399232958482),(1002,1824026575072108616),(1003,3394610777814538125334),(1004,224306009833544),(1005,62481180285764706409408955042008801321),(1007,1837511533753065478),(1008,15089954596491553226758),(1010,1139534415481421978),(1013,1085491219147604110),(1014,3514703),(1015,4868347813516238088223192896626720),(1016,3187027),(1017,1062974317032202355),(1019,8080597252170094690443),(1020,3383643),(1021,3394610782210772647950),(1022,45338112846334656269336590),(1023,3514715),(1024,931005871798913197877985361976),(1025,1085496717980950733),(1027,986405429805555859),(1030,36574286156395326617550880),(1031,34155991763778151360233489),(1032,940939013525403965817992208413),(1034,1117016964952383602),(1037,66497598520821549844570252),(1038,3449191),(1039,3481959),(1040,4462655047742850250367179798225035),(1043,827016490425324027076103684110),(1044,3481963),(1045,15503646895),(1046,37783175096033157212422223),(1047,1058448728514576526),(1048,111610229284998),(1049,96217066512527),(1050,126455515504777),(1052,1697919188905623600),(1053,986391133134340230),(1054,842266599142613106),(1055,1099002566443196530),(1057,3416435),(1058,3449203),(1059,3039585),(1061,66499000698578620929720463),(1063,8486326530506415587471),(1065,30790016974870),(1066,139102919499930),(1068,71031291772857637833588850),(1069,76171477279255118063509618),(1070,36573880323514957748928556),(1072,563016481593065532),(1073,32989308600346),(1075,544997684231667760),(1076,3383631),(1077,416),(1078,66528238829624),(1079,424),(1080,428),(1081,109416273159295822887477290),(1082,9298240005716868702286),(1083,123155772473377),(1087,1080987069696835665),(1095,6936818045462168944774),(1098,1085496714558021798),(1101,8486186851289478258711),(1102,127558852403335),(1103,1085463728604979342),(1104,1974396),(1107,70126220825223339401609350),(1109,61057211016662830317445259),(1110,6125567491376331656752387993034762),(1114,788210208870621318),(1115,79724190687278),(1116,827043686533867342118183862342),(1117,4543690600296139803908523778424854),(1118,819750799357165583),(1120,39881383564145352704094190535471972366),(1121,1040428282691068039),(1122,7261682063565781206096727329161263),(1124,70729761325728686972256298),(1147,1139531116342100001),(1166,70730646958599258543751206),(1171,9335038906177552965786),(1175,124255217016946),(1178,13577938674006771957840),(1181,76171182108771461058199608),(1183,123709756661899),(1184,9298194903193631940710),(1185,542279700448223087761007190156),(1186,14832836817),(1187,1139545409791606890),(1188,113813011112078),(1189,84122774159498),(1190,13872496542763753201752),(1191,127008089776263),(1192,100957333674368742474727496),(1193,9150621011627119288416),(1194,5030631862445970944682162291220512),(1195,3357676757270472687638),(1196,783720353071489158),(1197,8338770595064497520754),(1198,1058459725644046478),(1199,932357836364963985),(1200,34758794277445106273533967),(1201,1058473471284658290),(1202,1288079525166710798),(1203,1062978718232862859),(1204,14564294809),(1205,2892063),(1206,1035941174060408946),(1207,347),(1208,50031738748950),(1209,32438948806682),(1210,66527433523256),(1211,1058466873409683663),(1212,7859263322892843270280),(1213,563003285842821152),(1214,1085484072322023622),(1215,53332220182560),(1216,1080943082922696719),(1217,8855473062466563088465),(1218,3099395317540793450536),(1219,2147696662),(1220,9150666051479267827827),(1221,127007486197902),(1222,544999334170386520),(1223,8670956116774760267930),(1224,1080930438807871576),(1225,120960977551474),(1226,118761216139399),(1227,119311240405195),(1228,977397681265098894),(1229,1585329197751664657),(1230,136355079987377),(1231,116562259992721),(1232,71334740879533037279838348),(1233,100949253977952506867752974),(1234,8701433523733667265032464413892622),(1235,1058448728514674830),(1236,11142297321521979711530),(1237,842273745229897842),(1238,11142315338119512449038),(1239,846779546565165170),(1240,1044962120431952007),(1241,1504253408134668358),(1242,2482463),(1243,108205613165563492789141574),(1244,12987453666283154538528),(1245,842271545871089778),(1246,9298167922280885215325),(1247,1013423728900579470),(1248,1135043461982617785),(1249,14020088512500382261301),(1250,109962371203209),(1251,14027399318),(1252,116010826260627),(1253,1062978716488294539),(1254,9298240005711164497980),(1255,1771099123350495248398),(1256,4612231017211466883163),(1257,1035941176275222675),(1258,88521223381088),(1259,121504357154906),(1260,127007485771918),(1261,1062978720179241074),(1262,837770147750010995),(1263,103912171069467),(1264,136903090692231),(1265,1139513522008596634),(1266,3514721),(1267,3481935),(1268,24181431311148993462222862),(1269,990912328102027398),(1270,120407060603014),(1271,29319845736436971480891424),(1272,3416379),(1273,50031738748942),(1274,707150362641645626),(1275,102814874558598),(1276,1013431426891784399),(1277,127007553347786),(1278,120410080493682),(1279,1139531116141191322),(1280,3481903),(1281,1396217593001721878),(1282,55315034689386229911437448),(1283,1017928977057505394),(1284,2066283055127843782678),(1285,1121499123834757255),(1286,463901001410535438),(1287,3547439),(1288,96218878451851),(1289,1040432131183337622),(1290,139103053766856),(1291,3416445),(1292,1121496924475826326),(1293,213310893555784),(1294,103366643826827),(1295,626446022704158281875865084041),(1296,8670811988390866919538),(1297,563012083009781840),(1298,98416693690502),(1299,1139547610090455154),(1300,9298276030116244635762),(1301,34155733468823776454246414),(1302,3416411),(1303,1058472920119394418),(1304,108203104070562660382826534),(1305,2744607),(1306,1085494517078286505),(1307,1085496716705276043),(1308,4462667441652123926058495919726737),(1309,9298001285247925452954),(1310,15101272268),(1311,990912328639283339),(1312,8670811986191574941810),(1313,1040432130981970062),(1314,15100354663),(1315,13208413754460270542886),(1316,8634112177563386011744),(1317,116560246309013),(1318,66196252509633430609363084),(1319,1008926173768187931),(1320,842269899086766219),(1321,932347939015483531),(1322,63779392733266),(1323,118761551487123),(1324,14295441555),(1325,1085481321395208337),(1326,8634062628076712738963),(1327,1135030266030686301),(1328,129206173802669),(1329,1135039063399211180),(1330,1080987070167130256),(1331,1040445877024571527),(1332,777502516148493539412450148399),(1333,8634058125027579117706),(1334,6494024117452704669832),(1335,1058470171138973835),(1336,8634062630277010899082),(1337,1914056233065988110),(1338,8486484158686758821927),(1339,65289669010057027776749704),(1340,544997684231733304),(1341,113812741693455),(1342,102816753819802),(1343,17833685210871661313736710),(1344,1918659564040838266886),(1345,32340684347767820887670790),(1346,11142315338119445266446),(1347,1612380482732572742),(1348,13651153631026661179442),(1349,8670811988389457387634),(1350,132505379938511),(1351,1085496714557874315),(1352,8486326530506415587462),(1353,12987588814957059964960),(1354,14020088509751603503133),(1355,129207784136843),(1356,1058466322848465038),(1357,129207784038539),(1358,1288059731944095769),(1359,9335137998015013806255),(1360,96218408665131),(1361,1139531116342493384),(1362,120410080764051),(1363,7969930299079226622057),(1364,990912328639144083),(1365,103915594293390),(1366,96218677321870),(1367,109411771653779054783848495),(1368,3416427),(1369,115462613950599),(1370,1085481323139809415),(1371,56825306493165181198278796),(1372,6973693518111768363158),(1373,1058466323049865370),(1374,842273746773524594),(1375,68727262249052),(1376,1013423729303273619),(1377,14094508182),(1378,123709353934998),(1379,1035943376841785487),(1380,1035943376841785478),(1381,1135043461982617789),(1382,118761148981398),(1383,123708951306390),(1384,8634062612682207576178),(1385,102261762416683),(1386,76171477279255118197964914),(1387,138548934582331),(1388,981903480251269235),(1389,13577366650333239574576),(1390,123709286916174),(1391,1058469622188712090),(1392,1522279352455815186),(1393,114363102093451),(1394,116562125750471),(1395,120410617782426),(1396,123709890978009),(1397,115462613680263),(1398,1058469622188753101),(1399,128658296430691),(1400,14094229639),(1401,121510129402006),(1402,121510129442966),(1403,842273747041992818),(1404,132505044336841),(1405,932353984919879819),(1406,10552519497145680920590),(1407,129755929460842),(1408,120411019985010),(1409,131953543487632),(1410,123709890977992),(1411,121510196502728),(1412,1139539913039519898),(1413,112163474841735),(1414,124259646742642),(1415,1058466322915647686),(1416,139103389261938),(1417,12282159242),(1418,1058466873409732722),(1419,1085496718316347506),(1420,124807925784691),(1421,12766200861180406939674),(1422,563012083009585200),(1423,124259109585010),(1424,1288061932712206361),(1425,4612194984014454849553),(1426,481935743771099215),(1427,563003285842837578),(1428,127007620407462),(1429,1099007517198532722),(1430,65892212823396703455674382),(1431,8486434621845811880075),(1432,9335043413625605308530),(1433,9298276029017134923869),(1434,355814610286411801),(1435,136904366006386),(1436,9003002016999626956948),(1437,13356005721448725102666),(1438,109412682498185),(1439,563012083009732650),(1440,1062978720179503218),(1441,134702725243050),(1442,1414199006430904349),(1443,517973337956999210),(1444,7785453852792479875210),(1445,515043509127709532471063355532),(1446,127007687565462),(1447,12765709902292852490266),(1448,8892172917275381571719),(1449,1013413832088191132),(1450,29319845736440270149648410),(1451,32039412254177976394006534),(1452,1139539913509396685),(1453,1139539913509298381),(1454,13577312604388663763017),(1455,481935193277063182),(1456,409871001766641678),(1457,1040451375187173491),(1458,69520134538887693346340978),(1459,13577312604388730871887),(1460,986399381619105906),(1461,74962256311735308865028210),(1462,12987052816778052313120),(1463,1035941176207073322),(1464,9334894775043940892811),(1465,119860794843279),(1466,563003285641101341),(1467,1058466322848104590),(1468,4611951761045328355370),(1469,124259511984242),(1470,563003285842886688),(1471,55616491349509745386070151),(1472,1589839395724034140),(1473,1121516167875862643),(1474,56221766037669437796352171),(1475,517972787932512298),(1476,1058459725509836934),(1477,14497235079),(1478,1040455772629557383),(1479,114363102478471),(1480,508960090381549647),(1481,8302025743848535433361),(1482,932356186828890247),(1483,990912325082046578),(1484,16711385121),(1485,1035946675645563080),(1486,118757322809415),(1487,8486331036855090659496),(1488,71031291808897980798419078),(1489,13208413754460270772294),(1490,53332488618016),(1491,97318390079534),(1492,129207784259659),(1493,1017933924792713330),(1494,1121523315976364201),(1495,1121520564311597170),(1496,76171477238698530349047922),(1497,8670956105778502721650),(1498,936862535235526801),(1499,129758144053323),(1500,75262532168530987465097330),(1501,8633859946850014077069),(1502,65289668825384701358342279),(1503,1080992019110232231),(1504,100617260753031),(1505,74961665912330613857763511),(1506,1058466873409683661),(1507,1121523314097250473),(1508,124259512262770),(1509,96767426256942),(1510,436899196801646618),(1511,109412398870107956041179215),(1512,986403780672577675),(1513,73752592536779443454320793),(1514,1139531114798792861),(1515,8707921672962785788108),(1516,118761350283287),(1517,8670983144970466771151),(1518,98416425255046),(1519,127008090243279),(1520,1017930623036211314),(1521,1288072926284955665),(1522,8634058125577939419334),(1523,563013732679901276),(1524,14094090329),(1525,1914091971287842864),(1526,134150553231474),(1527,186368428949510),(1528,623996741465770981068261556284),(1529,127558852591655),(1530,119857237205085),(1531,916142128071627735384957280306),(1532,127007687368839),(1533,299616249703458678612812840966),(1534,7707895048851962056212470370631696),(1535,6863013045421294633075),(1536,9298240006267967611082),(1537,76171182131349938308202610),(1538,9298240006267967471818),(1539,12323397862743259406350),(1540,792729753094414482),(1541,1121520564580032626),(1542,111225787599529900205940815),(1543,76171182131347190535807180),(1544,10067058771),(1545,6899902034917157068915),(1546,544757697290793403921059741836),(1547,14094033031),(1548,10552519497145680920598),(1549,139103053611165),(1550,1666456664415027250),(1551,15348200029416728420384),(1552,1013430876397371545),(1553,569508639874179046496250486899),(1554,114852565094406983399596124),(1555,842269349062525062),(1556,6936818041062712983666),(1557,1098981675721973874),(1558,136904701657289),(1559,9298276030114096889970),(1560,120411019862130),(1561,1842022277185617926),(1562,134155586986098),(1563,118760544854169),(1564,127558852616358),(1565,1139534962821079154),(1566,86446239720610822038487062),(1567,4612203994514123972650),(1568,96767157788718),(1569,7564079388915934544008),(1570,120410684342406),(1571,61147003124512628533347499552801423432),(1572,10067058759),(1573,1630361895557636173),(1574,1053968764359983142),(1575,76473229100774268458852466),(1576,1058466873409495179),(1577,927843781712404495),(1578,1058472919515086962),(1579,1035930730914758803),(1580,508960090113040416),(1581,127008089751687),(1582,6899902032168378056819),(1583,12322933991431280402446),(1584,1288072927291637782),(1585,29319845736440270149992480),(1586,50029926785038),(1587,10268893322),(1588,41210936224587150240700897138117329011),(1589,13577366650333038387277),(1590,842274297670066290),(1591,14496194583),(1592,981898528287678579),(1593,842274297670320242),(1594,1058470171944542347),(1595,121510733349021),(1596,32038452888361113923944458),(1597,7969714102104837218440),(1598,118760746180743),(1599,8560329705972183711912),(1600,1098993770350174322),(1601,1085496717980852429),(1602,16711885004),(1603,71032730754029767500349595),(1604,100067437764751),(1605,127008090022023),(1606,9335110971468507898056),(1607,990912328638898323),(1608,6936818044912748806259),(1609,17531343052985563827470346),(1610,1121511768487010418),(1611,138548934877277),(1612,911193692718559914615343013959),(1613,119856365101171),(1614,616567892894588971334980010152),(1615,65288746528717261354746001),(1616,1035948324644380819),(1617,1017933924591100018),(1618,8486515705333084176584),(1619,130306826453197),(1620,14094483479),(1621,986403230916870298),(1622,846779546565034098),(1623,8338874179505261527154),(1624,120407999996018),(1625,15033663521),(1626,127558852821199),(1627,1058466323519676623),(1628,139100906021032),(1629,8670987648569691291822),(1630,1139531116342124698),(1631,117108257144966),(1632,1058459725174284427),(1633,7785458355292259934359),(1634,562088555572449353610422337682),(1635,127008090226895),(1636,96768432914478),(1637,986399382491603098),(1638,12322934001327489499150),(1639,1135036313881665675),(1640,1058470171206344843),(1641,76473708738656327737770163),(1642,886396504000112935318688727112),(1643,3099404326940413845510),(1644,109413756493959),(1645,842274846687944858),(1646,113808983597131),(1647,8523413689381267292328),(1648,121510599155912),(1649,950328247362216010),(1650,3579064711049474424846),(1651,7707625170669437038695704552898632),(1652,1058460275534053515),(1653,1085494518957334663),(1654,8670956105777965752434),(1655,128107802738802),(1656,1058460275534569670),(1657,1053962173465305238),(1658,1040448076048302222),(1659,120410550640754),(1660,113808983597127),(1661,1040445326933483655),(1662,13355924648406880313355),(1663,120406859235442),(1664,981904029939548275),(1665,9298276030116109803634),(1666,127007485812883),(1667,9150666051479267909830),(1668,1855549574715605080),(1669,1067469673812541582),(1670,13577920662914648899632),(1671,127008761045127),(1672,1117024664621359281),(1673,1974368),(1674,1139534963089514610),(1675,116008611299462),(1676,116009685147786),(1677,68613440138143526198296711),(1678,127008760848519),(1679,986391134678147211),(1680,93469629595694),(1681,123708346933398),(1682,8080606234080112173199),(1683,1058448728716075162),(1684,1058472919582457970),(1685,14020088505352482938909),(1686,113809520967815),(1687,1058448728715903115),(1688,9298176929482153582706),(1689,1013424829016227954),(1690,76171477238696330990370930),(1691,851283145454321821),(1692,103916399558813),(1693,224854087524358),(1694,222657211752454),(1695,123709890822301),(1696,9150666051479267565703),(1697,102816485294234),(1698,13651153631026661310546),(1699,1139531114798727325),(1700,130304812982440),(1701,623994323983093688972834766890),(1702,1058449279075868826),(1703,124257096065138),(1704,74962256293718160435232903),(1705,932356186829086859),(1706,8486322025257252274310),(1707,896312544523829383),(1708,120960977551507),(1709,1044962122311000233),(1710,10201727009),(1711,71032730812578761746538634),(1712,34155733468823776722804768),(1713,71032878418063696915398770),(1714,62871485144761566481203340),(1715,8117414157133615882380),(1716,11437526291494759424041),(1717,7785363769252576936051),(1718,1040428282691272873),(1719,103366643761299),(1720,1288079523354746894),(1721,85221950218374),(1722,69521278336081311319507059),(1723,936862535503716487),(1724,114363102011527),(1725,8301958157414907936913),(1726,1040451924539949206),(1727,8080651300866537078923),(1728,1121523865061097589),(1729,118760544723082),(1730,83022926962826),(1731,9298212975317508284491),(1732,8486344547104082747565),(1733,1135011021960085660),(1734,1135011021960126620),(1735,1053963273782313099),(1736,986402131404865678),(1737,9334894775044410531954),(1738,14020088509751536082989),(1739,13490135175),(1740,986385087162572914),(1741,8338901214297434013810),(1742,8634067138824910782578),(1743,8523382169133691535474),(1744,1121511768352768114),(1745,1040432681274695830),(1746,71032435525044950306791539),(1747,8523413684433464967302),(1748,9150666051479267647654),(1749,1135039063399309484),(1750,127008761307302),(1751,43985767284750),(1752,127007821758663),(1753,8523413689381267292294),(1754,1666447868322136114),(1755,65289853522512868277403784),(1756,1058473471284396146),(1757,767614100285683728870908674075),(1758,11437499272096421175334),(1759,13356357008817132494946),(1760,76171182131347188388020378),(1761,1032495794575179479080858001434),(1762,127008760782983),(1763,13651396827605965365330),(1764,127008090169494),(1765,1139531115805253786),(1766,1121516714007257202),(1767,8486511180284925698087),(1768,1103501769634365555),(1769,9187537021627946123378),(1770,981886983817396246),(1771,30829600828698431366184966),(1772,129207784546474),(1773,113259361722383),(1774,113813212414094),(1775,9334894770645156020338),(1776,463901001343385614),(1777,995408780903792754),(1778,1135026959375073312),(1779,15033565217),(1780,1008892084880891931),(1781,1053956124540297330),(1782,1085496717980573866),(1783,8892371099300633428145),(1784,76170997623352613364146330),(1785,131955220553809),(1786,13824811023),(1787,164378196393990),(1788,17531121683048928624328710),(1789,846779546095444138),(1790,124257364500594),(1791,1058472916428152946),(1792,824256600088977543),(1793,8523368653386201284722),(1794,117108257243250),(1795,986399381686542483),(1796,950359589014364275),(1797,121510330515570),(1798,102816753819818),(1799,23575750664013640577925126),(1800,101716571013289),(1801,4612167953620597448730),(1802,6862977020473640075402),(1803,1139539913509134509),(1804,1139539913509036205),(1805,842269349196808334),(1806,8634062628074497851506),(1807,71032730812568866141888668),(1808,120960977428627),(1809,70730646877534465519370282),(1810,4206235996809310306327),(1811,833266548525547670),(1812,8265123232005697019962),(1813,1040451924406165709),(1814,12322906976431257542726),(1815,544759510679549847462585925770),(1816,1013430326843285711),(1817,8634112154473641828406),(1818,1135037413930401981),(1819,1058470170803527855),(1820,134154512908402),(1821,1135028616763613340),(1822,972892980448002194),(1823,932356183070220359),(1824,1040455770549117063),(1825,792729753027223687),(1826,123709286916241),(1827,108203325485551235583762470),(1828,1085496717980590253),(1829,1058466873409249419),(1830,129758144512139),(1831,65289410557456870878118033),(1832,8634112154473709068347),(1833,66496823744058005491163275),(1834,12765628834750780792858),(1835,990912328639144093),(1836,29319734988405886872133638),(1837,1117024664621359272),(1838,131957033476281),(1839,13355929156955920621615),(1840,108207494967663784778072111),(1841,1121523315976298665),(1842,264946674421302480245042307086),(1843,614090803558139179633424580776),(1844,5030631863957386563715866889134251),(1845,56221839824645732097507474),(1846,981901830581215370),(1847,8892398125847945208020),(1848,981896331680506002),(1849,1058466322915647630),(1850,4243233054552609906714),(1851,118757658902675),(1852,1288072925882269703),(1853,1117015867454496920),(1854,537328847096122236276697055372),(1855,1098993768202395762),(1856,941344690761965702),(1857,1049437680969285774),(1858,1085481321395085451),(1859,102816485187731),(1860,8302025743848803926161),(1861,9298167934925336166493),(1862,58830449360938),(1863,65288783476248604570755208),(1864,13208765039629923311714),(1865,1035946675645587662),(1866,1135011022429913265),(1867,10551947470167238508569),(1868,1116996623853338792),(1869,5111763977948954719381432126767249),(1870,9298086833846011830353),(1871,96768767614991),(1872,68007981018575742002372745),(1873,1013431426018943090),(1874,13356577678601401155626),(1875,96768768565387),(1876,9150666051479267508390),(1877,1013430327245922507),(1878,1058472370967634059),(1879,8707921672960638042284),(1880,8264934056631018258465),(1881,9298240006267967209642),(1882,2039904),(1883,1062942976655351883),(1884,8634098664021563957402),(1885,1058448728715903022),(1886,13355924648408021327914),(1887,1058449279075876910),(1888,981870491076845706),(1889,819740354534367366),(1890,5111761502372030161432095437013160),(1891,508963386433069073),(1892,927826745054322822),(1893,76171182131349937167130738),(1894,936862535235281035),(1895,69823804965941434960429195),(1896,123709890961565),(1897,995415928669298886),(1898,842273747646120104),(1899,986403230782185611),(1900,9150404784419448447030),(1901,8043694750228364476572),(1902,13872496542763753201720),(1903,500184299868763656465291255862),(1904,4243016879570935824406),(1905,29319882629919617180581894),(1906,990912328102273181),(1907,1058466323049701515),(1908,76171182131344440615600298),(1909,932341891634372743),(1910,1085463728873414798),(1911,6899906541816393212043),(1912,8670811983992216232071),(1913,101167352160403),(1914,12323321319691535917070),(1915,6899911046515666509959),(1916,111230030490288337657126959),(1917,127558852329607),(1918,9298140883638408863804),(1919,9298276037814301646908),(1920,9150666051477992497287),(1921,1085484072321990795),(1922,1085463728873414795),(1923,10994750418568285085706),(1924,9298240006267967250602),(1925,120410617364555),(1926,101167352135827),(1927,1013430326775996573),(1928,1058448728514699406),(1929,116562125267079),(1930,13208413754460270772262),(1931,101167352037511),(1932,8080516174183870578843),(1933,11437499272096421175318),(1934,842274846889312426),(1935,118761148833927),(1936,1139513522210095258),(1937,1013430876934242385),(1938,846779546028318867),(1939,8486430115490425069607),(1940,132503232192687),(1941,119859250954267),(1942,1504246261309030447),(1943,8265123242997524987979),(1944,614090803521065538154591576161),(1945,14497234967),(1946,12986944727088460570656),(1947,981898530502271091),(1948,1013418777876291607),(1949,8265073670418691309601),(1950,954876933744763019),(1951,1288061931168702478),(1952,8080516178031825715357),(1953,7822351843439678726283),(1954,106390084321065885076029457),(1955,25840670916625),(1956,8117261028148343046177),(1957,1135036313881682090),(1958,6899911046515666370695),(1959,2213875024315052957710),(1960,1121498024188764299),(1961,1008919572671488015),(1962,856711332602670283501880361034),(1963,100616656707630),(1964,1288082823701569558),(1965,747786514375157185341655736334),(1966,1080965627274182828),(1967,70730425516595134570651674),(1968,594274089419844137426158207116),(1969,2431068459687799483917478470487860971511038013),(1970,1040450272990978183),(1971,14496981139),(1972,100615448559663),(1973,8744693534779314937998),(1974,623994324019996184319509495980),(1975,792729753027199111),(1976,9298240006267967332527),(1977,9298240006267967193133),(1978,1837537373954220104),(1979,127007485812875),(1980,1139531115805499549),(1981,1040455772629491847),(1982,1085494518957334697),(1983,74962256293718159898493070),(1984,1842038771873669164),(1985,50032745381907),(1986,66196436693305054948753422),(1987,981886983549878294),(1989,981884784526180375),(1990,114363102445583),(1992,1058460275534078091),(1993,1058448728514551943),(1996,932341891634380939),(1998,1058466873409659027),(1999,36573585112556085078188038),(2000,954879131560116373),(2001,1058466322915647623),(2002,9298240006266356580493),(2003,213858971246598),(2005,1139539912234213546),(2006,4612194978516896579613),(2007,1085496717511073962),(2008,534854175943384603354314457224),(2009,1396207697397170198),(2010,34155733468823774910742550),(2011,1058470171273437386),(2012,213858702778378),(2013,299598718729367594470465421318),(2014,117581244339748101895807014),(2015,9298212923639857995875),(2016,8195009592078595304595239553302568),(2017,222654258888719),(2018,1040451924338589843),(2020,1346604327673872390),(2021,1062978718233125037),(2024,353),(2026,413),(2027,4239479217460481894408915371786376),(2028,136351656902713),(2030,932341891634348167),(2031,96768164479022),(2032,3288653839),(2033,932341341543014539),(2035,4482848325663525781442146834940040),(2036,76170997447705630625464474),(2037,8523229028602338467990),(2038,1058458625931436205),(2039,547232368480420023590592848008),(2040,932341341542989959),(2041,12322906976431257542670),(2042,856730678146176996341057290266),(2043,1058442131310518414),(2044,842268247806033966),(2045,1085496717980688557),(2046,287),(2047,1745010702),(2048,129206643695786),(2049,8043627195683057139855),(2050,981853444753719328),(2051,9298140877039728304144),(2052,56826413324833400894414988),(2053,1080983767806246939),(2055,1116992773346967574),(2056,8634058125027579355278),(2057,62871780292669494613074056),(2059,8633724794875492786192),(2060,569508639874179046496250413171),(2061,856730678146176996345218302044),(2063,623994324093756131316914692244),(2064,846779545893945483),(2065,76472675437228434505547921),(2066,119857237680263),(2067,940906974040123966614305194044),(2068,69291121041790809157195973726378098714),(2069,134702188298408),(2070,119859250946183),(2071,66498483964537087903039633),(2072,39216688545572550453213186462837874828),(2074,66196547657538609962229900),(2075,824254950284402785),(2076,623988277582909994478114914452),(2077,62870046285209169762017416),(2078,1116994424628740273),(2080,940910601039015841510602686524),(2081,7674566190327541407759),(2082,14496686215),(2083,9298212975316300472413),(2084,1040455770481967273),(2085,1558296054712647739),(2086,10469777441),(2087,1134986279256711183),(2088,12765628837499559862301),(2089,98967926169768),(2090,108203104088588605979025455),(2091,931005871798895159290219675704),(2092,614090803558139169737283010694),(2094,238046415077390),(2095,37783101309053563839307835),(2096,623994324019910590635405590667),(2097,10201341985),(2098,1139514621117661341),(2100,53332488683552),(2102,1117024664621220021),(2103,12765628834200420999227),(2104,1135030266232520905),(2105,9298275991627162722397),(2106,481917599077490714),(2107,66800715464475091397607563),(2108,8486448143090188738710),(2109,127006882013353),(2110,1040456322586566806),(2111,1135026965348057115),(2112,9150666051479267827862),(2113,1058466323519627465),(2114,1058469621383405766),(2116,8671010148973494280327),(2117,67707889516604967598424096),(2118,127008090218646),(2119,1058470170803527819),(2120,481918149437284378),(2121,3874072990348069928984),(2122,481935193277063238),(2123,71032878224385271357874344),(2124,6899911046515867697290),(2125,138546586230899),(2127,97318524297328),(2128,1040455771018895529),(2129,1771099121151471960081),(2132,76171182140358783877128334),(2133,39216931939441972540383522010923368584),(2134,1504246261309063185),(2135,111225787635561995961163824),(2137,842273747645841542),(2139,120411020255379),(2140,9150638968851158327395),(2141,132503030800430),(2143,995415378242396303),(2146,79172421296209),(2147,1139513521673158810),(2148,981886983751221391),(2149,9298240006266692165771),(2150,1414190210337841178),(2151,157240564908046),(2152,15033630753),(2153,76171182131347190535807123),(2155,1117019166458962054),(2156,114852565058373787260248124),(2158,1288055334098911249),(2159,9596829718),(2160,11677081615),(2161,1053962173398212751),(2162,8707921672962785812686),(2163,113259563843727),(2165,62129386946608),(2166,517946396499173398),(2168,563013732679901244),(2169,1288072927291588630),(2170,335),(2171,62870636662092568835793031),(2172,6774948801943641015287354764525582),(2173,12987070831177367224352),(2174,10133700634),(2175,119303521927200),(2176,121510598287392),(2177,131953543487662),(2182,12987016787981905428497),(2183,12987016787981637378080),(2184,1040445325121503367),(2185,114905475383328),(2187,15090724712026558668814),(2189,8670960626971792859293),(2190,119859249938454),(2191,157239759601690),(2194,101717107900569),(2196,8265132240304329556001),(2197,10134609952),(2198,74962256262181963698995232),(2199,72844680538322124993282214),(2200,4612194984015663063088),(2201,72543149883980306501074970),(2203,1135043461982658740),(2204,7526992244335807979656),(2205,1062978718434410635),(2206,9298140911124588765262),(2207,7748434236364347834515),(2208,113252852039702),(2210,8265132239754171080737),(2211,1117025214175568006),(2212,132506587684998),(2213,1134969235685638192),(2215,72846340961464289745772680),(2216,136903291773078),(2217,1008903635055517729),(2218,123323420671523352985853984),(2219,1085484072322015371),(2220,977382832086065255),(2221,7969808679346279465096),(2223,66497856775238581576958099),(2225,71334740861516985543000203),(2226,128104447197230),(2227,1058448728111824942),(2228,1040450275138724038),(2233,8634112156672665083962),(2234,91277847448039477437923375),(2235,1058466323519627468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563651 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb5c777874517e1 0x2aac38b81ef05b2 0x85c1cc8b711ba2 0x18fc02e8f631f0e) (w 0xd241a3848d1fc6 0x19c52182b50572 0x3c7c005843b00d2 0x3da445f80f30a3e)) (q (w 0x444661841b024e 0x3c7c079883108e2 0x345a1ccccc30a3e 0x236231fc51f1e3e) (w 0xe8c418c8ed12ae 0x12e486883450222 0x106c09384d1091a 0x19c21d83990136))) (q (q (w 0x18fc0348cc30c7e 0x187449a43459986 0xa3c39d87170176 0x211435f8a490006) (w 0x3f542828987106e 0x44414e834d05b6 0x124428f8f1f09a2 0x2472147c50b09c2)) (q (w 0x247c48d89170c3e 0x7c45df871705ae 0x41fc2c288de869b 0x23b40df89570ac6) (w 0x210441b87890ff2 0x24444ab88e48c7f 0x1cec1d1863f126a 0xd344c48cb50c3a)))) (q (q (q (w 0x1344088828f0692 0x142c248851f1e3e 0x12d486884e10bfa 0x123425c899f0976) (w 0x26c1a2841b024e 0x1a421e843b0732 0x1772147ccc300ce 0xa3c00543459f1a)) (q (w 0xa3e079851f1e3e 0xd3602e80670359 0xe66485895711bd 0x123a285c41b1061) (w 0x148c147463fa1be 0x247e0ec8e52851f 0x343249ac4b91725 0x20dc25b84910286))) (q (q (w 0x3f7445f49579faa 0x221482a888696e3 0x2c744464b9390f2 0x2efe0e180871302) (w 0x2efa3e7c7cf1119 0x3b1c496488d9ffa 0x223446888871246 0x2c7447a488d88da)) (q (w 0x2b5e56b88d8977f 0x235a5f8c2c12145 0x401c2ed47cf8f9e 0x106c4f74cc39106) (w 0xb43a5848f0922 0x3b34005402d804a 0x148c079899f1e26 0x74c5f849ef89c2))))) (q (q (q (q (w 0x2fc6440891114ea 0x177c3c28beb0bc9 0x11b40408f3b0386 0x197445f84910cc6) (w 0x3c0c0518061090e 0x177e270800b087a 0x179633c85f71b4d 0x177a33cc7270d95)) (q (w 0x17944f780f30222 0xa3c28f8523024a 0x17964a386ca8bbf 0x4942ef8b89091d) (w 0x2fc22efc52301e6 0x7443f7908b12e2 0x90470b81ee8e4f 0x1c9c68a82d506f2))) (q (q (w 0x373c45d47ef8e76 0x161401648bb9236 0x22ec5f887cf128f 0x1f3e45f81d10222) (w 0xde41208cb90735 0x1c9c32a86c705aa 0x22fc3e7873b0fde 0x7c4f784d10222)) (q (w 0x2a34247802b0b26 0x946ee83d5081e 0x4b44ca84e10a46 0x147c079828f0bbe) (w 0x1c9e32a8ff085ab 0x191458183070bc9 0x265454687271fba 0x21450d45e589c2)))) (q (q (q (w 0x41fc2c2859111ba 0x25fc27e90070eba 0x17945d28871130e 0x27bc0e881112116) (w 0xfd4248848f0056 0x148c0128ddd07aa 0x3e4c28f899509c2 0xa3c2ef812d05aa)) (q (w 0x251c477408581e6 0x299439e88ed11f6 0x134409681d1132a 0x21456c80f3051e) (w 0x2a16ac51f0a46 0x18fa2efc8bf0aaa 0x4946f3800b087a 0x148c079811105aa))) (q (q (w 0x1796079894a85ab 0x5641d081b31e55 0xa4c0f68309130e 0x17ec32c8eb30202) (w 0x225c72c88dc8527 0x25fc83f89470b22 0x340888987174a 0x22921ccc1110732)) (q (w 0x25fc4bd85830a6a 0xaf416f81e68a6b 0x26a469e8dbb057e 0x14d4466891b1b9e) (w 0x12c4768f830ac6 0x261c3ff8a0f0f7a 0x22fc43887390bba 0x3408883991f26)))))) (q (q (q (q (q (w 0x24ac4a389168733 0xa4c1218399121a 0x2b64284850d0222 0x35e425d84910a3e) (w 0x94247841b05aa 0xa3c2f2812d0a46 0xa4e268808501e6 0x261c7c1804b0a69)) (q (w 0x444006802d0bba 0x1a5a016c49111de 0x3f5452a88370e36 0xb4488890b122a) (w 0x36b430c85ed0c3a 0x346404284d10526 0xb546bc84bb0922 0x4b4012848f0836))) (q (q (w 0x148c079828f0bca 0x36606c88ee805b 0xa3c2f2802d0e76 0x1794868402d810a) (w 0x148c16a8cc1005a 0x230439185da805b 0x7a453185ab10ee 0x2ca42bf81f1042a)) (q (w 0x17ec45f85790cba 0x155402f80611dae 0x2a64040843918ea 0x267c0058b0f0922) (w 0x10e4587802512fa 0xb427584df1532 0x148c14780f30222 0x2160798d84805b)))) (q (q (q (w 0x222a10ac523091e 0x391c30e8a551b02 0x3b1c4438b930bde 0xa4e0fc8505103a) (w 0x246c4c081d30385 0x280c14942d59112 0xa4e39c87bd03f2 0x221448b81d31e8d)) (q (w 0xe6645e85dc83a7 0xb540e98293118d 0x22fc6d988710eba 0x8540028f431aa6) (w 0xa3c268811112fa 0x17f426f85230a3e 0xe6210ac02d09d6 0xb54092829303a2))) (q (q (w 0x44445f800b03a6 0x1d7428f80f309a2 0x2a8432841d390e2 0x1d542c7910c8527) (w 0x221c49689190eee 0x1afc17482e70526 0x14144228fd51012 0x12c577886b1562)) (q (w 0x4940e885dd130e 0x17f46d68111001a 0x2140e988c70016 0x106c2ad80f309a2) (w 0x137c21683d507ea 0x85421d8d191b5a 0x13ac147802d0bfa 0x2a343a5800a83a7))))) (q (q (q (q (w 0x10ec26f80f303a6 0x21424641d3842a 0x137c29181d3133e 0x29aa0e9c2150876) (w 0x106c2474215804a 0x28c8088f988527 0xb562fe8db31bde 0x354c20d8de71061)) (q (w 0x12ec16a821b165e 0x2b641e98be51b06 0x304c6d9821a85ab 0x32cc6ea421b8056) (w 0x123c033891f0436 0x2f9416a8a650136 0x4446c1802b025a 0x17f4079828f09a2))) (q (q (w 0x142428683d3005a 0x74c28f852315b2 0x71c1a68cb28437 0x28c80882b885ab) (w 0x30f448f8c188733 0xd3402b848e8a6b 0x25847144583835a 0x3cac0e681c50aca)) (q (w 0x14d40e388c70b06 0x14d602f8afa839b 0x21c43ae87ff039a 0x140968399117e) (w 0x143407984d10222 0x147c2918ad90a12 0xa3c016821b03a6 0x111c5ca800a839b)))) (q (q (q (w 0x2b641e980f3039a 0xb40e9851f0a46 0x3cc10a800a839b 0x85601681d30a46) (w 0x261c0ac806918b9 0x45142ee8081091e 0x143428481cd042a 0xa3c079811115b2)) (q (w 0x7360e985230a3e 0x21c04886dd01c1 0x11c59788bf117a 0x81c870421586fe) (w 0xef41dc81ef1986 0xa7402e81b3076a 0x8548b4898b0922 0x177440487bd0102))) (q (q (w 0x5d47ea8739130e 0x8b458181ee8437 0x28c5298e1b053a 0x86a1ccd16902ea) (w 0x147c0888175123e 0x14096852303a6 0x86e0e680f3051e 0x261c2ee87bd0429)) (q (w 0x1b1c1d142158e72 0x380c034840f196a 0x1eda2c1d169091e 0x45a424885830102) (w 0x86c79e82150a6a 0x13840e9851f0222 0x86e1478523039a 0x292c08783291439))))))) (q (q (q (q (q (q (w 0x428c43e453589c2 0x160e45f846d03e2 0xe642c190df0539 0xa762708f0322d2) (w 0x223447790c511e9 0x133c1ccc8bf077a 0x1384781829d165e 0x267c809429d82ea)) (q (w 0x4f409f8535053a 0x148c28f81110436 0x4b40e684e1005a 0x4f6079828f000a) (w 0x1bc0ec81e1160d 0x86e4cf809b1e86 0x2cbc0348399073d 0xa760ba8cc70912))) (q (q (w 0x3b3c03486c70741 0xef46ef82151316 0x1414e84630b6e 0x437c0ba84e11e06) (w 0x85210dc4e10436 0x10c42318f43198e 0x44409e821b0b72 0x138401681d30a3e)) (q (w 0x140968523039a 0xd1209ec0f3051e 0x142c6a942158222 0x21c43ae8c3d117e) (w 0x854270899f09a2 0x7340e98111027a 0x7841ea413d8a46 0x26c7a1843100ba)))) (q (q (q (w 0x71c6f381e1933e 0x3cc002812d027a 0x7342708523051e 0x2c09281d0827b) (w 0x17740408a6a83a3 0x3cc08881d1042b 0x4f401681d30a46 0x148c088821483a3)) (q (w 0xb609e802d03a6 0x7444cf85230919 0x3cea09ec1cd09c2 0xb4079813d004a) (w 0x4f6718848c805b 0xb4291808514d6 0x1f47a4911c839b 0x2c1c25c82b904b6))) (q (q (w 0x269c0c2850d0962 0x123c54c89a7030e 0x23d203ec48d1bba 0x12dc248814321d6) (w 0x255a0a1c6190c3a 0x1f445f81430e86 0x34640e68085091a 0xb429180f30222)) (q (w 0x17f46d9895680fb 0x17ec54d4085917e 0x10f44b3848e8287 0x50c0f488a6839b) (w 0x10f40e6848f14c6 0x13842868157010a 0x1a3425881850bd2 0x147c39f87430e8a))))) (q (q (q (q (w 0x14096802d0a46 0x216079828f00fa 0x17f43a189891aa9 0x1a40c284b709c2) (w 0x15540518d53091a 0xb403e8005010a 0x45d2016c28f0a46 0x245c46f891b0582)) (q (w 0x283c46689191106 0x266203ec739174a 0x3e92042c5210a8e 0x13cc020415780b6) (w 0x1d483b81b0839b 0xf4c2d481cc80eb 0xdac77b87a683a3 0x63403641d383da))) (q (q (w 0x1dac3ae80b50382 0x199c3ec876510e2 0x100c27e869b0cd2 0x1d8c007406d8582) (w 0x70405b801701b6 0x1db409982a50386 0x1b44208a0f0f12 0x3f4416085bd0bb6)) (q (w 0x2f7c016908c801f 0x299a05acc8500db 0x2de05282f10d5e 0x1ab2099ccb712f9) (w 0x200c61a83d50a2a 0x4ca0c6c5f7162e 0x4ce21c806d07d6 0x85657a81110b8d)))) (q (q (q (w 0x266210dc54b00d9 0x34b2147c0a507da 0x1cec7b8429d814a 0x385c82481ee8583) (w 0x17dc76582651a2a 0xd168428a3c85e3 0xe662fb82f11755 0x8562bf84910429)) (q (w 0x7ba1d0c67d1f95 0xada1d0c3a10dfa 0x25144fd44038596 0x20ec5d0443180da) (w 0x7ba244c20d0ece 0x360a0e9c1d31416 0x164c2fb87450e1e 0x333c6c144cf800a))) (q (q (w 0x164c3a2873f0e1e 0x133e26785f71b4e 0x1d0c5b583d115a9 0x1b3c8158ded0d02) (w 0x258c11985f70d92 0x142e27089db0b26 0x14b431b83490cf1 0x1f4428583d51cde)) (q (w 0x164c2fb89db1bb2 0x300a285c4cf12c6 0x2c7c7378643079e 0xa1c17b8baf1876) (w 0x17dc28580691682 0x133c2c989630466 0x17dc6838d82899f 0x1d0c3a284cf0b26)))))) (q (q (q (q (q (w 0x17dc6ec8db0899f 0x1486270850b899e 0x190c1a48ec5195d 0x1a440f485291d52) (w 0x37643e889db0e8a 0x17dc2858b1f07a2 0x399a290c5210e86 0x1a4478482b503d2)) (q (w 0xc0c22184850e8a 0x34a44ed85210012 0x2c7c1e884cf1bb2 0x1cfc3a185f70a16) (w 0x110e277800a856b 0x133c3a18ad507e2 0xad45a080690e7e 0x7bc7418d5a8a17))) (q (q (w 0xc0c17e8e69170a 0xfbc520800b0e86 0x2c7c5eb8745090a 0x1a428583d107a6) (w 0xad426785f71682 0x14863a28c028a17 0x142c329873f07a6 0xbdc63f4535856a)) (q (w 0xc1a2aac5f703d6 0x36e42aa82870416 0x7ac73542878bee 0xa1c20486431b52) (w 0x7ac73345558bee 0x9a42aa8c2f1a6a 0xfc4277800b199e 0x19ec3a18ad50a46)))) (q (q (q (w 0x1cfc26785f707aa 0x14d415a850b0ca6 0x1cfc1e78520899f 0x133c15a850b0ca6) (w 0x19402d8ab6856b 0x23c0b581c0899f 0x576089815c8a17 0x1322201c2070805)) (q (w 0x2bbc74645219a6e 0xa2416945358c8a 0x1ea42fc45559696 0x30bc0698d110c32) (w 0x326c013801d0052 0x5e40ba83930016 0x7a41e18f6102e2 0xf3c14b855503d6))) (q (q (w 0x1cfc0ee854b00f2 0x440c5a5454b8e8a 0x1d142a58c1503d6 0xf4c1e7829703ba) (w 0x2c4c55e454b80f2 0xee44fb81ef0412 0x8260ba89af076a 0x160e3028b9d0d7d)) (q (w 0x18622dccab90735 0x316c68c8b490c66 0x3e8a2decb8b07e2 0x171e60784391f6e) (w 0x9a412f8ef70015 0x13b40948d7c8bcb 0x137c1ea45e993a6 0x15ae2b58af28c6f))))) (q (q (q (q (w 0x18fe4d38f110431 0x40a321cd9707a9 0x1424579410389c6 0x18dc57945098b6e) (w 0x18de0f490968b6f 0x43ea328c6391b71 0xc3a329c5851702 0x23b447d88f30da6)) (q (w 0x104c65a430f91f2 0x4a47e2441380da 0x2c545768a3c8cf3 0x2d643e8467d89d6) (w 0x3722340c5f71602 0x110a346c3d50fa2 0x23ea221c52918b6 0x23bc4768c630b0a))) (q (q (w 0x71c6218de68d5b 0x19ec5a0841b0d5a 0x2dac39e82b516d6 0x8426884eb0e22) (w 0x1f444b185930a5e 0xfc46e28c550a62 0x1ab62fb800518b6 0x39a4757820703dd)) (q (w 0x161c23946af8e7a 0x39a2364d06912fe 0x26e2391c3cf0e7a 0x215c23989e50b0e) (w 0x23bc8968703101a 0x71c39581b31152 0x18d411f823d029a 0x36e430e872303de)))) (q (q (q (w 0xbf407586d10d5e 0x37f46a786cf1656 0x39ec298892f09de 0x117439d84430016) (w 0x2d042178461086e 0xad41e78dd90cfe 0x17dc58886810d1a 0x2f8456a41b38d5a)) (q (w 0x8f62fb800909de 0xbf6183906d050d 0xbf461781eb20b1 0xf3c6ec845f04ce) (w 0x17dc65784e10d1a 0xbf6356823d0016 0x1f4434684e10a51 0x117c84782fc88c3))) (q (q (w 0x11842fb867b0016 0x2ea17ec6ad047a 0x11b48998ddb0946 0x44a406680bb90fe) (w 0xf0c14390a1047e 0x2a6c15a8c2f03de 0x2bf211fc8bf0bee 0x23ac04a82a7136a)) (q (w 0x2b2c1969129075e 0xbdc75486cb03e2 0x19ec17e823f03d6 0x334402d8de3117e) (w 0x9841348b4108ca 0x2c032806904ce 0x90c1e986ad047a 0xad42fb84611bb2)))))))) (q (q (q (q (q (q (q (w 0x2eb45d781ee847b 0x3ac405d423f8bee 0x19441168231019a 0x17dc54d82b503de) (w 0x2cb43fd88dc8177 0x2e6456b8f2b1bea 0x1ba436585d714be 0x8fc65784d10176)) (q (w 0x195c45f867b08ca 0x98413489d91bc6 0x2a6c02d843704ce 0x37641218009152e) (w 0x8f415a85f708c2 0x13bc6e9405b8366 0x8f402d800b0886 0xb9202dc1b30d5a))) (q (q (w 0x16c6588cff144a 0x17dc35684611bb2 0x1c3c363852e80b7 0x276205dcc5b07e2) (w 0xfe438140cd8222 0x2caa0d9c6250c0a 0x38e211ec85b0dda 0x3ee4318423f8dce)) (q (w 0x41a43ae84970a16 0x4252130c87112fe 0xa1e2e8863107f2 0xb2c358873d0d1d) (w 0x267c7c842cb83d2 0xcb61f8859285fb 0x149404d8a3d0bc1 0xcb21d7c48f090e)))) (q (q (q (w 0x341a015c6ad0056 0x154c4c4432d87d6 0x8ec0a8444380da 0x3fc2a681db18f6) (w 0xee412f8c908477 0x3c446d290e688bf 0x17dc0338dc088c3 0x22fa033c2691a52)) (q (w 0x1e944d644a38ec2 0x164e45f892d0b0f 0x34a2e8c12115e5 0x24b22ebc4910576) (w 0x134460e45e18bde 0x34475080ce8c0b 0x3fba312c4b900fe 0x102c69146518bc6))) (q (q (w 0x10e63d823b0086 0x48429446818242 0x1a3e277913e8d1b 0x22fa104c20915ed) (w 0x9a4627428f851e 0x145e0f685168d5b 0x37c222fc1ed08bd 0x7544d246af9c32)) (q (w 0x1b46808b4c83ab 0x23bc043800e8ddb 0x2362007c87d11e6 0x10ec4fe47078e0e) (w 0x1c8e21d8d908e1f 0x1c3c02f843b1291 0x27942ed88ee8e4f 0x56446c838b0f92))))) (q (q (q (q (w 0x2b5c582857f0312 0x38e416d84911546 0x122c23183d50a2a 0x129c393843b00be) (w 0x11c410b800902ee 0x35fa387c70f09d6 0xfac0368f030a0e 0x1d2e3a28de68e4f)) (q (w 0x1d2c0e181111845 0x20405188710eba 0x1c9c353870f0012 0x14c42d888ee8e97) (w 0x261c6f488de8ec3 0x2e943a090728ec7 0x4443b1800504b2 0x21c44f287610a52))) (q (q (w 0x137c2ba887709be 0x1fac2458491151a 0x10ec3938af90d4e 0x1904343474b8e96) (w 0xe8c6c58d8d03d2 0x31dc03085b7073e 0x15e457c8d91005a 0x1d2c0be8bd10e82)) (q (w 0x31322dbc43b0e4e 0xae41eb90cb03e2 0x1c3c21d8d531486 0x1a1e02f80650b6e) (w 0x198c248829b0d35 0x1d7432e8e731e7e 0x4244438875b11e6 0x2364454886f10c6)))) (q (q (q (w 0x10ec34388bf11ea 0x1940ac8ad70b6e 0x1fc067468780be 0x32cc0e581c90972) (w 0x17c02c8687038e 0x19d4040870680b3 0x1a1e016901880ff 0x10ec00480050afa)) (q (w 0x1fc6c847278e1e 0x364202cc43b00b2 0x5dc21d807f8146 0xf841d7474b80b2) (w 0xebe21d8575079e 0xc2a2bac1770e4d 0x7941a781b1063a 0x17f465a84431cba))) (q (q (w 0x141c7258185005a 0x27ec1d7809b00ae 0x15d44c5806d0862 0x2402c81770e96) (w 0x1662db870f0876 0x21f400784a911dd 0x3cec007c8f5117e 0x246c8893f0136)) (q (w 0x1475685b7008e 0x5f421d85790862 0xc47741e580b2 0xebe5678b048617) (w 0x1640be807f03c9 0x321418540598876 0x10c42cf91570a5a 0x15e401683d5124e)))))) (q (q (q (q (q (w 0x5f45e889ff10aa 0x1fe02c843b000a 0x10ec2bc84310e4d 0x103429241e580fe) (w 0x15b450a83e1091a 0xc2c34385728617 0x10ec00480051316 0x17c03f80590e1e)) (q (w 0x31d4626405983ca 0x290c15c85fb03e2 0x354c6c883d700ca 0x10ec38780590146) (w 0x1fe3be88c680b3 0x1946aa41e591b2 0x28c21d898b000a 0x28c21d8d9100b2))) (q (q (w 0x240028f3a8617 0xeba2b6c93f0e46 0x10ec3c9857d005a 0x124462e807c875f) (w 0x26c004897d090e 0x17ec63a84df00c2 0x27f42bc857f0862 0x1c8c2b683af0876)) (q (w 0x1f602c830b117e 0x1c8c04d8047001d 0x17ec63a83af0ada 0x3e21d89fd0616) (w 0x1d045348ad710c1 0x21c43ae857f0e66 0x3c62e87390ebe 0x1f449383e10a7e)))) (q (q (q (w 0x15e421885fb18ea 0xc2c45f80590012 0x15b439180610102 0x15f426f843b13fa) (w 0x21c3dd400f8876 0x21dc10a88831b9e 0x4440f68a630d4e 0x382c57982db060e)) (q (w 0x264c2758bdb0b46 0x17ec6858465118e 0x2463a865d1ce6 0xc2c45f80590876) (w 0x17c0bb806502b2 0x221203ec00f02fa 0x437444386dd078e 0xf5c5d588710eba))) (q (q (w 0x1a9c24787eb10ee 0x5dc0ac80590876 0x17e4007817d00be 0x26e18588bf00fa) (w 0x5f403e85f91755 0x231a0f6c059001e 0x1f7c1e3421580b2 0x23140fc87550c42)) (q (w 0xebe73a88e511c2 0x4410a811911e6 0x261c3ae881d0382 0x11c40f688710a0a) (w 0xc2c45f8159008e 0x3c0be807d0136 0xba41a0421580b2 0x238c04881f9075e))))) (q (q (q (q (w 0x1ef47708fff11c2 0x14fe282881d0e72 0x22cc15e83a71159 0x6ec1d78f5b11c6) (w 0x207429f81190236 0x1ce42828a0f0ebe 0x85446388f503da 0x11c238807d0136)) (q (w 0x56418588bf00b2 0x262c007817d02ee 0x3e21d800f00be 0x1660078f9d0015) (w 0x16c203ec08f0ea9 0x13ac2bb409b9d3a 0x7b66fe8baa8377 0x43e210ac0351885))) (q (q (w 0x3dc0d6430ba1ea 0x192c13c8df8875f 0xd3a13cc4211d7a 0x10ee1808c6d064e) (w 0xaca29fc09d113d 0x8345ff42b39e12 0x15b63d48007004a 0x1bf489785b903dd)) (q (w 0x17ea2bac20d16a2 0x26ac39f8f711056 0x15b413280250aea 0x15d611a81ee8adb) (w 0x385471382b706a6 0x269c1a9820d000a 0x15b6095820d0ada 0x26da2d1c12b1a59)))) (q (q (q (w 0x2a1c15c45b78bda 0x16e61338ccf0bda 0x2c18185b71a69 0x109467e45b78b72) (w 0xb140848ab6884b 0xeb486687248b73 0x1a9e56988f28d0f 0x413416283bf0185)) (q (w 0x1dc1e081b48dbb 0x8fe274823e8e1f 0x43dc274c06f0015 0x413483181c7019e) (w 0x130c2e78de71066 0x3e12391c5cf1bce 0x4441a047278936 0x1d2e33284148e67))) (q (q (w 0x3a3a171c2e3168d 0x39ec8bb47618a9a 0x1c44688476380da 0x1d968a788be8e23) (w 0x2e923b5cfeb1b45 0x1fb4249847b089e 0x44c3a9476d90e2 0x24c1ed847e8227)) (q (w 0x209c239847c8f27 0x23b40b688d88f4b 0x541fc8ee28f6f 0x59c2af847908f6) (w 0x14cc50d44798a16 0x1d742858fb904c2 0xfc430d447b90e2 0xe943be47bb8426))))))) (q (q (q (q (q (q (w 0x49401a915a8f93 0x1c8e16687228f9f 0x22fa3e8c6d10b85 0x326c01547df9e02) (w 0x23a41af872c8fd7 0x373c0cf435f91ce 0x1d363a687dc833f 0x1f767708c531ffd)) (q (w 0x2dfa3f7cfb91ffd 0x36dc29447fb824a 0x137c28d480d9f62 0x1fba413c57f14be) (w 0x7cc0fb87511f4e 0xa8c1528249048a 0x1b20fbc739141e 0xea042c9d9010a))) (q (q (w 0x237a01dc551024a 0x2c02124c9190b0e 0x329c4b442a392d2 0x39fa2c3cb0109d6) (w 0x120c23747ef89de 0x268c4794483890a 0x23b4477887d0156 0x11dc2b440ab8102)) (q (w 0x34423380c89057 0x35742a5834281a3 0x142a68a3d0cfa 0x6ec57881b71862) (w 0x20c627581891cae 0x43446f3821512d1 0x30c40e389931062 0x15448684215836e)))) (q (q (q (w 0x30c410a8ed118ee 0x365c63b42158312 0x348a418d0d11966 0x2c140e483e9024a) (w 0x2932418c8310b42 0x440c45f810d0a96 0x1c06580d3013a 0x28f403c85430e8a)) (q (w 0x17ac2a681c91aba 0x35ea419c1c71062 0xd7a40dc0791036 0x14bc6b588c707ca) (w 0x5640bc8b3d003e 0x7bc15c82431036 0x745a5851705a6 0x1e44198037138a))) (q (q (w 0x152451e81c91aba 0x14c42a688930a86 0x1cfc3a287430bd6 0xd7e4188215038e) (w 0x15c47ad85fb190d 0x1c60b8bff0c32 0x22fc01480270102 0x85439c8a0f024a)) (q (w 0x32c15d809d02f2 0x32cc4b4807901a6 0x379c8688035038e 0x1a84688483386be) (w 0x305c2b8846f1066 0x32c06985531062 0x71c659896900f2 0xd7c6f390d1006a))))) (q (q (q (q (w 0x446c1de89cc8ae3 0x23d2350c3a51966 0x332c124841b199a 0x3a544388b090fda) (w 0xa240f782d10d42 0x15c44a181b10212 0x27c15d88bf11d6 0x32c0698081013a)) (q (w 0x15444b488f900f2 0x20c410a81c70aa6 0x43446f380351966 0xa240f7421586be) (w 0x34c0d882350ae3 0x7bc1f48a768d43 0x20c603c807707aa 0x20c4419d0450195))) (q (q (w 0x1f3c0a781550216 0x379c0928035042a 0x71c1af90d11966 0xd7e0e38bbc842b) (w 0x379c2f58d971a7d 0x20ca1afc1c706be 0x35742f58d3f0072 0xd7e0e3835f21a2)) (q (w 0x10644ca84d70d65 0x34fc63e83e90072 0x43446ae85eb0b5a 0xe610a8007038e) (w 0x17ac69f81a50075 0x53c08588308077 0x379c01a87cf02aa 0xd7c01c81250076)))) (q (q (q (w 0xd44064039838e 0xe40e481cb024a 0x23c201cc007038e 0x22fc15d8081141a) (w 0x6d201dcde7013a 0x42450287fb1d32 0x49419e82d103de 0x71c01a80d30aa6)) (q (w 0x379c659896900f2 0x1a820d2c0390a9a 0x231c4d58353030e 0x144ce86190076) (w 0xa40138553024a 0x69488182151936 0x1c04f8c1703a2 0xd4065809d01a6))) (q (q (w 0x32cc4b48079038e 0xee01c854d1bce 0x440c2a5810d1af5 0x32c069809d117e) (w 0x1e47688543000e 0xe451e87451aba 0xec0e481c721a2 0x1124854846e813b)) (q (w 0x7bc40d902d134e 0x745a5851705a6 0x35e404e8037138a 0x28f476880790e8a) (w 0x357439f85430a92 0xe401d90d10392 0xde00281c7042a 0x8c6ae8d231bcd)))))) (q (q (q (q (q (w 0x2b147224039803e 0x7c01c803521a2 0x2c6a00fc0370046 0x1fb43ff847d0372) (w 0x17ec1eb8bd710e2 0xdc2488c5b0a5a 0x20b201ccb8b09a2 0x347447688f315de)) (q (w 0x1b4c47c403b8bfa 0xec87285ed14aa 0x1384286901f0072 0x23ec5c584d109be) (w 0x34fc2a1873f11d6 0x391425e84b9098a 0x7246ae87430982 0x414a01cc037038e))) (q (q (w 0xee15b82b9046a 0xec45f8ddb1b5d 0x348c82283d7005e 0x23ac8ad81550922) (w 0x53c0858e45030a 0x7c0e3854d024a 0x15344068039006e 0x1c0e38039024a)) (q (w 0xd541bb4039803e 0x1cdc39d86f50d8a 0x2745df88fa813b 0x414c144868311e6) (w 0xec15d82351eba 0x310c017846501a2 0x411429683d503a2 0x130c4cf8d971716)))) (q (q (q (w 0x1f3c0aa814f0216 0xdc2488007038e 0x4946f38cb3003e 0x2cc204ec03921a2) (w 0x7bc0c3836d03ca 0x5641d28323077a 0x52c38781ad036a 0x32cc0038005038e)) (q (w 0x25a4233899f128a 0x379c2a384c30e8e 0x434404e8553006e 0x3fcc476409f8072) (w 0x23cc086c8710fda 0x34413580810cba 0x379c00281c71c86 0x8b4018414b91d6))) (q (q (w 0x32ac0f7814b017e 0x12440cd83bd0782 0x130c3a38465133e 0x71c0a681091bce) (w 0x23c205fd0d11966 0x1bd43608d071322 0x42405f87370da2 0x71c28e809f029a)) (q (w 0x14c40928cb3003e 0x265c47c840d128a 0x130c3a3896908ca 0x154c01b8de70a8e) (w 0x27e01c90d1013a 0x23d44a6861f1071 0x14c424887370da2 0x154c3a3846511f2))))) (q (q (q (q (w 0x305c06882bb128a 0x23c40e38969003e 0x49404f852f07e2 0x434404e85470986) (w 0x2fe01b80391bce 0xb2445f8df51419 0x534463810903de 0x32cc86881c719b2)) (q (w 0x52e47882bb1bce 0xf040a583230ae9 0x14bc06883f1017e 0x71c3a3809f182e) (w 0x154c0928cb3003e 0x379c2a3899f0986 0xe4868809d12d2 0x3f54684401f806e))) (q (q (w 0x7c4f540378c3a 0x18cc61c40399966 0xaec6448a0d11e2 0x32c06988bf0102) (w 0x1bc0e384c30e46 0xfc659801f0016 0x2761988de721a2 0x11f434e83d7154d)) (q (w 0x32c06980810576 0xa945f988f0813f 0x2fe39c8a0f141a 0x2de429682990e65) (w 0x3446fa80be81a3 0x16e205fc7390f7a 0x90c5368389074a 0x101405f88bf1156)))) (q (q (q (w 0x23d424d809f081e 0x20dc3f6875f013a 0x23bc7ea88710e72 0x1bc46c81c705ce) (w 0xfc659801f0016 0x2764758de721a2 0x19740018249117d 0xcf404080990576)) (q (w 0x32c0698281051a 0x271c0f783e706e2 0x281464f852d02aa 0x71c04e88c7024e) (w 0x1bc2d489690b4a 0x379c8688c77007e 0x5dc01c800f1bc6 0x276659801f0016))) (q (q (w 0x3fc63b89691c9d 0xe42d4809d0242 0xe66f38cb321a2 0x13b40b988f711f5) (w 0x372c47d409d9966 0xe404e800b02ee 0x27a201cccb3003e 0x22fc125809f812a)) (q (w 0x32424882bb058a 0x23cc1ea803f0196 0x10d4084810b11d6 0xb54007843f00c6) (w 0x23ec00585ab00de 0x434400f81c7013a 0x106c46c8de71966 0x42474a409d8072))))))))) (q (q (q (q (q (q (q (q (w 0x2fe037891f0362 0x32c06484051da6 0x40d44b483d5007e 0x71c0378063086a) (w 0x1c646f38cb321a2 0x31dc01f913881a3 0xc7481c414b8b52 0x13b489f814b035e)) (q (w 0x71c068800b01fe 0x379c65990d1003e 0xe404e89ed0e32 0x2a01cc01f1966) (w 0xe9477f409d803e 0x15e402e81b101a3 0x5dc0dd87430e7e 0x168472581c70e8a))) (q (q (w 0x17624e8039013a 0x13b40e4854d0d19 0x2742d08c8e813b 0xe601c805d09da) (w 0x283c23e85d70549 0x17643887390fda 0x11204ec53100d9 0x11606580cf046e)) (q (w 0x3bfa0a5cac307a9 0x6b41d287f321ca 0x13842868183203e 0x2401c81c71c7a) (w 0x197c77f41778392 0x60c80f83a50fe6 0x7240e384e10a1a 0x19400480391ce2)))) (q (q (q (w 0x43cc5198f2c830f 0x44452183d7117e 0x61c2948b9b0a4a 0x61e475815900ca) (w 0xca41e18e9500e1 0x71c0c381b1035a 0x23ca038c1c900de 0x23644768eff0002)) (q (w 0x2e6c53081110bfe 0xca428683c30a52 0x6c40d688bf074a 0x2048648b730132) (w 0x1bc0bb833100e2 0x72439f85ad0e86 0x13142488039038e 0x28f472280090982))) (q (q (w 0x18a44814001897a 0x236c6298b5e80e3 0x1c40ac909113ea 0xf5c1f98a43117e) (w 0xe9400f81270a5a 0x16b40e3810b0306 0xf474c41778072 0x236a0c3c151029e)) (q (w 0x1c484889f5212a 0x1f74270852507ae 0x1c64638159003e 0xf0c06283230ec1) (w 0x247c39f8a111d4e 0x66e72285ad0216 0x4440cd8071117d 0x19432e8177030e))))) (q (q (q (q (w 0x247c80f83a500be 0x1d0c085841f0306 0x124401c81c70b5a 0x391400484c1098a) (w 0x439f84bd147a 0x295c0054001893a 0x12f400f8e45147a 0x3bc377903880e3)) (q (w 0x2f740058e39020a 0x28f439f84e10a52 0x7c0e380411c8a 0x424e84bd0072) (w 0xe948af852882ef 0x34fc3be84e3020a 0x1edc0058e45147a 0x12f401c81c711b2))) (q (q (w 0x7c03888c70982 0x6000849d02ee 0x48463d823b1d01 0x1c62a6801f038e) (w 0x44462f83d71a45 0x2244388fff0fda 0x23d401c87b710fa 0x44758d5d0e8a)) (q (w 0x31ec07b8a1e8003 0x5de1e09064820b 0x14920c3d09511e5 0xac445f419b89c2) (w 0x3147a88e8e834b 0x276c47941af858a 0xac421082190373 0x11940ac80650ad2)))) (q (q (q (w 0xfc09f84c7035a 0x2640d780c9007a 0x1bc47590d1038e 0x6b20d7cde71966) (w 0x3041ea84631cee 0x4840e38c7b1c9e 0x18a40e741d181fe 0x61a116c1e5042b)) (q (w 0xf5c1f9822d1bfe 0x23ac4768491003e 0x6b42a880390f6e 0x119c4a281b5074a) (w 0x434407f81c712d2 0x3dc29780011966 0x25a44a28467035a 0x71c09080ff03a2))) (q (q (w 0x46f38cb321a2 0x1cdc08486f483a3 0x79447d83a50306 0x34045c88bc30b0a) (w 0x23bc4768cb3038e 0x154429880390f6e 0x23c2116d0d10aa6 0x37d44338e650372)) (q (w 0x3ac415d82c5117e 0x4240a490c900ca 0x43440e381832252 0x1bc47588ed11b2) (w 0x2c6a0dccde71966 0x29fa11dcb6b12de 0xcd43ae82731cf2 0x1f0c43190eb044e)))))) (q (q (q (q (q (w 0x187c53c88c710e2 0x9ae47c88f10006 0x20447d86dd1d61 0x42447ff8585117e) (w 0x4440a381411722 0x8ec47984d10a5e 0x6e41d2826b16d6 0x23b446c8491045a)) (q (w 0x23d401c87b711de 0x1bc02388eb0986 0x32cc00f81d10016 0x25142a885311bce) (w 0x25a4232855311f2 0x61a0dcc00121a2 0x99c80041879682 0x425431488f3117e))) (q (q (w 0x12444b481b907ae 0x23ac01c88ed21a2 0x7c00081d10016 0x31e411083408373) (w 0x1ce484a83150f7a 0x1f741f290ed04ea 0x49c46381e505ce 0x1edc27985290222)) (q (w 0x116c23281870072 0xf5c20283f307aa 0x23b446c90d10922 0x2c023803911d6) (w 0x6e400f800103a2 0x17dc1338ba8830f 0x37d458d8569117e 0x23b44388fff0ffe)))) (q (q (q (w 0x74400580390f6e 0x13442968111003e 0x8b60c381b90a4a 0x198447c85ed0e01) (w 0x99c20d8477035e 0x37d458d8569117e 0x14147ff87ff103a 0x444268822d10e2)) (q (w 0x23b4020852d0a4a 0x379c26180390f6e 0x7c0e8800b11d6 0x43440dc8187186e) (w 0x6e40c38ad90002 0x39e421141878072 0x23e408884d90a72 0x142482585670bb2))) (q (q (w 0x23b42bf873d0e82 0x7920d7c9e50eba 0x412c2688529024e 0x3ac20dcc8d921a2) (w 0x23ec0bb803d05a2 0xe9486481b90b0a 0x43440e38183035a 0xe43db88ef11da)) (q (w 0x32cc00f800b00de 0x6bc43841b99bce 0x1edc47788d90372 0x23ac52c896f0072) (w 0x42c2a384f507a6 0x1f420d7ccb321a2 0x60c47d8bd3074a 0x10405684e114b2))))) (q (q (q (q (w 0x151c08584c7035e 0x23bc0c383d107a6 0x48688cb311da 0x62488039038e) (w 0x14e45118c6b0851 0x8841b341878c3e 0xc1c4298341061a 0x23e43738e3905b6)) (q (w 0x2d3c2ec8687030e 0x27c450b88370f7a 0x3f5439c87ff13ca 0x11c463887110d6) (w 0x44463381270b0a 0x13847028a5911f6 0x32cc2388491015a 0x13d409788ed11b2))) (q (q (w 0x1edc47788f1133e 0x25a403688f50072 0x379c25d90d1095e 0x7f470741878002) (w 0x7144638c4d12c2 0x44409383d70cc2 0x136426785290a4a 0x155c20d83a509a2)) (q (w 0x16145a780470d6a 0x1cec52c88fb0016 0x2c447688d9003e 0x32cc868810b1bce) (w 0x17ec01c87b711de 0x23c443887ff0eba 0xc3c5db8b4e835f 0x6e647788ed11f6)))) (q (q (q (w 0x60c0da80c12271 0x198c12181b91836 0x79434b83e5074a 0x23e4001861f118e) (w 0x21c441b87ff035e 0x1edc47a81871faa 0xe400f81c711de 0x12ec46c84710922)) (q (w 0x32cc4cf810b096a 0x12bc4b4806d11e2 0x30600090d11bce 0x29141218a2315fd) (w 0x1edc47888fb10c6 0x407c1a683a511b2 0x1cfc69f810b0306 0x1c4036800b030a))) (q (q (w 0x35740e588f50a9a 0x12e425b84ab0962 0x71c24880010182 0x1492000c039003e) (w 0x2b3c1f08071805a 0x61e2f58d3f0183 0x35746f381cb0a9a 0x34fc24e41af838e)) (q (w 0x40e385eb0182 0x74652d88be8373 0x106c0908f3b0915 0x1ffc26882230a52) (w 0x1edc116c8710aae 0x2364000801f0afe 0x8ee0dc803911da 0x1b82116c01f0459))))))) (q (q (q (q (q (q (w 0x1d5c1d2884d0efa 0xd74331827d0e6e 0x29e434b86d106b6 0x23d4686861f129a) (w 0x16042e988fb0e7a 0x20dc42885d50b0a 0xb5c4638fd5045a 0x400f88ef0f6e)) (q (w 0x23e401c88ed11b2 0x6e611d81b911e2 0x2a42116c0a1117d 0x13bc294423b9ece) (w 0x231c1ab81f91b7a 0x48407f823b02a2 0x8ee45f801f038e 0x23e400f825911dd))) (q (q (w 0x3762133c1b90a9a 0x378430582430bda 0x2574678808107ae 0x9ae0fc8505103a) (w 0x23cc8ba90431509 0x99c46381f904d6 0x71c45f8739141e 0xf5403c88f111b2)) (q (w 0x40d785510a8e 0x99e0dc854d1966 0x38bc0f783bf0e8d 0x101c01e82cd22a6) (w 0x99c05080cb019e 0x1e401c81c700e6 0x6bc2a8854707aa 0x6e42a68cb30002)))) (q (q (q (w 0x7ac0f483c28373 0x1cc71780a10aaa 0xf3c2d780790cb6 0x99c51e818684cf) (w 0x43440e4873f0e8a 0xe40e381af0372 0x291447841878002 0x1c720dcc6d30e06)) (q (w 0x20042bf88ed20be 0x14c409b85eb20ae 0x3f543ff88510372 0x1d140e386d310e2) (w 0x6b440d8fa0826f 0x1e427780452192 0x150c2a48a3d1452 0x17e409b80410bd6))) (q (q (w 0x23ec4758039003e 0x71c000873f1126 0x61c8688d5d0392 0x20840d6413791f2) (w 0xa0600590c904d7 0x25b46b38acb17d9 0x28f403c80450502 0x1042f585430a92)) (q (w 0x1cfc0c38039003e 0x35740e481c70002 0x198c2ca4281a1a2 0x17ac1b1857f0533) (w 0x3f5442881b90a62 0x23e409b82810bf6 0x71c868873f11f6 0x4de0c380010072))))) (q (q (q (q (w 0x30047b690bf1ed5 0x32a0dcc5eb06c6 0x22d445f428189d2 0x13a406982bb1eb6) (w 0x283c0dc82810102 0x405c23f41b98e72 0x2245fe428198be 0xa0680d82810eea)) (q (w 0x333c20d80c7117d 0x23d400582811802 0x49c0dc88ed11d6 0x1ffc50b91391aea) (w 0x21ac1eb840b0fda 0xf3c71d8ad910e2 0x1cfc2bf8ca50a1e 0x71c2a685eb0e8a))) (q (q (w 0x61c0008039003e 0x23ba0dcc5fb026e 0xfcc56c428193a2 0x7c5eb83cf07a6) (w 0x23ec14086630bf6 0xe447688f9030e 0x170c47742b18372 0x17bc3c386bb0702)) (q (w 0x21ac4218ab111e6 0x3aba15bc8f90da6 0x1d1c35882cd059e 0xac429887030c3a) (w 0x1b4c6f385fb0002 0x23e414082b70cc6 0x23c47ea885111f6 0xe4476818711d6)))) (q (q (q (w 0x2612158c1b911b2 0x7d435d86d70daa 0xf6461b88c705ce 0x199c3348ba307ae) (w 0xade282881d0bde 0x319c1f981050a4d 0x2f5c21b83cf0016 0x32cc00f81c70cae)) (q (w 0xadc32541059bce 0x23ba15bc5ef0842 0x23cc082866316ce 0x23b42fd861f056e) (w 0x2ac47ea883711f2 0x23ac478886b1086 0x4dc0dc88d90562 0x41647a8039030e))) (q (q (w 0xefc87182c5019d 0x198c45f903108de 0x10843c3864b0496 0x23640e388f30bde) (w 0x379c03c88eb11da 0xebc56442b79966 0x39340058c6701fe 0x306c03c82b70cfe)) (q (w 0x1cf4082855112d2 0x23c44358ab10562 0x17ec0dc8cb31bce 0x401c801f038e) (w 0x25b2082c137030e 0x19ec3a341b98242 0xac621b846f0cfe 0x25a4158906f11e5)))))) (q (q (q (q (q (w 0x379c03788710ffe 0x7bc81180be8563 0x32c8ad82352192 0xfcc205815501a6) (w 0x2b2426882b10a5a 0x23640208001038e 0x1bc475803911da 0x61c09b81b90016)) (q (w 0x379c0828189003e 0x20450688be8563 0x34c06582bb058a 0xade0378109027e) (w 0x246c4a984750d2d 0x16147ff86630cf6 0x108447983d508de 0x134427085690aae))) (q (q (w 0x20dc43887ff11da 0x2e6a167c8fb1faa 0xfc0bb82cf028e 0x56486480cb007a) (w 0xadc0d681b5069a 0xac40888127118e 0x23ac478800b00de 0x400f81c71bce)) (q (w 0x6e401c80410312 0x30840c38137020a 0x61c09b81050082 0x4160008039038e) (w 0x14a41ea80f7205d 0x4de09080ff14b2 0x247c74a90c9019d 0x231a0c3c06f0306)))) (q (q (q (w 0xac60e38127056e 0x34c06590c9017d 0xac429642b780de 0x3cec86483f3035a) (w 0xfc037855311e2 0x1cec00f800b056e 0x379c86880391966 0x71c00081050e86)) (q (w 0xae488181868563 0x30dc2968219027e 0x2fc571806507e6 0xf401f82b1019e) (w 0x43442a98039056e 0x2c037873b0e82 0x1d0c6f38cb3003e 0x8660e38001020a))) (q (q (w 0xf428a81451939 0x1cc80983d50a12 0x2c10c90710116 0x379c6598039003e) (w 0x43a190d10aa6 0x41439d8741038e 0x1ce43de823a80e7 0xfcc09b845d12be)) (q (w 0x29642968e4f07aa 0x154c039812101fe 0x32cc6f388d911e2 0x71c082874321a2) (w 0x2c9457f4073803e 0x6ac19181ef0506 0x54401e84d101ee 0x4840e38c7b0a52))))) (q (q (q (q (w 0x23ac01c88ed01fe 0x14c401b86b08117 0x23ec3698747059a 0x7dc849403791f2) (w 0xea44288df50e06 0x21847ea82bb04fe 0x2bc067872d0b2a 0x23e43698037117e)) (q (w 0x10404585310aa6 0x1e4234845d0862 0x306c1ea88d911f6 0xe400f81c71a7e) (w 0x2964004812f0002 0x393a045c57f00e6 0x13e43e941058aa2 0x2ac42b385690c96))) (q (q (w 0x198c438886b0ffe 0x23cc224842108de 0x35400485ff1bfe 0x35647588ed02b2) (w 0x2bc47d86851ec1 0x1df44638a130502 0x7c0e386630522 0x16fc7a941f7874a)) (q (w 0x21c45b087ed0ffe 0x8ee36987028433 0x86445f8a1300fd 0x3540fb846f0836) (w 0x23e429788eb07ae 0x34141d288d911da 0x154c0ac80f701ea 0x4dc0d681b50a9a)))) (q (q (q (w 0x4141ea808b00f2 0x240008039038e 0x3fc0398a590242 0x379c2a6804280ff) (w 0x48400f81c700fe 0x66424e4043893a 0xe40e385eb0082 0x1fe039806d0002)) (q (w 0x2ffa045cf05117d 0x30dc1b883210812 0x100434b40d5824e 0x107475b83cd0cc6) (w 0x1ffc41b84d30ace 0x3f542ab8b910486 0x35446383e510e2 0x1d1c47a8df30df6))) (q (q (w 0x23ac47688d9025e 0x1045b18c1b0afe 0x23bc01c87b71966 0x1cc036804300fe) (w 0x134479981c481ab 0x21c42ab80930eba 0x3d647788f917f6 0x1edc07a874101a9)) (q (w 0xe4476857f0082 0x1cc036807f11d6 0xc8c0bb818681ab 0x13cc08581510306) (w 0x71c0938c9f0a52 0x379c65980010072 0x7c021807f0016 0x5643e440f581aa)))))))) (q (q (q (q (w 0x6c2082c1ad0306 0x18c864846f0e5e 0x14a409f80cb056e 0x71c08584f307aa) (w 0x10c005806f0002 0x1fc6f38cb3003e 0x1cc01c8b6301aa 0x71c07a88c7020a)) (q (w 0x2c03788d90072 0x379c659801f0086 0x66a07ac0d500fe 0xb3445f41059672) (w 0x42a40ccc7c7030f 0x4141ea846f0cc6 0x1084195832302a2 0xa24479817703de))) (q (q (w 0x33c694803d007e 0x432403283a50196 0x6b416a818302b2 0x23b446c8001038e) (w 0x1cc03688eb0072 0x7c021800b00de 0x35403f8de71966 0x126c732406581ea)) (q (w 0xb4447985930492 0x1840bb88bf1a52 0xaec162808100c6 0x4fc06980cb056e) (w 0x23b446c8001038e 0x1cc03688eb0072 0x7c021800b00de 0x42407a80d51bce)))) (w 0x3d603f8cb300ca 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14027276321),(1,9150666050926625734753),(7,14698537099),(15,1105953),(21,129208119517298),(22,14161666199),(25,1080987069898670224),(27,5111781309714594971454680570404979),(28,14698364961),(29,833264898855452814),(32,121510666289266),(33,102264850243617),(34,515043508537341656271311437958),(36,563003283695091741),(44,1058466873409659014),(45,129208119640178),(46,3245544581513081584834207688212494),(50,972879784362278945),(51,76171182131349937166835826),(54,15503917263),(56,118761148956823),(57,15436562465),(58,507612241893141447603477659787),(62,1842015679511912454),(63,123709555163169),(66,127007485796494),(69,1085460978416574510),(77,871585957584250580057897762848),(78,15503843417),(79,2951834876849242365994),(83,1058472370161967218),(85,827011654131961455974246400079),(86,1139527814250438770),(90,136904701501644),(91,1085494517682266247),(93,8855477585310865481842),(95,41875144457904848849307853798786605195),(96,123709555335369),(97,66498631664601462463430801),(99,1504245711217672239),(102,127007485706263),(104,9298276037814302253171),(106,995414277388181537),(107,37782510941179011878092822),(108,9150643529629887037555),(112,6287829244992428595538186706436102),(113,28110587807869520008265734),(116,129207314276466),(122,7969844722436949598241),(125,41875063330742616552647318617246056595),(126,10183021592041931055122),(128,9298240006267967348906),(129,7859114700806605160595),(134,981843548008210446),(137,1823971594523983878),(152,121502545084448),(153,1085496718316495055),(155,544758906659244802677180358801),(156,8892389108751340716185),(157,34760565381073707878440974),(158,8302021237500062253198),(161,1058472365866967155),(165,116562327077014),(169,7416487435122425118868),(171,9298240006266356342923),(173,224852074258438),(174,224851805790218),(177,940939013525403961419945697309),(187,139100905865373),(191,581898015011997952937150177394),(193,544759510679549847462585991314),(194,123709286916303),(195,132503030603822),(196,10469916705),(197,114852565094406978030247963),(198,1085496718316494962),(202,70730425570698807533109262),(204,4888498989081505536464676782039066),(205,118761551609970),(207,569520124632220564321810636822),(210,792727004046802990),(211,127005874872366),(215,114363102003233),(217,113652235457531251960594505),(219,120406120915058),(220,1035941174261735538),(221,120960977158258),(223,157232310468630),(224,157232310468622),(225,157232310435854),(228,10470228001),(229,10470162465),(230,8154442781860782784658),(231,15503646766),(232,1085481321059459118),(233,1121499123834781831),(234,1062186709440144928164131512334),(235,7505387883296789250697935456788507),(240,64080706283422559432220811),(242,837769593967050778),(243,222104838832168),(246,1017933924523991154),(250,13208413748962376736809),(255,767611684168065468537604784168),(256,911198831170329092483483123760),(260,842273747042017394),(266,1040432124605882438),(267,102816619053134),(268,4543769810020137066738761047744538),(269,136904701649103),(273,1558296054712582203),(277,1612345298024603689),(278,113809185431598),(279,842273745968218226),(285,13872514559911175979096),(286,9150643533480057020530),(287,1121513417150193778),(300,1035928528602734689),(304,29319808829436374234169367),(307,2810220603476062078548406149434901259302928529),(309,4462655047742850250367179529748619),(311,7708211984171665776226566818062434),(316,60149737269758787654810196241998233606),(317,32039633624114613744893967),(320,8264704361503472320603),(323,117269752542751101043810383),(327,977397681264582702),(329,113812742193227),(330,1053968764427460658),(332,1067421839284658268),(334,113811198754951),(336,26391433527334),(337,986400478849056882),(345,76171182131347187582714022),(346,1058472921126355058),(352,9187559541825710022831),(357,72846414752957380297089193),(362,8265132248550264102945),(363,1117019163707097185),(366,4612194984013112729647),(369,307043890308155370335036063782),(370,124259512238194),(374,17531416866987303042629638),(376,8855495628299160641650),(378,129208119910446),(379,100617462112370),(381,102816485367922),(382,1058462474557333643),(384,102816619585650),(385,100617327632498),(386,102816350888050),(388,819754100241612915),(389,623994323983093688972834996238),(393,921139219441970303187357958226),(397,96768433111086),(402,94909679841768682671276091),(403,6936818045460558168178),(406,9150666051479267909839),(409,4612167956919938048017),(417,8633913987295756763182),(418,1058469622054510790),(422,8117481711128026448011),(432,4464512927989814886425),(434,2103172047373022330904),(441,75264635128894884081279129),(442,136901614207129),(444,136351858475160),(445,120410080493651),(446,8080525187430506422427),(454,927820694585835552),(460,72544220187044316632703090),(464,72846451511323793389117610),(467,11585073224685896048666),(473,43433863675930),(482,13651153631026661310514),(483,517972787932479526),(486,4427619444241717592088),(495,1837524727892598790),(497,1121523315976560841),(498,517946396431958042),(507,886401642377635721902182293551),(511,14905446625006609326090),(513,1085494515534733454),(520,1062978719843835950),(521,127008761307337),(522,486447589735653418),(523,136355549880457),(530,13355924648407215857675),(531,1558304301049856011),(533,67797402372312750923445173886997069834),(536,127008425763018),(541,846779546632380530),(544,1053962173599563979),(545,8855477611153214087283),(546,130305953980587),(550,79724190720046),(552,4612231017211802509372),(554,1630361895557537869),(555,8597218666330316988586),(559,8670811987840976789619),(560,581897712522198554209873453171),(565,824256600089084042),(566,131951059410991),(569,8855419053355559501905),(572,55501069833355360575853292907055546395),(573,2454411749915450809180565459435543),(574,1504246261309030414),(577,71334740857013389673750668),(580,71032730817071915745009831),(586,1837530776011939919),(588,563003285104230429),(593,6936818031165765992494),(595,8117553796211801292946),(598,9596829722),(607,72845344589573134576918664),(609,132505379938449),(612,6936818041063652671602),(613,12987016787981905813536),(614,13577348635934797389872),(618,623984046342550348275899064398),(624,14295916658),(626,120410819158130),(629,14698569842),(631,14161174642),(632,120410684416114),(633,981901281160478835),(640,307045703955184262902547415072),(641,2072688),(642,420),(645,1288079526508888075),(648,1135043461982658749),(649,74961665934843113161072789),(652,932338592495321134),(656,56523739202121217682391154),(666,1035891143395065898),(667,1843324),(669,896306371617738378730550288463),(671,1085463728604979335),(672,15237983426389368635409),(679,9298240006267967332491),(683,50583642456090),(688,111829881506892948152139803),(689,1558296054712647754),(690,1558296054712647706),(691,1558296054712582170),(692,1558295504352788506),(693,995415927863992470),(694,1058469619772547207),(695,1085494515534741673),(696,103915929870504),(701,990912328102002771),(705,7505377983706775189520537713655858),(707,1067473518478934130),(711,1837521980522823709),(714,563016481593196636),(716,37480131907821365445066780),(721,113811735560327),(728,1585320401054597152),(729,846779546564911218),(730,1585320401323098144),(731,3992176436373672537034265272696121979025809478),(733,1843312),(734,596756922371557330865792041095),(738,517967289568845853),(739,76171182131347190535807111),(740,981897980947857440),(741,9334894774494520754291),(742,43433863675926),(744,995410980061257875),(749,1585320401323032608),(750,2147663886),(751,8670902068627805093934),(752,8855491060922825105507),(754,71031291813405979613388946),(756,8080601746425014075539),(763,129208120270962),(765,15436898419),(766,15705333875),(769,59848248285538505636569102),(770,1666456670857748530),(786,68009715026031669142495374),(788,43985767284783),(789,102816619479187),(791,891425031574052344718489616454),(792,1747449987975569480),(795,8671005642625155195053),(798,123151476981792),(799,71032878246906568029356166),(801,116561924006023),(803,1085481319381712967),(808,557139817803616813334603636872),(809,37783211994024354503131168),(825,7707625169460437423097580949741640),(826,12282200097),(827,4612167936026800963631),(828,1040451924338860179),(830,1058469622255935602),(832,557138305576345566531099426950),(833,1058458625931321514),(836,72544293987523164351414387),(838,118761349914771),(839,6567734528705788272754),(844,7464550728467797728579036809797680),(851,128655343083563),(854,9335110974215608688754),(855,8670987630975357657242),(859,104576326593708772664172570),(862,63779392602162),(864,134705409843314),(865,134705409581170),(867,124808731189362),(868,72543592885088743304986653),(869,134155586650226),(870,1058459717925560335),(871,124258908258418),(879,36272091640008665385730100),(881,1103511116020621519),(882,9335174021861613166706),(883,136905641074802),(884,136905640812658),(885,139104664330354),(886,8523377660582100615283),(889,1135043461982355571),(891,563012083009683516),(894,1085468127255675049),(895,563016481593114706),(896,13208949747138566045766),(899,102265050628110),(902,986402131606364295),(904,131957033476273),(905,1121524412870746278),(906,927841588460568591),(909,4612212999513684181024),(915,66196436765371994835517454),(916,9335110950026084720754),(918,563016481593032760),(920,1288061931168702486),(924,432),(932,213856219643910),(933,4612194984015260409898),(934,179771359182854),(935,218254266155014),(936,213308745809960),(937,222652312666118),(938,224851335921670),(940,3449143),(941,3481969),(942,3514655),(943,3547451),(945,74962071826276326244475032),(946,72846340961464289342849070),(947,1058470171944280203),(949,1040432131384664214),(950,436892599731879950),(952,6789108968389117878408),(953,3350807),(955,27202970889757340920266758),(956,3350811),(958,517946946456313882),(959,3383583),(961,10200997911),(964,3547423),(965,72845861093901949281116299),(966,218256548134952),(967,3187043),(968,3187015),(969,1504258905692782599),(970,8633913992243559088167),(971,3350823),(972,3186987),(975,3350827),(976,3023151),(977,267427390608980068933149515790),(978,6774919089568719059797132448415758),(979,1121499123901980838),(980,129202213937266),(982,102816686727315),(983,11142914397690499817514),(985,3088695),(987,14631256091),(989,127008761110663),(990,3547447),(991,9298276032309361516649),(992,72543814313632103021019278),(994,544759813427198308464242081834),(997,14020088512500852293692),(998,136355885244595),(1002,1824026575072108616),(1003,3394610777814538125334),(1004,224306009833544),(1005,62481180285764706409408955042008801321),(1007,9150666051477992169518),(1008,15089954596491553226758),(1010,1139534415481421978),(1013,1058472920655978631),(1014,3514703),(1015,134150821666930),(1016,3187027),(1017,1062974317032202355),(1019,8080597252170094690443),(1020,3383643),(1022,45338112846334656269336590),(1023,3514715),(1025,1085496717980950733),(1027,986405429805555859),(1031,34155991763778151360233489),(1032,940939013525403965817992208413),(1034,1117016964952383602),(1038,3449191),(1039,3481959),(1043,623995532539942390578665390173),(1044,3481963),(1045,104575441073425443669098511),(1047,1058448728514576526),(1050,126455515504777),(1054,842266599142613106),(1055,1099002566443196530),(1057,3416435),(1058,3449203),(1059,3039585),(1061,66499000698578620929720463),(1063,8486326530506415587471),(1065,30790016974870),(1068,71031291772857637833588850),(1070,36573880323514957748928556),(1072,563016481593065532),(1076,3383631),(1077,416),(1078,66528238829624),(1079,424),(1080,428),(1081,109416273159295822887477290),(1082,9298240005716868702286),(1087,1080987069696835665),(1095,6936818045462168944774),(1098,1085496714558021798),(1101,8486186851289478258711),(1102,127558852403335),(1104,1974396),(1109,61057211016662830317445259),(1115,79724190687278),(1116,827043686533867342118183862342),(1121,1040428282691068039),(1124,70729761325728686972256298),(1166,70730646958599258543751206),(1167,66496713050082214595928203),(1175,124255217016946),(1178,8302025743848468324497),(1181,76171182108771461058199608),(1184,9298194903193631940710),(1186,14832836817),(1190,13872496542763753201752),(1191,127008089776263),(1192,100957333674368742474727496),(1193,9150621011627119288416),(1194,5030631862445970944682162291220512),(1196,783720353071489158),(1197,8338770595064497520754),(1198,1058459725644046478),(1202,1288079525166710798),(1204,14564294809),(1205,2892063),(1206,1035941174060408946),(1208,50031738748950),(1209,32438948806682),(1210,66527433523256),(1211,1058466873409683663),(1212,7859263322892843270280),(1213,563003285842821152),(1215,53332220182560),(1217,8855473062466563088465),(1218,3099395317540793450536),(1219,2147696662),(1220,9150666051479267827827),(1221,127007486197902),(1222,544999334170386520),(1223,8670956116774760267930),(1225,120960977551474),(1229,1585329197751664657),(1231,116562259992721),(1232,71334740879533037279838348),(1235,1058448728514674830),(1236,11142297321521979711530),(1237,842273745229897842),(1238,11142315338119512449038),(1239,846779546565165170),(1240,1044962120431952007),(1241,1504253408134668358),(1245,842271545871089778),(1246,9298167922280885215325),(1247,1013423728900579470),(1248,1135043461982617785),(1249,14020088512500382261301),(1251,14027399318),(1252,116010826260627),(1253,1062978716488294539),(1254,9298240005711164497980),(1255,1771099123350495248398),(1256,4612231017211466883163),(1258,88521223381088),(1259,121504357154906),(1260,127007485771918),(1261,1062978720179241074),(1262,837770147750010995),(1263,103912171069467),(1264,136903090692231),(1265,1139513522008596634),(1266,3514721),(1267,3481935),(1272,3416379),(1273,50031738748942),(1275,102814874558598),(1276,1013431426891784399),(1277,127007553347786),(1278,120410080493682),(1279,1139531116141191322),(1280,3481903),(1283,1017928977057505394),(1284,2066283055127843782678),(1286,463901001410535438),(1287,3547439),(1291,3416445),(1292,1121496924475826326),(1293,213310893555784),(1296,8670811988390866919538),(1297,563012083009781840),(1299,1139547610090455154),(1300,9298276030116244635762),(1301,34155733468823776454246414),(1302,3416411),(1303,1058472920119394418),(1304,108203104070562660382826534),(1306,1085494517078286505),(1307,1085496716705276043),(1308,4462667441652123926058495919726737),(1309,9298001285247925452954),(1310,15101272268),(1311,990912328639283339),(1314,15100354663),(1315,13208413754460270542886),(1316,8634112177563386011744),(1319,1008926173768187931),(1320,842269899086766219),(1321,932347939015483531),(1322,63779392733266),(1324,14295441555),(1326,8634062628076712738963),(1327,1135030266030686301),(1331,1040445877024571527),(1333,8634058125027579117706),(1334,6494024117452704669832),(1335,1058470171138973835),(1336,8634062630277010899082),(1337,1914056233065988110),(1338,8486484158686758821927),(1340,544997684231733304),(1341,113812741693455),(1342,102816753819802),(1344,1918659564040838266886),(1345,32340684347767820887670790),(1346,11142315338119445266446),(1348,13651153631026661179442),(1349,8670811988389457387634),(1350,132505379938511),(1351,1085496714557874315),(1352,8486326530506415587462),(1353,12987588814957059964960),(1354,14020088509751603503133),(1355,129207784136843),(1357,129207784038539),(1358,1288059731944095769),(1359,9335137998015013806255),(1362,120410080764051),(1364,990912328639144083),(1365,103915594293390),(1366,96218677321870),(1367,109411771653779054783848495),(1368,3416427),(1369,115462613950599),(1370,1085481323139809415),(1373,1058466323049865370),(1374,842273746773524594),(1375,68727262249052),(1376,1013423729303273619),(1377,14094508182),(1379,1035943376841785487),(1380,1035943376841785478),(1381,1135043461982617789),(1382,118761148981398),(1384,8634062612682207576178),(1387,138550948626493),(1388,981903480251269235),(1389,13577366650333239574576),(1390,123709286916174),(1391,1058469622188712090),(1392,1522279352455815186),(1393,114363102093451),(1394,116562125750471),(1395,120410617782426),(1396,123709890978009),(1397,115462613680263),(1398,1058469622188753101),(1399,128658296430691),(1400,14094229639),(1403,842273747041992818),(1408,120411019985010),(1409,131953543487632),(1410,123709890977992),(1412,1139539913039519898),(1413,112163474841735),(1414,124259646742642),(1415,1058466322915647686),(1416,139103389261938),(1417,12282159242),(1418,1058466873409732722),(1420,124807925784691),(1421,12766200861180406939674),(1422,563012083009585200),(1423,124259109585010),(1424,1288061932712206361),(1425,4612194984014454849553),(1427,563003285842837578),(1429,1099007517198532722),(1431,8486434621845811880075),(1433,9298276029017134923869),(1434,355814610286411801),(1435,136904366006386),(1437,13356005721448725102666),(1439,563012083009732650),(1441,134702725243050),(1442,1414199006430904349),(1443,517973337956999210),(1446,127007687565462),(1447,12765709902292852490266),(1448,8892172917275381571719),(1449,1013413832088191132),(1450,29319845736440270149648410),(1451,32039412254177976394006534),(1453,1139539913509298381),(1454,13577312604388663763017),(1456,409871001766641678),(1457,1040451375187173491),(1458,69520134538887693346340978),(1459,13577312604388730871887),(1460,986399381619105906),(1462,12987052816778052313120),(1463,1035941176207073322),(1464,932341891030114350),(1466,563003285641101341),(1467,1058466322848104590),(1469,124259511984242),(1470,563003285842886688),(1473,1121516167875862643),(1475,517972787932512298),(1477,14497235079),(1478,1040455772629557383),(1479,114363102478471),(1483,990912325082046578),(1487,8486331036855090659496),(1488,71031291808897980798419078),(1489,13208413754460270772294),(1490,53332488618016),(1491,97318390079534),(1493,1017933924792713330),(1495,1121520564311597170),(1496,76171477238698530349047922),(1497,8670956105778502721650),(1498,936862535235526801),(1500,75262532168530987465097330),(1501,8633859946850014077069),(1504,100617260753031),(1506,1058466873409683661),(1507,1121523314097250473),(1508,124259512262770),(1509,96767426256942),(1510,436899196801646618),(1511,109412398870107956041179215),(1514,1139531114798792861),(1516,118761350283287),(1518,98416425255046),(1521,1288072926284955665),(1523,563013732679901276),(1524,14094090329),(1527,186368428949510),(1530,119857237205085),(1531,916142128071627735384957280306),(1532,127007687368839),(1533,299616249703458678612812840966),(1536,9298240006267967611082),(1538,9298240006267967471818),(1539,12323397862743259406350),(1540,792729753094414482),(1541,1121520564580032626),(1542,111225787599529900205940815),(1543,76171182131347190535807180),(1544,10067058771),(1545,6899902034917157068915),(1547,14094033031),(1549,139103053611165),(1551,15348200029416728420384),(1554,114852565094406983399596124),(1555,842269349062525062),(1556,6936818041062712983666),(1557,1098981675721973874),(1558,136904701657289),(1559,9298276030114096889970),(1560,120411019862130),(1561,1842022277185617926),(1562,134155586986098),(1563,118760544854169),(1567,4612203994514123972650),(1568,96767157788718),(1570,120410684342406),(1571,61147003124512628533347499552801423432),(1572,10067058759),(1573,1630361895557636173),(1574,1053968764359983142),(1576,1058466873409495179),(1579,1035930730914758803),(1580,508960090113040416),(1581,127008089751687),(1582,6899902032168378056819),(1584,1288072927291637782),(1586,50029926785038),(1587,10268893322),(1588,41210936224587150240700897138117329011),(1589,13577366650333038387277),(1590,842274297670066290),(1591,14496194583),(1592,981898528287678579),(1593,842274297670320242),(1595,121510733349021),(1600,1098993770350174322),(1601,1085496717980852429),(1602,16711885004),(1603,71032730754029767500349595),(1605,127008090022023),(1606,9335110971468507898056),(1608,6936818044912748806259),(1609,17531343052985563827470346),(1610,1121511768487010418),(1611,138548934877277),(1612,911193692718559914615343013959),(1613,119856365101171),(1615,65288746528717261354746001),(1616,1035948324644380819),(1617,1017933924591100018),(1619,130306826453197),(1620,14094483479),(1621,986403230916870298),(1622,846779546565034098),(1625,15033663521),(1626,127558852821199),(1628,139100906021032),(1629,8670987648569691291822),(1630,1139531116342124698),(1631,117108257144966),(1634,562088555572449353610422337682),(1636,96768432914478),(1637,986399382491603098),(1638,12322934001327489499150),(1639,1135036313881665675),(1641,76473708738656327737770163),(1642,886396504000112935318688727112),(1643,3099404326940413845510),(1645,842274846687944858),(1646,113808983597131),(1647,8523413689381267292328),(1648,121510599155912),(1649,950328247362216010),(1650,3579064711049474424846),(1651,7707625170669437038695704552898632),(1652,1058460275534053515),(1653,1085494518957334663),(1654,8670956105777965752434),(1655,128107802738802),(1656,1058460275534569670),(1657,1053962173465305238),(1658,1040448076048302222),(1659,120410550640754),(1660,113808983597127),(1661,1040445326933483655),(1663,120406859235442),(1664,981904029939548275),(1665,9298276030116109803634),(1666,127007485812883),(1670,13577920662914648899632),(1671,127008761045127),(1673,1974368),(1677,68613440138143526198296711),(1678,127008760848519),(1679,986391134678147211),(1680,93469629595694),(1681,123708346933398),(1682,8080606234080112173199),(1683,1058448728716075162),(1684,1058472919582457970),(1685,14020088505352482938909),(1686,113809520967815),(1687,1058448728715903115),(1688,9298176929482153582706),(1689,1013424829016227954),(1692,103916399558813),(1693,224854087524358),(1694,222657211752454),(1695,123709890822301),(1696,9150666051479267565703),(1697,102816485294234),(1698,13651153631026661310546),(1699,1139531114798727325),(1700,130304812982440),(1701,623994323983093688972834766890),(1702,1058449279075868826),(1704,74962256293718160435232903),(1706,8486322025257252274310),(1707,896312544523829383),(1708,120960977551507),(1710,10201727009),(1711,71032730812578761746538634),(1712,34155733468823776722804768),(1713,71032878418063696915398770),(1714,62871485144761566481203340),(1715,8117414157133615882380),(1716,11437526291494759424041),(1718,1040428282691272873),(1719,103366643761299),(1720,1288079523354746894),(1721,85221950218374),(1722,69521278336081311319507059),(1723,936862535503716487),(1724,114363102011527),(1725,8301958157414907936913),(1726,1040451924539949206),(1728,1121523865061097589),(1729,118760544723082),(1731,9298212975317508284491),(1732,8486344547104082747565),(1734,1135011021960126620),(1735,1053963273782313099),(1736,986402131404865678),(1737,9334894775044410531954),(1738,14020088509751536082989),(1739,13490135175),(1740,986385087162572914),(1741,8338901214297434013810),(1742,8634067138824910782578),(1743,8523382169133691535474),(1744,1121511768352768114),(1745,1040432681274695830),(1747,8523413684433464967302),(1749,1135039063399309484),(1750,127008761307302),(1752,127007821758663),(1753,8523413689381267292294),(1754,1666447868322136114),(1756,1058473471284396146),(1758,11437499272096421175334),(1759,13356357008817132494946),(1761,1032495794575179479080858001434),(1762,127008760782983),(1763,13651396827605965365330),(1766,1121516714007257202),(1771,30829600828698431366184966),(1774,113813212414094),(1775,9334894770645156020338),(1776,463901001343385614),(1777,995408780903792754),(1778,1135026959375073312),(1779,15033565217),(1781,1053956124540297330),(1782,1085496717980573866),(1783,8892371099300633428145),(1785,131955220553809),(1786,13824811023),(1787,164378196393990),(1788,17531121683048928624328710),(1789,846779546095444138),(1790,124257364500594),(1791,1058472916428152946),(1792,824256600088977543),(1794,117108257243250),(1795,986399381686542483),(1796,950359589014364275),(1798,102816753819818),(1799,23575750664013640577925126),(1800,101716571013289),(1801,4612167953620597448730),(1805,842269349196808334),(1806,8634062628074497851506),(1807,71032730812568866141888668),(1808,120960977428627),(1809,70730646877534465519370282),(1810,4206235996809310306327),(1813,1040451924406165709),(1814,12322906976431257542726),(1815,544759510679549847462585925770),(1817,8634112154473641828406),(1818,1135037413930401981),(1819,1058470170803527855),(1820,134154512908402),(1822,972892980448002194),(1823,932356183070220359),(1824,1040455770549117063),(1825,792729753027223687),(1826,123709286916241),(1827,108203325485551235583762470),(1828,1085496717980590253),(1829,1058466873409249419),(1830,129758144512139),(1831,65289410557456870878118033),(1832,8634112154473709068347),(1834,12765628834750780792858),(1837,1117024664621359272),(1839,13355929156955920621615),(1840,108207494967663784778072111),(1841,1121523315976298665),(1846,981901830581215370),(1849,1058466322915647630),(1851,118757658902675),(1854,537328847096122236276697055372),(1858,1085481321395085451),(1859,102816485187731),(1860,8302025743848803926161),(1861,9298167934925336166493),(1862,58830449360938),(1864,13208765039629923311714),(1865,1035946675645587662),(1866,1135011022429913265),(1867,10551947470167238508569),(1869,5111763977948954719381432126767249),(1870,9298086833846011830353),(1871,96768767614991),(1873,1013431426018943090),(1874,13356577678601401155626),(1877,1013430327245922507),(1878,1058472370967634059),(1879,8707921672960638042284),(1882,2039904),(1883,1062942976655351883),(1884,8634098664021563957402),(1885,1058448728715903022),(1887,1058449279075876910),(1888,981870491076845706),(1889,819740354534367366),(1891,508963386433069073),(1892,927826745054322822),(1896,123709890961565),(1898,842273747646120104),(1900,9150404784419448447030),(1901,8043694750228364476572),(1902,13872496542763753201720),(1903,500184299868763656465291255862),(1905,29319882629919617180581894),(1906,990912328102273181),(1907,1058466323049701515),(1908,76171182131344440615600298),(1909,932341891634372743),(1910,1085463728873414798),(1912,8670811983992216232071),(1913,101167352160403),(1914,12323321319691535917070),(1916,111230030490288337657126959),(1917,127558852329607),(1918,9298140883638408863804),(1919,9298276037814301646908),(1923,10994750418568285085706),(1925,120410617364555),(1926,101167352135827),(1927,1013430326775996573),(1928,1058448728514699406),(1930,13208413754460270772262),(1931,101167352037511),(1932,8080516174183870578843),(1933,11437499272096421175318),(1934,842274846889312426),(1935,118761148833927),(1936,1139513522210095258),(1937,1013430876934242385),(1938,846779546028318867),(1939,8486430115490425069607),(1940,132503232192687),(1943,8265123242997524987979),(1944,614090803521065538154591576161),(1946,12986944727088460570656),(1947,981898530502271091),(1948,1013418777876291607),(1949,8265073670418691309601),(1951,1288061931168702478),(1952,8080516178031825715357),(1954,106390084321065885076029457),(1957,1135036313881682090),(1958,6899911046515666370695),(1959,2213875024315052957710),(1962,856711332602670283501880361034),(1963,100616656707630),(1964,1288082823701569558),(1967,70730425516595134570651674),(1970,1040450272990978183),(1971,14496981139),(1975,792729753027199111),(1976,9298240006267967332527),(1977,9298240006267967193133),(1978,1837537373954220104),(1979,127007485812875),(1980,1139531115805499549),(1981,1040455772629491847),(1982,1085494518957334697),(1983,74962256293718159898493070),(1984,1842038771873669164),(1985,50032745381907),(1986,66196436693305054948753422),(1989,981884784526180375),(1993,1058448728514551943),(1999,36573585112556085078188038),(2003,213858971246598),(2005,1139539912234213546),(2006,4612194978516896579613),(2007,1085496717511073962),(2008,534854175943384603354314457224),(2009,1396207697397170198),(2010,34155733468823774910742550),(2012,213858702778378),(2013,299598718729367594470465421318),(2014,117581244339748101895807014),(2015,9298212923639857995875),(2016,8195009592078595304595239553302568),(2017,222654258888719),(2018,1040451924338589843),(2020,1346604327673872390),(2024,353),(2026,413),(2027,4239479217460481894408915371786376),(2028,136351656902713),(2031,96768164479022),(2032,3288653839),(2035,4482848325663525781442146834940040),(2036,76170997447705630625464474),(2038,1058458625931436205),(2040,932341341542989959),(2041,12322906976431257542670),(2042,856730678146176996341057290266),(2043,1058442131310518414),(2044,842268247806033966),(2045,1085496717980688557),(2046,287),(2049,8043627195683057139855),(2050,981853444753719328),(2052,56826413324833400894414988),(2053,1080983767806246939),(2055,1116992773346967574),(2056,8634058125027579355278),(2064,846779545893945483),(2066,119857237680263),(2067,940906974040123966614305194044),(2068,69291121041790809157195973726378098714),(2072,39216688545572550453213186462837874828),(2075,824254950284402785),(2077,62870046285209169762017416),(2078,1116994424628740273),(2080,940910601039015841510602686524),(2082,14496686215),(2083,9298212975316300472413),(2084,1040455770481967273),(2087,1134986279256711183),(2088,12765628837499559862301),(2089,98967926169768),(2090,108203104088588605979025455),(2094,238046415077390),(2096,623994324019910590635405590667),(2100,53332488683552),(2106,481917599077490714),(2108,8486448143090188738710),(2109,127006882013353),(2110,1040456322586566806),(2112,9150666051479267827862),(2113,1058466323519627465),(2116,8671010148973494280327),(2119,1058470170803527819),(2120,481918149437284378),(2122,481935193277063238),(2124,6899911046515867697290),(2125,138546586230899),(2127,97318524297328),(2133,39216931939441972540383522010923368584),(2134,1504246261309063185),(2135,111225787635561995961163824),(2137,842273747645841542),(2139,120411020255379),(2140,9150638968851158327395),(2141,132503030800430),(2143,995415378242396303),(2147,1139513521673158810),(2148,981886983751221391),(2151,157240564908046),(2152,15033630753),(2153,76171182131347190535807123),(2155,1117019166458962054),(2156,114852565058373787260248124),(2158,1288055334098911249),(2159,9596829718),(2163,113259563843727),(2168,563013732679901244),(2169,1288072927291588630),(2173,12987070831177367224352),(2174,10133700634),(2175,119303521927200),(2176,121510598287392),(2182,12987016787981905428497),(2183,12987016787981637378080),(2184,1040445325121503367),(2185,114905475383328),(2187,15090724712026558668814),(2191,157239759601690),(2194,101717107900569),(2196,8265132240304329556001),(2197,10134609952),(2198,74962256262181963698995232),(2199,72844680538322124993282214),(2200,4612194984015663063088),(2203,1135043461982658740),(2204,7526992244335807979656),(2205,1062978718434410635),(2206,9298140911124588765262),(2207,7748434236364347834515),(2208,113252852039702),(2210,8265132239754171080737),(2211,1117025214175568006),(2212,132506587684998),(2213,1134969235685638192),(2216,136903291773078),(2218,123323420671523352985853984),(2220,977382832086065255),(2221,7969808679346279465096),(2225,71334740861516985543000203),(2226,128104447197230),(2227,1058448728111824942),(2233,8634112156672665083962),(2234,91277847448039477437923375),(2235,1058466323519627468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563651 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4069823502a9 0xa448b180ce820b 0x4140bb81ef1d2a 0x3d429683e707aa) (w 0x1bc0398001038e 0x379c00f80430016 0x194085810901aa 0x40c207ac07f1966)) (q (w 0xfc0f783d5051a 0x432406580cf007a 0x42408580f52252 0x2c03780d500ca) (w 0x71c03f8cb31bce 0x10c0008039003e 0x6d48648e7c80cb 0x379c65981c72252))) (q (q (w 0x126c24b867281ab 0x285c26988ef0c52 0x86443585570842 0xdc1eb8159117e) (w 0x51c0a4852f0356 0x11a42bf8de7038e 0x10c4475854707aa 0x306c47d86d319c2)) (q (w 0x154c47c8cb30aa2 0x5c02e40f58a9a 0x23bc3db90f317f6 0x21c4297875d07ae) (w 0x432445f81ab0282 0x3d406580810132 0x10c44758041039a 0x71c06a857f19c2)))) (q (q (q (w 0x15442a380730002 0x154c47c803911da 0x7c021800b00de 0x1942a68de71966) (w 0x306c3e588fa81ab 0x23ca07accb30afe 0x2fc331867f155e 0x285c07a846f1472)) (q (w 0x23640e3886b1562 0x2fe6f38cb300de 0x23cc33182bb0f45 0x104694846f1472) (w 0x432447588bf017e 0x3cec03180610132 0x236403980010102 0x15441ea803911da))) (q (q (w 0x1bc2a988f90a8e 0x32cc00f80430016 0xe94032854d1bce 0x664345409981aa) (w 0x56423784210cc6 0x16c48f82d511e6 0x32cc03788ed0082 0xa0207ac8eb1bce)) (q (w 0xb5423741058cc6 0x4fe6f38cb300de 0x68401b80bf117d 0x3d4082813f19c2) (w 0x524144817711f6 0x33c475803d028e 0xe9404c8cf50196 0xf5447c806f01aa))))) (q (q (q (q (w 0x379c46c88ed0016 0x151c2a885531966 0x71c02180650a9a 0x1cc0008039003e) (w 0x10e02f826a806f 0x1a2a032c1cf1fb1 0xad4224846f0522 0x2bc14b80650e5a)) (q (w 0x11413380431c5e 0x152476880790e8a 0x23ec47c85310a86 0x1d0c39f807f147a) (w 0xdc86881c91aba 0x71c01c800100e6 0x18c81d4001803e 0x31dc005803f19ee))) (q (q (w 0x6ec4fe8ae70ba2 0x7c0e3817909d6 0x46f38cb321a2 0x1bc02081b0806f) (w 0x40e3817505fa 0x5c407f868e8073 0x400f800b1376 0x34ba021ccb321a2)) (q (w 0x4659804302ea 0xd0408c874e80cb 0x9541ed87bd0f36 0x378402e873904e6) (w 0x20447881f9141a 0x22ac0358d29117e 0x32cc0378047038e 0x67a02ec6451bce)))) (q (q (q (w 0x444033852519c6 0x22fc4e384c3080a 0x25a41ea8f110196 0x17420d843700c6) (w 0x7bc01e806505b6 0xee41da88eb11f6 0x71c01c82fd077a 0xdc47690d106fe)) (q (w 0x231c1348de700de 0x32cc02181751516 0x28dc77440398002 0x6ac02083b9087a) (w 0xe408580ad228a 0xdc86881c704d2 0x10c037800102ea 0x23c201ccde71966))) (q (q (w 0xf5450690ab07ce 0x11bc15d823912d2 0x82446381c701a6 0x42c04088ab117e) (w 0xed40f7803d228a 0x3cec02091290772 0xdc004801f00d6 0x32cc021806f02ea)) (q (w 0x1766f390d10002 0x1f9c50b90d911dd 0x1a2c02e84911fe6 0xe447988ed11ea) (w 0xee41d288eb0102 0x10489483bd11f6 0x2400f806b1e76 0x10c0378175006e)))))) (q (q (q (q (q (w 0x17665980011bce 0x17426182d101a5 0xed408581ef007a 0x10489491450772) (w 0x7c0e3806b1e76 0x5d4004803721a2 0x32cc021806f0002 0xed40d5405d9bce)) (q (w 0x108404f40658212 0x3f5c085899f11d6 0x32c15d82350922 0x22fc0f7803d14da) (w 0x90c12e826300c2 0xe4479803711da 0x5d46f3806f00ca 0x48688cb30086))) (q (q (w 0x42c7eb406b838e 0x3242208235133e 0x782039c03d0196 0x1d4020810b15ca) (w 0x7bc1dc81b10356 0x1ac02e806300e6 0x5d4037803900ca 0x40e380370086)) (q (w 0xde6f38cb321a2 0x402400581752041 0x7c0e380770772 0x379c65990d10002) (w 0x10e1cf80008073 0x23b202ec2d1097d 0x23cc3fb913b020a 0x23e402e88f508a2)))) (q (q (q (w 0x71c2a8855312d2 0x7bc01e8175006e 0xe946f390d10072 0x32cc00083bd11f6) (w 0x2462e803680bb 0x1ae0008cb302ea 0x1ac039c127193d 0x43446f3803903de)) (q (w 0x194021805d038e 0x48688cb302ea 0x3de45b14043838e 0x2c740fc88fb11e2) (w 0x103403988c70542 0x32cc8688001038e 0xde24880371bce 0x118c89483bd2295))) (q (q (w 0x23d4085803707aa 0xb4411a84911fae 0x22fc47980cb0576 0x9a4034806114da) (w 0xf4021824304c6 0x71c0ba806503de 0x379c65990d10002 0x8d47f340378072)) (q (w 0x6b40f7803d0ee2 0x5c409080ff00ca 0x7c0e380370016 0x379c65990d10002) (w 0xbe408140378072 0x393c01e83d503de 0x44e40b8812101fe 0x1bc03c800b12d2))))) (q (q (q (q (w 0x32cc6f38039006e 0x400f81c721a2 0x3ec01f8d3e806f 0x3e407685eb029e) (w 0x29642948e4501ee 0x1cfc00081c70242 0xdc00f800b0a9a 0x72c340800a8073)) (q (w 0x7c0e3854d0072 0x15fc4304039806e 0x138c72285eb0087 0x2ba02ec52909de) (w 0x102c6b286510556 0x17ac69f81a90182 0x3cc29283a3003e 0x3d9c1ce83a500ba))) (q (q (w 0x1cfc47d800102e2 0xdc0e3874311f2 0x19601c81c91aba 0x1bcc8788a2f11e5) (w 0x3a4c722851b0da2 0x3cc03284b90bc6 0xe741d2805d01ce 0x5c474388f51ece)) (q (w 0x1d0c47c87450002 0x357439f88fb038e 0x17601b80390392 0x23c46938b4d015d) (w 0x38e4369898d139a 0x3b407580e7074a 0x1e46bd80451ace 0x3b4451e85e7226e)))) (q (q (q (w 0x23d402e85310a92 0x23ec00581711d0e 0x1d0c3a2873f11f2 0x71c01c81c91aba) (w 0x7e01b8001003e 0x1bc2a18ed104d5 0x6b42868e448073 0x3040e640458bd6)) (q (w 0x11469f85a10b5a 0x198409d88f2808b 0x23ac02085fb11e2 0xf9c04090bf00c2) (w 0x178c69f8d650182 0x3c3c47685250afe 0x5d40378039008a 0x357400081c70012))) (q (q (w 0xdc09781c9003e 0x3a4c10a88ea80bb 0x1742f584910972 0x11471e852507ae) (w 0x35740ba806f0072 0x40e3812f0392 0xe600f8009006e 0x247c2f5810b1c89)) (q (w 0x1040308c5c80bb 0x34fc01f80c10196 0x14a4093805d0bc6 0x5d403780451e1e) (w 0x7c0048001038e 0x1fca01fc0370a9a 0x9a42a78c5d0532 0x23d43698be711e6))))))) (q (q (q (q (q (q (w 0x43a1874511f2 0x7c39f88fb0012 0x224c01f81890cea 0x1162bf80370072) (w 0x159c2ca86631d6d 0x31740be88ed0b16 0x6445f3405d8012 0x17413488f31dfe)) (q (w 0x21ac3ff8a170316 0x23ac47c86d310e2 0x1d1449a874311ea 0x62433a88a9008a) (w 0x439f88fb007e 0xe4449854d003e 0x1e8477c403f806e 0x9a445f88f30f5e))) (q (q (w 0x432022c24304c6 0x23cc4e68ea30376 0x23d443e849f0112 0xe7c1d2874311f2) (w 0x1cfc47d88eb008a 0x72c0ba80370e8a 0x17600f8001007e 0xe8c61b8cc50a49)) (q (w 0x1c041e2806680c3 0x1f9c3f48843103a 0x17b403083d708fa 0xe8c16d805d0a9e) (w 0x1534004874311f2 0x21f424f808902ea 0x23ec475804511ea 0x1d1401c88930e7e)))) (q (q (q (w 0x7c01f81cb006e 0x55c47940458002 0x29141a681ad1446 0x12442f188f10216) (w 0x1140d7806d030a 0x5d439f88f511f6 0x153401f81cb0e8a 0x40e380391126)) (q (w 0x155a000c01f006e 0x94a00fc98718de 0x1d4c3a8879d1ad2 0xe9c02683ab1f72) (w 0x46c08c83e50efa 0xb9c7ac8f3f02be 0x25c479a847a806f 0x261a01ccfd51012))) (q (q (w 0x24c69d403f88f6 0x2043ca8340808b 0x17639c85dd0f7a 0x261a030c4eb1a05) (w 0x541e3406582ce 0x14c74640138026 0xb1c45f406980a2 0x1ce12b88be80d7)) (q (w 0x22fa03acb51117d 0x2f1c45f40779c36 0x2266a088be80ff 0x132204cc82f117d) (w 0x229204fc5210772 0x25ac2da40ad96fa 0x2fe17888be815f 0x22fa060c0690381))))) (q (q (q (q (w 0x56467240c99c6e 0x1c243d98dbc8197 0x15fc2bd40d58c3a 0x3ce1638d8881db) (w 0x3d64808c591249 0x180a07dc4a512fd 0x1fb447a887d1dea 0x11b415281f110e2)) (q (w 0x40e39c8a0f117e 0x83c3b5803b1b45 0x2e9423a8566820b 0x4440408104821b) (w 0x21c43ae89870382 0x4865b6847a820b 0x16a093cfb9050d 0x204066413b8222))) (q (q (w 0x2292066c97113e6 0x3f0c3d841398272 0x7c406a413f85de 0x1b46d68cb50a62) (w 0xecc08288be81ab 0x5067dc8750820b 0xe601c853904c1 0x4dc279850d0305)) (q (w 0x4de0ec852916c6 0x2c4a0a3c08119c9 0x5264ec898b087a 0x53e03683eb0689) (w 0x2d8c56b8d3f026d 0x224c477873f0a9a 0x79474b8039074a 0x17243c48111118e)))) (q (q (q (w 0x23ac39c8971020a 0xe646c87b711da 0x1b40428531028d 0x236406688ec826f) (w 0x23e40008039028f 0x55e196806c8073 0x2b820bbc7b70209 0x1d5458d8e550fea)) (q (w 0x23c09d811911e6 0x27cc4b887ff0126 0x23ac0bb88c710e2 0x23643db88ed0072) (w 0x447688d9019a 0x124c2c885da8073 0x36e454b8cee819b 0xac172834917ba))) (q (q (w 0x32a0bbc5f700b6 0x15444c780810922 0xfac0a489fb0a62 0x32e21c876300da) (w 0x23ec29986d30ce5 0x15fc2d59069174a 0x202442f857916da 0xecc3838fd502b2)) (q (w 0x23ac47c86451bea 0x149426886bc8307 0x22a463b855107ce 0x1cf447d86d30092) (w 0x61646c88c705ce 0x392c7d786430015 0x1243e288a90486 0x137c39e88fb0da6)))))) (q (q (q (q (q (w 0xe40c28d590ae6 0x236446382e711f2 0xe40c181a701b2 0xf7a024c69311de) (w 0x2db406380191a76 0x3f5443888090fda 0x60e47583b30b9a 0x319c2de8c450a51)) (q (w 0x60c0d380d912d2 0x12420d8433087e 0x23e446c80390bfe 0x12601c818d11de) (w 0x69c61b83d70c51 0x14a462d8c448307 0xdc4548e4b18ce 0x1d7c4498183118e))) (q (q (w 0x14f42bf875d0eb2 0x21c428287390a62 0x191401c8c59174a 0x23bc6f988f911b2) (w 0xde475804911ea 0xdc024c1770071 0xe401b85f71756 0xdc06588ee806f)) (q (w 0x56409b40cb8072 0x27ec2a8898f0922 0x4de21c806d07d6 0xdc47780cb01b2) (w 0x37fc00540cb8072 0x3a465d8d9119f6 0x10e400780cb0bee 0x14da01bc039006e)))) (q (q (q (w 0x20642f88a550da6 0x106c06380191a76 0x1fb42bb857909a2 0x1c1c43881590b42) (w 0x17fc6fa85cd0766 0x236401b80390c8a 0x1f2a065c8eb11f2 0x16842cf89d715ae)) (q (w 0x5de2e7855b0afe 0x28fc0b98d0f0015 0x22a42f68aed0aee 0x2a245a286bb09a2) (w 0x5dc39f88fb0da6 0x1ce442f88450ebe 0xe401b8fd50a0a 0x236446382e711f2))) (q (q (w 0x32e06588bf034e 0x32c2fb8bab0092 0x401b814f0072 0x87c00b8dd6806f) (w 0x116464c89b28093 0x26b40248a848197 0x37d42e6816902ca 0x17fc19881a7020a)) (q (w 0x12639c8a0f11d6 0x2db43ec853322a9 0x8940ff4183819a 0x1e5c7c087051b7a) (w 0x1b4c6ca86770306 0x231c450818585ce 0x217c28287590092 0x23ac7ea880910a2))))) (q (q (q (q (w 0xdc46c88f911e6 0x23c7dc418b8bfe 0x166450d8f3f0e62 0x132c29980cb031b) (w 0x6140c588f518b2 0x17fc5b68049118e 0x23642fe80390ab6 0x23ac47788f311f2)) (q (w 0x217c42888371012 0x21c43f6875d1faa 0x401b85050eb2 0x3c33c800a8197) (w 0x62e2fe8185971a 0x25fc4b484911c55 0x1b406a85311fb2 0x32c01b85fd0072))) (q (q (w 0x231c47788f911b2 0x3f146338fd88323 0x231c47c800f01aa 0x32c0c5819081ab) (w 0x32e00080370072 0x3c2758b131699 0x15fc0ac81ba8317 0x2d340889069130e)) (q (w 0x64603684eb0a62 0x2e5c0cccd8f0015 0x14c40578c60833f 0x16a45618d9f0222) (w 0x67c2bf8c770b4a 0x70a057c4eb17f2 0x3d3c45441a78236 0x32c39e80af15ae)))) (q (q (q (w 0x236412588ef0072 0x37d4475803711e6 0x13ac7c240af839e 0x32c0578df3035f) (w 0x37d447588ef0072 0x32c0c58001039e 0x1144c340af8072 0x4643aa40458bba)) (q (w 0x6320dac0450236 0x316426585331896 0x60c47d873d11ea 0x2eac2f68425036a) (w 0x231c47988d90ab6 0x21ac55888710eba 0x3f5440488eb16da 0x23e401c80cb0002))) (q (q (w 0x2be05788ef006e 0x2bc47780cb0321 0x1d14057c0010072 0x71639f80ae8197) (w 0xdc46c804911e5 0x16745748d9e8093 0x27041a841c98b36 0x2c4c18187ef15a2)) (q (w 0x6ec6c7819f094e 0x13ac5fc81c91b3a 0xdc01c80490e7e 0x55a024c001015e) (w 0x12401b85fd0196 0x55c0c5804882af 0x153458040498072 0x62e3c1900e82af)))))))) (q (q (q (q (q (q (q (w 0x2f8c44981df10f9 0x231a0cfc15f1642 0x76c454418b8316 0x42b4161419f833e) (w 0x1eac2cb869b089e 0x3e043c68805092a 0x4445f441cb86ba 0x13440e58f1b0e5a)) (q (w 0x2a241d483ad09f2 0xb743328c25168a 0xb9c39f88fb1dfe 0x2bc2e780390ab6) (w 0x23ac47988f911b2 0x3f5442f8837118e 0x21143ac88710fda 0xdc39c875f0a0a))) (q (q (w 0x72e06588f50092 0x43c42bf86d10649 0x23644548ad71a56 0x2cfa0e6c8fb0cca) (w 0x1141c388190be6 0x231c3c1818b130e 0x15e42f98dbe8317 0x261c02281591032)) (q (w 0x784088815683c3 0x23ec0e685a10316 0x32c47a81cb0e7e 0x21ac42f875f1562) (w 0x23cc4758fd50e72 0xdc01c85ff11b2 0x264a065c049015e 0x55e03681c91d56)))) (q (q (q (w 0x22fc7bd80d50015 0xb9c0e288fb0cee 0xe4065800f0bfa 0x231c01b88f311b2) (w 0xe406581570092 0x242a01cc001015e 0x277412c40499ebe 0x32e26881d6815f)) (q (w 0x132c5b68533188d 0x32ea06ac49b18b2 0x383a0abc5fb015e 0x123c023841b1f06) (w 0x204238829714d6 0x14cc29c86728317 0x217c2c2897b16fa 0x2d747ba41c59faa))) (q (q (w 0x115433386968393 0x261c0a083648397 0x2d1c02a838504ea 0x141440e822b0c96) (w 0x15e43db4141862a 0x45408941cd82b2 0xe1413a898703ce 0x192c5a3814100aa)) (q (w 0xc54282881d0456 0x2044f988ec8227 0x3e7a08ac48d161e 0x2e944bf869708b2) (w 0xf5c00d81150922 0x23d430f87010c0e 0x3f5441b88f111f2 0x23ac4778505103a))))) (q (q (q (q (w 0x2ddc0508cba8283 0x25ca050c1590f6e 0x90c47687b70d6e 0x195c32c841b0872) (w 0x75e43887ff11b2 0x2845238fe10381 0x12a408a887d07ae 0x198c26686970922)) (q (w 0x354475814103ae 0x187c46c85fb11de 0x202447888f911ea 0x21c43ae8fd5106e) (w 0xe44508505103a 0x28647d873f0c8a 0x16ac65e80cb0399 0x5643db815f1152))) (q (q (w 0x2ac4282884511b2 0x2bc46340cb90d6 0x37d45b6847b117e 0x4567ea880911d6) (w 0x18c470785391335 0x88c125824f0e92 0x3f5440485351f06 0x11c414988710ffe)) (q (w 0x23cc0e588d9022a 0x3f5441b886b1562 0x2bbc303801b07ae 0x141440e88f10c3e) (w 0x634463401b8102 0x2db445f80af0a66 0x23ac6fa8c590996 0xa4c29a40af91b2)))) (q (q (q (w 0x92c1a141158102 0x23b4057800f022a 0x72c40488d90036 0x3f5441b886b1562) (w 0x181c0f8870107ae 0x207447888f50c3e 0x70404089870a0a 0x23ec57788f30196)) (q (w 0x23ba00dc8710eba 0x28400d80af8e7e 0xe447c88fb1142 0xe0c02185768037) (w 0x1b4c52a86bb09a2 0x10e0ac8505108a 0x1c842bf838317ed 0x2860ac86d30b2a))) (q (q (w 0x6d400682d7118d 0x75c47581830eaa 0x59402180a10cc6 0x23e446c85fb02d2) (w 0x3f5442f88090036 0x10e01c8505108a 0x2fa4475807d22a9 0x37c17388c702ae)) (q (w 0x236452a86bb09a2 0x21147ea88090da6 0x1f600881110a0a 0x231c30483d7186d) (w 0x224c0f38f810442 0x14e429e87d51eea 0x217438287030a62 0x270c2c8858d075a)))))) (q (q (q (q (q (w 0x1b4c46c85950e42 0x20747ea885f10a2 0xbac3aa41158a0a 0x23ac4b98183011e) (w 0x198c32c81d70486 0x704008807d022a 0x7144768043130e 0x1b4c47888d90bf6)) (q (w 0x3f5440488f90036 0x191401c88710eba 0x23aa021cd130d26 0x3c7c45f8fa70766) (w 0x231c12c8f31001a 0x19c450d87d91f02 0x45463585330a72 0x3b7430f883711b2))) (q (q (w 0x26342988fd510a2 0x1b4c01c88f111ea 0xd9203ec8f90036 0xb9c17089d50fb6) (w 0x13441b08a891126 0x2842bb866f0ce2 0x1edc0af81771152 0x20dc36988d902b2)) (q (w 0x21147ea885f10a2 0x28647785310a0a 0x3fc08584f30a51 0x204445489d502a2) (w 0x3f5442f88d911da 0x21c439c875f0ffe 0x2a07fc9870222 0xd472281ef020e)))) (q (q (q (w 0x5542f58ff7007a 0x21f43b381df02a2 0x23ac6fa8be3117e 0x39ca01ec1c10102) (w 0x5dc01e8c0f0956 0x4d4040889301fe 0x2844c381c10222 0x14c41ab807d11de)) (q (w 0x10c47a898d1dba 0x1b4c38c88f10bf6 0x217c42888f90036 0xe4438875d1faa) (w 0xe0c0718860807b 0x163442e404382d2 0x4445f485b50e06 0x19ac0068043130e))) (q (q (w 0x2024478811504b2 0x217c3698d9510a2 0x134446c82e11faa 0x6cc4798e511a26) (w 0x23c4282881d10a2 0xf414a8aef14aa 0x23e400d8fd50da6 0x44a021c03911b2)) (q (w 0x23d477f8edd0cca 0xf457788f30086 0x3f5443588511562 0x1c6401c88f111b2) (w 0x6e47c801b0da6 0x126c01ec4790995 0x1f678f82588087 0x962050d03706a5))))) (q (q (q (q (w 0x44467f40ff8256 0xd4c17b803a820f 0x42e095820d1782 0x28605090370075) (w 0x40dc05082f706a9 0x44e14e88be8143 0x2b242db84d11055 0x21c43ff80810216)) (q (w 0x1372085c505103a 0x456483c411597de 0x2a0a8c4eb1602 0x328c00784eb1566) (w 0x14c42bf8b1482af 0x1d520bbd10f0996 0x63612c8183001a 0x3e0c2b485890229))) (q (q (w 0x1ffc04784211caa 0x21c43ae81c10022 0x14c400f41cd930e 0x43ea0ebc58516fa) (w 0x28b440485651822 0x7862c287810efe 0x7964b48acd07a9 0xd4c17b820303dd)) (q (w 0x2045bb41f7869e 0x21c43ff810c83ff 0x3892086c8eb13e6 0x2f342ab86db0a72) (w 0x16144b881c516fa 0x35c66e87d68407 0x80c46c420f8b0a 0x1a4c32287b711da)))) (q (q (q (w 0x6c47c88a11a26 0x7c3c786308407 0x50429885390bea 0x236400d80d50a02) (w 0x1edc47688f111f2 0x20dc40488f50c8a 0x23bc01c82031faa 0x14e4299827a8283)) (q (w 0x16145be8b4f0996 0x23e44778bcd0282 0x27cc47a86450f6e 0x3f5440488d911da) (w 0x50610188710ffe 0x153470280411d11 0x42c4638783033e 0x23ac2e48df5117e))) (q (q (w 0x4444f987b711e2 0x1d7446c88ed12e2 0xe40a0873f10e2 0x2b04005410b8036) (w 0x34cc245842f087a 0x504085819f9a5a 0x25c44f981110102 0x42e47688d90036)) (q (w 0x23c5b680df1dc5 0x444758b1b021a 0x2024476897113e6 0x50643887ff1faa) (w 0x14e42998e250aad 0x25c447d8de50b0a 0x3ee2101c8ed179a 0x286c46384d1084e))))))) (q (q (q (q (q (q (w 0x14e4299807d1b36 0x1cf447a85010a62 0x2f340a082030e32 0x1edc47888f90036) (w 0x23b44b888f30bf2 0x42c43887ff11b2 0x13e408a407d8072 0x2c6c72a808f01be)) (q (w 0x4447987b711d6 0x2364476897113e6 0x2a08ac8710ffe 0x231c2238deb1aee) (w 0x33c3c1807900de 0x2cc43e81dd0c4a 0x22a426684910576 0x23ec0b186651446))) (q (q (w 0x1d1447a861f0e7e 0x1d7c03e88ef022a 0x20441b885f0ffe 0x27cc7ea88710e72) (w 0x23b408588f312e2 0x23c447c88d90036 0x6d4463406f8072 0x1f647d8183031a)) (q (w 0x23640b481650e7a 0x23ea059cfd51012 0x231c39e81b50306 0x44445f808f0142) (w 0x2cc4c383b30382 0x3f5443888090eba 0x3a401c88f911b2 0x23ac477806f0036)))) (q (q (q (w 0x23d47e881768143 0x6c47580a10167 0x2a050c8ef00de 0x3c0bf86e30fde) (w 0x264a067c0e916ee 0x33c546899f0f82 0x42e07484391ce6 0x286037801b0142)) (q (w 0x57c45485a10cf9 0x2b0c6b1411591b2 0x4544c3811109d6 0x28403780390036) (w 0x39cc0678adc822b 0x28408a80e908e2 0x6ea050c06f0036 0x594454807d0b56))) (q (q (w 0x23640ac815f02d2 0x23d203ecfd51012 0x2c04298873d0a02 0x18416b40cf8e32) (w 0x23ec0c181b5118e 0x704088808f019e 0x23e446c807d130e 0x17e400d806f11e2)) (q (w 0x21c43ae8fd51012 0x2eaa030c0390142 0x184475807d82ae 0xe42fc801b00de) (w 0x168445440618142 0x33e0ac815f0aee 0x4443a2815111e9 0x13ac5d580cf130e))))) (q (q (q (q (w 0x23bc03e88f111b2 0x1bc05085f900c2 0x6e01c801b11f2 0x1861e58453188d) (w 0x1d0400dc0010035 0x1f639d801a80df 0x28646e897b11d1 0x3bca067c093034d)) (q (w 0x4a44b6411586d6 0x1e2460381c28253 0x50640488691026 0x15e20a8c2131df5) (w 0x30c40cc41579802 0x132c0bb85310afe 0x22fa0b1c4eb18b2 0x57402241779b32))) (q (q (w 0x2b444c4045879a 0x2b629885531f16 0x14a429684df1b61 0x177453d897e82bb) (w 0x3e2c4b2889082ff 0x1b44ec85530102 0x33d20c6c111022e 0x2a0ccc06d0a8a)) (q (w 0x5720d3c00f1f8a 0x15343c1420392d2 0x204c7c5905c842b 0x86667285b102da) (w 0x87e2478d571aa9 0x37c18c86231501 0xe2c35f86bb0b06 0x1d7c2828845103a)))) (q (q (q (w 0x136a110c1110e72 0x88e35f86bb09f6 0x24aa112c4a119cd 0x41a2115c90d03ae) (w 0x14c405681f51666 0x3ee418c82210ea2 0x17bc13a824f0d76 0x20743be82e707ca)) (q (w 0x45c08d8505108a 0x443404b40ad930e 0x1d543b48f750996 0x14cc66a40978e9e) (w 0x177400a8a468443 0x141440e811b03fa 0x12840308ba4802b 0x1734793834080c3))) (q (q (w 0x3ee29c80fa846b 0x374188813f0381 0x41d484889870eba 0x3a7c1a0413f90e2) (w 0x8e628287590bba 0x136c27b84f920d1 0x89c0f383170d7a 0x37845068dbd048a)) (q (w 0x1fd411185f103f2 0x6f469d87531032 0x5a40b682e70236 0x1414422875902ca) (w 0xd0465d8a7482cb 0x1d640b288bf046a 0x22fc322816d0a0a 0xf720b2c2e70bf6)))))) (q (q (q (q (q (w 0x5a608d81190e9a 0x24417482df1505 0x14143ac85dd0682 0x7e404880e082db) (w 0x1d4c1ff404b8096 0x3784506805104e6 0x38608c811b037a 0x1867ea883700c1)) (q (w 0x23c0e080531999 0x25a403881e480a7 0x70a038c3d507c2 0x1e243de81bf0096) (w 0x23e7d782a28097 0x23920e2c6d30389 0x237443d88e91e8a 0x10b4231899283cb))) (q (q (w 0x13b434642279c56 0xa1c3c88950846b 0x14cc0308a1a848b 0x662030c0fb0a02) (w 0x3c2c74642499706 0x141442286bf09a2 0x93e1d886de8497 0x22fa129c25b117d)) (q (w 0x83445f425784ca 0x29605288be841b 0x22fa108c211117d 0x26c445f4205840a) (w 0x97614b895884b7 0x22fa130c29704d9 0xabc45f426384c6 0x99e15688be84cb)))) (q (q (q (w 0x22fa051c0a3117d 0x81c45f426b8556 0x9b616488be840f 0x22fa13dc2a9117d) (w 0x2aac45f427f94a6 0xa0e55688be8503 0x321a143c29716c9 0x28d445f4293852e)) (q (w 0xa7668d88be8533 0x2a42151cd55117d 0x304c45f42a9852e 0xab614b8da68557) (w 0x22fa157c2971b65 0x37ec45f42b19ada 0xae660488be856f 0x22fa161ce11117d))) (q (q (w 0x392445f42c59abe 0xb2670088be858f 0x22fa166c9a7117d 0x3bb445f42cf9782) (w 0xb4e74288be85a3 0x22fa16acedf117d 0x3dbc45f42e19396 0xbae67688be85d3)) (q (w 0x22fa177c297173d 0x3c7445f42f19e4a 0xbf67be88be85ef 0x3aba183cf19117d) (w 0x294445f430f852e 0xc5e7f888be862b 0x315a18ecef1117d 0xa5c65d4321852e))))) (q (q (q (q (w 0xcb637e88be864b 0x22fa19ac88f117d 0x1d9c45f433d951e 0xd165d088be8687) (w 0x22fa1a4cccf117d 0xa5c41a434d8f16 0xd7e26488be86a3 0x22fa1b0ce63117d)) (q (w 0x230c45f43639a1e 0xd9e7b288be86cb 0x22fa1c0c2971775 0x11ac45f4383913a) (w 0xe1e22b88be870b 0x22fa1c4c297109d 0x387c45f438ba132 0xea66a688be874f))) (q (q (w 0x22fa1d5c6af117d 0x29bc45f43ad953e 0xec614b8a5c875f 0x22fa1dfc56f117d) (w 0x347c45f43c1a222 0xdf61be88be8787 0x22fa1e5d12f117d 0x3bac45f43cd8e1a)) (q (w 0xf6679488be87a3 0x22fa1eece43117d 0x288445f43e9a092 0x101614b8cde87ff) (w 0x22fa203ce41117d 0x2cbc45f440990b2 0x10367b888be8817 0x22fa207cfe9117d)))) (q (q (q (w 0x3e4c45f441999d6 0x107e84488be883b 0x22fa211cd93117d 0x225445f44259bbe) (w 0x10a681b88be884f 0x22fa21acc27117d 0x3dec45f44379efe 0x3ce07988be8883)) (q (w 0x22fa223ce9b117d 0x2dc45f444f9852 0xb0616088be816f 0x22fa1ccc399117d) (w 0x122445f43a18742 0x100e20188be88a7 0x17a204fc09f117d 0x18fc45f4455852e))) (q (q (w 0x116e31b88be88af 0x22fa165c2cb117d 0xa5c081445d88c2 0xee01d88be8207) (w 0x22fa02ec05d117d 0x15b445f44618a7e 0x119e84f88be88cb 0x592159c2b3117d)) (q (w 0x8e445f4165852e 0x62e0c588be8473 0x22fa0fbc1f7117d 0x87c45f4297976a) (w 0x11a64ee88be843f 0x11ae192860512ed 0x1414030881d1f79 0x381403840618c3e))))))))) (q (q (q (q (q (q (q (q (w 0x9d47e4825488fb 0xcec19f804d0022 0x7e450689a91b7a 0x1af430e8d8088ff) (w 0x14a41eb84d10c12 0x1ef41a081110a5a 0x1226282881d0e72 0x90c86987b707c9)) (q (w 0x44c1a482b30016 0x36f40f885fb00fa 0x1ce43de8f1b0222 0x37cc38d8b668567) (w 0x1afc30082b311d6 0x154c29484d10d7a 0x3c6c08881171126 0x3f5441b82e71b7a))) (q (q (w 0x141442287390f7a 0x23ec47a88f10036 0x1b344c342b380fa 0x224a1a4c5dd12e2) (w 0x45c244c4890aa6 0x6c1738349066e 0x10aa24bc35711e2 0x14c4bd858d036a)) (q (w 0x23ac6f980cd0996 0x23ec15984970857 0x191447888ef11ea 0x1e247ea880900fa) (w 0x236443887ed0e72 0x171c60080588567 0x7e46de449d8872 0x1ce43de88f1092e)))) (q (q (q (w 0x5941d9449791b2 0x23bc24b833111d6 0x1d0c00082b311b2 0x1edc0eb41658036) (w 0x23bc08582b391da 0x20243c487ed0856 0x23ec7ea873910e2 0x191447888ef11ea)) (q (w 0x1d0c46c816500fa 0x37cc802410b8036 0x4085416591f6 0x10ae1f68b0a8217) (w 0x125e0058c670225 0x1edc47d85850219 0xe32086c8ef11da 0x1bc085438d992e))) (q (q (w 0x1cec01bc0370217 0x202426588ee893f 0x201c26a88271faa 0x1bc463380e711ea) (w 0xd8c1ea815d0016 0x12740008c2d190a 0xc3c726836103de 0xdc24f87410d22)) (q (w 0x2a187c3310216 0x356454b829306c6 0x200c21981571802 0x55e24f810b061e) (w 0xf9435f815906f5 0xa4e282884505ce 0x134438b860d0a49 0x1aec35f83570da2))))) (q (q (q (q (w 0x1ef42f682e71e36 0x236428288450e72 0x32140ae811102ae 0xa4a0aec10b006e) (w 0x23642f682430caa 0x57421981570cba 0x1afc17388d88527 0x329c2688505108a)) (q (w 0x5740ab85ed0526 0x5760b288ee82af 0x154c04084910431 0x9244fd88ef0a62) (w 0xdc085833100da 0x92624f815c8433 0x42c198818d0691 0xa4e01b87390f12))) (q (q (w 0x924187c00111b2 0xdc3a081570002 0x10e434180b482af 0x55c12980370216) (w 0x2d4217821882af 0x23640ab80370216 0x11ac42385b082af 0x27ec21885310922)) (q (w 0x2364173843900da 0x42c0ab830f11de 0x1f641fc88b882af 0x14c0da42198fc6) (w 0x21c43f687390f12 0x1fb42c8821904a7 0x31644388ba509fa 0x23ec47a88eb1be6)))) (q (q (q (w 0x23642ad864511de 0x55c1248157093e 0x1d0c00080370e82 0x8b443e4157806e) (w 0x23b406b820f0952 0x83e47788fb11ea 0x1cec2fb849d0525 0x23640858157006e)) (q (w 0x35c1cc88ec8433 0x236447788fb1be6 0xdc39d813b0432 0x4504198810b02ae) (w 0x42c0ab813b0432 0x1d0400080370e86 0x32142924037806e 0x44c1f683cd005a))) (q (q (w 0x42e2a9823481af 0x42c449811700b9 0x35c46c82e70016 0x176007801b006e) (w 0x199412981c90995 0x23ec47a88eb11e6 0x20dc40488f111de 0x17446c807d1faa)) (q (w 0x8b466e405d806e 0x23a40f280a11676 0x238c47288df0e76 0x2ac47ea880922e6) (w 0x17400d803710d6 0x1edc05688f28143 0xcc447888ef11ea 0x1f4050805d006e)))))) (q (q (q (q (q (w 0x236403e810c8143 0x23ea02ec05d0142 0x402e40a180fa 0x240c06a892280bb) (w 0x202448c892d1262 0x3b2056cfd5106e 0x2cec26586bf0836 0x23d447588f315de)) (q (w 0x3f5440488ef11f6 0x21ac5588505108a 0x4362f0892481db 0x23ca09dc7430035) (w 0x23d447588ed0a76 0x1720abc8f111f6 0x1a5472f405d8276 0x23cc5778e6122ea))) (q (q (w 0x236419888f111ea 0x141440e8739141e 0x17401b886b1562 0x2a4a01cc03900bb) (w 0x1b40cc8531045a 0xe639d80388393 0x14c0da84011ee9 0x23ac5b3910f0996)) (q (w 0x20dc40488ef0392 0x1fb439c87891faa 0x30b43a188f510e2 0x23d447986650036) (w 0xe402e85fd11f6 0xe6000803711b2 0x23d447982dd0141 0xe601b803911b2)))) (q (q (q (w 0x1d1a02ec55300d9 0x2eac15940a180fa 0x23bc47d80390662 0x6d601b807d0bf2) (w 0x2364198818d041d 0x6440da80a100fa 0x1e240da88ef0072 0x10043ec40398e72)) (q (w 0x303406682530b1a 0xe44758c590996 0x23ec47988f511b2 0x3f5441b880911de) (w 0xe6000803700fa 0x23cc47a82dd11b1 0xe403e88fb006e 0x426c14a40378276))) (q (q (w 0x20c060403991f2 0xda041c7390f12 0x286463803780de 0x23ba060c2b311f5) (w 0x3214216848b2226 0x3c00590b70a62 0x4ee050801b13c2 0x4ec060c0c111dd)) (q (w 0x4404425413b80fa 0x2c47684ed216e 0x704477811102b2 0x20405185dd13e6) (w 0x1ce43c489e10276 0x4ee00d80a111b2 0x23cc47d8aef1675 0x2a0dac8f5031b))))) (q (q (q (q (w 0x8920e4c00f1946 0xf3c0cc41e596ba 0x409d40b5816a 0x30209dc01b0e86) (w 0x17ec192801b0e76 0x3a424541998276 0x2aec0b985c108c6 0x2c18184f1047e)) (q (w 0x2784007843900b2 0x2840cc80c10036 0x10c402c417380fa 0x6c05089e10872) (w 0x51c0b9405982e6 0x400d874300b2 0xb6c08882a880b3 0x27c4065838f130e))) (q (q (w 0x2bbc61f886b11f6 0x236447888f30d4e 0x278447a813b00b2 0x722065c0a10036) (w 0x5ce2fc801b13c2 0x236447987b7027d 0x5cc0ccc13b006e 0x32e06580590142)) (q (w 0x2842fe8185028d 0x23ea065c0590196 0x13c42f68cbd167e 0x3c454800b1946) (w 0x4fc0cc815902be 0x2844f080370196 0x23cc47a88d90036 0x409d80590d4e)))) (q (q (q (w 0x14c46f2403780de 0x2a02cc06d034e 0x25fc29890b708d2 0x37cc2fd80c10686) (w 0x1f401b82f511de 0x2cc47540cb8142 0x59406588ef006e 0x2ce03e803711de)) (q (w 0x316431481111891 0xdc47591410197 0x23d44778df30277 0x2ce01b80b3027f) (w 0x19945ae80451ee9 0x13f4029807d11f6 0x1d743f68ab11896 0x25fc41b886b174a))) (q (q (w 0x23c45778fd510e2 0x23cc47588f5039e 0x6c37d80371be6 0x23d44778df30276) (w 0xdc05988d90142 0x27946518162808b 0x23ac47a88710182 0xdc05985f911de)) (q (w 0x73c39d80450142 0x4fa022c0a10036 0x6c3a18045006e 0xdfc00dc06f0002) (w 0x6c8678c5c806f 0x35bc39a8e20808b 0x115c0408001008a 0x6c12b85fb0822))))))) (q (q (q (q (q (q (w 0x23d426688f880df 0x317418382bb00fb 0x95c206806f000e 0x6c2fd84110cc6) (w 0x1ce441b878911e2 0x184478406f9faa 0x3a46598d2103e2 0x351c47a88f911de)) (q (w 0x6c12b86450e32 0x7c478a88f08143 0x23d447c80e91a42 0x207c050840d0bda) (w 0x6c037825710de 0x20dc298854080df 0x21f415d869d101e 0xc6c4758df31bce))) (q (q (w 0xc2148317063a 0x23e447788f10c3e 0x6c12b806f11ea 0x2da4052800a80df) (w 0x95c2058439043e 0x3242fd82170036 0x28600d84710872 0x6c03785fb0581)) (q (w 0x3a417584568167 0x2a059c0b30036 0x2ecc1be828903a6 0x10342fd89af15ee) (w 0x1bc059873b1d5a 0x25fa037c01b04ae 0x72c24384910442 0x3ec30f841b07ae)))) (q (q (q (w 0x23c457785350e02 0x23cc47c88f511de 0x20a440f8fd5106e 0x1cda059c47110de) (w 0x32f44ff87cd0d12 0x5e41de8bd50b56 0x1bc05940c18036 0x445c2c740c98486)) (q (w 0x1c045b684cb08ee 0x2bbc29a88eb1152 0x23e446388f511de 0x1ce43c48fd51012) (w 0x3de2074c86f103e 0x2b429a80e90836 0x334a09dc01b0e32 0x2f542d58cbd088a))) (q (q (w 0x6c0bc83bd1ef2 0x1bc064813a827f 0x30409f40c98486 0x30603780c91966) (w 0xaec0e081d510f9 0x348418d8081045a 0x23bc4788e4703e2 0x23e445488f311ea)) (q (w 0x32cc437881f10e2 0x942064c7390f12 0x1a5c2c7827d0f3e 0x3ec30f84cb1a1a) (w 0x37cc07488a900a6 0x23d447788f111d6 0x3f5441b880911f2 0x21bc4f387390f12))))) (q (q (q (q (w 0x3a605680371966 0x3046a38cb30192 0x30600d806f0e32 0x4ee4948c3f1279) (w 0x3043a3413f926e 0x51e7d688a88183 0x30fc4808fad1161 0xc4c7dc884882bf)) (q (w 0x15cc0ac84d1130e 0x13f4746841b0af2 0x132c02985ef0afe 0x235c484892b18b2) (w 0x1ce43c48fd51012 0x1414422886f13ce 0x29c20afc15f02e7 0x350c1d182ab1c12))) (q (q (w 0x1cec06041858036 0x69e2f7892a8333 0x23cc4788c3f11f5 0x90c037819911ea) (w 0x726179801a8333 0x6a0e5c2f90035 0xedc00d41d585f6 0x8661da801a841f)) (q (w 0x6a110c25f0035 0x95c00d422584d2 0x8fe4dd801a846b 0x6a0bec17d0035) (w 0x5e400d417b82f6 0x9261cb801a82f3 0x6a129c3930035 0x5c400d417582ea)))) (q (q (q (w 0x95e1cd801a82e3 0x6a12fc39f0035 0xef400d4269873a 0xa4e1d1801a84fb) (w 0x94212ac03704a9 0xdc0b74251806e 0xace180801a82df 0x6a039c0730035)) (q (w 0xc1400d426384c6 0xb7617f801a8583 0x6a173c3910035 0xee400d42f38776) (w 0xbe61ca801a85eb 0x6a13fc27f0035 0x2af400d42fb940e 0xc065a1801a85ff))) (q (q (w 0x6a181cc510035 0x2da400d4287850e 0xa7614e801a860b 0x6a187caa90035) (w 0x1b9400d4313907a 0xc766b7801a862f 0x6a192cc0b0035 0xdc6fc42ab8556)) (q (w 0xade15b801a8687 0x6a162c2c50035 0xb3400d43499856 0x1de03b801a859b) (w 0x6a1bdca7d0035 0x3b5400d437f9c1a 0xe46773801a871f 0x6a16ac2d50035)))))) (q (q (q (q (q (w 0x3b6c00d4393907e 0xe5e01b8c92872b 0x6a1ccc9af0035 0x381c00d439b98e6) (w 0xe7e640801a873b 0x6a1d1cc950035 0x3d3400d43b59d5a 0xbae175801a876f)) (q (w 0x6a1dccf210035 0xbc400d43bb92b6 0xef6698801a85e3 0x6a17bc2f70035) (w 0xc1c00d43e59d0e 0xc5618a801a860f 0x1dda217cfed0035 0x32e400d4431806e))) (q (q (w 0x118e7fc801a888b 0x6a234c9f70035 0x1eb400d43218642 0x11de5d8801a88d7) (w 0x6a19ac3350035 0x128c00d4345868a 0x127e2d9801a890f 0x6a1afc35f0035)) (q (w 0x3b9400d44a39476 0x12ae847801a894f 0x6a258c62b0035 0xe2c00d44b595ee) (w 0x12de648801a8717 0x6a1d3c3a70035 0x3aec00d43a98752 0xeae1d5801a8973)))) (q (q (q (w 0x6a25dcf410035 0x34e400d44bd9772 0x1046208801a897f 0x6a1d6c3ad0035) (w 0x32b400d44c19d7e 0x131e8b3801a898b 0x6a1d8c3b10035 0x85c00d44c99c42)) (q (w 0xf0e1e1801a842f 0x6a1bec37d0035 0xf2c00d44cf8f4e 0x135666d801a8797) (w 0x6a117c22f0035 0x317400d4327864e 0x13664de801a89af 0x6a26ecffb0035))) (q (q (w 0x172c00d44e39356 0x13d6801801a89d3 0x6a27ccdfd0035 0x1ab400d43ff87fe) (w 0x1026204801a89f7 0xbb2205c40b0035 0x103400d42ed806e 0x103e207801a881b)) (q (w 0x6a27ec7130035 0x107400d407580ea 0x107e20f801a883b 0x6a137c26f0035) (w 0x350c00d4509902a 0x143e394801a8a1b 0x6a211c4230035 0x31b400d4425884a))))) (q (q (q (q (w 0x10d621a801a8a2b 0x6a28bc0371e0d 0x113c00d40f381e6 0x146e787801a889f) (w 0x6a05fc0bf0035 0x42cc00d445388a6 0x74e0e9801a8a3b 0x6a04fc09f0035)) (q (w 0x179400d42098412 0x149e552801a8a43 0x6a22bc4570035 0x26400d45359ef2) (w 0x14de863801a8133 0x6a22fc45f0035 0x19c00d445d88ba 0x14fe2a7801a80cf))) (q (q (w 0x6a13cc03704f1 0x278c00d443b8876 0x38601b80e08037 0x129a01bc0370095) (w 0x193c265841b0afe 0x57c0b986651c46 0x21bc4148fd51012 0x57e14181ee8097)) (q (w 0x19a41398df30d35 0x1afa0b9cfd5106e 0x46406e80df1c66 0x1340b983428507) (w 0x5640888d2482e7 0x2040e080450bba 0x1ce43c480d70546 0x1de03b815e808b)))) (q (q (q (w 0x66402244a78a1a 0x3eb448140458182 0x12a2a0c9331166 0x1bec477854102e6) (w 0x70400881790e76 0x261c14187390f12 0x1414422818502b2 0x3040cc804511ea)) (q (w 0x17bc137404580de 0x32cc47888fb02f2 0x1cec02288f511e6 0x21bc42f88290182) (w 0x2a022c06f1faa 0x3872025cb7b01ae 0xf72060c2e50492 0xa3c61840d784da))) (q (q (w 0x3c1728b11047e 0x5ce022806f0bf2 0x13ac0f68d030015 0x11403785f90333) (w 0x12a0b9c173001e 0x1bc2fc8173001e 0x58c477404b808a 0x7b47ea880911d6)) (q (w 0x11403785f911ea 0x2c346c740458096 0x30d427581990df2 0x4022404b9792) (w 0x58e05285a2808b 0x90c23880b3042d 0xdb42f7895482e7 0xd4c16d838f0d7e)))))))) (q (q (q (q (q (q (w 0x29c4167812b09a2 0xc106826300e6 0x24c20ccc505108a 0xb3c26880ad1b8e) (w 0xc1318a710332 0xb3a0ccc505108a 0x30400181990492 0x92a0ccc2630bf2)) (q (w 0x7c41c282db0492 0x98c1218a49123a 0x6644a980c11232 0x23d403785f902e6) (w 0xa4a0b9c263008a 0x66628e800b02f6 0xa0f6c00f02c6 0x2bbc35f43dd859e))) (q (q (w 0x14144228a7109a2 0x150e2568d208a83 0xf7416d854102b2 0x23bc0018005041a) (w 0xf7415982e487bb 0x1142fc817303da 0x3d5c267417380de 0x4540f741ed86de)) (q (w 0x7b403981d3086a 0x66208ac04502e6 0x2a0ccc00f13c2 0xa4c1e1817b059e) (w 0x3b21b7c045022a 0xe3c16d81990a6e 0x8342a140ed83da 0x5640be851d0333)))) (q (q (q (w 0xdbc08a806f01da 0x692076c04502e6 0x2c144820d09c6 0xe645d783c30792) (w 0x3b415983171946 0x5cc0f681150976 0x4022806f0bf2 0x12cc31d82ca808b)) (q (w 0x13b42648ae718ee 0x8d4079821903de 0x14f447c406f886a 0x3a2c89f90691126) (w 0x1bc251832909da 0x11413484350e7a 0x15dc248813080df 0x3b61f684df091a))) (q (q (w 0xf5208ad0bb07a1 0x2ad46c8842d01da 0x1be022806f014a 0x25fc74e8aef1a89) (w 0xba447c90450a62 0x8640f790bb01ae 0x2c282884509a2 0x98c11a8a7109da)) (q (w 0x3b607982690e7a 0x2182098c1870719 0x1ae20b9c8fb192e 0xc5e71988d71db2) (w 0x3b41d2817311f1 0x9a4477806f0e7a 0x2f644c3406f808a 0x137c248897f0a62))))) (q (q (q (q (w 0xf341f683d5091a 0x1140528ab5014a 0x1120b9c8ef01db 0x11d45d243298e7a) (w 0x23ac64b8e8d0382 0x1ce43c48aef11e6 0x2c0b982430652 0x5640bc826302f6)) (q (w 0xb9403788ef046a 0xe2037c2350bf2 0xdbe39e817385b6 0xe36022806f046a) (w 0xf3648c8a490495 0x24aa1e8d0b91251 0xf761e886d31f7e 0x8fc1af81150181))) (q (q (w 0x1bc12482e7071a 0x11411a82630bf2 0x30609888ee80df 0x95c149817906fa) (w 0x4562fd83ad0142 0xf240d481a301a5 0x130c2d2840e81a7 0xc3c18d823101a6)) (q (w 0x439c07c83d903de 0x2641d484d70a1a 0x34c352830681a7 0x17ec20883ad022a) (w 0x284037804501e6 0x5ec175800a81a7 0x68e14983c3022b 0xae410283b50811)))) (q (q (q (w 0xb041ec81ef0636 0x3cc06981a303aa 0xb2a069c06f008a 0x15f457383870902) (w 0x3e41ec81ef02be 0x135c0c2850d0526 0x3b400541a381e6 0x68c0bd817d02b2)) (q (w 0x34c477804500de 0x4c410781ee81db 0x5e407988ef01da 0x34c0d183072176) (w 0x95a076c04500de 0x1bc02280ed06de 0x17e417240ed81a6 0x8140bb800a8263))) (q (q (w 0xb041ec81ef0636 0x34c076813103aa 0x1be02280f300de 0x34e0c3873d088d) (w 0x112037c00100dd 0x114a037c06f0e82 0x12e425a83cb0bf6 0x8341a540ed846a)) (q (w 0xf241bf800b083a 0x1ac1c78257088a 0x3b40be817b060e 0x3b611a832d0976) (w 0x4c625884d508d5 0x1d040d1c16321ad 0x26a0d4c06f008a 0x41141e68a890a62)))))) (q (q (q (q (w 0x11847ef82db11f2 0x328421a820d059e 0x14144228fd51012 0x1344121873d0e82) (w 0x26e076826314e2 0xb6c52483c51241 0x23e4149831b0852 0x1414422873d0136)) (q (w 0x30ba04dc0ed0e82 0x1d0439e82b30776 0x1cf410c80c08583 0xe3c149826920a6) (w 0xb0404d806b2176 0x23ea04dc0ed0bf2 0x29c439e84d10dfe 0x379c478834d0bde))) (q (q (w 0x23e447990d11966 0x1d040d482c10136 0x1bc02280ed0bf2 0x3b60b1800a8137) (w 0x10d41068c4106a9 0x26c0bd82b90492 0xe9412b41a980de 0x6a419480c08583)) (q (w 0x5ec07681791966 0x1bc022809b02fa 0xea43978410808b 0x90c059406f8bf6) (w 0x29aa060c06f0137 0x406040ed805e 0x97c13e80c88183 0x2b2037c06f0182)))) (q (q (w 0x2bc2060c71910e6 0x3260178d831a02 0x6a60038c9b1fbe 0x90c165c87311e5) (w 0x1bc162886f1052 0xbae02282ab0bf6 0x97c13e8cb301d1 0xaac03782c505d6)) (w 0x1be2fd80450e32 0x3a64678c3f11ad 0x55e437882902ad 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,33),(1,9150666050926625734753),(7,14698537099),(9,517972787932028935),(10,4464621029224144437255),(13,139100167577754),(15,972828103154073626),(21,129208119517298),(22,14161666199),(25,1080987069898670224),(27,130870426294833415283015702),(28,9298276034515498328114),(29,833264898251276334),(30,479173073694554327207190252340262643957787),(31,2454411749915450809180565459435546),(32,121510666289266),(33,58492806847479776270408966350062223387),(34,126458871373870),(36,70730425570698803507068954),(37,76171477274748770261057650),(41,100955857984391787460165643),(44,76170849963811287050493984),(45,129208119640178),(46,136904701501593),(48,2515318406800869495211766445293600),(50,50029926727699),(51,9298240006268302483570),(52,58830448975883),(53,132503030833198),(54,15503917263),(55,5132063720527393853933043841916974),(56,116562125750425),(57,11611234350),(58,1085468127121170478),(59,810741401750978606),(62,13577920662906461806640),(63,1121523314097201198),(65,481939038346027019),(66,127007485796494),(68,9150666051479267237934),(69,1085460978416574510),(71,72846451587877838416691314),(75,479138344104267963209567688571807458213894),(76,129202952192046),(77,5030631863655118206320710473637920),(78,15503843417),(79,756691059396722734),(80,1058472370967797806),(81,113809051181102),(82,113809051148334),(83,1058472370161967218),(85,827011654131961455974246400079),(86,5030631863655118206320157563633696),(87,2072672),(89,5030631863655118206320706714943520),(90,136904701501582),(91,1085494517681938478),(93,8855477585310865481842),(95,1080993118688264238),(96,4036779287900303005405718288680893419408932896),(97,66498631664601462463430801),(99,1504245711217672239),(100,8043532597548746334323),(101,34155733432794977891778583),(102,12987070831176561827872),(103,1288072927828508679),(104,9298276037814302253171),(105,72846414640353093813936174),(106,61151627521332319459823603763085172768),(107,92918464438318),(108,9150643529629887037555),(112,3911173644627768205335),(113,28110587807869520008265734),(116,623991299749592318643716669482),(118,70730204160208885702017159),(121,1085493966248714286),(122,72544035606949261717733408),(125,544997683828957216),(126,10183021592041931055122),(127,1035928529743585377),(128,9298240006267967348906),(129,1080943080708104206),(130,1040432124538388506),(131,120406858940439),(133,136903895752851),(134,8855491124144945102947),(137,113809520910382),(138,8670956088183296507950),(144,7139707791294703840158286361133079),(147,2170458016069233113461031004463114),(148,1035941176275001458),(152,100616857927827),(153,1085496718316495055),(155,71032915284523645942898720),(156,623994626251410549532305358872),(157,623996741686690534649171370026),(158,8302021237500062253198),(159,623996742056120814831286444074),(160,13024374137544222441486),(161,1058472365866967155),(163,5755947163079718592544),(164,1058472919918108814),(165,116562327077014),(167,129208120254671),(168,127558852468871),(169,7416487435122425118868),(171,76171182126845789864575091),(173,224852074258438),(174,9298240000220116664352),(175,810742502336348206),(177,113811735502894),(178,9298239996920775581728),(180,2878016373708214689802),(182,2332742040212813377453618920423446),(183,10404368996933625331722),(184,10537361555),(185,9298276034515498852467),(186,10537361547),(187,986385084746448942),(188,14698127515),(189,14698111123),(190,14698111115),(191,7637843812574193516566),(193,123323420671536547729367072),(194,579422134675060176569446064174),(195,132503030603822),(196,10469916705),(197,38884340954569406796321739557623160838),(198,109417084888105854285258826),(200,8523382164179311665184),(202,70730425570698807533109262),(204,6752274017134471020570),(205,118761551609970),(207,8670983138369168588914),(209,9150621011633428160558),(210,792727004046802990),(211,9298194909241348546659),(212,8043573125547144667182),(215,66192894918442902714843150),(217,113652235457531251960594505),(218,109417084915129658790273098),(219,120406120915058),(220,1035941174261735538),(221,120960977158258),(223,157232310468630),(224,157232310468622),(225,157232310435854),(226,309521584070644009649404862496),(228,12282405043),(229,12148170899),(230,37783138202541160696905754),(231,15503646766),(232,1085481321059459118),(233,136901479989383),(234,12148170866),(235,563003285842427930),(240,86745962143575041993080858),(242,4237642504136547623886238370229647202535022673),(243,222104838832168),(246,136901479964718),(250,13208413748962376736809),(251,6789226072424991047726),(255,1058466322848104463),(256,911198831170329092483483123760),(257,1040451924137287830),(258,92919940833326),(259,127004935774254),(260,100616723734642),(262,100616522227758),(263,16980091061),(264,127004801294382),(266,123709621198871),(267,12281856078),(268,12685058205),(269,136904701649103),(271,69520872489714884996612142),(272,15772000427),(273,111838108831314865574789138),(274,15771984011),(275,1040451924339040370),(277,76170813119836344769839130),(278,113809185431598),(279,100615649935474),(282,15771983918),(284,6493501639416145510422),(285,13872514559911175979096),(286,9150643533480057020530),(287,98415552807026),(290,454635022699863378487843325290119694991432),(292,12013887643),(293,66194370739048437453832234),(295,2535598341431173753980246311804957),(296,1342097980676988938),(297,12685041819),(298,1342130966025822218),(299,12617924778),(300,1035928528602734689),(301,1044962120431624238),(302,770194710715220015),(303,12617859226),(304,1053936882281431087),(305,11476754478),(306,94019452526638),(307,97317987409966),(308,12617924762),(309,97318255845422),(310,97318121644078),(311,940943845723931660218104897634),(316,7342497225312352008637223834566662),(317,97318256042030),(318,16980091037),(319,113811265773614),(320,103915459821614),(321,111834272426507672301527059),(323,8486331036854419079215),(327,977397681264582702),(329,11946770586),(330,1053968764427460658),(331,936862535235280942),(332,1085494517078237230),(334,8375614537016328380462),(336,26391433527334),(337,8486322022506594091054),(340,8486326530504804843567),(341,819739803905843246),(342,8523413684433464639535),(343,8523413689381266964527),(344,1040428282355720238),(345,12282388594),(346,1058472921126355058),(347,103365905563694),(348,792727003308638254),(352,11946770493),(353,101716235460654),(354,8670987648019867975726),(355,1085496717980573742),(356,824256598612434990),(357,109416420787298211269074986),(358,129203757498414),(359,100617260425262),(360,1085460978416599086),(361,1085481320052777006),(362,61057469068393686743040046),(363,1117019163707097185),(366,12282388627),(368,1062978716487999534),(369,307043890308155370335036063782),(370,124259512238194),(371,12685041835),(372,792726452680319022),(374,1992482575180009390086),(375,8486331036855090610223),(376,103365704048686),(377,16980091053),(378,12684992669),(379,101716369686574),(380,12684976283),(381,124258908299378),(382,1085494518957285422),(383,100616455241842),(384,16443154602),(385,129207382007947),(386,120410080436338),(387,986385086827159598),(388,819754100241612915),(389,623994323983093688972834996238),(391,120960977617043),(393,93468824330354),(394,96766755168302),(395,7505115550092952816780514607906870),(397,96768433111086),(398,12617859219),(400,126456119320623),(402,136904365744242),(403,846777345394131058),(406,1085468126920122414),(409,4612167956919938048017),(410,846777345595457582),(414,1085496713215565870),(417,1697298636805591089158),(418,8670793958046955520046),(420,134153036259442),(424,126455045496879),(431,846769099258085422),(432,1121523315976249390),(433,127008760717358),(434,1040428280677720110),(435,1040450272990650414),(441,75264635128894884081279129),(442,136901614207129),(444,136351858475160),(445,12416622746),(447,12416622762),(448,8633846428353745231919),(449,127558852075566),(450,824256599484874798),(452,8486326530504804917295),(453,828762946817572910),(455,100617327837352),(456,129207314825355),(457,134155586691186),(458,981896331814846620),(459,1918668573440794230794),(460,103366375325810),(461,101167352037490),(462,120410080772243),(463,134154512949362),(464,72846451511323793389076526),(465,136903292002418),(467,8670987648018660163630),(468,129205233991726),(469,1058470168857100334),(471,1058470171138678830),(472,1053962723153567791),(473,43433863675930),(474,129208053096587),(475,828762948294066311),(476,139100369076378),(478,1135031363327942770),(479,1085494515199189038),(480,1040445324785672238),(481,120408469757998),(483,517972787932479526),(488,9150639029324633497699),(492,132503232192558),(494,76171477274750962438660195),(495,1837524727892598790),(497,1121523315976560841),(498,12147990675),(500,1040455770146414638),(507,886401642377635721902182293551),(511,1058446529088340014),(513,1085494515131858990),(514,8523413689381267243055),(515,1040455770548789294),(516,8670663344861400154158),(517,1035941725963640878),(518,1135039063265132590),(520,129758144512046),(521,127008761307337),(522,486447589735653418),(523,136355549880457),(524,1085494518957006894),(526,129202750808110),(527,1058472915756965934),(529,1139511320367743022),(530,1139497026381037614),(531,1085496714423746606),(533,113813144936583),(535,129206375235757),(536,3320540048901900681222),(538,94018043166766),(539,74962256293718159294316590),(541,103366442541170),(544,1040455772629164078),(545,8855477611153214087283),(546,16980091048),(550,79724190720046),(551,846761401334513710),(552,4612231017211802509372),(554,8080601746423671840815),(555,8671005642622873157678),(557,8671005642625155178542),(558,71032435610610043215306798),(559,1058445979601313907),(560,1085458779393286190),(561,95117487751214),(562,1058469619772219438),(563,97316510761006),(564,10537361542),(566,131951059410991),(569,8855419053355559501905),(571,9298276030114297864306),(572,55501069833355360575853292907055546395),(573,2454411749915450809180565459435543),(574,932357283320610930),(575,51513710409124042249651836107134205999),(577,71334740857013389673750668),(579,846763050601955374),(580,616549754395036687796541898776),(586,1837530776011939919),(587,932329245304242222),(588,563003285104230429),(590,9298240006267967594703),(591,103366375071858),(595,93468824289326),(597,129207784521867),(598,9596829722),(602,100616723710066),(603,846776797584769139),(604,129204562903086),(606,9187293785461324038258),(607,12684951709),(608,129205234171950),(610,103366375194738),(611,129203958825006),(612,14765744275),(613,12987016787981905813536),(614,13577348635934797389872),(615,136901547188390),(619,819748601005752435),(620,1135030261802688605),(622,132506923581613),(624,14295916658),(626,120410819158130),(628,1139510772894089331),(629,14698569842),(631,14161174642),(632,120410684416114),(633,981901281160478835),(634,981888084269564047),(636,15167807602),(637,1139539913844285554),(638,136904835522726),(640,307045703955184262902547415072),(641,2072688),(642,420),(644,136354609651826),(645,1288079526508888075),(646,12148097178),(647,1139539910623338610),(648,1135043461982658749),(649,74961665934843113161072789),(650,101167351783538),(651,1342132619454013450),(652,932338592495321134),(653,123709756686493),(654,100617327558790),(656,8670798477591716356242),(659,14698496147),(666,139102919409821),(669,896306371617738378730550288463),(671,1135039063265132683),(673,765703199205359642),(688,111829881506892948152139803),(689,1558296054712647754),(691,1558296054712582170),(693,995415927863992470),(696,103915929870504),(705,7505377983706775189520537713655858),(707,1067473518478934130),(721,113811735560327),(733,1843312),(738,517967289568845853),(742,43433863675926),(749,1585320401323032608),(750,2147663886),(751,8670902068627805093934),(763,129208120270962),(765,15436898419),(766,15705333875),(788,43985767284783),(791,891425031574052344718489616454),(798,123151476981792),(803,1085481319381712967),(809,37783211994024354503131168),(844,7464550728467797728579036809797680),(862,63779392602162),(864,134705409843314),(865,134705409581170),(867,124808731189362),(868,72543592885088743304986653),(869,134155586650226),(871,124258908258418),(881,1103511116020621519),(883,136905641074802),(884,136905640812658),(885,139104664330354),(886,8523377660582100615283),(891,563012083009683516),(904,131957033476273),(906,927841588460568591),(915,66196436765371994835517454),(918,563016481593032760),(924,432),(932,213856219643910),(933,4612194984015260409898),(936,213308745809960),(937,222652312666118),(938,224851335921670),(940,3449143),(941,3481969),(942,3514655),(946,72846340961464289342849070),(950,436892599731879950),(953,3350807),(956,3350811),(959,3383583),(961,10200997911),(964,3547423),(969,1504258905692782599),(972,3186987),(978,6774919089568719059797132448415758),(980,129202213937266),(989,127008761110663),(990,3547447),(991,9298276032309361516649),(998,136355885244595),(1007,9150666051477992169518),(1008,15089954596491553226758),(1010,1139534415481421978),(1013,1058472920655978631),(1014,3514703),(1016,3187027),(1017,1062974317032202355),(1020,3383643),(1022,45338112846334656269336590),(1023,3514715),(1038,3449191),(1039,3481959),(1044,3481963),(1057,3416435),(1058,3449203),(1065,30790016974870),(1072,563016481593065532),(1077,416),(1078,66528238829624),(1079,424),(1080,428),(1082,9298240005716868702286),(1087,1080987069696835665),(1101,8486186851289478258711),(1104,1974396),(1115,79724190687278),(1124,70729761325728686972256298),(1175,124255217016946),(1181,76171182108771461058199608),(1184,9298194903193631940710),(1186,14832836817),(1190,13872496542763753201752),(1191,127008089776263),(1198,1058459725644046478),(1204,14564294809),(1206,1035941174060408946),(1210,66527433523256),(1212,7859263322892843270280),(1213,563003285842821152),(1217,8855473062466563088465),(1218,3099395317540793450536),(1219,2147696662),(1220,9150666051479267827827),(1222,544999334170386520),(1232,71334740879533037279838348),(1236,11142297321521979711530),(1247,1013423728900579470),(1248,1135043461982617785),(1252,116010826260627),(1255,1771099123350495248398),(1256,4612231017211466883163),(1261,1062978720179241074),(1263,103912171069467),(1264,136903090692231),(1266,3514721),(1267,3481935),(1276,1013431426891784399),(1278,120410080493682),(1280,3481903),(1284,2066283055127843782678),(1287,3547439),(1291,3416445),(1292,1121496924475826326),(1293,213310893555784),(1299,1139547610090455154),(1300,9298276030116244635762),(1301,34155733468823776454246414),(1302,3416411),(1303,1058472920119394418),(1304,108203104070562660382826534),(1307,1085496716705276043),(1310,15101272268),(1315,13208413754460270542886),(1316,8634112177563386011744),(1319,1008926173768187931),(1322,63779392733266),(1324,14295441555),(1327,1135030266030686301),(1331,1040445877024571527),(1333,8634058125027579117706),(1334,6494024117452704669832),(1336,8634062630277010899082),(1337,1914056233065988110),(1340,544997684231733304),(1344,1918659564040838266886),(1345,32340684347767820887670790),(1348,13651153631026661179442),(1350,132505379938511),(1353,12987588814957059964960),(1354,14020088509751603503133),(1355,129207784136843),(1357,129207784038539),(1358,1288059731944095769),(1368,3416427),(1369,115462613950599),(1375,68727262249052),(1379,1035943376841785487),(1380,1035943376841785478),(1381,1135043461982617789),(1388,981903480251269235),(1389,13577366650333239574576),(1391,1058469622188712090),(1393,114363102093451),(1395,120410617782426),(1396,123709890978009),(1397,115462613680263),(1399,128658296430691),(1408,120411019985010),(1409,131953543487632),(1410,123709890977992),(1412,1139539913039519898),(1417,12282159242),(1420,124807925784691),(1423,124259109585010),(1425,4612194984014454849553),(1427,563003285842837578),(1429,1099007517198532722),(1434,355814610286411801),(1435,136904366006386),(1437,13356005721448725102666),(1443,517973337956999210),(1446,127007687565462),(1449,1013413832088191132),(1450,29319845736440270149648410),(1451,32039412254177976394006534),(1453,1139539913509298381),(1454,13577312604388663763017),(1456,409871001766641678),(1463,1035941176207073322),(1464,932341891030114350),(1466,563003285641101341),(1467,1058466322848104590),(1470,563003285842886688),(1475,517972787932512298),(1477,14497235079),(1479,114363102478471),(1489,13208413754460270772294),(1490,53332488618016),(1491,97318390079534),(1506,1058466873409683661),(1509,96767426256942),(1511,109412398870107956041179215),(1518,98416425255046),(1521,1288072926284955665),(1523,563013732679901276),(1524,14094090329),(1530,119857237205085),(1538,9298240006267967471818),(1547,14094033031),(1551,15348200029416728420384),(1554,114852565094406983399596124),(1558,136904701657289),(1559,9298276030114096889970),(1560,120411019862130),(1561,1842022277185617926),(1567,4612203994514123972650),(1568,96767157788718),(1574,1053968764359983142),(1580,508960090113040416),(1584,1288072927291637782),(1586,50029926785038),(1587,10268893322),(1588,41210936224587150240700897138117329011),(1592,981898528287678579),(1601,1085496717980852429),(1602,16711885004),(1605,127008090022023),(1606,9335110971468507898056),(1611,138548934877277),(1613,119856365101171),(1620,14094483479),(1621,986403230916870298),(1625,15033663521),(1626,127558852821199),(1631,117108257144966),(1636,96768432914478),(1637,986399382491603098),(1638,12322934001327489499150),(1642,886396504000112935318688727112),(1643,3099404326940413845510),(1648,121510599155912),(1650,3579064711049474424846),(1652,1058460275534053515),(1656,1058460275534569670),(1657,1053962173465305238),(1660,113808983597127),(1663,120406859235442),(1664,981904029939548275),(1665,9298276030116109803634),(1666,127007485812883),(1670,13577920662914648899632),(1678,127008760848519),(1680,93469629595694),(1681,123708346933398),(1694,222657211752454),(1700,130304812982440),(1701,623994323983093688972834766890),(1704,74962256293718160435232903),(1710,10201727009),(1712,34155733468823776722804768),(1720,1288079523354746894),(1721,85221950218374),(1722,69521278336081311319507059),(1724,114363102011527),(1726,1040451924539949206),(1731,9298212975317508284491),(1734,1135011021960126620),(1736,986402131404865678),(1739,13490135175),(1744,1121511768352768114),(1749,1135039063399309484),(1750,127008761307302),(1754,1666447868322136114),(1756,1058473471284396146),(1761,1032495794575179479080858001434),(1762,127008760782983),(1766,1121516714007257202),(1774,113813212414094),(1776,463901001343385614),(1777,995408780903792754),(1778,1135026959375073312),(1779,15033565217),(1782,1085496717980573866),(1783,8892371099300633428145),(1785,131955220553809),(1786,13824811023),(1787,164378196393990),(1791,1058472916428152946),(1794,117108257243250),(1796,950359589014364275),(1799,23575750664013640577925126),(1801,4612167953620597448730),(1806,8634062628074497851506),(1809,70730646877534465519370282),(1814,12322906976431257542726),(1817,8634112154473641828406),(1818,1135037413930401981),(1820,134154512908402),(1823,932356183070220359),(1827,108203325485551235583762470),(1837,1117024664621359272),(1840,108207494967663784778072111),(1846,981901830581215370),(1851,118757658902675),(1861,9298167934925336166493),(1862,58830449360938),(1864,13208765039629923311714),(1865,1035946675645587662),(1874,13356577678601401155626),(1877,1013430327245922507),(1882,2039904),(1884,8634098664021563957402),(1888,981870491076845706),(1889,819740354534367366),(1891,508963386433069073),(1892,927826745054322822),(1900,9150404784419448447030),(1902,13872496542763753201720),(1916,111230030490288337657126959),(1918,9298140883638408863804),(1919,9298276037814301646908),(1926,101167352135827),(1931,101167352037511),(1935,118761148833927),(1937,1013430876934242385),(1943,8265123242997524987979),(1946,12986944727088460570656),(1947,981898530502271091),(1948,1013418777876291607),(1954,106390084321065885076029457),(1957,1135036313881682090),(1962,856711332602670283501880361034),(1963,100616656707630),(1971,14496981139),(1977,9298240006267967193133),(1978,1837537373954220104),(1979,127007485812875),(1985,50032745381907),(2005,1139539912234213546),(2008,534854175943384603354314457224),(2009,1396207697397170198),(2010,34155733468823774910742550),(2012,213858702778378),(2013,299598718729367594470465421318),(2016,8195009592078595304595239553302568),(2017,222654258888719),(2026,413),(2028,136351656902713),(2031,96768164479022),(2041,12322906976431257542670),(2042,856730678146176996341057290266),(2046,287),(2053,1080983767806246939),(2056,8634058125027579355278),(2066,119857237680263),(2067,940906974040123966614305194044),(2068,69291121041790809157195973726378098714),(2078,1116994424628740273),(2080,940910601039015841510602686524),(2082,14496686215),(2083,9298212975316300472413),(2087,1134986279256711183),(2088,12765628837499559862301),(2090,108203104088588605979025455),(2096,623994324019910590635405590667),(2100,53332488683552),(2109,127006882013353),(2110,1040456322586566806),(2112,9150666051479267827862),(2113,1058466323519627465),(2122,481935193277063238),(2135,111225787635561995961163824),(2141,132503030800430),(2151,157240564908046),(2152,15033630753),(2155,1117019166458962054),(2158,1288055334098911249),(2159,9596829718),(2163,113259563843727),(2174,10133700634),(2175,119303521927200),(2182,12987016787981905428497),(2191,157239759601690),(2194,101717107900569),(2197,10134609952),(2198,74962256262181963698995232),(2200,4612194984015663063088),(2205,1062978718434410635),(2206,9298140911124588765262),(2208,113252852039702),(2211,1117025214175568006),(2212,132506587684998),(2216,136903291773078),(2221,7969808679346279465096),(2226,128104447197230),(2235,1058466323519627468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563651 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d1a175c3a504bd 0x464707406f80de 0x35c42b38987009e 0x22a400a89df221a) (w 0x231c47688f117ea 0x3f5440487390f12 0x1c6413e88710ffe 0x2941f68a6a809f)) (q (w 0x102c238804f089e 0xca647c823511ea 0x109413e80d706bd 0x23ba1a6ccb31bce) (w 0x1bc1a680450652 0xbcc10281ee8653 0x143412f800b0a32 0x1bc20583290626))) (q (q (w 0x13c5fa84ca840b 0x13e7ea880904fa 0x14040218f35007d 0x231c47588ed11e2) (w 0x3f5440487390f12 0x1c6407d88710fda 0x1bc022803f91ea 0x49c4c3406f840a)) (q (w 0x244c02980430996 0x24dc46a912d120e 0x1e2440487ed00de 0x1ce47ea8871015a) (w 0x8d41028719008a 0x23d2037c8ef0002 0x32cc47c804f809e 0x1bc12f804504fa)))) (q (q (q (w 0x29403b406f91de 0x1de189850d0016 0x1d1a093c22d0915 0x8d46a5406f80de) (w 0x8d404d42058486 0x17bc7488a6a8137 0x1e240e0822b0102 0x102c437881f0e72)) (q (w 0x13e408984348653 0x5644c38111069b 0x8d4037836f8bf2 0x30a04dc0010136) (w 0xbc2b382970afe 0x2c581831f0402 0xc7425b82bb0a32 0x1ffc26083a704ae))) (q (q (w 0x3f54438804f106e 0x196433188f90816 0x17ec20686610836 0x99c07640c382b2) (w 0xc7415b85190016 0x80647c840b009e 0x804479832911e9 0x1bc0ac80450186)) (q (w 0x3432061c09b11f2 0xbc24682018922 0xaec11f8519014a 0x20dc2608257063a) (w 0x23e42058fd5009e 0x1d1c04d80c3008a 0x146405280ec852f 0x3b612b831d047e))))) (q (q (q (q (w 0xa5c076804f0e8d 0x23e420580450186 0x55a04dc0010136 0x20a412182350182) (w 0x30604d804510de 0x322061ca970589 0x2046ba8d21000a 0x1e244c381c10222)) (q (w 0x13c18e80c98e72 0x14c1418278809f 0xf4448989870236 0x13c49b88d5120e) (w 0x1e240ac8719015a 0x20a443887ed0e72 0x304282884510de 0x1bc04d85fb0186))) (q (q (w 0x17ec0618157008a 0x13e04d806f008a 0x11447c803f0e8d 0xfe000804f0136) (w 0x23ba027c11308ad 0xaac162403f807e 0xf462c406f8186 0x202439c87890936)) (q (w 0xf643887ed1faa 0x10c204dc73b007d 0x36c08d84a90932 0x8b40e085dd1102) (w 0x15420d821f0102 0x17bc61f8b3b0486 0x2444486890f122a 0x20a439c87891196)))) (q (q (q (w 0x1562fd840d10de 0x30fc37b82750685 0x14a42688b2716ae 0x2df42c284a10a62) (w 0x44408d88fb12f6 0x5ac0b384710bba 0x383c2af910c8183 0x24cc2f780131d1a)) (q (w 0xd0210fcfd51012 0x106c0fe8b271462 0x1244252848b012e 0xa8c121821f12f6) (w 0x6f453583d707da 0x102c23880c10102 0x3f5440487390f7a 0x17ec206886f103e))) (q (q (w 0x25e02a816b02ce 0x35e40058f6704d1 0x12444c18531074a 0x25ec5be85850e4a) (w 0x217c491892b0cca 0x49c43c40c19faa 0x25ec7a2841b0922 0x234471988d71676)) (q (w 0x202420580c1012e 0x103443788291faa 0x18ba04bc0550bf6 0x3ee40b480c19046) (w 0x1d241eb80c0824f 0x1774040801314d6 0x25ec5be83fd024e 0x234c0868939125a)))))) (q (q (q (q (q (w 0x59c0b58097124a 0x207c20584710df6 0x1542fd840d10de 0x25c0eb88fa812f) (w 0x3dc8a8409780aa 0x44c08b800b114a 0x6fc0eb811111ae 0x1e2402a809702b2)) (q (w 0x26c01f80450e72 0x20402740558816 0x1e24088804f8382 0x11a204bc739130e) (w 0xb32060cec1083a 0x56404b410d805e 0x154205823500ee 0xb41478b8a812f))) (q (q (w 0x2cdc27c834d0016 0xf52093c5f90816 0x57c2968cf30906 0xbd4385802d0d16) (w 0x1b3c58f81a1033a 0x24bc12981810d96 0x49c192807701da 0x102c02a80970bf2)) (q (w 0xfe04d803f008a 0x94202acf8304f1 0x2d741398a1b0f32 0x30fc33291310b1a) (w 0x243c06684cb00a6 0x1e2447e8911121a 0x3f5441b88090e72 0x388a04bc8710fda)))) (q (q (q (w 0x188c66a40cd90ea 0x9d418c86d9072e 0x240c8208abf0bde 0xf4250890110ea) (w 0x3f5442f85fb081a 0x16144bd886f103e 0x434296412782d6 0xfc0ae410da08a)) (q (w 0x26201fc0450136 0x6fc0e181590102 0x23bc000803e8137 0x14ac2428098807f) (w 0x158c2b384d102b2 0x1fe404d81110836 0x14c4432885f0f12 0x1b4c2c286530e3e))) (q (q (w 0x198433188ed11f6 0x23e439e85fb0cb2 0x447c22b4167846a 0x2a089c11303c2) (w 0x23ec08980ef083a 0x8d4205807702b2 0xfc0b388ed0e7a 0x23bc01f8741008a)) (q (w 0x44c0e88de68227 0x1ba089c235007e 0x11ec04d406f8bf6 0x25ec29c87890926) (w 0x1cf46f288eb0e72 0x1cf447d88ed11f2 0x11401f8113118e 0x26e01f874111de))))) (q (q (q (q (w 0xb4445b84690811 0x26c6598de70116 0x11411a811300de 0x1cf401f406f807e) (w 0x19b433589848117 0x7d416f85390a66 0xe447d8de5168e 0x207c47888f315de)) (q (w 0x19b41cb409b90de 0x7d416f89d10106 0xe447d887d0136 0x207c47888f315de) (w 0x3cc06988ed10de 0x1bc045803f11f2 0x125a041c8c7008a 0x379429e889309f2))) (q (q (w 0x22c20585f911f2 0x1d04041804500de 0x34c6f388ef007e 0x20e037803f01e6) (w 0x60c067850b0fc1 0x231c47588ed0072 0x1ce43c488fb11f2 0x1140458fd51012)) (q (w 0x30ca04dc06f0106 0x60c0e680cf0a16 0x231c47588ed11e6 0x1ce43c488fb11f2) (w 0x22c04d8fd51012 0x23bc0378083008a 0x361c2f7805480df 0x21bc414892b1266)))) (q (q (q (w 0x20e39c87890a16 0x401f874100dd 0x1be0b182d6807f 0x1bc162800505ad) (w 0x319404084c680df 0x22e2fd840d088a 0x22c1968d491e19 0x11a412b8cb3115e)) (q (w 0xebc1a2851d0016 0x104411a803f02c6 0x22e022890b0bf6 0xb140618a9b0131) (w 0x1142fd806f0116 0x39b41d0406f807e 0xd3c1cf83231382 0xcf40058ec101ee))) (q (q (w 0x11c481284450e8e 0x12d41ff83990412 0x8d403782170566 0xfa037c03f008a) (w 0xb6c2c1408b8346 0x187c07f82cf0a62 0x244c4868c590bde 0x2114437881f11fa)) (q (w 0x26e00188f50a0a 0x33e2968d010a5d 0x17bc5d183d701fe 0x1c47a886f103e) (w 0x126c12240d38006 0x240407a84210996 0x1fb440480fb01a6 0x34e7ea88f510e2))))))) (q (q (q (q (q (q (w 0xf44210805300a9 0x1ce43c480d3120e 0x21bc41488710fda 0x26c001800d11ea) (w 0x15638c80ad00a7 0x26e48190470995 0x3f54404805500a6 0xe3a029c00111ea)) (q (w 0x1416781a92176 0x14c47c825900ea 0x22c037803f008a 0x24c1ed8b6080a7) (w 0x47c1850b04f2 0x24645248f2f11fe 0x20a402989171216 0x22c39c886f0f12))) (q (q (w 0x2b2a029c04500de 0x4a4005849f0846 0xe4c2388b1f059e 0x17e402982170566) (w 0x1032029c03f00de 0x23cc02ac73b0e82 0x4c0c5406f8bf6 0x4441e385dd07ae)) (q (w 0xdac267834f03e2 0x8b423181ef071e 0x21f2009c1ed0162 0x3f5440488fb1e8a) (w 0x23d4476873b0026 0x23c403785fb00aa 0x1be11684628027 0x14c00087410025)))) (q (q (q (w 0x4e4778045007e 0x1d603981d30869 0x22e0f782f305e1 0x49a049c0971229) (w 0x21d406681d716ba 0x25e7ea88371212 0x2f3c84a83db0105 0x20a42f780970936)) (q (w 0x202404d809310de 0xf411540839faa 0x1cec04980831202 0x154009804511ea) (w 0x9e2041c0530bf6 0x24e21085ef0f26 0x20e02987410105 0x1fb4414850b0125))) (q (q (w 0x21c47c1886f0eba 0x242c48c8f2f11fe 0x4c0008083122e 0x14c02285fb00aa) (w 0x202c6e188ec8027 0x5641d28a5f0996 0xe6410488fb1152 0x85c11a873b0972)) (q (w 0x1563a088f50566 0xe9452f9029183d 0x12d41cc820902b2 0xbec09484d100ea) (w 0x11402a85f9144e 0x23d410b84710566 0xfc02980130e82 0x11a404f404591de))))) (q (q (q (q (w 0x1148688cb30592 0x14c0f680130566 0x44ac2954013807e 0x27e458283e1091a) (w 0x13b429384c91d56 0xe201fc4350026 0xa4c16d8e090fca 0x284009803f0a1a)) (q (w 0x2e1c4a088f4807f 0x21bc41488f30c9e 0x90c20d873f0e8a 0x1c05284d71b22) (w 0xfe00980a1007e 0x8d421a84ed14e1 0x1cfc3a28efe808b 0x29c407c8269074a))) (q (q (w 0xfc1558235086a 0x382428d40538026 0x12dc14983ab16a6 0x4c02981850a1a) (w 0x69a029c03f0bf6 0x9a416d824b1512 0x23cc09f8eff074a 0x1cfc3a28505108a)) (q (w 0x90c11a8a7109a2 0xfc029800709ae 0x12a01fc0130556 0x13942bb40538e7e) (w 0xe4420440558b36 0x2ba45c58a290bf2 0x15427581bb0fca 0x2b2c36540558026)))) (q (q (q (w 0xfe01f805480eb 0x1cfc041c7450819 0x1cfc00940938bf6 0x26e0688268812f) (w 0x24c04b81730126 0x27e00987450026 0x3bfa056c7450025 0xb5446440b185d6)) (q (w 0x3ce27c843481a7 0x3d611a85f9013e 0x3d405283ed2021 0x235a07ac235007e) (w 0x1d2069c8cb01a6 0xa479c40ff85ce 0x4c62082e90472 0xd7c13482db01a6))) (q (q (w 0x23d468184e101fe 0x3cc13184490486 0x8d42fc809701ea 0x23ea069c03f013e) (w 0x23d447c88f1215e 0xaec4798fd5106e 0x1d1411a809701a6 0x32a411c40d38026)) (q (w 0xb8434883cf07e6 0x9c46384090816 0x26416d845b0636 0xa4c39f840d0d8e) (w 0x9e04f801301a6 0x15340ed8e930bd5 0x10460b8ac7025a 0x9c1338d8d0a32)))))) (q (q (q (q (q (w 0x26439f840d0d8e 0xa4c189803f0026 0x9e04f80d304be 0xd0a03bc40b00ed) (w 0x10542668f8304e6 0x142c00a86650842 0x23c447d88f311d6 0x1d747ea883711da)) (q (w 0x1dc46388f510e2 0xfc00980270e7e 0x1d1404f80d311f2 0x3a446940278026) (w 0x4f4295403f91a2 0x4443c1854d07da 0x1cfc01f8077930e 0x4c0bd8435014a))) (q (q (w 0x8d4121802702b2 0xfb473b8434813f 0x4443c18a6b0a9a 0x4c0e089870102) (w 0x21c43ae826302b2 0x25c1218235007e 0x4c3a28027013e 0x221c61f8884813f)) (q (w 0x2e2a069d04f1112 0xd40ef8fb112f2 0x4443c1854d01a6 0x1d740e0898717c6) (w 0x1cfc01f80cd10e2 0x5ec21a8745007f 0x90c0ac801302f2 0x33611a809f004e)))) (q (q (q (w 0x33443788290595 0x27e1218235013e 0x17ec18380971e95 0x234472388d2819b) (w 0x348403b81f1119e 0x1d740e080810546 0x1d14437881f10e2 0x3340ac801311f2)) (q (w 0x234a03bc027013e 0x235446888d708a2 0x64c54e80fc81a7 0x9d413b80d3032e) (w 0x1343a483430ede 0x12dc186800b007e 0x261c141801101a2 0x5f40ac80130382))) (q (q (w 0x1d747ea877b02f6 0x1dc282884510e2 0x25c454809f019a 0x4c3a2802702f2) (w 0xfe04980128023 0x29ac017c02f1a41 0x136256840b0546 0x27c0138159007e)) (q (w 0x3dc064403f8022 0x5644c381110a52 0x231c4c387830a9a 0x27c01381590026) (w 0xc6a008c011007e 0x13a01fc2370462 0x102c01380c102b2 0x2c0c1e4404f8142))))) (q (q (q (q (w 0x13e7fe804e80ef 0x13c013801106dd 0x4402980128127 0x564026804f0bf2) (w 0x136049804f004e 0x44013817d0229 0xae4060896c809f 0x602049c2351796)) (q (w 0x11a402f80c112da 0x1ea4166409f88ae 0x3f643c18a0903e2 0x107408688c70a9a) (w 0x9c0ac8013013e 0x13e027804d0022 0x8600e80210599 0x4402785f900a5))) (q (q (w 0x456c61740538026 0x348c0ed80230e7e 0x261c08887830a9a 0x13e40c08435118e) (w 0x17e4124826302b2 0x9c02780530022 0x1d412b40238026 0xbe017848680eb)) (q (w 0xfcc0a9903d1991 0x94c0179025021e 0x348c702807503aa 0x20439f88c70f06) (w 0x4c4c381c10222 0x9c0ac88710eba 0x13e402680530046 0x46008804f0bf2)))) (q (q (q (w 0x1cc21a80d703dd 0x4600080108047 0x20438a8fb30349 0x9e39c87bd0bba) (w 0x4600987430021 0x23ea017c7430025 0x23ac47688a91c26 0xb0c1a5404d91e6)) (q (w 0x83c76081ef1eae 0x20c11a825704fa 0x14741a282570522 0x85c2fd8411075e) (w 0x4c23284710142 0x1472027c2350022 0x26425c84b50286 0x8d4008801308ca))) (q (q (w 0x5ec0be800a80a7 0x4400984650107 0x43f40fb409f80a6 0x624049828905ee) (w 0x30c2fd84690732 0x440098465013e 0x14c0ac804f046a 0xe9439f8efe809f)) (q (w 0x58c009833500a7 0x13c0088471042e 0x24e05680130e86 0xb6c35f83dd0d79) (w 0x1cfc53882cf09a2 0x21140098263008a 0x27e00880550a0a 0xa4c16d873f0071)))))))) (q (q (q (q (q (q (q (w 0x24c0098055013e 0xec1c54039809e 0x326c167812b0392 0x10d201dc011041a) (w 0x1cc01c803b0262 0x3fa01dc01104c6 0xec15984c5163e 0x25c02785f90022)) (q (w 0x25c0ab84b48077 0x13c04980390076 0x1d1400987430022 0x3c3400540398026) (w 0x4ec498403b859e 0x3dc5f4893a80ab 0xec21a8357068e 0x98c00882cf070a))) (q (q (w 0x90c02a80390492 0xee04b804f11ea 0xec23b892f0015 0x13c2fc8011012e) (w 0x4c3a2803904c6 0x2c1008ae28077 0x440b182b90576 0x25c1608efe80ab)) (q (w 0xe2049c03b009e 0x3f5441b803b00aa 0x156008809305ba 0x66428e817d1ae9) (w 0xec0ac89870222 0x24c02a803905ba 0x1d201cc0010022 0x25c01c82b3163e)))) (q (q (q (w 0xec02785f90022 0x21f2008c0130e8a 0xbc00840139646 0xbe2fe89890023) (w 0x17f44c440398972 0x1cfc25c809a8077 0x1cac2778e38809f 0x23ca02ac2690e8e)) (q (w 0x21bc41480759d4a 0x12e42f682430127 0x15439f88f50a12 0x4401c87df086a) (w 0x15604484348073 0x12e404bc5fd0022 0x10dc04081948137 0x6c0f78207008a))) (q (q (w 0x98c03980110772 0xe404d80070bfa 0x12e41d28eff0972 0x12e4029409b84d2) (w 0x1d2c47640538136 0x26e47988eb11f6 0x1d1a029c05304d1 0x14c0278cb30036)) (q (w 0x459405588ea8037 0x10d401183f104b6 0x21c43f68e1d09de 0x1cac71c84b904c6) (w 0x1d1c1dc81ef04d2 0x44039801b0072 0x2242f680928073 0x13c4538404f91ea))))) (q (q (q (q (w 0x14242f6807480a7 0x20a447a804f086a 0x1cfc25c824310de 0xa4c00d80390022) (w 0x4411a803a8037 0x13e11a80968073 0xf5c47587a5015d 0x81c21b861b0102)) (q (w 0x3e40e58a7103de 0x98c0398011009e 0x8d443887ed0bfa 0x23d4538809a8127) (w 0xe4049804f01f2 0x8d400d82630486 0xfc483d8c40809f 0x13c11f835f0176))) (q (q (w 0x6c008826305ce 0x78c0a680d8809f 0xb0c01f826d0e7e 0x4413e808b0562) (w 0x3c4075850d0752 0xfe00d804f09ae 0x2d32045c16111d9 0x135c078850d1c12)) (q (w 0xa2483e831a8127 0x143470483a903de 0xfc20684d701e2 0xfe008801b009e) (w 0x2a401f826d0561 0xaac26b80070126 0x13c00d80110132 0x7ba049c02f007f)))) (q (q (q (w 0x2c404bc4e90a1a 0x439a01fc03f009e 0xac41848d2104da 0x24c01f81eb040e) (w 0xfe027801b0022 0x46408d83430135 0x27f401388c711ea 0x9c400d80bf05b6)) (q (w 0x18c18a804705e6 0x844005827f094e 0xa2418980110636 0x9e01f804f04be) (w 0x20439f84250329 0x18c75c82070a32 0xac483d80290016 0xfa405f84a70626))) (q (q (w 0x6c0ea802703de 0x24e0278011007e 0x23d4475801311f5 0xaec136809311e6) (w 0x7bc10382b10a32 0x75418980bf004e 0x44027803f0036 0x338426440138002)) (q (w 0x6e03684130a4e 0x8d42fe8441086a 0x99480840278022 0xfe11a83eb1b5a) (w 0x4401382350bfa 0x3f7c3089010804f 0xd8c21a404f846a 0x8d42fe80110127)))))) (q (q (q (q (q (w 0x9c1318a7109da 0x3bf447c4027846a 0xe9401382190133 0x1cf417e81ef04d2) (w 0x4400982350bfa 0x22c026402780e6 0x106421a408b9152 0x17f417e81ef0396)) (q (w 0x9c03980110026 0x41f41634027846a 0x3e407881ef084e 0xefc25c850d09ae) (w 0x27e01380110026 0x17f40c2801b09ad 0x7bc17a80988037 0x25c12f850d074a))) (q (q (w 0x23ba00dc01b077e 0x21f447688eb0666 0x4a04bc8f311f6 0x27c01380110036) (w 0x1b42888e388037 0x113c11f873d09de 0x4400d80b7086a 0xa62013c2630026)) (q (w 0x387204cc4030052 0x6c11a802704c6 0x1aa403d89a0813f 0xe0c23086330d3e) (w 0x13bc27084350422 0x4410c832b1c72 0x1d9203dc26300e6 0x38d41bc86b1017a)))) (q (q (q (w 0x38e456583d314b2 0x264054843509de 0x7bc20186352176 0x4439e804100f6) (w 0x6c13480730026 0x27c11a82630892 0x2641af4027804e 0x98c00882e7047e)) (q (w 0x9e009801b004e 0x8fc13f81770329 0xc6c4ed81890422 0xf64040829105ea) (w 0x143414984a703de 0x1d1401383bf04be 0x4e00880130036 0x17f4008817b00a9))) (q (q (w 0x261a00dc2350026 0x1b240578205042a 0x22a42948531118e 0x10d4077817101ee) (w 0x4c0ac801106c6 0x6c11a80390bfa 0x5ec049401b8002 0x17f40098011004f)) (q (w 0x1cf400d4039846a 0x17f401f801080ab 0x12201fc039046a 0x3dc52f852921fe) (w 0xd8c21a80ef02e2 0x4c0ac80110e8a 0xe400d82350bfa 0x10d201cc055007e))))) (q (q (q (q (w 0x379c0b8818706ca 0x6c01c87451966 0x10d200dc0130022 0x4c3ef80399a0a) (w 0x2dc01c403f8022 0xe60088013007e 0x6dc1c191651cb5 0xfe0bd84351862)) (q (w 0x15600d80110026 0x4440e080810061 0x1ee43889870eba 0x8441c183f1082e) (w 0x14c436480ae8127 0x3bc07b88a90a52 0x5640498435090e 0x4401c801305f2))) (q (q (w 0x4202ac0550036 0x90c47a809b007e 0x6c01c82350026 0x1aac14e403f80aa) (w 0x10d420c81b70706 0x6c01f801302f6 0xd5c4ba40558022 0x23e460b86c1065e)) (q (w 0xd9c14e85310a26 0x7bc30e86330d56 0x121c20c80990706 0x4c12482f900e6) (w 0x4400d803f0e8a 0x8d40098159009a 0x15401f873d0072 0xfac2ef401b8002)))) (q (q (q (w 0x123a01cc0111a0a 0x13d41ca85191632 0x1da01fc3a7063a 0x17c83040558512) (w 0xf0415c800b0512 0xf0401c40778022 0xe600d80130022 0xb62049c0830025)) (q (w 0x4c18384e920f6 0x8446908029083e 0x26604980110036 0x26402a8b03096d) (w 0x5e41838093083e 0x15600d80130022 0xac41368ec9098d 0x210c6da852e8127))) (q (q (w 0x2c644c3886b0222 0x95c27a82db059a 0x17b40ac84450133 0x24c23480550186) (w 0x44009801b0072 0x3bc07b852e8127 0x14bc2a68ec28137 0x1a441e984f315b2)) (q (w 0xae40c082890fe6 0x1d1c2a18b190136 0x11a401c80c302b2 0x24c02a80130036) (w 0x6c0ac84690132 0xe402a80c30bda 0xa403d40398026 0xe410880211a42))))))) (q (q (q (q (q (q (w 0x6c00981590022 0x5f4044800a8043 0x17f4009801102f6 0x8401740398042) (w 0x23bc82888ec805f 0x22a443887ff11d6 0x23cc18e800b02ea 0x1cfc1f481ef041e)) (q (w 0x13a400885fd06c6 0xbc01c801b0026 0x12fc02640558042 0xd8c234804c80f7) (w 0x4c0ac8011009b 0x8401780390bfa 0xcf4005402180aa 0x4c1e080111a0a))) (q (q (w 0xbe008801b0042 0x348401486ab04b5 0xc1c00582110073 0x84009817b02fa) (w 0x2a202ac0110036 0x2c64690831b030e 0x11a419e81810136 0x4c01780550186)) (q (w 0x3482017c01b0042 0x15401782110fd6 0xae2017c0110036 0x4c008801b1a0a) (w 0x440108def0113 0x82049c02f0bfa 0x24c02a804d0e7a 0x564008802f0bfa)))) (q (q (q (w 0x1d1a010c0010026 0x1b2c1078613137e 0x57c0ea830104ae 0xbe037822d1a42) (w 0x3b407b872b1c71 0x20c7bb823f0016 0x8405f801b0782 0x2d4a026c0130022)) (q (w 0x2c0c7bb80ed0512 0x20c02687470112 0x4c1e08469005e 0x4401080bf0036) (w 0x24bc309809a805f 0x8400d831b0572 0x1ea026c0130022 0x7bc0ea8257041e))) (q (q (w 0x6c026826d174e 0x4c0ac8083005e 0x1560088021017e 0x3b0c1f385510a49) (w 0x1f34375814b07aa 0xcc020846f0e6e 0x95c146828b0e7e 0x81c0f78281072a)) (q (w 0x3b240268b031a42 0x20c234802f00aa 0x6c01080130022 0x4c23480830116) (w 0x840178011017e 0x1561088542805f 0x6c0098159005e 0x1c440aa402f8022))))) (q (q (q (q (w 0x2c0c83d861906ee 0x94014801d1aba 0xae41088d21116e 0x71c0c4817108d2) (w 0x840088013005e 0x3d2c15c401d8036 0x960088dff0bee 0xf041698d050015)) (q (w 0x4c00d8011003a 0x2c1e18096805f 0x7541808e3901ee 0x1340c3806b03de) (w 0x1cf40128745077e 0x6c0108011003a 0xae2010c02f0026 0x4400382110072))) (q (q (w 0x4c00d801d0042 0x18f2009c011039e 0x12441ea84e71d16 0x994027848d1bba) (w 0x1d0c1dc86150c36 0xd840f781cb07ca 0x4400983e300e6 0x10d41f582350bfa)) (q (w 0x98c022401b8022 0x58400f401d8036 0x2e9436484730a62 0x7452f801f840a) (w 0x1d0c1f288a90036 0x7bc21a81cb0772 0x4c11a85fd06c2 0x2d200dc0730022)))) (q (q (q (w 0x44009801b04d6 0x38b4233887e803b 0x1a6449689051222 0x3f5410287ed106e) (w 0x8611a82bb10e2 0xf5c00e80450e86 0x9ec30b861b0c3a 0x10d40e583b90036)) (q (w 0x17f41b081ef04c6 0x1cc0088013046a 0x17f41b180108037 0xf94659401d846a) (w 0x17f41b081ef0e86 0x4c0398011046a 0x6e00e84350036 0x6c11a85fd004d))) (q (q (w 0xf5c010401d8022 0x101c30b861b0c3a 0x17f439d82110882 0x341400f4021846a) (w 0x10d423488a914be 0x1d0c39d801d0042 0x7600980110036 0xd40848d1d0299)) (q (w 0x43446f3846906ea 0x1d0c00e81c71966 0x17f41b081ef0036 0x4c008823500e6) (w 0x3c47048d7c8037 0x4428684d70526 0x110c096401d8036 0xbd412f401f8dda)))))) (q (q (q (q (q (w 0x861f5807f03de 0x17f41f484bf04bd 0x440108012804b 0x41a447740218036) (w 0x86c0368a5f0a62 0x8400880130e76 0x8600d850d003a 0x117c26b845d03dd)) (q (w 0x7400d8011004a 0x2c6429740258042 0x38245ee8d8d0636 0x103425c83a90556) (w 0x9400d80130e76 0x293c01e900a804f 0x20418581c1204e 0xe9482081ef0502))) (q (q (w 0x3f5442f88710eba 0xbe009873b14be 0x17f41f4802504be 0x84013801b0022) (w 0x1d0c009401d803a 0x7600d850d003a 0x1da00fcd05003d 0x4c39d803f1a0a)) (q (w 0x20c234801b0022 0x17f400f4021803a 0x7400880830042 0x2c6404d80ce803f) (w 0x4440e08081059a 0x56443889870eba 0x11ca010c73b081a 0x3fd40248ba503ae)))) (q (q (q (w 0x1d0c43887ff14be 0x20c234802102b2 0x4c39d801d003e 0x2c0c14484b6803b) (w 0x22dc014807f05b2 0x7e1088d210636 0x6c00f80010039 0x1fa00dc0110026)) (q (w 0x76008801307d6 0x9047ef80b90359 0x39c04b826d00f2 0x1c2c373852907aa) (w 0x13bc1f38e391b42 0x1fc3a1873b1bc6 0x440098639040e 0xf2400e80530892))) (q (q (w 0x1cec21a844f047e 0x7bc131801b017e 0xfc4008801300e6 0x4c03981ef00fe) (w 0x378c237401d8022 0xb0c3618717190a 0x12fc34583610c72 0x18c12f873b05ea)) (q (w 0x1d0c226803300ae 0x129c149823f0146 0x1b1c616401f8022 0x440cd852507aa) (w 0x2cdc1ea4021990a 0x11bc010861307ce 0xa4418d80111bc6 0xcc00f83c91b1a))))) (q (q (q (q (w 0x28c226806300ae 0x4c3a1873b047e 0x129c12f8293017e 0x8600d8011003a) (w 0xa418d807f0ae1 0x97c25380210422 0x760088013003a 0x3dc1a4870b0a51)) (q (w 0x4c17c843501de 0x7bc03f83f10036 0x74008801300e6 0x9617a84868043) (w 0xf046828d730169 0x8400e80110026 0x17c1038d20804f 0xf2412b823f03de))) (q (q (w 0x5f404b40298022 0x2e9c14482f10016 0xada019c0130e76 0x7a40198307005e) (w 0x1d0c39d84690052 0x7400880bf0026 0x15400d80270042 0x4400e81590042)) (q (w 0x19342f68360803b 0x7c012824303de 0x8c690401f8022 0x440038211116e) (w 0x84234801e8043 0x23d4332886f1052 0x6246f388f311f6 0x4c3a1873b003a)))) (q (q (q (w 0x76008801b017e 0xb401880c51605 0xfbc0528b7114ce 0x1d447a401f8422) (w 0x90c05f886f1052 0x17b4008873b0a1a 0x6c009801d064a 0x23b45aa88ee8043)) (q (w 0x348430787170a62 0x20c02f84d906fe 0x1d0c39d84bd086a 0x134437483250022) (w 0x8e1d180f702b2 0x1cec3a1817902b9 0xe8c0108023003e 0x6c0088013003a))) (q (q (w 0x7c2758180803f 0x8407b8023000a 0x6c009801d0746 0x434410c8372800b) (w 0x75437480050312 0x4c00d8743003a 0x440e780130e82 0x24cc3df9054800b)) (q (w 0x214a008c8d71256 0x14143ac833b1136 0x2dbc0ff8de08027 0x6e00288f1118e) (w 0x1714057401d8486 0x1413e88ed1152 0x25a47ec8012803f 0x3d9c56488c716b6))))))))) (q (q (q (q (q (q (q (q (w 0x3c416d85fb000a 0x9a41848e09000e 0x2dba003c01d003e 0x90c1798261001e) (w 0xc3c573856a8027 0xc2470480f1073a 0xb2a009c01304d2 0x6ac659401d8166)) (q (w 0x984142801d038e 0x9a418480eb0012 0x2ac4009801f0e7e 0x90c002800710d6) (w 0x17ec24e8b6e800f 0x1945404009800a 0x3b741fc835b02d2 0x23452382bd131a))) (q (q (w 0x7e44d486d3002a 0x231c47d88ed1bc2 0x3f5442888f111f2 0x23d4437881f1402) (w 0x4009cb6f08e2 0x8840f7821d0012 0x23c2004c243000a 0x23cc47a8011187e)) (q (w 0x14004886f103e 0x702003c0070486 0x33e434b400981c2 0x187c0fc80810c12) (w 0x23c447c88c71bc2 0x21bc40f8fd5106e 0x2dbc32c866311ea 0x2600485dc8023)))) (q (q (q (w 0xa6c32c866300f9 0x191447888c70012 0x3f5441b88710eba 0x1c00285fb0022) (w 0x231c1fb88f2800f 0x21bc40f88f111f2 0x4002800711ea 0x1222008c73b000f)) (q (w 0xb7c19d835706b2 0xa8415f82bd03ce 0x560fc85050eb2 0x541218f7304a9) (w 0x106c7c18fc30f3a 0x12744ae88ed180a 0x21f40408df5011a 0x17ec4788ec70012))) (q (q (w 0x56438875d0c8a 0x1fd4111401d918e 0x2a0c3aa853b05be 0x5b4141811b02d2) (w 0xf1c3108623049a 0x398457781f9187e 0x207c47888fb11e6 0x2ac4463801f90de)) (q (w 0x23d400e886b1086 0x400380050022 0xb7c36b8294800f 0x5b4141811b1506) (w 0x7e431383c705c6 0x23e446388f31cc2 0x2114437881f11e2 0x1cf400340118a0a))))) (q (q (q (q (w 0x21c43ae8008803b 0x23b40eb88ee8013 0x2a010c1bd0e8a 0x10ac0388a59146e) (w 0xcfa011cfd910fa 0x320c5bb80230042 0x191400480870102 0x14282875903f2)) (q (w 0x23ec2fd80071bea 0x143228009003a 0xcea010c8c711e2 0x79a011c2df06b6) (w 0x91c2f7875303ea 0x24141811b049a 0x21bc40f85dd1bc2 0x1d640fc8023108a))) (q (q (w 0x34f426d40258a0a 0x18b441188250fe2 0x1c1435e84f70802 0x7cc19b83390e5a) (w 0x46c3698fd510a2 0xd741148704804f 0x8c15282a71506 0x191c6264023804e)) (q (w 0x2040438df510fa 0x23c447c81f9004a 0x11640714025800a 0xbb418888610e42) (w 0x641e3402981ca 0x704034802903f6 0x217c438875d0bba 0x6cc28288450d76)))) (q (q (q (w 0x3f54428886f103e 0xc447ba88608053 0x1d141768755119a 0x3940148091011a) (w 0x3b6446886bb0366 0xc5c46b8e3311aa 0x207c4228025119e 0x3f54437850510a2)) (q (w 0x7400380050042 0x862688a54803b 0x400387410039 0x2d6c2158fd8800f) (w 0x72c5b7800b0676 0xee4121822505b6 0x1d6400385fb0a1a 0x23c400281f90a0a))) (q (q (w 0xafc47a401d8e76 0x4a016c1f30542 0x143412180050036 0x5447a4013800e) (w 0x1434121802d0026 0x231c0028007003a 0x561fd81688027 0x4638c873b0021)) (q (w 0x14144228829003d 0x231c00888f510de 0xa82008c0050026 0x29cc437401383f2) (w 0x1446fb8254803b 0xb63a08010803f 0x9d423f8f831f75 0x1b4c5bb872111da)))))) (q (q (q (q (q (w 0x3f5442f88f91bea 0x14143ac886f1402 0x2404680910102 0x14009864511f6) (w 0x196433086630836 0x4e00280130486 0x23b43a281c511dd 0x23ec34988f90036)) (q (w 0x4401680130536 0x242fd8007061a 0x1cf4002864511e2 0x92003c8c70022) (w 0x231c00380110e82 0x32fc03840078002 0x21f4449895d0856 0x45c86e8a970023))) (q (q (w 0x1d740e08081130e 0x37d4002815910e2 0x1c0ac85fb0382 0x231c00288710eba) (w 0x415400a83c68027 0x7e4437881f11e6 0xecc0e0808d11e2 0x1ce43c48159130e)) (q (w 0x231c0098007000a 0x4e05a8988800f 0x37d400380810bfa 0xaba00ac73d000a) (w 0x4e00280131b8a 0x106c2bf857911d9 0x33342658c590086 0x23ac47a873f11de)))) (q (q (q (w 0x21c43f68fd51012 0x1ce43c481c102b2 0x5439e85fd0026 0x89432e4015800e) (w 0x2c24101401b887e 0x3f0416f8750804b 0x1252016c2bf057a 0xce434d86bf09a6)) (q (w 0xb400e82a50a2e 0x1d5440b879d0be2 0x23b42858d3d1f72 0x21140ac8893004a) (w 0x1e2408881190236 0xecc59a8837141e 0x3f5439c85dd0a0a 0x23ac32285ff000a))) (q (q (w 0x5447c873d11ea 0x1cec0028df5000e 0x33c4257825c805b 0x25a409b8c9b1f56) (w 0x1406c88ef010a 0xfac00a814f0e76 0x56016800700da 0x231a016c5cd0009)) (q (w 0x89489d4015802a 0x10bc00585791b56 0x253c101810b0866 0xecc44981590aa6) (w 0x17744758111022e 0x1d0c0ae402f800a 0x51c477402f805e 0xf3c2198adf1996))))) (q (q (q (q (w 0x23ac47a88930406 0x45c0e0815911f6 0x1ce42ee87890222 0x82018c007002a) (w 0x153440b85290be2 0x23b40ae86d31a7a 0x70447d88f91126 0x1e2408881170236)) (q (w 0x17fc01887390bba 0x1c00a802f0c8a 0xa9c139801e8043 0x9c507801f854a) (w 0x450439c80db0236 0x23e447d88eb0766 0x1a4c32285ff000a 0x1c00a80210e82))) (q (q (w 0x3ad2010c0051bea 0x14b41eb86290936 0x1447a88930aa6 0x23ac2ee8111022e) (w 0x97a013c0051bea 0x764017c1b10702 0xe942bf818f1152 0x224c77c8eff184a)) (q (w 0x56447c88f311ea 0x3f5442f883711f6 0x1d740e085dd022e 0x37d4475800510e2) (w 0x840028015004e 0x23cc3698022804f 0x3f5442887bd11f2 0x46c08c8739141e)))) (q (q (q (w 0x1d0434985ff11f6 0x1d742ee80050382 0x1c0138df510e2 0x860108005002a) (w 0x134435f8339003d 0x7040098b4d0bda 0x211408881190236 0x14142ee875d141e)) (q (w 0x191400288710e72 0x4e2fe8012803f 0x21406c401f803e 0x1c010814f016a) (w 0x8400f80238102 0x1c0108013000e 0x25a436988a28027 0x2a342f68cf114aa))) (q (q (w 0x4e42688507055e 0x1b43a08b4d18e2 0x44408b813307d6 0x8400980050bba) (w 0x4e0118007002a 0x36b465a82330809 0x8400985fd002b 0x1e4638005000e)) (q (w 0x2c265857f0605 0x13b424d8c8b0282 0xfd41ef40138e4e 0x94454855902b6) (w 0x6420d81590a6a 0x3ed45158d6119ca 0x137c00985310a3e 0x17fc002849b0e4e))))))) (q (q (q (q (q (q (w 0x31a40a840138e76 0x1474109812b1916 0x254009401f85ba 0x23d447588ef000a) (w 0x11e44764013800e 0x31645d2875d0fda 0x23ac24d8871020a 0x23d4009800711de)) (q (w 0x126c06585cc8027 0x97c1488daa8043 0xc0c0be82250036 0x84c27e81508037) (w 0x2c0bd84548047 0x1d1c00d80050046 0x4c0ae80070026 0x82c11081ee8027))) (q (q (w 0xd3c1aa829306f6 0x1aec2f6853e8037 0x211400d82db003e 0x1b4c282811102b2) (w 0x23ac47c9141020a 0x1d0c39f800511f6 0x23ba009c0070026 0x1447a88eb0042)) (q (w 0x552011c73f003f 0xd4c449835103be 0x3b742988357026a 0x1b4c0818111129a) (w 0x23ac6fa88f92282 0x214447888f511f6 0x7c3a180231faa 0x4e0098005000e)))) (q (q (q (w 0xba012c743003d 0x15fc0c788a903ba 0x23ec77f8c25074a 0x3f540ac885f0046) (w 0x23cc47c83b30206 0x4c00288eb1bea 0x2952009c025003e 0x4c47a401f8052)) (q (w 0x35f2011c7410027 0x6c16d8a8909a2 0x2114088815911da 0x14142e683b3038a) (w 0x191447788f911f6 0x96002873d0d26 0x379421085850ff9 0xa9a013c8fb11da))) (q (q (w 0x5c54a80c70c92 0x11c3aa816f0032 0x9c2ad83b10016 0x217c43887ed0f76) (w 0xecc06d81111faa 0x25439c8a0f0b9a 0x1b4c3bc88fb11e6 0x23bc47c88fb0306)) (q (w 0x9443889e50bfa 0x1c009873d0046 0x5e0098745000a 0x6606e80df0d79) (w 0x47200bc01711d5 0xd5c3b9886d0a7a 0x23bc00683b70306 0xcc426e87452292))))) (q (q (q (q (w 0x23e436980190bf6 0x279447585cd0222 0x2bbc00f400d90e2 0x2284369800d11e6) (w 0xcc46fa88f111f2 0x5c0028013000e 0x44402c400d8046 0x23bc39d89e10bba)) (q (w 0x20405a40138e86 0x2a009c013002f 0x17ec29f80198642 0x1cec3a080050026) (w 0x4e003800d13c2 0x44410d805911dd 0x5e00b89e10bba 0x9bc16d856111d9))) (q (q (w 0x70408881590552 0x217c438875d0bba 0x2ac428288451faa 0x38fc56d401f90d6) (w 0x20414f829b189a 0x2bbc20d8c3f003e 0x23d400b81b511e2 0x3f5441b89e1000a)) (q (w 0x23cc47d886b1562 0x1c00680130e82 0xb6c6da40138e76 0x420400d8b4d0bda) (w 0x211408881c102b2 0x21c428285dd0eba 0x5e00680070026 0x1c00b80810291)))) (q (q (q (w 0x4c006803b001a 0x6e21e84aa802f 0x6c00cc0190009 0x323424e40238bf6) (w 0x3c7c79b84df2106 0x8e2fd80231566 0x63403a829f003d 0x23bc723873f11f6)) (q (w 0x23cc47888f515de 0x2ac4282881d11f2 0x8c002800310d6 0x1c0068013002e) (w 0x7c41ab8f168007 0x23c447a8e4714f2 0x3c7c29888f911e6 0x141440e80230006))) (q (q (w 0x4c003800d002e 0x71409988ec8007 0x1a4c47c88fb11de 0x5e3a2873d0c8a) (w 0x187447c823b11f5 0x1cf40368cb50a62 0x3f5442880170bfa 0x5e00680030026)) (q (w 0x6478f91771e6d 0x17ec64185fb0036 0xc003800d002e 0x168c0b983888033) (w 0x3c39e800b0256 0x3cdc8a3401b8642 0x5c00180050036 0x64003800d0026)))))) (q (q (q (q (q (w 0x1e1b884ce8007 0x72001c0010005 0x34746a8400d88da 0x17dc27d85090016) (w 0x8ba009c0030e7a 0x31840e0811102b2 0x2540018217000a 0x5e0018217000a)) (q (w 0xdc39c40199ffa 0x7ba00fc1170037 0x82c19581011bda 0x27241cd843b0a42) (w 0x17dc5178393077a 0x822011c0030566 0x7c41e482a70486 0xe6c21d81eb03d2))) (q (q (w 0x960028003050e 0x23ac46381170059 0x62013c0011126 0x5fa013c0270002) (w 0x224c46388ef022e 0x14c41f58471042e 0xa6001802700da 0x224c463801f11e1)) (q (w 0x9c2388217000a 0x3840eb401f8006 0x28f486f8ddc805b 0x45c03683eb0052) (w 0xc2388217118e 0x400f80271126 0x16140f2897a803f 0x217c41b80031bca)))) (q (q (q (w 0x23cc33288ed1faa 0x254393402791f6 0xbe3b681208053 0x6e001801b0009) (w 0xb940158391047d 0xc600185f709d6 0x13ac08583910015 0xce001801f1b9a)) (q (w 0x7c01acc671601 0xde00184eb0722 0xdc4b485a71789 0x1d1c00f800309d6) (w 0x37d44e740338066 0x7ac32086b10576 0x2f1471c89450df2 0x25a40ac82430492))) (q (q (w 0x33fc7028587011e 0x2c0928b8b1b2e 0x7c00184eb0372 0x141da87410e7a) (w 0x38e201bc0330062 0x1394371865d0492 0x12cc54686a31956 0x3c182800b171e)) (q (w 0xc01980370872 0xac27c800a8067 0xc03380030bee 0x33a400840378e76) (w 0x25ec24884a9014e 0x59447a88fb11da 0x7c097800311de 0x4601b873b0066))))) (q (q (q (q (w 0x5447580210009 0x17dc00288ef11ea 0x7e403040378006 0x231c47788f911e2) (w 0xdc00286450006 0x6a008c7190022 0x23c447688fb005a 0xb600288c711de)) (q (w 0x191401b88f50022 0x35447840118066 0xc10b88ef11f2 0x1dfc40487850eb6) (w 0x145412c4037802e 0xc49b891b224a 0x1cec0098037003e 0x4432287190a1e))) (q (q (w 0x8241e440138006 0xbbc29081eb03d2 0x1c08f8123064e 0x7c0028a1906e2) (w 0x1d1c01180030566 0x22003c0110026 0x1cf400340119bea 0x231c00888f08027)) (q (w 0xde3a080068023 0x23fc484913d0e3d 0x1ed44f38a17018e 0x36e40f883410f72) (w 0x7bc16d86630c6a 0x1b3c4ed841b0da2 0x8942558b2b047a 0xab400583d70a46)))) (q (q (q (w 0x16c01584f90222 0xc2fb84dd000a 0xdc00980070066 0x142fb8015118e) (w 0x191401640158006 0x4e00a80130066 0x12d4104902521ad 0xdb41b481ef0442)) (q (w 0x2543c28a01004a 0xcc00f8005002e 0x1cf40118741042e 0x1e00980070006) (w 0x240888081033d 0x231c47880110036 0xd2004c645000a 0xed400f80030a9a))) (q (q (w 0x22008c031000e 0x1c0018011056a 0x23aa003c0010032 0xc6f98df5035e) (w 0x1d0400f805d000a 0x13fc127400991de 0x2f9c37b83fd0942 0x23ec64b8b750932)) (q (w 0x1bec00188f50e76 0x1d04454800711e6 0x5e4083801a8023 0x23bc00488f10022) (w 0xa400240098006 0x2600488c68023 0x37d447581410bb5 0x7c2a9805d1be6)))))))) (q (q (w 0x23b447d8585000a 0x1d0439d800911de 0x23d401388f08027 0x4c37d873b11de) (w 0x263a080070012 0x140c8802111d5 0x4e47788f50006 0x1e44ef81d91ea9)) (q (w 0x7045fa855d0abe 0x25a404090691526 0x23ac03680850a62 0x23b4477801f0042) (w 0x1d747ea880911ea 0x21ac516800510e2 0xac7190026 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,33),(1,115),(2,46),(3,235),(4,136904231534624),(6,1080943078560579598),(7,14698537099),(8,8080619722335448588320),(9,1080990919196106784),(10,1139542662624051232),(12,1499168),(13,56628540080150),(14,26391433527310),(15,152),(23,7139707791294703840146739945463822),(32,121510666289266),(37,76171477274748770261057650),(54,15503917263),(69,1135035763589234844),(78,15503843417),(125,544997683828957216),(131,120406858940439),(178,9298239996920775581728),(196,10469916705),(235,563003285842427930),(260,100616723734642),(267,12281856078),(275,1040451924339040370),(383,100616455241842),(461,101167352037490),(574,932357283320610930),(629,14698569842),(636,15167807602),(640,307045703955184262902547415072),(641,2072688),(642,420),(733,1843312),(942,3514655),(1038,3449191),(1079,424),(1080,428),(1204,14564294809),(1267,3481935),(1280,3481903),(1293,213310893555784),(1315,13208413754460270542886),(1334,6494024117452704669832),(1397,115462613680263),(1417,12282159242),(1587,10268893322),(1643,3099404326940413845510),(1681,123708346933398),(1778,1135026959375073312),(1786,13824811023),(1937,1013430876934242385),(2012,213858702778378),(2026,413),(2041,12322906976431257542670),(2151,157240564908046),(2208,113252852039702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2563651 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x23bc0b2809d1bc9 0x4502009c0150026 0x20246fa88eb005e 0x1cf400940159faa) (w 0x37d486781068027 0x21c43ae80032282 0x89c4b44017800a 0x7c001801700da)) (q (w 0x23e400a88ec802f 0x24002802191de 0x37944774023802e 0x8c0368531004b) (w 0x4e4638013002e 0xc27580110a05 0x319c575800a8023 0x23bc00888eb001e))) (q (q (w 0x13e400184eb003e 0x4c00385f90006 0x1c2fc80030096 0x335a005c0090026) (w 0x140407d8a470a66 0x1cf423e88f50896 0x11c440e81110236 0x7e400a85050036)) (q (w 0x23bc47c88f111da 0x4c002801f0006 0x231c38c800b0012 0x5ac7dc8a1a801f) (w 0x44423e81d70896 0x8400d85330a72 0x23ec47888ed004a 0x7c00188ef11f2)))) (q (q (q (w 0x3c0048013000a 0x400c88c70016 0x5145368b128013 0x7c415d82ff0736) (w 0xc00282a7003a 0x21bc5008243003e 0x3e39f80088017 0x3c8a008c7430011)) (q (w 0x1040458ff303b6 0x153403688eb1bea 0x23b4004801f0006 0x1c479886f13ce) (w 0x1e00b800f000a 0x348c1eb8a470b75 0x23e40fc801b0222 0x7c00288c711e2))) (q (w 0x1c0088505103a 0x64000c0010012 0x4005800c800f 0x1d141048243000a) (w 0x25400381c70312 0x40018217000a 0x12 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h59 h61 h79 h95 h96 h97 h107 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3966 u32 32) u79 79) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2563651 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3741,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z941 u17 17),(R u34 Z1813 34),Z2598⟩,⟨⟨Z300,Z3908,Z300,Z300⟩,(R u82 Z1103 82),Z1988,Z2788⟩,⟨⟨Z488,Z4108,Z488,Z488⟩,Z1274,(R u34 Z2134 34),Z3091⟩,⟨(R Z666 u79 79),Z1452,Z2330,Z3462⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3792,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z972 18),Z1866,Z2653⟩,⟨⟨Z336,Z3937,Z336,Z336⟩,(R (R Z1151 u31 31) u55 55),Z2025,Z2898⟩,⟨⟨(R u107 Z542 107),Z4140,(R u107 Z542 107),(R u107 Z542 107)⟩,(R u82 Z1323 82),(R u107 Z2205 107),(R (R Z3199 u61 61) u64 64)⟩,⟨Z707,(R Z1498 u125 125),Z2359,Z3536⟩⟩,⟨⟨⟨Z187,Z3832,Z187,Z187⟩,Z1021,(R Z1899 u97 97),(R Z2697 u114 114)⟩,⟨⟨Z392,Z4025,Z392,Z392⟩,Z1192,Z2055,Z2946⟩,⟨Z595,(R (R Z1367 u31 31) u59 59),(R Z2247 u43 43),(R u128 (R u127 Z3295 127) 128)⟩,⟨(R (R u15 Z748 15) u31 31),Z1546,Z2381,Z3589⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1059,(R u98 Z1938 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u1 Z423 1),Z4059,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1242,(R u107 Z2093 107),(R Z2990 u50 50)⟩,⟨(R u15 Z622 15),Z1410,Z2294,Z3341⟩,⟨(R (R Z826 u79 79) u96 96),(R u107 Z1777 107),(R u128 Z2473 128),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,Z951,(R u98 Z1828 98),(R (R Z2619 u55 55) u59 59)⟩,⟨⟨(R u15 Z309 15),Z3914,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u82 Z1113 82),(R Z2006 u111 111),(R Z2800 u114 114)⟩,⟨⟨Z497,Z4113,Z497,Z497⟩,(R Z1285 u81 81),(R u98 Z2148 98),(R (R Z3096 u59 59) u64 64)⟩,⟨Z674,(R (R Z1469 u31 31) u61 61),Z2335,Z3467⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3806,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z983 18),(R Z1875 u33 33),Z2664⟩,⟨⟨(R Z348 u79 79),(R (R Z3946 u32 32) u96 96),(R Z348 u79 79),(R Z348 u79 79)⟩,Z1156,Z2031,(R u128 Z2902 128)⟩,⟨⟨(R u107 Z554 107),Z4156,(R u107 Z554 107),(R u107 Z554 107)⟩,(R u82 Z1331 82),(R (R (R u107 Z2219 107) u111 111) u123 123),(R u128 Z3215 128)⟩,⟨Z717,Z1507,Z2364,Z3543⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3842,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1037,(R Z1904 u97 97),Z2710⟩,⟨⟨Z400,Z4038,Z400,Z400⟩,Z1214,Z2059,(R (R Z2959 u123 123) u125 125)⟩,⟨Z606,Z1381,(R u107 Z2254 107),Z3317⟩,⟨(R u15 Z778 15),(R Z1552 u96 96),(R u63 Z2396 63),Z3595⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3881,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1069,(R u98 Z1948 98),Z2757⟩,⟨⟨(R u65 Z437 65),Z4064,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1251,Z2100,Z2995⟩,⟨(R u15 Z632 15),Z1423,(R Z2302 u61 61),Z3385⟩,⟨(R u82 Z906 82),(R u107 Z1781 107),(R u128 Z2481 128),Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3763,(R u1 Z99 1),(R u1 Z99 1)⟩,Z962,(R u98 Z1838 98),Z2630⟩,⟨⟨(R u15 Z317 15),Z3924,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u82 Z1120 82),Z2011,(R Z2805 u114 114)⟩,⟨⟨Z512,Z4129,Z512,Z512⟩,(R u18 Z1293 18),(R u98 Z2157 98),(R u128 Z3114 128)⟩,⟨Z687,Z1478,Z2343,Z3495⟩⟩,⟨⟨⟨Z139,Z3816,Z139,Z139⟩,(R u82 Z999 82),Z1882,Z2678⟩,⟨⟨Z353,Z3955,Z353,Z353⟩,(R Z1176 u95 95),Z2042,(R Z2908 u119 119)⟩,⟨⟨Z571,Z4160,Z571,Z571⟩,Z1341,Z2223,(R u128 Z3219 128)⟩,⟨Z721,Z1519,Z2371,Z3560⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3858,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1044 u17 17),(R u34 Z1911 34),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z404,Z4045,Z404,Z404⟩,Z1227,Z2064,Z2965⟩,⟨Z614,(R Z1391 u123 123),(R u107 Z2258 107),Z3323⟩,⟨(R u15 Z784 15),(R u98 Z1736 98),Z2446,Z3632⟩⟩,⟨⟨⟨Z276,Z3885,Z276,Z276⟩,Z1076,Z1958,Z2768⟩,⟨⟨(R u65 Z446 65),(R (R Z4073 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1260 u17 17),Z2109,Z3007⟩,⟨Z650,Z1430,Z2320,Z3427⟩,⟨Z917,(R u107 Z1792 107),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3774,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z967 u81 81),Z1850,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z329,Z3931,Z329,Z329⟩,Z1130,Z2017,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u15 Z524 15),Z4136,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u18 Z1306 18),(R u98 Z2163 98),Z3177⟩,⟨Z701,(R Z1494 u95 95),Z2354,Z3517⟩⟩,⟨⟨⟨Z174,Z3828,Z174,Z174⟩,(R u82 Z1009 82),Z1892,Z2682⟩,⟨⟨Z384,Z3959,Z384,Z384⟩,(R (R Z1181 u95 95) u119 119),Z2046,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z588,Z4164,Z588,Z588⟩,Z1355,Z2240,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u15 Z726 15),Z1534,Z2377,Z3577⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3864,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1052,(R u34 Z1922 34),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u1 Z411 1),(R (R Z4050 u32 32) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1234 u96 96),Z2083,Z2971⟩,⟨Z618,Z1397,Z2275,Z3333⟩,⟨Z814,Z1752,(R Z2456 u64 64),Z3641⟩⟩,⟨⟨⟨Z288,Z3901,Z288,Z288⟩,(R u18 Z1083 18),(R Z1979 u55 55),Z2781⟩,⟨⟨(R u65 Z452 65),(R (R Z4077 u32 32) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1267,(R u34 Z2122 34),(R Z3017 u114 114)⟩,⟨Z654,(R Z1443 u96 96),(R (R Z2326 u111 111) u125 125),Z3449⟩,⟨Z935,(R u34 Z1801 34),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3745,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z948,(R u34 Z1814 34),Z2604⟩,⟨⟨(R u15 Z302 15),Z3909,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u82 Z1107 82),Z1991,Z2789⟩,⟨⟨Z489,Z4109,Z489,Z489⟩,Z1277,(R u34 Z2135 34),(R (R Z3092 u59 59) u64 64)⟩,⟨(R Z667 u79 79),Z1453,Z2331,Z3463⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3793,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z973 18),Z1867,Z2654⟩,⟨⟨Z342,Z3938,Z342,Z342⟩,(R (R Z1153 u31 31) u55 55),Z2026,(R u128 Z2899 128)⟩,⟨⟨Z546,Z4153,Z546,Z546⟩,(R u82 Z1325 82),(R u107 Z2211 107),(R (R Z3200 u61 61) u64 64)⟩,⟨Z713,(R (R Z1499 u95 95) u125 125),Z2361,Z3538⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3835,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1023,(R Z1900 u97 97),(R Z2699 u114 114)⟩,⟨⟨Z395,Z4033,Z395,Z395⟩,(R Z1203 u32 32),Z2056,Z2947⟩,⟨Z598,Z1369,(R u107 Z2250 107),(R u128 (R u127 Z3296 127) 128)⟩,⟨(R (R u15 Z749 15) u31 31),(R Z1548 u96 96),(R u63 Z2385 63),Z3591⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3875,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1063,(R u98 Z1942 98),Z2753⟩,⟨⟨(R u1 Z424 1),Z4060,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1245,(R u107 Z2094 107),(R Z2991 u50 50)⟩,⟨Z628,Z1414,(R Z2297 u61 61),Z3352⟩,⟨(R (R Z827 u79 79) u96 96),Z1778,(R u128 Z2475 128),Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3759,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z952,(R u98 Z1829 98),(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z310,Z3916,Z310,Z310⟩,(R u82 Z1114 82),(R (R Z2008 u111 111) u119 119),(R Z2801 u114 114)⟩,⟨⟨Z498,Z4124,Z498,Z498⟩,(R Z1286 u81 81),(R u98 Z2151 98),(R u128 Z3109 128)⟩,⟨Z675,(R (R Z1470 u31 31) u61 61),Z2339,Z3488⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3809,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z985 18),(R Z1877 u33 33),Z2665⟩,⟨⟨(R Z350 u79 79),Z3949,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1158,Z2039,(R u128 Z2903 128)⟩,⟨⟨(R u107 Z558 107),Z4157,(R u107 Z558 107),(R u107 Z558 107)⟩,(R u82 Z1332 82),(R (R u107 Z2220 107) u123 123),(R u128 Z3216 128)⟩,⟨Z718,Z1508,Z2365,Z3547⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3848,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1038,Z1905,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z401,Z4040,Z401,Z401⟩,Z1215,Z2061,(R (R Z2960 u123 123) u125 125)⟩,⟨Z607,(R Z1388 u95 95),(R u107 Z2255 107),Z3318⟩,⟨(R u15 Z779 15),(R u34 Z1719 34),(R u63 (R u15 Z2398 15) 63),Z3596⟩⟩,⟨⟨⟨Z244,Z3882,Z244,Z244⟩,(R Z1070 u81 81),(R u98 Z1949 98),Z2761⟩,⟨⟨(R u65 Z440 65),(R (R Z4067 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1254,(R u107 Z2102 107),Z2997⟩,⟨(R u15 Z633 15),Z1424,Z2307,Z3397⟩,⟨(R u82 Z907 82),(R u107 Z1789 107),(R Z2483 u111 111),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3764,(R u1 Z100 1),(R u1 Z100 1)⟩,Z963,(R u98 Z1839 98),Z2636⟩,⟨⟨(R u15 Z318 15),(R (R Z3925 u32 32) u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,(R u82 Z1121 82),Z2013,Z2859⟩,⟨⟨(R u15 Z513 15),Z4131,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u18 Z1297 18),(R u98 Z2158 98),(R u128 Z3115 128)⟩,⟨Z692,Z1479,Z2344,Z3496⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3817,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1000 82),Z1886,Z2679⟩,⟨⟨Z363,Z3956,Z363,Z363⟩,(R (R Z1177 u95 95) u119 119),Z2043,Z2912⟩,⟨⟨Z574,Z4161,Z574,Z574⟩,Z1343,Z2235,Z3222⟩,⟨Z722,Z1520,Z2374,Z3572⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3860,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1046 u17 17),(R u34 Z1916 34),Z2736⟩,⟨⟨Z405,Z4046,Z405,Z405⟩,(R Z1230 u96 96),Z2070,Z2966⟩,⟨Z615,(R (R Z1392 u95 95) u123 123),(R u107 Z2259 107),Z3325⟩,⟨(R u15 Z786 15),(R u98 Z1739 98),Z2448,Z3633⟩⟩,⟨⟨⟨Z277,Z3886,Z277,Z277⟩,(R u18 Z1077 18),Z1959,(R Z2776 u50 50)⟩,⟨⟨(R u65 Z447 65),(R (R Z4074 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1262,(R Z2115 u97 97),(R Z3013 u114 114)⟩,⟨Z651,Z1436,(R (R Z2323 u111 111) u125 125),Z3430⟩,⟨Z922,(R Z1795 u97 97),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3784,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z969 u81 81),Z1852,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z330,Z3934,Z330,Z330⟩,Z1132,Z2019,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u15 Z529 15),Z4137,(R u15 Z529 15),(R u15 Z529 15)⟩,(R u82 Z1316 82),Z2166,Z3194⟩,⟨Z703,(R (R Z1495 u95 95) u125 125),Z2356,Z3521⟩⟩,⟨⟨⟨Z176,Z3829,Z176,Z176⟩,(R u82 Z1010 82),Z1893,Z2692⟩,⟨⟨Z385,Z3960,Z385,Z385⟩,Z1182,Z2047,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z590,Z4165,Z590,Z590⟩,(R (R Z1363 u31 31) u59 59),Z2241,(R u128 (R u127 Z3291 127) 128)⟩,⟨(R u15 Z729 15),Z1535,Z2378,Z3578⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3866,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1053,(R u98 Z1932 98),(R Z2749 u119 119)⟩,⟨⟨(R u1 Z417 1),Z4053,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1235,(R (R Z2086 u33 33) u43 43),Z2977⟩,⟨(R u15 Z619 15),Z1398,Z2276,Z3335⟩,⟨Z816,Z1765,(R Z2458 u64 64),Z3642⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3902,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u18 Z1087 18),(R Z1982 u55 55),Z2782⟩,⟨⟨Z455,(R (R Z4078 u32 32) u96 96),Z455,Z455⟩,Z1268,(R u34 Z2125 34),Z3071⟩,⟨Z663,(R Z1445 u96 96),(R Z2327 u125 125),Z3451⟩,⟨Z936,(R u34 Z1802 34),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3749,(R u65 Z24 65),(R u65 Z24 65)⟩,Z949,(R u98 Z1826 98),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨(R u15 Z305 15),Z3912,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u82 Z1108 82),Z1997,Z2793⟩,⟨⟨Z492,Z4110,Z492,Z492⟩,Z1280,(R u34 Z2137 34),(R (R Z3093 u59 59) u64 64)⟩,⟨(R Z668 u79 79),Z1455,Z2332,Z3464⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3799,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z974 18),Z1868,Z2655⟩,⟨⟨Z345,Z3939,Z345,Z345⟩,(R (R Z1154 u31 31) u55 55),Z2028,(R u128 Z2900 128)⟩,⟨⟨(R u107 Z547 107),Z4154,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u82 Z1328 82),(R (R (R u107 Z2217 107) u111 111) u123 123),(R (R Z3201 u61 61) u64 64)⟩,⟨Z715,Z1500,Z2362,Z3540⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3837,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1025,(R Z1901 u97 97),Z2700⟩,⟨⟨Z398,Z4034,Z398,Z398⟩,Z1211,Z2057,Z2948⟩,⟨Z599,Z1370,(R u107 Z2252 107),(R u128 (R u127 Z3298 127) 128)⟩,⟨(R (R u15 Z750 15) u31 31),(R Z1549 u96 96),(R u63 Z2390 63),Z3593⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3879,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1064,(R u98 Z1943 98),Z2755⟩,⟨⟨(R u1 Z426 1),Z4061,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1247,Z2096,Z2992⟩,⟨(R u15 Z630 15),(R Z1415 u32 32),(R Z2299 u61 61),Z3380⟩,⟨(R (R Z828 u79 79) u96 96),Z1779,(R u128 Z2477 128),Z3680⟩⟩⟩,⟨⟨⟨⟨Z88,Z3760,Z88,Z88⟩,Z960,(R u98 Z1836 98),Z2623⟩,⟨⟨(R u15 Z314 15),Z3917,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u82 Z1115 82),(R (R Z2009 u111 111) u119 119),(R Z2802 u114 114)⟩,⟨⟨(R Z509 u66 66),Z4127,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1288,(R u98 Z2152 98),(R u128 Z3110 128)⟩,⟨Z680,(R (R Z1471 u31 31) u61 61),Z2341,Z3489⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z997 82),Z1880,(R Z2670 u50 50)⟩,⟨⟨(R Z351 u79 79),Z3951,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1161,Z2040,Z2904⟩,⟨⟨(R Z559 u79 79),Z4158,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u82 Z1334 82),(R (R (R u107 Z2221 107) u111 111) u123 123),(R u128 Z3217 128)⟩,⟨Z719,Z1509,Z2368,Z3553⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3849,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1039,(R u34 Z1906 34),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z402,Z4041,Z402,Z402⟩,Z1218,Z2062,(R (R Z2961 u123 123) u125 125)⟩,⟨Z612,(R (R Z1389 u95 95) u123 123),(R u107 Z2256 107),Z3319⟩,⟨(R u15 Z781 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 (R u15 Z2402 15) 63),Z3613⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3883,(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1072 u81 81),(R u98 Z1950 98),Z2762⟩,⟨⟨(R u65 Z441 65),(R (R Z4069 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1256 u17 17),(R u107 Z2103 107),Z2998⟩,⟨(R u15 Z634 15),Z1428,Z2309,Z3399⟩,⟨(R u82 Z910 82),(R u107 Z1790 107),Z2488,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3765,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z964 u81 81),(R u98 Z1840 98),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨(R u15 Z320 15),Z3928,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1126,Z2014,Z2872⟩,⟨⟨(R u15 Z517 15),Z4132,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u18 Z1299 18),(R u98 Z2160 98),Z3117⟩,⟨Z694,Z1481,Z2345,Z3500⟩⟩,⟨⟨⟨Z172,Z3823,Z172,Z172⟩,(R u82 Z1007 82),Z1887,Z2680⟩,⟨⟨Z377,Z3957,Z377,Z377⟩,(R (R Z1179 u95 95) u119 119),Z2044,Z2922⟩,⟨⟨Z575,Z4162,Z575,Z575⟩,Z1344,Z2236,Z3223⟩,⟨Z723,Z1532,Z2375,Z3574⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3861,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1048 u17 17),(R u34 Z1917 34),Z2745⟩,⟨⟨Z406,Z4048,Z406,Z406⟩,(R Z1232 u96 96),Z2071,Z2968⟩,⟨Z616,(R (R Z1393 u95 95) u123 123),Z2262,Z3327⟩,⟨Z792,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2450,Z3635⟩⟩,⟨⟨⟨Z282,Z3895,Z282,Z282⟩,(R u18 Z1081 18),Z1962,(R Z2778 u50 50)⟩,⟨⟨(R u65 Z449 65),(R (R Z4075 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1264,Z2117,(R Z3015 u114 114)⟩,⟨Z652,Z1440,(R Z2324 u111 111),Z3439⟩,⟨Z926,Z1799,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3787,(R u65 Z115 65),(R u65 Z115 65)⟩,Z970,Z1854,Z2647⟩,⟨⟨Z332,Z3935,Z332,Z332⟩,Z1135,Z2020,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R Z536 u43 43),Z4138,(R Z536 u43 43),(R Z536 u43 43)⟩,(R u82 Z1319 82),(R u107 Z2198 107),Z3195⟩,⟨Z705,(R (R Z1496 u95 95) u125 125),Z2357,Z3524⟩⟩,⟨⟨⟨Z184,Z3830,Z184,Z184⟩,(R u82 Z1011 82),Z1894,Z2693⟩,⟨⟨Z386,Z4017,Z386,Z386⟩,Z1186,Z2052,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z592,Z4167,Z592,Z592⟩,(R (R Z1364 u31 31) u59 59),Z2242,(R u128 (R u127 Z3292 127) 128)⟩,⟨(R u15 Z735 15),Z1536,Z2379,Z3579⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3868,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1057,(R u98 Z1936 98),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u1 Z420 1),Z4055,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1236,(R (R Z2088 u33 33) u43 43),Z2978⟩,⟨(R u15 Z620 15),Z1403,Z2283,Z3337⟩,⟨Z818,(R (R Z1768 u33 33) u43 43),(R Z2459 u64 64),Z3644⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z3903 u32 32) u96 96),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1089 18),(R Z1983 u55 55),Z2783⟩,⟨⟨(R Z483 u2 2),Z4104,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1271,(R u34 Z2128 34),Z3085⟩,⟨Z664,(R Z1446 u96 96),(R (R Z2328 u111 111) u125 125),Z3456⟩,⟨Z937,(R u34 Z1810 34),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,Z950,(R u98 Z1827 98),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨(R u15 Z308 15),Z3913,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u82 Z1109 82),(R (R Z2005 u111 111) u119 119),Z2795⟩,⟨⟨Z495,Z4112,Z495,Z495⟩,(R Z1282 u81 81),(R u98 Z2145 98),(R (R Z3094 u59 59) u64 64)⟩,⟨(R Z670 u79 79),Z1464,Z2333,Z3465⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3803,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z981 18),Z1872,Z2656⟩,⟨⟨(R Z347 u79 79),Z3945,(R Z347 u79 79),(R Z347 u79 79)⟩,(R (R Z1155 u31 31) u55 55),Z2029,Z2901⟩,⟨⟨(R u107 Z548 107),Z4155,(R u107 Z548 107),(R u107 Z548 107)⟩,(R u82 Z1329 82),(R (R u107 Z2218 107) u111 111),(R u128 Z3214 128)⟩,⟨Z716,Z1506,Z2363,Z3542⟩⟩,⟨⟨⟨Z194,Z3840,Z194,Z194⟩,Z1027,(R Z1903 u97 97),Z2706⟩,⟨⟨Z399,(R (R Z4035 u32 32) u96 96),Z399,Z399⟩,Z1212,Z2058,Z2958⟩,⟨Z600,Z1375,(R u107 Z2253 107),(R u128 (R Z3316 u96 96) 128)⟩,⟨Z777,(R Z1550 u96 96),(R u63 (R u15 Z2392 15) 63),Z3594⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3880,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1065,(R u98 Z1944 98),Z2756⟩,⟨⟨(R u65 Z434 65),Z4063,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1248,Z2097,Z2994⟩,⟨(R u15 Z631 15),(R Z1420 u32 32),(R Z2300 u61 61),Z3382⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u107 Z1780 107),(R u128 Z2478 128),Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3762,(R u1 Z91 1),(R u1 Z91 1)⟩,Z961,(R u98 Z1837 98),Z2624⟩,⟨⟨(R u15 Z315 15),Z3918,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u82 Z1119 82),(R (R Z2010 u111 111) u119 119),(R Z2804 u114 114)⟩,⟨⟨(R Z510 u66 66),Z4128,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1290 18),(R u98 Z2154 98),Z3113⟩,⟨Z681,(R (R Z1473 u31 31) u61 61),Z2342,Z3491⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z998 82),Z1881,(R Z2673 u50 50)⟩,⟨⟨(R Z352 u79 79),Z3952,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1167,Z2041,(R u128 Z2905 128)⟩,⟨⟨Z565,Z4159,Z565,Z565⟩,Z1337,(R (R (R u107 Z2222 107) u111 111) u123 123),(R u128 Z3218 128)⟩,⟨Z720,Z1510,Z2370,Z3559⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3854,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1043,(R u34 Z1910 34),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z403,Z4044,Z403,Z403⟩,Z1224,Z2063,(R (R Z2964 u123 123) u125 125)⟩,⟨Z613,(R (R Z1390 u95 95) u123 123),(R u107 Z2257 107),Z3321⟩,⟨(R u15 Z782 15),(R u98 Z1735 98),Z2435,Z3620⟩⟩,⟨⟨⟨Z275,Z3884,Z275,Z275⟩,(R Z1074 u81 81),Z1955,Z2767⟩,⟨⟨(R u65 Z443 65),(R (R Z4070 u32 32) u96 96),(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1259 u17 17),(R u107 Z2106 107),Z3001⟩,⟨Z643,Z1429,Z2311,Z3412⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1791,Z2499,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3773,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z966 u81 81),(R u98 Z1841 98),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z323,Z3930,Z323,Z323⟩,Z1129,Z2016,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u15 Z518 15),Z4135,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u18 Z1303 18),(R u98 Z2161 98),(R Z3121 u123 123)⟩,⟨Z695,Z1490,Z2351,Z3506⟩⟩,⟨⟨⟨Z173,Z3826,Z173,Z173⟩,(R u82 Z1008 82),Z1888,Z2681⟩,⟨⟨Z378,Z3958,Z378,Z378⟩,(R (R Z1180 u95 95) u119 119),Z2045,Z2932⟩,⟨⟨Z584,Z4163,Z584,Z584⟩,Z1349,Z2239,(R Z3228 u125 125)⟩,⟨(R u15 Z725 15),Z1533,Z2376,Z3575⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3863,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1051,(R u34 Z1918 34),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u1 Z408 1),Z4049,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1233 u96 96),Z2074,Z2969⟩,⟨Z617,Z1394,Z2267,Z3328⟩,⟨Z795,Z1746,Z2453,Z3639⟩⟩,⟨⟨⟨Z287,Z3896,Z287,Z287⟩,(R u18 Z1082 18),Z1971,(R Z2779 u50 50)⟩,⟨⟨(R u65 Z450 65),(R (R Z4076 u32 32) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1265,(R u34 Z2119 34),(R Z3016 u114 114)⟩,⟨Z653,(R Z1442 u96 96),(R (R Z2325 u111 111) u125 125),Z3445⟩,⟨Z934,(R u34 Z1800 34),Z2525,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3789,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z971 18),Z1860,Z2652⟩,⟨⟨Z333,Z3936,Z333,Z333⟩,Z1141,Z2021,(R u128 Z2896 128)⟩,⟨⟨Z541,Z4139,Z541,Z541⟩,(R u82 Z1322 82),(R u107 Z2200 107),(R (R Z3198 u61 61) u64 64)⟩,⟨Z706,(R (R Z1497 u95 95) u125 125),Z2358,Z3525⟩⟩,⟨⟨⟨Z185,Z3831,Z185,Z185⟩,(R u82 Z1012 82),Z1898,(R Z2696 u114 114)⟩,⟨⟨Z389,(R (R Z4019 u32 32) u96 96),Z389,Z389⟩,Z1189,Z2053,(R (R Z2938 u59 59) u61 61)⟩,⟨Z593,(R (R Z1366 u31 31) u59 59),Z2243,(R u128 (R u127 Z3293 127) 128)⟩,⟨(R (R u15 Z747 15) u31 31),Z1545,Z2380,Z3582⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3873,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1058,(R u98 Z1937 98),(R Z2751 u125 125)⟩,⟨⟨(R u1 Z421 1),Z4056,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1239,(R u107 Z2091 107),(R Z2989 u50 50)⟩,⟨(R u15 Z621 15),Z1404,Z2285,Z3339⟩,⟨Z821,(R (R Z1770 u33 33) u43 43),(R Z2460 u64 64),Z3651⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3906,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1094 18),(R Z1984 u55 55),Z2787⟩,⟨⟨Z486,Z4105,Z486,Z486⟩,Z1273,(R u34 Z2131 34),Z3087⟩,⟨(R Z665 u79 79),Z1447,Z2329,Z3460⟩,⟨(R Z940 u17 17),(R u34 Z1812 34),Z2594,Z3739⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
