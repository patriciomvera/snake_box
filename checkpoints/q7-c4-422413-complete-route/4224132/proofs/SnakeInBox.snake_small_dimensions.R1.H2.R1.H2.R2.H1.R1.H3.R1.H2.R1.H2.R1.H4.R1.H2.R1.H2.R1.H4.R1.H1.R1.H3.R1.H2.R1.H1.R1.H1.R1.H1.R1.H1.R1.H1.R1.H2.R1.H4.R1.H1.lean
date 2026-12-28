import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2554804 : Store4 := (node (node (node (node (node (lf 155659) (lf 63225610018867) (lf 1794139) (lf 3178789)) (node (lf 95667109314694) (lf 103366643761306) (lf 16309346531) (lf 3490139)) (node (lf 1269787) (lf 14698520779) (lf 1958063) (lf 10200793112)) (node (lf 12282355879) (lf 1089990970954121427) (lf 8389615731) (lf 14362001472))) (node (node (lf 11208417415) (lf 7852171315) (lf 122610245001371) (lf 3162419)) (node (lf 5570453523) (lf 4362575929) (lf 1044962122311188646) (lf 3539303)) (node (lf 120409073885339) (lf 14832771277) (lf 67627683307571) (lf 126454307012636)) (node (lf 1908913) (lf 14564368533) (lf 139104664527069) (lf 16643981390))) (node (node (lf 5033517067) (lf 101167352037526) (lf 139103053766869) (lf 3375425)) (node (lf 30238650343447) (lf 56630151028807) (lf 16712081641) (lf 3342709)) (node (lf 990895282651873428) (lf 5436465225) (lf 68727597867123) (lf 16643981342)) (node (lf 4094009387) (lf 119311441649815) (lf 8658034801) (lf 133056342933606))) (node (node (lf 25840603766799) (lf 136351858475160) (lf 778271) (lf 3440975)) (node (lf 118209782145171) (lf 7047094345) (lf 130857051963562) (lf 3441023)) (node (lf 532509) (lf 47834460741651) (lf 2039929) (lf 12214640694)) (node (lf 1071953480082833550) (lf 5973401625) (lf 3482023) (lf 1071953480082833550)))) (node (node (node (lf 1204363) (lf 63225610002451) (lf 50033349713947) (lf 3309861)) (node (lf 792713258540826760) (lf 35738222026805) (lf 893029) (lf 3490145)) (node (lf 32437673615371) (lf 119860459298954) (lf 13577380161132188991536) (lf 10201186328)) (node (lf 15503646887) (lf 1744981) (lf 8255332411) (lf 16107044928))) (node (node (lf 84122371432583) (lf 1499191) (lf 999920078253801626) (lf 3359031)) (node (lf 10403111059) (lf 581699) (lf 66528037642343) (lf 3285391)) (node (lf 981886983818403986) (lf 14832738445) (lf 13651140117478999998514) (lf 11677319198)) (node (lf 1044936280432230536) (lf 1761367) (lf 139104597409980) (lf 131955757547606))) (node (node (lf 13624254603) (lf 66524279136309) (lf 139103053766813) (lf 3547567)) (node (lf 47830836371475) (lf 56630151012359) (lf 16040960203) (lf 3449251)) (node (lf 2080595991) (lf 62127843434513) (lf 68727597867061) (lf 14630469667)) (node (lf 7315365933) (lf 122609976533143) (lf 8657969217) (lf 138554572243056))) (node (node (lf 43432789794827) (lf 67623924949019) (lf 6376054863) (lf 3162451)) (node (lf 963870385950048390) (lf 15638012103) (lf 68726792233005) (lf 83572547584016)) (node (lf 10625612833327407104016) (lf 63227757748243) (lf 13872528070710125199448) (lf 138550679928886)) (node (lf 62125695688749) (lf 8120901705) (lf 3211535) (lf 62125695688749)))) (node (node (node (lf 4764852231) (lf 133603213631667) (lf 104576584825608357357961242) (lf 3244331)) (node (lf 936845489248256136) (lf 68723570860077) (lf 1612345848116297766) (lf 3228003)) (node (lf 50031738707979) (lf 7315497035) (lf 1085498367919587536) (lf 131951596797976)) (node (lf 127005338427527) (lf 7852466261) (lf 68727732084797) (lf 14630469699))) (node (node (lf 10268844169) (lf 1396146674501828630) (lf 6241869909) (lf 3522871)) (node (lf 14161240211) (lf 696397) (lf 13282196222757368004680) (lf 3482023)) (node (lf 121506572230805) (lf 43435743043599) (lf 134706483585203) (lf 548894)) (node (lf 10994466657705893576714) (lf 12617996333166656897094) (lf 1056891) (lf 133055537627226))) (node (node (lf 11476885643) (lf 66524816023605) (lf 995415378645057692) (lf 3260741)) (node (lf 47832447049751) (lf 127007083520135) (lf 15906463915) (lf 3187075)) (node (lf 10551960965571011592206) (lf 132505178579089) (lf 139104933028083) (lf 11677581358)) (node (lf 1360113478899417126) (lf 972895731106496662) (lf 3195139) (lf 1360113478899417126))) (node (node (lf 43433863536647) (lf 11585104750433446215706) (lf 761945) (lf 3359063)) (node (lf 119307280507017) (lf 14027399305) (lf 16175177933) (lf 102264245534736)) (node (lf 811043) (lf 133605092925651) (lf 136905641238745) (lf 12483076154)) (node (lf 62126769446929) (lf 136903762043081) (lf 3162395) (lf 62126769446929)))) (node (node (node (lf 13355786375) (lf 133053122240658) (lf 122610379350219) (lf 3440943)) (node (lf 3422740499) (lf 139100906021021) (lf 128108608413863) (lf 3359079)) (node (lf 102814874558611) (lf 14027432139) (lf 1085498367650955440) (lf 102265050841116)) (node (lf 1368201) (lf 16443416787) (lf 114852675792889672658419804) (lf 14362001486))) (node (node (lf 2885804043) (lf 100617327796375) (lf 68725718605853) (lf 3506491)) (node (lf 117108525703317) (lf 1745101) (lf 136904835915977) (lf 3391859)) (node (lf 121508719730837) (lf 12322848423038629232654) (lf 134156727763122) (lf 827422)) (node (lf 11745452171) (lf 122610110882003) (lf 8658067577) (lf 16107044965))) (node (node (lf 86321394720907) (lf 12416639129) (lf 1826911) (lf 3162443)) (node (lf 118207768879251) (lf 126457260597382) (lf 130857723248842) (lf 3416479)) (node (lf 253969) (lf 131955422724240) (lf 138555110105330) (lf 12214337590)) (node (lf 792729753094504590) (lf 5973401685) (lf 3293443) (lf 792729753094504590))) (node (node (lf 96216999387271) (lf 103916399583387) (lf 12987084340327049003088) (lf 3539287)) (node (lf 972861642219094152) (lf 1663051) (lf 1974511) (lf 126453501706256)) (node (lf 30239724199943) (lf 133605361377491) (lf 136905574121656) (lf 136351925076026)) (node (lf 16174686353) (lf 136903761928345) (lf 3473695) (lf 16174686353))))) (node (node (node (node (lf 9518817198302440800262) (lf 63225878454323) (lf 67626206978131) (lf 3195173)) (node (lf 1187857) (lf 846779546229620890) (lf 16242229475) (lf 3244381)) (node (lf 50029859676187) (lf 120410282221707) (lf 16040911023) (lf 100065759117336)) (node (lf 11745419399) (lf 981902380739747986) (lf 8389615707) (lf 14630469696))) (node (node (lf 13355901063) (lf 4094107701) (lf 120410684874907) (lf 3195187)) (node (lf 10403094675) (lf 4362575921) (lf 1071984270166769830) (lf 3309929)) (node (lf 120409073868947) (lf 15906513101) (lf 63228563054643) (lf 131951865233436)) (node (lf 1515657) (lf 16443482325) (lf 139104664527037) (lf 16912449614))) (node (node (lf 9597722763) (lf 100617260679318) (lf 121510733455517) (lf 3440961)) (node (lf 47830836387863) (lf 56630687899719) (lf 16175145161) (lf 3252619)) (node (lf 990895282651873420) (lf 62127843434569) (lf 66528306159669) (lf 16912449566)) (node (lf 7315234859) (lf 122609976631495) (lf 1056889) (lf 138553901154406))) (node (node (lf 43432789811215) (lf 1531963) (lf 6376087639) (lf 3457359)) (node (lf 118209782145159) (lf 7047159881) (lf 1941613) (lf 3473791)) (node (lf 204817) (lf 63228026200147) (lf 66528306077785) (lf 126456051843126)) (node (lf 1071952929991475342) (lf 66526426882121) (lf 3514795) (lf 1071952929991475342)))) (node (node (node (lf 9799024774) (lf 92487031301390908245950482) (lf 67626072694811) (lf 3326245)) (node (lf 936828446616682632) (lf 35738222026797) (lf 958565) (lf 3514795)) (node (lf 50029859659787) (lf 1679437) (lf 13577380161132188794928) (lf 117657945423896)) (node (lf 15503515783) (lf 5973385299) (lf 8255135803) (lf 16241279040))) (node (node (lf 9731907719) (lf 31339772796967) (lf 990912328639266970) (lf 3424567)) (node (lf 12013723795) (lf 614467) (lf 62129454243913) (lf 3375473)) (node (lf 981886983818403978) (lf 15906480269) (lf 13651140116928103333938) (lf 12214255646)) (node (lf 1400875) (lf 48934106587159) (lf 139104597278908) (lf 14630559834))) (node (node (lf 10403045515) (lf 35737953558553) (lf 139103053717661) (lf 3178821)) (node (lf 47832446984211) (lf 98531217821732469624815622) (lf 16040960171) (lf 3473785)) (node (lf 2080595983) (lf 7583965261) (lf 112434528969722038816768052) (lf 15435874339)) (node (lf 1433647) (lf 999917878962176198) (lf 1056833) (lf 136355683172466))) (node (node (lf 43433863536651) (lf 67623924883483) (lf 6376054815) (lf 3277139)) (node (lf 1253401) (lf 13490512009) (lf 13429734148748914294828) (lf 85771570872336)) (node (lf 319523) (lf 63228026183699) (lf 13872528070710125199416) (lf 12482773050)) (node (lf 35737416622097) (lf 103972048106303450790821912) (lf 3162391) (lf 35737416622097)))) (node (node (node (lf 2617434119) (lf 133602945163411) (lf 104576584825608357357895706) (lf 3309867)) (node (lf 936845489248239752) (lf 68723839311925) (lf 1612345848116068390) (lf 3260771)) (node (lf 85231410240267290920763402) (lf 6241787981) (lf 1085498367919587504) (lf 136349643374616)) (node (lf 127005875298439) (lf 7852499029) (lf 68727732019293) (lf 15435874371))) (node (node (lf 110511187435657) (lf 1396146674501730326) (lf 6241869901) (lf 3211577)) (node (lf 14161436819) (lf 11953940565911115726914) (lf 136905372803303) (lf 3506545)) (node (lf 103914386186381) (lf 12322848423588720623686) (lf 133605898215603) (lf 639006)) (node (lf 10994520700901422022666) (lf 12617996333166656897046) (lf 210015311839326) (lf 136354072559706))) (node (node (lf 13624369291) (lf 66524816023577) (lf 1135028616763703452) (lf 3293509)) (node (lf 47832446984199) (lf 127008023044231) (lf 16040878283) (lf 3219847)) (node (lf 253981) (lf 132505178546321) (lf 136905641320661) (lf 117659421818926)) (node (lf 1360113478899417102) (lf 999917878962077846) (lf 3227907) (lf 1360113478899417102))) (node (node (lf 43433863667727) (lf 11585104749883086422042) (lf 761937) (lf 3424599)) (node (lf 119307280490633) (lf 15638143177) (lf 16980484301) (lf 9664200720)) (node (lf 827437) (lf 118211795902611) (lf 136905641238713) (lf 126456320278586)) (node (lf 11879702673) (lf 119311441666201) (lf 3244315) (lf 11879702673)))) (node (node (node (lf 10134610055) (lf 133053390676114) (lf 121510733439179) (lf 3457327)) (node (lf 5570224147) (lf 12685099164) (lf 127008828350631) (lf 3424615)) (node (lf 120407060603027) (lf 14832738507) (lf 1990771) (lf 10469507100)) (node (lf 1908903) (lf 14295916693) (lf 114852675792889672658419772) (lf 14630469710))) (node (node (lf 5033287691) (lf 828762948696850582) (lf 8389369941) (lf 3522875)) (node (lf 116558434312338) (lf 14228750536) (lf 16712016103) (lf 3424627)) (node (lf 121508719730829) (lf 1712209) (lf 1099011914909499570) (lf 15435874334)) (node (lf 12550758539) (lf 119311441748167) (lf 8658067569) (lf 16241279077))) (node (node (lf 112710479093899) (lf 16711622839) (lf 778331) (lf 3244363)) (node (lf 100615582834823) (lf 1646665) (lf 130857723248810) (lf 3359103)) (node (lf 532511) (lf 1728595) (lf 136355885498580) (lf 12214362166)) (node (lf 1071953480082866342) (lf 66526426882133) (lf 3326211) (lf 1071953480082866342))) (node (node (lf 79174434898054) (lf 102816351084699) (lf 1859683) (lf 3211609)) (node (lf 7969822186296669536392) (lf 50033081294923) (lf 16175194343) (lf 131951059927056)) (node (lf 56628540203047) (lf 120410953375891) (lf 136905573990584) (lf 138550948364346)) (node (lf 131953275027600) (lf 1117012018962530504) (lf 3490079) (lf 131953275027600))))) (node (node (node (node (lf 1138823) (lf 32439284424723) (lf 67626206978123) (lf 3227941)) (node (lf 114908697059469) (lf 102816283967642) (lf 827491) (lf 3318163)) (node (lf 32437673615379) (lf 13758980235) (lf 1974385) (lf 102264782405656)) (node (lf 15503581351) (lf 1089988771796639890) (lf 8389615675) (lf 827456))) (node (node (lf 13356032135) (lf 7852204085) (lf 999920078253867210) (lf 3277107)) (node (lf 12013707411) (lf 4362543153) (lf 1071983720075411622) (lf 3244397)) (node (lf 120409073868939) (lf 14027432077) (lf 13651140117479000129618) (lf 138548935098396)) (node (lf 1908921) (lf 16443416725) (lf 139104127525053) (lf 14362124374))) (node (node (lf 10403029131) (lf 1515577) (lf 139103053766861) (lf 3473729)) (node (lf 47832447000599) (lf 56630687948871) (lf 16712016073) (lf 3375481)) (node (lf 8117414155484147122316) (lf 7583965263) (lf 68727329415253) (lf 12214255651)) (node (lf 4094042157) (lf 122609976631447) (lf 8658034753) (lf 133057014022256))) (node (node (lf 43433863553039) (lf 33539064422427) (lf 6376087631) (lf 3490127)) (node (lf 819738705199775878) (lf 14027399367) (lf 68727060930637) (lf 3506559)) (node (lf 532505) (lf 63228026216531) (lf 66528306077753) (lf 131953610063926)) (node (lf 1450033) (lf 66526426882073) (lf 3547567) (lf 1450033)))) (node (node (node (lf 1105927) (lf 92487031319405306755432466) (lf 67626072629275) (lf 3211559)) (node (lf 7674638247921714299016) (lf 68723839311931) (lf 1892455) (lf 3539297)) (node (lf 50031738740763) (lf 5436448843) (lf 13577380161131920359472) (lf 119856968712216)) (node (lf 100617059360903) (lf 6241820755) (lf 2072701) (lf 16643981376))) (node (node (lf 10268778631) (lf 31339772796951) (lf 999919527894007962) (lf 3473719)) (node (lf 14161207443) (lf 680003) (lf 66527500755017) (lf 3441009)) (node (lf 981886983751221386) (lf 8707854109071898132620) (lf 134706483716307) (lf 12482723870)) (node (lf 32438747504683) (lf 48934106488855) (lf 139104060407996) (lf 126458467762266))) (node (node (lf 11476787339) (lf 66524816023607) (lf 139103053652125) (lf 3195205)) (node (lf 30238650327047) (lf 127008023060679) (lf 15906660555) (lf 3506553)) (node (lf 2080563215) (lf 7583965257) (lf 112434676543674628493180980) (lf 16107044899)) (node (lf 26941189349415) (lf 8191327264458147414166) (lf 3162371) (lf 138554706460786))) (node (node (lf 25840603750407) (lf 11585104750433446281258) (lf 14967070935) (lf 3293523)) (node (lf 84122774184073) (lf 14564335817) (lf 13429788191944442740780) (lf 9663922192)) (node (lf 352291) (lf 102158438002440724053245970) (lf 13872528070710125068344) (lf 12482887738)) (node (lf 62126769446959) (lf 136903762043093) (lf 3211543) (lf 62126769446959)))) (node (node (node (lf 4764917767) (lf 133603213598867) (lf 104576584825607806998102042) (lf 3326251)) (node (lf 1204243) (lf 68723839311917) (lf 1612345298024710182) (lf 3309923)) (node (lf 85232590831888008332066826) (lf 7315529805) (lf 8892402629997261095088) (lf 138548666662936)) (node (lf 1450151) (lf 14564368595) (lf 68727329366109) (lf 16107044931))) (node (node (lf 1138699) (lf 1396146124410372118) (lf 8389369947) (lf 3277113)) (node (lf 7748434236364146507923) (lf 1679561) (lf 132506789404873) (lf 3539313)) (node (lf 121508719730843) (lf 12322848423588720623630) (lf 134156727894226) (lf 14362001438)) (node (lf 102816082649227) (lf 12617996333166656798742) (lf 1958111) (lf 138553095848026))) (node (node (lf 13624500363) (lf 11511056563710617616408) (lf 1135028616763637916) (lf 3342661)) (node (lf 84023517438318590189256710) (lf 126458200129735) (lf 16040878251) (lf 3375485)) (node (lf 253977) (lf 131955422757064) (lf 139104664576213) (lf 131953073193006)) (node (lf 1360113478899384334) (lf 999917328870719638) (lf 3260675) (lf 1360113478899384334))) (node (node (lf 81605370651179753903570950) (lf 103916399648939) (lf 729169) (lf 3473751)) (node (lf 119309428007049) (lf 14564270217) (lf 139104396091597) (lf 9664315408)) (node (lf 1315106070263595042) (lf 133605361361107) (lf 136905641107641) (lf 131953878499386)) (node (lf 16174686383) (lf 136903762043033) (lf 3359007) (lf 16174686383)))) (node (node (node (lf 11208351879) (lf 3825639475) (lf 121510733439131) (lf 3506479)) (node (lf 3422773267) (lf 16912982202) (lf 1071984270166999238) (lf 3457383)) (node (lf 102814874558603) (lf 15906480331) (lf 67627817787443) (lf 10469621788)) (node (lf 1515697) (lf 14832836821) (lf 114852675792889672658288700) (lf 15435874382))) (node (node (lf 2885902347) (lf 101167352135846) (lf 8389369933) (lf 3309885)) (node (lf 116558702747794) (lf 1630279) (lf 15638257865) (lf 3277173)) (node (lf 846763051944411276) (lf 5436465229) (lf 133605831098546) (lf 16107044894)) (node (lf 102266259726474) (lf 119311441748119) (lf 1056893) (lf 16912449637))) (node (node (lf 112710479126669) (lf 136901614297241) (lf 778327) (lf 3342667)) (node (lf 118207768879239) (lf 5973286983) (lf 130857723052202) (lf 3383707)) (node (lf 237593) (lf 50033618231379) (lf 138554908754132) (lf 12214452278)) (node (lf 8781442908838841073806) (lf 5973401673) (lf 3350935) (lf 8781442908838841073806))) (node (node (lf 95667176464522) (lf 103366643826858) (lf 13060754226330580041762) (lf 3359067)) (node (lf 972878684850667656) (lf 50033081278475) (lf 16175194287) (lf 138548129792016)) (node (lf 56628003266567) (lf 133605092909203) (lf 1121530463204868280) (lf 548928)) (node (lf 1466419) (lf 977398781112287384) (lf 3522847) (lf 1466419))))) (node (node (node (node (lf 1204359) (lf 63225878470707) (lf 67626072694859) (lf 3260709)) (node (lf 114908697043081) (lf 1548349) (lf 860261) (lf 3375457)) (node (lf 50029859659795) (lf 14698504331) (lf 13577380161132188991568) (lf 10201071640)) (node (lf 12282290311) (lf 1089990970819895442) (lf 8255332443) (lf 15435874368))) (node (node (lf 7305658333200028598407) (lf 7852236853) (lf 999920078253867162) (lf 3309875)) (node (lf 14161191059) (lf 11806492703664571351088) (lf 1908841) (lf 3309933)) (node (lf 981870491076804746) (lf 15906611405) (lf 13651140117479000129586) (lf 286750)) (node (lf 1908873) (lf 9003002018649834406036) (lf 139104597410012) (lf 126458199326806))) (node (node (lf 11476770955) (lf 35737953558581) (lf 121510733389981) (lf 3522881)) (node (lf 30238650327059) (lf 47834057990151) (lf 16040960227) (lf 3424633)) (node (lf 990895282651824268) (lf 5436465169) (lf 68727597867093) (lf 524323)) (node (lf 7315267629) (lf 118211661586583) (lf 1056881) (lf 136355548954736))) (node (node (lf 25840603750411) (lf 67623924949035) (lf 6376087583) (lf 3539279)) (node (lf 963870386017198226) (lf 14564270279) (lf 68727060930605) (lf 3539327)) (node (lf 532497) (lf 50033618214931) (lf 66528305946681) (lf 136351656640566)) (node (lf 35737416622125) (lf 8120901717) (lf 3383707) (lf 35737416622125)))) (node (node (node (lf 1543626759) (lf 102816619585683) (lf 104576584825608357357961290) (lf 3162411)) (node (lf 936845489248256140) (lf 68723570860085) (lf 1612345848116297798) (lf 3162467)) (node (lf 50031738707987) (lf 6241755211) (lf 132507057856721) (lf 126454038577176)) (node (lf 127005875364007) (lf 7852433491) (lf 68727732084829) (lf 16912449600))) (node (node (lf 110511187370119) (lf 1396146674501828646) (lf 1810525) (lf 3506487)) (node (lf 12013756563) (lf 811075) (lf 66528037642313) (lf 3457393)) (node (lf 1286173) (lf 44535523139655) (lf 134706483716275) (lf 524318)) (node (lf 32438747488267) (lf 47834326425623) (lf 1139544861982818492) (lf 131956025983066))) (node (node (lf 13624270987) (lf 66524279136281) (lf 1135028616763703500) (lf 3227973)) (node (lf 47830836371463) (lf 118210990497927) (lf 15906660523) (lf 3539321)) (node (lf 17044242358287) (lf 7583965201) (lf 112434676557187076642734132) (lf 11677466670)) (node (lf 25841409253391) (lf 999917878962176150) (lf 3187075) (lf 138555109113976))) (node (node (lf 43432789794823) (lf 11585104750433446281242) (lf 14967062742) (lf 3342675)) (node (lf 119307280507029) (lf 15638077641) (lf 16980517101) (lf 95667175669776)) (node (lf 417827) (lf 102158438020455122562727954) (lf 13872528070709319761976) (lf 119859250413626)) (node (lf 62125695688721) (lf 119311441764505) (lf 3277079) (lf 62125695688721)))) (node (node (node (lf 9597689991) (lf 102266796662930) (lf 122610379350227) (lf 3359023)) (node (lf 1812127763) (lf 95509714830349899516968988) (lf 128108608643271) (lf 3342691)) (node (lf 85232590957988797898440714) (lf 7315628109) (lf 1085498367919390896) (lf 10469228572)) (node (lf 1515687) (lf 14832804051) (lf 68727329235005) (lf 16912449603))) (node (node (lf 1812062219) (lf 101717107957911) (lf 6241869853) (lf 3391803)) (node (lf 86321931657363) (lf 1745097) (lf 16175145191) (lf 3359091)) (node (lf 121506572181645) (lf 12322848423588720590862) (lf 134156727894194) (lf 14630469662)) (node (lf 12550791339) (lf 12617996332616565440534) (lf 1949918) (lf 15435874405))) (node (node (lf 7453250302387237781643) (lf 11511308769138242387992) (lf 1135028616360984732) (lf 3342663)) (node (lf 100615582834835) (lf 117661167575174) (lf 16040681643) (lf 3391869)) (node (lf 4362330129) (lf 114912656949392) (lf 139104933028053) (lf 102266795671606)) (node (lf 1360112928808026126) (lf 1777753) (lf 3285391) (lf 1360112928808026126))) (node (node (lf 96216999387275) (lf 103916399648923) (lf 1056857) (lf 3490135)) (node (lf 828746454143238280) (lf 8560262142083443769480) (lf 138554573168844) (lf 119856431841296)) (node (lf 1368103) (lf 133604958691475) (lf 136905574121688) (lf 133053390143546)) (node (lf 132503030849681) (lf 136903762026649) (lf 3440927) (lf 132503030849681)))) (node (node (node (lf 13355835527) (lf 4094074931) (lf 122610245066955) (lf 3522863)) (node (lf 5570256915) (lf 16912982172) (lf 1071984270166999206) (lf 3506535)) (node (lf 120407060603019) (lf 13758980237) (lf 64329148424243) (lf 119857237147676)) (node (lf 1450121) (lf 16443449557) (lf 114852675792889672121417788) (lf 16107044942))) (node (node (lf 5033385995) (lf 101167352135830) (lf 105181121517887267174711324) (lf 3350935)) (node (lf 1237015) (lf 47834058006599) (lf 136905372803273) (lf 3309941)) (node (lf 990878240020267148) (lf 62127843434573) (lf 2007157) (lf 16241279006)) (node (lf 3288703019) (lf 122610110881991) (lf 8658067521) (lf 131956831289446))) (node (node (lf 1171471) (lf 16711622809) (lf 778319) (lf 3359055)) (node (lf 118209782161559) (lf 7047028807) (lf 129757540335786) (lf 3408255)) (node (lf 237585) (lf 63227757764691) (lf 138555110105300) (lf 117659958689846)) (node (lf 1071953480082866318) (lf 8120901719) (lf 3449251) (lf 1071953480082866318))) (node (node (lf 95667176464518) (lf 103366643826842) (lf 13060808269526108487714) (lf 3391835)) (node (lf 972878684850651272) (lf 12175256454401242972170) (lf 1958119) (lf 85772107743256)) (node (lf 10847144907794593103878) (lf 133605361344659) (lf 136904768684216) (lf 639040)) (node (lf 32439284441139) (lf 1117012018828214424) (lf 3293473) (lf 32439284441139))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d3a3e8c48909d9 0x1bca0f8c1ef03e2 0x7c60f886ef03da 0xd14377c45f0665) (w 0xaa4157848e8fa7 0x5ac0b884908fab 0x1f6617682ba8faf 0x17d23edc6dd0d31)) (q (w 0x1b2430c45f58dba 0x19023efc69b0fbb 0x179432347e18dba 0x1f8e080827e8c8f) (w 0x190c3f2c6c90d8d 0x1b1c36486ac8fcf 0x1fae240849c8fd3 0x185a3f6c3f30575))) (q (q (w 0x12a42b447ef8dba 0x179c36d85b28fe3 0x1fd636e86c48fe7 0x1b1e2ef86c70ad9) (w 0x1a1c36dc6dd0db5 0x1f6c36247f78b66 0x1a762f0869c8ff3 0x1b123fdc197047d)) (q (w 0x1ff62d986db8db6 0x18a230bc7e10c2d 0xc643ec47e18fea 0x200636e86aa8fff) (w 0x200e06b8213047d 0x1a922fec5e50bf9 0xacc276864f0d86 0x20160db81e289db)))) (q (q (q (w 0x1362403c17b03a1 0x1fbc35548098a5a 0x203637285b29017 0x2a407c0dd07a5) (w 0x1b443104811842a 0x82e0ba820b0c02 0xa9a310c24d045d 0x200434c4813851a)) (q (w 0x1f8e14387e28d33 0x15fa40ac4ef0a21 0x13bc26c481787ea 0x1e3c14c876a9033) (w 0x179e2f386d49037 0x1a2240ec25901ed 0x1ac433146898d16 0x199634586648cc7))) (q (q (w 0x177c315481f8c3a 0x208608f800a8bbf 0x1b7433e48238236 0x1dbc2c1877a8cfb) (w 0x18e62f186388edf 0x1a0231bc6d90c6d 0x47400546398c72 0x177432a48258232)) (q (w 0x16ca413c60b0566 0xfbc3f646e18dc2 0x20a61bc83ca8fdb 0x754415c5e10c35) (w 0x2409446458c8a 0x11ac3cc41298256 0x18a2095c45f0e66 0x1f8411946298dba))))) (q (q (q (q (w 0x20b60fe826e8fc3 0x19ca417c5e30c5d 0x20c62fb86738d92 0x1b14338c6dd0ce1) (w 0x14342f286b49067 0x17ec4178234906b 0x20e605480e8906f 0x16cc30d86b10dc5)) (q (w 0x187a41dc1d50c37 0x19cc330483d8bca 0x210619b83b5107f 0xaea421c18f0485) (w 0x19c43434845888a 0x212636c86d6908f 0x15ea2f1c5e30bf5 0x1b4c30145fb87ea))) (q (q (w 0x1672425c1750c66 0x175c312484d8b02 0xaca2ebc607041a 0x177430546078c96) (w 0x15442bd45dd82ea 0x18960cd857e8c17 0x213e13f805104f9 0x1372428c1b703b5)) (q (w 0x120426d4853836e 0x215e36e865e90ab 0x15da33fc6d90cfd 0x13d428b48598aa2) (w 0x172c2e1878c90b7 0x217e34e867490bb 0x1e22315c7dd0c55 0x124a3eec78d0952)))) (q (q (q (w 0x21043bf48618952 0x111c09f48418f02 0x21960da81de90c7 0x219e1f78373079d) (w 0x1b92434c19b0a31 0x170c3e346e58d16 0x83c11f486b8b8e 0xbcc28c486d81ae)) (q (w 0x1784357486f85da 0x21c619184f68bc3 0x1aea405c80b0a11 0x13404446bb8d92) (w 0x1b7435b4873808e 0x6ac0fe827c8dbb 0x179e2f386b690eb 0x15ba35bc1a505ed))) (q (q (w 0x18ac0eb48778d8a 0x21ee36885cc90f3 0x21f60ba80030c02 0x1ae243fc5410e81) (w 0x21fc3a146b98db2 0x8ee0fe823a90ff 0x17362e785cd0005 0x1c4a2e7c53f0b35)) (q (w 0x1c02389c24b049a 0x5ec0eb4881849e 0x17962f2863a9107 0x1186230845f0e65) (w 0x138231dc17b0929 0x136a442c05100a6 0x1382443c1ab09c6 0x136a444c04d009e)))))) (q (q (q (q (q (w 0x14fc293488b89de 0x2006400865e911b 0x169a447c53f0b4d 0x934397489189de) (w 0x211622088449127 0x156a405c80b03a5 0x3641e64895873e 0x129c17b43cd8fda)) (q (w 0x107620e828085ef 0x169a44bc123084d 0xe641c248998ab6 0x22760f9808c9137) (w 0x6a244fc4e30b59 0x179413648a185ea 0x22960bd822e9147 0x19a2453c3a30b59))) (q (q (w 0x123a334c64b0da2 0x1b4432c48a9894e 0xbac17481a88cb3 0x1d540f586fa9157) (w 0x19c435546fb83e2 0x22b6127878c8eab 0x10b2457c45f0efd 0x1b2434d48b186f2)) (q (w 0x1b261ce82ba8d37 0x145a32fc7f50cbd 0x7423fac5110342 0x15742bb462b8c56) (w 0x15dc0d2857a9167 0x187e41a861e916b 0x192a41ac7fb0485 0x192e159800310f6)))) (q (q (q (w 0x21ee0ff820510f9 0x90a45bc47b0a6d 0x129c2bc48b98422 0x22f610882849177) (w 0x169a413c82702e9 0x172c3c748bf873e 0xb9c16b48c18b7a 0x114c15c84549187)) (q (w 0x1114180842888a7 0x203e3f6880e88ab 0x5d2462c3a30a69 0x13fc42a45d78bae) (w 0x10b418d842690ab 0x2326108853c918f 0x1b6e2d986db0ad9 0x19fc36f48cb8a82))) (q (q (w 0x10d42d9840f119b 0x192a467c45b0b7a 0x156a468c2fb05fa 0x14fc2b448d38a62) (w 0x235e259851891ab 0xd761b3835d0c95 0x104a46cc4a70a31 0x136246dc583086a)) (q (w 0x84429b48dd89e6 0x2386151859e91bf 0x1274471c19b0949 0x19da473c5b511cb) (w 0x23a6118882f905e 0x23ae394815b0e9d 0x15a476c3450a0d 0x6ec45e48ef80b2))))) (q (q (q (q (w 0x23ce25b849e91e3 0x16ca47ac40108dd 0x1b5c36c86df8dbe 0x16cc37286768daf) (w 0x6f2372c3b50db3 0xb641e848f79022 0x23ee12c824091f3 0x166247ec0db030e)) (q (w 0x240621a88ff8dae 0x90232ac6550565 0x62c4794903830e 0x14d42aa88f389ee) (w 0x241e23d84e0920b 0x19da263c4c70b6d 0x34437246778d16 0x24260dd88108dcb))) (q (q (w 0x9cc485c5e50dcd 0xb641e5490d8b66 0x18c63248630921f 0x19262d982310dce) (w 0x24461e58023079d 0x243a489c6310469 0xd14285490f9222 0x1b8e37185b2922b)) (q (w 0x1fc2357c6af0d62 0xf5c23c46b18ffa 0x141c3aa83b08ffb 0x1d562e38345058a) (w 0x123a467c583119d 0x67412049178952 0x127c0cb857e9233 0x62424f491b8976)))) (q (q (q (w 0x193c159491d8976 0x1b0c1ee83d90c9f 0x2486240891a923f 0x11e2491c4ff0b6d) (w 0xb5a3fbc3450fee 0x1274492c49f004a 0x24a62598576924f 0x24ae24084b7124d)) (q (w 0x1372496c5510b4d 0x8fa497c1ab05f2 0x43420945758aea 0xed442384789263) (w 0xf5406f83fe908f 0x194c15949338796 0x14fc23d85348ca7 0x24de2af8534926b))) (q (q (w 0x145a49cc1c709d9 0x13e42db493b86a2 0x13e42608510927b 0x19a633482b2927f) (w 0x10b2340c68b0d01 0x242c2d9468b824a 0x250627c87f49217 0x169a4a1c0b9074d)) (q (w 0x15418444418882 0x9ba4a2c4db09b2 0x2334208490b9216 0x10bc23c48cd8b66) (w 0x252616287d2928f 0xec24a5c0ab0015 0x8411e494d9066 0x11b4458494f847e))))))) (q (q (q (q (q (q (w 0x6c60b681b09163 0x15323f8c5c10fe1 0xaa4165454d8916 0xbfe15582fe8597) (w 0x12c20d9c16d0365 0x122c2a744b1890e 0x152e245854a8a9f 0x13aa106c16f0419)) (q (w 0xab41b744eb8912 0xdb6156836c86df 0x11f20bfc16b02fd 0x5c423f447d82e2) (w 0x219e06c886688ff 0x82a46dc45b11b5 0xaac468420b82de 0xd76156835c91a3))) (q (q (w 0x2102423c45d108d 0x17640014841915e 0x176e2ed80028bb3 0xa2e8c5d10005) (w 0x175400145d38ba6 0x175630081748007 0x5d2300c60302e9 0x18240ba46038c0a)) (q (w 0x181632682b282eb 0x16ca159c6510565 0x1b4434745b38dce 0x17ae36885ea8c13) (w 0x183a2f8c6d10be1 0x1b4c311460f8da2 0x174636985d08c47 0x1812300c6d30c01)))) (q (q (q (w 0x1b0c34846058da6 0x174e36185d28c9b 0x193a301c6c30c05 0x1aa4349464f8d86) (w 0xe35480028ca3 0x17fa159c6a90565 0x1a1433645ff8d0a 0x176634285d88cdb)) (q (w 0x1852329c6850ca5 0x18fc2ed46158c7e 0x11f6157847c8bb7 0x11f2157c2af08fd) (w 0x1214157447d890a 0x11fe1cc88d2855f 0x1b9231fc5bf1025 0x11a43aa468588d6))) (q (q (w 0x1a4642f848e8d1f 0x209a349c94d0fe1 0x1fcc32046a9895a 0x16743f184108d87) (w 0x1b4e2ec86268da3 0x1b962b688330765 0x14f2373c3971189 0x16da3aac5370732)) (q (w 0xa542ee47e389f6 0x20ce05683829027 0x14e2457c0b30705 0x7f445b48c586b6) (w 0x234e06f83ce916f 0x16724a6c2d307a9 0xdac46849519092 0x255636a859c92a7))))) (q (q (q (q (w 0x1362372c0c50dc9 0x3141d9495789c6 0x256e00e800a92b3 0x2342127c24f0dc9) (w 0x1a8a372c2c7057e 0x13bc4a246a38ca6 0x13ac32986a692bb 0x2a4afc1c90d4f)) (q (w 0x109421380a900a6 0x209a4b0c3cf1222 0x14324b1c4e709ca 0x404214496583ca) (w 0x14fc2bd496785f2 0x25ae0fe827e92d3 0xdb24b6c01f07a9 0xc643fa436d8cd2))) (q (q (w 0xb2a334c94509b2 0x113415d47f58022 0xdc44a1496f8896 0x161c40649718aaa) (w 0x22fe1ce88be92e7 0xf4c1e580ad070d 0x13ae35284ea92eb 0x25de103847b0a4d)) (q (w 0x25e617482e50a21 0x25ee28b82ef0a25 0xcca336c66d0d29 0x1faa3fac3350fea) (w 0x120426c47eb89fe 0x15324bfc4ff12fb 0x14d24c0c56f044a 0x15a24c1c55506e2)))) (q (q (q (w 0x37c1e949819302 0x261e0c48240930b 0xc4e189830f0665 0xccc01d800f0bb5) (w 0xdbc3378989866e 0x262e1d883b50136 0x10fe3278683087d 0x1a0e278830109b1)) (q (w 0x1094214837b1041 0x3741ea482188da 0xccc01d82fe931b 0xc7c045498f866e) (w 0x205627c88149323 0x141c28683171271 0xde44b049398952 0xc1c214496188da))) (q (q (w 0x494183842a9327 0x265e12c823e932b 0x266625282e9093d 0x20524cdc4ef0b59) (w 0x202444848a99152 0x11e2404c4f909de 0xc6c4a24405880a 0x16a24cec48112fa)) (q (w 0xa124cfc27f0a5e 0x25e41e549a18432 0xbb4179881492f3 0x13e427789791347) (w 0x269618388b092f3 0x12f616684bd0fd5 0xa024d3c52d0b51 0x26ae0dd89a9823a)))))) (q (q (q (q (q (w 0x36400549ad8016 0x269c4a249af81ba 0xc240048382934f 0x26ce06788d09363) (w 0x258a4dac2c50761 0x16744dbc5490a8e 0x13dc26c49b98b3e 0x26f627285069377)) (q (w 0x26fe15b82cd12e9 0x27060fe835b0a51 0x1fca4e1c53f0db5 0x84411e49c58b12) (w 0x111c22182ba938f 0x136419384f69393 0x180c30881b09397 0x263c32c8606939b))) (q (q (w 0x12c635184b0939f 0x90a351c8010a15 0xfb415d48018436 0x1440de43ed87e2) (w 0x11e24e9c4e113a3 0x249a4eac43b07b2 0xaea4ebc49d05ce 0x22ca4ecc3f907ee)) (q (w 0x12cc49488b38746 0xe7419087d89253 0x276e27982ba8fb3 0x8ea4eec11b084d) (w 0xc0446e423b848a 0x16b413c84de91bb 0x9e6180845509e6 0x8624efc46d0b6d)))) (q (q (q (w 0x278613e8281015e 0x9e646e85b504f1 0x19724f1c4ff0905 0x1aec29249e58bb6) (w 0xbe44ab49e78dc2 0x27ae107824293d3 0x12ec4f6c25b0afd 0x144c0ce857e93df)) (q (w 0x27c627784f90982 0x97c4f9c03101f9 0x27de23d84da93eb 0x254a4fcc2f909bd) (w 0xefc24e495386c6 0x1b641b289b4877f 0x15d429b46d98b0e 0x26d6422892c8aeb))) (q (q (w 0xbfa4fdc3210575 0x3c158836113ca 0xcdc4c583b10076 0x1a1c42b86710fa6) (w 0xee1a28479108e 0x14da158c5511169 0x137a1b0c535115e 0x13c415d48af88f6)) (q (w 0x27f614a887c93cb 0xaea4ffc5571169 0x155c15d4a018732 0x25661f089589407) (w 0xfea502c9c90851 0x281e27789a3117e 0x8c2426c5411099 0x1afc2a5451f8a3e))))) (q (q (q (q (w 0xc6c364454b8ca6 0x282e19d84789413 0x283611383910a95 0xf3a507c12511e1) (w 0x14d2508c37d01c2 0x28561b88a138aa6 0x28362cf8a0d0b31 0x13bc4d188bf0575)) (q (w 0xfee17983fa917f 0x246a50bc2150509 0x194c35f4a198b6a 0x27761bf89dc9437) (w 0x226250ec395070d 0x15fa50fc2b909ea 0x15aa510c4bb04be 0x12a42864a23844e))) (q (q (w 0x18e631c8270944b 0x9c2513c1fd0479 0xc9c2884a298bca 0xe7c2ae4a2b8576) (w 0x1432517c579145b 0x12044724a31894e 0x84056800a9467 0x28de0ad872a946b)) (q (w 0x1d9a51cc1ab03a5 0x6dc142425384a6 0x28ee24084e08ecf 0x258a361c6c30c7d) (w 0x16143ab4a3d895e 0x1dc0dc81de947f 0x41408485da9483 0x29160f385d49487)))) (q (q (q (w 0x1762498c58b1261 0x216a523c1070216 0x79c0ba485b86a2 0x292e09082809493) (w 0x29361cf83950a69 0xa02527c07903c1 0x12045264a51836e 0x10a4058842494a7)) (q (w 0x295e0c2849e94ab 0xc22419c3951065 0x296627084db063a 0x1caa4c0ca1b1301) (w 0x1fe42494a1b82aa 0x28c0a347f98ade 0x1f943f840a38286 0x297627b897c94b7))) (q (q (w 0x294c4eb82f30575 0x166252fc48109fe 0x6140ed4a618ac6 0xa04057827c94c7) (w 0x8342c2854c94cb 0x88611086270d7e 0xcfc19983110a0d 0x1f6c355869f0cca)) (q (w 0x57e0af87168d7f 0x15da533c845084d 0x187c0ea48b39166 0xaec1ce84268c3f) (w 0x29ae50e83d294d3 0x10b4214839713f5 0x29b610b853c93f7 0xf3c537c2e705b1)))))))) (q (q (q (q (q (q (q (w 0xde429e4a7187aa 0x29a64638a6894e7 0x239253ac18f0481 0xb4c2524a77859a) (w 0x29ee0de84e094f3 0x20040cb821b047d 0x16a4193845094fb 0x183c2ea4a7f8b56)) (q (w 0x2a0e35c85289503 0x8ba542c83d03a1 0x185c0e84a87840e 0x1904314822e8c2f) (w 0x2a2e0e6826c9513 0x29ea546c17b08f9 0x7c5374a8f89f2 0x137a537c3d5079e))) (q (q (w 0x2a461808429064e 0x2a4e00e801f0949 0xf541e782cd14d1 0xe141cb842894d3) (w 0x5dc513468b8d16 0x20f42f281d104da 0x2a561cb8384944f 0x9b246cc33b11b1)) (q (w 0x279254bc1ff051e 0x9d410b49e590de 0x169c2d4831b09be 0x9d426f4a9989e6) (w 0x106e2d385a90836 0x10a220ec5a50839 0x16da54dc4e10b6a 0x2a6a264c4c9083e)))) (q (q (q (w 0x107620e85ab04ee 0x9d42db84170b55 0x106c264841d0996 0x2a641f68361042e) (w 0x154429b85350166 0x105e2a888b5149a 0xc7626d831d09c1 0xc042db83b906c1)) (q (w 0x106e526853509ae 0x10762e481ed1015 0x1e043bf868f0f0d 0x54c39e441d883a) (w 0x1cc37644c98e46 0x18437a44cb80ca 0x1074030c4cb0e66 0x9c077813d0992))) (q (q (w 0xff416a809300fa 0xee4271832b11d6 0xf5c1ad85b709b2 0x14d452682bb094e) (w 0xbcc0d081a70336 0x17c048806085ab 0x1c1c0ae871a883b 0x1c8e1a2850c89af)) (q (w 0x7b40e987ef0d56 0x1dfa405c4d70b96 0x202c54cc73302b6 0x202c02e813c9017) (w 0xcda54dc3f50176 0xca40494a9d858a 0x2cc54d83610852 0x68420e84a70a6e))))) (q (q (q (q (w 0x293417982bb034e 0xd1437a4a9b8a6a 0x1bd6460850d069e 0x7c40e987ef0d56) (w 0x23ac20e84a71536 0x1ea20f8c1a70342 0x160c06887af1162 0x20ac2ef86e3046a)) (q (w 0x5ec2df81d70c32 0x1cf43c487bf0f92 0x107423081f10eca 0x69c29b81fd11d6) (w 0x106c16a85b50342 0x6ec13d890904ea 0xaec20b81ab036e 0x2cc1798217149a))) (q (q (w 0xa7a0f8c5370a6a 0xc9c19582d5827e 0xc6c18f82d48837 0xfd405d841b09be) (w 0x105c548828106c2 0x16d429b80b3042e 0x293417982bb063a 0x3441d942d58a6a)) (q (w 0x10d42c184108837 0x7540bd87ad0f86 0x1ad4355883d0cfa 0x49c02e8092883b) (w 0x1bd2093c04b00fa 0x56c39e872b083a 0x26ac26b80610df6 0x49c04880270016)))) (q (q (q (w 0xd841fa83bd0776 0x404526835b082e 0x14d4059821704ee 0x1bca093c8eb0a6e) (w 0x1076397827782b2 0x1cd439d868f0e65 0x24c264841d02b6 0x48426f84e30656)) (q (w 0xd6c093830106f2 0x69c0cd84a707ae 0x14dc059821705aa 0x7c418e85010342) (w 0x14d452682f30576 0x97c1fe412788c2 0x9a16ac2b503e3 0x198c19c805f01ce))) (q (q (w 0xf5c16283b10cea 0xcd4039873481cf 0xd14117862d0cc6 0x1d7c3a987a902f6) (w 0x2562073c24501ce 0x1c3c062c0c511d2 0x256226bc7a70ec6 0x1c240bd822f105e)) (q (w 0x39c3a8875d0f32 0x2c280819709ae 0xbe420f83070b6e 0x2cc122835b03fa) (w 0x1e64062870881cf 0x229447540c58eba 0x275421e89ce8cfb 0x1da42e383450076)))))) (q (q (q (q (q (w 0x1d143ad87610eca 0x18c433186870cfa 0xec433c86750ce2 0x1cd2347c3d7058a) (w 0x314347870b02aa 0x39c4dd850109ae 0xb6c17383f905ea 0x10041bc82d503e2)) (q (w 0xd6c0fe84170a36 0x15e42308245149a 0x31629b8535024e 0x39e38681550e6d) (w 0x7c638a81550e85 0xd1423c80e7086a 0x160c37042d58b8e 0xb543e487af0b7a))) (q (q (w 0x160c2e386e085ab 0xb543cd879f0f46 0x19f431785df0d12 0x286c38142d587ae) (w 0x1c3c0b2878689af 0x140426bc4d705aa 0xd841fa83b90b6e 0x15e41228461018a)) (q (w 0x14d40fe8417024e 0x275a062ca4d0a6e 0x248c27f83b90976 0xc8c1aa41278a6a) (w 0xee41b0841f09b2 0xbb452685350b6a 0x137c13d82168d1f 0xd54180832313f6)))) (q (q (q (w 0x14dc29a82ed0166 0x1bd609380c50d1e 0xfd40fe824509ad 0x92c16a44d788c2) (w 0x1d943df87110f12 0x66c013805f1016 0xac26b8579094e 0x9d413d80bb028a)) (q (w 0x2cc0fe84171212 0xfd42db85010a6e 0x118429a83bb077a 0x6ac192832106b2) (w 0xd54191831909be 0x1a3c52686f506c2 0x23ac09380c505da 0x1a3c2db8501042e))) (q (q (w 0x14d40598127018a 0x6742bc402b8a6e 0x1a0c15d84c510de 0x24f427c83b906c2) (w 0xae29a8a4d0056 0x316049815b0839 0xcd2015c02b1169 0x7b43bf4127868a)) (q (w 0x92e2838509068a 0x23b216ac1610e2d 0x13dc26d43598b8e 0x228c2d944d7863a) (w 0x1cba347c585051a 0x1f4a37ac77f00e6 0x136c17c84e30d46 0x1a8e1a285c709c2))))) (q (q (q (q (w 0x77c0ed804b12b5 0x1c2e1408a650df7 0x16b42d483a30ab5 0x14dc3aa855e8e8b) (w 0x1d4e27e81da8ea3 0xb5a3adc0b30859 0x1204252475f9332 0x1e1c16287808ec3)) (q (w 0x1e9e240849e8f33 0x202e0ce819703b5 0xe0a451c2bd0949 0x229c2ad48e9872e) (w 0x13bc28945598ab2 0x23b61be8a70914f 0x29624acc8d10669 0x13fc251495b8a02))) (q (q (w 0x286e2a885a893f7 0xd72532c2c50eb9 0x256a54dc2fd05f6 0x1404402495b836e) (w 0x2a7e0db84e0900b 0x2282462c53f1189 0x6dc40548a185e6 0x2a8e0db87529543)) (q (w 0x2c527c183149d 0x1dc0054aa5836a 0x77c554c079154f 0x2a241534aa5954a) (w 0xbbc28783549513 0x840f0450f8646 0x252c2da8aab8036 0x1142556c241047a)))) (q (q (q (w 0xe8c4b78321108a 0x2ac60cd8578955f 0x2ac42ae839f0c49 0xc1c08f84289563) (w 0x2ad615c83569567 0x120a55bc4a90a11 0xcc07c452f8a5e 0xec441f83329573)) (q (w 0x20fe14c8a4a8667 0x292e2d48aaf0b59 0x25ea557c4f90a2d 0x5943804abb89f2) (w 0x2afe14c82d4957b 0x1cba560c4ef0b51 0x7e4561c6ed02ce 0x2b1626084f9114e))) (q (q (w 0xaea563c83d0cf1 0x4842134ac986a6 0x25d400382d89597 0x59c3764acd870e) (w 0x2b4621a8736959f 0x119437186630fa5 0x25f439b82f90b16 0x24dc2e084f311ba)) (q (w 0x24243968a530e82 0x120427f831d0a7a 0x2b4e25d849e92fb 0x51638b82870289) (w 0x61410b8009151d 0x242425b849f0312 0x120427f84e114ba 0x3ec440856a94bb))))))) (q (q (q (q (q (q (w 0xc243f9897d0d8a 0xaf420084650b16 0x120429a853f0e66 0x29a2440c7410b82) (w 0x220439b897d88da 0x6940d382d70e7a 0x127c4cc84a7096e 0x120427f81bd030a)) (q (w 0x2ac395872d00aa 0x2cc10980af014a 0x6941204881800e 0x8c012821714d3) (w 0x2c16882d3124e 0x13fc24080551102 0x2b5655e872e9103 0xdd429a83a501f6))) (q (q (w 0x120418082bb14be 0xc7c0468ac294bf 0x68452f83090632 0x640118927034a) (w 0x204416982d11526 0x15424084ff1102 0xb5c00383829103 0xb4c1be800a94bf)) (q (w 0xaec1808a5e9587 0x25141bf800a95af 0x2b0c56b82b505a2 0x154440853d0eaa) (w 0x220624084ff09a2 0xdfc56bc3070015 0x207c0ea49b19362 0x1cbc0f686a295b3)))) (q (q (q (w 0x13bc39e81850e52 0xb444cc89b1126e 0x1ccc15e82b7059a 0x13fc440831d09b6) (w 0x25f416b46a38902 0x25f600380af0156 0x15544be88f30015 0x136c18383750a6a)) (q (w 0xc7435182bb0eaa 0x25f624084ff1102 0x16642cd84390289 0x16e42c187f30daa) (w 0x14d43a1853f074a 0x14c16b83711306 0xc2423280050092 0xaec373897d0e6e))) (q (q (w 0x136c18e84e30d46 0x1ccc24084ff1102 0x260c52e41458e82 0x10e624082b90eaa) (w 0x85c0c48a69093d 0x24dc1e3855f0a6e 0xb5c21c82bb09e6 0x25fc00280090376)) (q (w 0x120427f814509c2 0x10e44ed8936878f 0x25fc24082d31586 0x13cc49b4439828a) (w 0x1a8e24082bb14be 0xae427f88f312fd 0xcfc4c048818902 0x178436285070686))))) (q (q (q (q (w 0xf941d886750ce2 0xd6c1cd80fb0e02 0x1cf429a85c1034a 0x22042c684ef0aaa) (w 0x8c351838914a6 0x249c16b84a70032 0x11941e384390e6a 0x146c39c87310e6e)) (q (w 0x1ccc15e848109fe 0x5144bf84e30e82 0xae41ba8904867f 0xf6c1f1864e878f) (w 0x19c44c783b10cb6 0xd2428386ab10ae 0x6841ad808d0dda 0x13cc39e89370b82))) (q (q (w 0xc2c341832b0646 0x2a4c00c83c70576 0x4ac49382d7094e 0xaf439c87310e6a) (w 0x25fc27187410e66 0x100424084ff028a 0x14421c4019867e 0x138419f80191162)) (q (w 0x6624084ff028a 0x74403081e50119 0xd1c19b433f83ae 0x23604686ed0996) (w 0x2321a4c5850dc5 0xcfc30e8665032a 0x22240dc80470e52 0x13840d58733057a)))) (q (q (q (w 0x4ac17582e5028a 0x644cc8177059a 0x10aa1e3c48109fe 0x14f449b80af0b42) (w 0x93a21cc37f0a6a 0x29c07d870107ca 0x85429e835b146a 0x6240c2872b14f6)) (q (w 0x13bc39e85c1032e 0x14fc24084ff12fe 0x2c21c83610abe 0x266439a812b078e) (w 0xb9c16682d105d6 0x5144bf8019056e 0x6624084ff0e82 0x13fc053c2e71235))) (q (q (w 0x249a095c0190902 0x2b0c09581458976 0x4ae00c848109fe 0x127c012818511ed) (w 0x6424084ff0976 0x154c27f82bb063a 0x29c240853d0032 0x6424084ff0256)) (q (w 0x2c1688144804b 0x14d429b8ac30166 0x6424084ff004a 0x13fc48e8416804b) (w 0x247400c412b8902 0xaea0a2c48109fe 0x85c484831d014e 0x1424084ff0aa6)))))) (q (q (q (q (q (w 0x51400c80250012 0x6424081450056 0x23440f833e814f 0x21c439481950332) (w 0x1ccc0d581b9008e 0xb344d8404782ee 0x13fc270831d0576 0x1d5429e8025000a)) (q (w 0x11a046c481014e 0x25fc44482bd08c2 0x23425d849f00aa 0x120400c812b004a) (w 0x21bc48d404789fe 0x65402384f10576 0x1544bf84bb093e 0x940538755011a))) (q (q (w 0x6624084ff0032 0x120400c88e30fd5 0x16143a1401989fe 0x15fc3a040258e5a) (w 0x1f3a023c3d707be 0x141a046c5bd0b86 0x2c41e740a78d56 0x5162f3859a8257)) (q (w 0x93e1e582e9121d 0x76a168c5010b6d 0x2ac10d433f809a 0x3f21b0c241047a) (w 0x7821e3c02d01ba 0x24bc19a433f867e 0x1ccc030834703a6 0x10e623087290dda)))) (q (q (q (w 0x1cec265c0190e7d 0x15e41cf89e48bcf 0x66c0f0439f8afe 0x164c28546838342) (w 0x1a1c35586e308f2 0x1a8e2e388570cc6 0xbfc415804103a5 0x10d42c986590dc6)) (q (w 0xaac4ea84790c0e 0x6cc30a865c8b27 0x160c2c2804105fe 0x1a1c41e87f303a6) (w 0x139427385930d1a 0x171c286850b090e 0x18540b981b28b27 0xbfc32d865d0c9e))) (q (q (w 0x275423c8041087a 0x1a240e985830b0a 0x1aac359883d0fe6 0xaac15f85930d6a) (w 0x117c3518335066e 0x12c2020c3450b8e 0x5ce24382a9057e 0x254217fc15b159d)) (q (w 0x10d436f86db0542 0x227c28544b18b06 0x1fcc3fb86ab085e 0x13cc2d64593868a) (w 0xef61de88328c9f 0x214a346c46d1051 0xbfc20e46a38a02 0x11062aa8440883b))))) (q (q (q (q (w 0x882233c4671261 0x161454b42218a3a 0x1ad62dc884c8a3b 0x298a20dc46b0835) (w 0x13e4453446b8a06 0x20a61f78970903f 0xdb2419c45d13a9 0x122c2a5436d855a)) (q (w 0x1b6623286d88a97 0x1ac20b9c2c502e5 0x16e446546b18b82 0x1fde2e387f6909b) (w 0x28f2429c48912c5 0x12244db4881890e 0x92e2e3824a913f 0xcca354c4870d51))) (q (q (w 0x117c2c9433388d2 0x1f4002807e8b27 0x1fe225882880fb 0x49a414c5bd1065) (w 0x111413c412788be 0x20ce2c0884c84f3 0x26723fbc45f0fed 0x13fc519484d89fe)) (q (w 0x1a3e2df868e914f 0x164a465c5c11271 0x19419b45938b8e 0x19622e82c5068e) (w 0x25b222ec1530e49 0x120449247258036 0xb1424948e38fd6 0x23de34b82ae91e7)))) (q (q (q (w 0x1f0a482c3190611 0xf4a48ec7a3058a 0x6c120492585b2 0x24c61628732925f) (w 0x95237dc0510df5 0x1f3a12ac6010c66 0x6f2300c7c30952 0x136c26c863380aa)) (q (w 0x2154319897e8f9f 0x24e6161835c8c67 0x1f063e084a90f95 0x1db23afc75f0949) (w 0x13bc3a247cb858a 0x258e06f823e92a3 0x14924b6c2110ea1 0x15043e2497186ca))) (q (q (w 0x12a42b5497d8f92 0x48c3ad827e933b 0x6dc280870a8eb7 0x24461bc89109363) (w 0x234a4dbc1210851 0x1e40f148d386b6 0x13744f184de93ab 0x278e108827c93b7)) (q (w 0x8444e38021047d 0xf5417386c893cb 0x36c07d42e7879e 0x28ce21084e08d93) (w 0x1572497c01d125d 0x1404270455d8422 0x20142808888946b 0x294e070823e947b))))))))) (q (q (q (q (q (q (q (q (w 0x1d7a52ec18f0479 0x1b5c35a4a5f8312 0x167236bc5b90b02 0x1b54462c411118a) (w 0x160c40687f30d02 0x29a623086d694c7 0x262a54bca2f13dd 0x1fcc4aa498b858a)) (q (w 0x160426549558b06 0x15e4516857e9587 0x22041f18568959f 0x8c2440c5b910a6) (w 0x5142934adb840e 0x199419c41458b02 0x19141534add92e6 0x9640c082408c8b))) (q (q (w 0x2b86236879a95bf 0x2b8e3ce817b0eb9 0x222a3efc7df03a9 0x15442bc4ae589f2) (w 0x5dc0d581da95cf 0x2bae05f83ce95d3 0x3060bd80c10e1d 0x16ca387c5df0cc1)) (q (w 0x2bb60bd8a85950a 0x109a577c09f0a55 0x11b41bc88c705ce 0xb94176868c95e3) (w 0xd262dd834895e7 0x2bd616280730671 0xa9a57bc0d10465 0x14fc45b46178c2e)))) (q (q (q (w 0x1a6c2b586210922 0x241a45bc7e50bbe 0xb1457a849505f2 0x2bee18084dc95f3) (w 0x25c57ec2050469 0x122c112817495ff 0x2c0e3188af69603 0x22a361c5bf0d85)) (q (w 0x14e2582c08f033e 0x56c39a4b078422 0x10ec3294b098f02 0xa4e14988129617) (w 0x1f9e2b787e7054d 0x1fca409c1b7107d 0x36c4814b0d88c2 0x26f61a589bc9207))) (q (q (w 0x2c3e21e843b0ca9 0x2c2a588c30709c1 0x36c1204b0b887a 0x146c1b04b138326) (w 0x2c5e009817e962b 0x1772530ca6108f1 0x2c6e0f48b198492 0xaea58ec1ab0a39)) (q (w 0x5ec2484b1f9332 0x1f4618b87d09643 0x13b244bc37f112d 0x2a4c16b4b23862e) (w 0x2192549c999094a 0x4242e6486580ee 0x2c9e2598578964b 0x1204569c18515a5))))) (q (q (q (q (w 0x180c2754b298a02 0x28a651485b289d7 0xe0a57dc4f115f5 0x23121c1c53d0eaa) (w 0x16da462c8490cfe 0x3342e64b2b89fa 0x2cbe25b881e965b 0x3a2598c4f313b1)) (q (w 0x25ec4224b33816e 0x153e1c7854e966b 0x13d426089d90afd 0x1a5c23e44f584be) (w 0x2ce62a885aa966f 0x173a59dc5c11339 0x173e42a802b09c6 0x35400a82af0929))) (q (q (w 0x81452286090bd6 0x8bc1198a8703fe 0x2bfc485401582f6 0x7fe2d98631040a) (w 0x20f4361822b03a1 0x1a3c2df85850b66 0x21bc19382ba840b 0x12042e745eb8a2e)) (q (w 0x31c066887c8b9f 0x75c0a7823490df 0x2bfe0828b24829f 0x53c14881790baa) (w 0x20f4486826d0a3a 0x16142d985e50c62 0x14760638b2c829f 0xfa423c4b2582a2)))) (q (q (q (w 0x276427989b4965b 0x153c2954b3d87f2 0x1824360847d0a4e 0x18822a7c5d50bba) (w 0x1af42a6462b8c56 0x15bc15783e70ca2 0x15362e184910ad6 0x194603680670bb1)) (q (w 0x85a35ec1ad03a1 0x288c2a646c18166 0x18b4314869d0d8a 0x13bc557454d845e) (w 0x12042aa8b1e9447 0xe742f54aaf89fe 0x223623d888c8bd7 0x231258fc1ad10dd))) (q (q (w 0x23162c28435021a 0x23120a2c4e30289 0x20b62c2810d105a 0xfae302867b07d5) (w 0x252a302c3511591 0x29d411e833f1556 0x68454b467b831e 0xcfc55648c5833a)) (q (w 0x2ce4179896e952f 0x124a555c60b15ce 0x13cc5574aad82ee 0x12d41a98518955f) (w 0x12e41fc857e9593 0xb042474b3984ba 0x2d060c08360967f 0x1ec21cfc39f0a25)))))) (q (q (q (q (q (w 0x1b4c10647b18b02 0x6d60da89a88da7 0x45e2e985f3022d 0x1b4a4d4c1bb0015) (w 0x1672369c16f013a 0x23325a1c4350b06 0x10d42c1873f06ca 0x484005873713ca)) (q (w 0x2d164368101023a 0x18ea3d8c5830f61 0x13041cf4b47858a 0x27525a5c1f91693) (w 0xc044ec49d5836e 0x2c01486c8969b 0x21b42bd855d074a 0x184c0d946c984ba))) (q (q (w 0x2c861578b20969f 0x1ec43da85870f99 0xbe40d589068f63 0xb1457a81d7092a) (w 0x6ec142490782f6 0x2d4625d84a295eb 0xff25a9c3a30ab9 0x15ec2bc839d05e6)) (q (w 0x2d5e26282ba96ab 0x14624aac43512a9 0x94c3814b5983f2 0x22b438342538e26) (w 0x6040f047138e26 0x1abc28648ad83e6 0x20ee0bd883a8d5f 0x144a5adc5870b65)))) (q (q (q (w 0x2d762da84c103f2 0x2d725afc4a7008d 0x134421544f589ea 0x16ac13f85ad08fe) (w 0x20fc22482990242 0x1346261851888ff 0x137241fc1ed1229 0x240a48ac5b5060e)) (q (w 0x7b437a490384ba 0x2b46568874296c3 0x16b25b1c33d0c95 0x2d9627785b5166a) (w 0x205c06f819b0481 0x8444cb4b6784ba 0x7e4434824096d3 0x2a72434c5b504b2))) (q (q (w 0x1cf256cc17b15b2 0x242a5b5c1ed158a 0x10c44134b6d83fa 0x1ed62c287b496df) (w 0x2dc624584870ad1 0x182a5b9c4410575 0x12cc2bf4b3d967a 0x167418a895e96eb)) (q (w 0x28c42bf45998b32 0x28c602e89d892bf 0x28b25bbc1a10121 0x2c9c2bf83f911c6) (w 0x2d5a471c4b30b6a 0x154c0488089064a 0x2c9e2bf857b0342 0x26d419583231609))))) (q (q (q (q (w 0x2d5e30583f913b2 0x2de601881950111 0x2de25bdc0310111 0x8444e38285009a) (w 0x26ac40849c780b2 0x28bc4f64b7984fe 0x97401888730342 0x168c598857a945f)) (q (w 0x14003812c9663 0x1f242c2877496fb 0xaec25f857e96ff 0x13042bf4b8193b2) (w 0x2e1605c82ba9707 0xaec05c83a30281 0xa742bf857b098a 0x4fa5c3c25d13b2))) (q (q (w 0x280a5c4c4430172 0x280e2bf857b098a 0xd825c5c25d13b2 0xd862bf860b0336) (w 0x90410d819b15cd 0x16c09f80ef047e 0x9741b088fd0016 0x66407b405b889a)) (q (w 0x16c05b80d70482 0x86e08d800a80b7 0x23f4411825d00b5 0x162c3da405b9716) (w 0x2e3612c89868f6b 0xb2a4f9c25913e5 0x184c32b81b31106 0x41c0858a470bb6)))) (q (q (q (w 0x186c0eb42a98552 0x5b40b581d68c37 0x216e2da885a9107 0x213e427894f0015) (w 0xa024a7c1190015 0x28e614382a31472 0x22a43cc8790469 0x16d457c4b8f80b2)) (q (w 0x2e1e02e8b8695f3 0x216c277897b16e5 0x2e461a887ec96e7 0x21a25c9c17711f5) (w 0x2e4606f89f31722 0x16d40d28197093d 0x29e60c58a78972b 0x28825cbc5b50902))) (q (q (w 0x81c4854b9987ea 0x28664eb8a189737 0x6ac23d8a330501 0x5ec1628a85092a) (w 0x1a742da80190e76 0xc407b4a338dc6 0x86405b80ab04be 0x28cc16a812104fe)) (q (w 0x1cd439587330b96 0x1a24414898a9467 0x18741eb86730cca 0x74412f8b270c32) (w 0x2de414080290356 0xd140b087170242 0x1cfc39887270e66 0x1d0c561873b0b02))))))) (q (q (q (q (q (q (w 0x130412f839e96f3 0x1cf45cec5b503f2 0x2b0c39d817b16f2 0x1cac3a180611466) (w 0x17c23787350e5a 0x32c4fe82a696f3 0x1b6c32486470a92 0x18aa4fec24d0b66)) (q (w 0x27f4561873b02f6 0x9fc14081fd0356 0xf7c0b087170242 0x1ce439587430e82) (w 0x1cd439687270e62 0x1ac0388b7908de 0x1072315c7330b96 0x1ca4237872d1466))) (q (q (w 0x129c5ac49fd82b6 0x1bb439e869b0926 0xcec1a383450c32 0x5ec1628ad903aa) (w 0x1cac3a18ac30e76 0x1ccc2da89fd0e6a 0x27f60ad87290c56 0xa04519c12105a9)) (q (w 0x74c0d5846f0e5a 0x2de62e585b3107a 0x191430c85910d8d 0xf7c39d817b03aa) (w 0x1d0c3a0824d1586 0x27f45bc87350e56 0x56c39485cb0c56 0x17cc089459191ea)))) (q (q (q (w 0x160c3a141138ba6 0x18ae2da8a928be7 0x3da363c47f05a9 0x2d5c10c80a50156) (w 0x28cc13f825f0062 0x1ca439b80610d8e 0x16d452c49fd80be 0x27f60ad89fc94b3)) (q (w 0x138c02389470b59 0x1aac286883f094e 0x18743f783450d12 0x2b140e9873d04be) (w 0x1b1c51982810356 0x1ccc2e587350e6e 0x1b1e0ad872913fa 0x12a439e81f9103d))) (q (q (w 0x7f4544854d094e 0x146c126858d0b96 0x1b1a2a6c0190e76 0x276445a46c791ea) (w 0x251e2a88a1b09e6 0x56c2c886c70e59 0x83c47e800a8b23 0x26ac237812104fe)) (q (w 0x2a363c1610e2e 0x28ce06d89fd81ae 0x278c10881bb132e 0x1cb40ad86c6932f) (w 0x16aa2c8c15b0b22 0x1b1e21784711386 0x2a1424881ab13ed 0x1b8c34e85b502f6))))) (q (q (q (q (w 0x12cc391873c9387 0x23fc27189c30e76 0x205c2bd84a70a7e 0x160c3f986ab15a2) (w 0x1ccc23687370e86 0x27de395825f07ea 0x18c431088751509 0x254c3fa4b798b66)) (q (w 0x20cc29283e908ea 0x195c39f847d0a82 0x1cec14980190d2e 0xa9c5bc817902f6) (w 0x1aec4fb8741049a 0x16cc37086650c8e 0x1c9c1d485cb101a 0x160c39587330e72))) (q (q (w 0x1fd623687370e86 0x1cec2c381ab15d9 0x251c510873f13c2 0x1cac236873707ea) (w 0x27de1a08b2c93c3 0x254e20989530821 0x1ac32480970225 0x40413f8a3903fa)) (q (w 0x6439f89f712a6 0x5e40bd82a70e76 0x191c41e81610d8e 0x16cc5bc86810d12) (w 0x1c9c39685cb101a 0x28e612687390e62 0x18a40e888750c41 0x188c2f647ef8fde)))) (q (q (q (w 0x26410f80d5041a 0x342ef86210466 0x4640e8800b0c32 0x26ac13e827f0356) (w 0x58417f87170a9a 0x5ec3f78641054e 0x161c39f80190e76 0x27843a0824d1472)) (q (w 0x172c075872b0fea 0x11b439b872d0752 0x664120454d8e66 0x254a2f6c25d01fa) (w 0x6ac03882810202 0x23ec0bb8a8503aa 0x12c4340883d07d2 0x21fc3a0897316b6))) (q (q (w 0x172c568874316ce 0x37c39987390e4e 0x1cdc4cb873f0b0e 0x1aac41f44b188da) (w 0x138c27787f30e7a 0x161c2588b670e8a 0x1cdc2a689970e7e 0x1644236872d0e66)) (q (w 0x12c60ad87290b96 0x1b1c2b788d908f1 0x20343f986890d8a 0x97c5c1454d8b6a) (w 0x16d4278893a8b23 0x1b1e4ec85908c47 0x2c3c50547458c46 0x1cec25384ad0a32)))))) (q (q (q (q (q (w 0x152400c856f0bba 0x1b6c39f86890d8a 0x16d4419880d0fe6 0x1c9c0f381e50b96) (w 0x7b439e87390e62 0x12b63a083df0e86 0x1fbe42b86711315 0x1b1423c858f0ad9)) (q (w 0xaec1c487ef0d0e 0x129c28c833b06a6 0x1cec162817b0ff2 0x160c2c08ac30e66) (w 0x1d0412683df095a 0x16d43a187450b1f 0x1cd439887270b96 0x7ac37686230e56))) (q (q (w 0x56c39481ed0e7a 0xd4c52547f583ca 0x1bb43fa8a2309de 0x7ac0f681e50e7a) (w 0x1fd60ad87290962 0x16d428984e311c1 0x172c3f986d503ca 0x23660bd88f290eb)) (q (w 0x172c12683df0add 0x23ce162849491c3 0x292a43ac43510e9 0x207c51184ef05de) (w 0x226c4ca86c891f7 0x21b42bd884f16a6 0x12b2364c25d13b2 0x11bc364884f854a)))) (q (q (q (w 0x265c311873f0b02 0x1cb439e86ed0e86 0x7ac0f681e50e6a 0x1fd40ad87290962) (w 0x2dac4cb89508d93 0x1b240f6872d0e7a 0x12c40ad87290fea 0x1824590873a8d93)) (q (w 0x152439f8a450032 0x1d04126856b10fe 0x129c362869d0982 0x160c43a87f30dc6) (w 0x1ce439385cb0e86 0x11b439b81ed0e7a 0x1cf40f288fb0e56 0x1cf43768b9103da))) (q (q (w 0x12c40f681eb0d92 0x1cea258c15b0e52 0x15e425d84a71386 0xa9c2cf824509c6) (w 0x1fcc29f86470daa 0x2b442c189550b66 0xa1c3a185cb0e6e 0x177432e898e8d93)) (q (w 0x91c27384e502e6 0x20a4153883f0a1a 0x199434486470d56 0x172c40685b30fe6) (w 0x28c45934173868a 0x18412f80310112 0x1cfc39d8ad900be 0x5842c08ac30e2e))))) (q (q (q (q (w 0x1004399834502e6 0x1ce439385610d92 0x179a0b9c2870e86 0xf7c3f388330952) (w 0x1362273c5cb049a 0x10ac582852d10e2 0x2724180805d00be 0x276451681210082)) (q (w 0x15fc14f804707f2 0x1ccc0ce81a10af2 0x1d04364817303f6 0x1ca42da873d09ce) (w 0xbfa020c743050e 0xd1c56c40478e8a 0xbfa0b9c6ed00c2 0x10402381fb83f2))) (q (q (w 0x1060ad87350e56 0x88406980390bb1 0x8cc30b86450132 0x1cec0bd87f30c42) (w 0x21fc2a3873f0032 0x190c31487e50ada 0x9341ef82a70c82 0x1ca42e580410e82)) (q (w 0x1d0c3988727050e 0x1060ad87350e56 0x1cf40f587450dd9 0x7940ad872903da) (w 0x1bb4311858f0082 0x7940f681eb0e7a 0x1cc439587430082 0x16d439a872d0e4e)))) (q (q (q (w 0x12c40ad87290b96 0x1d7412687a08083 0x88605c80fe808f 0x56c55f44e78576) (w 0x1aac1eb895e8b1f 0x17761a287f30fee 0x12c40ad858f0e59 0xfd445a40418082)) (q (w 0x1cdc3a189550a7e 0x163e2e5828708da 0x69415d87ed0441 0x144c4bd830b0062) (w 0x1c5c0f286530e7a 0xbfc1538a491372 0x15242a389f702c2 0x138c2c78741049a))) (q (q (w 0x1a2432386d50b3e 0x160c40685b30fe6 0x16d43a18ad112aa 0x1cc439382870b96) (w 0x11b439b872b0e72 0x56c3948abf0e66 0x12c40ad80410e5a 0x231443880928083)) (q (w 0x16426b89150906 0xbfc01889c7145e 0x21b4481800b0b6a 0x56c39b804104ba) (w 0x6542ae823c8443 0x16441cf857907ee 0xe7e12e85b50982 0x2d141cf88f50441)))))))) (q (q (q (q (q (q (q (w 0x9743a187350b96 0x56c16a815b0082 0x21fc0fe81448443 0x1cfc142891508f6) (w 0x11bc47881bb09ae 0x5163a185cb0b6a 0x1640498b890c09 0x11bc0fd82ff0062)) (q (w 0x21b45a2800b028a 0x58438b825911fa 0x1cd43a182870b96 0x104258815b0442) (w 0x1cb4258815b157e 0x2da439f414582b6 0x1d0c56887410dae 0x11b406f828716ce))) (q (q (w 0x56c0a2872d157e 0xed2020c0410962 0x34c008849316be 0x6bc12385d50b9a) (w 0x1c9c41d8a850d86 0x203433b87390e62 0x5ec0ff86e30d3a 0x462c285cb051a)) (q (w 0x14ac04f83650229 0x1cfc23e82071736 0x17542e786090be2 0x6ac0d782470e76) (w 0x1c9c10286c30022 0x1b54146872b0e72 0x172c37086bb0fe6 0x1cac10281ad0b0a)))) (q (q (q (w 0x7b45a4873c8023 0x4bc2da801103ca 0x46584825f0e86 0x1d0412684ad0d85) (w 0x16143958b090022 0x1cca008c2d50e86 0x1fcc39e86ab0e46 0x155c25385891702)) (q (w 0x2aac2bd857f0e7e 0x20fc399411593b2 0x16b43f984e30d56 0x45439f844d0b12) (w 0x97c5b585cb1556 0x45616a8ac50e7a 0x138c2b687e9107d 0x11242d585ad0a7e))) (q (q (w 0x9342e5873308de 0x14fc560414587be 0x1cac12685cb0db6 0x11242d641fb87be) (w 0x7ec2c5873709de 0x2c2439581450e7a 0x4408a82d50e82 0x46020815b0e52)) (q (w 0x1c7208ac5b51695 0x10cc5b7414582c2 0x209a0fdc7f7095e 0x7fe3a687b90f2a) (w 0x129c26e8b4d0afd 0xd1441f850d09c6 0x81612e85cb0b6a 0x138c2bd8b4d09b9))))) (q (q (q (q (w 0x16d42ce859f0a7e 0x166c4ec89688443 0x50a1cfc4e309e2 0xe7c26e8421170e) (w 0x81439e8221085e 0x16d451382ff0356 0xa3416a825d04c6 0x1fcc36a86ab0b66)) (q (w 0x1ca402087430b0a 0x2d72102c5cb02b6 0x7ac39e86ed073e 0x1fcc36a820503da) (w 0x1ccc237828d0b0a 0x4412e85cb0e86 0x8160ad87290082 0x20fc41485951101))) (q (q (w 0xf7c2e583450fee 0x167c19e84ea8443 0xafc4c7439f88f2 0xe7c21e8b0b08e6) (w 0x1ccc23784010442 0x6b42ea81750cb2 0x1b0c1228251144e 0xf7c39c87310e4e)) (q (w 0x203434486650b66 0x1fcc36a86c50d56 0x172c3a18585051a 0x1d0c3a08585109e) (w 0xd140fd850c8443 0x1ca4102822083f7 0x440208b0902b6 0xb5402d846e840b)))) (q (q (q (w 0x266c39e405b84c6 0x1ccc23785930892 0x1c5c02d874107be 0xa942a6422182c2) (w 0x8840f281ed0e7a 0x16c3a083df0b96 0x1fbc1c683b08443 0xec28686ab0ce2)) (q (w 0xb141ef83450952 0x16b422482d48077 0x172c01d873d09de 0x1cdc39987310e4e) (w 0x10f639f80190e76 0x7940f68b650e79 0x162c2c48737087a 0x1ca402d87410442))) (q (q (w 0x440208b0902b6 0x98c14e4011840a 0x1cfa102c0110082 0x24b43e7853f12ee) (w 0x20fc21784e30b4e 0x2b1439e87330bba 0x1aac35d82a7048a 0x16cc3f986e10c8e)) (q (w 0xa1c13185cb0b6a 0x2d5a110c72b16d6 0xa9c0ea824500be 0x2d1c3508647107a) (w 0x1cec23d817b02e6 0x1cdc39f8019082e 0x8842c585890e66 0x4414385cb0e56)))))) (q (q (q (q (q (w 0x8145b580411612 0x81402d815b0e52 0x1cf202dc15b0082 0x7940f684a7103e) (w 0x191c36282a711c2 0x9342e585b30fe6 0x2a220b9c7410e56 0x207c0f2861704ce)) (q (w 0x1fe425384a90e7a 0x6439d817b058a 0x5cc2c487330e7e 0xf7c2e5872b049a) (w 0x1f443fb41738e82 0x27ca110c5cb107e 0x13bc503891513fa 0x1ccc23782210e7a))) (q (q (w 0x6b447e86030d4a 0x94417f8a270356 0x1c9c2c682a7048a 0x5cc3a083df0e72) (w 0x1aac2d98647050e 0x139a110c5cb0fe6 0xc42778a0712f6 0x216c0b0871704b2)) (q (w 0x7b40f5873d0dda 0x5cc2da822103ca 0x35c56b4221850e 0x14b4411823f0856) (w 0x224412c88fd0a5e 0x642da84490f9e 0xec39e82d509de 0x1cc439382630b96)))) (q (q (q (w 0x6439d87370e66 0x2dcc376403b8e7e 0x7940f681eb0e7a 0x162439b873f0076) (w 0x1d040b982210b16 0x56c39485b500b6 0x4414380411612 0x16d43e74011840a)) (q (w 0x81c5458a868077 0x14d4360853680b7 0x5402d85e682e7 0x5639c8727049a) (w 0x1d0400a8b910e55 0x2dac39e86ed002b 0xea407581ed03d6 0x1a742d985e50c62))) (q (q (w 0x11b439b858b0dc6 0x120c01d405b850e 0xfd43058b311442 0x6b41eb81fa8077) (w 0x2e4451389f30e7a 0x934128872b01be 0xbfc122803b0e82 0x98c143805b054e)) (q (w 0x191c39c87310e4e 0x162c3f986ab0b66 0x172c399846d0e6e 0xe8c4b784508077) (w 0x16d42d485ad12f6 0x1cf4376885b09de 0x16e0f281ed03d6 0x1134293847b1289))))) (q (q (q (q (w 0x138c2d485ad0a7e 0x81c562873d107e 0x2d9c39589470e7e 0x162c39985cb0b6a) (w 0x25ea0fdc46d0e6e 0x16b421c896f03f2 0x1562102c5b509de 0x12a42d4873b0032)) (q (w 0xd1441f850d09c6 0x7ec3a082050e7a 0xec02d81610e2e 0x16cc41e880d0cca) (w 0x1b8435d87f30d56 0x172c23687370b16 0x130400a403b8e66 0x7ac39e86ed10ea))) (q (q (w 0x18c41d480eb03da 0x1b8c34e85b30bca 0x1cdc3a1828d0b16 0x289a00ac5cb08da) (w 0x26e41cf872b035a 0x1d044fb8567049a 0x1b0c12282250bf6 0xa344aa853f002a)) (q (w 0x1b5401d874315a2 0x20342d987f30d12 0x1ce439987370b16 0x4423687270e62) (w 0x1040ad87290b96 0x56253881e8023 0x19a201dc5b51431 0x1c6a020c4ef0b6a)))) (q (q (q (w 0x10dc2d5805b9036 0x14320f5c58d085e 0x241a0fdc56f1636 0x1cbc2da877f0dea) (w 0x20f44068665040b 0x1d64371869d0b66 0x49c3c442218f0e 0x16d4270888b05f2)) (q (w 0x99e1fa885884a3 0x129c133881f0fb9 0x94423d84830922 0xaa2133c77f0f0e) (w 0xce423383410592 0xaa621a88db066a 0xcbc23c8a611419 0x124424a851b05be))) (q (q (w 0x137423d848309c6 0xaa417c82fb09c2 0x6fc133878f086a 0x20ec0eb81e50356) (w 0x11b43bf86f50f06 0x1b5434e82210f02 0x19943408689107a 0x20342d987f30dc6)) (q (w 0x1df43a387850b6a 0x1d643c3817b0e5e 0x276412f8a028443 0x198c34e82048553) (w 0x81633c8675107a 0xaa62da88dd0551 0x182c35082451605 0xaa423d8483168e))))))) (q (q (q (q (q (q (w 0xed41eb83df0f1a 0x11bc3bf8799040a 0x3441d4878702f6 0x49a154c7590e5e) (w 0xd143328689080a 0x12440fd88f685ab 0xb54366869f0d66 0x12a41a2858702f6)) (q (w 0x1034592860683f7 0x199409382fb05fa 0x221c28342d58bc6 0xb5430e86b303ae) (w 0x12a40fd83e707d2 0x1e340208789068a 0x1d1c3c285b5082e 0x1d643c3817b0efa))) (q (q (w 0x1e0c2c3878b0efe 0xe7e1fa82b08083 0x40438d8299133d 0xcd221bc15102a6) (w 0x10163448665080a 0x129c0f287df0921 0x5221cc8151446 0x1a7c0ea849103ca)) (q (w 0x10e419d84050c3a 0x1d1c3c281fb0f12 0x3344ac401582f6 0x10e421b833b018e) (w 0x199416a878909de 0x1df43a387850bc6 0x1e2c2c5876b02f6 0x1e220fdc47b0b0e)))) (q (q (q (w 0x79425384a9103e 0x187434f81d50922 0x541f383e903f6 0x10423d839f0f1a) (w 0x1bd43c185870f16 0xaa43c0846d0efe 0x1d643c3817b0e5e 0x1a7457c40158442)) (q (w 0x21e431681ab0cc6 0x106068817b046a 0x1a7c19e86651539 0x11ec3358b470566) (w 0x7f4050853d06de 0xf741ec835b0082 0x3443cc83b5076e 0x1e043bf86f5040a))) (q (q (w 0x16043c1878b08da 0x88400a878f0b06 0x1d3c397877d0f0a 0x5600887590f0e) (w 0x27c2020c84b04ad 0x7ee200846f07ea 0x34410284770769 0x1e0c23687810f32)) (q (w 0x1e1c397877f03f6 0x1e2442e88c10eb2 0x443a780150b8e 0xce415e88e6802b) (w 0xbe4217842a83f7 0x92a102c33508f2 0x199435581fb13d2 0x1d3c2da880d0fe6))))) (q (q (q (q (w 0xfd448d42218efe 0x542da840108de 0x11b425d803a8553 0x4400a82a90f06) (w 0x10045cc846e8077 0xd6c21542a9802a 0xf5c4ec83b30602 0x34400a84491442)) (q (w 0x1d64397846d0f02 0x97c47142d58022 0x2c3c0e685dc873f 0x290c11a814f048a) (w 0x16cc318820715b6 0x45c04e8aee880b 0xfc16382bf080a 0x1e241a28127066e))) (q (q (w 0x1c6c16a878f073e 0x3440a881530202 0xaa43c1846d0f02 0x178c33286770d76) (w 0x1d1c3c2880d0dc2 0x1bd43bf872f0efa 0x12043c5847b0e9e 0x443ac80150076)) (q (w 0x45e27a841c813b 0x206c154c1530e35 0x276442284f30b5a 0x1e0c3c78a2107f2) (w 0x2742c385890b02 0x1cbc01d84810f16 0x1e2201dc011002a 0x127c2538221096e)))) (q (q (q (w 0x13840d581d702ee 0x1d3c2da81fb05f2 0x20f440686650efe 0x7e420e409d8b66) (w 0x150c58f4221965e 0x434293827302a2 0x206c4b542d5840e 0x404204871b0a56)) (q (w 0x1bd4397815102a6 0x1aec40685e30e9e 0x7aa1cfc76b0dc2 0xfa44fb82df11aa) (w 0x3342ed86570596 0xea416a839f018e 0x1e1420082fd08de 0x1dfc397877d0e8e))) (q (q (w 0x1a242f1874f0dea 0x1b142d985e5101a 0x163437086bb0fe6 0x4041ad820483d7) (w 0x3441ef81510766 0x7ac3c1846d0f02 0x1e241a28127066e 0x1dfc246872f0442)) (q (w 0x178c3c6874f0dea 0x203434486770cca 0x3344a941eb8f16 0xa1c13f810102a2) (w 0x178c21a895513ee 0x150440686890d02 0xd1423985988443 0x1a1408082bf040a)))))) (q (q (q (w 0x3441ef835f02a2 0x8843c1846d0f02 0x7f4103835b0ed6 0x1e3c2a085270a4a) (w 0x11ec240878b03d6 0x1a2436a86bb013a 0x1fcc37085e30cca 0x1df43a38785101a)) (q (w 0x1bd43bf872f0eb2 0xaa204ec78d0e9e 0x8863b581eb88fe 0xb2e2c385890f06) (w 0x14f416ac9090639 0x239416683c30576 0x11bc3b58983172e 0x12042da84010b16))) (q (w 0xc76277863285bf 0x1f3c28781a716ed 0x21e40bb849f0c56 0x54420e826b04d2) (w 0x3443a786f50b6a 0x98c397846d0f02 0x4d3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(8,1004398384683663425),(10,8486506676690533687390),(12,16309346334),(18,138550948356126),(21,1121530463943147702),(29,75263860338618340547231838),(32,297135834935421606908995584024),(35,1116992768381034553),(45,851248503589388316),(48,9664061455),(50,12322888959833657434129),(62,11678122127),(63,9335146994218279608473),(70,16913465473),(78,5030609577408093952881040575676480),(81,990895282651816076),(83,15200693639618629533776),(96,69518842685763405895426071),(98,936845488912662559),(115,14630977626),(137,1338782645162543749576811622776838),(138,1121528813333184657),(139,1139547611097456793),(147,1504264403250921486),(148,119859250954395),(149,8191327264454456033427),(162,10469621825),(167,1427417850506677007530128195947216313386287135),(175,10469228561),(185,1099011914909302966),(186,1819509228529090594),(191,1324114368627269638),(216,1342097980676988938),(217,1342104577746755594),(218,846779546028187787),(245,9335169514413694124063),(248,16912679036),(253,827013770047649444183423926286),(255,72539681625894416395173932),(258,479173072335873061358707708801443735134222),(261,34458075451054643992690706),(262,11289920815357093109778),(269,986374640459923590),(272,9335169514405439684639),(285,824250001340702771),(293,1657386792527921199),(295,8597218688323234226386),(296,827020419139657366425326583822),(297,1116992773347090489),(298,247607352773361936419642425368),(307,3992288049820688789215128782163490623562498062),(308,389321413800308649525838088578525976551479),(315,9664200735),(316,1139534965237194939),(329,15089999657227778498594),(340,10469507103),(343,23757471843),(344,139104933011672),(345,14794739153262386675778),(357,9335169461632304152607),(360,1818799),(362,73451025209694036388372614),(367,76473524248699235866468416),(371,8191349782456284315798),(379,7969930299079226622057),(383,1179713),(393,12322848430735546228806),(398,9335147008513138966702),(409,26599578134329822517215302),(415,1071953480082833547),(420,1909594969065898043),(428,1657386792527921231),(430,2028466291749516060052333485178886),(432,9335174016363987927223),(438,282280555275775397087943393298),(439,12470512453668838203410),(449,8966135553199758000274),(478,119861331779735),(479,71939646596776410830545111),(483,972895729361297543),(486,67103316034431699526033555),(501,2434136767347830231678982132613144),(502,136903762043084),(509,1117020815256895700),(523,1139547611231699126),(525,12617969311018801094687),(526,144),(543,2515266406971510306941989988876316),(544,1139544312226996437),(553,138553297944732),(554,1139532766213939354),(558,138548935098399),(560,95),(563,12765561280205473407007),(565,127005405601962),(574,23757373539),(606,133606166683849),(611,15906660574),(612,16107405424),(613,15503081502),(616,1085498366040285360),(619,1135039063466459306),(629,33853944789819433242951714),(630,307042076661085965716877230124),(654,117570471175457090184601610),(655,93696068076206599713513494),(677,297140974714950986839901093940),(679,503638508551674704137137611096170661511202),(698,75264598406563314047271062),(712,136905372663961),(716,4237315833064344092731978464436526119039598658),(729,237503102533726),(742,14351864145614343323654),(744,14499438098204019736582),(745,14647012050793696149510),(746,1747451634491162658),(747,282280554242613596177798807570),(748,14942159955973048975366),(749,15089733908562725388294),(751,3449143),(752,3481969),(753,3514655),(754,3547451),(757,8892402621749917253808),(758,1121515066753228950),(761,138546720235550),(762,3383583),(766,3547423),(767,3318049),(768,9298276032309361516649),(770,132505379938449),(771,14315123807345938333762),(773,1139547611231617208),(775,3186987),(778,3350827),(781,38690127656586325036154894),(783,316946806048744545341571121166),(784,11437526296992653131814),(785,1085490119501545617),(786,136903694680231),(788,3383607),(789,8523413698179507732623),(792,3547447),(795,3416379),(796,12802589859298276622362),(797,13208332681418425950255),(799,11806479192865622130736),(803,3547457),(804,38690127656591273710993430),(805,2028448957264014187361744988487686),(806,3252579),(807,139102986543292),(808,122406174417886809864421391),(809,14942313105852063088706),(810,15052993570294320398402),(815,3088719),(817,3481935),(818,3514703),(820,1085498367919538394),(822,2908499),(824,3383639),(825,3449175),(827,3514711),(829,8781690611767021273263),(830,11437765008663691845682),(831,3416411),(832,3514715),(833,130857521504398),(834,38690127629586719383674911),(836,3514721),(837,4908892835657731691631724427624587),(838,1094495120471548102),(839,4612109392530448465962),(840,1544791853705740358),(841,2454458798286921186300601679102022),(844,3023207),(845,3449191),(846,3481959),(849,129755929600175),(851,277331515718236839119298248748),(852,2454431560583041301546289728946210),(855,38690127742186057527590960),(856,36876702132791713634959448),(858,14020088512500852293692),(859,7969930299079227023496),(860,3416435),(861,3449203),(862,11142099159290017587238),(863,888879638002563292213115723846),(867,136905372565657),(872,4237612569590951963057511799170157659135107154),(873,282270278373146871828672757766),(875,4612231017210527318076),(876,38689869442725882091987023),(877,38690127778221451616387128),(878,3383667),(879,228707009511518),(880,230906032767070),(881,233105056022622),(882,2028466291749552967052931537059858),(883,133605831188693),(887,1504246261309063238),(890,4295352335),(893,8781442908837834277003),(901,8781496958631842013354),(903,2744631),(905,136349642858551),(914,999917328870269063),(936,1135043461848514738),(937,1085464278964977830),(938,133605831123122),(941,8191340768108727459987),(943,8781690634858845749382),(944,1094505566838505638),(947,102816284008602),(951,1135026965348048954),(972,1035945567341568064),(979,1094505566905884838),(984,138554707230843),(986,138553095839803),(992,9150675058121249792105),(997,837726161378795578),(999,1071986468854382766),(1001,1504264403250921542),(1002,196819561537603),(1003,196819561537571),(1004,14832836817),(1005,3383655),(1008,1697887849535553558),(1009,16175128798),(1010,3449209),(1013,133606233923782),(1014,119311441690777),(1015,4605259069371606841755806892291028983633952802),(1016,13872496542763753201752),(1017,227057742069854),(1019,549501283120906319),(1020,316949223900487379383126261798),(1021,100617260687510),(1022,12987485179385716899920),(1023,119311240405195),(1024,8929061901822569136274),(1025,1094475876802961555),(1026,102816082608270),(1027,11142297321521979711530),(1028,9335147008512400974026),(1029,130854300278954),(1030,235304079278174),(1031,8191322754810400415879),(1032,1094477525801844870),(1033,1139531114798768285),(1034,139104396050640),(1035,1121523864993988761),(1036,1139543212849643722),(1038,824242854515867784),(1039,139104396050608),(1040,8117553798961654112390),(1041,120407060603014),(1042,102814874558598),(1044,1585335794150318160),(1045,3481903),(1046,69292378558581835830655951012748550175),(1047,2810167),(1048,2810143),(1049,4612231017210527285304),(1050,12282380438),(1051,1292563332980850710),(1052,963870386218524806),(1053,316949526095008244352936173582),(1054,3547439),(1055,111225898279994890541080623),(1056,64680778336666091119624206),(1057,1040432131183337622),(1058,139103053766856),(1059,38689020824942297481789462),(1060,3416445),(1062,1094504467327066330),(1064,1071959527463968934),(1065,309519165997517732023196090402),(1066,133606502359210),(1067,3383631),(1070,2031745),(1071,2941271),(1072,13208413754460270542886),(1073,8080597228530393317516),(1074,8781492448984833335435),(1075,999917329071677587),(1076,72846008816487620311957649),(1077,16644964481),(1078,842274297670213779),(1079,2028404385075001391852906141114378),(1081,792727552393306248),(1083,15200693644016407478328),(1084,16624574905800796888285198),(1085,2028404386284037923462672724082694),(1086,247607957051759257103510880262),(1087,1135043453391888414),(1088,511805451490984386646572047264784639754274),(1089,166029410197518),(1090,130857051578507),(1092,130857051480203),(1094,13651694121256531943474),(1095,139104060407925),(1096,139104597450972),(1097,66524279136286),(1098,136355885498585),(1099,8966117539901095764115),(1100,9335169527061367455956),(1102,7674633744322086928520),(1103,309521584144435491191459954722),(1104,977391632407462054),(1105,1071983720075149383),(1106,11437445227251558137903),(1107,16309346502),(1108,108208195993492474487914566),(1109,905332938857906342),(1110,1071957328373358734),(1111,129755929460835),(1112,1094495120404332698),(1113,9298280542513307295960),(1114,16712106200),(1115,69955552220664109067963232467118645286),(1116,1094477526070509718),(1117,136905573728361),(1118,1094477526070542490),(1119,139104395927756),(1120,2064513),(1121,119311374540934),(1123,999919527894032538),(1124,1094498968359362743),(1125,500916249596007452038377671161135122415682),(1126,38690127656611067336474650),(1127,68725584314442),(1128,2028466290842674116885172300431366),(1129,8191327264456335106131),(1131,9187564047074940551344),(1132,108202698242195238399959087),(1133,1558314196654440474),(1134,1139541562776838349),(1135,1099011914909311159),(1136,13872496536164938293303),(1138,130857387704518),(1140,995415378779332754),(1141,1425454),(1142,73450730043779953600913542),(1143,61057026490673648194666635),(1144,1094477526070411403),(1145,13208332681419566997542),(1147,27381350499),(1148,69521204589670402100478086),(1149,139104395690160),(1150,12282175623),(1151,38690238463189494440640604),(1152,38690238463189494440640603),(1154,119860794843274),(1156,1094477525802115206),(1157,38690127656593473002684442),(1158,38690127656592922642825242),(1159,8486502191785355919560),(1160,8966117539351138852999),(1161,1950088878576943126),(1163,13208413754460270772294),(1164,100617193570454),(1165,1121527164602958040),(1166,1135033558256771143),(1167,14647165203422227562562),(1168,1121529913851830488),(1169,1892574),(1170,69521425955105635021537414),(1171,8781695141208057888968),(1172,76171514204273961841959128),(1173,8966203118190425981128),(1174,1139547611231781084),(1175,101167351849095),(1176,56630687883294),(1177,614085362801592058547415859383),(1178,133604756594787),(1179,9298276039463033012434),(1180,17115838912022541379696567684838801414),(1182,1974494),(1183,136905372827856),(1184,16175169744),(1185,73752592536779443454320793),(1186,1071986468854644940),(1188,12322934004626561294410),(1189,98416425255046),(1190,8523395679382683172999),(1191,842259452384067718),(1193,3858194996250536134584916265177087982535131142),(1194,4722929496601049915452),(1195,130857051963501),(1197,1017933375103950986),(1198,9335137999664281501900),(1200,1094495670428696791),(1201,968375087236792473),(1202,13577600845760602898512),(1203,999920078252761115),(1206,9298276039463032807607),(1207,139103053611165),(1208,111830139842387969061904471),(1209,1927611016977039451),(1210,73148203422957272563351750),(1212,9335137990867450216649),(1213,1085498367919333552),(1214,9298249016208954138736),(1215,133606502359242),(1216,4192714342501109059612010883309064809450373186),(1217,1139544311555875029),(1218,8191327264457341984921),(1219,127005942538390),(1220,67963555842068352477073370509482319890),(1221,31243321877582079523831428445331070963849705832482),(1222,8191322758108935299207),(1223,827043686091145484349154623558),(1224,7674768884196946591880),(1225,999920078253408395),(1228,1071983720075436198),(1230,113643749955257346237980728),(1232,8929066404872709161106),(1233,139104395927753),(1234,1094495120403939467),(1235,626471110903657156280055333052),(1236,102815814008966),(1238,846779544820138118),(1239,118207768879242),(1240,103366643810479),(1241,136128068501605072126751667825461470355474),(1242,9335174031210750632136),(1243,8191345281055143190685),(1245,9298240007917234913482),(1246,13577380167729594302541),(1247,73148535482366097423524041),(1248,13651540972480922288243),(1250,1860057022566481979),(1252,121510733349021),(1253,9298240007917235052746),(1254,30225064158939170161836042),(1255,454633859463090455976202208202782331682882),(1256,102266259726491),(1257,8781668103664690380955),(1258,8781492448434473541767),(1259,8781695141208057913558),(1260,136903761952921),(1261,133056746307754),(1262,8966117539901095518355),(1263,15973703895),(1265,1094478076094898346),(1266,1094477526137757831),(1267,38690127755702903992205394),(1269,842273746773524627),(1270,136904768684215),(1271,136904701575351),(1273,972878135094853777),(1274,1121515064739938449),(1275,106390195037557475152355401),(1276,129757540073547),(1277,127558852591782),(1279,139104932790485),(1280,134704336044232),(1282,8191340768109532520602),(1283,1139547061341593814),(1284,121510599155912),(1287,1094495118525128843),(1288,8966117537701804040339),(1289,1121529913046376658),(1290,1121529913046393045),(1291,1094477525197996179),(1293,1139547611231781052),(1294,1089990971155439762),(1295,9335169527061703000269),(1296,136904701575321),(1297,139104395854000),(1298,111225898316026437949849648),(1300,38690127656593473002618906),(1301,72846562326917117336223944),(1305,100615582834826),(1306,124258371362986),(1307,12214345782),(1309,1094505566838538410),(1310,1017916331868340363),(1311,837769594638655542),(1312,1071953480082661515),(1314,117269494144196338226946082),(1315,122407096840658888262115334),(1318,133605831155925),(1319,1071953480082661511),(1320,103366643802266),(1321,968375087236792467),(1322,999920078253801619),(1323,1071984270166999215),(1324,1017936125963354250),(1325,15532703509397612847192),(1326,1040432681274720431),(1327,8781690634858845888646),(1329,4929066279031579845472555744329754),(1330,819711762869313590),(1331,9335052420824927109274),(1332,563016481593065532),(1333,599230082440861471039386992786),(1334,8966135548799832473746),(1335,8486502191235264069775),(1336,8486502191235264069766),(1337,1094498968963571890),(1338,1040432681274695830),(1339,1071983720075550921),(1340,1071983720075550855),(1341,8781668103664690380938),(1342,1089973376687194258),(1343,9335151499467107565724),(1344,1346631267655188514),(1345,15385134060407697850418),(1346,38690127656586875127545894),(1347,11437499272096421175334),(1350,1594328697606103079),(1351,8892348568106947690634),(1352,8338928240844275531930),(1353,8781690634858845749391),(1354,1089992620221554834),(1355,71939314343690258917744806),(1356,78),(1357,2028466291749516073564784185065478),(1358,100949106390486919353589774),(1359,1071980969685639343),(1360,130854434578607),(1361,1085470326346080422),(1362,8781492448984833343633),(1363,788210208870621318),(1364,96217066512527),(1366,1612380482799722566),(1367,9335156016812308357286),(1368,1135044011536875687),(1369,999920078253432971),(1370,117112015749264),(1371,111225898316026438285582384),(1372,7969898747490334834833),(1373,132506990485680),(1374,10201079838),(1379,2810159),(1380,8892402627246401388689),(1381,8191345281055680061597),(1382,4908912643605202259445476209877192),(1383,1135044011537268920),(1384,138553095594014),(1385,1121527164602957999),(1386,1245214),(1387,120410147537030),(1389,11437499272096421175318),(1390,316947410142769027822110949390),(1391,100617059246230),(1392,122609975640142),(1393,1035927975088218151),(1394,139104396001450),(1395,1139547611231748280),(1396,1071953480081825831),(1397,999917878962176023),(1400,1094495120403939478),(1401,1094495120404390089),(1402,102816283836555),(1403,11437373169657520111647),(1405,1085498366778515626),(1406,11437247068317056942099),(1407,117570471193471488694116358),(1408,1819518574713471010),(1410,114358941237388),(1411,1099011913835569335),(1412,1753174),(1414,27717009530),(1416,1071980970826350731),(1417,1040432681274515591),(1418,837770698042949747),(1419,1324114368627269655),(1420,123617129618052973334986786),(1422,11585325462549315379253),(1425,307042076661126502511570075692),(1428,136905507004591),(1429,16175055023),(1431,139104396042416),(1433,64684246671374755394920582),(1434,76473450493255291823153328),(1435,27381252195),(1436,1121523314298642585),(1437,13872496542763753201720),(1438,9335174031209609494681),(1439,13208337187768711635017),(1440,1089973376754573487),(1441,14020102025498824761404),(1443,108202661326189092844003375),(1447,1819486138248028170),(1448,1121527164602728614),(1450,9187577548526832779416),(1452,1085498367650955409),(1453,1945625415486521435),(1454,1121528814205919377),(1456,62125695688719),(1457,16617053870288320457410596164958502918),(1459,136903627563161),(1460,1094477526070403222),(1462,54104153343728360826036250),(1464,1693423836756484184),(1466,1121528813870317752),(1469,792717656788680844),(1470,119859250946183),(1471,1135039059975954544),(1474,918844285683703957),(1477,1139547608614101145),(1478,127005875183766),(1479,7674552679528794251400),(1481,100615582826535),(1482,127008761438393),(1485,316949526537730104871482744858),(1486,1121528813332930705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2554804,get4 s2554804 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2554804 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54c1c6830f087d 0xed40fd8479057e 0x19cc33186870766 0x9a42fb85f90bea) (w 0x98c18e8789068a 0x12042c6877d0f0a 0x11b43c083df01a2 0xb2c3c582df0f06)) (q (w 0x1cbc3bf874f0dea 0x8843c6809d0eb2 0xb2c3c582df0f06 0x2b220fdc09d0e5e) (w 0x24ac2da8999032a 0x11b424085b5083a 0xcdc15e88a68443 0x5dc4514269868a))) (q (q (w 0x20f433981d7076a 0x6ac13486670cc2 0xf7c110878909ae 0x1204236878101a2) (w 0x16042c1878b0f06 0x1e3404e81fb0f1e 0x16d43bf86f50076 0x4439787590e9e)) (q (w 0x45c3c44015802a 0x54460885d0b8e 0xd7c32540158022 0x27637a874e8077) (w 0x1bcc1a281150f11 0x4561628065066e 0x1dac3c782791715 0x198c37185890b02)))) (q (q (q (w 0x9741d4846f022a 0x4400a874f0efe 0x7ee5b38780822f 0x1e1c00a809d022e) (w 0x27624180110f16 0xd1405f88690f11 0xcdc1da86f30676 0x1b84331867300ca)) (q (w 0x196162874f0dc6 0x21b400581bb1621 0x16243b5825911fa 0x1b643c186f500ca) (w 0x1e1c3a785b507be 0x1e34241878b0efe 0x138c2a08900822f 0x16d412884db0f1e))) (q (q (w 0x8864b986650b0e 0x8840d58b9303ad 0x1bd43c18b5b107a 0x45c3c0846d01be) (w 0x1e2c241809d0f1a 0x443bf874f002a 0x9743318114813b 0x21b4507800a822b)) (q (w 0x1e3c2c2876b13ca 0x4543718b3d022f 0x1dfc12e83a908de 0x443a786f503f6) (w 0x2da43b54115802a 0x1943c341fb8b16 0xc1c40c878880cb 0x35c420800b068a))))) (q (q (q (q (w 0x1dfc2da80bf01b6 0x75c0d5825084d3 0x3f2128c82b0cc6 0x129c4d1881505e2) (w 0x1fc42b482bb0f12 0xd6c29a853f0aaa 0x94436586750762 0x2374134824102ee)) (q (w 0x1e1c16283a90b6a 0x1e22128c3df0efe 0xcec1a2869d1152 0xea41da88410cea) (w 0x9a63bf8787058a 0xcec1a28a230f11 0x19940ea8a9d03ca 0x1254350869f107a))) (q (q (w 0x9a405f824102ee 0x1e1c162825108f6 0x96408b83df0efe 0xea41ef846f00ca) (w 0x45437a878d0efe 0x1d3c00a8787013a 0x151c47f40658022 0x26c26e836d09c6)) (q (w 0x27dc20882f905f6 0x99c3c7843511b6 0x4340f281ab02a2 0x5dc3b581d503ae) (w 0x16d44b182410422 0x1cbc06f851b0f0a 0x1a1c3c0846d0f06 0x1a74331882b0fe6)))) (q (q (q (w 0x178c36f867f0dc6 0x1dfc3a78259101a 0x11b406f878303f6 0x1e3437a80650f02) (w 0x543a7809d022a 0xed2032c0110f0e 0x2e2a04dc3b31272 0x16d459e848311ba)) (q (w 0x130440b409d84ba 0x274237411584ba 0x171c3c481151182 0x54032885d0022) (w 0x2764ab835880cb 0xb5c0c485b516a1 0x9745898b3916ce 0x10aa08ac01500ca))) (q (q (w 0x404183871b0892 0x544005815306b6 0x1cbc05f80d70766 0x1b84339874f0dea) (w 0xf7c4c385b30bfa 0x2c4c237878d0f02 0x4442e801500ca 0x2d8c1024117822a)) (q (w 0xb1c15f8101007a 0x75c1ad836906be 0x5dc1d983b502a2 0x1a1c11f823d017e) (w 0x20f437086730fe6 0x1b8c33185b30bfa 0x8e417580fc83f7 0x1d7c24e892713ae)))))) (q (q (q (q (q (w 0x7ec0fe852708f6 0x1e3c2a08569094e 0x1b8436286bb022e 0x1d1c3c285b50fe6) (w 0x1e2c3bf885d0efa 0x4543c6878107be 0x1d3c23786f50e5e 0x540328b130022)) (q (w 0x1dac0f5878e822f 0x1e2c08b85890b02 0x44237872f022a 0x137208bc01504b2) (w 0xfcc27988991412 0xf443c787ed07de 0x14ac293835b0a82 0x6ac110847b0936))) (q (q (w 0x9040fe817703ae 0x20f406f85b512c6 0x1b8435d878d16b6 0x1e2c23687830b0e) (w 0x1d3c08b86f504b2 0x45442e8065002a 0x297a008c0110efe 0x120400a85b51626)) (q (w 0x1daa008c0650022 0x96400841158b0a 0x37c5c64011802a 0x4603280150022) (w 0x560a981590dd5 0x1bb2032c45d0e85 0x1cb200ac01502be 0x2e6a08bc76d00e6)))) (q (q (q (w 0x162439f415f8b12 0x7ee3da876e83d7 0x816396858b0e6d 0x8862c485850f99) (w 0x8843bd85810eed 0x1e8c2c18ae08443 0x1bf42c186f6847f 0x3a607480fa84a3)) (q (w 0x3ee38881650f11 0x99e0ad81550e0d 0x1c12134c15b1579 0x246a135c70d0b16) (w 0x1bfa13cc5b5077e 0x1c5a165c15502a6 0x576165870102ba 0x1daa165c2c50f7d))) (q (q (w 0x99c39742d79172 0xbc615e89fa85bf 0x5660ac81630e01 0x56437681550dd1) (w 0x72c00882de82b3 0x13e427787ce85bf 0xe7e00d88b8863b 0x2a1dfc321089d)) (q (w 0x21da070c0e101c6 0x10de25484058fe6 0x1fdc3f98595014d 0x29e1a284a90d62) (w 0x230a21cc1e902e9 0x1432011c0230782 0x7be254834f03de 0x82a1a7c4a90d5d))))) (q (q (q (q (w 0x1504358420b843e 0x4622c8010843f 0x2c021e0c46d1221 0x13fc51d443d82d6) (w 0x11662348a9c887f 0x26f213cc4bb04f1 0x1404405445d8b76 0x11fe281867a88ef)) (q (w 0x2a5a249c5c1156d 0x170c4fb449b8b6a 0x7be2e081ee895b 0x13aa258c4890d4d) (w 0x122459144bb8912 0xd8612d836089cf 0x25520b7c16f10f5 0x119456e44eb8b7a))) (q (q (w 0x143e2c3895289eb 0x260204dc4630135 0x116c416446396e2 0x14be23487ee8a4b) (w 0x12b229bc50113a9 0x16f45a1445f88be 0x150e2e4883e895b 0x143a22dc45b09d5)) (q (w 0x16f4292446588ca 0x11a6234898a89d7 0x29aa287c2b71569 0x1cea292c725003e) (w 0x1f2c3b9454d9262 0x1566107800a8aaf 0x296a2aec2d111d5 0xde4212457987be)))) (q (q (q (w 0x7ae0f5872c8b1f 0x164e3e383df0f51 0x26922dec20f14a5 0x60419f45c9823e) (w 0x17761a284588b9f 0x1e2a133c26715a9 0x75a2f3c78f043e 0x1e222f8c1d116c2)) (q (w 0x1c122f3c7870bce 0x22e22fac76b02ca 0x13da2fdc2110ff6 0xc1c0dd89db1522) (w 0x1dfa301c483024a 0x16042f346098f32 0x87a2f3c78f0f16 0x65c4f5421f8b02))) (q (q (w 0x1d0a30bc0d710da 0x56c39d873f043e 0x56c39e421f8bce 0x87e2f3821f0c67) (w 0x37c1e789c11069 0x1e2c3c085410bcf 0x180c00546438f1e 0x1952301c7b10c2e)) (q (w 0x1b5c3a587930526 0x1f04254860109ca 0x7b4286850b090e 0xf7c1eb86428527) (w 0x11c423a82928c03 0x23ac1f483e70527 0x1ae430087f30d56 0x179c2c946018dbe))))))) (q (q (q (q (q (q (w 0x1ae4300897d0f8a 0xf5c13386030dbe 0x88c4294593843e 0x164e16885928bcf) (w 0x54c478811d0e35 0x23c2300c72f0016 0x56c0058717023a 0x164c30b860102c2)) (q (w 0x5dc11d459384ce 0x21842a085290ad6 0x1e1c3c7878b0952 0x1fcc36286ab0526) (w 0x1b8434d86df0d72 0x8ee1f483e70442 0x8ec149c6330f11 0xf4c1e782bd06b6))) (q (q (w 0xf5c1ef8b0901be 0x164c13388eb043e 0x29c3bf421f85a2 0x1e1c3c7876b0b0a) (w 0x14341a6889e8477 0x1f543eb86b10926 0x1a6c3f986ab0952 0x14341a287a30dc2)) (q (w 0x1cec25487f30d56 0x23ac11d81ed02b6 0x180e0ad80248c03 0xb442c9823b0c02) (w 0x43c2e6423b8526 0x2184208860702fa 0x178434e868108ba 0xd2401a8435101a)))) (q (q (q (w 0x1dac00587830952 0x1e143a387870f1e 0x1cea0bec1fb0efa 0x11d40ad8349869e) (w 0xf9c475817d03da 0xaf41ad8a1107d2 0xf3c1bc81fb07a6 0xf5c1ef8b0901be)) (q (w 0x99c2c9821f0476 0xc440ff417d85a2 0x15242cf863f038e 0x116c32086d50ace) (w 0xfa41f388cf0fe6 0x1ebc21a8775051a 0x7ec0be87890f92 0x37c1e7835b06f2))) (q (q (w 0x8ec1eb83df1612 0x5f61338593043e 0x26b20ffc3450efd 0x87e14c827f041e) (w 0x8ee39781530e36 0x1cbc0a988250e35 0x9fa11dc17d0476 0x87c38b43118ab2)) (q (w 0x8ec0ad816102fa 0x164e08e8716843f 0x87c2c9894f0e2d 0x87e11d816102b6) (w 0xf4a11dc4311195 0xb0411d80bf0ffa 0xd1419b82bd0f32 0x43437a877f02a2))))) (q (q (q (q (w 0x1aac2f186650e5e 0x162c3f9880d0d0e 0x1e143c3876b0f06 0x8ee475858d0efa) (w 0xd2639983450691 0x8ec0f6815b040a 0x11244c9423b91d6 0x1cbc0a9871b0b27)) (q (w 0x164c38b46018476 0x8ec300816102b6 0x207211dc21f02fa 0x54c38d80b70062) (w 0x99c20e872f01ae 0x3da2c9c23b0016 0x181e0188601816e 0x99c20e871701ae))) (q (q (w 0x12a420282450016 0x277230bc34f08ea 0x190e10281eb0892 0x1c5c32186170e75) (w 0x7b40b0815b0016 0x23ac0be823b0b26 0xf3c584417d843e 0x2c1211dc3d707be)) (q (w 0x9522c9c34f0676 0x1ac4112859303d2 0x1d1c3c28229080a 0x7bc37980eb0952) (w 0x1e1c47587f30d56 0x2c2446984108b27 0x164c1eb83df08e2 0x1e0c2c5880d0d02)))) (q (q (q (w 0x1cbc0a9871b023e 0x404022804b04ce 0x181c09445938ed6 0x1cba303c0a904ce) (w 0x185e08d82a98552 0x9140f786070de5 0x162c3f984050d56 0x2c411d86170f06)) (q (w 0x12a42c9800b0152 0x7be47587870ed6 0x56c47581ed0691 0x8ee0be821f03de) (w 0xd26102811f0e2d 0x814005811b0e2d 0x5840ad823b0692 0xa4c10f817d03de))) (q (q (w 0x14040dc8b1082fb 0x5f6168817c83df 0x87e0db820f0509 0x8ee3b5858b0f05) (w 0xaa40b0815b0e2d 0xd2622484268553 0x164e3c3815b0e75 0x2902303c15b0475)) (q (w 0x56c3a046178a02 0x5f4322c78d0c87 0xadc1ca892482fb 0x24f40be4395870e) (w 0x87e10f800a8caf 0x173a1cac39514e1 0x2434545cf83ea 0x156188828100aa)))))) (q (q (q (q (q (w 0x155a188c5a51669 0x14f22abc91d0b0a 0x1e8a2d2c0af0162 0x45c03986598b0a) (w 0xe74487465d804a 0x59c0b286e88cd7 0x19ee41282a882cf 0x113a303c6070409)) (q (w 0xc3435446a58dce 0x15242a3847911b6 0x1b6c20286870cfe 0xc3621a87f30dbe) (w 0x13aa01dc3690075 0x1492275c637051a 0xdf429e4525800e 0x49434546a78426))) (q (q (w 0xba416c41258012 0x1a2e389875885d3 0x1aa600f801b07a5 0x1abe2dc85bb0f8d) (w 0x1b06230810d0821 0x1e0a1dfc50f077d 0x298a287c73702b6 0x113a361c46116da)) (q (w 0x186a364c2b5056e 0x2a30dc46102f6 0x1a92109c0790426 0x1a964268481064e) (w 0x113c365c3a31169 0x1b5e0fb8b2b0c46 0x21f2373c10d0d85 0x123c15382c9038e)))) (q (q (q (w 0x25142b1856708f6 0x250419d832108f2 0x43c2a4859f09c6 0x2124344869b0222) (w 0x1b84361845b0c8e 0x1d042d986df101a 0x1ce414684f9085e 0x118439d87270e62)) (q (w 0x116c29f88b48223 0x98c0fd81110ac7 0x2a6414686a51182 0x7ec217828d0dce) (w 0x2432088c8c104c6 0x195405086150362 0x188c227838906da 0x243c00881cb03ee))) (q (q (w 0x117c17e82fb06b6 0x1a2414884670d82 0x1b7c40686c30cfe 0x7ec28d842f0752) (w 0x43435286c904c6 0x1b5c00841b188c2 0x19fc360835b121e 0x98c0fd842f0dbe)) (q (w 0x1e3423086a50d92 0x1cbc20e82670362 0x4443c2877f0efa 0x1b02088c50f1182) (w 0x18fa0d8c10d0c72 0xb240e3848f0aca 0x167c22f88d10962 0x1a2434d810f0a8e))))) (q (q (q (q (w 0x116c46786471092 0x1b7c40686e10d86 0x1ccc3a0873b0b66 0x6c439c87310e4e) (w 0x25020d8c461051a 0x23e2258c321064e 0x27b22b2c0070156 0x56c3c745678982)) (q (w 0x44608886158e86 0x1cc4393845f113d 0x43439e810d0e66 0x2124361859f0b3a) (w 0x118440686890dbe 0xd641f388528c47 0x1e1c25487f708be 0x1d1c3bf877d0f12))) (q (q (w 0x1aac311828d051e 0x118440687f30d12 0x1914357826303f6 0x188e088842f0d4a) (w 0x214c2ce82230ad5 0xd6422f83e7113e 0x1a2435586c5014e 0x1b7c40687f31092)) (q (w 0x1e4413181fb085e 0x1eb4254879b0e92 0x4443d786af0d4a 0x188e23086230f66) (w 0x1dfc399828d0dcd 0x18fe1718b3e8c73 0x1b04397828d0ac5 0x98c0fd842f06b6)))) (q (q (q (w 0x28431f836c8ac7 0x1b043fb890d0716 0x1e1c23d81ab021a 0x136426e87890e5e) (w 0x1224146830b0636 0x23fc2ce844f09c6 0x16d445a853f0746 0x1b2431c8563121e)) (q (w 0x1b8433f88490d36 0x10bc1d486a50dbe 0x44413181fb0a36 0x1e222b1c4610c46) (w 0x4442b185bb0b7e 0x158e28084dc8223 0x44630a81110a1d 0x117c397836d0361))) (q (q (w 0x434087848b0a8e 0x2034361845b0d12 0x6c623088c10a36 0xcbc3ac822b0929) (w 0x7f4233847912c6 0x91433f86890d36 0x1b7c40686e1121a 0x1cbc3c3810d061a)) (q (w 0xa3414887470efa 0x118446083a90362 0x136426e847b0356 0x6c6322850509f2) (w 0x1b7c3c484eb0e79 0x19140d88593014e 0x10bc54c84611182 0xc6c193830b07ae)))))))) (q (q (q (q (q (q (q (w 0x7ec287839d07fe 0xe7422786c904c6 0x99a0d8c6a50222 0x6c608881b107ea) (w 0x10bc3fb89410f91 0x1e8c1eb826303f6 0x113c19381b10fb2 0x203a088c111073a)) (q (w 0x59438441b1859e 0xdb61908510861b 0x13ae53680ab0a79 0x44288c0df15bd) (w 0x16d40fb897a8b77 0x2dc06c80f88c47 0x18fe2778aba8c73 0x195639983450e79))) (q (q (w 0x1c7a357c58b0d81 0x3fc0ac46c182c2 0x4e40ce819f03f2 0xaec4bc863f134e) (w 0x112c22684ef09f2 0x1b0e0f682a6833f 0x4ec04486a9154d 0x15ac475853f0b52)) (q (w 0x138c0f282a503da 0x1aac36283590a1a 0x1cf432a87f30952 0x107454c815b0e82) (w 0x118413386390b26 0x71c17d84ec8ad7 0xf9c1ac850d08ce 0x1fdc25486ab0d02)))) (q (q (q (w 0x1e243f9880d068a 0x1e143be872f0f1a 0x15ac233c4610b16 0x107413385930066) (w 0x1634217858b1532 0x25bc25e82db10ba 0x143c08882a9033e 0x12f62778622833f)) (q (w 0xb3c03c8177004d 0x6e40058491135e 0xcc4a284dd08f6 0x16ec2d08172804f) (w 0xc22276c84d0902 0x138c0f280271482 0x1aac34d83590a1a 0x19543f986e10952))) (q (q (w 0x119c0ad87410e7a 0x18e425e84ed0b26 0x99c30380110066 0x112c15d82db0a1e) (w 0x2a6420e82a9089a 0x10bc0cf85b510ba 0x1184088858d04c6 0x171c2e58788804f)) (q (w 0x4441588026833f 0x5160a2877e804f 0x9c1ce84b108a1 0xc36186877e85b7) (w 0x44416d844d117d 0x1fdc26442db804e 0xf5c217858b028a 0x1e0a0a2c02705b6))))) (q (q (q (q (w 0xc320a2c1450d82 0xf5c07dc0fb0fee 0x9c217858b0fda 0x4440a2844d05b6) (w 0xb6c3f680e685b7 0x9c0888145089a 0x44625888be804f 0x1d620a2c55f11bd)) (q (w 0xb6e37a87870c36 0xc363b5815b0e59 0x2d421dec3bd0ae9 0x2b4a228c503030a) (w 0xef446444678a06 0x14c445a43bd8422 0x6840ed44bd921e 0x13b6013830c8993))) (q (q (w 0x15ae193831b0d45 0x66c03b83bf0a31 0x1d4c0ef81830016 0x2a921dfc50103ea) (w 0x164c20e84a912ca 0x1fcc3558a99068a 0xa4c3228461011a 0x16862c186148aeb)) (q (w 0x14e410a83bf0aea 0x15ac22783970746 0x13b40db85010d4a 0xefe12688b6842b) (w 0x10722bac3970cd5 0x16a615381e5011e 0x16a412283c704a5 0x1aa413f828705b6)))) (q (q (q (w 0x14cc208800b0202 0x10bc487835b06fa 0x1fcc32086df0cfe 0x5ec2c945a988c2) (w 0x129c28a81e5150a 0x118416d824d080a 0xf5c16d8a370c86 0x168427c808d0b52)) (q (w 0x137426c81ab0376 0xc8419383290636 0x1b242768575089e 0x1a9410a88eb09f2) (w 0x5ec060873a8653 0x1b842ef8649045e 0x59438140c188c2 0x2292060c2530182))) (q (q (w 0x3043c387590d16 0x30623086e10bbe 0x3040f8c58303e1 0xe5c1d1853903fa) (w 0xca400884b1089e 0x1a94046821511d6 0xa1426a875084a7 0x25c0b581128653)) (q (w 0x177c324822f0026 0x24da04bc4610dc2 0x104413e835b09aa 0x10bc1948101026a) (w 0x52404b411388c2 0x25e230812f0c92 0x242404b8245078d 0x104426f82ab007e)))))) (q (q (q (q (q (w 0x243c1ad8533081e 0x7f436f867f085e 0x19f42c9409788c2 0x9343fb87c684fb) (w 0x25c1eb827d008e 0x7f406086e10bbe 0x44c230842f11d6 0x28dc36f867f0b6e)) (q (w 0x11e2308575011a 0x5ec0d588af0921 0x1e343ac82db0952 0x1a6c02387890f0e) (w 0x1184475808d0dc2 0x113c193831b0b42 0x13b422980270aea 0x85412986a50d92))) (q (q (w 0x25e0088266808f 0x17ea023c215008e 0x30626e81bb01c2 0xca426a813513c5) (w 0x514193831b0182 0x1b242298575089e 0x2c1a060c2110d4a 0x17ea089c3970746)) (q (w 0x157c58380c1078a 0x11e27680470226 0x118433f88490da1 0xd6c29f86150dbe) (w 0x230448788b5097a 0x5ec3b240c188c2 0xfd407d41458f7e 0x30621780c107ae)))) (q (q (q (w 0x243c07dc52d1169 0x24f42d080c0842b 0x1b2435284ed008e 0x94e13482da8183) (w 0x9f622783ed0d95 0x6ac0f888c104a5 0x15ac26e801111d6 0xc3413e83270636)) (q (w 0x16d43528047004e 0x26a426f40278182 0x17ec10a8a1101c6 0x278c09a88bc8183) (w 0x16dc06083bd09aa 0xc6c19386c908a6 0x1a940138113089e 0x16f44d440c1808e))) (q (q (w 0x16d426e825b13ca 0x113c193831b0182 0x9c02384ed0226 0x18e44d640278a1e) (w 0x99c1f981b10066 0xa64226896f083a 0x11e01382a909da 0x1c2c060c1f30839)) (q (w 0x9a2089c299036e 0x16d408981358022 0x9c15484ed008e 0x1c2c0f982768227) (w 0x44c3978097036e 0xaa414c80470b6a 0x2332013c02709da 0x22420e404788c2))))) (q (q (q (q (w 0x243c2ba8acc8227 0x11841d841f1804e 0x5462308150842b 0x103a129c4610825) (w 0x118423c427d88c2 0xca623083b485b7 0xeca1d8c461076d 0x118420a43b388c2)) (q (w 0xcd62308334876b 0xce219bc461066d 0x1184419433988c2 0xef62308648876f) (w 0x1b6a1e3c4610d25 0x11842d943ed88c2 0x104623086e0881f 0x2032209c4610dbd))) (q (q (w 0x1184371441588c2 0x11e6230898e88a7 0x2432258c4611311 0x11844b944bd88c2) (w 0xc4e230831289bb 0x2712276c461139d 0x1184347456b88c2 0x16a623086be8b43)) (q (w 0x1ac22d9c46113cd 0x118447f45bd88c2 0x1926230890a8c47 0x2a120a7c461029d) (w 0x11845ad466b88c2 0x1a2e230883a8cfb 0xb7a347c4611451 0x11840af42df88c2)))) (q (q (q (w 0x10de230843682bf 0x1012053c461014d 0x118432b440588c2 0x5f6230817c8caf) (w 0x78a1a7c461069d 0x83c11c800b0036 0x1a4e48986a088c3 0x852351c6770651)) (q (w 0x5ec43c46918d22 0x1ac641883b08d4b 0x4fa292c01b0a49 0x5dc17846bf80b2) (w 0x12fc50042f1866e 0xcda360c57f0af6 0xc641aa46c980e6 0x1b460ce8b408d97))) (q (q (w 0x192a36bc15b0e7d 0x235a04fc38d013e 0xa2415346db89f6 0x6bc2ec8175048e) (w 0x7540e98179035a 0xb6a36fc647107a 0x170c1ef84150d12 0x5442f184148dc3)) (q (w 0x1b5e36b878a8dc7 0x3e4373c7d90125 0x1bae08586d28dd3 0x104a37bc32313b5) (w 0x2437d46ff9092 0x161c1b280468df7 0x1ac635881508e07 0x7d400881630e0d))))))) (q (q (q (q (q (q (w 0x13045ae85130de6 0x172c0cf885d0b6a 0x58c277819e82c7 0x40c02d41639182) (w 0x9743ac405b821a 0x172e56383b08a27 0x67c27c81630b6d 0x67e103823482c7)) (q (w 0xe02379c6091081 0x845994381959a 0x205c0d480ff01fa 0x159c0fc825f0062) (w 0xd941d840218982 0x136418c89448acf 0x96c0c0849a8e13 0x1c362f084528e17))) (q (q (w 0x16d43158683093d 0x1c4e33b83b08e23 0x19940a883af0671 0x1c5e5418412875f) (w 0xec238ec07302a1 0xcc61da81510662 0x1c7e03c80290121 0x1c8e01680db1039)) (q (w 0x1ca625b84fb0a31 0xd4602e83510125 0x4fa39fc4fd0101 0x441fe4745816e) (w 0x1d264ec860a87fb 0x167a3a8c301136d 0x1a8c20a46ff8dfe 0x161437f46a3858a)))) (q (q (q (w 0x150431146ff851a 0xd7410a47538b02 0x1d962408a588ebb 0x11823b7c4831479) (w 0x118611c81e30096 0x11423bbc1630825 0x8e3b789ef0046 0x1daa3b7c50103bd)) (q (w 0x103a3bcc779049a 0x6ac2d0477b9226 0x12f610384bc8f17 0x11aa0e8c1ed03a1) (w 0xe2c1b7446b83ea 0xec21c5c3290762 0xc644c8479181a2 0x288c0d088148f27))) (q (q (w 0x1e860ad876a8f2b 0x1ea636b858903d6 0x20120d8c2b50361 0x6dc28081df032a) (w 0x1eb6027890483bf 0x143a3d7c1190279 0x1ec636b85878b0e 0x2a7a2f5c7d90bd5)) (q (w 0x36c13347b38a02 0xb142b345598ab2 0x1bde18c86f68acf 0x2dd23dac4c1159d) (w 0x276c2418305117e 0x8440dd8ae509de 0x8443da82370ab2 0x58c20a47b5846e))))) (q (q (q (q (w 0x1f161cc83868f83 0x156411c82110045 0xd94287402391d6 0x15ec35c853f0a52) (w 0x4f43d880ef0eee 0x2c2402c86d700aa 0x107406f8011023a 0x8440fe82670552)) (q (w 0x72c11b8559000a 0xf2425240238046 0x28743e2857a80ab 0xf2618289da8473) (w 0x16404986f706a9 0x13140d381a1083a 0x9d41548299159e 0x8dc2ac87b50046))) (q (q (w 0x47435f40238422 0x1cea294c2a9083a 0xbbc365455980e6 0x1cec0ab86f88d7f) (w 0x6ec26b46cb8f0e 0x1f9420846f98b6a 0x16d44ef80268f6b 0x1dcc2c287c28f8b)) (q (w 0x1f1e24085a48f87 0x188a3e4c101027d 0x8c1204623886a 0xe7e00e839e8047) (w 0x14623e5c3df0fe1 0x8c11e47cd89fa 0x1f3626087cc8047 0x1f460c3825b0045)))) (q (q (q (w 0xce23eac3490551 0x13f42e747dd92ce 0x163e236858e8b9f 0x1e9a3efc5510a69) (w 0x3ac13347a789fe 0x1fa62228a1e8fcf 0x295a3f7c4f915f5 0x170c32b47f18a06)) (q (w 0x15d615b85748b87 0x273232bc1630cad 0x2cc2b247f382da 0x118613d84608167) (w 0x27a1a7c5c1069d 0xab401d409f855a 0x29e2e380a68077 0x1dba156c5c5077d))) (q (q (w 0x15842e143bf836e 0x10de2e084368acb 0x1d4a2e0c4f912b9 0x16fc37f45b98b72) (w 0x170e17c87d28b7f 0x1a8a2e2c8930e55 0x155c58645c78b0a 0x77a37fc7db091e)) (q (w 0x1fc20efc95b1112 0x1be44ad4753896e 0x19a627886688edf 0x1e6c11f86230f45) (w 0x222046c08d08da 0x10fc3b287ad0092 0x199c41e81d70356 0xd5c0468073066e)))))) (q (q (q (q (q (w 0x65415e87290676 0x1e9c3f581770332 0xadc3a988eb096e 0x14d429f8983142a) (w 0x11b44a284e306e2 0x13dc00c85b50572 0xae423689451306 0x260c27b40198b6a)) (q (w 0x16d415c846d128a 0x72c09a82de811b 0x8dc00f83d0826b 0x173c0f0849b0016) (w 0x4d447581f50302 0x1d5400c80b306e2 0x16d40468a4d056e 0x4d60a0815c811b))) (q (q (w 0x2214140415d84f6 0x440ae85b514b2 0xf420aec5b503be 0x296400282d901ca) (w 0x77c008815d04ea 0x64059808d14da 0xadc3e2846d0b6a 0x14d41d28755149a)) (q (w 0x1140a3401986e2 0x502022c12d0252 0xf0c472408d853a 0x3962da82d48167) (w 0x16d40728a770575 0x16d453c40e58032 0x2cc29e40e581ca 0x3962da80e50167)))) (q (q (q (w 0x1292059c5b50165 0xf0c1be82170312 0x2ce2da80e50166 0x2e540c480550481) (w 0x24c03d40558b6a 0x1c244bf8683063e 0x2abc0d381a10f9e 0x16d44cc82bb093e)) (q (w 0x24003801908da 0x14d4072805514da 0x6f43b2407b8166 0x24236807b030a) (w 0x394059805514da 0x15413c893680ab 0x3f202ac0190166 0x69c19f8267135e))) (q (q (w 0x15cc04b81a10336 0xae01585b50ae2 0x99a03dc81704cd 0x1e3a03dc07b04be) (w 0x1ea059c7830b06 0x1dbc04b402b8056 0x11b4015855f02e6 0x1f442af402b8032)) (q (w 0x1ee37c88df0016 0x6f414e88850269 0x4405d87c50b6a 0x6401586a700f6) (w 0x4b203dc5b509ae 0x2ec09a40e5910a 0x1a9c07280190f8a 0x11b43b7829d0b6a))))) (q (q (q (q (w 0x1ec288802b00f6 0x1b1c133402b8056 0x77c00c81730abe 0x11b40158669012e) (w 0x1e40ac40198b6a 0x1a9c24d800b04b2 0x640c081e10b9e 0x16d4015809703ea)) (q (w 0xae0ca89188033 0x1b4a03dc04b0259 0xee41b040bb843a 0x4a60a182a881cb) (w 0x1d0209ac3c509d5 0x1de43ab41598b8a 0x1cec4ce874082bb 0x1cf410281590f6a))) (q (q (w 0xf5c12280fc8313 0x1f942de8031133a 0x164c0ad84110f12 0x107430382670c8a) (w 0x15409a846d0312 0x15643581730a7e 0x99a09ac6690b81 0x6409a80550b76)) (q (w 0x105a02ac5b508da 0x6402a87df01ca 0x640ef80108033 0x6613385b508da) (w 0x22b407082130485 0x293a02ac5b50302 0xb62072c1f30b6a 0x22841ff41819156)))) (q (q (q (w 0x606130818107a2 0x58c30383ed0c89 0x180431c824507ae 0x39423681810062) (w 0x6062d3853f03e6 0x15540c080d904cd 0x16b449685a70536 0x16d40ed81b7099e)) (q (w 0xdf402a84810f8a 0x185c00c80e50016 0x364300401983e6 0x2c13382a900ab) (w 0x640cb819901ca 0x285a00cc1f30c2e 0x1fb20c0c1b7104a 0x77e31c818980ba))) (q (q (w 0xa7413380310146 0x2c3e282a90302 0x640f9861701ca 0x6063f686388033) (w 0x6604b80190839 0x25e29f828708b5 0x1cda05ac0d90169 0x1140a042138be6)) (q (w 0x8de1628214808b 0x8fe2148a950859 0xf9c1f485e70959 0x8d441783b084c3) (w 0x6140fa81a884f3 0xb2e165879e84f7 0xb563b180d10e75 0xc0427981bd13b5))))))))) (q (q (q (q (q (q (q (q (w 0x276c22a805105a2 0x1ec4180822109e6 0xc7e51f87688443 0x9219fc5850f1d) (w 0xd4c5ac435780c6 0x28aa1a9c4f9097e 0x13e41b0c39d0fb2 0x115c193836c874b)) (q (w 0xe942bb89c90aa6 0x130427c81fb0f52 0x1f0c2ab869086db 0xee64b7829a874b) (w 0x27fa1e1c50111d5 0x25bc1dc8a7f073a 0xee63d48551108a 0x5863c381610e41))) (q (q (w 0x105a1e2c2b10f51 0xfc45aa825b098e 0x1ea42a883c507f2 0x96e3d48a1b0772) (w 0x4ec11d809302cd 0xbd40ce829b0892 0x96c1dc83f905da 0x59e3d48551116a)) (q (w 0x59c57382f30c15 0x1c120b3c7a90772 0x9212dc7150b0a 0x16143b842ed8186) (w 0x123c3e142f38f7a 0xcfa17ac47b0902 0x59612d85f502ca 0x1a320ffc1ff0f11)))) (q (q (q (w 0x1fac2ab8b0907e2 0xee60fd87a9057a 0x1e3a1e2c6590ed9 0xf460b385850c06) (w 0xaf42ab868d1611 0x1e8401243e783f6 0x59e0b383d107e3 0xad41e8c25f0e91)) (q (w 0x9ac0aa820487ff 0x1c640a9820484d7 0x22d413583f912de 0x54e3d483f10aa2) (w 0x1cb40aa83d10e09 0x1ea41f88153088a 0x54c2c580e682a7 0x39e3d4896f07fe))) (q (q (w 0xe74073829b14fd 0x154445a87a90aa2 0x276413340e78f52 0x39c22282b1040b) (w 0x9ae0b280e78f52 0x1964ec844700c9 0xa6e07384bf06d9 0x11e416d891f0cb5)) (q (w 0x1a7c2d486870cca 0xd1423d82f50dfe 0x129c14d8b7f1396 0x1f0c2ab825f0afe) (w 0x16d421785b11242 0xbcc2c580191612 0x10640a985850f2e 0x39c0b381fb078a))))) (q (q (q (q (w 0x9ac032826b0f52 0x54c2c280e703f6 0x34456f831e80cb 0x4442380e7817e) (w 0xf141a2815504b6 0x16c43d480191612 0x39c5844153804a 0x1ea400880250032)) (q (w 0x13b421d878e81cf 0x1934157848f0956 0x1f4c23c82ab0cb6 0x56c33a86630d3a) (w 0x276418580e70652 0xf5c20082f30a36 0xf141a2815504b6 0x943d480191612))) (q (q (w 0x2c242ab815303f6 0x1f0c1eb87a90032 0x54e072841c81cf 0xdfc215811b0551) (w 0x5560fd87a900ca 0x6e43f780e716fd 0x2ca40a981550016 0xfdc1fc87a907fa)) (q (w 0x7ec4ec830107ea 0x19455982a881cf 0x3040d4415383f6 0x193415783a5094e) (w 0x19d433184790cb6 0x10041e28557046e 0xb40c187c303f6 0xd6c12f830b0a36)))) (q (q (q (w 0x7ec0328301084a 0x1f320aac7a91652 0xf141a28b7f03ea 0x54c00581550676) (w 0x7ec1808a551612 0x13c449f415380ca 0x198c32e845882ab 0xf1411b83450cea)) (q (w 0x6f40b3c43f0f86 0x7ec1808b09000a 0x1440b3418391d6 0x5545bf81830016) (w 0x10a452a8b090f52 0x194180842506b6 0xe920aac8eb03f6 0x137c23d852d1176))) (q (q (w 0x27443d4897f06b6 0x10a40a981550646 0x19412f80e7084a 0xc041fa8b0907ae) (w 0x39e0b281fb13b2 0x1bf20a9c34516fd 0x16da0aac6f10b0a 0x5ec2ae416789a6)) (q (w 0xbe01780fc8307 0xd5c0aa835302a5 0xf1417c86ef0672 0x36c12e802e82a7) (w 0x155c25c83b8805f 0x7ec07389611612 0x59206dc7a900ca 0x29b415d800b005e)))))) (q (q (q (q (q (w 0x1ea407381671426 0xbe0fd83070602 0xbc0b2825d1005 0x60c24a41678f52) (w 0x11ec0a986610d36 0x169424083e70f86 0x2bc29c85530576 0xbc0b3831f0602)) (q (w 0x1940fd80e7084e 0xbb41d8402f8f52 0x2c240a986610ce6 0xd6c03280e712c2) (w 0xbc1ba82bb01b6 0x96c0fd83010f52 0x1f0c2538aac82cf 0x97459c857f0482))) (q (q (w 0x344012418381ce 0xec405f8183063e 0x54c33086730d36 0xdd415d80db02ce) (w 0x2584584802f06b6 0xc043d4806501ce 0x1c3c57b402f83f6 0x15fc12f816481b7)) (q (w 0xca20a9c4c501ce 0x96c33b80c307c2 0x85c247825d0d3e 0x2943e183e7094e) (w 0x120429c857b0aee 0x284c2a983a708f6 0x107c01281530576 0x25845848301005e)))) (q (q (q (w 0x1ea403281fb01ce 0x12940c8800a805f 0x13fc240888513a6 0x30e2148a5507ce) (w 0x2c242da89210aad 0x1940fd80e712c2 0x39c15e80c30f52 0xbc3d4806503f6)) (q (w 0x22142338a7a8187 0x10a43d484ff0902 0x54e032802f03f6 0x59e12f86c109ed) (w 0x9432e80d10d61 0x64628081bc8307 0x17c031889d02a9 0x1ac405f80fc80c7))) (q (q (w 0xcac016802500c6 0x29ec0b3825f0646 0x2584584819109b2 0x30c0b287a901ce) (w 0x10941ad84290202 0xf140fd8065005e 0x14b4073857a805b 0x7ec032802f084a)) (q (w 0x594016825f0f52 0x39c07d87a8805b 0x7ec032802f084a 0x236434c835880c7) (w 0x23f42bf831f094e 0x39c4b08b0904be 0x5943d4806503f6 0x138c0a987c3078a))))) (q (q (q (q (w 0x137c27c88eb16fe 0xb403184e1146a 0x7ec52a800b005e 0x3a2016c065005e) (w 0x15f40cd81a7047a 0x18e12f852d0a66 0x60c298823d063d 0x28d447588b50c4a)) (q (w 0x14412f80bd00c6 0xdd401680051566 0x109452a810106b6 0x39c4b08b090852) (w 0xbc3d4806503f6 0x272016c0c302ca 0x215c34d86ab05ea 0xd1402f83370cc2))) (q (q (w 0x15fc5bf84a70d06 0x39c3d4825f0b22 0x442da80c3005e 0xb601683c502ca) (w 0x812017c6930921 0x19445a892d09e6 0xb63d4802d0aa2 0x85420d8a6505a9)) (q (w 0x18e10a854d0766 0x1e3c3b585c70efd 0x1452032c1630f0e 0x202c07b409d89f2) (w 0x1d9c05580a504ea 0x140403c8aa50cf6 0x26c40f98031077e 0x24a2052c26703e6)))) (q (q (q (w 0x2f625984fb06c2 0x9741e984990481 0x28943c640c381be 0x39e0b187890f0e) (w 0x3a622986630671 0x182207bc5e3075d 0x54207dc2bd114e 0x19cc22983b10816)) (q (w 0x199c33086630bfa 0x5560f6850a82a7 0x5963a083e50e01 0x23b20b3c8b1004d) (w 0x17520c1c0070032 0x6461238a450d7a 0x69e0d7806b0c35 0xce20dec0cb15f9))) (q (q (w 0x1e6407442058cca 0x13fc3b040e982c6 0x96e19f876a842f 0x42c523810d169d) (w 0x186c34586e3037e 0x7f430482788217 0x404205805b0506 0xe7c3ac80d10b06)) (q (w 0x40d9426b8f02 0x6fc2ea85d70c1e 0x8d411981d5043a 0x17dc2fc85df1056) (w 0x17c0d5826b02a2 0x162c3a387850a36 0x5ec3c0872f01a2 0x85c3c3839f0eb2))))))) (q (q (q (q (q (q (w 0x1baa000c01d003e 0x178c1198151043a 0x1a9430c861d0bbe 0x344000817b03ae) (w 0x8ec2c5839f0eb2 0x343be851b00be 0x1e1c3c087830e5e 0x600e801f042e)) (q (w 0x5443ac810d05ad 0x17f43a3877d0216 0x82a085c163081e 0x9c40e98273038a) (w 0xd0423a875c8417 0x1824074845905f6 0x43410581af0efe 0x3243ac88b90ed6))) (q (q (w 0x199433b810b01a2 0x103c20a883d0bca 0x146c02f88eb0002 0x343a3878502c6) (w 0x1e043c1872f0036 0x7400f82170f0e 0x82e03c82768003 0x1cba000c72f0002)) (q (w 0x524085420b8416 0x16e3c1805b0b06 0x62613381890251 0x404081871b00b6) (w 0x1e0c397800d00be 0x23ac00c801b07a6 0x4013820b00fa 0x7400f82170f0e)))) (q (q (q (w 0x3160f280c480b7 0x11a081c2990c9d 0x40c3c78583086a 0x16c15482670fda) (w 0x6c1e9878302c6 0x7c00c872506b6 0x234202dc001004e 0x10c41da83370582)) (q (w 0x26433f866508e6 0x104c20a810b008e 0xaa40c482870c92 0x1e1c3a3878502c6) (w 0x8ec5be872f021a 0x1f4013805b0ed6 0x1e0c006805f0efe 0x1c941ad801b07a6))) (q (q (w 0x7c10b80010032 0x610588eb003a 0x16e23683790e49 0x17f433187dd02a1) (w 0x1f619486790cea 0xb40ff8a070f1d 0x198c20a84590b0a 0x1e040b186750cee)) (q (w 0x245a081c76b0efe 0x22fc3c487cb126a 0x1b3434f878d0f1e 0x3a407b89d90b0a) (w 0xd6c21282f90602 0x22e43b58103046e 0x1f406881490eb2 0x1dfc3c3878107ae))))) (q (q (q (q (w 0x27cc3ac40f78c12 0x1f61ef807d01a2 0x1f603e82b10f19 0x2b2c3ac835b0f21) (w 0x40e02d8781073e 0xd6c085c475046d 0xbe4332842508b2 0x1dac2c280e9082a)) (q (w 0x58c03e878f0206 0x1dfc15487870f02 0x1e400880f70c12 0x16c133872f083a) (w 0x7400f82170002 0x96a03ec05f0036 0xbe42128809136e 0x105422c833903fe))) (q (q (w 0x1f433a86770cc6 0xaa43c3878102c6 0x1e400886090efe 0x402d8267083a) (w 0x17c00e801f042e 0x9e401f80ba80fb 0x5ec1ad815115ee 0x4843ac842d01a2)) (q (w 0x161417c876b073e 0x18c433184150672 0x19e433a86770bfa 0x1df40b1851b00be) (w 0x3602d8781001a 0x34407e85130f19 0x8dc1d883d707be 0x10b409887228177)))) (q (q (q (w 0x1dac2c280e905f2 0x11243c7877f1172 0x116412280da81ef 0xca41eb847501fa) (w 0x3dc3ac80d102f6 0x1e3c00680bb06b6 0x23ac008807d0892 0x99c03c877f0c12)) (q (w 0x16c3c0841d0552 0x85c3c3872f0002 0x6c00e8017003e 0x12c10d400d80be) (w 0x1f64088766802f 0x17c0748081022a 0xd243c7877f001a 0x5c21682f9009e))) (q (q (w 0x3140ea40bb801a 0x23ac22c817b0676 0x1dc019883d0cc6 0x107413386790cea) (w 0x10c02f80d10762 0x19dc08584588087 0x23c401684150cca 0x182402187590cae)) (q (w 0x340b1805f0efe 0x281424683a90e5e 0xd6c1bf800b009e 0xea400680170176) (w 0x2ae2021c2a9091a 0x1940fb80bf0bd6 0x11244e4847503fe 0xbe4332842b08b2)))))) (q (q (q (q (q (w 0xea40b180e9082a 0x1d62032c48d0efe 0x1bcc05f80d115be 0x4fc042879503fe) (w 0x1e343c783df0892 0x1dac032802d0b0a 0x2c03e837f016e 0x1074133801100ee)) (q (w 0x10c2da82a9002e 0x1cbc006805f091a 0x61404040178752 0x13fc24088890ebe) (w 0x341d480170f0e 0x2ac3e38af0802f 0x12044448a730016 0x5c3c0800d09fe))) (q (q (w 0x13c4d782668087 0x5c3c08af11162 0x2c0548a6e80cb 0x11b400680650096) (w 0x10c00b878106f2 0x11b400c87b0801b 0x160c21a86e0802f 0x12e386850c8087)) (q (w 0x1eac3dd89710f49 0x1963d8848b090a 0x190c0f6834f0b25 0x2b42fd40858c66) (w 0x2a610888c90706 0x278a056c0190b6d 0x140426b40bb8532 0x11244db40c5836e)))) (q (q (q (w 0x3a64a5876681b7 0xcc207bc3111121 0xe2a064c3670192 0x11dc52e41038cde) (w 0x1e3423b80228217 0x104c35c85270a82 0x31423d810b03fa 0x63c0b1858d0b02)) (q (w 0x76a062c1b708d6 0x6dc0c78503033a 0x1e3c14c8014822b 0x2c0628a5100ee) (w 0x45453a892f08c2 0x140c10782110dae 0x6dc085818f100a 0x11fa00ac74f0da2))) (q (q (w 0x1f9c383801504b2 0x69423f40158e9e 0x540c787a70342 0x4340a840158e9e) (w 0xe8c1cb8538818b 0x11d454d86ee8217 0xb1435183b107ba 0x45620a86770cca)) (q (w 0x4c6219833d05b5 0x16fa0c4c4170dad 0x19cc04d41db89c6 0x14f436b420b8c32) (w 0x85e1ad85ca841f 0xd6c23d8523041d 0x31603980c4841f 0x3fa0c1c1830dad))))) (q (q (q (q (w 0xa94202421b834a 0x1aac25783430a1a 0x1b0a10ec163161a 0x58c025425b82c6) (w 0x71e0e384ba8097 0xcd2064c1070191 0x9ae03986c90dca 0x1dea138c07711dd)) (q (w 0x58c25e8207039e 0x9ce42a86d6839f 0x1b5a13ac3790dad 0x120436b42778a76) (w 0xaae28d855a8537 0x1b5a160c8110dad 0x58c15342d58a5a 0x86628d8218854f))) (q (q (w 0x1b5a16bc51b070d 0x58c2b642ed8aaa 0xbd60b1856e85e7 0x1b5a180c1630ad1) (w 0xdd436b430b86e2 0xc7e1bb86d68623 0x1b5a195c51b0709 0xdf436b433186fe)) (q (w 0xcfe0b1850a866b 0x167a1a1c1630a0d 0x58c284435382c6 0xd860b1859a86af) (w 0x167216dc16305b5 0x84436b436d82c6 0xdc62a986d68423 0x1b5a1bac1630a19)))) (q (q (q (w 0x146c24143779162 0xdf628d889486f3 0xef21bfc8f10dad 0x24b436b438382c6) (w 0xe1e45c86d6870b 0x22621c5c1630d09 0x146c4ba43a38a36 0xe9e0b18b0c874b)) (q (w 0x1b5a1d7c16307d9 0x58c207407f80fe 0xef60b184108773 0x1b5a1e2c16308a5) (w 0x58c26e43d18882 0xf9628d892887c3 0x26fa1f3c97f0dad 0x58c36c43ed8a36))) (q (q (w 0xff60b1856a87e3 0x1b5a1ffc51b143d 0x277436b440b914e 0x104628d8a7c881f) (w 0x118a209c51b1001 0x146c459441582c6 0x10660b185b2882f 0x1b5a20fc96d0dad)) (q (w 0x279436b43c18782 0x10ce4f186d68863 0x192221dc9b50dad 0x2bcc36b444182c6) (w 0x114e0b184f4888b 0x1b5a22bc51b13b5 0x146c55844618c16 0x53e0b1814e88c7)))))))) (q (q (q (q (q (q (q (w 0x1b5a21fc43f0dad 0x58c3354467912e 0x11e60b1867c88d7 0x166223fc1630d15) (w 0x58c347448182c6 0x12660b187f88907 0x57a0b9c1730dad 0x58c202415f82c6)) (q (w 0x126e28d8b40880b 0x1fa20bec16302f9 0x146c29244a58a36 0xe5628d83948957) (w 0x4920f5c51b03d5 0x9c36b41258a36 0x12b60b1861a804f 0x1b5a257c58f0dad))) (q (q (w 0x58c02342ad855a 0x12ce0b1861e808f 0x1b5a25cc1630e05 0x58c36f44bb917a) (w 0xe0628d8380897f 0x1b5a25ec1630979 0x58c35144c18f4e 0x131e0b186e2898b)) (q (w 0x1bda11cc51b0471 0x146c1e444cf8a36 0x134e28d89a08793 0x1c5a26ec51b1439) (w 0xe7c36b44eb82c6 0x8fe28d823e873f 0x1b5a110c51b0441 0x59c36b42b18562)))) (q (q (q (w 0x6600c86d682cf 0x1b5a27ac51b0f51 0x58c0a944f78b92 0x3ee07d86d682a7) (w 0x1b5a0d3c163034d 0x2ec36b40ad815a 0x2f628d80bc8177 0x1b5a27dc7c70dad)) (q (w 0x436b400d801a 0x19628d80648003 0x55203ec07d0dad 0x2a436b415582c6) (w 0x16e02d86d68153 0x452085c10b0dad 0x58c098411582c6 0x28c09681428263))) (q (q (w 0x4b641b81508147 0x5420b1c2070705 0x117c232450780de 0x117e1f086810d12) (w 0x1196169818b13f5 0x1d62284c245076d 0x3cc045450b82b6 0x142e285872a8a1b)) (q (w 0x1cb200dc01b0015 0xd4a288caf7150e 0xd2c16d44e989d2 0x8c458b822e8a27) (w 0x24439f85188463 0x181401981f90986 0x1c20e826712de 0x130e154844b0012))))) (q (q (q (q (w 0x4dc02c801b01f1 0x4440fc80930122 0x107413386050066 0x112c22682bb0986) (w 0xf7c21b401b8552 0x4de0e784c68223 0x88c14b81c503a5 0x10f429341cf84ca)) (q (w 0x73c13681ad08fa 0x5e42ec86950c7a 0x4240a5810502f6 0x81c09b8383046a) (w 0xee42f28631107a 0x4162c483bd0d76 0x89c5438a8d0a4d 0x176443786950446))) (q (q (w 0x57c25e81ad035e 0x41406680c70292 0xee41de86310d76 0x2066c2070b12) (w 0xe3c11b40018b0e 0x41633883450a5e 0x10620a4c38d046d 0x123a0e7c35f0726)) (q (w 0x2a113c2e10586 0x1c7c047826580b2 0x2a1c574826c852f 0x19fc3bb42c3840e) (w 0xb7e16f801485c3 0xa9a1afc5b510a1 0x13aa1c6c3b90c8e 0x16040af84b90b2e)))) (q (q (q (w 0x6ca1c9c20706ca 0x14c09f443d8386 0x1c4c3e040498092 0x12602482a880a7) (w 0x9a0ecc1d911d5 0x13d40b1444b85ae 0xcbc069832882c7 0xd0402382531536)) (q (w 0x1f04340867708e6 0x29605282fe865f 0x50217fc15b0ef9 0x1cc223ec9c90236) (w 0x7d40f042ff85fe 0xa7e412829e891f 0x2a261c34506e9 0x6340f7821f0246))) (q (q (w 0xf9c19189ba8247 0x123a0c6c29b09fe 0x145a10fc503030a 0x64237448f8c0a) (w 0x2a426a85b68a2f 0x90a054c5870a2e 0x84405480e3030e 0x2ca054c5870016)) (q (w 0x68c044825102ae 0x20941cf8431033a 0x10cc05d81330426 0x48408c85870152) (w 0x59426240a9823a 0x178c0a88b090e66 0x38436587c100c2 0xa6c1c38089017e)))))) (q (q (q (q (q (w 0x9640ce81a311d6 0x1f4423b841f030e 0x4cc412839f0862 0x47408084330176) (w 0x61c00540618152 0x156457140a98376 0x113c1cb82e68167 0x3862da8aa08177)) (q (w 0x38e4d8829f00f9 0x6dc31284c90afd 0x1ac2070c5b501c2 0x54c19c8407081a) (w 0x13fc056415380e6 0x1c403585cc815b 0xc4c325415785fe 0x114c13e83b5006e))) (q (q (w 0xd941f183db11a2 0x23cc3a5403785fe 0x18920b2c16b02e2 0x7cc02f81e104be) (w 0x11d420e859308b2 0xb41e286630b6a 0xf5c0088b0901c2 0x126a00cca990032)) (q (w 0x68e00880e184b2 0x6de36486650f81 0x24a0f0c0d905cd 0x2d2121c33b03ca) (w 0xbfc2e940b5866a 0xe17f800284a3 0x176a13ec2ff0bb1 0xbfc159429f85fe)))) (q (q (q (w 0xb9e17f86528567 0x1742189c2ff0b99 0xbfc258433585fe 0xe7e17f854a8673) (w 0x227a1edc2ff09d9 0xbfc20a440785fe 0x105617f8880881b 0x53a20fc2ff08d1)) (q (w 0xbfc328414f85fe 0x10ce17f851c8863 0x2bfa0b7c2ff02dd 0xbfc273444f85fe) (w 0x11a617f848088a7 0xfaa23ac2ff097d 0xbfc13043eb85fe 0x33617f80cc84c3))) (q (q (w 0x12ea082c2ff0209 0x112c474406180c2 0x1dac0af875885ff 0x109e13a84268897) (w 0xe9a23bc0290f25 0x147c17944818b0e 0xf4137449b849a 0x7dc3c4403d84da)) (q (w 0x97c4ec80fe84df 0x3144d988da8963 0x178c3408657002a 0xd0419787c10a16) (w 0x1c322804307be 0x1e143a38583012a 0x10aa04ac72f021a 0xcbe15b811b1392))))) (q (q (q (q (w 0x2aa4154829704cd 0x6e40ee4297883a 0x6042328aa90016 0x99c0188185096e) (w 0x7dc27e82b90552 0xf7c28441dd883a 0x2c2430a84c104f6 0x7740c28b2f096e)) (q (w 0xd4405c84b10c8a 0x10740fa82a90062 0x1c9c0e341dd84ce 0xe342df833d0a92) (w 0x10c1d7838b051a 0x181c2378095086a 0x38c197830d0a1e 0x9641db850b063e))) (q (q (w 0x207c0d48615048a 0x19141ef83890a0a 0xc41a880b90962 0x1e413381f50552) (w 0x2a641628aa900ee 0x7742c98b09083a 0x2ac3b3808c812b 0xe7445f80d71072)) (q (w 0x38e05c80ff0c02 0x38c0cb81a50129 0xc41a880791552 0x10740fa82a904ce) (w 0x5641db841e812b 0xe2c33286770e4e 0xf7c2c280430f82 0x86c40f4043858a)))) (q (q (q (w 0x10c54c41a5917e 0x22b4186833b0a16 0xe2427e83bf0122 0x69430a84b10c8a) (w 0xc415483510172 0x71e0fa8267083a 0x7d423e8aa30539 0xc2404a41dd856e)) (q (w 0x2aa4071819703ba 0x2e40d2807900ee 0x7d4154803106a2 0x164a04ac267083a) (w 0x2c2404a821f038e 0x3741328088812b 0xfbc0c080f91552 0xc41a880b9012a))) (q (q (w 0x10740fa82a904ce 0x10743028296812b 0x7d427e84d081c7 0xd4404a86050576) (w 0x107413382a90062 0xa84136409583ea 0xee42ef85e515b6 0x8d20cbc207077a)) (q (w 0x11c425c41a5817e 0xb1410287c0838f 0x7d617183ea83bb 0x8163c1810d0ed5) (w 0x57a10dc4350b71 0x77c3d7421f850e 0xaa420e8031016e 0x1074072800a83bf))))))) (q (q (q (q (w 0x77e0ef82658022 0x440ef81b50551 0x3060608010836b 0x1740efc0310301) (w 0x9ee132841d0552 0x9ec05180310dd1 0x11b413280d9016e 0x3040da841d0552)) (q (w 0xc840198b84836b 0xa5c089813d0252 0x2402c80770df6 0xaa420e80c1036a) (w 0x10720dac0110b6a 0x191213dc0110c2e 0x7cc13d429794d2 0x38a13dc011083a))) (q (q (w 0xc402a40e383ee 0x1074154827b04ca 0xb0c2dd850a84cb 0x442da8299061a) (w 0x145c00b82a9050e 0x99412280c108da 0x3062f28631036a 0x30430a84350d69)) (q (w 0xa1c23c83a70daa 0x145c00b81b50a1e 0x97c322401788da 0x5e1338265002e) (w 0x131a060c26302c5 0x131a08bc137022e 0xfcc55c41378866 0x99610384ea836b)))) (q (w 0x5e42ea844f026d 0x74c0ea81af035a 0x281209bc3b9107a 0x5c49141af8606) (w 0xc2f780d484f7 0x24419280888007 0x5c11080ac81ab 0x587))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,981863342908858432),(1,212935963733464875089856118790),(6,120406120742976),(8,14966702233),(10,127005874454574),(11,1827031),(12,9187514499227467006041),(13,16980517085),(16,9187564034975346139281),(17,1121499123901980838),(18,138550948356126),(19,121510666362994),(21,12282372246),(22,16711630971),(23,31435871780642546117820438),(27,258938448263633569249675328956752809397218535773716486),(29,2332724718724998253256490438705158),(30,11585104750433446281227),(32,297135834935421606908995584024),(33,337590350458075875670792004094748619399223),(34,66498963705999737037684882),(35,549489738181656602),(36,120959903367307),(37,549501283926147120),(41,549486988798509078),(42,7932928700348475007112),(45,986406525491798130),(48,842273747042017394),(49,12618608874393092939858),(50,1666451723256750181),(61,981886983751221391),(62,6899870498173819601010),(63,9335020892325443477618),(66,74962256289157379290308655),(70,9298149907332754260116),(74,1974447),(75,134702859001947),(77,465523393786755840861655188370248951742470),(78,1085497268139327664),(79,2028471242300489109506482273075206),(81,66498963705999737037619338),(82,12550791233),(83,37783433413508831071895631),(84,842273747109208210),(86,15503908978),(89,8486321985116822626319),(90,64986330538815023928729714),(93,76170517985505743893790870),(94,76171514199764863985188979),(96,517946396499173398),(97,616564568016507608981965299865),(98,86441553765684210439544854),(100,7018560560293046684669151216394259),(102,20605366659377968819261176932901052444),(106,923334690366144648),(109,9335052420824390131869),(112,837770147750158451),(113,1085484070174081169),(114,122607291736199),(115,111230326070596803785916464),(116,6899870498174692049030),(123,76473561187231632339738800),(125,117655395164224),(129,1010262439420710375717817466898),(130,68623768606604394096004108801540743202),(133,121510330515570),(136,4501550551669362319416),(137,96766553849992),(138,2474709017520099769701938954944518),(139,460550571094658569225608839190),(145,8338914712451731021991),(146,67103463626397587461988467),(147,1504264403250921486),(148,120958896783500),(149,8191327264454456033427),(150,16624574865262352122691598),(152,1585317102519705677),(154,1139543212849643738),(155,20272755322773881513197608272365084686),(162,8855473083357954695207),(164,103366958025213128301256783),(167,2535548806298001085418097323819039),(168,1288046537603203086),(169,304560755936689072120994717718),(170,13577312604387119996975),(171,14351922699557398528015),(172,136351656124446),(174,1116994974383554617),(175,517946946456313882),(176,15436316774),(177,6862706741816452374550),(178,1612415116274950179),(179,995413728706117746),(183,30225322453892447099502598),(185,1099002566376079474),(186,1819509228529090594),(190,9150666050929243381894),(191,1324114368627269638),(192,7933018772341022417032),(193,1035946121862733938),(196,1139547610090487922),(198,9298240004067803349106),(200,64473683330876377718920003313610309666),(203,36876480542149558088843286),(207,11437499272096353927190),(209,1004404983767179379),(210,1396198901304148006),(211,36876037883342183842832395),(215,67103463585864089290883211),(216,999917328266371207),(217,1342104577746755594),(218,7933005259342915731601),(219,4501365885390727536671),(222,11437373171306787553299),(227,517963990900072474),(231,4501523521824589799509),(232,11142342363015744405542),(236,792727004046802990),(237,1067421837338091579),(238,4501469472580807770126),(239,7933018772341022417041),(240,67103537417881881115041939),(245,102262836715550),(247,124259512213643),(248,69521425977625283500105928),(250,297137347421005832385009909784),(253,138553096355963),(255,16106790976),(258,981886977643372571),(261,412439344547089440561368749610893110755334),(262,11289920815357093109778),(263,97863179329587),(264,102816619585650),(265,138553095839774),(266,1540279456911474758),(267,1364706691409035286),(268,100067571810419),(269,563016481593196635),(270,36876702119267169246715969),(271,851243555451494426),(272,999911829701353587),(275,13208332681419567013961),(280,93702598165047054264844334),(283,12618036865563303231567),(284,9187460449436949430387),(285,119859250683968),(287,67103463626397585247453299),(289,653098920910135345),(293,1657386792527921199),(295,8597218688323234226386),(296,1787947744971800582),(297,12765696388745191309338),(298,247607352773361936419642425368),(301,11806425149670160793647),(304,63140865400600512947019782592875929634),(306,4501528034769327579191),(307,152),(308,1245249),(309,454633859402235799525011484633345714020370),(311,797233351043711040),(312,61057211016662830317445259),(313,129757875617906),(314,120410953375858),(315,1099002567986659442),(316,26297162157928486757777430),(317,1892567),(318,1823976541990764550),(329,1966192),(331,1116961434782892092),(333,15504007282),(335,1841990940500246534),(339,1441187618913452080),(340,156),(341,136355885252723),(342,1042382087290659613793833115686),(343,23757471843),(344,139104932790386),(345,1805998431794724936),(352,842271545871089778),(353,1040449725181411451),(357,1080990361923018823),(360,1818799),(362,134705409843314),(363,981901281160478835),(365,193520221225040),(367,127008559784000),(368,2842746),(371,1824012830304206920),(372,128108541304966),(374,139104664330354),(376,100953866267447237009530894),(377,1693419988130136120),(378,1693419987324829752),(379,7969930299079226622057),(383,995415378645115026),(384,1693419988130267224),(389,118211795902578),(390,1523770),(392,120410819158130),(393,1751918947952836614),(398,1139543212044009646),(404,1540279456911376406),(405,963886882650996851),(408,120410684416114),(409,26599578134329822517215302),(410,1769933346462318598),(411,1504246261309030414),(412,1012735900393213761052850970642),(415,1657386792527724592),(417,1657386792527921232),(420,9335052420824926757018),(423,4501550551669362262064),(425,14020088513050138345532),(427,1657386792527921200),(428,1657386792527921231),(430,2028466291749516060052333485178886),(431,1004405533053411494),(432,14020088513050675347516),(438,14020088513050675216444),(439,12470512453668838203410),(440,136905641074802),(442,1657386792259289136),(443,986406529451376754),(444,15436898419),(446,136355885293683),(447,842273745968128114),(448,569519521498016848592064020595),(449,549469944556175382),(450,1139547610761887858),(451,842273746773524594),(453,4501401918585793077279),(454,549474892694093872),(457,37783175023969513712836634),(458,569519521498012310903213572211),(463,36272091640008665385730100),(465,9335169523761758765171),(466,67103426741923787801411699),(467,3383418),(471,549505682778030136),(472,1540278906820018198),(473,1540279456911474710),(474,12765696388194831515674),(475,563016481593032760),(476,3539066),(478,3440762),(480,986407080079450226),(481,1957934),(482,3473530),(483,299616552525258930575983132742),(484,1062962223410929779),(486,67103316034431699526033555),(488,1139540462795399282),(493,6774572422831445352318307389734982),(496,28723535963),(498,76171514199764863985320051),(499,129757875880050),(501,297135835857889432578000748568),(502,69823657419017042332819571),(504,4243215057748501389391),(509,1117020815256895700),(510,27716902971),(511,9335169526510537777267),(514,549505681972723768),(515,37783396502006285545832482),(517,15503769714),(518,7626493056676983223126425174900808),(519,8191345281052122964082),(520,837770146072379507),(521,6863013045421294633075),(522,62476251402708055010567876863376916514),(523,9298280537015010918515),(524,549502933931933778),(525,12617969311018801094687),(526,144),(527,465561775529117575924051373723523234783266),(531,8191345281056015335538),(536,14942074387581001416719),(539,4501550551669362327608),(540,122105677195626758332080162),(541,9335174027361318928498),(542,1342132616232787978),(543,127007150391410),(544,549472143847866394),(546,986406529921523826),(549,6863008513778348687386),(552,136904701427887),(553,4575283473772280610860),(554,1139532766213939354),(555,129755929460851),(556,12322888959833724805134),(557,68727262109756),(558,1657393389933232205),(559,2454456318477427859907135211257862),(560,1139547609419415666),(561,1135044007644422259),(563,8191345281054136230002),(564,63140865403076392988656523148029206600),(565,549465545972727846),(570,71946493673768975580257750110984880142),(571,7564079385067643846791),(572,28991971419),(575,4501469454986541129742),(576,27717746803),(577,549472143847800858),(583,8892402629995918655633),(585,13577348635934797389872),(588,36573843430029008950460454),(589,7626953570371634206016490975977494),(594,9335169526510470668403),(597,8191336271652905345139),(598,4501469454986473979918),(599,990912328974811250),(601,34155991687194967395319822),(606,4501523500381562552346),(609,1657386792259280944),(610,4501469473131100495894),(611,549456198714441742),(613,15503081502),(615,114912723812467),(617,6899902032168378056819),(619,1135039063466459306),(622,981904029939548275),(628,114852565098897936226943021),(634,12483256435),(635,986406526431354994),(637,127003996086386),(643,10551893411576601034759),(645,1490998),(646,65591900248760962237186188),(647,1785946),(648,93698613726890970654892070),(649,1585329197416120397),(660,120958829625483),(667,842269348726972551),(673,13577312604387052888111),(678,126449676247070),(679,503638508551674704137137611096170661511202),(689,129755929501866),(690,1035949972367917177),(691,103367400792108542871592982),(698,1035949974918717653),(700,15532703509397612847191),(707,14630740083),(713,1884262),(720,562985691509047338),(732,563016481593196636),(734,4501550553319300980824),(735,563009333223759931),(736,1139543212044271820),(737,1504313883555913798),(746,1747451634491162658),(747,282280554242613596177798807570),(750,12322934004626561294350),(751,3449143),(752,3481969),(753,3514655),(754,3547451),(758,1121515066753228950),(760,1360149213027319846),(766,3547423),(767,3318049),(768,6789108968389319221384),(770,132505379938449),(771,14631256187),(772,126458199072832),(778,2064508),(779,96768768483467),(784,11437526296992653131814),(788,3383607),(789,8523413698179507732623),(792,3547447),(795,3416379),(796,7969961800084342595720),(797,13208332681418425950255),(799,139104395796656),(802,2031736),(810,16106790942),(811,1117019166324744326),(815,3088719),(817,3481935),(818,3514703),(822,2908499),(824,3383639),(825,3449175),(827,3514711),(832,3514715),(836,3514721),(845,3449191),(846,3481959),(852,999917878961627271),(855,12765561280206010277919),(856,26297162157915291007500302),(858,14020088512500852293692),(859,7969930299079227023496),(860,3416435),(861,3449203),(863,131957033410763),(877,1121528813870252208),(878,3383667),(880,549505681167409232),(883,8154438258465516388488),(884,547222695745580433061920735368),(890,4295352335),(901,1121518915044114607),(904,8523413698179507806374),(910,10551893420373029634070),(913,100615582810247),(914,999917328870269063),(930,8117274542246364078220),(936,8191345281055344517277),(941,8191340768108727459987),(943,8781690634858845749382),(955,3407994),(965,770184260119650354),(970,16980517072),(985,124258371461295),(992,3506298),(996,990878239617548315),(997,13872496542763753201751),(999,1071986468854382766),(1001,1504264403250921542),(1002,1139532766213980314),(1003,196819561537571),(1004,14832836817),(1005,3383655),(1008,1697887849535553558),(1009,16175128798),(1010,3449209),(1014,119311441690777),(1017,3689583027214254170122),(1019,549501283120906319),(1021,100617260687510),(1023,119311240405195),(1027,11142297321521979711530),(1033,1139531114798768285),(1035,1121523864993988761),(1040,8117553798961654112390),(1041,120407060603014),(1044,1585335794150318160),(1045,3481903),(1054,3547439),(1057,1040432131183337622),(1060,3416445),(1067,3383631),(1071,2941271),(1073,8080597228530393317516),(1074,8781492448984833335435),(1075,999917329071677587),(1078,842274297670213779),(1081,792727552393306248),(1087,1135043453391888414),(1089,166029410197518),(1094,13651694121256531943474),(1095,139104060407925),(1096,139104597450972),(1110,1071957328373358734),(1123,999919527894032538),(1127,68725584314442),(1128,2028466290842674116885172300431366),(1136,13872496536164938293303),(1138,130857387704518),(1141,1425454),(1147,27381350499),(1149,139104395690160),(1150,12282175623),(1169,1892574),(1177,614085362801592058547415859383),(1182,1974494),(1185,73752592536779443454320793),(1186,1071986468854644940),(1188,12322934004626561294410),(1190,8523395679382683172999),(1207,139103053611165),(1218,8191327264457341984921),(1222,8191322758108935299207),(1228,1071983720075436198),(1243,8191345281055143190685),(1252,121510733349021),(1253,9298240007917235052746),(1260,136903761952921),(1273,972878135094853777),(1274,1121515064739938449),(1276,129757540073547),(1277,127558852591782),(1282,8191340768109532520602),(1284,121510599155912),(1296,136904701575321),(1305,100615582834826),(1331,9335052420824927109274),(1332,563016481593065532),(1336,8486502191235264069766),(1338,1040432681274695830),(1344,1346631267655188514),(1347,11437499272096421175334),(1351,8892348568106947690634),(1353,8781690634858845749391),(1356,78),(1357,2028466291749516073564784185065478),(1364,96217066512527),(1369,999920078253432971),(1372,7969898747490334834833),(1381,8191345281055680061597),(1384,138553095594014),(1387,120410147537030),(1389,11437499272096421175318),(1391,100617059246230),(1397,999917878962176023),(1402,102816283836555),(1410,114358941237388),(1412,1753174),(1418,837770698042949747),(1420,123617129618052973334986786),(1422,11585325462549315379253),(1435,27381252195),(1437,13872496542763753201720),(1443,108202661326189092844003375),(1469,792717656788680844),(1478,127005875183766),(1479,7674552679528794251400),(1486,1121528813332930705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2554804 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99c20e84770fd9 0x16e02d83c1095e 0x16c4e483f304cd 0x272202dc2a90782) (w 0x5c13382a90362 0x138c1a2833e85c7 0x5c3928423065a 0xde454782928607)) (q (w 0x7400289fb0606 0x108c1d386ab003e 0x16c27a8a990e4a 0x5c0f280790242) (w 0x17404982e30116 0x99c01482a90fda 0x17404981a1083a 0x99c01482a90fda))) (q (q (w 0x5c3a8405b883a 0x115414e43038552 0x17402d81430606 0xaa417180170fda) (w 0x24a02dc267083a 0xb3c35b42e3833a 0x22a167c05d0576 0x2e416783038d52)) (q (w 0xa402d80f901fa 0x99c154841d01ba 0xa4181405b802e 0xc0e133841d002e) (w 0x3f407c80b9059d 0x99c06e841d0052 0x24a167c2a90606 0x1fb402e802903f2)))) (q (q (q (w 0xc0e167841d0552 0x22c00e82e30481 0x7620e82a900ba 0x40ea82ad0c31) (w 0x17c254847f02f6 0xab605685928003 0xa4c00e850b0002 0x16c00b84ab0606)) (q (w 0x7941fa864501ba 0x22c03c88eb0126 0xaa43f6805d0052 0x613382cf083a) (w 0x7620e802904cd 0xaec06a819d01f9 0x3e405c86a90362 0xaa4133801d01ba))) (q (q (w 0x7ea02dc41d002e 0x12a402585a7084a 0xeec06a859303ca 0x7419d801f05a6) (w 0x1ffc1fa86450fb2 0x181414987ed0646 0x1074133805b07de 0x99a00ec0170002)) (q (w 0x7ea00fc017131a 0x1854053822104ea 0xfd432287ed07ae 0xfbc30282931532) (w 0x420e826700b6 0xb5c0564079802e 0x169c03c859307de 0x1c00087d90646))))) (q (q (q (q (w 0x16c3f6801d003e 0x13fc47240ad84ce 0x12bc2a0841908f6 0x1e42c982c3015a) (w 0x7c1ad85a70c2a 0xfd432287d9003a 0xfbc3f683230ffe 0x76000826700b6)) (q (w 0x129c1d386c50601 0xf5c161818b0942 0x16c1fa86450fda 0xb4c1ea82d504ce) (w 0x12bc30385bd0b26 0x37400e853f0556 0xfd432287d907ae 0xfbc30282930ffe))) (q (q (w 0x420e826700b6 0x6342c9401d802e 0xfd432283d7014e 0x107454c86050526) (w 0x402d83ef0ffe 0x7413382990c2a 0x13744a640798552 0x160c05380790b26)) (q (w 0x26dc14c86150a1e 0x3741548007003a 0xfd432287d907ae 0x18141498a990ffe) (w 0x1074133805b07de 0x63200ec0170002 0x164c16983d505ae 0x18542878583014e)))) (q (q (q (w 0x37400385ad136e 0x1ffc1fa864507ae 0x5c30282930646 0x7420e83ef1532) (w 0xaa400087ed0fb2 0x57203cc26700b6 0x64c1ad850b04ca 0x129c16989fb003e)) (q (w 0x150405383010b26 0xe9c30a86c5076e 0x12bc1be84f50b5e 0xa4c00e80790146) (w 0x1ffc19283231532 0xfbc3f686450c0a 0x16c1eb87d907ea 0x413382a9083a))) (q (q (w 0xaa44108001800a 0x12d416689fa800b 0x7940ca847f0b26 0x22c04988eb00be) (w 0x2c02c860501c6 0x99c01982a90002 0xaf417b401d883a 0x17c0f2833706ea)) (q (w 0x27ea00fc08b0126 0x11fc0ea859302ee 0x69202dc3b9107a 0x1e140a783d3039a) (w 0x5c0f6872f0e8e 0x1bd43c5805680f3 0x16403c805b00be 0xee4318841d0552)))))) (q (q (q (q (q (w 0x9c40f9887280b7 0xbbc172805b11d6 0x741498345003e 0xff43e086ab0cca) (w 0x2c02c830d040e 0x99c01982a90002 0x27ca00eca99083a 0x74285801f81be)) (q (w 0x272422387ed0886 0x140b3841d04ce 0xaa4000800b023e 0x27243f68ab8803b) (w 0x7402dc0d9016e 0xaa41338005088e 0x1f5430a4005883a 0xaa400b837b0236))) (q (q (w 0x18542248428803b 0x1400e800b023e 0x161548001002e 0x14000801d15ad) (w 0x16414e814280f3 0x234223805a8147 0x4183800b016e 0x163420e82a904ce)) (q (w 0xaa400280791046 0x90c0ea40058002 0xee4332883d066e 0xa84060405b8f82) (w 0x1d1416b407982be 0x23615c8321064a 0xb5a056c0310c71 0xb62046c08d0162)))) (q (q (q (w 0x356172800104f6 0xab206ec01707a9 0xf5c30a8293014e 0x38e13383f50c8a) (w 0x3e6126888f075d 0xfd4000801702f9 0x3e42858b8d04ce 0xaa406e808d01c6)) (q (w 0x1f641fa864507ae 0xc8c1f7841d0c0a 0x44a046c2670fda 0xa1c03d838d03ca) (w 0x142c022813f049a 0x3c406f80d901de 0x2a641548005011a 0x1f641fa864501aa))) (q (q (w 0x23613387ed064a 0x37600b830b0795 0x1e2071c0171309 0xf2c05f83970f92) (w 0x2e406e801707a6 0x38c285860501bb 0x1074154805904ce 0x96c0f281d881f3)) (q (w 0xa1c03d8051071a 0xe9c3208045027e 0xa2c0bc816e829f 0x12c15388eb090e) (w 0x57601a81e503e6 0x1dc47589230109 0x53c076815d0112 0x16418682670526))))) (q (q (q (q (w 0xe9c320841d0552 0x93411981770706 0x18c428580bf0c8a 0x2dea0a7c33b0772) (w 0x164133807703e6 0x7d20aec41d0552 0x12c16d84e50722 0x2b442a1845b03da)) (q (w 0x23ac06287390e7a 0xac430a828d02ba 0x1aac2f1814f0ac2 0xea41d387c10d0e) (w 0x3ac54c850f0676 0x2c07c826701c6 0xf4c05f830d0002 0x2341e582ff074a))) (q (q (w 0x31600280d5002e 0x31207cc051087d 0x4005805901ba 0x142c186841d0552) (w 0x99c06a808d01c6 0x31406c83d2818b 0x99c00b80d5011a 0xc84095813e811b)) (q (w 0x18e455c80870576 0x21e05b80d9002e 0x13ec22581b70029 0xcec00082bd05b2) (w 0x1cbc00282051532 0xa1c09f83f3011a 0x1fb419287d9028e 0xf541548267016e)))) (q (q (q (w 0x1f64192813f0162 0x36405b80870fda 0x10741548267002e 0xa1c15585ae802b) (w 0x24cc21a844b0c2a 0x143c00b84dd0fee 0xf5c3978005040a 0x21e13383f507e6)) (q (w 0x7941a782730b25 0x3cc03d80510226 0x16413380450252 0x5ba028c41d0552) (w 0x8b42f181bf0a0e 0x1f0422084830096 0x5f425484370a16 0xa1c20586450b26))) (q (q (w 0xcec00b808700a2 0x141028785061a 0x23430287890e5e 0x5400580351532) (w 0x1f641eb841d0002 0x1fb419183f50c8a 0x6e4267405184ce 0xb641f381b711d6)) (q (w 0x1fb41918051057a 0x99c19d83f30ffe 0x2c046872f1532 0x1fca028c001002a) (w 0x12f40b181c10446 0x37c285844b022e 0x5c16b83cf017e 0x1cbc00282050f0a))))))) (q (q (q (q (q (q (w 0xc6419183e7010f 0x99c17282d90576 0x2c01a808d061a 0x2c60288001002a) (w 0x131c37a815d11d5 0x81400b83d3017e 0x2c046872f000a 0x1440588001002a)) (q (w 0x240f88044802b 0x14600282a9002e 0x14400583730799 0xb64071844b050e) (w 0x141028001002e 0xfbc15c82b70e5e 0x14615482670172 0xdac1f4850711a1))) (q (q (w 0x94c16d8645017e 0x6c1f280bb0d5e 0x178c2878017085e 0x37c22540b18d12) (w 0x5c357835b079e 0x2ee397830d04ce 0x1ec01881f90225 0x1640028267027e)) (q (w 0x107415480010016 0x31405883e0818b 0x1e143a3850f061a 0xb843978005040a) (w 0x2a6400b805110ce 0x2e41f783890572 0x250a028c2a904ce 0x219c0228615012e)))) (q (q (q (w 0x144013807f0616 0xae41f780b906aa 0x143c0468015056e 0x1400b82670552) (w 0x150413040158676 0x12a459d87d70436 0x1b54362850f0b7a 0xef434d80050902)) (q (w 0x14632285410b26 0xad415c82d90749 0x14414984f9128a 0x138c1bc8001002e) (w 0x143c32286150436 0x7dc3e74051800a 0x129c149809d09f2 0x1441eb83010b7a))) (q (q (w 0x150420e8379002a 0x1854322821b09c6 0x143c2c984810d8a 0x2b40054051800a) (w 0x426c8945060a 0x92a03fc41d0552 0x334397408d8952 0x15941a2850b010a)) (q (w 0x1404475808d0912 0x4bc1868001002e 0x1424086ab0552 0x12a43eb80510b1a) (w 0x2a641de869b0c8a 0x138c1ac408d8b26 0xde4254808d00fe 0x164c24086ab0c8a))))) (q (q (q (q (w 0xa4c00282671532 0x6c1ff85c080ff 0x13cc1d1408d86f2 0xfbc1f987ed12de) (w 0xaa4028808d00fe 0x60a028c267000a 0x29c149407f81b2 0xcb427984f10c2a)) (q (w 0xf5c3f68645060a 0x23620e80590b26 0xbac04bc2e301f9 0x5c04683d305b2) (w 0x2a640028027002a 0x99c03f800b00b2 0x107402882a90002 0x17c23f88ea811b))) (q (q (w 0x24c04581e503e6 0x22a049c05901da 0x4fc03d80b18062 0x23406f850b0126) (w 0x10742c9800b00b2 0x9c15480150002 0x99c028807f000a 0x914060850a80a3)) (q (w 0xe542bf80bf01be 0xcc1d2818105d2 0x9c0f88575056a 0x10741548001002e) (w 0x205a046c26707ea 0x3041228239049e 0xe5405f80df0a16 0x3061fa8001002e)))) (q (q (q (w 0x219c5388ab90701 0x5c06080d9016e 0xfd420e82a90002 0x14028830d04ce) (w 0x11614e80448183 0x24e06f80930a15 0xbac045807b0145 0x11404983d305b2)) (q (w 0xac403f800b00b2 0x400b808d0182 0xc3420e82a9000a 0x5413383f50b26) (w 0x9141d7404580a2 0x1362028c64507ae 0x1b1436e852708f6 0xf5c04e84a70602))) (q (q (w 0x2361eb87f680ff 0x23414981f700fd 0x140c53a850b040e 0x18542a08a99085e) (w 0x4dc12a407f8c8a 0xa3439787470dea 0x79424481c9051e 0x23c1db85b914d2)) (q (w 0x14403f88eb0102 0xf5c1fa86450a82 0xc9c18d8027015a 0xaec186861500ba) (w 0x54002800112de 0x219c06c800901d6 0x1462178017008a 0x142c42180811609)))))) (q (q (q (q (q (w 0x13ec143800102be 0x51c08080af061a 0xaec028805d027e 0x3640048015036a) (w 0x2dc00b804510ce 0x1852028c2a9083a 0x66c209408d852e 0x142c06f825d0afe)) (q (w 0xc34046815f0127 0xfb44b7842f00a2 0x11400b8005004e 0xa34287810d0552) (w 0xfb44b78615061a 0x11400b8005004e 0xb743e9408d8552 0x151422b83eb05f2))) (q (q (w 0x6ac27184e50cca 0x16fc3e0845b0fee 0xa3453482070b42 0x191405e82930126) (w 0xa34046873914d2 0x2a64287830d01d6 0x25bc30a842f00a2 0xea4002802707da)) (q (w 0x2361548045002e 0x178c1ad8aeb02a1 0x117c1f0804700de 0x1d1c39780170c8a) (w 0x125c26f40938f0a 0xd0c1e582f909c6 0x1a04355835b04a6 0x1f041d380470356)))) (q (q (q (w 0x129c061850b097a 0x2f414981ff082e 0x23439782050126 0x10bc01383ed12de) (w 0x143c18682a9002e 0x2360228a99000a 0xa1c0a380b9010d 0xc343e086810176)) (q (w 0x2c02c80350a1e 0x1074154800100a2 0x1cbc0028205011a 0x23c0f988ea810f) (w 0x4a421a807b019a 0x8142258287010e 0x5439787470f0a 0x4bc002850f061a))) (q (q (w 0x4028800b00b2 0x142c046841d0552 0xf3c05c82d6810f 0x1e414380bf028e) (w 0x11203cc01702be 0x4c001408f9442 0x2b6c086810f02d6 0x81c12680790c42)) (q (w 0x3ac1d4850b010e 0x2c02c8035061a 0x1074154800100a2 0x143c23c8631011a) (w 0x7c20e4003800a 0x23c001864480f3 0x40410f400380f2 0x21e0fb88ea80f3))))) (q (q (q (q (w 0x11409f804901f1 0x4028800b00b2 0xc046841d0552 0x13c026843e8093) (w 0x11400a80ed0116 0x4028800b00b2 0xaa40248003083a 0xc01880968007)) (q (w 0x1440058059002a 0xe154841d0002 0x4a40a3807b0a19 0x11a2024c41d0552) (w 0x1cbc0db83450682 0x1224146884906c6 0x16e45348777008e 0x1fc15e810111d6))) (q (q (w 0x3cc07a83d5027a 0x10bc20e801701e2 0x2a641f782bb064e 0x25bc30a85411412) (w 0xfd432282a907e6 0x117c009805a808f 0x1cbc3a382050e3a 0x12242f1828d057a)) (q (w 0x16e41f08a6907aa 0x1ec475813d01de 0x11c045805f00ee 0x185454c802705fe) (w 0x5c024842f12de 0xfcc1f78045002a 0x1914002850f061a 0x144005805907ea)))) (q (q (q (w 0xc20e82a90002 0x25bc35a86148027 0x28a023c2a9085e 0x2124023832d09e6) (w 0x107415480590eee 0x13c026807b087e 0xaec0028045002a 0xfd432283ef07e6)) (q (w 0xc00080510016 0x1640588013050e 0x144154841d0016 0xe13380150002) (w 0x161400e84f70015 0x13d4154830d0c0e 0x2e3a001c0010006 0x2c0198445009e))) (q (q (w 0xddc46381e11392 0x5c0908275084e 0x107415482670002 0x9c0a140058006) (w 0x4e001811d00b2 0xb0408c80b70169 0x99c00180010016 0x47457a40158552)) (q (w 0x7600182a9002a 0x17fc15280c702d1 0x184c117823504a2 0x6cc16486310c22) (w 0x16c1dc81bf02da 0x164c0bd847f095a 0x15c21f88eb00be 0x4bc13380eb04e2)))))))) (q (q (q (q (q (q (q (w 0xaa402c80350106 0xd6c4674035883a 0xaec04582e50796 0xbe4182804f0fda) (w 0xc400e81fd006a 0xa6454c86150b06 0x99c13180170026 0x107402c80050a1e)) (q (w 0x4741bf850b0376 0x4e00182a9002a 0x4c05c80270a51 0x54001800504ce) (w 0x86414140058552 0x27cc01586e68027 0xc0a1801301be 0x138c10d40158062))) (q (q (w 0x19140d783c90a1e 0x5c1f983f50fda 0x1854133811d000a 0x7615480030532) (w 0x47400484d30009 0x107400f80030552 0x2400a801d04ce 0xaa408e841d000a)) (q (w 0xc0dd800304ce 0x1540ce86e8800b 0x36405b813f0062 0x4002800b0232) (w 0x107415482670006 0x1740ef800a8007 0xaa420e800300b2 0xe12000c00104ce)))) (q (q (q (w 0x7141a9400389e6 0xd0c1ab817508e6 0x151c22e840705ce 0x1b842ca8342800b) (w 0x9241808005069a 0x101442486ab0d8a 0x161ef8777074e 0x6440d6822b04d9)) (q (w 0xa8423a81570baa 0x2641e82a5048e 0x18d414884e90565 0xdb200ac2570082) (w 0x5600a8223044a 0x11ba00ec1ad08a5 0x7f4107401f802e 0x9e0bd8b47046a))) (q (q (w 0x2a6c14f88f7044d 0x19cc24d83b28057 0x1cda01ac7e50bbe 0x1cd439d873307e2) (w 0x63c0118b148083 0x1bb2022c26704ba 0x19541a386db03ee 0x131a023c7330676)) (q (w 0x183419a80690212 0x18c4103823502fe 0x129c26140498772 0xd7c25181e504de) (w 0xda4024830d030a 0xe2c20d82bd058e 0x1d1c16f875901a2 0x72c2da83df02b6))))) (q (q (q (q (w 0x107424682670022 0x1f0433b83a70d56 0x12600b8a991612 0xd7a026c1a304cd) (w 0x440c7804d03e6 0x124322404f84ce 0xcd4143803c8093 0x8c4224860d0b56)) (q (w 0x32c069853f10fe 0x56401a8207075e 0xf7c186804d0a16 0x124393872f014a) (w 0x99c00881cb0c8a 0x18dc1de82a9091a 0x2c241dc86310eee 0x99a01ac01708de))) (q (q (w 0xaf4228403d9442 0x142c01e83d70716 0x2c241338011009e 0x12601a8017083a) (w 0x15ec0f1888d0c55 0x8d412281ab02ee 0x1ae42da8adb032e 0x5c1dc86310eee)) (q (w 0x2cdc295404d840e 0xeac1d680cb0672 0x199424683d7009a 0x2c243bb86b90f82) (w 0x218a026c207002e 0x13e02e814700f2 0x3cc0f98aa90111 0x276402e804f016e)))) (q (q (q (w 0x13416d842f007a 0x114023830d0a16 0x124393872f014a 0x4454c846f006a) (w 0x1a1c20e82a904ce 0xc3201ac017074e 0x16042c486151026 0x4415480350b0e)) (q (w 0x3440cf403584ce 0x108429b80e8807b 0x99c3d9812315be 0x384133404583de) (w 0x44237841d008a 0x5c01a837904ce 0xc3440982a8808b 0x161c2c085890c2a))) (q (q (w 0x42023c2670022 0x1cba024c267012a 0x12f413682a30296 0x1ecc186404d840e) (w 0x138c0d5833f009a 0xbe422c84d909c2 0x1241498949068a 0x99c00885b51532)) (q (w 0x1142858b0906f2 0x1f0433283a70d56 0x11c00b87770c6e 0x1201ac0350b26) (w 0x7dc24740058952 0x169a022c3d10b6a 0xa6c38840478892 0x440c28035002e)))))) (q (q (q (q (q (w 0x185c005404984ce 0x1074133801103e6 0x4456f88fd01ae 0x344285404d84ce) (w 0xd42778044809f 0x11600f82670022 0xd42d184cd02e5 0x1f2c32f894880a3)) (q (w 0x2c243228a990b26 0x1140248293002e 0x144023853f05f2 0x2dc0a083310856) (w 0x7cc30b800b0236 0x4420e80e5006a 0xaa4026844904ce 0x25439e4045803e))) (q (q (w 0xf7c16280a70716 0x142c54c85930b0a 0x99c008830d0c8a 0x13402480171612) (w 0x10ea022c0450c2a 0x11841fc89d909e6 0x1c2a023c03504ce 0x1074133801103e6)) (q (w 0x97c023404d808a 0x99a023c01f04ce 0x642624051973a 0x99c0278a990b26) (w 0x12400b8b09006a 0x1360268045005a 0x14432a8829083d 0x199433b8689083a)))) (q (q (q (w 0x1cec39987c10032 0xd4133804d0e4e 0x5c0168b090802 0x12402280470c2a) (w 0x39403e4017803e 0x10742da81f310ca 0x5c01a82a90242 0x4600f82670022)) (q (w 0x5e157829f0d2d 0xb4200cc0110fc5 0x4449e401f8022 0x1160088922806b) (w 0xaec07b839914cd 0x4425288fb0c7e 0x12613e8612808f 0x105200fc01f11d5))) (q (q (w 0x150429381cf0406 0xef435d83fd0d8a 0x13e0c78b14809b 0xd82028c4f90269) (w 0x224202ac48b0912 0x33c01b405785da 0xfc416280c90ace 0x1a0433b86650bc6)) (q (w 0xf8c1ae40378f82 0x5340378069098a 0x458483b503ba 0x2c241f1821c80b3) (w 0xac22c405b8002 0x131417e814d019e 0x1a6c3e0866502ca 0x45848367077a))))) (q (q (q (q (w 0x28414f81028057 0x54428383b100d2 0x181202ec6770bc6 0x17e277879507a2) (w 0x4c411b802b00b1 0x458483df006e 0x1a0433b83a70d0e 0x81411d8a990f82)) (q (w 0x1e1c3c287470f06 0xae0ad878d008a 0x27cc1d083fb0351 0x1c8c0fc8259030e) (w 0x116432b81ff0052 0x199405f814d0a16 0x1e1c3e084c50716 0x1e341ef841d04ce))) (q (q (w 0x4304877f1612 0x4142bc40598022 0x1a61ef86ab0d5a 0x4cc1e3835b0fa9) (w 0x2c242d385ad0a7e 0x44c00884490002 0x39c1a181e509c6 0x1e240ff84a900d2)) (q (w 0x2acc005802900be 0x3430a8449081e 0x182402c84f50b0a 0xaa43b587470efe) (w 0x107413380450f0e 0x2c240ad878d07be 0x4401584010002 0xae28088ac801b)))) (q (q (q (w 0xa40d086bf0121 0x1d7c549849f140a 0x27a014c0111332 0xafc163841b061e) (w 0x1f0433b838b0fee 0x49c13583d9007e 0x1f042638665020e 0x5c400b403f81a2)) (q (w 0x40028b08802f 0x1d419a85e8800b 0x14a03ac00f00b3 0x6f400b80d3004e) (w 0x5ec1628b47034e 0xef434d83b90c62 0x1e6008842880ef 0x109203dc0110859))) (q (q (w 0x44565407d8022 0x226008875a80ff 0x2812046c01108cd 0x440be408f8022) (w 0x24e00883488123 0x2aca04ac0110249 0x4411f40978022 0x27e0088750813b)) (q (w 0x18ea008c01101b5 0x138c4fc40a18596 0x2060e580808147 0x23aa052c1cb0639) (w 0x158c47540a79552 0xae01588ea815b 0x2c22027c04f11d5 0x9400240af8002))))))) (q (q (q (q (q (q (w 0x1639c87270e86 0x7ac058c111015d 0x2bc0a4841e816b 0x215c338868905b6) (w 0x12a417a86c50d9a 0x2e41ef80ae8173 0x1ccc32a80b10b16 0x1c9c396873d016a)) (q (w 0x340ac873b0e82 0x21c20e40b18452 0x14425e8101008e 0xde405284db0356) (w 0x13e4006872d03d6 0x123a023c0b109de 0x13bc27c841d03f2 0x2c4023801b00ae))) (q (q (w 0x11cc0ed8514808f 0xebc1c780430676 0x23841ef8237094e 0x1b1433b80af03ca) (w 0x1ccc1d387c1071a 0xa34002873d09f2 0x56402380250e86 0x1cb43a0873b0e5e)) (q (w 0x22002c00d0452 0x79c1c64025837a 0x19b41b74043852a 0xbcc15780cb071e) (w 0x1b145a38329042a 0x18bc314869d0cee 0x113400140478c5a 0x149a001c2b113b2)))) (q (q (q (w 0xc4a028c48b090a 0x1dc3bf405781a6 0x14016876b0f0e 0x28605087be810f) (w 0x2bc2c9817b0a21 0x6cc04c8048814b 0xe4007816d0382 0x201c543822f0466)) (q (w 0x153a007c17b08fe 0x1d2c103828b0512 0x7b412d800f0ee6 0x9b40d6854e8093) (w 0x1dfc37a85dc8163 0x1f0433287870f12 0x96a05ac005005a 0x2522007c1ed001e))) (q (q (w 0x2e63b685430146 0x14411a80570ba9 0x2e410381bd035a 0x5b40d5800f048e) (w 0x5ec23f88070072 0x7b41bc8005005a 0xa8412380b080af 0x1d2c3db82070092)) (q (w 0xb42b080570ee6 0x126057858d000a 0x5143cf8025150d 0x1243a687b90eea) (w 0x1aac3208229016a 0x1794318883d074e 0x1aec3e086650772 0x14016801f077a))))) (q (q (q (q (w 0x2d1c54c4025815e 0x12605783bd0d36 0xac41c283f912dd 0x1e742a1826909c6) (w 0xe9c355804902c2 0x11ec0578087005a 0x28400282290312 0x2bc012818908f6)) (q (w 0x8a400f83bd0d36 0x28a012c005005a 0x168446785bf0356 0xe4c086872f15a2) (w 0x1854057850f06ca 0xd6c03e4049840e 0x34417c80531396 0x19943c4872f0fa6))) (q (q (w 0x6ac26b40578f82 0x2a6416280570b42 0x18541e180af0092 0xb42c9830d040e) (w 0x1261bc8025000a 0x2a6405a87270011 0x81c01e81bd00a2 0x164c18680a502f6)) (q (w 0xee42f28631015e 0xb402483bd0d76 0x541c14009800a 0x52c23883dd00ba) (w 0x1774414841f01a2 0x1e143c481ff0e5e 0x19941d386d50d0e 0x3ac30a87c10cee)))) (q (q (q (w 0x2bc54c82c504ce 0x13941ed40158802 0x107c23883dd0b7e 0x56c14986551052) (w 0xa3402a80af058a 0x1a1c2b08401002a 0x19dc33283a70daa 0x5942c986150f82)) (q (w 0x2bc1de869b1532 0x3440378114802b 0x1e143c4872f0bba 0xf63e08665015e) (w 0xf740568b1d073d 0x20a417c82fb09c6 0x116c4a485bf0fee 0x56c1498ad10caa))) (q (q (w 0x17941d38687015e 0xa343e086650772 0x59400a850f007a 0x164c18686151532) (w 0x2bc00480250ac2 0x1401683bd0d36 0xc3403b8a98802b 0xb405780090b26)) (q (w 0x1601a8015000a 0xc441fb810b1285 0x114002400986e2 0xe6c05b832a800b) (w 0x5622480930282 0xaa012c2f103a9 0x142858007014e 0x13d42c580688057)))))) (q (q (q (q (q (w 0xac0f6808506ea 0x2bc20e86550122 0x1c9c39680050a16 0x1cec25487330e5e) (w 0x13a015c00d0e82 0x99c002850b04b2 0x13400e403d8996 0x5dc23d846b039e)) (q (w 0x85415e84a3093a 0x9403580710076 0x150c0258317094e 0x198c33b803d03da) (w 0x16c37086ab1056 0x13d41fe83c50f82 0x1c9c39684ff0996 0x1954399872f0e72))) (q (q (w 0x343a080af07be 0x36006873d0056 0xd6c183811f00f5 0x2fc2b380530a1e) (w 0x1428584110016 0x19dc54c82c50552 0xb405785930f82 0x1447e850a803b)) (q (w 0x35c0cc8600804b 0xaa4012801d162a 0x14285826704ba 0x7fc0db401d801a) (w 0x143a012ca990e5e 0x1104080840900f6 0xd6c2308615051a 0x7f4262805307ae)))) (q (q (q (w 0x974120823d017e 0xbe405782c504ce 0x137c27185428057 0x17c424a81ab08f6) (w 0xee0578a99058a 0xbe401d81770055 0x7c00e80251292 0x178441586630d3a)) (q (w 0xc342c982c5078a 0x1428580af1532 0xa4c022800d005a 0x361318005806a) (w 0x1200ec1bb0009 0xa0400240258242 0xb614180048057 0x1201dc27f0009))) (q (q (w 0xa14002403d8532 0x12e006820c8093 0x12026c2110009 0xe1c002404f90da) (w 0x14e03f800480a3 0x1202ac0890009 0x2540024057811a 0x8e011800480b7)) (q (w 0x10f202ec00d0bad 0x27c002400d801a 0x186030800480d3 0x12037c0a90009) (w 0x4c00240118022 0x4e2318022800b 0x7440e988070165 0x2a04006407783da))))) (q (q (q (q (w 0x91c117400d8386 0x159c54c407d8402 0x1f0433b80af01a2 0xf400a850f0b26) (w 0x1fe13380010552 0x1401880ab0c01 0x3c0d58245005a 0xa4c03f872f03a2)) (q (w 0xf1441583a70c82 0x99c20e83bd0bbe 0x164c0bd82a9007a 0x10c421c40058a16) (w 0xb60bd84ad08d6 0xb4018c1ab0091 0x8d40fe82090402 0x1e1c3a3878502f6))) (q (q (w 0x56c06883bd0bbe 0xb600f850b015e 0x340aa847306a5 0x7440ea82a10072) (w 0x5ec00781ed00fa 0x1ce439d87430e5e 0xa4c285802d0e4e 0x1aac32087771092)) (q (w 0x177c1e2882b074e 0x7c002801f077a 0x99c01e8014800b 0x1854007c0010552) (w 0xd400285870b02 0x56290812c800b 0xaa2013c0270761 0x1ac2007c00f004a)))) (q (q (q (w 0x1824263817b002a 0x56c06886f50f0e 0x7c057850b0002 0x5602280050202) (w 0x17b2011c25d0045 0xfc432280bf07ae 0x99c28780370ace 0x1f0433b85931532)) (q (w 0x161c1de86bb00ca 0x22a016c001015e 0x15401980810276 0x27402d808f000e) (w 0x77419d82f900f2 0x18540128581036e 0xb1400082a904ce 0x7c0078073015e))) (q (q (w 0x2a6420e80450b26 0x20f4441802c800f 0x1cc00385870772 0x7c00a80451532) (w 0x1cdc0e38040800f 0x2bc0008101004a 0xac01e8012802b 0x974011804f00de)) (q (w 0x3c3a14005800a 0x3e00385810b0e 0x195400a80050109 0x99c154800f0e5e) (w 0xd4022801f000e 0x1e1628026800b 0x7a007c0350e79 0x111c0344007800e))))))))) (q (q (q (q (q (w 0x99c00280028027 0x15c0c5800a8007 0x9422480970052 0xaa420e800104ce) (w 0x6427f80050536 0xfc07d81528017 0x1bd4149800b0a1e 0x7c00c8a9903fe)) (q (w 0x2bc06880050002 0xcca005c7850e8e 0xbe454c81ff0c12 0x14c008805f06b6) (w 0xf7c20e80010892 0xaa40018645015e 0x1f8417a4011800a 0x17f40838150802b))) (q (q (w 0x124401786a100ba 0x92458c8697055e 0x10341c7841a8033 0x18643f286730f96) (w 0x12cc0ea834d0696 0x54002801903d2 0xf7c00f817b0952 0x217c20d401981a2)) (q (w 0x10c415783670922 0x1458c81750d2e 0x7c0bd80150492 0x100c289402381a2) (w 0x19c4344841b0136 0xe9c06886ab0d66 0x82c40340298d56 0x124c1ba81c3062a)))) (q (q (q (w 0x19c01181e90052 0x344254801900da 0x16b200cc01f07be 0x143a00dc4ef0036) (w 0x2c2c980110032 0x163405787470f0a 0x6c14980030c8a 0x142c0ad82a9007a)) (q (w 0x201c01c80588017 0x32c162883d03aa 0x5424c86cf01a6 0xf7c0bd84a911c2) (w 0x132c39d815903da 0xa4c00587270e5e 0xf400186450036 0x20c00282a9003e))) (q (q (w 0xe057850b083a 0x18c4339869b004d 0x18242ee86670cc2 0x400f8a990dea) (w 0x2bc0688593015e 0xa4a000c50b008a 0x60ad8001006a 0x6ac029821700ed)) (q (w 0x3fc01d80490272 0x7c00482bb0066 0x99c00989d9004a 0x2600284cb0a9a) (w 0xd6c33185c300f5 0x2e11a82790c5a 0x2c0fe825f0011 0x7c39d817b04ce))))) (q (q (q (q (w 0x14265854d004a 0x2405f89f48013 0x142c39780af0526 0x99c154801313b2) (w 0x4c4ec8a990042 0x420e82a904ce 0x1c406580168013 0x1400f8007168e)) (q (w 0xa840068352800f 0x32c03a400b848e 0xe4003800b0466 0x2bc0f681d108fe) (w 0x20ac007801f02f6 0x21242ef86730d36 0x2b443bb83bd078a 0x107404180090426))) (q (q (w 0x1c9c00186150a16 0x132c39d872f0e72 0x75a003c0050002 0x7f400f817b0062) (w 0xd6c23d82768013 0xbcc0318b470a7e 0x7c3f286730d36 0x1524179400b800a)) (q (w 0x189c3ed804b0d8a 0x7c00b827d168e 0x1ac004400d800a 0x34c0058619001a) (w 0x188411981fd0132 0x9454c854d008e 0xc30a82a90802 0x1cec0bd872f0e4e)))) (q (q (w 0x7c28580050996 0x1c32283df02b2 0x172004c001015e 0x188411980990086) (w 0xef41d785df0a92 0x5641ef80090426 0x1cec0bd80070c8a 0x1c9c39c872f0996)) (q (w 0x142c00186150002 0x60578005003e 0x142001ca3304cd 0x18400e80030ff6) (w 0xaa40008005009a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h48 h55 h59 h79 h84 h95 h96 h97 h103 h112 h117 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2554804 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1239,Z2276,Z3488⟩,⟨(R (R Z352 u79 79) u103 103),(R (R Z1497 u95 95) u125 125),(R u117 Z2525 117),Z3739⟩,⟨Z618,(R u117 Z1886 117),(R u127 (R u117 Z2847 117) 127),(R Z3919 u79 79)⟩,⟨(R u84 Z948 84),(R Z2111 u97 97),(R u63 Z3125 63),(R Z4068 u96 96)⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1297 18),Z2317,Z3553⟩,⟨(R u1 Z426 1),(R u16 Z1618 16),(R Z2644 u123 123),Z3792⟩,⟨Z654,(R u98 Z1942 98),Z2931,Z3955⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u98 Z2158 98),Z3220,(R Z4112 u103 103)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1392 u95 95) u123 123),Z2361,Z3614⟩,⟨Z518,Z1752,(R u84 Z2691 84),Z3849⟩,⟨(R Z720 u80 80),(R u48 Z2016 48),Z2966,(R Z3979 u79 79)⟩,⟨(R u18 Z1081 18),Z2205,(R u63 Z3269 63),Z4155⟩⟩,⟨⟨Z308,(R (R Z1443 u90 90) u96 96),(R u63 (R u48 Z2392 48) 63),Z3683⟩,⟨Z554,(R u34 Z1811 34),(R (R u117 Z2752 117) u125 125),Z3883⟩,⟨(R u48 (R u16 Z793 16) 48),Z2068,Z3071,Z4042⟩,⟨(R Z1180 u95 95),(R u48 Z2230 48),Z3335,(R Z1180 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1251,Z2294,Z3495⟩,⟨(R Z400 u80 80),Z1501,(R u34 (R u18 Z2560 18) 34),Z3762⟩,⟨Z632,(R (R Z1900 u97 97) u103 103),(R Z2881 u55 55),(R Z3928 u103 103)⟩,⟨(R u84 Z952 84),Z2117,(R u63 Z3137 63),(R Z4075 u96 96)⟩⟩,⟨⟨Z172,Z1341,(R Z2326 u125 125),Z3572⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1663 1) 34),Z2652,Z3823⟩,⟨(R Z667 u79 79),(R u98 Z1949 98),(R Z2935 u59 59),(R Z3963 u79 79)⟩,⟨(R u84 Z1021 84),Z2170,(R (R Z3225 u125 125) u128 128),Z4120⟩⟩,⟨⟨(R u65 Z227 65),Z1398,Z2365,Z3620⟩,⟨Z525,Z1765,(R u117 Z2729 117),Z3861⟩,⟨(R u16 Z725 16),Z2021,Z2978,Z3997⟩,⟨(R u18 Z1094 18),Z2214,(R u63 Z3273 63),Z4164⟩⟩,⟨⟨Z315,Z1466,(R u63 Z2399 63),Z3697⟩,⟨(R Z564 u79 79),(R u98 Z1828 98),Z2773,Z3895⟩,⟨(R u16 Z798 16),Z2080,(R Z3092 u59 59),Z4049⟩,⟨Z1186,(R u48 Z2240 48),Z3384,Z1186⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1274,Z2299,Z3521⟩,⟨(R Z404 u80 80),Z1509,(R (R Z2616 u55 55) u59 59),Z3769⟩,⟨Z638,(R u34 Z1911 34),(R Z2906 u128 128),Z3936⟩,⟨Z962,(R u34 Z2131 34),Z3184,Z4083⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1364 u31 31) u59 59),(R u48 Z2330 48),Z3579⟩,⟨(R u65 Z450 65),(R u34 Z1723 34),(R Z2671 u20 20),Z3830⟩,⟨Z704,Z1971,Z2948,(R Z3967 u79 79)⟩,⟨(R Z1046 u53 53),(R Z2191 u59 59),(R u63 Z3232 63),Z4130⟩⟩,⟨⟨(R u65 Z237 65),Z1407,(R Z2377 u112 112),Z3637⟩,⟨Z531,Z1782,(R u117 Z2736 117),Z3866⟩,⟨(R Z750 u31 31),Z2053,Z2992,(R Z4022 u103 103)⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2220 u123 123),Z3319,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z319,(R Z1471 u31 31),(R u48 (R u16 Z2448 16) 48),Z3716⟩,⟨Z600,(R u98 Z1838 98),(R u117 Z2782 117),Z3902⟩,⟨(R u18 (R u1 Z840 1) 18),Z2093,Z3111,Z4057⟩,⟨Z1202,Z2257,Z3441,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1285 u81 81) u90 90),Z2304,Z3539⟩,⟨(R u1 Z420 1),Z1536,Z2630,Z3784⟩,⟨Z650,(R u98 Z1932 98),(R Z2910 u128 128),Z3945⟩,⟨(R u84 (R u82 Z999 82) 84),(R u98 Z2151 98),Z3198,(R Z4103 u103 103)⟩⟩,⟨⟨(R u1 Z206 1),Z1381,Z2339,Z3595⟩,⟨Z498,(R u98 Z1739 98),Z2681,Z3835⟩,⟨Z716,(R Z1984 u55 55),(R (R Z2961 u123 123) u125 125),(R Z3973 u79 79)⟩,⟨(R u117 Z1065 117),Z2197,(R u63 Z3265 63),Z4145⟩⟩,⟨⟨Z275,(R u84 Z1428 84),Z2382,Z3661⟩,⟨Z542,(R (R Z1795 u97 97) u103 103),(R (R u117 Z2747 117) u125 125),Z3875⟩,⟨(R u48 (R u16 Z786 16) 48),(R (R Z2062 u103 103) u112 112),(R (R Z3013 u90 90) u114 114),(R Z4035 u96 96)⟩,⟨(R Z1176 u95 95),(R u48 Z2224 48),Z3325,(R Z1176 u95 95)⟩⟩,⟨⟨Z332,Z1481,(R u48 Z2456 48),Z3724⟩,⟨(R Z613 u80 80),Z1852,(R u127 (R u117 Z2834 117) 127),Z3912⟩,⟨Z934,Z2102,(R (R Z3119 u123 123) u128 128),Z4063⟩,⟨(R u84 Z1227 84),Z2269,Z3464,(R u84 Z1227 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1242,Z2282,Z3489⟩,⟨Z353,(R Z1498 u125 125),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3745⟩,⟨Z622,Z1887,(R u127 Z2850 127),Z3923⟩,⟨(R u84 Z949 84),(R Z2112 u97 97),(R u63 Z3127 63),(R Z4069 u96 96)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1299 18),Z2320,Z3555⟩,⟨(R u65 Z437 65),(R u16 Z1620 16),(R Z2645 u123 123),Z3799⟩,⟨Z663,(R u98 Z1943 98),Z2932,Z3957⟩,⟨(R u84 (R u82 Z1010 82) 84),(R u98 Z2160 98),Z3221,(R Z4113 u103 103)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1393 u95 95) u123 123),Z2362,Z3616⟩,⟨Z519,Z1754,(R u84 Z2692 84),Z3854⟩,⟨(R Z721 u80 80),Z2017,Z2969,(R Z3980 u79 79)⟩,⟨(R u18 Z1083 18),Z2207,(R u63 (R u48 Z3270 48) 63),Z4157⟩⟩,⟨⟨Z309,Z1447,(R u63 Z2394 63),Z3684⟩,⟨Z558,(R u34 Z1813 34),Z2753,Z3884⟩,⟨(R u48 (R u16 Z795 16) 48),Z2070,Z3085,Z4044⟩,⟨(R Z1181 u95 95),Z2231,Z3337,(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1259,Z2295,Z3496⟩,⟨(R Z401 u80 80),Z1502,(R u34 (R u18 Z2561 18) 34),Z3763⟩,⟨Z633,Z1905,(R Z2883 u55 55),Z3929⟩,⟨(R u84 Z953 84),(R u34 Z2119 34),(R u63 Z3140 63),(R Z4076 u96 96)⟩⟩,⟨⟨(R u84 Z173 84),Z1343,(R Z2327 u125 125),Z3575⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1666 1) 34),Z2653,Z3826⟩,⟨(R Z668 u79 79),(R u98 Z1950 98),(R Z2938 u59 59),(R Z3964 u79 79)⟩,⟨Z1023,Z2174,(R (R Z3226 u125 125) u128 128),Z4125⟩⟩,⟨⟨(R u65 Z231 65),Z1400,Z2374,Z3632⟩,⟨Z528,Z1770,(R u117 Z2730 117),Z3862⟩,⟨(R u16 Z726 16),(R u48 Z2025 48),Z2989,Z4005⟩,⟨Z1129,(R Z2217 u123 123),(R u63 (R u48 Z3274 48) 63),Z4165⟩⟩,⟨⟨Z316,Z1467,(R u63 Z2401 63),Z3703⟩,⟨Z565,(R u98 Z1829 98),(R Z2776 u53 53),Z3896⟩,⟨(R u18 (R u1 Z833 1) 18),Z2083,(R Z3093 u59 59),(R Z4050 u96 96)⟩,⟨Z1190,Z2247,Z3422,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1277,Z2300,Z3524⟩,⟨(R Z405 u80 80),Z1513,(R (R Z2619 u55 55) u59 59),Z3771⟩,⟨Z639,(R u34 Z1916 34),(R Z2907 u128 128),Z3938⟩,⟨Z963,(R u34 Z2134 34),Z3185,Z4091⟩⟩,⟨⟨Z185,(R (R Z1366 u31 31) u59 59),(R u48 Z2331 48),Z3582⟩,⟨(R u65 Z452 65),(R u34 (R Z1729 u2 2) 34),Z2678,Z3831⟩,⟨Z705,(R Z1979 u55 55),Z2958,(R (R Z3969 u79 79) u103 103)⟩,⟨(R Z1048 u53 53),(R Z2193 u59 59),(R u63 (R (R (R Z3247 u31 31) u55 55) u59 59) 63),Z4131⟩⟩,⟨⟨(R u65 Z238 65),Z1413,(R Z2378 u112 112),Z3639⟩,⟨Z532,Z1792,(R u117 Z2738 117),Z3868⟩,⟨(R u48 (R u16 Z781 16) 48),Z2056,Z2994,Z4023⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2221 u123 123),Z3321,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z320,(R Z1473 u31 31),(R u48 (R u16 Z2450 16) 48),Z3719⟩,⟨Z606,(R u98 Z1839 98),(R u117 Z2787 117),(R Z3903 u96 96)⟩,⟨(R u18 Z896 18),Z2094,Z3112,Z4059⟩,⟨(R u84 Z1214 84),Z2258,Z3445,(R u84 Z1214 84)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1286 u81 81) u90 90),Z2307,Z3540⟩,⟨(R u1 Z421 1),(R (R (R Z1547 u86 86) u90 90) u96 96),Z2636,Z3787⟩,⟨Z651,(R u98 Z1936 98),Z2912,(R Z3946 u96 96)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u98 Z2152 98),Z3199,(R Z4104 u103 103)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1388 u95 95),(R u48 Z2341 48),Z3596⟩,⟨(R (R Z509 u66 66) u90 90),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u84 Z2682 84),Z3837⟩,⟨Z717,Z2011,(R Z2963 u125 125),(R Z3975 u79 79)⟩,⟨(R u117 Z1069 117),Z2198,(R u63 Z3266 63),Z4147⟩⟩,⟨⟨Z282,(R u84 Z1429 84),(R u63 (R u48 Z2385 48) 63),Z3665⟩,⟨Z546,Z1799,(R (R u117 Z2748 117) u125 125),Z3880⟩,⟨(R u48 (R u16 Z787 16) 48),Z2064,(R (R Z3015 u90 90) u114 114),Z4036⟩,⟨(R Z1177 u95 95),Z2226,Z3327,(R Z1177 u95 95)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1490,Z2488,Z3726⟩,⟨Z615,Z1854,(R u127 Z2837 127),Z3914⟩,⟨Z935,Z2103,(R (R Z3120 u123 123) u128 128),Z4064⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z2270 u112 112),Z3465,(R (R Z1232 u86 86) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1247,Z2284,Z3491⟩,⟨Z383,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3756⟩,⟨Z630,(R u117 Z1888 117),Z2859,Z3924⟩,⟨(R u84 Z950 84),(R Z2114 u97 97),(R u63 Z3128 63),(R Z4071 u96 96)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1303 18),(R Z2323 u125 125),Z3559⟩,⟨(R u65 Z440 65),(R u16 Z1623 16),(R Z2646 u123 123),Z3813⟩,⟨Z664,(R u98 Z1944 98),(R Z2933 u59 59),Z3960⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u98 Z2163 98),Z3223,Z4116⟩⟩,⟨⟨(R u65 Z225 65),Z1394,Z2363,Z3617⟩,⟨Z522,Z1763,(R u84 Z2693 84),Z3858⟩,⟨Z722,(R u48 Z2019 48),Z2971,Z3983⟩,⟨(R u18 Z1087 18),Z2209,(R u63 Z3271 63),Z4162⟩⟩,⟨⟨Z310,Z1455,(R u63 Z2396 63),Z3686⟩,⟨(R Z559 u79 79),(R u98 Z1826 98),Z2767,Z3885⟩,⟨(R u48 (R u16 Z796 16) 48),Z2076,Z3086,Z4046⟩,⟨Z1182,Z2233,Z3339,Z1182⟩⟩⟩,⟨⟨⟨Z88,Z1260,Z2296,Z3500⟩,⟨Z402,Z1504,Z2594,Z3764⟩,⟨Z634,(R u34 Z1906 34),(R Z2884 u55 55),Z3930⟩,⟨Z960,(R u34 Z2122 34),Z3177,(R Z4077 u96 96)⟩⟩,⟨⟨(R u84 Z175 84),Z1344,(R Z2328 u125 125),Z3577⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1668 1) 34),Z2655,Z3828⟩,⟨(R Z670 u79 79),Z1955,Z2946,(R Z3965 u79 79)⟩,⟨Z1025,Z2179,(R (R Z3227 u125 125) u128 128),Z4127⟩⟩,⟨⟨(R u65 Z232 65),Z1401,Z2375,Z3633⟩,⟨Z529,Z1780,(R u117 Z2732 117),Z3863⟩,⟨(R u16 Z729 16),(R u48 Z2028 48),Z2990,Z4009⟩,⟨Z1130,Z2218,Z3317,Z4166⟩⟩,⟨⟨Z317,(R Z1469 u31 31),(R u127 Z2420 127),Z3704⟩,⟨Z593,(R u98 Z1836 98),(R Z2778 u53 53),(R Z3897 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2088,(R Z3094 u59 59),(R Z4053 u103 103)⟩,⟨Z1191,Z2252,Z3424,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1280,Z2302,Z3525⟩,⟨Z406,Z1515,(R (R Z2620 u55 55) u59 59),Z3773⟩,⟨Z640,(R u34 Z1917 34),Z2908,Z3939⟩,⟨(R u84 (R u82 Z997 82) 84),(R u98 Z2145 98),Z3194,Z4095⟩⟩,⟨⟨Z194,(R (R Z1367 u31 31) u59 59),(R u48 Z2332 48),Z3585⟩,⟨Z455,(R u98 Z1735 98),Z2679,Z3832⟩,⟨Z707,(R Z1982 u55 55),(R (R Z2959 u123 123) u125 125),(R Z3970 u79 79)⟩,⟨Z1063,(R Z2195 u59 59),(R u127 Z3260 127),Z4132⟩⟩,⟨⟨(R u65 Z239 65),(R Z1415 u20 20),(R Z2379 u112 112),Z3641⟩,⟨Z534,(R (R Z1793 u97 97) u103 103),(R u117 Z2739 117),Z3873⟩,⟨(R u48 (R u16 Z784 16) 48),(R (R Z2058 u103 103) u112 112),Z2997,Z4030⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2222 u123 123),Z3323,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z322,Z1478,(R u48 (R u16 Z2453 16) 48),Z3721⟩,⟨Z611,(R u98 Z1840 98),Z2793,(R Z3906 u103 103)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2096,Z3113,Z4061⟩,⟨(R u84 Z1215 84),Z2259,Z3460,(R u84 Z1215 84)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u18 Z1290 18),Z2309,Z3542⟩,⟨(R u1 Z423 1),(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z2641 u123 123),Z3789⟩,⟨Z652,(R u98 Z1937 98),Z2919,(R Z3949 u103 103)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u98 Z2154 98),Z3200,(R Z4108 u103 103)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1389 u95 95) u123 123),(R u48 Z2343 48),Z3603⟩,⟨(R (R Z510 u66 66) u90 90),Z1746,(R u84 Z2683 84),Z3847⟩,⟨(R Z718 u80 80),(R u48 Z2013 48),(R (R Z2964 u123 123) u125 125),(R Z3977 u79 79)⟩,⟨(R (R Z1070 u81 81) u86 86),Z2200,(R u63 (R u48 Z3267 48) 63),Z4151⟩⟩,⟨⟨Z288,Z1430,(R u63 (R u48 Z2388 48) 63),Z3670⟩,⟨Z547,(R u34 Z1801 34),(R (R u117 Z2750 117) u125 125),Z3881⟩,⟨(R u48 (R u16 Z790 16) 48),Z2065,(R (R Z3016 u90 90) u114 114),(R Z4038 u103 103)⟩,⟨Z1178,(R u48 Z2228 48),Z3328,Z1178⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z1495 u95 95) u125 125),(R Z2511 u53 53),Z3733⟩,⟨(R Z616 u80 80),Z1867,(R u127 Z2841 127),Z3917⟩,⟨Z936,Z2106,(R Z3121 u123 123),(R Z4065 u96 96)⟩,⟨Z1235,(R Z2271 u112 112),Z3467,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1248,Z2293,Z3493⟩,⟨Z392,Z1500,(R u34 (R u18 Z2557 18) 34),Z3758⟩,⟨Z631,(R u117 Z1898 117),(R Z2880 u55 55),(R Z3925 u96 96)⟩,⟨(R u84 Z951 84),(R Z2115 u97 97),(R u63 Z3136 63),(R Z4073 u96 96)⟩⟩,⟨⟨Z139,(R u18 Z1306 18),(R Z2325 u125 125),Z3560⟩,⟨(R u65 Z441 65),(R Z1628 u31 31),Z2647,Z3816⟩,⟨(R Z666 u79 79),(R u98 Z1948 98),(R Z2934 u59 59),(R Z3961 u79 79)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2166,(R (R Z3224 u125 125) u128 128),Z4118⟩⟩,⟨⟨(R u65 Z226 65),Z1395,Z2364,Z3619⟩,⟨Z524,Z1764,(R u117 Z2727 117),Z3860⟩,⟨(R Z723 u80 80),(R u48 Z2020 48),Z2977,(R Z3987 u96 96)⟩,⟨(R u18 Z1089 18),Z2211,(R u63 (R u48 Z3272 48) 63),Z4163⟩⟩,⟨⟨Z314,Z1465,(R u63 Z2398 63),Z3688⟩,⟨(R Z561 u79 79),(R u98 Z1827 98),Z2768,Z3886⟩,⟨(R u48 (R u16 Z797 16) 48),Z2077,Z3087,Z4048⟩,⟨Z1184,(R u48 Z2235 48),Z3341,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1273,Z2297,Z3517⟩,⟨(R Z403 u80 80),Z1507,(R (R Z2615 u55 55) u59 59),Z3765⟩,⟨Z637,(R u34 Z1910 34),Z2897,Z3934⟩,⟨Z961,(R u34 Z2125 34),Z3183,(R Z4078 u96 96)⟩⟩,⟨⟨Z176,(R (R Z1363 u31 31) u59 59),Z2329,Z3578⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1669 1) 34),Z2664,Z3829⟩,⟨Z671,Z1959,Z2947,(R (R Z3966 u79 79) u96 96)⟩,⟨Z1037,Z2185,(R Z3228 u125 125),Z4129⟩⟩,⟨⟨(R u65 Z233 65),Z1404,(R Z2376 u112 112),Z3635⟩,⟨Z530,Z1781,(R u117 Z2733 117),Z3864⟩,⟨Z735,(R u48 Z2031 48),Z2991,(R Z4019 u96 96)⟩,⟨Z1141,(R Z2219 u123 123),Z3318,Z4167⟩⟩,⟨⟨Z318,(R Z1470 u31 31),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3706⟩,⟨Z595,(R u98 Z1837 98),(R u117 Z2781 117),Z3900⟩,⟨(R u18 (R u1 Z838 1) 18),Z2089,(R Z3096 u59 59),Z4055⟩,⟨Z1192,Z2253,Z3427,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1282 u81 81) u90 90),Z2303,Z3536⟩,⟨(R u1 Z417 1),Z1526,Z2623,Z3774⟩,⟨Z643,(R u34 Z1922 34),(R Z2909 u128 128),(R Z3940 u79 79)⟩,⟨(R u84 (R u82 Z998 82) 84),(R u98 Z2148 98),Z3196,Z4101⟩⟩,⟨⟨(R u1 Z205 1),Z1370,(R u48 Z2333 48),Z3591⟩,⟨Z486,(R u98 Z1736 98),(R u84 Z2680 84),Z3833⟩,⟨Z715,(R Z1983 u55 55),(R (R Z2960 u123 123) u125 125),(R Z3971 u79 79)⟩,⟨(R u117 Z1064 117),(R Z2196 u59 59),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4141⟩⟩,⟨⟨Z244,(R Z1420 u20 20),(R Z2381 u112 112),Z3651⟩,⟨Z541,(R (R Z1794 u97 97) u103 103),(R u117 Z2742 117),Z3874⟩,⟨(R u16 Z785 16),(R (R Z2059 u103 103) u112 112),Z3003,Z4034⟩,⟨(R (R Z1155 u31 31) u55 55),Z2223,Z3324,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z329,Z1479,(R u48 (R u16 Z2454 16) 48),Z3722⟩,⟨(R Z612 u80 80),Z1850,(R (R Z2805 u86 86) u114 114),Z3908⟩,⟨Z917,Z2100,(R (R Z3118 u123 123) u128 128),Z4062⟩,⟨Z1218,Z2265,Z3463,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u18 Z1293 18),Z2313,Z3543⟩,⟨(R u1 Z424 1),(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z2642 u123 123),Z3791⟩,⟨Z653,(R u98 Z1938 98),Z2922,Z3951⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u98 Z2157 98),Z3201,(R Z4110 u103 103)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1390 u95 95) u123 123),Z2354,Z3613⟩,⟨Z512,Z1751,Z2690,Z3848⟩,⟨(R Z719 u80 80),Z2014,Z2965,(R Z3978 u79 79)⟩,⟨(R u18 Z1077 18),Z2201,(R u63 Z3268 63),Z4154⟩⟩,⟨⟨Z300,(R u84 Z1440 84),(R u63 (R u48 Z2390 48) 63),Z3680⟩,⟨Z548,(R u34 Z1802 34),(R (R u117 Z2751 117) u125 125),Z3882⟩,⟨(R u48 (R u16 Z792 16) 48),Z2067,(R (R Z3017 u90 90) u114 114),Z4039⟩,⟨(R Z1179 u95 95),(R u48 Z2229 48),Z3333,(R Z1179 u95 95)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z1496 u95 95) u125 125),(R Z2513 u53 53),Z3735⟩,⟨(R Z617 u80 80),(R Z1877 u53 53),(R u127 (R u117 Z2843 117) 127),Z3918⟩,⟨(R Z940 u20 20),Z2109,(R (R Z3122 u123 123) u128 128),(R (R Z4067 u96 96) u103 103)⟩,⟨Z1236,(R Z2275 u112 112),Z3473,Z1236⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
